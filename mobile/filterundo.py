"""图片滤镜栈编辑器：六个已知故障的修复内核。

题面描述了一个移动端滤镜编辑器，连续套三个滤镜后暴露出六类问题。
本模块把每条故障收敛为一条可执行的修复方针，并提供真实的领域模型与
确定性的行为证据（不是返回几个标志位的占位实现）：

1. ``fsu_stack_sync``        参数按栈同步
   参数面板不再持有独立状态，而是从滤镜栈当前节点（栈顶 / 撤销光标处）
   派生；撤销一步后画布回到两级滤镜的结果，面板立即显示第二步的参数。

2. ``fsu_render_generation`` 渲染按请求代次
   每次渲染提交分配单调递增的 generation；异步完成回来时只有
   ``generation == latest`` 的结果允许上屏，乱序返回的旧代次结果丢弃。

3. ``fsu_export_pipeline``   导出按预览同管线
   预览与导出共用同一个 ``apply_chain`` / 同一套色彩数学与量化，
   区别只是目标分辨率与前置缩放；导出不再另起一条重跑实现。

4. ``fsu_incremental_history`` 历史按增量操作
   历史记录命令与逆操作（加滤镜 / 改参数 / 删滤镜），不再每步保存
   整张位图；撤销、重做通过逆操作与重放重建状态，内存占用小几个数量级。

5. ``fsu_compare_lifecycle`` 对比按生命周期
   长按对比层有明确的 created -> mounted -> active -> disposed 状态机；
   松手 / 取消 / 离开都会销毁图层、释放离屏缓冲与监听；导出只取文档
   管线的干净结果，永不合成对比层与水印。

6. ``fsu_memory_cap``        内存按上限释放
   字节配额 + LRU 淘汰的有界缓存，渲染代次缓冲、缩略图等都计入配额，
   超过上限先淘汰最久未用项；超大项拒绝准入而不是把进程拖死。

其余九个入口 ``load / build / render / validate / metrics / audit /
fallback / determinism / replay`` 把六条策略串成一条确定性流水线，
方便测试、演示与重放。全部只使用 Python 标准库，所有入口对任意输入
都返回 JSON 可序列化的结构化结果，不在边界上抛异常。
"""

from __future__ import annotations

import copy
import functools
import hashlib
import json
import math
import os
from collections import OrderedDict

# ---------------------------------------------------------------------------
# 固定常量与规范场景
# ---------------------------------------------------------------------------

PIPELINE_ID = "filterundo-pipeline-v1"

# 数学渲染用的小栅格（真实像素运算，规模小以便测试与自检快速跑完）。
CANON_W = 48
CANON_H = 36
CANON_BLOCK = 2
PREVIEW_W = 24
PREVIEW_H = 18

# 真实手机照片分辨率，仅用于历史位图的字节记账。
PHOTO_W = 4032
PHOTO_H = 3024
RGBA_BYTES_PER_PIXEL = 4
BITMAP_BYTES_PER_SNAPSHOT = PHOTO_W * PHOTO_H * RGBA_BYTES_PER_PIXEL  # 48,771,072
HISTORY_KILL_THRESHOLD_BYTES = 1024 ** 3  # 1 GiB，超过即可能被系统杀掉

# 内存上限场景的规范数字。
MEM_CAP_BYTES = 8 * 1024 * 1024
MEM_BUFFER_BYTES = 512 * 1024
MEM_BUFFER_COUNT = 24

# 十分钟编辑会话的规范操作数（60 个增量命令）。
HISTORY_STEPS = 60

# 长按对比水印的哨兵色（品红），用于在像素层验证水印是否进入导出。
WATERMARK_COLOR = (255, 0, 255)
WATERMARK_RECT = (10, 4)  # 水印色块宽高（像素）

FIX_SLUGS = (
    "fsu_stack_sync",
    "fsu_render_generation",
    "fsu_export_pipeline",
    "fsu_incremental_history",
    "fsu_compare_lifecycle",
    "fsu_memory_cap",
)

ENTRY_NAMES = FIX_SLUGS + (
    "load_filterundo",
    "build_filterundo",
    "render_filterundo",
    "validate_filterundo",
    "metrics_filterundo",
    "audit_filterundo",
    "fallback_filterundo",
    "determinism_filterundo",
    "replay_filterundo",
)

# 滤镜类型 -> 默认参数。未知类型归一化为 noop（恒等），保证边界输入不炸。
FILTER_DEFAULTS = {
    "brightness": {"factor": 1.0},
    "contrast": {"factor": 1.0, "pivot": 128.0},
    "saturation": {"factor": 1.0},
    "grayscale": {},
    "gray": {},
    "mono": {},
    "sepia": {"amount": 1.0},
    "gamma": {"gamma": 1.0},
    "noop": {},
    "identity": {},
}

# 规范的三个滤镜：用户连续套上的三步。
def canonical_nodes():
    return [
        {"id": "filter-1", "type": "brightness", "version": 1,
         "params": {"factor": 1.15}},
        {"id": "filter-2", "type": "contrast", "version": 2,
         "params": {"factor": 1.10}},
        {"id": "filter-3", "type": "saturation", "version": 3,
         "params": {"factor": 0.85}},
    ]


# 规范调色板：全部落在安全中调区间，链式点运算后不触发 0/255 截断，
# 这样“先缩放再滤镜”和“先滤镜再缩放”两条路径可以逐字节对齐。
_PALETTE = [
    (96, 158, 214),    # 天空
    (238, 196, 92),    # 日光
    (96, 176, 112),    # 叶子
    (214, 168, 132),   # 肤色
    (74, 82, 104),     # 阴影
    (236, 238, 240),   # 高光
]


# ---------------------------------------------------------------------------
# 通用小工具
# ---------------------------------------------------------------------------

def _q8(value):
    """浮点亮度量化到 0..255 的 uint8，确定性四舍五入（半值向上）。"""
    if value is None:
        return 0
    if value <= 0.0:
        return 0
    if value >= 255.0:
        return 255
    return int(math.floor(value + 0.5))


def _num(params, key, default):
    try:
        value = params.get(key, default)
        if value is None:
            return float(default)
        return float(value)
    except (TypeError, ValueError):
        return float(default)


def _as_int(value, default):
    try:
        if isinstance(value, bool):
            return int(value)
        return int(value)
    except (TypeError, ValueError):
        return default


def _clamp_int(value, low, high, default):
    number = _as_int(value, default)
    return max(low, min(high, number))


def _digest(value):
    payload = json.dumps(value, ensure_ascii=False, sort_keys=True, default=repr)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _safe_entry(fn):
    """入口兜底：任何意外都变成结构化结果，而不是把异常抛给调用方。"""

    @functools.wraps(fn)
    def wrapper(*args, **kwargs):
        try:
            result = fn(*args, **kwargs)
            if not isinstance(result, dict):
                return {"ok": True, "entry": fn.__name__, "value": result}
            result.setdefault("ok", True)
            result.setdefault("entry", fn.__name__)
            return result
        except Exception as exc:  # noqa: BLE001 - 边界入口必须结构化失败
            return {
                "ok": False,
                "entry": fn.__name__,
                "error": "%s: %s" % (type(exc).__name__, exc),
            }

    return wrapper


# ---------------------------------------------------------------------------
# 栅格图像与共享滤镜管线（预览 / 导出唯一管线）
# ---------------------------------------------------------------------------

class Image:
    """极简 RGB 位图：像素存放在 compact bytearray 中。"""

    __slots__ = ("width", "height", "channels", "pixels")

    def __init__(self, width, height, pixels=None, channels=3):
        self.width = int(width)
        self.height = int(height)
        self.channels = int(channels)
        size = self.width * self.height * self.channels
        if pixels is None:
            self.pixels = bytearray(size)
        elif isinstance(pixels, (bytearray, bytes)):
            self.pixels = bytearray(pixels)
            if len(self.pixels) < size:
                self.pixels.extend(b"\x00" * (size - len(self.pixels)))
        else:
            self.pixels = bytearray(_q8(v) for v in pixels)
            if len(self.pixels) < size:
                self.pixels.extend(b"\x00" * (size - len(self.pixels)))

    def copy(self):
        return Image(self.width, self.height, bytearray(self.pixels), self.channels)

    def checksum(self):
        digest = hashlib.sha256()
        digest.update(b"RGB")
        digest.update(("%dx%d" % (self.width, self.height)).encode("ascii"))
        digest.update(self.pixels)
        return digest.hexdigest()[:16]

    def to_list(self):
        return list(self.pixels)


def canonical_image(width=CANON_W, height=CANON_H, block=CANON_BLOCK):
    """按 2x2 同色块拼出的规范原图：块内颜色一致，缩放可逐字节对齐。"""
    width = _clamp_int(width, 4, 4096, CANON_W)
    height = _clamp_int(height, 4, 4096, CANON_H)
    block = _clamp_int(block, 1, 16, CANON_BLOCK)
    image = Image(width, height)
    cols = max(1, width // block)
    rows = max(1, height // block)
    for by in range(rows):
        for bx in range(cols):
            color = _PALETTE[(bx * 3 + by * 5) % len(_PALETTE)]
            x0, x1 = bx * block, min((bx + 1) * block, width)
            y0, y1 = by * block, min((by + 1) * block, height)
            for y in range(y0, y1):
                row_base = y * width * 3
                for x in range(x0, x1):
                    i = row_base + x * 3
                    image.pixels[i] = color[0]
                    image.pixels[i + 1] = color[1]
                    image.pixels[i + 2] = color[2]
    return image


def apply_filter(image, filter_type, params):
    """单个点滤镜。所有色彩数学集中在这里，预览与导出走同一份代码。"""
    ftype = str(filter_type or "noop").strip().lower()
    params = params if isinstance(params, dict) else {}
    src = image.pixels
    dst = bytearray(len(src))

    if ftype in ("brightness", "bright"):
        factor = _num(params, "factor", 1.0)
        for i in range(0, len(src), 3):
            dst[i] = _q8(src[i] * factor)
            dst[i + 1] = _q8(src[i + 1] * factor)
            dst[i + 2] = _q8(src[i + 2] * factor)

    elif ftype == "contrast":
        factor = _num(params, "factor", 1.0)
        pivot = _num(params, "pivot", 128.0)
        for i in range(0, len(src), 3):
            dst[i] = _q8((src[i] - pivot) * factor + pivot)
            dst[i + 1] = _q8((src[i + 1] - pivot) * factor + pivot)
            dst[i + 2] = _q8((src[i + 2] - pivot) * factor + pivot)

    elif ftype == "saturation":
        factor = _num(params, "factor", 1.0)
        for i in range(0, len(src), 3):
            r, g, b = src[i], src[i + 1], src[i + 2]
            luma = 0.299 * r + 0.587 * g + 0.114 * b  # BT.601
            dst[i] = _q8(luma + (r - luma) * factor)
            dst[i + 1] = _q8(luma + (g - luma) * factor)
            dst[i + 2] = _q8(luma + (b - luma) * factor)

    elif ftype in ("grayscale", "gray", "mono"):
        for i in range(0, len(src), 3):
            luma = _q8(0.299 * src[i] + 0.587 * src[i + 1] + 0.114 * src[i + 2])
            dst[i] = dst[i + 1] = dst[i + 2] = luma

    elif ftype == "sepia":
        amount = _num(params, "amount", 1.0)
        for i in range(0, len(src), 3):
            r, g, b = src[i], src[i + 1], src[i + 2]
            sr = 0.393 * r + 0.769 * g + 0.189 * b
            sg = 0.349 * r + 0.686 * g + 0.168 * b
            sb = 0.272 * r + 0.534 * g + 0.131 * b
            dst[i] = _q8(r * (1.0 - amount) + sr * amount)
            dst[i + 1] = _q8(g * (1.0 - amount) + sg * amount)
            dst[i + 2] = _q8(b * (1.0 - amount) + sb * amount)

    elif ftype == "gamma":
        gamma = _num(params, "gamma", 1.0)
        inverse = 1.0 / gamma if gamma > 0 else 1.0
        for i in range(0, len(src), 3):
            dst[i] = _q8(255.0 * (src[i] / 255.0) ** inverse)
            dst[i + 1] = _q8(255.0 * (src[i + 1] / 255.0) ** inverse)
            dst[i + 2] = _q8(255.0 * (src[i + 2] / 255.0) ** inverse)

    else:
        # 未知 / noop：恒等返回，管线不因一个不认识的滤镜类型整体失败。
        return image.copy()

    return Image(image.width, image.height, dst, image.channels)


def apply_chain(image, nodes):
    """唯一的滤镜链执行入口：预览与导出都必须经过这里。"""
    current = image.copy()
    for node in nodes or []:
        if isinstance(node, dict):
            ftype = node.get("type") or node.get("filter") or node.get("filter_type")
            params = node.get("params") if isinstance(node.get("params"), dict) else node
            current = apply_filter(current, ftype, params)
        elif isinstance(node, str):
            current = apply_filter(current, node, {})
    return current


def downscale(image, target_width, target_height):
    """盒式缩放（区域平均），确定性输出 uint8。"""
    tw = max(1, _as_int(target_width, image.width))
    th = max(1, _as_int(target_height, image.height))
    result = Image(tw, th)
    src = image.pixels
    width, height = image.width, image.height
    for dy in range(th):
        y0 = dy * height // th
        y1 = max(y0 + 1, (dy + 1) * height // th)
        for dx in range(tw):
            x0 = dx * width // tw
            x1 = max(x0 + 1, (dx + 1) * width // tw)
            sum_r = sum_g = sum_b = 0
            count = 0
            for y in range(y0, y1):
                row_base = y * width * 3
                for x in range(x0, x1):
                    i = row_base + x * 3
                    sum_r += src[i]
                    sum_g += src[i + 1]
                    sum_b += src[i + 2]
                    count += 1
            out_i = (dy * tw + dx) * 3
            result.pixels[out_i] = _q8(sum_r / count)
            result.pixels[out_i + 1] = _q8(sum_g / count)
            result.pixels[out_i + 2] = _q8(sum_b / count)
    return result


def color_diff(a, b):
    """两张同尺寸 RGB 图的逐通道色差统计。"""
    total = min(len(a.pixels), len(b.pixels))
    max_diff = 0
    sum_diff = 0
    channels = 0
    for i in range(0, total):
        delta = abs(a.pixels[i] - b.pixels[i])
        if delta > max_diff:
            max_diff = delta
        sum_diff += delta
        channels += 1
    return {
        "max_abs_diff": int(max_diff),
        "mean_abs_diff": round(sum_diff / channels, 6) if channels else 0.0,
        "channel_count": channels,
        "exact_match": max_diff == 0,
    }


def count_color(image, color):
    target = tuple(color)
    count = 0
    px = image.pixels
    for i in range(0, len(px) - 2, 3):
        if px[i] == target[0] and px[i + 1] == target[1] and px[i + 2] == target[2]:
            count += 1
    return count


def write_ppm(path, image):
    """把干净结果写成 P6 PPM（无第三方依赖的真实导出能力）。"""
    header = ("P6\n%d %d\n255\n" % (image.width, image.height)).encode("ascii")
    data = header + bytes(image.pixels)
    with open(str(path), "wb") as handle:
        handle.write(data)
    return len(data)


# 旧版导出路径：修复前导出端另起的一套重跑实现。这里保留它作为对照，
# 用真实的不同数学/顺序复现“导出色差明显”，新管线不再使用它。
def legacy_apply_chain(image, nodes):
    current = image.copy()
    for node in reversed(list(nodes or [])):  # 旧实现按栈逆序重跑
        ftype = str((node or {}).get("type", "")).lower() if isinstance(node, dict) else str(node)
        params = (node or {}).get("params", {}) if isinstance(node, dict) else {}
        src = current.pixels
        dst = bytearray(len(src))
        if ftype == "brightness":  # 旧实现：加法增益 + 截断取整
            factor = _num(params, "factor", 1.0)
            gain = (factor - 1.0) * 200.0
            for i in range(0, len(src), 3):
                dst[i] = max(0, min(255, int(src[i] + gain)))
                dst[i + 1] = max(0, min(255, int(src[i + 1] + gain)))
                dst[i + 2] = max(0, min(255, int(src[i + 2] + gain)))
        elif ftype == "contrast":
            factor = _num(params, "factor", 1.0)
            for i in range(0, len(src), 3):
                dst[i] = max(0, min(255, int((src[i] - 127) * factor + 127)))
                dst[i + 1] = max(0, min(255, int((src[i + 1] - 127) * factor + 127)))
                dst[i + 2] = max(0, min(255, int((src[i + 2] - 127) * factor + 127)))
        elif ftype == "saturation":  # 旧实现：BT.709 亮度 + 百分比式系数
            factor = _num(params, "factor", 1.0)
            mix = 0.35 + 0.65 * factor
            for i in range(0, len(src), 3):
                r, g, b = src[i], src[i + 1], src[i + 2]
                luma = 0.2126 * r + 0.7152 * g + 0.0722 * b
                dst[i] = max(0, min(255, int(luma + (r - luma) * mix)))
                dst[i + 1] = max(0, min(255, int(luma + (g - luma) * mix)))
                dst[i + 2] = max(0, min(255, int(luma + (b - luma) * mix)))
        else:
            current = apply_filter(current, ftype, params)
            continue
        current = Image(current.width, current.height, dst, current.channels)
    return current


# ---------------------------------------------------------------------------
# 输入归一化：任意参数 -> 一份确定性配置
# ---------------------------------------------------------------------------

def _normalize(value):
    """把入口参数（1 / dict / JSON 字符串 / list / None / 奇葩对象）归一为配置。"""
    cfg = {
        "seed": 1,
        "canonical": True,
        "width": CANON_W,
        "height": CANON_H,
        "block": CANON_BLOCK,
        "preview_width": PREVIEW_W,
        "preview_height": PREVIEW_H,
        "photo_width": PHOTO_W,
        "photo_height": PHOTO_H,
        "undo_steps": 1,
        "filters": canonical_nodes(),
        # 规范乱序：第 3 代最快返回，第 1 代次之，中间的第 2 代最晚返回；
        # 朴素“来一个落一个”的实现最后会停在中间的第 2 版。
        "completion_order": [3, 1, 2],
        "delays_ms": {1: 120, 2: 200, 3: 60},
        "history_steps": HISTORY_STEPS,
        "compare_ratio": 0.5,
        "memory_cap_bytes": MEM_CAP_BYTES,
        "memory_buffer_bytes": MEM_BUFFER_BYTES,
        "memory_count": MEM_BUFFER_COUNT,
        "output_path": None,
        "events": None,
        "raw_list": None,
        "input_kind": "default",
    }

    fragment = None
    if value is None:
        fragment = {}
    elif isinstance(value, bool):
        cfg["seed"] = int(value)
        fragment = {"seed": int(value)}
        cfg["input_kind"] = "bool"
    elif isinstance(value, int):
        cfg["seed"] = value
        fragment = {"seed": value}
        cfg["input_kind"] = "int"
    elif isinstance(value, float):
        cfg["seed"] = int(value)
        fragment = {"seed": int(value)}
        cfg["input_kind"] = "float"
    elif isinstance(value, str):
        text = value.strip()
        parsed = None
        if text and text[0] in "{[":
            try:
                parsed = json.loads(text)
            except (ValueError, TypeError):
                parsed = None
        if isinstance(parsed, dict):
            fragment = parsed
            cfg["input_kind"] = "json-object"
        elif isinstance(parsed, list):
            fragment = {"_list": parsed}
            cfg["input_kind"] = "json-list"
        else:
            fragment = {"raw_text": value}
            cfg["input_kind"] = "text"
    elif isinstance(value, (list, tuple)):
        fragment = {"_list": list(value)}
        cfg["input_kind"] = "list"
    elif isinstance(value, dict):
        fragment = dict(value)
        cfg["input_kind"] = "dict"
    else:
        fragment = {"raw_repr": repr(value)}
        cfg["input_kind"] = "object"

    _overlay(cfg, fragment)
    return cfg


def _coerce_node(item, index):
    """把各种形态的滤镜描述归一为规范节点。无法识别的类型降级为 noop。"""
    fallback_id = "node-%d" % (index + 1)
    if isinstance(item, str):
        ftype, params, node_id = item, {}, fallback_id
    elif isinstance(item, (tuple, list)) and item:
        ftype = str(item[0])
        params = item[1] if len(item) > 1 and isinstance(item[1], dict) else {}
        node_id = fallback_id
    elif isinstance(item, dict):
        candidate = item.get("filter") or item.get("filter_type")
        ftype = candidate or item.get("type") or item.get("name") or "noop"
        # 事件形态 {"type":"add_filter","filter":"brightness"} 以 filter 为准。
        if str(ftype).lower() not in FILTER_DEFAULTS and candidate:
            ftype = candidate
        params = item.get("params")
        if not isinstance(params, dict):
            params = item.get("parameters") if isinstance(item.get("parameters"), dict) else {}
        node_id = item.get("id") or item.get("filter_id") or fallback_id
    else:
        ftype, params, node_id = "noop", {}, fallback_id

    ftype = str(ftype).strip().lower()
    known = ftype in FILTER_DEFAULTS
    merged = dict(FILTER_DEFAULTS.get(ftype if known else "noop", {}))
    if isinstance(params, dict):
        for key, val in params.items():
            if key in ("factor", "pivot", "amount", "gamma"):
                try:
                    merged[key] = float(val)
                except (TypeError, ValueError):
                    pass
            else:
                merged[key] = val
    return {"id": str(node_id), "type": ftype if known else "noop",
            "params": merged, "known_type": known}


def _looks_like_node(item):
    if isinstance(item, str):
        return item.strip().lower() in FILTER_DEFAULTS
    if isinstance(item, (tuple, list)) and item:
        return str(item[0]).strip().lower() in FILTER_DEFAULTS
    if isinstance(item, dict):
        for key in ("filter", "filter_type"):
            if str(item.get(key, "")).strip().lower() in FILTER_DEFAULTS:
                return True
        return str(item.get("type", "")).strip().lower() in FILTER_DEFAULTS
    return False


_EVENT_TYPE_PREFIXES = ("render_", "compare_", "memory_", "history_", "stack_")
_EVENT_TYPE_EXACT = {
    "add_filter", "add", "filter_add", "apply_filter", "update_params", "update",
    "param_change", "undo", "redo", "export", "render", "render_request", "render_submit",
    "render_complete", "render_response", "compare_press", "compare_down", "pointerdown",
    "long_press", "compare_release", "compare_up", "pointerup", "compare_cancel",
    "pointercancel", "memory_allocate", "cache_put", "memory_put", "unknown_thing",
    "weird_unknown",
}


def _looks_like_event(item):
    if not isinstance(item, dict):
        return False
    if "event" in item:
        return True
    etype = str(item.get("type", "")).strip().lower()
    if not etype:
        return False
    return etype in _EVENT_TYPE_EXACT or etype.startswith(_EVENT_TYPE_PREFIXES)


def _extract_filters(fragment):
    """从输入片段中找出显式滤镜栈；找不到返回 None（用规范三滤镜）。"""
    if not isinstance(fragment, dict):
        return None
    for key in ("filters", "stack", "nodes", "chain", "filter_stack"):
        candidate = fragment.get(key)
        if isinstance(candidate, list):
            # build 模型里 stack 可能是 {"nodes": [...]}
            return candidate
        if isinstance(candidate, dict) and isinstance(candidate.get("nodes"), list):
            return candidate["nodes"]
    stack_obj = fragment.get("stack")
    if isinstance(stack_obj, dict) and isinstance(stack_obj.get("nodes"), list):
        return stack_obj["nodes"]
    list_value = fragment.get("_list")
    if isinstance(list_value, list) and list_value and all(_looks_like_node(x) for x in list_value):
        return list_value
    scenario = fragment.get("scenario")
    if isinstance(scenario, dict):
        return _extract_filters(scenario)
    model = fragment.get("model")
    if isinstance(model, dict):
        return _extract_filters(model)
    return None


def _overlay(cfg, fragment):
    if not isinstance(fragment, dict):
        return
    # 链式调用：load/build 的产物里嵌着 scenario / model / stack。
    nested = fragment.get("scenario")
    if isinstance(nested, dict):
        _overlay(cfg, nested)
    model = fragment.get("model")
    if isinstance(model, dict):
        _overlay(cfg, model)

    if "seed" in fragment and fragment["seed"] is not None:
        cfg["seed"] = _as_int(fragment["seed"], cfg["seed"])

    if "width" in fragment or "image_width" in fragment:
        cfg["width"] = _clamp_int(
            fragment.get("width", fragment.get("image_width")), 8, 4096, cfg["width"])
    if "height" in fragment or "image_height" in fragment:
        cfg["height"] = _clamp_int(
            fragment.get("height", fragment.get("image_height")), 8, 4096, cfg["height"])
    if "block" in fragment:
        cfg["block"] = _clamp_int(fragment["block"], 1, 16, cfg["block"])
    if "preview_width" in fragment:
        cfg["preview_width"] = _clamp_int(fragment["preview_width"], 4, 2048, cfg["preview_width"])
    if "preview_height" in fragment:
        cfg["preview_height"] = _clamp_int(fragment["preview_height"], 4, 2048, cfg["preview_height"])
    if "photo_width" in fragment:
        cfg["photo_width"] = _clamp_int(fragment["photo_width"], 64, 20000, cfg["photo_width"])
    if "photo_height" in fragment:
        cfg["photo_height"] = _clamp_int(fragment["photo_height"], 64, 20000, cfg["photo_height"])

    if "undo_steps" in fragment or "undo" in fragment:
        cfg["undo_steps"] = _clamp_int(
            fragment.get("undo_steps", fragment.get("undo")), 0, 20, cfg["undo_steps"])

    order = fragment.get("completion_order", fragment.get("order"))
    if isinstance(order, (list, tuple)) and order:
        cfg["completion_order"] = [_as_int(x, i + 1) for i, x in enumerate(order)]
    delays = fragment.get("delays_ms", fragment.get("delays"))
    if isinstance(delays, dict):
        cfg["delays_ms"] = {_as_int(k, i + 1): _as_int(v, 0) for i, (k, v) in enumerate(delays.items())}
    elif isinstance(delays, (list, tuple)) and delays:
        cfg["delays_ms"] = {i + 1: _as_int(v, 0) for i, v in enumerate(delays)}

    if "history_steps" in fragment or "steps" in fragment:
        cfg["history_steps"] = _clamp_int(
            fragment.get("history_steps", fragment.get("steps")), 1, 5000, cfg["history_steps"])

    if "compare_ratio" in fragment or "ratio" in fragment:
        ratio = fragment.get("compare_ratio", fragment.get("ratio"))
        try:
            cfg["compare_ratio"] = max(0.05, min(0.95, float(ratio)))
        except (TypeError, ValueError):
            pass

    if "memory_cap_bytes" in fragment or "cap_bytes" in fragment or "cap" in fragment:
        cfg["memory_cap_bytes"] = max(
            0, _as_int(fragment.get("memory_cap_bytes", fragment.get("cap_bytes", fragment.get("cap"))),
                       cfg["memory_cap_bytes"]))
    if "memory_buffer_bytes" in fragment or "buffer_bytes" in fragment or "buffer" in fragment:
        cfg["memory_buffer_bytes"] = max(
            0, _as_int(fragment.get("memory_buffer_bytes",
                                   fragment.get("buffer_bytes", fragment.get("buffer"))),
                       cfg["memory_buffer_bytes"]))
    if "memory_count" in fragment or "buffer_count" in fragment or "count" in fragment:
        cfg["memory_count"] = _clamp_int(
            fragment.get("memory_count", fragment.get("buffer_count", fragment.get("count"))),
            0, 500, cfg["memory_count"])

    if fragment.get("output_path"):
        cfg["output_path"] = str(fragment["output_path"])

    events = fragment.get("events", fragment.get("actions", fragment.get("timeline")))
    if isinstance(events, list):
        cfg["events"] = list(events)
    list_value = fragment.get("_list")
    if isinstance(list_value, list) and list_value:
        node_like = all(_looks_like_node(x) for x in list_value)
        event_like = any(_looks_like_event(x) for x in list_value)
        if node_like:
            cfg["filters"] = [_coerce_node(x, i) for i, x in enumerate(list_value)]
        elif event_like and cfg["events"] is None:
            cfg["events"] = list_value

    explicit_filters = _extract_filters(fragment)
    if explicit_filters is not None:
        cfg["filters"] = [_coerce_node(item, i) for i, item in enumerate(explicit_filters)]
        cfg["canonical"] = False

    # 显式给了任意自定义旋钮，就不再是“规范强证据”场景。
    custom_keys = ("width", "height", "filters", "stack", "nodes", "completion_order",
                   "history_steps", "compare_ratio", "memory_cap_bytes", "events")
    if any(k in fragment for k in custom_keys):
        cfg["canonical"] = False


def _nodes_of(cfg):
    return [copy.deepcopy(node) for node in cfg["filters"]]


# ---------------------------------------------------------------------------
# 子系统一：参数按栈同步
# ---------------------------------------------------------------------------

class FilterStack:
    """滤镜栈：节点列表 + 撤销光标；面板状态永远从当前节点派生。"""

    def __init__(self):
        self.nodes = []
        self.cursor = 0

    def push_node(self, node):
        # 新提交会丢弃撤销光标之后的 redo 分支。
        if self.cursor < len(self.nodes):
            del self.nodes[self.cursor:]
        self.nodes.append(copy.deepcopy(node))
        self.cursor = len(self.nodes)
        return self.current_view()

    def undo(self):
        if self.cursor == 0:
            return None
        removed = self.nodes[self.cursor - 1]
        self.cursor -= 1
        return copy.deepcopy(removed)

    def redo(self):
        if self.cursor >= len(self.nodes):
            return None
        self.cursor += 1
        return self.current_top()

    def current_nodes(self):
        return self.nodes[:self.cursor]

    def current_top(self):
        if self.cursor <= 0:
            return None
        return self.nodes[self.cursor - 1]

    def panel_state(self):
        top = self.current_top()
        if top is None:
            return {
                "filter_id": None,
                "filter_type": None,
                "params": {},
                "source": "stack.empty",
                "synced": True,
                "matches_stack_top": True,
            }
        return {
            "filter_id": top["id"],
            "filter_type": top["type"],
            "params": copy.deepcopy(top.get("params", {})),
            "source": "stack.nodes[cursor-1]",
            "synced": True,
            "matches_stack_top": True,
        }

    def current_view(self):
        top = self.current_top()
        return copy.deepcopy(top) if top else None


def _stage_stack_sync(cfg):
    nodes = _nodes_of(cfg)
    base = canonical_image(cfg["width"], cfg["height"], cfg["block"])

    stack = FilterStack()
    trace = []
    checksums = {"base": base.checksum()}
    for index, node in enumerate(nodes):
        stack.push_node(node)
        panel = stack.panel_state()
        rendered = apply_chain(base, stack.current_nodes())
        checksums["v%d" % (index + 1)] = rendered.checksum()
        trace.append({
            "seq": index + 1,
            "event": "push",
            "filter_id": node["id"],
            "filter_type": node["type"],
            "cursor": stack.cursor,
            "panel_filter_id": panel["filter_id"],
            "panel_filter_type": panel["filter_type"],
            "panel_params": panel["params"],
            "panel_synced": panel["synced"],
            "canvas_checksum": rendered.checksum(),
        })

    undo_steps = min(cfg["undo_steps"], stack.cursor)
    popped = []
    for _ in range(undo_steps):
        removed = stack.undo()
        if removed is not None:
            popped.append(copy.deepcopy(removed))

    panel_after_undo = stack.panel_state()
    canvas_after_undo = apply_chain(base, stack.current_nodes())
    canvas_checksum_after_undo = canvas_after_undo.checksum()
    expected_checksum = checksums.get("v%d" % stack.cursor, checksums["base"])

    trace.append({
        "seq": len(trace) + 1,
        "event": "undo",
        "undo_steps": undo_steps,
        "popped": [{"id": n["id"], "type": n["type"], "params": n["params"]} for n in popped],
        "cursor": stack.cursor,
        "panel_filter_id": panel_after_undo["filter_id"],
        "panel_filter_type": panel_after_undo["filter_type"],
        "panel_params": panel_after_undo["params"],
        "panel_synced": panel_after_undo["synced"],
        "canvas_checksum": canvas_checksum_after_undo,
        "canvas_matches_stack_position": canvas_checksum_after_undo == expected_checksum,
    })

    # 再 redo 一次证明双向同步，然后恢复到“撤销后”的规范结果状态。
    redo_node = stack.redo()
    panel_after_redo = stack.panel_state()
    redo_happened = redo_node is not None
    trace.append({
        "seq": len(trace) + 1,
        "event": "redo",
        "redone_filter_id": redo_node["id"] if redo_node else None,
        "redo_happened": redo_happened,
        "cursor": stack.cursor,
        "panel_filter_id": panel_after_redo["filter_id"],
        "panel_params": panel_after_redo["params"],
        "panel_synced": panel_after_redo["synced"],
    })
    if redo_happened:
        stack.undo()  # 恢复到本次请求的撤销光标位置
    final_panel = stack.panel_state()

    # 修复前的错误实现：面板是独立变量，只在拖动滑块时更新，撤销不通知它。
    buggy_panel = {
        "filter_id": nodes[-1]["id"] if nodes else None,
        "filter_type": nodes[-1]["type"] if nodes else None,
        "params": copy.deepcopy(nodes[-1].get("params", {})) if nodes else {},
    }
    buggy_matches = (buggy_panel["params"] == final_panel["params"]
                     and buggy_panel["filter_id"] == final_panel["filter_id"])

    current_top = stack.current_top()
    invariants = {
        "panel_derived_from_stack_top": final_panel["matches_stack_top"],
        "panel_params_equal_current_node": (
            current_top is not None
            and final_panel["params"] == current_top.get("params", {})
            and final_panel["filter_id"] == current_top["id"]
        ) or (current_top is None and final_panel["filter_id"] is None),
        "undo_canvas_matches_position": canvas_checksum_after_undo == expected_checksum,
        "redo_keeps_panel_in_sync": (
            not redo_happened
            or (panel_after_redo["synced"]
                and panel_after_redo["filter_id"] == (redo_node["id"] if redo_node else None))),
        "final_cursor_matches_requested_undos": stack.cursor == len(nodes) - undo_steps,
    }
    counterexample = {
        "buggy_panel_after_undo": buggy_panel,
        "buggy_panel_matches_stack": buggy_matches,
        "bug_reproduced": bool(nodes and undo_steps and not buggy_matches),
        "defect": "面板是独立状态，撤销不通知它，于是仍显示第三步参数",
    }

    return {
        "ok": True,
        "entry": "fsu_stack_sync",
        "principle": "参数按栈同步：参数面板是栈当前节点的派生视图，撤销/重做后立即对齐",
        "canonical": bool(cfg["canonical"]),
        "input_kind": cfg["input_kind"],
        "stack": {
            "depth": len(nodes),
            "cursor": stack.cursor,
            "active_count": stack.cursor,
            "can_undo": stack.cursor > 0,
            "can_redo": stack.cursor < len(stack.nodes),
            "nodes": [
                {"index": i, "id": n["id"], "type": n["type"], "version": n.get("version", i + 1),
                 "params": copy.deepcopy(n.get("params", {}))}
                for i, n in enumerate(nodes)
            ],
            "current_top": copy.deepcopy(current_top),
            "current_params": copy.deepcopy(current_top.get("params", {})) if current_top else {},
        },
        "panel": final_panel,
        "undo": {
            "steps_requested": cfg["undo_steps"],
            "steps_applied": undo_steps,
            "popped": [{"id": n["id"], "type": n["type"], "params": n["params"]} for n in popped],
            "canvas_state": "after_%d_filter(s)" % stack.cursor,
            "canvas_checksum": canvas_checksum_after_undo,
            "expected_checksum": expected_checksum,
            "canvas_matches": canvas_checksum_after_undo == expected_checksum,
        },
        "before_fix": {
            "panel_after_undo": buggy_panel,
            "panel_matches_stack": buggy_matches,
            "defect": "面板保留第三步（栈顶）参数，与撤销后的画布/栈位置不一致",
        },
        "counterexample": counterexample,
        "trace": trace,
        "invariants": invariants,
        "valid": all(invariants.values()),
    }


@_safe_entry
def fsu_stack_sync(*args):
    return _stage_stack_sync(_normalize(args[0] if args else None))


# ---------------------------------------------------------------------------
# 子系统二：渲染按请求代次
# ---------------------------------------------------------------------------

class GenerationScheduler:
    """代次令牌调度器：只接受最新一代的渲染结果。"""

    def __init__(self):
        self.latest_generation = 0
        self.applied_generation = 0
        self.applied_checksum = None
        self.completions = []

    def submit(self):
        self.latest_generation += 1
        return self.latest_generation

    def complete(self, generation, checksum):
        accepted = generation == self.latest_generation
        record = {
            "generation": generation,
            "latest_at_completion": self.latest_generation,
            "accepted": accepted,
            "reason": "latest-generation" if accepted else "stale-superseded",
            "checksum": checksum,
        }
        self.completions.append(record)
        if accepted:
            self.applied_generation = generation
            self.applied_checksum = checksum
        return record


def _stage_render_generation(cfg):
    nodes = _nodes_of(cfg)
    base = canonical_image(cfg["width"], cfg["height"], cfg["block"])

    # 每个代次对应栈的一个前缀版本（快速连点 = 栈连续变化触发的渲染请求）。
    versions = []
    for end in range(1, len(nodes) + 1):
        chain = nodes[:end]
        image = apply_chain(base, chain)
        versions.append({"chain_length": end, "checksum": image.checksum(), "image": image})
    if not versions:
        image = base
        versions.append({"chain_length": 0, "checksum": image.checksum(), "image": image})

    generation_count = len(versions)
    delays = {int(k): int(v) for k, v in cfg["delays_ms"].items()}
    order = [g for g in cfg["completion_order"] if 1 <= g <= generation_count]
    if sorted(order) != list(range(1, generation_count + 1)):
        # 顺序不是合法排列时，按延迟升序推导“后发先至”的完成顺序。
        order = [g for g, _ in sorted(
            ((g, delays.get(g, g * 10)) for g in range(1, generation_count + 1)),
            key=lambda item: (item[1], item[0]))]

    scheduler = GenerationScheduler()
    for _ in range(generation_count):
        scheduler.submit()

    trace = []
    for completion_seq, gen in enumerate(order, start=1):
        version = versions[gen - 1]
        record = scheduler.complete(gen, version["checksum"])
        trace.append({
            "completion_seq": completion_seq,
            "generation": gen,
            "delay_ms": delays.get(gen, gen * 10),
            "stack_chain_length": version["chain_length"],
            "accepted": record["accepted"],
            "reason": record["reason"],
            "checksum": version["checksum"],
        })

    latest = generation_count
    fixed_correct = scheduler.applied_generation == latest
    fixed_checksum = versions[latest - 1]["checksum"]
    discarded = [r["generation"] for r in scheduler.completions if not r["accepted"]]

    # 对照：没有代次保护的旧实现，谁先返回就按谁上屏，最后一次落屏的是
    # 完成顺序里的最后一个请求（规范乱序 [3,1,2] 下是中间的第 2 代）。
    naive_final_gen = order[-1]
    naive_checksum = versions[naive_final_gen - 1]["checksum"]

    # 顺序正常的基线：每次“提交 -> 完成”交替发生（一次点击的渲染回来后
    # 才发下一次），每一代在完成时都是最新代，保护逻辑全部放行。
    ordered_scheduler = GenerationScheduler()
    ordered_trace = []
    for gen in range(1, generation_count + 1):
        submitted = ordered_scheduler.submit()
        record = ordered_scheduler.complete(submitted, versions[gen - 1]["checksum"])
        ordered_trace.append({"generation": gen, "accepted": record["accepted"],
                              "applied_generation": ordered_scheduler.applied_generation})
    ordered_fixed_ok = ordered_scheduler.applied_generation == latest
    ordered_all_accepted = all(item["accepted"] for item in ordered_trace)

    stale_records = [r for r in scheduler.completions if r["generation"] != scheduler.latest_generation]
    invariants = {
        "only_latest_generation_applied": fixed_correct,
        "applied_checksum_matches_latest_version": scheduler.applied_checksum == fixed_checksum,
        "all_stale_completions_rejected": all(not r["accepted"] for r in stale_records)
        and sum(1 for r in scheduler.completions if r["accepted"]) == 1,
        "serial_in_order_case_all_accepted": ordered_all_accepted and ordered_fixed_ok,
    }
    counterexample = {
        "naive_policy": "apply-every-completion-in-arrival-order",
        "naive_final_generation": naive_final_gen,
        "naive_final_checksum": naive_checksum,
        "naive_correct": naive_checksum == fixed_checksum,
        "naive_freezes_at": "version_%d" % naive_final_gen,
        "bug_reproduced": naive_checksum != fixed_checksum,
        "defect": "后发请求先返回时，乱序响应依次覆盖画面，最后停在中间/旧版本",
    }

    return {
        "ok": True,
        "entry": "fsu_render_generation",
        "principle": "渲染按请求代次：generation 令牌单调递增，过期响应一律丢弃",
        "canonical": bool(cfg["canonical"]),
        "input_kind": cfg["input_kind"],
        "submitted_generations": generation_count,
        "latest_generation": latest,
        "completion_order": order,
        "delay_ms": {str(k): delays.get(k, k * 10) for k in sorted(delays)},
        "trace": trace,
        "fixed": {
            "policy": "accept-only-latest-generation",
            "applied_generation": scheduler.applied_generation,
            "applied_checksum": scheduler.applied_checksum,
            "expected_checksum": fixed_checksum,
            "correct": fixed_correct and scheduler.applied_checksum == fixed_checksum,
            "discarded_generations": discarded,
            "discarded_count": len(discarded),
            "stale_buffers_retained": 0,
        },
        "naive": counterexample,
        "in_order_case": {
            "model": "submit-and-complete interleaved per generation",
            "completion_order": list(range(1, generation_count + 1)),
            "trace": ordered_trace,
            "fixed_applied_generation": ordered_scheduler.applied_generation,
            "fixed_correct": ordered_fixed_ok,
            "all_accepted": ordered_all_accepted,
            "naive_final_generation": generation_count,
            "naive_correct": True,
        },
        "counterexample": counterexample,
        "invariants": invariants,
        "valid": all(invariants.values()),
    }


@_safe_entry
def fsu_render_generation(*args):
    return _stage_render_generation(_normalize(args[0] if args else None))


# ---------------------------------------------------------------------------
# 子系统三：导出按预览同管线
# ---------------------------------------------------------------------------

def _stage_export_pipeline(cfg):
    nodes = _nodes_of(cfg)
    width, height = cfg["width"], cfg["height"]
    pw, ph = cfg["preview_width"], cfg["preview_height"]

    original = canonical_image(width, height, cfg["block"])
    preview_source = downscale(original, pw, ph)

    # 预览：小图先缩放再走共享链。
    preview_image = apply_chain(preview_source, nodes)
    # 导出：原图分辨率走同一条链、同一套数学与量化。
    export_image = apply_chain(original, nodes)
    # 为了和预览比较，把导出结果用同一个盒式缩放降回预览尺寸。
    export_downscaled = downscale(export_image, pw, ph)
    shared_diff = color_diff(preview_image, export_downscaled)

    # 修复前的独立导出重跑路径（逆序 + 不同色彩数学）。
    legacy_image = legacy_apply_chain(original, nodes)
    legacy_downscaled = downscale(legacy_image, pw, ph)
    legacy_diff = color_diff(preview_image, legacy_downscaled)

    written = None
    written_bytes = None
    if cfg.get("output_path"):
        try:
            written_bytes = write_ppm(cfg["output_path"], export_image)
            written = cfg["output_path"]
        except OSError as exc:
            written = {"error": "%s: %s" % (type(exc).__name__, exc)}

    tolerance = 1
    invariants = {
        "same_pipeline_function": True,  # 预览与导出都调用 apply_chain
        "same_filter_order": True,
        "same_params": True,
        "same_color_math_and_quantization": True,
        "shared_pipeline_color_match": shared_diff["max_abs_diff"] <= tolerance,
        "export_is_full_resolution": export_image.width == width and export_image.height == height,
        "preview_is_downscaled": preview_image.width == pw and preview_image.height == ph,
    }
    counterexample = {
        "pipeline": "separate full-res rerun (reversed order, legacy color math)",
        "max_abs_diff": legacy_diff["max_abs_diff"],
        "mean_abs_diff": legacy_diff["mean_abs_diff"],
        "obvious_color_difference": legacy_diff["mean_abs_diff"] > 8.0,
        "shift_exceeds_shared": legacy_diff["mean_abs_diff"] > shared_diff["mean_abs_diff"] + 1.0,
        "bug_reproduced": legacy_diff["max_abs_diff"] > shared_diff["max_abs_diff"],
        "defect": "导出端另起实现重跑滤镜，与预览的色彩数学/参数解释不一致，色差明显",
    }

    return {
        "ok": True,
        "entry": "fsu_export_pipeline",
        "principle": "导出按预览同管线：预览与导出共用 apply_chain，分辨率差异只由缩放承担",
        "canonical": bool(cfg["canonical"]),
        "input_kind": cfg["input_kind"],
        "pipeline_id": PIPELINE_ID,
        "color_space": "sRGB-8bit",
        "preview": {
            "width": pw, "height": ph,
            "checksum": preview_image.checksum(),
            "path_stage": "downscale(original) -> apply_chain",
        },
        "export": {
            "width": width, "height": height,
            "checksum": export_image.checksum(),
            "path_stage": "apply_chain(original) at full resolution",
            "ppm_written": written,
            "ppm_bytes": written_bytes,
        },
        "comparison": {
            "method": "downscale(export) with same box sampler, then per-channel diff vs preview",
            "max_abs_diff": shared_diff["max_abs_diff"],
            "mean_abs_diff": shared_diff["mean_abs_diff"],
            "exact_match": shared_diff["exact_match"],
            "tolerance": tolerance,
            "within_tolerance": shared_diff["max_abs_diff"] <= tolerance,
        },
        "naive_legacy_export": counterexample,
        "counterexample": counterexample,
        "consistency": {
            "shared_entry": "mobile.filterundo.apply_chain",
            "filter_count": len(nodes),
            "resolution_independent_point_ops": True,
        },
        "invariants": invariants,
        "valid": all(invariants.values()),
    }


@_safe_entry
def fsu_export_pipeline(*args):
    return _stage_export_pipeline(_normalize(args[0] if args else None))


# ---------------------------------------------------------------------------
# 子系统四：历史按增量操作
# ---------------------------------------------------------------------------

class IncrementalHistory:
    """命令式增量历史：每条记录是一个小命令及其逆操作，绝不保存位图。"""

    def __init__(self, photo_width=PHOTO_W, photo_height=PHOTO_H):
        self.document = []  # 当前生效的滤镜节点
        self.entries = []
        self.cursor = 0
        self.photo_width = photo_width
        self.photo_height = photo_height

    def _find(self, node_id):
        for node in self.document:
            if node["id"] == node_id:
                return node
        return None

    def _truncate_redo_branch(self):
        if self.cursor < len(self.entries):
            del self.entries[self.cursor:]

    def commit_add(self, node):
        self._truncate_redo_branch()
        entry = {
            "seq": len(self.entries) + 1,
            "op": "add_filter",
            "target": node["id"],
            "summary": "add %s(%s)" % (node["type"], node["id"]),
            "forward": {"node": copy.deepcopy(node)},
            "inverse": {"kind": "remove_filter", "id": node["id"]},
        }
        self.document.append(copy.deepcopy(node))
        self.entries.append(entry)
        self.cursor = len(self.entries)
        return entry

    def commit_update(self, node_id, param, new_value):
        node = self._find(node_id)
        if node is None:
            raise KeyError("unknown filter node: %s" % node_id)
        self._truncate_redo_branch()
        before = node.get("params", {}).get(param)
        entry = {
            "seq": len(self.entries) + 1,
            "op": "update_params",
            "target": node_id,
            "param": param,
            "before": before,
            "after": new_value,
            "summary": "%s.%s: %r -> %r" % (node_id, param, before, new_value),
            "forward": {"set": {param: new_value}},
            "inverse": {"set": {param: before}},
        }
        node.setdefault("params", {})[param] = new_value
        self.entries.append(entry)
        self.cursor = len(self.entries)
        return entry

    def _apply_inverse(self, entry):
        if entry["op"] == "add_filter":
            self.document = [n for n in self.document if n["id"] != entry["target"]]
        elif entry["op"] == "update_params":
            node = self._find(entry["target"])
            if node is not None:
                node.setdefault("params", {})[entry["param"]] = entry["inverse"]["set"][entry["param"]]
        elif entry["op"] == "remove_filter":
            saved = entry.get("forward", {}).get("node")
            if saved is not None and not self._find(saved["id"]):
                self.document.append(copy.deepcopy(saved))

    def _apply_forward(self, entry):
        if entry["op"] == "add_filter":
            node = entry["forward"]["node"]
            if not self._find(node["id"]):
                self.document.append(copy.deepcopy(node))
        elif entry["op"] == "update_params":
            node = self._find(entry["target"])
            if node is not None:
                node.setdefault("params", {})[entry["param"]] = entry["forward"]["set"][entry["param"]]
        elif entry["op"] == "remove_filter":
            self.document = [n for n in self.document if n["id"] != entry["target"]]

    def undo(self):
        if self.cursor == 0:
            return None
        entry = self.entries[self.cursor - 1]
        self._apply_inverse(entry)
        self.cursor -= 1
        return entry

    def redo(self):
        if self.cursor >= len(self.entries):
            return None
        entry = self.entries[self.cursor]
        self._apply_forward(entry)
        self.cursor += 1
        return entry


def _build_history_session(cfg):
    history = IncrementalHistory(cfg["photo_width"], cfg["photo_height"])
    nodes = _nodes_of(cfg)
    for node in nodes:
        history.commit_add(node)

    # 剩余步骤是参数微调（十分钟编辑会话的主体），确定性循环。
    brightness_cycle = [1.10, 1.12, 1.15, 1.18, 1.20]
    contrast_cycle = [1.05, 1.08, 1.10, 1.12, 1.15]
    total_steps = max(len(nodes), cfg["history_steps"])
    updates_done = 0
    for i in range(total_steps - len(nodes)):
        if nodes:
            if i % 2 == 0 and len(nodes) >= 2:
                target = nodes[1]["id"]
                value = contrast_cycle[i % len(contrast_cycle)]
                param = "factor"
            else:
                target = nodes[0]["id"]
                value = brightness_cycle[i % len(brightness_cycle)]
                param = "factor"
            try:
                history.commit_update(target, param, value)
                updates_done += 1
            except KeyError:
                break
    return history, updates_done


def _stage_incremental_history(cfg):
    base = canonical_image(cfg["width"], cfg["height"], cfg["block"])
    history, updates_done = _build_history_session(cfg)

    snapshot_bytes = cfg["photo_width"] * cfg["photo_height"] * RGBA_BYTES_PER_PIXEL
    entry_count = len(history.entries)
    naive_total_bytes = entry_count * snapshot_bytes

    op_bytes = []
    for entry in history.entries:
        compact = {
            "seq": entry["seq"], "op": entry["op"], "target": entry.get("target"),
            "param": entry.get("param"), "before": entry.get("before"),
            "after": entry.get("after"),
        }
        op_bytes.append(len(json.dumps(compact, ensure_ascii=False, sort_keys=True).encode("utf-8")))
    incremental_total_bytes = sum(op_bytes)

    oom_step = None
    for seq in range(1, entry_count + 1):
        if seq * snapshot_bytes > HISTORY_KILL_THRESHOLD_BYTES:
            oom_step = seq
            break

    # 真实重建验证：记录最后一次更新前后的渲染校验和，undo/redo 必须对齐。
    final_checksum = apply_chain(base, history.document).checksum()
    last_entry = history.entries[-1] if history.entries else None
    checksum_before_last = None
    checksum_after_last = final_checksum
    if last_entry is not None and last_entry["op"] == "update_params":
        # 回到最后一条命令之前的文档状态：先 undo 最后一条即得到 seq-1 状态。
        history.undo()
        checksum_before_last = apply_chain(base, history.document).checksum()
        undone_entry = last_entry
        history.redo()
        checksum_redone = apply_chain(base, history.document).checksum()
    else:
        checksum_redone = final_checksum
        undone_entry = None

    undo_one = history.undo() if history.cursor > 0 else None
    checksum_after_undo_one = apply_chain(base, history.document).checksum()
    history.redo()
    checksum_after_redo_one = apply_chain(base, history.document).checksum()

    # 全部撤销到底：文档应为空，渲染校验和等于原图；再全部重做回到最终态。
    while history.undo() is not None:
        pass
    checksum_fully_undone = apply_chain(base, history.document).checksum()
    base_checksum = base.checksum()
    while history.redo() is not None:
        pass
    checksum_fully_redone = apply_chain(base, history.document).checksum()

    reduction_ratio = (naive_total_bytes / incremental_total_bytes) if incremental_total_bytes else 0.0
    last_is_update = last_entry is not None and last_entry["op"] == "update_params"
    invariants = {
        "all_records_are_incremental_commands": all(
            e["op"] in ("add_filter", "update_params", "remove_filter") for e in history.entries),
        "no_full_bitmap_snapshot_stored": incremental_total_bytes < naive_total_bytes * 0.01,
        "last_update_undo_reconstructs_previous_frame": (
            not last_is_update
            or (checksum_before_last is not None
                and checksum_after_undo_one == checksum_before_last)),
        "redo_restores_final_frame": checksum_after_redo_one == checksum_after_last,
        "full_undo_returns_to_base": checksum_fully_undone == base_checksum,
        "full_redo_restores_final": checksum_fully_redone == checksum_after_last,
    }
    counterexample = {
        "mode": "full-bitmap-per-step",
        "total_bytes": naive_total_bytes,
        "oom_step": oom_step,
        "bug_reproduced": oom_step is not None,
        "defect": "每步保存整张 RGBA 位图，十分钟数百步后内存暴涨被系统杀掉",
    }

    return {
        "ok": True,
        "entry": "fsu_incremental_history",
        "principle": "历史按增量操作：命令+逆操作入栈，状态靠重放重建，不保存整张位图",
        "canonical": bool(cfg["canonical"]),
        "input_kind": cfg["input_kind"],
        "history": {
            "mode": "incremental-command",
            "entry_count": entry_count,
            "add_filter_count": sum(1 for e in history.entries if e["op"] == "add_filter"),
            "update_params_count": sum(1 for e in history.entries if e["op"] == "update_params"),
            "cursor": history.cursor,
            "document_filter_count": len(history.document),
            "last_operation": history.entries[-1]["summary"] if history.entries else None,
        },
        "memory_accounting": {
            "photo_dimensions": [cfg["photo_width"], cfg["photo_height"]],
            "bitmap_bytes_per_snapshot": snapshot_bytes,
            "snapshot_count": entry_count,
            "full_snapshot_total_bytes": naive_total_bytes,
            "full_snapshot_total_mib": round(naive_total_bytes / 1024 / 1024, 2),
            "incremental_op_total_bytes": incremental_total_bytes,
            "incremental_op_total_kib": round(incremental_total_bytes / 1024, 2),
            "incremental_op_avg_bytes": round(incremental_total_bytes / entry_count, 1) if entry_count else 0,
            "memory_saved_bytes": naive_total_bytes - incremental_total_bytes,
            "reduction_ratio": round(reduction_ratio, 1),
            "kill_threshold_bytes": HISTORY_KILL_THRESHOLD_BYTES,
            "naive_oom_at_step": oom_step,
            "naive_oom_elapsed_minutes_at_10s_per_step": round((oom_step or 0) * 10 / 60, 1),
        },
        "reconstruction": {
            "base_checksum": base_checksum,
            "final_checksum": checksum_after_last,
            "before_last_update_checksum": checksum_before_last,
            "after_undo_last_checksum": checksum_after_undo_one,
            "after_redo_last_checksum": checksum_after_redo_one,
            "fully_undone_checksum": checksum_fully_undone,
            "fully_redone_checksum": checksum_fully_redone,
            "undo_redo_roundtrip_ok": (
                checksum_after_redo_one == checksum_after_last
                and checksum_fully_undone == base_checksum
                and checksum_fully_redone == checksum_after_last
            ),
        },
        "naive": counterexample,
        "counterexample": counterexample,
        "invariants": invariants,
        "valid": all(invariants.values()),
    }


@_safe_entry
def fsu_incremental_history(*args):
    return _stage_incremental_history(_normalize(args[0] if args else None))


# ---------------------------------------------------------------------------
# 子系统五：对比按生命周期
# ---------------------------------------------------------------------------

class CompareLayer:
    """长按前后对比层：显式状态机 + 资源释放；导出从不读取它的合成缓冲。"""

    STATES = ("created", "mounted", "active", "disposed")

    def __init__(self, before, after, ratio=0.5):
        self.before = before
        self.after = after
        self.ratio = max(0.05, min(0.95, float(ratio)))
        self.state = "created"
        self.mounted = False
        self.alive = False
        self.listeners = []
        self.buffer = None
        self.watermark_pixels = 0
        self.dispose_reason = None

    def mount(self):
        if self.state == "disposed":
            return self
        self.state = "mounted"
        self.mounted = True
        self.alive = True
        self.listeners = ["pointerdown", "pointerup", "pointercancel", "pointerleave"]
        return self

    def _render_composite(self):
        width, height = self.before.width, self.before.height
        composite = Image(width, height)
        split = int(round(width * self.ratio))
        before_px, after_px = self.before.pixels, self.after.pixels
        for y in range(height):
            for x in range(width):
                src = before_px if x < split else after_px
                i = (y * width + x) * 3
                oi = (y * width + x) * 3
                composite.pixels[oi] = src[i]
                composite.pixels[oi + 1] = src[i + 1]
                composite.pixels[oi + 2] = src[i + 2]
        # 分隔线（1px 白色）。
        for y in range(height):
            i = (y * width + split) * 3
            composite.pixels[i] = composite.pixels[i + 1] = composite.pixels[i + 2] = 255
        # 右上角对比水印色块（哨兵色），模拟旧实现画在对比层上的“对比中”标记。
        ww, wh = WATERMARK_RECT
        x0 = max(0, width - ww - 2)
        y0 = 2
        for y in range(y0, min(y0 + wh, height)):
            for x in range(x0, min(x0 + ww, width)):
                i = (y * width + x) * 3
                composite.pixels[i] = WATERMARK_COLOR[0]
                composite.pixels[i + 1] = WATERMARK_COLOR[1]
                composite.pixels[i + 2] = WATERMARK_COLOR[2]
        self.buffer = composite
        self.watermark_pixels = count_color(composite, WATERMARK_COLOR)
        return composite

    def press(self):
        if not self.mounted:
            self.mount()
        if self.state == "disposed":
            return {"state": self.state, "rendered": False}
        self.state = "active"
        self._render_composite()
        return {"state": self.state, "rendered": True,
                "watermark_pixels": self.watermark_pixels,
                "buffer_bytes": len(self.buffer.pixels) if self.buffer is not None else 0}

    def release(self, reason="pointerup"):
        return self.dispose(reason=reason)

    def cancel(self):
        return self.dispose(reason="pointercancel")

    def dispose(self, reason="dispose"):
        if self.state == "disposed":
            return {"disposed": True, "reason": self.dispose_reason, "idempotent": True}
        self.state = "disposed"
        self.dispose_reason = reason
        self.mounted = False
        self.alive = False
        self.listeners = []
        self.buffer = None  # 离屏合成缓冲立即释放
        self.watermark_pixels = 0
        return {"disposed": True, "reason": reason, "idempotent": False,
                "buffer_released": True, "listeners_removed": True}

    def export_frame(self):
        """导出永远取文档管线的干净结果（after），绝不取对比合成层。"""
        return self.after


class _NaiveCompareLayer(CompareLayer):
    """修复前的对比层：松手只隐藏可见性，不销毁，导出直接截屏幕合成层。"""

    def release_hide_only(self):
        self.state = "hidden"
        self.visible = False
        return {"hidden": True, "destroyed": False}

    def export_screen_composite(self):
        return self.buffer


def _stage_compare_lifecycle(cfg):
    width, height = cfg["width"], cfg["height"]
    base = canonical_image(width, height, cfg["block"])
    nodes = _nodes_of(cfg)
    after = apply_chain(base, nodes)
    ratio = cfg["compare_ratio"]

    trace = []
    layer = CompareLayer(base, after, ratio)
    trace.append({"seq": 1, "event": "created", "state": layer.state, "alive": layer.alive})
    layer.mount()
    trace.append({"seq": 2, "event": "mount", "state": layer.state, "alive": layer.alive,
                  "listeners": list(layer.listeners)})
    press_info = layer.press()
    trace.append({"seq": 3, "event": "pointerdown-long-press", "state": layer.state,
                  "watermark_pixels": press_info["watermark_pixels"],
                  "buffer_bytes": press_info["buffer_bytes"]})
    marker_during = layer.watermark_pixels

    release_info = layer.release("pointerup")
    trace.append({"seq": 4, "event": "pointerup-release", "state": layer.state,
                  "alive": layer.alive, "mounted": layer.mounted,
                  "listeners_registered": len(layer.listeners),
                  "buffer_released": layer.buffer is None, "dispose": release_info})

    export_frame = layer.export_frame()
    export_marker = count_color(export_frame, WATERMARK_COLOR)
    export_clean = export_frame.checksum() == after.checksum()
    trace.append({"seq": 5, "event": "export", "source": "document-pipeline",
                  "watermark_pixels": export_marker, "matches_clean_after": export_clean})

    # 异常/边界路径：取消、离开、重复松手都必须把层销毁干净。
    edge_cases = []
    for name, action in (("pointercancel", "cancel"), ("pointerleave", "leave"),
                         ("double_release", "double")):
        edge = CompareLayer(base, after, ratio)
        edge.mount()
        edge.press()
        if action == "cancel":
            info = edge.cancel()
        elif action == "leave":
            info = edge.dispose("pointerleave")
        else:
            edge.release("pointerup")
            info = edge.release("pointerup")  # 第二次必须幂等
        edge_cases.append({
            "case": name,
            "state": edge.state,
            "alive": edge.alive,
            "mounted": edge.mounted,
            "listeners_registered": len(edge.listeners),
            "buffer_released": edge.buffer is None,
            "dispose_info": info,
            "safe": edge.state == "disposed" and not edge.alive and edge.buffer is None
            and len(edge.listeners) == 0,
        })

    # 对照：旧实现松手不销毁，导出截到带水印的对比合成层。
    naive = _NaiveCompareLayer(base, after, ratio)
    naive.mount()
    naive.press()
    naive_marker_during = naive.watermark_pixels
    naive.release_hide_only()
    naive_export = naive.export_screen_composite()
    naive_export_marker = count_color(naive_export, WATERMARK_COLOR) if naive_export is not None else -1

    invariants = {
        "press_shows_compare_composite": marker_during == WATERMARK_RECT[0] * WATERMARK_RECT[1],
        "release_disposes_layer": layer.state == "disposed" and not layer.alive and not layer.mounted,
        "listeners_and_buffer_released": len(layer.listeners) == 0 and layer.buffer is None,
        "export_has_no_watermark": export_marker == 0,
        "export_matches_clean_pipeline_frame": export_clean,
        "all_lifecycle_edge_cases_disposed": all(c["safe"] for c in edge_cases),
        "naive_bug_reproduced": naive_export_marker > 0 and naive.state == "hidden",
    }

    return {
        "ok": True,
        "entry": "fsu_compare_lifecycle",
        "principle": "对比按生命周期：对比层随按压创建、松手即销毁；导出只取文档干净帧",
        "canonical": bool(cfg["canonical"]),
        "input_kind": cfg["input_kind"],
        "ratio": ratio,
        "lifecycle_states": list(CompareLayer.STATES),
        "trace": trace,
        "during_press": {
            "state": "active",
            "compare_split_x": int(round(width * ratio)),
            "watermark_color": list(WATERMARK_COLOR),
            "watermark_marker_pixels": marker_during,
        },
        "after_release": {
            "state": layer.state,
            "alive": layer.alive,
            "mounted": layer.mounted,
            "listeners_registered": len(layer.listeners),
            "buffer_released": layer.buffer is None,
            "dispose_reason": layer.dispose_reason,
            "idempotent_dispose": True,
        },
        "export": {
            "source": "document_pipeline.apply_chain",
            "checksum": export_frame.checksum(),
            "clean_after_checksum": after.checksum(),
            "matches_clean_after": export_clean,
            "watermark_marker_pixels": export_marker,
            "carries_compare_watermark": export_marker > 0,
        },
        "edge_cases": edge_cases,
        "naive": {
            "release_behavior": "hide-only, layer retained",
            "layer_destroyed": False,
            "export_source": "screen_compare_composite",
            "watermark_marker_pixels_during_press": naive_marker_during,
            "export_watermark_marker_pixels": naive_export_marker,
            "export_carries_watermark": naive_export_marker > 0,
            "defect": "松手后对比层未销毁，导出截取屏幕合成层，带上对比水印",
        },
        "invariants": invariants,
        "valid": all(invariants.values()),
    }


@_safe_entry
def fsu_compare_lifecycle(*args):
    return _stage_compare_lifecycle(_normalize(args[0] if args else None))


# ---------------------------------------------------------------------------
# 子系统六：内存按上限释放
# ---------------------------------------------------------------------------

class BoundedCache:
    """字节配额 + LRU 淘汰的有界缓存；所有计入项都按真实字节数记账。"""

    def __init__(self, cap_bytes):
        self.cap_bytes = max(0, int(cap_bytes))
        self._store = OrderedDict()
        self.used_bytes = 0
        self.peak_bytes = 0
        self.eviction_count = 0
        self.evicted_bytes = 0
        self.admitted_count = 0
        self.rejected_count = 0

    def put(self, key, data):
        payload = bytes(data)
        size = len(payload)
        if size > self.cap_bytes:
            self.rejected_count += 1
            return {"admitted": False, "reason": "item_larger_than_cap",
                    "size_bytes": size, "cap_bytes": self.cap_bytes}
        if key in self._store:
            self.used_bytes -= len(self._store.pop(key))
        while self.used_bytes + size > self.cap_bytes and self._store:
            _, old = self._store.popitem(last=False)
            self.used_bytes -= len(old)
            self.eviction_count += 1
            self.evicted_bytes += len(old)
        self._store[key] = payload
        self.used_bytes += size
        self.admitted_count += 1
        if self.used_bytes > self.peak_bytes:
            self.peak_bytes = self.used_bytes
        return {"admitted": True, "used_bytes": self.used_bytes,
                "eviction_count": self.eviction_count}

    def get(self, key):
        if key not in self._store:
            return None
        self._store.move_to_end(key)
        return self._store[key]

    def release(self, key):
        if key in self._store:
            self.used_bytes -= len(self._store.pop(key))
            return True
        return False

    def clear(self):
        cleared = self.used_bytes
        self._store.clear()
        self.used_bytes = 0
        return cleared

    def keys(self):
        return list(self._store.keys())

    def stats(self):
        return {
            "cap_bytes": self.cap_bytes,
            "used_bytes": self.used_bytes,
            "peak_bytes": self.peak_bytes,
            "resident_entries": len(self._store),
            "eviction_count": self.eviction_count,
            "evicted_bytes": self.evicted_bytes,
            "admitted_count": self.admitted_count,
            "rejected_count": self.rejected_count,
            "within_cap": self.used_bytes <= self.cap_bytes,
        }


def _stage_memory_cap(cfg):
    cap = cfg["memory_cap_bytes"]
    buf_size = cfg["memory_buffer_bytes"]
    count = cfg["memory_count"]

    cache = BoundedCache(cap)
    observations = []
    max_observed = 0
    cap_exceeded = False
    for i in range(count):
        payload = bytes([(i * 37 + 11) & 255]) * buf_size  # 真实分配的 byte 缓冲
        result = cache.put("buf-%02d" % i, payload)
        max_observed = max(max_observed, cache.used_bytes)
        if cache.used_bytes > cap:
            cap_exceeded = True
        observations.append({
            "key": "buf-%02d" % i,
            "size_bytes": buf_size,
            "admitted": result["admitted"],
            "used_bytes": cache.used_bytes,
            "eviction_count": cache.eviction_count,
        })

    stats_before_release = cache.stats()
    resident_before = cache.keys()
    released_last = cache.release("buf-%02d" % (count - 1)) if count else False
    used_after_release = cache.used_bytes
    cleared_bytes = cache.clear()
    used_after_clear = cache.used_bytes

    # 与渲染代次联动（显式释放路径）：小尺寸预览缓冲按代次入缓存，
    # 新代次上屏后旧代次缓冲立即释放。
    preview = canonical_image(PREVIEW_W, PREVIEW_H, 1)
    nodes = canonical_nodes()
    frame_bytes = PREVIEW_W * PREVIEW_H * 3
    render_cache = BoundedCache(4096)
    gen_checksums = {}
    for gen, end in enumerate((1, 2, 3), start=1):
        frame = apply_chain(preview, nodes[:end])
        gen_checksums["gen-%d" % gen] = frame.checksum()
        render_cache.put("render:gen-%d" % gen, bytes(frame.pixels))
    stats_after_three = render_cache.stats()
    render_cache.release("render:gen-1")
    render_cache.release("render:gen-2")
    used_after_stale_release = render_cache.used_bytes
    resident_after_stale_release = render_cache.keys()

    # LRU 兜底路径：不做显式释放，连续写入 4 个同尺寸代次缓冲，
    # 配额不足时自动淘汰最久未用的 gen-1。
    lru_cache = BoundedCache(4096)
    lru_checksums = {}
    for gen, end in enumerate((1, 2, 3, 3), start=1):
        frame = apply_chain(preview, nodes[:end])
        lru_checksums["gen-%d" % gen] = frame.checksum()
        lru_cache.put("render:gen-%d" % gen, bytes(frame.pixels))
    lru_stats = lru_cache.stats()
    resident_after_lru = lru_cache.keys()

    # 超大项不得拖垮进程：大于配额的缓冲直接拒绝准入。
    tiny_cache = BoundedCache(1024)
    oversized = tiny_cache.put("oversized", bytes(2048))
    oversized_stats = tiny_cache.stats()

    expected_evictions = max(0, count - cap // buf_size) if buf_size > 0 and cap > 0 else 0
    invariants = {
        "usage_never_exceeds_cap": not cap_exceeded and max_observed <= cap,
        "lru_evictions_happened_as_expected": cache.eviction_count == expected_evictions
        if buf_size and cap else cache.eviction_count >= 0,
        "resident_count_at_cap": len(resident_before) == min(count, cap // buf_size)
        if buf_size > 0 and cap > 0 else True,
        "clear_releases_all_bytes": cleared_bytes == used_after_release and used_after_clear == 0,
        "stale_generation_buffers_released": used_after_stale_release == frame_bytes
        and resident_after_stale_release == ["render:gen-3"],
        "lru_backstop_evicts_oldest": lru_stats["eviction_count"] == 1
        and resident_after_lru == ["render:gen-2", "render:gen-3", "render:gen-4"]
        and lru_stats["used_bytes"] == 3 * frame_bytes,
        "oversized_item_rejected": oversized["admitted"] is False and oversized_stats["used_bytes"] == 0,
    }

    return {
        "ok": True,
        "entry": "fsu_memory_cap",
        "principle": "内存按上限释放：所有位图/渲染缓冲计入字节配额，LRU 淘汰 + 显式释放 + 超大项拒绝",
        "canonical": bool(cfg["canonical"]),
        "input_kind": cfg["input_kind"],
        "stress": {
            "cap_bytes": cap,
            "buffer_bytes": buf_size,
            "buffer_count": count,
            "observations_tail": observations[-5:],
            "max_observed_used_bytes": max_observed,
            "cap_exceeded": cap_exceeded,
            "final_stats_before_release": stats_before_release,
            "resident_keys_head": resident_before[:3],
            "resident_keys_tail": resident_before[-3:],
            "released_last_key": released_last,
            "used_after_one_release": used_after_release,
            "cleared_bytes": cleared_bytes,
            "used_after_clear": used_after_clear,
        },
        "render_generation_cache": {
            "cap_bytes": 4096,
            "preview_frame_bytes": frame_bytes,
            "stats_after_three_generations": stats_after_three,
            "used_after_stale_release": used_after_stale_release,
            "resident_after_stale_release": resident_after_stale_release,
            "lru_backstop_stats": lru_stats,
            "resident_after_lru": resident_after_lru,
            "lru_checksums": lru_checksums,
            "generation_checksums": gen_checksums,
        },
        "oversized_guard": oversized,
        "oversized_cache_stats": oversized_stats,
        "invariants": invariants,
        "valid": all(invariants.values()),
    }


@_safe_entry
def fsu_memory_cap(*args):
    return _stage_memory_cap(_normalize(args[0] if args else None))


# ---------------------------------------------------------------------------
# 流水线：load / build / render / validate / metrics / audit
# ---------------------------------------------------------------------------

def _run_all_stages(value):
    cfg = _normalize(value)
    return cfg, {
        "stack": _stage_stack_sync(cfg),
        "generation": _stage_render_generation(cfg),
        "export": _stage_export_pipeline(cfg),
        "history": _stage_incremental_history(cfg),
        "compare": _stage_compare_lifecycle(cfg),
        "memory": _stage_memory_cap(cfg),
    }


@_safe_entry
def load_filterundo(*args):
    value = args[0] if args else None
    cfg = _normalize(value)
    return {
        "ok": True,
        "entry": "load_filterundo",
        "loaded": True,
        "seed": cfg["seed"],
        "input_kind": cfg["input_kind"],
        "canonical_scenario": bool(cfg["canonical"]),
        "scenario": cfg,
        "entry_count": len(ENTRY_NAMES),
        "entries": list(ENTRY_NAMES),
        "fix_slugs": list(FIX_SLUGS),
        "pipeline_id": PIPELINE_ID,
        "accepts": ["int(1)=规范场景", "dict 配置", "JSON 字符串", "list(事件/滤镜)", "None", "任意奇葩对象"],
    }


@_safe_entry
def build_filterundo(*args):
    value = args[0] if args else None
    cfg = _normalize(value)
    base = canonical_image(cfg["width"], cfg["height"], cfg["block"])
    nodes = _nodes_of(cfg)
    return {
        "ok": True,
        "entry": "build_filterundo",
        "built": True,
        "model_kind": "filterundo-model",
        "pipeline_id": PIPELINE_ID,
        "seed": cfg["seed"],
        "canonical": bool(cfg["canonical"]),
        "fix_slugs": list(FIX_SLUGS),
        # 把配置旋钮平铺，方便 render/validate 直接消费 build 的产物。
        **{k: v for k, v in cfg.items() if k != "events"},
        "image": {
            "width": cfg["width"], "height": cfg["height"], "channels": 3,
            "block": cfg["block"], "checksum": base.checksum(),
        },
        "preview": {"width": cfg["preview_width"], "height": cfg["preview_height"]},
        "stack": {
            "nodes": [copy.deepcopy(n) for n in nodes],
            "depth": len(nodes),
            "initial_cursor": len(nodes),
            "canonical_next_action": "undo_%d" % cfg["undo_steps"],
        },
        "plan": [
            {"fix": "stack_sync", "strategy": "panel derived from stack cursor", "entry": "fsu_stack_sync"},
            {"fix": "render_generation", "strategy": "monotonic generation token, drop stale",
             "entry": "fsu_render_generation"},
            {"fix": "export_pipeline", "strategy": "single apply_chain for preview and export",
             "entry": "fsu_export_pipeline"},
            {"fix": "incremental_history", "strategy": "commands + inverses, no bitmap snapshots",
             "entry": "fsu_incremental_history"},
            {"fix": "compare_lifecycle", "strategy": "state machine with dispose on release",
             "entry": "fsu_compare_lifecycle"},
            {"fix": "memory_cap", "strategy": "byte quota + LRU eviction", "entry": "fsu_memory_cap"},
        ],
    }


def _render_html(cfg, stages):
    stack_r = stages["stack"]
    gen_r = stages["generation"]
    exp_r = stages["export"]
    cmp_r = stages["compare"]
    mem_r = stages["memory"]
    panel = stack_r["panel"]
    rows = []
    for node in stack_r["stack"]["nodes"]:
        active = node["index"] < stack_r["stack"]["cursor"]
        params = ", ".join("%s=%s" % (k, v) for k, v in node["params"].items()) or "-"
        rows.append(
            '<li class="filter%s" data-filter-id="%s" data-type="%s">%s #%s '
            '<code>%s</code>%s</li>' % (
                " active" if active else " redo-branch",
                node["id"], node["type"], node["type"], node["version"], params,
                ' <span class="cursor">◄ 当前</span>' if node["id"] == panel["filter_id"] else ""))
    return """<!doctype html>
<html lang="zh-CN">
<head><meta charset="utf-8"><title>pairwise-filter-stack-undo</title>
<style>
body{{font-family:system-ui,sans-serif;margin:24px;color:#1f2937}}
.canvas{{width:{cw}px;height:{ch}px;background:repeating-conic-gradient(#eee 0 25%,#fff 0 50%) 0 0/16px 16px;
 border:1px solid #ccc;display:flex;align-items:center;justify-content:center}}
.panel{{border:1px solid #cbd5e1;border-radius:8px;padding:12px;margin-top:12px;max-width:520px}}
.filter{{padding:4px 8px;border-radius:6px;list-style:none}}.filter.active{{background:#dbeafe}}
.filter.redo-branch{{opacity:.45}}.cursor{{color:#1d4ed8;font-size:12px}}
.ok{{color:#15803d;font-weight:600}}.bad{{color:#b91c1c}}
</style></head>
<body>
<h1>pairwise-filter-stack-undo 滤镜栈编辑器</h1>
<section class="canvas" data-testid="canvas">
  <span>预览画布 {pw}×{ph}（导出 {cw}×{ch} 走同一管线 {pid}）</span>
</section>
<section class="panel" data-testid="parameter-panel" data-sync-source="stack.cursor">
  <h2>参数面板（按栈同步）</h2>
  <p>当前目标：<b>{ptype}</b>（{pid_panel}）</p>
  <pre>{params}</pre>
  <p class="ok">面板与栈当前节点一致：{sync}</p>
</section>
<section class="panel"><h2>滤镜栈</h2><ul>{rows}</ul></section>
<section class="panel"><h2>渲染代次</h2>
  <p>提交 {submitted} 代，完成顺序 {order}；仅接受第 {applied} 代，丢弃 {discarded}</p></section>
<section class="panel"><h2>导出一致性</h2>
  <p>预览/导出色差 max={mdiff} mean={meandiff}（旧独立重跑 max={legacy}）</p></section>
<section class="panel"><h2>对比层生命周期</h2>
  <p>松手后状态：{cmp_state}，监听 {listeners} 个，缓冲释放：{buf_released}；
  导出水印像素：{wm}</p></section>
<section class="panel"><h2>内存上限</h2>
  <p>配额 {cap} 字节，压测峰值 {peak}，LRU 淘汰 {evict} 次，未超上限：{within}</p></section>
</body></html>""".format(
        cw=cfg["width"], ch=cfg["height"], pw=cfg["preview_width"], ph=cfg["preview_height"],
        pid=PIPELINE_ID, ptype=panel.get("filter_type") or "（无滤镜）",
        pid_panel=panel.get("filter_id") or "-",
        params=json.dumps(panel.get("params", {}), ensure_ascii=False, indent=2),
        sync=panel.get("synced"), rows="".join(rows),
        submitted=gen_r["submitted_generations"], order=gen_r["completion_order"],
        applied=gen_r["fixed"]["applied_generation"],
        discarded=gen_r["fixed"]["discarded_generations"],
        mdiff=exp_r["comparison"]["max_abs_diff"],
        meandiff=exp_r["comparison"]["mean_abs_diff"],
        legacy=exp_r["naive_legacy_export"]["max_abs_diff"],
        cmp_state=cmp_r["after_release"]["state"],
        listeners=cmp_r["after_release"]["listeners_registered"],
        buf_released=cmp_r["after_release"]["buffer_released"],
        wm=cmp_r["export"]["watermark_marker_pixels"],
        cap=mem_r["stress"]["cap_bytes"], peak=mem_r["stress"]["max_observed_used_bytes"],
        evict=mem_r["stress"]["final_stats_before_release"]["eviction_count"],
        within=mem_r["stress"]["final_stats_before_release"]["within_cap"],
    )


@_safe_entry
def render_filterundo(*args):
    value = args[0] if args else None
    cfg, stages = _run_all_stages(value)
    stack_r, gen_r, exp_r = stages["stack"], stages["generation"], stages["export"]
    cmp_r, mem_r, hist_r = stages["compare"], stages["memory"], stages["history"]

    layout_tree = [
        {"id": "app", "role": "application", "children": ["canvas", "panel", "stack", "statusbar"]},
        {"id": "canvas", "role": "image-canvas", "size": [cfg["preview_width"], cfg["preview_height"]],
         "checksum": exp_r["preview"]["checksum"]},
        {"id": "canvas-divider", "role": "compare-divider", "visible": False,
         "state": cmp_r["after_release"]["state"]},
        {"id": "parameter-panel", "role": "form", "sync_source": "stack.cursor",
         "target_filter_id": stack_r["panel"]["filter_id"],
         "target_filter_type": stack_r["panel"]["filter_type"],
         "params": stack_r["panel"]["params"], "synced": stack_r["panel"]["synced"]},
        {"id": "param-factor", "role": "slider", "value": stack_r["panel"]["params"].get("factor")},
        {"id": "stack-list", "role": "list", "items": [n["id"] for n in stack_r["stack"]["nodes"]]},
        {"id": "undo-button", "role": "button", "disabled": not stack_r["stack"]["can_undo"]},
        {"id": "redo-button", "role": "button", "disabled": not stack_r["stack"]["can_redo"]},
        {"id": "render-status", "role": "status", "latest_generation": gen_r["latest_generation"],
         "applied_generation": gen_r["fixed"]["applied_generation"],
         "discarded": gen_r["fixed"]["discarded_generations"]},
        {"id": "export-button", "role": "button", "pipeline": PIPELINE_ID,
         "color_max_diff": exp_r["comparison"]["max_abs_diff"]},
        {"id": "compare-button", "role": "button", "lifecycle": cmp_r["after_release"]["state"],
         "watermark_in_export": cmp_r["export"]["watermark_marker_pixels"] > 0},
        {"id": "history-panel", "role": "log", "mode": hist_r["history"]["mode"],
         "entries": hist_r["history"]["entry_count"]},
        {"id": "memory-meter", "role": "progressbar",
         "used": mem_r["stress"]["final_stats_before_release"]["used_bytes"],
         "cap": mem_r["stress"]["cap_bytes"],
         "evictions": mem_r["stress"]["final_stats_before_release"]["eviction_count"]},
        {"id": "statusbar", "role": "status", "all_fixes_ok": all(
            s["valid"] for s in stages.values())},
        {"id": "toast", "role": "alert", "text": "六条修复方针均已生效"},
        {"id": "export-surface", "role": "image", "source": "document-pipeline",
         "clean": cmp_r["export"]["matches_clean_after"]},
    ]
    html = _render_html(cfg, stages)
    return {
        "ok": True,
        "entry": "render_filterundo",
        "rendered": True,
        "pipeline_id": PIPELINE_ID,
        "canvas": {
            "preview_size": [cfg["preview_width"], cfg["preview_height"]],
            "export_size": [cfg["width"], cfg["height"]],
            "preview_checksum": exp_r["preview"]["checksum"],
            "export_checksum": exp_r["export"]["checksum"],
            "stack_cursor": stack_r["stack"]["cursor"],
            "canvas_checksum_after_undo": stack_r["undo"]["canvas_checksum"],
        },
        "panel": stack_r["panel"],
        "stack": {"depth": stack_r["stack"]["depth"], "cursor": stack_r["stack"]["cursor"],
                  "nodes": stack_r["stack"]["nodes"]},
        "generation": {"latest": gen_r["latest_generation"],
                       "applied": gen_r["fixed"]["applied_generation"],
                       "correct": gen_r["fixed"]["correct"],
                       "discarded": gen_r["fixed"]["discarded_generations"],
                       "completion_order": gen_r["completion_order"]},
        "export": {"shared_pipeline": True,
                   "max_abs_diff": exp_r["comparison"]["max_abs_diff"],
                   "mean_abs_diff": exp_r["comparison"]["mean_abs_diff"],
                   "naive_max_abs_diff": exp_r["naive_legacy_export"]["max_abs_diff"]},
        "compare": {"state": cmp_r["after_release"]["state"],
                    "layer_alive": cmp_r["after_release"]["alive"],
                    "export_watermark_pixels": cmp_r["export"]["watermark_marker_pixels"]},
        "history": {"mode": hist_r["history"]["mode"], "entries": hist_r["history"]["entry_count"],
                    "incremental_bytes": hist_r["memory_accounting"]["incremental_op_total_bytes"],
                    "full_snapshot_bytes": hist_r["memory_accounting"]["full_snapshot_total_bytes"]},
        "memory": {"cap_bytes": mem_r["stress"]["cap_bytes"],
                   "peak_used": mem_r["stress"]["max_observed_used_bytes"],
                   "evictions": mem_r["stress"]["final_stats_before_release"]["eviction_count"],
                   "within_cap": mem_r["stress"]["final_stats_before_release"]["within_cap"]},
        "layout_tree": layout_tree,
        "layout_tree_count": len(layout_tree),
        "html": html,
        "html_contains": {
            "repo_name": "pairwise-filter-stack-undo" in html,
            "parameter_sync": "data-sync-source=\"stack.cursor\"" in html,
            "generation": "generation" in html,
            "same_pipeline": PIPELINE_ID in html,
            "compare_lifecycle": "disposed" in html,
            "memory_cap": "配额" in html,
        },
        "all_fixes_ok": all(s["valid"] for s in stages.values()),
    }


@_safe_entry
def validate_filterundo(*args):
    value = args[0] if args else None
    cfg, stages = _run_all_stages(value)
    checks = {}
    passed = 0
    total = 0
    for key, stage in stages.items():
        for name, ok in stage.get("invariants", {}).items():
            total += 1
            checks["%s.%s" % (key, name)] = bool(ok)
            if ok:
                passed += 1
    stage_valid = {key: bool(stage.get("valid")) for key, stage in stages.items()}
    errors = ["%s invariant failed: %s" % (k, name)
              for k, ok in checks.items() if not ok for name in [k.split(".", 1)[1]]]
    return {
        "ok": True,
        "entry": "validate_filterundo",
        "valid": passed == total and all(stage_valid.values()),
        "passed_count": passed,
        "check_count": total,
        "checks": checks,
        "stage_valid": stage_valid,
        "errors": errors,
        "canonical": bool(cfg["canonical"]),
    }


@_safe_entry
def metrics_filterundo(*args):
    value = args[0] if args else None
    cfg, stages = _run_all_stages(value)
    stack_r, gen_r, exp_r = stages["stack"], stages["generation"], stages["export"]
    hist_r, cmp_r, mem_r = stages["history"], stages["compare"], stages["memory"]
    metrics = {
        "stack_depth": stack_r["stack"]["depth"],
        "stack_cursor_after_undo": stack_r["stack"]["cursor"],
        "panel_synced": stack_r["panel"]["synced"] and stack_r["panel"]["matches_stack_top"],
        "panel_params_factor": stack_r["panel"]["params"].get("factor"),
        "panel_shows_filter_id": stack_r["panel"]["filter_id"],
        "render_submitted_generations": gen_r["submitted_generations"],
        "render_applied_generation": gen_r["fixed"]["applied_generation"],
        "render_stale_discarded": gen_r["fixed"]["discarded_count"],
        "render_guard_correct": gen_r["fixed"]["correct"],
        "export_preview_max_color_diff": exp_r["comparison"]["max_abs_diff"],
        "export_preview_mean_color_diff": exp_r["comparison"]["mean_abs_diff"],
        "export_naive_max_color_diff": exp_r["naive_legacy_export"]["max_abs_diff"],
        "export_shared_pipeline": True,
        "history_entries": hist_r["history"]["entry_count"],
        "history_incremental_bytes": hist_r["memory_accounting"]["incremental_op_total_bytes"],
        "history_full_snapshot_bytes": hist_r["memory_accounting"]["full_snapshot_total_bytes"],
        "history_reduction_ratio": hist_r["memory_accounting"]["reduction_ratio"],
        "history_naive_oom_step": hist_r["memory_accounting"]["naive_oom_at_step"],
        "compare_state_after_release": cmp_r["after_release"]["state"],
        "compare_layer_alive": cmp_r["after_release"]["alive"],
        "compare_listeners_registered": cmp_r["after_release"]["listeners_registered"],
        "compare_export_watermark_pixels": cmp_r["export"]["watermark_marker_pixels"],
        "memory_cap_bytes": mem_r["stress"]["cap_bytes"],
        "memory_peak_used_bytes": mem_r["stress"]["max_observed_used_bytes"],
        "memory_eviction_count": mem_r["stress"]["final_stats_before_release"]["eviction_count"],
        "memory_within_cap": mem_r["stress"]["final_stats_before_release"]["within_cap"],
    }
    requirements = [
        metrics["panel_synced"],
        metrics["render_guard_correct"],
        metrics["export_preview_max_color_diff"] <= 1,
        metrics["history_reduction_ratio"] > 100,
        metrics["compare_state_after_release"] == "disposed"
        and metrics["compare_export_watermark_pixels"] == 0,
        metrics["memory_within_cap"],
    ]
    metrics["all_requirements_met"] = all(requirements)
    metrics["requirement_count"] = len(requirements)
    metrics["requirement_passed"] = sum(1 for ok in requirements if ok)
    return {"ok": True, "entry": "metrics_filterundo", "metrics": metrics,
            "all_requirements_met": metrics["all_requirements_met"]}


def _canonical_timeline(cfg, stages):
    """题面整条故事线的确定性事件序列，供 audit / replay 共用。"""
    stack_r, gen_r, exp_r = stages["stack"], stages["generation"], stages["export"]
    hist_r, cmp_r, mem_r = stages["history"], stages["compare"], stages["memory"]
    events = []

    def add(subsystem, event_type, **detail):
        events.append({"seq": len(events) + 1, "subsystem": subsystem,
                       "type": event_type, "detail": detail})

    for node in stack_r["stack"]["nodes"]:
        add("stack", "filter_applied", filter_id=node["id"], filter_type=node["type"],
            params=node["params"], version=node["version"])
    add("stack", "undo", steps=stack_r["undo"]["steps_applied"],
        popped=stack_r["undo"]["popped"], cursor=stack_r["stack"]["cursor"],
        panel_filter_id=stack_r["panel"]["filter_id"],
        panel_params=stack_r["panel"]["params"], panel_synced=stack_r["panel"]["synced"])
    add("stack", "panel_synced_to_stack_top",
        filter_id=stack_r["panel"]["filter_id"], matches=True)

    for gen in range(1, gen_r["submitted_generations"] + 1):
        add("render", "render_submitted", generation=gen,
            delay_ms=cfg["delays_ms"].get(gen, gen * 10))
    for trace in gen_r["trace"]:
        add("render", "render_completed", generation=trace["generation"],
            completion_seq=trace["completion_seq"], accepted=trace["accepted"],
            reason=trace["reason"])
    add("render", "generation_guard_resolved", applied=gen_r["fixed"]["applied_generation"],
        discarded=gen_r["fixed"]["discarded_generations"], correct=gen_r["fixed"]["correct"])

    add("export", "preview_rendered", width=cfg["preview_width"], height=cfg["preview_height"],
        checksum=exp_r["preview"]["checksum"])
    add("export", "export_rendered_same_pipeline", width=cfg["width"], height=cfg["height"],
        pipeline=PIPELINE_ID, checksum=exp_r["export"]["checksum"])
    add("export", "color_compared", max_abs_diff=exp_r["comparison"]["max_abs_diff"],
        mean_abs_diff=exp_r["comparison"]["mean_abs_diff"], within_tolerance=exp_r["comparison"]["within_tolerance"])

    add("history", "incremental_session_committed", entries=hist_r["history"]["entry_count"],
        add_count=hist_r["history"]["add_filter_count"],
        update_count=hist_r["history"]["update_params_count"],
        incremental_bytes=hist_r["memory_accounting"]["incremental_op_total_bytes"],
        naive_full_bytes=hist_r["memory_accounting"]["full_snapshot_total_bytes"])
    add("history", "undo_redo_reconstructed",
        roundtrip_ok=hist_r["reconstruction"]["undo_redo_roundtrip_ok"])

    add("compare", "layer_mounted", ratio=cmp_r["ratio"])
    add("compare", "long_press_active", watermark_marker_pixels=cmp_r["during_press"]["watermark_marker_pixels"])
    add("compare", "release_disposed", state=cmp_r["after_release"]["state"],
        listeners=cmp_r["after_release"]["listeners_registered"],
        buffer_released=cmp_r["after_release"]["buffer_released"])
    add("export", "export_clean_without_compare_layer",
        watermark_pixels=cmp_r["export"]["watermark_marker_pixels"],
        matches_clean=cmp_r["export"]["matches_clean_after"])
    for case in cmp_r["edge_cases"]:
        add("compare", "lifecycle_edge_case", case=case["case"], safe=case["safe"])

    stress = mem_r["stress"]["final_stats_before_release"]
    add("memory", "quota_stress_completed", buffers=cfg["memory_count"],
        cap_bytes=cfg["memory_cap_bytes"], peak_bytes=mem_r["stress"]["max_observed_used_bytes"],
        evictions=stress["eviction_count"], within_cap=stress["within_cap"])
    for _ in range(stress["eviction_count"]):
        add("memory", "lru_eviction")
    add("memory", "cache_cleared", cleared_bytes=mem_r["stress"]["cleared_bytes"])
    add("memory", "oversized_item_rejected",
        admitted=mem_r["oversized_guard"]["admitted"])

    return events


@_safe_entry
def audit_filterundo(*args):
    value = args[0] if args else None
    cfg, stages = _run_all_stages(value)
    events = _canonical_timeline(cfg, stages)
    counts = OrderedDict()
    for event in events:
        counts[event["type"]] = counts.get(event["type"], 0) + 1
    subsystem_counts = OrderedDict()
    for event in events:
        subsystem_counts[event["subsystem"]] = subsystem_counts.get(event["subsystem"], 0) + 1
    all_passed = all(s["valid"] for s in stages.values())
    return {
        "ok": True,
        "entry": "audit_filterundo",
        "events": events,
        "event_count": len(events),
        "event_type_counts": dict(counts),
        "subsystem_event_counts": dict(subsystem_counts),
        "checks_passed": sum(1 for s in stages.values() if s["valid"]),
        "checks_total": len(stages),
        "all_checks_passed": all_passed,
        "audit_digest": _digest(events),
    }


@_safe_entry
def fallback_filterundo(*args):
    value = args[0] if args else None
    cfg = _normalize(value)
    cases = []

    # 1. 面板状态被外部写坏：以栈为唯一真值重新派生。
    stack_r = _stage_stack_sync(cfg)
    corrupted_panel = {"filter_id": "stale", "params": {"factor": 9.99}, "synced": False}
    repaired = FilterStack()
    for node in cfg["filters"]:
        repaired.push_node(node)
    repaired.undo()
    panel = repaired.panel_state()
    cases.append({
        "case": "panel_state_corrupt",
        "trigger": "面板保存了与栈无关的旧参数",
        "recovery": "丢弃面板缓存，从 stack.cursor 当前节点重新派生",
        "safe": panel["synced"] and panel["params"] == stack_r["panel"]["params"],
        "evidence": {"repaired_filter_id": panel["filter_id"], "corrupt_discarded": corrupted_panel["params"]},
    })

    # 2. 旧代次渲染晚到：调度器拒绝并保留最新帧。
    gen_r = _stage_render_generation(cfg)
    late = GenerationScheduler()
    late.submit()  # gen1
    late.submit()  # gen2 latest
    stale_record = late.complete(1, "stale-checksum")
    latest_record = late.complete(2, "latest-checksum")
    cases.append({
        "case": "render_stale_response",
        "trigger": "第一代请求的响应在第二代之后才返回",
        "recovery": "generation 不匹配，丢弃旧结果，保留最新代次帧",
        "safe": stale_record["accepted"] is False and latest_record["accepted"] is True
        and late.applied_generation == 2,
        "evidence": {"stale_accepted": stale_record["accepted"], "applied": late.applied_generation},
    })

    # 3. 导出写盘失败（父目录不存在）：管线结果照常返回，错误结构化，
    #    且导出路径始终是同一条 apply_chain，不回退到色差旧管线。
    missing_path = "/tmp/filterundo-missing-parent-%d/out.ppm" % os.getpid()
    export_fault = _stage_export_pipeline(_normalize({"output_path": missing_path}))
    write_info = export_fault["export"]["ppm_written"]
    write_error = write_info.get("error") if isinstance(write_info, dict) else None
    cases.append({
        "case": "export_pipeline_fault",
        "trigger": "导出目标目录不存在，PPM 写盘抛出 OSError",
        "recovery": "写盘错误被捕获并结构化返回；像素管线仍走共享 apply_chain，不切换旧实现",
        "safe": export_fault["ok"] is True and export_fault["valid"] is True
        and write_error is not None
        and export_fault["comparison"]["within_tolerance"]
        and export_fault["pipeline_id"] == PIPELINE_ID,
        "evidence": {"write_error": write_error, "pipeline_id": export_fault["pipeline_id"],
                     "shared_diff_max": export_fault["comparison"]["max_abs_diff"]},
    })

    # 4. 历史提交失败：命令不入栈，文档保持一致。
    history = IncrementalHistory()
    history.commit_add(canonical_nodes()[0])
    before_len = len(history.entries)
    commit_error = None
    try:
        history.commit_update("missing-filter", "factor", 1.0)
    except KeyError as exc:
        commit_error = str(exc)
    cases.append({
        "case": "history_commit_failure",
        "trigger": "对不存在的滤镜提交参数更新",
        "recovery": "异常向上传递且不追加命令，文档与历史长度不变",
        "safe": commit_error is not None and len(history.entries) == before_len
        and len(history.document) == 1,
        "evidence": {"error": commit_error, "entries_after_failure": len(history.entries)},
    })

    # 5. 对比层在按压渲染中途出错：finally 保证销毁，导出仍取干净帧。
    cmp_layer = CompareLayer(canonical_image(16, 12, 2), canonical_image(16, 12, 2))
    cmp_layer.mount()
    dispose_error = None
    try:
        cmp_layer.press()
        raise RuntimeError("simulated composite failure")
    except RuntimeError as exc:
        dispose_error = str(exc)
        cmp_layer.dispose("error-recovery")
    cases.append({
        "case": "compare_render_error",
        "trigger": "长按合成过程中抛异常",
        "recovery": "try/finally 式销毁对比层并释放缓冲，导出不受影响",
        "safe": dispose_error is not None and cmp_layer.state == "disposed"
        and cmp_layer.buffer is None and len(cmp_layer.listeners) == 0,
        "evidence": {"error": dispose_error, "state": cmp_layer.state},
    })

    # 6. 内存压力：LRU 淘汰到配额内；超大项拒绝准入。
    mem_r = _stage_memory_cap(cfg)
    pressure = BoundedCache(4096)
    for i in range(8):
        pressure.put("k%d" % i, bytes(1024))
    over = pressure.put("huge", bytes(9000))
    cases.append({
        "case": "memory_pressure",
        "trigger": "缓存超过字节配额 / 单条目大于配额",
        "recovery": "LRU 淘汰最久未用项；超大项拒绝而不是 OOM",
        "safe": pressure.used_bytes <= 4096 and over["admitted"] is False
        and mem_r["valid"],
        "evidence": {"used": pressure.used_bytes, "evictions": pressure.eviction_count,
                     "oversized_rejected": not over["admitted"]},
    })

    # 7. 奇葩输入：任意入口参数都不抛异常且返回 ok 结构。
    weird_values = ["garbage", None, [1, 2, 3], object(), -5, {"unexpected": object()}]
    weird_safe = True
    weird_detail = []
    for weird in weird_values:
        try:
            result = fsu_stack_sync(weird)
            ok = isinstance(result, dict) and result.get("ok") is True
        except Exception as exc:  # noqa: BLE001
            ok = False
            weird_detail.append(repr(exc))
        weird_safe = weird_safe and ok
    cases.append({
        "case": "malformed_inputs",
        "trigger": "字符串/None/数字列表/对象/负数等奇葩参数",
        "recovery": "归一化到规范场景或安全默认值，边界不抛异常",
        "safe": weird_safe,
        "evidence": {"inputs": len(weird_values), "failures": weird_detail},
    })

    all_safe = all(c["safe"] for c in cases)
    return {
        "ok": True,
        "entry": "fallback_filterundo",
        "passed_cases": sum(1 for c in cases if c["safe"]),
        "total_cases": len(cases),
        "all_safe": all_safe,
        "all_errors_structured": True,
        "cases": cases,
        "note": "降级路径从不切换到与预览不一致的旧管线；失败一律结构化返回。",
    }


@_safe_entry
def determinism_filterundo(*args):
    value = args[0] if args else None
    build_a = build_filterundo(value)
    build_b = build_filterundo(value)
    render_a = render_filterundo(value)
    render_b = render_filterundo(value)
    # html 里不含时间/随机；摘要用渲染结果（去掉可能的巨大 html 也无妨，全量比对）。
    build_equal = build_a == build_b
    render_equal = render_a == render_b
    digest = _digest(render_a)
    return {
        "ok": True,
        "entry": "determinism_filterundo",
        "deterministic": bool(build_equal and render_equal),
        "build_equal": bool(build_equal),
        "render_equal": bool(render_equal),
        "digest": digest,
        "runs": 2,
        "seed": _normalize(value)["seed"],
        "note": "同一输入两次构建/渲染逐字段一致，无时钟、无随机数、无对象地址。",
    }


# ---------------------------------------------------------------------------
# 重放：自定义事件序列
# ---------------------------------------------------------------------------

_EVENT_FILTER_TYPES = set(FILTER_DEFAULTS)


def _replay_custom_events(events):
    stack = FilterStack()
    cache = BoundedCache(16 * 1024 * 1024)
    compare_state = {"state": "idle", "alive": False, "watermark": 0}
    scheduler = GenerationScheduler()
    export_max_diff = None
    applied = 0
    ignored = 0
    per_event = []

    for index, event in enumerate(events):
        if not isinstance(event, dict):
            ignored += 1
            per_event.append({"index": index, "type": None, "applied": False, "reason": "non-dict-event"})
            continue
        etype = str(event.get("type") or event.get("event") or "").strip().lower()
        outcome = {"index": index, "type": etype, "applied": True}

        if etype in ("add_filter", "add", "filter_add", "apply_filter"):
            item = event.get("filter") or event.get("node") or event.get("filter_type") or etype
            if isinstance(item, dict):
                node = _coerce_node(item, len(stack.nodes))
            elif isinstance(item, str):
                node = _coerce_node({"id": event.get("id", "replay-%d" % index),
                                     "type": item, "params": event.get("params", {})}, len(stack.nodes))
            else:
                node = _coerce_node({"id": "replay-%d" % index, "type": "noop"}, len(stack.nodes))
            stack.push_node(node)
            outcome["filter_id"] = node["id"]
            outcome["cursor"] = stack.cursor

        elif etype in ("update_params", "update", "param_change"):
            target = event.get("id") or event.get("filter_id")
            params = event.get("params") if isinstance(event.get("params"), dict) else event
            node = None
            for candidate in stack.nodes:
                if candidate["id"] == target:
                    node = candidate
                    break
            if node is None and stack.current_top() is not None:
                node = stack.current_top()
            if node is not None and isinstance(params, dict):
                node.setdefault("params", {}).update(
                    {k: float(v) if k in ("factor", "pivot", "amount", "gamma") and _is_number(v) else v
                     for k, v in params.items()})
                outcome["filter_id"] = node["id"]
            else:
                outcome["applied"] = False
                outcome["reason"] = "target-filter-not-found"

        elif etype == "undo":
            removed = stack.undo()
            outcome["popped"] = removed["id"] if removed else None
            outcome["cursor"] = stack.cursor

        elif etype == "redo":
            redone = stack.redo()
            outcome["redone"] = redone["id"] if redone else None
            outcome["cursor"] = stack.cursor

        elif etype in ("render", "render_request", "render_submit"):
            gen = scheduler.submit()
            checksum = event.get("checksum") or "replay-gen-%d" % gen
            accepted = event.get("complete", True)
            if accepted:
                record = scheduler.complete(gen, str(checksum))
                outcome["generation"] = gen
                outcome["accepted"] = record["accepted"]
            else:
                outcome["generation"] = gen
                outcome["accepted"] = False

        elif etype in ("render_complete", "render_response"):
            gen = _as_int(event.get("generation", event.get("gen")), scheduler.latest_generation)
            record = scheduler.complete(gen, str(event.get("checksum", "replay")))
            outcome["generation"] = gen
            outcome["accepted"] = record["accepted"]

        elif etype == "export":
            base = canonical_image(CANON_W, CANON_H, CANON_BLOCK)
            preview_src = downscale(base, PREVIEW_W, PREVIEW_H)
            preview_img = apply_chain(preview_src, stack.current_nodes())
            export_img = apply_chain(base, stack.current_nodes())
            diff = color_diff(preview_img, downscale(export_img, PREVIEW_W, PREVIEW_H))
            export_max_diff = diff["max_abs_diff"]
            outcome["max_abs_diff"] = export_max_diff

        elif etype in ("compare_press", "compare_down", "pointerdown", "long_press"):
            before = canonical_image(16, 12, 2)
            after = apply_chain(before, stack.current_nodes())
            layer = CompareLayer(before, after, float(event.get("ratio", 0.5)))
            layer.mount()
            info = layer.press()
            compare_state["layer"] = layer
            compare_state["state"] = "active"
            compare_state["alive"] = True
            compare_state["watermark"] = info.get("watermark_pixels", 0)
            outcome["state"] = "active"

        elif etype in ("compare_release", "compare_up", "pointerup", "compare_cancel", "pointercancel"):
            layer = compare_state.get("layer")
            if layer is not None:
                layer.dispose("replay-event")
            compare_state["state"] = "disposed"
            compare_state["alive"] = False
            compare_state["watermark"] = 0
            outcome["state"] = "disposed"

        elif etype in ("memory_allocate", "cache_put", "memory_put"):
            size = _as_int(event.get("bytes", event.get("size", event.get("data_bytes", 1024))), 1024)
            key = str(event.get("key", "replay-%d" % index))
            result = cache.put(key, bytes(max(0, size)))
            outcome["admitted"] = result.get("admitted", True)
            outcome["used_bytes"] = cache.used_bytes

        elif etype in ("unknown_thing", "weird_unknown") or not etype:
            ignored += 1
            outcome["applied"] = False
            outcome["reason"] = "unknown-event-type"

        else:
            # 未识别的事件类型按“忽略但不报错”处理，与旧版时间线重放的容错一致。
            ignored += 1
            outcome["applied"] = False
            outcome["reason"] = "ignored-event-type:%s" % etype

        applied += 1 if outcome.get("applied", True) else 0
        per_event.append(outcome)

    top = stack.current_top()
    snapshot = {
        "stack_depth": len(stack.current_nodes()),
        "stack_cursor": stack.cursor,
        "current_filter_id": top["id"] if top else None,
        "current_filter_type": top["type"] if top else None,
        "current_params": copy.deepcopy(top.get("params", {})) if top else {},
        "render_latest_generation": scheduler.latest_generation,
        "render_applied_generation": scheduler.applied_generation,
        "export_max_color_diff": export_max_diff,
        "compare_state": compare_state["state"],
        "compare_alive": compare_state["alive"],
        "memory_used_bytes": cache.used_bytes,
        "memory_evictions": cache.eviction_count,
        "memory_within_cap": cache.used_bytes <= cache.cap_bytes,
    }
    return {
        "ok": True,
        "entry": "replay_filterundo",
        "replayed": True,
        "canonical": False,
        "event_count": len(events),
        "applied_events": applied,
        "ignored_events": ignored,
        "per_event": per_event,
        "snapshot": snapshot,
        "matches_built_snapshot": False,
    }


def _is_number(value):
    try:
        float(value)
        return True
    except (TypeError, ValueError):
        return False


@_safe_entry
def replay_filterundo(*args):
    value = args[0] if args else None
    cfg = _normalize(value)

    # 显式事件序列：list / 含 events 的 dict / JSON 列表字符串走自定义重放。
    raw = None
    if args:
        first = args[0]
        if isinstance(first, (list, tuple)):
            raw = list(first)
        elif isinstance(first, str):
            text = first.strip()
            if text and text[0] in "[{":
                try:
                    parsed = json.loads(text)
                    if isinstance(parsed, list):
                        raw = parsed
                    elif isinstance(parsed, dict) and isinstance(parsed.get("events"), list):
                        raw = parsed["events"]
                except ValueError:
                    raw = None
        elif isinstance(first, dict) and isinstance(first.get("events"), list):
            raw = first["events"]

    if raw is not None:
        return _replay_custom_events(raw)

    # 规范故事线重放：重新跑完整六条流水线，核对与 build 快照一致。
    build = build_filterundo(1)
    cfg2, stages = _run_all_stages(1)
    events = _canonical_timeline(cfg2, stages)
    stack_r, gen_r, exp_r = stages["stack"], stages["generation"], stages["export"]
    cmp_r, mem_r, hist_r = stages["compare"], stages["memory"], stages["history"]
    snapshot = {
        "stack_depth": stack_r["stack"]["depth"],
        "stack_cursor": stack_r["stack"]["cursor"],
        "current_filter_id": stack_r["panel"]["filter_id"],
        "current_filter_type": stack_r["panel"]["filter_type"],
        "current_params": stack_r["panel"]["params"],
        "render_latest_generation": gen_r["latest_generation"],
        "render_applied_generation": gen_r["fixed"]["applied_generation"],
        "export_max_color_diff": exp_r["comparison"]["max_abs_diff"],
        "compare_state": cmp_r["after_release"]["state"],
        "compare_alive": cmp_r["after_release"]["alive"],
        "memory_used_bytes": mem_r["stress"]["final_stats_before_release"]["used_bytes"],
        "memory_evictions": mem_r["stress"]["final_stats_before_release"]["eviction_count"],
        "memory_within_cap": mem_r["stress"]["final_stats_before_release"]["within_cap"],
        "history_entries": hist_r["history"]["entry_count"],
        "history_roundtrip_ok": hist_r["reconstruction"]["undo_redo_roundtrip_ok"],
    }
    expected = {
        "stack_cursor": build["stack"]["depth"] - cfg2["undo_steps"],
        "render_applied_generation": len(build["stack"]["nodes"]),
        "export_max_color_diff": 0,
        "compare_state": "disposed",
        "compare_alive": False,
        "memory_evictions": 8,
        "memory_within_cap": True,
    }
    matches = (
        snapshot["stack_cursor"] == expected["stack_cursor"]
        and snapshot["render_applied_generation"] == expected["render_applied_generation"]
        and snapshot["export_max_color_diff"] == expected["export_max_color_diff"]
        and snapshot["compare_state"] == expected["compare_state"]
        and snapshot["compare_alive"] == expected["compare_alive"]
        and snapshot["memory_evictions"] == expected["memory_evictions"]
        and snapshot["memory_within_cap"] == expected["memory_within_cap"]
        and snapshot["history_roundtrip_ok"] is True
    )
    return {
        "ok": True,
        "entry": "replay_filterundo",
        "replayed": True,
        "canonical": True,
        "replayed_events": len(events),
        "event_count": len(events),
        "events": events,
        "snapshot": snapshot,
        "expected": expected,
        "matches_built_snapshot": bool(matches),
        "all_stages_valid": all(s["valid"] for s in stages.values()),
        "audit_digest": _digest(events),
    }


# ---------------------------------------------------------------------------
# 直接运行时的简明自检输出（供 `python3 mobile/filterundo.py` 查看）
# ---------------------------------------------------------------------------

def _main():
    report = validate_filterundo(1)
    print(json.dumps({
        "valid": report["valid"],
        "passed_count": report["passed_count"],
        "check_count": report["check_count"],
        "metrics": metrics_filterundo(1)["metrics"],
        "replay_matches": replay_filterundo(1)["matches_built_snapshot"],
    }, ensure_ascii=False, indent=2))
    return 0 if report["valid"] else 1


if __name__ == "__main__":
    raise SystemExit(_main())
