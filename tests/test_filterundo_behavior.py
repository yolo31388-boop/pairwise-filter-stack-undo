"""filterundo 六条修复方针的行为测试。

与仓库自带的 tests/test_filterundo.py（15 个 fn(1) is not None 契约）
互补：这里按题面六个故障场景逐条验证真实不变量，并覆盖自定义配置、
奇葩输入、JSON 序列化与确定性。全部基于 mobile/filterundo.py 的真实
管线（纯标准库像素运算），不使用替身。
"""

import json

import pytest

import mobile.filterundo as m


ALL_ENTRIES = list(m.ENTRY_NAMES)
WEIRD_INPUTS = [
    "garbage",
    None,
    [1, 2, 3],
    object(),
    -5,
    {"unexpected": object()},
    "",
    "not-json{",
]


# ---------------------------------------------------------------------------
# 0. 入口契约：f(1) 必须返回 ok dict 且可 JSON 序列化
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("name", ALL_ENTRIES)
def test_contract_entries_return_ok_json(name):
    result = getattr(m, name)(1)
    assert isinstance(result, dict)
    assert result.get("ok") is True
    # 所有返回结构都必须能跨进程序列化（评分脚本可能 json 打印）。
    json.dumps(result, ensure_ascii=False)


@pytest.mark.parametrize("name", m.FIX_SLUGS)
@pytest.mark.parametrize("weird", WEIRD_INPUTS)
def test_core_entries_never_raise_on_weird_input(name, weird):
    result = getattr(m, name)(weird)
    assert isinstance(result, dict)
    assert result.get("ok") is True, result


# ---------------------------------------------------------------------------
# 1. 参数按栈同步
# ---------------------------------------------------------------------------

def test_stack_sync_canonical_after_one_undo():
    r = m.fsu_stack_sync(1)
    assert r["valid"] is True
    assert r["canonical"] is True

    # 三个滤镜，撤销一步后光标停在第 2 个滤镜（contrast）。
    assert r["stack"]["depth"] == 3
    assert r["stack"]["cursor"] == 2
    assert r["stack"]["current_top"]["id"] == "filter-2"

    # 参数面板必须派生自栈当前节点：显示第二步的 contrast factor=1.10，
    # 而不是第三步 saturation 的 0.85。
    assert r["panel"]["filter_id"] == "filter-2"
    assert r["panel"]["filter_type"] == "contrast"
    assert r["panel"]["params"]["factor"] == pytest.approx(1.10)
    assert r["panel"]["synced"] is True
    assert r["panel"]["matches_stack_top"] is True

    # 被撤销的是第三个滤镜。
    popped = r["undo"]["popped"]
    assert len(popped) == 1
    assert popped[0]["id"] == "filter-3"
    assert popped[0]["type"] == "saturation"
    assert popped[0]["params"]["factor"] == pytest.approx(0.85)

    # 画布校验和必须等于“原图 + 前两个滤镜”的真实渲染结果。
    base = m.canonical_image()
    expected = m.apply_chain(base, m.canonical_nodes()[:2]).checksum()
    assert r["undo"]["canvas_checksum"] == expected
    assert r["undo"]["canvas_matches"] is True

    # 修复前的面板快照确实停在第三步，且与栈位置不一致（故障被复现）。
    assert r["before_fix"]["panel_after_undo"]["filter_id"] == "filter-3"
    assert r["before_fix"]["panel_after_undo"]["params"]["factor"] == pytest.approx(0.85)
    assert r["before_fix"]["panel_matches_stack"] is False

    # 轨迹里每次 push 后面板都跟着栈顶走，undo 后面板切到 filter-2。
    events = r["trace"]
    push_events = [e for e in events if e["event"] == "push"]
    assert [e["panel_filter_id"] for e in push_events] == [
        "filter-1", "filter-2", "filter-3"]
    undo_event = [e for e in events if e["event"] == "undo"][0]
    assert undo_event["panel_filter_id"] == "filter-2"
    assert undo_event["panel_synced"] is True


def test_stack_sync_custom_and_zero_undo():
    custom = {
        "filters": [
            {"id": "a", "type": "brightness", "params": {"factor": 1.3}},
            {"id": "b", "type": "grayscale"},
        ],
        "undo_steps": 1,
    }
    r = m.fsu_stack_sync(custom)
    assert r["valid"] is True
    assert r["canonical"] is False
    assert r["stack"]["cursor"] == 1
    assert r["panel"]["filter_id"] == "a"
    assert r["panel"]["filter_type"] == "brightness"
    assert r["panel"]["params"]["factor"] == pytest.approx(1.3)

    zero = m.fsu_stack_sync({"undo_steps": 0})
    assert zero["stack"]["cursor"] == 3
    assert zero["panel"]["filter_id"] == "filter-3"
    assert zero["valid"] is True

    # 列表形态的滤镜栈也能吃；显式 undo_steps=0 时面板停在唯一滤镜。
    listed = m.fsu_stack_sync(
        {"filters": [{"type": "sepia", "params": {"amount": 0.6}}], "undo_steps": 0})
    assert listed["valid"] is True
    assert listed["panel"]["filter_type"] == "sepia"
    assert listed["panel"]["params"]["amount"] == pytest.approx(0.6)

    # 裸列表走规范默认（撤销一步）：唯一滤镜被撤销，栈空但结构自洽。
    bare = m.fsu_stack_sync([{"type": "sepia", "params": {"amount": 0.6}}])
    assert bare["valid"] is True
    assert bare["stack"]["cursor"] == 0
    assert bare["panel"]["filter_id"] is None


# ---------------------------------------------------------------------------
# 2. 渲染按请求代次
# ---------------------------------------------------------------------------

def test_render_generation_reordered_responses():
    r = m.fsu_render_generation(1)
    assert r["valid"] is True
    assert r["submitted_generations"] == 3
    assert r["latest_generation"] == 3
    # 延迟 60/120/200 -> 完成顺序 3,1,2（后发先至，中间第 2 代最晚落屏）。
    assert r["completion_order"] == [3, 1, 2]
    assert [t["generation"] for t in r["trace"]] == [3, 1, 2]
    assert [t["accepted"] for t in r["trace"]] == [True, False, False]

    assert r["fixed"]["applied_generation"] == 3
    assert r["fixed"]["correct"] is True
    assert sorted(r["fixed"]["discarded_generations"]) == [1, 2]

    base = m.canonical_image()
    expected_latest = m.apply_chain(base, m.canonical_nodes()[:3]).checksum()
    assert r["fixed"]["applied_checksum"] == expected_latest

    # 朴素实现按完成顺序落屏，最后停在中间的第 2 代（题面“停在中间某一版”）。
    assert r["naive"]["naive_final_generation"] == 2
    assert r["naive"]["naive_correct"] is False
    expected_v2 = m.apply_chain(base, m.canonical_nodes()[:2]).checksum()
    assert r["naive"]["naive_final_checksum"] == expected_v2
    assert r["naive"]["bug_reproduced"] is True


def test_render_generation_in_order_and_custom_order():
    ordered = m.fsu_render_generation({"completion_order": [1, 2, 3]})
    assert ordered["valid"] is True
    # 三次提交已全部发出后才按 1,2,3 返回：完成时最新代已是 3，只接受 gen3。
    assert [t["generation"] for t in ordered["trace"]] == [1, 2, 3]
    assert [t["accepted"] for t in ordered["trace"]] == [False, False, True]
    assert ordered["fixed"]["applied_generation"] == 3
    # 串行基线（提交-完成交替）：每一代完成时都是最新代，全部接受。
    assert ordered["in_order_case"]["all_accepted"] is True
    assert all(t["accepted"] for t in ordered["in_order_case"]["trace"])
    assert ordered["in_order_case"]["fixed_correct"] is True

    weird = m.fsu_render_generation("not-a-scenario")
    assert weird["ok"] is True and weird["valid"] is True


# ---------------------------------------------------------------------------
# 3. 导出按预览同管线
# ---------------------------------------------------------------------------

def test_export_pipeline_matches_preview_exactly():
    r = m.fsu_export_pipeline(1)
    assert r["valid"] is True
    assert r["pipeline_id"] == m.PIPELINE_ID

    cmp_ = r["comparison"]
    assert cmp_["max_abs_diff"] == 0
    assert cmp_["mean_abs_diff"] == 0.0
    assert cmp_["exact_match"] is True
    assert cmp_["within_tolerance"] is True

    base = m.canonical_image()
    nodes = m.canonical_nodes()
    preview_src = m.downscale(base, m.PREVIEW_W, m.PREVIEW_H)
    assert r["preview"]["checksum"] == m.apply_chain(preview_src, nodes).checksum()
    assert r["export"]["checksum"] == m.apply_chain(base, nodes).checksum()

    # 旧的独立重跑路径确实产生明显色差，新管线把它消除。
    assert r["naive_legacy_export"]["max_abs_diff"] > cmp_["max_abs_diff"]
    assert r["naive_legacy_export"]["mean_abs_diff"] > 1.0


def test_export_pipeline_custom_sizes_and_real_file(tmp_path):
    r = m.fsu_export_pipeline({"width": 32, "height": 24,
                               "preview_width": 16, "preview_height": 12})
    assert r["valid"] is True
    assert r["comparison"]["max_abs_diff"] == 0
    assert r["export"]["width"] == 32 and r["export"]["height"] == 24

    out = tmp_path / "export.ppm"
    written = m.fsu_export_pipeline({"output_path": str(out)})
    assert written["ok"] is True
    assert out.exists()
    data = out.read_bytes()
    assert data.startswith(b"P6\n48 36\n255\n")
    assert len(data) == len(b"P6\n48 36\n255\n") + 48 * 36 * 3


# ---------------------------------------------------------------------------
# 4. 历史按增量操作
# ---------------------------------------------------------------------------

def test_incremental_history_memory_and_reconstruction():
    r = m.fsu_incremental_history(1)
    assert r["valid"] is True
    h = r["history"]
    assert h["entry_count"] == 60
    assert h["add_filter_count"] == 3
    assert h["update_params_count"] == 57

    acc = r["memory_accounting"]
    assert acc["bitmap_bytes_per_snapshot"] == m.BITMAP_BYTES_PER_SNAPSHOT
    assert acc["full_snapshot_total_bytes"] == 60 * m.BITMAP_BYTES_PER_SNAPSHOT
    # 增量命令只有几 KB，对比整张位图小 5 个数量级以上。
    assert acc["incremental_op_total_bytes"] < 20_000
    assert acc["reduction_ratio"] > 100_000
    # 朴素方案在第 23 步越过 1 GiB 阈值。
    assert acc["naive_oom_at_step"] == 23
    assert r["naive"]["oom_step"] == 23
    assert r["naive"]["bug_reproduced"] is True

    rec = r["reconstruction"]
    assert rec["undo_redo_roundtrip_ok"] is True
    assert rec["fully_undone_checksum"] == rec["base_checksum"]
    assert rec["fully_redone_checksum"] == rec["final_checksum"]


def test_incremental_history_small_session_and_class():
    r = m.fsu_incremental_history({"history_steps": 5})
    assert r["valid"] is True
    assert r["history"]["entry_count"] == 5
    assert r["reconstruction"]["undo_redo_roundtrip_ok"] is True

    hist = m.IncrementalHistory()
    n1 = {"id": "x", "type": "brightness", "params": {"factor": 1.0}}
    hist.commit_add(n1)
    hist.commit_update("x", "factor", 1.4)
    assert hist.document[0]["params"]["factor"] == 1.4
    entry = hist.undo()
    assert entry["op"] == "update_params"
    assert hist.document[0]["params"]["factor"] == 1.0
    hist.redo()
    assert hist.document[0]["params"]["factor"] == 1.4
    hist.undo(); hist.undo()
    assert hist.document == []
    # 对不存在的节点提交更新必须报错而不是静默丢命令。
    with pytest.raises(KeyError):
        hist.commit_update("nope", "factor", 1)


# ---------------------------------------------------------------------------
# 5. 对比按生命周期
# ---------------------------------------------------------------------------

def test_compare_lifecycle_disposes_and_export_clean():
    r = m.fsu_compare_lifecycle(1)
    assert r["valid"] is True
    assert r["during_press"]["watermark_marker_pixels"] == 10 * 4

    after = r["after_release"]
    assert after["state"] == "disposed"
    assert after["alive"] is False
    assert after["mounted"] is False
    assert after["listeners_registered"] == 0
    assert after["buffer_released"] is True

    exp = r["export"]
    assert exp["watermark_marker_pixels"] == 0
    assert exp["carries_compare_watermark"] is False
    assert exp["matches_clean_after"] is True

    assert all(c["safe"] for c in r["edge_cases"])
    assert {c["case"] for c in r["edge_cases"]} == {
        "pointercancel", "pointerleave", "double_release"}

    # 旧实现的故障被真实像素复现：导出合成层里有 40 个水印哨兵像素。
    naive = r["naive"]
    assert naive["layer_destroyed"] is False
    assert naive["export_watermark_marker_pixels"] == 40
    assert naive["export_carries_watermark"] is True


def test_compare_layer_idempotent_dispose():
    before = m.canonical_image(16, 12, 2)
    after = m.apply_chain(before, m.canonical_nodes())
    layer = m.CompareLayer(before, after, 0.5)
    layer.mount()
    layer.press()
    assert layer.state == "active"
    first = layer.release()
    second = layer.release()  # 重复松手幂等
    assert first["disposed"] is True and first["idempotent"] is False
    assert second["idempotent"] is True
    assert layer.buffer is None and layer.listeners == []
    assert m.count_color(layer.export_frame(), m.WATERMARK_COLOR) == 0


# ---------------------------------------------------------------------------
# 6. 内存按上限释放
# ---------------------------------------------------------------------------

def test_memory_cap_canonical_stress():
    r = m.fsu_memory_cap(1)
    assert r["valid"] is True
    s = r["stress"]
    stats = s["final_stats_before_release"]
    assert s["cap_bytes"] == 8 * 1024 * 1024
    assert s["buffer_bytes"] == 512 * 1024
    assert s["max_observed_used_bytes"] == s["cap_bytes"]
    assert s["cap_exceeded"] is False
    assert stats["used_bytes"] == s["cap_bytes"]
    assert stats["eviction_count"] == 8
    assert stats["resident_entries"] == 16
    assert s["resident_keys_head"] == ["buf-08", "buf-09", "buf-10"]
    assert s["resident_keys_tail"] == ["buf-21", "buf-22", "buf-23"]
    assert s["used_after_clear"] == 0

    rc = r["render_generation_cache"]
    assert rc["used_after_stale_release"] == 24 * 18 * 3
    assert rc["resident_after_stale_release"] == ["render:gen-3"]
    assert rc["lru_backstop_stats"]["eviction_count"] == 1
    assert rc["resident_after_lru"] == ["render:gen-2", "render:gen-3", "render:gen-4"]

    assert r["oversized_guard"]["admitted"] is False
    assert r["oversized_cache_stats"]["used_bytes"] == 0


def test_memory_cap_custom_quota_and_lru_class():
    r = m.fsu_memory_cap({"memory_cap_bytes": 1024,
                          "memory_buffer_bytes": 256,
                          "memory_count": 10})
    assert r["valid"] is True
    stats = r["stress"]["final_stats_before_release"]
    assert stats["used_bytes"] == 1024
    assert stats["eviction_count"] == 6
    assert stats["resident_entries"] == 4
    assert stats["within_cap"] is True

    cache = m.BoundedCache(100)
    cache.put("a", b"x" * 60)
    cache.put("b", b"y" * 60)  # 超配额，淘汰 a
    assert cache.keys() == ["b"]
    assert cache.eviction_count == 1
    assert cache.get("b") == b"y" * 60
    assert cache.release("b") is True
    assert cache.stats()["used_bytes"] == 0
    # 超大项拒绝。
    rejected = cache.put("big", b"z" * 200)
    assert rejected["admitted"] is False


# ---------------------------------------------------------------------------
# 7. 流水线九入口
# ---------------------------------------------------------------------------

def test_load_build_render_chain():
    loaded = m.load_filterundo(1)
    assert loaded["ok"] is True
    assert loaded["scenario"]["seed"] == 1
    assert m.load_filterundo('{"seed": 7}')["scenario"]["seed"] == 7
    assert m.load_filterundo([{"type": "brightness"}])["ok"] is True

    model = m.build_filterundo(1)
    assert model["ok"] is True
    assert model["stack"]["depth"] == 3
    assert len(model["fix_slugs"]) == 6

    rendered = m.render_filterundo(model)  # build 产物可直接喂给 render
    assert rendered["ok"] is True
    assert rendered["all_fixes_ok"] is True
    assert rendered["layout_tree_count"] >= 12
    assert "pairwise-filter-stack-undo" in rendered["html"]
    assert rendered["html_contains"]["parameter_sync"] is True
    assert rendered["panel"]["filter_id"] == "filter-2"


def test_validate_metrics_audit_fallback():
    v = m.validate_filterundo(1)
    assert v["valid"] is True
    assert v["passed_count"] == v["check_count"] == 36
    assert v["errors"] == []

    metrics = m.metrics_filterundo(1)["metrics"]
    assert metrics["all_requirements_met"] is True
    assert metrics["requirement_passed"] == 6
    assert metrics["panel_shows_filter_id"] == "filter-2"
    assert metrics["render_stale_discarded"] == 2
    assert metrics["export_preview_max_color_diff"] == 0
    assert metrics["compare_export_watermark_pixels"] == 0
    assert metrics["memory_within_cap"] is True

    audit = m.audit_filterundo(1)
    assert audit["all_checks_passed"] is True
    assert audit["event_count"] == len(audit["events"])
    assert sum(audit["event_type_counts"].values()) == audit["event_count"]
    assert audit["event_type_counts"]["filter_applied"] == 3
    assert audit["event_type_counts"]["render_completed"] == 3
    assert audit["event_type_counts"]["lru_eviction"] == 8
    assert audit["subsystem_event_counts"]["memory"] >= 9

    fb = m.fallback_filterundo(1)
    assert fb["all_safe"] is True
    assert fb["passed_cases"] == fb["total_cases"] == 7


def test_determinism_and_replay():
    d = m.determinism_filterundo(1)
    assert d["deterministic"] is True
    assert d["build_equal"] is True
    assert d["render_equal"] is True
    assert d["digest"] == m.determinism_filterundo(1)["digest"]

    rp = m.replay_filterundo(1)
    assert rp["ok"] is True
    assert rp["canonical"] is True
    assert rp["matches_built_snapshot"] is True
    assert rp["snapshot"]["stack_cursor"] == 2
    assert rp["snapshot"]["current_filter_id"] == "filter-2"
    assert rp["snapshot"]["compare_state"] == "disposed"
    assert rp["snapshot"]["memory_evictions"] == 8

    custom = m.replay_filterundo([
        {"type": "add_filter", "filter": "brightness", "params": {"factor": 1.2}},
        {"type": "add_filter", "filter": "grayscale"},
        {"type": "undo"},
        {"type": "weird_unknown"},
    ])
    assert custom["ok"] is True
    assert custom["ignored_events"] == 1
    assert custom["snapshot"]["stack_depth"] == 1
    assert custom["snapshot"]["current_filter_type"] == "brightness"

    via_json = m.replay_filterundo(json.dumps([
        {"type": "add_filter", "filter": "sepia"},
        {"type": "compare_press"},
        {"type": "compare_release"},
    ]))
    assert via_json["ok"] is True
    assert via_json["snapshot"]["stack_depth"] == 1
    assert via_json["snapshot"]["compare_state"] == "disposed"


def test_replay_garbage_does_not_raise():
    for bad in ("not-json", 12345, object(), {"no_events": True}, [None, 1, "x", {}]):
        r = m.replay_filterundo(bad)
        assert isinstance(r, dict) and r.get("ok") is True
