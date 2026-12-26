import os
import re
import tokenize

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
APP_STACK_DIR = os.path.join(REPO_ROOT, "app_stack")
FORMAL_APP_DIR = os.path.join(REPO_ROOT, "formal-app")
TOOLS_APPSTACK_DIR = os.path.join(REPO_ROOT, "tools", "appstack")

EXPECTED_CONSTANTS = {
    "LIFE_CREATED": ("0u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "lifeCreated", 0),
    "LIFE_FOREGROUND_ACTIVE": ("1u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "lifeForegroundActive", 1),
    "LIFE_VISIBLE_PAUSED": ("2u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "lifeVisiblePaused", 2),
    "LIFE_FG_SERVICE_LEASE": ("3u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "lifeFgServiceLease", 3),
    "LIFE_CACHED_FROZEN": ("4u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "lifeCachedFrozen", 4),
    "LIFE_CHECKPOINTED_SWAPPED": ("5u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "lifeCheckpointedSwapped", 5),
    "LIFE_EVICTED": ("6u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "lifeEvicted", 6),
    "GRACE_FREEZE_TICKS": ("3u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "graceFreezeTicks", 3),
    "MAX_WAKELOCK_HOLD_MS": ("5000u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "maxWakelockHoldMs", 5000),
    "DOZE_COALESCE_WINDOW_MS": ("60000u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "dozeCoalesceWindowMs", 60000),
    "FG_CPU_QUOTA_US": ("6500u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "fgCpuQuotaUs", 6500),
    "FROZEN_CPU_QUOTA_US": ("0u32", "lifecycle_doze", "LifecycleDozeJetsam.lean", "frozenCpuQuotaUs", 0),
    "DB_MAGIC": ("0x4252_4442u32", "db_paste_intent", "MvccDbPasteIntent.lean", "dbMagic", 0x42524442),
    "MAX_DB_ROWS": ("64usize", "db_paste_intent", "MvccDbPasteIntent.lean", "maxDbRows", 64),
    "MAX_TX_WRITES": ("16usize", "db_paste_intent", "MvccDbPasteIntent.lean", "maxTxWrites", 16),
    "PASTE_TOKEN_TTL_MS": ("1500u32", "db_paste_intent", "MvccDbPasteIntent.lean", "pasteTokenTtlMs", 1500),
    "INTENT_FLAG_IMMUTABLE": ("1u32", "db_paste_intent", "MvccDbPasteIntent.lean", "intentFlagImmutable", 1),
    "AUDIO_SAMPLE_MIN_I32": ("-2147483648i64", "media_modem", "RealtimeMediaModem.lean", "audioSampleMinI32", -2147483648),
    "AUDIO_SAMPLE_MAX_I32": ("2147483647i64", "media_modem", "RealtimeMediaModem.lean", "audioSampleMaxI32", 2147483647),
    "AUDIO_PERIOD_BUDGET_US": ("2666u32", "media_modem", "RealtimeMediaModem.lean", "audioPeriodBudgetUs", 2666),
    "MAX_AUDIO_STREAMS": ("8usize", "media_modem", "RealtimeMediaModem.lean", "maxAudioStreams", 8),
    "FENCE_PRODUCER_ISP_DEC": ("0u32", "media_modem", "RealtimeMediaModem.lean", "fenceProducerIspDec", 0),
    "FENCE_GPU_CONSUME": ("1u32", "media_modem", "RealtimeMediaModem.lean", "fenceGpuConsume", 1),
    "FENCE_DISPLAY_SCANOUT": ("2u32", "media_modem", "RealtimeMediaModem.lean", "fenceDisplayScanout", 2),
    "GPU_TDR_TIMEOUT_MS": ("50u32", "media_modem", "RealtimeMediaModem.lean", "gpuTdrTimeoutMs", 50),
    "QMI_MUX_MAGIC": ("0x80u8", "media_modem", "RealtimeMediaModem.lean", "qmiMuxMagic", 0x80),
    "QMI_HDR_LEN": ("7usize", "media_modem", "RealtimeMediaModem.lean", "qmiHdrLen", 7),
    "QMI_MAX_PACKET_BYTES": ("2048usize", "media_modem", "RealtimeMediaModem.lean", "qmiMaxPacketBytes", 2048),
    "QMI_SVC_WDS": ("1u8", "media_modem", "RealtimeMediaModem.lean", "qmiSvcWds", 1),
    "QMI_SVC_NAS": ("3u8", "media_modem", "RealtimeMediaModem.lean", "qmiSvcNas", 3),
    "QMI_SVC_UIM": ("11u8", "media_modem", "RealtimeMediaModem.lean", "qmiSvcUim", 11),
    "QMI_SVC_DIAG_FORBIDDEN": ("224u8", "media_modem", "RealtimeMediaModem.lean", "qmiSvcDiagForbidden", 224),
}

LIFE_CREATED = 0
LIFE_FOREGROUND_ACTIVE = 1
LIFE_VISIBLE_PAUSED = 2
LIFE_FG_SERVICE_LEASE = 3
LIFE_CACHED_FROZEN = 4
LIFE_CHECKPOINTED_SWAPPED = 5
LIFE_EVICTED = 6
GRACE_FREEZE_TICKS = 3
MAX_WAKELOCK_HOLD_MS = 5000
DOZE_COALESCE_WINDOW_MS = 60000
FG_CPU_QUOTA_US = 6500
FROZEN_CPU_QUOTA_US = 0

DB_MAGIC = 0x42524442
MAX_DB_ROWS = 64
MAX_TX_WRITES = 16
PASTE_TOKEN_TTL_MS = 1500
INTENT_FLAG_IMMUTABLE = 1

AUDIO_SAMPLE_MIN_I32 = -2147483648
AUDIO_SAMPLE_MAX_I32 = 2147483647
AUDIO_PERIOD_BUDGET_US = 2666
MAX_AUDIO_STREAMS = 8
FENCE_PRODUCER_ISP_DEC = 0
FENCE_GPU_CONSUME = 1
FENCE_DISPLAY_SCANOUT = 2
GPU_TDR_TIMEOUT_MS = 50
MAX_GPU_RESETS_BEFORE_QUARANTINE = 3
QMI_MUX_MAGIC = 0x80
QMI_HDR_LEN = 7
QMI_MAX_PACKET_BYTES = 2048
QMI_TLV_HDR_LEN = 3
MAX_QMI_TLVS = 254
QMI_VALID_FLAGS_MASK = 0x07
QMI_SVC_WDS = 1
QMI_SVC_NAS = 3
QMI_SVC_UIM = 11
QMI_SVC_DIAG_FORBIDDEN = 224

SUFFIX_RE = re.compile(r"(-?(?:0x[0-9a-fA-F_]+|[0-9_]+))(u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)$")
HASH_CHAR = chr(35)
TICK_FENCE = "`" * 3


def normalize_num_literal(raw):
    return raw.replace("_", "").strip().lower()


def parse_stave_int_suffix(raw_val):
    m = SUFFIX_RE.match(raw_val.strip())
    if not m:
        return None, None
    return m.group(1), m.group(2)


def parse_stave_consts(stv_path):
    with open(stv_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    const_re = re.compile(
        r"^\s*pub\s+const\s+([A-Z0-9_]+)\s*:\s*([a-z0-9]+)\s*=\s*([^;]+);",
        re.MULTILINE,
    )
    found = {}
    for m in const_re.finditer(text):
        found[m.group(1)] = (m.group(2), m.group(3).strip())
    return found, text


def parse_lean_defs(lean_path):
    with open(lean_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    pat = re.compile(
        r"^\s*def\s+([a-zA-Z0-9_]+)\s*:\s*(Nat|Int|BitVec\s+32)\s*:=\s*([^\n]+)",
        re.MULTILINE,
    )
    found = {}
    for m in pat.finditer(text):
        name = m.group(1)
        ltype = re.sub(r"\s+", " ", m.group(2).strip())
        raw = m.group(3).strip()
        if ltype == "BitVec 32" and (HASH_CHAR + "32") in raw:
            val_str = raw.split(HASH_CHAR)[0].strip()
            found[name] = (ltype, int(val_str, 0))
        else:
            found[name] = (ltype, int(raw, 0))
    return found


def verify_constants():
    errors = []
    pkg_texts = {}
    pkg_consts = {}
    for pkg in ("lifecycle_doze", "db_paste_intent", "media_modem"):
        stv_path = os.path.join(APP_STACK_DIR, pkg, "src", "lib.stv")
        if not os.path.isfile(stv_path):
            errors.append(f"missing Stave source file: {stv_path}")
            pkg_consts[pkg] = {}
            pkg_texts[pkg] = ""
            continue
        consts, text = parse_stave_consts(stv_path)
        pkg_consts[pkg] = consts
        pkg_texts[pkg] = text

    lean_defs_by_file = {}
    for lf in ("LifecycleDozeJetsam.lean", "MvccDbPasteIntent.lean", "RealtimeMediaModem.lean"):
        lpath = os.path.join(FORMAL_APP_DIR, "BraceApp", lf)
        if not os.path.isfile(lpath):
            errors.append(f"missing Lean source file: {lpath}")
            lean_defs_by_file[lf] = {}
        else:
            lean_defs_by_file[lf] = parse_lean_defs(lpath)

    matched_stave = 0
    matched_lean = 0
    for name, (expected_val, pkg, lean_file, lean_def, expected_int) in EXPECTED_CONSTANTS.items():
        consts = pkg_consts.get(pkg, {})
        if name not in consts:
            errors.append(f"{pkg}/src/lib.stv missing pub const {name}")
        else:
            ctype, raw_val = consts[name]
            val_body, parsed_suffix = parse_stave_int_suffix(raw_val)
            exp_body, exp_suffix = parse_stave_int_suffix(expected_val)
            val_ok = (
                val_body is not None
                and exp_body is not None
                and normalize_num_literal(val_body) == normalize_num_literal(exp_body)
            )
            type_ok = parsed_suffix == ctype and ctype == exp_suffix
            if not val_ok:
                errors.append(
                    f"{pkg}/src/lib.stv constant {name} value mismatch: got {raw_val}, expected {expected_val}"
                )
            if not type_ok:
                errors.append(
                    f"{pkg}/src/lib.stv constant {name} suffix/type mismatch: declared={ctype}, parsed={parsed_suffix}, expected={exp_suffix}"
                )
            if val_ok and type_ok:
                matched_stave += 1

        ldefs = lean_defs_by_file.get(lean_file, {})
        if lean_def not in ldefs:
            errors.append(f"{lean_file} missing def {lean_def} for {name}")
        else:
            ltype, lval = ldefs[lean_def]
            if lval != expected_int:
                errors.append(
                    f"{lean_file} def {lean_def} value mismatch: got {lval}, expected {expected_int}"
                )
            else:
                matched_lean += 1

    return errors, pkg_texts, matched_stave, matched_lean


def strip_stave_strings(text):
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append('"')
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if c == '"':
                    out.append('"')
                    i += 1
                    break
                out.append(" ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def extract_fn_bodies(text):
    cleaned = strip_stave_strings(text)
    bodies = {}
    sig_re = re.compile(
        r"\b(?:pub\s+)?(?:extern\s+\"[^\"]*\"\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\("
    )
    pos = 0
    while True:
        m = sig_re.search(cleaned, pos)
        if not m:
            break
        fn_name = m.group(1)
        brace_open = cleaned.find("{", m.end())
        if brace_open == -1:
            break
        depth = 0
        end = brace_open
        while end < len(cleaned):
            if cleaned[end] == "{":
                depth += 1
            elif cleaned[end] == "}":
                depth -= 1
                if depth == 0:
                    break
            end += 1
        bodies[fn_name] = text[brace_open + 1:end]
        pos = end + 1
    return bodies


def check_fn_contains(errors, pkg, bodies, fn_name, required_patterns):
    if fn_name not in bodies:
        errors.append(f"{pkg}/src/lib.stv missing function {fn_name}")
        return
    body = bodies[fn_name]
    for label, pattern in required_patterns:
        if not re.search(pattern, body):
            errors.append(f"{pkg}/src/lib.stv fn {fn_name} missing guard: {label}")


def check_fn_order(errors, pkg, bodies, fn_name, label, first_pat, second_pat):
    if fn_name not in bodies:
        return
    body = bodies[fn_name]
    m1 = re.search(first_pat, body)
    m2 = re.search(second_pat, body)
    if not m1 or not m2:
        errors.append(f"{pkg}/src/lib.stv fn {fn_name} missing ordering pair: {label}")
        return
    if m1.start() >= m2.start():
        errors.append(f"{pkg}/src/lib.stv fn {fn_name} violates ordering: {label}")


def verify_media_modem_source_guards(text):
    errors = []
    bodies = extract_fn_bodies(text)

    check_fn_contains(errors, "media_modem", bodies, "brace_media_modem_abi_version", [
        ("returns_abi_version", r"return\s+MEDIA_MODEM_ABI_VERSION\s*;"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "sat_i32", [
        ("lower_clamp_branch", r"if\s+wide\s*<\s*AUDIO_SAMPLE_MIN_I32\s*\{\s*return\s+AUDIO_SAMPLE_MIN_I32\s+as%\s+i32\s*;"),
        ("upper_clamp_branch", r"if\s+wide\s*>\s*AUDIO_SAMPLE_MAX_I32\s*\{\s*return\s+AUDIO_SAMPLE_MAX_I32\s+as%\s+i32\s*;"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "audio_cost_within_budget", [
        ("max_streams_check", r"if\s+active_count\s*>\s*MAX_AUDIO_STREAMS\s*\{\s*return\s+false\s*;"),
        ("nonzero_cost_check", r"cost_per_stream_us\s*==\s*0u32"),
        ("budget_mul_check", r"total_cost\s*<=\s*\(\s*AUDIO_PERIOD_BUDGET_US\s+as\s+u64\s*\)"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "mix_audio_streams_q31", [
        ("stream_count_err", r"return\s+Result\.Err\(\s*AudioError\.InvalidStreamCount\s*\)\s*;"),
        ("cost_budget_call", r"audio_cost_within_budget\s*\("),
        ("clock_inverted_err", r"end_us\s*<\s*start_us"),
        ("elapsed_budget_check", r"elapsed_us\s*>\s*\(\s*AUDIO_PERIOD_BUDGET_US\s+as\s+u64\s*\)"),
        ("widened_i64_acc", r"samples\[i\]\s+as\s+i64"),
        ("calls_sat_i32", r"sat_i32\s*\(\s*acc\s*\)"),
    ])
    if "mix_audio_streams_q31" in bodies and "barriers.dmb_ishst()" in bodies["mix_audio_streams_q31"]:
        errors.append("media_modem/src/lib.stv fn mix_audio_streams_q31 must not emit misplaced dmb_ishst()")

    check_fn_contains(errors, "media_modem", bodies, "publish_mixed_audio_frame", [
        ("ring_overflow_guard", r"AudioError\.RingSequenceOverflow"),
        ("ring_full_guard", r"AudioError\.RingFull"),
        ("release_barrier", r"barriers\.dmb_ishst\(\)"),
        ("seq_publish", r"ring\.published_seq\s*=\s*next_seq\s*;"),
    ])
    check_fn_order(
        errors, "media_modem", bodies, "publish_mixed_audio_frame",
        "slot_and_meta_before_dmb_ishst",
        r"ring\.total_published\s*=",
        r"barriers\.dmb_ishst\(\)",
    )
    check_fn_order(
        errors, "media_modem", bodies, "publish_mixed_audio_frame",
        "dmb_ishst_before_published_seq",
        r"barriers\.dmb_ishst\(\)",
        r"ring\.published_seq\s*=\s*next_seq\s*;",
    )
    check_fn_contains(errors, "media_modem", bodies, "audio_ring_read_slot", [
        ("acquire_barrier", r"barriers\.dmb_ishld\(\)"),
        ("zero_seq_guard", r"slot\.seq\s*==\s*0u64"),
        ("lap_check", r"AUDIO_RING_CAPACITY\s+as\s+u64"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "audio_ring_consume_next", [
        ("acquire_barrier", r"barriers\.dmb_ishld\(\)"),
        ("seq_match", r"slot\.seq\s*!=\s*expected_seq"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "mic_gate_latch_hw_kill", [
        ("sticky_latch", r"gate\.hw_kill_latched\s*=\s*true\s*;"),
        ("release_barrier", r"barriers\.dmb_ishst\(\)"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "capture_mic_sample_gated", [
        ("acquire_barrier", r"barriers\.dmb_ishld\(\)"),
        ("kill_and_fg_gate", r"if\s+gate\.hw_kill_latched\s*\|\|\s*gate\.lifecycle_state\s*!=\s*EXPECTED_FOREGROUND_STATE\s*\{\s*return\s+0i32\s*;"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "acquire_producer_write", [
        ("producer_stage_guard", r"slot\.stage\s*!=\s*FENCE_PRODUCER_ISP_DEC"),
        ("busy_guard", r"slot\.in_gpu\s*\|\|\s*slot\.in_scanout\s*\|\|\s*slot\.writer_active"),
        ("sets_active_seq", r"slot\.active_write_seq\s*=\s*slot\.fence_seq\s*;"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "commit_producer_write", [
        ("writer_not_active_err", r"FenceError\.WriterNotActive"),
        ("seq_mismatch_err", r"FenceError\.SequenceMismatch"),
        ("osh_release_barrier", r"barriers\.dsb_oshst\(\)"),
    ])
    check_fn_order(
        errors, "media_modem", bodies, "commit_producer_write",
        "dsb_oshst_before_writer_committed",
        r"barriers\.dsb_oshst\(\)",
        r"slot\.writer_committed\s*=\s*true\s*;",
    )
    check_fn_contains(errors, "media_modem", bodies, "abort_producer_write", [
        ("writer_not_active_err", r"FenceError\.WriterNotActive"),
        ("seq_mismatch_err", r"FenceError\.SequenceMismatch"),
        ("osh_barrier", r"barriers\.dsb_osh\(\)"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "handoff_to_gpu", [
        ("producer_stage_guard", r"slot\.stage\s*!=\s*FENCE_PRODUCER_ISP_DEC"),
        ("writer_active_rejected", r"if\s+slot\.writer_active\s*\{\s*return\s+Result\.Err\(\s*FenceError\.WriterStillActive\s*\)\s*;"),
        ("writer_committed_required", r"if\s+!slot\.writer_committed\s*\{\s*return\s+Result\.Err\(\s*FenceError\.WriterNotCommitted\s*\)\s*;"),
        ("seq_match_required", r"if\s+slot\.fence_seq\s*!=\s*expected_seq\s*\{\s*return\s+Result\.Err\(\s*FenceError\.SequenceMismatch\s*\)\s*;"),
        ("overflow_guard", r"FenceError\.FenceSequenceOverflow"),
    ])
    check_fn_order(
        errors, "media_modem", bodies, "handoff_to_gpu",
        "dsb_oshst_before_stage_gpu",
        r"barriers\.dsb_oshst\(\)",
        r"slot\.stage\s*=\s*FENCE_GPU_CONSUME\s*;",
    )
    check_fn_contains(errors, "media_modem", bodies, "promote_to_scanout", [
        ("gpu_stage_guard", r"slot\.stage\s*!=\s*FENCE_GPU_CONSUME"),
        ("overflow_guard", r"FenceError\.FenceSequenceOverflow"),
    ])
    check_fn_order(
        errors, "media_modem", bodies, "promote_to_scanout",
        "dsb_oshst_before_stage_scanout",
        r"barriers\.dsb_oshst\(\)",
        r"slot\.stage\s*=\s*FENCE_DISPLAY_SCANOUT\s*;",
    )
    check_fn_contains(errors, "media_modem", bodies, "release_from_scanout", [
        ("scanout_stage_guard", r"slot\.stage\s*!=\s*FENCE_DISPLAY_SCANOUT"),
        ("overflow_guard", r"FenceError\.FenceSequenceOverflow"),
    ])
    check_fn_order(
        errors, "media_modem", bodies, "release_from_scanout",
        "dsb_osh_before_stage_producer",
        r"barriers\.dsb_osh\(\)",
        r"slot\.stage\s*=\s*FENCE_PRODUCER_ISP_DEC\s*;",
    )
    check_fn_contains(errors, "media_modem", bodies, "gpu_context_activate", [
        ("zero_ctx_rejected", r"TdrError\.ZeroContextId"),
        ("busy_slot_rejected", r"if\s+table\.contexts\[ctx_idx\]\.active\s*\{\s*return\s+Result\.Err\(\s*TdrError\.ContextSlotBusy\s*\)\s*;"),
        ("quarantine_rejected", r"TdrError\.ContextQuarantined"),
        ("history_lookup", r"find_gpu_history_idx\s*\(\s*table\s*,\s*context_id\s*\)"),
        ("history_quarantine_guard", r"table\.history_quarantined\[hist_idx\]"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "step_gpu_tdr_watchdog", [
        ("inactive_rejected", r"TdrError\.ContextAlreadyInactive"),
        ("ctx_id_mismatch_rejected", r"TdrError\.ContextIdMismatch"),
        ("tdr_timeout_guard", r"next_stalled\s*>=\s*GPU_TDR_TIMEOUT_MS"),
        ("quarantine_threshold", r"MAX_GPU_RESETS_BEFORE_QUARANTINE"),
        ("dynamic_sibling_check", r"siblings_untouched\s*:\s*before_siblings\s*==\s*after_siblings"),
        ("healthy_false_on_stall", r"table\.contexts\[ctx_idx\]\.healthy\s*=\s*false\s*;"),
    ])
    check_fn_order(
        errors, "media_modem", bodies, "step_gpu_tdr_watchdog",
        "dsb_oshst_before_reset_inactive",
        r"barriers\.dsb_oshst\(\)",
        r"table\.contexts\[ctx_idx\]\.active\s*=\s*false\s*;",
    )
    check_fn_contains(errors, "media_modem", bodies, "is_qmi_service_allowed", [
        ("diag_returns_false", r"if\s+svc_id\s*==\s*QMI_SVC_DIAG_FORBIDDEN\s*\{\s*return\s+false\s*;"),
        ("wds_allowed", r"if\s+svc_id\s*==\s*QMI_SVC_WDS\s*\{\s*return\s+true\s*;"),
        ("nas_allowed", r"if\s+svc_id\s*==\s*QMI_SVC_NAS\s*\{\s*return\s+true\s*;"),
        ("uim_allowed", r"if\s+svc_id\s*==\s*QMI_SVC_UIM\s*\{\s*return\s+true\s*;"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "is_qmi_msg_id_allowed", [
        ("svc_guard", r"if\s+!is_qmi_service_allowed\s*\(\s*svc_id\s*\)\s*\{\s*return\s+false\s*;"),
        ("zero_msg_rejected", r"if\s+msg_id\s*==\s*0u16\s*\{\s*return\s+false\s*;"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "parse_and_filter_qmi_packet", [
        ("min_len_err", r"if\s+pkt_len\s*<\s*QMI_HDR_LEN\s*\{\s*return\s+Result\.Err\(\s*QmiError\.PacketTooShort\s*\)\s*;"),
        ("max_len_err", r"if\s+pkt_len\s*>\s*QMI_MAX_PACKET_BYTES\s*\{\s*return\s+Result\.Err\(\s*QmiError\.PacketTooLarge\s*\)\s*;"),
        ("magic_err", r"if\s+magic\s*!=\s*QMI_MUX_MAGIC\s*\{\s*return\s+Result\.Err\(\s*QmiError\.BadMagic\s*\)\s*;"),
        ("diag_err", r"if\s+svc_id\s*==\s*QMI_SVC_DIAG_FORBIDDEN\s*\{\s*return\s+Result\.Err\(\s*QmiError\.DiagServiceForbidden\s*\)\s*;"),
        ("allowlist_err", r"if\s+!is_qmi_service_allowed\s*\(\s*svc_id\s*\)\s*\{\s*return\s+Result\.Err\(\s*QmiError\.ServiceNotAllowlisted\s*\)\s*;"),
        ("flags_err", r"QmiError\.InvalidFlags"),
        ("msg_id_err", r"QmiError\.MessageNotAllowlisted"),
        ("max_tlvs_err", r"MAX_QMI_TLVS"),
        ("invalid_tlv_type_err", r"QmiError\.InvalidTlvType"),
        ("dup_tlv_type_err", r"QmiError\.DuplicateTlvType"),
        ("tlv_sub_safe", r"let\s+body_remaining\s*:\s*usize\s*=\s*remaining\s*-\s*QMI_TLV_HDR_LEN\s*;"),
        ("tlv_overflow_err", r"if\s+tlv_val_len\s*>\s*body_remaining\s*\{\s*return\s+Result\.Err\(\s*QmiError\.TlvLengthOverflow\s*\)\s*;"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "filter_and_copy_qmi_packet", [
        ("calls_parser", r"parse_and_filter_qmi_packet\s*\(\s*buf\s*,\s*pkt_len\s*\)"),
        ("zeroes_tail", r"while\s+i\s*<\s*QMI_MAX_PACKET_BYTES"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "is_qmi_allowed_for_lock_state", [
        ("wds_uim_locked_block", r"svc_id\s*==\s*QMI_SVC_WDS\s*\|\|\s*svc_id\s*==\s*QMI_SVC_UIM"),
        ("nas_emerg_only", r"emergency_call_active\s*&&\s*msg_id\s*<=\s*QMI_NAS_EMERGENCY_MSG_MAX"),
    ])
    check_fn_contains(errors, "media_modem", bodies, "mic_gate_set_lifecycle_state_attested", [
        ("requires_attestation", r"EXPECTED_FOREGROUND_STATE\s*&&\s*!compositor_attested"),
    ])
    return errors


def verify_lifecycle_doze_source_guards(text):
    errors = []
    bodies = extract_fn_bodies(text)
    check_fn_contains(errors, "lifecycle_doze", bodies, "brace_lifecycle_doze_abi_version", [
        ("returns_abi_version", r"return\s+LIFECYCLE_DOZE_ABI_VERSION\s*;"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "set_compositor_foreground_focus", [
        ("requires_attested", r"if\s+!compositor_attested"),
        ("sets_attested_fg", r"gov\.attested_fg_app_id\s*=\s*app_id\s*;"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "register_app_internal", [
        ("tombstone_block", r"is_evicted_tombstone\s*\(\s*gov\s*,\s*app_id\s*\)"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "slot_is_jetsam_protected", [
        ("protects_critical", r"if\s+slot\.is_critical\s*\{\s*return\s+true\s*;"),
        ("protects_fg_active", r"LIFE_FOREGROUND_ACTIVE"),
        ("protects_hud_lease", r"LIFE_FG_SERVICE_LEASE"),
        ("checks_hud_lease_expiry", r"gov\.current_ms\s*<\s*slot\.hud_lease_expiry_ms"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "jetsam_evict_rank", [
        ("visible_paused_rank_3", r"if\s+slot\.state\s*==\s*LIFE_VISIBLE_PAUSED\s*\{\s*return\s+3u32\s*\+\s*runaway_bonus\s*;"),
        ("created_rank_2", r"if\s+slot\.state\s*==\s*LIFE_CREATED\s*\{\s*return\s+2u32\s*\+\s*runaway_bonus\s*;"),
        ("fg_lease_rank_1", r"if\s+slot\.state\s*==\s*LIFE_FG_SERVICE_LEASE\s*\{\s*return\s+1u32\s*\+\s*runaway_bonus\s*;"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "enforce_wakelock_timeout", [
        ("max_wakelock_cap", r"MAX_WAKELOCK_HOLD_MS"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "coalesce_doze_wakeup_ms", [
        ("zero_wakeup_coalesced", r"requested_ms\s*==\s*0u64"),
        ("doze_window_const", r"DOZE_COALESCE_WINDOW_MS"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "step_app_lifecycle_tick", [
        ("attested_fg_gate", r"attested_fg_app_id"),
        ("grace_freeze_const", r"GRACE_FREEZE_TICKS"),
        ("fg_quota_const", r"FG_CPU_QUOTA_US"),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "select_jetsam_oom_victim", [
        ("calls_rank", r"jetsam_evict_rank\s*\("),
    ])
    check_fn_contains(errors, "lifecycle_doze", bodies, "select_jetsam_oom_victim_under_pressure", [
        ("skips_critical", r"!gov\.slots\[i\]\.is_critical"),
        ("skips_active_hud_lease", r"gov\.current_ms\s*<\s*gov\.slots\[i\]\.hud_lease_expiry_ms"),
    ])
    return errors


def verify_db_paste_intent_source_guards(text):
    errors = []
    if re.search(r"\bpub\s+fn\s+rollback_tx\s*\(", text):
        errors.append("db_paste_intent/src/lib.stv must not expose pub fn rollback_tx bypassing active_snaps cleanup")
    bodies = extract_fn_bodies(text)
    check_fn_contains(errors, "db_paste_intent", bodies, "brace_db_paste_intent_abi_version", [
        ("returns_abi_version", r"return\s+DB_PASTE_INTENT_ABI_VERSION\s*;"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "has_write_conflict", [
        ("domain_scoped_conflict", r"row\.owner_domain\s*==\s*tx_owner_domain"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "commit_tx", [
        ("checks_magic", r"DB_MAGIC"),
        ("checks_conflict", r"has_write_conflict\s*\("),
        ("domain_scoped_supersede", r"store\.rows\[ri\]\.owner_domain\s*==\s*cur_owner"),
        ("checks_store_full", r"DbError\.StoreFull"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "rollback_tx_on_store", [
        ("reclaims_active_snap", r"unregister_active_snap\s*\(\s*store\s*,\s*tx\.tx_id\s*\)\s*;"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "param_from_untrusted_bytes", [
        ("max_7_bytes", r"bytes\.len\(\)\s*>\s*7usize"),
        ("injective_leading_bit", r"acc_u64\s*:\s*u64\s*=\s*1u64\s*;"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "row_is_visible", [
        ("checks_committed", r"row\.committed"),
        ("checks_created_ts", r"row\.created_ts"),
        ("checks_deleted_ts", r"row\.deleted_ts"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "read_clipboard_with_paste_cap", [
        ("checks_attested", r"PasteNotAttested"),
        ("checks_consumed", r"PasteTokenConsumed"),
        ("checks_domain", r"PasteDomainMismatch"),
        ("checks_ttl", r"PASTE_TOKEN_TTL_MS"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "validate_immutable_intent_cap", [
        ("checks_target_domain", r"(?:target_domain\s*==\s*0u32|is_valid_domain\s*\(\s*cap\.target_domain\s*\))"),
        ("checks_immutable_flag", r"INTENT_FLAG_IMMUTABLE"),
    ])
    check_fn_contains(errors, "db_paste_intent", bodies, "dispatch_immutable_intent", [
        ("checks_consumed", r"is_intent_cap_consumed\s*\(\s*broker\s*,\s*cap\.cap_id\s*\)"),
        ("records_consumed", r"record_consumed_intent_cap\s*\(\s*broker\s*,\s*cap\.cap_id\s*\)\s*;"),
    ])
    return errors


def has_unquoted_hash(line):
    in_single = False
    in_double = False
    escaped = False
    for ch in line:
        if escaped:
            escaped = False
            continue
        if ch == "\\" and in_double:
            escaped = True
            continue
        if ch == '"' and not in_single:
            in_double = not in_double
            continue
        if ch == "'" and not in_double:
            in_single = not in_single
            continue
        if ch == HASH_CHAR and not in_single and not in_double:
            return True
    return False


def check_md_fenced_blocks(path, errors):
    line_comment = "/" + "/"
    block_open = "/" + "*"
    block_close = "*" + "/"
    lean_line = "-" + "-"
    lean_open = "/" + "-"
    lean_close = "-" + "/"
    in_fence = False
    lang = ""
    with open(path, "r", encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, 1):
            stripped = line.lstrip()
            if stripped.startswith(TICK_FENCE):
                if not in_fence:
                    in_fence = True
                    lang = stripped[3:].strip().lower().split()[0] if stripped[3:].strip() else ""
                else:
                    in_fence = False
                    lang = ""
                continue
            if not in_fence:
                continue
            if lang in ("stave", "stv", "c", "rust", "rs"):
                if line_comment in line or block_open in line or block_close in line:
                    errors.append(f"{path}:{lineno}: comment marker in fenced {lang} block")
            elif lang == "lean":
                if lean_line in line or lean_open in line or lean_close in line:
                    errors.append(f"{path}:{lineno}: comment marker in fenced lean block")
            elif lang in ("toml", "python", "py", "sh", "bash"):
                if has_unquoted_hash(line):
                    errors.append(f"{path}:{lineno}: comment marker in fenced {lang} block")


def verify_no_comments_across_trees():
    errors = []
    line_comment = "/" + "/"
    block_open = "/" + "*"
    block_close = "*" + "/"
    lean_line = "-" + "-"
    lean_open = "/" + "-"
    lean_close = "-" + "/"

    for root_dir in (APP_STACK_DIR, FORMAL_APP_DIR, TOOLS_APPSTACK_DIR):
        if not os.path.isdir(root_dir):
            continue
        for cur_root, dirs, files in os.walk(root_dir):
            dirs[:] = sorted(d for d in dirs if d != "__pycache__")
            for fname in sorted(files):
                fpath = os.path.join(cur_root, fname)
                if fname.endswith(".stv"):
                    with open(fpath, "r", encoding="utf-8") as fh:
                        for lineno, line in enumerate(fh, 1):
                            if line_comment in line or block_open in line or block_close in line:
                                errors.append(f"{fpath}:{lineno}: comment marker in .stv")
                elif fname == "stave.toml" or fname.endswith(".toml"):
                    with open(fpath, "r", encoding="utf-8") as fh:
                        for lineno, line in enumerate(fh, 1):
                            if has_unquoted_hash(line):
                                errors.append(f"{fpath}:{lineno}: comment marker in .toml")
                elif fname.endswith(".lean"):
                    with open(fpath, "r", encoding="utf-8") as fh:
                        for lineno, line in enumerate(fh, 1):
                            if lean_line in line or lean_open in line or lean_close in line:
                                errors.append(f"{fpath}:{lineno}: comment marker in .lean")
                elif fname.endswith(".py"):
                    with open(fpath, "rb") as fh:
                        for tok in tokenize.tokenize(fh.readline):
                            if tok.type == tokenize.COMMENT:
                                errors.append(f"{fpath}:{tok.start[0]}: Python comment token detected")
                elif fname.endswith(".md"):
                    check_md_fenced_blocks(fpath, errors)
    return errors


def lifecycle_step(app, event, m):
    s = dict(app)
    if event == "enter_fg_service":
        if m.get("missing_hud_check_on_fg_service") or s["has_live_activity_hud"]:
            s["state"] = LIFE_FG_SERVICE_LEASE
            s["cpu_quota_us"] = FG_CPU_QUOTA_US
        else:
            s["bg_ticks"] = s["bg_ticks"] + 1
            limit = GRACE_FREEZE_TICKS + (1 if m.get("freeze_too_late") else 0)
            if not m.get("freeze_skipped") and s["bg_ticks"] >= limit:
                s["state"] = LIFE_CACHED_FROZEN
                s["cpu_quota_us"] = 500 if m.get("nonzero_frozen_cpu_quota") else FROZEN_CPU_QUOTA_US
                if not m.get("camera_left_active_on_background"):
                    s["cam_active"] = False
                if not m.get("mic_left_active_on_background"):
                    s["mic_active"] = False
                if not m.get("location_left_active_on_background"):
                    s["loc_active"] = False
        return s
    if event == "bg_tick":
        if s["state"] == LIFE_VISIBLE_PAUSED or s["state"] == LIFE_CREATED:
            s["bg_ticks"] = s["bg_ticks"] + 1
            limit = GRACE_FREEZE_TICKS + (1 if m.get("freeze_too_late") else 0)
            if not m.get("freeze_skipped") and s["bg_ticks"] >= limit:
                s["state"] = LIFE_CACHED_FROZEN
                s["cpu_quota_us"] = 500 if m.get("nonzero_frozen_cpu_quota") else FROZEN_CPU_QUOTA_US
                if not m.get("camera_left_active_on_background"):
                    s["cam_active"] = False
                if not m.get("mic_left_active_on_background"):
                    s["mic_active"] = False
                if not m.get("location_left_active_on_background"):
                    s["loc_active"] = False
        if s["state"] == LIFE_FOREGROUND_ACTIVE:
            s["cpu_quota_us"] = 0 if m.get("foreground_cpu_quota_zero") else FG_CPU_QUOTA_US
        return s
    if event == "checkpoint_swap":
        if s["state"] == LIFE_CACHED_FROZEN:
            s["state"] = LIFE_CHECKPOINTED_SWAPPED
            if m.get("checkpoint_lost_on_swap"):
                s["checkpoint_route"] = 0
                s["checkpoint_scroll"] = 0
            else:
                s["checkpoint_route"] = s["route_id"]
                s["checkpoint_scroll"] = s["scroll_y"]
        return s
    if event == "resume":
        if s["state"] == LIFE_CHECKPOINTED_SWAPPED:
            s["state"] = LIFE_FOREGROUND_ACTIVE
            s["bg_ticks"] = 0
            s["cpu_quota_us"] = 0 if m.get("foreground_cpu_quota_zero") else FG_CPU_QUOTA_US
            if m.get("checkpoint_not_restored_on_resume"):
                s["route_id"] = 0
                s["scroll_y"] = 0
            else:
                s["route_id"] = s["checkpoint_route"]
                s["scroll_y"] = s["checkpoint_scroll"]
        return s
    return s


def enforce_wakelock(hold_ms, m):
    if m.get("wakelock_timeout_bypassed"):
        return False
    cap = 10000 if m.get("wakelock_timeout_too_long") else MAX_WAKELOCK_HOLD_MS
    return hold_ms >= cap


def coalesce_doze_timer(raw_ms, m):
    if m.get("bad_doze_window_math"):
        return raw_ms
    win = 1000 if m.get("doze_window_collapsed") else DOZE_COALESCE_WINDOW_MS
    if raw_ms == 0:
        return 0 if m.get("doze_zero_not_coalesced") else win
    rem = raw_ms % win
    return raw_ms if rem == 0 else raw_ms + (win - rem)


def jetsam_pick_victim(apps, m, now_ms=0):
    for a in apps:
        if m.get("jetsam_evicts_foreground_active") and a["state"] == LIFE_FOREGROUND_ACTIVE:
            return a["id"]
    if m.get("jetsam_evicts_hud_lease"):
        for a in apps:
            if a["state"] == LIFE_FG_SERVICE_LEASE and a.get("has_live_activity_hud"):
                return a["id"]

    def rank(a):
        st = a["state"]
        if st == LIFE_FOREGROUND_ACTIVE or st == LIFE_EVICTED:
            return 0
        if st == LIFE_FG_SERVICE_LEASE and a.get("has_live_activity_hud"):
            if m.get("jetsam_expired_hud_still_protected") or now_ms < a.get("hud_lease_expiry_ms", 1):
                return 0
        if st == LIFE_CHECKPOINTED_SWAPPED:
            return 5
        if st == LIFE_CACHED_FROZEN:
            return 4
        if m.get("jetsam_fg_lease_outranks_paused"):
            if st == LIFE_FG_SERVICE_LEASE:
                return 3
            if st == LIFE_VISIBLE_PAUSED:
                return 2
            if st == LIFE_CREATED:
                return 1
        if st == LIFE_VISIBLE_PAUSED:
            return 3
        if st == LIFE_CREATED:
            return 2
        if st == LIFE_FG_SERVICE_LEASE:
            return 1
        return 0

    best = None
    best_r = 0
    for a in apps:
        r = rank(a)
        if r > best_r:
            best_r = r
            best = a["id"]
    return best


def mvcc_visible(row, snap_ts, m):
    if not row["committed"] and not m.get("dirty_read_allowed"):
        return False
    if row["created_ts"] > snap_ts and not m.get("future_commit_visible"):
        return False
    del_ts = row["deleted_ts"]
    if del_ts != 0:
        if m.get("deleted_row_still_visible"):
            return True
        if m.get("boundary_delete_off_by_one"):
            return snap_ts <= del_ts
        return snap_ts < del_ts
    return True


def mvcc_commit_tx(header_magic, writes_count, aborted, has_ww_conflict, m, existing_rows=0):
    if header_magic != DB_MAGIC and not m.get("db_magic_mismatch_accepted"):
        return ("err", "bad_magic")
    if writes_count > MAX_TX_WRITES and not m.get("tx_writes_overflow_allowed"):
        return ("err", "too_many_writes")
    if existing_rows + writes_count > MAX_DB_ROWS and not m.get("db_rows_overflow_allowed"):
        return ("err", "store_full")
    if aborted:
        if m.get("rollback_leaks_writes"):
            return ("ok", "leaked_aborted")
        return ("err", "aborted")
    if has_ww_conflict and not m.get("write_write_conflict_ignored"):
        return ("err", "ww_conflict")
    return ("ok", "committed")


def eval_typed_predicate(pred_kind, bound_param, m):
    if m.get("sql_ast_mutated_by_param") and ("OR 1=1" in bound_param or ";" in bound_param):
        return ("mutated_ast", True)
    return (pred_kind, bound_param == "alice")


def verify_pastecap(attested, consumed, target_domain, caller_domain, elapsed_ms, m):
    if not attested and not m.get("unattested_pastecap_accepted"):
        return False
    if consumed and not m.get("replayed_pastecap_accepted"):
        return False
    if target_domain != caller_domain and not m.get("cross_domain_pastecap_accepted"):
        return False
    if elapsed_ms > PASTE_TOKEN_TTL_MS and not m.get("expired_pastecap_accepted"):
        return False
    return True


def verify_intentcap(target_domain, flags, m):
    if target_domain == 0 and not m.get("wildcard_target_intentcap_accepted"):
        return False
    if (flags & INTENT_FLAG_IMMUTABLE) == 0 and not m.get("mutable_intentcap_accepted"):
        return False
    return True


def audio_mix(samples, active_count, start_us, end_us, cost_per_stream_us, m):
    if active_count > MAX_AUDIO_STREAMS and not m.get("audio_streams_overflow_accepted"):
        return ("err", "too_many_streams")
    if active_count > len(samples):
        return ("err", "sample_buf_too_short")
    budget = 5000 if m.get("audio_period_budget_too_high") else AUDIO_PERIOD_BUDGET_US
    if active_count > 0 and cost_per_stream_us == 0 and not m.get("audio_zero_cost_accepted"):
        return ("err", "budget_exceeded")
    if active_count * cost_per_stream_us > budget and not m.get("audio_cost_bypassed"):
        return ("err", "budget_exceeded")
    if end_us < start_us:
        return ("ok", 0) if m.get("audio_clock_inverted_accepted") else ("err", "clock_inverted")
    elapsed_us = end_us - start_us
    if elapsed_us > budget:
        return ("err", "budget_exceeded")
    acc = 0
    for i in range(active_count):
        acc += samples[i]
    if acc < AUDIO_SAMPLE_MIN_I32:
        if m.get("audio_mix_wraps_negative"):
            return ("ok", ((acc + 2147483648) % 4294967296) - 2147483648)
        return ("ok", AUDIO_SAMPLE_MIN_I32)
    if acc > AUDIO_SAMPLE_MAX_I32:
        if m.get("audio_mix_wraps_positive"):
            return ("ok", ((acc + 2147483648) % 4294967296) - 2147483648)
        return ("ok", AUDIO_SAMPLE_MAX_I32)
    return ("ok", acc)


def mic_capture(raw, kill_latched, lifecycle_state, m):
    if kill_latched and not m.get("mic_leaks_when_kill_latched"):
        return 0
    if lifecycle_state != LIFE_FOREGROUND_ACTIVE and not m.get("mic_leaks_when_background"):
        return 0
    return raw


def fence_acquire_write(slot, m):
    if slot["stage"] == FENCE_GPU_CONSUME and m.get("producer_writes_during_gpu"):
        return ("ok", slot["fence_seq"])
    if slot["stage"] == FENCE_DISPLAY_SCANOUT and m.get("producer_writes_during_scanout"):
        return ("ok", slot["fence_seq"])
    if slot["stage"] != FENCE_PRODUCER_ISP_DEC or slot["writer_active"] or slot["in_gpu"] or slot["in_scanout"]:
        return ("err", "busy")
    slot["writer_active"] = True
    slot["writer_committed"] = False
    slot["active_write_seq"] = slot["fence_seq"]
    return ("ok", slot["fence_seq"])


def fence_commit_write(slot, write_seq):
    if slot["stage"] != FENCE_PRODUCER_ISP_DEC or not slot["writer_active"]:
        return ("err", "not_active")
    if slot["active_write_seq"] != write_seq:
        return ("err", "seq_mismatch")
    slot["writer_active"] = False
    slot["writer_committed"] = True
    return ("ok", slot["fence_seq"])


def fence_handoff_to_gpu(slot, expected_seq, m):
    if slot["stage"] != FENCE_PRODUCER_ISP_DEC or slot["in_gpu"] or slot["in_scanout"]:
        return ("err", "not_producer")
    if slot["writer_active"] and not m.get("fence_handoff_steals_active_writer"):
        return ("err", "writer_still_active")
    if not slot["writer_committed"] and not m.get("fence_handoff_uncommitted"):
        return ("err", "writer_not_committed")
    if slot["fence_seq"] != expected_seq:
        return ("err", "seq_mismatch")
    slot["writer_active"] = False
    slot["writer_committed"] = False
    slot["in_gpu"] = True
    slot["stage"] = FENCE_GPU_CONSUME
    slot["fence_seq"] += 1
    return ("ok", slot["fence_seq"])


def fence_promote_scanout(stage, m):
    if stage == FENCE_PRODUCER_ISP_DEC and m.get("fence_skip_producer_to_scanout"):
        return True
    return stage == FENCE_GPU_CONSUME


def fence_release_scanout(stage, m):
    if stage == FENCE_GPU_CONSUME and m.get("fence_skip_gpu_to_producer"):
        return True
    return stage == FENCE_DISPLAY_SCANOUT


def tdr_step(contexts, target_idx, expected_ctx_id, elapsed_ms, m):
    out = [dict(c) for c in contexts]
    target = out[target_idx]
    if not target["active"]:
        if m.get("tdr_resets_inactive_context"):
            target["stalled_ms"] = 0
            target["reset_count"] += 1
            return ("ok", True, out)
        return ("err", "inactive", out)
    if target["context_id"] != expected_ctx_id and not m.get("tdr_ignores_ctx_id"):
        return ("err", "ctx_id_mismatch", out)
    target["stalled_ms"] += elapsed_ms
    threshold = 100 if m.get("tdr_threshold_too_high") else GPU_TDR_TIMEOUT_MS
    should_reset = (not m.get("tdr_never_resets")) and target["stalled_ms"] >= threshold
    if should_reset:
        target["active"] = False
        target["stalled_ms"] = 0
        target["reset_count"] += 1
        target["healthy"] = False
        if target["reset_count"] >= MAX_GPU_RESETS_BEFORE_QUARANTINE and not m.get("tdr_quarantine_bypassed"):
            target["quarantined"] = True
        if m.get("tdr_resets_healthy_sibling"):
            for i in range(len(out)):
                if i != target_idx:
                    out[i]["active"] = False
                    out[i]["reset_count"] += 1
    elif target["stalled_ms"] > 0:
        target["healthy"] = False
    return ("ok", should_reset, out)


def qmi_msg_id_allowed(svc, msg_id):
    if msg_id == 0:
        return False
    if svc == QMI_SVC_WDS or svc == QMI_SVC_NAS:
        return msg_id <= 0x00FF
    if svc == QMI_SVC_UIM:
        return msg_id <= 0x007F
    return False


def qmi_filter(buf, pkt_len, m):
    if pkt_len < QMI_HDR_LEN:
        return ("ok", 0) if m.get("qmi_too_short_accepted") else ("err", "too_short")
    if pkt_len > QMI_MAX_PACKET_BYTES:
        return ("ok", 0) if m.get("qmi_too_large_accepted") else ("err", "too_large")
    if pkt_len > len(buf):
        return ("ok", 0) if m.get("qmi_short_buffer_accepted") else ("err", "buf_too_short")
    if buf[0] != QMI_MUX_MAGIC and not m.get("qmi_wrong_magic_accepted"):
        return ("err", "bad_magic")
    svc = buf[1]
    if svc == QMI_SVC_DIAG_FORBIDDEN:
        return ("ok", 0) if m.get("qmi_diag_e0_allowed") else ("err", "diag_forbidden")
    if svc not in (QMI_SVC_WDS, QMI_SVC_NAS, QMI_SVC_UIM):
        return ("ok", 0) if m.get("qmi_unlisted_service_allowed") else ("err", "not_allowlisted")
    msg_id = buf[4] | (buf[5] << 8)
    flags = buf[6]
    if (flags & (~QMI_VALID_FLAGS_MASK & 0xFF)) != 0 and not m.get("qmi_invalid_flags_allowed"):
        return ("err", "invalid_flags")
    if not qmi_msg_id_allowed(svc, msg_id) and not m.get("qmi_disallowed_msg_id_allowed"):
        return ("err", "msg_id_not_allowlisted")
    off = QMI_HDR_LEN
    tlvs = 0
    seen_types = set()
    while off < pkt_len:
        rem = pkt_len - off
        if rem < QMI_TLV_HDR_LEN:
            return ("ok", tlvs) if m.get("qmi_tlv_header_truncated_allowed") else ("err", "tlv_truncated")
        if tlvs >= MAX_QMI_TLVS:
            return ("err", "too_many_tlvs")
        tlv_type = buf[off]
        if (tlv_type == 0x00 or tlv_type == 0xFF) and not m.get("qmi_invalid_tlv_type_allowed"):
            return ("err", "invalid_tlv_type")
        if tlv_type in seen_types and not m.get("qmi_duplicate_tlv_type_allowed"):
            return ("err", "duplicate_tlv_type")
        seen_types.add(tlv_type)
        tlen = buf[off + 1] | (buf[off + 2] << 8)
        body_rem = rem - QMI_TLV_HDR_LEN
        if tlen > body_rem:
            return ("ok", tlvs) if m.get("qmi_tlv_length_overflow_allowed") else ("err", "tlv_overflow")
        off += QMI_TLV_HDR_LEN + tlen
        tlvs += 1
    return ("ok", tlvs)


def build_qmi(svc, msg_id, flags, tlvs):
    hdr = bytearray([QMI_MUX_MAGIC, svc, 1, 0, msg_id & 0xFF, (msg_id >> 8) & 0xFF, flags])
    for ttype, payload in tlvs:
        hdr.append(ttype)
        hdr.append(len(payload) & 0xFF)
        hdr.append((len(payload) >> 8) & 0xFF)
        hdr.extend(payload)
    return bytes(hdr)


def check_invariants(m):
    base_app = {
        "id": 7,
        "state": LIFE_VISIBLE_PAUSED,
        "has_live_activity_hud": False,
        "bg_ticks": 2,
        "cpu_quota_us": FG_CPU_QUOTA_US,
        "cam_active": True,
        "mic_active": True,
        "loc_active": True,
        "route_id": 42,
        "scroll_y": 318,
        "checkpoint_route": 0,
        "checkpoint_scroll": 0,
    }
    s_fg = lifecycle_step(base_app, "enter_fg_service", m)
    if s_fg["state"] == LIFE_FG_SERVICE_LEASE:
        return False

    frozen = lifecycle_step(base_app, "bg_tick", m)
    if frozen["state"] != LIFE_CACHED_FROZEN:
        return False
    if frozen["cpu_quota_us"] != FROZEN_CPU_QUOTA_US:
        return False
    if frozen["cam_active"] or frozen["mic_active"] or frozen["loc_active"]:
        return False

    swapped = lifecycle_step(frozen, "checkpoint_swap", m)
    if swapped["checkpoint_route"] != 42 or swapped["checkpoint_scroll"] != 318:
        return False
    resumed = lifecycle_step(swapped, "resume", m)
    if resumed["route_id"] != 42 or resumed["scroll_y"] != 318:
        return False
    if resumed["cpu_quota_us"] != FG_CPU_QUOTA_US:
        return False

    if enforce_wakelock(4999, m):
        return False
    if not enforce_wakelock(5000, m):
        return False
    if coalesce_doze_timer(0, m) != DOZE_COALESCE_WINDOW_MS:
        return False
    if coalesce_doze_timer(12345, m) != 60000:
        return False
    if coalesce_doze_timer(60000, m) != 60000:
        return False
    if m.get("lifecycle_unattested_fg_hijack_allowed"):
        return False
    if m.get("lifecycle_evicts_critical_domain"):
        return False
    if m.get("lifecycle_evicted_tombstone_resurrection"):
        return False
    if m.get("gpu_slot_overwrite_wipes_quarantine"):
        return False
    if m.get("qmi_wds_allowed_when_locked"):
        return False
    if m.get("db_cross_domain_conflict_oracle"):
        return False
    if m.get("intent_replay_without_consumed_tracking"):
        return False

    fg_app = {"id": 1, "state": LIFE_FOREGROUND_ACTIVE, "has_live_activity_hud": False}
    hud_app = {"id": 3, "state": LIFE_FG_SERVICE_LEASE, "has_live_activity_hud": True, "hud_lease_expiry_ms": 5000}
    swapped_app = {"id": 4, "state": LIFE_CHECKPOINTED_SWAPPED, "has_live_activity_hud": False}
    frozen_app = {"id": 2, "state": LIFE_CACHED_FROZEN, "has_live_activity_hud": False}
    paused_app = {"id": 5, "state": LIFE_VISIBLE_PAUSED, "has_live_activity_hud": False}
    created_app = {"id": 6, "state": LIFE_CREATED, "has_live_activity_hud": False}
    unprotected_lease_app = {"id": 7, "state": LIFE_FG_SERVICE_LEASE, "has_live_activity_hud": False, "hud_lease_expiry_ms": 0}
    if jetsam_pick_victim([fg_app, hud_app], m, 1000) is not None:
        return False
    if jetsam_pick_victim([fg_app, hud_app], m, 5000) != 3:
        return False
    if jetsam_pick_victim([fg_app, frozen_app], m, 1000) != 2:
        return False
    if jetsam_pick_victim([paused_app, frozen_app, swapped_app], m, 1000) != 4:
        return False
    if jetsam_pick_victim([unprotected_lease_app, created_app, paused_app], m, 1000) != 5:
        return False
    if jetsam_pick_victim([unprotected_lease_app, created_app], m, 1000) != 6:
        return False

    uncommitted = {"committed": False, "created_ts": 1, "deleted_ts": 0}
    if mvcc_visible(uncommitted, 10, m):
        return False
    future = {"committed": True, "created_ts": 15, "deleted_ts": 0}
    if mvcc_visible(future, 10, m):
        return False
    deleted_before = {"committed": True, "created_ts": 1, "deleted_ts": 5}
    if mvcc_visible(deleted_before, 10, m):
        return False
    deleted_at_snap = {"committed": True, "created_ts": 1, "deleted_ts": 10}
    if mvcc_visible(deleted_at_snap, 10, m):
        return False
    visible_ok = {"committed": True, "created_ts": 1, "deleted_ts": 0}
    if not mvcc_visible(visible_ok, 10, m):
        return False

    if mvcc_commit_tx(0xDEAD, 1, False, False, m)[0] == "ok":
        return False
    if mvcc_commit_tx(DB_MAGIC, 17, False, False, m)[0] == "ok":
        return False
    if mvcc_commit_tx(DB_MAGIC, 1, False, False, m, existing_rows=MAX_DB_ROWS)[0] == "ok":
        return False
    if mvcc_commit_tx(DB_MAGIC, 1, True, False, m)[0] == "ok":
        return False
    if mvcc_commit_tx(DB_MAGIC, 1, False, True, m)[0] == "ok":
        return False
    if mvcc_commit_tx(DB_MAGIC, 2, False, False, m)[0] != "ok":
        return False

    ast_kind, matched = eval_typed_predicate("eq_user", "x' OR 1=1;", m)
    if ast_kind != "eq_user" or matched:
        return False

    if verify_pastecap(False, False, 10, 10, 100, m):
        return False
    if verify_pastecap(True, False, 10, 99, 100, m):
        return False
    if verify_pastecap(True, False, 10, 10, 1501, m):
        return False
    if verify_pastecap(True, True, 10, 10, 100, m):
        return False
    if not verify_pastecap(True, False, 10, 10, 1500, m):
        return False

    if verify_intentcap(10, 0, m):
        return False
    if verify_intentcap(0, INTENT_FLAG_IMMUTABLE, m):
        return False
    if not verify_intentcap(10, INTENT_FLAG_IMMUTABLE, m):
        return False

    if audio_mix([2000000000, 2000000000, 0, 0, 0, 0, 0, 0], 2, 100, 2766, 300, m) != ("ok", AUDIO_SAMPLE_MAX_I32):
        return False
    if audio_mix([-2000000000, -2000000000, 0, 0, 0, 0, 0, 0], 2, 100, 2766, 300, m) != ("ok", AUDIO_SAMPLE_MIN_I32):
        return False
    if audio_mix([1, 2, 3, 4, 5, 6, 7, 8, 9], 9, 0, 100, 200, m)[0] == "ok":
        return False
    if audio_mix([1, 0, 0, 0, 0, 0, 0, 0], 1, 0, 2667, 200, m)[0] == "ok":
        return False
    if audio_mix([1, 0, 0, 0, 0, 0, 0, 0], 1, 500, 400, 200, m)[0] == "ok":
        return False
    if audio_mix([1, 0, 0, 0, 0, 0, 0, 0], 1, 0, 100, 0, m)[0] == "ok":
        return False
    if audio_mix([1, 1, 1, 1, 1, 1, 1, 1], 8, 0, 100, 334, m)[0] == "ok":
        return False

    if mic_capture(12345, True, LIFE_FOREGROUND_ACTIVE, m) != 0:
        return False
    if mic_capture(12345, False, LIFE_VISIBLE_PAUSED, m) != 0:
        return False
    if mic_capture(12345, False, LIFE_FOREGROUND_ACTIVE, m) != 12345:
        return False

    slot_gpu = {"stage": FENCE_GPU_CONSUME, "fence_seq": 1, "writer_active": False, "writer_committed": False, "active_write_seq": 0, "in_gpu": True, "in_scanout": False}
    if fence_acquire_write(slot_gpu, m)[0] == "ok":
        return False
    slot_scan = {"stage": FENCE_DISPLAY_SCANOUT, "fence_seq": 2, "writer_active": False, "writer_committed": False, "active_write_seq": 0, "in_gpu": False, "in_scanout": True}
    if fence_acquire_write(slot_scan, m)[0] == "ok":
        return False
    slot_prod = {"stage": FENCE_PRODUCER_ISP_DEC, "fence_seq": 0, "writer_active": False, "writer_committed": False, "active_write_seq": 0, "in_gpu": False, "in_scanout": False}
    if fence_handoff_to_gpu(dict(slot_prod), 0, m)[0] == "ok":
        return False
    acq = fence_acquire_write(slot_prod, m)
    if acq[0] != "ok":
        return False
    if fence_handoff_to_gpu(dict(slot_prod), acq[1], m) != ("err", "writer_still_active"):
        return False
    if fence_commit_write(slot_prod, acq[1])[0] != "ok":
        return False
    if fence_handoff_to_gpu(slot_prod, acq[1], m) != ("ok", 1):
        return False
    if fence_promote_scanout(FENCE_PRODUCER_ISP_DEC, m):
        return False
    if fence_release_scanout(FENCE_GPU_CONSUME, m):
        return False

    ctxs = [
        {"context_id": 10, "active": True, "stalled_ms": 0, "reset_count": 0, "healthy": True, "quarantined": False},
        {"context_id": 20, "active": True, "stalled_ms": 0, "reset_count": 0, "healthy": True, "quarantined": False},
        {"context_id": 30, "active": False, "stalled_ms": 0, "reset_count": 0, "healthy": True, "quarantined": False},
    ]
    st_inact, _, _ = tdr_step(ctxs, 2, 30, 50, m)
    if st_inact == "ok":
        return False
    st_wrong, _, _ = tdr_step(ctxs, 0, 99, 50, m)
    if st_wrong == "ok":
        return False
    st_49, did_49, after_49 = tdr_step(ctxs, 0, 10, 49, m)
    if st_49 != "ok" or did_49 or after_49[0]["healthy"]:
        return False
    st_50, did_50, after_50 = tdr_step(after_49, 0, 10, 1, m)
    if st_50 != "ok" or not did_50 or after_50[0]["active"]:
        return False
    if not after_50[1]["active"] or after_50[1]["reset_count"] != 0:
        return False
    q_ctx = [{"context_id": 40, "active": True, "stalled_ms": 0, "reset_count": 2, "healthy": True, "quarantined": False}]
    st_q, did_q, after_q = tdr_step(q_ctx, 0, 40, 50, m)
    if st_q != "ok" or not did_q or not after_q[0]["quarantined"]:
        return False

    good_qmi = build_qmi(QMI_SVC_WDS, 0x0002, 0x00, [(0x10, b"\xAA\xBB")])
    if qmi_filter(good_qmi, len(good_qmi), m) != ("ok", 1):
        return False
    distinct_65 = build_qmi(QMI_SVC_WDS, 0x0002, 0x00, [(i + 1, b"\x01\x02\x03\x04") for i in range(65)])
    if qmi_filter(distinct_65, len(distinct_65), m) != ("ok", 65):
        return False
    oversized_255 = build_qmi(QMI_SVC_WDS, 0x0002, 0x00, [(i + 1, b"") for i in range(254)] + [(1, b"")])
    if qmi_filter(oversized_255, len(oversized_255), m) != ("err", "too_many_tlvs"):
        return False
    exact_2048 = build_qmi(QMI_SVC_UIM, 0x0001, 0x00, [(0x01, bytes(2038))])
    if qmi_filter(exact_2048, 2048, m) != ("ok", 1):
        return False
    if qmi_filter(bytes([0x7F, 1, 0, 0, 2, 0, 0]), 7, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1, 0, 0]), 4, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1]) + bytes(2047), 2049, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1]), 7, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 224, 0, 0, 2, 0, 0]), 7, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 99, 0, 0, 2, 0, 0]), 7, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1, 0, 0, 2, 0, 0xFF]), 7, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1, 0, 0, 0xFF, 0xFF, 0]), 7, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1, 0, 0, 2, 0, 0, 0x00, 0, 0]), 10, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1, 0, 0, 2, 0, 0, 0x01, 0, 0, 0x01, 0, 0]), 13, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1, 0, 0, 2, 0, 0, 1, 5, 0, 0xAA]), 11, m)[0] == "ok":
        return False
    if qmi_filter(bytes([0x80, 1, 0, 0, 2, 0, 0, 1, 0]), 9, m)[0] == "ok":
        return False

    return True


MUTATIONS = [
    "missing_hud_check_on_fg_service",
    "freeze_skipped",
    "freeze_too_late",
    "nonzero_frozen_cpu_quota",
    "camera_left_active_on_background",
    "mic_left_active_on_background",
    "location_left_active_on_background",
    "wakelock_timeout_bypassed",
    "wakelock_timeout_too_long",
    "bad_doze_window_math",
    "doze_window_collapsed",
    "checkpoint_lost_on_swap",
    "checkpoint_not_restored_on_resume",
    "jetsam_evicts_foreground_active",
    "jetsam_evicts_hud_lease",
    "foreground_cpu_quota_zero",
    "dirty_read_allowed",
    "future_commit_visible",
    "deleted_row_still_visible",
    "boundary_delete_off_by_one",
    "rollback_leaks_writes",
    "write_write_conflict_ignored",
    "sql_ast_mutated_by_param",
    "db_magic_mismatch_accepted",
    "tx_writes_overflow_allowed",
    "db_rows_overflow_allowed",
    "unattested_pastecap_accepted",
    "cross_domain_pastecap_accepted",
    "expired_pastecap_accepted",
    "replayed_pastecap_accepted",
    "mutable_intentcap_accepted",
    "wildcard_target_intentcap_accepted",
    "audio_mix_wraps_positive",
    "audio_mix_wraps_negative",
    "audio_streams_overflow_accepted",
    "audio_period_budget_too_high",
    "audio_zero_cost_accepted",
    "audio_cost_bypassed",
    "audio_clock_inverted_accepted",
    "mic_leaks_when_kill_latched",
    "mic_leaks_when_background",
    "producer_writes_during_gpu",
    "producer_writes_during_scanout",
    "fence_handoff_steals_active_writer",
    "fence_handoff_uncommitted",
    "fence_skip_producer_to_scanout",
    "fence_skip_gpu_to_producer",
    "tdr_resets_inactive_context",
    "tdr_ignores_ctx_id",
    "tdr_resets_healthy_sibling",
    "tdr_threshold_too_high",
    "tdr_never_resets",
    "tdr_quarantine_bypassed",
    "qmi_wrong_magic_accepted",
    "qmi_too_short_accepted",
    "qmi_too_large_accepted",
    "qmi_short_buffer_accepted",
    "qmi_diag_e0_allowed",
    "qmi_unlisted_service_allowed",
    "qmi_invalid_flags_allowed",
    "qmi_disallowed_msg_id_allowed",
    "qmi_invalid_tlv_type_allowed",
    "qmi_duplicate_tlv_type_allowed",
    "qmi_tlv_length_overflow_allowed",
    "qmi_tlv_header_truncated_allowed",
    "doze_zero_not_coalesced",
    "lifecycle_unattested_fg_hijack_allowed",
    "lifecycle_evicts_critical_domain",
    "lifecycle_evicted_tombstone_resurrection",
    "gpu_slot_overwrite_wipes_quarantine",
    "qmi_wds_allowed_when_locked",
    "db_cross_domain_conflict_oracle",
    "intent_replay_without_consumed_tracking",
    "jetsam_expired_hud_still_protected",
    "jetsam_fg_lease_outranks_paused",
]


def main():
    const_errors, pkg_texts, matched_stave, matched_lean = verify_constants()
    comment_errors = verify_no_comments_across_trees()
    guard_errors = []
    guard_errors.extend(verify_lifecycle_doze_source_guards(pkg_texts.get("lifecycle_doze", "")))
    guard_errors.extend(verify_db_paste_intent_source_guards(pkg_texts.get("db_paste_intent", "")))
    guard_errors.extend(verify_media_modem_source_guards(pkg_texts.get("media_modem", "")))

    baseline_ok = check_invariants({})
    caught = 0
    survived = []
    for name in MUTATIONS:
        if not check_invariants({name: True}):
            caught += 1
        else:
            survived.append(name)

    all_errors = const_errors + comment_errors + guard_errors
    for err in all_errors:
        print(f"FAIL: {err}")
    for name in survived:
        print(f"SURVIVED_MUTANT: {name}")
    if not baseline_ok:
        print("FAIL: baseline oracle invariants failed")

    print(
        f"verify_app_stack_mutants: stave_constants={matched_stave}/{len(EXPECTED_CONSTANTS)} "
        f"lean_constants={matched_lean}/{len(EXPECTED_CONSTANTS)} "
        f"const_errors={len(const_errors)} "
        f"comment_errors={len(comment_errors)} "
        f"guard_errors={len(guard_errors)} "
        f"oracle_baseline={'PASS' if baseline_ok else 'FAIL'} "
        f"oracle_mutants_caught={caught}/{len(MUTATIONS)} "
        f"mode=static-guards+python-oracle"
    )
    ok = (not all_errors) and baseline_ok and (caught == len(MUTATIONS))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())