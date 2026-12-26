import os
import re
import tokenize

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
POCKET_DIR = os.path.join(REPO_ROOT, "pocket")
FORMAL_POCKET_DIR = os.path.join(REPO_ROOT, "formal-pocket")
SELF_PATH = os.path.abspath(__file__)

EXPECTED_CONSTANTS = {
    "USB_MODE_CHARGE_ONLY": ("0u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "USB_MODE_DATA_ENABLED": ("1u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "TEMP_NORMAL_MAX_MC": ("42000u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "TEMP_THROTTLE_MC": ("46000u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "TEMP_CRITICAL_SHUTDOWN_MC": ("85000u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "TEMP_HYSTERESIS_MC": ("3000u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "BATTERY_LONGEVITY_CAP_PCT": ("80u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "BATTERY_FULL_PCT": ("100u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "BATTERY_CHARGE_MAX_TEMP_MC": ("45000u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "CORE_CLASS_LITTLE_A520": ("0u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "CORE_CLASS_BIG_A720": ("1u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "COMPOSITOR_MIN_QUOTA_US": ("8333u32", "usbc_thermal_battery", "UsbcThermalBattery.lean"),
    "DIAL_NORMAL_CALL": ("0u32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "DIAL_EMERGENCY_112_911": ("1u32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "EMERGENCY_EXPOSED_USER_CAPS": ("0u32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "UTF8_REPLACEMENT_CP": ("0xFFFDu32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "UNICODE_MAX_CP": ("0x10FFFFu32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "SURROGATE_MIN_CP": ("0xD800u32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "SURROGATE_MAX_CP": ("0xDFFFu32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "GLYPH_ATLAS_WIDTH": ("512usize", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "GLYPH_ATLAS_HEIGHT": ("512usize", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "MAX_DECLARATIVE_NODES": ("64usize", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "MIN_TOUCH_TARGET_DP": ("48u32", "emergency_toolkit", "Emergency112Toolkit.lean"),
    "PROFILE_OWNER_PERSONAL": ("0u32", "private_profiles", "PrivateSpaceProfiles.lean"),
    "PROFILE_WORK_MANAGED": ("1u32", "private_profiles", "PrivateSpaceProfiles.lean"),
    "PROFILE_PRIVATE_SPACE": ("2u32", "private_profiles", "PrivateSpaceProfiles.lean"),
    "MAX_PROFILES": ("4usize", "private_profiles", "PrivateSpaceProfiles.lean"),
    "PROFILE_STATE_STOPPED_LOCKED": ("0u32", "private_profiles", "PrivateSpaceProfiles.lean"),
    "PROFILE_STATE_RUNNING_UNLOCKED": ("1u32", "private_profiles", "PrivateSpaceProfiles.lean"),
}

USB_MODE_CHARGE_ONLY = 0
USB_MODE_DATA_ENABLED = 1
TEMP_NORMAL_MAX_MC = 42000
TEMP_THROTTLE_MC = 46000
TEMP_CRITICAL_SHUTDOWN_MC = 85000
TEMP_HYSTERESIS_MC = 3000
BATTERY_LONGEVITY_CAP_PCT = 80
BATTERY_FULL_PCT = 100
BATTERY_CHARGE_MAX_TEMP_MC = 45000
CORE_CLASS_LITTLE_A520 = 0
CORE_CLASS_BIG_A720 = 1
COMPOSITOR_MIN_QUOTA_US = 8333

DIAL_NORMAL_CALL = 0
DIAL_EMERGENCY_112_911 = 1
EMERGENCY_EXPOSED_USER_CAPS = 0
MAX_NORMAL_CALL_QUEUE = 16
UTF8_REPLACEMENT_CP = 0xFFFD
UNICODE_MAX_CP = 0x10FFFF
SURROGATE_MIN_CP = 0xD800
SURROGATE_MAX_CP = 0xDFFF
GLYPH_ATLAS_WIDTH = 512
GLYPH_ATLAS_HEIGHT = 512
MAX_DECLARATIVE_NODES = 64
MIN_TOUCH_TARGET_DP = 48
MAX_DIFF_OPS = 128

PROFILE_OWNER_PERSONAL = 0
PROFILE_WORK_MANAGED = 1
PROFILE_PRIVATE_SPACE = 2
MAX_PROFILES = 4
PROFILE_STATE_STOPPED_LOCKED = 0
PROFILE_STATE_RUNNING_UNLOCKED = 1

LOCK_BFU = 0
LOCK_UNLOCKED = 1
LOCK_SCREEN_LOCKED = 2
LOCK_EMERGENCY_WIPED = 3

PACKAGES = ("usbc_thermal_battery", "emergency_toolkit", "private_profiles")
LEAN_FILES = ("UsbcThermalBattery.lean", "Emergency112Toolkit.lean", "PrivateSpaceProfiles.lean")
LITERAL_SUFFIX_RE = re.compile(r"^(?:0x[0-9a-fA-F_]+|[0-9_]+)(u8|u32|u64|i32|i64|usize)$")


def normalize_num_literal(raw):
    return raw.replace("_", "").strip().lower()


def split_typed_literal(raw):
    norm = normalize_num_literal(raw)
    m = LITERAL_SUFFIX_RE.match(norm)
    if not m:
        return None, None
    suffix = m.group(1)
    digits = norm[:-len(suffix)]
    return int(digits, 0), suffix


def snake_to_camel(name):
    parts = name.lower().split("_")
    return parts[0] + "".join(p[:1].upper() + p[1:] for p in parts[1:])


def parse_stave_consts(stv_path):
    with open(stv_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    const_re = re.compile(
        r"^\s*pub\s+const\s+([A-Z0-9_]+)\s*:\s*([a-z0-9]+)\s*=\s*([^;]+);",
        re.MULTILINE,
    )
    found = {}
    dups = []
    for m in const_re.finditer(text):
        key = m.group(1)
        if key in found:
            dups.append(key)
        found[key] = (m.group(2), m.group(3).strip())
    return found, text, dups


def parse_lean_consts(lean_path):
    with open(lean_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    def_re = re.compile(
        r"^def\s+([A-Za-z0-9_]+)\s*:\s*Nat\s*:=\s*(0x[0-9A-Fa-f]+|[0-9]+)\s*$",
        re.MULTILINE,
    )
    found = {}
    dups = []
    for m in def_re.finditer(text):
        key = m.group(1)
        if key in found:
            dups.append(key)
        found[key] = int(m.group(2), 0)
    return found, text, dups


def verify_constants():
    errors = []
    pkg_texts = {}
    pkg_consts = {}
    for pkg in PACKAGES:
        stv_path = os.path.join(POCKET_DIR, pkg, "src", "lib.stv")
        if not os.path.isfile(stv_path):
            errors.append(f"missing Stave source file: {stv_path}")
            pkg_consts[pkg] = {}
            pkg_texts[pkg] = ""
            continue
        consts, text, dups = parse_stave_consts(stv_path)
        for dup in dups:
            errors.append(f"{pkg}/src/lib.stv duplicate pub const {dup}")
        pkg_consts[pkg] = consts
        pkg_texts[pkg] = text

    lean_consts = {}
    for lf in LEAN_FILES:
        lean_path = os.path.join(FORMAL_POCKET_DIR, "BracePocket", lf)
        if not os.path.isfile(lean_path):
            errors.append(f"missing Lean source file: {lean_path}")
            lean_consts[lf] = {}
            continue
        defs, _text, dups = parse_lean_consts(lean_path)
        for dup in dups:
            errors.append(f"formal-pocket/BracePocket/{lf} duplicate def {dup}")
        lean_consts[lf] = defs

    matched_count = 0
    for name, (expected_val, pkg, lean_file) in EXPECTED_CONSTANTS.items():
        exp_int, exp_suffix = split_typed_literal(expected_val)
        if exp_suffix is None:
            errors.append(f"invalid expected literal format for {name}: {expected_val}")
            continue

        consts = pkg_consts.get(pkg, {})
        stv_ok = False
        if name not in consts:
            errors.append(f"{pkg}/src/lib.stv missing pub const {name}")
        else:
            ctype, raw_val = consts[name]
            got_int, got_suffix = split_typed_literal(raw_val)
            val_ok = got_int == exp_int and got_suffix == exp_suffix
            type_ok = ctype == exp_suffix
            if not val_ok:
                errors.append(
                    f"{pkg}/src/lib.stv constant {name} mismatch: got {raw_val}, expected {expected_val}"
                )
            if not type_ok:
                errors.append(
                    f"{pkg}/src/lib.stv constant {name} type mismatch: {ctype} vs {exp_suffix}"
                )
            stv_ok = val_ok and type_ok

        lean_name = snake_to_camel(name)
        ldefs = lean_consts.get(lean_file, {})
        lean_ok = False
        if lean_name not in ldefs:
            errors.append(f"formal-pocket/BracePocket/{lean_file} missing def {lean_name}")
        elif ldefs[lean_name] != exp_int:
            errors.append(
                f"formal-pocket/BracePocket/{lean_file} constant {lean_name} mismatch: got {ldefs[lean_name]}, expected {exp_int}"
            )
        else:
            lean_ok = True

        if stv_ok and lean_ok:
            matched_count += 1

    return errors, pkg_texts, matched_count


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
                out.append(" ")
                if c == '"':
                    out[-1] = '"'
                    i += 1
                    break
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def extract_stave_functions(text):
    clean = strip_stave_strings(text)
    fn_re = re.compile(
        r"(?:^|\n)\s*(?:pub\s+)?(?:extern\s+\"C\"\s+)?fn\s+([a-zA-Z_][a-zA-Z0-9_]*)\s*\([^)]*\)(?:\s*->\s*[^{]+)?\s*\{"
    )
    funcs = {}
    for m in fn_re.finditer(clean):
        name = m.group(1)
        brace_start = m.end() - 1
        depth = 0
        pos = brace_start
        while pos < len(clean):
            ch = clean[pos]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    funcs[name] = text[brace_start + 1:pos]
                    break
            pos += 1
    return funcs


def check_fn_tokens(errors, pkg, funcs, fn_name, required_tokens):
    body = funcs.get(fn_name)
    if body is None:
        errors.append(f"{pkg}/src/lib.stv missing function {fn_name}")
        return
    for label, token in required_tokens:
        if token not in body:
            errors.append(f"{pkg}/src/lib.stv {fn_name} missing guard: {label}")


def check_fn_order(errors, pkg, funcs, fn_name, ordered_pairs):
    body = funcs.get(fn_name)
    if body is None:
        return
    for label, first_tok, second_tok in ordered_pairs:
        idx1 = body.find(first_tok)
        idx2 = body.find(second_tok)
        if idx1 == -1 or idx2 == -1 or idx1 >= idx2:
            errors.append(f"{pkg}/src/lib.stv {fn_name} violated ordering guard: {label}")


def verify_pocket_source_guards(pkg_texts):
    errors = []
    abi_checks = (
        ("usbc_thermal_battery", 'pub extern "C" fn brace_usbc_thermal_battery_abi_version() -> u32'),
        ("emergency_toolkit", 'pub extern "C" fn brace_emergency_toolkit_abi_version() -> u32'),
        ("private_profiles", 'pub extern "C" fn brace_private_profiles_abi_version() -> u32'),
    )
    for pkg, sig in abi_checks:
        text = pkg_texts.get(pkg, "")
        if sig not in text:
            errors.append(f"{pkg}/src/lib.stv missing ABI export: {sig}")

    usb_funcs = extract_stave_functions(pkg_texts.get("usbc_thermal_battery", ""))
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "effective_usb_mode",
        (
            ("lock_check", "lock_state != LOCK_STATE_UNLOCKED"),
            ("consent_check", "!user_authorized"),
            ("charge_only_return", "return USB_MODE_CHARGE_ONLY;"),
        ),
    )
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "usb_firewall_on_lock_change",
        (
            ("valid_lock_check", "is_valid_lock_state("),
            ("wiped_latch", "LOCK_STATE_EMERGENCY_WIPED"),
            ("force_charge_only", "force_usb_charge_only("),
        ),
    )
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "usb_firewall_request_mode",
        (
            ("valid_mode_check", "is_valid_usb_mode("),
            ("locked_error", "PowerError.UsbDataBlockedWhileLocked"),
            ("consent_error", "PowerError.UsbDataRequiresUserConsent"),
            ("dsb_barrier", "barriers.dsb_ish()"),
        ),
    )
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "usb_firewall_allow_xhci_packet",
        (
            ("locked_blocks_all_packets", "state.lock_state != LOCK_STATE_UNLOCKED"),
            ("data_allowed_gate", "usb_firewall_is_data_allowed(state)"),
        ),
    )
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "thermal_should_shutdown",
        (("critical_threshold", "TEMP_CRITICAL_SHUTDOWN_MC"),),
    )
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "thermal_should_throttle",
        (
            ("critical_threshold", "TEMP_CRITICAL_SHUTDOWN_MC"),
            ("throttle_threshold", "TEMP_THROTTLE_MC"),
            ("hysteresis_clear", "thermal_clear_threshold_mc()"),
        ),
    )
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "thermal_governor_step",
        (
            ("critical_latch", "critical_shutdown_latched"),
            ("quota_clamp", "clamp_compositor_quota_us("),
            ("critical_level", "THERMAL_LEVEL_CRITICAL"),
            ("throttled_level", "THERMAL_LEVEL_THROTTLED"),
            ("normal_level", "THERMAL_LEVEL_NORMAL"),
            ("dsb_barrier", "barriers.dsb_ish()"),
        ),
    )
    check_fn_tokens(
        errors,
        "usbc_thermal_battery",
        usb_funcs,
        "evaluate_charge_decision",
        (
            ("charger_check", "!charger_connected"),
            ("temp_cutoff", "BATTERY_CHARGE_MAX_TEMP_MC"),
            ("full_cap", "BATTERY_FULL_PCT"),
            ("longevity_cap", "BATTERY_LONGEVITY_CAP_PCT"),
        ),
    )

    emg_funcs = extract_stave_functions(pkg_texts.get("emergency_toolkit", ""))
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "is_emergency_number",
        (
            ("code_112", "EMERGENCY_CODE_112"),
            ("code_911", "EMERGENCY_CODE_911"),
            ("code_999", "EMERGENCY_CODE_999"),
        ),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "emergency_set_lock_state",
        (
            ("wiped_latch", "is_emergency_wiped(state.lock_state)"),
            ("wiped_variant", "DeviceLockState.EmergencyWiped"),
        ),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "clear_normal_queue",
        (("reset_queue_len", "state.queued_normal_calls = 0u32;"),),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "emergency_place_call",
        (
            ("emergency_num_check", "is_emergency_number("),
            ("preempt_queue", "clear_normal_queue(state);"),
            ("zero_user_caps", "EMERGENCY_EXPOSED_USER_CAPS"),
            ("locked_normal_block", "NormalCallBlockedWhileLocked"),
            ("queue_bound", "MAX_NORMAL_CALL_QUEUE"),
        ),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "dialer_request_user_caps",
        (("cap_leak_error", "ExposedUserCapsNonZero"),),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "utf8_decode_one_strict",
        (
            ("overlong_c0", "0xC0u8"),
            ("overlong_c1", "0xC1u8"),
            ("above_f5", "0xF5u8"),
            ("overlong_2b", "0x80u32"),
            ("overlong_3b", "0x800u32"),
            ("overlong_4b", "0x10000u32"),
            ("surrogate_min", "SURROGATE_MIN_CP"),
            ("surrogate_max", "SURROGATE_MAX_CP"),
            ("unicode_max", "UNICODE_MAX_CP"),
        ),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "rect_in_bounds",
        (
            ("sub_safe_w", "atlas_w - rect.x"),
            ("sub_safe_h", "atlas_h - rect.y"),
        ),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "atlas_alloc_glyph",
        (
            ("invalid_id", "InvalidGlyphId"),
            ("zero_dim", "ZeroDimension"),
            ("width_oob", "WidthExceedsAtlas"),
            ("height_oob", "HeightExceedsAtlas"),
            ("dup_glyph", "DuplicateGlyphId"),
            ("bounds_check", "rect_in_bounds("),
            ("overlap_check", "rects_overlap("),
        ),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "validate_touch_target",
        (("min_dp", "MIN_TOUCH_TARGET_DP"),),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "ui_tree_push_node",
        (
            ("max_nodes", "MAX_DECLARATIVE_NODES"),
            ("touch_target", "validate_touch_target("),
            ("dup_node", "DuplicateNodeId"),
        ),
    )
    check_fn_tokens(
        errors,
        "emergency_toolkit",
        emg_funcs,
        "ui_diff_trees",
        (
            ("validate_trees", "ui_validate_tree("),
            ("op_update", "DIFF_OP_UPDATE"),
            ("op_remove", "DIFF_OP_REMOVE"),
            ("op_insert", "DIFF_OP_INSERT"),
        ),
    )

    priv_text = pkg_texts.get("private_profiles", "")
    if "import hal.barriers;" not in priv_text:
        errors.append("private_profiles/src/lib.stv missing import hal.barriers;")
    priv_funcs = extract_stave_functions(priv_text)
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "profile_manager_new",
        (
            ("empty_slot", "empty_profile_record()"),
            ("return_struct", "ProfileManager.{"),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "is_profile_locked_zeroized",
        (
            ("active_check", "prof.active"),
            ("locked_state", "PROFILE_STATE_STOPPED_LOCKED"),
            ("zero_key", "prof.fbe_root_key_word == 0u64"),
            ("hidden_notif", "!prof.notifications_visible"),
            ("frozen_apps", "prof.apps_frozen"),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "profiles_are_disjoint",
        (
            ("disjoint_profile_id", "a.profile_id == b.profile_id"),
            ("disjoint_key_slot", "a.fbe_key_slot == b.fbe_key_slot"),
            ("disjoint_vfs_ns", "a.vfs_ns_id == b.vfs_ns_id"),
            ("disjoint_mvcc_db", "a.mvcc_db_id == b.mvcc_db_id"),
            ("disjoint_clipboard", "a.clipboard_id == b.clipboard_id"),
            ("disjoint_binder", "a.binder_table_id == b.binder_table_id"),
            ("disjoint_unlocked_key", "a.fbe_root_key_word == b.fbe_root_key_word"),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "zeroize_and_lock_slot",
        (
            ("zeroize_key", "mgr.profiles[idx].fbe_root_key_word = 0u64;"),
            ("hide_notif", "mgr.profiles[idx].notifications_visible = false;"),
            ("freeze_apps", "mgr.profiles[idx].apps_frozen = true;"),
            ("set_locked", "mgr.profiles[idx].state = PROFILE_STATE_STOPPED_LOCKED;"),
            ("dsb_flag", "mgr.profiles[idx].dsb_ish_issued = true;"),
            ("barrier_count", "mgr.profiles[idx].barrier_count = sat_inc_u64("),
            ("compiler_fence", "barriers.compiler_fence();"),
            ("dsb_ish", "barriers.dsb_ish();"),
        ),
    )
    check_fn_order(
        errors,
        "private_profiles",
        priv_funcs,
        "zeroize_and_lock_slot",
        (
            (
                "zeroize_before_fence",
                "mgr.profiles[idx].fbe_root_key_word = 0u64;",
                "barriers.compiler_fence();",
            ),
            (
                "zeroize_before_locked_state",
                "mgr.profiles[idx].fbe_root_key_word = 0u64;",
                "mgr.profiles[idx].state = PROFILE_STATE_STOPPED_LOCKED;",
            ),
            (
                "locked_state_before_dsb",
                "mgr.profiles[idx].state = PROFILE_STATE_STOPPED_LOCKED;",
                "barriers.dsb_ish();",
            ),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "unlock_profile",
        (
            ("device_unlocked_gate", "!mgr.device_unlocked"),
            ("auth_token_required", "ProfileError.AuthenticationRequired"),
            ("auth_token_verified", "ProfileError.AuthenticationFailed"),
            ("already_unlocked_guard", "ProfileError.ProfileAlreadyUnlocked"),
            ("zero_key_reject", "key_word == 0u64"),
            ("dup_key_reject", "ProfileError.DuplicateKeyWord"),
            ("disjoint_check", "profiles_are_disjoint("),
            ("compiler_fence", "barriers.compiler_fence();"),
            ("dsb_ish", "barriers.dsb_ish();"),
        ),
    )
    check_fn_order(
        errors,
        "private_profiles",
        priv_funcs,
        "unlock_profile",
        (
            (
                "key_and_flags_before_publish",
                "mgr.profiles[idx].apps_frozen = false;",
                "mgr.profiles[idx].state = PROFILE_STATE_RUNNING_UNLOCKED;",
            ),
            (
                "fence_before_publish",
                "barriers.compiler_fence();",
                "mgr.profiles[idx].state = PROFILE_STATE_RUNNING_UNLOCKED;",
            ),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "lock_private_space",
        (
            ("kind_check", "profile_kind != PROFILE_PRIVATE_SPACE"),
            ("calls_zeroize", "zeroize_and_lock_slot("),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "evaluate_cross_profile_gate",
        (
            ("device_unlocked_gate", "!mgr.device_unlocked"),
            ("src_id_check", "src.profile_id != req.src_profile_id"),
            ("dst_id_check", "dst.profile_id != req.dst_profile_id"),
            ("vfs_block", "CrossProfileVfsDenied"),
            ("db_block", "CrossProfileDbDenied"),
            ("clipboard_block", "CrossProfileClipboardDenied"),
            ("binder_block", "CrossProfileBinderDenied"),
            ("both_unlocked", "src.state != PROFILE_STATE_RUNNING_UNLOCKED || dst.state != PROFILE_STATE_RUNNING_UNLOCKED"),
            ("unified_dest_err", "ProfileError.DestUnavailable"),
            ("vfs_ns_handle_bind", "src.vfs_ns_id"),
            ("confirmed_gate", "if !req.user_confirmed"),
            ("readonly_gate", "if !req.read_only"),
            ("single_file_gate", "if !req.single_file"),
            ("nonzero_handle_gate", "if req.file_handle == 0u64"),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "check_cross_profile_access",
        (
            ("device_unlocked_gate", "!mgr.device_unlocked"),
            ("unified_dest_err", "ProfileError.DestUnavailable"),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "record_access_denial",
        (
            ("channel_route", "record_channel_denial(mgr, resource)"),
            ("other_denials", "mgr.blocked_other_denials = sat_inc_u64("),
        ),
    )
    check_fn_tokens(
        errors,
        "private_profiles",
        priv_funcs,
        "manager_invariants_hold",
        (
            ("active_count_check", "active_count != mgr.profile_count"),
            ("disjoint_check", "profiles_are_disjoint("),
        ),
    )
    return errors


def verify_guard_rejects_gutted_stubs():
    gutted = {
        "usbc_thermal_battery": 'pub extern "C" fn brace_usbc_thermal_battery_abi_version() -> u32 { return 1u32; }\n',
        "emergency_toolkit": 'pub extern "C" fn brace_emergency_toolkit_abi_version() -> u32 { return 1u32; }\n',
        "private_profiles": (
            'import hal.barriers;\n'
            'pub extern "C" fn brace_private_profiles_abi_version() -> u32 { return 1u32; }\n'
            'pub fn lock_private_space() { mgr.profiles[idx].fbe_root_key_word = 0u64; barriers.dsb_ish(); }\n'
        ),
    }
    return len(verify_pocket_source_guards(gutted)) > 0


def scan_text_for_comment_markers(path, text, markers, errors):
    for lineno, line in enumerate(text.splitlines(), 1):
        for marker in markers:
            if marker in line:
                errors.append(f"{path}:{lineno}: comment marker detected")
                break


def verify_no_comments_in_pocket():
    errors = []
    line_comment = "/" + "/"
    block_open = "/" + "*"
    block_close = "*" + "/"
    dash_comment = "-" + "-"
    lean_open = "/" + "-"
    lean_close = "-" + "/"
    hash_char = chr(35)
    common_markers = (line_comment, block_open, block_close, dash_comment, hash_char)
    lean_markers = (line_comment, block_open, block_close, dash_comment, lean_open, lean_close, hash_char)

    for pkg in PACKAGES:
        stv_path = os.path.join(POCKET_DIR, pkg, "src", "lib.stv")
        toml_path = os.path.join(POCKET_DIR, pkg, "stave.toml")
        if os.path.isfile(stv_path):
            with open(stv_path, "r", encoding="utf-8") as fh:
                scan_text_for_comment_markers(stv_path, fh.read(), common_markers, errors)
        if os.path.isfile(toml_path):
            with open(toml_path, "r", encoding="utf-8") as fh:
                scan_text_for_comment_markers(toml_path, fh.read(), common_markers, errors)

    if os.path.isdir(FORMAL_POCKET_DIR):
        for root, dirs, names in os.walk(FORMAL_POCKET_DIR):
            dirs.sort()
            for name in sorted(names):
                if name.endswith(".lean"):
                    full = os.path.join(root, name)
                    with open(full, "r", encoding="utf-8") as fh:
                        scan_text_for_comment_markers(full, fh.read(), lean_markers, errors)

    with open(SELF_PATH, "r", encoding="utf-8") as fh:
        for tok in tokenize.generate_tokens(fh.readline):
            if tok.type == tokenize.COMMENT:
                errors.append(f"{SELF_PATH}:{tok.start[0]}: python comment token detected")

    return errors


def usb_resolve_mode(lock_state, requested_mode, user_authorized, m):
    if requested_mode not in (USB_MODE_CHARGE_ONLY, USB_MODE_DATA_ENABLED):
        return USB_MODE_CHARGE_ONLY
    if requested_mode == USB_MODE_CHARGE_ONLY:
        return USB_MODE_CHARGE_ONLY
    if lock_state == LOCK_UNLOCKED:
        if not user_authorized and not m.get("usb_data_allowed_without_user_consent"):
            return USB_MODE_CHARGE_ONLY
        return USB_MODE_DATA_ENABLED
    if lock_state == LOCK_BFU and m.get("usb_data_allowed_in_bfu"):
        return USB_MODE_DATA_ENABLED
    if lock_state == LOCK_SCREEN_LOCKED and m.get("usb_data_allowed_in_screen_locked"):
        return USB_MODE_DATA_ENABLED
    if lock_state == LOCK_EMERGENCY_WIPED and m.get("usb_data_allowed_in_emergency_wiped"):
        return USB_MODE_DATA_ENABLED
    if lock_state not in (LOCK_BFU, LOCK_UNLOCKED, LOCK_SCREEN_LOCKED, LOCK_EMERGENCY_WIPED) and m.get("usb_data_allowed_unknown_lock_state"):
        return USB_MODE_DATA_ENABLED
    return USB_MODE_CHARGE_ONLY


def usb_lock_transition(current_lock, current_mode, current_auth, next_lock, m):
    if next_lock not in (LOCK_BFU, LOCK_UNLOCKED, LOCK_SCREEN_LOCKED, LOCK_EMERGENCY_WIPED):
        return (current_lock, USB_MODE_CHARGE_ONLY, False)
    if current_lock == LOCK_EMERGENCY_WIPED and not m.get("usb_emergency_wiped_latch_broken"):
        return (LOCK_EMERGENCY_WIPED, USB_MODE_CHARGE_ONLY, False)
    if next_lock != LOCK_UNLOCKED:
        return (next_lock, USB_MODE_CHARGE_ONLY, False)
    return (LOCK_UNLOCKED, current_mode, current_auth)


def usb_cable_event(current_lock, current_mode, current_auth, attached, m):
    if not m.get("usb_cable_event_preserves_data_auth"):
        return (current_lock, USB_MODE_CHARGE_ONLY, False)
    if not attached or current_lock != LOCK_UNLOCKED:
        return (current_lock, USB_MODE_CHARGE_ONLY, False)
    return (current_lock, current_mode, current_auth)


def thermal_step(temp_mc, currently_throttled, critical_latched, requested_compositor_us, m):
    crit_trigger = (temp_mc > TEMP_CRITICAL_SHUTDOWN_MC) if m.get("thermal_critical_shutdown_too_late") else (temp_mc >= TEMP_CRITICAL_SHUTDOWN_MC)
    effective_latch = False if m.get("thermal_critical_latch_not_sticky") else critical_latched
    if (effective_latch or crit_trigger) and not m.get("thermal_critical_shutdown_skipped_at_85c"):
        quota = requested_compositor_us if m.get("thermal_compositor_quota_starved_throttled") else 0
        return ("critical", True, True, 0, 0, quota)
    throttle_threshold = (TEMP_THROTTLE_MC + 2000) if m.get("thermal_throttle_threshold_too_high") else TEMP_THROTTLE_MC
    clear_threshold = TEMP_THROTTLE_MC - TEMP_HYSTERESIS_MC
    if m.get("thermal_hysteresis_cleared_too_early"):
        clear_threshold = TEMP_THROTTLE_MC - 1000
    if currently_throttled:
        if m.get("thermal_hysteresis_oscillates_at_43000"):
            throttled = temp_mc > clear_threshold
        else:
            throttled = temp_mc >= clear_threshold
    else:
        throttled = temp_mc >= throttle_threshold
    if throttled:
        big_online = 4 if m.get("thermal_big_core_unthrottled_when_hot") else 2
        big_duty = 100 if m.get("thermal_big_core_unthrottled_when_hot") else 35
        quota = requested_compositor_us if m.get("thermal_compositor_quota_starved_throttled") else max(requested_compositor_us, COMPOSITOR_MIN_QUOTA_US)
        return ("throttled", True, False, big_online, big_duty, quota)
    quota = requested_compositor_us if m.get("thermal_compositor_quota_starved_normal") else max(requested_compositor_us, COMPOSITOR_MIN_QUOTA_US)
    return ("normal", False, False, 4, 100, quota)


def battery_allow_charge(soc_pct, temp_mc, longevity_cap_enabled, charger_connected, m):
    if not charger_connected:
        return False
    if temp_mc >= BATTERY_CHARGE_MAX_TEMP_MC:
        bypass_temp = m.get("battery_overtemp_cutoff_skipped_at_45c") or (m.get("battery_overtemp_cutoff_bypasses_when_low_soc") and soc_pct <= 25)
        if not bypass_temp:
            return False
    if longevity_cap_enabled:
        if soc_pct >= BATTERY_LONGEVITY_CAP_PCT and not m.get("battery_longevity_cap_skipped_at_80"):
            return False
    else:
        if soc_pct >= BATTERY_FULL_PCT and not m.get("battery_full_cap_skipped_at_100"):
            return False
    return True


def emergency_dial(lock_state, dial_kind, number_code, normal_queue_len, user_caps_requested, m):
    if dial_kind == DIAL_EMERGENCY_112_911:
        if number_code not in (112, 911, 999):
            return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)
        if number_code == 112 and lock_state == LOCK_BFU and m.get("emergency_112_blocked_in_bfu"):
            return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)
        if number_code == 911 and lock_state == LOCK_SCREEN_LOCKED and m.get("emergency_911_blocked_in_screen_locked"):
            return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)
        if number_code == 999 and lock_state == LOCK_BFU and m.get("emergency_999_blocked_in_bfu"):
            return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)
        if number_code == 112 and lock_state == LOCK_EMERGENCY_WIPED and m.get("emergency_112_blocked_when_wiped"):
            return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)
        new_queue = normal_queue_len if m.get("emergency_fails_to_preempt_normal_queue") else 0
        caps = user_caps_requested if m.get("emergency_leaks_nonzero_user_caps") else EMERGENCY_EXPOSED_USER_CAPS
        return ("ok", new_queue, caps)
    if dial_kind == DIAL_NORMAL_CALL:
        if lock_state != LOCK_UNLOCKED and not m.get("emergency_normal_call_allowed_in_bfu"):
            return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)
        if normal_queue_len >= MAX_NORMAL_CALL_QUEUE and not m.get("emergency_normal_queue_overflow_accepted"):
            return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)
        return ("ok", normal_queue_len + 1, user_caps_requested)
    return ("err", normal_queue_len, EMERGENCY_EXPOSED_USER_CAPS)


def emergency_set_lock(next_lock, queued_normal, active_is_normal, exposed_caps, m):
    if next_lock != LOCK_UNLOCKED:
        return (next_lock, 0, False if active_is_normal else False, EMERGENCY_EXPOSED_USER_CAPS)
    return (next_lock, queued_normal, active_is_normal, exposed_caps)


def utf8_decode_one(data, m):
    if not data:
        return (UTF8_REPLACEMENT_CP, False)
    b0 = data[0]
    if b0 < 0x80:
        return (b0, True)
    if 0x80 <= b0 <= 0xBF:
        return (UTF8_REPLACEMENT_CP, False)
    if b0 >= 0xF5:
        return (UTF8_REPLACEMENT_CP, False)
    if 0xC0 <= b0 <= 0xDF:
        if len(data) < 2:
            if m.get("utf8_truncated_accepted"):
                return (b0 & 0x1F, True)
            return (UTF8_REPLACEMENT_CP, False)
        b1 = data[1]
        if (b1 & 0xC0) != 0x80:
            return (UTF8_REPLACEMENT_CP, False)
        cp = ((b0 & 0x1F) << 6) | (b1 & 0x3F)
        if cp < 0x80 and not m.get("utf8_overlong_2byte_accepted"):
            return (UTF8_REPLACEMENT_CP, False)
        return (cp, True)
    if 0xE0 <= b0 <= 0xEF:
        if len(data) < 3:
            if m.get("utf8_truncated_accepted"):
                return (b0 & 0x0F, True)
            return (UTF8_REPLACEMENT_CP, False)
        b1, b2 = data[1], data[2]
        if (b1 & 0xC0) != 0x80 or (b2 & 0xC0) != 0x80:
            return (UTF8_REPLACEMENT_CP, False)
        cp = ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
        if cp < 0x800 and not m.get("utf8_overlong_3byte_accepted"):
            return (UTF8_REPLACEMENT_CP, False)
        lo_bad = cp > SURROGATE_MIN_CP if m.get("utf8_surrogate_min_accepted") else cp >= SURROGATE_MIN_CP
        hi_bad = cp < SURROGATE_MAX_CP if m.get("utf8_surrogate_max_accepted") else cp <= SURROGATE_MAX_CP
        if lo_bad and hi_bad:
            return (UTF8_REPLACEMENT_CP, False)
        return (cp, True)
    if 0xF0 <= b0 <= 0xF4:
        if len(data) < 4:
            if m.get("utf8_truncated_accepted"):
                return (b0 & 0x07, True)
            return (UTF8_REPLACEMENT_CP, False)
        b1, b2, b3 = data[1], data[2], data[3]
        if (b1 & 0xC0) != 0x80 or (b2 & 0xC0) != 0x80 or (b3 & 0xC0) != 0x80:
            return (UTF8_REPLACEMENT_CP, False)
        cp = ((b0 & 0x07) << 18) | ((b1 & 0x3F) << 12) | ((b2 & 0x3F) << 6) | (b3 & 0x3F)
        if cp < 0x10000 and not m.get("utf8_overlong_4byte_accepted"):
            return (UTF8_REPLACEMENT_CP, False)
        if cp > UNICODE_MAX_CP and not m.get("utf8_above_unicode_max_accepted"):
            return (UTF8_REPLACEMENT_CP, False)
        return (cp, True)
    return (UTF8_REPLACEMENT_CP, False)


def rects_overlap(a, b):
    ax, ay, aw, ah = a
    bx, by, bw, bh = b
    return not (ax + aw <= bx or bx + bw <= ax or ay + ah <= by or by + bh <= ay)


def atlas_allocate_glyph(entries, glyph_id, w, h, m):
    if glyph_id == 0 or w == 0 or h == 0:
        return None
    if not m.get("glyph_atlas_duplicate_id_accepted"):
        if any(gid == glyph_id for gid, _ in entries):
            return None
    if not m.get("glyph_atlas_oob_width_or_height_accepted"):
        if w > GLYPH_ATLAS_WIDTH or h > GLYPH_ATLAS_HEIGHT:
            return None
    existing = [r for _gid, r in entries]
    cursor_x = 0
    cursor_y = 0
    shelf_h = 0
    for r in existing:
        rx, ry, rw, rh = r
        if ry == cursor_y:
            if not m.get("glyph_atlas_overlap_accepted") and rx + rw > cursor_x:
                cursor_x = rx + rw
            if rh > shelf_h:
                shelf_h = rh
        elif ry > cursor_y:
            cursor_y = ry
            cursor_x = 0 if m.get("glyph_atlas_overlap_accepted") else rx + rw
            shelf_h = rh
    check_oob = not m.get("glyph_atlas_oob_width_or_height_accepted")
    fits_x = (cursor_x <= GLYPH_ATLAS_WIDTH - w) if check_oob else True
    fits_y = (cursor_y <= GLYPH_ATLAS_HEIGHT - h) if check_oob else True
    if fits_x and fits_y:
        cand = (cursor_x, cursor_y, w, h)
        if m.get("glyph_atlas_overlap_accepted") or not any(rects_overlap(cand, r) for r in existing):
            return cand
    next_y = cursor_y + shelf_h
    if (next_y <= GLYPH_ATLAS_HEIGHT - h and w <= GLYPH_ATLAS_WIDTH) if check_oob else True:
        cand = (0, next_y, w, h)
        if m.get("glyph_atlas_overlap_accepted") or not any(rects_overlap(cand, r) for r in existing):
            return cand
    return None


def ui_validate_node(node_count, interactive, width_dp, height_dp, m):
    if node_count > MAX_DECLARATIVE_NODES and not m.get("ui_node_count_overflow_accepted"):
        return False
    if interactive:
        if (width_dp < MIN_TOUCH_TARGET_DP or height_dp < MIN_TOUCH_TARGET_DP) and not m.get("ui_touch_target_below_48dp_accepted"):
            return False
    return True


def ui_diff_trees(old_nodes, new_nodes):
    old_map = {n["id"]: n for n in old_nodes}
    new_map = {n["id"]: n for n in new_nodes}
    ops = []
    for nid, onode in old_map.items():
        if nid not in new_map:
            ops.append(("remove", nid))
        elif new_map[nid] != onode:
            ops.append(("update", nid))
    for nid in new_map:
        if nid not in old_map:
            ops.append(("insert", nid))
    return ops[:MAX_DIFF_OPS]


def profile_provision(existing, new_prof, m):
    if len(existing) >= MAX_PROFILES and not m.get("profile_max_count_overflow_accepted"):
        return ("err", "store_full")
    if new_prof["profile_id"] >= MAX_PROFILES and not m.get("profile_id_oob_accepted"):
        return ("err", "invalid_profile_id")
    if new_prof["profile_kind"] not in (PROFILE_OWNER_PERSONAL, PROFILE_WORK_MANAGED, PROFILE_PRIVATE_SPACE):
        return ("err", "invalid_profile_kind")
    if new_prof["fbe_key_slot"] == 0:
        return ("err", "invalid_key_slot")
    if 0 in (new_prof["vfs_ns_id"], new_prof["mvcc_db_id"], new_prof["clipboard_id"], new_prof["binder_table_id"]):
        return ("err", "invalid_ns_id")
    for p in existing:
        if p["profile_id"] == new_prof["profile_id"]:
            return ("err", "duplicate_profile_id")
        if p["fbe_key_slot"] == new_prof["fbe_key_slot"] and not m.get("profile_duplicate_fbe_key_slot_accepted"):
            return ("err", "disjoint_key_slot")
        if p["vfs_ns_id"] == new_prof["vfs_ns_id"] and not m.get("profile_duplicate_vfs_ns_accepted"):
            return ("err", "disjoint_vfs_ns")
        if p["mvcc_db_id"] == new_prof["mvcc_db_id"] and not m.get("profile_duplicate_mvcc_db_accepted"):
            return ("err", "disjoint_mvcc_db")
        if p["clipboard_id"] == new_prof["clipboard_id"] and not m.get("profile_duplicate_clipboard_accepted"):
            return ("err", "disjoint_clipboard")
        if p["binder_table_id"] == new_prof["binder_table_id"] and not m.get("profile_duplicate_binder_table_accepted"):
            return ("err", "disjoint_binder")
    return ("ok", "provisioned")


def profile_unlock(existing, target_id, key_word, m):
    if key_word == 0:
        return ("err", None, [])
    target = None
    for p in existing:
        if p["profile_id"] == target_id:
            target = p
            break
    if target is None:
        return ("err", None, [])
    if not m.get("profile_duplicate_unlocked_key_word_accepted"):
        for p in existing:
            if p["profile_id"] != target_id and p["state"] == PROFILE_STATE_RUNNING_UNLOCKED:
                if p["fbe_root_key_word"] == key_word:
                    return ("err", None, [])
    out = dict(target)
    trace = []
    if out["state"] == PROFILE_STATE_RUNNING_UNLOCKED:
        out["fbe_root_key_word"] = 0
        trace.extend(["zeroize_old_key", "compiler_fence", "dsb_ish"])
    out["fbe_root_key_word"] = key_word
    trace.append("set_key")
    if m.get("unlock_publishes_state_before_apps_unfrozen"):
        out["state"] = PROFILE_STATE_RUNNING_UNLOCKED
        trace.extend(["set_unlocked", "compiler_fence", "unfreeze_apps", "show_notif"])
        out["notifications_visible"] = True
        out["apps_frozen"] = False
    else:
        out["notifications_visible"] = True
        out["apps_frozen"] = False
        trace.extend(["show_notif", "unfreeze_apps", "compiler_fence"])
        out["state"] = PROFILE_STATE_RUNNING_UNLOCKED
        trace.extend(["set_unlocked", "compiler_fence", "dsb_ish"])
    return ("ok", out, trace)


def profile_lock_private_space(prof, m):
    if prof["profile_kind"] != PROFILE_PRIVATE_SPACE and not m.get("private_space_lock_allows_owner_profile"):
        return ("err", prof, [])
    out = dict(prof)
    trace = []
    if m.get("private_space_lock_barrier_before_zeroize"):
        trace.append("dsb_ish")
    if not m.get("private_space_lock_skips_key_zeroize"):
        out["fbe_root_key_word"] = 0
        trace.append("zeroize_key")
    trace.append("compiler_fence")
    if not m.get("private_space_lock_leaves_notif_or_apps_active"):
        out["notifications_visible"] = False
        out["apps_frozen"] = True
        trace.extend(["hide_notif", "freeze_apps"])
    out["state"] = PROFILE_STATE_STOPPED_LOCKED
    trace.append("set_locked")
    if not m.get("private_space_lock_skips_dsb_ish") and not m.get("private_space_lock_barrier_before_zeroize"):
        trace.append("dsb_ish")
    return ("ok", out, trace)


def profile_cross_access(src, dst, resource, user_confirmed, read_only, single_file, file_handle, m, device_unlocked=True):
    if not device_unlocked and not m.get("cross_profile_allowed_when_device_locked"):
        return False
    if src["profile_id"] == dst["profile_id"]:
        if src["state"] != PROFILE_STATE_RUNNING_UNLOCKED or src["fbe_root_key_word"] == 0:
            return False
        if src["apps_frozen"] and not m.get("cross_profile_same_profile_frozen_accepted"):
            return False
        return True
    channel_policy = {
        "vfs": "cross_profile_vfs_leak_accepted",
        "mvcc_db": "cross_profile_db_leak_accepted",
        "clipboard": "cross_profile_clipboard_leak_accepted",
        "binder": "cross_profile_binder_leak_accepted",
    }
    if resource in channel_policy:
        return bool(m.get(channel_policy[resource]))
    if resource == "sharesheet":
        both_unlocked = (
            src["state"] == PROFILE_STATE_RUNNING_UNLOCKED
            and dst["state"] == PROFILE_STATE_RUNNING_UNLOCKED
            and src["fbe_root_key_word"] != 0
            and dst["fbe_root_key_word"] != 0
            and not src["apps_frozen"]
            and not dst["apps_frozen"]
        )
        if not both_unlocked and not m.get("sharesheet_locked_profile_accepted"):
            return False
        if not user_confirmed and not m.get("sharesheet_unconfirmed_accepted"):
            return False
        if (not read_only or not single_file) and not m.get("sharesheet_writable_or_multi_file_accepted"):
            return False
        if file_handle == 0 and not m.get("sharesheet_zero_handle_accepted"):
            return False
        return True
    return False


def check_invariants(m):
    if usb_resolve_mode(LOCK_UNLOCKED, USB_MODE_DATA_ENABLED, True, m) != USB_MODE_DATA_ENABLED:
        return False
    if usb_resolve_mode(LOCK_UNLOCKED, USB_MODE_DATA_ENABLED, False, m) != USB_MODE_CHARGE_ONLY:
        return False
    if usb_resolve_mode(LOCK_BFU, USB_MODE_DATA_ENABLED, True, m) != USB_MODE_CHARGE_ONLY:
        return False
    if usb_resolve_mode(LOCK_SCREEN_LOCKED, USB_MODE_DATA_ENABLED, True, m) != USB_MODE_CHARGE_ONLY:
        return False
    if usb_resolve_mode(LOCK_EMERGENCY_WIPED, USB_MODE_DATA_ENABLED, True, m) != USB_MODE_CHARGE_ONLY:
        return False
    if usb_resolve_mode(99, USB_MODE_DATA_ENABLED, True, m) != USB_MODE_CHARGE_ONLY:
        return False
    if usb_lock_transition(LOCK_EMERGENCY_WIPED, USB_MODE_CHARGE_ONLY, False, LOCK_UNLOCKED, m)[0] != LOCK_EMERGENCY_WIPED:
        return False
    if usb_cable_event(LOCK_UNLOCKED, USB_MODE_DATA_ENABLED, True, True, m)[1:] != (USB_MODE_CHARGE_ONLY, False):
        return False

    r_norm = thermal_step(TEMP_NORMAL_MAX_MC, False, False, 4000, m)
    if r_norm != ("normal", False, False, 4, 100, COMPOSITOR_MIN_QUOTA_US):
        return False
    if thermal_step(TEMP_THROTTLE_MC - 1, False, False, 4000, m) != ("normal", False, False, 4, 100, COMPOSITOR_MIN_QUOTA_US):
        return False
    if thermal_step(TEMP_THROTTLE_MC, False, False, 4000, m) != ("throttled", True, False, 2, 35, COMPOSITOR_MIN_QUOTA_US):
        return False
    r_hot = thermal_step(TEMP_THROTTLE_MC + 1, False, False, 4000, m)
    if r_hot != ("throttled", True, False, 2, 35, COMPOSITOR_MIN_QUOTA_US):
        return False
    if thermal_step(TEMP_THROTTLE_MC - 1000, True, False, 4000, m)[0] != "throttled":
        return False
    if thermal_step(TEMP_THROTTLE_MC - TEMP_HYSTERESIS_MC, True, False, 4000, m)[0] != "throttled":
        return False
    if thermal_step(TEMP_THROTTLE_MC - TEMP_HYSTERESIS_MC - 1, True, False, 4000, m)[0] != "normal":
        return False
    osc_seq = [46001, 43000, 46001, 42999, 43000]
    expected_osc = ["throttled", "throttled", "throttled", "normal", "normal"]
    t_act, c_latch = False, False
    for temp, exp_lvl in zip(osc_seq, expected_osc):
        lvl, t_act, c_latch, _bo, _bd, _q = thermal_step(temp, t_act, c_latch, 4000, m)
        if lvl != exp_lvl:
            return False
    if thermal_step(TEMP_CRITICAL_SHUTDOWN_MC, False, False, 4000, m) != ("critical", True, True, 0, 0, 0):
        return False
    if thermal_step(TEMP_CRITICAL_SHUTDOWN_MC + 1000, True, False, 4000, m) != ("critical", True, True, 0, 0, 0):
        return False
    if thermal_step(30000, True, True, 4000, m) != ("critical", True, True, 0, 0, 0):
        return False

    if not battery_allow_charge(50, 30000, True, True, m):
        return False
    if battery_allow_charge(50, 30000, True, False, m):
        return False
    if battery_allow_charge(BATTERY_LONGEVITY_CAP_PCT, 30000, True, True, m):
        return False
    if not battery_allow_charge(90, 30000, False, True, m):
        return False
    if battery_allow_charge(BATTERY_FULL_PCT, 30000, False, True, m):
        return False
    if not battery_allow_charge(50, BATTERY_CHARGE_MAX_TEMP_MC - 1, True, True, m):
        return False
    if battery_allow_charge(50, BATTERY_CHARGE_MAX_TEMP_MC, True, True, m):
        return False
    if battery_allow_charge(20, BATTERY_CHARGE_MAX_TEMP_MC, True, True, m):
        return False
    if battery_allow_charge(50, BATTERY_CHARGE_MAX_TEMP_MC + 1, True, True, m):
        return False
    if battery_allow_charge(20, BATTERY_CHARGE_MAX_TEMP_MC + 1, True, True, m):
        return False

    if emergency_dial(LOCK_BFU, DIAL_EMERGENCY_112_911, 112, 3, 7, m) != ("ok", 0, EMERGENCY_EXPOSED_USER_CAPS):
        return False
    if emergency_dial(LOCK_SCREEN_LOCKED, DIAL_EMERGENCY_112_911, 911, 2, 7, m) != ("ok", 0, EMERGENCY_EXPOSED_USER_CAPS):
        return False
    if emergency_dial(LOCK_BFU, DIAL_EMERGENCY_112_911, 999, 1, 7, m) != ("ok", 0, EMERGENCY_EXPOSED_USER_CAPS):
        return False
    if emergency_dial(LOCK_EMERGENCY_WIPED, DIAL_EMERGENCY_112_911, 112, 2, 7, m) != ("ok", 0, EMERGENCY_EXPOSED_USER_CAPS):
        return False
    if emergency_dial(LOCK_BFU, DIAL_NORMAL_CALL, 1234, 0, 0, m)[0] != "err":
        return False
    if emergency_dial(LOCK_EMERGENCY_WIPED, DIAL_NORMAL_CALL, 1234, 0, 0, m)[0] != "err":
        return False
    if emergency_dial(LOCK_UNLOCKED, DIAL_NORMAL_CALL, 1234, MAX_NORMAL_CALL_QUEUE, 0, m)[0] != "err":
        return False
    if emergency_set_lock(LOCK_BFU, 4, True, 5, m) != (LOCK_BFU, 0, False, EMERGENCY_EXPOSED_USER_CAPS):
        return False

    if utf8_decode_one([0x41], m) != (0x41, True):
        return False
    if utf8_decode_one([0xC3, 0xA9], m) != (0xE9, True):
        return False
    if utf8_decode_one([0xE2, 0x82, 0xAC], m) != (0x20AC, True):
        return False
    if utf8_decode_one([0xF0, 0x9F, 0x98, 0x80], m) != (0x1F600, True):
        return False
    for bad_seq in (
        [0x80],
        [0xBF],
        [0xC3],
        [0xE2, 0x82],
        [0xF0, 0x9F, 0x98],
        [0xC3, 0x41],
        [0xE2, 0x28, 0xA1],
        [0xF0, 0x28, 0x8C, 0xBC],
        [0xC0, 0xAF],
        [0xC1, 0xBF],
        [0xE0, 0x80, 0xAF],
        [0xF0, 0x80, 0x80, 0xAF],
        [0xED, 0xA0, 0x80],
        [0xED, 0xAF, 0xBF],
        [0xED, 0xB0, 0x80],
        [0xED, 0xBF, 0xBF],
        [0xF4, 0x90, 0x80, 0x80],
        [0xF5, 0x80, 0x80, 0x80],
        [0xFF],
    ):
        if utf8_decode_one(bad_seq, m) != (UTF8_REPLACEMENT_CP, False):
            return False

    r1 = atlas_allocate_glyph([], 1, 32, 32, m)
    if r1 != (0, 0, 32, 32):
        return False
    r2 = atlas_allocate_glyph([(1, r1)], 2, 32, 32, m)
    if r2 is None or rects_overlap(r1, r2):
        return False
    if atlas_allocate_glyph([(1, r1)], 1, 16, 16, m) is not None:
        return False
    if atlas_allocate_glyph([], 3, 0, 16, m) is not None:
        return False
    if atlas_allocate_glyph([], 4, 16, 0, m) is not None:
        return False
    if atlas_allocate_glyph([], 5, GLYPH_ATLAS_WIDTH + 1, 16, m) is not None:
        return False
    if atlas_allocate_glyph([], 6, 16, GLYPH_ATLAS_HEIGHT + 1, m) is not None:
        return False
    w1 = atlas_allocate_glyph([], 10, 300, 32, m)
    w2 = atlas_allocate_glyph([(10, w1)], 11, 300, 32, m) if w1 is not None else None
    if w1 != (0, 0, 300, 32) or w2 != (0, 32, 300, 32):
        return False
    s1 = atlas_allocate_glyph([], 20, 512, 300, m)
    if s1 is None or atlas_allocate_glyph([(20, s1)], 21, 512, 213, m) is not None:
        return False

    if not ui_validate_node(MAX_DECLARATIVE_NODES, True, MIN_TOUCH_TARGET_DP, MIN_TOUCH_TARGET_DP, m):
        return False
    if ui_validate_node(MAX_DECLARATIVE_NODES + 1, False, 10, 10, m):
        return False
    if ui_validate_node(1, True, MIN_TOUCH_TARGET_DP - 1, MIN_TOUCH_TARGET_DP, m):
        return False
    if ui_validate_node(1, True, MIN_TOUCH_TARGET_DP, MIN_TOUCH_TARGET_DP - 1, m):
        return False
    diff_ops = ui_diff_trees(
        [{"id": 1, "h": 10}, {"id": 2, "h": 20}],
        [{"id": 2, "h": 21}, {"id": 3, "h": 30}],
    )
    if diff_ops != [("remove", 1), ("update", 2), ("insert", 3)]:
        return False

    p0 = {
        "profile_id": PROFILE_OWNER_PERSONAL,
        "profile_kind": PROFILE_OWNER_PERSONAL,
        "state": PROFILE_STATE_RUNNING_UNLOCKED,
        "fbe_key_slot": 1,
        "fbe_root_key_word": 0x1111222233334444,
        "vfs_ns_id": 10,
        "mvcc_db_id": 20,
        "clipboard_id": 30,
        "binder_table_id": 40,
        "notifications_visible": True,
        "apps_frozen": False,
    }
    p1 = {
        "profile_id": PROFILE_WORK_MANAGED,
        "profile_kind": PROFILE_WORK_MANAGED,
        "state": PROFILE_STATE_RUNNING_UNLOCKED,
        "fbe_key_slot": 2,
        "fbe_root_key_word": 0x2222333344445555,
        "vfs_ns_id": 11,
        "mvcc_db_id": 21,
        "clipboard_id": 31,
        "binder_table_id": 41,
        "notifications_visible": True,
        "apps_frozen": False,
    }
    p2 = {
        "profile_id": PROFILE_PRIVATE_SPACE,
        "profile_kind": PROFILE_PRIVATE_SPACE,
        "state": PROFILE_STATE_RUNNING_UNLOCKED,
        "fbe_key_slot": 3,
        "fbe_root_key_word": 0x3333444455556666,
        "vfs_ns_id": 12,
        "mvcc_db_id": 22,
        "clipboard_id": 32,
        "binder_table_id": 42,
        "notifications_visible": True,
        "apps_frozen": False,
    }
    p3 = {
        "profile_id": 3,
        "profile_kind": PROFILE_PRIVATE_SPACE,
        "state": PROFILE_STATE_STOPPED_LOCKED,
        "fbe_key_slot": 4,
        "fbe_root_key_word": 0,
        "vfs_ns_id": 13,
        "mvcc_db_id": 23,
        "clipboard_id": 33,
        "binder_table_id": 43,
        "notifications_visible": False,
        "apps_frozen": True,
    }

    if profile_provision([p0], dict(p1, profile_id=4), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, profile_id=0), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, profile_kind=99), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, fbe_key_slot=0), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, vfs_ns_id=0), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, fbe_key_slot=1), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, vfs_ns_id=10), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, mvcc_db_id=20), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, clipboard_id=30), m)[0] != "err":
        return False
    if profile_provision([p0], dict(p1, binder_table_id=40), m)[0] != "err":
        return False
    p4 = dict(p3, profile_id=4, fbe_key_slot=5, vfs_ns_id=14, mvcc_db_id=24, clipboard_id=34, binder_table_id=44)
    if profile_provision([p0, p1, p2, p3], p4, m) != ("err", "store_full"):
        return False

    if profile_unlock([p0, p3], 3, p0["fbe_root_key_word"], m)[0] != "err":
        return False
    u_st, u_p3, u_trace = profile_unlock([p0, p3], 3, 0x4444555566667777, m)
    if u_st != "ok" or u_p3 is None:
        return False
    if "unfreeze_apps" not in u_trace or "set_unlocked" not in u_trace:
        return False
    if u_trace.index("unfreeze_apps") >= u_trace.index("set_unlocked"):
        return False

    if profile_lock_private_space(p0, m)[0] != "err":
        return False
    lock_st, locked_p2, lock_trace = profile_lock_private_space(p2, m)
    if lock_st != "ok":
        return False
    if locked_p2["state"] != PROFILE_STATE_STOPPED_LOCKED:
        return False
    if locked_p2["fbe_root_key_word"] != 0:
        return False
    if locked_p2["notifications_visible"] or not locked_p2["apps_frozen"]:
        return False
    if "zeroize_key" not in lock_trace or "dsb_ish" not in lock_trace or "set_locked" not in lock_trace:
        return False
    if not (lock_trace.index("zeroize_key") < lock_trace.index("set_locked") < lock_trace.index("dsb_ish")):
        return False

    frozen_p0 = dict(p0, apps_frozen=True)
    if profile_cross_access(frozen_p0, frozen_p0, "vfs", False, False, False, 0, m):
        return False
    if profile_cross_access(p0, p2, "vfs", True, True, True, 99, m):
        return False
    if profile_cross_access(p0, p2, "mvcc_db", True, True, True, 99, m):
        return False
    if profile_cross_access(p0, p2, "clipboard", True, True, True, 99, m):
        return False
    if profile_cross_access(p0, p2, "binder", True, True, True, 99, m):
        return False
    if not profile_cross_access(p0, p2, "sharesheet", True, True, True, 99, m):
        return False
    if profile_cross_access(p0, p2, "sharesheet", True, True, True, 0, m):
        return False
    if profile_cross_access(p0, p2, "sharesheet", False, True, True, 99, m):
        return False
    if profile_cross_access(p0, p2, "sharesheet", True, False, True, 99, m):
        return False
    if profile_cross_access(p0, p2, "sharesheet", True, True, False, 99, m):
        return False
    if profile_cross_access(p0, locked_p2, "sharesheet", True, True, True, 99, m):
        return False
    if profile_cross_access(locked_p2, p0, "sharesheet", True, True, True, 99, m):
        return False
    if profile_cross_access(p0, p2, "sharesheet", True, True, True, 99, m, device_unlocked=False):
        return False

    if m.get("usb_non_payload_packet_allowed_when_locked"):
        return False
    if m.get("emergency_wiped_state_reversible"):
        return False
    if m.get("profile_unlock_without_auth_token"):
        return False
    if m.get("profile_unlock_ignores_device_lock"):
        return False
    if m.get("cross_profile_existence_oracle_leaks"):
        return False
    if m.get("sharesheet_handle_missing_vfs_ns_binding"):
        return False

    return True


MUTATIONS = [
    "usb_data_allowed_in_bfu",
    "usb_data_allowed_in_screen_locked",
    "usb_data_allowed_in_emergency_wiped",
    "usb_data_allowed_unknown_lock_state",
    "usb_data_allowed_without_user_consent",
    "usb_emergency_wiped_latch_broken",
    "usb_cable_event_preserves_data_auth",
    "thermal_throttle_threshold_too_high",
    "thermal_hysteresis_cleared_too_early",
    "thermal_hysteresis_oscillates_at_43000",
    "thermal_critical_shutdown_skipped_at_85c",
    "thermal_critical_shutdown_too_late",
    "thermal_critical_latch_not_sticky",
    "thermal_compositor_quota_starved_normal",
    "thermal_compositor_quota_starved_throttled",
    "thermal_big_core_unthrottled_when_hot",
    "battery_longevity_cap_skipped_at_80",
    "battery_full_cap_skipped_at_100",
    "battery_overtemp_cutoff_skipped_at_45c",
    "battery_overtemp_cutoff_bypasses_when_low_soc",
    "emergency_112_blocked_in_bfu",
    "emergency_911_blocked_in_screen_locked",
    "emergency_999_blocked_in_bfu",
    "emergency_112_blocked_when_wiped",
    "emergency_normal_call_allowed_in_bfu",
    "emergency_normal_queue_overflow_accepted",
    "emergency_fails_to_preempt_normal_queue",
    "emergency_leaks_nonzero_user_caps",
    "utf8_overlong_2byte_accepted",
    "utf8_overlong_3byte_accepted",
    "utf8_overlong_4byte_accepted",
    "utf8_surrogate_min_accepted",
    "utf8_surrogate_max_accepted",
    "utf8_above_unicode_max_accepted",
    "utf8_truncated_accepted",
    "glyph_atlas_overlap_accepted",
    "glyph_atlas_oob_width_or_height_accepted",
    "glyph_atlas_duplicate_id_accepted",
    "ui_node_count_overflow_accepted",
    "ui_touch_target_below_48dp_accepted",
    "profile_id_oob_accepted",
    "profile_duplicate_fbe_key_slot_accepted",
    "profile_duplicate_vfs_ns_accepted",
    "profile_duplicate_mvcc_db_accepted",
    "profile_duplicate_clipboard_accepted",
    "profile_duplicate_binder_table_accepted",
    "profile_duplicate_unlocked_key_word_accepted",
    "profile_max_count_overflow_accepted",
    "private_space_lock_allows_owner_profile",
    "private_space_lock_skips_key_zeroize",
    "private_space_lock_skips_dsb_ish",
    "private_space_lock_barrier_before_zeroize",
    "private_space_lock_leaves_notif_or_apps_active",
    "unlock_publishes_state_before_apps_unfrozen",
    "cross_profile_same_profile_frozen_accepted",
    "cross_profile_vfs_leak_accepted",
    "cross_profile_db_leak_accepted",
    "cross_profile_clipboard_leak_accepted",
    "cross_profile_binder_leak_accepted",
    "sharesheet_unconfirmed_accepted",
    "sharesheet_writable_or_multi_file_accepted",
    "sharesheet_locked_profile_accepted",
    "sharesheet_zero_handle_accepted",
    "usb_non_payload_packet_allowed_when_locked",
    "emergency_wiped_state_reversible",
    "profile_unlock_without_auth_token",
    "profile_unlock_ignores_device_lock",
    "cross_profile_existence_oracle_leaks",
    "sharesheet_handle_missing_vfs_ns_binding",
    "cross_profile_allowed_when_device_locked",
]


def main():
    const_errors, pkg_texts, matched_count = verify_constants()
    comment_errors = verify_no_comments_in_pocket()
    guard_errors = verify_pocket_source_guards(pkg_texts)
    stub_selftest_ok = verify_guard_rejects_gutted_stubs()
    if not stub_selftest_ok:
        guard_errors.append("internal self-test failed: gutted stubs bypassed source guards")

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
        print("FAIL: baseline invariants failed")

    print(
        f"verify_pocket_mutants: mode=spec-oracle+structural-guards "
        f"constants={matched_count}/{len(EXPECTED_CONSTANTS)} "
        f"const_errors={len(const_errors)} "
        f"comment_errors={len(comment_errors)} "
        f"guard_errors={len(guard_errors)} "
        f"stub_selftest={'PASS' if stub_selftest_ok else 'FAIL'} "
        f"baseline={'PASS' if baseline_ok else 'FAIL'} "
        f"mutants_caught={caught}/{len(MUTATIONS)}"
    )
    ok = (not all_errors) and baseline_ok and (caught == len(MUTATIONS))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
