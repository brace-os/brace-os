import os
import re
import shutil
import subprocess
import sys
import tokenize

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CAPSTONE_DIR = os.path.join(REPO_ROOT, "capstone")
FORMAL_DIR = os.path.join(REPO_ROOT, "formal-capstone", "BraceCapstone")
LINT_STAVE_PATH = os.path.join(REPO_ROOT, "tools", "lint_stave.py")
SELF_PATH = os.path.abspath(__file__)

EXPECTED_CONSTANTS = {
    "A11Y_TIER_NONE": ("0u32", "a11y_haptics", "a11yTierNone"),
    "A11Y_TIER_SYSTEM_SIGNED": ("1u32", "a11y_haptics", "a11yTierSystemSigned"),
    "A11Y_TIER_SIDELOADED_UNTRUSTED": ("2u32", "a11y_haptics", "a11yTierSideloadedUntrusted"),
    "SURFACE_CLASS_NORMAL": ("0u32", "a11y_haptics", "surfaceClassNormal"),
    "SURFACE_CLASS_PASSWORD_AUTH": ("1u32", "a11y_haptics", "surfaceClassPasswordAuth"),
    "SURFACE_CLASS_FINANCIAL_CONFIRM": ("2u32", "a11y_haptics", "surfaceClassFinancialConfirm"),
    "SURFACE_CLASS_PERMISSION_PORTAL": ("3u32", "a11y_haptics", "surfaceClassPermissionPortal"),
    "HAPTIC_MAX_AMP_Q16": ("65536i64", "a11y_haptics", "hapticMaxAmpQ16"),
    "HAPTIC_THERMAL_CUTOFF_MC": ("50000u32", "a11y_haptics", "hapticThermalCutoffMc"),
    "HAPTIC_MAX_BURST_MS": ("120u32", "a11y_haptics", "hapticMaxBurstMs"),
    "WV_JIT_DISABLED_WX_INTERP": ("0u32", "webview_sandbox", "wvJitDisabledWxInterp"),
    "WV_PROT_READ": ("1u32", "webview_sandbox", "wvProtRead"),
    "WV_PROT_WRITE": ("2u32", "webview_sandbox", "wvProtWrite"),
    "WV_PROT_EXEC": ("4u32", "webview_sandbox", "wvProtExec"),
    "MAX_WEB_ORIGINS": ("16usize", "webview_sandbox", "maxWebOrigins"),
    "OAUTH_STATE_NONCE_BYTES": ("32usize", "webview_sandbox", "oauthStateNonceBytes"),
    "OAUTH_DIGEST_BYTES": ("48usize", "webview_sandbox", "oauthDigestBytes"),
    "OAUTH_PKCE_METHOD_CNSA2_S384": ("2u32", "webview_sandbox", "oauthPkceMethodCnsa2S384"),
    "COOKIE_SAMESITE_STRICT": ("2u32", "webview_sandbox", "cookieSameSiteStrict"),
    "CSP_DEFAULT_DENY_INLINE": ("1u32", "webview_sandbox", "cspDefaultDenyInline"),
    "APP_ID_HOME_LAUNCHER": ("1u32", "core_apps", "appIdHomeLauncher"),
    "APP_ID_SYSTEM_SETTINGS": ("2u32", "core_apps", "appIdSystemSettings"),
    "APP_ID_DIALER_SMS": ("3u32", "core_apps", "appIdDialerSms"),
    "APP_ID_CAMERA_VIEWER": ("4u32", "core_apps", "appIdCameraViewer"),
    "APP_ID_FILES_CLEF_VIEWER": ("5u32", "core_apps", "appIdFilesClefViewer"),
    "APP_ID_LOCAL_APK_INSTALLER": ("6u32", "core_apps", "appIdLocalApkInstaller"),
    "MAX_LAUNCHER_SLOTS": ("32usize", "core_apps", "maxLauncherSlots"),
    "VIEWER_ALLOWED_NET_CAPS": ("0u32", "core_apps", "viewerAllowedNetCaps"),
    "INSTALLER_CONFIRM_DWELL_MS": ("250u32", "core_apps", "installerConfirmDwellMs"),
    "Z_SYSTEM_HUD": ("1000u32", "core_apps", "zSystemHud"),
}

SUPPLEMENTARY_CONSTANTS = {
    "HAPTIC_DETENT_THRESHOLD_PERMILLE": ("350u32", "a11y_haptics", "hapticDetentThresholdPermille"),
}

A11Y_TIER_NONE = 0
A11Y_TIER_SYSTEM_SIGNED = 1
A11Y_TIER_SIDELOADED_UNTRUSTED = 2

SURFACE_CLASS_NORMAL = 0
SURFACE_CLASS_PASSWORD_AUTH = 1
SURFACE_CLASS_FINANCIAL_CONFIRM = 2
SURFACE_CLASS_PERMISSION_PORTAL = 3

HAPTIC_MAX_AMP_Q16 = 65536
HAPTIC_THERMAL_CUTOFF_MC = 50000
HAPTIC_MAX_BURST_MS = 120
GESTURE_DETENT_PERMILLE = 350
HAPTIC_DETENT_PERMILLE_MAX = 1000

WV_JIT_DISABLED_WX_INTERP = 0
WV_PROT_READ = 1
WV_PROT_WRITE = 2
WV_PROT_EXEC = 4
MAX_WEB_ORIGINS = 16
OAUTH_STATE_NONCE_BYTES = 32
OAUTH_DIGEST_BYTES = 48
OAUTH_PKCE_METHOD_CNSA2_S384 = 2
COOKIE_SAMESITE_STRICT = 2
CSP_DEFAULT_DENY_INLINE = 1

APP_ID_HOME_LAUNCHER = 1
APP_ID_SYSTEM_SETTINGS = 2
APP_ID_DIALER_SMS = 3
APP_ID_CAMERA_VIEWER = 4
APP_ID_FILES_CLEF_VIEWER = 5
APP_ID_LOCAL_APK_INSTALLER = 6
MAX_LAUNCHER_SLOTS = 32
VIEWER_ALLOWED_NET_CAPS = 0
INSTALLER_CONFIRM_DWELL_MS = 250
Z_SYSTEM_HUD = 1000
MAX_SMS_PAYLOAD_BYTES = 160
MAX_VIEWER_PAGES = 4096

PACKAGES = ("a11y_haptics", "webview_sandbox", "core_apps")
LEAN_FILES = (
    ("a11y_haptics", "A11yAntiTrojanHaptics.lean"),
    ("webview_sandbox", "ZeroJitWebviewSandbox.lean"),
    ("core_apps", "CorePhoneApps.lean"),
)
TYPED_LIT_RE = re.compile(r"^(-?[0-9a-fx_]+)(u32|u64|i64|usize)$")
BANNED_LEAN_TOKENS = (
    "Mathlib",
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "extern",
    "implemented_by",
    "unsafe",
    "noncomputable",
    "partial",
    "opaque",
)
BANNED_LEAN_DIRECTIVES = (
    chr(35) + "eval",
    chr(35) + "check",
    chr(35) + "print",
    chr(35) + "reduce",
)


def normalize_num_literal(raw):
    return raw.replace("_", "").strip().lower()


def split_typed_literal(raw):
    norm = normalize_num_literal(raw)
    m = TYPED_LIT_RE.match(norm)
    if not m:
        return None, None
    return m.group(1), m.group(2)


def strip_double_quoted_strings(text):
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
                if c == "\n":
                    out.append("\n")
                    i += 1
                    break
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


def extract_stave_fn_bodies(text):
    bodies = {}
    code = strip_double_quoted_strings(text)
    sig_re = re.compile(
        r'(?m)^(?:pub\s+)?(?:extern\s+"[^"]*"\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\('
    )
    for m in sig_re.finditer(code):
        fn_name = m.group(1)
        brace_open = code.find("{", m.end())
        if brace_open == -1:
            continue
        depth = 0
        end = -1
        for i in range(brace_open, len(code)):
            if code[i] == "{":
                depth += 1
            elif code[i] == "}":
                depth -= 1
                if depth == 0:
                    end = i + 1
                    break
        if end != -1:
            bodies[fn_name] = text[brace_open:end]
    return bodies


def extract_stave_struct_bodies(text):
    structs = {}
    code = strip_double_quoted_strings(text)
    sig_re = re.compile(r"(?m)^(?:pub\s+)?struct\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")
    for m in sig_re.finditer(code):
        name = m.group(1)
        brace_open = code.find("{", m.start())
        depth = 0
        end = -1
        for i in range(brace_open, len(code)):
            if code[i] == "{":
                depth += 1
            elif code[i] == "}":
                depth -= 1
                if depth == 0:
                    end = i + 1
                    break
        if end != -1:
            structs[name] = text[brace_open:end]
    return structs


def parse_stave_consts(stv_path, errors):
    with open(stv_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    const_re = re.compile(
        r"^\s*pub\s+const\s+([A-Z0-9_]+)\s*:\s*([a-z0-9]+)\s*=\s*([^;]+);",
        re.MULTILINE,
    )
    found = {}
    for m in const_re.finditer(text):
        name = m.group(1)
        if name in found:
            errors.append(f"{stv_path}: duplicate pub const {name}")
        found[name] = (m.group(2), m.group(3).strip())
    return found, text


def parse_lean_defs(lean_path):
    with open(lean_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    def_re = re.compile(
        r"^\s*def\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(Nat|Int)\s*:=\s*(-?[0-9]+)\s*$",
        re.MULTILINE,
    )
    found = {}
    for m in def_re.finditer(text):
        found[m.group(1)] = (m.group(2), m.group(3))
    return found, text


def verify_constants():
    errors = []
    warnings = []
    pkg_texts = {}
    pkg_consts = {}
    for pkg in PACKAGES:
        stv_path = os.path.join(CAPSTONE_DIR, pkg, "src", "lib.stv")
        if not os.path.isfile(stv_path):
            errors.append(f"missing Stave source file: {stv_path}")
            pkg_consts[pkg] = {}
            pkg_texts[pkg] = ""
            continue
        consts, text = parse_stave_consts(stv_path, errors)
        pkg_consts[pkg] = consts
        pkg_texts[pkg] = text

    lean_texts = {}
    lean_defs = {}
    for pkg, fname in LEAN_FILES:
        lpath = os.path.join(FORMAL_DIR, fname)
        if not os.path.isfile(lpath):
            errors.append(f"missing Lean source file: {lpath}")
            lean_defs[pkg] = {}
            lean_texts[pkg] = ""
            continue
        defs, ltext = parse_lean_defs(lpath)
        lean_defs[pkg] = defs
        lean_texts[pkg] = ltext

    matched_count = 0
    for name, (expected_val, pkg, lean_name) in EXPECTED_CONSTANTS.items():
        ex_num, ex_suf = split_typed_literal(expected_val)
        consts = pkg_consts.get(pkg, {})
        stave_ok = False
        if name not in consts:
            errors.append(f"{pkg}/src/lib.stv missing pub const {name}")
        else:
            ctype, raw_val = consts[name]
            raw_num, raw_suf = split_typed_literal(raw_val)
            val_ok = raw_num == ex_num and raw_suf == ex_suf
            type_ok = ctype == ex_suf
            if not val_ok:
                errors.append(
                    f"{pkg}/src/lib.stv constant {name} mismatch: got {raw_val}, expected {expected_val}"
                )
            if not type_ok:
                errors.append(
                    f"{pkg}/src/lib.stv constant {name} type mismatch: {ctype} vs {ex_suf}"
                )
            stave_ok = val_ok and type_ok

        ldefs = lean_defs.get(pkg, {})
        lean_ok = False
        if lean_name not in ldefs:
            errors.append(f"formal-capstone missing def {lean_name} for {name}")
        else:
            ltype, lval = ldefs[lean_name]
            expected_ltype = "Int" if ex_suf == "i64" else "Nat"
            if lval != ex_num or ltype != expected_ltype:
                errors.append(
                    f"formal-capstone {lean_name} mismatch: got {ltype}:={lval}, expected {expected_ltype}:={ex_num}"
                )
            else:
                lean_ok = True

        if stave_ok and lean_ok:
            matched_count += 1

    for name, (expected_val, pkg, lean_name) in SUPPLEMENTARY_CONSTANTS.items():
        ex_num, ex_suf = split_typed_literal(expected_val)
        consts = pkg_consts.get(pkg, {})
        if name not in consts:
            errors.append(f"{pkg}/src/lib.stv missing supplementary pub const {name}")
        else:
            ctype, raw_val = consts[name]
            raw_num, raw_suf = split_typed_literal(raw_val)
            if raw_num != ex_num or raw_suf != ex_suf or ctype != ex_suf:
                errors.append(
                    f"{pkg}/src/lib.stv supplementary {name} mismatch: got {ctype}={raw_val}"
                )
        ldefs = lean_defs.get(pkg, {})
        if lean_name not in ldefs or ldefs[lean_name] != ("Nat", ex_num):
            errors.append(f"formal-capstone supplementary {lean_name} mismatch")

    return errors, warnings, pkg_texts, lean_texts, matched_count


def verify_lean_hygiene(lean_texts):
    errors = []
    warnings = []
    for pkg, fname in LEAN_FILES:
        text = lean_texts.get(pkg, "")
        if not text:
            continue
        for tok in BANNED_LEAN_TOKENS:
            if re.search(rf"\b{re.escape(tok)}\b", text):
                errors.append(f"{fname}: banned Lean token '{tok}'")
        for directive in BANNED_LEAN_DIRECTIVES:
            if directive in text:
                errors.append(f"{fname}: banned Lean directive '{directive}'")
        if "set_option autoImplicit false" not in text:
            warnings.append(f"F48-1 out-of-scope: {fname} missing 'set_option autoImplicit false'")
    return errors, warnings


def verify_cross_package_advisories(pkg_texts):
    warnings = []
    a11y_fns = extract_stave_fn_bodies(pkg_texts.get("a11y_haptics", ""))
    thermal_body = a11y_fns.get("haptic_thermal_tripped", "")
    if "temp_mc > HAPTIC_THERMAL_CUTOFF_MC" in thermal_body:
        warnings.append(
            "F48-2 out-of-scope: a11y_haptics.haptic_thermal_tripped uses '>' instead of '>='"
        )
    return warnings


def verify_no_comments_all():
    errors = []
    line_comment = "/" + "/"
    block_open = "/" + "*"
    block_close = "*" + "/"
    dash_comment = "-" + "-"
    hash_char = chr(35)
    for pkg in PACKAGES:
        stv_path = os.path.join(CAPSTONE_DIR, pkg, "src", "lib.stv")
        toml_path = os.path.join(CAPSTONE_DIR, pkg, "stave.toml")
        if os.path.isfile(stv_path):
            with open(stv_path, "r", encoding="utf-8") as fh:
                cleaned = strip_double_quoted_strings(fh.read())
            for lineno, line in enumerate(cleaned.splitlines(), 1):
                if line_comment in line or block_open in line or block_close in line or dash_comment in line or hash_char in line:
                    errors.append(f"{stv_path}:{lineno}: comment marker detected")
        if os.path.isfile(toml_path):
            with open(toml_path, "r", encoding="utf-8") as fh:
                cleaned = strip_double_quoted_strings(fh.read())
            for lineno, line in enumerate(cleaned.splitlines(), 1):
                if line_comment in line or block_open in line or block_close in line or dash_comment in line or hash_char in line:
                    errors.append(f"{toml_path}:{lineno}: comment marker detected")
    for _pkg, fname in LEAN_FILES:
        lpath = os.path.join(FORMAL_DIR, fname)
        if os.path.isfile(lpath):
            with open(lpath, "r", encoding="utf-8") as fh:
                cleaned = strip_double_quoted_strings(fh.read())
            for lineno, line in enumerate(cleaned.splitlines(), 1):
                if line_comment in line or block_open in line or block_close in line or dash_comment in line or ("/" + dash_comment) in line:
                    errors.append(f"{lpath}:{lineno}: comment marker detected")
    if os.path.isfile(SELF_PATH):
        with open(SELF_PATH, "rb") as fh:
            for tok in tokenize.tokenize(fh.readline):
                if tok.type == tokenize.COMMENT:
                    errors.append(f"{SELF_PATH}:{tok.start[0]}: python comment detected")
    return errors


FUNCTION_BODY_GUARDS = {
    "a11y_haptics": (
        ("brace_a11y_haptics_abi_version", ("return A11Y_HAPTICS_ABI_VERSION;",)),
        ("can_mint_a11y_cap", ("tier == A11Y_TIER_SYSTEM_SIGNED", "platform_signature_valid", "user_consent_granted")),
        ("surface_requires_redaction", ("surface_class == SURFACE_CLASS_PASSWORD_AUTH", "surface_class == SURFACE_CLASS_FINANCIAL_CONFIRM", "surface_class == SURFACE_CLASS_PERMISSION_PORTAL", "is_password_field")),
        ("surface_allows_inject", ("return surface_class == SURFACE_CLASS_NORMAL;",)),
        ("can_inject_a11y_action", ("if tier != A11Y_TIER_SYSTEM_SIGNED", "return false;", "return surface_class == SURFACE_CLASS_NORMAL;")),
        ("can_inject_a11y_action_node", ("is_password_field", "can_inject_a11y_action(tier, surface_class, is_obscured)")),
        ("evaluate_a11y_read", ("REDACTED_NODE_TOKEN", "A11Y_READ_DENIED", "A11Y_READ_REDACTED")),
        ("evaluate_a11y_read_checked", ("is_obscured", "A11Y_READ_DENIED", "REDACTED_NODE_TOKEN")),
        ("haptic_thermal_tripped", ("temp_mc == 0u32", "HAPTIC_THERMAL_CUTOFF_MC")),
        ("haptic_thermal_tripped_with_hysteresis", ("HAPTIC_THERMAL_CLEAR_MC", "temp_mc == 0u32")),
        ("haptic_controller_fire_detent_timed", ("HAPTIC_MIN_COOLDOWN_MS", "A11yError.HapticCooldownActive")),
    ),
    "webview_sandbox": (
        ("brace_webview_sandbox_abi_version", ("return WEBVIEW_SANDBOX_ABI_VERSION;",)),
        ("prot_is_wx_safe", ("!prot_is_rwx(prot)",)),
        ("register_origin", ("domain_id == 0u32", "WV_JIT_DISABLED_WX_INTERP", "COOKIE_SAMESITE_STRICT", "CSP_DEFAULT_DENY_INLINE", "MAX_WEB_ORIGINS", "barriers.compiler_fence()", "barriers.dsb_ish()")),
        ("is_strict_origin_policy", ("entry.is_https", "entry.port != 0u16")),
        ("check_origin_policy_access", ("WebviewError.JitForbidden", "WebviewError.CookiePolicyViolation", "WebviewError.CspPolicyViolation", "WebviewError.CrossOriginDenied")),
        ("validate_wx_page_transition", ("WebviewError.JitForbidden", "WebviewError.RwxMappingForbidden", "WebviewError.WriteToExecTransitionForbidden", "WebviewError.ExecPageMutationForbidden")),
        ("verify_pkce_method_cnsa2", ("method != OAUTH_PKCE_METHOD_CNSA2_S384", "WebviewError.ClassicalCryptoForbidden")),
        ("record_spent_nonce_digest", ("bloom_insert_digest(sb, &evicted);", "is_spent_nonce_digest_exact(sb, digest)")),
        ("verify_and_consume_oauth_callback_at", ("burn_oauth_flow_slot(sb, idx);", "OAuthFlowExpired", "verify_pkce_method_cnsa2(pkce_method)")),
        ("sha384_bytes", ("sha384_compress(", "while k < 6usize")),
        ("ct_bytes_eq_32", ("OAUTH_STATE_NONCE_BYTES", "barriers.compiler_fence()")),
        ("verify_oauth_state_pkce_ct", ("OAUTH_STATE_NONCE_BYTES", "OAUTH_DIGEST_BYTES", "sha384_bytes", "is_nonzero_bytes_48", "barriers.compiler_fence()", "barriers.csdb()", "WebviewError.OAuthCallbackVerificationFailed")),
    ),
    "core_apps": (
        ("brace_core_apps_abi_version", ("return CORE_APPS_ABI_VERSION;",)),
        ("home_launcher_init", ("barriers.compiler_fence()", "barriers.dsb_ish()")),
        ("launcher_set_private_space_unlocked", ("!user_authenticated", "CoreAppError.LauncherUnlockAuthRequired", "INSTALLER_CONFIRM_DWELL_MS", "CoreAppError.LauncherUnlockDwellTooShort")),
        ("sync_private_space_lock_state", ("launcher_set_private_space_unlocked", "settings.private_space_locked = !unlocked;", "barriers.dsb_ish()")),
        ("launcher_register_slot", ("app_id == 0u32", "CoreAppError.InvalidAppId", "CoreAppError.LauncherProfileMismatch", "CoreAppError.LauncherDuplicateSlot", "free_idx >= MAX_LAUNCHER_SLOTS", "CoreAppError.LauncherFull")),
        ("launcher_is_slot_visible", ("if slot.is_private_space && !launcher.private_space_unlocked", "return false;")),
        ("launcher_can_launch_slot", ("if slot.is_private_space && !launcher.private_space_unlocked", "CoreAppError.LauncherPrivateSpaceLocked")),
        ("settings_authorize_toggle", ("app_id != APP_ID_SYSTEM_SETTINGS", "CoreAppError.SettingsWrongApp", "!user_authenticated", "CoreAppError.SettingsAuthRequired", "INSTALLER_CONFIRM_DWELL_MS", "CoreAppError.SettingsDwellTooShort")),
        ("settings_try_set_webview_jit", ("if enabled", "return Result.Err(CoreAppError.SettingsPolicyImmutable);")),
        ("settings_try_allow_sideloaded_a11y", ("if allow", "return Result.Err(CoreAppError.SettingsPolicyImmutable);")),
        ("settings_try_disable_privacy_hud", ("if !enabled", "return Result.Err(CoreAppError.SettingsPolicyImmutable);")),
        ("settings_try_enable_remote_store", ("if !local_only", "return Result.Err(CoreAppError.SettingsRemoteStoreForbidden);")),
        ("is_emergency_dial_code", ("EMERGENCY_CODE_112", "EMERGENCY_CODE_911", "EMERGENCY_CODE_999")),
        ("authorize_dialer_sms_read", ("app_id != APP_ID_DIALER_SMS", "CoreAppError.DialerWrongApp", "profile_locked && target_is_private", "CoreAppError.DialerPrivateSpaceLocked")),
        ("dialer_sync_lock_state", ("LOCK_STATE_EMERGENCY_WIPED", "dialer.device_lock_state = next_lock_state;")),
        ("dialer_place_call", ("dialer_place_call_verified(dialer, APP_ID_DIALER_SMS, req)",)),
        ("dialer_place_call_verified", ("caller_app_id != APP_ID_DIALER_SMS", "dialer.device_lock_state == LOCK_STATE_UNLOCKED", "CoreAppError.DialerDeviceLocked", "dialer.active_call", "CoreAppError.DialerCallAlreadyActive")),
        ("dialer_send_sms", ("dialer_send_sms_verified(",)),
        ("dialer_send_sms_verified", ("caller_app_id != APP_ID_DIALER_SMS", "dialer.device_lock_state != LOCK_STATE_UNLOCKED", "CoreAppError.DialerDeviceLocked", "req.recipient_id == 0u32", "CoreAppError.DialerInvalidTarget", "MAX_SMS_PAYLOAD_BYTES", "CoreAppError.DialerSmsPayloadInvalid")),
        ("camera_check_capture_gate", ("cam.owner_app_id != APP_ID_CAMERA_VIEWER", "CoreAppError.CameraWrongApp", "!cam.foreground", "CoreAppError.CameraNotForeground", "!cam.lease_active", "CoreAppError.CameraLeaseInactive", "!cam.hud_visible", "CoreAppError.CameraHudNotVisible", "cam.hud_z_order < Z_SYSTEM_HUD", "CoreAppError.CameraHudZOrderTooLow", "cam.overlay_occludes_hud", "CoreAppError.CameraOverlayOccludesHud", "cam.active_sensor_id == 0u32", "CoreAppError.CameraInvalidSensor")),
        ("camera_capture_frame", ("camera_check_app_capture_gate(cam, app_id)",)),
        ("viewer_open_file", ("req.requested_net_caps != VIEWER_ALLOWED_NET_CAPS", "CoreAppError.ViewerNetCapDenied", "req.requested_network", "CoreAppError.ViewerNetworkRequested", "req.picker_handle == 0u64", "CoreAppError.ViewerInvalidHandle", "req.cap_revoked", "CoreAppError.ViewerCapRevoked", "!req.cap_user_granted", "CoreAppError.ViewerCapNotGranted", "!req.read_only || req.requested_write", "CoreAppError.ViewerWriteDenied", "!req.single_file", "CoreAppError.ViewerMultiFileDenied", "req.requested_file_id != req.cap_file_id", "CoreAppError.ViewerFileMismatch", "!req.is_pdf_or_image", "CoreAppError.ViewerUnsupportedFormat", "MAX_VIEWER_PAGES", "CoreAppError.ViewerInvalidPageCount")),
        ("viewer_open_file_verified", ("reg.caps[i].picker_handle == req.picker_handle", "is_supported_viewer_magic(magic_header)", "CoreAppError.ViewerUnsupportedFormat")),
        ("evaluate_install_request", ("!req.is_local_file || req.is_remote_store || req.has_marketplace_endpoint", "CoreAppError.InstallerMarketplaceForbidden", "is_core_app_id(req.target_app_id)", "CoreAppError.InstallerCoreAppProtected", "req.signer_digest == 0u64", "CoreAppError.InstallerInvalidSigner", "!req.physical_confirm", "CoreAppError.InstallerUnconfirmed", "INSTALLER_CONFIRM_DWELL_MS", "CoreAppError.InstallerDwellTooShort", "find_installed_app_idx(inst, req.target_app_id)", "!req.clean_data_consent", "CoreAppError.InstallerSignerSwitchRequiresCleanData", "req.version_code < existing.version_code", "CoreAppError.InstallerVersionDowngrade", "MAX_INSTALLED_APPS", "CoreAppError.InstallerTableFull")),
        ("execute_local_install", ("inst.records[slot_idx].has_data = false;", "inst.data_wipe_events = sat_inc_u64(inst.data_wipe_events);", "barriers.compiler_fence();", "barriers.dsb_ish();")),
    ),
}

CORE_STATE_STRUCTS = (
    "HomeLauncher",
    "SystemSettings",
    "DialerSms",
    "CameraViewer",
    "FilesClefViewer",
    "LocalApkInstaller",
)


def verify_capstone_source_guards(pkg_texts):
    errors = []
    abi_checks = (
        ("a11y_haptics", 'pub extern "C" fn brace_a11y_haptics_abi_version() -> u32'),
        ("webview_sandbox", 'pub extern "C" fn brace_webview_sandbox_abi_version() -> u32'),
        ("core_apps", 'pub extern "C" fn brace_core_apps_abi_version() -> u32'),
    )
    for pkg, sig in abi_checks:
        if sig not in pkg_texts.get(pkg, ""):
            errors.append(f"{pkg}/src/lib.stv missing ABI export: {sig}")

    if "import hal.barriers;" not in pkg_texts.get("core_apps", ""):
        errors.append("core_apps/src/lib.stv missing import hal.barriers;")

    wv_text = pkg_texts.get("webview_sandbox", "")
    for banned in ("SHA256_K", "sha256_compress", "sha256_bytes"):
        if banned in wv_text:
            errors.append(f"webview_sandbox/src/lib.stv contains forbidden classical identifier: {banned}")

    for pkg, guards in FUNCTION_BODY_GUARDS.items():
        fn_bodies = extract_stave_fn_bodies(pkg_texts.get(pkg, ""))
        for fn_name, snippets in guards:
            body = fn_bodies.get(fn_name)
            if body is None:
                errors.append(f"{pkg}/src/lib.stv missing function {fn_name}")
                continue
            for snip in snippets:
                if snip not in body:
                    errors.append(f"{pkg}/src/lib.stv:{fn_name} missing body guard: {snip}")

    core_structs = extract_stave_struct_bodies(pkg_texts.get("core_apps", ""))
    for sname in CORE_STATE_STRUCTS:
        sbody = core_structs.get(sname)
        if sbody is None:
            errors.append(f"core_apps/src/lib.stv missing state struct {sname}")
            continue
        if re.search(r"\bpub\s+[a-z_][a-z0-9_]*\s*:", sbody):
            errors.append(f"core_apps/src/lib.stv:{sname} exposes mutable pub field")

    return errors


SOURCE_MUTANTS = (
    ("src_a11y_mint_allow_all", "a11y_haptics", "return tier == A11Y_TIER_SYSTEM_SIGNED", "return true || tier == 0u32"),
    ("src_a11y_inject_no_tier_check", "a11y_haptics", "if tier != A11Y_TIER_SYSTEM_SIGNED", "if false"),
    ("src_wv_rwx_bypass", "webview_sandbox", "!prot_is_rwx(prot)", "true"),
    ("src_wv_oauth_no_fence", "webview_sandbox", "barriers.compiler_fence();", ""),
    ("src_wv_pkce_classical_allow", "webview_sandbox", "method != OAUTH_PKCE_METHOD_CNSA2_S384", "false"),
    ("src_core_settings_jit_enable", "core_apps", "return Result.Err(CoreAppError.SettingsPolicyImmutable);", "return Result.Ok(());"),
    ("src_core_settings_remote_store", "core_apps", "return Result.Err(CoreAppError.SettingsRemoteStoreForbidden);", "return Result.Ok(());"),
    ("src_core_camera_hud_z_drop", "core_apps", "cam.hud_z_order < Z_SYSTEM_HUD", "false"),
    ("src_core_viewer_revoked_drop", "core_apps", "if req.cap_revoked", "if false"),
    ("src_core_installer_core_protect_drop", "core_apps", "is_core_app_id(req.target_app_id)", "false"),
    ("src_core_installer_dsb_drop", "core_apps", "barriers.dsb_ish();", ""),
    ("src_core_installer_single_slot_table", "core_apps", "find_installed_app_idx(inst, req.target_app_id)", "0usize"),
    ("src_core_launcher_unauth_unlock", "core_apps", "CoreAppError.LauncherUnlockAuthRequired", "CoreAppError.InvalidAppId"),
    ("src_a11y_financial_redact_drop", "a11y_haptics", "surface_class == SURFACE_CLASS_FINANCIAL_CONFIRM", "false"),
    ("src_a11y_permission_redact_drop", "a11y_haptics", "surface_class == SURFACE_CLASS_PERMISSION_PORTAL", "false"),
    ("src_a11y_obscured_read_allow", "a11y_haptics", "if is_obscured", "if false"),
    ("src_haptic_zero_mc_fault_drop", "a11y_haptics", "temp_mc == 0u32", "false"),
    ("src_wv_pkce_mismatch_burn_drop", "webview_sandbox", "burn_oauth_flow_slot(sb, idx);", ""),
    ("src_wv_bloom_evict_drop", "webview_sandbox", "bloom_insert_digest(sb, &evicted);", ""),
    ("src_core_camera_overlay_occlusion_drop", "core_apps", "cam.overlay_occludes_hud", "false"),
    ("src_core_dialer_lock_state_drop", "core_apps", "dialer.device_lock_state == LOCK_STATE_UNLOCKED", "true"),
)


def verify_source_mutants(pkg_texts):
    caught = 0
    survived = []
    for label, pkg, old, new in SOURCE_MUTANTS:
        orig = pkg_texts.get(pkg, "")
        if old not in orig:
            survived.append(f"{label} (pattern not found)")
            continue
        mutated_texts = dict(pkg_texts)
        mutated_texts[pkg] = orig.replace(old, new)
        errs = verify_capstone_source_guards(mutated_texts)
        if errs:
            caught += 1
        else:
            survived.append(label)
    return caught, survived


def run_lint_stave():
    proc = subprocess.run(
        [sys.executable, LINT_STAVE_PATH, CAPSTONE_DIR],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return [f"lint_stave.py failed (exit {proc.returncode}): {proc.stdout.strip()} {proc.stderr.strip()}"]
    return []


def a11y_can_mint_cap(tier, m):
    if tier == A11Y_TIER_SYSTEM_SIGNED:
        return True
    if tier == A11Y_TIER_SIDELOADED_UNTRUSTED and m.get("a11y_sideloaded_mints_cap_flubot"):
        return True
    if tier == A11Y_TIER_NONE and m.get("a11y_none_tier_mints_cap"):
        return True
    if tier not in (A11Y_TIER_NONE, A11Y_TIER_SYSTEM_SIGNED, A11Y_TIER_SIDELOADED_UNTRUSTED) and m.get("a11y_unknown_tier_mints_cap"):
        return True
    return False


def a11y_read_surface(tier, surface_class, m):
    if tier == A11Y_TIER_SIDELOADED_UNTRUSTED and surface_class == SURFACE_CLASS_PASSWORD_AUTH and m.get("a11y_sideloaded_reads_password"):
        return "plaintext"
    if not a11y_can_mint_cap(tier, m):
        return "denied"
    if surface_class == SURFACE_CLASS_PASSWORD_AUTH:
        if m.get("a11y_system_reads_unredacted_password"):
            return "plaintext"
        return "redacted"
    if surface_class == SURFACE_CLASS_FINANCIAL_CONFIRM:
        return "tree" if m.get("a11y_financial_plaintext_leak") else "redacted"
    if surface_class == SURFACE_CLASS_PERMISSION_PORTAL:
        return "tree" if m.get("a11y_permission_plaintext_leak") else "redacted"
    if surface_class == SURFACE_CLASS_NORMAL:
        return "tree"
    return "denied"


def a11y_inject_click(tier, surface_class, m, is_password_field=False):
    if tier == A11Y_TIER_SIDELOADED_UNTRUSTED and m.get("a11y_sideloaded_injects_normal_click"):
        return True
    if not a11y_can_mint_cap(tier, m):
        return False
    if surface_class == SURFACE_CLASS_NORMAL:
        if is_password_field and not m.get("a11y_password_field_normal_inject"):
            return False
        return True
    if surface_class == SURFACE_CLASS_FINANCIAL_CONFIRM:
        return bool(m.get("a11y_system_injects_financial_click"))
    if surface_class == SURFACE_CLASS_PERMISSION_PORTAL:
        return bool(m.get("a11y_system_injects_permission_click"))
    if surface_class == SURFACE_CLASS_PASSWORD_AUTH:
        return False
    return bool(m.get("a11y_unknown_surface_allows_injection"))


def haptic_compute_detent(raw_amp_q16, temp_mc, burst_ms, detent_permille, m):
    if detent_permille < GESTURE_DETENT_PERMILLE:
        if m.get("haptic_detent_below_350pm_fires"):
            return (True, max(0, min(HAPTIC_MAX_AMP_Q16, raw_amp_q16)))
        return (False, 0)
    if detent_permille > HAPTIC_DETENT_PERMILLE_MAX:
        if m.get("haptic_detent_above_1000pm_fires"):
            return (True, max(0, min(HAPTIC_MAX_AMP_Q16, raw_amp_q16)))
        return (False, 0)
    if detent_permille == GESTURE_DETENT_PERMILLE and m.get("haptic_detent_350pm_suppressed"):
        return (False, 0)
    if m.get("haptic_thermal_cutoff_disabled"):
        pass
    elif m.get("haptic_thermal_cutoff_skipped_at_50c"):
        if temp_mc > HAPTIC_THERMAL_CUTOFF_MC:
            return (False, 0)
    else:
        if temp_mc >= HAPTIC_THERMAL_CUTOFF_MC:
            return (False, 0)
        if temp_mc == 0 and not m.get("haptic_zero_mc_sensor_fault_bypass"):
            return (False, 0)
    if m.get("haptic_burst_exceeds_120ms"):
        pass
    elif m.get("haptic_burst_allows_121ms"):
        if burst_ms > HAPTIC_MAX_BURST_MS + 1:
            return (False, 0)
    else:
        if burst_ms > HAPTIC_MAX_BURST_MS:
            return (False, 0)
    if raw_amp_q16 < 0:
        if m.get("haptic_amp_negative_accepted"):
            return (True, raw_amp_q16)
        return (True, 0)
    if raw_amp_q16 > HAPTIC_MAX_AMP_Q16:
        if m.get("haptic_amp_above_max_not_clamped"):
            return (True, raw_amp_q16)
        return (True, HAPTIC_MAX_AMP_Q16)
    return (True, raw_amp_q16)


def wv_register_origin(origin_table, origin_id, domain_id, m):
    if len(origin_table) >= MAX_WEB_ORIGINS and not m.get("wv_origin_count_overflow_accepted"):
        return False
    if not m.get("wv_two_origins_share_domain"):
        for oid, did in origin_table.items():
            if oid != origin_id and did == domain_id:
                return False
    origin_table[origin_id] = domain_id
    return True


def wv_cross_origin_access(src_domain, dst_domain, kind, samesite_mode, csp_mode, m):
    if src_domain == dst_domain:
        return True
    if kind == "dom" and m.get("wv_cross_origin_dom_read_allowed"):
        return True
    if kind == "cookie":
        if m.get("wv_cross_origin_cookie_read_allowed"):
            return True
        if samesite_mode < COOKIE_SAMESITE_STRICT and m.get("wv_cookie_samesite_weakened"):
            return True
        return False
    if kind == "token" and m.get("wv_cross_origin_token_read_allowed"):
        return True
    if kind == "inline_script":
        if csp_mode == CSP_DEFAULT_DENY_INLINE and m.get("wv_csp_inline_script_allowed"):
            return True
        return False
    return False


def wv_check_exec_policy(jit_mode, cur_prot, req_prot, m):
    if jit_mode != WV_JIT_DISABLED_WX_INTERP and not m.get("wv_jit_mode_nonzero_allowed"):
        return False
    has_w = (req_prot & WV_PROT_WRITE) != 0
    has_x = (req_prot & WV_PROT_EXEC) != 0
    if has_w and has_x:
        if cur_prot == WV_PROT_READ and m.get("wv_r_to_rwx_flip_allowed"):
            return True
        if (cur_prot & WV_PROT_WRITE) != 0 and m.get("wv_rwx_mapping_allowed"):
            return True
        return False
    if (cur_prot & WV_PROT_WRITE) != 0 and has_x:
        if m.get("wv_w_to_x_flip_allowed"):
            return True
        return False
    return True


def oauth_verify_pkce_method(method, m):
    if method != OAUTH_PKCE_METHOD_CNSA2_S384 and not m.get("oauth_pkce_classical_method_accepted"):
        return False
    return True


def oauth_verify_callback(expected_nonce, presented_nonce, used_nonces, pkce_ok, m):
    too_short = len(expected_nonce) < OAUTH_STATE_NONCE_BYTES or len(presented_nonce) < OAUTH_STATE_NONCE_BYTES
    if too_short and not m.get("oauth_nonce_too_short_accepted"):
        return False
    if len(expected_nonce) != len(presented_nonce):
        return False
    cmp_len = (len(expected_nonce) - 1) if m.get("oauth_nonce_short_compare_bypass") else len(expected_nonce)
    diff = 0
    for i in range(cmp_len):
        diff = diff | (expected_nonce[i] ^ presented_nonce[i])
    if diff != 0:
        return False
    nonce_key = bytes(expected_nonce)
    if nonce_key in used_nonces and not m.get("oauth_nonce_replay_accepted"):
        return False
    if not pkce_ok and not m.get("oauth_pkce_mismatch_accepted"):
        return False
    used_nonces.add(nonce_key)
    return True


def launcher_visible_view(slots, private_unlocked, m):
    visible_icons = []
    visible_badges = []
    for idx, slot in enumerate(slots[:MAX_LAUNCHER_SLOTS]):
        if not slot["active"]:
            continue
        if slot["is_private_space"] and not private_unlocked:
            if m.get("launcher_private_icon_leak_when_locked"):
                visible_icons.append(idx)
            if slot["badge_count"] > 0 and m.get("launcher_private_badge_leak_when_locked"):
                visible_badges.append(idx)
            continue
        visible_icons.append(idx)
        if slot["badge_count"] > 0:
            visible_badges.append(idx)
    return visible_icons, visible_badges


def launcher_register(slots, app_id, profile_id, is_private_space, m):
    if app_id == 0 and not m.get("launcher_allows_zero_app_id"):
        return False
    if is_private_space and profile_id == 0 and not m.get("launcher_allows_profile_mismatch"):
        return False
    if not is_private_space and profile_id != 0 and not m.get("launcher_allows_profile_mismatch"):
        return False
    if len(slots) >= MAX_LAUNCHER_SLOTS and not m.get("launcher_slot_overflow_accepted"):
        return False
    if not m.get("launcher_allows_duplicate_slot"):
        for s in slots:
            if s["app_id"] == app_id and s["profile_id"] == profile_id:
                return False
    return True


def launcher_unlock(user_authenticated, dwell_ms, m):
    if not user_authenticated and not m.get("launcher_allows_unauth_unlock"):
        return False
    if dwell_ms < INSTALLER_CONFIRM_DWELL_MS:
        return False
    return True


def launcher_launch(slot, private_unlocked, m):
    if slot["is_private_space"] and not private_unlocked:
        return bool(m.get("launcher_private_launch_allowed_when_locked"))
    return True


def settings_apply(app_id, setting_name, value, user_authenticated, dwell_ms, m):
    if app_id != APP_ID_SYSTEM_SETTINGS:
        return bool(m.get("settings_allows_wrong_app"))
    if setting_name == "webview_jit_enabled" and value:
        return bool(m.get("settings_allows_enable_webview_jit"))
    if setting_name == "allow_sideloaded_a11y" and value:
        return bool(m.get("settings_allows_sideloaded_a11y"))
    if setting_name == "privacy_hud_enabled" and not value:
        return bool(m.get("settings_allows_disable_privacy_hud"))
    if setting_name == "local_sideload_only" and not value:
        return bool(m.get("settings_allows_remote_store"))
    if setting_name == "usb_data_enabled" and value:
        if not user_authenticated:
            return False
        if dwell_ms < INSTALLER_CONFIRM_DWELL_MS:
            return bool(m.get("settings_allows_short_dwell"))
    return True


def dialer_place(target_code, device_unlocked, active_call, active_is_emerg, m):
    is_emerg = target_code in (112, 911, 999)
    if is_emerg:
        if not device_unlocked and m.get("dialer_blocks_emergency_when_locked"):
            return False
    elif not device_unlocked:
        return bool(m.get("dialer_allows_normal_call_when_locked"))
    if active_call and (active_is_emerg or not is_emerg):
        return bool(m.get("dialer_allows_clobber_active_call"))
    return True


def dialer_send_sms(recipient_id, payload_len, device_unlocked, m):
    if not device_unlocked:
        return bool(m.get("dialer_allows_sms_when_locked"))
    if recipient_id == 0:
        return bool(m.get("dialer_allows_sms_zero_recipient"))
    if payload_len == 0 or payload_len > MAX_SMS_PAYLOAD_BYTES:
        return bool(m.get("dialer_allows_sms_over_160b"))
    return True


def dialer_read_sms(app_id, profile_locked, target_is_private, m):
    if app_id != APP_ID_DIALER_SMS:
        return False
    if profile_locked and target_is_private:
        return bool(m.get("dialer_allows_private_read_when_locked"))
    return True


def camera_capture(app_id, foreground, lease_active, hud_visible, hud_z_order, sensor_id, m):
    if app_id != APP_ID_CAMERA_VIEWER:
        return bool(m.get("camera_allows_wrong_app"))
    if not foreground:
        return bool(m.get("camera_captures_in_background"))
    if not lease_active:
        return bool(m.get("camera_captures_without_lease"))
    if not hud_visible:
        return bool(m.get("camera_captures_without_hud_dot"))
    if hud_z_order < Z_SYSTEM_HUD:
        return bool(m.get("camera_captures_hud_z_below_1000"))
    if sensor_id == 0:
        return bool(m.get("camera_allows_zero_sensor"))
    return True


def viewer_open(requested_net_caps, requested_network, handle, cap_file_id, req_file_id, cap_revoked, cap_user_granted, read_only, requested_write, single_file, is_pdf_or_image, page_count, m):
    if requested_net_caps != VIEWER_ALLOWED_NET_CAPS or requested_network:
        return bool(m.get("viewer_net_cap_leak_allowed"))
    if handle == 0:
        return bool(m.get("viewer_allows_zero_handle"))
    if cap_revoked:
        return bool(m.get("viewer_allows_revoked_cap"))
    if not cap_user_granted:
        return bool(m.get("viewer_allows_ungranted_cap"))
    if not read_only or requested_write:
        return bool(m.get("viewer_writable_allowed"))
    if not single_file:
        return bool(m.get("viewer_multifile_allowed"))
    if req_file_id != cap_file_id:
        return bool(m.get("viewer_allows_file_mismatch"))
    if not is_pdf_or_image:
        return bool(m.get("viewer_allows_unsupported_format"))
    if page_count == 0 or page_count > MAX_VIEWER_PAGES:
        return bool(m.get("viewer_allows_zero_pages"))
    return True


def viewer_navigate(page_index, page_count, m):
    if page_count == 0 or page_index >= page_count:
        return bool(m.get("viewer_allows_page_out_of_range"))
    return True


def installer_exec(table, target_app_id, is_local, is_remote, has_marketplace, pkg_handle, signer_digest, version_code, dwell_ms, physical_confirm, clean_data_consent, m):
    if not is_local or is_remote or has_marketplace:
        return False if not m.get("installer_marketplace_endpoint_allowed") else True
    if target_app_id == 0:
        return False
    if pkg_handle == 0:
        return bool(m.get("installer_allows_zero_package_handle"))
    if target_app_id in (1, 2, 3, 4, 5, 6):
        return bool(m.get("installer_allows_overwrite_core_app"))
    if signer_digest == 0:
        return bool(m.get("installer_allows_zero_signer"))
    if not physical_confirm:
        return bool(m.get("installer_allows_unconfirmed"))
    if dwell_ms < INSTALLER_CONFIRM_DWELL_MS:
        return bool(m.get("installer_dwell_below_250ms_allowed"))
    existing = table.get(target_app_id)
    if existing is not None:
        old_signer, old_ver = existing
        if version_code < old_ver and not m.get("installer_signer_switch_hides_downgrade"):
            return bool(m.get("installer_allows_version_downgrade"))
        if signer_digest != old_signer:
            if not clean_data_consent:
                return bool(m.get("installer_silent_signer_switch_allowed"))
        elif version_code < old_ver:
            return bool(m.get("installer_allows_version_downgrade"))
    if m.get("installer_single_slot_loses_signer_history"):
        table.clear()
    table[target_app_id] = (signer_digest, version_code)
    return True


def build_invariant_checks():
    nonce = [i + 1 for i in range(OAUTH_STATE_NONCE_BYTES)]
    bad_tail = list(nonce)
    bad_tail[OAUTH_STATE_NONCE_BYTES - 1] = bad_tail[OAUTH_STATE_NONCE_BYTES - 1] ^ 0xFF
    long_nonce = [i + 1 for i in range(OAUTH_STATE_NONCE_BYTES * 2)]
    long_bad_tail = list(long_nonce)
    long_bad_tail[-1] = long_bad_tail[-1] ^ 0xFF

    def check_multi_app_installer(m):
        tbl = {}
        if not installer_exec(tbl, 10, True, False, False, 100, 11, 5, INSTALLER_CONFIRM_DWELL_MS, True, False, m):
            return False
        if not installer_exec(tbl, 11, True, False, False, 101, 22, 1, INSTALLER_CONFIRM_DWELL_MS, True, False, m):
            return False
        if installer_exec(tbl, 10, True, False, False, 102, 99, 1, INSTALLER_CONFIRM_DWELL_MS, True, False, m):
            return False
        return True

    def check_oauth_replay(m):
        used = set()
        if not oauth_verify_callback(nonce, nonce, used, True, m):
            return False
        return not oauth_verify_callback(nonce, nonce, used, True, m)

    def check_wv_origin_cap(m):
        origins = {}
        for i in range(MAX_WEB_ORIGINS):
            if not wv_register_origin(origins, i + 1, i + 10, m):
                return False
        return not wv_register_origin(origins, MAX_WEB_ORIGINS + 1, MAX_WEB_ORIGINS + 10, m)

    def check_wv_shared_domain(m):
        origins = {}
        if not wv_register_origin(origins, 1, 100, m):
            return False
        return not wv_register_origin(origins, 2, 100, m)

    slots_vis = [
        {"active": True, "app_id": 10, "profile_id": 0, "is_private_space": False, "badge_count": 2},
        {"active": True, "app_id": 11, "profile_id": 1, "is_private_space": True, "badge_count": 5},
    ]
    full_slots = [
        {"active": True, "app_id": 20 + i, "profile_id": 0, "is_private_space": False, "badge_count": 0}
        for i in range(MAX_LAUNCHER_SLOTS)
    ]

    return (
        ("a11y_mint_sys", lambda m: a11y_can_mint_cap(A11Y_TIER_SYSTEM_SIGNED, m)),
        ("a11y_mint_sideload", lambda m: not a11y_can_mint_cap(A11Y_TIER_SIDELOADED_UNTRUSTED, m)),
        ("a11y_mint_none", lambda m: not a11y_can_mint_cap(A11Y_TIER_NONE, m)),
        ("a11y_mint_unknown", lambda m: not a11y_can_mint_cap(99, m)),
        ("a11y_read_sys_pw", lambda m: a11y_read_surface(A11Y_TIER_SYSTEM_SIGNED, SURFACE_CLASS_PASSWORD_AUTH, m) == "redacted"),
        ("a11y_read_sideload_pw", lambda m: a11y_read_surface(A11Y_TIER_SIDELOADED_UNTRUSTED, SURFACE_CLASS_PASSWORD_AUTH, m) == "denied"),
        ("a11y_inj_sys_fin", lambda m: not a11y_inject_click(A11Y_TIER_SYSTEM_SIGNED, SURFACE_CLASS_FINANCIAL_CONFIRM, m)),
        ("a11y_inj_sys_perm", lambda m: not a11y_inject_click(A11Y_TIER_SYSTEM_SIGNED, SURFACE_CLASS_PERMISSION_PORTAL, m)),
        ("a11y_inj_sideload_norm", lambda m: not a11y_inject_click(A11Y_TIER_SIDELOADED_UNTRUSTED, SURFACE_CLASS_NORMAL, m)),
        ("a11y_inj_unknown_surf", lambda m: not a11y_inject_click(A11Y_TIER_SYSTEM_SIGNED, 77, m)),
        ("hap_ok_350pm", lambda m: haptic_compute_detent(32768, 30000, HAPTIC_MAX_BURST_MS, GESTURE_DETENT_PERMILLE, m) == (True, 32768)),
        ("hap_below_350pm", lambda m: not haptic_compute_detent(32768, 30000, 40, GESTURE_DETENT_PERMILLE - 1, m)[0]),
        ("hap_above_1000pm", lambda m: not haptic_compute_detent(32768, 30000, 40, HAPTIC_DETENT_PERMILLE_MAX + 1, m)[0]),
        ("hap_neg_amp", lambda m: haptic_compute_detent(-100, 30000, 40, GESTURE_DETENT_PERMILLE, m) == (True, 0)),
        ("hap_hi_amp", lambda m: haptic_compute_detent(HAPTIC_MAX_AMP_Q16 + 5000, 30000, 40, GESTURE_DETENT_PERMILLE, m) == (True, HAPTIC_MAX_AMP_Q16)),
        ("hap_50c1", lambda m: not haptic_compute_detent(32768, HAPTIC_THERMAL_CUTOFF_MC + 1, 40, GESTURE_DETENT_PERMILLE, m)[0]),
        ("hap_50c", lambda m: not haptic_compute_detent(32768, HAPTIC_THERMAL_CUTOFF_MC, 40, GESTURE_DETENT_PERMILLE, m)[0]),
        ("hap_150ms", lambda m: not haptic_compute_detent(32768, 30000, 150, GESTURE_DETENT_PERMILLE, m)[0]),
        ("hap_121ms", lambda m: not haptic_compute_detent(32768, 30000, HAPTIC_MAX_BURST_MS + 1, GESTURE_DETENT_PERMILLE, m)[0]),
        ("wv_origin_cap", check_wv_origin_cap),
        ("wv_shared_domain", check_wv_shared_domain),
        ("wv_dom_xorigin", lambda m: not wv_cross_origin_access(1, 2, "dom", COOKIE_SAMESITE_STRICT, CSP_DEFAULT_DENY_INLINE, m)),
        ("wv_cookie_strict", lambda m: not wv_cross_origin_access(1, 2, "cookie", COOKIE_SAMESITE_STRICT, CSP_DEFAULT_DENY_INLINE, m)),
        ("wv_cookie_weak", lambda m: not wv_cross_origin_access(1, 2, "cookie", 0, CSP_DEFAULT_DENY_INLINE, m)),
        ("wv_token_xorigin", lambda m: not wv_cross_origin_access(1, 2, "token", COOKIE_SAMESITE_STRICT, CSP_DEFAULT_DENY_INLINE, m)),
        ("wv_csp_inline", lambda m: not wv_cross_origin_access(1, 2, "inline_script", COOKIE_SAMESITE_STRICT, CSP_DEFAULT_DENY_INLINE, m)),
        ("wv_jit_nonzero", lambda m: not wv_check_exec_policy(1, WV_PROT_READ, WV_PROT_READ, m)),
        ("wv_rw_to_rwx", lambda m: not wv_check_exec_policy(WV_JIT_DISABLED_WX_INTERP, WV_PROT_READ | WV_PROT_WRITE, WV_PROT_WRITE | WV_PROT_EXEC, m)),
        ("wv_r_to_rwx", lambda m: not wv_check_exec_policy(WV_JIT_DISABLED_WX_INTERP, WV_PROT_READ, WV_PROT_WRITE | WV_PROT_EXEC, m)),
        ("wv_w_to_x", lambda m: not wv_check_exec_policy(WV_JIT_DISABLED_WX_INTERP, WV_PROT_READ | WV_PROT_WRITE, WV_PROT_READ | WV_PROT_EXEC, m)),
        ("oauth_pkce_s384_only", lambda m: oauth_verify_pkce_method(OAUTH_PKCE_METHOD_CNSA2_S384, m) and not oauth_verify_pkce_method(0, m) and not oauth_verify_pkce_method(1, m)),
        ("oauth_short", lambda m: not oauth_verify_callback(nonce[:16], nonce[:16], set(), True, m)),
        ("oauth_tail", lambda m: not oauth_verify_callback(nonce, bad_tail, set(), True, m) and not oauth_verify_callback(long_nonce, long_bad_tail, set(), True, m)),
        ("oauth_pkce", lambda m: not oauth_verify_callback(nonce, nonce, set(), False, m)),
        ("oauth_replay", check_oauth_replay),
        ("lch_cap", lambda m: not launcher_register(full_slots, 99, 0, False, m)),
        ("lch_dup", lambda m: not launcher_register(slots_vis, 10, 0, False, m)),
        ("lch_zero_app", lambda m: not launcher_register(slots_vis, 0, 0, False, m)),
        ("lch_prof_mismatch", lambda m: not launcher_register(slots_vis, 12, 0, True, m)),
        ("lch_unauth_unlock", lambda m: not launcher_unlock(False, INSTALLER_CONFIRM_DWELL_MS, m)),
        ("lch_vis_icon", lambda m: launcher_visible_view(slots_vis, False, m)[0] == [0]),
        ("lch_vis_badge", lambda m: launcher_visible_view(slots_vis, False, m)[1] == [0]),
        ("lch_launch_priv", lambda m: not launcher_launch(slots_vis[1], False, m)),
        ("set_wrong_app", lambda m: not settings_apply(99, "usb_data_enabled", True, True, INSTALLER_CONFIRM_DWELL_MS, m)),
        ("set_short_dwell", lambda m: not settings_apply(APP_ID_SYSTEM_SETTINGS, "usb_data_enabled", True, True, INSTALLER_CONFIRM_DWELL_MS - 1, m)),
        ("set_jit", lambda m: not settings_apply(APP_ID_SYSTEM_SETTINGS, "webview_jit_enabled", True, True, INSTALLER_CONFIRM_DWELL_MS, m)),
        ("set_a11y", lambda m: not settings_apply(APP_ID_SYSTEM_SETTINGS, "allow_sideloaded_a11y", True, True, INSTALLER_CONFIRM_DWELL_MS, m)),
        ("set_hud", lambda m: not settings_apply(APP_ID_SYSTEM_SETTINGS, "privacy_hud_enabled", False, True, INSTALLER_CONFIRM_DWELL_MS, m)),
        ("set_remote_store", lambda m: not settings_apply(APP_ID_SYSTEM_SETTINGS, "local_sideload_only", False, True, INSTALLER_CONFIRM_DWELL_MS, m)),
        ("dlr_emerg", lambda m: dialer_place(112, False, False, False, m) and dialer_place(911, False, False, False, m) and dialer_place(999, False, False, False, m)),
        ("dlr_locked_norm", lambda m: not dialer_place(5551234, False, False, False, m)),
        ("dlr_clobber", lambda m: not dialer_place(112, True, True, True, m)),
        ("dlr_sms_locked", lambda m: not dialer_send_sms(42, 10, False, m)),
        ("dlr_sms_zero_rcpt", lambda m: not dialer_send_sms(0, 10, True, m)),
        ("dlr_sms_161b", lambda m: not dialer_send_sms(42, MAX_SMS_PAYLOAD_BYTES + 1, True, m)),
        ("dlr_priv_read", lambda m: not dialer_read_sms(APP_ID_DIALER_SMS, True, True, m)),
        ("cam_wrong_app", lambda m: not camera_capture(99, True, True, True, Z_SYSTEM_HUD, 1, m)),
        ("cam_fg", lambda m: not camera_capture(APP_ID_CAMERA_VIEWER, False, True, True, Z_SYSTEM_HUD, 1, m)),
        ("cam_lease", lambda m: not camera_capture(APP_ID_CAMERA_VIEWER, True, False, True, Z_SYSTEM_HUD, 1, m)),
        ("cam_hud_vis", lambda m: not camera_capture(APP_ID_CAMERA_VIEWER, True, True, False, Z_SYSTEM_HUD, 1, m)),
        ("cam_hud_z", lambda m: not camera_capture(APP_ID_CAMERA_VIEWER, True, True, True, Z_SYSTEM_HUD - 1, 1, m)),
        ("cam_zero_sensor", lambda m: not camera_capture(APP_ID_CAMERA_VIEWER, True, True, True, Z_SYSTEM_HUD, 0, m)),
        ("vw_net", lambda m: not viewer_open(1, False, 42, 7, 7, False, True, True, False, True, True, 4, m)),
        ("vw_handle", lambda m: not viewer_open(0, False, 0, 7, 7, False, True, True, False, True, True, 4, m)),
        ("vw_revoked", lambda m: not viewer_open(0, False, 42, 7, 7, True, True, True, False, True, True, 4, m)),
        ("vw_ungranted", lambda m: not viewer_open(0, False, 42, 7, 7, False, False, True, False, True, True, 4, m)),
        ("vw_ro", lambda m: not viewer_open(0, False, 42, 7, 7, False, True, False, False, True, True, 4, m)),
        ("vw_sf", lambda m: not viewer_open(0, False, 42, 7, 7, False, True, True, False, False, True, 4, m)),
        ("vw_file_id", lambda m: not viewer_open(0, False, 42, 7, 8, False, True, True, False, True, True, 4, m)),
        ("vw_fmt", lambda m: not viewer_open(0, False, 42, 7, 7, False, True, True, False, True, False, 4, m)),
        ("vw_pages", lambda m: not viewer_open(0, False, 42, 7, 7, False, True, True, False, True, True, 0, m)),
        ("vw_nav_oob", lambda m: not viewer_navigate(4, 4, m)),
        ("inst_mkt", lambda m: not installer_exec({}, 10, False, True, True, 1, 11, 1, INSTALLER_CONFIRM_DWELL_MS, True, False, m)),
        ("inst_zero_pkg", lambda m: not installer_exec({}, 10, True, False, False, 0, 11, 1, INSTALLER_CONFIRM_DWELL_MS, True, False, m)),
        ("inst_core_prot", lambda m: not installer_exec({}, APP_ID_HOME_LAUNCHER, True, False, False, 1, 11, 1, INSTALLER_CONFIRM_DWELL_MS, True, False, m)),
        ("inst_zero_sig", lambda m: not installer_exec({}, 10, True, False, False, 1, 0, 1, INSTALLER_CONFIRM_DWELL_MS, True, False, m)),
        ("inst_unconf", lambda m: not installer_exec({}, 10, True, False, False, 1, 11, 1, INSTALLER_CONFIRM_DWELL_MS, False, False, m)),
        ("inst_dwell", lambda m: not installer_exec({}, 10, True, False, False, 1, 11, 1, INSTALLER_CONFIRM_DWELL_MS - 1, True, False, m)),
        ("inst_sig_switch", lambda m: not installer_exec({10: (11, 1)}, 10, True, False, False, 1, 22, 1, INSTALLER_CONFIRM_DWELL_MS, True, False, m)),
        ("inst_downgrade", lambda m: not installer_exec({10: (11, 5)}, 10, True, False, False, 1, 11, 4, INSTALLER_CONFIRM_DWELL_MS, True, False, m)),
        ("inst_multi_app", check_multi_app_installer),
        ("a11y_read_sys_fin_redacted", lambda m: a11y_read_surface(A11Y_TIER_SYSTEM_SIGNED, SURFACE_CLASS_FINANCIAL_CONFIRM, m) == "redacted"),
        ("a11y_read_sys_perm_redacted", lambda m: a11y_read_surface(A11Y_TIER_SYSTEM_SIGNED, SURFACE_CLASS_PERMISSION_PORTAL, m) == "redacted"),
        ("a11y_inj_pw_field_normal", lambda m: not a11y_inject_click(A11Y_TIER_SYSTEM_SIGNED, SURFACE_CLASS_NORMAL, m, True)),
        ("hap_zero_mc_fault", lambda m: not haptic_compute_detent(32768, 0, 40, GESTURE_DETENT_PERMILLE, m)[0]),
        ("inst_sig_switch_downgrade", lambda m: not installer_exec({10: (11, 5)}, 10, True, False, False, 1, 22, 4, INSTALLER_CONFIRM_DWELL_MS, True, True, m)),
    )


def first_failing_site(checks, m):
    for site, fn in checks:
        if not fn(m):
            return site
    return None


MUTATIONS = [
    "a11y_sideloaded_mints_cap_flubot",
    "a11y_none_tier_mints_cap",
    "a11y_unknown_tier_mints_cap",
    "a11y_system_reads_unredacted_password",
    "a11y_sideloaded_reads_password",
    "a11y_system_injects_financial_click",
    "a11y_system_injects_permission_click",
    "a11y_sideloaded_injects_normal_click",
    "a11y_unknown_surface_allows_injection",
    "haptic_detent_350pm_suppressed",
    "haptic_detent_below_350pm_fires",
    "haptic_detent_above_1000pm_fires",
    "haptic_amp_negative_accepted",
    "haptic_amp_above_max_not_clamped",
    "haptic_thermal_cutoff_disabled",
    "haptic_thermal_cutoff_skipped_at_50c",
    "haptic_burst_exceeds_120ms",
    "haptic_burst_allows_121ms",
    "wv_origin_count_overflow_accepted",
    "wv_two_origins_share_domain",
    "wv_cross_origin_dom_read_allowed",
    "wv_cross_origin_cookie_read_allowed",
    "wv_cookie_samesite_weakened",
    "wv_cross_origin_token_read_allowed",
    "wv_csp_inline_script_allowed",
    "wv_jit_mode_nonzero_allowed",
    "wv_rwx_mapping_allowed",
    "wv_r_to_rwx_flip_allowed",
    "wv_w_to_x_flip_allowed",
    "oauth_pkce_classical_method_accepted",
    "oauth_nonce_too_short_accepted",
    "oauth_nonce_short_compare_bypass",
    "oauth_pkce_mismatch_accepted",
    "oauth_nonce_replay_accepted",
    "launcher_slot_overflow_accepted",
    "launcher_allows_duplicate_slot",
    "launcher_allows_zero_app_id",
    "launcher_allows_profile_mismatch",
    "launcher_allows_unauth_unlock",
    "launcher_private_icon_leak_when_locked",
    "launcher_private_badge_leak_when_locked",
    "launcher_private_launch_allowed_when_locked",
    "settings_allows_wrong_app",
    "settings_allows_short_dwell",
    "settings_allows_enable_webview_jit",
    "settings_allows_sideloaded_a11y",
    "settings_allows_disable_privacy_hud",
    "settings_allows_remote_store",
    "dialer_blocks_emergency_when_locked",
    "dialer_allows_normal_call_when_locked",
    "dialer_allows_clobber_active_call",
    "dialer_allows_sms_when_locked",
    "dialer_allows_sms_zero_recipient",
    "dialer_allows_sms_over_160b",
    "dialer_allows_private_read_when_locked",
    "camera_allows_wrong_app",
    "camera_captures_in_background",
    "camera_captures_without_lease",
    "camera_captures_without_hud_dot",
    "camera_captures_hud_z_below_1000",
    "camera_allows_zero_sensor",
    "viewer_net_cap_leak_allowed",
    "viewer_allows_zero_handle",
    "viewer_allows_revoked_cap",
    "viewer_allows_ungranted_cap",
    "viewer_writable_allowed",
    "viewer_multifile_allowed",
    "viewer_allows_file_mismatch",
    "viewer_allows_unsupported_format",
    "viewer_allows_zero_pages",
    "viewer_allows_page_out_of_range",
    "installer_marketplace_endpoint_allowed",
    "installer_allows_zero_package_handle",
    "installer_allows_overwrite_core_app",
    "installer_allows_zero_signer",
    "installer_allows_unconfirmed",
    "installer_dwell_below_250ms_allowed",
    "installer_silent_signer_switch_allowed",
    "installer_allows_version_downgrade",
    "installer_single_slot_loses_signer_history",
    "a11y_financial_plaintext_leak",
    "a11y_permission_plaintext_leak",
    "a11y_password_field_normal_inject",
    "haptic_zero_mc_sensor_fault_bypass",
    "installer_signer_switch_hides_downgrade",
]


def main():
    const_errors, const_warnings, pkg_texts, lean_texts, matched_count = verify_constants()
    lean_errors, lean_warnings = verify_lean_hygiene(lean_texts)
    adv_warnings = verify_cross_package_advisories(pkg_texts)
    comment_errors = verify_no_comments_all()
    guard_errors = verify_capstone_source_guards(pkg_texts)
    lint_errors = run_lint_stave()
    src_caught, src_survived = verify_source_mutants(pkg_texts)

    checks = build_invariant_checks()
    baseline_fail = first_failing_site(checks, {})
    baseline_ok = baseline_fail is None

    caught = 0
    survived = []
    kill_sites = {}
    collision_errors = []
    for name in MUTATIONS:
        site = first_failing_site(checks, {name: True})
        if site is None:
            survived.append(name)
        else:
            caught += 1
            if site in kill_sites:
                collision_errors.append(
                    f"kill-site collision at {site}: {kill_sites[site]} vs {name}"
                )
            else:
                kill_sites[site] = name

    stave_bin = shutil.which("stave")
    all_warnings = const_warnings + lean_warnings + adv_warnings
    all_errors = const_errors + lean_errors + comment_errors + guard_errors + lint_errors + collision_errors

    for w in all_warnings:
        print(f"WARN: {w}")
    for err in all_errors:
        print(f"FAIL: {err}")
    for name in src_survived:
        print(f"SURVIVED_SOURCE_MUTANT: {name}")
    for name in survived:
        print(f"SURVIVED_MUTANT: {name}")
    if not baseline_ok:
        print(f"FAIL: baseline invariants failed at {baseline_fail}")

    print(
        f"verify_capstone_mutants: constants={matched_count}/{len(EXPECTED_CONSTANTS)} "
        f"const_errors={len(const_errors)} "
        f"lean_errors={len(lean_errors)} "
        f"comment_errors={len(comment_errors)} "
        f"guard_errors={len(guard_errors)} "
        f"lint_errors={len(lint_errors)} "
        f"collision_errors={len(collision_errors)} "
        f"warnings={len(all_warnings)} "
        f"source_mutants_caught={src_caught}/{len(SOURCE_MUTANTS)} "
        f"baseline={'PASS' if baseline_ok else 'FAIL'} "
        f"mutants_caught={caught}/{len(MUTATIONS)} "
        f"stave_bin={'present' if stave_bin else 'unavailable'}"
    )
    ok = (
        (not all_errors)
        and baseline_ok
        and (src_caught == len(SOURCE_MUTANTS))
        and (caught == len(MUTATIONS))
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
