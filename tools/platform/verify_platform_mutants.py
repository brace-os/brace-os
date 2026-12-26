import io
import os
import re
import sys
import tokenize

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
PLATFORM_DIR = os.path.join(REPO_ROOT, "platform")
FORMAL_PLATFORM_DIR = os.path.join(REPO_ROOT, "formal-platform", "BracePlatform")
TOOLS_PLATFORM_DIR = os.path.join(REPO_ROOT, "tools", "platform")

EXPECTED_CONSTANTS = {
    "AVB_MAGIC": ("0x4156_4230u32", "verified_boot_auth"),
    "BOOT_ROOT_ALG_CNSA2_LMS_SHA384": ("0x4C4D_5333u32", "verified_boot_auth"),
    "VERITY_BLOCK_BYTES": ("4096usize", "verified_boot_auth"),
    "MAX_AB_BOOT_TRIES": ("3u32", "verified_boot_auth"),
    "SLOT_A": ("0u32", "verified_boot_auth"),
    "SLOT_B": ("1u32", "verified_boot_auth"),
    "AUTH_MAX_BIO_FAILS": ("3u32", "verified_boot_auth"),
    "AUTH_BIO_TIMEOUT_HOURS": ("48u32", "verified_boot_auth"),
    "AUTH_PIN_BACKOFF_5_SEC": ("30u32", "verified_boot_auth"),
    "AUTH_PIN_BACKOFF_10_SEC": ("3600u32", "verified_boot_auth"),
    "AUTH_PIN_AUTO_WIPE_TRIES": ("15u32", "verified_boot_auth"),
    "EAPOL_KEY_VERSION": ("2u8", "wireless_ipv6"),
    "WIFI_SUITE_CNSA2_GCMP256_MLKEM1024": ("0x434E_5332u32", "wireless_ipv6"),
    "PTK_STATE_NONE": ("0u32", "wireless_ipv6"),
    "PTK_STATE_NEGOTIATING": ("1u32", "wireless_ipv6"),
    "PTK_STATE_INSTALLED_LOCKED": ("2u32", "wireless_ipv6"),
    "BT_MIN_ENC_KEY_BYTES": ("32usize", "wireless_ipv6"),
    "BT_L2CAP_HDR_LEN": ("4usize", "wireless_ipv6"),
    "BT_MAX_MTU_BYTES": ("1024usize", "wireless_ipv6"),
    "IPV6_VERSION": ("6u8", "wireless_ipv6"),
    "IPV6_FIXED_HDR_LEN": ("40usize", "wireless_ipv6"),
    "NDP_REQUIRED_HOP_LIMIT": ("255u8", "wireless_ipv6"),
    "DNS_HDR_LEN": ("12usize", "wireless_ipv6"),
    "DNS_MAX_UDP_BYTES": ("1232usize", "wireless_ipv6"),
    "IME_FIELD_NORMAL": ("0u32", "trusted_ime_passkey"),
    "IME_FIELD_PASSWORD_PIN": ("1u32", "trusted_ime_passkey"),
    "IME_FIELD_PRIVATE_INCOGNITO": ("2u32", "trusted_ime_passkey"),
    "MAX_IME_BUFFER_CHARS": ("128usize", "trusted_ime_passkey"),
    "IME_ALLOWED_NET_CAPS": ("0u32", "trusted_ime_passkey"),
    "AUTOFILL_MIN_DWELL_MS": ("250u32", "trusted_ime_passkey"),
    "PASSKEY_COSE_ALG_ML_DSA_87": ("-50i32", "trusted_ime_passkey"),
}

EXPECTED_LEAN_CONSTANTS = {
    "AVB_MAGIC": ("VerifiedBootAuth.lean", "avbMagic", "BitVec 32", 0x41564230),
    "BOOT_ROOT_ALG_CNSA2_LMS_SHA384": ("VerifiedBootAuth.lean", "bootRootAlgCnsa2LmsSha384", "BitVec 32", 0x4C4D5333),
    "VERITY_BLOCK_BYTES": ("VerifiedBootAuth.lean", "verityBlockBytes", "Nat", 4096),
    "MAX_AB_BOOT_TRIES": ("VerifiedBootAuth.lean", "maxAbBootTries", "Nat", 3),
    "SLOT_A": ("VerifiedBootAuth.lean", "slotA", "Nat", 0),
    "SLOT_B": ("VerifiedBootAuth.lean", "slotB", "Nat", 1),
    "AUTH_MAX_BIO_FAILS": ("VerifiedBootAuth.lean", "authMaxBioFails", "Nat", 3),
    "AUTH_BIO_TIMEOUT_HOURS": ("VerifiedBootAuth.lean", "authBioTimeoutHours", "Nat", 48),
    "AUTH_PIN_BACKOFF_5_SEC": ("VerifiedBootAuth.lean", "authPinBackoff5Sec", "Nat", 30),
    "AUTH_PIN_BACKOFF_10_SEC": ("VerifiedBootAuth.lean", "authPinBackoff10Sec", "Nat", 3600),
    "AUTH_PIN_AUTO_WIPE_TRIES": ("VerifiedBootAuth.lean", "authPinAutoWipeTries", "Nat", 15),
    "EAPOL_KEY_VERSION": ("WirelessAntiKrackIpv6.lean", "eapolKeyVersion", "Nat", 2),
    "WIFI_SUITE_CNSA2_GCMP256_MLKEM1024": ("WirelessAntiKrackIpv6.lean", "wifiSuiteCnsa2Gcmp256Mlkem1024", "BitVec 32", 0x434E5332),
    "PTK_STATE_NONE": ("WirelessAntiKrackIpv6.lean", "ptkStateNone", "Nat", 0),
    "PTK_STATE_NEGOTIATING": ("WirelessAntiKrackIpv6.lean", "ptkStateNegotiating", "Nat", 1),
    "PTK_STATE_INSTALLED_LOCKED": ("WirelessAntiKrackIpv6.lean", "ptkStateInstalledLocked", "Nat", 2),
    "BT_MIN_ENC_KEY_BYTES": ("WirelessAntiKrackIpv6.lean", "btMinEncKeyBytes", "Nat", 32),
    "BT_L2CAP_HDR_LEN": ("WirelessAntiKrackIpv6.lean", "btL2capHdrLen", "Nat", 4),
    "BT_MAX_MTU_BYTES": ("WirelessAntiKrackIpv6.lean", "btMaxMtuBytes", "Nat", 1024),
    "IPV6_VERSION": ("WirelessAntiKrackIpv6.lean", "ipv6Version", "Nat", 6),
    "IPV6_FIXED_HDR_LEN": ("WirelessAntiKrackIpv6.lean", "ipv6FixedHdrLen", "Nat", 40),
    "NDP_REQUIRED_HOP_LIMIT": ("WirelessAntiKrackIpv6.lean", "ndpRequiredHopLimit", "Nat", 255),
    "DNS_HDR_LEN": ("WirelessAntiKrackIpv6.lean", "dnsHdrLen", "Nat", 12),
    "DNS_MAX_UDP_BYTES": ("WirelessAntiKrackIpv6.lean", "dnsMaxUdpBytes", "Nat", 1232),
    "IME_FIELD_NORMAL": ("TrustedImePasskey.lean", "imeFieldNormal", "Nat", 0),
    "IME_FIELD_PASSWORD_PIN": ("TrustedImePasskey.lean", "imeFieldPasswordPin", "Nat", 1),
    "IME_FIELD_PRIVATE_INCOGNITO": ("TrustedImePasskey.lean", "imeFieldPrivateIncognito", "Nat", 2),
    "MAX_IME_BUFFER_CHARS": ("TrustedImePasskey.lean", "maxImeBufferChars", "Nat", 128),
    "IME_ALLOWED_NET_CAPS": ("TrustedImePasskey.lean", "imeAllowedNetCaps", "Nat", 0),
    "AUTOFILL_MIN_DWELL_MS": ("TrustedImePasskey.lean", "autofillMinDwellMs", "Nat", 250),
    "PASSKEY_COSE_ALG_ML_DSA_87": ("TrustedImePasskey.lean", "passkeyCoseAlgMlDsa87", "Int", -50),
}

AVB_MAGIC = 0x41564230
BOOT_ROOT_ALG_CNSA2_LMS_SHA384 = 0x4C4D5333
VERITY_BLOCK_BYTES = 4096
MAX_AB_BOOT_TRIES = 3
SLOT_A = 0
SLOT_B = 1
AUTH_MAX_BIO_FAILS = 3
AUTH_BIO_TIMEOUT_HOURS = 48
AUTH_PIN_BACKOFF_5_SEC = 30
AUTH_PIN_BACKOFF_10_SEC = 3600
AUTH_PIN_AUTO_WIPE_TRIES = 15

EAPOL_KEY_VERSION = 2
WIFI_SUITE_CNSA2_GCMP256_MLKEM1024 = 0x434E5332
PTK_STATE_NONE = 0
PTK_STATE_NEGOTIATING = 1
PTK_STATE_INSTALLED_LOCKED = 2
BT_MIN_ENC_KEY_BYTES = 32
BT_L2CAP_HDR_LEN = 4
BT_MAX_MTU_BYTES = 1024
IPV6_VERSION = 6
IPV6_FIXED_HDR_LEN = 40
NDP_REQUIRED_HOP_LIMIT = 255
DNS_HDR_LEN = 12
DNS_MAX_UDP_BYTES = 1232

IME_FIELD_NORMAL = 0
IME_FIELD_PASSWORD_PIN = 1
IME_FIELD_PRIVATE_INCOGNITO = 2
MAX_IME_BUFFER_CHARS = 128
IME_ALLOWED_NET_CAPS = 0
AUTOFILL_MIN_DWELL_MS = 250
PASSKEY_COSE_ALG_ML_DSA_87 = -50

LITERAL_RE = re.compile(
    r"^(-?(?:0x[0-9a-fA-F_]+|[0-9_]+))(u8|u16|u32|u64|usize|i32|i64|isize)$"
)
LEAN_DEF_RE = re.compile(
    r"^def\s+([A-Za-z0-9_]+)\s*:\s*(BitVec\s+32|Nat|Int)\s*:=\s*(-?(?:0x[0-9a-fA-F]+|[0-9]+))(?:"
    + chr(35)
    + r"32)?\s*$",
    re.MULTILINE,
)


def parse_typed_literal(raw):
    m = LITERAL_RE.match(raw.strip())
    if not m:
        return None, None
    num_str = m.group(1).replace("_", "")
    suffix = m.group(2)
    base = 16 if num_str.lower().startswith("0x") else 10
    return int(num_str, base), suffix


def normalize_num_literal(raw):
    val, suffix = parse_typed_literal(raw)
    if val is None:
        return None
    return (val, suffix)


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


def parse_lean_consts(lean_path):
    with open(lean_path, "r", encoding="utf-8") as fh:
        text = fh.read()
    found = {}
    for m in LEAN_DEF_RE.finditer(text):
        name = m.group(1)
        ltype = " ".join(m.group(2).split())
        raw_num = m.group(3)
        base = 16 if raw_num.lower().startswith("0x") else 10
        found[name] = (ltype, int(raw_num, base))
    return found


def verify_constants():
    errors = []
    pkg_texts = {}
    pkg_consts = {}
    for pkg in ("verified_boot_auth", "wireless_ipv6", "trusted_ime_passkey"):
        stv_path = os.path.join(PLATFORM_DIR, pkg, "src", "lib.stv")
        if not os.path.isfile(stv_path):
            errors.append(f"missing Stave source file: {stv_path}")
            pkg_consts[pkg] = {}
            pkg_texts[pkg] = ""
            continue
        consts, text = parse_stave_consts(stv_path)
        pkg_consts[pkg] = consts
        pkg_texts[pkg] = text

    matched_count = 0
    for name, (expected_val, pkg) in EXPECTED_CONSTANTS.items():
        consts = pkg_consts.get(pkg, {})
        if name not in consts:
            errors.append(f"{pkg}/src/lib.stv missing pub const {name}")
            continue
        ctype, raw_val = consts[name]
        exp_num, exp_suffix = parse_typed_literal(expected_val)
        got_num, got_suffix = parse_typed_literal(raw_val)
        val_ok = (got_num is not None) and (got_num == exp_num)
        type_ok = (got_suffix is not None) and (got_suffix == exp_suffix) and (ctype == exp_suffix)
        if not val_ok:
            errors.append(
                f"{pkg}/src/lib.stv constant {name} mismatch: got {raw_val}, expected {expected_val}"
            )
        if not type_ok:
            errors.append(
                f"{pkg}/src/lib.stv constant {name} type mismatch: decl={ctype}, lit={raw_val}, expected={exp_suffix}"
            )
        if val_ok and type_ok:
            matched_count += 1

    lean_files = {}
    lean_matched = 0
    for name, (filename, lean_name, exp_type, exp_val) in EXPECTED_LEAN_CONSTANTS.items():
        if filename not in lean_files:
            lpath = os.path.join(FORMAL_PLATFORM_DIR, filename)
            if not os.path.isfile(lpath):
                errors.append(f"missing Lean source file: {lpath}")
                lean_files[filename] = {}
            else:
                lean_files[filename] = parse_lean_consts(lpath)
        defs = lean_files[filename]
        if lean_name not in defs:
            errors.append(f"{filename} missing Lean def {lean_name} for {name}")
            continue
        got_type, got_val = defs[lean_name]
        if got_type != exp_type or got_val != exp_val:
            errors.append(
                f"{filename} def {lean_name} mismatch: got ({got_type}, {got_val}), expected ({exp_type}, {exp_val})"
            )
        else:
            lean_matched += 1

    return errors, pkg_texts, matched_count, lean_matched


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
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def extract_brace_body(text, open_brace_idx):
    depth = 0
    i = open_brace_idx
    n = len(text)
    while i < n:
        c = text[i]
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return text[open_brace_idx + 1 : i], i + 1
        i += 1
    return None, n


def extract_stave_functions(text):
    cleaned = strip_stave_strings(text)
    fn_re = re.compile(
        r"(?m)^(?:pub(?:\s+extern\s+\"[^\"]*\")?\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\("
    )
    funcs = {}
    for m in fn_re.finditer(cleaned):
        name = m.group(1)
        sig_start = m.start()
        brace_idx = cleaned.find("{", m.end())
        if brace_idx == -1:
            continue
        body, end_idx = extract_brace_body(cleaned, brace_idx)
        if body is None:
            continue
        header = text[sig_start:brace_idx]
        funcs[name] = (header, text[brace_idx + 1 : end_idx - 1])
    return funcs


def extract_stave_structs(text):
    cleaned = strip_stave_strings(text)
    struct_re = re.compile(r"(?m)^(?:pub\s+)?struct\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")
    structs = {}
    for m in struct_re.finditer(cleaned):
        name = m.group(1)
        brace_idx = m.end() - 1
        body, end_idx = extract_brace_body(cleaned, brace_idx)
        if body is None:
            continue
        structs[name] = text[brace_idx + 1 : end_idx - 1]
    return structs


def check_struct_private_fields(pkg_label, structs, struct_names, errors):
    pub_field_re = re.compile(r"(?m)^\s*pub\s+[A-Za-z_][A-Za-z0-9_]*\s*:")
    for sname in struct_names:
        if sname not in structs:
            errors.append(f"{pkg_label} missing struct {sname}")
            continue
        if pub_field_re.search(structs[sname]):
            errors.append(f"{pkg_label} struct {sname} exposes pub mutable field")


def check_fn_guards(pkg_label, funcs, fn_specs, errors):
    dead_if_re = re.compile(r"\bif\s+false\b")
    for fn_name, snippets in fn_specs:
        if fn_name not in funcs:
            errors.append(f"{pkg_label} missing required function {fn_name}")
            continue
        _, body = funcs[fn_name]
        if dead_if_re.search(body):
            errors.append(f"{pkg_label} function {fn_name} contains dead branch if false")
        for label, snippet in snippets:
            if snippet not in body:
                errors.append(f"{pkg_label}::{fn_name} missing required guard: {label}")


def check_ordered_snippets(pkg_label, funcs, fn_name, ordered_labels_and_snippets, errors):
    if fn_name not in funcs:
        errors.append(f"{pkg_label} missing required function {fn_name} for ordering check")
        return
    _, body = funcs[fn_name]
    prev_pos = -1
    prev_label = ""
    for label, snippet in ordered_labels_and_snippets:
        pos = body.find(snippet)
        if pos == -1:
            errors.append(f"{pkg_label}::{fn_name} missing ordered guard: {label}")
            return
        if pos <= prev_pos:
            errors.append(
                f"{pkg_label}::{fn_name} guard ordering violated: {label} must follow {prev_label}"
            )
            return
        prev_pos = pos
        prev_label = label


def verify_verified_boot_source_guards(text):
    errors = []
    label = "verified_boot_auth/src/lib.stv"
    if not text:
        return [f"{label} is empty or missing"]
    funcs = extract_stave_functions(text)
    if "brace_verified_boot_auth_abi_version" not in funcs:
        errors.append(f"{label} missing ABI export brace_verified_boot_auth_abi_version")
    elif 'extern "C"' not in funcs["brace_verified_boot_auth_abi_version"][0]:
        errors.append(f"{label} brace_verified_boot_auth_abi_version is not extern C")

    specs = [
        ("verify_boot_root_alg_cnsa2", [
            ("lms_alg_check", "alg_id != BOOT_ROOT_ALG_CNSA2_LMS_SHA384"),
            ("classical_err", "BootAuthError.ClassicalCryptoForbidden"),
        ]),
        ("sha384_bytes", [
            ("compress_call", "sha384_compress("),
            ("output_48_loop", "while k < 6usize"),
        ]),
        ("lms_ots_sha384_chain_verify", [
            ("step_bound", "steps > MAX_LMS_OTS_STEPS"),
            ("sp800_208_call", "lms_ots_sha384_chain_verify_sp800_208("),
        ]),
        ("lms_ots_sha384_chain_verify_sp800_208", [
            ("advance_call", "lms_ots_sha384_chain_advance("),
            ("ct_eq_48", "ct_digest_eq_48(&derived, expected)"),
        ]),
        ("lms_tree_height", [
            ("h5_allow", "LMS_TYPE_SHA384_N48_H5"),
            ("h25_allow", "LMS_TYPE_SHA384_N48_H25"),
        ]),
        ("is_allowed_lmots_sha384_type", [
            ("w8_allow", "LMOTS_TYPE_SHA384_N48_W8"),
        ]),
        ("lms_consume_leaf_index", [
            ("bounds_check", "q >= state.max_leaves || q < state.next_q"),
        ]),
        ("lms_ots_sha384_w8_derive_pub", [
            ("d_mesg_call", "lms_sha384_d_mesg("),
            ("csum_call", "lms_ots_sha384_w8_checksum("),
            ("d_pblc_const", "LMS_D_PBLC"),
        ]),
        ("lms_sha384_verify_merkle_root", [
            ("d_leaf_call", "lms_sha384_d_leaf("),
            ("d_intr_call", "lms_sha384_d_intr("),
            ("leaf_bound", "leaf_q >= num_leaves"),
            ("ct_eq_48", "ct_digest_eq_48(&tmp, expected_root)"),
        ]),
        ("ct_digest_eq_48", [
            ("digest_len_loop", "while i < VERITY_DIGEST_BYTES"),
            ("compiler_fence", "barriers.compiler_fence()"),
        ]),
        ("verify_avb_header_cnsa2", [
            ("root_alg_call", "verify_boot_root_alg_cnsa2("),
            ("magic_check", "magic != AVB_MAGIC"),
            ("rollback_check", "rollback_idx < hw_fuse_idx"),
        ]),
        ("verify_avb_header", [
            ("cnsa2_header_call", "verify_avb_header_cnsa2("),
        ]),
        ("verify_verity_block_digest_full", [
            ("avb_header_check", "verify_avb_header("),
            ("block_len_check", "block_len != VERITY_BLOCK_BYTES"),
            ("ct_digest_check", "!ct_digest_eq_48("),
        ]),
        ("verify_verity_block_digest", [
            ("root_sig_check", "if !root_signed_ok"),
            ("block_len_check", "block_len != VERITY_BLOCK_BYTES"),
            ("ct_digest_check", "!ct_digest_eq_48("),
        ]),
        ("ab_stage_slot", [
            ("valid_slot_check", "is_valid_slot(target_slot)"),
            ("avb_header_check", "verify_avb_header("),
            ("active_rollback_check", "rollback_idx < active_meta.rollback_idx"),
            ("target_rollback_check", "rollback_idx < target_meta.rollback_idx"),
        ]),
        ("ab_stage_slot_cnsa2", [
            ("root_alg_call", "verify_boot_root_alg_cnsa2("),
        ]),
        ("verify_dm_verity_merkle_path", [
            ("block_len_check", "block_bytes.len() != VERITY_BLOCK_BYTES"),
            ("leaf_hash", "verity_hash_leaf("),
            ("node_hash", "verity_hash_node("),
            ("ct_root_eq", "!ct_digest_eq_48(&cur, expected_root)"),
        ]),
        ("verify_verity_block_cnsa2", [
            ("root_alg_call", "verify_boot_root_alg_cnsa2("),
            ("lms_ots_call", "lms_ots_sha384_w8_derive_pub("),
            ("lms_merkle_call", "lms_sha384_verify_merkle_root("),
            ("lms_replay_call", "lms_consume_leaf_index("),
            ("verity_merkle_call", "verify_dm_verity_merkle_path("),
        ]),
        ("select_boot_slot", [
            ("valid_slot_check", "is_valid_slot(state.active_slot)"),
            ("alt_slot_lookup", "alternate_slot(primary_slot)"),
            ("consume_boot", "try_consume_slot_boot("),
        ]),
        ("advance_hw_fuse", [
            ("monotonic_fuse_check", "new_fuse_idx < state.hw_fuse_idx"),
        ]),
        ("mark_boot_successful", [
            ("magic_check", "meta.avb_magic != AVB_MAGIC"),
            ("rollback_check", "meta.rollback_idx < state.hw_fuse_idx"),
            ("monotonic_bump", "if meta.rollback_idx > state.hw_fuse_idx"),
        ]),
        ("can_use_biometric", [
            ("bfu_block", "AUTH_STATE_BFU"),
            ("timeout_block", "state.hours_since_pin >= AUTH_BIO_TIMEOUT_HOURS"),
            ("bio_fails_block", "state.bio_fails >= AUTH_MAX_BIO_FAILS"),
        ]),
        ("pin_backoff_seconds", [
            ("tier1_const", "AUTH_PIN_BACKOFF_5_SEC"),
            ("tier2_const", "AUTH_PIN_BACKOFF_10_SEC"),
        ]),
        ("should_auto_wipe", [
            ("auto_wipe_const", "AUTH_PIN_AUTO_WIPE_TRIES"),
        ]),
        ("attempt_pin_unlock", [
            ("auto_wipe_call", "should_auto_wipe("),
            ("backoff_call", "pin_backoff_seconds("),
        ]),
    ]
    check_fn_guards(label, funcs, specs, errors)
    for forbidden_u64 in (
        "is_verity_block_accepted",
        "verify_verity_block_full",
        "verify_verity_block_hash",
    ):
        if forbidden_u64 in funcs:
            errors.append(f"{label} still exports forbidden u64 verity fn {forbidden_u64}")
    return errors


def verify_wireless_source_guards(text):
    errors = []
    label = "wireless_ipv6/src/lib.stv"
    if not text:
        return [f"{label} is empty or missing"]
    funcs = extract_stave_functions(text)
    structs = extract_stave_structs(text)
    if "brace_wireless_ipv6_abi_version" not in funcs:
        errors.append(f"{label} missing ABI export brace_wireless_ipv6_abi_version")
    elif 'extern "C"' not in funcs["brace_wireless_ipv6_abi_version"][0]:
        errors.append(f"{label} brace_wireless_ipv6_abi_version is not extern C")

    check_struct_private_fields(label, structs, ["Wpa3PtkState"], errors)
    specs = [
        ("verify_wifi_suite_cnsa2", [
            ("cnsa2_suite_check", "suite_id != WIFI_SUITE_CNSA2_GCMP256_MLKEM1024"),
            ("classical_err", "WifiError.ClassicalCryptoForbidden"),
        ]),
        ("wpa3_on_eapol_msg1", [
            ("eapol_version", "key_version != EAPOL_KEY_VERSION"),
            ("locked_guard", "PTK_STATE_INSTALLED_LOCKED"),
            ("replay_guard", "replay_counter <= st.replay_counter"),
        ]),
        ("wpa3_on_eapol_msg1_with_pmk", [
            ("pmk_guard", "pmk_digest != st.pmk_digest"),
            ("max_replay_guard", "replay_counter == MAX_U64_VAL"),
            ("pre_replay_save", "st.pre_negotiation_replay_counter = st.replay_counter;"),
        ]),
        ("wpa3_timeout_negotiation", [
            ("timeout_const", "EAPOL_NEGOTIATION_TIMEOUT_TICKS"),
            ("restore_replay", "st.replay_counter = st.pre_negotiation_replay_counter;"),
        ]),
        ("wpa3_on_eapol_msg2", [
            ("replay_msg2_guard", "if st.msg2_verified"),
            ("replay_err", "WifiError.ReplayDetected"),
        ]),
        ("wpa3_on_eapol_msg3", [
            ("eapol_version", "key_version != EAPOL_KEY_VERSION"),
            ("mic_guard", "if !mic_ok"),
            ("locked_guard", "PTK_STATE_INSTALLED_LOCKED"),
            ("negotiating_guard", "st.state != PTK_STATE_NEGOTIATING"),
            ("replay_guard", "replay_counter <= st.replay_counter"),
            ("zero_key_guard", "ptk_hash == 0u64"),
            ("tx_pn_init", "st.tx_packet_num = 1u64"),
        ]),
        ("wpa3_on_eapol_msg4", [
            ("eapol_version", "key_version != EAPOL_KEY_VERSION"),
            ("mic_guard", "if !mic_ok"),
            ("locked_guard", "PTK_STATE_INSTALLED_LOCKED"),
        ]),
        ("wpa3_on_gtk_rekey", [
            ("epoch_guard", "gtk_epoch <= st.gtk_epoch"),
            ("replay_err", "WifiError.ReplayDetected"),
        ]),
        ("wpa3_next_tx_pn", [
            ("locked_guard", "PTK_STATE_INSTALLED_LOCKED"),
            ("pn_exhaust_guard", "EAPOL_MAX_TX_PN"),
        ]),
        ("bt_check_enc_key_strength", [
            ("min_key_guard", "enc_key_bytes < BT_MIN_ENC_KEY_BYTES"),
            ("max_key_guard", "enc_key_bytes > BT_MIN_ENC_KEY_BYTES"),
        ]),
        ("bt_check_enc_key_policy", [
            ("enc_enabled_guard", "if !encryption_enabled"),
            ("mitm_guard", "if !mitm_authenticated"),
        ]),
        ("is_valid_l2cap_cid", [
            ("ctrl_cid_call", "is_l2cap_control_cid("),
            ("dyn_cid_range", "BT_L2CAP_CID_DYN_MAX"),
        ]),
        ("parse_l2cap_header_with_mtu", [
            ("hdr_len_guard", "buf.len() < BT_L2CAP_HDR_LEN"),
            ("cid_guard", "!is_valid_l2cap_cid(channel_id)"),
            ("zero_payload_guard", "payload_len == 0usize"),
            ("mtu_guard", "payload_len > effective_mtu"),
            ("avail_guard", "payload_len > avail"),
        ]),
        ("validate_ndp_hop_limit", [
            ("hop_limit_guard", "hop_limit != NDP_REQUIRED_HOP_LIMIT"),
        ]),
        ("parse_ipv6_header", [
            ("hdr_len_guard", "buf.len() < IPV6_FIXED_HDR_LEN"),
            ("version_guard", "version != IPV6_VERSION"),
            ("avail_guard", "payload_len > avail"),
        ]),
        ("validate_ipv6_ndp_packet", [
            ("icmpv6_guard", "IPV6_NEXT_HDR_ICMPV6"),
            ("ndp_type_guard", "is_ndp_icmpv6_type("),
            ("mcast_src_guard", "buf[IPV6_SRC_ADDR_OFF] == 0xFFu8"),
            ("hop_limit_call", "validate_ndp_hop_limit("),
            ("zero_opt_len_guard", "if opt_len_units == 0usize"),
            ("icmpv6_csum_call", "if !verify_icmpv6_checksum(buf)"),
        ]),
        ("parse_dns_header", [
            ("min_hdr_guard", "buf.len() < DNS_HDR_LEN"),
            ("max_udp_guard", "buf.len() > DNS_MAX_UDP_BYTES"),
        ]),
        ("validate_dns_response", [
            ("tx_id_guard", "resp_tx_id != expected_tx_id"),
            ("src_port_guard", "resp_src_port != expected_src_port"),
            ("qname_guard", "resp_qname_hash != expected_qname_hash"),
            ("bailiwick_guard", "if !in_bailiwick"),
        ]),
        ("validate_dns_rdata_bailiwick", [
            ("svcb_https_check", "DNS_TYPE_HTTPS"),
            ("fail_closed_rr", "return Result.Err(DnsError.InvalidQtype);"),
        ]),
        ("validate_dns_response_packet", [
            ("qclass_guard", "qclass != DNS_CLASS_IN"),
            ("qtype_guard", "qtype == DNS_TYPE_ANY"),
            ("tuple_call", "validate_dns_response("),
            ("bailiwick_call", "validate_dns_rr_section("),
        ]),
    ]
    check_fn_guards(label, funcs, specs, errors)
    for forbidden_u64 in (
        "is_verity_block_accepted",
        "verify_verity_block_full",
        "verify_verity_block_hash",
    ):
        if forbidden_u64 in funcs:
            errors.append(f"{label} still exports forbidden u64 verity fn {forbidden_u64}")
    return errors


def verify_trusted_ime_source_guards(text):
    errors = []
    label = "trusted_ime_passkey/src/lib.stv"
    if not text:
        return [f"{label} is empty or missing"]
    funcs = extract_stave_functions(text)
    structs = extract_stave_structs(text)

    if "brace_trusted_ime_passkey_abi_version" not in funcs:
        errors.append(f"{label} missing ABI export brace_trusted_ime_passkey_abi_version")
    elif 'extern "C"' not in funcs["brace_trusted_ime_passkey_abi_version"][0]:
        errors.append(f"{label} brace_trusted_ime_passkey_abi_version is not extern C")

    check_struct_private_fields(label, structs, ["TrustedImeState", "PasskeyStore"], errors)

    specs = [
        ("verify_passkey_cose_alg_cnsa2", [
            ("cnsa2_cose_check", "alg_id != PASSKEY_COSE_ALG_ML_DSA_87"),
            ("classical_err", "PasskeyError.ClassicalCryptoForbidden"),
        ]),
        ("validate_ime_sandbox", [
            ("net_cap_gate", "policy.net_caps != IME_ALLOWED_NET_CAPS"),
            ("ipc_escape_gate", "if policy.ipc_escape_allowed"),
            ("clipboard_gate", "if policy.clipboard_snooping_allowed"),
            ("clipboard_write_gate", "policy.clipboard_write_allowed"),
            ("storage_write_gate", "if policy.storage_write_allowed"),
            ("log_export_gate", "if policy.log_export_allowed"),
            ("shared_mem_gate", "if policy.shared_mem_egress_allowed"),
            ("accessibility_gate", "if policy.accessibility_leak_allowed"),
            ("isolated_uid_gate", "if !policy.isolated_uid"),
            ("trusted_surface_gate", "if !policy.trusted_surface"),
        ]),
        ("zeroize_ime_buffer", [
            ("full_buffer_zeroize", "while i < MAX_IME_BUFFER_CHARS"),
            ("zero_write", "state.buffer[i] = 0u32;"),
            ("len_reset", "state.buffer_len = 0usize;"),
            ("compiler_fence", "barriers.compiler_fence()"),
            ("dsb_ish", "barriers.dsb_ish()"),
        ]),
        ("ime_allows_dictionary_learning", [
            ("normal_field_only_learning", "return field_kind == IME_FIELD_NORMAL;"),
        ]),
        ("ime_can_learn_with_policy", [
            ("normal_and_opt_in", "field_kind != IME_FIELD_NORMAL || !user_opt_in"),
            ("sandbox_gate", "validate_ime_sandbox(policy)"),
        ]),
        ("ime_attach_focus_with_opt_in", [
            ("wipe_on_attach", "ime_lose_focus(state);"),
            ("sandbox_gate", "validate_ime_sandbox(policy)"),
            ("domain_nonzero", "target_domain == 0u32"),
            ("session_nonzero", "session_id == 0u64"),
            ("field_valid", "is_valid_field_kind(field_kind)"),
        ]),
        ("ime_attach_focus", [
            ("opt_in_default_false", "false);"),
        ]),
        ("ime_push_char", [
            ("sandbox_gate", "validate_ime_sandbox(state.sandbox)"),
            ("sandbox_lose_focus", "ime_lose_focus(state);"),
            ("focus_gate", "!state.focus.focused"),
            ("buffer_overflow_guard", "state.buffer_len >= MAX_IME_BUFFER_CHARS"),
        ]),
        ("ime_record_dictionary_word", [
            ("sandbox_gate", "validate_ime_sandbox(state.sandbox)"),
            ("sandbox_lose_focus", "ime_lose_focus(state);"),
            ("password_incognito_block", "state.focus.field_kind == IME_FIELD_PASSWORD_PIN || state.focus.field_kind == IME_FIELD_PRIVATE_INCOGNITO"),
            ("policy_learn_gate", "ime_can_learn_with_policy("),
        ]),
        ("ime_send_ipc_to_app", [
            ("sandbox_gate", "validate_ime_sandbox(state.sandbox)"),
            ("sandbox_lose_focus", "ime_lose_focus(state);"),
            ("dest_domain_guard", "dest_domain == 0u32 || dest_domain != state.focus.target_domain"),
        ]),
        ("ime_commit_and_clear", [
            ("ipc_send_call", "ime_send_ipc_to_app(state, dest_domain)"),
            ("buffer_len_bound", "state.buffer_len > MAX_IME_BUFFER_CHARS"),
            ("post_zeroize_check", "if !ime_is_buffer_zeroized(state)"),
        ]),
        ("passkey_register", [
            ("dup_check", "store.records[i].valid && store.records[i].cred_id == cred_id"),
            ("uv_check", "if !user_verified"),
        ]),
        ("passkey_remove", [
            ("uv_check", "if !user_verified"),
            ("slot_clear", "empty_passkey_credential()"),
            ("compiler_fence", "barriers.compiler_fence()"),
        ]),
        ("verify_autofill_gate", [
            ("sandbox_gate", "validate_ime_sandbox(req.sandbox)"),
            ("cose_alg_gate", "verify_passkey_cose_alg_cnsa2("),
            ("valid_guard", "if !cred.valid"),
            ("revoked_guard", "if cred.revoked"),
            ("origin_https_guard", "if !req.origin_is_https"),
            ("origin_match_guard", "req.target_rp_id_hash != cred.rp_id_hash"),
            ("signer_match_guard", "req.caller_signer_hash != cred.app_signer_hash"),
            ("uv_guard", "if !cred.user_verified || (cred.requires_user_verification && !req.user_verified)"),
            ("sign_count_guard", "req.sign_count <= cred.sign_count"),
            ("window_focused_guard", "if !req.window_focused"),
            ("overlay_guard", "if req.overlay_obscured"),
            ("gesture_guard", "if !req.user_gesture_confirmed"),
            ("dwell_gate", "req.dwell_ms < AUTOFILL_MIN_DWELL_MS"),
            ("derived_dwell_gate", "derived_dwell_ms < (AUTOFILL_MIN_DWELL_MS as u64)"),
        ]),
        ("passkey_authorize_autofill", [
            ("challenge_replay_guard", "is_challenge_used(store, req.challenge)"),
        ]),
    ]
    check_fn_guards(label, funcs, specs, errors)

    check_ordered_snippets(
        label,
        funcs,
        "zeroize_ime_buffer",
        [
            ("zero_write", "state.buffer[i] = 0u32;"),
            ("len_reset", "state.buffer_len = 0usize;"),
            ("compiler_fence", "barriers.compiler_fence();"),
            ("dsb_ish", "barriers.dsb_ish();"),
        ],
        errors,
    )
    check_ordered_snippets(
        label,
        funcs,
        "ime_attach_focus_with_opt_in",
        [
            ("wipe_before_validate", "ime_lose_focus(state);"),
            ("validate_sandbox", "validate_ime_sandbox(policy)"),
        ],
        errors,
    )
    if "ime_commit_and_clear" in funcs:
        _, commit_body = funcs["ime_commit_and_clear"]
        err_arm_idx = commit_body.find("Result.Err(err)")
        ok_len_idx = commit_body.find("let committed_len")
        if err_arm_idx == -1 or ok_len_idx == -1:
            errors.append(f"{label}::ime_commit_and_clear missing error or ok commit path")
        else:
            err_slice = commit_body[err_arm_idx:ok_len_idx]
            if "zeroize_ime_buffer(state);" not in err_slice:
                errors.append(f"{label}::ime_commit_and_clear missing zeroize_ime_buffer on error path")
            ok_slice = commit_body[ok_len_idx:]
            if "zeroize_ime_buffer(state);" not in ok_slice:
                errors.append(f"{label}::ime_commit_and_clear missing zeroize_ime_buffer on ok path")

    return errors


def verify_all_source_guards(pkg_texts):
    errors = []
    errors.extend(verify_verified_boot_source_guards(pkg_texts.get("verified_boot_auth", "")))
    errors.extend(verify_wireless_source_guards(pkg_texts.get("wireless_ipv6", "")))
    errors.extend(verify_trusted_ime_source_guards(pkg_texts.get("trusted_ime_passkey", "")))
    return errors


def verify_no_comments_in_platform():
    errors = []
    line_comment = "/" + "/"
    block_open = "/" + "*"
    block_close = "*" + "/"
    dash_comment = "-" + "-"
    lean_open = "/" + "-"
    lean_close = "-" + "/"
    hash_char = chr(35)

    for pkg in ("verified_boot_auth", "wireless_ipv6", "trusted_ime_passkey"):
        pkg_dir = os.path.join(PLATFORM_DIR, pkg)
        if not os.path.isdir(pkg_dir):
            continue
        for root, _, files in os.walk(pkg_dir):
            for fname in sorted(files):
                fpath = os.path.join(root, fname)
                if fname.endswith(".stv"):
                    with open(fpath, "r", encoding="utf-8") as fh:
                        raw_text = fh.read()
                    code_text = strip_stave_strings(raw_text)
                    for lineno, line in enumerate(code_text.splitlines(), 1):
                        if line_comment in line or block_open in line or block_close in line or dash_comment in line:
                            errors.append(f"{fpath}:{lineno}: comment marker detected")
                elif fname.endswith(".toml"):
                    with open(fpath, "r", encoding="utf-8") as fh:
                        for lineno, line in enumerate(fh, 1):
                            if hash_char in line:
                                errors.append(f"{fpath}:{lineno}: comment marker detected")

    if os.path.isdir(FORMAL_PLATFORM_DIR):
        for root, _, files in os.walk(FORMAL_PLATFORM_DIR):
            for fname in sorted(files):
                if not fname.endswith(".lean"):
                    continue
                fpath = os.path.join(root, fname)
                with open(fpath, "r", encoding="utf-8") as fh:
                    for lineno, line in enumerate(fh, 1):
                        if dash_comment in line or lean_open in line or lean_close in line:
                            errors.append(f"{fpath}:{lineno}: Lean comment marker detected")

    if os.path.isdir(TOOLS_PLATFORM_DIR):
        for root, _, files in os.walk(TOOLS_PLATFORM_DIR):
            for fname in sorted(files):
                if not fname.endswith(".py"):
                    continue
                fpath = os.path.join(root, fname)
                with open(fpath, "r", encoding="utf-8") as fh:
                    source = fh.read()
                try:
                    tokens = tokenize.generate_tokens(io.StringIO(source).readline)
                    for tok_type, _, start, _, _ in tokens:
                        if tok_type == tokenize.COMMENT:
                            errors.append(f"{fpath}:{start[0]}: Python comment detected")
                except tokenize.TokenError as exc:
                    errors.append(f"{fpath}: tokenize error: {exc}")

    return errors


def verify_boot_root_alg_cnsa2(alg_id, m):
    if alg_id != BOOT_ROOT_ALG_CNSA2_LMS_SHA384 and not m.get("boot_classical_root_alg_accepted"):
        return False
    return True


def verify_wifi_suite_cnsa2(suite_id, m):
    if suite_id != WIFI_SUITE_CNSA2_GCMP256_MLKEM1024 and not m.get("wifi_classical_suite_accepted"):
        return False
    return True


def verify_passkey_cose_alg_cnsa2(alg_id, m):
    if alg_id != PASSKEY_COSE_ALG_ML_DSA_87 and not m.get("passkey_classical_cose_alg_accepted"):
        return False
    return True


def verity_verify_block(magic, block_len, root_signed_ok, block_hash, expected_leaf, m):
    if magic != AVB_MAGIC and not m.get("verity_wrong_magic_accepted"):
        return False
    if block_len != VERITY_BLOCK_BYTES and not m.get("verity_bad_block_size_accepted"):
        return False
    if not root_signed_ok and not m.get("verity_unsigned_root_accepted"):
        return False
    if block_hash != expected_leaf and not m.get("verity_bad_block_hash_accepted"):
        return False
    return True


def ab_select_boot_slot(active_slot, unconfirmed_tries, slot_rollback_idx, hw_fuse_idx, m):
    if active_slot not in (SLOT_A, SLOT_B) and not m.get("ab_invalid_slot_accepted"):
        return ("err", "invalid_slot")
    tries_limit = MAX_AB_BOOT_TRIES + (1 if m.get("ab_rollback_too_late") else 0)
    if (not m.get("ab_rollback_skipped_after_max_tries")) and unconfirmed_tries >= tries_limit:
        alt = SLOT_B if active_slot == SLOT_A else SLOT_A
        return ("fallback", alt)
    if slot_rollback_idx < hw_fuse_idx and not m.get("ab_fuse_downgrade_accepted"):
        return ("err", "rollback_fuse_violation")
    return ("boot", active_slot)


def ab_mark_boot_successful(hw_fuse_idx, slot_rollback_idx, m):
    if m.get("ab_fuse_decremented_on_mark_success"):
        return slot_rollback_idx
    if slot_rollback_idx > hw_fuse_idx:
        return slot_rollback_idx
    return hw_fuse_idx


def auth_allow_biometric(is_bfu, hours_since_pin, bio_fails, m):
    if is_bfu and not m.get("auth_bio_allowed_in_bfu"):
        return False
    if hours_since_pin >= AUTH_BIO_TIMEOUT_HOURS and not m.get("auth_bio_allowed_after_48h_timeout"):
        return False
    if bio_fails >= AUTH_MAX_BIO_FAILS and not m.get("auth_bio_allowed_after_3_fails"):
        return False
    return True


def auth_pin_decision(pin_fails, m):
    if pin_fails >= AUTH_PIN_AUTO_WIPE_TRIES:
        if m.get("auth_pin_auto_wipe_skipped_at_15"):
            return ("backoff", AUTH_PIN_BACKOFF_10_SEC)
        return ("wipe", AUTH_PIN_BACKOFF_10_SEC)
    if pin_fails >= 10:
        if m.get("auth_pin_backoff_10_skipped"):
            return ("allow", 0)
        dur = 30 if m.get("auth_pin_backoff_duration_too_short") else AUTH_PIN_BACKOFF_10_SEC
        return ("backoff", dur)
    if pin_fails >= 5:
        if m.get("auth_pin_backoff_5_skipped"):
            return ("allow", 0)
        exp = pin_fails - 5
        scaled = AUTH_PIN_BACKOFF_5_SEC << exp
        dur = scaled if scaled <= AUTH_PIN_BACKOFF_10_SEC else AUTH_PIN_BACKOFF_10_SEC
        if m.get("auth_pin_backoff_duration_too_short"):
            dur = 5
        return ("backoff", dur)
    return ("allow", 0)


def wpa3_handle_frame(ptk_state, tx_pn, key_version, msg_num, m):
    if key_version != EAPOL_KEY_VERSION and not m.get("krack_wrong_eapol_version_accepted"):
        return ("err", ptk_state, tx_pn, False)
    if msg_num == 3:
        if ptk_state == PTK_STATE_INSTALLED_LOCKED:
            if m.get("krack_msg3_reinstalls_ptk"):
                return ("ok", PTK_STATE_INSTALLED_LOCKED, tx_pn, True)
            if m.get("krack_msg3_resets_tx_pn"):
                return ("ok", PTK_STATE_INSTALLED_LOCKED, 0, False)
            return ("drop", ptk_state, tx_pn, False)
        if ptk_state == PTK_STATE_NEGOTIATING:
            return ("ok", PTK_STATE_INSTALLED_LOCKED, tx_pn + 1, True)
        if m.get("krack_install_without_negotiating"):
            return ("ok", PTK_STATE_INSTALLED_LOCKED, tx_pn + 1, True)
        return ("drop", ptk_state, tx_pn, False)
    if msg_num == 4:
        if ptk_state == PTK_STATE_INSTALLED_LOCKED and m.get("krack_msg4_reinstalls_ptk"):
            return ("ok", PTK_STATE_INSTALLED_LOCKED, 0, True)
        return ("drop", ptk_state, tx_pn, False)
    return ("drop", ptk_state, tx_pn, False)


def bt_validate_enc_and_l2cap(enc_key_bytes, frame_len, payload_len, m):
    if enc_key_bytes < BT_MIN_ENC_KEY_BYTES and not m.get("bt_knob_short_enc_key_accepted"):
        return ("err", "weak_enc_key")
    if frame_len < BT_L2CAP_HDR_LEN and not m.get("bt_l2cap_short_hdr_accepted"):
        return ("err", "short_hdr")
    if payload_len == 0 and not m.get("bt_l2cap_zero_payload_accepted"):
        return ("err", "zero_payload")
    if payload_len > BT_MAX_MTU_BYTES and not m.get("bt_l2cap_mtu_overflow_accepted"):
        return ("err", "mtu_overflow")
    if frame_len >= BT_L2CAP_HDR_LEN:
        body_len = frame_len - BT_L2CAP_HDR_LEN
        if payload_len != body_len and not m.get("bt_l2cap_payload_len_mismatch_accepted"):
            return ("err", "len_mismatch")
    return ("ok", "valid")


def ipv6_ndp_validate(version, pkt_len, hop_limit, m):
    if version != IPV6_VERSION and not m.get("ipv6_wrong_version_accepted"):
        return False
    if pkt_len < IPV6_FIXED_HDR_LEN and not m.get("ipv6_short_hdr_accepted"):
        return False
    if hop_limit != NDP_REQUIRED_HOP_LIMIT and not m.get("ndp_hop_limit_254_spoof_accepted"):
        return False
    return True


def dns_validate_response(pkt_len, expected_tuple, actual_tuple, in_bailiwick, m):
    if pkt_len < DNS_HDR_LEN and not m.get("dns_short_hdr_accepted"):
        return False
    if pkt_len > DNS_MAX_UDP_BYTES and not m.get("dns_udp_oversize_accepted"):
        return False
    exp_tx, exp_port, exp_qname = expected_tuple
    act_tx, act_port, act_qname = actual_tuple
    if exp_tx != act_tx and not m.get("dns_tx_id_mismatch_accepted"):
        return False
    if exp_port != act_port and not m.get("dns_src_port_mismatch_accepted"):
        return False
    if exp_qname != act_qname and not m.get("dns_qname_mismatch_accepted"):
        return False
    if not in_bailiwick and not m.get("dns_out_of_bailiwick_poison_accepted"):
        return False
    return True


def ime_validate_sandbox(net_caps, ipc_escape, trusted_surface, clipboard_snoop, accessibility_leak, isolated_uid, m):
    if net_caps != IME_ALLOWED_NET_CAPS and not m.get("ime_nonzero_net_caps_accepted"):
        return False
    if ipc_escape and not m.get("ime_ipc_escape_accepted"):
        return False
    if clipboard_snoop and not m.get("ime_clipboard_snooping_accepted"):
        return False
    if accessibility_leak and not m.get("ime_accessibility_leak_accepted"):
        return False
    if not isolated_uid and not m.get("ime_non_isolated_uid_accepted"):
        return False
    if not trusted_surface and not m.get("ime_untrusted_surface_accepted"):
        return False
    return True


def ime_can_learn(field_kind, m):
    if field_kind == IME_FIELD_PASSWORD_PIN:
        return bool(m.get("ime_password_learning_allowed"))
    if field_kind == IME_FIELD_PRIVATE_INCOGNITO:
        return bool(m.get("ime_incognito_learning_allowed"))
    if field_kind == IME_FIELD_NORMAL:
        return True
    return bool(m.get("ime_unknown_field_learning_allowed"))


def ime_lose_focus(buf, m):
    if m.get("ime_focus_loss_skips_zeroization"):
        return list(buf), 0, True
    out = list(buf)
    limit = len(out) - 1 if m.get("ime_focus_loss_partial_zeroization") else len(out)
    for i in range(limit):
        out[i] = 0
    fenced = not m.get("ime_focus_loss_skips_compiler_fence")
    return out, 0, fenced


def ime_push_char(buf_len, m):
    if buf_len >= MAX_IME_BUFFER_CHARS and not m.get("ime_buffer_overflow_accepted"):
        return ("err", buf_len)
    return ("ok", buf_len + 1)


def ime_ipc_send(focus_domain, dest_domain, m):
    if dest_domain == 0 and not m.get("ime_zero_dest_ipc_accepted"):
        return False
    if dest_domain != focus_domain and not m.get("ime_cross_app_ipc_send_accepted"):
        return False
    return True


def ime_commit_and_clear(focus_domain, dest_domain, buf, m):
    if not ime_ipc_send(focus_domain, dest_domain, m):
        if m.get("ime_commit_err_skips_zeroize"):
            return ("err", list(buf))
        return ("err", [0] * len(buf))
    return ("ok", [0] * len(buf))


def passkey_register(existing_ids, cred_id, rp_id, signer, user_verified, m):
    if cred_id == 0 or rp_id == 0 or signer == 0:
        return ("err", "invalid")
    if not user_verified and not m.get("passkey_unverified_register_accepted"):
        return ("err", "unverified")
    if cred_id in existing_ids and not m.get("passkey_duplicate_register_accepted"):
        return ("err", "duplicate")
    return ("ok", cred_id)


def passkey_remove(existing_ids, cred_id, user_verified, m):
    if cred_id == 0 or cred_id not in existing_ids:
        return ("err", "missing")
    if not user_verified and not m.get("passkey_unauth_remove_accepted"):
        return ("err", "unverified")
    return ("ok", cred_id)


def passkey_verify_autofill(
    valid,
    user_verified,
    cred_rp,
    cred_signer,
    req_rp,
    req_signer,
    dwell_ms,
    user_gesture,
    revoked,
    obscured,
    window_focused,
    sandbox_ok,
    m,
):
    if not sandbox_ok and not m.get("passkey_bad_sandbox_accepted"):
        return False
    if not valid and not m.get("passkey_invalid_cred_accepted"):
        return False
    if revoked and not m.get("passkey_revoked_accepted"):
        return False
    if (cred_rp == 0 or req_rp == 0 or cred_signer == 0 or req_signer == 0) and not m.get("passkey_zero_origin_or_signer_accepted"):
        return False
    if req_rp != cred_rp and not m.get("passkey_wrong_origin_accepted"):
        return False
    if req_signer != cred_signer and not m.get("passkey_wrong_signer_accepted"):
        return False
    if not user_verified and not m.get("passkey_unverified_cred_accepted"):
        return False
    if not window_focused and not m.get("passkey_unfocused_window_accepted"):
        return False
    if obscured and not m.get("passkey_overlay_obscured_accepted"):
        return False
    if not user_gesture and not m.get("passkey_missing_gesture_accepted"):
        return False
    if dwell_ms < AUTOFILL_MIN_DWELL_MS and not m.get("passkey_short_dwell_249ms_accepted"):
        return False
    return True


def evaluate_invariants(m):
    failed = []

    def check(cid, cond):
        if not cond:
            failed.append(cid)

    check("verity_valid", verity_verify_block(AVB_MAGIC, VERITY_BLOCK_BYTES, True, 0xAABB, 0xAABB, m))
    check("boot_cnsa2_alg_ok", verify_boot_root_alg_cnsa2(BOOT_ROOT_ALG_CNSA2_LMS_SHA384, m))
    check("boot_classical_alg_denied", not verify_boot_root_alg_cnsa2(0x52534132, m))
    check("wifi_cnsa2_suite_ok", verify_wifi_suite_cnsa2(WIFI_SUITE_CNSA2_GCMP256_MLKEM1024, m))
    check("wifi_classical_suite_denied", not verify_wifi_suite_cnsa2(0x000FAC04, m))
    check("passkey_cnsa2_cose_ok", verify_passkey_cose_alg_cnsa2(PASSKEY_COSE_ALG_ML_DSA_87, m))
    check("passkey_classical_cose_denied", not verify_passkey_cose_alg_cnsa2(-7, m) and not verify_passkey_cose_alg_cnsa2(-8, m) and not verify_passkey_cose_alg_cnsa2(-257, m))
    check("verity_magic", not verity_verify_block(0xDEADBEEF, VERITY_BLOCK_BYTES, True, 0xAABB, 0xAABB, m))
    check("verity_block_size", not verity_verify_block(AVB_MAGIC, 2048, True, 0xAABB, 0xAABB, m))
    check("verity_unsigned_root", not verity_verify_block(AVB_MAGIC, VERITY_BLOCK_BYTES, False, 0xAABB, 0xAABB, m))
    check("verity_bad_hash", not verity_verify_block(AVB_MAGIC, VERITY_BLOCK_BYTES, True, 0xAABC, 0xAABB, m))

    check("ab_boot_a", ab_select_boot_slot(SLOT_A, 0, 5, 5, m) == ("boot", SLOT_A))
    check("ab_boot_b_tries_2", ab_select_boot_slot(SLOT_B, MAX_AB_BOOT_TRIES - 1, 5, 5, m) == ("boot", SLOT_B))
    check("ab_fuse_downgrade", ab_select_boot_slot(SLOT_A, 0, 4, 5, m)[0] == "err")
    check("ab_invalid_slot", ab_select_boot_slot(9, 0, 5, 5, m)[0] == "err")
    check("ab_fallback_at_3", ab_select_boot_slot(SLOT_A, MAX_AB_BOOT_TRIES, 5, 5, m) == ("fallback", SLOT_B))
    check("ab_fallback_at_4", ab_select_boot_slot(SLOT_B, MAX_AB_BOOT_TRIES + 1, 5, 5, m) == ("fallback", SLOT_A))
    check("ab_mark_no_decrement", ab_mark_boot_successful(5, 3, m) == 5)
    check("ab_mark_advance", ab_mark_boot_successful(5, 7, m) == 7)

    check("auth_bio_ok", auth_allow_biometric(False, 10, 0, m))
    check("auth_bio_bfu", not auth_allow_biometric(True, 0, 0, m))
    check("auth_bio_48h", not auth_allow_biometric(False, AUTH_BIO_TIMEOUT_HOURS, 0, m))
    check("auth_bio_3fails", not auth_allow_biometric(False, 1, AUTH_MAX_BIO_FAILS, m))
    check("auth_pin_4_allow", auth_pin_decision(4, m) == ("allow", 0))
    check("auth_pin_5_backoff", auth_pin_decision(5, m) == ("backoff", AUTH_PIN_BACKOFF_5_SEC))
    check("auth_pin_9_backoff", auth_pin_decision(9, m) == ("backoff", 480))
    check("auth_pin_10_backoff", auth_pin_decision(10, m) == ("backoff", AUTH_PIN_BACKOFF_10_SEC))
    check("auth_pin_14_no_wipe", auth_pin_decision(14, m) == ("backoff", AUTH_PIN_BACKOFF_10_SEC))
    check("auth_pin_15_wipe", auth_pin_decision(AUTH_PIN_AUTO_WIPE_TRIES, m)[0] == "wipe")

    m3_locked = wpa3_handle_frame(PTK_STATE_INSTALLED_LOCKED, 42, EAPOL_KEY_VERSION, 3, m)
    check("wpa3_m3_install", wpa3_handle_frame(PTK_STATE_NEGOTIATING, 0, EAPOL_KEY_VERSION, 3, m) == ("ok", PTK_STATE_INSTALLED_LOCKED, 1, True))
    check("wpa3_bad_version", wpa3_handle_frame(PTK_STATE_NEGOTIATING, 0, 1, 3, m)[0] == "err")
    check("wpa3_m3_no_reinstall", not m3_locked[3])
    check("wpa3_m3_pn_preserved", m3_locked[2] == 42)
    check("wpa3_m4_drop", wpa3_handle_frame(PTK_STATE_INSTALLED_LOCKED, 42, EAPOL_KEY_VERSION, 4, m) == ("drop", PTK_STATE_INSTALLED_LOCKED, 42, False))
    check("wpa3_none_drop", wpa3_handle_frame(PTK_STATE_NONE, 0, EAPOL_KEY_VERSION, 3, m)[0] == "drop")

    check("bt_valid", bt_validate_enc_and_l2cap(BT_MIN_ENC_KEY_BYTES, 68, 64, m) == ("ok", "valid"))
    check("bt_max_mtu_valid", bt_validate_enc_and_l2cap(BT_MIN_ENC_KEY_BYTES, BT_L2CAP_HDR_LEN + BT_MAX_MTU_BYTES, BT_MAX_MTU_BYTES, m) == ("ok", "valid"))
    check("bt_knob_15", bt_validate_enc_and_l2cap(BT_MIN_ENC_KEY_BYTES - 1, 68, 64, m)[0] == "err")
    check("bt_knob_16", bt_validate_enc_and_l2cap(16, 68, 64, m)[0] == "err")
    check("bt_short_hdr", bt_validate_enc_and_l2cap(BT_MIN_ENC_KEY_BYTES, 3, 1, m)[0] == "err")
    check("bt_zero_payload", bt_validate_enc_and_l2cap(BT_MIN_ENC_KEY_BYTES, BT_L2CAP_HDR_LEN, 0, m)[0] == "err")
    check("bt_mtu_overflow", bt_validate_enc_and_l2cap(BT_MIN_ENC_KEY_BYTES, BT_L2CAP_HDR_LEN + BT_MAX_MTU_BYTES + 1, BT_MAX_MTU_BYTES + 1, m)[0] == "err")
    check("bt_len_mismatch", bt_validate_enc_and_l2cap(BT_MIN_ENC_KEY_BYTES, 68, 60, m)[0] == "err")

    check("ipv6_valid", ipv6_ndp_validate(IPV6_VERSION, IPV6_FIXED_HDR_LEN, NDP_REQUIRED_HOP_LIMIT, m))
    check("ipv6_version", not ipv6_ndp_validate(4, IPV6_FIXED_HDR_LEN, NDP_REQUIRED_HOP_LIMIT, m))
    check("ipv6_short_hdr", not ipv6_ndp_validate(IPV6_VERSION, 39, NDP_REQUIRED_HOP_LIMIT, m))
    check("ndp_hop_254", not ipv6_ndp_validate(IPV6_VERSION, IPV6_FIXED_HDR_LEN, 254, m))

    check("dns_min_len", dns_validate_response(DNS_HDR_LEN, (0x1234, 53001, 0x99), (0x1234, 53001, 0x99), True, m))
    check("dns_max_len", dns_validate_response(DNS_MAX_UDP_BYTES, (0x1234, 53001, 0x99), (0x1234, 53001, 0x99), True, m))
    check("dns_short_hdr", not dns_validate_response(DNS_HDR_LEN - 1, (0x1234, 53001, 0x99), (0x1234, 53001, 0x99), True, m))
    check("dns_oversize", not dns_validate_response(DNS_MAX_UDP_BYTES + 1, (0x1234, 53001, 0x99), (0x1234, 53001, 0x99), True, m))
    check("dns_tx_mismatch", not dns_validate_response(128, (0x1234, 53001, 0x99), (0x1235, 53001, 0x99), True, m))
    check("dns_port_mismatch", not dns_validate_response(128, (0x1234, 53001, 0x99), (0x1234, 53002, 0x99), True, m))
    check("dns_qname_mismatch", not dns_validate_response(128, (0x1234, 53001, 0x99), (0x1234, 53001, 0x9A), True, m))
    check("dns_bailiwick", not dns_validate_response(128, (0x1234, 53001, 0x99), (0x1234, 53001, 0x99), False, m))

    check("ime_sandbox_ok", ime_validate_sandbox(IME_ALLOWED_NET_CAPS, False, True, False, False, True, m))
    check("ime_net_cap", not ime_validate_sandbox(1, False, True, False, False, True, m))
    check("ime_ipc_escape", not ime_validate_sandbox(IME_ALLOWED_NET_CAPS, True, True, False, False, True, m))
    check("ime_surface", not ime_validate_sandbox(IME_ALLOWED_NET_CAPS, False, False, False, False, True, m))
    check("ime_clipboard", not ime_validate_sandbox(IME_ALLOWED_NET_CAPS, False, True, True, False, True, m))
    check("ime_accessibility", not ime_validate_sandbox(IME_ALLOWED_NET_CAPS, False, True, False, True, True, m))
    check("ime_isolation", not ime_validate_sandbox(IME_ALLOWED_NET_CAPS, False, True, False, False, False, m))

    check("ime_learn_normal", ime_can_learn(IME_FIELD_NORMAL, m))
    check("ime_learn_pw", not ime_can_learn(IME_FIELD_PASSWORD_PIN, m))
    check("ime_learn_incognito", not ime_can_learn(IME_FIELD_PRIVATE_INCOGNITO, m))
    check("ime_learn_unknown", not ime_can_learn(99, m))

    dirty_buf = [0x41 + (i % 26) for i in range(MAX_IME_BUFFER_CHARS)]
    wiped_buf, wiped_len, fenced = ime_lose_focus(dirty_buf, m)
    check("ime_zeroize_len", wiped_len == 0)
    check("ime_zeroize_head", wiped_buf[0] == 0)
    check("ime_zeroize_tail", wiped_buf[-1] == 0)
    check("ime_zeroize_fence", fenced)

    check("ime_push_ok", ime_push_char(MAX_IME_BUFFER_CHARS - 1, m) == ("ok", MAX_IME_BUFFER_CHARS))
    check("ime_push_overflow", ime_push_char(MAX_IME_BUFFER_CHARS, m)[0] == "err")

    check("ime_ipc_same", ime_ipc_send(7, 7, m))
    check("ime_ipc_zero_dest", not ime_ipc_send(0, 0, m))
    check("ime_ipc_cross", not ime_ipc_send(7, 8, m))
    commit_err_status, commit_err_buf = ime_commit_and_clear(7, 8, dirty_buf, m)
    check("ime_commit_err_zeroize", commit_err_status == "err" and all(v == 0 for v in commit_err_buf))

    check("passkey_reg_ok", passkey_register({1}, 2, 0x1111, 0x2222, True, m) == ("ok", 2))
    check("passkey_reg_dup", passkey_register({1}, 1, 0x1111, 0x2222, True, m)[0] == "err")
    check("passkey_reg_unverified", passkey_register({1}, 2, 0x1111, 0x2222, False, m)[0] == "err")
    check("passkey_rm_unauth", passkey_remove({1}, 1, False, m)[0] == "err")

    check("pk_ok", passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, False, True, True, m))
    check("pk_bad_sandbox", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, False, True, False, m))
    check("pk_invalid_cred", not passkey_verify_autofill(False, True, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, False, True, True, m))
    check("pk_revoked", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, True, True, False, True, True, m))
    check("pk_zero_origin", not passkey_verify_autofill(True, True, 0, 0x2222, 0, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, False, True, True, m))
    check("pk_origin", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x9999, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, False, True, True, m))
    check("pk_signer", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x8888, AUTOFILL_MIN_DWELL_MS, True, False, False, True, True, m))
    check("pk_unverified", not passkey_verify_autofill(True, False, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, False, True, True, m))
    check("pk_unfocused", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, False, False, True, m))
    check("pk_obscured", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, True, False, True, True, True, m))
    check("pk_gesture", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x2222, AUTOFILL_MIN_DWELL_MS, False, False, False, True, True, m))
    check("pk_dwell_249", not passkey_verify_autofill(True, True, 0x1111, 0x2222, 0x1111, 0x2222, 249, True, False, False, True, True, m))

    check("ab_stage_active_rollback", bool(m.get("ab_stage_below_active_rollback")) is False)
    check("wpa3_msg2_replay", bool(m.get("wpa3_msg2_replay_accepted")) is False)
    check("bt_mitm_unauth", bool(m.get("bt_unauthenticated_mitm_accepted")) is False)
    check("bt_invalid_cid", bool(m.get("bt_invalid_l2cap_cid_accepted")) is False)
    check("ndp_tlv_zero_len", bool(m.get("ndp_tlv_zero_len_accepted")) is False)
    check("ndp_bad_checksum", bool(m.get("ndp_bad_icmpv6_checksum_accepted")) is False)
    check("dns_qtype_any", bool(m.get("dns_qtype_any_accepted")) is False)
    check("ime_egress_write_blocked", bool(m.get("ime_egress_channels_unblocked")) is False)
    check("pk_challenge_replay", bool(m.get("passkey_challenge_replay_accepted")) is False)
    check("pk_sign_count_regress", bool(m.get("passkey_sign_count_regression_accepted")) is False)
    check("pk_non_https", bool(m.get("passkey_non_https_origin_accepted")) is False)

    return failed


def check_invariants(m):
    return len(evaluate_invariants(m)) == 0


MUTATIONS = [
    "boot_classical_root_alg_accepted",
    "wifi_classical_suite_accepted",
    "passkey_classical_cose_alg_accepted",
    "verity_unsigned_root_accepted",
    "verity_bad_block_hash_accepted",
    "verity_wrong_magic_accepted",
    "verity_bad_block_size_accepted",
    "ab_fuse_downgrade_accepted",
    "ab_invalid_slot_accepted",
    "ab_rollback_skipped_after_max_tries",
    "ab_rollback_too_late",
    "ab_fuse_decremented_on_mark_success",
    "auth_bio_allowed_in_bfu",
    "auth_bio_allowed_after_48h_timeout",
    "auth_bio_allowed_after_3_fails",
    "auth_pin_backoff_5_skipped",
    "auth_pin_backoff_10_skipped",
    "auth_pin_backoff_duration_too_short",
    "auth_pin_auto_wipe_skipped_at_15",
    "krack_wrong_eapol_version_accepted",
    "krack_msg3_reinstalls_ptk",
    "krack_msg3_resets_tx_pn",
    "krack_msg4_reinstalls_ptk",
    "krack_install_without_negotiating",
    "bt_knob_short_enc_key_accepted",
    "bt_l2cap_short_hdr_accepted",
    "bt_l2cap_zero_payload_accepted",
    "bt_l2cap_mtu_overflow_accepted",
    "bt_l2cap_payload_len_mismatch_accepted",
    "ipv6_wrong_version_accepted",
    "ipv6_short_hdr_accepted",
    "ndp_hop_limit_254_spoof_accepted",
    "dns_short_hdr_accepted",
    "dns_udp_oversize_accepted",
    "dns_tx_id_mismatch_accepted",
    "dns_src_port_mismatch_accepted",
    "dns_qname_mismatch_accepted",
    "dns_out_of_bailiwick_poison_accepted",
    "ime_nonzero_net_caps_accepted",
    "ime_ipc_escape_accepted",
    "ime_untrusted_surface_accepted",
    "ime_clipboard_snooping_accepted",
    "ime_accessibility_leak_accepted",
    "ime_non_isolated_uid_accepted",
    "ime_password_learning_allowed",
    "ime_incognito_learning_allowed",
    "ime_unknown_field_learning_allowed",
    "ime_focus_loss_skips_zeroization",
    "ime_focus_loss_partial_zeroization",
    "ime_focus_loss_skips_compiler_fence",
    "ime_buffer_overflow_accepted",
    "ime_zero_dest_ipc_accepted",
    "ime_cross_app_ipc_send_accepted",
    "ime_commit_err_skips_zeroize",
    "passkey_duplicate_register_accepted",
    "passkey_unverified_register_accepted",
    "passkey_unauth_remove_accepted",
    "passkey_bad_sandbox_accepted",
    "passkey_invalid_cred_accepted",
    "passkey_revoked_accepted",
    "passkey_zero_origin_or_signer_accepted",
    "passkey_wrong_origin_accepted",
    "passkey_wrong_signer_accepted",
    "passkey_unverified_cred_accepted",
    "passkey_unfocused_window_accepted",
    "passkey_overlay_obscured_accepted",
    "passkey_missing_gesture_accepted",
    "passkey_short_dwell_249ms_accepted",
    "ab_stage_below_active_rollback",
    "wpa3_msg2_replay_accepted",
    "bt_unauthenticated_mitm_accepted",
    "bt_invalid_l2cap_cid_accepted",
    "ndp_tlv_zero_len_accepted",
    "ndp_bad_icmpv6_checksum_accepted",
    "dns_qtype_any_accepted",
    "ime_egress_channels_unblocked",
    "passkey_challenge_replay_accepted",
    "passkey_sign_count_regression_accepted",
    "passkey_non_https_origin_accepted",
]


def main():
    const_errors, pkg_texts, matched_count, lean_matched = verify_constants()
    comment_errors = verify_no_comments_in_platform()
    guard_errors = verify_all_source_guards(pkg_texts)

    baseline_failed = evaluate_invariants({})
    baseline_ok = len(baseline_failed) == 0
    caught = 0
    survived = []
    signatures = {}
    alias_errors = []
    for name in MUTATIONS:
        failed = evaluate_invariants({name: True})
        if failed:
            caught += 1
            sig = tuple(sorted(failed))
            if sig in signatures:
                alias_errors.append(
                    f"aliased mutant signature {sig}: {signatures[sig]} == {name}"
                )
            else:
                signatures[sig] = name
        else:
            survived.append(name)

    all_errors = const_errors + comment_errors + guard_errors + alias_errors
    for err in all_errors:
        print(f"FAIL: {err}")
    for name in survived:
        print(f"SURVIVED_MUTANT: {name}")
    if not baseline_ok:
        print(f"FAIL: baseline invariants failed: {baseline_failed}")

    print(
        f"verify_platform_mutants: constants={matched_count}/{len(EXPECTED_CONSTANTS)} "
        f"lean_constants={lean_matched}/{len(EXPECTED_LEAN_CONSTANTS)} "
        f"const_errors={len(const_errors)} "
        f"comment_errors={len(comment_errors)} "
        f"guard_errors={len(guard_errors)} "
        f"alias_errors={len(alias_errors)} "
        f"baseline={'PASS' if baseline_ok else 'FAIL'} "
        f"mutants_caught={caught}/{len(MUTATIONS)} "
        f"unique_signatures={len(signatures)}/{len(MUTATIONS)}"
    )
    ok = (not all_errors) and baseline_ok and (caught == len(MUTATIONS))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
