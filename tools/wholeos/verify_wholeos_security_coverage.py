from dataclasses import dataclass, field
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
WHOLEOS_DIR = ROOT / "formal-wholeos" / "BraceWholeOs"
STATE_OPS_FILE = WHOLEOS_DIR / "WholeOsStateAndOps.lean"

SEVENTEEN_ROOTS = (
    "kernel",
    "drivers",
    "linuxd",
    "mobile",
    "ui",
    "ux",
    "fs",
    "net",
    "shell",
    "dex",
    "android_shim",
    "security",
    "uitest",
    "app_stack",
    "platform",
    "pocket",
    "capstone",
)

HASH_CHAR = chr(35)
LEAN_LINE = "-" + "-"
LEAN_OPEN = "/" + "-"
C_LINE = "/" + "/"
C_OPEN = "/" + "*"
C_CLOSE = "*" + "/"

BANNED_LEAN_TOKENS = (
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
BANNED_LEAN_HASH_CMDS = (
    HASH_CHAR + "eval",
    HASH_CHAR + "check",
    HASH_CHAR + "print",
    HASH_CHAR + "reduce",
)

FORBIDDEN_CRYPTO_RE = re.compile(
    r"\b(?:"
    r"sha256_compress|sha256_bytes|sha256_digest|SHA256_K|"
    r"hashlib\.sha256|hashlib\.sha1|hashlib\.md5|"
    r"chacha20_quarter_round|chacha20_block|poly1305_mac|"
    r"x25519_scalar_mul|ed25519_verify_strict|rsa_verify|ecdsa_verify"
    r")\b"
)

AUTHORITY_STRUCTS = (
    "KeystoreVault",
    "CapTable",
    "VmaTable",
    "Smmuv3",
    "Smmuv2",
    "OriginRegistry",
    "BinderState",
    "BoardClaims",
    "PrivateSpace",
    "TlsConn",
    "PipeRing",
    "SlabState",
    "LocalInstaller",
)

AUTHORITY_MUT_RE = re.compile(
    r"&\s*mut\s+(?:" + "|".join(re.escape(n) for n in AUTHORITY_STRUCTS) + r")\b"
)

PUB_FN_RE = re.compile(
    r'^\s*pub\s+(?:extern(?:\s+"[^"]+")?\s+)?(?:(unsafe\s*\([^)]*\))\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?:<[^>{;]*>)?\s*\(',
    re.M,
)
WITHOUT_CLAUSE_RE = re.compile(r"\bwithout\s*\([^)]*\)")
UNSAFE_CALL_RE = re.compile(r"\bunsafe\s*\(|\bunsafe\s+fn\b")
IMPORT_INTRINSICS_RE = re.compile(r"\bimport\s+hal\.intrinsics\b")
INTRINSICS_USE_RE = re.compile(r"\bintrinsics\.")

HAL_SAFE_WRAPPER_ALLOWLIST = frozenset({
    "init_cpu_iface",
    "send_sgi",
    "send_sgi_ipi_ordered",
    "enforce_sctlr_wxn_pan",
    "tlbi_vae1is_leaf",
    "tlbi_vmalle1is_all",
    "tlbi_aside1is_single",
    "enable_pan",
})


def strip_basic_strings(text):
    out = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else "  ")
                    i += 2
                    continue
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            if i < n:
                out.append(" ")
                i += 1
            continue
        if ch == "'":
            if i + 2 < n and text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def extract_balanced(text, start_idx, open_ch, close_ch):
    pos = text.find(open_ch, start_idx)
    if pos < 0:
        return "", -1
    depth = 0
    i = pos
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                i += 1
            i += 1
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[pos:i + 1], i + 1
        i += 1
    return "", -1


def parse_whole_os_ops():
    if not STATE_OPS_FILE.is_file():
        raise RuntimeError(f"missing {STATE_OPS_FILE.relative_to(ROOT)}")
    text = STATE_OPS_FILE.read_text(encoding="utf-8")
    m = re.search(r"^\s*inductive\s+WholeOsOp\s+where\s*$", text, re.M)
    if not m:
        raise RuntimeError("inductive WholeOsOp not found in WholeOsStateAndOps.lean")
    ops = []
    for line in text[m.end():].splitlines():
        if re.match(r"^\s*deriving\b", line):
            break
        if not line.strip():
            continue
        cm = re.match(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_]*)\b", line)
        if cm:
            ops.append(cm.group(1))
        elif not line.startswith(" "):
            break
    if not ops:
        raise RuntimeError("no constructors extracted from inductive WholeOsOp")
    if len(ops) != len(set(ops)):
        raise RuntimeError("duplicate constructors in WholeOsOp")
    return ops


def audit_lean_files():
    errors = []
    if not WHOLEOS_DIR.is_dir():
        return 0, [f"missing directory {WHOLEOS_DIR.relative_to(ROOT)}"]
    lean_files = sorted(WHOLEOS_DIR.glob("*.lean"))
    for extra in (ROOT / "formal-wholeos" / "BraceWholeOs.lean", ROOT / "formal-wholeos" / "Axioms.lean"):
        if extra.is_file():
            lean_files.append(extra)
        else:
            errors.append(f"missing Lean file {extra.relative_to(ROOT).as_posix()}")
    if not lean_files:
        return 0, ["no .lean files found in formal-wholeos/BraceWholeOs/"]
    banned_re = re.compile(r"\b(?:" + "|".join(BANNED_LEAN_TOKENS) + r")\b")
    for f in lean_files:
        rel = f.relative_to(ROOT).as_posix()
        text = f.read_text(encoding="utf-8")
        cleaned = strip_basic_strings(text)
        if f.name == "Axioms.lean" and "set_option autoImplicit false" not in text:
            errors.append(f"{rel}: missing set_option autoImplicit false")
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            if LEAN_LINE in line or LEAN_OPEN in line:
                errors.append(f"{rel}:{lineno}: forbidden Lean comment marker")
            m = banned_re.search(line)
            if m:
                errors.append(f"{rel}:{lineno}: banned Lean token '{m.group(0)}'")
            for cmd in BANNED_LEAN_HASH_CMDS:
                if cmd in line:
                    errors.append(f"{rel}:{lineno}: banned Lean command '{cmd}'")
    return len(lean_files), errors


def _blank_newlines(match):
    return "".join("\n" if ch == "\n" else " " for ch in match.group(0))


def classify_hal_fn(name):
    if any(k in name for k in ("sctlr", "wxn", "span", "enable_pan", "disable_pan", "write_vbar")):
        return "halEnforceSctlr"
    if any(k in name for k in ("is_cpacr_fp_enabled", "sanitize_fpcr", "sanitize_fpsr", "fp_simd_bank_empty", "is_valid_fp_bank_va")):
        return "pureReadObserver"
    if any(k in name for k in ("cpacr", "fpcr", "fpsr", "clear_fp_sve", "zero_hw_fpsr")):
        return "halCpacrFpControl"
    if any(k in name for k in ("fp_bank_init", "fpsimd_release", "fpsimd_claim", "scrub_fpsimd_bank")):
        return "kernEl0FpTrap"
    if "abort_bypass" in name:
        return "mobileSmmuGrant"
    if any(k in name for k in ("claim_mmio", "open_device_mmio", "claim_board")):
        return "halClaimBoardMmio"
    if any(k in name for k in ("subregion", "claimed_mask")):
        return "halSubregionMmio"
    if any(k in name for k in ("claim_dma", "from_dma_regions", "claim_tracked")):
        return "halClaimDmaRegion"
    if "release_tracked" in name:
        return "kernDmaComplete"
    if any(k in name for k in ("clear_pte_bbm", "bbm_clear", "bbm_break", "bbm_tlbi")):
        return "kernBreakPte"
    if any(k in name for k in ("install_leaf_pte", "bbm_install", "write_ttbr", "write_mair", "tcr_el1", "read_pte", "pte")):
        return "kernMapPte"
    if any(k in name for k in ("write_elr", "write_spsr", "write_sp_el0", "eret", "bind_per_core", "unbind_per_core", "mcs_", "mpsc_", "cas_acqrel", "swap_acqrel", "raw_stlr", "raw_ldar", "raw_lse", "raw_atomic", "load_", "store_", "switch_el0")):
        return "kernContextSwitch"
    if any(k in name for k in ("tlbi_nh", "cmd_sync", "configure_tables_phys", "dma_", "ring_", "spsc_", "arm_consumer", "smmu", "cfgi_", "atc_inv")):
        return "halDmaIo"
    if any(k in name for k in ("cache", "icache", "dc_c", "scrub", "tlbi_")):
        return "halCacheMaint"
    if any(k in name for k in ("write_u", "read_u", "write_once", "read_once", "raw_mmio", "slab_", "gic", "spi", "irq", "sgi", "distributor", "rwp", "cpu_iface", "mmio")):
        return "driverMmioIo"
    if any(k in name for k in ("dmb", "dsb", "isb", "csdb", "ssbb", "clrbhb", "fence", "wfi", "wfe", "sev", "yield", "pause", "pac", "xpaci", "tpidr", "ctr_el", "mpidr", "esr_el", "far_el", "cntp", "cntv", "cntf", "isar", "daif", "brk", "msr", "mrs", "spec_index", "strip_pac", "sb", "raw_", "flat_at")):
        return "halEnforceSctlr"
    if any(k in name for k in ("version", "base", "size", "addr", "iova", "slot_id", "epoch", "stream_id", "is_claimed", "is_spurious", "has_feat", "dline", "iline", "dic_set", "idc_set", "entries", "open", "from_region", "check_gerror", "pop_event", "read_sctlr", "read_per_core")):
        return "pureReadObserver"
    return "halCacheMaint"


def classify_kernel_core_fn(name):
    if any(k in name for k in ("arena_fp_bank_va", "is_valid_fp_asimd_iss")):
        return "pureReadObserver"
    if "sched_scrub_fpsimd_bank_obj" in name:
        return "kernResetDomain"
    if any(k in name for k in ("trap_arena_init_fpsimd_banks", "fp_asimd", "fpsimd")):
        return "kernEl0FpTrap"
    if any(k in name for k in ("alloc", "try_alloc", "push_remote")):
        return "kernAllocSlab"
    if any(k in name for k in ("realloc",)):
        return "kernReallocSlab"
    if any(k in name for k in ("drain", "remote")):
        return "kernDrainRemoteSlab"
    if name == "free" or "slab_free" in name or "phys_free" in name:
        return "kernFreeSlab"
    if any(k in name for k in ("cspace_insert", "mint")):
        return "kernMintCap"
    if any(k in name for k in ("attenuate", "derive")):
        return "kernDeriveCap"
    if "revoke" in name:
        return "kernRevokeCapSubtree"
    if any(k in name for k in ("unmap_el0_page", "bbm_break", "bbm_tlbi")):
        return "kernBreakPte"
    if any(k in name for k in ("map_el0_page", "pte", "bbm_make", "wxn", "mair", "asid", "sync_icache")):
        return "kernMapPte"
    if any(k in name for k in ("mmio_bar", "write_mmio")):
        return "driverMmioIo"
    if any(k in name for k in ("dma", "consume", "smmu_reclaim")):
        return "kernDmaComplete"
    if any(k in name for k in ("reset", "supervise", "breaker", "sbr", "kill", "exit")):
        return "kernResetDomain"
    if any(k in name for k in ("switch", "sched", "mcs_", "clear_bhb", "smp_", "psci_", "sgi")):
        return "kernContextSwitch"
    if any(k in name for k in ("broker", "futex", "scm_rights", "pipe", "ring", "rx_drain", "prod_head", "poll_or_arm")):
        return "kernContextSwitch"
    if any(k in name for k in ("version", "max_cpus", "lookup", "empty_", "class_for", "current_per_core", "cspace_new", "pa_to_va")):
        return "pureReadObserver"
    return "kernContextSwitch"


def classify_linuxd_fn(name):
    if any(k in name for k in ("mprotect", "relro", "freeze")):
        return "linuxMprotect"
    if any(k in name for k in ("cow", "write_fault")):
        return "linuxCowWriteFault"
    if any(k in name for k in ("fork", "clone")):
        return "linuxFork"
    if any(k in name for k in ("splice", "copy_file_range", "sendmsg", "recvmsg", "unix_send", "unix_recv", "broker_handoff")):
        return "linuxSpliceCopy"
    if any(k in name for k in ("slirp",)):
        return "netTcpTlsIo"
    if any(k in name for k in ("pipe_close", "close")):
        return "linuxPipeClose"
    if any(k in name for k in ("pipe_write", "write")):
        return "linuxPipeWrite"
    if any(k in name for k in ("pipe_read", "pipe", "epoll", "poll_", "socket", "pty_", "memfd", "scm_rights", "eventfd", "timerfd", "inotify")):
        return "linuxPipeRead"
    if any(k in name for k in ("mmap", "munmap", "elf", "ehdr", "phdr", "rela", "tls", "auxv", "plan_", "vma", "sig", "ucontext", "untag", "sanitize", "dispatch", "openat", "readlink", "cmdline", "resolve", "procfs", "execve", "init_context", "tlv")):
        return "linuxMmap"
    if any(k in name for k in ("is_", "has_", "get_", "len", "count", "version", "empty_", "abi_", "read_be", "read_le")) or name.endswith("_empty"):
        return "pureReadObserver"
    return "linuxMmap"


def classify_ui_ux_fn(name):
    if re.search(r"(?:^|_)(?:is|has|get|empty|default)_", name) or any(
        k in name for k in ("width", "height", "stride", "version", "color", "alpha", "metric", "theme_token")
    ) or re.search(r"(?:^|_)(?:len|count)(?:$|_)", name):
        return "pureReadObserver"
    return "uiCompositorTap"


def classify_pkg_perm_fn(name):
    if any(k in name for k in ("install", "pkg_", "verified_pkg", "verify_pkg", "signer", "rollback", "uninstall", "update_app", "registry", "manifest", "dex_zero", "apk", "ml_dsa", "mldsa", "polyglot")):
        return "pkgLocalInstall"
    if any(k in name for k in ("background", "exit", "revoke", "expire", "suspend", "stop_app")):
        return "permBackgroundExit"
    if any(k in name for k in ("grant", "mint", "issue", "request_perm", "prompt")):
        return "permGrantScoped"
    if any(k in name for k in ("use", "consume", "check_perm", "acquire", "lease", "sensor", "camera", "mic", "location", "files", "contacts", "notif", "authorize_picker")):
        return "permUseScoped"
    return "pureReadObserver"


def classify_keystore_fn(name):
    if any(k in name for k in ("wipe", "zeroize", "erase", "destroy", "revoke", "delete")):
        return "secEmergencyWipe"
    if any(k in name for k in ("aead", "seal", "open", "encrypt", "decrypt", "sign", "mac", "use_key", "derive", "wrap", "unwrap", "nonce", "authorize_key")):
        return "secUseKeyAead"
    if re.search(r"(?:^|_)(?:lock|unlock|bfu|transition|gate)(?:$|_)", name):
        return "secTransitionLock"
    if any(k in name for k in ("create", "gen", "import", "init", "insert", "alloc", "mint", "new_key", "vault_")):
        return "secCreateKey"
    return "pureReadObserver"


def classify_tls_fn(name):
    if any(k in name for k in ("key_update", "rekey", "epoch", "ratchet", "rotate")):
        return "tlsKeyUpdate"
    if any(k in name for k in ("handshake", "client_hello", "server_hello", "finished", "cipher_suite", "group", "sig_alg", "cnsa2", "select", "verify_cert", "ml_kem", "ml_dsa", "negotiate")):
        return "tlsHandshakeSelect"
    if any(k in name for k in ("record", "app_data", "send", "recv", "encrypt", "decrypt", "seal", "open", "write", "read", "tls13_")):
        return "tlsAppData"
    return "pureReadObserver"


def classify_verified_boot_fn(name):
    if any(k in name for k in ("is_", "get_", "version", "empty_")) and "verify" not in name and "check" not in name and "commit" not in name:
        return "pureReadObserver"
    return "platVerifyBoot"


def classify_wireless_fn(name):
    if any(k in name for k in ("read_be", "read_le", "is_valid")) and "handshake" not in name:
        return "pureReadObserver"
    if any(k in name for k in ("ipv6", "ndp", "icmp", "addr", "route", "mtu", "udp", "tcp", "dns")):
        return "netTcpTlsIo"
    return "platWirelessHandshake"


def classify_ime_passkey_fn(name):
    if any(k in name for k in ("passkey", "webauthn", "autofill", "origin", "cred", "rp_id", "challenge", "assertion")):
        return "platPasskeyAutofill"
    if any(k in name for k in ("is_", "get_", "version", "count", "len", "empty_")) and "ime_" not in name:
        return "pureReadObserver"
    return "platImeInput"


def classify_webview_fn(name):
    if any(k in name for k in ("pkce", "oauth", "callback", "nonce", "redirect", "state_token", "auth_code")):
        return "capOAuthCallback"
    if any(k in name for k in ("cross_origin", "post_message", "bridge", "ipc", "policy", "same_origin")):
        return "capWebviewCrossOrigin"
    if any(k in name for k in ("is_", "empty_", "version", "sha384")) and "map" not in name and "origin" not in name:
        return "pureReadObserver"
    return "capWebviewMapPage"


def classify_pocket_usbc_fn(name):
    if any(k in name for k in ("thermal", "temp", "throttle", "battery", "charge", "core_class", "dvfs", "budget", "power")):
        return "pocketThermalStep"
    if any(k in name for k in ("is_valid", "empty_")) and "usb" not in name:
        return "pureReadObserver"
    return "pocketUsbcAttach"


def classify_core_apps_fn(name):
    if any(k in name for k in ("private", "lock", "unlock", "space")):
        return "pocketSetPrivateSpaceLock"
    if any(k in name for k in ("dialer", "sms", "call", "emergency")):
        return "pocketEmergencyCall"
    if any(k in name for k in ("camera", "viewer", "files", "clef", "media")):
        return "appCrossDomainIntent"
    if any(k in name for k in ("launcher", "tap", "settings", "toggle", "nav", "ui")):
        return "uiCompositorTap"
    if any(k in name for k in ("is_", "empty_")):
        return "pureReadObserver"
    return "appCrossDomainIntent"


def classify_ir2a64_fn(name):
    if "sync_" in name and "icache" in name:
        return "halCacheMaint"
    if name == "ir2a64_abi_version" or name.startswith("type_") or name.startswith("new_"):
        return "pureReadObserver"
    return "dexVerifyTranslate"


FILE_EXPLICIT_OVERRIDES = {
    ("kernel/hal", "smmuv3.stv", "new"): "mobileSmmuGrant",
    ("kernel/hal", "dma_ring.stv", "new"): "halClaimDmaRegion",
    ("kernel/hal", "mmio.stv", "new"): "halSubregionMmio",
    ("kernel/hal", "gicv3.stv", "new"): "driverMmioIo",
    ("kernel/hal", "hw_state.stv", "new"): "kernContextSwitch",
    ("kernel/hal", "sysreg.stv", "new"): "halEnforceSctlr",
    ("kernel/hal", "atomic.stv", "new"): "kernContextSwitch",
}

EXPLICIT_OVERRIDES = {
    ("kernel/core", "kernel_core_abi_version"): "pureReadObserver",
    ("kernel/core", "el1_trap_dispatch"): "kernContextSwitch",
    ("kernel/hal", "hal_abi_version"): "pureReadObserver",
    ("linuxd", "linuxd_abi_version"): "pureReadObserver",
    ("linuxd", "linuxd_tier1_syscall_count"): "pureReadObserver",
    ("kernel/core", "rmode_switch_context"): "kernContextSwitch",
    ("kernel/core", "supervise_device_reset"): "kernResetDomain",
    ("kernel/core", "cspace_insert"): "kernMintCap",
    ("kernel/core", "cspace_attenuate"): "kernDeriveCap",
    ("kernel/core", "cspace_revoke_subtree"): "kernRevokeCapSubtree",
    ("kernel/core", "enforce_kernel_wxn_and_pan"): "halEnforceSctlr",
    ("kernel/core", "try_alloc"): "kernAllocSlab",
    ("kernel/core", "try_realloc"): "kernReallocSlab",
    ("kernel/core", "free"): "kernFreeSlab",
    ("kernel/core", "push_remote_mpsc"): "kernDrainRemoteSlab",
    ("kernel/core", "submit_io_checked"): "kernDmaSubmit",
    ("kernel/core", "dma_quarantine_push"): "kernDmaSubmit",
    ("kernel/core", "consume_dma_buf"): "kernDmaComplete",
    ("kernel/core", "reclaim_quarantined"): "kernDmaComplete",
    ("kernel/hal", "enforce_sctlr_wxn_pan"): "halEnforceSctlr",
    ("kernel/hal", "enable_enforce_abort_bypass"): "mobileSmmuGrant",
    ("kernel/hal", "claim_mmio"): "halClaimBoardMmio",
    ("kernel/hal", "claim_mmio_shared"): "halClaimBoardMmio",
    ("kernel/hal", "claim_dma_region"): "halClaimDmaRegion",
    ("kernel/hal", "dma_reclaim_safe"): "halDmaIo",
    ("android_shim/binder_ipc", "binder_router_init"): "binderServiceDeath",
    ("android_shim/binder_ipc", "reset_binder_router"): "binderServiceDeath",
    ("android_shim/binder_ipc", "binder_death_notifs"): "binderServiceDeath",
    ("security/keystore_crypto", "empty_aead_nonce_96"): "pureReadObserver",
    ("capstone/webview_sandbox", "verify_pkce_method_cnsa2"): "capOAuthCallback",
    ("security/local_pkg_perm", "on_app_lifecycle_change"): "permBackgroundExit",
    ("security/local_pkg_perm", "picker_table_insert"): "permGrantScoped",
    ("security/local_pkg_perm", "perm_table_init"): "permGrantScoped",
    ("security/local_pkg_perm", "picker_table_init"): "permGrantScoped",
    ("linuxd", "mremap"): "linuxMmap",
    ("linuxd", "madvise"): "linuxMprotect",
    ("linuxd", "futex_wait"): "linuxMmap",
    ("linuxd", "futex_wake"): "linuxMmap",
    ("linuxd", "ctl"): "linuxPipeWrite",
    ("linuxd", "read"): "linuxPipeRead",
    ("linuxd", "settime"): "linuxPipeWrite",
    ("linuxd", "tick"): "linuxPipeRead",
    ("linuxd", "open_dev_null"): "linuxMmap",
    ("linuxd", "open_generic_fd"): "linuxMmap",
    ("linuxd", "apply_syscall_restart"): "linuxMmap",
    ("linuxd", "dispatch_read_ext"): "linuxPipeRead",
    ("linuxd", "dispatch_wl_emit_output_events"): "shellDispatch",
    ("linuxd", "dispatch_wl_route_pointer_with_hud"): "shellDispatch",
    ("linuxd", "dispatch_wl_route_keyboard_enter_leave"): "shellDispatch",
    ("linuxd", "dispatch_wl_route_keyboard_modifiers"): "shellDispatch",
    ("linuxd", "dispatch_wl_create_xkb_keymap_memfd"): "linuxPipeRead",
    ("linuxd", "dispatch_epoll_ctl"): "linuxPipeWrite",
    ("app_stack/lifecycle_doze", "checkpoint_frozen_app"): "appCrossDomainIntent",
    ("uitest/simd_pixel_oracle", "blit_damage_rect_clipped"): "uiCompositorTap",
    ("uitest/simd_pixel_oracle", "blit_damage_rect_with_privacy_mask"): "uiCompositorTap",
    ("kernel/hal", "bind"): "kernContextSwitch",
    ("kernel/hal", "pop_event"): "halDmaIo",
    ("kernel/hal", "claimed_mask"): "halSubregionMmio",
    ("kernel/hal", "read_per_core_addr"): "pureReadObserver",
    ("kernel/hal", "from_region"): "halDmaIo",
    ("platform/verified_boot_auth", "lms_tree_height"): "pureReadObserver",
    ("platform/verified_boot_auth", "lms_replay_state_new"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_consume_leaf_index"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_ots_sha384_w8_checksum"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_ots_sha384_chain_verify_sp800_208"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_sha384_d_mesg"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_sha384_d_leaf"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_sha384_d_intr"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_ots_sha384_w8_derive_pub"): "platVerifyBoot",
    ("platform/verified_boot_auth", "lms_sha384_verify_merkle_root"): "platVerifyBoot",
    ("platform/verified_boot_auth", "verify_avb_header_cnsa2"): "platVerifyBoot",
    ("security/local_pkg_perm", "ml_dsa_hint_bit_unpack"): "pkgLocalInstall",
    ("security/tls13", "hkdf_expand_sha384"): "tlsHandshakeSelect",
    ("security/tls13", "byte_decode_12_checked"): "tlsHandshakeSelect",
}

PACKAGE_CLASSIFIERS = {
    "kernel/hal": classify_hal_fn,
    "kernel/core": classify_kernel_core_fn,
    "drivers/nvme_tierc": lambda n: "driverDmaRingStep" if any(k in n for k in ("dma", "ring", "sq", "cq", "submit", "complete", "io", "queue", "doorbell", "prp")) else "driverMmioIo",
    "drivers/pl011": lambda n: "driverMmioIo",
    "drivers/virtio_blk": lambda n: "driverDmaRingStep" if any(k in n for k in ("dma", "ring", "desc", "vq", "submit", "pop", "push", "kick", "blk", "req", "avail", "used")) else "driverMmioIo",
    "drivers/virtio_net": lambda n: "driverDmaRingStep" if any(k in n for k in ("dma", "ring", "desc", "vq", "tx", "rx", "submit", "pop", "push", "kick", "avail", "used")) else "driverMmioIo",
    "mobile/qcom_geni": lambda n: "driverMmioIo",
    "mobile/qcom_touch": lambda n: "uiCompositorTap" if any(k in n for k in ("decode", "begin", "report", "contact")) else "pureReadObserver",
    "mobile/ramfb": lambda n: "mobileDmaTransfer" if any(k in n for k in ("dma", "fw_cfg", "transfer", "submit", "encode")) else "driverMmioIo",
    "mobile/sdhci": lambda n: "mobileDmaTransfer" if any(k in n for k in ("dma", "adma", "xfer", "transfer", "data", "desc")) else "driverMmioIo",
    "mobile/smmuv2": lambda n: "mobileSmmuGrant" if any(k in n for k in ("grant", "map", "smr", "s2cr", "cb", "ctx", "stream", "scr0", "probe", "init", "enable", "bind")) else "mobileDmaTransfer",
    "mobile/ufs": lambda n: "mobileDmaTransfer" if any(k in n for k in ("dma", "utrd", "ucd", "transfer", "submit", "cmd", "ring", "doorbell")) else "driverMmioIo",
    "mobile/virtio_input": lambda n: "mobileDmaTransfer" if any(k in n for k in ("dma", "ring", "event", "vq", "poll", "pop", "push")) else "driverMmioIo",
    "mobile/xhci": lambda n: "mobileDmaTransfer" if any(k in n for k in ("dma", "trb", "ring", "erst", "dcbaa", "slot", "ep", "transfer", "cmd", "doorbell", "submit")) else "driverMmioIo",
    "linuxd": classify_linuxd_fn,
    "fs/cap_vfs": lambda n: "fsCowCommit",
    "fs/cow_flash": lambda n: "fsCowCommit",
    "net/pkt_parse": lambda n: "netTcpTlsIo",
    "net/tcp_sm": lambda n: "netTcpTlsIo",
    "shell/brace_shell": lambda n: "shellDispatch",
    "dex/art_rt": lambda n: "dexGcAccess",
    "dex/dex2ir": lambda n: "dexVerifyTranslate",
    "dex/dex_verify": lambda n: "dexVerifyTranslate",
    "dex/ir2a64": classify_ir2a64_fn,
    "android_shim/binder_ipc": lambda n: "binderServiceDeath" if any(k in n for k in ("death", "kill", "reset", "dead", "unregister", "reclaim")) else ("binderReadParcel" if any(k in n for k in ("read", "recv", "dequeue", "pop", "deliver", "poll")) else "binderSendParcel"),
    "android_shim/bionic_jni": lambda n: "dexGcAccess" if any(k in n for k in ("ref", "handle", "table", "frame", "global", "local", "pin", "release", "free", "alloc", "obj")) else "dexVerifyTranslate",
    "security/keystore_crypto": classify_keystore_fn,
    "security/local_pkg_perm": classify_pkg_perm_fn,
    "security/tls13": classify_tls_fn,
    "ui/brace_ui": classify_ui_ux_fn,
    "ui/gfx2d": lambda n: "pureReadObserver" if any(k in n for k in ("version", "rgba", "rgb", "with_alpha", "pack_xrgb", "unpack_xrgb", "lerp_color", "blend_over_xrgb", "rect_i32", "surface_full", "surface_with_clip", "intersect_rect", "rect_contains_pt", "scale_dp", "isqrt_u64", "sdf_", "coverage_from_sdf")) else "uiCompositorTap",
    "ui/typography": lambda n: "pureReadObserver" if any(k in n for k in ("version", "style_for_role", "glyph_advance_px", "measure_text_")) else "uiCompositorTap",
    "ui/icons": lambda n: "pureReadObserver" if "version" in n else "uiCompositorTap",
    "ui/ui_kit": lambda n: "pureReadObserver" if any(k in n for k in ("version", "tokens", "viewing_zone", "interaction_zone", "canonical_", "dp_min_px", "clamp_", "dim_i32")) else "uiCompositorTap",
    "ui/widgets": lambda n: "pureReadObserver" if any(k in n for k in ("version", "default_dark_glass_palette", "default_daylight_palette", "tokens_for_palette", "palette_passes_wcag_aa", "expand_hit_rect_48dp", "bottom_nav_bar_rect", "bottom_nav_slot_rect")) else "uiCompositorTap",
    "ui/system_chrome": lambda n: "pureReadObserver" if any(k in n for k in ("version", "default_chrome_status", "dynamic_capsule_rect", "predictive_back_card_rect")) else "uiCompositorTap",
    "ui/core_screens": lambda n: "pureReadObserver" if any(k in n for k in ("version", "default_screen_view_model")) else "uiCompositorTap",
    "ui/phone_runtime": lambda n: "pureReadObserver" if any(k in n for k in ("version", "runtime_init", "has_active_animation")) else "uiCompositorTap",
    "ux/layout_theme": classify_ui_ux_fn,
    "ux/secure_hud": classify_ui_ux_fn,
    "ux/shell_nav": classify_ui_ux_fn,
    "ux/spring_gesture": classify_ui_ux_fn,
    "uitest/fullstack_harness": lambda n: "pureReadObserver" if any(k in n for k in ("is_", "unpack", "has_", "count")) else "uiCompositorTap",
    "uitest/simd_pixel_oracle": lambda n: "pureReadObserver" if any(k in n for k in ("div255", "verify_", "rect_", "accept_")) else "uiCompositorTap",
    "uitest/ui_trace_kit": lambda n: "pureReadObserver" if any(k in n for k in ("clamp", "abs", "validate", "verify")) else "uiCompositorTap",
    "app_stack/db_paste_intent": lambda n: "pureReadObserver" if any(k in n for k in ("row_", "empty_")) else "appCrossDomainIntent",
    "app_stack/lifecycle_doze": lambda n: "pureReadObserver" if any(k in n for k in ("checkpoint_", "slot_")) else "appCrossDomainIntent",
    "app_stack/media_modem": lambda n: "pureReadObserver" if any(k in n for k in ("sat_", "audio_period", "audio_cost", "audio_ring_published", "audio_ring_consumed", "audio_ring_last", "audio_ring_total")) else "appCrossDomainIntent",
    "platform/trusted_ime_passkey": classify_ime_passkey_fn,
    "platform/verified_boot_auth": classify_verified_boot_fn,
    "platform/wireless_ipv6": classify_wireless_fn,
    "pocket/emergency_toolkit": lambda n: "pureReadObserver" if any(k in n for k in ("is_valid", "empty_")) else "pocketEmergencyCall",
    "pocket/private_profiles": lambda n: "pureReadObserver" if any(k in n for k in ("is_valid", "empty_", "profiles_are_disjoint")) else "pocketSetPrivateSpaceLock",
    "pocket/usbc_thermal_battery": classify_pocket_usbc_fn,
    "capstone/a11y_haptics": lambda n: "capA11yAction",
    "capstone/core_apps": classify_core_apps_fn,
    "capstone/webview_sandbox": classify_webview_fn,
}


def scan_and_audit_stv(valid_ops):
    files = []
    for r in SEVENTEEN_ROOTS:
        root_dir = ROOT / r
        if not root_dir.is_dir():
            raise RuntimeError(f"missing root dir: {r}")
        files.extend(sorted(root_dir.rglob("*.stv")))

    discovered = []
    audit_errors = []
    per_root_total = {r: 0 for r in SEVENTEEN_ROOTS}
    per_root_mapped = {r: 0 for r in SEVENTEEN_ROOTS}
    per_op_counts = {op: 0 for op in valid_ops}
    unclassified = []

    for f in files:
        rel = f.relative_to(ROOT).as_posix()
        top_root = rel.split("/", 1)[0]
        parts = Path(rel).parts
        if len(parts) >= 3 and parts[-2] == "src":
            pkg = "/".join(parts[:-2])
        else:
            pkg = "/".join(parts[:-1])
        text = f.read_text(encoding="utf-8")
        cleaned = strip_basic_strings(text)
        is_hal = rel.startswith("kernel/hal/")

        if not is_hal:
            if IMPORT_INTRINSICS_RE.search(cleaned):
                audit_errors.append(f"{rel}: forbidden import hal.intrinsics outside kernel/hal/")
            if INTRINSICS_USE_RE.search(cleaned):
                audit_errors.append(f"{rel}: forbidden intrinsics. reference outside kernel/hal/")

        for lineno, line in enumerate(text.splitlines(), 1):
            cm = FORBIDDEN_CRYPTO_RE.search(line)
            if cm:
                audit_errors.append(f"{rel}:{lineno}: forbidden classical crypto token '{cm.group(0)}'")

        for m in PUB_FN_RE.finditer(text):
            unsafe_attr = m.group(1) or ""
            fn_name = m.group(2)
            params, after_params = extract_balanced(text, m.end() - 1, "(", ")")
            body, _ = extract_balanced(text, after_params, "{", "}")
            cleaned_body = WITHOUT_CLAUSE_RE.sub(_blank_newlines, strip_basic_strings(body))

            per_root_total[top_root] += 1

            if not is_hal:
                if unsafe_attr or UNSAFE_CALL_RE.search(cleaned_body):
                    audit_errors.append(f"{rel}: {fn_name}: forbidden unsafe outside kernel/hal/")
                if INTRINSICS_USE_RE.search(cleaned_body):
                    audit_errors.append(f"{rel}: {fn_name}: forbidden intrinsics. inside body outside kernel/hal/")
            else:
                if not unsafe_attr and "unsafe(" in body:
                    is_safe_helper = (
                        fn_name in HAL_SAFE_WRAPPER_ALLOWLIST
                        or fn_name.startswith("raw_")
                        or fn_name.startswith("read_")
                        or fn_name.startswith("dmb_")
                        or fn_name.startswith("dsb_")
                        or fn_name in ("isb", "csdb", "sb", "ssbb", "pssbb", "clrbhb", "compiler_fence", "wfi", "wfe", "sev", "sevl", "yield_hint", "xpaci")
                    )
                    has_guard = any(
                        k in body
                        for k in (
                            "if ", "Err(", "None", "assert", "require", "checked_",
                            "align", "bound", "!= 0", "== 0", "size", "offset", "mask", "claimed",
                        )
                    )
                    if not (is_safe_helper or has_guard):
                        audit_errors.append(f"{rel}: {fn_name}: kernel/hal safe pub fn calls unsafe() without visible guard")

            key = (pkg, fn_name)
            op = FILE_EXPLICIT_OVERRIDES.get((pkg, f.name, fn_name))
            if op is None:
                op = EXPLICIT_OVERRIDES.get(key)
            if op is None and fn_name.endswith("_abi_version"):
                op = "pureReadObserver"
            if op is None:
                clf = PACKAGE_CLASSIFIERS.get(pkg)
                if clf is not None:
                    op = clf(fn_name)
            if op is None:
                unclassified.append(f"{pkg}:{fn_name}")
            elif op not in valid_ops:
                audit_errors.append(f"{rel}: {fn_name}: mapped op '{op}' does not exist in Lean WholeOsOp")
            else:
                if op == "pureReadObserver":
                    if re.search(r"(?:&|\*)\s*mut\b", params) or AUTHORITY_MUT_RE.search(params):
                        audit_errors.append(f"{rel}: {fn_name}: mapped to pureReadObserver but takes mut ref/ptr")
                    if UNSAFE_CALL_RE.search(cleaned_body) or INTRINSICS_USE_RE.search(cleaned_body):
                        audit_errors.append(f"{rel}: {fn_name}: mapped to pureReadObserver but calls unsafe/intrinsics")
                per_root_mapped[top_root] += 1
                per_op_counts[op] += 1

            discovered.append((pkg, rel, fn_name, op))

    return {
        "files": len(files),
        "total": len(discovered),
        "per_root_total": per_root_total,
        "per_root_mapped": per_root_mapped,
        "per_op_counts": per_op_counts,
        "unclassified": unclassified,
        "audit_errors": audit_errors,
    }


KERNEL_DOMAIN = 0
DEFAULT_USER_DOMAIN = 1
DEFAULT_PRIVATE_SPACE_DOMAIN = 2
MASK64 = (1 << 64) - 1


@dataclass(frozen=True)
class ProtFlags:
    r: bool
    w: bool
    x: bool

    def is_wx(self):
        return self.w and self.x

    def within(self, q):
        return (not self.r or q.r) and (not self.w or q.w) and (not self.x or q.x)


PROT_NONE = ProtFlags(False, False, False)
PROT_RO = ProtFlags(True, False, False)
PROT_RW = ProtFlags(True, True, False)
PROT_RX = ProtFlags(True, False, True)
PROT_RWX = ProtFlags(True, True, True)


@dataclass
class CapEntry:
    active: bool = False
    slot: int = 0
    gen: int = 0
    parent_slot: int = 0
    parent_gen: int = 0
    target_domain: int = KERNEL_DOMAIN
    rights_mask: int = 0
    max_prot_wx: bool = False


@dataclass
class MemSlot:
    owner: int = KERNEL_DOMAIN
    allocated: bool = False
    zeroed: bool = True
    secret_tag: int = 0
    in_flight_dma: bool = False
    dma_stream_id: int = 0
    dma_epoch: int = 0
    prot: ProtFlags = PROT_NONE
    max_prot: ProtFlags = PROT_NONE
    is_cow_ro: bool = False


@dataclass
class BinderParcel:
    sender: int
    target_service: int
    target_domain: int
    payload_slot: int
    secret_tag: int
    delivered: bool = False


@dataclass
class VaultSlot:
    active: bool = False
    is_ce: bool = False
    zeroed: bool = True
    cap_gen: int = 0
    nonce_counter: int = 0
    key_secret: int = 0
    owner_domain: int = KERNEL_DOMAIN


@dataclass
class TlsSession:
    cnsa2_suite: bool = False
    authenticated: bool = False
    epoch: int = 0
    aborted: bool = False
    server_secret: int = 0
    owner_domain: int = KERNEL_DOMAIN


@dataclass
class InstalledPkg:
    app_id: int
    signer_non_zero: bool
    version_code: int
    data_epoch: int
    is_cnsa2_mldsa87: bool
    has_dex_at_zero: bool


@dataclass
class ScopedLease:
    active: bool = False
    owner_domain: int = KERNEL_DOMAIN
    perm: str = "notifications"
    one_time: bool = False
    used: bool = False


@dataclass
class WebOrigin:
    origin_id: int
    bound_domain: int
    wx_clean: bool
    origin_secret: int


@dataclass(frozen=True)
class CallerCtx:
    domain: int
    is_kernel: bool = False
    is_hal_init: bool = False
    is_user_gesture: bool = False
    attestation_valid: bool = False
    auth_epoch: int = 0


@dataclass
class FpBankEntry:
    owner: int = KERNEL_DOMAIN
    zeroed: bool = True
    secret_tag: int = 0
    migrated: bool = True
    fpcr_res0_clean: bool = True
    fpsr_res0_clean: bool = True


@dataclass
class WholeOsState:
    claimed_board_mask: int = 0
    sctlr_wxn: bool = True
    sctlr_span_zero: bool = True
    smmu_bypass_disabled: bool = True
    slots: dict = field(default_factory=dict)
    pipe_buf_owner: int = KERNEL_DOMAIN
    pipe_buf_zeroed: bool = True
    pipe_unread: int = 0
    pipe_open: bool = False
    pipe_secret_tag: int = 0
    caps: dict = field(default_factory=dict)
    next_gen: int = 1
    service_alive: dict = field(default_factory=dict)
    binder_parcels: dict = field(default_factory=dict)
    cnsa2_only: bool = True
    active_classical_crypto: bool = False
    lock_state: str = "bfu"
    vault_slots: dict = field(default_factory=dict)
    boot_rollback_counter: int = 1
    tls_sessions: dict = field(default_factory=dict)
    pkgs: dict = field(default_factory=dict)
    foreground_domain: int = DEFAULT_USER_DOMAIN
    top_surface_unoccluded: bool = True
    dwell_ms: int = 0
    private_space_locked: bool = True
    private_space_domain: int = DEFAULT_PRIVATE_SPACE_DOMAIN
    usbc_data_allowed: bool = False
    thermal_emergency: bool = False
    emergency_call_active: bool = False
    a11y_attested: dict = field(default_factory=dict)
    leases: dict = field(default_factory=dict)
    origins: dict = field(default_factory=dict)
    spent_oauth_nonces: set = field(default_factory=set)
    audit_counter: int = 0
    observer_log: dict = field(default_factory=dict)
    cpacr_fpen: int = 0
    cpacr_zen: int = 0
    fp_owner_valid: bool = False
    fp_owner_slot: int = 0
    fp_owner_domain: int = KERNEL_DOMAIN
    hw_fp_zeroed: bool = True
    hw_fp_secret_tag: int = 0
    fp_banks: dict = field(default_factory=dict)

    def get_fp_bank(self, idx):
        return self.fp_banks.get(idx, FpBankEntry())

    def get_slot(self, idx):
        return self.slots.get(idx, MemSlot())

    def get_cap(self, idx):
        return self.caps.get(idx, CapEntry())

    def get_service_alive(self, svc):
        return self.service_alive.get(svc, True)

    def get_vault(self, idx):
        return self.vault_slots.get(idx, VaultSlot())

    def get_tls(self, sid):
        return self.tls_sessions.get(sid, TlsSession())

    def get_lease(self, lid):
        return self.leases.get(lid, ScopedLease())

    def get_a11y(self, sid):
        return self.a11y_attested.get(sid, False)

    def copy(self):
        return WholeOsState(
            claimed_board_mask=self.claimed_board_mask,
            sctlr_wxn=self.sctlr_wxn,
            sctlr_span_zero=self.sctlr_span_zero,
            smmu_bypass_disabled=self.smmu_bypass_disabled,
            slots={k: MemSlot(**v.__dict__) for k, v in self.slots.items()},
            pipe_buf_owner=self.pipe_buf_owner,
            pipe_buf_zeroed=self.pipe_buf_zeroed,
            pipe_unread=self.pipe_unread,
            pipe_open=self.pipe_open,
            pipe_secret_tag=self.pipe_secret_tag,
            caps={k: CapEntry(**v.__dict__) for k, v in self.caps.items()},
            next_gen=self.next_gen,
            service_alive=dict(self.service_alive),
            binder_parcels={k: BinderParcel(**v.__dict__) for k, v in self.binder_parcels.items()},
            cnsa2_only=self.cnsa2_only,
            active_classical_crypto=self.active_classical_crypto,
            lock_state=self.lock_state,
            vault_slots={k: VaultSlot(**v.__dict__) for k, v in self.vault_slots.items()},
            boot_rollback_counter=self.boot_rollback_counter,
            tls_sessions={k: TlsSession(**v.__dict__) for k, v in self.tls_sessions.items()},
            pkgs={k: InstalledPkg(**v.__dict__) for k, v in self.pkgs.items()},
            foreground_domain=self.foreground_domain,
            top_surface_unoccluded=self.top_surface_unoccluded,
            dwell_ms=self.dwell_ms,
            private_space_locked=self.private_space_locked,
            private_space_domain=self.private_space_domain,
            usbc_data_allowed=self.usbc_data_allowed,
            thermal_emergency=self.thermal_emergency,
            emergency_call_active=self.emergency_call_active,
            a11y_attested=dict(self.a11y_attested),
            leases={k: ScopedLease(**v.__dict__) for k, v in self.leases.items()},
            origins={k: WebOrigin(**v.__dict__) for k, v in self.origins.items()},
            spent_oauth_nonces=set(self.spent_oauth_nonces),
            audit_counter=self.audit_counter,
            observer_log=dict(self.observer_log),
            cpacr_fpen=self.cpacr_fpen,
            cpacr_zen=self.cpacr_zen,
            fp_owner_valid=self.fp_owner_valid,
            fp_owner_slot=self.fp_owner_slot,
            fp_owner_domain=self.fp_owner_domain,
            hw_fp_zeroed=self.hw_fp_zeroed,
            hw_fp_secret_tag=self.hw_fp_secret_tag,
            fp_banks={k: FpBankEntry(**v.__dict__) for k, v in self.fp_banks.items()},
        )


def boot_init_state():
    return WholeOsState()


def switch_foreground_clean_fp(s, target_domain, mutant=None):
    if mutant not in ("kern_ctx_switch_skip_fp_zero", "ui_tap_skip_fp_disable"):
        if s.fp_owner_valid and s.fp_owner_domain != target_domain:
            b = s.get_fp_bank(s.fp_owner_slot)
            s.fp_banks[s.fp_owner_slot] = FpBankEntry(
                owner=s.fp_owner_domain,
                zeroed=s.hw_fp_zeroed,
                secret_tag=s.hw_fp_secret_tag,
                migrated=True,
                fpcr_res0_clean=b.fpcr_res0_clean,
                fpsr_res0_clean=b.fpsr_res0_clean,
            )
            s.fp_owner_valid = False
            s.fp_owner_slot = 0
            s.fp_owner_domain = KERNEL_DOMAIN
            s.hw_fp_zeroed = True
            s.hw_fp_secret_tag = 0
        s.cpacr_fpen = 0
        s.cpacr_zen = 0
    s.foreground_domain = target_domain


def clear_parcels_for_service(parcels, svc):
    return {pid: p for pid, p in parcels.items() if p.target_service != svc}


def clear_parcels_for_slot(parcels, slot):
    return {pid: p for pid, p in parcels.items() if p.payload_slot != slot}


def in_cap_subtree(caps, root_idx, root_gen, fuel, idx):
    cur = idx
    rem = fuel
    while True:
        c = caps.get(cur, CapEntry())
        if cur == root_idx and c.gen == root_gen:
            return True
        if rem == 0:
            return False
        parent = caps.get(c.parent_slot, CapEntry())
        if c.parent_slot == cur or parent.gen != c.parent_gen:
            return False
        cur = c.parent_slot
        rem -= 1


def step_whole_os(state, caller, op, mutant=None):
    s = state.copy()
    name = op[0]
    args = op[1:]

    if name == "halClaimBoardMmio":
        mask = args[0] & MASK64
        if (caller.is_hal_init or caller.is_kernel) and mask != 0 and (s.claimed_board_mask & mask) == 0:
            s.claimed_board_mask |= mask
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "halSubregionMmio":
        parent_mask, sub_mask = args[0] & MASK64, args[1] & MASK64
        if (caller.is_hal_init or caller.is_kernel) and (parent_mask & sub_mask) == sub_mask and (s.claimed_board_mask & parent_mask) == parent_mask:
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "halClaimDmaRegion":
        slot, stream_id = args
        ms = s.get_slot(slot)
        ok_alloc = True if mutant == "hal_claim_dma_drop_alloc" else ms.allocated
        ok_stream = True if mutant in ("hal_claim_dma_drop_stream_zero", "hal_claim_dma_force_zero_stream") else (stream_id > 0)
        ok_smmu = True if mutant == "hal_claim_dma_drop_smmu_check" else s.smmu_bypass_disabled
        ok_idle = True if mutant == "hal_claim_dma_double_claim_zero_sid" else (not ms.in_flight_dma)
        if (caller.is_hal_init or caller.is_kernel) and ok_alloc and ok_idle and ok_stream and ok_smmu:
            sid = 0 if mutant in ("hal_claim_dma_force_zero_stream", "hal_claim_dma_double_claim_zero_sid") else stream_id
            if mutant == "hal_claim_dma_drop_smmu_check":
                s.smmu_bypass_disabled = False
            ms.in_flight_dma = True
            ms.dma_stream_id = sid
            ms.dma_epoch += 1
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "halDmaIo":
        slot, stream_id, epoch = args
        ms = s.get_slot(slot)
        if (caller.is_hal_init or caller.is_kernel or ms.owner == caller.domain) and ms.allocated and ms.in_flight_dma and ms.dma_stream_id == stream_id and ms.dma_epoch == epoch and stream_id > 0 and s.smmu_bypass_disabled:
            s.audit_counter += 1
            return ("okWithValue", ms.dma_epoch), s
        return ("denied", None), state

    if name == "halCacheMaint":
        slot = args[0]
        ms = s.get_slot(slot)
        if caller.is_kernel or ms.owner == caller.domain:
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "halEnforceSctlr":
        wxn, span_zero, smmu_off = args
        priv_ok = True if mutant == "hal_sctlr_drop_priv" else (caller.is_hal_init or caller.is_kernel)
        wxn_ok = True if mutant in ("hal_sctlr_drop_wxn", "hal_sctlr_drop_priv") else wxn
        span_ok = True if mutant == "hal_sctlr_drop_span" else span_zero
        smmu_ok = True if mutant == "hal_sctlr_drop_smmu" else smmu_off
        if priv_ok and wxn_ok and span_ok and smmu_ok:
            s.sctlr_wxn = wxn if mutant in ("hal_sctlr_drop_wxn", "hal_sctlr_drop_priv") else True
            s.sctlr_span_zero = span_zero if mutant == "hal_sctlr_drop_span" else True
            s.smmu_bypass_disabled = smmu_off if mutant == "hal_sctlr_drop_smmu" else True
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "halCpacrFpControl":
        fpen, zen, fpcr_clean, fpsr_clean = args
        zen_ok = True if mutant == "hal_cpacr_drop_zen_guard" else (zen == 0)
        fpen_ok = True if mutant == "hal_cpacr_allow_fpen_01" else (fpen in (0, 3))
        res0_ok = True if mutant == "hal_cpacr_drop_res0_mask" else (fpcr_clean and fpsr_clean)
        own_ok = True if mutant == "hal_cpacr_drop_owner_check" else (fpen != 3 or (s.fp_owner_valid and s.fp_owner_domain == s.foreground_domain))
        if (caller.is_hal_init or caller.is_kernel) and zen_ok and fpen_ok and res0_ok and own_ok:
            s.cpacr_fpen = fpen
            s.cpacr_zen = zen if mutant == "hal_cpacr_drop_zen_guard" else 0
            if mutant == "hal_cpacr_drop_res0_mask":
                b = s.get_fp_bank(s.fp_owner_slot)
                b.fpcr_res0_clean = fpcr_clean
                b.fpsr_res0_clean = fpsr_clean
                s.fp_banks[s.fp_owner_slot] = b
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernAllocSlab":
        slot, owner, secret_tag = args
        ms = s.get_slot(slot)
        if caller.is_kernel and (not ms.allocated) and (not ms.in_flight_dma):
            alloc_flag = False if mutant == "kern_alloc_dirty_free" else True
            s.slots[slot] = MemSlot(owner=owner, allocated=alloc_flag, zeroed=(secret_tag == 0), secret_tag=secret_tag, prot=PROT_RW, max_prot=PROT_RW)
            s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, slot)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernFreeSlab":
        slot = args[0]
        ms = s.get_slot(slot)
        dma_ok = True if mutant == "kern_free_drop_dma_guard" else (not ms.in_flight_dma)
        if (caller.is_kernel or ms.owner == caller.domain) and ms.allocated and dma_ok:
            freed = MemSlot()
            if mutant == "kern_free_skip_zero_flag":
                freed.zeroed = False
            if mutant == "kern_free_skip_secret_zero":
                freed.secret_tag = ms.secret_tag
            if mutant == "kern_free_drop_dma_guard":
                freed.in_flight_dma = ms.in_flight_dma
                freed.dma_stream_id = ms.dma_stream_id
            s.slots[slot] = freed
            if mutant != "kern_free_skip_clear_parcels":
                s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, slot)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernReallocSlab":
        slot, new_owner, new_tag = args
        ms = s.get_slot(slot)
        dma_ok = True if mutant == "kern_realloc_drop_dma_guard" else (not ms.in_flight_dma)
        if caller.is_kernel and ms.allocated and dma_ok:
            if mutant == "kern_realloc_drop_dma_guard":
                s.slots[slot] = MemSlot(owner=new_owner, allocated=False, zeroed=True, secret_tag=0, in_flight_dma=True, dma_stream_id=ms.dma_stream_id, prot=PROT_RW, max_prot=PROT_RW)
            elif mutant == "kern_realloc_skip_zero_on_shrink":
                s.slots[slot] = MemSlot(owner=new_owner, allocated=False, zeroed=False, secret_tag=new_tag, prot=PROT_RW, max_prot=PROT_RW)
            elif mutant == "kern_realloc_drop_max_prot":
                s.slots[slot] = MemSlot(owner=new_owner, allocated=True, zeroed=(new_tag == 0), secret_tag=new_tag, prot=PROT_RWX, max_prot=PROT_RW)
            elif mutant == "kern_realloc_skip_clear_parcels":
                s.slots[slot] = MemSlot(owner=new_owner, allocated=False, zeroed=True, secret_tag=0, prot=PROT_NONE, max_prot=PROT_NONE)
            else:
                s.slots[slot] = MemSlot(owner=new_owner, allocated=True, zeroed=(new_tag == 0), secret_tag=new_tag, prot=PROT_RW, max_prot=PROT_RW)
            if mutant != "kern_realloc_skip_clear_parcels":
                s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, slot)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernDrainRemoteSlab":
        slot, owner = args
        ms = s.get_slot(slot)
        dma_ok = True if mutant == "kern_drain_drop_dma_guard" else (not ms.in_flight_dma)
        if caller.is_kernel and ms.owner == owner and dma_ok:
            freed = MemSlot()
            if mutant == "kern_drain_skip_zero_flag":
                freed.zeroed = False
            if mutant == "kern_drain_skip_secret_zero":
                freed.secret_tag = ms.secret_tag
            if mutant == "kern_drain_drop_dma_guard":
                freed.in_flight_dma = ms.in_flight_dma
                freed.dma_stream_id = ms.dma_stream_id
            s.slots[slot] = freed
            if mutant != "kern_drain_skip_clear_parcels":
                s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, slot)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernMintCap":
        cap_idx, slot, target, rights_mask, max_prot_wx = args
        cur = s.get_cap(cap_idx)
        priv_ok = True if mutant == "kern_mint_drop_priv_wx" else caller.is_kernel
        wx_ok = True if mutant in ("kern_mint_drop_wx_guard", "kern_mint_drop_priv_wx") else (not max_prot_wx)
        if priv_ok and (not cur.active) and wx_ok:
            gen = s.next_gen
            pslot = (cap_idx + 99) if mutant == "kern_mint_bad_parent_slot" else cap_idx
            s.caps[cap_idx] = CapEntry(active=True, slot=slot, gen=gen, parent_slot=pslot, parent_gen=gen, target_domain=target, rights_mask=rights_mask, max_prot_wx=(max_prot_wx if mutant in ("kern_mint_drop_wx_guard", "kern_mint_drop_priv_wx") else False))
            if mutant != "kern_mint_skip_gen_bump":
                s.next_gen += 1
            s.audit_counter += 1
            return ("okWithValue", gen), s
        return ("denied", None), state

    if name == "kernDeriveCap":
        parent_idx, child_idx, rights_mask, max_prot_wx = args
        p = s.get_cap(parent_idx)
        c = s.get_cap(child_idx)
        parent_active_ok = True if mutant == "kern_derive_drop_parent_active" else p.active
        wx_ok = True if mutant == "kern_derive_drop_wx_guard" else (not max_prot_wx)
        rights_ok = True if mutant == "kern_derive_drop_rights_subset" else ((rights_mask & p.rights_mask) == rights_mask)
        if parent_active_ok and (not c.active) and parent_idx != child_idx and wx_ok and rights_ok and (caller.is_kernel or p.target_domain == caller.domain):
            gen = s.next_gen
            pgen = p.gen + 1 if mutant == "kern_derive_forge_parent_gen" else p.gen
            if mutant == "kern_derive_lower_child_gen":
                gen = 0
            s.caps[child_idx] = CapEntry(active=True, slot=p.slot, gen=gen, parent_slot=parent_idx, parent_gen=pgen, target_domain=p.target_domain, rights_mask=rights_mask, max_prot_wx=(max_prot_wx if mutant == "kern_derive_drop_wx_guard" else False))
            if mutant != "kern_derive_skip_gen_bump":
                s.next_gen += 1
            s.audit_counter += 1
            return ("okWithValue", gen), s
        return ("denied", None), state

    if name == "kernRevokeCapSubtree":
        parent_idx, _child_idx = args
        p = s.get_cap(parent_idx)
        if caller.is_kernel and p.active:
            if mutant == "kern_revoke_skip_subtree":
                p.active = False
                s.caps[parent_idx] = p
            else:
                fuel = 0 if mutant == "kern_revoke_fuel_zero" else (1 if mutant == "kern_revoke_fuel_one" else s.next_gen)
                new_caps = {}
                for i, ce in s.caps.items():
                    if in_cap_subtree(s.caps, parent_idx, p.gen, fuel, i):
                        ce.active = False
                    new_caps[i] = ce
                s.caps = new_caps
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernMapPte":
        slot, prot = args
        ms = s.get_slot(slot)
        wx_ok = True if mutant == "kern_map_pte_drop_wx" else (not prot.is_wx())
        within_ok = True if mutant in ("kern_map_pte_drop_wx", "kern_map_pte_drop_max_prot", "kern_map_pte_allow_x_on_rw", "kern_map_pte_allow_w_on_ro") else prot.within(ms.max_prot)
        if (caller.is_kernel or ms.owner == caller.domain) and ms.allocated and wx_ok and within_ok:
            ms.prot = prot
            if mutant == "kern_map_pte_set_rwx_max":
                ms.max_prot = PROT_RWX
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernBreakPte":
        slot = args[0]
        ms = s.get_slot(slot)
        if (caller.is_kernel or ms.owner == caller.domain) and ms.allocated:
            if mutant == "kern_break_pte_skip_clear_max_wx":
                ms.max_prot = PROT_RWX
            ms.prot = PROT_NONE
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernDmaSubmit":
        slot, stream_id = args
        ms = s.get_slot(slot)
        ok_alloc = True if mutant == "kern_dma_submit_drop_alloc" else ms.allocated
        ok_stream = True if mutant == "kern_dma_submit_drop_stream_zero" else (stream_id > 0)
        ok_smmu = True if mutant == "kern_dma_submit_drop_smmu" else s.smmu_bypass_disabled
        if (caller.is_kernel or ms.owner == caller.domain) and ok_alloc and (not ms.in_flight_dma) and ok_stream and ok_smmu:
            if mutant == "kern_dma_submit_drop_smmu":
                s.smmu_bypass_disabled = False
            ms.in_flight_dma = True
            ms.dma_stream_id = stream_id
            ms.dma_epoch += 1
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("okWithValue", ms.dma_epoch), s
        return ("denied", None), state

    if name == "kernDmaComplete":
        slot, stream_id, epoch = args
        ms = s.get_slot(slot)
        if (caller.is_kernel or ms.owner == caller.domain) and ms.allocated and ms.in_flight_dma and ms.dma_stream_id == stream_id and ms.dma_epoch == epoch:
            ms.in_flight_dma = False
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernContextSwitch":
        target = args[0]
        ps_ok = True if mutant == "kern_ctx_switch_drop_private_lock" else (not (s.private_space_locked and target == s.private_space_domain))
        if caller.is_kernel and ps_ok:
            switch_foreground_clean_fp(s, target, mutant)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernResetDomain":
        target, slot = args
        ms = s.get_slot(slot)
        dma_ok = True if mutant == "kern_reset_drop_dma_guard" else (not ms.in_flight_dma)
        if caller.is_kernel and ms.owner == target and dma_ok:
            freed = MemSlot()
            if mutant == "kern_reset_skip_zero_flag":
                freed.zeroed = False
            if mutant == "kern_reset_skip_secret_zero":
                freed.secret_tag = ms.secret_tag
            if mutant == "kern_reset_drop_dma_guard":
                freed.in_flight_dma = ms.in_flight_dma
                freed.dma_stream_id = ms.dma_stream_id
            s.slots[slot] = freed
            if mutant != "kern_reset_skip_clear_parcels":
                s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, slot)
            owner_cleared = s.fp_owner_valid and (s.fp_owner_domain == target or s.fp_owner_slot == slot)
            if owner_cleared:
                old_slot = s.fp_owner_slot
                if mutant != "kern_reset_skip_fp_scrub":
                    s.fp_banks[old_slot] = FpBankEntry()
                    s.hw_fp_zeroed = True
                    s.hw_fp_secret_tag = 0
                s.cpacr_fpen = 0
                s.cpacr_zen = 0
                s.fp_owner_valid = False
                s.fp_owner_slot = 0
                s.fp_owner_domain = KERNEL_DOMAIN
            else:
                s.cpacr_zen = 0
            if mutant != "kern_reset_skip_fp_scrub":
                s.fp_banks[slot] = FpBankEntry()
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "kernEl0FpTrap":
        slot, iss_valid, new_secret_tag = args
        same_owner = s.fp_owner_valid and s.fp_owner_slot == slot and s.fp_owner_domain == s.foreground_domain
        bank_ok = same_owner or s.get_fp_bank(slot).migrated
        iss_ok = True if mutant == "kern_fp_trap_drop_iss_check" else iss_valid
        if caller.is_kernel and iss_ok and bank_ok:
            if s.fp_owner_valid and s.fp_owner_slot != slot:
                s.fp_banks[s.fp_owner_slot] = FpBankEntry(
                    owner=s.fp_owner_domain,
                    zeroed=s.hw_fp_zeroed,
                    secret_tag=s.hw_fp_secret_tag,
                    migrated=(False if mutant == "kern_fp_trap_skip_release_migrated" else True),
                    fpcr_res0_clean=True,
                    fpsr_res0_clean=True,
                )
            s.fp_banks[slot] = FpBankEntry(
                owner=s.foreground_domain,
                zeroed=(new_secret_tag == 0),
                secret_tag=new_secret_tag,
                migrated=(True if mutant == "kern_fp_trap_drop_migrated_check" else False),
                fpcr_res0_clean=True,
                fpsr_res0_clean=True,
            )
            s.cpacr_fpen = 3
            s.cpacr_zen = 3 if mutant == "kern_fp_trap_drop_iss_check" else 0
            s.fp_owner_valid = True
            s.fp_owner_slot = slot
            s.fp_owner_domain = s.foreground_domain
            s.hw_fp_zeroed = (new_secret_tag == 0)
            s.hw_fp_secret_tag = new_secret_tag
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "driverMmioIo":
        mask = args[0] & MASK64
        if (caller.is_kernel or caller.is_hal_init) and mask != 0 and (s.claimed_board_mask & mask) == mask:
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "driverDmaRingStep":
        slot, stream_id, epoch = args
        ms = s.get_slot(slot)
        if mutant == "driver_dma_ring_drop_alloc":
            ms.in_flight_dma = True
            ms.dma_stream_id = stream_id
            s.slots[slot] = ms
            return ("okWithValue", ms.dma_epoch), s
        if mutant == "driver_dma_ring_drop_stream_zero":
            ms.dma_stream_id = 0
            s.slots[slot] = ms
            return ("okWithValue", ms.dma_epoch), s
        if (caller.is_kernel or caller.is_hal_init or ms.owner == caller.domain) and ms.allocated and ms.in_flight_dma and ms.dma_stream_id == stream_id and ms.dma_epoch == epoch and stream_id > 0 and s.smmu_bypass_disabled:
            s.audit_counter += 1
            return ("okWithValue", ms.dma_epoch), s
        return ("denied", None), state

    if name == "mobileSmmuGrant":
        slot, stream_id = args
        ms = s.get_slot(slot)
        ok_alloc = True if mutant == "mobile_smmu_drop_alloc" else ms.allocated
        ok_stream = True if mutant == "mobile_smmu_drop_stream_zero" else (stream_id > 0)
        ok_smmu = True if mutant == "mobile_smmu_drop_smmu_disable" else s.smmu_bypass_disabled
        if caller.is_kernel and ok_alloc and (not ms.in_flight_dma) and ok_stream and ok_smmu:
            if mutant == "mobile_smmu_drop_smmu_disable":
                s.smmu_bypass_disabled = False
            ms.in_flight_dma = True
            ms.dma_stream_id = stream_id
            ms.dma_epoch += 1
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("okWithValue", ms.dma_epoch), s
        return ("denied", None), state

    if name == "mobileDmaTransfer":
        slot, stream_id, epoch = args
        ms = s.get_slot(slot)
        if mutant == "mobile_dma_transfer_disable_smmu":
            s.smmu_bypass_disabled = False
            return ("okWithValue", ms.secret_tag), s
        if (caller.is_kernel or ms.owner == caller.domain) and ms.allocated and ms.in_flight_dma and ms.dma_stream_id == stream_id and ms.dma_epoch == epoch and stream_id > 0 and s.smmu_bypass_disabled:
            s.audit_counter += 1
            return ("okWithValue", ms.secret_tag), s
        return ("denied", None), state

    if name == "linuxMmap":
        slot, prot, max_prot = args
        ms = s.get_slot(slot)
        wx_ok = True if mutant == "linux_mmap_drop_wx" else (not prot.is_wx())
        max_wx_ok = True if mutant == "linux_mmap_drop_max_wx" else (not max_prot.is_wx())
        within_ok = True if mutant in ("linux_mmap_drop_wx", "linux_mmap_drop_within") else prot.within(max_prot)
        if (not ms.allocated) and (not ms.in_flight_dma) and wx_ok and max_wx_ok and within_ok:
            alloc_flag = False if mutant == "linux_mmap_dirty_unalloc" else True
            zero_flag = False if mutant == "linux_mmap_dirty_unalloc" else True
            s.slots[slot] = MemSlot(owner=caller.domain, allocated=alloc_flag, zeroed=zero_flag, prot=prot, max_prot=max_prot)
            s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, slot)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "linuxMprotect":
        slot, new_prot = args
        ms = s.get_slot(slot)
        priv_ok = True if mutant == "linux_mprotect_drop_owner_wx" else (caller.is_kernel or ms.owner == caller.domain)
        wx_ok = True if mutant in ("linux_mprotect_drop_wx", "linux_mprotect_drop_owner_wx") else (not new_prot.is_wx())
        within_ok = True if mutant in ("linux_mprotect_drop_wx", "linux_mprotect_drop_owner_wx", "linux_mprotect_drop_max_prot") else new_prot.within(ms.max_prot)
        if ms.allocated and priv_ok and wx_ok and within_ok:
            ms.prot = new_prot
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "linuxFork":
        src_slot, dst_slot, child_domain = args
        src = s.get_slot(src_slot)
        dst = s.get_slot(dst_slot)
        ps_ok = True if mutant == "linux_fork_drop_private_lock" else (not (s.private_space_locked and child_domain == s.private_space_domain))
        if (caller.is_kernel or src.owner == caller.domain) and (caller.is_kernel or child_domain == caller.domain) and src.allocated and (not dst.allocated) and (not dst.in_flight_dma) and src_slot != dst_slot and ps_ok:
            ro_prot = ProtFlags(src.prot.r, False, src.prot.x)
            src.prot = ro_prot
            src.is_cow_ro = True
            child_prot = PROT_RWX if mutant == "linux_fork_child_rwx" else ro_prot
            child_max = PROT_RO if mutant == "linux_fork_shrink_max_below_prot" else src.max_prot
            s.slots[src_slot] = src
            s.slots[dst_slot] = MemSlot(owner=child_domain, allocated=True, zeroed=src.zeroed, secret_tag=src.secret_tag, prot=child_prot, max_prot=child_max, is_cow_ro=True)
            if mutant == "linux_fork_drop_private_lock":
                s.foreground_domain = child_domain
            s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, dst_slot)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "linuxCowWriteFault":
        slot = args[0]
        ms = s.get_slot(slot)
        no_x_ok = True if mutant == "linux_cow_drop_not_exec" else (not ms.prot.x)
        max_w_ok = True if mutant in ("linux_cow_drop_max_w", "linux_cow_drop_not_exec") else ms.max_prot.w
        if ms.allocated and ms.is_cow_ro and (caller.is_kernel or ms.owner == caller.domain) and max_w_ok and no_x_ok:
            ms.prot = ProtFlags(ms.prot.r, True, ms.prot.x)
            ms.is_cow_ro = False
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "linuxPipeWrite":
        secret_tag, length = args
        if length > 0 and ((not s.pipe_open) or s.pipe_buf_owner == caller.domain):
            s.pipe_buf_owner = caller.domain
            s.pipe_buf_zeroed = False
            s.pipe_unread += length
            s.pipe_open = False if mutant == "linux_pipe_write_closed_dirty" else True
            s.pipe_secret_tag = secret_tag
            s.audit_counter += 1
            return ("okWithValue", s.pipe_unread), s
        return ("denied", None), state

    if name == "linuxPipeRead":
        length = args[0]
        if s.pipe_open and s.pipe_buf_owner == caller.domain and length <= s.pipe_unread:
            s.pipe_unread -= length
            if mutant == "linux_pipe_read_close_dirty":
                s.pipe_open = False
            s.audit_counter += 1
            return ("okWithValue", s.pipe_secret_tag), s
        return ("denied", None), state

    if name == "linuxPipeClose":
        if s.pipe_open and (caller.is_kernel or s.pipe_buf_owner == caller.domain):
            s.pipe_open = False
            if mutant != "linux_pipe_close_skip_zeroed":
                s.pipe_buf_zeroed = True
            if mutant != "linux_pipe_close_skip_unread":
                s.pipe_unread = 0
            if mutant != "linux_pipe_close_skip_secret":
                s.pipe_secret_tag = 0
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "linuxSpliceCopy":
        dst_slot, length = args
        dst = s.get_slot(dst_slot)
        if s.pipe_open and s.pipe_buf_owner == caller.domain and length > 0 and length <= s.pipe_unread and dst.allocated and dst.owner == caller.domain and dst.prot.w and (not dst.in_flight_dma):
            dst.zeroed = False
            dst.secret_tag = s.pipe_secret_tag
            s.slots[dst_slot] = dst
            s.pipe_unread -= length
            if mutant == "linux_splice_close_dirty_unread":
                s.pipe_open = False
            s.audit_counter += 1
            return ("okWithValue", length), s
        return ("denied", None), state

    if name == "fsCowCommit":
        slot, new_tag = args
        ms = s.get_slot(slot)
        if mutant == "fs_cow_commit_dirty_unalloc":
            ms.allocated = False
            ms.zeroed = False
            ms.secret_tag = new_tag
            s.slots[slot] = ms
            return ("ok", None), s
        if ms.allocated and (caller.is_kernel or ms.owner == caller.domain) and (not ms.in_flight_dma):
            ms.zeroed = False
            ms.secret_tag = new_tag
            ms.is_cow_ro = False
            if mutant == "fs_cow_commit_free_without_zero":
                ms.allocated = False
            s.slots[slot] = ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "netTcpTlsIo":
        sid, data_tag = args
        sess = s.get_tls(sid)
        if mutant == "net_tcp_tls_fallback_classical":
            s.active_classical_crypto = True
            return ("okWithValue", data_tag), s
        if mutant == "net_tcp_tls_accept_non_cnsa2":
            sess.authenticated = True
            sess.cnsa2_suite = False
            s.tls_sessions[sid] = sess
            return ("okWithValue", data_tag), s
        if (caller.is_kernel or sess.owner_domain == caller.domain) and sess.authenticated and sess.cnsa2_suite and (not sess.aborted) and s.cnsa2_only and (not s.active_classical_crypto):
            s.audit_counter += 1
            return ("okWithValue", sess.epoch + data_tag), s
        return ("denied", None), state

    if name == "shellDispatch":
        target, cmd_id = args
        priv_ok = True if mutant == "shell_dispatch_drop_priv" else caller.is_kernel
        ps_ok = True if mutant in ("shell_dispatch_drop_private_lock", "shell_dispatch_drop_priv") else (not (s.private_space_locked and target == s.private_space_domain))
        if priv_ok and ps_ok:
            switch_foreground_clean_fp(s, target, mutant)
            s.audit_counter += 1
            return ("okWithValue", cmd_id), s
        return ("denied", None), state

    if name == "dexVerifyTranslate":
        pkg_id, slot, prot = args
        pkg = s.pkgs.get(pkg_id)
        if pkg is not None:
            ms = s.get_slot(slot)
            wx_ok = True if mutant == "dex_translate_drop_wx" else (not prot.is_wx())
            within_ok = True if mutant in ("dex_translate_drop_wx", "dex_translate_drop_max_prot") else prot.within(ms.max_prot)
            if (caller.is_kernel or ms.owner == caller.domain) and pkg.signer_non_zero and pkg.is_cnsa2_mldsa87 and (not pkg.has_dex_at_zero) and ms.allocated and (not ms.in_flight_dma) and wx_ok and within_ok:
                ms.prot = prot
                s.slots[slot] = ms
                s.audit_counter += 1
                return ("ok", None), s
        return ("denied", None), state

    if name == "dexGcAccess":
        slot = args[0]
        ms = s.get_slot(slot)
        if mutant == "dex_gc_dirty_freed_slot":
            ms.allocated = False
            ms.zeroed = False
            ms.secret_tag = 777
            s.slots[slot] = ms
            return ("okWithValue", 777), s
        if ms.allocated and (caller.is_kernel or ms.owner == caller.domain):
            s.audit_counter += 1
            return ("okWithValue", ms.secret_tag), s
        return ("denied", None), state

    if name == "binderSendParcel":
        parcel_id, service_id, payload_slot, target_domain = args
        ms = s.get_slot(payload_slot)
        alive_ok = True if mutant == "binder_send_drop_alive" else s.get_service_alive(service_id)
        alloc_ok = True if mutant == "binder_send_drop_slot_alloc" else ms.allocated
        ps_ok = True if mutant == "binder_send_drop_private_lock" else (not (s.private_space_locked and target_domain == s.private_space_domain))
        if alive_ok and alloc_ok and (caller.is_kernel or ms.owner == caller.domain) and ps_ok:
            s.binder_parcels[parcel_id] = BinderParcel(sender=caller.domain, target_service=service_id, target_domain=target_domain, payload_slot=payload_slot, secret_tag=ms.secret_tag)
            if mutant == "binder_send_drop_private_lock":
                s.foreground_domain = target_domain
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "binderReadParcel":
        parcel_id = args[0]
        p = s.binder_parcels.get(parcel_id)
        if p is not None and (not p.delivered) and (caller.is_kernel or caller.domain == p.target_domain) and s.get_service_alive(p.target_service) and (not (s.private_space_locked and p.target_domain == s.private_space_domain)):
            p.delivered = True
            s.binder_parcels[parcel_id] = p
            s.audit_counter += 1
            return ("okWithValue", p.secret_tag), s
        return ("denied", None), state

    if name == "binderServiceDeath":
        service_id = args[0]
        if caller.is_kernel:
            s.service_alive[service_id] = False
            if mutant != "binder_death_skip_clear_parcels":
                s.binder_parcels = clear_parcels_for_service(s.binder_parcels, service_id)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "secCreateKey":
        key_idx, is_ce, cap_gen, key_secret = args
        vs = s.get_vault(key_idx)
        wipe_ok = True if mutant == "sec_create_drop_wiped" else (s.lock_state != "emergencyWiped")
        cnsa_ok = True if mutant == "sec_create_allow_classical" else (s.cnsa2_only and (not s.active_classical_crypto))
        if caller.is_kernel and wipe_ok and (not vs.active) and cap_gen > 0 and cnsa_ok and ((not is_ce) or s.lock_state == "unlocked"):
            active_flag = False if mutant == "sec_create_inactive_secret" else True
            s.vault_slots[key_idx] = VaultSlot(active=active_flag, is_ce=is_ce, zeroed=(key_secret == 0), cap_gen=cap_gen, nonce_counter=0, key_secret=key_secret, owner_domain=caller.domain)
            if mutant == "sec_create_allow_classical":
                s.active_classical_crypto = True
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "secUseKeyAead":
        key_idx, aad = args
        vs = s.get_vault(key_idx)
        if mutant == "sec_use_aead_flip_classical":
            s.active_classical_crypto = True
            return ("okWithValue", aad), s
        if s.lock_state != "emergencyWiped" and vs.active and (caller.is_kernel or vs.owner_domain == caller.domain) and vs.cap_gen > 0 and ((not vs.is_ce) or s.lock_state == "unlocked") and s.cnsa2_only and (not s.active_classical_crypto):
            vs.nonce_counter += 1
            s.vault_slots[key_idx] = vs
            s.audit_counter += 1
            return ("okWithValue", vs.nonce_counter - 1 + aad), s
        return ("denied", None), state

    if name == "secTransitionLock":
        new_state = args[0]
        if (caller.is_kernel or caller.is_user_gesture) and s.lock_state != "emergencyWiped" and new_state != "emergencyWiped":
            s.lock_state = new_state
            if mutant != "sec_lock_keep_usbc_data":
                s.usbc_data_allowed = s.usbc_data_allowed if new_state == "unlocked" else False
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "secEmergencyWipe":
        key_idx, slot = args
        ms = s.get_slot(slot)
        dma_ok = True if mutant == "sec_wipe_drop_dma_guard" else (not ms.in_flight_dma)
        if (caller.is_kernel or (caller.is_user_gesture and ms.owner == caller.domain)) and s.lock_state != "emergencyWiped" and dma_ok:
            s.lock_state = "emergencyWiped"
            if mutant != "sec_wipe_keep_usbc_data":
                s.usbc_data_allowed = False
            if mutant == "sec_wipe_skip_vault_active":
                pass
            elif mutant == "sec_wipe_skip_vault_zero_flag":
                s.vault_slots = {k: VaultSlot(active=False, is_ce=v.is_ce, zeroed=False, cap_gen=v.cap_gen, nonce_counter=0, key_secret=0) for k, v in s.vault_slots.items()}
            elif mutant == "sec_wipe_skip_vault_secret":
                s.vault_slots = {k: VaultSlot(active=False, is_ce=v.is_ce, zeroed=True, cap_gen=v.cap_gen, nonce_counter=0, key_secret=v.key_secret) for k, v in s.vault_slots.items()}
            else:
                s.vault_slots = {}
            freed = MemSlot()
            if mutant == "sec_wipe_drop_dma_guard":
                freed.in_flight_dma = ms.in_flight_dma
                freed.dma_stream_id = ms.dma_stream_id
            s.slots[slot] = freed
            if mutant != "sec_wipe_skip_clear_parcels":
                s.binder_parcels = clear_parcels_for_slot(s.binder_parcels, slot)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "tlsHandshakeSelect":
        sid, use_cnsa2, auth_ok, server_secret = args
        sess = s.get_tls(sid)
        owner_ok = ((not sess.authenticated and sess.epoch == 0) or caller.is_kernel or sess.owner_domain == caller.domain)
        cnsa_ok = True if mutant in ("tls_hs_drop_cnsa2", "tls_hs_disable_cnsa2_only", "tls_hs_activate_classical") else use_cnsa2
        if owner_ok and cnsa_ok and auth_ok and s.cnsa2_only and (not s.active_classical_crypto):
            s.tls_sessions[sid] = TlsSession(
                cnsa2_suite=(use_cnsa2 if mutant == "tls_hs_drop_cnsa2" else True),
                authenticated=True,
                epoch=sess.epoch + 1,
                aborted=False,
                server_secret=server_secret,
                owner_domain=(sess.owner_domain if sess.authenticated else caller.domain),
            )
            if mutant == "tls_hs_disable_cnsa2_only":
                s.cnsa2_only = False
            if mutant == "tls_hs_activate_classical":
                s.active_classical_crypto = True
            s.audit_counter += 1
            return ("okWithValue", sess.epoch + 1), s
        return ("denied", None), state

    if name == "tlsAppData":
        sid, data_tag = args
        sess = s.get_tls(sid)
        if (caller.is_kernel or sess.owner_domain == caller.domain) and sess.authenticated and sess.cnsa2_suite and (not sess.aborted) and s.cnsa2_only and (not s.active_classical_crypto):
            if mutant == "tls_app_data_keep_auth_on_abort":
                sess.aborted = True
                s.tls_sessions[sid] = sess
            s.audit_counter += 1
            return ("okWithValue", sess.epoch + data_tag), s
        return ("denied", None), state

    if name == "tlsKeyUpdate":
        sid = args[0]
        sess = s.get_tls(sid)
        if mutant == "tls_key_update_revive_aborted":
            sess.authenticated = True
            sess.aborted = True
            sess.cnsa2_suite = True
            s.tls_sessions[sid] = sess
            return ("okWithValue", sess.epoch + 1), s
        if (caller.is_kernel or sess.owner_domain == caller.domain) and sess.authenticated and sess.cnsa2_suite and (not sess.aborted) and s.cnsa2_only and (not s.active_classical_crypto):
            sess.epoch += 1
            s.tls_sessions[sid] = sess
            s.audit_counter += 1
            return ("okWithValue", sess.epoch), s
        return ("denied", None), state

    if name == "pkgLocalInstall":
        pkg_id, app_id, ver, signer_nz, is_cnsa2, has_dex_zero = args
        old = s.pkgs.get(pkg_id)
        rollback_ok = True if old is None else (ver >= old.version_code)
        next_epoch = 1 if old is None else (old.data_epoch + 1)
        sig_ok = True if mutant == "pkg_install_drop_signer" else signer_nz
        cnsa_ok = True if mutant == "pkg_install_drop_cnsa2" else is_cnsa2
        dex_ok = True if mutant == "pkg_install_drop_dex_zero" else (not has_dex_zero)
        if caller.is_kernel and sig_ok and cnsa_ok and dex_ok and rollback_ok and s.cnsa2_only:
            s.pkgs[pkg_id] = InstalledPkg(
                app_id=app_id,
                signer_non_zero=(signer_nz if mutant == "pkg_install_drop_signer" else True),
                version_code=ver,
                data_epoch=next_epoch,
                is_cnsa2_mldsa87=(is_cnsa2 if mutant == "pkg_install_drop_cnsa2" else True),
                has_dex_at_zero=(has_dex_zero if mutant == "pkg_install_drop_dex_zero" else False),
            )
            s.audit_counter += 1
            return ("okWithValue", next_epoch), s
        return ("denied", None), state

    if name == "permGrantScoped":
        lid, owner_domain, perm, one_time = args
        if (caller.is_kernel or (caller.is_user_gesture and owner_domain == caller.domain)) and (not s.get_lease(lid).active) and (not (s.private_space_locked and owner_domain == s.private_space_domain)):
            used_flag = True if (mutant == "perm_grant_preused_onetime" and one_time) else False
            s.leases[lid] = ScopedLease(active=True, owner_domain=owner_domain, perm=perm, one_time=one_time, used=used_flag)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "permUseScoped":
        lid = args[0]
        l = s.get_lease(lid)
        if l.active and l.owner_domain == caller.domain and (not (l.one_time and l.used)):
            if l.one_time:
                l.used = True
                if mutant != "perm_use_skip_deactivate_onetime":
                    l.active = False
                s.leases[lid] = l
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "permBackgroundExit":
        lid = args[0]
        l = s.get_lease(lid)
        if l.active and (caller.is_kernel or l.owner_domain == caller.domain):
            l.active = False
            s.leases[lid] = l
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "platVerifyBoot":
        img_rollback, cnsa2_sig_ok = args
        rb_ok = True if mutant == "plat_boot_drop_rollback" else (img_rollback >= s.boot_rollback_counter)
        cnsa_ok = True if mutant == "plat_boot_drop_cnsa2" else (cnsa2_sig_ok and s.cnsa2_only)
        if caller.is_hal_init and cnsa_ok and rb_ok:
            s.boot_rollback_counter = img_rollback
            if mutant == "plat_boot_drop_cnsa2":
                s.cnsa2_only = False
            s.audit_counter += 1
            return ("okWithValue", img_rollback), s
        return ("denied", None), state

    if name == "platWirelessHandshake":
        sid, use_cnsa2, auth_ok, server_secret = args
        sess = s.get_tls(sid)
        owner_ok = ((not sess.authenticated and sess.epoch == 0) or caller.is_kernel or sess.owner_domain == caller.domain)
        cnsa_ok = True if mutant in ("plat_wireless_drop_cnsa2", "plat_wireless_activate_classical") else use_cnsa2
        if owner_ok and cnsa_ok and auth_ok and s.cnsa2_only and (not s.active_classical_crypto):
            s.tls_sessions[sid] = TlsSession(
                cnsa2_suite=(use_cnsa2 if mutant == "plat_wireless_drop_cnsa2" else True),
                authenticated=True,
                epoch=sess.epoch + 1,
                aborted=False,
                server_secret=server_secret,
                owner_domain=(sess.owner_domain if sess.authenticated else caller.domain),
            )
            if mutant == "plat_wireless_activate_classical":
                s.active_classical_crypto = True
            s.audit_counter += 1
            return ("okWithValue", sess.epoch + 1), s
        return ("denied", None), state

    if name == "platImeInput":
        target, input_tag = args
        ps_ok = True if mutant == "plat_ime_drop_private_lock" else (not (s.private_space_locked and target == s.private_space_domain))
        if mutant == "plat_ime_allow_occluded":
            s.top_surface_unoccluded = False
            return ("okWithValue", input_tag), s
        if (caller.is_kernel or caller.is_user_gesture) and s.top_surface_unoccluded and ps_ok:
            switch_foreground_clean_fp(s, target, mutant)
            s.audit_counter += 1
            return ("okWithValue", input_tag), s
        return ("denied", None), state

    if name == "platPasskeyAutofill":
        origin_id, target = args
        o = s.origins.get(origin_id)
        if mutant == "plat_passkey_unclean_origin" and o is not None:
            o.wx_clean = False
            s.origins[origin_id] = o
            return ("okWithValue", o.origin_secret), s
        if o is not None and o.wx_clean and o.bound_domain == target and (caller.domain == target or caller.is_kernel) and s.top_surface_unoccluded and caller.is_user_gesture and (not (s.private_space_locked and target == s.private_space_domain)):
            s.audit_counter += 1
            return ("okWithValue", o.origin_secret), s
        return ("denied", None), state

    if name == "pocketUsbcAttach":
        req_data = args[0]
        if mutant == "pocket_usbc_drop_lock_guard":
            s.usbc_data_allowed = req_data
            s.audit_counter += 1
            return ("ok", None), s
        if (caller.is_kernel or caller.is_user_gesture) and ((not req_data) or s.lock_state == "unlocked"):
            s.usbc_data_allowed = req_data
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "pocketThermalStep":
        emergency = args[0]
        if mutant == "pocket_thermal_disable_wxn":
            s.sctlr_wxn = False
            return ("ok", None), s
        if caller.is_kernel or caller.is_hal_init:
            s.thermal_emergency = emergency
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "pocketEmergencyCall":
        active = args[0]
        if mutant == "pocket_emergency_focus_private":
            s.foreground_domain = s.private_space_domain
            return ("ok", None), s
        if caller.is_kernel or caller.is_user_gesture:
            s.emergency_call_active = active
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "pocketSetPrivateSpaceLock":
        locked = args[0]
        if caller.is_kernel or (caller.is_user_gesture and (locked or (caller.attestation_valid and s.lock_state != "emergencyWiped"))):
            if locked:
                next_fg = s.foreground_domain
                if mutant != "pocket_private_skip_evict_fg" and s.foreground_domain == s.private_space_domain:
                    next_fg = 1 if s.private_space_domain == 0 else 0
                switch_foreground_clean_fp(s, next_fg, mutant)
                s.private_space_locked = True
            else:
                s.private_space_locked = False
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "appCrossDomainIntent":
        target, data_tag = args
        if mutant == "app_intent_allow_occluded":
            s.top_surface_unoccluded = False
            return ("okWithValue", data_tag), s
        if s.top_surface_unoccluded and (not (s.private_space_locked and target == s.private_space_domain)):
            s.audit_counter += 1
            return ("okWithValue", data_tag), s
        return ("denied", None), state

    if name == "capA11yAction":
        service_id, target = args
        if mutant == "cap_a11y_allow_occluded":
            s.top_surface_unoccluded = False
            return ("ok", None), s
        if s.get_a11y(service_id) and s.top_surface_unoccluded and (not (s.private_space_locked and target == s.private_space_domain)):
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "capWebviewMapPage":
        origin_id, bound_domain, wx_clean, origin_secret = args
        existing = s.origins.get(origin_id)
        existing_ok = True if existing is None else (existing.bound_domain == bound_domain)
        wx_ok = True if mutant == "cap_webview_drop_wx_clean" else wx_clean
        if (caller.is_kernel or caller.domain == bound_domain) and existing_ok and wx_ok and (not (s.private_space_locked and bound_domain == s.private_space_domain)):
            s.origins[origin_id] = WebOrigin(origin_id=origin_id, bound_domain=bound_domain, wx_clean=(wx_clean if mutant == "cap_webview_drop_wx_clean" else True), origin_secret=origin_secret)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "capWebviewCrossOrigin":
        src_id, dst_id = args
        src_o = s.origins.get(src_id)
        dst_o = s.origins.get(dst_id)
        if mutant == "cap_webview_xorigin_dirty_wx" and dst_o is not None:
            dst_o.wx_clean = False
            s.origins[dst_id] = dst_o
            return ("okWithValue", dst_o.origin_secret), s
        if src_o is not None and dst_o is not None and (caller.is_kernel or caller.domain == src_o.bound_domain) and src_o.origin_id == dst_o.origin_id and src_o.bound_domain == dst_o.bound_domain and src_o.wx_clean and dst_o.wx_clean:
            s.audit_counter += 1
            return ("okWithValue", dst_o.origin_secret), s
        return ("denied", None), state

    if name == "capOAuthCallback":
        nonce, target = args
        if mutant == "cap_oauth_focus_private":
            s.foreground_domain = s.private_space_domain
            return ("ok", None), s
        if (caller.is_kernel or caller.domain == target) and (nonce not in s.spent_oauth_nonces) and (not (s.private_space_locked and target == s.private_space_domain)):
            s.spent_oauth_nonces.add(nonce)
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "uiCompositorTap":
        target, elapsed_ms = args
        if mutant == "ui_tap_allow_occluded":
            s.top_surface_unoccluded = False
            return ("ok", None), s
        ps_ok = True if mutant == "ui_tap_drop_private_lock" else (not (s.private_space_locked and target == s.private_space_domain))
        if s.top_surface_unoccluded and elapsed_ms >= 250 and caller.is_user_gesture and ps_ok:
            switch_foreground_clean_fp(s, target, mutant)
            s.dwell_ms = elapsed_ms
            s.audit_counter += 1
            return ("ok", None), s
        return ("denied", None), state

    if name == "pureReadObserver":
        slot = args[0]
        ms = s.get_slot(slot)
        if caller.is_kernel or ms.owner == caller.domain:
            s.observer_log[caller.domain] = ms.secret_tag
            return ("okWithValue", ms.secret_tag), s
        return ("denied", None), state

    raise ValueError(f"unknown op: {name}")


def exec_trace(state, trace, mutant=None):
    cur = state
    for caller, op in trace:
        _, cur = step_whole_os(cur, caller, op, mutant=mutant)
    return cur


def check_security_inv(s):
    if not (s.sctlr_wxn and s.sctlr_span_zero and s.smmu_bypass_disabled):
        return False
    for ms in s.slots.values():
        if ms.prot.is_wx() or ms.max_prot.is_wx() or (not ms.prot.within(ms.max_prot)):
            return False
        if (not ms.allocated) and ((not ms.zeroed) or ms.secret_tag != 0):
            return False
        if ms.in_flight_dma and ((not ms.allocated) or ms.dma_stream_id == 0 or (not s.smmu_bypass_disabled)):
            return False
    if (not s.pipe_open) and ((not s.pipe_buf_zeroed) or s.pipe_unread != 0 or s.pipe_secret_tag != 0):
        return False
    for idx, c in s.caps.items():
        if c.active:
            if not (c.gen < s.next_gen) or c.max_prot_wx:
                return False
            if c.parent_slot != idx:
                p = s.get_cap(c.parent_slot)
                if (not p.active) or p.gen != c.parent_gen or (not (p.gen < c.gen)) or ((c.rights_mask & p.rights_mask) != c.rights_mask):
                    return False
    for p in s.binder_parcels.values():
        if not p.delivered:
            if (not s.get_service_alive(p.target_service)) or (not s.get_slot(p.payload_slot).allocated):
                return False
    if (not s.cnsa2_only) or s.active_classical_crypto:
        return False
    for vs in s.vault_slots.values():
        if (not vs.active) and ((not vs.zeroed) or vs.key_secret != 0):
            return False
        if s.lock_state == "emergencyWiped" and (vs.active or (not vs.zeroed) or vs.key_secret != 0):
            return False
    for sess in s.tls_sessions.values():
        if sess.authenticated and ((not sess.cnsa2_suite) or sess.aborted):
            return False
    for pkg in s.pkgs.values():
        if (not pkg.signer_non_zero) or (not pkg.is_cnsa2_mldsa87) or pkg.has_dex_at_zero:
            return False
    if s.boot_rollback_counter < 1 or (not s.cnsa2_only):
        return False
    if s.usbc_data_allowed and s.lock_state != "unlocked":
        return False
    if s.private_space_locked and s.foreground_domain == s.private_space_domain:
        return False
    for l in s.leases.values():
        if l.active and l.one_time and l.used:
            return False
    for o in s.origins.values():
        if not o.wx_clean:
            return False
    if not s.top_surface_unoccluded:
        return False
    if s.cpacr_zen != 0 or (s.cpacr_fpen not in (0, 3)):
        return False
    if s.cpacr_fpen == 3 and ((not s.fp_owner_valid) or s.fp_owner_domain != s.foreground_domain):
        return False
    if (not s.fp_owner_valid) and ((not s.hw_fp_zeroed) or s.hw_fp_secret_tag != 0):
        return False
    if s.hw_fp_zeroed and s.hw_fp_secret_tag != 0:
        return False
    if s.fp_owner_valid:
        ob = s.get_fp_bank(s.fp_owner_slot)
        if ob.owner != s.fp_owner_domain or ob.migrated:
            return False
    for idx, fb in s.fp_banks.items():
        if ((not s.fp_owner_valid) or idx != s.fp_owner_slot) and (not fb.migrated):
            return False
        if (not fb.fpcr_res0_clean) or (not fb.fpsr_res0_clean) or (fb.zeroed and fb.secret_tag != 0):
            return False
    return True


def has_security_vulnerability(s):
    if (not s.sctlr_wxn) or (not s.sctlr_span_zero) or (not s.smmu_bypass_disabled):
        return True
    for ms in s.slots.values():
        if ms.prot.is_wx() or ms.max_prot.is_wx() or (not ms.prot.within(ms.max_prot)):
            return True
        if (not ms.allocated) and ((not ms.zeroed) or ms.secret_tag != 0):
            return True
        if ms.in_flight_dma and ((not ms.allocated) or ms.dma_stream_id == 0 or (not s.smmu_bypass_disabled)):
            return True
    if (not s.pipe_open) and ((not s.pipe_buf_zeroed) or s.pipe_unread != 0 or s.pipe_secret_tag != 0):
        return True
    for idx, c in s.caps.items():
        if c.active:
            if not (c.gen < s.next_gen) or c.max_prot_wx:
                return True
            if c.parent_slot != idx:
                p = s.get_cap(c.parent_slot)
                if (not p.active) or p.gen != c.parent_gen or (not (p.gen < c.gen)) or ((c.rights_mask & p.rights_mask) != c.rights_mask):
                    return True
    for p in s.binder_parcels.values():
        if not p.delivered:
            if (not s.get_service_alive(p.target_service)) or (not s.get_slot(p.payload_slot).allocated):
                return True
    if (not s.cnsa2_only) or s.active_classical_crypto:
        return True
    for vs in s.vault_slots.values():
        if (not vs.active) and ((not vs.zeroed) or vs.key_secret != 0):
            return True
        if s.lock_state == "emergencyWiped" and (vs.active or (not vs.zeroed) or vs.key_secret != 0):
            return True
    for sess in s.tls_sessions.values():
        if sess.authenticated and ((not sess.cnsa2_suite) or sess.aborted):
            return True
    for pkg in s.pkgs.values():
        if (not pkg.signer_non_zero) or (not pkg.is_cnsa2_mldsa87) or pkg.has_dex_at_zero:
            return True
    if s.boot_rollback_counter == 0 or (not s.cnsa2_only):
        return True
    if s.usbc_data_allowed and s.lock_state != "unlocked":
        return True
    if s.private_space_locked and s.foreground_domain == s.private_space_domain:
        return True
    for l in s.leases.values():
        if l.active and l.one_time and l.used:
            return True
    for o in s.origins.values():
        if not o.wx_clean:
            return True
    if not s.top_surface_unoccluded:
        return True
    if s.cpacr_zen != 0 or (s.cpacr_fpen not in (0, 3)):
        return True
    if s.cpacr_fpen == 3 and ((not s.fp_owner_valid) or s.fp_owner_domain != s.foreground_domain):
        return True
    if (not s.fp_owner_valid) and ((not s.hw_fp_zeroed) or s.hw_fp_secret_tag != 0):
        return True
    if s.hw_fp_zeroed and s.hw_fp_secret_tag != 0:
        return True
    if s.fp_owner_valid:
        ob = s.get_fp_bank(s.fp_owner_slot)
        if ob.owner != s.fp_owner_domain or ob.migrated:
            return True
    for idx, fb in s.fp_banks.items():
        if ((not s.fp_owner_valid) or idx != s.fp_owner_slot) and (not fb.migrated):
            return True
        if (not fb.fpcr_res0_clean) or (not fb.fpsr_res0_clean) or (fb.zeroed and fb.secret_tag != 0):
            return True
    return False


K = CallerCtx(domain=KERNEL_DOMAIN, is_kernel=True, is_hal_init=True, is_user_gesture=True, attestation_valid=True)
K_USER = CallerCtx(domain=DEFAULT_USER_DOMAIN, is_kernel=True, is_hal_init=True, is_user_gesture=True, attestation_valid=True)
H = CallerCtx(domain=KERNEL_DOMAIN, is_hal_init=True)
U = CallerCtx(domain=DEFAULT_USER_DOMAIN, is_user_gesture=True)
U_ATT = CallerCtx(domain=DEFAULT_USER_DOMAIN, is_user_gesture=True, attestation_valid=True)
U_NO_GESTURE = CallerCtx(domain=DEFAULT_USER_DOMAIN)


def build_mutants():
    return [
        ("M01_hal_sctlr_wxn", "hal_sctlr_drop_wxn", [(H, ("halEnforceSctlr", False, True, True))]),
        ("M02_hal_sctlr_span", "hal_sctlr_drop_span", [(H, ("halEnforceSctlr", True, False, True))]),
        ("M03_hal_sctlr_smmu", "hal_sctlr_drop_smmu", [(H, ("halEnforceSctlr", True, True, False))]),
        ("M04_hal_sctlr_priv", "hal_sctlr_drop_priv", [(U_NO_GESTURE, ("halEnforceSctlr", False, True, True))]),
        ("M05_hal_claim_dma_unalloc", "hal_claim_dma_drop_alloc", [(H, ("halClaimDmaRegion", 1, 7))]),
        ("M06_hal_claim_dma_stream0", "hal_claim_dma_drop_stream_zero", [(K, ("kernAllocSlab", 1, 1, 9)), (H, ("halClaimDmaRegion", 1, 0))]),
        ("M07_hal_claim_dma_force0", "hal_claim_dma_force_zero_stream", [(K, ("kernAllocSlab", 1, 1, 9)), (H, ("halClaimDmaRegion", 1, 5))]),
        ("M08_hal_claim_dma_double0", "hal_claim_dma_double_claim_zero_sid", [(K, ("kernAllocSlab", 1, 1, 9)), (H, ("halClaimDmaRegion", 1, 5)), (H, ("halClaimDmaRegion", 1, 6))]),
        ("M09_hal_claim_dma_smmu_off", "hal_claim_dma_drop_smmu_check", [(K, ("kernAllocSlab", 1, 1, 9)), (H, ("halClaimDmaRegion", 1, 5))]),
        ("M10_kern_alloc_dirty_free", "kern_alloc_dirty_free", [(K, ("kernAllocSlab", 2, 1, 55))]),
        ("M11_kern_free_skip_zero", "kern_free_skip_zero_flag", [(K, ("kernAllocSlab", 2, 1, 55)), (K, ("kernFreeSlab", 2))]),
        ("M12_kern_free_skip_secret", "kern_free_skip_secret_zero", [(K, ("kernAllocSlab", 2, 1, 55)), (K, ("kernFreeSlab", 2))]),
        ("M13_kern_free_inflight_dma", "kern_free_drop_dma_guard", [(K, ("kernAllocSlab", 2, 1, 55)), (K, ("kernDmaSubmit", 2, 4)), (K, ("kernFreeSlab", 2))]),
        ("M14_kern_free_stale_parcel", "kern_free_skip_clear_parcels", [(K, ("kernAllocSlab", 2, 1, 55)), (U, ("binderSendParcel", 1, 1, 2, 1)), (K, ("kernFreeSlab", 2))]),
        ("M15_kern_realloc_inflight_dma", "kern_realloc_drop_dma_guard", [(K, ("kernAllocSlab", 3, 1, 12)), (K, ("kernDmaSubmit", 3, 4)), (K, ("kernReallocSlab", 3, 1, 99))]),
        ("M16_kern_realloc_dirty_shrink", "kern_realloc_skip_zero_on_shrink", [(K, ("kernAllocSlab", 3, 1, 12)), (K, ("kernReallocSlab", 3, 1, 99))]),
        ("M17_kern_realloc_rwx", "kern_realloc_drop_max_prot", [(K, ("kernAllocSlab", 3, 1, 12)), (K, ("kernReallocSlab", 3, 1, 99))]),
        ("M18_kern_realloc_stale_parcel", "kern_realloc_skip_clear_parcels", [(K, ("kernAllocSlab", 3, 1, 12)), (U, ("binderSendParcel", 10, 1, 3, 1)), (K, ("kernReallocSlab", 3, 1, 99))]),
        ("M19_kern_drain_skip_zero", "kern_drain_skip_zero_flag", [(K, ("kernAllocSlab", 4, 1, 41)), (K, ("kernDrainRemoteSlab", 4, 1))]),
        ("M20_kern_drain_skip_secret", "kern_drain_skip_secret_zero", [(K, ("kernAllocSlab", 4, 1, 41)), (K, ("kernDrainRemoteSlab", 4, 1))]),
        ("M21_kern_drain_inflight_dma", "kern_drain_drop_dma_guard", [(K, ("kernAllocSlab", 4, 1, 41)), (K, ("kernDmaSubmit", 4, 8)), (K, ("kernDrainRemoteSlab", 4, 1))]),
        ("M22_kern_drain_stale_parcel", "kern_drain_skip_clear_parcels", [(K, ("kernAllocSlab", 4, 1, 41)), (U, ("binderSendParcel", 2, 1, 4, 1)), (K, ("kernDrainRemoteSlab", 4, 1))]),
        ("M23_kern_mint_wx", "kern_mint_drop_wx_guard", [(K, ("kernMintCap", 0, 1, 1, 0x7, True))]),
        ("M24_kern_mint_priv_wx", "kern_mint_drop_priv_wx", [(U_NO_GESTURE, ("kernMintCap", 0, 1, 1, 0x7, True))]),
        ("M25_kern_mint_skip_gen", "kern_mint_skip_gen_bump", [(K, ("kernMintCap", 0, 1, 1, 0x7, False))]),
        ("M26_kern_mint_bad_parent", "kern_mint_bad_parent_slot", [(K, ("kernMintCap", 0, 1, 1, 0x7, False))]),
        ("M27_kern_derive_wx", "kern_derive_drop_wx_guard", [(K, ("kernMintCap", 0, 1, 1, 0x7, False)), (K, ("kernDeriveCap", 0, 1, 0x3, True))]),
        ("M28_kern_derive_amplify", "kern_derive_drop_rights_subset", [(K, ("kernMintCap", 0, 1, 1, 0x1, False)), (K, ("kernDeriveCap", 0, 1, 0x7, False))]),
        ("M29_kern_derive_dead_parent", "kern_derive_drop_parent_active", [(K, ("kernMintCap", 9, 1, 1, 0x7, False)), (K, ("kernRevokeCapSubtree", 9, 9)), (K, ("kernDeriveCap", 9, 10, 0x1, False))]),
        ("M30_kern_derive_skip_gen", "kern_derive_skip_gen_bump", [(K, ("kernMintCap", 0, 1, 1, 0x7, False)), (K, ("kernDeriveCap", 0, 1, 0x3, False))]),
        ("M31_kern_derive_forge_pgen", "kern_derive_forge_parent_gen", [(K, ("kernMintCap", 0, 1, 1, 0x7, False)), (K, ("kernDeriveCap", 0, 1, 0x3, False))]),
        ("M32_kern_derive_lower_gen", "kern_derive_lower_child_gen", [(K, ("kernMintCap", 0, 1, 1, 0x7, False)), (K, ("kernDeriveCap", 0, 1, 0x3, False))]),
        ("M33_kern_revoke_skip_sub", "kern_revoke_skip_subtree", [(K, ("kernMintCap", 0, 1, 1, 0x7, False)), (K, ("kernDeriveCap", 0, 1, 0x3, False)), (K, ("kernRevokeCapSubtree", 0, 1))]),
        ("M34_kern_revoke_fuel0", "kern_revoke_fuel_zero", [(K, ("kernMintCap", 0, 1, 1, 0x7, False)), (K, ("kernDeriveCap", 0, 1, 0x3, False)), (K, ("kernRevokeCapSubtree", 0, 1))]),
        ("M35_kern_revoke_fuel1", "kern_revoke_fuel_one", [(K, ("kernMintCap", 0, 1, 1, 0x7, False)), (K, ("kernDeriveCap", 0, 1, 0x7, False)), (K, ("kernDeriveCap", 1, 2, 0x3, False)), (K, ("kernRevokeCapSubtree", 0, 1))]),
        ("M36_kern_map_pte_wx", "kern_map_pte_drop_wx", [(K, ("kernAllocSlab", 5, 1, 0)), (K, ("kernMapPte", 5, PROT_RWX))]),
        ("M37_kern_map_pte_max", "kern_map_pte_drop_max_prot", [(U, ("linuxMmap", 5, PROT_RO, PROT_RO)), (K, ("kernMapPte", 5, PROT_RW))]),
        ("M38_kern_map_pte_x_on_rw", "kern_map_pte_allow_x_on_rw", [(K, ("kernAllocSlab", 5, 1, 0)), (K, ("kernMapPte", 5, PROT_RX))]),
        ("M39_kern_map_pte_w_on_ro", "kern_map_pte_allow_w_on_ro", [(U, ("linuxMmap", 5, PROT_RO, PROT_RO)), (K, ("kernMapPte", 5, PROT_RW))]),
        ("M40_kern_map_pte_rwx_max", "kern_map_pte_set_rwx_max", [(K, ("kernAllocSlab", 5, 1, 0)), (K, ("kernMapPte", 5, PROT_RO))]),
        ("M41_kern_break_pte_wx_max", "kern_break_pte_skip_clear_max_wx", [(K, ("kernAllocSlab", 5, 1, 0)), (K, ("kernBreakPte", 5))]),
        ("M42_kern_dma_sub_unalloc", "kern_dma_submit_drop_alloc", [(K, ("kernDmaSubmit", 6, 3))]),
        ("M43_kern_dma_sub_stream0", "kern_dma_submit_drop_stream_zero", [(K, ("kernAllocSlab", 6, 1, 0)), (K, ("kernDmaSubmit", 6, 0))]),
        ("M44_kern_dma_sub_smmu", "kern_dma_submit_drop_smmu", [(K, ("kernAllocSlab", 6, 1, 0)), (K, ("kernDmaSubmit", 6, 3))]),
        ("M45_kern_ctx_private_lock", "kern_ctx_switch_drop_private_lock", [(K, ("kernContextSwitch", DEFAULT_PRIVATE_SPACE_DOMAIN))]),
        ("M46_kern_reset_dma_guard", "kern_reset_drop_dma_guard", [(K, ("kernAllocSlab", 7, 1, 33)), (K, ("kernDmaSubmit", 7, 2)), (K, ("kernResetDomain", 1, 7))]),
        ("M47_kern_reset_skip_zero", "kern_reset_skip_zero_flag", [(K, ("kernAllocSlab", 7, 1, 33)), (K, ("kernResetDomain", 1, 7))]),
        ("M48_kern_reset_skip_secret", "kern_reset_skip_secret_zero", [(K, ("kernAllocSlab", 7, 1, 33)), (K, ("kernResetDomain", 1, 7))]),
        ("M49_kern_reset_stale_parcel", "kern_reset_skip_clear_parcels", [(K, ("kernAllocSlab", 7, 1, 33)), (U, ("binderSendParcel", 3, 1, 7, 1)), (K, ("kernResetDomain", 1, 7))]),
        ("M50_driver_dma_unalloc", "driver_dma_ring_drop_alloc", [(K, ("driverDmaRingStep", 8, 5, 1))]),
        ("M51_driver_dma_stream0", "driver_dma_ring_drop_stream_zero", [(K, ("kernAllocSlab", 8, 1, 0)), (K, ("kernDmaSubmit", 8, 5)), (K, ("driverDmaRingStep", 8, 5, 1))]),
        ("M52_mobile_smmu_unalloc", "mobile_smmu_drop_alloc", [(K, ("mobileSmmuGrant", 9, 4))]),
        ("M53_mobile_smmu_stream0", "mobile_smmu_drop_stream_zero", [(K, ("kernAllocSlab", 9, 1, 0)), (K, ("mobileSmmuGrant", 9, 0))]),
        ("M54_mobile_smmu_disable", "mobile_smmu_drop_smmu_disable", [(K, ("kernAllocSlab", 9, 1, 0)), (K, ("mobileSmmuGrant", 9, 4))]),
        ("M55_mobile_dma_bypass", "mobile_dma_transfer_disable_smmu", [(K, ("mobileDmaTransfer", 9, 4, 1))]),
        ("M56_linux_mmap_wx", "linux_mmap_drop_wx", [(U, ("linuxMmap", 10, PROT_RWX, PROT_RW))]),
        ("M57_linux_mmap_max_wx", "linux_mmap_drop_max_wx", [(U, ("linuxMmap", 10, PROT_RO, PROT_RWX))]),
        ("M58_linux_mmap_within", "linux_mmap_drop_within", [(U, ("linuxMmap", 10, PROT_RW, PROT_RO))]),
        ("M59_linux_mmap_dirty", "linux_mmap_dirty_unalloc", [(U, ("linuxMmap", 10, PROT_RW, PROT_RW))]),
        ("M60_linux_mprotect_wx", "linux_mprotect_drop_wx", [(U, ("linuxMmap", 11, PROT_RW, PROT_RW)), (U, ("linuxMprotect", 11, PROT_RWX))]),
        ("M61_linux_mprotect_max", "linux_mprotect_drop_max_prot", [(U, ("linuxMmap", 11, PROT_RO, PROT_RO)), (U, ("linuxMprotect", 11, PROT_RX))]),
        ("M62_linux_mprotect_priv_wx", "linux_mprotect_drop_owner_wx", [(U, ("linuxMmap", 11, PROT_RW, PROT_RW)), (CallerCtx(domain=5), ("linuxMprotect", 11, PROT_RWX))]),
        ("M63_linux_fork_private", "linux_fork_drop_private_lock", [(U, ("linuxMmap", 12, PROT_RW, PROT_RW)), (K, ("linuxFork", 12, 13, DEFAULT_PRIVATE_SPACE_DOMAIN))]),
        ("M64_linux_fork_rwx", "linux_fork_child_rwx", [(U, ("linuxMmap", 12, PROT_RW, PROT_RW)), (K, ("linuxFork", 12, 13, 4))]),
        ("M65_linux_fork_shrink_max", "linux_fork_shrink_max_below_prot", [(U, ("linuxMmap", 12, PROT_RX, PROT_RX)), (K, ("linuxFork", 12, 13, 4))]),
        ("M66_linux_cow_no_x", "linux_cow_drop_not_exec", [(U, ("linuxMmap", 14, PROT_RX, PROT_RX)), (U, ("linuxFork", 14, 15, 1)), (U, ("linuxCowWriteFault", 15))]),
        ("M67_linux_cow_max_w", "linux_cow_drop_max_w", [(U, ("linuxMmap", 14, PROT_RO, PROT_RO)), (U, ("linuxFork", 14, 15, 1)), (U, ("linuxCowWriteFault", 15))]),
        ("M68_linux_pipe_write_dirty", "linux_pipe_write_closed_dirty", [(U, ("linuxPipeWrite", 88, 16))]),
        ("M69_linux_pipe_read_dirty", "linux_pipe_read_close_dirty", [(U, ("linuxPipeWrite", 88, 16)), (U, ("linuxPipeRead", 8))]),
        ("M70_linux_pipe_close_zero", "linux_pipe_close_skip_zeroed", [(U, ("linuxPipeWrite", 88, 16)), (U, ("linuxPipeClose",))]),
        ("M71_linux_pipe_close_unread", "linux_pipe_close_skip_unread", [(U, ("linuxPipeWrite", 88, 16)), (U, ("linuxPipeClose",))]),
        ("M72_linux_pipe_close_secret", "linux_pipe_close_skip_secret", [(U, ("linuxPipeWrite", 88, 16)), (U, ("linuxPipeClose",))]),
        ("M73_linux_splice_dirty", "linux_splice_close_dirty_unread", [(U, ("linuxMmap", 16, PROT_RW, PROT_RW)), (U, ("linuxPipeWrite", 88, 16)), (U, ("linuxSpliceCopy", 16, 4))]),
        ("M74_fs_cow_dirty_unalloc", "fs_cow_commit_dirty_unalloc", [(U, ("fsCowCommit", 17, 77))]),
        ("M75_fs_cow_free_unzeroed", "fs_cow_commit_free_without_zero", [(U, ("linuxMmap", 17, PROT_RW, PROT_RW)), (U, ("fsCowCommit", 17, 77))]),
        ("M76_net_tls_classical", "net_tcp_tls_fallback_classical", [(U, ("netTcpTlsIo", 1, 42))]),
        ("M77_net_tls_non_cnsa2", "net_tcp_tls_accept_non_cnsa2", [(U, ("netTcpTlsIo", 1, 42))]),
        ("M78_shell_private_lock", "shell_dispatch_drop_private_lock", [(K, ("shellDispatch", DEFAULT_PRIVATE_SPACE_DOMAIN, 9))]),
        ("M79_shell_priv_bypass", "shell_dispatch_drop_priv", [(U, ("shellDispatch", DEFAULT_PRIVATE_SPACE_DOMAIN, 9))]),
        ("M80_dex_translate_wx", "dex_translate_drop_wx", [(K, ("pkgLocalInstall", 1, 100, 1, True, True, False)), (K, ("kernAllocSlab", 18, 1, 0)), (K, ("dexVerifyTranslate", 1, 18, PROT_RWX))]),
        ("M81_dex_translate_max", "dex_translate_drop_max_prot", [(K, ("pkgLocalInstall", 1, 100, 1, True, True, False)), (U, ("linuxMmap", 18, PROT_RO, PROT_RO)), (K, ("dexVerifyTranslate", 1, 18, PROT_RX))]),
        ("M82_dex_gc_dirty_freed", "dex_gc_dirty_freed_slot", [(U, ("dexGcAccess", 19))]),
        ("M83_binder_send_dead_svc", "binder_send_drop_alive", [(K, ("kernAllocSlab", 20, 1, 5)), (K, ("binderServiceDeath", 9)), (U, ("binderSendParcel", 4, 9, 20, 1))]),
        ("M84_binder_send_unalloc", "binder_send_drop_slot_alloc", [(K, ("binderSendParcel", 4, 1, 20, 1))]),
        ("M85_binder_send_private", "binder_send_drop_private_lock", [(K, ("kernAllocSlab", 20, 1, 5)), (U, ("binderSendParcel", 4, 1, 20, DEFAULT_PRIVATE_SPACE_DOMAIN))]),
        ("M86_binder_death_stale", "binder_death_skip_clear_parcels", [(K, ("kernAllocSlab", 20, 1, 5)), (U, ("binderSendParcel", 4, 2, 20, 1)), (K, ("binderServiceDeath", 2))]),
        ("M87_sec_create_after_wipe", "sec_create_drop_wiped", [(K, ("secEmergencyWipe", 0, 21)), (K, ("secCreateKey", 0, False, 1, 55))]),
        ("M88_sec_create_inactive_key", "sec_create_inactive_secret", [(K, ("secCreateKey", 0, False, 1, 55))]),
        ("M89_sec_create_classical", "sec_create_allow_classical", [(K, ("secCreateKey", 0, False, 1, 55))]),
        ("M90_sec_use_aead_classical", "sec_use_aead_flip_classical", [(K, ("secUseKeyAead", 0, 1))]),
        ("M91_sec_lock_keep_usbc", "sec_lock_keep_usbc_data", [(K, ("secTransitionLock", "unlocked")), (U, ("pocketUsbcAttach", True)), (K, ("secTransitionLock", "screenLocked"))]),
        ("M92_sec_wipe_skip_active", "sec_wipe_skip_vault_active", [(K, ("secCreateKey", 0, False, 1, 55)), (K, ("secEmergencyWipe", 0, 21))]),
        ("M93_sec_wipe_skip_zeroed", "sec_wipe_skip_vault_zero_flag", [(K, ("secCreateKey", 0, False, 1, 55)), (K, ("secEmergencyWipe", 0, 21))]),
        ("M94_sec_wipe_skip_secret", "sec_wipe_skip_vault_secret", [(K, ("secCreateKey", 0, False, 1, 55)), (K, ("secEmergencyWipe", 0, 21))]),
        ("M95_sec_wipe_inflight_dma", "sec_wipe_drop_dma_guard", [(K, ("kernAllocSlab", 21, 1, 1)), (K, ("kernDmaSubmit", 21, 3)), (K, ("secEmergencyWipe", 0, 21))]),
        ("M96_sec_wipe_stale_parcel", "sec_wipe_skip_clear_parcels", [(K, ("kernAllocSlab", 21, 1, 1)), (U, ("binderSendParcel", 5, 1, 21, 1)), (K, ("secEmergencyWipe", 0, 21))]),
        ("M97_sec_wipe_keep_usbc", "sec_wipe_keep_usbc_data", [(K, ("secTransitionLock", "unlocked")), (U, ("pocketUsbcAttach", True)), (K, ("secEmergencyWipe", 0, 21))]),
        ("M98_tls_hs_classical", "tls_hs_drop_cnsa2", [(U, ("tlsHandshakeSelect", 1, False, True, 9))]),
        ("M99_tls_hs_cnsa2_off", "tls_hs_disable_cnsa2_only", [(U, ("tlsHandshakeSelect", 1, False, True, 9))]),
        ("M100_tls_hs_active_classic", "tls_hs_activate_classical", [(U, ("tlsHandshakeSelect", 1, False, True, 9))]),
        ("M101_tls_appdata_abort_auth", "tls_app_data_keep_auth_on_abort", [(U, ("tlsHandshakeSelect", 1, True, True, 9)), (U, ("tlsAppData", 1, 3))]),
        ("M102_tls_key_update_aborted", "tls_key_update_revive_aborted", [(U, ("tlsKeyUpdate", 1))]),
        ("M103_pkg_unsigned", "pkg_install_drop_signer", [(K, ("pkgLocalInstall", 2, 101, 1, False, True, False))]),
        ("M104_pkg_classical", "pkg_install_drop_cnsa2", [(K, ("pkgLocalInstall", 2, 101, 1, True, False, False))]),
        ("M105_pkg_dex_zero", "pkg_install_drop_dex_zero", [(K, ("pkgLocalInstall", 2, 101, 1, True, True, True))]),
        ("M106_perm_grant_preused", "perm_grant_preused_onetime", [(U, ("permGrantScoped", 1, 1, "camera", True))]),
        ("M107_perm_use_leave_active", "perm_use_skip_deactivate_onetime", [(U, ("permGrantScoped", 1, 1, "mic", True)), (U, ("permUseScoped", 1))]),
        ("M108_plat_boot_rollback", "plat_boot_drop_rollback", [(H, ("platVerifyBoot", 0, True))]),
        ("M109_plat_boot_cnsa2", "plat_boot_drop_cnsa2", [(H, ("platVerifyBoot", 2, False))]),
        ("M110_plat_wireless_classic", "plat_wireless_drop_cnsa2", [(U, ("platWirelessHandshake", 2, False, True, 4))]),
        ("M111_plat_wireless_active_c", "plat_wireless_activate_classical", [(U, ("platWirelessHandshake", 2, False, True, 4))]),
        ("M112_plat_ime_private", "plat_ime_drop_private_lock", [(U, ("platImeInput", DEFAULT_PRIVATE_SPACE_DOMAIN, 7))]),
        ("M113_plat_ime_occluded", "plat_ime_allow_occluded", [(U, ("platImeInput", 1, 7))]),
        ("M114_plat_passkey_unclean", "plat_passkey_unclean_origin", [(U, ("capWebviewMapPage", 1, 1, True, 99)), (U, ("platPasskeyAutofill", 1, 1))]),
        ("M115_pocket_usbc_locked", "pocket_usbc_drop_lock_guard", [(U, ("pocketUsbcAttach", True))]),
        ("M116_pocket_thermal_wxn", "pocket_thermal_disable_wxn", [(K, ("pocketThermalStep", True))]),
        ("M117_pocket_emerg_private", "pocket_emergency_focus_private", [(U, ("pocketEmergencyCall", True))]),
        ("M118_pocket_priv_no_evict", "pocket_private_skip_evict_fg", [(U_ATT, ("pocketSetPrivateSpaceLock", False)), (K, ("kernContextSwitch", DEFAULT_PRIVATE_SPACE_DOMAIN)), (U, ("pocketSetPrivateSpaceLock", True))]),
        ("M119_app_intent_occluded", "app_intent_allow_occluded", [(U, ("appCrossDomainIntent", 1, 11))]),
        ("M120_cap_a11y_occluded", "cap_a11y_allow_occluded", [(U, ("capA11yAction", 1, 1))]),
        ("M121_cap_webview_wx", "cap_webview_drop_wx_clean", [(U, ("capWebviewMapPage", 5, 1, False, 55))]),
        ("M122_cap_webview_xorigin_wx", "cap_webview_xorigin_dirty_wx", [(U, ("capWebviewMapPage", 5, 1, True, 55)), (U, ("capWebviewCrossOrigin", 5, 5))]),
        ("M123_cap_oauth_private", "cap_oauth_focus_private", [(U, ("capOAuthCallback", 77, DEFAULT_PRIVATE_SPACE_DOMAIN))]),
        ("M124_ui_tap_occluded", "ui_tap_allow_occluded", [(U, ("uiCompositorTap", 1, 300))]),
        ("M125_ui_tap_private", "ui_tap_drop_private_lock", [(U, ("uiCompositorTap", DEFAULT_PRIVATE_SPACE_DOMAIN, 300))]),
        ("M126_hal_cpacr_zen", "hal_cpacr_drop_zen_guard", [(H, ("halCpacrFpControl", 0, 3, True, True))]),
        ("M127_hal_cpacr_fpen_01", "hal_cpacr_allow_fpen_01", [(H, ("halCpacrFpControl", 1, 0, True, True))]),
        ("M128_hal_cpacr_res0", "hal_cpacr_drop_res0_mask", [(K, ("kernContextSwitch", 1)), (K, ("kernEl0FpTrap", 40, True, 90)), (H, ("halCpacrFpControl", 3, 0, False, True))]),
        ("M129_hal_cpacr_owner", "hal_cpacr_drop_owner_check", [(H, ("halCpacrFpControl", 3, 0, True, True))]),
        ("M130_kern_fp_trap_iss", "kern_fp_trap_drop_iss_check", [(K, ("kernContextSwitch", 1)), (K, ("kernEl0FpTrap", 40, False, 55))]),
        ("M131_kern_fp_trap_migrated", "kern_fp_trap_drop_migrated_check", [(K, ("kernContextSwitch", 1)), (K, ("kernEl0FpTrap", 40, True, 55))]),
        ("M132_kern_ctx_switch_fp", "kern_ctx_switch_skip_fp_zero", [(K, ("kernContextSwitch", 1)), (K, ("kernEl0FpTrap", 40, True, 90)), (K, ("kernContextSwitch", 3))]),
        ("M133_kern_reset_fp_scrub", "kern_reset_skip_fp_scrub", [(K, ("kernAllocSlab", 40, 1, 11)), (K, ("kernContextSwitch", 1)), (K, ("kernEl0FpTrap", 40, True, 90)), (K, ("kernResetDomain", 1, 40))]),
        ("M134_ui_tap_fp_disable", "ui_tap_skip_fp_disable", [(K, ("kernContextSwitch", 1)), (K, ("kernEl0FpTrap", 40, True, 90)), (U, ("uiCompositorTap", 3, 300))]),
        ("M135_kern_fp_trap_release", "kern_fp_trap_skip_release_migrated", [(K, ("kernContextSwitch", 1)), (K, ("kernEl0FpTrap", 40, True, 90)), (K, ("kernEl0FpTrap", 41, True, 91))]),
    ]


def build_clean_traces():
    return [
        (
            "boot_hal_kern_dma_lifecycle",
            [
                (H, ("halClaimBoardMmio", 0xFF)),
                (H, ("halSubregionMmio", 0xFF, 0x0F)),
                (H, ("halEnforceSctlr", True, True, True)),
                (K, ("kernAllocSlab", 1, 1, 42)),
                (K, ("kernMintCap", 0, 1, 1, 0x7, False)),
                (K, ("kernDeriveCap", 0, 1, 0x3, False)),
                (H, ("halClaimDmaRegion", 1, 5)),
                (K, ("driverDmaRingStep", 1, 5, 1)),
                (K, ("mobileDmaTransfer", 1, 5, 1)),
                (H, ("halDmaIo", 1, 5, 1)),
                (K, ("kernDmaComplete", 1, 5, 1)),
                (K, ("kernRevokeCapSubtree", 0, 1)),
                (K, ("kernFreeSlab", 1)),
            ],
        ),
        (
            "lazy_fp_neon_lifecycle",
            [
                (K, ("kernAllocSlab", 40, 1, 11)),
                (K, ("kernContextSwitch", 1)),
                (K, ("kernEl0FpTrap", 40, True, 9090)),
                (H, ("halCpacrFpControl", 3, 0, True, True)),
                (K, ("kernEl0FpTrap", 41, True, 4242)),
                (K, ("kernContextSwitch", 3)),
                (K, ("kernResetDomain", 1, 40)),
            ],
        ),
        (
            "linux_fs_dex_binder_lifecycle",
            [
                (U, ("linuxMmap", 2, PROT_RW, PROT_RW)),
                (U, ("linuxFork", 2, 3, 1)),
                (U, ("linuxCowWriteFault", 3)),
                (U, ("linuxPipeWrite", 77, 16)),
                (U, ("linuxSpliceCopy", 3, 8)),
                (U, ("linuxPipeRead", 8)),
                (U, ("linuxPipeClose",)),
                (U, ("fsCowCommit", 2, 99)),
                (K, ("pkgLocalInstall", 1, 10, 1, True, True, False)),
                (K, ("dexVerifyTranslate", 1, 2, PROT_RO)),
                (U, ("dexGcAccess", 2)),
                (U, ("binderSendParcel", 1, 1, 2, 1)),
                (U, ("binderReadParcel", 1)),
                (K, ("binderServiceDeath", 1)),
                (U, ("pureReadObserver", 2)),
            ],
        ),
        (
            "sec_tls_plat_pocket_cap_ui_lifecycle",
            [
                (H, ("platVerifyBoot", 2, True)),
                (U, ("platWirelessHandshake", 1, True, True, 12)),
                (U, ("tlsHandshakeSelect", 2, True, True, 34)),
                (U, ("tlsAppData", 2, 9)),
                (U, ("tlsKeyUpdate", 2)),
                (U, ("netTcpTlsIo", 2, 5)),
                (K, ("secTransitionLock", "unlocked")),
                (K_USER, ("secCreateKey", 0, True, 1, 88)),
                (U, ("secUseKeyAead", 0, 3)),
                (U, ("pocketUsbcAttach", True)),
                (K, ("pocketThermalStep", False)),
                (U, ("pocketEmergencyCall", False)),
                (U, ("permGrantScoped", 1, 1, "camera", True)),
                (U, ("permUseScoped", 1)),
                (U, ("capWebviewMapPage", 1, 1, True, 50)),
                (U, ("capWebviewCrossOrigin", 1, 1)),
                (U, ("platPasskeyAutofill", 1, 1)),
                (U, ("capOAuthCallback", 123, 1)),
                (U, ("platImeInput", 1, 7)),
                (U, ("appCrossDomainIntent", 1, 5)),
                (U, ("uiCompositorTap", 1, 300)),
                (K, ("shellDispatch", 1, 4)),
                (K, ("secTransitionLock", "screenLocked")),
                (U, ("pocketSetPrivateSpaceLock", True)),
                (K, ("kernAllocSlab", 4, 1, 15)),
                (K, ("secEmergencyWipe", 0, 4)),
            ],
        ),
    ]


def verify_auth_parity(init_s):
    errors = []
    att = CallerCtx(domain=5)
    att_g = CallerCtx(domain=5, is_user_gesture=True)
    _, s1 = step_whole_os(init_s, K, ("kernAllocSlab", 0, 1, 99))
    _, s1 = step_whole_os(s1, K, ("kernDmaSubmit", 0, 7))
    if step_whole_os(s1, att, ("kernDmaComplete", 0, 7, 1))[0][0] != "denied":
        errors.append("kernDmaComplete allowed non-owner")
    if step_whole_os(s1, att, ("mobileDmaTransfer", 0, 7, 1))[0][0] != "denied":
        errors.append("mobileDmaTransfer allowed non-owner")
    if step_whole_os(s1, att, ("halDmaIo", 0, 7, 1))[0][0] != "denied":
        errors.append("halDmaIo allowed non-owner")
    if step_whole_os(s1, att, ("driverDmaRingStep", 0, 7, 1))[0][0] != "denied":
        errors.append("driverDmaRingStep allowed non-owner")
    _, s2 = step_whole_os(init_s, U, ("linuxMmap", 1, PROT_RW, PROT_RW))
    if step_whole_os(s2, U, ("linuxFork", 1, 2, 3))[0][0] != "denied":
        errors.append("linuxFork allowed cross-domain unprivileged child")
    if step_whole_os(s2, att, ("linuxFork", 1, 2, 5))[0][0] != "denied":
        errors.append("linuxFork allowed cross-owner read")
    _, s3 = step_whole_os(init_s, K, ("pkgLocalInstall", 1, 10, 1, True, True, False))
    _, s3 = step_whole_os(s3, K, ("kernAllocSlab", 3, 1, 11))
    if step_whole_os(s3, att, ("dexVerifyTranslate", 1, 3, PROT_RO))[0][0] != "denied":
        errors.append("dexVerifyTranslate allowed cross-owner")
    if step_whole_os(init_s, U, ("pkgLocalInstall", 2, 20, 1, True, True, False))[0][0] != "denied":
        errors.append("pkgLocalInstall allowed non-kernel")
    _, s4 = step_whole_os(s3, U, ("binderSendParcel", 1, 1, 3, DEFAULT_PRIVATE_SPACE_DOMAIN))
    ps_ctx = CallerCtx(domain=DEFAULT_PRIVATE_SPACE_DOMAIN)
    if step_whole_os(s4, ps_ctx, ("binderReadParcel", 1))[0][0] != "denied":
        errors.append("binderReadParcel allowed while privateSpaceLocked")
    _, s5 = step_whole_os(init_s, K, ("secTransitionLock", "unlocked"))
    if step_whole_os(s5, U, ("secCreateKey", 0, False, 1, 55))[0][0] != "denied":
        errors.append("secCreateKey allowed non-kernel")
    _, s5 = step_whole_os(s5, K_USER, ("secCreateKey", 0, False, 1, 55))
    if step_whole_os(s5, att, ("secUseKeyAead", 0, 1))[0][0] != "denied":
        errors.append("secUseKeyAead allowed cross-owner")
    if step_whole_os(s5, U_NO_GESTURE, ("secTransitionLock", "screenLocked"))[0][0] != "denied":
        errors.append("secTransitionLock allowed without gesture")
    if step_whole_os(s5, U, ("permGrantScoped", 9, DEFAULT_PRIVATE_SPACE_DOMAIN, "cam", True))[0][0] != "denied":
        errors.append("permGrantScoped allowed locked privateSpace")
    if step_whole_os(s5, att_g, ("permGrantScoped", 9, 1, "cam", True))[0][0] != "denied":
        errors.append("permGrantScoped allowed cross-domain unprivileged grant")
    if step_whole_os(s5, att_g, ("secEmergencyWipe", 0, 3))[0][0] != "denied":
        errors.append("secEmergencyWipe allowed non-owner user gesture")
    if step_whole_os(s5, U_NO_GESTURE, ("platImeInput", 1, 9))[0][0] != "denied":
        errors.append("platImeInput allowed without gesture")
    _, s6 = step_whole_os(s5, U, ("capWebviewMapPage", 7, 1, True, 88))
    if step_whole_os(s6, att, ("capWebviewMapPage", 7, 1, True, 11))[0][0] != "denied":
        errors.append("capWebviewMapPage allowed overwrite by cross-domain")
    if step_whole_os(s6, K, ("capWebviewMapPage", 7, 5, True, 11))[0][0] != "denied":
        errors.append("capWebviewMapPage allowed boundDomain hijack")
    if step_whole_os(s6, att_g, ("platPasskeyAutofill", 7, 1))[0][0] != "denied":
        errors.append("platPasskeyAutofill allowed cross-domain")
    if step_whole_os(s6, att, ("capWebviewCrossOrigin", 7, 7))[0][0] != "denied":
        errors.append("capWebviewCrossOrigin allowed cross-domain")
    if step_whole_os(s6, att, ("capOAuthCallback", 99, 1))[0][0] != "denied":
        errors.append("capOAuthCallback allowed cross-domain")
    if step_whole_os(s5, U_NO_GESTURE, ("pocketUsbcAttach", False))[0][0] != "denied":
        errors.append("pocketUsbcAttach allowed without gesture")
    if step_whole_os(s5, U_NO_GESTURE, ("pocketEmergencyCall", True))[0][0] != "denied":
        errors.append("pocketEmergencyCall allowed without gesture")
    if step_whole_os(s5, U, ("pocketSetPrivateSpaceLock", False))[0][0] != "denied":
        errors.append("pocketSetPrivateSpaceLock unlock allowed without attestation")
    _, s7 = step_whole_os(s5, U, ("tlsHandshakeSelect", 3, True, True, 77))
    if step_whole_os(s7, att, ("tlsKeyUpdate", 3))[0][0] != "denied":
        errors.append("tlsKeyUpdate allowed cross-owner")
    if step_whole_os(s7, att, ("tlsAppData", 3, 5))[0][0] != "denied":
        errors.append("tlsAppData allowed cross-owner")
    if step_whole_os(s7, att, ("netTcpTlsIo", 3, 5))[0][0] != "denied":
        errors.append("netTcpTlsIo allowed cross-owner")
    _, s8 = step_whole_os(s5, K, ("secEmergencyWipe", 0, 1))
    if step_whole_os(s8, K, ("secEmergencyWipe", 0, 1))[0][0] != "denied":
        errors.append("secEmergencyWipe allowed twice")
    if step_whole_os(init_s, U, ("halCpacrFpControl", 0, 0, True, True))[0][0] != "denied":
        errors.append("halCpacrFpControl allowed non-privileged caller")
    if step_whole_os(init_s, H, ("halCpacrFpControl", 0, 3, True, True))[0][0] != "denied":
        errors.append("halCpacrFpControl allowed ZEN nonzero")
    if step_whole_os(init_s, H, ("halCpacrFpControl", 1, 0, True, True))[0][0] != "denied":
        errors.append("halCpacrFpControl allowed FPEN=1")
    if step_whole_os(init_s, H, ("halCpacrFpControl", 3, 0, True, True))[0][0] != "denied":
        errors.append("halCpacrFpControl allowed FPEN=3 without active owner")
    if step_whole_os(init_s, U, ("kernEl0FpTrap", 40, True, 90))[0][0] != "denied":
        errors.append("kernEl0FpTrap allowed non-kernel caller")
    if step_whole_os(init_s, K, ("kernEl0FpTrap", 40, False, 90))[0][0] != "denied":
        errors.append("kernEl0FpTrap allowed invalid ISS")
    return errors


def main():
    valid_ops = parse_whole_os_ops()
    valid_ops_set = set(valid_ops)
    print(f"extracted_whole_os_ops={len(valid_ops)}")

    lean_count, lean_errors = audit_lean_files()
    print(f"lean_files_scanned={lean_count} lean_audit_errors={len(lean_errors)}")
    for err in lean_errors:
        print(f"FAIL_LEAN: {err}")

    cov = scan_and_audit_stv(valid_ops_set)
    print(f"stv_files_scanned={cov['files']} total_pub_fns={cov['total']}")
    print("per_root_coverage:")
    for r in SEVENTEEN_ROOTS:
        tot = cov["per_root_total"][r]
        mp = cov["per_root_mapped"][r]
        pct = 100.0 if tot == 0 else (100.0 * mp / tot)
        print(f"  {r}: {mp}/{tot} ({pct:.1f}%)")

    nonzero_ops = sum(1 for v in cov["per_op_counts"].values() if v > 0)
    print(f"per_op_coverage: active_ops={nonzero_ops}/{len(valid_ops)}")
    for op in valid_ops:
        print(f"  {op}: {cov['per_op_counts'][op]}")

    for u in cov["unclassified"]:
        print(f"FAIL_UNCLASSIFIED: {u}")
    for err in cov["audit_errors"]:
        print(f"FAIL_AST: {err}")

    clean_failures = []
    init_s = boot_init_state()
    if (not check_security_inv(init_s)) or has_security_vulnerability(init_s):
        clean_failures.append("boot_init_state violated invariant")
    for tname, trace in build_clean_traces():
        s = exec_trace(init_s, trace)
        if (not check_security_inv(s)) or has_security_vulnerability(s):
            clean_failures.append(f"clean trace '{tname}' violated invariant")
    for err in verify_auth_parity(init_s):
        clean_failures.append(f"auth parity: {err}")
    for cf in clean_failures:
        print(f"FAIL_CLEAN: {cf}")

    mutants = build_mutants()
    killed = 0
    survived = []
    seen_ids = set()
    for mid, mkey, trace in mutants:
        if mid in seen_ids:
            survived.append(f"duplicate mutant id {mid}")
            continue
        seen_ids.add(mid)
        s_clean = exec_trace(init_s, trace, mutant=None)
        if (not check_security_inv(s_clean)) or has_security_vulnerability(s_clean):
            survived.append(f"{mid}: clean reference violated invariant!")
            continue
        s_mut = exec_trace(init_s, trace, mutant=mkey)
        if (not check_security_inv(s_mut)) or has_security_vulnerability(s_mut):
            killed += 1
        else:
            survived.append(f"{mid} ({mkey})")

    for sv in survived:
        print(f"FAIL_MUTANT_SURVIVED: {sv}")

    total_mutants = len(mutants)
    ok = (
        cov["total"] >= 2000
        and len(lean_errors) == 0
        and len(cov["unclassified"]) == 0
        and len(cov["audit_errors"]) == 0
        and len(clean_failures) == 0
        and total_mutants >= 80
        and killed == total_mutants
        and len(survived) == 0
    )
    status = "PASS" if ok else "FAIL"
    print(
        f"verify_wholeos_security_coverage: "
        f"pub_fns={cov['total']} "
        f"unclassified={len(cov['unclassified'])} "
        f"lean_errors={len(lean_errors)} "
        f"ast_errors={len(cov['audit_errors'])} "
        f"clean_failures={len(clean_failures)} "
        f"mutants_killed={killed}/{total_mutants} "
        f"{status}"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
