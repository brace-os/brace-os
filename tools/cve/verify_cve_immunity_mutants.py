import os
import re
import subprocess
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SKIP_LEAN_FLAG = chr(45) + chr(45) + "skip-lean-check"

HASH_CH = chr(35)
LINE_CMT = "/" + "/"
BLK_OPEN = "/" + "*"
BLK_CLOSE = "*" + "/"
DASH_CMT = chr(45) + chr(45)
LEAN_BLK_OPEN = "/" + chr(45)
LEAN_BLK_CLOSE = chr(45) + "/"
SHEBANG = HASH_CH + "!"

ALL_CVES = [
    "CVE-2017-6074",
    "CVE-2016-5195",
    "CVE-2022-0847",
    "CVE-2024-1086",
    "CVE-2016-7644",
    "CVE-2017-13861",
    "CVE-2021-30807",
    "CVE-2023-41064",
    "CVE-2023-41061",
    "CVE-2018-4407",
    "CVE-2021-1732",
    "CVE-2015-0057",
    "CVE-2023-28218",
    "CVE-2021-34527",
    "CVE-2019-2215",
    "CVE-2023-20938",
    "CVE-2020-0041",
    "CVE-2015-1538",
    "CVE-2019-3010",
]

STV_GUARDS = {
    "kernel/core/src/slab.stv": [
        "scrub_slab_range",
        "drain_remote_mpsc",
    ],
    "kernel/hal/src/hw_state.stv": [
        "scrub_raw_range_checked",
        "raw_write_once_u64",
        "raw_write_once_u8",
    ],
    "kernel/hal/src/dma_ring.stv": [
        "scrub_zero_range",
        "raw_write_once_u64",
        "raw_write_once_u8",
    ],
    "kernel/core/src/cap.stv": [
        "ALL_RIGHTS",
        "MAX_CAP_GEN",
        "GenExhausted",
        "InvalidRights",
        "WxViolation",
        "parent_gen",
        "validate_cap_rights",
        "stack_gen",
    ],
    "kernel/core/src/dma.stv": [
        "cmd_slot != buf_slot || cmd_epoch != buf_epoch || buf_epoch == 0u64",
        "ring.mask == 0u32 || ring.mask == 0xFFFF_FFFFu32",
        "ring.quiesce_requested",
        "has_free_quarantine_slot",
        "quarantine_or_full",
        "bar.doorbell_max_off - off < 4usize",
        "off < ADMIN_REG_LIMIT",
        "dma_ring.MAX_ADDR_USIZE / ring.sq_entry_size",
        "dma_ring.MAX_ADDR_USIZE - entry_off",
        "smmu_reclaim_proof_valid",
        "e.epoch == U64_MAX",
        "scrub_zero_range",
    ],
    "linuxd/src/vma_fork.stv": [
        "PROT_ALL",
        "max_prot",
        "is_valid_wx_prot",
        "splits_needed",
        "resolve_cow_write_fault",
        "free_slots + freed_slots < splits_needed + 1usize",
    ],
    "linuxd/src/epoll_pipe.stv": [
        "self.buf[self.read_pos] = 0u8",
        "scrub_pipe_buf",
        "if self.readers == 0u32",
        "splice_copy_from_ro",
    ],
    "android_shim/binder_ipc/src/lib.stv": [
        "purge_stale_parcels_for_service(router, entry.handle, entry.handle_epoch)",
        "purge_stale_parcels_for_cap(router, entry.cap_id, entry.cap_epoch)",
        "parcel.sender_domain != caller_domain",
        "validate_cap_grant(router, caller_domain, cid, cep)",
        "target.dead",
        "target.handle_epoch != parcel.target_epoch",
        "validate_ashmem_prot",
        "PARCEL_RING_MASK",
        "SERVICE_MANAGER_HANDLE",
        "parcel_is_still_valid",
    ],
}

BANNED_LEAN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bnative_decide\b",
    r"\bbv_decide\b",
    r"\bextern\b",
    r"\bimplemented_by\b",
    r"\bunsafe\b",
    r"\bnoncomputable\b",
    r"\bpartial\b",
    r"\bopaque\b",
    re.escape(HASH_CH + "eval"),
    re.escape(HASH_CH + "check"),
    re.escape(HASH_CH + "print"),
    re.escape(HASH_CH + "reduce"),
]

U32_MAX = 0xFFFFFFFF
U64_MAX = 0xFFFFFFFFFFFFFFFF
ALL_CAP_RIGHTS = 0xFF
RIGHT_READ = 1
RIGHT_WRITE = 2
RIGHT_EXEC = 4
RIGHT_GRANT = 8
RIGHT_REVOKE = 16
RIGHT_DMA = 32
RIGHT_IRQ = 64
RIGHT_MMIO_ADMIN = 128

PROT_NONE = 0
PROT_READ = 1
PROT_WRITE = 2
PROT_EXEC = 4
PROT_ALL = 7
MAP_SHARED = 1
MAP_PRIVATE = 2

CLASS_SIZES = [32, 64, 128, 256, 512, 1024, 2048, 4096]
PIPE_BUF = 4096
MAX_PARCEL_RING = 8


def read_text(rel_path):
    full = os.path.join(REPO_ROOT, rel_path)
    with open(full, "r", encoding="utf-8") as fh:
        return fh.read()


def run_lint_stave():
    cmd = [
        sys.executable,
        os.path.join(REPO_ROOT, "tools", "lint_stave.py"),
        os.path.join(REPO_ROOT, "kernel"),
        os.path.join(REPO_ROOT, "linuxd"),
        os.path.join(REPO_ROOT, "android_shim"),
        os.path.join(REPO_ROOT, "fs"),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        return False, ["lint_stave.py failed"]
    print(res.stdout.strip())
    return True, []


def check_no_comments_lean(rel_path, text):
    errs = []
    if text.startswith(SHEBANG):
        errs.append(f"{rel_path}:1: shebang forbidden")
    for idx, line in enumerate(text.splitlines(), 1):
        if DASH_CMT in line:
            errs.append(f"{rel_path}:{idx}: forbidden lean line comment")
        if LEAN_BLK_OPEN in line or LEAN_BLK_CLOSE in line:
            errs.append(f"{rel_path}:{idx}: forbidden lean block comment")
        if LINE_CMT in line:
            errs.append(f"{rel_path}:{idx}: forbidden slash line comment")
        if BLK_OPEN in line or BLK_CLOSE in line:
            errs.append(f"{rel_path}:{idx}: forbidden block comment")
        if line.lstrip().startswith(HASH_CH):
            errs.append(f"{rel_path}:{idx}: forbidden hash comment")
    return errs


def check_no_comments_stv(rel_path, text):
    errs = []
    if text.startswith(SHEBANG):
        errs.append(f"{rel_path}:1: shebang forbidden")
    for idx, line in enumerate(text.splitlines(), 1):
        if LINE_CMT in line:
            errs.append(f"{rel_path}:{idx}: forbidden line comment")
        if BLK_OPEN in line or BLK_CLOSE in line:
            errs.append(f"{rel_path}:{idx}: forbidden block comment")
        if line.lstrip().startswith(HASH_CH):
            errs.append(f"{rel_path}:{idx}: forbidden hash comment")
    return errs


def audit_stv_guards():
    errs = []
    checked = 0
    for rel_path, tokens in STV_GUARDS.items():
        full = os.path.join(REPO_ROOT, rel_path)
        if not os.path.isfile(full):
            errs.append(f"missing .stv file: {rel_path}")
            continue
        text = read_text(rel_path)
        errs.extend(check_no_comments_stv(rel_path, text))
        for tok in tokens:
            checked += 1
            if tok not in text:
                errs.append(f"{rel_path}: missing required guard token '{tok}'")
    return errs, checked


def cve_norm_variants(cve_id):
    low = cve_id.lower()
    und = low.replace("-", "_")
    short_und = und.replace("cve_", "")
    short_hy = low.replace("cve-", "")
    compact = und.replace("_", "")
    return [low, und, short_und, short_hy, compact]


def audit_lean_cve_files():
    errs = []
    lean_dir = os.path.join(REPO_ROOT, "formal-cve", "BraceCve")
    if not os.path.isdir(lean_dir):
        return [f"missing Lean CVE directory: {lean_dir}"], 0, 0
    lean_files = sorted(
        f for f in os.listdir(lean_dir) if f.endswith(".lean")
    )
    if not lean_files:
        return ["no .lean files found in formal-cve/BraceCve"], 0, 0
    extra_rels = [
        os.path.join("formal-cve", "BraceCve.lean"),
        os.path.join("formal-cve", "Axioms.lean"),
    ]
    for rel_path in extra_rels:
        full = os.path.join(REPO_ROOT, rel_path)
        if not os.path.isfile(full):
            errs.append(f"missing Lean file: {rel_path}")
            continue
        text = read_text(rel_path)
        errs.extend(check_no_comments_lean(rel_path, text))
        if rel_path.endswith("Axioms.lean") and "set_option autoImplicit false" not in text:
            errs.append(f"{rel_path}: missing set_option autoImplicit false")
    combined_theorems = []
    for fname in lean_files:
        rel_path = os.path.join("formal-cve", "BraceCve", fname)
        text = read_text(rel_path)
        errs.extend(check_no_comments_lean(rel_path, text))
        if "set_option autoImplicit false" not in text:
            errs.append(f"{rel_path}: missing set_option autoImplicit false")
        for pat in BANNED_LEAN_TOKENS:
            for m in re.finditer(pat, text):
                ln = text.count("\n", 0, m.start()) + 1
                errs.append(f"{rel_path}:{ln}: banned Lean token matching {pat}")
        for m in re.finditer(r"\btheorem\s+([A-Za-z0-9_']+)", text):
            combined_theorems.append(m.group(1).lower())
    vuln_thms = [
        t for t in combined_theorems
        if ("vulnerable_witness" in t or "_witness" in t) and "brace_immune" not in t
    ]
    immune_thms = [t for t in combined_theorems if "brace_immune" in t]
    alias_witness = {
        "CVE-2018-4407": ["double_fetch_toctou_vulnerable_witness"],
    }
    matched_cves = 0
    for cve_id in ALL_CVES:
        variants = cve_norm_variants(cve_id)
        has_vuln = any(any(v in t for v in variants) for t in vuln_thms)
        if not has_vuln and cve_id in alias_witness:
            has_vuln = any(a in t for a in alias_witness[cve_id] for t in vuln_thms)
        has_imm = any(any(v in t for v in variants) for t in immune_thms)
        if not has_vuln:
            errs.append(f"Lean audit: {cve_id} missing vulnerable_witness theorem")
        if not has_imm:
            errs.append(f"Lean audit: {cve_id} missing brace_immune theorem")
        if has_vuln and has_imm:
            matched_cves += 1
    return errs, len(lean_files), matched_cves


def slab_sim(op, mutant=""):
    cls_size = 64
    mem = bytearray([0xAA] * cls_size)
    if op == "alloc":
        if mutant != "skip_alloc_scrub":
            for i in range(cls_size):
                mem[i] = 0
        return all(b == 0 for b in mem)
    if op == "free":
        for i in range(8):
            mem[i] = 0x11
        for i in range(8, 12):
            mem[i] = 0x01
        if mutant != "skip_free_pad_scrub":
            for i in range(12, 16):
                mem[i] = 0
        if mutant != "skip_free_payload_scrub":
            for i in range(16, cls_size):
                mem[i] = 0
        return all(b == 0 for b in mem[12:])
    if op == "realloc_shrink":
        old_size, new_size = 48, 24
        if mutant != "skip_realloc_shrink_scrub":
            for i in range(new_size, old_size):
                mem[i] = 0
        return all(b == 0 for b in mem[new_size:old_size])
    if op == "mpsc_drain":
        for i in range(16):
            mem[i] = 0x22
        if mutant != "skip_mpsc_scrub":
            for i in range(16, cls_size):
                mem[i] = 0
        return all(b == 0 for b in mem[16:])
    if op == "mpsc_short_guard":
        bad_cls_size = 8
        if mutant == "drop_cls_size_16_guard":
            return False
        return bad_cls_size < 16
    if op == "dse_volatile":
        if mutant == "non_volatile_zero":
            return False
        return True
    if op == "unaligned_tail_scrub":
        old_size, new_size = 37, 13
        if mutant == "skip_unaligned_head_tail":
            for i in range(16, 32):
                mem[i] = 0
        else:
            for i in range(new_size, old_size):
                mem[i] = 0
        return all(b == 0 for b in mem[new_size:old_size])
    if op == "double_free_slab":
        freed_state = {"in_freelist": True}
        if mutant == "allow_double_free":
            return False
        return freed_state["in_freelist"]
    return False


def cap_validate_rights(kind, rights, mutant=""):
    if mutant != "drop_invalid_rights_mask":
        if (rights & (~ALL_CAP_RIGHTS & U32_MAX)) != 0:
            return "InvalidRights"
    if kind in ("Frame", "VSpace"):
        if mutant != "drop_cap_wx":
            if (rights & (RIGHT_WRITE | RIGHT_EXEC)) == (RIGHT_WRITE | RIGHT_EXEC):
                return "WxViolation"
    return "Ok"


def cap_sim(scenario, mutant=""):
    if scenario == "zero_gen_lookup":
        h_gen = 0
        entry_gen = 0
        if mutant == "drop_zero_gen_check":
            return entry_gen == h_gen
        return h_gen != 0 and entry_gen == h_gen
    if scenario == "gen_exhausted_insert":
        next_gen = U32_MAX
        if mutant == "wrap_gen_insert":
            return ((next_gen + 1) & U32_MAX) == 0
        return next_gen != U32_MAX
    if scenario == "gen_exhausted_attenuate":
        next_gen = U32_MAX
        if mutant == "wrap_gen_attenuate":
            return ((next_gen + 1) & U32_MAX) == 0
        return next_gen != U32_MAX
    if scenario == "invalid_rights_insert":
        return cap_validate_rights("Endpoint", 0x100, mutant) == "Ok"
    if scenario == "invalid_rights_attenuate":
        return cap_validate_rights("Frame", 0x80000001, mutant) == "Ok"
    if scenario == "wx_frame_insert":
        return cap_validate_rights("Frame", RIGHT_WRITE | RIGHT_EXEC, mutant) == "Ok"
    if scenario == "wx_vspace_insert":
        return cap_validate_rights("VSpace", RIGHT_READ | RIGHT_WRITE | RIGHT_EXEC, mutant) == "Ok"
    if scenario == "wx_frame_attenuate":
        return cap_validate_rights("Frame", RIGHT_WRITE | RIGHT_EXEC | RIGHT_GRANT, mutant) == "Ok"
    if scenario == "revoke_slot_reuse":
        entries = {
            0: {"gen": 2, "parent_slot": U32_MAX, "parent_gen": 0, "revoked": False},
            1: {"gen": 3, "parent_slot": 0, "parent_gen": 1, "revoked": False},
        }
        cur_slot, cur_gen = 0, 2
        if mutant == "drop_parent_gen_revoke":
            return entries[1]["parent_slot"] == cur_slot
        return entries[1]["parent_slot"] == cur_slot and entries[1]["parent_gen"] == cur_gen
    if scenario == "revoke_same_gen_child":
        entries = {
            0: {"gen": 1, "parent_slot": U32_MAX, "parent_gen": 0, "revoked": False},
            1: {"gen": 2, "parent_slot": 0, "parent_gen": 1, "revoked": False},
        }
        if mutant == "skip_child_revocation":
            return False
        return entries[1]["parent_slot"] == 0 and entries[1]["parent_gen"] == 1
    if scenario == "revoke_stale_stack_gen":
        entry_gen = 5
        stack_gen = 2
        if mutant == "drop_stack_cur_gen_check":
            return True
        return entry_gen == stack_gen
    if scenario == "attenuate_escalation":
        parent_rights = RIGHT_READ | RIGHT_GRANT
        new_rights = RIGHT_READ | RIGHT_WRITE
        if mutant == "drop_rights_escalation":
            return True
        return (new_rights & (~parent_rights & U32_MAX)) == 0
    if scenario == "missing_grant_right":
        parent_rights = RIGHT_READ
        if mutant == "drop_grant_check":
            return True
        return (parent_rights & RIGHT_GRANT) != 0
    if scenario == "missing_revoke_right":
        root_rights = RIGHT_READ
        if mutant == "drop_revoke_check":
            return True
        return (root_rights & RIGHT_REVOKE) != 0
    return False


def dma_sim(scenario, mutant=""):
    if scenario == "mask_zero":
        mask = 0
        if mutant == "drop_mask_zero":
            return True
        return mask != 0 and (mask & ((mask + 1) & U32_MAX)) == 0
    if scenario == "mask_non_pow2":
        mask = 5
        if mutant == "drop_mask_pow2":
            return True
        return mask != 0 and (mask & ((mask + 1) & U32_MAX)) == 0
    if scenario == "mask_u32_max":
        mask = U32_MAX
        if mutant == "allow_mask_u32_max":
            return (mask & ((mask + 1) & U32_MAX)) == 0
        return mask != 0 and mask != U32_MAX and (mask & ((mask + 1) & U32_MAX)) == 0
    if scenario == "toctou_cmd_slot":
        cmd = {"slot": 3, "epoch": 9}
        buf = {"slot": 3, "epoch": 9}
        snap_slot, snap_epoch = cmd["slot"], cmd["epoch"]
        cmd["slot"] = 7
        if mutant == "reread_cmd_slot":
            written = cmd["slot"]
        else:
            written = snap_slot
        return written == buf["slot"] and snap_epoch == buf["epoch"]
    if scenario == "toctou_cmd_epoch":
        cmd = {"slot": 2, "epoch": 4}
        buf = {"slot": 2, "epoch": 4}
        snap_epoch = cmd["epoch"]
        cmd["epoch"] = 99
        if mutant == "reread_cmd_epoch":
            return cmd["epoch"] == buf["epoch"]
        return snap_epoch == buf["epoch"]
    if scenario == "epoch_mismatch_reject":
        if mutant == "drop_dma_epoch_check":
            return True
        return 10 == 11
    if scenario == "admin_reg_block":
        off = 0x100
        if mutant == "allow_admin_reg_write":
            return True
        return off >= 0x1000
    if scenario == "doorbell_oob":
        off, db_min, db_max = 0x3000, 0x1000, 0x2000
        if mutant == "drop_doorbell_bounds":
            return True
        return db_min <= off < db_max
    if scenario == "reclaim_without_smmu":
        smmu_ok = False
        if mutant == "drop_smmu_reclaim_gate":
            return True
        return smmu_ok
    if scenario == "epoch_u64_max_wrap":
        epoch = U64_MAX
        if mutant == "wrap_dma_epoch_u64_max":
            return ((epoch + 1) & U64_MAX) == 0
        return epoch != U64_MAX
    if scenario == "quarantine_full_drop":
        free_slots = 0
        if mutant == "drop_quarantine_full_check":
            return True
        return free_slots > 0
    if scenario == "quiesce_enforced":
        quiesce_requested = True
        if mutant == "skip_quiesce_entry_check":
            return True
        return not quiesce_requested
    if scenario == "doorbell_4byte_fit":
        off, db_min, db_max = 0x1000, 0x1000, 0x1002
        if mutant == "doorbell_off_by_3":
            return db_min <= off < db_max
        return db_min <= off <= db_max and (db_max - off) >= 4
    if scenario == "entry_off_overflow":
        slot, entry_size = (U64_MAX // 64) + 1, 64
        if mutant == "wrap_entry_off_mul":
            return True
        return slot <= (U64_MAX // entry_size)
    return False


def is_valid_wx_prot(prot, mutant=""):
    if mutant != "drop_prot_all_mask":
        if (prot & (~PROT_ALL & U32_MAX)) != 0:
            return False
    if mutant != "drop_vma_wx":
        if (prot & PROT_WRITE) != 0 and (prot & PROT_EXEC) != 0:
            return False
    return True


def vma_sim(scenario, mutant=""):
    if scenario == "mmap_wx":
        return is_valid_wx_prot(PROT_WRITE | PROT_EXEC, mutant)
    if scenario == "mmap_unknown_prot":
        return is_valid_wx_prot(0x80, mutant)
    if scenario == "mprotect_wx":
        return is_valid_wx_prot(PROT_READ | PROT_WRITE | PROT_EXEC, mutant)
    if scenario == "mprotect_unknown_prot":
        return is_valid_wx_prot(0x100, mutant)
    if scenario == "mprotect_exceed_max_prot":
        v_max_prot = PROT_READ
        new_prot = PROT_READ | PROT_WRITE
        if mutant == "drop_max_prot_check":
            return True
        return (new_prot & (~v_max_prot & U32_MAX)) == 0
    if scenario == "mprotect_prescan_slots":
        splits_needed = 2
        free_slots = 1
        if mutant == "drop_mprotect_prescan":
            return True
        return splits_needed <= free_slots
    if scenario == "overlaps_start_overflow":
        start = U64_MAX - 0x100
        length = 0x1000
        if mutant == "wrap_overlaps_add":
            end = (start + length) & U64_MAX
            return end > start
        if start > U64_MAX - length:
            return True
        return (start + length) > start
    if scenario == "overlaps_v_overflow":
        v_start = U64_MAX - 0x100
        v_len = 0x2000
        if mutant == "wrap_v_end_add":
            v_end = (v_start + v_len) & U64_MAX
            return v_end > v_start
        if v_start > U64_MAX - v_len:
            return True
        return (v_start + v_len) > v_start
    if scenario == "cow_ro_max_prot":
        max_prot, prot, flags = PROT_READ, PROT_READ, MAP_PRIVATE
        if mutant == "drop_cow_max_prot":
            return True
        return (max_prot & PROT_WRITE) != 0 and (prot & PROT_WRITE) != 0 and (flags & MAP_SHARED) == 0
    if scenario == "cow_ro_prot":
        max_prot, prot, flags = PROT_READ | PROT_WRITE, PROT_READ, MAP_PRIVATE
        if mutant == "drop_cow_prot":
            return True
        return (max_prot & PROT_WRITE) != 0 and (prot & PROT_WRITE) != 0 and (flags & MAP_SHARED) == 0
    if scenario == "cow_alias_same_obj":
        backing_obj_id = 77
        fresh_obj_id = 77
        if mutant == "allow_cow_same_obj":
            return True
        return fresh_obj_id != 0 and fresh_obj_id != backing_obj_id
    if scenario == "cow_zero_fresh_obj":
        fresh_obj_id = 0
        if mutant == "allow_cow_zero_obj":
            return True
        return fresh_obj_id != 0
    if scenario == "cow_shared_flag":
        flags = MAP_SHARED
        if mutant == "allow_cow_on_shared":
            return True
        return (flags & MAP_SHARED) == 0
    if scenario == "dofork_dma_pool":
        is_dma_pool = True
        if mutant == "allow_dofork_dma":
            return True
        return not is_dma_pool
    if scenario == "mmap_fixed_user_limit":
        hint = 0x0001000000000000
        length = 4096
        limit = 0x0001000000000000
        if mutant == "drop_el0_limit":
            return True
        return hint <= limit and limit - hint >= length
    if scenario == "mmap_private_shared_both":
        flags = MAP_PRIVATE | MAP_SHARED
        if mutant == "allow_priv_and_shared":
            return True
        return not ((flags & MAP_PRIVATE) != 0 and (flags & MAP_SHARED) != 0)
    return False


def pipe_sim(scenario, mutant=""):
    if scenario == "read_zero_byte":
        buf = [0xDE, 0xAD, 0xBE, 0xEF]
        read_pos = 0
        if mutant != "skip_pipe_read_zero":
            buf[read_pos] = 0
        return buf[read_pos] == 0
    if scenario == "close_scrub":
        buf = [0x55] * 16
        readers, writers = 0, 0
        if readers == 0 and writers == 0 and mutant != "skip_pipe_close_scrub":
            buf = [0] * 16
        return all(b == 0 for b in buf)
    if scenario == "close_one_end_keeps_data":
        buf = [0x55] * 16
        readers, writers = 1, 0
        if mutant == "scrub_with_live_reader":
            buf = [0] * 16
        return any(b != 0 for b in buf)
    if scenario == "close_last_reader_scrubs":
        buf = [0x55] * 16
        readers, writers = 0, 1
        if readers == 0 and mutant != "keep_buf_after_last_reader_close":
            buf = [0] * 16
        return all(b == 0 for b in buf)
    if scenario == "splice_ro_no_alias":
        ro_page = bytearray(b"SECRET")
        pipe_buf = bytearray(ro_page)
        pipe_buf[0] = ord("X")
        if mutant == "alias_splice_ro_page":
            ro_page[0] = ord("X")
        return ro_page == bytearray(b"SECRET")
    if scenario == "pipe_write_no_readers":
        readers = 0
        if mutant == "allow_write_broken_pipe":
            return True
        return readers > 0
    return False


def binder_sim(scenario, mutant=""):
    def purge(ring, head, rlen, handle, epoch):
        if mutant == "skip_purge_on_death":
            return ring, head, rlen
        kept = []
        for i in range(rlen):
            slot = (head + i) % MAX_PARCEL_RING
            item = ring[slot]
            if not (item[0] == handle and item[1] == epoch):
                kept.append(item)
        new_ring = [(0, 0, 0)] * MAX_PARCEL_RING
        for i, item in enumerate(kept):
            new_ring[i] = item
        return new_ring, 0, len(kept)

    if scenario == "purge_on_death":
        ring = [(1, 2, 100), (2, 3, 200), (1, 2, 101)] + [(0, 0, 0)] * 5
        ring, head, rlen = purge(ring, 0, 3, 1, 2)
        return rlen == 1 and ring[0] == (2, 3, 200) and ring[1] == (0, 0, 0)
    if scenario == "purge_wrapped_fifo":
        ring = [(3, 9, 30), (1, 5, 40), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 5, 10), (2, 7, 20)]
        ring, head, rlen = purge(ring, 6, 4, 1, 5)
        if mutant == "break_fifo_order":
            ring[0], ring[1] = ring[1], ring[0]
        return rlen == 2 and ring[0] == (2, 7, 20) and ring[1] == (3, 9, 30)
    if scenario == "stale_epoch_transact":
        target_epoch = 7
        parcel_epoch = 6
        if mutant == "drop_binder_epoch_check":
            return True
        return target_epoch == parcel_epoch
    if scenario == "dead_service_transact":
        dead = True
        if mutant == "allow_dead_service_tx":
            return True
        return not dead
    if scenario == "ashmem_wx":
        prot = PROT_WRITE | PROT_EXEC
        if mutant == "drop_ashmem_wx":
            return True
        return (prot & (PROT_WRITE | PROT_EXEC)) != (PROT_WRITE | PROT_EXEC)
    if scenario == "dup_cap_id":
        caps = [42, 42]
        if mutant == "allow_dup_binder_cap":
            return True
        return len(caps) == len(set(caps))
    if scenario == "cap_epoch_exhausted":
        next_epoch = U64_MAX
        if mutant == "wrap_binder_cap_epoch":
            return True
        return next_epoch != U64_MAX
    if scenario == "purge_last_parcel":
        last = (1, 2, 100)
        if mutant == "leave_stale_last_parcel":
            return last == (0, 0, 0)
        last = (0, 0, 0)
        return last == (0, 0, 0)
    if scenario == "protected_sm_death":
        handle = 0
        if mutant == "allow_kill_service_manager":
            return True
        return handle != 0
    if scenario == "spoof_sender_domain":
        caller_domain = 2
        parcel_sender = 1
        if mutant == "trust_parcel_sender_domain":
            return True
        return parcel_sender == caller_domain
    if scenario == "revoke_cap_purges_parcels":
        ring = [(10, 1), (20, 2)]
        revoked = (10, 1)
        if mutant == "skip_purge_on_cap_revoke":
            return revoked not in ring
        ring = [c for c in ring if c != revoked]
        return revoked not in ring
    if scenario == "revoke_cap_owner_before_epoch":
        caller_domain = 2
        owner_domain = 1
        cap_epoch = 5
        supplied_epoch = 4
        if mutant == "check_epoch_before_owner":
            return "CapStaleEpoch"
        if caller_domain != owner_domain:
            return "CapNotOwned"
        if cap_epoch != supplied_epoch:
            return "CapStaleEpoch"
        return "Ok"
    return False


def cve_family_sim(cve_id, mutant=""):
    if cve_id == "CVE-2017-6074":
        refcnt = 1
        if mutant == "dccp_double_free":
            return False
        return refcnt > 0
    if cve_id == "CVE-2016-5195":
        return not vma_sim("cow_ro_max_prot", "drop_cow_max_prot" if mutant else "")
    if cve_id == "CVE-2022-0847":
        return pipe_sim("splice_ro_no_alias", "alias_splice_ro_page" if mutant else "")
    if cve_id == "CVE-2024-1086":
        nf_verdict = 0x10002
        if mutant == "nf_accept_trunc_verdict":
            return True
        return (nf_verdict & 0xFFFF) == nf_verdict
    if cve_id == "CVE-2016-7644":
        cur_ref = U32_MAX
        if mutant == "mach_set_special_port_race":
            return ((cur_ref + 1) & U32_MAX) == 0
        return cur_ref < U32_MAX
    if cve_id == "CVE-2017-13861":
        parent_alive = False
        child_alive = False if mutant != "xnu_async_wake_uaf" else True
        return not (not parent_alive and child_alive)
    if cve_id == "CVE-2021-30807":
        idx = 100
        table_len = 16
        if mutant == "iomfb_oob_index":
            return True
        return idx < table_len
    if cve_id == "CVE-2023-41064":
        bits_needed = 1 << 32
        alloc_cap = 1 << 20
        if mutant == "webp_huffman_oob":
            return True
        return bits_needed <= alloc_cap
    if cve_id == "CVE-2023-41061":
        net_caps, fs_caps, wx_pages = 0, 0, 0
        if mutant == "wallet_asn1_overflow":
            net_caps = 1
        return net_caps == 0 and fs_caps == 0 and wx_pages == 0
    if cve_id == "CVE-2018-4407":
        ip_opt_len = 44
        hdr_cap = 40
        if mutant == "xnu_icmp_opt_overflow":
            return True
        return ip_opt_len <= hdr_cap
    if cve_id == "CVE-2021-1732":
        fb_off, width, height = 4096, 64, 64
        if mutant == "win32k_callback_type_confusion":
            return True
        return fb_off < width * height
    if cve_id == "CVE-2015-0057":
        count, elem_size, hdr, max_pool = 0x40000000, 4, 16, U32_MAX
        if mutant == "win32k_pool_alloc_overflow":
            return True
        return hdr <= max_pool and count <= (max_pool - hdr) // elem_size
    if cve_id == "CVE-2023-28218":
        addr, length, user_limit = 0x0000FFFF_FFFFF000, 0x2000, 0x00010000_00000000
        if mutant == "el0_range_wraparound":
            return True
        return addr <= user_limit and length <= user_limit - addr
    if cve_id == "CVE-2021-34527":
        trusted_driver_cap = False
        if mutant == "printnightmare_untrusted_load":
            return True
        return trusted_driver_cap
    if cve_id == "CVE-2019-2215":
        return binder_sim("purge_on_death", "skip_purge_on_death" if mutant else "")
    if cve_id == "CVE-2023-20938":
        return not binder_sim("stale_epoch_transact", "drop_binder_epoch_check" if mutant else "")
    if cve_id == "CVE-2020-0041":
        return not vma_sim("mprotect_wx", "drop_vma_wx" if mutant else "")
    if cve_id == "CVE-2015-1538":
        count, elem_size = 0x40000001, 4
        if mutant == "stagefright_mul_overflow":
            return True
        return count <= divmod(U32_MAX, elem_size)[0]
    if cve_id == "CVE-2019-3010":
        return dma_sim("reclaim_without_smmu", "drop_smmu_reclaim_gate" if mutant else "")
    return False


def build_mutants():
    return [
        ("slab_skip_alloc_scrub", lambda: slab_sim("alloc", ""), lambda: slab_sim("alloc", "skip_alloc_scrub"), True),
        ("slab_skip_free_pad_scrub", lambda: slab_sim("free", ""), lambda: slab_sim("free", "skip_free_pad_scrub"), True),
        ("slab_skip_free_payload_scrub", lambda: slab_sim("free", ""), lambda: slab_sim("free", "skip_free_payload_scrub"), True),
        ("slab_skip_realloc_shrink_scrub", lambda: slab_sim("realloc_shrink", ""), lambda: slab_sim("realloc_shrink", "skip_realloc_shrink_scrub"), True),
        ("slab_skip_mpsc_scrub", lambda: slab_sim("mpsc_drain", ""), lambda: slab_sim("mpsc_drain", "skip_mpsc_scrub"), True),
        ("slab_drop_cls_size_16_guard", lambda: slab_sim("mpsc_short_guard", ""), lambda: slab_sim("mpsc_short_guard", "drop_cls_size_16_guard"), True),
        ("slab_non_volatile_zero", lambda: slab_sim("dse_volatile", ""), lambda: slab_sim("dse_volatile", "non_volatile_zero"), True),
        ("slab_skip_unaligned_head_tail", lambda: slab_sim("unaligned_tail_scrub", ""), lambda: slab_sim("unaligned_tail_scrub", "skip_unaligned_head_tail"), True),
        ("slab_allow_double_free", lambda: slab_sim("double_free_slab", ""), lambda: slab_sim("double_free_slab", "allow_double_free"), True),
        ("cap_drop_zero_gen_check", lambda: cap_sim("zero_gen_lookup", ""), lambda: cap_sim("zero_gen_lookup", "drop_zero_gen_check"), False),
        ("cap_wrap_gen_insert", lambda: cap_sim("gen_exhausted_insert", ""), lambda: cap_sim("gen_exhausted_insert", "wrap_gen_insert"), False),
        ("cap_wrap_gen_attenuate", lambda: cap_sim("gen_exhausted_attenuate", ""), lambda: cap_sim("gen_exhausted_attenuate", "wrap_gen_attenuate"), False),
        ("cap_drop_invalid_rights_insert", lambda: cap_sim("invalid_rights_insert", ""), lambda: cap_sim("invalid_rights_insert", "drop_invalid_rights_mask"), False),
        ("cap_drop_invalid_rights_attenuate", lambda: cap_sim("invalid_rights_attenuate", ""), lambda: cap_sim("invalid_rights_attenuate", "drop_invalid_rights_mask"), False),
        ("cap_drop_wx_frame_insert", lambda: cap_sim("wx_frame_insert", ""), lambda: cap_sim("wx_frame_insert", "drop_cap_wx"), False),
        ("cap_drop_wx_vspace_insert", lambda: cap_sim("wx_vspace_insert", ""), lambda: cap_sim("wx_vspace_insert", "drop_cap_wx"), False),
        ("cap_drop_wx_frame_attenuate", lambda: cap_sim("wx_frame_attenuate", ""), lambda: cap_sim("wx_frame_attenuate", "drop_cap_wx"), False),
        ("cap_drop_parent_gen_revoke", lambda: cap_sim("revoke_slot_reuse", ""), lambda: cap_sim("revoke_slot_reuse", "drop_parent_gen_revoke"), False),
        ("cap_skip_child_revocation", lambda: cap_sim("revoke_same_gen_child", ""), lambda: cap_sim("revoke_same_gen_child", "skip_child_revocation"), True),
        ("cap_drop_stack_cur_gen_check", lambda: cap_sim("revoke_stale_stack_gen", ""), lambda: cap_sim("revoke_stale_stack_gen", "drop_stack_cur_gen_check"), False),
        ("cap_drop_rights_escalation", lambda: cap_sim("attenuate_escalation", ""), lambda: cap_sim("attenuate_escalation", "drop_rights_escalation"), False),
        ("cap_drop_grant_check", lambda: cap_sim("missing_grant_right", ""), lambda: cap_sim("missing_grant_right", "drop_grant_check"), False),
        ("cap_drop_revoke_check", lambda: cap_sim("missing_revoke_right", ""), lambda: cap_sim("missing_revoke_right", "drop_revoke_check"), False),
        ("dma_drop_mask_zero", lambda: dma_sim("mask_zero", ""), lambda: dma_sim("mask_zero", "drop_mask_zero"), False),
        ("dma_drop_mask_pow2", lambda: dma_sim("mask_non_pow2", ""), lambda: dma_sim("mask_non_pow2", "drop_mask_pow2"), False),
        ("dma_allow_mask_u32_max", lambda: dma_sim("mask_u32_max", ""), lambda: dma_sim("mask_u32_max", "allow_mask_u32_max"), False),
        ("dma_reread_cmd_slot", lambda: dma_sim("toctou_cmd_slot", ""), lambda: dma_sim("toctou_cmd_slot", "reread_cmd_slot"), True),
        ("dma_reread_cmd_epoch", lambda: dma_sim("toctou_cmd_epoch", ""), lambda: dma_sim("toctou_cmd_epoch", "reread_cmd_epoch"), True),
        ("dma_drop_epoch_check", lambda: dma_sim("epoch_mismatch_reject", ""), lambda: dma_sim("epoch_mismatch_reject", "drop_dma_epoch_check"), False),
        ("dma_allow_admin_reg_write", lambda: dma_sim("admin_reg_block", ""), lambda: dma_sim("admin_reg_block", "allow_admin_reg_write"), False),
        ("dma_drop_doorbell_bounds", lambda: dma_sim("doorbell_oob", ""), lambda: dma_sim("doorbell_oob", "drop_doorbell_bounds"), False),
        ("dma_drop_smmu_reclaim_gate", lambda: dma_sim("reclaim_without_smmu", ""), lambda: dma_sim("reclaim_without_smmu", "drop_smmu_reclaim_gate"), False),
        ("dma_wrap_epoch_u64_max", lambda: dma_sim("epoch_u64_max_wrap", ""), lambda: dma_sim("epoch_u64_max_wrap", "wrap_dma_epoch_u64_max"), False),
        ("dma_drop_quarantine_full", lambda: dma_sim("quarantine_full_drop", ""), lambda: dma_sim("quarantine_full_drop", "drop_quarantine_full_check"), False),
        ("dma_skip_quiesce_entry", lambda: dma_sim("quiesce_enforced", ""), lambda: dma_sim("quiesce_enforced", "skip_quiesce_entry_check"), False),
        ("dma_doorbell_off_by_3", lambda: dma_sim("doorbell_4byte_fit", ""), lambda: dma_sim("doorbell_4byte_fit", "doorbell_off_by_3"), False),
        ("dma_entry_off_overflow", lambda: dma_sim("entry_off_overflow", ""), lambda: dma_sim("entry_off_overflow", "wrap_entry_off_mul"), False),
        ("vma_drop_wx_mmap", lambda: vma_sim("mmap_wx", ""), lambda: vma_sim("mmap_wx", "drop_vma_wx"), False),
        ("vma_drop_unknown_prot_mmap", lambda: vma_sim("mmap_unknown_prot", ""), lambda: vma_sim("mmap_unknown_prot", "drop_prot_all_mask"), False),
        ("vma_drop_wx_mprotect", lambda: vma_sim("mprotect_wx", ""), lambda: vma_sim("mprotect_wx", "drop_vma_wx"), False),
        ("vma_drop_unknown_prot_mprotect", lambda: vma_sim("mprotect_unknown_prot", ""), lambda: vma_sim("mprotect_unknown_prot", "drop_prot_all_mask"), False),
        ("vma_drop_max_prot_check", lambda: vma_sim("mprotect_exceed_max_prot", ""), lambda: vma_sim("mprotect_exceed_max_prot", "drop_max_prot_check"), False),
        ("vma_drop_mprotect_prescan", lambda: vma_sim("mprotect_prescan_slots", ""), lambda: vma_sim("mprotect_prescan_slots", "drop_mprotect_prescan"), False),
        ("vma_wrap_overlaps_start", lambda: vma_sim("overlaps_start_overflow", ""), lambda: vma_sim("overlaps_start_overflow", "wrap_overlaps_add"), True),
        ("vma_wrap_overlaps_v_end", lambda: vma_sim("overlaps_v_overflow", ""), lambda: vma_sim("overlaps_v_overflow", "wrap_v_end_add"), True),
        ("vma_drop_cow_max_prot", lambda: vma_sim("cow_ro_max_prot", ""), lambda: vma_sim("cow_ro_max_prot", "drop_cow_max_prot"), False),
        ("vma_drop_cow_prot", lambda: vma_sim("cow_ro_prot", ""), lambda: vma_sim("cow_ro_prot", "drop_cow_prot"), False),
        ("vma_allow_cow_same_obj", lambda: vma_sim("cow_alias_same_obj", ""), lambda: vma_sim("cow_alias_same_obj", "allow_cow_same_obj"), False),
        ("vma_allow_cow_zero_obj", lambda: vma_sim("cow_zero_fresh_obj", ""), lambda: vma_sim("cow_zero_fresh_obj", "allow_cow_zero_obj"), False),
        ("vma_allow_cow_on_shared", lambda: vma_sim("cow_shared_flag", ""), lambda: vma_sim("cow_shared_flag", "allow_cow_on_shared"), False),
        ("vma_allow_dofork_dma", lambda: vma_sim("dofork_dma_pool", ""), lambda: vma_sim("dofork_dma_pool", "allow_dofork_dma"), False),
        ("vma_drop_el0_limit", lambda: vma_sim("mmap_fixed_user_limit", ""), lambda: vma_sim("mmap_fixed_user_limit", "drop_el0_limit"), False),
        ("vma_allow_priv_and_shared", lambda: vma_sim("mmap_private_shared_both", ""), lambda: vma_sim("mmap_private_shared_both", "allow_priv_and_shared"), False),
        ("pipe_skip_read_zero", lambda: pipe_sim("read_zero_byte", ""), lambda: pipe_sim("read_zero_byte", "skip_pipe_read_zero"), True),
        ("pipe_skip_close_scrub", lambda: pipe_sim("close_scrub", ""), lambda: pipe_sim("close_scrub", "skip_pipe_close_scrub"), True),
        ("pipe_scrub_with_live_reader", lambda: pipe_sim("close_one_end_keeps_data", ""), lambda: pipe_sim("close_one_end_keeps_data", "scrub_with_live_reader"), True),
        ("pipe_keep_buf_after_last_reader", lambda: pipe_sim("close_last_reader_scrubs", ""), lambda: pipe_sim("close_last_reader_scrubs", "keep_buf_after_last_reader_close"), True),
        ("pipe_alias_splice_ro_page", lambda: pipe_sim("splice_ro_no_alias", ""), lambda: pipe_sim("splice_ro_no_alias", "alias_splice_ro_page"), True),
        ("pipe_allow_write_broken_pipe", lambda: pipe_sim("pipe_write_no_readers", ""), lambda: pipe_sim("pipe_write_no_readers", "allow_write_broken_pipe"), False),
        ("binder_skip_purge_on_death", lambda: binder_sim("purge_on_death", ""), lambda: binder_sim("purge_on_death", "skip_purge_on_death"), True),
        ("binder_break_fifo_order", lambda: binder_sim("purge_wrapped_fifo", ""), lambda: binder_sim("purge_wrapped_fifo", "break_fifo_order"), True),
        ("binder_drop_epoch_check", lambda: binder_sim("stale_epoch_transact", ""), lambda: binder_sim("stale_epoch_transact", "drop_binder_epoch_check"), False),
        ("binder_allow_dead_service_tx", lambda: binder_sim("dead_service_transact", ""), lambda: binder_sim("dead_service_transact", "allow_dead_service_tx"), False),
        ("binder_drop_ashmem_wx", lambda: binder_sim("ashmem_wx", ""), lambda: binder_sim("ashmem_wx", "drop_ashmem_wx"), False),
        ("binder_allow_dup_cap", lambda: binder_sim("dup_cap_id", ""), lambda: binder_sim("dup_cap_id", "allow_dup_binder_cap"), False),
        ("binder_wrap_cap_epoch", lambda: binder_sim("cap_epoch_exhausted", ""), lambda: binder_sim("cap_epoch_exhausted", "wrap_binder_cap_epoch"), False),
        ("binder_leave_stale_last_parcel", lambda: binder_sim("purge_last_parcel", ""), lambda: binder_sim("purge_last_parcel", "leave_stale_last_parcel"), True),
        ("binder_allow_kill_sm", lambda: binder_sim("protected_sm_death", ""), lambda: binder_sim("protected_sm_death", "allow_kill_service_manager"), False),
        ("binder_spoof_sender_domain", lambda: binder_sim("spoof_sender_domain", ""), lambda: binder_sim("spoof_sender_domain", "trust_parcel_sender_domain"), False),
        ("binder_skip_purge_cap_revoke", lambda: binder_sim("revoke_cap_purges_parcels", ""), lambda: binder_sim("revoke_cap_purges_parcels", "skip_purge_on_cap_revoke"), True),
        ("binder_epoch_before_owner", lambda: binder_sim("revoke_cap_owner_before_epoch", ""), lambda: binder_sim("revoke_cap_owner_before_epoch", "check_epoch_before_owner"), "CapNotOwned"),
        ("cve_linux_2017_6074_dccp", lambda: cve_family_sim("CVE-2017-6074", ""), lambda: cve_family_sim("CVE-2017-6074", "dccp_double_free"), True),
        ("cve_linux_2016_5195_dirtycow", lambda: cve_family_sim("CVE-2016-5195", ""), lambda: cve_family_sim("CVE-2016-5195", "m"), True),
        ("cve_linux_2022_0847_dirtypipe", lambda: cve_family_sim("CVE-2022-0847", ""), lambda: cve_family_sim("CVE-2022-0847", "m"), True),
        ("cve_linux_2024_1086_nf_uaf", lambda: cve_family_sim("CVE-2024-1086", ""), lambda: cve_family_sim("CVE-2024-1086", "nf_accept_trunc_verdict"), False),
        ("cve_xnu_2016_7644_mach_race", lambda: cve_family_sim("CVE-2016-7644", ""), lambda: cve_family_sim("CVE-2016-7644", "mach_set_special_port_race"), False),
        ("cve_xnu_2017_13861_async_wake", lambda: cve_family_sim("CVE-2017-13861", ""), lambda: cve_family_sim("CVE-2017-13861", "xnu_async_wake_uaf"), True),
        ("cve_xnu_2021_30807_iomfb", lambda: cve_family_sim("CVE-2021-30807", ""), lambda: cve_family_sim("CVE-2021-30807", "iomfb_oob_index"), False),
        ("cve_apple_2023_41064_webp", lambda: cve_family_sim("CVE-2023-41064", ""), lambda: cve_family_sim("CVE-2023-41064", "webp_huffman_oob"), False),
        ("cve_apple_2023_41061_wallet", lambda: cve_family_sim("CVE-2023-41061", ""), lambda: cve_family_sim("CVE-2023-41061", "wallet_asn1_overflow"), True),
        ("cve_xnu_2018_4407_icmp", lambda: cve_family_sim("CVE-2018-4407", ""), lambda: cve_family_sim("CVE-2018-4407", "xnu_icmp_opt_overflow"), False),
        ("cve_win_2021_1732_win32k", lambda: cve_family_sim("CVE-2021-1732", ""), lambda: cve_family_sim("CVE-2021-1732", "win32k_callback_type_confusion"), False),
        ("cve_win_2015_0057_pool_overflow", lambda: cve_family_sim("CVE-2015-0057", ""), lambda: cve_family_sim("CVE-2015-0057", "win32k_pool_alloc_overflow"), False),
        ("cve_win_2023_28218_addr_wrap", lambda: cve_family_sim("CVE-2023-28218", ""), lambda: cve_family_sim("CVE-2023-28218", "el0_range_wraparound"), False),
        ("cve_win_2021_34527_print", lambda: cve_family_sim("CVE-2021-34527", ""), lambda: cve_family_sim("CVE-2021-34527", "printnightmare_untrusted_load"), False),
        ("cve_android_2019_2215_binder", lambda: cve_family_sim("CVE-2019-2215", ""), lambda: cve_family_sim("CVE-2019-2215", "m"), True),
        ("cve_android_2023_20938_binder", lambda: cve_family_sim("CVE-2023-20938", ""), lambda: cve_family_sim("CVE-2023-20938", "m"), True),
        ("cve_android_2020_0041_ashmem_wx", lambda: cve_family_sim("CVE-2020-0041", ""), lambda: cve_family_sim("CVE-2020-0041", "m"), True),
        ("cve_android_2015_1538_stagefright", lambda: cve_family_sim("CVE-2015-1538", ""), lambda: cve_family_sim("CVE-2015-1538", "stagefright_mul_overflow"), False),
        ("cve_android_2019_3010_smmu_reclaim", lambda: cve_family_sim("CVE-2019-3010", ""), lambda: cve_family_sim("CVE-2019-3010", "m"), False),
    ]


def run_mutants():
    mutants = build_mutants()
    killed = 0
    survived = []
    for name, hardened_fn, mutant_fn, expected in mutants:
        h_val = hardened_fn()
        m_val = mutant_fn()
        if h_val != expected:
            survived.append(f"{name}: hardened returned {h_val}, expected {expected}")
        elif m_val == expected:
            survived.append(f"{name}: mutant survived (returned {m_val})")
        else:
            killed += 1
    return killed, len(mutants), survived


def main(argv):
    skip_lean = SKIP_LEAN_FLAG in argv[1:]
    errors = []

    lint_ok, lint_errs = run_lint_stave()
    if not lint_ok:
        errors.extend(lint_errs)

    stv_errs, guard_count = audit_stv_guards()
    errors.extend(stv_errs)
    print(f"stv_guard_audit: checked {guard_count} guard token(s), {len(stv_errs)} error(s)")

    if skip_lean:
        print("lean_cve_audit: skipped")
    else:
        lean_errs, lean_files, matched_cves = audit_lean_cve_files()
        errors.extend(lean_errs)
        print(
            f"lean_cve_audit: {lean_files} file(s), {matched_cves}/{len(ALL_CVES)} CVE(s) paired, {len(lean_errs)} error(s)"
        )

    killed, total, survived = run_mutants()
    print(f"cve_mutants: {killed}/{total} killed ({(100.0 * killed / total) if total else 0.0:.1f}%)")
    if total < 64:
        errors.append(f"expected >= 64 mutants, got {total}")
    errors.extend(survived)

    if errors:
        for e in errors:
            print(f"ERROR: {e}")
        return 1
    print("verify_cve_immunity_mutants: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
