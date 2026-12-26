import argparse
import hashlib
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tomllib
import zlib

ROOT = Path(__file__).resolve().parents[2]
SEC_TOOLS_DIR = ROOT / "tools" / "security"
DEX_TOOLS_DIR = ROOT / "tools" / "dex"

HASH_CH = chr(35)
SLASH2 = "/" + "/"
BOPEN = "/" + "*"
BCLOSE = "*" + "/"
DASHDASH = "-" + "-"
LOPEN = "/" + "-"

CHECKED_PKGS = [
    "dex/dex2ir",
    "dex/art_rt",
    "android_shim/binder_ipc",
    "android_shim/bionic_jni",
]


def load_sec_crypto():
    sys.path.insert(0, str(SEC_TOOLS_DIR))
    import verify_security_crypto_mutants as vscm
    return vscm


def load_ebnf_validator():
    sys.path.insert(0, str(DEX_TOOLS_DIR))
    import verify_dex2ir_ebnf
    return verify_dex2ir_ebnf


def find_cached_stave_archive():
    with open(ROOT / "stave-toolchain.toml", "rb") as fh:
        data = tomllib.load(fh)
    tag = data["toolchain"]["tag"]
    asset = data["archives"]["aarch64_linux"]["asset"]
    cand = Path.home() / ".cache" / "brace-os" / "stave" / tag / asset
    if cand.is_file():
        return str(cand)
    return None


def audit_hygiene():
    errors = []
    py_txt = Path(__file__).read_text(encoding="utf-8")
    for lineno, line in enumerate(py_txt.splitlines(), 1):
        if HASH_CH in line:
            errors.append(f"verify_art_aot_pipeline_mutants.py:{lineno}: forbidden hash comment")

    for pkg in CHECKED_PKGS:
        pdir = ROOT / pkg
        for stv in sorted((pdir / "src").glob("*.stv")):
            rel = stv.relative_to(ROOT).as_posix()
            txt = stv.read_text(encoding="utf-8")
            if SLASH2 in txt or BOPEN in txt or BCLOSE in txt:
                errors.append(f"{rel}: forbidden comment marker")
            if "hal.intrinsics" in txt or "intrinsics." in txt:
                errors.append(f"{rel}: forbidden hal.intrinsics")
            cleaned = re.sub(r"\bwithout\s*\([^)]*\)", "", txt)
            if re.search(r"\bunsafe\b", cleaned):
                errors.append(f"{rel}: forbidden unsafe outside kernel/hal")

    res_lint = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "lint_stave.py")] + [str(ROOT / p) for p in CHECKED_PKGS],
        capture_output=True,
        text=True,
    )
    if res_lint.returncode != 0:
        errors.append(f"lint_stave failed: {res_lint.stdout.strip()} {res_lint.stderr.strip()}")

    res_ebnf = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "dex" / "verify_dex2ir_ebnf.py")],
        capture_output=True,
        text=True,
    )
    if res_ebnf.returncode != 0:
        errors.append(f"verify_dex2ir_ebnf failed: {res_ebnf.stdout.strip()} {res_ebnf.stderr.strip()}")
    return errors


def build_dex_with_code_item(insns_u16, registers_size, ins_size):
    code_bytes = bytearray(16 + len(insns_u16) * 2)
    struct.pack_into("<HHHHII", code_bytes, 0, registers_size, ins_size, 0, 0, 0, len(insns_u16))
    for i, w in enumerate(insns_u16):
        struct.pack_into("<H", code_bytes, 16 + i * 2, w & 0xFFFF)
    data_off = 112
    map_off = (data_off + len(code_bytes) + 3) & ~3
    map_size = 16
    file_size = map_off + map_size
    buf = bytearray(file_size)
    buf[0:8] = b"dex\n035\x00"
    struct.pack_into("<I", buf, 32, file_size)
    struct.pack_into("<I", buf, 36, 112)
    struct.pack_into("<I", buf, 40, 0x12345678)
    struct.pack_into("<I", buf, 52, map_off)
    struct.pack_into("<I", buf, 104, map_off - data_off)
    struct.pack_into("<I", buf, 108, data_off)
    buf[data_off : data_off + len(code_bytes)] = code_bytes
    struct.pack_into("<I", buf, map_off, 1)
    struct.pack_into("<HHII", buf, map_off + 4, 0x1000, 0, 1, map_off)
    adler = zlib.adler32(bytes(buf[12:])) & 0xFFFFFFFF
    struct.pack_into("<I", buf, 8, adler)
    return bytes(buf)


def build_dex_no_map():
    buf = bytearray(112)
    buf[0:8] = b"dex\n035\x00"
    struct.pack_into("<I", buf, 32, 112)
    struct.pack_into("<I", buf, 36, 112)
    struct.pack_into("<I", buf, 40, 0x12345678)
    adler = zlib.adler32(bytes(buf[12:])) & 0xFFFFFFFF
    struct.pack_into("<I", buf, 8, adler)
    return bytes(buf)


def build_store_zip(entries, prefix_bytes=b""):
    lfh_parts = bytearray()
    cd_parts = bytearray()
    offsets = []
    base_off = len(prefix_bytes)
    for name_bytes, payload_bytes, method in entries:
        off = base_off + len(lfh_parts)
        offsets.append(off)
        crc = zlib.crc32(payload_bytes) & 0xFFFFFFFF
        comp_sz = len(payload_bytes)
        uncomp_sz = len(payload_bytes)
        lfh = struct.pack(
            "<IHHHHHIII",
            0x04034B50,
            20,
            0,
            method,
            0,
            0,
            crc,
            comp_sz,
            uncomp_sz,
        ) + struct.pack("<HH", len(name_bytes), 0) + name_bytes + payload_bytes
        lfh_parts.extend(lfh)
    cd_off = base_off + len(lfh_parts)
    for idx, (name_bytes, payload_bytes, method) in enumerate(entries):
        crc = zlib.crc32(payload_bytes) & 0xFFFFFFFF
        comp_sz = len(payload_bytes)
        uncomp_sz = len(payload_bytes)
        cd = struct.pack(
            "<IHHHHHHIIIHHHHHII",
            0x02014B50,
            20,
            20,
            0,
            method,
            0,
            0,
            crc,
            comp_sz,
            uncomp_sz,
            len(name_bytes),
            0,
            0,
            0,
            0,
            0,
            offsets[idx],
        ) + name_bytes
        cd_parts.extend(cd)
    cd_sz = len(cd_parts)
    n_ent = len(entries)
    eocd = struct.pack(
        "<IHHHHIIH",
        0x06054B50,
        0,
        0,
        n_ent,
        n_ent,
        cd_sz,
        cd_off,
        0,
    )
    return bytes(prefix_bytes) + bytes(lfh_parts) + bytes(cd_parts) + eocd


def py_bundle_digest(app_id, version_code, manifest, dex_payload, elf_payload):
    h = hashlib.sha384()
    h.update(b"BRBND001")
    h.update(app_id.to_bytes(4, "little"))
    h.update(version_code.to_bytes(8, "little"))
    h.update(len(manifest).to_bytes(8, "little"))
    h.update(manifest)
    h.update(len(dex_payload).to_bytes(8, "little"))
    h.update(dex_payload)
    h.update(len(elf_payload).to_bytes(8, "little"))
    h.update(elf_payload)
    return h.digest()


def build_packed_bundle(seed, app_id, version_code, manifest, dex_zip, elf_stub):
    vscm = load_sec_crypto()
    digest = py_bundle_digest(app_id, version_code, manifest, dex_zip, elf_stub)
    pk, sig = vscm.py_ml_dsa_87_keygen_sign(seed, digest)
    raw = bytearray()
    raw.extend((0x31444E4244455242).to_bytes(8, "little"))
    raw.extend((0x42525051).to_bytes(4, "little"))
    raw.extend(pk)
    raw.extend(sig)
    raw.extend(app_id.to_bytes(4, "little"))
    raw.extend(version_code.to_bytes(8, "little"))
    raw.extend(len(manifest).to_bytes(8, "little"))
    raw.extend(len(dex_zip).to_bytes(8, "little"))
    raw.extend(len(elf_stub).to_bytes(8, "little"))
    raw.extend(manifest)
    raw.extend(dex_zip)
    raw.extend(elf_stub)
    return bytes(raw)


def u16_arr_lit(vals):
    return "[" + ", ".join(f"0x{v:04X}u16" for v in vals) + "]"


def stave_bytes_lit(bs):
    return "b\"" + "".join(f"\\x{b:02x}" for b in bs) + "\""


def build_test_vectors():
    m_loop = [
        0x0012,
        0x0112,
        0x3135, 0x000D,
        0x02DA, 0x0701,
        0x0097, 0x0200,
        0x02E2, 0x0200,
        0x0090, 0x0200,
        0x01D8, 0x0101,
        0xF428,
        0x000F,
    ]
    m_div = [
        0x0093, 0x0201,
        0x0194, 0x0201,
        0x0090, 0x0100,
        0x000F,
    ]
    m_sw = [
        0x012B, 0x000F, 0x0000,
        0x0013, 0xFFFF,
        0x000F,
        0x0013, 0x0064,
        0x000F,
        0x0013, 0x00C8,
        0x000F,
        0x0013, 0x012C,
        0x000F,
        0x0100, 0x0003,
        0x000A, 0x0000,
        0x0006, 0x0000,
        0x0009, 0x0000,
        0x000C, 0x0000,
    ]
    m_arr = [
        0x0012,
        0x044B, 0x0302,
        0x0144, 0x0302,
        0x0190, 0x0401,
        0x0159, 0x0003,
        0x0152, 0x0003,
        0x010F,
    ]
    m_canvas = [
        0x0014, 0x2233, 0xFF11,
        0x1071, 0x1001, 0x0000,
        0x5571, 0x1002, 0x4321,
        0x5071, 0x1003, 0x4321,
        0x5571, 0x1004, 0x4321,
        0x1012,
        0x000F,
    ]
    m_aget_wrap = [0x0044, 0x0100, 0x000F]
    m_sw_wrap = [
        0x002B, 0x0009, 0x0000,
        0x0013, 0xFFFF,
        0x000F,
        0x0013, 0x0064,
        0x000F,
        0x0100, 0x0002,
        0xFFFF, 0x7FFF,
        0x0006, 0x0000,
        0x0006, 0x0000,
    ]
    m_bad_sw_ident = [
        0x002B, 0x0006, 0x0000,
        0x0013, 0xFFFF,
        0x000F,
        0x9999, 0x0001,
        0x0000, 0x0000,
        0x0003, 0x0000,
        0x0000, 0x0000,
    ]
    m_gfx_ret = [0x1071, 0x1001, 0x0000, 0x000A, 0x000F]

    valid_dex = build_dex_with_code_item(m_loop, 4, 1)
    valid_dex_v2 = build_dex_with_code_item(m_div, 3, 2)
    no_map_dex = build_dex_no_map()
    good_zip = build_store_zip([(b"classes.dex", valid_dex, 0)])
    good_zip_v2 = build_store_zip([(b"classes.dex", valid_dex_v2, 0)])
    janus_zip = build_store_zip([(b"classes.dex", valid_dex, 0)], prefix_bytes=valid_dex)
    trailing_zip = good_zip + b"\x00\x01\x02\x03"
    deflate_zip = build_store_zip([(b"classes.dex", valid_dex, 8)])
    no_map_zip = build_store_zip([(b"classes.dex", no_map_dex, 0)])

    eocd_comment = b"\x50\x4b\x05\x06\xff\xff"
    eocd_comment_zip = bytearray(good_zip)
    struct.pack_into("<H", eocd_comment_zip, len(good_zip) - 2, len(eocd_comment))
    eocd_comment_zip.extend(eocd_comment)
    eocd_comment_zip = bytes(eocd_comment_zip)

    entry_bytes_len = len(good_zip) - 22 - (46 + len(b"classes.dex"))
    cd_start_orig = entry_bytes_len
    cd_orig = good_zip[cd_start_orig : len(good_zip) - 22]
    sig_pairs = b"\x00" * 16
    sig_sz = len(sig_pairs) + 24
    sig_blk = sig_sz.to_bytes(8, "little") + sig_pairs + sig_sz.to_bytes(8, "little") + b"APK Sig Block 42"
    new_cd_off = entry_bytes_len + len(sig_blk)
    apk_sig_eocd = struct.pack("<IHHHHIIH", 0x06054B50, 0, 0, 1, 1, len(cd_orig), new_cd_off, 0)
    apk_sig_zip = good_zip[:entry_bytes_len] + sig_blk + cd_orig + apk_sig_eocd

    mismatch_zip = bytearray(good_zip)
    mismatch_zip[18:22] = (len(valid_dex) - 1).to_bytes(4, "little")

    bad_dex = bytearray(valid_dex)
    bad_dex[10] ^= 0x55
    bad_dex_zip = build_store_zip([(b"classes.dex", bytes(bad_dex), 0)])

    vscm = load_sec_crypto()
    pub_seed = bytes(range(10, 42))
    dev_seed = bytes(range(60, 92))
    dev_pk, _ = vscm.py_ml_dsa_87_keygen_sign(dev_seed, b"dev-init")

    manifest = b"pkg=com.brace.dexcanvas;ver=1"
    elf_stub = b"\x7fELF\x02\x01\x01\x00"
    bundle_good = build_packed_bundle(pub_seed, 701, 1, manifest, good_zip, elf_stub)
    bundle_v2 = build_packed_bundle(pub_seed, 701, 2, b"pkg=com.brace.dexcanvas;ver=2", good_zip_v2, elf_stub)
    bundle_702 = build_packed_bundle(pub_seed, 702, 1, b"pkg=com.brace.other;ver=1", good_zip, elf_stub)

    return {
        "good_zip": good_zip,
        "good_zip_v2": good_zip_v2,
        "janus_zip": janus_zip,
        "trailing_zip": trailing_zip,
        "deflate_zip": deflate_zip,
        "no_map_zip": no_map_zip,
        "eocd_comment_zip": eocd_comment_zip,
        "apk_sig_zip": apk_sig_zip,
        "mismatch_zip": bytes(mismatch_zip),
        "bad_dex_zip": bad_dex_zip,
        "dev_seed": dev_seed,
        "dev_pk": dev_pk,
        "bundle_good": bundle_good,
        "bundle_v2": bundle_v2,
        "bundle_702": bundle_702,
        "m_loop": m_loop,
        "m_div": m_div,
        "m_sw": m_sw,
        "m_arr": m_arr,
        "m_canvas": m_canvas,
        "m_aget_wrap": m_aget_wrap,
        "m_sw_wrap": m_sw_wrap,
        "m_bad_sw_ident": m_bad_sw_ident,
        "m_gfx_ret": m_gfx_ret,
    }


def make_stave_driver(vec, seal_sig_bytes, seal_sig_v1_stale_bytes=None, seal_sig_v2_bytes=None):
    m_loop_lit = u16_arr_lit(vec["m_loop"])
    m_div_lit = u16_arr_lit(vec["m_div"])
    m_sw_lit = u16_arr_lit(vec["m_sw"])
    m_arr_lit = u16_arr_lit(vec["m_arr"])
    m_canvas_lit = u16_arr_lit(vec["m_canvas"])
    m_aget_wrap_lit = u16_arr_lit(vec["m_aget_wrap"])
    m_sw_wrap_lit = u16_arr_lit(vec["m_sw_wrap"])
    m_bad_sw_ident_lit = u16_arr_lit(vec["m_bad_sw_ident"])
    m_gfx_ret_lit = u16_arr_lit(vec["m_gfx_ret"])
    dev_pk_lit = stave_bytes_lit(vec["dev_pk"])
    seal_sig_lit = stave_bytes_lit(seal_sig_bytes)
    seal_sig_v1_lit = stave_bytes_lit(seal_sig_v1_stale_bytes if seal_sig_v1_stale_bytes is not None else bytes(4627))
    seal_sig_v2_lit = stave_bytes_lit(seal_sig_v2_bytes if seal_sig_v2_bytes is not None else bytes(4627))

    lines = [
        "import art_rt;",
        "import art_rt.aot_pipeline;",
        "import art_rt.canvas_shim;",
        "import binder_ipc;",
        "import bionic_jni;",
        "import brace_shell;",
        "import brace_shell.compositor_blit;",
        "import brace_shell.wl_shm;",
        "import dex2ir;",
        "import dex2ir.dex_lower;",
        "import dex2ir.zip_dex;",
        "import dex_verify;",
        "import gfx2d;",
        "import ir2a64;",
        "import ir2a64.a64_enc;",
        "import ir2a64.elf64;",
        "import local_pkg_perm;",
        "import ramfb;",
        "import std.io;",
        "",
        "fn emit_ir_and_elf(",
        "    insns: &[u16],",
        "    regs_sz: u16,",
        "    ins_sz: u16,",
        "    abi: u8,",
        "    ir_path: &str,",
        "    elf_path: &str,",
        "    code: &mut a64_enc.CodeBuf,",
        "    elf: &mut elf64.ElfBuf,",
        ") -> Result<u32, i32> {",
        "    let mut ir_buf = dex2ir.new_ir_buf();",
        "    match dex2ir.lower_dex_method_to_ir(insns, regs_sz, ins_sz, abi, false, &mut ir_buf) {",
        "        Result.Ok(()) => {}",
        "        Result.Err(_) => { return Result.Err(1i32); }",
        "    }",
        "    let Result.Ok(ir_s) = dex2ir.finalize_ir(&ir_buf) else { return Result.Err(2i32); };",
        "    let _ = io.write_file(ir_path, ir_s);",
        "    match ir2a64.compile_dex2ir_buf_to_elf64(&ir_buf, false, ir2a64.DEFAULT_AOT_BASE_VADDR, code, elf) {",
        "        Result.Ok(rep) => {",
        "            let _ = io.write_file(elf_path, &elf.bytes[0usize..elf.len]);",
        "            return Result.Ok(rep.entry_word_off);",
        "        }",
        "        Result.Err(_) => { return Result.Err(3i32); }",
        "    }",
        "}",
        "",
        "fn run_interp_probes() -> Result<(i32, i32, i32, i32, i32, i32, i32, i32), i32> {",
        "    let d_real: [dex2ir.DexInsn; 6] = [",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_ADD_I32, dst: 2u8, src_a: 0u8, src_b: 1u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_CONST_I32, dst: 3u8, src_a: 0u8, src_b: 0u8, imm: 3i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_MUL_I32, dst: 2u8, src_a: 2u8, src_b: 3u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_DIV_I32, dst: 4u8, src_a: 2u8, src_b: 1u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_REM_I32, dst: 5u8, src_a: 2u8, src_b: 0u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_RETURN, dst: 0u8, src_a: 5u8, src_b: 0u8, imm: 0i32 },",
        "    ];",
        "    let r_a: [i32; 2] = [7i32, 3i32];",
        "    let Result.Ok(o_d0) = dex2ir.interp_dex_method(&d_real, &r_a, 100u32) else { return Result.Err(10i32); };",
        "    let r_b: [i32; 2] = [0i32, 3i32];",
        "    let Result.Ok(o_d1) = dex2ir.interp_dex_method(&d_real, &r_b, 100u32) else { return Result.Err(11i32); };",
        "    let m_loop = " + m_loop_lit + ";",
        "    let m_div = " + m_div_lit + ";",
        "    let m_sw = " + m_sw_lit + ";",
        "    let m_arr = " + m_arr_lit + ";",
        "    let mut hmem: [i32; 8] = [10i32, 20i32, 30i32, 40i32, 50i32, 60i32, 70i32, 80i32];",
        "    let mut clog = dex_lower.new_canvas_cmd_log();",
        "    let args_l: [i32; 1] = [9i32];",
        "    let Result.Ok(o_l) = dex_lower.interp_dex_bytecode(&m_loop, 4u16, 1u16, &args_l, &mut hmem, &mut clog, 500u32) else { return Result.Err(12i32); };",
        "    let args_div: [i32; 2] = [-2147483648i32, -1i32];",
        "    let Result.Ok(o_dv) = dex_lower.interp_dex_bytecode(&m_div, 3u16, 2u16, &args_div, &mut hmem, &mut clog, 100u32) else { return Result.Err(13i32); };",
        "    let args_sw: [i32; 1] = [12i32];",
        "    let Result.Ok(o_sw) = dex_lower.interp_dex_bytecode(&m_sw, 2u16, 1u16, &args_sw, &mut hmem, &mut clog, 100u32) else { return Result.Err(14i32); };",
        "    let args_arr: [i32; 3] = [0i32, 2i32, 99i32];",
        "    let Result.Ok(o_arr) = dex_lower.interp_dex_bytecode(&m_arr, 5u16, 3u16, &args_arr, &mut hmem, &mut clog, 100u32) else { return Result.Err(15i32); };",
        "    let args_oob: [i32; 3] = [0i32, 19i32, 55i32];",
        "    let Result.Ok(o_oob) = dex_lower.interp_dex_bytecode(&m_arr, 5u16, 3u16, &args_oob, &mut hmem, &mut clog, 100u32) else { return Result.Err(16i32); };",
        "    return Result.Ok((o_d0.value, o_d1.value, o_l.value, o_dv.value, o_sw.value, o_arr.value, o_oob.value, o_d0.exc as% i32));",
        "}",
        "",
        "fn err_code(err: aot_pipeline.AotPipelineError) -> i32 {",
        "    match err {",
        "        aot_pipeline.AotPipelineError.ZipExtractFailed => { return 101i32; }",
        "        aot_pipeline.AotPipelineError.DexVerifyFailed => { return 102i32; }",
        "        aot_pipeline.AotPipelineError.DexLowerFailed => { return 103i32; }",
        "        aot_pipeline.AotPipelineError.Ir2A64CompileFailed => { return 104i32; }",
        "        aot_pipeline.AotPipelineError.InvalidElfLayout => { return 105i32; }",
        "        aot_pipeline.AotPipelineError.WxViolation => { return 106i32; }",
        "        aot_pipeline.AotPipelineError.QuarantineFailed => { return 107i32; }",
        "        _ => { return 108i32; }",
        "    }",
        "}",
        "",
        "fn to_2592(s: &[u8]) -> [u8; 2592] {",
        "    let mut out: [u8; 2592] = [0u8; 2592];",
        "    let mut i: usize = 0usize;",
        "    while i < 2592usize {",
        "        out[i] = s[i];",
        "        i = i + 1usize;",
        "    }",
        "    return out;",
        "}",
        "",
        "fn to_4627(s: &[u8]) -> [u8; 4627] {",
        "    let mut out: [u8; 4627] = [0u8; 4627];",
        "    let mut i: usize = 0usize;",
        "    while i < 4627usize {",
        "        out[i] = s[i];",
        "        i = i + 1usize;",
        "    }",
        "    return out;",
        "}",
        "",
        "fn main() -> i32 {",
        "    let Result.Ok((v_d0, v_d1, v_l, v_dv, v_sw, v_arr, v_oob, _)) = run_interp_probes() else { return 20i32; };",
        "    let d_insns: [dex2ir.DexInsn; 6] = [",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_ADD_I32, dst: 2u8, src_a: 0u8, src_b: 1u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_CONST_I32, dst: 3u8, src_a: 0u8, src_b: 0u8, imm: 3i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_MUL_I32, dst: 2u8, src_a: 2u8, src_b: 3u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_DIV_I32, dst: 4u8, src_a: 2u8, src_b: 1u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_REM_I32, dst: 5u8, src_a: 2u8, src_b: 0u8, imm: 0i32 },",
        "        dex2ir.DexInsn.{ opcode: dex2ir.OP_RETURN, dst: 0u8, src_a: 5u8, src_b: 0u8, imm: 0i32 },",
        "    ];",
        "    let mut ir_d = dex2ir.new_ir_buf();",
        "    if dex2ir.lower_dex_insns_to_ir(&d_insns, 6u16, 2u16, &mut ir_d).is_err() { return 21i32; }",
        "    let Result.Ok(ir_ds) = dex2ir.finalize_ir(&ir_d) else { return 22i32; };",
        "    let _ = io.write_file(\"OUT_DIR/d_insns.ir\", ir_ds);",
        "    let mut code = a64_enc.new_code_buf();",
        "    let mut elf = elf64.new_elf_buf();",
        "    let Result.Ok(rep_d) = ir2a64.compile_dex2ir_buf_to_elf64(&ir_d, false, ir2a64.DEFAULT_AOT_BASE_VADDR, &mut code, &mut elf) else { return 23i32; };",
        "    let _ = io.write_file(\"OUT_DIR/d_insns.elf\", &elf.bytes[0usize..elf.len]);",
        "",
        "    let m_loop = " + m_loop_lit + ";",
        "    let m_div = " + m_div_lit + ";",
        "    let m_sw = " + m_sw_lit + ";",
        "    let m_arr = " + m_arr_lit + ";",
        "    let m_canvas = " + m_canvas_lit + ";",
        "    let Result.Ok(w_loop) = emit_ir_and_elf(&m_loop, 4u16, 1u16, dex_lower.ABI_PURE_I32, \"OUT_DIR/loop.ir\", \"OUT_DIR/loop.elf\", &mut code, &mut elf) else { return 24i32; };",
        "    let Result.Ok(w_div) = emit_ir_and_elf(&m_div, 3u16, 2u16, dex_lower.ABI_PURE_I32, \"OUT_DIR/div.ir\", \"OUT_DIR/div.elf\", &mut code, &mut elf) else { return 25i32; };",
        "    let Result.Ok(w_sw) = emit_ir_and_elf(&m_sw, 2u16, 1u16, dex_lower.ABI_PURE_I32, \"OUT_DIR/sw.ir\", \"OUT_DIR/sw.elf\", &mut code, &mut elf) else { return 26i32; };",
        "    let Result.Ok(w_arr) = emit_ir_and_elf(&m_arr, 5u16, 3u16, dex_lower.ABI_ARRAY_I32, \"OUT_DIR/arr.ir\", \"OUT_DIR/arr.elf\", &mut code, &mut elf) else { return 27i32; };",
        "",
        "    let Result.Ok(zip_good) = io.read_file(\"OUT_DIR/good.zip\") else { return 28i32; };",
        "    let Result.Ok(zip_janus) = io.read_file(\"OUT_DIR/janus.zip\") else { return 29i32; };",
        "    let Result.Ok(zip_trail) = io.read_file(\"OUT_DIR/trailing.zip\") else { return 30i32; };",
        "    let Result.Ok(zip_deflate) = io.read_file(\"OUT_DIR/deflate.zip\") else { return 31i32; };",
        "    let Result.Ok(zip_mismatch) = io.read_file(\"OUT_DIR/mismatch.zip\") else { return 32i32; };",
        "    let Result.Ok(zip_baddex) = io.read_file(\"OUT_DIR/baddex.zip\") else { return 33i32; };",
        "    let Result.Ok(zip_nomap) = io.read_file(\"OUT_DIR/nomap.zip\") else { return 33i32; };",
        "    let Result.Ok(zip_eocd_c) = io.read_file(\"OUT_DIR/eocd_comment.zip\") else { return 33i32; };",
        "    let Result.Ok(zip_apksig) = io.read_file(\"OUT_DIR/apk_sig.zip\") else { return 33i32; };",
        "    let Result.Ok(bundle_good) = io.read_file(\"OUT_DIR/bundle.bin\") else { return 34i32; };",
        "",
        "    if dex2ir.extract_classes_dex_slice(zip_good.as_slice()).is_err() { return 91i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_eocd_c.as_slice()).is_err() { return 92i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_apksig.as_slice()).is_err() { return 93i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_janus.as_slice()).is_ok() { return 35i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_trail.as_slice()).is_ok() { return 36i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_deflate.as_slice()).is_ok() { return 37i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_mismatch.as_slice()).is_ok() { return 38i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_baddex.as_slice()).is_ok() { return 39i32; }",
        "    if dex2ir.extract_classes_dex_slice(zip_nomap.as_slice()).is_ok() { return 94i32; }",
        "    if dex_verify.validate_code_item(dex_verify.CodeItem.{ registers_size: 65u16, ins_size: 0u16, outs_size: 0u16, tries_size: 0u16, debug_info_off: 0u32, insns_size: 1u32 }, 1u32, 112u64).is_ok() { return 40i32; }",
        "    let dv_uninit_br: [u16; 4] = [0x0038u16, 0x0003u16, 0x1012u16, 0x000Fu16];",
        "    if dex_verify.validate_code_stream(&dv_uninit_br, 2u16, 1u16, 0usize, Option.None).is_ok() { return 95i32; }",
        "    let dv_obj_ret: [u16; 2] = [0x0012u16, 0x0011u16];",
        "    if dex_verify.validate_code_stream(&dv_obj_ret, 1u16, 0u16, 0usize, Option.None).is_ok() { return 96i32; }",
        "    let dv_oob_goto32: [u16; 3] = [0x002Au16, 0x0050u16, 0x0000u16];",
        "    if dex_verify.validate_code_stream(&dv_oob_goto32, 1u16, 0u16, 0usize, Option.None).is_ok() { return 97i32; }",
        "    let dv_move_exc: [u16; 3] = [0x0000u16, 0x000Du16, 0x0011u16];",
        "    if dex_verify.validate_code_stream(&dv_move_exc, 1u16, 0u16, 0usize, Option.None).is_ok() { return 98i32; }",
        "    let dv_lit8_ok: [u16; 3] = [0x00D8u16, 0x7F00u16, 0x000Fu16];",
        "    if dex_verify.validate_code_stream(&dv_lit8_ok, 1u16, 1u16, 0usize, Option.None).is_err() { return 99i32; }",
        "    let mut ir_empty_void = dex2ir.new_ir_buf();",
        "    let m_empty_void: [u16; 1] = [0x000Eu16];",
        "    if dex2ir.lower_dex_method_to_ir(&m_empty_void, 0u16, 0u16, dex_lower.ABI_PURE_I32, true, &mut ir_empty_void).is_err() { return 100i32; }",
        "    let Result.Ok(empty_void_s) = dex2ir.finalize_ir(&ir_empty_void) else { return 101i32; };",
        "    let _ = io.write_file(\"OUT_DIR/empty_void.ir\", empty_void_s);",
        "    let mut ir_arr8 = dex2ir.new_ir_buf();",
        "    if dex2ir.lower_dex_method_to_ir(&m_empty_void, 8u16, 8u16, dex_lower.ABI_ARRAY_I32, false, &mut ir_arr8).is_ok() { return 102i32; }",
        "    let m_sw_chunk: [u16; 27] = [0x002Bu16, 0x0007u16, 0x0000u16, 0x0013u16, 0x0001u16, 0x000Fu16, 0xFA28u16, 0x0100u16, 0x0008u16, 0x0000u16, 0x0000u16, 0x0003u16, 0x0000u16, 0x0003u16, 0x0000u16, 0x0003u16, 0x0000u16, 0x0003u16, 0x0000u16, 0x0003u16, 0x0000u16, 0x0003u16, 0x0000u16, 0x0003u16, 0x0000u16, 0x0006u16, 0x0000u16];",
        "    let mut ir_swc = dex2ir.new_ir_buf();",
        "    if dex2ir.lower_dex_method_to_ir(&m_sw_chunk, 1u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut ir_swc).is_err() { return 103i32; }",
        "    let Result.Ok(swc_s) = dex2ir.finalize_ir(&ir_swc) else { return 104i32; };",
        "    let _ = io.write_file(\"OUT_DIR/sw_chunk.ir\", swc_s);",
        "    let m_xblk_res: [u16; 7] = [0x0038u16, 0x0005u16, 0x1071u16, 0x1001u16, 0x0000u16, 0x000Au16, 0x000Fu16];",
        "    let mut ir_xres = dex2ir.new_ir_buf();",
        "    if dex2ir.lower_dex_method_to_ir(&m_xblk_res, 1u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut ir_xres).is_err() { return 105i32; }",
        "    let m_interior_jmp: [u16; 3] = [0x0013u16, 0x0001u16, 0xFF28u16];",
        "    let mut ir_intj = dex2ir.new_ir_buf();",
        "    if dex2ir.lower_dex_method_to_ir(&m_interior_jmp, 1u16, 0u16, dex_lower.ABI_PURE_I32, false, &mut ir_intj).is_ok() { return 106i32; }",
        "",
        "    let dev_pk: [u8; 2592] = to_2592(" + dev_pk_lit + ");",
        "    let mut qtab = local_pkg_perm.empty_quarantine_table();",
        "    if local_pkg_perm.pkg_quarantine_table_init(&mut qtab, &dev_pk).is_err() { return 41i32; }",
        "    let mut reg = local_pkg_perm.empty_app_registry();",
        "    let mut perms = local_pkg_perm.empty_perm_table();",
        "    let mut pickers = local_pkg_perm.empty_picker_table();",
        "",
        "    if aot_pipeline.aot_quarantine_begin_and_compile_packed(&mut qtab, &reg, 701u32, 1u64, bundle_good.as_slice(), false, 1000u64, &m_div, 3u16, 2u16, dex_lower.ABI_PURE_I32, false, &mut code, &mut elf).is_ok() { return 107i32; }",
        "    let prep_res = aot_pipeline.aot_quarantine_begin_and_compile_packed(",
        "        &mut qtab, &reg, 701u32, 1u64, bundle_good.as_slice(), false, 1000u64,",
        "        &m_loop, 4u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut code, &mut elf",
        "    );",
        "    let mut ec: i32 = 0i32;",
        "    match prep_res {",
        "        Result.Ok(_) => {}",
        "        Result.Err(e) => { ec = err_code(e); }",
        "    }",
        "    if ec != 0i32 { return ec; }",
        "    let Result.Ok(prep) = prep_res else { return 42i32; };",
        "    let mut prot_flags: [u32; 8] = [0u32; 8];",
        "    let mut pfi: usize = 0usize;",
        "    while pfi < prep.pt_load_count {",
        "        prot_flags[pfi] = local_pkg_perm.pkg_elf_pflags_to_prot(prep.pt_load_flags[pfi]);",
        "        pfi = pfi + 1usize;",
        "    }",
        "    let Result.Ok(tr) = local_pkg_perm.pkg_aot_seal_transcript_sha384(&qtab, prep.quarantine_slot, &prep.aot_digest, &prot_flags[0usize..prep.pt_load_count]) else { return 43i32; };",
        "    let _ = io.write_file(\"OUT_DIR/transcript.bin\", &tr);",
        "    if MODE_PRINT_TRANSCRIPT == 1i32 {",
        "        return 0i32;",
        "    }",
        "    if aot_pipeline.aot_verify_sealed_elf_before_exec(&qtab, &reg, 701u32, prep.quarantine_slot, &elf.bytes[0usize..elf.len]).is_ok() { return 44i32; }",
        "",
        "    let mut ws = brace_shell.shell_init(64u32, 64u32, 256u32);",
        "    if brace_shell.register_domain(&mut ws, 50u32, 1u64, 1u32).is_err() { return 45i32; }",
        "    if brace_shell.register_domain(&mut ws, 51u32, 2u64, 1u32).is_err() { return 46i32; }",
        "    if brace_shell.register_app_surface(&mut ws, 10u32, 50u32, 4u32, 4u32, 32u32, 32u32, 128u32, brace_shell.Z_APP_SURFACE, true, 101u64).is_err() { return 47i32; }",
        "    if brace_shell.register_app_surface(&mut ws, 11u32, 51u32, 4u32, 4u32, 32u32, 32u32, 128u32, brace_shell.Z_APP_POPOVER, true, 102u64).is_err() { return 48i32; }",
        "    let seal_sig: [u8; 4627] = to_4627(" + seal_sig_lit + ");",
        "    if aot_pipeline.aot_seal_and_commit_install(&mut qtab, &mut reg, &mut perms, &mut pickers, &ws, 50u32, 10u32, false, &prep, &dev_pk, &seal_sig, 3000u64).is_ok() { return 49i32; }",
        "    let Option.Some(q_occ) = local_pkg_perm.quarantine_table_entry(&qtab, prep.quarantine_slot) else { return 108i32; };",
        "    if local_pkg_perm.quarantine_entry_sealed(&q_occ) { return 109i32; }",
        "    if brace_shell.destroy_surface(&mut ws, 51u32, 11u32).is_err() { return 50i32; }",
        "    if aot_pipeline.aot_seal_and_commit_install(&mut qtab, &mut reg, &mut perms, &mut pickers, &ws, 50u32, 10u32, false, &prep, &dev_pk, &seal_sig, 2499u64).is_ok() { return 51i32; }",
        "    if aot_pipeline.aot_seal_and_commit_install(&mut qtab, &mut reg, &mut perms, &mut pickers, &ws, 50u32, 10u32, false, &prep, &dev_pk, &seal_sig, 2500u64).is_err() { return 52i32; }",
        "",
        "    if aot_pipeline.aot_verify_sealed_elf_before_exec(&qtab, &reg, 701u32, prep.quarantine_slot, &elf.bytes[0usize..elf.len]).is_err() { return 53i32; }",
        "    elf.bytes[4104usize] = elf.bytes[4104usize] ^ 0x01u8;",
        "    if aot_pipeline.aot_verify_sealed_elf_before_exec(&qtab, &reg, 701u32, prep.quarantine_slot, &elf.bytes[0usize..elf.len]).is_ok() { return 54i32; }",
        "",
        "    let mut heap = art_rt.empty_managed_heap();",
        "    art_rt.heap_init(&mut heap);",
        "    let mut thr = art_rt.art_thread_init(1u32);",
        "    let Result.Ok(h_obj) = art_rt.alloc_obj(&mut heap, 7u32, false) else { return 55i32; };",
        "    let Result.Ok(h_dead) = art_rt.alloc_obj(&mut heap, 8u32, false) else { return 56i32; };",
        "    let mut jenv = bionic_jni.jni_env_init(1u64, 99u64);",
        "    if bionic_jni.jni_env_push_local_frame(&mut jenv).is_err() { return 57i32; }",
        "    let Result.Ok(jref_dead) = bionic_jni.jni_env_new_local_ref(&mut jenv, &heap, h_dead) else { return 58i32; };",
        "    let roots: [u64; 1] = [h_obj];",
        "    art_rt.art_arm_thread_safepoint(&mut thr, &mut heap);",
        "    let reclaimed = art_rt.art_poll_safepoint_thread(&mut thr, &mut heap, &roots);",
        "    if reclaimed != 1u32 || art_rt.deref_slot(&heap, h_dead).is_ok() { return 59i32; }",
        "    if bionic_jni.jni_env_resolve_obj(&jenv, &heap, jref_dead).is_ok() { return 60i32; }",
        "    let Result.Ok(jref_live) = bionic_jni.jni_env_new_local_ref(&mut jenv, &heap, h_obj) else { return 61i32; };",
        "    if bionic_jni.jni_env_resolve_obj(&jenv, &heap, jref_live).is_err() { return 62i32; }",
        "    let Result.Ok(b_self) = bionic_jni.route_bionic_stub_by_name(&mut jenv, &mut heap, b\"pthread_self\", 0u64, 0u64, 0u64) else { return 63i32; };",
        "    if b_self != 99u64 { return 64i32; }",
        "    let Result.Ok(b_mal) = bionic_jni.dispatch_bionic_stub(&mut jenv, &mut heap, bionic_jni.BIONIC_STUB_MALLOC, 8u64, 0u64, 0u64) else { return 65i32; };",
        "    if art_rt.deref_slot(&heap, b_mal).is_err() { return 66i32; }",
        "    if bionic_jni.dispatch_bionic_stub(&mut jenv, &mut heap, bionic_jni.BIONIC_STUB_MEMSET, 0u64, 0x41u64, 5u64).is_err() { return 67i32; }",
        "    let Result.Ok(b_len) = bionic_jni.dispatch_bionic_stub(&mut jenv, &mut heap, bionic_jni.BIONIC_STUB_STRLEN, 0u64, 0u64, 0u64) else { return 68i32; };",
        "    if b_len != 5u64 { return 69i32; }",
        "    if bionic_jni.dispatch_bionic_stub(&mut jenv, &mut heap, bionic_jni.BIONIC_STUB_ABORT, 0u64, 0u64, 0u64).is_err() || !bionic_jni.jni_env_aborted(&jenv) { return 70i32; }",
        "    if bionic_jni.dispatch_bionic_stub(&mut jenv, &mut heap, bionic_jni.BIONIC_STUB_PTHREAD_SELF, 0u64, 0u64, 0u64).is_ok() { return 110i32; }",
        "    if bionic_jni.jni_env_new_local_ref(&mut jenv, &heap, h_obj).is_ok() { return 111i32; }",
        "    let mut jenv_p = bionic_jni.jni_env_init(2u64, 99u64);",
        "    let Result.Ok(dls_ptr) = bionic_jni.dispatch_bionic_stub(&mut jenv_p, &mut heap, bionic_jni.BIONIC_STUB_DLSYM, 0u64, 0u64, 0u64) else { return 112i32; };",
        "    if dls_ptr != 0u64 || bionic_jni.jni_env_last_errno(&jenv_p) != 38i32 { return 112i32; }",
        "    let mut mi: u32 = 0u32;",
        "    while mi < 40u32 {",
        "        let Result.Ok(m_h) = bionic_jni.dispatch_bionic_stub(&mut jenv_p, &mut heap, bionic_jni.BIONIC_STUB_MALLOC, 4u64, 0u64, 0u64) else { return 113i32; };",
        "        if bionic_jni.dispatch_bionic_stub(&mut jenv_p, &mut heap, bionic_jni.BIONIC_STUB_FREE, m_h, 0u64, 0u64).is_err() { return 114i32; }",
        "        if mi == 0u32 && bionic_jni.dispatch_bionic_stub(&mut jenv_p, &mut heap, bionic_jni.BIONIC_STUB_FREE, m_h, 0u64, 0u64).is_ok() { return 115i32; }",
        "        mi = mi + 1u32;",
        "    }",
        "    let mut arr_words: [i32; 8] = [0i32; 8];",
        "    let mut arr_used: usize = 0usize;",
        "    let Result.Ok(h_arr) = art_rt.alloc_managed_i32_array(&mut heap, 1u32, 4u32, &mut arr_words, &mut arr_used) else { return 116i32; };",
        "    if art_rt.write_scalar_field(&mut heap, h_arr, 99i64).is_ok() { return 117i32; }",
        "    if bionic_jni.jni_env_new_local_ref(&mut jenv_p, &heap, 0x1234_5678u64).is_ok() { return 118i32; }",
        "",
        "    let Result.Ok(lease_id) = local_pkg_perm.grant_scoped_perm_unquarantined(&mut perms, &reg, &qtab, 701u32, local_pkg_perm.PERM_LOCAL_NET, local_pkg_perm.GRANT_WHILE_IN_USE, local_pkg_perm.APP_STATE_FOREGROUND) else { return 71i32; };",
        "    let Result.Ok(p_cap) = local_pkg_perm.mint_picker_cap_unquarantined(&mut pickers, &reg, &qtab, 701u32, 4242u64) else { return 72i32; };",
        "    let Result.Ok(p_cap_wx) = local_pkg_perm.mint_picker_cap_unquarantined(&mut pickers, &reg, &qtab, 701u32, 4243u64) else { return 72i32; };",
        "    let mut router = binder_ipc.binder_router_init();",
        "    if binder_ipc.bind_domain_app(&mut router, 0u32, 50u32, 701u32).is_err() { return 141i32; }",
        "    let Result.Ok(svc_ep) = binder_ipc.register_service(&mut router, 0u32, 1u32, 50u32, 0x1122_3344u64) else { return 73i32; };",
        "    if binder_ipc.register_picker_cap_for_binder(&mut router, &pickers, &reg, 50u32, 50u32, 701u32, p_cap, 4242u64).is_ok() { return 74i32; }",
        "    let Result.Ok(cap_ep) = binder_ipc.register_picker_cap_for_binder(&mut router, &pickers, &reg, 0u32, 50u32, 701u32, p_cap, 4242u64) else { return 75i32; };",
        "    let Result.Ok(cap_ep_wx) = binder_ipc.register_picker_cap_for_binder(&mut router, &pickers, &reg, 0u32, 50u32, 701u32, p_cap_wx, 4243u64) else { return 75i32; };",
        "    let mut p_cids: [u64; 16] = [0u64; 16];",
        "    let mut p_ceps: [u64; 16] = [0u64; 16];",
        "    p_cids[0] = local_pkg_perm.picker_cap_id(&p_cap);",
        "    p_ceps[0] = cap_ep;",
        "    let parcel_ok = binder_ipc.BinderParcelMeta.{",
        "        sender_domain: 50u32, target_handle: 1u32, target_epoch: svc_ep, tx_code: 9u32,",
        "        payload_len: 128usize, cap_count: 1usize, cap_ids: p_cids, cap_epochs: p_ceps,",
        "        is_ashmem: true, prot_flags: binder_ipc.PROT_READ,",
        "    };",
        "    let pcaps: [local_pkg_perm.PickerFileCap; 1] = [p_cap];",
        "    if binder_ipc.transact_parcel(&mut router, 50u32, parcel_ok).is_ok() { return 142i32; }",
        "    if binder_ipc.transact_parcel_scoped(&mut router, &reg, &mut perms, &pickers, 51u32, 701u32, local_pkg_perm.APP_STATE_FOREGROUND, local_pkg_perm.PERM_LOCAL_NET, lease_id, &pcaps, parcel_ok).is_ok() { return 143i32; }",
        "    if binder_ipc.transact_parcel_scoped(&mut router, &reg, &mut perms, &pickers, 50u32, 701u32, local_pkg_perm.APP_STATE_TERMINATED, 0u32, 0u32, &pcaps, parcel_ok).is_ok() { return 144i32; }",
        "    if binder_ipc.transact_parcel_scoped(&mut router, &reg, &mut perms, &pickers, 50u32, 701u32, local_pkg_perm.APP_STATE_FOREGROUND, local_pkg_perm.PERM_LOCAL_NET, lease_id, &pcaps, parcel_ok).is_err() { return 76i32; }",
        "    if binder_ipc.pop_parcel(&mut router).is_some() { return 145i32; }",
        "    if binder_ipc.transact_parcel_scoped(&mut router, &reg, &mut perms, &pickers, 50u32, 701u32, local_pkg_perm.APP_STATE_FOREGROUND, local_pkg_perm.PERM_LOCAL_NET, lease_id, &pcaps, parcel_ok).is_err() { return 76i32; }",
        "    if !local_pkg_perm.picker_table_revoke_cap(&mut pickers, 701u32, local_pkg_perm.picker_cap_id(&p_cap)) { return 146i32; }",
        "    if binder_ipc.pop_parcel_checked(&mut router, &reg, &pickers).is_some() { return 147i32; }",
        "    let mut wx_cids: [u64; 16] = [0u64; 16];",
        "    let mut wx_ceps: [u64; 16] = [0u64; 16];",
        "    wx_cids[0] = local_pkg_perm.picker_cap_id(&p_cap_wx);",
        "    wx_ceps[0] = cap_ep_wx;",
        "    let pcaps_wx: [local_pkg_perm.PickerFileCap; 1] = [p_cap_wx];",
        "    let parcel_ro_w = binder_ipc.BinderParcelMeta.{",
        "        sender_domain: 50u32, target_handle: 1u32, target_epoch: svc_ep, tx_code: 9u32,",
        "        payload_len: 128usize, cap_count: 1usize, cap_ids: wx_cids, cap_epochs: wx_ceps,",
        "        is_ashmem: true, prot_flags: binder_ipc.PROT_READ | binder_ipc.PROT_WRITE,",
        "    };",
        "    if binder_ipc.transact_parcel_scoped(&mut router, &reg, &mut perms, &pickers, 50u32, 701u32, local_pkg_perm.APP_STATE_FOREGROUND, local_pkg_perm.PERM_LOCAL_NET, lease_id, &pcaps_wx, parcel_ro_w).is_ok() { return 148i32; }",
        "    let Result.Ok(raw_ep) = binder_ipc.register_cap(&mut router, 0u32, 9999u64, 51u32, true) else { return 159i32; };",
        "    let mut raw_cids: [u64; 16] = [0u64; 16];",
        "    let mut raw_ceps: [u64; 16] = [0u64; 16];",
        "    raw_cids[0] = 9999u64;",
        "    raw_ceps[0] = raw_ep;",
        "    let parcel_raw_w = binder_ipc.BinderParcelMeta.{",
        "        sender_domain: 51u32, target_handle: 1u32, target_epoch: svc_ep, tx_code: 9u32,",
        "        payload_len: 128usize, cap_count: 1usize, cap_ids: raw_cids, cap_epochs: raw_ceps,",
        "        is_ashmem: true, prot_flags: binder_ipc.PROT_READ | binder_ipc.PROT_WRITE,",
        "    };",
        "    if binder_ipc.transact_parcel(&mut router, 51u32, parcel_raw_w).is_err() { return 160i32; }",
        "    let parcel_raw_x = binder_ipc.BinderParcelMeta.{",
        "        sender_domain: 51u32, target_handle: 1u32, target_epoch: svc_ep, tx_code: 9u32,",
        "        payload_len: 128usize, cap_count: 1usize, cap_ids: raw_cids, cap_epochs: raw_ceps,",
        "        is_ashmem: true, prot_flags: binder_ipc.PROT_READ | binder_ipc.PROT_EXEC,",
        "    };",
        "    if binder_ipc.transact_parcel(&mut router, 51u32, parcel_raw_x).is_ok() { return 149i32; }",
        "    let parcel_r = binder_ipc.BinderParcelMeta.{",
        "        sender_domain: 50u32, target_handle: 1u32, target_epoch: svc_ep, tx_code: 9u32,",
        "        payload_len: 128usize, cap_count: 1usize, cap_ids: wx_cids, cap_epochs: wx_ceps,",
        "        is_ashmem: true, prot_flags: binder_ipc.PROT_READ,",
        "    };",
        "    let parcel_rwx = binder_ipc.BinderParcelMeta.{",
        "        sender_domain: 50u32, target_handle: 1u32, target_epoch: svc_ep, tx_code: 9u32,",
        "        payload_len: 128usize, cap_count: 1usize, cap_ids: wx_cids, cap_epochs: wx_ceps,",
        "        is_ashmem: true, prot_flags: binder_ipc.PROT_READ | binder_ipc.PROT_WRITE | binder_ipc.PROT_EXEC,",
        "    };",
        "    if binder_ipc.transact_parcel_scoped(&mut router, &reg, &mut perms, &pickers, 50u32, 701u32, local_pkg_perm.APP_STATE_FOREGROUND, local_pkg_perm.PERM_LOCAL_NET, lease_id, &pcaps_wx, parcel_rwx).is_ok() { return 77i32; }",
        "    if binder_ipc.transact_parcel_scoped(&mut router, &reg, &mut perms, &pickers, 50u32, 701u32, local_pkg_perm.APP_STATE_FOREGROUND, local_pkg_perm.PERM_CAMERA, lease_id, &pcaps_wx, parcel_r).is_ok() { return 78i32; }",
        "    if binder_ipc.register_service(&mut router, 0u32, 10u32, 51u32, 0xA001u64).is_err() { return 150i32; }",
        "    if binder_ipc.register_service(&mut router, 0u32, 11u32, 51u32, 0xA002u64).is_err() { return 150i32; }",
        "    if binder_ipc.register_service(&mut router, 0u32, 12u32, 51u32, 0xA003u64).is_err() { return 150i32; }",
        "    if binder_ipc.register_service(&mut router, 0u32, 13u32, 51u32, 0xA004u64).is_err() { return 150i32; }",
        "    if binder_ipc.register_service(&mut router, 0u32, 14u32, 51u32, 0xA005u64).is_ok() { return 151i32; }",
        "    if binder_ipc.notify_binder_death(&mut router, 0u32, 10u32).is_err() { return 152i32; }",
        "    if binder_ipc.reap_dead_service(&mut router, 0u32, 10u32).is_err() { return 153i32; }",
        "    if binder_ipc.unbind_service_name(&mut router, 0u32, 0xA001u64).is_ok() { return 154i32; }",
        "",
        "    let mut wl = wl_shm.wl_server_init();",
        "    let mut pool_arena: [u32; 4096] = [0u32; 4096];",
        "    let mut fb_pixels: [u32; 4096] = [0u32; 4096];",
        "    let Result.Ok(mut canvas) = canvas_shim.art_canvas_create(&mut ws, &mut wl, 50u32, 1u32, 2u32, 3u32, 8u32, 8u32, 32u32, 32u32, brace_shell.Z_APP_SURFACE, 0x1000_0000u64, 0usize, 4096usize, 888u64, 999u64, 1u64) else { return 79i32; };",
        "    let mut draw_log = dex_lower.new_canvas_cmd_log();",
        "    let mut dummy_heap: [i32; 4] = [0i32; 4];",
        "    let c_args: [i32; 5] = [4i32, 4i32, 24i32, 24i32, -16711936i32];",
        "    if dex_lower.interp_dex_bytecode(&m_canvas, 6u16, 5u16, &c_args, &mut dummy_heap, &mut draw_log, 100u32).is_err() { return 80i32; }",
        "    if draw_log.len != 4usize { return 81i32; }",
        "    if !canvas_shim.art_canvas_exec_cmd_log(&mut canvas, &mut pool_arena, &draw_log) { return 82i32; }",
        "    let fb_info = ramfb.SimpleFbInfo.{ phys_base: 0x2000_0000u64, fb_bytes: 16384usize, width: 64u32, height: 64u32, stride: 256u32, fourcc: ramfb.RAMFB_FOURCC_XRGB8888 };",
        "    let Result.Ok(crep) = canvas_shim.art_canvas_present_to_ramfb(&canvas, &mut ws, &mut wl, &pool_arena, 0x1000_0000u64, fb_info, &mut fb_pixels, 0x00112233u32, false) else { return 83i32; };",
        "    if crep.surfaces_composited == 0u32 || crep.pixels_written == 0u64 { return 84i32; }",
        "    let center_px = fb_pixels[24usize * 64usize + 24usize];",
        "    if center_px != 0x0000FF00u32 { return 85i32; }",
        "    let bg_px = fb_pixels[0usize];",
        "    if bg_px != 0x00112233u32 { return 86i32; }",
        "    if !canvas_shim.art_canvas_clear(&mut canvas, &mut pool_arena, 0x00000000u32) || pool_arena[0usize] != 0u32 { return 155i32; }",
        "    let mut bad_log = dex_lower.new_canvas_cmd_log();",
        "    bad_log.len = 33usize;",
        "    if canvas_shim.art_canvas_exec_cmd_log(&mut canvas, &mut pool_arena, &bad_log) { return 156i32; }",
        "    let mut oob_i: u32 = 0u32;",
        "    while oob_i < 20u32 {",
        "        if canvas_shim.art_canvas_create(&mut ws, &mut wl, 50u32, 200u32 + oob_i, 200u32 + oob_i, 300u32 + oob_i, 60u32, 60u32, 16u32, 16u32, brace_shell.Z_APP_SURFACE, 0x1000_0000u64, 0usize, 4096usize, 888u64, 1999u64, 10u64 + (oob_i as u64)).is_ok() { return 157i32; }",
        "        oob_i = oob_i + 1u32;",
        "    }",
        "    if canvas_shim.art_canvas_create(&mut ws, &mut wl, 50u32, 99u32, 98u32, 97u32, 8u32, 8u32, 16u32, 16u32, brace_shell.Z_APP_SURFACE, 0x1000_0000u64, 0usize, 4096usize, 888u64, 2999u64, 99u64).is_err() { return 158i32; }",
        "",
        "    let Result.Ok(bundle_v2) = io.read_file(\"OUT_DIR/bundle_v2.bin\") else { return 130i32; };",
        "    let Result.Ok(bundle_702) = io.read_file(\"OUT_DIR/bundle_702.bin\") else { return 131i32; };",
        "    let mut qtab2 = local_pkg_perm.empty_quarantine_table();",
        "    if local_pkg_perm.pkg_quarantine_table_init(&mut qtab2, &dev_pk).is_err() { return 132i32; }",
        "    let mut reg2 = local_pkg_perm.empty_app_registry();",
        "    let mut perms2 = local_pkg_perm.empty_perm_table();",
        "    let mut pickers2 = local_pkg_perm.empty_picker_table();",
        "    let mut elf_v1 = elf64.new_elf_buf();",
        "    let mut elf_v2 = elf64.new_elf_buf();",
        "    let mut elf_702 = elf64.new_elf_buf();",
        "    let Result.Ok(p702) = aot_pipeline.aot_quarantine_begin_and_compile_packed(&mut qtab2, &reg2, 702u32, 1u64, bundle_702.as_slice(), false, 1000u64, &m_loop, 4u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut code, &mut elf_702) else { return 133i32; };",
        "    let Result.Ok(pv1) = aot_pipeline.aot_quarantine_begin_and_compile_packed(&mut qtab2, &reg2, 701u32, 1u64, bundle_good.as_slice(), false, 1000u64, &m_loop, 4u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut code, &mut elf_v1) else { return 134i32; };",
        "    let mut pfv1: [u32; 8] = [0u32; 8];",
        "    let mut pvi1: usize = 0usize;",
        "    while pvi1 < pv1.pt_load_count { pfv1[pvi1] = local_pkg_perm.pkg_elf_pflags_to_prot(pv1.pt_load_flags[pvi1]); pvi1 = pvi1 + 1usize; }",
        "    let Result.Ok(tr_v1) = local_pkg_perm.pkg_aot_seal_transcript_sha384(&qtab2, pv1.quarantine_slot, &pv1.aot_digest, &pfv1[0usize..pv1.pt_load_count]) else { return 135i32; };",
        "    let _ = io.write_file(\"OUT_DIR/tr_v1.bin\", &tr_v1);",
        "    if MODE_STALE_TR == 1i32 { return 0i32; }",
        "    let sig_v1: [u8; 4627] = to_4627(" + seal_sig_v1_lit + ");",
        "    if aot_pipeline.aot_seal_and_commit_install(&mut qtab2, &mut reg2, &mut perms2, &mut pickers2, &ws, 50u32, 10u32, false, &pv1, &dev_pk, &sig_v1, 3000u64).is_err() { return 136i32; }",
        "    let _ = local_pkg_perm.pkg_quarantine_abort(&mut qtab2, p702.quarantine_slot);",
        "    let Result.Ok(pv2) = aot_pipeline.aot_quarantine_begin_and_compile_packed(&mut qtab2, &reg2, 701u32, 2u64, bundle_v2.as_slice(), false, 4000u64, &m_div, 3u16, 2u16, dex_lower.ABI_PURE_I32, false, &mut code, &mut elf_v2) else { return 137i32; };",
        "    let mut pfv2: [u32; 8] = [0u32; 8];",
        "    let mut pvi2: usize = 0usize;",
        "    while pvi2 < pv2.pt_load_count { pfv2[pvi2] = local_pkg_perm.pkg_elf_pflags_to_prot(pv2.pt_load_flags[pvi2]); pvi2 = pvi2 + 1usize; }",
        "    let Result.Ok(tr_v2) = local_pkg_perm.pkg_aot_seal_transcript_sha384(&qtab2, pv2.quarantine_slot, &pv2.aot_digest, &pfv2[0usize..pv2.pt_load_count]) else { return 138i32; };",
        "    let _ = io.write_file(\"OUT_DIR/tr_v2.bin\", &tr_v2);",
        "    if MODE_STALE_TR == 2i32 { return 0i32; }",
        "    let sig_v2: [u8; 4627] = to_4627(" + seal_sig_v2_lit + ");",
        "    if aot_pipeline.aot_seal_and_commit_install(&mut qtab2, &mut reg2, &mut perms2, &mut pickers2, &ws, 50u32, 10u32, false, &pv2, &dev_pk, &sig_v2, 6000u64).is_err() { return 139i32; }",
        "",
        "    let m_aget_wrap = " + m_aget_wrap_lit + ";",
        "    let m_sw_wrap = " + m_sw_wrap_lit + ";",
        "    let m_bad_sw_ident = " + m_bad_sw_ident_lit + ";",
        "    let m_gfx_ret = " + m_gfx_ret_lit + ";",
        "    let mut r_hmem: [i32; 8] = [111i32, 222i32, 333i32, 444i32, 555i32, 666i32, 777i32, 888i32];",
        "    let mut r_clog = dex_lower.new_canvas_cmd_log();",
        "    let r_aget_args: [i32; 2] = [-2147483648i32, -2147483646i32];",
        "    let Result.Ok(ro_aget) = dex_lower.interp_dex_bytecode(&m_aget_wrap, 2u16, 2u16, &r_aget_args, &mut r_hmem, &mut r_clog, 100u32) else { return 120i32; };",
        "    if ro_aget.exc != 2u32 { return 121i32; }",
        "    let Result.Ok(w_aget_w) = emit_ir_and_elf(&m_aget_wrap, 2u16, 2u16, dex_lower.ABI_ARRAY_I32, \"OUT_DIR/aget_wrap.ir\", \"OUT_DIR/aget_wrap.elf\", &mut code, &mut elf) else { return 122i32; };",
        "    let r_sw_args: [i32; 1] = [-2147483648i32];",
        "    let Result.Ok(ro_sww) = dex_lower.interp_dex_bytecode(&m_sw_wrap, 1u16, 1u16, &r_sw_args, &mut r_hmem, &mut r_clog, 100u32) else { return 123i32; };",
        "    if ro_sww.value != -1i32 { return 124i32; }",
        "    let Result.Ok(w_sww) = emit_ir_and_elf(&m_sw_wrap, 1u16, 1u16, dex_lower.ABI_PURE_I32, \"OUT_DIR/sw_wrap.ir\", \"OUT_DIR/sw_wrap.elf\", &mut code, &mut elf) else { return 125i32; };",
        "    let mut ir_bsw = dex2ir.new_ir_buf();",
        "    if dex2ir.lower_dex_method_to_ir(&m_bad_sw_ident, 1u16, 1u16, dex_lower.ABI_PURE_I32, false, &mut ir_bsw).is_ok() { return 126i32; }",
        "    let r_gfx_args: [i32; 1] = [42i32];",
        "    let Result.Ok(ro_gfx) = dex_lower.interp_dex_bytecode(&m_gfx_ret, 1u16, 1u16, &r_gfx_args, &mut r_hmem, &mut r_clog, 100u32) else { return 127i32; };",
        "    if ro_gfx.value != 1i32 { return 128i32; }",
        "    let Result.Ok(w_gfx_r) = emit_ir_and_elf(&m_gfx_ret, 1u16, 1u16, dex_lower.ABI_PURE_I32, \"OUT_DIR/gfx_ret.ir\", \"OUT_DIR/gfx_ret.elf\", &mut code, &mut elf) else { return 129i32; };",
        "    if aot_pipeline.aot_verify_sealed_elf_before_exec(&qtab2, &reg2, 701u32, pv1.quarantine_slot, &elf_v1.bytes[0usize..elf_v1.len]).is_ok() { return 140i32; }",
        "",
        "    io.print(f\"{rep_d.entry_word_off} {w_loop} {w_div} {w_sw} {w_arr} {v_d0} {v_d1} {v_l} {v_dv} {v_sw} {v_arr} {v_oob} {w_aget_w} {w_sww} {w_gfx_r}\\n\");",
        "    return 0i32;",
        "}",
    ]
    return "\n".join(lines) + "\n"


def build_c_diff_runner():
    lines = [
        f"{HASH_CH}include <stdio.h>",
        f"{HASH_CH}include <stdint.h>",
        f"{HASH_CH}include <stdlib.h>",
        f"{HASH_CH}include <string.h>",
        f"{HASH_CH}include <sys/mman.h>",
        "typedef int32_t (*fn1_t)(int32_t);",
        "typedef int32_t (*fn2_t)(int32_t, int32_t);",
        "typedef int32_t (*fn_arr_t)(void*, int32_t, int32_t, int32_t);",
        "struct SliceRef { int32_t* ptr; size_t len; };",
        "static uint8_t* map_rx(const char* path) {",
        "    FILE* fp = fopen(path, \"rb\");",
        "    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);",
        "    uint8_t* buf = malloc(sz); fread(buf, 1, sz, fp); fclose(fp);",
        "    size_t code_bytes = sz - 0x1000;",
        "    size_t map_sz = ((code_bytes + 4095) / 4096) * 4096;",
        "    if (map_sz == 0) map_sz = 4096;",
        "    uint8_t* rx = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);",
        "    memcpy(rx, buf + 0x1000, code_bytes);",
        "    mprotect(rx, map_sz, PROT_READ | PROT_EXEC);",
        "    __builtin___clear_cache((char*)rx, (char*)rx + code_bytes);",
        "    free(buf);",
        "    return rx;",
        "}",
        "int main(int argc, char** argv) {",
        "    if (argc < 18) return 1;",
        "    uint64_t sp_flag = 0;",
        "    register uint64_t x28_val asm(\"x28\") = (uint64_t)&sp_flag;",
        "    asm volatile(\"\" : : \"r\"(x28_val));",
        "    uint8_t* rx_d = map_rx(argv[1]);",
        "    uint8_t* rx_l = map_rx(argv[2]);",
        "    uint8_t* rx_dv = map_rx(argv[3]);",
        "    uint8_t* rx_sw = map_rx(argv[4]);",
        "    uint8_t* rx_ar = map_rx(argv[5]);",
        "    fn2_t f_d = (fn2_t)(rx_d + atoi(argv[6]) * 4);",
        "    fn1_t f_l = (fn1_t)(rx_l + atoi(argv[7]) * 4);",
        "    fn2_t f_dv = (fn2_t)(rx_dv + atoi(argv[8]) * 4);",
        "    fn1_t f_sw = (fn1_t)(rx_sw + atoi(argv[9]) * 4);",
        "    fn_arr_t f_ar = (fn_arr_t)(rx_ar + atoi(argv[10]) * 4);",
        "    int32_t exp_d0 = atoi(argv[11]), exp_d1 = atoi(argv[12]);",
        "    int32_t exp_l = atoi(argv[13]), exp_dv = atoi(argv[14]);",
        "    int32_t exp_sw = atoi(argv[15]), exp_ar = atoi(argv[16]), exp_oob = atoi(argv[17]);",
        "    if (f_d(7, 3) != exp_d0) return 2;",
        "    if (f_d(0, 3) != exp_d1) return 3;",
        "    if (f_l(9) != exp_l) return 4;",
        "    sp_flag = 1;",
        "    asm volatile(\"\" : : \"r\"(x28_val));",
        "    if (f_l(9) != exp_l) return 5;",
        "    if (f_dv((int32_t)0x80000000u, -1) != exp_dv) return 6;",
        "    if (f_dv(123, 0) != 0) return 7;",
        "    if (f_sw(12) != exp_sw) return 8;",
        "    if (f_sw(99) != -1) return 9;",
        "    int32_t hmem[8] = {10, 20, 30, 40, 50, 60, 70, 80};",
        "    struct SliceRef sref = { hmem, 8 };",
        "    if (f_ar(&sref, 0, 2, 99) != exp_ar) return 10;",
        "    if (hmem[2] != 99) return 11;",
        "    if (f_ar(&sref, 0, 19, 55) != exp_oob) return 12;",
        "    if (f_ar(&sref, 0, -1, 55) != 0) return 13;",
        "    if (argc >= 24) {",
        "        typedef int32_t (*fn_ag_t)(void*, int32_t, int32_t);",
        "        fn_ag_t f_agw = (fn_ag_t)(map_rx(argv[18]) + atoi(argv[21]) * 4);",
        "        fn1_t f_sww = (fn1_t)(map_rx(argv[19]) + atoi(argv[22]) * 4);",
        "        fn1_t f_gfx = (fn1_t)(map_rx(argv[20]) + atoi(argv[23]) * 4);",
        "        int32_t r_hmem[8] = {111, 222, 333, 444, 555, 666, 777, 888};",
        "        struct SliceRef rsref = { r_hmem, 8 };",
        "        if (f_agw(&rsref, (int32_t)0x80000000u, (int32_t)0x80000002u) != 0) return 14;",
        "        if (f_sww((int32_t)0x80000000u) != -1) return 15;",
        "        if (f_gfx(42) != 1) return 16;",
        "    }",
        "    return 0;",
        "}",
    ]
    return "\n".join(lines) + "\n"


def render_userland_intrinsics_stv():
    return "\n".join([
        "pub unsafe(\"u\") fn raw_mmio_read_u8(_addr: usize) -> u8 { return 0u8; }",
        "pub unsafe(\"u\") fn raw_mmio_read_u16(_addr: usize) -> u16 { return 0u16; }",
        "pub unsafe(\"u\") fn raw_mmio_read_u32(_addr: usize) -> u32 { return 0u32; }",
        "pub unsafe(\"u\") fn raw_mmio_read_u64(_addr: usize) -> u64 { return 0u64; }",
        "pub unsafe(\"u\") fn raw_mmio_write_u8(_addr: usize, _val: u8) {}",
        "pub unsafe(\"u\") fn raw_mmio_write_u16(_addr: usize, _val: u16) {}",
        "pub unsafe(\"u\") fn raw_mmio_write_u32(_addr: usize, _val: u32) {}",
        "pub unsafe(\"u\") fn raw_mmio_write_u64(_addr: usize, _val: u64) {}",
        "pub unsafe(\"u\") fn raw_read_once_u8(p: *const u8) -> u8 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_read_once_u16(p: *const u16) -> u16 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_read_once_u32(p: *const u32) -> u32 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_read_once_u64(p: *const u64) -> u64 { return unsafe(\"u\") *p; }",
        "pub unsafe(\"u\") fn raw_write_once_u8(p: *mut u8, val: u8) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_write_once_u16(p: *mut u16, val: u16) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_write_once_u32(p: *mut u32, val: u32) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_write_once_u64(p: *mut u64, val: u64) { unsafe(\"u\") { *p = val; } }",
        "pub unsafe(\"u\") fn raw_ldar_u8(p: usize) -> u8 { return unsafe(\"u\") *(p as *const u8); }",
        "pub unsafe(\"u\") fn raw_ldar_u16(p: usize) -> u16 { return unsafe(\"u\") *(p as *const u16); }",
        "pub unsafe(\"u\") fn raw_ldar_u32(p: usize) -> u32 { return unsafe(\"u\") *(p as *const u32); }",
        "pub unsafe(\"u\") fn raw_ldar_u64(p: usize) -> u64 { return unsafe(\"u\") *(p as *const u64); }",
        "pub unsafe(\"u\") fn raw_stlr_u8(p: usize, v: u8) { unsafe(\"u\") { *(p as *mut u8) = v; } }",
        "pub unsafe(\"u\") fn raw_stlr_u16(p: usize, v: u16) { unsafe(\"u\") { *(p as *mut u16) = v; } }",
        "pub unsafe(\"u\") fn raw_stlr_u32(p: usize, v: u32) { unsafe(\"u\") { *(p as *mut u32) = v; } }",
        "pub unsafe(\"u\") fn raw_stlr_u64(p: usize, v: u64) { unsafe(\"u\") { *(p as *mut u64) = v; } }",
        "pub unsafe(\"u\") fn raw_atomic_load_relaxed_u32(p: usize) -> u32 { return unsafe(\"u\") *(p as *const u32); }",
        "pub unsafe(\"u\") fn raw_atomic_load_relaxed_u64(p: usize) -> u64 { return unsafe(\"u\") *(p as *const u64); }",
        "pub unsafe(\"u\") fn raw_atomic_store_relaxed_u32(p: usize, v: u32) { unsafe(\"u\") { *(p as *mut u32) = v; } }",
        "pub unsafe(\"u\") fn raw_atomic_store_relaxed_u64(p: usize, v: u64) { unsafe(\"u\") { *(p as *mut u64) = v; } }",
        "pub unsafe(\"u\") fn raw_lse_add_relaxed_u32(p: usize, v: u32) -> u32 { let old = unsafe(\"u\") *(p as *const u32); unsafe(\"u\") { *(p as *mut u32) = old +% v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_add_relaxed_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old +% v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_add_acq_u64(p: usize, v: u64) -> u64 { return unsafe(\"u\") raw_lse_add_relaxed_u64(p, v); }",
        "pub unsafe(\"u\") fn raw_lse_add_rel_u64(p: usize, v: u64) -> u64 { return unsafe(\"u\") raw_lse_add_relaxed_u64(p, v); }",
        "pub unsafe(\"u\") fn raw_lse_add_acqrel_u64(p: usize, v: u64) -> u64 { return unsafe(\"u\") raw_lse_add_relaxed_u64(p, v); }",
        "pub unsafe(\"u\") fn raw_lse_clr_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old & (~v); } return old; }",
        "pub unsafe(\"u\") fn raw_lse_set_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old | v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_eor_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = old ^ v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_swp_acqrel_u32(p: usize, v: u32) -> u32 { let old = unsafe(\"u\") *(p as *const u32); unsafe(\"u\") { *(p as *mut u32) = v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_swp_acqrel_u64(p: usize, v: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); unsafe(\"u\") { *(p as *mut u64) = v; } return old; }",
        "pub unsafe(\"u\") fn raw_lse_cas_relaxed_u64(p: usize, expected: u64, desired: u64) -> u64 { let old = unsafe(\"u\") *(p as *const u64); if old == expected { unsafe(\"u\") { *(p as *mut u64) = desired; } } return old; }",
        "pub unsafe(\"u\") fn raw_lse_cas_acq_u64(p: usize, e: u64, d: u64) -> u64 { return unsafe(\"u\") raw_lse_cas_relaxed_u64(p, e, d); }",
        "pub unsafe(\"u\") fn raw_lse_cas_rel_u64(p: usize, e: u64, d: u64) -> u64 { return unsafe(\"u\") raw_lse_cas_relaxed_u64(p, e, d); }",
        "pub unsafe(\"u\") fn raw_lse_cas_acqrel_u32(p: usize, expected: u32, desired: u32) -> u32 { let old = unsafe(\"u\") *(p as *const u32); if old == expected { unsafe(\"u\") { *(p as *mut u32) = desired; } } return old; }",
        "pub unsafe(\"u\") fn raw_lse_cas_acqrel_u64(p: usize, e: u64, d: u64) -> u64 { return unsafe(\"u\") raw_lse_cas_relaxed_u64(p, e, d); }",
        "pub fn raw_compiler_fence() {}",
        "pub fn raw_dmb_ish() {}",
        "pub fn raw_dmb_ishld() {}",
        "pub fn raw_dmb_ishst() {}",
        "pub fn raw_dmb_osh() {}",
        "pub fn raw_dmb_oshld() {}",
        "pub fn raw_dmb_oshst() {}",
        "pub fn raw_dmb_sy() {}",
        "pub fn raw_dsb_ish() {}",
        "pub fn raw_dsb_ishld() {}",
        "pub fn raw_dsb_ishst() {}",
        "pub fn raw_dsb_osh() {}",
        "pub fn raw_dsb_oshld() {}",
        "pub fn raw_dsb_oshst() {}",
        "pub fn raw_dsb_sy() {}",
        "pub fn raw_isb() {}",
        "pub fn raw_csdb() {}",
        "pub fn raw_sb() {}",
        "pub fn raw_ssbb() {}",
        "pub fn raw_pssbb() {}",
        "pub fn raw_clrbhb() {}",
        "pub fn raw_spec_index_mask_u32(idx: u32, mask: u32) -> u32 { return idx & mask; }",
        "pub fn raw_spec_index_mask_u64(idx: u64, mask: u64) -> u64 { return idx & mask; }",
        "pub unsafe(\"u\") fn raw_mrs_sys<const REG: u32>() -> u64 { return 0u64; }",
        "pub unsafe(\"u\") fn raw_msr_sys<const REG: u32>(_val: u64) {}",
        "pub fn raw_daif_get() -> u64 { return 0u64; }",
        "pub unsafe(\"u\") fn raw_daif_set<const MASK: u32>() {}",
        "pub unsafe(\"u\") fn raw_daif_clr<const MASK: u32>() {}",
        "pub unsafe(\"u\") fn raw_set_pan<const B: u32>() {}",
        "pub unsafe(\"u\") fn raw_set_spsel<const B: u32>() {}",
        "pub unsafe(\"u\") fn raw_tlbi_vmalle1() {}",
        "pub unsafe(\"u\") fn raw_tlbi_vmalle1is() {}",
        "pub unsafe(\"u\") fn raw_tlbi_vae1(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vae1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vale1(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vale1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_vaae1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_aside1(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_tlbi_aside1is(_arg: u64) {}",
        "pub unsafe(\"u\") fn raw_dc_cvac(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_cvau(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_civac(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_ivac(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_dc_zva(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_ic_ivau(_va: usize) {}",
        "pub unsafe(\"u\") fn raw_ic_iallu() {}",
        "pub unsafe(\"u\") fn raw_ic_ialluis() {}",
        "pub unsafe(\"u\") fn raw_eret() {}",
        "pub unsafe(\"u\") fn raw_svc<const IMM: u16>() {}",
        "pub unsafe(\"u\") fn raw_hvc<const IMM: u16>() {}",
        "pub unsafe(\"u\") fn raw_smc<const IMM: u16>() {}",
        "pub fn raw_brk<const IMM: u16>() {}",
        "pub fn raw_wfi() {}",
        "pub fn raw_wfe() {}",
        "pub fn raw_sev() {}",
        "pub fn raw_sevl() {}",
        "pub fn raw_yield_hint() {}",
        "pub fn raw_xpaci(ptr: usize) -> usize { return ptr; }",
        "",
    ])


def run_lima_e2e_and_mutants(archive_path, vec):
    vscm = load_sec_crypto()
    ebnf = load_ebnf_validator()
    drv_tr = make_stave_driver(vec, bytes(4627))
    c_code = build_c_diff_runner()
    hal_stub = render_userland_intrinsics_stv()

    mutants = [
        ("zip_skip_janus", "dex/dex2ir/src/zip_dex.stv", "if !seen_zero_lfh {", "if false {"),
        ("zip_skip_lfh_cd_mismatch", "dex/dex2ir/src/zip_dex.stv", "|| lfh_comp != cd_comp", ""),
        ("lower_skip_backedge_sp", "dex/dex2ir/src/dex_lower.stv", "if tgt_blk <= ctx.cur_ir_blk {", "if false {"),
        ("lower_trapping_add", "dex/dex2ir/src/dex_lower.stv", "then \"add.wrap\"", "then \"add\""),
        ("aot_skip_digest_eq", "dex/art_rt/src/aot_pipeline.stv", "if !local_pkg_perm.ct_digest_eq_48(&actual_digest, &expected_digest) {", "if false {"),
        (
            "aot_skip_occlusion",
            "dex/art_rt/src/aot_pipeline.stv",
            "compositor_blit.is_domain_top_surface_unoccluded(\n        ws,\n        installer_domain_id,\n        installer_surface_id,\n    ) && compositor_blit.is_surface_unoccluded_with_hud(\n        ws,\n        installer_surface_id,\n        hud_privacy_visible,\n    )",
            "true",
        ),
        ("binder_skip_wx", "android_shim/binder_ipc/src/lib.stv", "if (prot_flags & wx_mask) == wx_mask {", "if false {"),
        ("binder_skip_perm", "android_shim/binder_ipc/src/lib.stv", "if !local_pkg_perm.check_or_consume_perm(perms, reg, caller_app_id, perm_lease_id, required_perm, app_state) {", "if false {"),
        (
            "bionic_skip_heap_deref",
            "android_shim/bionic_jni/src/lib.stv",
            "    match art_rt.deref_slot(heap, obj_handle) {\n        Result.Ok(_) => {}\n        Result.Err(err) => {\n            match err {\n                art_rt.ArtError.NullHandle => { return Result.Err(JniError.NullHandle); }\n                art_rt.ArtError.StaleHandle => { return Result.Err(JniError.StaleRef); }\n                _ => { return Result.Err(JniError.InvalidHandle); }\n            }\n        }\n    }",
            "    let _ = &heap;",
        ),
    ]

    q_arch = shlex.quote(archive_path)
    q_root = shlex.quote(str(ROOT))
    q_drv_tr = shlex.quote(drv_tr)
    q_c = shlex.quote(c_code)

    prep_script = (
        "set -u\n"
        "TMP=$(mktemp -d /tmp/verify-art-2b-XXXXXX)\n"
        "mkdir -p \"$TMP/stave\" \"$TMP/ws\" \"$TMP/out\"\n"
        f"tar -xJf {q_arch} -C \"$TMP/stave\" || exit 2\n"
        "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)\n"
        f"for d in kernel drivers linuxd mobile ui ux fs net shell dex android_shim security uitest app_stack platform pocket capstone; do\n"
        f"  if [ -d {q_root}/\"$d\" ]; then cp -a {q_root}/\"$d\" \"$TMP/ws/$d\" || exit 2; fi\n"
        "done\n"
        "mkdir -p \"$TMP/ws/test_art_2b/src\"\n"
        f"cat > \"$TMP/ws/kernel/hal/src/intrinsics.stv\" <<'EOF_HAL'\n{hal_stub}EOF_HAL\n"
        "printf 'name = \"test_art_2b\"\\nkind = \"bin\"\\n[dependencies]\\ndex_verify = { path = \"../dex/dex_verify\" }\\ndex2ir = { path = \"../dex/dex2ir\" }\\nir2a64 = { path = \"../dex/ir2a64\" }\\nart_rt = { path = \"../dex/art_rt\" }\\nlocal_pkg_perm = { path = \"../security/local_pkg_perm\" }\\ngfx2d = { path = \"../ui/gfx2d\" }\\nbrace_shell = { path = \"../shell/brace_shell\" }\\nramfb = { path = \"../mobile/ramfb\" }\\nbinder_ipc = { path = \"../android_shim/binder_ipc\" }\\nbionic_jni = { path = \"../android_shim/bionic_jni\" }\\n' > \"$TMP/ws/test_art_2b/stave.toml\"\n"
        "echo \"$TMP\"\n"
    )

    def run_sh(sh_cmd):
        if os.uname().sysname == "Darwin":
            lima_vm = os.environ.get("BRACE_LIMA_VM", "default")
            return subprocess.run(["limactl", "shell", lima_vm, "--", "sh", "-c", sh_cmd], capture_output=True, text=True)
        return subprocess.run(["sh", "-c", sh_cmd], capture_output=True, text=True)

    r_prep = run_sh(prep_script)
    if r_prep.returncode != 0:
        return False, f"prep failed: {r_prep.stdout}\n{r_prep.stderr}"
    tmp_dir = r_prep.stdout.strip().splitlines()[-1]

    try:
        bins = {
            "good.zip": vec["good_zip"],
            "janus.zip": vec["janus_zip"],
            "trailing.zip": vec["trailing_zip"],
            "deflate.zip": vec["deflate_zip"],
            "mismatch.zip": vec["mismatch_zip"],
            "baddex.zip": vec["bad_dex_zip"],
            "nomap.zip": vec["no_map_zip"],
            "eocd_comment.zip": vec["eocd_comment_zip"],
            "apk_sig.zip": vec["apk_sig_zip"],
            "bundle.bin": vec["bundle_good"],
            "bundle_v2.bin": vec["bundle_v2"],
            "bundle_702.bin": vec["bundle_702"],
        }
        write_cmds = []
        for fname, bdata in bins.items():
            hex_s = bdata.hex()
            write_cmds.append(
                f"python3 -c 'import sys; open(sys.argv[1], \"wb\").write(bytes.fromhex(sys.argv[2]))' {shlex.quote(tmp_dir + '/out/' + fname)} {hex_s}"
            )
        r_wr = run_sh("\n".join(write_cmds))
        if r_wr.returncode != 0:
            return False, f"write vectors failed: {r_wr.stderr}"

        drv_tr_final = drv_tr.replace("OUT_DIR", f"{tmp_dir}/out").replace("MODE_PRINT_TRANSCRIPT", "1i32").replace("MODE_STALE_TR", "0i32")
        build_tr = (
            f"set -e\n"
            f"STAVE=$(find {shlex.quote(tmp_dir + '/stave')} -type f -name stave -path '*/bin/*' | head -n 1)\n"
            f"python3 -c 'import sys; open(sys.argv[1], \"w\").write(sys.stdin.read())' {shlex.quote(tmp_dir + '/ws/test_art_2b/src/main.stv')} <<'EOF_DRV'\n{drv_tr_final}EOF_DRV\n"
            f"cd {shlex.quote(tmp_dir + '/ws')}\n"
            f"\"$STAVE\" build test_art_2b --target aarch64-linux -o {shlex.quote(tmp_dir + '/out/test_tr')}\n"
            f"{shlex.quote(tmp_dir + '/out/test_tr')}\n"
            f"python3 -c 'import sys; print(open(sys.argv[1], \"rb\").read().hex())' {shlex.quote(tmp_dir + '/out/transcript.bin')}\n"
        )
        r_tr = run_sh(build_tr)
        if r_tr.returncode != 0:
            return False, f"transcript step failed ({r_tr.returncode}): {r_tr.stdout}\n{r_tr.stderr}"
        tr_bytes = bytes.fromhex(r_tr.stdout.strip().splitlines()[-1])
        pk_chk, seal_sig = vscm.py_ml_dsa_87_keygen_sign(vec["dev_seed"], tr_bytes)
        if pk_chk != vec["dev_pk"]:
            return False, "device pubkey mismatch"

        drv_tr_v1 = make_stave_driver(vec, seal_sig, bytes(4627), bytes(4627)).replace("OUT_DIR", f"{tmp_dir}/out").replace("MODE_PRINT_TRANSCRIPT", "0i32").replace("MODE_STALE_TR", "1i32")
        build_tr_v1 = (
            f"set -e\n"
            f"STAVE=$(find {shlex.quote(tmp_dir + '/stave')} -type f -name stave -path '*/bin/*' | head -n 1)\n"
            f"python3 -c 'import sys; open(sys.argv[1], \"w\").write(sys.stdin.read())' {shlex.quote(tmp_dir + '/ws/test_art_2b/src/main.stv')} <<'EOF_DRV'\n{drv_tr_v1}EOF_DRV\n"
            f"cd {shlex.quote(tmp_dir + '/ws')}\n"
            f"\"$STAVE\" build test_art_2b --target aarch64-linux -o {shlex.quote(tmp_dir + '/out/test_tr_v1')}\n"
            f"{shlex.quote(tmp_dir + '/out/test_tr_v1')}\n"
            f"python3 -c 'import sys; print(open(sys.argv[1], \"rb\").read().hex())' {shlex.quote(tmp_dir + '/out/tr_v1.bin')}\n"
        )
        r_tr_v1 = run_sh(build_tr_v1)
        if r_tr_v1.returncode != 0:
            return False, f"tr_v1 step failed ({r_tr_v1.returncode}): {r_tr_v1.stdout}\n{r_tr_v1.stderr}"
        tr_v1_bytes = bytes.fromhex(r_tr_v1.stdout.strip().splitlines()[-1])
        _, seal_sig_v1 = vscm.py_ml_dsa_87_keygen_sign(vec["dev_seed"], tr_v1_bytes)

        drv_tr_v2 = make_stave_driver(vec, seal_sig, seal_sig_v1, bytes(4627)).replace("OUT_DIR", f"{tmp_dir}/out").replace("MODE_PRINT_TRANSCRIPT", "0i32").replace("MODE_STALE_TR", "2i32")
        build_tr_v2 = (
            f"set -e\n"
            f"STAVE=$(find {shlex.quote(tmp_dir + '/stave')} -type f -name stave -path '*/bin/*' | head -n 1)\n"
            f"python3 -c 'import sys; open(sys.argv[1], \"w\").write(sys.stdin.read())' {shlex.quote(tmp_dir + '/ws/test_art_2b/src/main.stv')} <<'EOF_DRV'\n{drv_tr_v2}EOF_DRV\n"
            f"cd {shlex.quote(tmp_dir + '/ws')}\n"
            f"\"$STAVE\" build test_art_2b --target aarch64-linux -o {shlex.quote(tmp_dir + '/out/test_tr_v2')}\n"
            f"{shlex.quote(tmp_dir + '/out/test_tr_v2')}\n"
            f"python3 -c 'import sys; print(open(sys.argv[1], \"rb\").read().hex())' {shlex.quote(tmp_dir + '/out/tr_v2.bin')}\n"
        )
        r_tr_v2 = run_sh(build_tr_v2)
        if r_tr_v2.returncode != 0:
            return False, f"tr_v2 step failed ({r_tr_v2.returncode}): {r_tr_v2.stdout}\n{r_tr_v2.stderr}"
        tr_v2_bytes = bytes.fromhex(r_tr_v2.stdout.strip().splitlines()[-1])
        _, seal_sig_v2 = vscm.py_ml_dsa_87_keygen_sign(vec["dev_seed"], tr_v2_bytes)

        drv_full = make_stave_driver(vec, seal_sig, seal_sig_v1, seal_sig_v2).replace("OUT_DIR", f"{tmp_dir}/out").replace("MODE_PRINT_TRANSCRIPT", "0i32").replace("MODE_STALE_TR", "0i32")
        run_full = (
            f"set -e\n"
            f"STAVE=$(find {shlex.quote(tmp_dir + '/stave')} -type f -name stave -path '*/bin/*' | head -n 1)\n"
            f"python3 -c 'import sys; open(sys.argv[1], \"w\").write(sys.stdin.read())' {shlex.quote(tmp_dir + '/ws/test_art_2b/src/main.stv')} <<'EOF_DRV'\n{drv_full}EOF_DRV\n"
            f"cd {shlex.quote(tmp_dir + '/ws')}\n"
            f"\"$STAVE\" build test_art_2b --target aarch64-linux -o {shlex.quote(tmp_dir + '/out/test_full')}\n"
            f"OFFS=$({shlex.quote(tmp_dir + '/out/test_full')})\n"
            f"printf '%s' {q_c} > {shlex.quote(tmp_dir + '/out/diff_run.c')}\n"
            f"gcc -O2 {shlex.quote(tmp_dir + '/out/diff_run.c')} -o {shlex.quote(tmp_dir + '/out/diff_run')}\n"
            f"set -- $OFFS\n"
            f"{shlex.quote(tmp_dir + '/out/diff_run')} "
            f"{shlex.quote(tmp_dir + '/out/d_insns.elf')} {shlex.quote(tmp_dir + '/out/loop.elf')} "
            f"{shlex.quote(tmp_dir + '/out/div.elf')} {shlex.quote(tmp_dir + '/out/sw.elf')} "
            f"{shlex.quote(tmp_dir + '/out/arr.elf')} "
            f"\"$1\" \"$2\" \"$3\" \"$4\" \"$5\" \"$6\" \"$7\" \"$8\" \"$9\" \"${{10}}\" \"${{11}}\" \"${{12}}\" "
            f"{shlex.quote(tmp_dir + '/out/aget_wrap.elf')} {shlex.quote(tmp_dir + '/out/sw_wrap.elf')} {shlex.quote(tmp_dir + '/out/gfx_ret.elf')} "
            f"\"${{13}}\" \"${{14}}\" \"${{15}}\"\n"
            f"for irf in d_insns.ir loop.ir div.ir sw.ir arr.ir empty_void.ir sw_chunk.ir; do\n"
            f"  echo \"===IR:$irf===\"\n"
            f"  cat {shlex.quote(tmp_dir + '/out')}/\"$irf\"\n"
            f"done\n"
        )
        r_full = run_sh(run_full)
        if r_full.returncode != 0:
            return False, f"full E2E / AArch64 diff failed ({r_full.returncode}): {r_full.stdout}\n{r_full.stderr}"

        chunks = r_full.stdout.split("===IR:")
        for ch in chunks[1:]:
            nl = ch.find("\n")
            ir_name = ch[:nl].replace("===", "").strip()
            ir_txt = ch[nl + 1:]
            errs = ebnf.validate_module(ir_txt, enforce_dex_policies=True, enforce_canonical_types=True)
            if errs:
                return False, f"lowered IR {ir_name} failed EBNF: {errs}"

        killed = 0
        j_old2 = "if first_sig != ZIP_LFH_SIG {"
        j_old3 = "if total_entries_bytes != cd_off {"
        j_new2 = "if false {"
        for mname, rel_file, old_s, new_s in mutants:
            mut_script = (
                f"set -u\n"
                f"STAVE=$(find {shlex.quote(tmp_dir + '/stave')} -type f -name stave -path '*/bin/*' | head -n 1)\n"
                f"cp -a {shlex.quote(tmp_dir + '/ws/' + rel_file)} {shlex.quote(tmp_dir + '/out/orig.stv')} || exit 2\n"
                f"python3 -c 'import sys; p=sys.argv[1]; s=open(p).read(); assert sys.argv[2] in s; open(p,\"w\").write(s.replace(sys.argv[2], sys.argv[3], 1))' {shlex.quote(tmp_dir + '/ws/' + rel_file)} {shlex.quote(old_s)} {shlex.quote(new_s)} || exit 2\n"
                f"if [ {shlex.quote(mname)} = 'zip_skip_janus' ]; then\n"
                f"  python3 -c 'import sys; p=sys.argv[1]; s=open(p).read(); assert sys.argv[2] in s; s=s.replace(sys.argv[2], sys.argv[4], 1); assert sys.argv[3] in s; open(p,\"w\").write(s.replace(sys.argv[3], sys.argv[4], 1))' {shlex.quote(tmp_dir + '/ws/' + rel_file)} {shlex.quote(j_old2)} {shlex.quote(j_old3)} {shlex.quote(j_new2)} || exit 2\n"
                f"fi\n"
                f"cd {shlex.quote(tmp_dir + '/ws')}\n"
                f"\"$STAVE\" build test_art_2b --target aarch64-linux -o {shlex.quote(tmp_dir + '/out/mut_exe')} >/dev/null 2>&1\n"
                f"RC_B=$?\n"
                f"if [ \"$RC_B\" -eq 0 ]; then\n"
                f"  {shlex.quote(tmp_dir + '/out/mut_exe')} >/dev/null 2>&1\n"
                f"  RC_R=$?\n"
                f"else\n"
                f"  RC_R=1\n"
                f"fi\n"
                f"mv {shlex.quote(tmp_dir + '/out/orig.stv')} {shlex.quote(tmp_dir + '/ws/' + rel_file)} || exit 2\n"
                f"if [ \"$RC_B\" -eq 0 ] && [ \"$RC_R\" -eq 0 ]; then\n"
                f"  echo \"SURVIVED:{mname}\"; exit 1\n"
                f"fi\n"
                f"exit 0\n"
            )
            r_mut = run_sh(mut_script)
            if r_mut.returncode != 0:
                return False, f"mutant failed/survived ({mname}): {r_mut.stdout}\n{r_mut.stderr}"
            killed += 1

        return True, f"5/5 diff DEX->ELF64 (with armed safepoints) + 5/5 EBNF + full BREDBND1/ZIP/ML-DSA-87/gfx2d/ramfb/binder/jni E2E PASS, {killed}/{len(mutants)} mutants KILLED"
    finally:
        run_sh(f"rm -rf {shlex.quote(tmp_dir)}")


def main(argv):
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument("--require-stave", action="store_true")
    parser.add_argument("--skip-stave", action="store_true")
    args = parser.parse_args(argv[1:])

    errs = audit_hygiene()
    if errs:
        for e in errs:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    if not args.skip_stave:
        arch = find_cached_stave_archive()
        if arch is None:
            if args.require_stave:
                print("FAIL: pinned stave archive not found", file=sys.stderr)
                return 1
            print("stave_e2e: skipped (cached pinned stave archive not present)")
        else:
            vec = build_test_vectors()
            ok, msg = run_lima_e2e_and_mutants(arch, vec)
            print(msg)
            if not ok:
                return 1

    print("verify_art_aot_pipeline_mutants: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
