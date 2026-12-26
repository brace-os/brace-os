import argparse
import hashlib
import io
import json
import os
import platform
import select
import shlex
import shutil
import socket
import struct
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
import urllib.request
import zlib

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
MANIFEST_PATH = os.path.join(ROOT, "stave-toolchain.toml")
PNG_SIG = b"\x89PNG\r\n\x1a\n"

PRESET_FILES = (
    (0, "01_lock_screen.png"),
    (1, "02_home_launcher.png"),
    (2, "03_system_settings.png"),
    (3, "04_camera_privacy_hud.png"),
    (4, "05_quick_settings_killswitch.png"),
    (5, "06_clef_pdf_viewer.png"),
    (6, "07_apk_installer_mldsa87.png"),
    (7, "08_split_screen.png"),
    (8, "09_predictive_back.png"),
)

SCALE_SPECS = {
    1: (360, 800, 256),
    2: (720, 1600, 512),
    3: (1080, 2400, 768),
}

QEMU_WIDTH = 540
QEMU_HEIGHT = 1200
QEMU_SCALE_Q8 = 384
PT_LOAD = 1
PF_X = 1
PF_W = 2


def png_chunk(tag, payload):
    body = tag + payload
    crc = zlib.crc32(body) & 0xFFFFFFFF
    return struct.pack(">I", len(payload)) + body + struct.pack(">I", crc)


def encode_rgb_png(width, height, rgb_bytes):
    expected = width * height * 3
    if len(rgb_bytes) != expected:
        raise RuntimeError(f"RGB buffer size mismatch: got {len(rgb_bytes)}, expected {expected}")
    stride = width * 3
    raw = bytearray((stride + 1) * height)
    dst = 0
    src = 0
    for _ in range(height):
        raw[dst] = 0
        raw[dst + 1:dst + 1 + stride] = rgb_bytes[src:src + stride]
        dst += stride + 1
        src += stride
    ihdr = struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)
    idat = zlib.compress(bytes(raw), level=6)
    return PNG_SIG + png_chunk(b"IHDR", ihdr) + png_chunk(b"IDAT", idat) + png_chunk(b"IEND", b"")


def parse_ppm_p6(path):
    with open(path, "rb") as fh:
        data = fh.read()
    pos = 0
    n = len(data)
    tokens = []
    while len(tokens) < 4:
        while pos < n and data[pos] in b" \t\r\n":
            pos += 1
        if pos >= n:
            raise RuntimeError(f"truncated PPM header in {path}")
        if data[pos] == 35:
            while pos < n and data[pos] != 10:
                pos += 1
            continue
        start = pos
        while pos < n and data[pos] not in b" \t\r\n":
            pos += 1
        tokens.append(data[start:pos].decode("ascii"))
    if tokens[0] != "P6":
        raise RuntimeError(f"unsupported PPM format {tokens[0]} in {path}")
    width = int(tokens[1])
    height = int(tokens[2])
    maxval = int(tokens[3])
    if maxval != 255:
        raise RuntimeError(f"unsupported PPM maxval {maxval} in {path}")
    if pos < n and data[pos] in b" \t\r\n":
        pos += 1
    expected = width * height * 3
    pixels = data[pos:pos + expected]
    if len(pixels) != expected:
        raise RuntimeError(f"truncated PPM body in {path}: got {len(pixels)}, expected {expected}")
    return width, height, pixels


def verify_png_file(path, exp_w, exp_h):
    with open(path, "rb") as fh:
        data = fh.read()
    if len(data) < 33:
        raise RuntimeError(f"PNG file too small: {path}")
    if data[:8] != PNG_SIG:
        raise RuntimeError(f"invalid PNG signature: {path}")
    ihdr_len, ihdr_tag = struct.unpack_from(">I4s", data, 8)
    if ihdr_len != 13 or ihdr_tag != b"IHDR":
        raise RuntimeError(f"invalid PNG IHDR chunk: {path}")
    w, h = struct.unpack_from(">II", data, 16)
    if w != exp_w or h != exp_h:
        raise RuntimeError(f"PNG dimension mismatch in {path}: got {w}x{h}, expected {exp_w}x{exp_h}")
    return hashlib.sha384(data).hexdigest()


def load_toolchain():
    with open(MANIFEST_PATH, "rb") as fh:
        data = tomllib.load(fh)
    return data["toolchain"], data["archives"]


def find_host_tool(env_name, candidates):
    override = os.environ.get(env_name)
    if override:
        return override
    search_path = os.pathsep.join([
        os.environ.get("PATH", ""),
        "/opt/homebrew/opt/llvm/bin",
        "/opt/homebrew/bin",
        "/usr/local/bin",
        "/usr/bin",
    ])
    for name in candidates:
        found = shutil.which(name, path=search_path)
        if found:
            return found
    raise RuntimeError(f"required tool not found ({env_name}): {candidates}")


def select_archive_key(host_os, lima_vm):
    if host_os == "Linux":
        machine = platform.machine().lower()
    elif host_os == "Darwin":
        res = subprocess.run(
            ["limactl", "shell", lima_vm, "--", "uname", "-m"],
            capture_output=True,
            text=True,
            check=True,
        )
        machine = res.stdout.strip().lower()
    else:
        raise RuntimeError(f"unsupported host OS: {host_os}")
    if machine in ("x86_64", "amd64"):
        return "x86_64_linux"
    if machine in ("aarch64", "arm64"):
        return "aarch64_linux"
    raise RuntimeError(f"unsupported architecture: {machine}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def locate_pinned_archive(toolchain, archives, host_os, lima_vm):
    key = select_archive_key(host_os, lima_vm)
    archive = archives[key]
    cache_root = os.path.join(os.path.expanduser("~"), ".cache", "brace-os", "stave")
    tag_dir = os.path.join(cache_root, toolchain["tag"])
    os.makedirs(tag_dir, exist_ok=True)
    archive_path = os.path.join(tag_dir, archive["asset"])
    expected_sha = archive["sha256"].lower()
    if os.path.isfile(archive_path):
        actual_sha = sha256_file(archive_path)
        if actual_sha != expected_sha:
            raise RuntimeError(
                f"cached archive SHA-256 mismatch for {archive['asset']}: expected {expected_sha}, got {actual_sha}"
            )
        return archive_path, archive
    url = f"https://github.com/{toolchain['repo']}/releases/download/{toolchain['tag']}/{archive['asset']}"
    fd, tmp_path = tempfile.mkstemp(prefix=".dl-", dir=tag_dir)
    os.close(fd)
    try:
        with urllib.request.urlopen(url) as resp, open(tmp_path, "wb") as out:
            shutil.copyfileobj(resp, out)
        actual_sha = sha256_file(tmp_path)
        if actual_sha != expected_sha:
            raise RuntimeError(
                f"downloaded archive SHA-256 mismatch for {archive['asset']}: expected {expected_sha}, got {actual_sha}"
            )
        os.replace(tmp_path, archive_path)
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)
    return archive_path, archive


def render_gallery_main_stv(width, height, scale_q8, out_prefix):
    pixels = width * height
    rgb_bytes = pixels * 3
    lines = [
        "import phone_runtime;",
        "import std.io;",
        "import std.vec;",
        "",
        "fn write_preset_rgb(rt: &mut phone_runtime.PhoneUiRuntime, fb: &mut vec.Vec<u32>, rgb: &mut vec.Vec<u8>, preset: u32, path: &str) {",
        "    phone_runtime.runtime_load_preset_scene(rt, preset);",
        "    let fb_slice = fb.as_mut_slice();",
        "    let _ = phone_runtime.runtime_render_frame(rt, fb_slice);",
        "    let total = fb_slice.len();",
        "    let rgb_slice = rgb.as_mut_slice();",
        "    let mut i: usize = 0usize;",
        "    while i < total {",
        "        let px = fb_slice[i];",
        "        let base = i * 3usize;",
        "        rgb_slice[base] = ((px >> 16u32) & 0xFFu32) as% u8;",
        "        rgb_slice[base + 1usize] = ((px >> 8u32) & 0xFFu32) as% u8;",
        "        rgb_slice[base + 2usize] = (px & 0xFFu32) as% u8;",
        "        i = i + 1usize;",
        "    }",
        "    match io.write_file(path, rgb.as_slice()) {",
        "        Result.Ok(()) => {}",
        "        Result.Err(_) => {",
        '            io.eprint("gallery write_file failed\\n");',
        "        }",
        "    }",
        "}",
        "",
        "pub fn main() {",
        f"    let mut fb = vec.Vec::<u32>.zeroed({pixels}usize);",
        f"    let mut rgb = vec.Vec::<u8>.zeroed({rgb_bytes}usize);",
        f"    let mut rt = phone_runtime.runtime_init({width}u32, {height}u32, {width}u32, {scale_q8}u32);",
    ]
    for preset_id, _ in PRESET_FILES:
        lines.append(
            f'    write_preset_rgb(&mut rt, &mut fb, &mut rgb, {preset_id}u32, "{out_prefix}/preset_{preset_id}.rgb");'
        )
    lines.append("}")
    return "\n".join(lines) + "\n"


def render_gallery_toml():
    return "\n".join([
        'name = "ui_gallery_runner"',
        'kind = "bin"',
        "",
        "[dependencies]",
        'phone_runtime = { path = "../ui/phone_runtime" }',
        "",
    ])


def run_gallery_linux(archive_path, host_target, width, height, scale_q8, out_dir):
    with tempfile.TemporaryDirectory(prefix="brace-ui-gal-") as tmp:
        stave_dir = os.path.join(tmp, "stave")
        ws_dir = os.path.join(tmp, "ws")
        gal_dir = os.path.join(ws_dir, "gallery")
        src_dir = os.path.join(gal_dir, "src")
        rgb_dir = os.path.join(tmp, "rgb")
        os.makedirs(stave_dir, exist_ok=True)
        os.makedirs(src_dir, exist_ok=True)
        os.makedirs(rgb_dir, exist_ok=True)
        with tarfile.open(archive_path, "r:xz") as tf:
            tf.extractall(stave_dir, filter="data")
        stave_bin = None
        for cur, _, files in os.walk(stave_dir):
            if "stave" in files and os.path.basename(cur) == "bin":
                stave_bin = os.path.join(cur, "stave")
                break
        if stave_bin is None:
            raise RuntimeError("missing bin/stave in pinned archive")
        for sub in ("ui", "ux", "uitest"):
            src_sub = os.path.join(ROOT, sub)
            if os.path.isdir(src_sub):
                shutil.copytree(src_sub, os.path.join(ws_dir, sub))
        with open(os.path.join(gal_dir, "stave.toml"), "w", encoding="utf-8") as fh:
            fh.write(render_gallery_toml())
        with open(os.path.join(src_dir, "main.stv"), "w", encoding="utf-8") as fh:
            fh.write(render_gallery_main_stv(width, height, scale_q8, rgb_dir))
        bin_path = os.path.join(tmp, "gallery_bin")
        res = subprocess.run(
            [stave_bin, "build", "gallery", "--release", "--target", host_target, "-o", bin_path],
            cwd=ws_dir,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"gallery build failed:\n{res.stdout}\n{res.stderr}")
        run_res = subprocess.run([bin_path], cwd=ws_dir, capture_output=True, text=True)
        if run_res.returncode != 0:
            raise RuntimeError(f"gallery execution failed:\n{run_res.stdout}\n{run_res.stderr}")
        os.makedirs(out_dir, exist_ok=True)
        raw_frames = {}
        for preset_id, fname in PRESET_FILES:
            rgb_path = os.path.join(rgb_dir, f"preset_{preset_id}.rgb")
            with open(rgb_path, "rb") as fh:
                raw_frames[fname] = fh.read()
        return raw_frames


def run_gallery_lima(archive_path, host_target, width, height, scale_q8, lima_vm):
    toml_text = render_gallery_toml()
    q_archive = shlex.quote(archive_path)
    q_root = shlex.quote(ROOT)
    q_target = shlex.quote(host_target)
    main_template = render_gallery_main_stv(width, height, scale_q8, "__RGB_DIR__")
    q_toml = shlex.quote(toml_text)
    q_main_tpl = shlex.quote(main_template)
    script = "\n".join([
        "set -eu",
        "TMP=$(mktemp -d /tmp/brace-ui-gal-XXXXXX)",
        "trap 'rm -rf \"$TMP\"' EXIT",
        "mkdir -p \"$TMP/stave\" \"$TMP/ws/gallery/src\" \"$TMP/rgb\"",
        f"tar -xJf {q_archive} -C \"$TMP/stave\" >&2",
        "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)",
        "if [ -z \"$STAVE\" ]; then echo 'missing bin/stave' >&2; exit 2; fi",
        "for d in ui ux uitest; do",
        f"  if [ -d {q_root}/\"$d\" ]; then cp -a {q_root}/\"$d\" \"$TMP/ws/$d\"; fi",
        "done",
        f"printf '%s' {q_toml} > \"$TMP/ws/gallery/stave.toml\"",
        f"printf '%s' {q_main_tpl} | sed \"s|__RGB_DIR__|$TMP/rgb|g\" > \"$TMP/ws/gallery/src/main.stv\"",
        "cd \"$TMP/ws\"",
        f"\"$STAVE\" build gallery --release --target {q_target} -o \"$TMP/gallery_bin\" >&2",
        "\"$TMP/gallery_bin\" >&2",
        "tar -cf - -C \"$TMP/rgb\" .",
    ])
    res = subprocess.run(
        ["limactl", "shell", lima_vm, "--", "sh", "-c", script],
        capture_output=True,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Lima gallery run failed:\n{res.stderr.decode('utf-8', errors='replace')}")
    raw_frames = {}
    with tarfile.open(fileobj=io.BytesIO(res.stdout), mode="r:") as tf:
        for preset_id, fname in PRESET_FILES:
            member = tf.extractfile(f"./preset_{preset_id}.rgb")
            if member is None:
                member = tf.extractfile(f"preset_{preset_id}.rgb")
            if member is None:
                raise RuntimeError(f"missing rendered preset_{preset_id}.rgb from Lima run")
            raw_frames[fname] = member.read()
    return raw_frames


def cmd_gallery(args):
    width, height, scale_q8 = SCALE_SPECS[args.scale]
    out_dir = os.path.abspath(args.out_dir)
    os.makedirs(out_dir, exist_ok=True)
    toolchain, archives = load_toolchain()
    host_os = platform.system()
    lima_vm = os.environ.get("BRACE_LIMA_VM", "default")
    archive_path, archive = locate_pinned_archive(toolchain, archives, host_os, lima_vm)
    host_target = archive["target"]
    if host_os == "Linux":
        raw_frames = run_gallery_linux(archive_path, host_target, width, height, scale_q8, out_dir)
    else:
        raw_frames = run_gallery_lima(archive_path, host_target, width, height, scale_q8, lima_vm)
    hashes = []
    any_nonzero = False
    for _, fname in PRESET_FILES:
        rgb = raw_frames[fname]
        if any(rgb):
            any_nonzero = True
        png_bytes = encode_rgb_png(width, height, rgb)
        png_path = os.path.join(out_dir, fname)
        with open(png_path, "wb") as fh:
            fh.write(png_bytes)
        digest = verify_png_file(png_path, width, height)
        hashes.append(digest)
    distinct = len(set(hashes))
    if any_nonzero or args.strict:
        if distinct != len(PRESET_FILES):
            raise RuntimeError(f"expected {len(PRESET_FILES)} distinct preset scene hashes, got {distinct}")
        print(f"[GALLERY] mode=integrated presets=9/9 distinct={distinct}/9 size={width}x{height} out={out_dir} PASS")
    else:
        print(f"[WARN] skeleton_mode=true distinct_hashes={distinct}/9 (all-zero frames from Phase 0 skeletons)")
        print(f"[GALLERY] mode=skeleton presets=9/9 distinct={distinct}/9 size={width}x{height} out={out_dir} PASS")
    return 0


def render_entry_s():
    return "\n".join([
        '.section .text.boot, "ax", %progbits',
        ".global __brace_asm_boot",
        ".balign 4",
        "__brace_asm_boot:",
        "    mrs x0, mpidr_el1",
        "    and x0, x0, 0xFF",
        "    cbnz x0, .L_park",
        "    mrs x1, currentel",
        "    lsr x1, x1, 2",
        "    cmp x1, 2",
        "    b.ne .L_at_el1",
        "    mov x2, 0x80000000",
        "    msr hcr_el2, x2",
        "    msr hstr_el2, xzr",
        "    msr cptr_el2, xzr",
        "    mov x2, 3",
        "    msr cnthctl_el2, x2",
        "    msr cntvoff_el2, xzr",
        "    mov x2, 0x0800",
        "    movk x2, 0x3050, lsl 16",
        "    msr sctlr_el1, x2",
        "    adr x2, .L_at_el1",
        "    msr elr_el2, x2",
        "    mov x2, 0x3c5",
        "    msr spsr_el2, x2",
        "    isb",
        "    eret",
        ".L_at_el1:",
        "    mov x2, 0x300000",
        "    msr cpacr_el1, x2",
        "    isb",
        "    adrp x3, __brace_bss_start",
        "    add x3, x3, :lo12:__brace_bss_start",
        "    adrp x4, __brace_bss_end",
        "    add x4, x4, :lo12:__brace_bss_end",
        ".L_zero:",
        "    cmp x3, x4",
        "    b.hs .L_zero_done",
        "    str xzr, [x3], 8",
        "    b .L_zero",
        ".L_zero_done:",
        "    adrp x7, __brace_l1_pt",
        "    add x7, x7, :lo12:__brace_l1_pt",
        "    adrp x8, __brace_l2_pt",
        "    add x8, x8, :lo12:__brace_l2_pt",
        "    mov x9, 0x0409",
        "    movk x9, 0x0060, lsl 48",
        "    str x9, [x7, 0]",
        "    orr x9, x8, 3",
        "    str x9, [x7, 8]",
        "    adrp x9, __brace_l3_pt0",
        "    add x9, x9, :lo12:__brace_l3_pt0",
        "    orr x10, x9, 3",
        "    str x10, [x8, 0]",
        "    adrp x15, __brace_l3_pt1",
        "    add x15, x15, :lo12:__brace_l3_pt1",
        "    orr x10, x15, 3",
        "    str x10, [x8, 8]",
        "    adrp x16, __brace_mem_layout",
        "    add x16, x16, :lo12:__brace_mem_layout",
        "    ldp x19, x20, [x16, 0]",
        "    ldp x21, x22, [x16, 16]",
        "    ldp x23, x24, [x16, 32]",
        "    mov x25, 0x0783",
        "    movk x25, 0x0060, lsl 48",
        "    mov x26, 0x0783",
        "    movk x26, 0x0040, lsl 48",
        "    mov x27, 0x0703",
        "    movk x27, 0x0060, lsl 48",
        "    mov x15, x9",
        "    mov x9, 0",
        "    movk x9, 0x4000, lsl 16",
        "    mov x12, 0x1000",
        "    mov x13, 0",
        ".L_l3_loop:",
        "    mov x14, xzr",
        "    cmp x9, x19",
        "    b.lo .L_chk_rx",
        "    cmp x9, x20",
        "    b.hs .L_chk_rx",
        "    orr x14, x9, x25",
        "    b .L_l3_store",
        ".L_chk_rx:",
        "    cmp x9, x21",
        "    b.lo .L_chk_rw",
        "    cmp x9, x22",
        "    b.hs .L_chk_rw",
        "    orr x14, x9, x26",
        "    b .L_l3_store",
        ".L_chk_rw:",
        "    cmp x9, x23",
        "    b.lo .L_l3_store",
        "    cmp x9, x24",
        "    b.hs .L_l3_store",
        "    orr x14, x9, x27",
        ".L_l3_store:",
        "    str x14, [x15, x13, lsl 3]",
        "    add x9, x9, x12",
        "    add x13, x13, 1",
        "    cmp x13, 1024",
        "    b.lo .L_l3_loop",
        "    mov x9, 0",
        "    movk x9, 0x43e0, lsl 16",
        "    mov x12, 0x200000",
        "    mov x10, 0x0705",
        "    movk x10, 0x0060, lsl 48",
        "    mov x13, 31",
        ".L_l2_nc:",
        "    orr x14, x9, x10",
        "    str x14, [x8, x13, lsl 3]",
        "    add x9, x9, x12",
        "    add x13, x13, 1",
        "    cmp x13, 256",
        "    b.lo .L_l2_nc",
        "    mov x11, 0x44ff",
        "    msr mair_el1, x11",
        "    mov x11, 0x3519",
        "    movk x11, 0x0080, lsl 16",
        "    movk x11, 0x0002, lsl 32",
        "    msr tcr_el1, x11",
        "    msr ttbr0_el1, x7",
        "    dsb ish",
        "    tlbi vmalle1",
        "    dsb ish",
        "    isb",
        "    mov x11, 0x1805",
        "    movk x11, 0x3058, lsl 16",
        "    msr sctlr_el1, x11",
        "    isb",
        "    adrp x5, __brace_tls",
        "    add x5, x5, :lo12:__brace_tls",
        "    msr tpidr_el1, x5",
        "    adrp x6, __brace_stack_top",
        "    add x6, x6, :lo12:__brace_stack_top",
        "    mov sp, x6",
        "    bl brace_qemu_ui_main",
        ".L_park:",
        "    wfe",
        "    b .L_park",
        '.section .rodata.brace_boot, "a", %progbits',
        ".balign 8",
        ".global __brace_mem_layout",
        "__brace_mem_layout:",
        "    .quad 0, 0, 0, 0, 0, 0",
        '.section .bss.brace_boot, "aw", %nobits',
        ".balign 4096",
        "__brace_bss_start:",
        "__brace_l1_pt:",
        "    .skip 4096",
        "__brace_l2_pt:",
        "    .skip 4096",
        "__brace_l3_pt0:",
        "    .skip 4096",
        "__brace_l3_pt1:",
        "    .skip 4096",
        "__brace_tls:",
        "    .skip 4096",
        "__brace_stack_bottom:",
        "    .skip 65536",
        "__brace_stack_top:",
        "__brace_bss_end:",
        "",
    ])


def render_os_bin_toml():
    return "\n".join([
        'name = "brace_qemu_ui"',
        'kind = "bin"',
        "",
        "[dependencies]",
        'hal = { path = "../kernel/hal" }',
        'pl011 = { path = "../drivers/pl011" }',
        'ramfb = { path = "../mobile/ramfb" }',
        'virtio_input = { path = "../mobile/virtio_input" }',
        'phone_runtime = { path = "../ui/phone_runtime" }',
        "",
    ])


def render_os_bin_stv(fb_w=QEMU_WIDTH, fb_h=QEMU_HEIGHT, scale_q8=QEMU_SCALE_Q8):
    fb_pixels = fb_w * fb_h
    return "\n".join([
        "import hal.barriers;",
        "import hal.dma_ring;",
        "import hal.mmio;",
        "import pl011;",
        "import ramfb;",
        "import virtio_input;",
        "import phone_runtime;",
        "import std.mem;",
        "",
        "const FB_PHYS_ADDR: usize = 0x4400_0000usize;",
        f"const FB_W: u32 = {fb_w}u32;",
        f"const FB_H: u32 = {fb_h}u32;",
        f"const FB_STRIDE_BYTES: u32 = {fb_w * 4}u32;",
        f"const FB_SCALE_Q8: u32 = {scale_q8}u32;",
        f"const FB_PIXELS: usize = {fb_pixels}usize;",
        "const DESC_ADDR: usize = 0x43F0_0000usize;",
        "const CFG_ADDR: usize = 0x43F0_0100usize;",
        "const DIR_ADDR: usize = 0x43F0_1000usize;",
        "const DIR_BYTES: usize = 4096usize;",
        "const VMMIO_BUS_BASE: usize = 0x0A00_0000usize;",
        "const VMMIO_SLOT_STRIDE: usize = 0x200usize;",
        "const VMMIO_BUS_SPAN: usize = 0x4000usize;",
        "const VINPUT_DMA_BASE: usize = 0x43E0_0000usize;",
        "const VINPUT_DMA_STRIDE: usize = 0x4000usize;",
        "const VINPUT_QSIZE: u32 = 16u32;",
        "const VINPUT_QMASK: u16 = 15u16;",
        "const VINPUT_DESC_OFF: usize = 0x0000usize;",
        "const VINPUT_AVAIL_OFF: usize = 0x1000usize;",
        "const VINPUT_USED_OFF: usize = 0x2000usize;",
        "const VINPUT_EV_OFF: usize = 0x3000usize;",
        "const VMMIO_MAGIC: u32 = 0x7472_6976u32;",
        "const VMMIO_VER_MOD: u32 = 2u32;",
        "const VREG_MAGIC: usize = 0x000usize;",
        "const VREG_VER: usize = 0x004usize;",
        "const VREG_DEV_ID: usize = 0x008usize;",
        "const VREG_DEV_FEAT: usize = 0x010usize;",
        "const VREG_DEV_FEAT_SEL: usize = 0x014usize;",
        "const VREG_DRV_FEAT: usize = 0x020usize;",
        "const VREG_DRV_FEAT_SEL: usize = 0x024usize;",
        "const VREG_Q_SEL: usize = 0x030usize;",
        "const VREG_Q_NUM_MAX: usize = 0x034usize;",
        "const VREG_Q_NUM: usize = 0x038usize;",
        "const VREG_Q_READY: usize = 0x044usize;",
        "const VREG_Q_NOTIFY: usize = 0x050usize;",
        "const VREG_IRQ_STATUS: usize = 0x060usize;",
        "const VREG_IRQ_ACK: usize = 0x064usize;",
        "const VREG_STATUS: usize = 0x070usize;",
        "const VREG_Q_DESC_LO: usize = 0x080usize;",
        "const VREG_Q_DESC_HI: usize = 0x084usize;",
        "const VREG_Q_DRV_LO: usize = 0x090usize;",
        "const VREG_Q_DRV_HI: usize = 0x094usize;",
        "const VREG_Q_DEV_LO: usize = 0x0A0usize;",
        "const VREG_Q_DEV_HI: usize = 0x0A4usize;",
        "const VSTAT_ACK: u32 = 1u32;",
        "const VSTAT_DRV: u32 = 2u32;",
        "const VSTAT_OK: u32 = 4u32;",
        "const VSTAT_FEAT_OK: u32 = 8u32;",
        "const VSTAT_FAILED: u32 = 128u32;",
        "const BTN_LEFT_CODE: u16 = 0x110u16;",
        "",
        "struct VirtioInputSlot {",
        "    pub active: bool,",
        "    pub bar_off: usize,",
        "    pub dma_base: usize,",
        "    pub slot_id: u32,",
        "    pub avail_idx: u16,",
        "    pub used_cons: u16,",
        "}",
        "",
        "impl Copy for VirtioInputSlot {}",
        "",
        "fn empty_vinput_slot() -> VirtioInputSlot {",
        "    return VirtioInputSlot.{",
        "        active: false,",
        "        bar_off: 0usize,",
        "        dma_base: 0usize,",
        "        slot_id: 0u32,",
        "        avail_idx: 0u16,",
        "        used_cons: 0u16,",
        "    };",
        "}",
        "",
        "fn read_be32_at(reg: &dma_ring.DmaRegion, off: usize) -> u32 {",
        "    let b0 = match reg.read_once_u8(off) { Result.Ok(v) => v as u32, Result.Err(_) => 0u32 };",
        "    let b1 = match reg.read_once_u8(off + 1usize) { Result.Ok(v) => v as u32, Result.Err(_) => 0u32 };",
        "    let b2 = match reg.read_once_u8(off + 2usize) { Result.Ok(v) => v as u32, Result.Err(_) => 0u32 };",
        "    let b3 = match reg.read_once_u8(off + 3usize) { Result.Ok(v) => v as u32, Result.Err(_) => 0u32 };",
        "    return (b0 << 24u32) | (b1 << 16u32) | (b2 << 8u32) | b3;",
        "}",
        "",
        "fn read_be16_at(reg: &dma_ring.DmaRegion, off: usize) -> u16 {",
        "    let b0 = match reg.read_once_u8(off) { Result.Ok(v) => v as u16, Result.Err(_) => 0u16 };",
        "    let b1 = match reg.read_once_u8(off + 1usize) { Result.Ok(v) => v as u16, Result.Err(_) => 0u16 };",
        "    return (b0 << 8u16) | b1;",
        "}",
        "",
        "fn find_ramfb_selector(fw: &ramfb.FwCfgBar) -> Option<u16> {",
        "    let dir_opt = dma_ring.claim_dma_region(2u32, DIR_ADDR, DIR_BYTES, 1u64, DIR_ADDR as u64, 0u32);",
        "    match dir_opt {",
        "        Option.Some(dir) => {",
        "            let access = ramfb.make_fw_cfg_dma_access(",
        "                ramfb.FW_CFG_FILE_DIR,",
        "                ramfb.FW_CFG_DMA_CTL_SELECT | ramfb.FW_CFG_DMA_CTL_READ,",
        "                DIR_BYTES as% u32,",
        "                DIR_ADDR as u64,",
        "            );",
        "            match fw.submit_dma_blocking(DESC_ADDR, DESC_ADDR as u64, access, true, ramfb.DEFAULT_DMA_POLL_LIMIT) {",
        "                Result.Ok(()) => {}",
        "                Result.Err(_) => { return Option.None; }",
        "            }",
        "            let count = read_be32_at(&dir, 0usize);",
        "            let max_entries = (DIR_BYTES - 4usize) / 64usize;",
        "            let n = if (count as usize) < max_entries then count as usize else max_entries;",
        "            let mut idx: usize = 0usize;",
        "            while idx < n {",
        "                let base = 4usize + (idx * 64usize);",
        "                let mut name: [u8; 56] = [0u8; 56];",
        "                let mut k: usize = 0usize;",
        "                while k < 56usize {",
        "                    name[k] = match dir.read_once_u8(base + 8usize + k) { Result.Ok(v) => v, Result.Err(_) => 0u8 };",
        "                    k = k + 1usize;",
        "                }",
        "                if ramfb.name_is_etc_ramfb(&name) {",
        "                    return Option.Some(read_be16_at(&dir, base + 4usize));",
        "                }",
        "                idx = idx + 1usize;",
        "            }",
        "            return Option.None;",
        "        }",
        "        Option.None => { return Option.None; }",
        "    }",
        "}",
        "",
        "fn init_ramfb_scanout() -> bool {",
        "    match ramfb.FwCfgBar.new(ramfb.FW_CFG_BASE, ramfb.FW_CFG_SPAN) {",
        "        Result.Ok(fw) => {",
        "            match find_ramfb_selector(&fw) {",
        "                Option.Some(sel) => {",
        "                    let cfg = ramfb.make_ramfb_cfg(FB_PHYS_ADDR as u64, FB_W, FB_H, FB_STRIDE_BYTES);",
        "                    match fw.configure_ramfb(sel, cfg, DESC_ADDR, DESC_ADDR as u64, CFG_ADDR, CFG_ADDR as u64, true, ramfb.DEFAULT_DMA_POLL_LIMIT) {",
        "                        Result.Ok(()) => { return true; }",
        "                        Result.Err(_) => { return false; }",
        "                    }",
        "                }",
        "                Option.None => { return false; }",
        "            }",
        "        }",
        "        Result.Err(_) => { return false; }",
        "    }",
        "}",
        "",
        "fn init_one_vinput(bus: &mmio.MmioRegion, bar_off: usize, dev_idx: usize) -> Option<VirtioInputSlot> {",
        "    let mut bar = *bus;",
        "    match bus.subregion(bar_off, VMMIO_SLOT_STRIDE) {",
        "        Result.Ok(r) => { bar = r; }",
        "        Result.Err(_) => { return Option.None; }",
        "    }",
        "    let magic = match bar.read_u32(VREG_MAGIC) { Result.Ok(v) => v, Result.Err(_) => 0u32 };",
        "    let ver = match bar.read_u32(VREG_VER) { Result.Ok(v) => v, Result.Err(_) => 0u32 };",
        "    let dev_id = match bar.read_u32(VREG_DEV_ID) { Result.Ok(v) => v, Result.Err(_) => 0u32 };",
        "    if magic != VMMIO_MAGIC || ver != VMMIO_VER_MOD || dev_id != virtio_input.VIRTIO_DEV_INPUT {",
        "        return Option.None;",
        "    }",
        "    let dma_base = VINPUT_DMA_BASE + (dev_idx * VINPUT_DMA_STRIDE);",
        "    let slot_id = 10u32 + (dev_idx as% u32);",
        "    match dma_ring.claim_dma_region(slot_id, dma_base, VINPUT_DMA_STRIDE, 1u64, dma_base as u64, 0u32) {",
        "        Option.Some(dma) => {",
        "            let mut zoff: usize = 0usize;",
        "            while zoff < VINPUT_DMA_STRIDE {",
        "                let _ = dma.write_once_u32(zoff, 0u32);",
        "                zoff = zoff + 4usize;",
        "            }",
        "            let _ = bar.write_u32(VREG_STATUS, 0u32);",
        "            barriers.dsb_oshst();",
        "            let _ = bar.write_u32(VREG_STATUS, VSTAT_ACK);",
        "            let _ = bar.write_u32(VREG_STATUS, VSTAT_ACK | VSTAT_DRV);",
        "            let _ = bar.write_u32(VREG_DEV_FEAT_SEL, 1u32);",
        "            let feat_hi = match bar.read_u32(VREG_DEV_FEAT) { Result.Ok(v) => v, Result.Err(_) => 0u32 };",
        "            if (feat_hi & 1u32) == 0u32 {",
        "                let _ = bar.write_u32(VREG_STATUS, VSTAT_FAILED);",
        "                return Option.None;",
        "            }",
        "            let _ = bar.write_u32(VREG_DRV_FEAT_SEL, 0u32);",
        "            let _ = bar.write_u32(VREG_DRV_FEAT, 0u32);",
        "            let _ = bar.write_u32(VREG_DRV_FEAT_SEL, 1u32);",
        "            let _ = bar.write_u32(VREG_DRV_FEAT, 1u32);",
        "            let _ = bar.write_u32(VREG_STATUS, VSTAT_ACK | VSTAT_DRV | VSTAT_FEAT_OK);",
        "            let st_chk = match bar.read_u32(VREG_STATUS) { Result.Ok(v) => v, Result.Err(_) => 0u32 };",
        "            if (st_chk & VSTAT_FEAT_OK) == 0u32 {",
        "                let _ = bar.write_u32(VREG_STATUS, VSTAT_FAILED);",
        "                return Option.None;",
        "            }",
        "            let _ = bar.write_u32(VREG_Q_SEL, 0u32);",
        "            let max_q = match bar.read_u32(VREG_Q_NUM_MAX) { Result.Ok(v) => v, Result.Err(_) => 0u32 };",
        "            if max_q < VINPUT_QSIZE {",
        "                let _ = bar.write_u32(VREG_STATUS, VSTAT_FAILED);",
        "                return Option.None;",
        "            }",
        "            let mut i: usize = 0usize;",
        "            while i < (VINPUT_QSIZE as usize) {",
        "                let d_off = VINPUT_DESC_OFF + (i * 16usize);",
        "                let ev_addr = (dma_base + VINPUT_EV_OFF + (i * 8usize)) as u64;",
        "                let _ = dma.write_once_u64(d_off, ev_addr);",
        "                let _ = dma.write_once_u32(d_off + 8usize, 8u32);",
        "                let _ = dma.write_once_u16(d_off + 12usize, 2u16);",
        "                let _ = dma.write_once_u16(d_off + 14usize, 0u16);",
        "                let _ = dma.write_once_u16(VINPUT_AVAIL_OFF + 4usize + (i * 2usize), i as% u16);",
        "                i = i + 1usize;",
        "            }",
        "            let _ = dma.write_once_u16(VINPUT_AVAIL_OFF, 0u16);",
        "            barriers.dsb_oshst();",
        "            let _ = dma.store_release_u16(VINPUT_AVAIL_OFF + 2usize, VINPUT_QSIZE as% u16);",
        "            let desc_pa = (dma_base + VINPUT_DESC_OFF) as u64;",
        "            let avail_pa = (dma_base + VINPUT_AVAIL_OFF) as u64;",
        "            let used_pa = (dma_base + VINPUT_USED_OFF) as u64;",
        "            let _ = bar.write_u32(VREG_Q_NUM, VINPUT_QSIZE);",
        "            let _ = bar.write_u32(VREG_Q_DESC_LO, desc_pa as% u32);",
        "            let _ = bar.write_u32(VREG_Q_DESC_HI, (desc_pa >>% 32u64) as% u32);",
        "            let _ = bar.write_u32(VREG_Q_DRV_LO, avail_pa as% u32);",
        "            let _ = bar.write_u32(VREG_Q_DRV_HI, (avail_pa >>% 32u64) as% u32);",
        "            let _ = bar.write_u32(VREG_Q_DEV_LO, used_pa as% u32);",
        "            let _ = bar.write_u32(VREG_Q_DEV_HI, (used_pa >>% 32u64) as% u32);",
        "            let _ = bar.write_u32(VREG_Q_READY, 1u32);",
        "            let _ = bar.write_u32(VREG_STATUS, VSTAT_ACK | VSTAT_DRV | VSTAT_FEAT_OK | VSTAT_OK);",
        "            barriers.dsb_oshst();",
        "            let _ = bar.write_u32(VREG_Q_NOTIFY, 0u32);",
        "            return Option.Some(VirtioInputSlot.{",
        "                active: true,",
        "                bar_off: bar_off,",
        "                dma_base: dma_base,",
        "                slot_id: slot_id,",
        "                avail_idx: VINPUT_QSIZE as% u16,",
        "                used_cons: 0u16,",
        "            });",
        "        }",
        "        Option.None => { return Option.None; }",
        "    }",
        "}",
        "",
        "fn map_linux_keycode(code: u16) -> u8 {",
        "    match code {",
        "        1u16 => { return 104u8; }",
        "        2u16 => { return 49u8; }",
        "        3u16 => { return 50u8; }",
        "        4u16 => { return 51u8; }",
        "        5u16 => { return 52u8; }",
        "        6u16 => { return 53u8; }",
        "        7u16 => { return 54u8; }",
        "        8u16 => { return 55u8; }",
        "        9u16 => { return 56u8; }",
        "        11u16 => { return 48u8; }",
        "        14u16 => { return 104u8; }",
        "        16u16 => { return 113u8; }",
        "        19u16 => { return 114u8; }",
        "        25u16 => { return 112u8; }",
        "        28u16 => { return 13u8; }",
        "        31u16 => { return 50u8; }",
        "        35u16 => { return 49u8; }",
        "        37u16 => { return 107u8; }",
        "        38u16 => { return 48u8; }",
        "        45u16 => { return 120u8; }",
        "        46u16 => { return 51u8; }",
        "        48u16 => { return 98u8; }",
        "        57u16 => { return 32u8; }",
        "        102u16 => { return 49u8; }",
        "        _ => { return 0u8; }",
        "    }",
        "}",
        "",
        "fn dispatch_vinput_event(",
        "    ev: virtio_input.VirtioInputEvent,",
        "    touch_sm: &mut virtio_input.TouchStateMachine,",
        "    rt: &mut phone_runtime.PhoneUiRuntime,",
        "    tick_us: u64,",
        ") -> bool {",
        "    let mut norm_ev = ev;",
        "    if ev.ev_type == virtio_input.EV_KEY && (ev.code == BTN_LEFT_CODE || ev.code == virtio_input.BTN_TOUCH) {",
        "        norm_ev = virtio_input.VirtioInputEvent.{ ev_type: ev.ev_type, code: virtio_input.BTN_TOUCH, value: ev.value };",
        "    }",
        "    let is_touch_ev = norm_ev.ev_type == virtio_input.EV_ABS",
        "        || norm_ev.ev_type == virtio_input.EV_SYN",
        "        || (norm_ev.ev_type == virtio_input.EV_KEY && norm_ev.code == virtio_input.BTN_TOUCH);",
        "    if is_touch_ev {",
        "        let zero_te = virtio_input.TouchEvent.{ kind: 0u32, slot: 0u32, x_px: 0u32, y_px: 0u32, timestamp_ns: 0u64 };",
        "        let mut out_evs: [virtio_input.TouchEvent; 8] = [zero_te; 8];",
        "        let cnt = touch_sm.ingest_event(norm_ev, tick_us *% 1000u64, &mut out_evs);",
        "        let mut dirty = false;",
        "        let mut i: usize = 0usize;",
        "        let lim = if (cnt as usize) < 8usize then cnt as usize else 8usize;",
        "        while i < lim {",
        "            let te = out_evs[i];",
        "            if te.kind == virtio_input.TOUCH_DOWN {",
        "                phone_runtime.runtime_handle_event(rt, phone_runtime.UiInputEvent.TouchDown(te.x_px as% i32, te.y_px as% i32, tick_us));",
        "            } else if te.kind == virtio_input.TOUCH_MOTION {",
        "                phone_runtime.runtime_handle_event(rt, phone_runtime.UiInputEvent.TouchMove(te.x_px as% i32, te.y_px as% i32, tick_us));",
        "                if rt.back_scale_permille < 1000u32 {",
        "                    dirty = true;",
        "                }",
        "            } else if te.kind == virtio_input.TOUCH_UP {",
        "                phone_runtime.runtime_handle_event(rt, phone_runtime.UiInputEvent.TouchUp(te.x_px as% i32, te.y_px as% i32, tick_us));",
        "                dirty = true;",
        "            }",
        "            i = i + 1usize;",
        "        }",
        "        return dirty;",
        "    }",
        "    if ev.ev_type == virtio_input.EV_KEY && ev.value == 1u32 {",
        "        let k = map_linux_keycode(ev.code);",
        "        if k != 0u8 {",
        "            phone_runtime.runtime_handle_event(rt, phone_runtime.UiInputEvent.KeyCommand(k));",
        "            return true;",
        "        }",
        "    }",
        "    return false;",
        "}",
        "",
        "fn poll_vinput_slot(",
        "    bus: &mmio.MmioRegion,",
        "    slot: &mut VirtioInputSlot,",
        "    touch_sm: &mut virtio_input.TouchStateMachine,",
        "    rt: &mut phone_runtime.PhoneUiRuntime,",
        "    tick_us: u64,",
        ") -> bool {",
        "    if !slot.active {",
        "        return false;",
        "    }",
        "    let mut bar = *bus;",
        "    match bus.subregion(slot.bar_off, VMMIO_SLOT_STRIDE) {",
        "        Result.Ok(r) => { bar = r; }",
        "        Result.Err(_) => { return false; }",
        "    }",
        "    match dma_ring.claim_dma_region(slot.slot_id, slot.dma_base, VINPUT_DMA_STRIDE, 1u64, slot.dma_base as u64, 0u32) {",
        "        Option.Some(dma) => {",
        "            let mut used_idx: u16 = 0u16;",
        "            match dma.load_acquire_u16(VINPUT_USED_OFF + 2usize) {",
        "                Result.Ok(v) => { used_idx = v; }",
        "                Result.Err(_) => { return false; }",
        "            }",
        "            let mut dirty = false;",
        "            let mut recycled = false;",
        "            while slot.used_cons != used_idx {",
        "                let u_ring_slot = (slot.used_cons & VINPUT_QMASK) as usize;",
        "                let desc_raw = match dma.read_once_u32(VINPUT_USED_OFF + 4usize + (u_ring_slot * 8usize)) {",
        "                    Result.Ok(v) => v,",
        "                    Result.Err(_) => 0u32,",
        "                };",
        "                let desc_id = (desc_raw as% u16) & VINPUT_QMASK;",
        "                let ev_off = VINPUT_EV_OFF + ((desc_id as usize) * 8usize);",
        "                match virtio_input.read_event_dma(&dma, ev_off) {",
        "                    Result.Ok(ev) => {",
        "                        if dispatch_vinput_event(ev, touch_sm, rt, tick_us) {",
        "                            dirty = true;",
        "                        }",
        "                    }",
        "                    Result.Err(_) => {}",
        "                }",
        "                let a_ring_slot = (slot.avail_idx & VINPUT_QMASK) as usize;",
        "                let _ = dma.write_once_u16(VINPUT_AVAIL_OFF + 4usize + (a_ring_slot * 2usize), desc_id);",
        "                slot.avail_idx = slot.avail_idx +% 1u16;",
        "                slot.used_cons = slot.used_cons +% 1u16;",
        "                recycled = true;",
        "            }",
        "            if recycled {",
        "                barriers.dsb_oshst();",
        "                let _ = dma.store_release_u16(VINPUT_AVAIL_OFF + 2usize, slot.avail_idx);",
        "                barriers.dsb_oshst();",
        "                let irq_st = match bar.read_u32(VREG_IRQ_STATUS) { Result.Ok(v) => v, Result.Err(_) => 0u32 };",
        "                if irq_st != 0u32 {",
        "                    let _ = bar.write_u32(VREG_IRQ_ACK, irq_st);",
        "                }",
        "                let _ = bar.write_u32(VREG_Q_NOTIFY, 0u32);",
        "            }",
        "            return dirty;",
        "        }",
        "        Option.None => { return false; }",
        "    }",
        "}",
        "",
        "fn run_with_uart(uart: &pl011.Pl011<0u32>) {",
        "    let _ = uart.init_default();",
        "    let ok = init_ramfb_scanout();",
        "    if !ok {",
        '        let _ = uart.put_str("[BRACE-UI-QEMU] RAMFB_INIT_FAILED\\n");',
        "        loop { barriers.pause_spin(); }",
        "    }",
        "    let mut slots: [VirtioInputSlot; 4] = [empty_vinput_slot(); 4];",
        "    let mut found: usize = 0usize;",
        "    let bus_opt = mmio.open_device_mmio(VMMIO_BUS_BASE, VMMIO_BUS_SPAN);",
        "    match bus_opt {",
        "        Option.Some(bus) => {",
        "            let mut s: usize = 0usize;",
        "            while s < 32usize && found < 4usize {",
        "                match init_one_vinput(&bus, s * VMMIO_SLOT_STRIDE, found) {",
        "                    Option.Some(vs) => {",
        "                        slots[found] = vs;",
        "                        found = found + 1usize;",
        "                    }",
        "                    Option.None => {}",
        "                }",
        "                s = s + 1usize;",
        "            }",
        '            let _ = uart.put_str("[BRACE-UI-QEMU] VIRTIO_INPUT_READY\\n");',
        "        }",
        "        Option.None => {}",
        "    }",
        "    let mut owner: u8 = 0u8;",
        '    let fb = unsafe("dedicated ramfb DRAM framebuffer") mem.slice_mut(&mut owner, FB_PHYS_ADDR as *mut u32, FB_PIXELS);',
        "    let mut rt = phone_runtime.runtime_init(FB_W, FB_H, FB_W, FB_SCALE_Q8);",
        "    phone_runtime.runtime_load_preset_scene(&mut rt, 1u32);",
        "    let _ = phone_runtime.runtime_render_frame(&mut rt, fb);",
        "    ramfb.scanout_flush(FB_PHYS_ADDR, FB_PIXELS * 4usize);",
        '    let _ = uart.put_str("[BRACE-UI-QEMU] RAMFB_SCANOUT_READY\\n");',
        "    let mut touch_sm = virtio_input.TouchStateMachine.new(FB_W, FB_H);",
        "    let mut tick_us: u64 = 1000u64;",
        "    loop {",
        "        tick_us = tick_us +% 1000u64;",
        "        let mut dirty = false;",
        "        match bus_opt {",
        "            Option.Some(bus) => {",
        "                let mut idx: usize = 0usize;",
        "                while idx < found {",
        "                    if poll_vinput_slot(&bus, &mut slots[idx], &mut touch_sm, &mut rt, tick_us) {",
        "                        dirty = true;",
        "                    }",
        "                    idx = idx + 1usize;",
        "                }",
        "            }",
        "            Option.None => {}",
        "        }",
        "        match uart.try_get_byte() {",
        "            Result.Ok(Option.Some(b)) => {",
        "                phone_runtime.runtime_handle_event(&mut rt, phone_runtime.UiInputEvent.KeyCommand(b));",
        "                dirty = true;",
        "            }",
        "            _ => {}",
        "        }",
        "        let animating = phone_runtime.runtime_has_active_animation(&rt);",
        "        if dirty || animating {",
        "            if animating {",
        "                phone_runtime.runtime_handle_event(&mut rt, phone_runtime.UiInputEvent.TickFrame(48u32));",
        "            }",
        "            let _ = phone_runtime.runtime_render_frame(&mut rt, fb);",
        "            ramfb.scanout_flush(FB_PHYS_ADDR, FB_PIXELS * 4usize);",
        "            if dirty {",
        '                let _ = uart.put_str("[BRACE-UI-QEMU] FRAME_UPDATED\\n");',
        "            }",
        "            if animating && !phone_runtime.runtime_has_active_animation(&rt) {",
        '                let _ = uart.put_str("[BRACE-UI-QEMU] ANIM_SETTLED\\n");',
        "            }",
        "        } else {",
        "            barriers.pause_spin();",
        "        }",
        "    }",
        "}",
        "",
        'pub extern "C" fn brace_qemu_ui_main() {',
        "    match pl011.MmioBar::<0u32>.open(pl011.PL011_BASE_DEFAULT, pl011.PL011_REG_SPAN) {",
        "        Option.Some(uart_bar) => {",
        "            match pl011.Pl011::<0u32>.from_bar(uart_bar) {",
        "                Result.Ok(uart) => {",
        "                    run_with_uart(&uart);",
        "                }",
        "                Result.Err(_) => {}",
        "            }",
        "        }",
        "        Option.None => {}",
        "    }",
        "    loop { barriers.pause_spin(); }",
        "}",
        "",
        'pub extern "C" fn _start() {',
        "    brace_qemu_ui_main();",
        "}",
        "",
    ])


def rewrite_hal_intrinsics_for_bare_metal(path):
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    lines = []
    in_block = False
    for line in text.splitlines():
        if 'extern "C"' in line and "unsafe(" in line and "{" in line:
            lines.append('extern "stave-intrinsic" {')
            in_block = True
            continue
        if in_block:
            if line.strip() == "}":
                in_block = False
                lines.append("}")
                continue
            idx = line.find(" without(")
            if idx != -1:
                line = line[:idx] + ";"
            lines.append(line)
            continue
        lines.append(line)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")


def patch_elf_entry_and_verify_wx(elf_path, entry_sym="__brace_asm_boot"):
    with open(elf_path, "rb") as fh:
        data = bytearray(fh.read())
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise RuntimeError("expected ELF64 little-endian binary")
    _, e_phoff, e_shoff = struct.unpack_from("<QQQ", data, 24)
    e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHHHH", data, 54)
    ro_segs = []
    rx_segs = []
    rw_segs = []
    load_segs = []
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, _, p_filesz, p_memsz, _ = struct.unpack_from("<IIQQQQQQ", data, off)
        if p_type != PT_LOAD or p_memsz == 0:
            continue
        if (p_flags & PF_W) and (p_flags & PF_X):
            raise RuntimeError(f"W^X violation in PT_LOAD segment {i}")
        s_pg = p_vaddr & ~0xFFF
        e_pg = (p_vaddr + p_memsz + 0xFFF) & ~0xFFF
        if s_pg < 0x40000000 or e_pg > 0x40400000:
            raise RuntimeError(f"PT_LOAD segment {i} outside 4MiB L3 window: [0x{s_pg:x}, 0x{e_pg:x})")
        load_segs.append((i, p_flags, p_offset, p_vaddr, p_filesz, s_pg, e_pg))
        if p_flags & PF_X:
            rx_segs.append((s_pg, e_pg))
        elif p_flags & PF_W:
            rw_segs.append((s_pg, e_pg))
        else:
            ro_segs.append((s_pg, e_pg))
    if len(ro_segs) != 1 or len(rx_segs) != 1 or len(rw_segs) != 1:
        raise RuntimeError(f"unexpected PT_LOAD W^X segment counts: ro={len(ro_segs)} rx={len(rx_segs)} rw={len(rw_segs)}")
    all_pg = sorted([ro_segs[0], rx_segs[0], rw_segs[0]])
    for idx in range(len(all_pg) - 1):
        if all_pg[idx][1] > all_pg[idx + 1][0]:
            raise RuntimeError(f"W^X 4KiB page overlap between PT_LOAD segments: {all_pg[idx]} vs {all_pg[idx + 1]}")
    sec_list = []
    symtab = None
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        fields = struct.unpack_from("<IIQQQQIIQQ", data, off)
        sec_list.append(fields)
        if fields[1] == 2:
            symtab = fields
    if symtab is None:
        raise RuntimeError("missing ELF symbol table (--names required)")
    strtab_off = sec_list[symtab[6]][4]
    cnt = divmod(symtab[5], symtab[9])[0]
    entry_addr = None
    layout_addr = None
    for i in range(cnt):
        off = symtab[4] + i * symtab[9]
        st_name, _, _, _, st_value, _ = struct.unpack_from("<IBBHQQ", data, off)
        end = data.find(b"\x00", strtab_off + st_name)
        name = data[strtab_off + st_name:end].decode("utf-8", errors="replace")
        if name == entry_sym:
            entry_addr = st_value
        elif name == "__brace_mem_layout":
            layout_addr = st_value
    if entry_addr is None:
        raise RuntimeError(f"missing symbol {entry_sym} in ELF")
    if layout_addr is None:
        raise RuntimeError("missing symbol __brace_mem_layout in ELF")
    layout_off = None
    for _, _, p_offset, p_vaddr, p_filesz, _, _ in load_segs:
        if p_vaddr <= layout_addr and layout_addr + 48 <= p_vaddr + p_filesz:
            layout_off = p_offset + (layout_addr - p_vaddr)
            break
    if layout_off is None:
        raise RuntimeError("__brace_mem_layout is not file-backed in any PT_LOAD segment")
    struct.pack_into(
        "<6Q",
        data,
        layout_off,
        ro_segs[0][0],
        ro_segs[0][1],
        rx_segs[0][0],
        rx_segs[0][1],
        rw_segs[0][0],
        rw_segs[0][1],
    )
    struct.pack_into("<Q", data, 24, entry_addr)
    with open(elf_path, "wb") as fh:
        fh.write(data)
    return entry_addr


def build_qemu_elf(out_elf_path, fb_w=QEMU_WIDTH, fb_h=QEMU_HEIGHT, scale_q8=QEMU_SCALE_Q8):
    toolchain, archives = load_toolchain()
    host_os = platform.system()
    lima_vm = os.environ.get("BRACE_LIMA_VM", "default")
    archive_path, _ = locate_pinned_archive(toolchain, archives, host_os, lima_vm)
    clang_bin = find_host_tool("CLANG", ["clang"])
    with tempfile.TemporaryDirectory(prefix="brace-ui-qemu-build-") as tmp:
        entry_s = os.path.join(tmp, "entry.S")
        entry_o = os.path.join(tmp, "entry.o")
        with open(entry_s, "w", encoding="utf-8") as fh:
            fh.write(render_entry_s())
        res_asm = subprocess.run(
            [clang_bin, "--target=aarch64-unknown-none-elf", "-ffreestanding", "-c", entry_s, "-o", entry_o],
            capture_output=True,
            text=True,
        )
        if res_asm.returncode != 0:
            raise RuntimeError(f"entry.S assembly failed:\n{res_asm.stdout}\n{res_asm.stderr}")
        if host_os == "Linux":
            stave_dir = os.path.join(tmp, "stave")
            ws_dir = os.path.join(tmp, "ws")
            os.makedirs(stave_dir, exist_ok=True)
            with tarfile.open(archive_path, "r:xz") as tf:
                tf.extractall(stave_dir, filter="data")
            stave_bin = None
            for cur, _, files in os.walk(stave_dir):
                if "stave" in files and os.path.basename(cur) == "bin":
                    stave_bin = os.path.join(cur, "stave")
                    break
            if stave_bin is None:
                raise RuntimeError("missing bin/stave in pinned archive")
            for sub in ("kernel", "drivers", "mobile", "ux", "uitest", "ui"):
                src = os.path.join(ROOT, sub)
                if os.path.isdir(src):
                    shutil.copytree(src, os.path.join(ws_dir, sub))
            rewrite_hal_intrinsics_for_bare_metal(os.path.join(ws_dir, "kernel", "hal", "src", "intrinsics.stv"))
            os_bin = os.path.join(ws_dir, "os_bin")
            os.makedirs(os.path.join(os_bin, "src"), exist_ok=True)
            with open(os.path.join(os_bin, "stave.toml"), "w", encoding="utf-8") as fh:
                fh.write(render_os_bin_toml())
            with open(os.path.join(os_bin, "src", "main.stv"), "w", encoding="utf-8") as fh:
                fh.write(render_os_bin_stv(fb_w=fb_w, fb_h=fb_h, scale_q8=scale_q8))
            res = subprocess.run(
                [
                    stave_bin,
                    "build",
                    "os_bin",
                    "--release",
                    "--target",
                    "aarch64-none",
                    "--no-fp",
                    "--bti",
                    "--pac-ret",
                    "--hal-package",
                    "hal",
                    "--base-addr",
                    "0x40080000",
                    "--phys-addr",
                    "0x40080000",
                    "--object",
                    entry_o,
                    "--names",
                    "-o",
                    out_elf_path,
                ],
                cwd=ws_dir,
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"bare-metal os_bin build failed:\n{res.stdout}\n{res.stderr}")
        else:
            q_archive = shlex.quote(archive_path)
            q_root = shlex.quote(ROOT)
            q_entry_s = shlex.quote(render_entry_s())
            q_toml = shlex.quote(render_os_bin_toml())
            q_main = shlex.quote(render_os_bin_stv(fb_w=fb_w, fb_h=fb_h, scale_q8=scale_q8))
            patch_py = (
                "import sys;"
                "p=sys.argv[1];"
                "t=open(p).read().splitlines();"
                "o=[];b=False;"
                "\nfor l in t:\n"
                " if 'extern \"C\"' in l and 'unsafe(' in l and '{' in l: o.append('extern \"stave-intrinsic\" {'); b=True; continue\n"
                " if b:\n"
                "  if l.strip()=='}': b=False; o.append('}'); continue\n"
                "  i=l.find(' without(')\n"
                "  if i!=-1: l=l[:i]+';'\n"
                " o.append(l)\n"
                "open(p,'w').write('\\n'.join(o)+'\\n')"
            )
            script = "\n".join([
                "set -eu",
                "TMP=$(mktemp -d /tmp/brace-ui-qemu-XXXXXX)",
                "trap 'rm -rf \"$TMP\"' EXIT",
                "mkdir -p \"$TMP/stave\" \"$TMP/ws/os_bin/src\"",
                f"tar -xJf {q_archive} -C \"$TMP/stave\" >&2",
                "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)",
                "if [ -z \"$STAVE\" ]; then echo 'missing bin/stave' >&2; exit 2; fi",
                "for d in kernel drivers mobile ux uitest ui; do",
                f"  if [ -d {q_root}/\"$d\" ]; then cp -a {q_root}/\"$d\" \"$TMP/ws/$d\"; fi",
                "done",
                f"python3 -c {shlex.quote(patch_py)} \"$TMP/ws/kernel/hal/src/intrinsics.stv\"",
                f"printf '%s' {q_entry_s} > \"$TMP/entry.S\"",
                "as -o \"$TMP/entry.o\" \"$TMP/entry.S\" >&2",
                f"printf '%s' {q_toml} > \"$TMP/ws/os_bin/stave.toml\"",
                f"printf '%s' {q_main} > \"$TMP/ws/os_bin/src/main.stv\"",
                "cd \"$TMP/ws\"",
                "\"$STAVE\" build os_bin --release --target aarch64-none --no-fp --bti --pac-ret --hal-package hal --base-addr 0x40080000 --phys-addr 0x40080000 --object \"$TMP/entry.o\" --names -o \"$TMP/brace_os_ui.elf\" >&2",
                "cat \"$TMP/brace_os_ui.elf\"",
            ])
            res = subprocess.run(
                ["limactl", "shell", lima_vm, "--", "sh", "-c", script],
                capture_output=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"Lima bare-metal os_bin build failed:\n{res.stderr.decode('utf-8', errors='replace')}")
            os.makedirs(os.path.dirname(os.path.abspath(out_elf_path)), exist_ok=True)
            with open(out_elf_path, "wb") as ef:
                ef.write(res.stdout)
    entry_addr = patch_elf_entry_and_verify_wx(out_elf_path)
    print(f"[ELF] built {out_elf_path} entry=0x{entry_addr:x} W^X=OK")


def qmp_send_recv(sock, obj):
    sock.sendall((json.dumps(obj) + "\r\n").encode("utf-8"))
    buf = b""
    while True:
        chunk = sock.recv(4096)
        if not chunk:
            raise RuntimeError("QMP socket closed unexpectedly")
        buf += chunk
        for line in buf.splitlines():
            try:
                parsed = json.loads(line.decode("utf-8"))
            except ValueError:
                continue
            if "return" in parsed or "error" in parsed:
                return parsed


def wait_for_marker(proc, marker, timeout_s=20.0, existing=""):
    deadline = time.monotonic() + timeout_s
    fd = proc.stdout.fileno()
    buf = existing
    while time.monotonic() < deadline:
        if marker in buf:
            return buf
        rem = max(0.05, deadline - time.monotonic())
        ready, _, _ = select.select([fd], [], [], rem)
        if ready:
            chunk = os.read(fd, 4096).decode("utf-8", errors="replace")
            if not chunk:
                break
            buf += chunk
        elif proc.poll() is not None:
            break
    raise RuntimeError(f"timed out waiting for UART marker {marker}; saw:\n{buf}")


def wait_for_frame_update_count(proc, uart_log, target_count, timeout_s=10.0):
    fd = proc.stdout.fileno()
    deadline = time.monotonic() + timeout_s
    while uart_log.count("[BRACE-UI-QEMU] FRAME_UPDATED") < target_count and time.monotonic() < deadline:
        ready, _, _ = select.select([fd], [], [], 0.1)
        if ready:
            chunk = os.read(fd, 4096).decode("utf-8", errors="replace")
            if not chunk:
                break
            uart_log += chunk
    if uart_log.count("[BRACE-UI-QEMU] FRAME_UPDATED") < target_count:
        raise RuntimeError(f"timed out waiting for FRAME_UPDATED count {target_count}; saw {uart_log.count('[BRACE-UI-QEMU] FRAME_UPDATED')}")
    return uart_log


def cmd_qemu_test(args):
    out_dir = os.path.abspath(args.out_dir)
    os.makedirs(out_dir, exist_ok=True)
    qemu_bin = find_host_tool("QEMU", ["qemu-system-aarch64"])
    with tempfile.TemporaryDirectory(prefix="brace-ui-qtest-") as tmp:
        elf_path = os.path.join(tmp, "brace_ui.elf")
        qmp_path = os.path.join(tmp, "qmp.sock")
        build_qemu_elf(elf_path)
        cmd = [
            qemu_bin,
            "-machine", "virt,gic-version=3",
            "-cpu", "max",
            "-m", "512M",
            "-device", "ramfb",
            "-global", "virtio-mmio.force-legacy=false",
            "-device", "virtio-keyboard-device",
            "-device", "virtio-tablet-device",
            "-display", "none",
            "-serial", "stdio",
            "-qmp", f"unix:{qmp_path},server,nowait",
            "-kernel", elf_path,
        ]
        proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        qmp_sock = None
        try:
            uart_log = wait_for_marker(proc, "[BRACE-UI-QEMU] RAMFB_SCANOUT_READY", timeout_s=45.0)
            if "[BRACE-UI-QEMU] VIRTIO_INPUT_READY" not in uart_log:
                raise RuntimeError(f"missing VIRTIO_INPUT_READY marker; saw:\n{uart_log}")
            deadline = time.monotonic() + 10.0
            while not os.path.exists(qmp_path) and time.monotonic() < deadline:
                time.sleep(0.05)
            qmp_sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            qmp_sock.connect(qmp_path)
            _ = qmp_sock.recv(4096)
            cap = qmp_send_recv(qmp_sock, {"execute": "qmp_capabilities"})
            if "error" in cap:
                raise RuntimeError(f"QMP capabilities error: {cap}")
            shots = (
                (b"1", "qemu_ramfb_home.png"),
                (b"3", "qemu_ramfb_camera_hud.png"),
                (b"4", "qemu_ramfb_quick_settings.png"),
            )
            for key_b, png_name in shots:
                base_count = uart_log.count("[BRACE-UI-QEMU] FRAME_UPDATED")
                proc.stdin.write(key_b)
                proc.stdin.flush()
                uart_log = wait_for_frame_update_count(proc, uart_log, base_count + 1, timeout_s=30.0)
                time.sleep(0.15)
                ppm_path = os.path.join(tmp, png_name + ".ppm")
                resp = qmp_send_recv(qmp_sock, {"execute": "screendump", "arguments": {"filename": ppm_path}})
                if "error" in resp:
                    raise RuntimeError(f"QMP screendump error: {resp}")
                w, h, pixels = parse_ppm_p6(ppm_path)
                png_bytes = encode_rgb_png(w, h, pixels)
                png_path = os.path.join(out_dir, png_name)
                with open(png_path, "wb") as fh:
                    fh.write(png_bytes)
                digest = verify_png_file(png_path, w, h)
                print(f"[QEMU-TEST] captured {png_name} ({w}x{h}) sha384={digest[:16]}")
            base_count = uart_log.count("[BRACE-UI-QEMU] FRAME_UPDATED")
            base_anim = uart_log.count("[BRACE-UI-QEMU] ANIM_SETTLED")
            r_kdown = qmp_send_recv(qmp_sock, {
                "execute": "input-send-event",
                "arguments": {"events": [{"type": "key", "data": {"down": True, "key": {"type": "qcode", "data": "q"}}}]},
            })
            if "error" in r_kdown:
                raise RuntimeError(f"QMP key down error: {r_kdown}")
            r_kup = qmp_send_recv(qmp_sock, {
                "execute": "input-send-event",
                "arguments": {"events": [{"type": "key", "data": {"down": False, "key": {"type": "qcode", "data": "q"}}}]},
            })
            if "error" in r_kup:
                raise RuntimeError(f"QMP key up error: {r_kup}")
            uart_log = wait_for_frame_update_count(proc, uart_log, base_count + 1, timeout_s=30.0)
            uart_log = wait_for_marker_count(proc, uart_log, "[BRACE-UI-QEMU] ANIM_SETTLED", base_anim + 1, timeout_s=30.0)
            print("[QEMU-TEST] virtio-keyboard input-send-event OK")
            time.sleep(0.25)
            def dump_hash(tag):
                ppm_p = os.path.join(tmp, f"chk_{tag}.ppm")
                resp = qmp_send_recv(qmp_sock, {"execute": "screendump", "arguments": {"filename": ppm_p}})
                if "error" in resp:
                    raise RuntimeError(f"QMP screendump error ({tag}): {resp}")
                with open(ppm_p, "rb") as pf:
                    return hashlib.sha384(pf.read()).hexdigest()
            home_hash = dump_hash("home_ref")
            nav_checks = (
                ("settings", 90, 345, False),
                ("dialer", 270, 345, False),
                ("camera", 450, 345, True),
                ("clef_pdf", 90, 510, False),
                ("apk_verify", 270, 510, False),
                ("split_screen", 270, 165, False),
            )
            for label, tx, ty, anim_on_exit in nav_checks:
                base_count = uart_log.count("[BRACE-UI-QEMU] FRAME_UPDATED")
                qmp_tap_px(qmp_sock, tx, ty, QEMU_WIDTH, QEMU_HEIGHT)
                uart_log = wait_for_frame_update_count(proc, uart_log, base_count + 1, timeout_s=30.0)
                time.sleep(0.15)
                app_hash = dump_hash(label)
                if app_hash == home_hash:
                    raise RuntimeError(f"tapping {label} ({tx},{ty}) did not change framebuffer")
                base_count = uart_log.count("[BRACE-UI-QEMU] FRAME_UPDATED")
                base_anim = uart_log.count("[BRACE-UI-QEMU] ANIM_SETTLED")
                qmp_tap_px(qmp_sock, 95, 1152, QEMU_WIDTH, QEMU_HEIGHT)
                uart_log = wait_for_frame_update_count(proc, uart_log, base_count + 1, timeout_s=30.0)
                if anim_on_exit:
                    uart_log = wait_for_marker_count(proc, uart_log, "[BRACE-UI-QEMU] ANIM_SETTLED", base_anim + 1, timeout_s=30.0)
                time.sleep(0.15)
                back_hash = dump_hash(label + "_back")
                if back_hash != home_hash:
                    raise RuntimeError(f"tapping bottom Back from {label} did not return to Home")
                print(f"[QEMU-TEST] {label} -> bottom Back -> Home OK")
            print("[QEMU-TEST] virtio-tablet input-send-event OK")
        finally:
            if qmp_sock is not None:
                try:
                    qmp_send_recv(qmp_sock, {"execute": "quit"})
                except OSError:
                    pass
                qmp_sock.close()
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait(timeout=3)
    print(f"[QEMU-TEST] out={out_dir} PASS")
    return 0


def wait_for_marker_count(proc, uart_log, marker, target_count, timeout_s=10.0):
    fd = proc.stdout.fileno()
    deadline = time.monotonic() + timeout_s
    while uart_log.count(marker) < target_count and time.monotonic() < deadline:
        ready, _, _ = select.select([fd], [], [], 0.05)
        if ready:
            chunk = os.read(fd, 4096).decode("utf-8", errors="replace")
            if not chunk:
                break
            uart_log += chunk
    return uart_log


def qmp_key_press(qmp_sock, qcode):
    r_down = qmp_send_recv(qmp_sock, {
        "execute": "input-send-event",
        "arguments": {"events": [{"type": "key", "data": {"down": True, "key": {"type": "qcode", "data": qcode}}}]},
    })
    if "error" in r_down:
        raise RuntimeError(f"QMP key down error ({qcode}): {r_down}")
    r_up = qmp_send_recv(qmp_sock, {
        "execute": "input-send-event",
        "arguments": {"events": [{"type": "key", "data": {"down": False, "key": {"type": "qcode", "data": qcode}}}]},
    })
    if "error" in r_up:
        raise RuntimeError(f"QMP key up error ({qcode}): {r_up}")


def qmp_tap_px(qmp_sock, x_px, y_px, width, height):
    x_abs = max(0, min(32767, (int(x_px) * 32767) // width))
    y_abs = max(0, min(32767, (int(y_px) * 32767) // height))
    r_down = qmp_send_recv(qmp_sock, {
        "execute": "input-send-event",
        "arguments": {"events": [
            {"type": "abs", "data": {"axis": "x", "value": x_abs}},
            {"type": "abs", "data": {"axis": "y", "value": y_abs}},
            {"type": "btn", "data": {"down": True, "button": "left"}},
        ]},
    })
    if "error" in r_down:
        raise RuntimeError(f"QMP tablet down error ({x_px},{y_px}): {r_down}")
    time.sleep(0.05)
    r_up = qmp_send_recv(qmp_sock, {
        "execute": "input-send-event",
        "arguments": {"events": [
            {"type": "abs", "data": {"axis": "x", "value": x_abs}},
            {"type": "abs", "data": {"axis": "y", "value": y_abs}},
            {"type": "btn", "data": {"down": False, "button": "left"}},
        ]},
    })
    if "error" in r_up:
        raise RuntimeError(f"QMP tablet up error ({x_px},{y_px}): {r_up}")


def cmd_qemu_video(args):
    video_out = os.path.abspath(args.video_out)
    os.makedirs(os.path.dirname(video_out), exist_ok=True)
    qemu_bin = find_host_tool("QEMU", ["qemu-system-aarch64"])
    ffmpeg_bin = find_host_tool("FFMPEG", ["ffmpeg"])
    vid_w, vid_h, vid_scale_q8 = 1080, 2400, 720
    with tempfile.TemporaryDirectory(prefix="brace-ui-qvid-") as tmp:
        elf_path = os.path.join(tmp, "brace_ui_1080p.elf")
        qmp_path = os.path.join(tmp, "qmp.sock")
        build_qemu_elf(elf_path, fb_w=vid_w, fb_h=vid_h, scale_q8=vid_scale_q8)
        cmd = [
            qemu_bin,
            "-machine", "virt,gic-version=3",
            "-cpu", "max",
            "-m", "512M",
            "-device", "ramfb",
            "-global", "virtio-mmio.force-legacy=false",
            "-device", "virtio-keyboard-device",
            "-device", "virtio-tablet-device",
            "-display", "none",
            "-serial", "stdio",
            "-qmp", f"unix:{qmp_path},server,nowait",
            "-kernel", elf_path,
        ]
        proc = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        qmp_sock = None
        frames = []

        def capture_frame(dur_s):
            idx = len(frames)
            ppm_path = os.path.join(tmp, f"frame_{idx:03d}.ppm")
            resp = qmp_send_recv(qmp_sock, {"execute": "screendump", "arguments": {"filename": ppm_path}})
            if "error" in resp:
                raise RuntimeError(f"QMP screendump error at frame {idx}: {resp}")
            if idx == 0:
                w, h, _ = parse_ppm_p6(ppm_path)
                if w != vid_w or h != vid_h:
                    raise RuntimeError(f"expected {vid_w}x{vid_h} ramfb screendump, got {w}x{h}")
            frames.append((ppm_path, dur_s))
            print(f"[QEMU-VIDEO] captured frame_{idx:03d}.ppm dur={dur_s:.2f}s")

        try:
            uart_log = wait_for_marker(proc, "[BRACE-UI-QEMU] RAMFB_SCANOUT_READY", timeout_s=30.0)
            if "[BRACE-UI-QEMU] VIRTIO_INPUT_READY" not in uart_log:
                raise RuntimeError(f"missing VIRTIO_INPUT_READY marker; saw:\n{uart_log}")
            deadline = time.monotonic() + 10.0
            while not os.path.exists(qmp_path) and time.monotonic() < deadline:
                time.sleep(0.05)
            qmp_sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            qmp_sock.connect(qmp_path)
            _ = qmp_sock.recv(4096)
            cap = qmp_send_recv(qmp_sock, {"execute": "qmp_capabilities"})
            if "error" in cap:
                raise RuntimeError(f"QMP capabilities error: {cap}")
            time.sleep(0.25)
            capture_frame(0.90)

            steps = (
                ("key", "0", 1.10, False),
                ("tap", (900, 2010), 0.90, False),
                ("tap", (900, 1465), 0.85, False),
                ("tap", (190, 690), 0.90, False),
                ("tap", (540, 1015), 0.80, False),
                ("tap", (190, 2305), 0.65, False),
                ("tap", (890, 690), 0.90, False),
                ("tap", (540, 72), 0.90, True),
                ("tap", (800, 1705), 0.70, False),
                ("tap", (540, 1906), 0.70, False),
                ("tap", (190, 2305), 0.65, True),
                ("tap", (190, 1020), 0.95, False),
                ("tap", (820, 1200), 0.85, False),
                ("tap", (190, 2305), 0.60, False),
                ("tap", (540, 1020), 0.95, False),
                ("tap", (190, 2305), 0.60, False),
                ("tap", (185, 2030), 0.80, False),
                ("tap", (540, 2150), 0.90, False),
                ("tap", (540, 2305), 0.60, False),
                ("tap", (540, 330), 1.00, False),
                ("key", "b", 0.90, False),
                ("tap", (190, 2305), 0.60, False),
                ("tap", (540, 72), 0.90, True),
                ("tap", (800, 700), 0.70, False),
                ("tap", (540, 455), 1.30, False),
            )
            for kind, arg, dur_s, wait_anim in steps:
                base_upd = uart_log.count("[BRACE-UI-QEMU] FRAME_UPDATED")
                base_anim = uart_log.count("[BRACE-UI-QEMU] ANIM_SETTLED")
                if kind == "key":
                    qmp_key_press(qmp_sock, arg)
                else:
                    qmp_tap_px(qmp_sock, arg[0], arg[1], vid_w, vid_h)
                uart_log = wait_for_frame_update_count(proc, uart_log, base_upd + 1, timeout_s=15.0)
                if wait_anim:
                    time.sleep(0.15)
                    capture_frame(0.14)
                    uart_log = wait_for_marker_count(proc, uart_log, "[BRACE-UI-QEMU] ANIM_SETTLED", base_anim + 1, timeout_s=8.0)
                    time.sleep(0.15)
                    capture_frame(dur_s)
                else:
                    time.sleep(0.20)
                    capture_frame(dur_s)
        finally:
            if qmp_sock is not None:
                try:
                    qmp_send_recv(qmp_sock, {"execute": "quit"})
                except OSError:
                    pass
                qmp_sock.close()
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait(timeout=3)
        concat_path = os.path.join(tmp, "concat.txt")
        lines = []
        for ppm_path, dur_s in frames:
            safe_p = ppm_path.replace("'", "'\\''")
            lines.append(f"file '{safe_p}'")
            lines.append(f"duration {dur_s:.3f}")
        last_p = frames[-1][0].replace("'", "'\\''")
        lines.append(f"file '{last_p}'")
        with open(concat_path, "w", encoding="utf-8") as cf:
            cf.write("\n".join(lines) + "\n")
        ff = subprocess.run(
            [
                ffmpeg_bin,
                "-y",
                "-f", "concat",
                "-safe", "0",
                "-i", concat_path,
                "-vf", "fps=30",
                "-c:v", "libx264",
                "-preset", "medium",
                "-crf", "16",
                "-pix_fmt", "yuv420p",
                "-movflags", "+faststart",
                video_out,
            ],
            capture_output=True,
            text=True,
        )
        if ff.returncode != 0:
            raise RuntimeError(f"ffmpeg failed:\n{ff.stderr}")
    if not os.path.isfile(video_out) or os.path.getsize(video_out) == 0:
        raise RuntimeError(f"missing or empty video output: {video_out}")
    print(f"[QEMU-VIDEO] out={video_out} size={vid_w}x{vid_h} frames={len(frames)} bytes={os.path.getsize(video_out)} PASS")
    return 0


def cmd_qemu_live():
    qemu_bin = find_host_tool("QEMU", ["qemu-system-aarch64"])
    cache_dir = os.path.join(os.path.expanduser("~"), ".cache", "brace-os", "qemu-live")
    os.makedirs(cache_dir, exist_ok=True)
    elf_path = os.path.join(cache_dir, "brace_ui.elf")
    build_qemu_elf(elf_path)
    display_arg = "cocoa,show-cursor=on,zoom-to-fit=on" if platform.system() == "Darwin" else "default,show-cursor=on"
    cmd = [
        qemu_bin,
        "-machine", "virt,gic-version=3",
        "-cpu", "max",
        "-m", "512M",
        "-device", "ramfb",
        "-global", "virtio-mmio.force-legacy=false",
        "-device", "virtio-keyboard-device",
        "-device", "virtio-tablet-device",
        "-display", display_arg,
        "-name", "Brace OS (AArch64 Formal · CNSA 2.0)",
        "-serial", "stdio",
        "-kernel", elf_path,
    ]
    res = subprocess.run(cmd)
    return res.returncode


def main(argv):
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--gallery", action="store_true")
    mode.add_argument("--qemu-test", action="store_true")
    mode.add_argument("--qemu-live", action="store_true")
    mode.add_argument("--qemu-video", action="store_true")
    parser.add_argument("--out-dir", default="ui_gallery_out")
    parser.add_argument("--video-out", default="brace_os_qemu_1080p_demo.mp4")
    parser.add_argument("--scale", type=int, choices=(1, 2, 3), default=1)
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args(argv[1:])
    if args.gallery:
        return cmd_gallery(args)
    if args.qemu_test:
        return cmd_qemu_test(args)
    if args.qemu_video:
        return cmd_qemu_video(args)
    return cmd_qemu_live()


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
