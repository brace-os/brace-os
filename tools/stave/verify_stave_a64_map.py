import hashlib
import os
import platform
import re
import shlex
import subprocess
import sys
import tarfile
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
UI_TOOLS = os.path.join(ROOT, "tools", "ui")
if UI_TOOLS not in sys.path:
    sys.path.insert(0, UI_TOOLS)

import run_ui_gallery_and_qemu as ui_qemu

RE_FN = re.compile(
    r"^fn @(\d+) (\S+) text \[0x([0-9a-f]+), 0x([0-9a-f]+)\) vaddr 0x([0-9a-f]+) size (\d+) entry 0x([0-9a-f]+) frameless ([01])"
)
RE_TRAP = re.compile(r"^trap 0x([0-9a-f]+) -> 0x([0-9a-f]+) (\S+) site (\d+) ")
RE_BLOCK = re.compile(r"^block b(\d+) (bypassed|0x[0-9a-f]+)$")


def validate_map_text(map_text):
    lines = [ln.rstrip("\n") for ln in map_text.splitlines()]
    if len(lines) < 5:
        raise RuntimeError("stave.map output too short")
    if lines[0] != "stave.map 1":
        raise RuntimeError(f"unexpected map header: {lines[0]}")
    if lines[1] != "target aarch64-none":
        raise RuntimeError(f"unexpected map target: {lines[1]}")
    if lines[2] != "mode release":
        raise RuntimeError(f"unexpected map mode: {lines[2]}")
    m_vaddr = re.match(r"^text_vaddr 0x([0-9a-f]+)$", lines[3])
    if not m_vaddr:
        raise RuntimeError(f"invalid text_vaddr line: {lines[3]}")
    text_vaddr = int(m_vaddr.group(1), 16)
    if text_vaddr < 0x40080000 or text_vaddr >= 0x44000000 or (text_vaddr & 3) != 0:
        raise RuntimeError(f"unexpected text_vaddr: 0x{text_vaddr:x}")
    funcs = []
    trap_count = 0
    block_count = 0
    for ln in lines[4:]:
        if not ln:
            continue
        m_fn = RE_FN.match(ln)
        if m_fn:
            lo = int(m_fn.group(3), 16)
            hi = int(m_fn.group(4), 16)
            vaddr = int(m_fn.group(5), 16)
            size = int(m_fn.group(6))
            entry = int(m_fn.group(7), 16)
            if hi < lo or (hi - lo) != size:
                raise RuntimeError(f"invalid text range in {m_fn.group(2)}: [{lo:x}, {hi:x}) size={size}")
            if vaddr != text_vaddr + lo:
                raise RuntimeError(f"vaddr mismatch in {m_fn.group(2)}: vaddr=0x{vaddr:x} expected=0x{text_vaddr + lo:x}")
            if entry > size or (entry & 3) != 0:
                raise RuntimeError(f"entry outside function in {m_fn.group(2)}: entry=0x{entry:x} size={size}")
            funcs.append((lo, hi, m_fn.group(2), size))
        elif RE_TRAP.match(ln):
            trap_count += 1
        elif RE_BLOCK.match(ln):
            block_count += 1
    if not funcs:
        raise RuntimeError("stave.map contained zero functions")
    sorted_ranges = sorted((lo, hi, sym) for lo, hi, sym, _ in funcs)
    for idx in range(1, len(sorted_ranges)):
        prev_lo, prev_hi, prev_sym = sorted_ranges[idx - 1]
        cur_lo, cur_hi, cur_sym = sorted_ranges[idx]
        if cur_lo < prev_hi:
            raise RuntimeError(
                f"overlapping function text ranges: {prev_sym} [0x{prev_lo:x},0x{prev_hi:x}) vs {cur_sym} [0x{cur_lo:x},0x{cur_hi:x})"
            )
    digest = hashlib.sha384(map_text.encode("utf-8")).hexdigest()[:16]
    return {
        "funcs": len(funcs),
        "blocks": block_count,
        "traps": trap_count,
        "sha384_prefix": digest,
    }


def emit_map_with_pinned_stave():
    toolchain, archives = ui_qemu.load_toolchain()
    host_os = platform.system()
    lima_vm = os.environ.get("BRACE_LIMA_VM", "default")
    archive_path, _ = ui_qemu.locate_pinned_archive(toolchain, archives, host_os, lima_vm)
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
    entry_s = ui_qemu.render_entry_s()
    os_toml = ui_qemu.render_os_bin_toml()
    os_main = ui_qemu.render_os_bin_stv(fb_w=540, fb_h=1200, scale_q8=384)
    if host_os == "Linux":
        as_bin = ui_qemu.find_host_tool("AS", ["aarch64-linux-gnu-as", "as"])
        with tempfile.TemporaryDirectory(prefix="brace-a64-map-") as tmp:
            stave_dir = os.path.join(tmp, "stave")
            ws_dir = os.path.join(tmp, "ws")
            os.makedirs(stave_dir, exist_ok=True)
            os.makedirs(os.path.join(ws_dir, "os_bin", "src"), exist_ok=True)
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
                    subprocess.run(["cp", "-a", src, os.path.join(ws_dir, sub)], check=True)
            ui_qemu.rewrite_hal_intrinsics_for_bare_metal(os.path.join(ws_dir, "kernel", "hal", "src", "intrinsics.stv"))
            entry_s_path = os.path.join(tmp, "entry.S")
            entry_o_path = os.path.join(tmp, "entry.o")
            with open(entry_s_path, "w", encoding="utf-8") as fh:
                fh.write(entry_s)
            subprocess.run([as_bin, "-o", entry_o_path, entry_s_path], check=True)
            with open(os.path.join(ws_dir, "os_bin", "stave.toml"), "w", encoding="utf-8") as fh:
                fh.write(os_toml)
            with open(os.path.join(ws_dir, "os_bin", "src", "main.stv"), "w", encoding="utf-8") as fh:
                fh.write(os_main)
            dump_dir = os.path.join(tmp, "dumps")
            os.makedirs(dump_dir, exist_ok=True)
            out_elf = os.path.join(tmp, "brace_os_ui.elf")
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
                    entry_o_path,
                    "--names",
                    "--dump=map",
                    "--dump-dir",
                    dump_dir,
                    "-o",
                    out_elf,
                ],
                cwd=ws_dir,
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"bare-metal map build failed:\n{res.stdout}\n{res.stderr}")
            map_files = sorted(f for f in os.listdir(dump_dir) if f in ("map", "map.txt") or f.endswith(".map") or f.endswith(".map.txt"))
            if not map_files:
                raise RuntimeError(f"no .map file emitted in {dump_dir}; stdout={res.stdout} stderr={res.stderr}")
            with open(os.path.join(dump_dir, map_files[0]), "r", encoding="utf-8") as mf:
                return mf.read()
    q_archive = shlex.quote(archive_path)
    q_root = shlex.quote(ROOT)
    q_entry_s = shlex.quote(entry_s)
    q_toml = shlex.quote(os_toml)
    q_main = shlex.quote(os_main)
    script = "\n".join([
        "set -eu",
        "TMP=$(mktemp -d /tmp/brace-a64-map-XXXXXX)",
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
        "mkdir -p \"$TMP/dumps\"",
        "\"$STAVE\" build os_bin --release --target aarch64-none --no-fp --bti --pac-ret --hal-package hal --base-addr 0x40080000 --phys-addr 0x40080000 --object \"$TMP/entry.o\" --names --dump=map --dump-dir \"$TMP/dumps\" -o \"$TMP/brace_os_ui.elf\" >&2",
        "MAP_FILE=$(find \"$TMP/dumps\" -maxdepth 2 -type f \\( -name 'map' -o -name 'map.txt' -o -name '*.map' -o -name '*.map.txt' \\) | head -n 1)",
        "if [ -z \"$MAP_FILE\" ]; then echo \"no map file emitted; dumps=$(ls -la \"$TMP/dumps\")\" >&2; exit 3; fi",
        "cat \"$MAP_FILE\"",
    ])
    res = subprocess.run(
        ["limactl", "shell", lima_vm, "--", "sh", "-c", script],
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Lima bare-metal map build failed:\n{res.stderr}\n{res.stdout}")
    return res.stdout


def main():
    map_text = emit_map_with_pinned_stave()
    stats = validate_map_text(map_text)
    print(
        f"verify_stave_a64_map: funcs={stats['funcs']} blocks={stats['blocks']} "
        f"traps={stats['traps']} sha384={stats['sha384_prefix']} PASS"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
