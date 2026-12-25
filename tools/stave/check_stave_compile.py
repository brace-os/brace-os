import argparse
import hashlib
import os
import platform
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import urllib.request

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
MANIFEST_PATH = os.path.join(ROOT, "stave-toolchain.toml")

PACKAGE_ROOTS = (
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

FORBIDDEN_EFFECTS = ("alloc", "rec", "lock", "io", "block", "park")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def load_toolchain():
    with open(MANIFEST_PATH, "rb") as fh:
        data = tomllib.load(fh)
    return data["toolchain"], data["archives"]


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
        raise RuntimeError(f"unsupported host OS for Stave toolchain: {host_os}")
    if machine in ("x86_64", "amd64"):
        return "x86_64_linux"
    if machine in ("aarch64", "arm64"):
        return "aarch64_linux"
    raise RuntimeError(f"unsupported Linux architecture for Stave toolchain: {machine}")


def ensure_archive(toolchain, archive, cache_root, require_attestation, skip_attestation):
    tag = toolchain["tag"]
    repo = toolchain["repo"]
    asset = archive["asset"]
    expected_sha = archive["sha256"].lower()
    tag_dir = os.path.join(cache_root, tag)
    os.makedirs(tag_dir, exist_ok=True)
    archive_path = os.path.join(tag_dir, asset)

    if os.path.isfile(archive_path):
        actual_sha = sha256_file(archive_path)
        if actual_sha != expected_sha:
            raise RuntimeError(
                f"cached archive SHA-256 mismatch for {asset}: expected {expected_sha}, got {actual_sha}"
            )
    else:
        url = f"https://github.com/{repo}/releases/download/{tag}/{asset}"
        fd, tmp_path = tempfile.mkstemp(prefix=".dl-", dir=tag_dir)
        os.close(fd)
        try:
            with urllib.request.urlopen(url) as resp, open(tmp_path, "wb") as out:
                shutil.copyfileobj(resp, out)
            actual_sha = sha256_file(tmp_path)
            if actual_sha != expected_sha:
                raise RuntimeError(
                    f"downloaded archive SHA-256 mismatch for {asset}: expected {expected_sha}, got {actual_sha}"
                )
            os.replace(tmp_path, archive_path)
        finally:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)

    if not skip_attestation:
        marker_path = os.path.join(tag_dir, f"{asset}.{expected_sha}.attested")
        gh_bin = shutil.which("gh")
        if gh_bin is None:
            if require_attestation:
                raise RuntimeError("gh CLI is required for --require-attestation")
        elif not os.path.isfile(marker_path):
            cmd = [
                gh_bin,
                "attestation",
                "verify",
                archive_path,
                "--repo",
                repo,
                "--signer-workflow",
                toolchain["signer_workflow"],
                "--source-ref",
                f"refs/tags/{tag}",
                "--deny-self-hosted-runners",
            ]
            res = subprocess.run(cmd, capture_output=True, text=True)
            if res.returncode != 0:
                detail = (res.stdout + "\n" + res.stderr).strip()
                raise RuntimeError(f"gh attestation verify failed for {asset}:\n{detail}")
            with open(marker_path, "w", encoding="utf-8") as mf:
                mf.write(expected_sha + "\n")

    return archive_path


def verify_archive_contents(archive_path, toolchain, archive):
    release_info = {}
    stave_sha = None
    with tarfile.open(archive_path, "r:xz") as tf:
        for member in tf.getmembers():
            parts = member.name.split("/")
            if len(parts) == 2 and parts[1] == "RELEASE" and member.isfile():
                fh = tf.extractfile(member)
                if fh is not None:
                    text = fh.read().decode("utf-8")
                    for line in text.splitlines():
                        fields = line.strip().split(None, 1)
                        if len(fields) == 2:
                            release_info[fields[0]] = fields[1]
            elif len(parts) == 3 and parts[1] == "bin" and parts[2] == "stave" and member.isfile():
                fh = tf.extractfile(member)
                if fh is not None:
                    h = hashlib.sha256()
                    while True:
                        chunk = fh.read(1024 * 1024)
                        if not chunk:
                            break
                        h.update(chunk)
                    stave_sha = h.hexdigest()

    if not release_info:
        raise RuntimeError(f"RELEASE metadata missing from {archive_path}")
    if stave_sha is None:
        raise RuntimeError(f"bin/stave missing from {archive_path}")
    if release_info.get("version") != toolchain["version"]:
        raise RuntimeError(
            f"RELEASE version mismatch: expected {toolchain['version']}, got {release_info.get('version')}"
        )
    if release_info.get("target") != archive["target"]:
        raise RuntimeError(
            f"RELEASE target mismatch: expected {archive['target']}, got {release_info.get('target')}"
        )
    if release_info.get("commit") != toolchain["commit"]:
        raise RuntimeError(
            f"RELEASE commit mismatch: expected {toolchain['commit']}, got {release_info.get('commit')}"
        )
    if release_info.get("stave-sha256") != stave_sha:
        raise RuntimeError(
            f"bin/stave SHA-256 mismatch: RELEASE={release_info.get('stave-sha256')}, actual={stave_sha}"
        )


def discover_packages():
    pkgs = []
    for root_name in PACKAGE_ROOTS:
        root_dir = os.path.join(ROOT, root_name)
        if not os.path.isdir(root_dir):
            continue
        for cur, dirs, files in os.walk(root_dir):
            dirs.sort()
            if "stave.toml" in files:
                rel = os.path.relpath(cur, ROOT).replace(os.sep, "/")
                pkgs.append(rel)
    pkgs.sort()
    return pkgs


def check_suggest_output(output):
    bad = []
    for line in output.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("compiled on CPU in "):
            continue
        bad.append(line)
    return bad


def check_dup_output(output):
    summary = None
    for line in output.splitlines():
        if line.startswith("dup: "):
            summary = line
    if summary is None:
        return "missing dup summary line"
    if not summary.startswith("dup: 0 classes ("):
        return summary
    return None


def check_effects_output(output):
    bad = []
    for line in output.splitlines():
        parts = line.split(": ")
        if len(parts) < 3:
            continue
        effs = parts[-1].strip().split()
        forbidden = [e for e in effs if e in FORBIDDEN_EFFECTS]
        if forbidden:
            bad.append(f"{line} (forbidden: {','.join(forbidden)})")
    return bad


def run_checks_linux(archive_path, pkgs, target, cache_root, tag, expected_sha):
    extract_dir = os.path.join(cache_root, tag, f"unpacked-{expected_sha[:12]}")
    stave_bin = None
    if os.path.isdir(extract_dir):
        for name in os.listdir(extract_dir):
            cand = os.path.join(extract_dir, name, "bin", "stave")
            if os.path.isfile(cand):
                stave_bin = cand
                break
    if stave_bin is None:
        tmp_dir = extract_dir + f".tmp-{os.getpid()}"
        if os.path.exists(tmp_dir):
            shutil.rmtree(tmp_dir)
        os.makedirs(tmp_dir, exist_ok=True)
        try:
            with tarfile.open(archive_path, "r:xz") as tf:
                tf.extractall(tmp_dir, filter="data")
            if os.path.exists(extract_dir):
                shutil.rmtree(tmp_dir)
            else:
                os.replace(tmp_dir, extract_dir)
        finally:
            if os.path.exists(tmp_dir):
                shutil.rmtree(tmp_dir)
        for name in os.listdir(extract_dir):
            cand = os.path.join(extract_dir, name, "bin", "stave")
            if os.path.isfile(cand):
                stave_bin = cand
                break
    if stave_bin is None:
        raise RuntimeError(f"failed to locate bin/stave after extracting {archive_path}")

    failures = []
    for pkg in pkgs:
        res_chk = subprocess.run(
            [stave_bin, "check", pkg, "--target", target, "--suggest"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        out_chk = (res_chk.stdout + "\n" + res_chk.stderr).strip()
        bad_sug = check_suggest_output(out_chk)
        if res_chk.returncode != 0 or bad_sug:
            failures.append((f"{pkg} [check --suggest]", res_chk.returncode, "\n".join(bad_sug) or out_chk))

        res_fmt = subprocess.run(
            [stave_bin, "fmt", pkg, "--check"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        out_fmt = (res_fmt.stdout + "\n" + res_fmt.stderr).strip()
        if res_fmt.returncode != 0:
            failures.append((f"{pkg} [fmt --check]", res_fmt.returncode, out_fmt))

        res_dup = subprocess.run(
            [stave_bin, "dup", pkg, "--target", target],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        out_dup = (res_dup.stdout + "\n" + res_dup.stderr).strip()
        dup_err = check_dup_output(out_dup)
        if res_dup.returncode != 0 or dup_err is not None:
            failures.append((f"{pkg} [dup]", res_dup.returncode, dup_err or out_dup))

        res_eff = subprocess.run(
            [stave_bin, "effects", pkg],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        out_eff = (res_eff.stdout + "\n" + res_eff.stderr).strip()
        bad_eff = check_effects_output(out_eff)
        if res_eff.returncode != 0 or bad_eff:
            failures.append((f"{pkg} [effects]", res_eff.returncode, "\n".join(bad_eff) or out_eff))

    return failures


def run_checks_lima(archive_path, pkgs, target, lima_vm):
    q_archive = shlex.quote(archive_path)
    q_root = shlex.quote(ROOT)
    q_target = shlex.quote(target)
    q_roots = " ".join(shlex.quote(r) for r in PACKAGE_ROOTS)
    q_pkgs = " ".join(shlex.quote(p) for p in pkgs)
    script = (
        "set -u\n"
        "TMP=$(mktemp -d /tmp/brace-stave-check-XXXXXX)\n"
        "trap 'rm -rf \"$TMP\"' EXIT\n"
        "mkdir -p \"$TMP/stave\" \"$TMP/ws\"\n"
        f"tar -xJf {q_archive} -C \"$TMP/stave\" || exit 2\n"
        "STAVE=$(find \"$TMP/stave\" -type f -name stave -path '*/bin/*' | head -n 1)\n"
        "if [ -z \"$STAVE\" ]; then echo 'missing bin/stave in VM' >&2; exit 2; fi\n"
        f"for d in {q_roots}; do\n"
        f"  if [ -d {q_root}/\"$d\" ]; then cp -a {q_root}/\"$d\" \"$TMP/ws/$d\" || exit 2; fi\n"
        "done\n"
        "cd \"$TMP/ws\" || exit 2\n"
        "fail=0\n"
        f"for pkg in {q_pkgs}; do\n"
        f"  out_chk=$(\"$STAVE\" check \"$pkg\" --target {q_target} --suggest 2>&1)\n"
        "  rc_chk=$?\n"
        "  bad_chk=$(printf '%s\\n' \"$out_chk\" | grep -v '^compiled on CPU in ' | grep -v '^$' || true)\n"
        "  if [ \"$rc_chk\" -ne 0 ] || [ -n \"$bad_chk\" ]; then\n"
        "    fail=$((fail + 1))\n"
        "    echo \"FAIL_PKG: $pkg [check --suggest] (exit=$rc_chk)\"\n"
        "    if [ -n \"$bad_chk\" ]; then printf '%s\\n' \"$bad_chk\"; fi\n"
        "  fi\n"
        "  out_fmt=$(\"$STAVE\" fmt \"$pkg\" --check 2>&1)\n"
        "  rc_fmt=$?\n"
        "  if [ \"$rc_fmt\" -ne 0 ]; then\n"
        "    fail=$((fail + 1))\n"
        "    echo \"FAIL_PKG: $pkg [fmt --check] (exit=$rc_fmt)\"\n"
        "    if [ -n \"$out_fmt\" ]; then printf '%s\\n' \"$out_fmt\"; fi\n"
        "  fi\n"
        f"  out_dup=$(\"$STAVE\" dup \"$pkg\" --target {q_target} 2>&1)\n"
        "  rc_dup=$?\n"
        "  dup_sum=$(printf '%s\\n' \"$out_dup\" | grep '^dup: ' | tail -n 1 || true)\n"
        "  case \"$dup_sum\" in 'dup: 0 classes ('*) dup_ok=1 ;; *) dup_ok=0 ;; esac\n"
        "  if [ \"$rc_dup\" -ne 0 ] || [ \"$dup_ok\" -ne 1 ]; then\n"
        "    fail=$((fail + 1))\n"
        "    echo \"FAIL_PKG: $pkg [dup] (exit=$rc_dup)\"\n"
        "    if [ -n \"$out_dup\" ]; then printf '%s\\n' \"$out_dup\"; fi\n"
        "  fi\n"
        "  out_eff=$(\"$STAVE\" effects \"$pkg\" 2>&1)\n"
        "  rc_eff=$?\n"
        "  bad_eff=$(printf '%s\\n' \"$out_eff\" | awk -F': ' 'NF>=3 {n=split($NF,a,\" \"); for(i=1;i<=n;i++) if(a[i]==\"alloc\"||a[i]==\"rec\"||a[i]==\"lock\"||a[i]==\"io\"||a[i]==\"block\"||a[i]==\"park\"){print; break}}' || true)\n"
        "  if [ \"$rc_eff\" -ne 0 ] || [ -n \"$bad_eff\" ]; then\n"
        "    fail=$((fail + 1))\n"
        "    echo \"FAIL_PKG: $pkg [effects] (exit=$rc_eff)\"\n"
        "    if [ -n \"$bad_eff\" ]; then printf '%s\\n' \"$bad_eff\"; elif [ \"$rc_eff\" -ne 0 ]; then printf '%s\\n' \"$out_eff\"; fi\n"
        "  fi\n"
        "done\n"
        "exit $fail\n"
    )
    res = subprocess.run(
        ["limactl", "shell", lima_vm, "--", "sh", "-c", script],
        capture_output=True,
        text=True,
    )
    if res.returncode == 0:
        return []
    combined = (res.stdout + "\n" + res.stderr).strip()
    return [("<lima-batch>", res.returncode, combined)]


def main(argv):
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument("--require-attestation", action="store_true")
    parser.add_argument("--skip-attestation", action="store_true")
    parser.add_argument("--target", default=None)
    args = parser.parse_args(argv[1:])

    toolchain, archives = load_toolchain()
    target = args.target or toolchain["check_target"]
    expected_packages = int(toolchain["expected_packages"])
    cache_root = os.path.join(os.path.expanduser("~"), ".cache", "brace-os", "stave")
    lima_vm = os.environ.get("BRACE_LIMA_VM", "default")
    host_os = platform.system()

    pkgs = discover_packages()
    if len(pkgs) != expected_packages:
        print(
            f"FAIL: discovered {len(pkgs)} stave.toml packages, expected {expected_packages}",
            file=sys.stderr,
        )
        return 1

    archive_key = select_archive_key(host_os, lima_vm)
    archive = archives[archive_key]
    archive_path = ensure_archive(
        toolchain,
        archive,
        cache_root,
        require_attestation=args.require_attestation,
        skip_attestation=args.skip_attestation,
    )
    verify_archive_contents(archive_path, toolchain, archive)

    if host_os == "Linux":
        failures = run_checks_linux(
            archive_path,
            pkgs,
            target,
            cache_root,
            toolchain["tag"],
            archive["sha256"].lower(),
        )
    else:
        failures = run_checks_lima(archive_path, pkgs, target, lima_vm)

    if failures:
        for pkg, rc, out in failures:
            print(f"FAIL: {pkg} (exit={rc})", file=sys.stderr)
            if out:
                print(out, file=sys.stderr)
        print(
            f"check_stave_compile: stave={toolchain['version']} commit={toolchain['commit'][:12]} "
            f"target={target} failures={len(failures)} FAIL",
            file=sys.stderr,
        )
        return 1

    print(
        f"check_stave_compile: stave={toolchain['version']} commit={toolchain['commit'][:12]} "
        f"target={target} packages={len(pkgs)}/{expected_packages} suggest=0 fmt={len(pkgs)}/{expected_packages} "
        f"dup_classes=0 forbidden_effects=0 PASS"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
