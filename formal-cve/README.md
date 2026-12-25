# `formal-cve` — Cross-OS CVE & Logical-Loophole Immunity Proofs

> **Disclaimer:** All specifications, proofs, tests, and corresponding `.stv` implementations are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts**.

Standalone, zero-Mathlib Lean `4.37.1` verification package (`BraceCve`) formalizing 19 landmark Linux, macOS/iOS (XNU), Windows NT, and Android/Mobile CVEs and logical loopholes as paired **vulnerable exploit witnesses** and **universal Brace OS immunity theorems**.

## Package Layout

| File | Scope |
| :--- | :--- |
| [lakefile.toml](lakefile.toml) | Standalone Lake manifest (`autoImplicit = false`, zero Mathlib, zero external dependencies) |
| [BraceCve.lean](BraceCve.lean) | Root library aggregator importing all four CVE modules |
| [Axioms.lean](Axioms.lean) | Build-time meta-verifier enforcing `modules=4`, `minTheoremFloor=350`, `opaques=0`, `axioms=0`, and axioms strictly within `[propext, Quot.sound, Classical.choice]` |
| [LinuxMemoryPipeCves.lean](BraceCve/LinuxMemoryPipeCves.lean) | `CVE-2017-6074`, `CVE-2016-5195` (Dirty COW), `CVE-2022-0847` (Dirty Pipe), `CVE-2024-1086` |
| [XnuMachIoKitCves.lean](BraceCve/XnuMachIoKitCves.lean) | `CVE-2016-7644`, `CVE-2017-13861`, `CVE-2021-30807`, `CVE-2023-41064`, `CVE-2023-41061`, `CVE-2018-4407` |
| [WindowsNtKernelCves.lean](BraceCve/WindowsNtKernelCves.lean) | `CVE-2021-1732`, `CVE-2015-0057`, `CVE-2023-28218`, `CVE-2021-34527` |
| [AndroidMobileCves.lean](BraceCve/AndroidMobileCves.lean) | `CVE-2019-2215`, `CVE-2023-20938`, `CVE-2020-0041`, `CVE-2015-1538`, `CVE-2019-3010` |

## Build & Verify

```sh
export PATH="$LEAN_BIN:$PATH"
lake --dir formal-cve build
python3 tools/cve/verify_cve_immunity_mutants.py
```

Latest verified output:

```text
Axioms OK: modules=4 theorems=357 opaques=0 axioms=0 used=[Classical.choice, Quot.sound, propext]
Build completed successfully (17 jobs).
stv_guard_audit: checked 48 guard token(s), 0 error(s)
lean_cve_audit: 4 file(s), 19/19 CVE(s) paired, 0 error(s)
cve_mutants: 90/90 killed (100.0%)
verify_cve_immunity_mutants: PASS
```

## Trust Boundary

These theorems prove properties of specification-level OS models paired with static guard audits and Python mutant testing across `kernel/core/src/{slab,cap,dma}.stv`, `kernel/hal/src/{hw_state,dma_ring}.stv`, `linuxd/src/{vma_fork,epoll_pipe}.stv`, and `android_shim/binder_ipc/src/lib.stv`. Source-to-binary equivalence awaits freestanding AArch64 compilation and formal `proved-output` lowering in the Stave compiler.
