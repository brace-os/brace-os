<p align="center">
  <img src="assets/logo.svg" alt="Brace OS — Should be the safest OS in the world. Not proven yet." width="720" />
</p>

# Brace OS

> *{ Brace OS } — Should be the safest OS in the world. Not proven yet.*

Website: [braceos.org](https://braceos.org)

> [!CAUTION]
> **Status: Pre-alpha experimental research project — NOT production-ready.**
> All code, assembly, and Lean 4 specifications/proofs in this repository are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts**. Brace OS is an active systems and formal-verification experiment under heavy development. Do **not** rely on it as a daily-driver operating system, flash it onto a primary phone, or trust it with real personal/financial data, emergency calling (`112`/`911`), cryptographic secrets, battery/thermal safety on physical hardware, or untrusted network/web traffic. Everything in this repository is provided strictly **"AS IS"**, without warranty of any kind.

**Brace OS** is an AArch64-first, capability-isolated operating system written in [Stave](https://github.com/stave-lang/stave) with a `<450`-line assembly bootstrap (`boot/boot.S` + `boot/vectors.S`, `442` lines), **100% NSA CNSA 2.0 post-quantum-only cryptography**, **zero `unsafe` outside `kernel/hal/src/*.stv`**, and **13** zero-Mathlib OS-specific Lean `4.37.1` formal specification suites (`formal-*/`, strictly limited to axioms `[propext, Quot.sound, Classical.choice]`). AArch64 ISA and hardware architecture proofs (`Arm64`, `A64`, `Arm64Test`, and `arm64oracle`) are consolidated upstream in [`stave-lang/stave`](https://github.com/stave-lang/stave) (`formal/`) and required directly by [formal-kernel/lakefile.toml](formal-kernel/lakefile.toml) with zero duplicated ISA proofs in this repository.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `assets/` | Project logo and banner ([logo.svg](assets/logo.svg)) |
| `stave-toolchain.toml` | Pinned, SHA-256 and SLSA-attested `stave-lang/stave` compiler toolchain (`v0.1.0-alpha.4`) |
| `boot/`, `tools/qemu/` | `442`-line AArch64 EL3/EL2→EL1 bootstrap, `W^X` 4 KiB page tables, EL0 `rmode`, 4-core PSCI SMP, GICv3, SMMUv3, QEMU `virt` suite, and `verify_boot_asm_lean.py` |
| `vphone/` | QEMU AArch64 Virtual Phone probe (`MTE`, `ramfb`, `UFSHCI`, `SDHCI`, `xHCI`, `VirtIO-Tablet/Net`, `SMMUv3`) and SHA-384 Android `boot.img` v2/v4 packer |
| `litmus/` | 12 AArch64 weak-memory `.litmus` models and exhaustive state-space checker (`72` unit + `17` AST/MPSC mutants) |
| [formal-kernel/](formal-kernel/README.md) | Kernel L1–L6 invariants, `Arm64Bridge`, and `BootAsmProofs` (`848` assembled boot & vector machine-code words verified against upstream `stave-lang/stave` `formal/` `Arm64`) |
| [formal-mobile/](formal-mobile/README.md) | Dual-path UI compositor, SMMUv2, UFSHCI, SDHCI ADMA2, xHCI, and PCIe BAR proofs |
| [formal-ux/](formal-ux/README.md) | Q16.16 spring physics, gestures, Predictive Back, split-screen/IME, WCAG AA, and HUD/notification proofs |
| [formal-sys/](formal-sys/README.md) | CoW flash filesystem, capability VFS, zero-copy TCP/IP, and compositor shell pipeline proofs |
| [formal-dex/](formal-dex/README.md) | Android DEX verifier, `stave.ir 4` lowering, handle/MTE GC, JNI, Binder, and ashmem W^X proofs |
| [formal-security/](formal-security/README.md) | 7-module NSA CNSA 2.0 post-quantum-only suite (`Cnsa2PolicyGuard`, `AES-256-GCM`, `SHA-384`/`SHA-512`/`HMAC`/`HKDF`, `ML-KEM-1024`, `ML-DSA-87`, `LMS-SHA-384`, keystore/FBE, TLS 1.3, local pkg `0x42525051` & Janus rejection) |
| [formal-uitest/](formal-uitest/README.md) | Pixel/blur/compositor proofs, UI trace harness, full-stack integration proofs, and `braceuioracle` CLI |
| [formal-app/](formal-app/README.md) | App lifecycle/Doze/Jetsam, MVCC database/paste/intent, and realtime audio/fence/GPU/QMI proofs |
| [formal-platform/](formal-platform/README.md) | Verified boot (`SHA-384` `dm-verity`, `LMS-SHA-384`, A/B, auth), WPA3 `GCMP-256`/BT 256-bit/IPv6/DNS, and trusted IME/passkey (`ML-DSA-87` COSE `-50`) proofs |
| [formal-pocket/](formal-pocket/README.md) | Locked USB-C firewall, thermal/DVFS/battery governor, emergency `112`/`911` preemption, UTF-8/glyph-atlas UI toolkit, and Private Space profile isolation proofs |
| [formal-capstone/](formal-capstone/README.md) | Anti-trojan accessibility (`a11y`), Q16.16 haptics, zero-JIT WebView/OAuth (`S384` PKCE) sandbox, and core phone app policy proofs |
| [formal-cve/](formal-cve/README.md) | 19 landmark Linux, macOS/iOS (XNU), Windows NT, and Android/Mobile CVEs & logical loopholes (paired exploit witness + Brace OS immunity proofs) |
| [formal-wholeos/](formal-wholeos/README.md) | Unified `65`-op whole-OS inductive security invariant, non-interference, integrity confinement, and 6 cross-feature composition proofs covering `2,115/2,115` exported `.stv` `pub fn`s |
| `kernel/`, `drivers/`, `linuxd/` | Micro-frame kernel core, `hal`-only-`unsafe` hardware abstraction layer, SMMUv3/NVMe/VirtIO drivers, and Linux AArch64 compatibility shim |
| `mobile/`, `ui/`, `ux/`, `fs/`, `net/`, `shell/` | Mobile drivers, pure-Stave visual UI stack (`gfx2d`, `typography`, `icons`, `ui_kit`, `widgets`, `system_chrome`, `core_screens`, `phone_runtime`, `brace_ui`), UX runtime, CoW flash FS, zero-copy TCP/IP, and unified `brace_shell` |
| `dex/`, `android_shim/`, `security/`, `uitest/` | Local-only Android DEX → `stave.ir 4` AOT translator, Binder/Bionic/JNI shim, CNSA 2.0 crypto/TLS/local installer, and UI test harness |
| `app_stack/`, `platform/`, `pocket/`, `capstone/` | Lifecycle/DB/media/QMI, verified boot/wireless/IME, USB-C/thermal/battery/toolkit/profiles, and `a11y`/WebView/core phone apps |
| `tools/` | Stave static linter (`lint_stave.py`), pinned Stave compiler verifier (`stave/check_stave_compile.py`), repo hygiene + CNSA 2.0 + `B3` `hal`-only-`unsafe` CI gate (`ci/check_repo_hygiene.py`), boot ASM verifier, `dex2ir` EBNF verifier, UI full-stack runner, CVE & whole-OS coverage verifiers, and subsystem mutant verifiers |

## Running Checks Locally

```sh
python3 tools/ci/check_repo_hygiene.py
python3 tools/lint_stave.py kernel drivers linuxd mobile ui ux fs net shell dex android_shim security uitest app_stack platform pocket capstone
python3 tools/stave/check_stave_compile.py
python3 tools/ui/run_ui_gallery_and_qemu.py --gallery --scale 2 --out-dir /tmp/brace-ui-gallery
python3 tools/ui/run_ui_gallery_and_qemu.py --qemu-test --out-dir /tmp/brace-ui-qemu
python3 tools/ui/run_ui_gallery_and_qemu.py --qemu-live
python3 litmus/check_litmus.py
python3 tools/dex/verify_dex2ir_ebnf.py
python3 tools/appstack/verify_app_stack_mutants.py
python3 tools/platform/verify_platform_mutants.py
python3 tools/pocket/verify_pocket_mutants.py
python3 tools/capstone/verify_capstone_mutants.py
python3 tools/security/verify_security_crypto_mutants.py
python3 tools/cve/verify_cve_immunity_mutants.py
python3 tools/wholeos/verify_wholeos_security_coverage.py
python3 tools/qemu/run_boot_test.py
python3 vphone/run_vphone_test.py
```

Building Lean `4.37.1` proof suites (with Lean `4.37.1` on `PATH`):

```sh
lake --dir formal-kernel build
lake --dir formal-kernel exe arm64oracle selftest
python3 tools/qemu/verify_boot_asm_lean.py --require-lean-oracle
lake --dir formal-security build
lake --dir formal-cve build
lake --dir formal-wholeos build
lake --dir formal-uitest build
lake --dir formal-uitest exe braceuioracle selftest
python3 tools/uitest/run_ui_fullstack_tests.py --require-lean-oracle
```

## Known Limits, Trust Boundary & Hardware Warnings

- **AI-authored specifications & code — not reviewed or verified by human experts.** All Stave code, assembly, tests, and Lean 4 specifications/proofs in this repository were generated by AI agents. While the Lean `4.37.1` kernel mechanically checks that each proof establishes its stated theorem (with zero `sorry`/`admit` and standard axioms only), **no human formal-methods, systems, or cryptography expert has audited the models, definitions, theorem statements, threat boundaries, or implementation code** for specification bugs, unmodeled assumptions, or omissions.
- **Proofs verify specifications & boot machine code — not compiled Stave binaries yet.** `BootAsmProofs.lean` proves properties of all `848` assembled instruction words (+ `7` literal pool entries) of `boot/boot.S` and `boot/vectors.S` against upstream `stave-lang/stave` `Arm64`, and `formal-wholeos` covers `2,115/2,115` exported `.stv` operations at the specification level. End-to-end binary refinement from compiled Stave code down to silicon RTL or SoC errata awaits formal `proved-output` lowering in the Stave compiler. The **Trusted Computing Base (TCB)** includes the pre-alpha Stave compiler, `boot/boot.S` + `boot/vectors.S`, `clang`/`ld.lld`, the Lean `4.37.1` kernel, and vendor EL3/bootloader/PMIC/modem firmware.
- **Syntactic `hal`-only-`unsafe` (`B3`) confinement vs. future semantic sealing.** `tools/ci/check_repo_hygiene.py` enforces **zero `unsafe` and zero `import hal.intrinsics` outside `kernel/hal/src/*.stv`** across all `86` `.stv` files (`55` manifests). Because Stave v0.7 lacks module-level `static mut` boot-capability tokens today, full semantic sealing of raw-address HAL constructors (`open_device_mmio`, `claim_dma_region`, `hw_state.stv` helpers, `Smmuv3.from_region`) behind unforgeable boot-time linear handles awaits freestanding Stave boot ownership and `MustConsume` support.
- **Freestanding Stave kernel compilation is active for the UI stack; full-OS single-image linking is still pending.** All `57` packages across `kernel/`..`capstone/` are checked in CI by the pinned, SLSA-attested Stave compiler ([stave-toolchain.toml](stave-toolchain.toml), `v0.1.0-alpha.4`, `--target aarch64-linux`) across `stave check --suggest`, `stave fmt --check`, `stave dup` (`0` duplicate function classes), and `stave effects` (zero `alloc`/`rec`/`lock`/`io`/`block`/`park`), alongside static linting, structural guards, and Lean/Python differential mutant oracles. `v0.1.0-alpha.4` also provides freestanding `--target aarch64-none --no-fp --bti --pac-ret --hal-package hal --dump=map` ELF compilation and canonical IR-to-AArch64 machine-code map output — exercised in CI and interactively via `tools/ui/run_ui_gallery_and_qemu.py` (`ramfb` + `VirtIO-Tablet/Keyboard` + Stage-1 MMU) and `tools/stave/verify_stave_a64_map.py` — while linking all `57` kernel and subsystem packages into one unified production OS image remains ongoing work.
- **Untested on physical phones — do not flash to real hardware.** All execution to date targets **QEMU `virt` / Virtual Phone emulation**. Flashing experimental images onto physical phones risks **data loss, unbootable devices, rollback-counter lockouts, thermal or battery-charging hazards, modem/regulatory non-compliance, and non-functional emergency calls (`112`/`911`)**.
- **100% NSA CNSA 2.0 post-quantum-only cryptography (unaudited).** Runtime layers permit only `ML-KEM-1024` (FIPS 203), `ML-DSA-87` (FIPS 204, local package scheme `0x42525051`, passkeys COSE `-50`), `LMS/LM-OTS-SHA-384` (SP 800-208 `0x4C4D5333`, private-use `N=48` parameter IDs `0x4252_0105..0x4252_0208`, `48 B` SHA-384 `dm-verity`), `AES-256-GCM` / `GCMP-256` (`BT_MIN_ENC_KEY_BYTES = 32`), and `SHA-384`/`SHA-512` (`HMAC`/`HKDF-SHA-384`, `TLS_AES_256_GCM_SHA384 = 0x1302`, OAuth PKCE `S384`), with internal FIPS 202 Keccak/SHAKE strictly confined inside FIPS 203/204 subroutines. All classical algorithms (`RSA`, `ECDSA`, `Ed25519`, `X25519`, `ECDH`, `DH`, `ChaCha20-Poly1305`, `AES-128/192`, `SHA-256/224/1`, `MD5`, classical `APK v2/v3`) are strictly rejected and blocked by CI. None of these implementations have received an independent third-party cryptographic or side-channel (timing/cache/power) audit. Report vulnerabilities privately per [SECURITY.md](SECURITY.md).
- **Bounded Linux & Android compatibility (local-only, no Marketplace).** `linuxd`, `dex`, and `android_shim` target a defined subset of Linux AArch64 syscalls and Android DEX/Bionic/Binder APIs; apps requiring proprietary mobile services or unsupported syscalls/JNI ABIs will not run. App installation is strictly local-only (zero Marketplace).
- **Trademarks & non-affiliation.** Brace OS is an independent open-source project and is not affiliated with, endorsed by, or certified by Arm, Fairphone, Google, the Linux Foundation, or Qualcomm. All product and company names are trademarks of their respective holders.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
