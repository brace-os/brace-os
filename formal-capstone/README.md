# BraceCapstone — Formal Verification (Lean 4.37.1)

> **Disclaimer:** All specifications, proofs, and code are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts**.

Standalone, zero-Mathlib Lean 4.37.1 formal verification workspace for Brace OS capstone subsystems:

- Anti-Banking-Trojan Accessibility (`a11y`) & Q16.16 Haptic Detents
- Zero-JIT Site-Isolated `WebView` / OAuth Sandbox
- Six Native Pure-Stave Core Phone Apps (`HomeLauncher`, `SystemSettings`, `DialerSms`, `CameraViewer`, `FilesClefViewer`, `LocalApkInstaller`)

## Modules

| File | Purpose | Public Theorems |
| :--- | :--- | ---: |
| [A11yAntiTrojanHaptics.lean](formal-capstone/BraceCapstone/A11yAntiTrojanHaptics.lean) | Tiered `a11y` capability registry, `PlatformAttestation`, trusted `A11yTree` read/click isolation, Q16.16 haptic clamping, thermal hysteresis, sensor-fault cutoff & cooldown | 59 |
| [ZeroJitWebviewSandbox.lean](BraceCapstone/ZeroJitWebviewSandbox.lean) | Site isolation (`1 origin = 1 domain`), `CallerToken`, `W^X` zero-JIT enforcement across `mmap`/`mprotect`/`exec`/`setJitPolicy`, fail-closed CSP, constant-time `SHA-384` OAuth/PKCE (`S384`) verification with burn-on-failure | — |
| [CorePhoneApps.lean](formal-capstone/BraceCapstone/CorePhoneApps.lean) | Dense Private-Space launcher projection, `PickerCapRegistry` read-only viewer with magic check, overlay-safe camera gate, atomic local-only APK installer with rollback/core-ID protection, quantified `DialerSms` & `SystemSettings` policies | 30 |
| [BraceCapstone.lean](formal-capstone/BraceCapstone.lean) | Root library aggregator | — |
| [Axioms.lean](formal-capstone/Axioms.lean) | Automated metaprogramming audit enforcing `minTheoremFloor := 108`, `0` `opaqueInfo`, `0` `axiomInfo`, `0` `unsafe`, and axioms strictly within `[propext, Quot.sound, Classical.choice]` | — |

## Build & Verify

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-capstone
lake build
```

Latest verified output:

```text
info: Axioms.lean:88:0: BraceCapstone axiom audit PASS: theorems=344 floor=108 opaque=0 axiom=0 unsafe=0 disallowedAxioms=0
Build completed successfully (15 jobs).
```

## Policy & Hygiene

- Toolchain: `leanprover/lean4:v4.37.1` (`lean-toolchain`).
- `autoImplicit = false` enforced both in `lakefile.toml` and at line 1 of every module under `BraceCapstone/`.
- Zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`extern`/`implemented_by`/`unsafe`/`noncomputable`/`partial`/`opaque`, zero `#eval`/`#check`/`#print`/`#reduce`, zero code comments.
- `30/30` canonical CNSA 2.0 constants match `capstone/*` and `tools/capstone/verify_capstone_mutants.py` (`80/80` mutants killed, `13/13` source mutants caught).
- Zero marketplace or remote store endpoints; local-only app testing enforced formally.
