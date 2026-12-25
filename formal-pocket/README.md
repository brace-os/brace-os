# BracePocket (`formal-pocket`)

Standalone Lean 4.37.1 formal-verification package for Brace OS pocket subsystems:

- **Locked USB-C Firewall, Thermal/DVFS & Battery-Health Governor** ([UsbcThermalBattery.lean](formal-pocket/BracePocket/UsbcThermalBattery.lean))
- **Emergency `112`/`911`/`999` BFU Preemption, RFC 3629 UTF-8 Decoder, `512×512` Glyph-Atlas Allocator & Declarative View-Tree Differ** ([Emergency112Toolkit.lean](formal-pocket/BracePocket/Emergency112Toolkit.lean))
- **GrapheneOS-Style Private-Space Multi-Profile Isolation** ([PrivateSpaceProfiles.lean](formal-pocket/BracePocket/PrivateSpaceProfiles.lean))
- **Shared Lock-State Core** ([Common.lean](formal-pocket/BracePocket/Common.lean))

## Package Structure

- `lean-toolchain`: pinned to `leanprover/lean4:v4.37.1`
- `lakefile.toml`: standalone Lake root (`name = "bracepocket"`, `defaultTargets = ["BracePocket", "Axioms"]`, `autoImplicit = false`)
- `BracePocket.lean`: umbrella root importing `Common`, `UsbcThermalBattery`, `Emergency112Toolkit`, and `PrivateSpaceProfiles`
- `Axioms.lean`: compile-time axiom & declaration audit enforcing `minTheoremFloor := 108`, `0` `opaqueInfo`, `0` `axiomInfo`, `0` `unsafe`, and axioms strictly within `[propext, Quot.sound, Classical.choice]`

## Build & Verify

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-pocket
lake build
```

## Hygiene Guarantees

- Zero Mathlib dependencies
- `autoImplicit = false` in `lakefile.toml` and every `.lean` module
- Zero code comments across all `.lean` and `.toml` files and inside fenced code blocks in `.md` files
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `extern`, `implemented_by`, `unsafe`, `noncomputable`, `partial`, `opaque`, `#eval`, `#check`, `#print`, `#reduce`
- 29/29 canonical shared constants matching `pocket/*` and `tools/pocket/verify_pocket_mutants.py`
