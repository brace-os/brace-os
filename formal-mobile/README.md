# `formal-mobile`: Brace OS Mobile Formal Verification

Standalone Lean 4.37.1 formal verification library for Brace OS mobile subsystems (dual-path UI compositor, SMMUv2 IOMMU, UFSHCI storage, SDHCI ADMA2, xHCI producer/consumer rings, and PCIe BAR allocation).

## Package Layout

- `lakefile.toml`: Standalone Lake package (`bracemobile`) with `autoImplicit = false` and default targets `["BraceMobile", "Axioms"]`. Zero dependency on `stave-lang/stave`, `../formal-kernel`, or Mathlib.
- `BraceMobile.lean`: Root module importing `BraceMobile.UiCompositor` and `BraceMobile.SmmuV2Drivers`.
- `BraceMobile/UiCompositor.lean`: UI frame commit validation, subtraction-safe damage and blit clipping, SHM buffer slice bounds, Wayland header wire roundtrip, lock-free ring invariants with two-element wraparound, two-thread AArch64 Store-Buffering barrier model, zero-copy scanout selection, and unambiguous cross-domain touch hit-testing. (80 public / 18 private theorems.)
- `BraceMobile/SmmuV2Drivers.lean`: SMMUv2 bypass/fault enforcement, exact 15-bit SMR disjointness (sound and complete), unique/enabled Context Bank isolation (`CB_SCTLR.M`), invalidated teardown state machine with `GSACTIVE` polling, UFSHCI active-low `UTRLCLR` masking and monotonic `devGen`, SDHCI ADMA2 walker (0-length decoded to 65536, alignment, window bounds, step limit, `LINK+END` and empty `NOP+END` rejection), xHCI ring occupancy and cycle-bit safety, and 4 KiB-minimum PCIe BAR allocator with slot disjointness. (98 public / 4 private theorems.)
- `Axioms.lean`: Standalone axiom firewall verifying zero `opaqueInfo`, minimum theorem floor (`>= 75`), and axioms restricted strictly to `[propext, Quot.sound, Classical.choice]`.

## Building and Checking Axioms

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-mobile
lake build
```

Verified output under Lean 4.37.1:

```text
info: Axioms.lean:47:0: [(BraceMobile, 178)], 178 in all, axioms [Quot.sound, Classical.choice, propext]
Build completed successfully (13 jobs).
```

## Hygiene Guarantees

- Zero Mathlib dependencies, `autoImplicit = false` enforced both in `lakefile.toml` and at the top of every source file.
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `extern`, `implemented_by`, `unsafe`, `noncomputable`, `partial`, `opaque`, or hash directives in `BraceMobile`.
- Zero comments in `.lean`, `.toml`, and fenced code blocks.
- Structural recursion or explicit `fuel : Nat` everywhere; zero `opaqueInfo` definitions.
