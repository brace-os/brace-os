# `formal-uitest` — Brace OS UI Proof-to-Pixels & Full-Stack Oracle Package

> **Disclaimer:** All specifications, proofs, and code are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts**.

Standalone Lean 4.37.1 formal verification package and compiled differential oracle (`braceuioracle`). Zero Mathlib, `autoImplicit = false`, zero external package dependencies, zero code comments, zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`extern`/`unsafe`/`noncomputable`/`partial`/`opaque`.

## Package Layout

- `lakefile.toml` — standalone Lake 5.0.0 manifest building `BraceUiTest`, `Axioms`, and `braceuioracle`.
- `BraceUiTest.lean` — root library module re-exporting all three verification modules.
- `BraceUiTest/SimdPixelOracle.lean` — 114 public theorems, 57 definitions covering `div255` (`Nat`, `BitVec 32`, `BitVec 16`), Porter-Duff `SRC_OVER` blending, 16-pixel SIMD fast-skip and multi-span chunking, 1D/2D 3-pass box blur and sliding-window equivalence, clipped blitting and disjoint commutativity, zero-copy padded strides, trusted layer z-enforcement, privacy-capsule non-bleed, and PNG header validation.
- `BraceUiTest/UiTraceHarness.lean` — 113 public theorems, 54 definitions covering Q16.16 spring dynamics (including universal settling in `<= 240` frames via Lyapunov potential and `smallRank`), mid-flight retargeting, bilateral Predictive Back (strict and legacy), split-screen partitioning (soundness and completeness), single IME inset consumption, WCAG AA `1791` crossover (soundness and contrast optimality), tapjacking `250 ms` dwell, stateless and stateful LTPO hysteresis, 120 Hz frame budget slicing, and widget-tree auditing (unique IDs, tree-wide IME budget, depth, contrast, z-order).
- `BraceUiTest/FullStackIntegration.lean` — signed local `ML-DSA-87` (`0x42525051`) package install (rejecting classical `0x7109871A`/`0xF05368C0`/`0x42524544`) and `--clean-data` rotation/wipe semantics, 32-bit and 64-bit DEX division/remainder semantics, MTE/epoch-bounded generational card-table GC, camera/mic foreground leases with `surfaceZ < zSplitDivider` and Domain B symmetry, dual-superblock CoW crash recovery with torn-block healing and equal-sequence conflict rejection, RFC 5961 Challenge ACK and exact-RST handling, state-gated TLS 1.3 5-flag authentication, derived-cost 120 Hz domain crash isolation, and emergency wipe.
- `Axioms.lean` — compile-time environment checker enforcing zero `opaqueInfo`, zero `axiomInfo`, axioms restricted strictly to `[propext, Quot.sound, Classical.choice]`, and minimum theorem floor `108` across the three `BraceUiTest.*` modules.
- `BraceUiOracleMain.lean` — compiled Lean differential oracle executable supporting `selftest` (148 checks) and `vectors` (deterministic JSON output for cross-layer Python differential verification).

## Build and Run

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-uitest
lake build
lake exe braceuioracle selftest
lake exe braceuioracle vectors
```

## Latest Verification Snapshot

| Check | Result |
| :--- | :--- |
| `lake build` | PASS — 24 jobs, 0 errors, 0 warnings |
| `Axioms.lean` | PASS — `theorems=456 opaque=0 axiom=0 allowed=[propext, Quot.sound, Classical.choice]` |
| `braceuioracle selftest` | PASS — `passed=152 failed=0` |
| `run_ui_fullstack_tests.py --require-lean-oracle` | PASS — `74/74` mutants killed, `22` matched fields |
