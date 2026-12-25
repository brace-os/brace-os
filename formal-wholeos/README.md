# `formal-wholeos` — Whole-OS Inductive Security & Non-Interference Proofs

> **Disclaimer:** All specifications, proofs, tests, and corresponding `.stv` implementations are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts**.

Standalone, zero-Mathlib Lean `4.37.1` verification package (`BraceWholeOs`) coupling all `17` Brace OS pure-Stave roots (`78` `.stv` files, `2,030` `pub fn` operations) into one unified `WholeOsState` and closed `65`-constructor `WholeOsOp` transition system.

## Package Layout

| File | Scope |
| :--- | :--- |
| [lakefile.toml](lakefile.toml) | Standalone Lake manifest (`autoImplicit = false`, zero Mathlib, zero external dependencies) |
| [BraceWholeOs.lean](BraceWholeOs.lean) | Root library aggregator importing all four whole-OS proof modules |
| [Axioms.lean](Axioms.lean) | Build-time meta-verifier enforcing `modules=4`, `minTheoremFloor=510`, `opaques=0`, `axioms=0`, and axioms strictly within `[propext, Quot.sound, Classical.choice]` |
| [WholeOsStateAndOps.lean](BraceWholeOs/WholeOsStateAndOps.lean) | Unified `WholeOsState`, `12`-clause `WholeOsSecurityInv`, `HasSecurityVulnerability`, `bootInitState`, and `65`-op `WholeOsOp` / `stepWholeOs` |
| [GlobalInvariantsPreservation.lean](BraceWholeOs/GlobalInvariantsPreservation.lean) | Per-op and dispatch-family preservation, universal arbitrary-trace reachability (`execTrace_preserves_security_inv`, `execTrace_not_vulnerable`), impossibility corollaries, and monotonic security ratchets |
| [WholeOsNonInterference.lean](BraceWholeOs/WholeOsNonInterference.lean) | Arbitrary-trace confidentiality non-interference (`execTrace_noninterference`, `execTrace_noninterference_outcome`), integrity confinement (`execTrace_integrity_confinement`), and victim isolation theorems |
| [FeatureCompositionSafety.lean](BraceWholeOs/FeatureCompositionSafety.lean) | Six multi-step cross-subsystem feature composition safety chains paired with non-vacuous unguarded contrast exploit witnesses |

## Build & Verify

```sh
export PATH="$LEAN_BIN:$PATH"
lake --dir formal-wholeos build
python3 tools/wholeos/verify_wholeos_security_coverage.py
```

Latest verified output:

```text
Axioms OK: modules=4 theorems=517 opaques=0 axioms=0 used=[Quot.sound, Classical.choice, propext]
Build completed successfully (17 jobs).
stv_files_scanned=78 total_pub_fns=2030
per_op_coverage: active_ops=65/65
verify_wholeos_security_coverage: pub_fns=2030 unclassified=0 lean_errors=0 ast_errors=0 clean_failures=0 mutants_killed=125/125 PASS
```

## Trust Boundary

`formal-wholeos` verifies universal inductive security invariants and information-flow properties at the coupled specification level, while [verify_wholeos_security_coverage.py](../tools/wholeos/verify_wholeos_security_coverage.py) enforces `100.0%` AST classification of every exported `.stv` `pub fn` (`2,030/2,030`, `0` unclassified) and `125/125` cross-feature multi-step mutant kills. End-to-end binary refinement from compiled Stave code to silicon remains future work pending freestanding Stave codegen and formal compiler lowering proofs.
