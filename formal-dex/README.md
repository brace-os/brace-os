# `formal-dex` — Lean 4 Formal Specifications for Brace OS DEX & Runtime

Standalone Lean 4.37.1 (`autoImplicit = false`, zero Mathlib) formal verification package covering the Android Dalvik DEX verifier, Stave Checked IR v0.4 lowering semantics, managed handle/MTE garbage collector, JNI reference table, Binder capability parcels, ashmem W^X policy, and compositor surface Z-order isolation.

## Package Layout

- [lakefile.toml](formal-dex/lakefile.toml): standalone Lake 5.0.0 manifest (`bracedex`, targets `BraceDex` and `Axioms`, `autoImplicit = false`, zero external package dependencies).
- [BraceDex.lean](formal-dex/BraceDex.lean): umbrella module importing all three specification modules.
- [BraceDex/DexVerifierSsa.lean](formal-dex/BraceDex/DexVerifierSsa.lean): canonical DEX constants (`dexMagic039`, `dexEndianConst`, `maxDexRegs`, `maxBasicBlocks`, `maxTryItems`), overflow-safe and multiplication-safe section bounds (`validateSectionRangeU64`, `validateScaledSectionRangeU64`), full section alignment and non-overlap validation (`validateDexHeader`, `validateCodeItem`, `validateCodeItemInFile`), poisoned-`.uninit` register type lattice (`meetDexType`), wide-pair integrity preservation (`wellFormedWidePairs`, `writeReg32`, `writeRegWide64`, `mergeFramesSafe`), class cast check (`checkClassCastOutcome`), strict `move-result` / `move-exception` / branch target validation, and SSA block-parameter conversion (`frameToSsaParams`).
- [BraceDex/StaveIrLowering.lean](formal-dex/BraceDex/StaveIrLowering.lean): imports `BraceDex.DexVerifierSsa` to share `maxTryItems` and `validBranchTarget`; proves pairwise distinctness across all six exception codes (`excNone`..`excUserThrow`); models 32-bit and 64-bit wrapping vs trapping arithmetic including `neg` (`sub.wrap 0 a`), shift masking and `cast.wrap` round-trips for unsigned `shr.wrap`, guarded `div`/`rem` (`INT_MIN / -1` and `INT_MIN % -1`), signed `BitVec 32` array access and `new-array` negative-size checks, validated `try`/`catch` tables (`tryTableValid`, `routeTryCatchChecked`), duplicate-free closed-world CHA (`chaUniqueTarget`), AST-level non-escape theorem (`lowerDexInsnToIr_no_unchecked_trap`), and full structural Stave Checked IR v0.4 validation (`IrModule`, `IrFn`, `IrBlock`, `staveIrStructureValid`).
- [BraceDex/ManagedHeapBinder.lean](formal-dex/BraceDex/ManagedHeapBinder.lean): imports `BraceDex.StaveIrLowering` to share `nullObjHandle`; models 64-bit tagged `ObjHandle` encoding/decoding with roundtrip and injectivity proofs, permanent slot quarantine at `maxGenEpoch` across `reclaimSlot`, `sweepHeap`, and `sweepYoungHeap`, `idx < maxHeapSlots` enforcement on reallocation, multi-child tagged `refChildren` handles, bounded-card-table write barriers (`writeFieldWithBarrier`), full transitive reachability completeness and soundness for `markWorklist` and `minorGc`, bounded safepoint polling termination, generation-tagged JNI local and global references connected to GC roots (`minorGc_preserves_jni_root`), duplicate-free Binder capability grants and parcels (`capIdsUnique`, `nodupNat`, `transferParcelCap`), dual-mapping-aware ashmem W^X validation (`validateAshmemMappingSet`), and signed `BitVec 32` surface Z-order isolation (`registerAndroidSurfaceI32`).
- [Axioms.lean](formal-dex/Axioms.lean): metaprogramming audit verifying all three `BraceDex.*` modules have zero `opaqueInfo`, zero `axiomInfo`, axioms strictly within `[propext, Quot.sound, Classical.choice]`, and at least 105 public theorems (currently 367).

## Verification

Build the full package and execute the axiom gate:

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-dex
lake build
```

Observed output from Lean 4.37.1:

```text
Axioms OK: modules=3 theorems=367 opaques=0 axioms=0 used=[Quot.sound, Classical.choice, propext]
Build completed successfully (15 jobs).
```

## Canonical Constants Parity

All 24 canonical constants shared with `dex/*` and `android_shim/*` are defined once in `namespace BraceDex` without cross-file collisions (`maxTryItems` in `DexVerifierSsa.lean`, `nullObjHandle` in `StaveIrLowering.lean`).
