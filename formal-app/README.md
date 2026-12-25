# Brace OS Formal App Runtime (`formal-app`)

Standalone Lean 4.37.1 formal verification package for Brace OS covering the full-stack mobile app runtime with zero Mathlib dependencies, `autoImplicit = false`, and strict standard-axiom hygiene.

## Modules

- [LifecycleDozeJetsam.lean](formal-app/BraceApp/LifecycleDozeJetsam.lean): App lifecycle state machine (`LIFE_CREATED` through `LIFE_EVICTED`), compositor-attested `HudLeaseCap` and foreground focus binding, coupled background wakelock timeout and CPU throttling, overflow-free local Doze timer coalescing (zero cloud push server), clean checkpoint/resume roundtrip, and Jetsam eviction ranking with memory/LRU tie-breaking.
- [MvccDbPasteIntent.lean](formal-app/BraceApp/MvccDbPasteIntent.lean): MVCC snapshot-isolated app database (`DB_MAGIC = 0x42524442`, `MAX_DB_ROWS = 64`, `MAX_TX_WRITES = 16`), descending timestamp well-formedness, `supersedeVersions` and dedicated `deleteTx`, exact-arity typed query rebinding with proven-injective bijective byte framing, broker-enforced single-use `PasteCap` with clipboard generation/content binding, and exact-flag `IntentCap` broker dispatch.
- [RealtimeMediaModem.lean](formal-app/BraceApp/RealtimeMediaModem.lean): Bounded `i32` saturating audio mixer with `i64` accumulator overflow proof and period-budget admission, monotonic hardware microphone kill-switch latch, actor-authorized 3-stage `DmaBuf` fence state machine, `GpuContext` TDR watchdog with sibling isolation and `ctxId` uniqueness preservation, and strict full-consumption Fairphone 6 QMI baseband packet firewall with TLV `(typeTag, length)` bounds, `msgId`/`bufLen` checks, `MAX_QMI_TLVS = 254`, and service allowlist soundness.
- [BraceApp.lean](formal-app/BraceApp.lean): Root library module importing all three runtime specifications.
- [Axioms.lean](formal-app/Axioms.lean): Compile-time verification gate enforcing zero `opaqueInfo`, zero `axiomInfo`, axioms strictly restricted to `[propext, Quot.sound, Classical.choice]`, and a minimum floor of `108` user theorems.

## Build and Verification

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-app
lake build
```

Verified output from Lean 4.37.1 / Lake 5.0.0:

```text
Axioms OK: modules=3 theorems=199 opaques=0 axioms=0 used=[Quot.sound, Classical.choice, propext]
Build completed successfully (15 jobs).
```

## Policy Constraints

- Standalone package with no dependencies on Mathlib or sibling Brace OS Lean packages.
- Zero Marketplace and zero cloud push server modeling: local-only Doze coalescing and local-only runtime verification.
- Zero code comments across all `.lean` and `.toml` files and inside fenced code blocks in Markdown.
- All 32 canonical constants match `app_stack/*` and `tools/appstack/verify_app_stack_mutants.py` one-to-one.
