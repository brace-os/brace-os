# `BraceKernel` Formal Verification Guide

> **Disclaimer:** All specifications, proofs, and code are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts**.

`formal-kernel/` hosts the zero-Mathlib Lean `4.37.1` / Lake `5.0.0` verification library `BraceKernel` covering Brace OS kernel invariants across layers **L1–L6**, `Arm64Bridge`, and `BootAsmProofs` (`848` assembled instruction words + `7` literal pool entries from `boot/boot.S` and `boot/vectors.S`), verified by the three-axiom firewall in [Axioms.lean](Axioms.lean).

AArch64 ISA and hardware proofs (`Arm64`, `A64`, `Arm64Test`, and `arm64oracle`) are no longer duplicated in this repo — [lakefile.toml](lakefile.toml) requires `stavecore` directly from [`https://github.com/stave-lang/stave`](https://github.com/stave-lang/stave) (`subDir = "formal"`, currently pinned to PR `#539` commit `3214a89725fa954bedffd8254c83a04dc68eb510`).

## Package Configuration

| File | Purpose |
| :--- | :--- |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.37.1` |
| [lakefile.toml](lakefile.toml) | Defines `BraceKernel` and `Axioms`, sets `autoImplicit = false`, and declares `[[require]]` `stavecore` (`subDir = "formal"`) from `stave-lang/stave` |
| [BraceKernel.lean](BraceKernel.lean) | Root aggregator importing `FramePtCap`, `SmmuRingLinux`, `FastIpcSmp`, `Arm64Bridge`, and `BootAsmProofs` |
| [FramePtCap.lean](BraceKernel/FramePtCap.lean) | L1 (`FramePt`) and L2 (`CapAsid`) invariants |
| [SmmuRingLinux.lean](BraceKernel/SmmuRingLinux.lean) | L3 (`SmmuDom`), L4 (`IrqTimer` / `ResetSupervisor`), and L5 (`SchedRing` / `linuxd` boundary) |
| [FastIpcSmp.lean](BraceKernel/FastIpcSmp.lean) | L6 (`rmode` fast IPC, BHB/SVE/FP isolation, `TierBCall` ring drain, MCS sporadic scheduler, MCS queue locks, per-core frame pools, SGI reschedule ordering) |
| [Arm64Bridge.lean](BraceKernel/Arm64Bridge.lean) | Bridges `BraceKernel` L1–L6 to upstream `Arm64.System`, `Arm64.Step`, and `Arm64.Roundtrip` |
| [BootAsmProofs.lean](BraceKernel/BootAsmProofs.lean) | `159` public theorems proving all `286` instruction words (+ `7` 64-bit literal pool entries) of `boot/boot.S` and all `562` instruction words of `boot/vectors.S` (`848` words total) against `Arm64` |
| [Axioms.lean](Axioms.lean) | Metaprogramming firewall enforcing theorem count floor `>= 620`, strict three-axiom allowlist, and zero `opaque` definitions |

## Build & Verify

```sh
export PATH="$LEAN_BIN:$PATH"
lake --dir formal-kernel build
lake --dir formal-kernel exe arm64oracle selftest
python3 tools/qemu/verify_boot_asm_lean.py --require-lean-oracle
```

Latest verified output (`EXIT 0`, 0 errors, 0 warnings):

```text
info: Axioms.lean:60:0: [(BraceKernel, 629)], 629 in all, axioms [Quot.sound, Classical.choice, propext]
Build completed successfully (39 jobs).
selftest: passed=167 failed=0
[LEAN] Hygiene OK, public theorems=159
[OBJ] Unlinked templates (286+562 words) and relocations (35+7+1) match 100%
[LAYOUT] All 20 selftestBootLayout fields match ELF symbol table
[ELF] Linked .text.boot (286 words + 7 litpool entries), .vectors (562 words), and Lean linked chunks match byte-for-byte
[LEAN] lake build BraceKernel.BootAsmProofs Axioms OK
[ORACLE] arm64oracle roundtrip 848/848 MATCH (0 mismatches, 0 simdFp)
[PASS] BootAsmProofs.lean matches freshly assembled boot.o, vectors.o, and brace_boot.elf.
```

## Hygiene Guarantees

- Zero Mathlib, `autoImplicit = false`, zero `opaqueInfo`, axioms strictly `[propext, Quot.sound, Classical.choice]`.
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `extern`, `implemented_by`, `unsafe`, `noncomputable`, `partial`, `opaque`, hash directives, or code comments.
