# `formal-platform` — Brace OS Platform Formal Proofs

> **Disclaimer:** All specifications, proofs, and code are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts**.

Standalone Lean 4.37.1 formal verification package covering verified boot (`48`-byte SHA-384 `dm-verity`, `LMS-SHA-384` root alg `0x4C4D5333`, A/B anti-rollback, lock-screen authentication), wireless and network protocol hardening (WPA3 `GCMP-256` + `ML-KEM-1024` anti-KRACK, GTK rekey, 48-bit PN cap, Bluetooth `BT_MIN_ENC_KEY_BYTES = 32` L2CAP/KNOB/GATT, IPv6/NDP, label-suffix bailiwick DNS), and zero-keylogger trusted IME with origin-bound `ML-DSA-87` (`COSE -50`) passkey autofill.

## Layout

| Path | Purpose |
| :--- | :--- |
| [lakefile.toml](formal-platform/lakefile.toml) | Lake manifest (`name = "braceplatform"`, `autoImplicit = false`, default targets `BracePlatform` and `Axioms`) |
| [lean-toolchain](formal-platform/lean-toolchain) | Pinned to `leanprover/lean4:v4.37.1` |
| [BracePlatform.lean](formal-platform/BracePlatform.lean) | Root library module importing all three proof suites |
| [Axioms.lean](formal-platform/Axioms.lean) | Compile-time axiom and hygiene verifier (`minTheoremFloor := 108`, zero `opaqueInfo`, zero `axiomInfo`, strictly `[propext, Quot.sound, Classical.choice]`) |
| [VerifiedBootAuth.lean](formal-platform/BracePlatform/VerifiedBootAuth.lean) | Domain-separated 256-bit `dm-verity` Merkle proofs, A/B slot fallback and `u32`-bounded anti-rollback, monotonic lock-screen auth with saturating `u64` lockout |
| [WirelessAntiKrackIpv6.lean](formal-platform/BracePlatform/WirelessAntiKrackIpv6.lean) | WPA3 4-way handshake with `msg2` enforcement, timeout recovery, GTK rekey, 48-bit CCMP PN cap, Bluetooth L2CAP/KNOB/GATT, IPv6/NDP RFC 6980, label-suffix DNS bailiwick |
| [TrustedImePasskey.lean](formal-platform/BracePlatform/TrustedImePasskey.lean) | 9-field IME egress sandbox, unified `imeCanLearnCode`, fail-closed zeroization on compromise, trailing-zero and bounded-dictionary invariants, `BitVec 384` passkey autofill with challenge replay protection and derived dwell |

## Build and Verification

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-platform
lake build
```

## Hygiene Guarantees

- Zero Mathlib imports
- `autoImplicit = false` both in `lakefile.toml` and in every source file
- Axioms restricted to `[propext, Quot.sound, Classical.choice]`
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `extern`, `implemented_by`, `unsafe`, `noncomputable`, `partial`, `opaque`
- Zero `#eval`, `#check`, `#print`, `#reduce`
- Zero code comments across all `.lean`, `.toml`, and fenced Markdown code blocks
- `31/31` canonical CNSA 2.0 constants preserved in 1-to-1 parity with `platform/*` and `tools/platform/verify_platform_mutants.py` (`468` theorems, `68/68` mutants killed)
- Private-use `N=48` LMS/LM-OTS SHA-384 parameter IDs (`0x4252_0105..0x4252_0208`) avoiding collision with NIST SP 800-208 SHAKE256 assignments
