# Brace OS CNSA 2.0 Post-Quantum Security Proofs (`formal-security`)

> **Disclaimer:** All specifications, proofs, tests, and cryptographic implementations are **AI-authored and have NOT been formally reviewed, verified, or audited by human experts** or received an independent side-channel audit.

Standalone Lean `4.37.1` verification package (`BraceSec`) for Brace OS **100% NSA CNSA 2.0 post-quantum-only cryptography** and local-only app security models. There is **zero marketplace, remote store, catalog, or cloud OTA infrastructure**, and **all classical cryptography is strictly prohibited**.

## Package Structure (7 Modules)

| File | Scope |
| :--- | :--- |
| [lakefile.toml](lakefile.toml) | Standalone Lake 5 manifest (`autoImplicit = false`, zero external package dependencies, zero Mathlib) |
| [BraceSec.lean](BraceSec.lean) | Root library importing all 7 security modules |
| [Axioms.lean](Axioms.lean) | Build-time meta-verifier enforcing `checkedModules = 7`, `minTheoremFloor = 910`, `opaqueInfo = 0`, `axiomInfo = 0`, and axioms strictly within `[propext, Quot.sound, Classical.choice]` |
| [Cnsa2PolicyGuard.lean](BraceSec/Cnsa2PolicyGuard.lean) | Algorithm firewall restricting KEM/Sig/AEAD/Hash exclusively to CNSA 2.0 (`ML-KEM-1024`, `ML-DSA-87`, `LMS-SHA-384`, `AES-256-GCM`, `SHA-384`/`SHA-512`; internal FIPS 202 strictly inside FIPS 203/204) and proving rejection of every classical/sub-256-bit algorithm |
| [Cnsa2Aes256Gcm.lean](BraceSec/Cnsa2Aes256Gcm.lean) | Pure Lean NIST FIPS 197 AES-256 and SP 800-38D AES-256-GCM proofs (`GF(2^8)`, S-box bijection, 14-round key schedule, `GF(2^128)` GHASH, fail-closed non-32-byte keys, constant-time tag verify, universal seal/open roundtrip, NIST FIPS 197 C.3 & SP 800-38D TC13–TC16) |
| [Cnsa2Sha384Sha512.lean](BraceSec/Cnsa2Sha384Sha512.lean) | Pure Lean FIPS 180-4 SHA-384/SHA-512, RFC 2104 HMAC-SHA-384/512, RFC 5869 HKDF-SHA-384, and RFC 8446 TLS 1.3 `HKDF-Expand-Label` proofs with 16 kernel-checked RFC/FIPS test vectors |
| [Cnsa2PqcKemDsaLms.lean](BraceSec/Cnsa2PqcKemDsaLms.lean) | Pure Lean FIPS 203 `ML-KEM-1024` (NTT/InvNTT, strict modulus decode `< 3329`, FO implicit rejection), FIPS 204 `ML-DSA-87` (NTT, `Power2Round`/`Decompose`/`UseHint`, `||z||_inf < 524168`, strict `HintBitUnpack`), and SP 800-208 `LMS-SHA-384` (monotonic leaf index, Winternitz checksum, Merkle soundness) |
| [KeystoreAeadFbe.lean](BraceSec/KeystoreAeadFbe.lean) | Capability-opaque CNSA 2.0 key slots (`0x434E0001`/`0x434E0002`), fail-closed lock-state gating, crash-safe 96-bit AEAD nonce uniqueness, rollback-resistant boot epoch, emergency wipe, constant-time `ctTagEq16` |
| [Tls13StateMachine.lean](BraceSec/Tls13StateMachine.lean) | RFC 8446 TLS 1.3 client state machine enforcing `TLS_AES_256_GCM_SHA384` (`0x1302`), `ML-KEM-1024` (`0x0202`), and `ML-DSA-87` (`0x0906`) with unconditional classical-suite abort |
| [LocalInstallPerm.lean](BraceSec/LocalInstallPerm.lean) | Local-only package verification accepting only `ML-DSA-87` scheme `0x42525051`, rejecting classical schemes (`0x7109871A`/`0xF05368C0`/`0x42524544`), Janus `CVE-2017-13156` `"dex\n"`-at-offset-0 rejection, and scoped/one-time permission leases |

## Build & Verify

```sh
export PATH="$LEAN_BIN:$PATH"
lake --dir formal-security build
python3 tools/security/verify_security_crypto_mutants.py
```

Latest verified output:

```text
Axioms OK: modules=7 theorems=915 opaques=0 axioms=0 used=[Quot.sound, Classical.choice, propext]
Build completed successfully (23 jobs).
verify_security_crypto_mutants: PASS (lean_parity=OK, forbidden_classical=0, ct_audit=OK, fips_vectors=OK, mutants=84/84 killed)
```
