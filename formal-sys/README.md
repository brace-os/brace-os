# Brace OS Formal Verification: `formal-sys`

Standalone Lean 4.37.1 formalization for Brace OS systems modules:

- `BraceSys/CowFlashFs.lean`: Copy-on-Write flash filesystem superblock recovery, checksum and write-barrier trace ordering, duplicate-key-free atomic rename, snapshot-backed garbage collection with live-block consistency, capability attenuation with W^X enforcement and revocation, checked 64-bit append and block-offset arithmetic, and symlink/prefix-safe relative path resolution.
- `BraceSys/ZeroCopyTcpIp.lean`: Zero-copy Ethernet/IPv4/UDP/TCP framing and header bounds validation (including EtherType, IPv4 version, protocol, fragmentation mask, `totalLen <= 65535`, and UDP `udpLen`), 3-step RFC 1071 one's-complement checksum verified over even-length byte buffers, RFC 768 UDP zero-checksum finalization, RFC 9293/5961 TCP state machine with strict in-order data/FIN acceptance, bounded receive/send windows, combined data+FIN acknowledgement, challenge-ACK rate limiting, and 2MSL `TIME_WAIT` expiry.
- `BraceSys/ShellPipeline.lean`: Unified `brace_shell` compositor pipeline with monotonic sensor privacy latching, unconditional app-surface sanitization below `zSplitDivider = 300`, occlusion/tie/stride-aware direct zero-copy candidate selection, privacy-edge blit enforcement, stale `directScanoutObj` clearing, `zHardwareOverlay = 1100` promotion, bounded 120/60/10/1 Hz frame budgets with overload throttling, dirty-aware LTPO refresh selection, owner-flag-clearing domain teardown, and capability-gated single-domain predictive-back with root-route preservation.
- `BraceSys.lean`: Umbrella module re-exporting all three formalizations.
- `Axioms.lean`: Standalone axiom firewall verifying zero `opaqueInfo`, zero `axiomInfo`, public theorem count `>= 100`, and transitive axioms strictly restricted to `[Classical.choice, Quot.sound, propext]`.

## Build and Verification

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-sys
lake build
```

Verified result: exit code `0`, `0` errors, `0` warnings, `431` public theorems, `0` opaque declarations, `0` custom axioms, and transitive axioms strictly `[Classical.choice, Quot.sound, propext]`.

## Configuration

The package uses zero external dependencies (no Mathlib, no cross-package `require`) and sets `autoImplicit = false` in `lakefile.toml`.
