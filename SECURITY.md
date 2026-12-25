# Security policy

Brace OS is early, pre-release software. There are no supported releases yet; fixes go to `main`.

## Reporting a vulnerability

Report privately through the repository host's private vulnerability reporting: open the
repository's Security tab and choose "Report a vulnerability". Do not open a public issue or pull
request for a vulnerability.

## Scope

In scope:

- Capability, SMMUv3, or EL0 domain isolation escapes.
- Verified Boot, Keystore/FBE, TLS 1.3, or locked-BFU USB-C firewall bypasses.
- Memory-safety or sandbox escapes in `dex2ir`, QMI baseband filtering, or zero-JIT WebView parsing.
- Verification or CI tooling reading or writing files, or executing programs, outside what the
  command asked for.

Not in scope:

- Non-exploitable specification or documentation typos; report them as ordinary issues once the
  repository is public.
