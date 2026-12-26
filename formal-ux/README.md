# `formal-ux` — Brace OS UI/UX Lean 4.37.1 Formal Verification

Standalone, zero-Mathlib Lean 4.37.1 formalization of the Brace OS Best-of-Both-Worlds (iOS fluidity + Android control) UI/UX contracts. All modules compile with `autoImplicit = false`, enforce zero `opaqueInfo` and zero `axiomInfo` declarations, and restrict axioms strictly to `[Classical.choice, Quot.sound, propext]` via [Axioms.lean](formal-ux/Axioms.lean).

## Package Structure

| File | Role | Explicit Public Theorems |
| --- | --- | ---: |
| [lakefile.toml](formal-ux/lakefile.toml) | Standalone Lake 5.0.0 manifest (`autoImplicit = false`, no external requires) | — |
| [BraceUx.lean](formal-ux/BraceUx.lean) | Umbrella module importing all seven formalization modules | — |
| [BraceUx/PhysicsGesture.lean](formal-ux/BraceUx/PhysicsGesture.lean) | Q16.16 springs (dead-zone-free unit-step + semi-implicit Euler presets), WWDC momentum projection, rubber-banding, animation speed scaling, multi-pointer gesture arbiter, exclusion-rect cap, LTPO refresh governor with holdoff/dwell hysteresis | 91 |
| [BraceUx/NavLayoutTheme.lean](formal-ux/BraceUx/NavLayoutTheme.lean) | Predictive Back with reverse-cancel veto and `stackGen` TOCTOU guard, split-screen exact partition, gap-aware IME avoidance & single-consumption inset, depth-bounded layout engine, `48 dp` hit-slop floor & visual-first arbitration, clamped WCAG 2.x AA contrast with `1791` crossover and relative luminance | 98 |
| [BraceUx/SecureHudNotify.lean](formal-ux/BraceUx/SecureHudNotify.lean) | Canonical Z-layer dominance stack (`zSystemHud = 1000`), verified hardware privacy overlay plane, Dynamic Capsule privacy preservation, anti-tapjacking dwell-reset lifecycle & alpha transmittance, fail-closed `RadioSandboxKillSwitch` latch + unified `RadioControllerState`, 4-lane authorized notification rate limiter & UID quotas, sensitivity-lattice lock-screen redaction | 74 |
| [BraceUx/VectorGfxTypography.lean](formal-ux/BraceUx/VectorGfxTypography.lean) | SDF anti-aliasing coverage bounds & monotonicity, integer rasterizer clipping, compositing, and vector/typography geometry invariants | 44 |
| [BraceUx/WidgetsChromeScreens.lean](formal-ux/BraceUx/WidgetsChromeScreens.lean) | `48 dp` hit-rect expansion, WCAG AA text/UI contrast checkers & `darkGlassPalette`, Z-buffered non-occlusion paint law for `zSystemHud`, Predictive Back scale bounds, and `BottomNavBar` visibility/disjointness invariants | 48 |
| [BraceUx/OskOverlay.lean](formal-ux/BraceUx/OskOverlay.lean) | `zOskOverlay = 400` ordering, DPI scaling & panel bounds, `128 B` `OskInputBuffer` safety, unconditional `PermissionSheet` preemption, band/row key disjointness, deterministic hit testing, and shift-character classification | 44 |
| [BraceUx/UiKitFormalSpec.lean](formal-ux/BraceUx/UiKitFormalSpec.lean) | `BraceNight` & `BraceDaylight` 24-slot WCAG AA token tables, One UI `35% / 65%` viewing vs interaction zone partition, canonical `RenderRect = HitRect`, `>= 48 dp` & pairwise disjointness proofs across `360x800`, `540x1200`, `1080x2340`, `1080x2400`, Wayland browser omnibox IME lift, unified Z-order monotonicity, 4-state `DeviceLockState` with emergency allow-list (`112`, `911`, `999`, `000`), Quick Panel `Unified \| Split` mode & kill-switch DMA detach, `zwp_text_input_v3` visibility equivalence, and `ScanoutFrameGate` double-buffered atomicity | 95 |
| [Axioms.lean](formal-ux/Axioms.lean) | Compile-time axiom, `opaqueInfo`, `axiomInfo`, and minimum theorem floor (`>= 825`) firewall | — |

Total explicit public theorems: **494** (`+ 9` private in `PhysicsGesture.lean` = **503** declared; **825** total `thmInfo` constants checked across `BraceUx.*` including compiler-generated equation lemmas).

## Build and Verification

Run the standalone Lake build with Lean 4.37.1 on `PATH`:

```sh
export PATH="$LEAN_BIN:$PATH"
cd ./formal-ux
lake build
```

Verified result: exit code `0`, `0` errors, `0` warnings, `theorems=825`, `opaque=0`, `axiomDecls=0`, and axioms strictly `[Classical.choice, Quot.sound, propext]`.

## Canonical Constants Summary

| Domain | Constant | Value |
| --- | --- | ---: |
| Fixed-Point & Physics | `oneQ16` / `halfQ16` | `65536` / `32768` |
| Bounds | `maxPosQ16` / `maxVelQ16` | `268435456` / `536870912` |
| Timing | `dt120HzQ16` / `maxDtQ16` / `springMaxSteps` | `546` / `1092` / `240` |
| Settle Epsilon | `epsPosQ16` / `epsVelQ16` | `6554` / `65536` |
| Gesture Zones | `edgeGutterPx` / `homeBarPx` / `slopPx` / `maxExclusionHeightDp` | `24` / `32` / `8` / `200` |
| LTPO Timing | `holdoff` / `minDwell` / `idle10Hz` / `idle1Hz` | `150` / `100` / `500` / `1500` ms |
| Predictive Back | `commit` / `strictCommit` / `fling` / `cancel` | `350` / `500` permille, `600` / `-250` dp/s |
| Split & IME | `splitDividerDp` / `splitMinPaneDp` / `imeGapDp` | `8` / `220` / `8` |
| One UI Zones | `oneUiViewingPct` / `oneUiInteractionPct` | `35` / `65` |
| Layout & Hit Slop | `minTouchTargetDp` / `layoutMaxDepth` / `layoutMaxPassesPerNode` | `48` / `16` / `2` |
| Canonical OSK | `oskInputMaxBytes` / `canonicalOskMaxHeightPct` / `canonicalOskMinBarHDp` / `canonicalOskShiftPct` | `128` / `36` / `48` / `16` |
| WCAG & Luminance | `maxLuminance` / `wcagOffset` / `wcagBwCrossover` / `privacyHaloMinRatioX10` | `10000` / `500` / `1791` / `30` |
| Z-Order Stack | `zWallpaper` / `zSplitDivider` / `zOskOverlay` / `zQuickSettings` / `zSystemPermission` / `zSystemHud` / `zHardwareOverlay` | `0` / `300` / `400` / `500` / `600` / `1000` / `1100` |
| Security & Notifications | `minPromptDwellMs` / `permArmDelayDefaultMs` / `notifRingTotalCap` / `notifMaxPerUid` / `notifRefillPeriodMs` | `250` / `500` ms, `64` / `4` / `2000` ms |
