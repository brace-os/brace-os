import BraceUx.NavLayoutTheme
import BraceUx.SecureHudNotify
import BraceUx.WidgetsChromeScreens
import BraceUx.OskOverlay

set_option autoImplicit false

namespace BraceUx

structure BraceThemeTokens where
  base100 : Nat
  base200 : Nat
  base300 : Nat
  baseElevated : Nat
  baseBorder : Nat
  baseHighlight : Nat
  baseContent : Nat
  baseContentMuted : Nat
  primary : Nat
  primaryContent : Nat
  secondary : Nat
  secondaryContent : Nat
  accent : Nat
  accentContent : Nat
  neutral : Nat
  neutralContent : Nat
  info : Nat
  infoContent : Nat
  success : Nat
  successContent : Nat
  warning : Nat
  warningContent : Nat
  error : Nat
  errorContent : Nat
  deriving DecidableEq, Repr

def braceNightTokens : BraceThemeTokens :=
  { base100 := 47
    base200 := 97
    base300 := 177
    baseElevated := 285
    baseBorder := 2102
    baseHighlight := 3595
    baseContent := 9085
    baseContentMuted := 3595
    primary := 3630
    primaryContent := 55
    secondary := 3020
    secondaryContent := 58
    accent := 5310
    accentContent := 79
    neutral := 357
    neutralContent := 9085
    info := 4401
    infoContent := 87
    success := 3639
    successContent := 81
    warning := 4389
    warningContent := 75
    error := 2360
    errorContent := 42 }

def braceDaylightTokens : BraceThemeTokens :=
  { base100 := 9536
    base200 := 10000
    base300 := 8017
    baseElevated := 10000
    baseBorder := 1706
    baseHighlight := 10000
    baseContent := 88
    baseContentMuted := 886
    primary := 1067
    primaryContent := 10000
    secondary := 829
    secondaryContent := 10000
    accent := 1460
    accentContent := 10000
    neutral := 218
    neutralContent := 9536
    info := 1270
    infoContent := 10000
    success := 1415
    successContent := 10000
    warning := 1591
    warningContent := 10000
    error := 1171
    errorContent := 10000 }

def themeAllLuminances (t : BraceThemeTokens) : List Nat :=
  [ t.base100, t.base200, t.base300, t.baseElevated,
    t.baseBorder, t.baseHighlight, t.baseContent, t.baseContentMuted,
    t.primary, t.primaryContent, t.secondary, t.secondaryContent,
    t.accent, t.accentContent, t.neutral, t.neutralContent,
    t.info, t.infoContent, t.success, t.successContent,
    t.warning, t.warningContent, t.error, t.errorContent ]

def themeBaseSurfaces (t : BraceThemeTokens) : List Nat :=
  [ t.base100, t.base200, t.base300, t.baseElevated ]

def themeRolePairs (t : BraceThemeTokens) : List (Nat × Nat) :=
  [ (t.primary, t.primaryContent),
    (t.secondary, t.secondaryContent),
    (t.accent, t.accentContent),
    (t.neutral, t.neutralContent),
    (t.info, t.infoContent),
    (t.success, t.successContent),
    (t.warning, t.warningContent),
    (t.error, t.errorContent) ]

def themeUiIndicators (t : BraceThemeTokens) : List Nat :=
  [ t.baseBorder, t.primary, t.secondary, t.accent,
    t.info, t.success, t.warning, t.error ]

def themeTokensBounded (t : BraceThemeTokens) : Bool :=
  (themeAllLuminances t).all (fun l => decide (l ≤ maxLuminance))

def themeBaseTextPasses (t : BraceThemeTokens) : Bool :=
  (themeBaseSurfaces t).all (fun bg =>
    wcagAaTextContrast bg t.baseContent &&
    wcagAaTextContrast bg t.baseContentMuted)

def themeRoleTextPasses (t : BraceThemeTokens) : Bool :=
  (themeRolePairs t).all (fun pair =>
    wcagAaTextContrast pair.1 pair.2)

def themeUiIndicatorsPass (t : BraceThemeTokens) : Bool :=
  (themeBaseSurfaces t).all (fun bg =>
    (themeUiIndicators t).all (fun fg =>
      wcagAaUiContrast bg fg))

def themePassesAllContrast (t : BraceThemeTokens) : Bool :=
  themeTokensBounded t &&
    themeBaseTextPasses t &&
    themeRoleTextPasses t &&
    themeUiIndicatorsPass t

theorem braceNight_tokens_count_24 :
    (themeAllLuminances braceNightTokens).length = 24 := by
  decide

theorem braceDaylight_tokens_count_24 :
    (themeAllLuminances braceDaylightTokens).length = 24 := by
  decide

theorem braceNight_tokens_bounded :
    themeTokensBounded braceNightTokens = true := by
  decide

theorem braceDaylight_tokens_bounded :
    themeTokensBounded braceDaylightTokens = true := by
  decide

theorem braceNight_base_text_wcag_aa :
    themeBaseTextPasses braceNightTokens = true := by
  decide

theorem braceDaylight_base_text_wcag_aa :
    themeBaseTextPasses braceDaylightTokens = true := by
  decide

theorem braceNight_role_text_wcag_aa :
    themeRoleTextPasses braceNightTokens = true := by
  decide

theorem braceDaylight_role_text_wcag_aa :
    themeRoleTextPasses braceDaylightTokens = true := by
  decide

theorem braceNight_ui_indicators_and_border_wcag_aa :
    themeUiIndicatorsPass braceNightTokens = true := by
  decide

theorem braceDaylight_ui_indicators_and_border_wcag_aa :
    themeUiIndicatorsPass braceDaylightTokens = true := by
  decide

theorem braceNight_passes_all_wcag_aa :
    themePassesAllContrast braceNightTokens = true := by
  decide

theorem braceDaylight_passes_all_wcag_aa :
    themePassesAllContrast braceDaylightTokens = true := by
  decide

theorem wcagAaUiContrast_eq_meetsWcagAA_Ui (l1 l2 : Nat)
    (h1 : l1 ≤ maxLuminance) (h2 : l2 ≤ maxLuminance) :
    wcagAaUiContrast l1 l2 = meetsWcagAA_Ui l1 l2 := by
  unfold wcagAaUiContrast meetsWcagAA_Ui
  rw [clampLuminance_eq_self l1 h1, clampLuminance_eq_self l2 h2]
  dsimp only
  rw [Nat.mul_comm (max l1 l2 + wcagOffset) 10]

theorem braceNight_base_text_meets_canonical_aa :
    meetsWcagAA_Text braceNightTokens.base100 braceNightTokens.baseContent = true ∧
      meetsWcagAA_Text braceNightTokens.base200 braceNightTokens.baseContent = true ∧
      meetsWcagAA_Text braceNightTokens.base300 braceNightTokens.baseContent = true ∧
      meetsWcagAA_Text braceNightTokens.baseElevated braceNightTokens.baseContent = true ∧
      meetsWcagAA_Text braceNightTokens.base100 braceNightTokens.baseContentMuted = true ∧
      meetsWcagAA_Text braceNightTokens.base200 braceNightTokens.baseContentMuted = true ∧
      meetsWcagAA_Text braceNightTokens.base300 braceNightTokens.baseContentMuted = true ∧
      meetsWcagAA_Text braceNightTokens.baseElevated braceNightTokens.baseContentMuted = true := by
  decide

theorem braceDaylight_base_text_meets_canonical_aa :
    meetsWcagAA_Text braceDaylightTokens.base100 braceDaylightTokens.baseContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.base200 braceDaylightTokens.baseContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.base300 braceDaylightTokens.baseContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.baseElevated braceDaylightTokens.baseContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.base100 braceDaylightTokens.baseContentMuted = true ∧
      meetsWcagAA_Text braceDaylightTokens.base200 braceDaylightTokens.baseContentMuted = true ∧
      meetsWcagAA_Text braceDaylightTokens.base300 braceDaylightTokens.baseContentMuted = true ∧
      meetsWcagAA_Text braceDaylightTokens.baseElevated braceDaylightTokens.baseContentMuted = true := by
  decide

theorem braceNight_border_ui_contrast_all_bases :
    wcagAaUiContrast braceNightTokens.base100 braceNightTokens.baseBorder = true ∧
      wcagAaUiContrast braceNightTokens.base200 braceNightTokens.baseBorder = true ∧
      wcagAaUiContrast braceNightTokens.base300 braceNightTokens.baseBorder = true ∧
      wcagAaUiContrast braceNightTokens.baseElevated braceNightTokens.baseBorder = true := by
  decide

theorem braceDaylight_border_ui_contrast_all_bases :
    wcagAaUiContrast braceDaylightTokens.base100 braceDaylightTokens.baseBorder = true ∧
      wcagAaUiContrast braceDaylightTokens.base200 braceDaylightTokens.baseBorder = true ∧
      wcagAaUiContrast braceDaylightTokens.base300 braceDaylightTokens.baseBorder = true ∧
      wcagAaUiContrast braceDaylightTokens.baseElevated braceDaylightTokens.baseBorder = true := by
  decide

theorem braceNight_and_daylight_all_roles_pass_canonical :
    meetsWcagAA_Text braceNightTokens.primary braceNightTokens.primaryContent = true ∧
      meetsWcagAA_Text braceNightTokens.secondary braceNightTokens.secondaryContent = true ∧
      meetsWcagAA_Text braceNightTokens.accent braceNightTokens.accentContent = true ∧
      meetsWcagAA_Text braceNightTokens.neutral braceNightTokens.neutralContent = true ∧
      meetsWcagAA_Text braceNightTokens.info braceNightTokens.infoContent = true ∧
      meetsWcagAA_Text braceNightTokens.success braceNightTokens.successContent = true ∧
      meetsWcagAA_Text braceNightTokens.warning braceNightTokens.warningContent = true ∧
      meetsWcagAA_Text braceNightTokens.error braceNightTokens.errorContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.primary braceDaylightTokens.primaryContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.secondary braceDaylightTokens.secondaryContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.accent braceDaylightTokens.accentContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.neutral braceDaylightTokens.neutralContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.info braceDaylightTokens.infoContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.success braceDaylightTokens.successContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.warning braceDaylightTokens.warningContent = true ∧
      meetsWcagAA_Text braceDaylightTokens.error braceDaylightTokens.errorContent = true := by
  decide

def oneUiViewingPct : Nat := 35
def oneUiInteractionPct : Nat := 65
def canonicalStatusBarDp : Nat := 40
def canonicalBottomNavBarHDp : Nat := 48
def canonicalBottomNavBotPadDp : Nat := 8
def canonicalBottomNavSafeDp : Nat := 56
def canonicalGestureReserveDp : Nat := 20
def canonicalGutterDp : Nat := 16
def canonicalImeGapDp : Nat := 8
def canonicalOmniboxHDp : Nat := 52
def canonicalOskMarginDp : Nat := 6
def canonicalOskPadDp : Nat := 6
def canonicalOskRowGapDp : Nat := 5
def canonicalOskKeyGapDp : Nat := 4
def canonicalOskMaxHeightPct : Nat := 36
def canonicalOskMinBarHDp : Nat := 48
def canonicalOskShiftPct : Nat := 16

theorem oneUiViewing_plus_interaction_eq_100 :
    oneUiViewingPct + oneUiInteractionPct = 100 := by
  decide

def viewEndDp (sh : Nat) : Nat :=
  (sh * oneUiViewingPct) / 100

def fullViewingZoneRect (sw sh : Nat) : Rect :=
  { x := 0, y := 0, w := sw, h := viewEndDp sh }

def fullInteractionZoneRect (sw sh : Nat) : Rect :=
  { x := 0, y := viewEndDp sh, w := sw, h := sh - viewEndDp sh }

def viewingZoneRect (sw sh statusBarH : Nat) : Rect :=
  let top := min statusBarH sh
  let splitY := max top (min (viewEndDp sh) sh)
  { x := 0, y := top, w := sw, h := splitY - top }

def interactionZoneRect (sw sh statusBarH navBarH : Nat) : Rect :=
  let top := min statusBarH sh
  let splitY := max top (min (viewEndDp sh) sh)
  let safeBottom := if navBarH ≥ sh then 0 else sh - navBarH
  let bot := max splitY safeBottom
  { x := 0, y := splitY, w := sw, h := bot - splitY }

theorem fullZones_disjoint_y (sw sh : Nat) :
    nonOverlapY (fullViewingZoneRect sw sh) (fullInteractionZoneRect sw sh) := by
  unfold nonOverlapY fullViewingZoneRect fullInteractionZoneRect
  dsimp only
  left
  omega

theorem fullZones_cover_screen (sw sh : Nat) :
    (fullViewingZoneRect sw sh).y = 0 ∧
      (fullViewingZoneRect sw sh).y + (fullViewingZoneRect sw sh).h = (fullInteractionZoneRect sw sh).y ∧
      (fullInteractionZoneRect sw sh).y + (fullInteractionZoneRect sw sh).h = sh := by
  unfold fullViewingZoneRect fullInteractionZoneRect viewEndDp oneUiViewingPct
  dsimp only
  omega

theorem safeZones_disjoint_y (sw sh statusBarH navBarH : Nat) :
    nonOverlapY (viewingZoneRect sw sh statusBarH) (interactionZoneRect sw sh statusBarH navBarH) := by
  unfold nonOverlapY viewingZoneRect interactionZoneRect
  dsimp only
  left
  omega

theorem safeZones_cover_safe_area (sw sh statusBarH navBarH : Nat)
    (hStat : statusBarH ≤ viewEndDp sh)
    (hView : viewEndDp sh ≤ sh - navBarH)
    (hNav : navBarH ≤ sh) :
    (viewingZoneRect sw sh statusBarH).y = statusBarH ∧
      (viewingZoneRect sw sh statusBarH).y + (viewingZoneRect sw sh statusBarH).h =
        (interactionZoneRect sw sh statusBarH navBarH).y ∧
      (interactionZoneRect sw sh statusBarH navBarH).y = viewEndDp sh ∧
      (interactionZoneRect sw sh statusBarH navBarH).y + (interactionZoneRect sw sh statusBarH navBarH).h =
        sh - navBarH := by
  unfold viewingZoneRect interactionZoneRect
  dsimp only
  split <;> omega

structure ViewportSpec where
  widthPx : Nat
  heightPx : Nat
  scaleQ8 : Nat
  deriving DecidableEq, Repr

def ViewportSpec.dpW (vp : ViewportSpec) : Nat :=
  (vp.widthPx * 256) / vp.scaleQ8

def ViewportSpec.dpH (vp : ViewportSpec) : Nat :=
  (vp.heightPx * 256) / vp.scaleQ8

def vpCompact360x800 : ViewportSpec := { widthPx := 360, heightPx := 800, scaleQ8 := 256 }
def vpMid540x1200 : ViewportSpec := { widthPx := 540, heightPx := 1200, scaleQ8 := 384 }
def vpPhone1080x2340 : ViewportSpec := { widthPx := 1080, heightPx := 2340, scaleQ8 := 768 }
def vpTall1080x2400 : ViewportSpec := { widthPx := 1080, heightPx := 2400, scaleQ8 := 768 }

def allReferenceViewports : List ViewportSpec :=
  [ vpCompact360x800, vpMid540x1200, vpPhone1080x2340, vpTall1080x2400 ]

theorem reference_viewport_logical_dp :
    vpCompact360x800.dpW = 360 ∧ vpCompact360x800.dpH = 800 ∧
      vpMid540x1200.dpW = 360 ∧ vpMid540x1200.dpH = 800 ∧
      vpPhone1080x2340.dpW = 360 ∧ vpPhone1080x2340.dpH = 780 ∧
      vpTall1080x2400.dpW = 360 ∧ vpTall1080x2400.dpH = 800 := by
  decide

theorem viewEndDp_reference_viewports :
    viewEndDp vpCompact360x800.dpH = 280 ∧
      viewEndDp vpMid540x1200.dpH = 280 ∧
      viewEndDp vpPhone1080x2340.dpH = 273 ∧
      viewEndDp vpTall1080x2400.dpH = 280 := by
  decide

structure CanonicalControl where
  renderRect : Rect
  hitExpand48 : Bool
  zTier : Nat
  deriving DecidableEq

def CanonicalControl.hitRect (c : CanonicalControl) : Rect :=
  if c.hitExpand48 then expandHitSlopTo48dp c.renderRect 1 else c.renderRect

def rectsDisjointB (a b : Rect) : Bool :=
  decide (a.x + a.w ≤ b.x ∨ b.x + b.w ≤ a.x ∨ a.y + a.h ≤ b.y ∨ b.y + b.h ≤ a.y)

def rectContainsB (outer inner : Rect) : Bool :=
  decide (outer.x ≤ inner.x ∧
    outer.y ≤ inner.y ∧
    inner.x + inner.w ≤ outer.x + outer.w ∧
    inner.y + inner.h ≤ outer.y + outer.h)

def controlMeets48dpB (c : CanonicalControl) : Bool :=
  let h := c.hitRect
  decide (minTouchTargetDp ≤ h.w ∧ minTouchTargetDp ≤ h.h)

def allControlsMeet48dpB (cs : List CanonicalControl) : Bool :=
  cs.all controlMeets48dpB

def allControlsRenderEqHitB (cs : List CanonicalControl) : Bool :=
  cs.all (fun c => decide (c.renderRect = c.hitRect))

def allControlsInZoneB (zone : Rect) (cs : List CanonicalControl) : Bool :=
  cs.all (fun c => rectContainsB zone c.renderRect)

def pairwiseDisjointWith (c : CanonicalControl) : List CanonicalControl → Bool
  | [] => true
  | d :: rest =>
      (c.zTier != d.zTier || rectsDisjointB c.hitRect d.hitRect) &&
        pairwiseDisjointWith c rest

def pairwiseDisjointControlsB : List CanonicalControl → Bool
  | [] => true
  | c :: rest => pairwiseDisjointWith c rest && pairwiseDisjointControlsB rest

theorem rectsDisjointB_eq_true_iff (a b : Rect) :
    rectsDisjointB a b = true ↔ nonOverlapX a b ∨ nonOverlapY a b := by
  unfold rectsDisjointB nonOverlapX nonOverlapY
  simp [decide_eq_true_eq, or_assoc]

theorem rectContainsB_eq_true_iff (outer inner : Rect) :
    rectContainsB outer inner = true ↔ rectContains outer inner := by
  unfold rectContainsB rectContains
  simp [decide_eq_true_eq]

theorem canonicalControl_renderEqHit_of_no_expand (c : CanonicalControl)
    (h : c.hitExpand48 = false) :
    c.renderRect = c.hitRect := by
  simp [CanonicalControl.hitRect, h]

theorem canonicalControl_hitRect_contains_render (c : CanonicalControl) :
    rectContains c.hitRect c.renderRect := by
  unfold CanonicalControl.hitRect
  cases c.hitExpand48
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold rectContains
    omega
  · exact expandHitSlopTo48dp_contains_visual c.renderRect 1

theorem canonicalControl_hitRect_ge_48_of_expand (c : CanonicalControl)
    (h : c.hitExpand48 = true) :
    minTouchTargetDp ≤ c.hitRect.w ∧ minTouchTargetDp ≤ c.hitRect.h := by
  unfold CanonicalControl.hitRect
  simp only [h, ↓reduceIte]
  have hf := expandHitSlopTo48dp_meets_floor c.renderRect 1
  simpa using hf

def mkCtrl (x y w h : Nat) (expand48 : Bool := false) (zTier : Nat := zAppSurface) : CanonicalControl :=
  { renderRect := { x := x, y := y, w := w, h := h }
    hitExpand48 := expand48
    zTier := zTier }

def canonicalOskRawH (sh : Nat) : Nat :=
  (sh * canonicalOskMaxHeightPct) / 100

def canonicalOskMaxH (sh : Nat) : Nat :=
  sh - canonicalGestureReserveDp - sh / 2

def canonicalOskH (sh : Nat) : Nat :=
  min (canonicalOskRawH sh) (canonicalOskMaxH sh)

def canonicalOskY (sh : Nat) : Nat :=
  sh - canonicalGestureReserveDp - canonicalOskH sh

def canonicalOskPanelRect (sw sh : Nat) : Rect :=
  { x := canonicalOskMarginDp
    y := canonicalOskY sh
    w := sw - 2 * canonicalOskMarginDp
    h := canonicalOskH sh }

def canonicalOskInnerW (sw : Nat) : Nat :=
  sw - 2 * (canonicalOskMarginDp + canonicalOskPadDp)

def canonicalOskTotalH (sh : Nat) : Nat :=
  canonicalOskH sh - (2 * canonicalOskPadDp + 4 * canonicalOskRowGapDp)

def canonicalOskBarH (sh : Nat) : Nat :=
  max canonicalOskMinBarHDp ((canonicalOskTotalH sh * 18) / 100)

def canonicalOskKeyH (sh : Nat) : Nat :=
  (canonicalOskTotalH sh - canonicalOskBarH sh) / 4

def canonicalOskControls (sw sh : Nat) : List CanonicalControl :=
  let oskY := canonicalOskY sh
  let iw := canonicalOskInnerW sw
  let barH := canonicalOskBarH sh
  let keyH := canonicalOskKeyH sh
  let x0 := canonicalOskMarginDp + canonicalOskPadDp
  let y0 := oskY + canonicalOskPadDp
  let ry1 := y0 + barH + canonicalOskRowGapDp
  let ry2 := ry1 + keyH + canonicalOskRowGapDp
  let ry3 := ry2 + keyH + canonicalOskRowGapDp
  let ry4 := ry3 + keyH + canonicalOskRowGapDp
  [ mkCtrl x0 y0 (((iw * 82) / 100) - canonicalOskKeyGapDp) barH false zOskOverlay,
    mkCtrl (x0 + (iw * 82) / 100) y0 (iw - (iw * 82) / 100) barH false zOskOverlay,
    mkCtrl x0 ry1 iw keyH false zOskOverlay,
    mkCtrl x0 ry2 iw keyH false zOskOverlay,
    mkCtrl x0 ry3 (((iw * canonicalOskShiftPct) / 100) - canonicalOskKeyGapDp) keyH false zOskOverlay,
    mkCtrl (x0 + (iw * canonicalOskShiftPct) / 100) ry3
      (((iw * 85) / 100) - (iw * canonicalOskShiftPct) / 100 - canonicalOskKeyGapDp) keyH false zOskOverlay,
    mkCtrl (x0 + (iw * 85) / 100) ry3 (iw - (iw * 85) / 100) keyH false zOskOverlay,
    mkCtrl x0 ry4 (((iw * 20) / 100) - canonicalOskKeyGapDp) keyH false zOskOverlay,
    mkCtrl (x0 + (iw * 20) / 100) ry4
      (((iw * 76) / 100) - (iw * 20) / 100 - canonicalOskKeyGapDp) keyH false zOskOverlay,
    mkCtrl (x0 + (iw * 76) / 100) ry4 (iw - (iw * 76) / 100) keyH false zOskOverlay ]

def lockScreenControls (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  [ mkCtrl canonicalGutterDp (sh - 176) cw 48,
    mkCtrl canonicalGutterDp (sh - 116) 152 48,
    mkCtrl (sw - canonicalGutterDp - 124) (sh - 116) 124 48 ]

def homeLauncherControls (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  let ve := viewEndDp sh
  let gw := (cw - 24) / 3
  let step := gw + 12
  let dgap := (cw - 224) / 5
  [ mkCtrl canonicalGutterDp ve cw 56,
    mkCtrl canonicalGutterDp (ve + 72) gw 92,
    mkCtrl (canonicalGutterDp + step) (ve + 72) gw 92,
    mkCtrl (canonicalGutterDp + 2 * step) (ve + 72) gw 92,
    mkCtrl canonicalGutterDp (ve + 178) gw 92,
    mkCtrl (canonicalGutterDp + step) (ve + 178) gw 92,
    mkCtrl (canonicalGutterDp + 2 * step) (ve + 178) gw 92,
    mkCtrl canonicalGutterDp (ve + 286) cw 68,
    mkCtrl (canonicalGutterDp + dgap) (sh - 92) 56 56,
    mkCtrl (canonicalGutterDp + 2 * dgap + 56) (sh - 92) 56 56,
    mkCtrl (canonicalGutterDp + 3 * dgap + 112) (sh - 92) 56 56,
    mkCtrl (canonicalGutterDp + 4 * dgap + 168) (sh - 92) 56 56 ]

def systemSettingsRows (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  let navTop := sh - canonicalBottomNavSafeDp
  [ mkCtrl canonicalGutterDp (navTop - 412) cw 58,
    mkCtrl canonicalGutterDp (navTop - 346) cw 58,
    mkCtrl canonicalGutterDp (navTop - 280) cw 58,
    mkCtrl canonicalGutterDp (navTop - 214) cw 58,
    mkCtrl canonicalGutterDp (navTop - 148) cw 58,
    mkCtrl canonicalGutterDp (navTop - 82) cw 58 ]

def systemSettingsControls (sw sh : Nat) : List CanonicalControl :=
  mkCtrl canonicalGutterDp 48 48 48 :: systemSettingsRows sw sh

def quickSettingsControls (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  let tw := (cw - 12) / 2
  [ mkCtrl (sw - canonicalGutterDp - 136) 54 136 48 false zQuickSettings,
    mkCtrl canonicalGutterDp 114 cw 72 false zQuickSettings,
    mkCtrl canonicalGutterDp 198 tw 68 false zQuickSettings,
    mkCtrl (canonicalGutterDp + tw + 12) 198 tw 68 false zQuickSettings,
    mkCtrl canonicalGutterDp 278 tw 68 false zQuickSettings,
    mkCtrl (canonicalGutterDp + tw + 12) 278 tw 68 false zQuickSettings,
    mkCtrl canonicalGutterDp 358 tw 64 false zQuickSettings,
    mkCtrl (canonicalGutterDp + tw + 12) 358 tw 64 false zQuickSettings,
    mkCtrl canonicalGutterDp 434 cw 96 false zQuickSettings,
    mkCtrl canonicalGutterDp (sh - 72) cw 56 false zQuickSettings ]

def cameraViewfinderControls (sw sh : Nat) : List CanonicalControl :=
  let navTop := sh - canonicalBottomNavSafeDp
  let zx := (sw - 208) / 2
  [ mkCtrl zx (navTop - 142) 64 48,
    mkCtrl (zx + 72) (navTop - 142) 64 48,
    mkCtrl (zx + 144) (navTop - 142) 64 48,
    mkCtrl 24 (navTop - 72) 56 56,
    mkCtrl (sw / 2 - 36) (navTop - 80) 72 72,
    mkCtrl (sw - 24 - 56) (navTop - 72) 56 56 ]

def dialerInteractiveControls (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  let navTop := sh - canonicalBottomNavSafeDp
  let kw := (cw - 24) / 3
  let step := kw + 12
  [ mkCtrl canonicalGutterDp (navTop - 366) kw 64,
    mkCtrl (canonicalGutterDp + step) (navTop - 366) kw 64,
    mkCtrl (canonicalGutterDp + 2 * step) (navTop - 366) kw 64,
    mkCtrl canonicalGutterDp (navTop - 294) kw 64,
    mkCtrl (canonicalGutterDp + step) (navTop - 294) kw 64,
    mkCtrl (canonicalGutterDp + 2 * step) (navTop - 294) kw 64,
    mkCtrl canonicalGutterDp (navTop - 222) kw 64,
    mkCtrl (canonicalGutterDp + step) (navTop - 222) kw 64,
    mkCtrl (canonicalGutterDp + 2 * step) (navTop - 222) kw 64,
    mkCtrl canonicalGutterDp (navTop - 150) kw 64,
    mkCtrl (canonicalGutterDp + step) (navTop - 150) kw 64,
    mkCtrl (canonicalGutterDp + 2 * step) (navTop - 150) kw 64,
    mkCtrl ((sw - 188) / 2) (navTop - 70) 188 56 ]

def dialerEmergencyControls (sw sh : Nat) : List CanonicalControl :=
  mkCtrl canonicalGutterDp 52 (sw - 2 * canonicalGutterDp) 88 :: dialerInteractiveControls sw sh

def clefPdfViewerControls (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  let navTop := sh - canonicalBottomNavSafeDp
  let bw := (cw - 12) / 2
  [ mkCtrl canonicalGutterDp (navTop - 64) bw 48,
    mkCtrl (canonicalGutterDp + bw + 12) (navTop - 64) bw 48 ]

def localApkActionControls (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  let navTop := sh - canonicalBottomNavSafeDp
  [ mkCtrl canonicalGutterDp (navTop - 128) cw 48,
    mkCtrl canonicalGutterDp (navTop - 68) cw 48 ]

def localApkInstallerControls (sw sh : Nat) : List CanonicalControl :=
  mkCtrl canonicalGutterDp 48 48 48 :: localApkActionControls sw sh

def splitClefAndDialerControls (sw sh : Nat) : List CanonicalControl :=
  let usableH := sh - 104
  let availH := usableH - splitDividerDp
  let primaryH := availH / 2
  let secondaryH := availH - primaryH
  [ mkCtrl 0 48 sw primaryH false zAppSurface,
    mkCtrl 0 (48 + primaryH) sw splitDividerDp true zSplitDivider,
    mkCtrl 0 (48 + primaryH + splitDividerDp) sw secondaryH false zAppSurface ]

def bottomNavBarControls (sw sh : Nat) : List CanonicalControl :=
  let cw := sw - 2 * canonicalGutterDp
  let navTop := sh - canonicalBottomNavSafeDp
  let slotW := cw / 3
  [ mkCtrl canonicalGutterDp navTop slotW canonicalBottomNavBarHDp false zAppPopover,
    mkCtrl (canonicalGutterDp + slotW) navTop slotW canonicalBottomNavBarHDp false zAppPopover,
    mkCtrl (canonicalGutterDp + 2 * slotW) navTop slotW canonicalBottomNavBarHDp false zAppPopover ]

def permissionSheetControls (sw sh : Nat) : List CanonicalControl :=
  let innerW := sw - 68
  let denyW := (innerW * 38) / 100
  let allowW := innerW - denyW
  [ mkCtrl 28 (sh - 94) denyW 48 false zSystemPermission,
    mkCtrl (28 + denyW + 12) (sh - 94) allowW 48 false zSystemPermission ]

def waylandBrowserOmniboxClosed (sw sh : Nat) : CanonicalControl :=
  mkCtrl canonicalGutterDp (sh - canonicalGestureReserveDp - canonicalOmniboxHDp)
    (sw - 2 * canonicalGutterDp) canonicalOmniboxHDp false zAppSurface

def waylandBrowserOmniboxOpen (sw sh : Nat) : CanonicalControl :=
  mkCtrl canonicalGutterDp (canonicalOskY sh - canonicalImeGapDp - canonicalOmniboxHDp)
    (sw - 2 * canonicalGutterDp) canonicalOmniboxHDp false zAppSurface

def screenContractHealthy (cs : List CanonicalControl) : Bool :=
  allControlsMeet48dpB cs &&
    pairwiseDisjointControlsB cs

def screenExactContractHealthy (cs : List CanonicalControl) : Bool :=
  allControlsRenderEqHitB cs &&
    screenContractHealthy cs

theorem lockScreen_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (lockScreenControls vp.dpW vp.dpH)) = true := by
  decide

theorem homeLauncher_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (homeLauncherControls vp.dpW vp.dpH)) = true := by
  decide

theorem systemSettings_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (systemSettingsControls vp.dpW vp.dpH)) = true := by
  decide

theorem quickSettings_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (quickSettingsControls vp.dpW vp.dpH)) = true := by
  decide

theorem cameraViewfinder_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (cameraViewfinderControls vp.dpW vp.dpH)) = true := by
  decide

theorem dialerEmergency_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (dialerEmergencyControls vp.dpW vp.dpH)) = true := by
  decide

theorem clefPdfViewer_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (clefPdfViewerControls vp.dpW vp.dpH)) = true := by
  decide

theorem localApkInstaller_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (localApkInstallerControls vp.dpW vp.dpH)) = true := by
  decide

theorem bottomNavBar_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (bottomNavBarControls vp.dpW vp.dpH)) = true := by
  decide

theorem permissionSheet_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (permissionSheetControls vp.dpW vp.dpH)) = true := by
  decide

theorem canonicalOsk_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenExactContractHealthy (canonicalOskControls vp.dpW vp.dpH)) = true := by
  decide

theorem splitClefAndDialer_contract_all_viewports :
    allReferenceViewports.all (fun vp => screenContractHealthy (splitClefAndDialerControls vp.dpW vp.dpH)) = true := by
  decide

theorem waylandBrowser_omnibox_48dp_all_viewports :
    allReferenceViewports.all (fun vp =>
      controlMeets48dpB (waylandBrowserOmniboxClosed vp.dpW vp.dpH) &&
      controlMeets48dpB (waylandBrowserOmniboxOpen vp.dpW vp.dpH)) = true := by
  decide

theorem all_screens_render_eq_hit_48dp_disjoint_all_viewports :
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (lockScreenControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (homeLauncherControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (systemSettingsControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (quickSettingsControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (cameraViewfinderControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (dialerEmergencyControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (clefPdfViewerControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (localApkInstallerControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (bottomNavBarControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (permissionSheetControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenExactContractHealthy (canonicalOskControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      screenContractHealthy (splitClefAndDialerControls vp.dpW vp.dpH)) = true ∧
    allReferenceViewports.all (fun vp =>
      controlMeets48dpB (waylandBrowserOmniboxClosed vp.dpW vp.dpH) &&
      controlMeets48dpB (waylandBrowserOmniboxOpen vp.dpW vp.dpH)) = true :=
  ⟨lockScreen_contract_all_viewports,
   homeLauncher_contract_all_viewports,
   systemSettings_contract_all_viewports,
   quickSettings_contract_all_viewports,
   cameraViewfinder_contract_all_viewports,
   dialerEmergency_contract_all_viewports,
   clefPdfViewer_contract_all_viewports,
   localApkInstaller_contract_all_viewports,
   bottomNavBar_contract_all_viewports,
   permissionSheet_contract_all_viewports,
   canonicalOsk_contract_all_viewports,
   splitClefAndDialer_contract_all_viewports,
   waylandBrowser_omnibox_48dp_all_viewports⟩

theorem all_primary_thumb_controls_in_interaction_zone_all_viewports :
    allReferenceViewports.all (fun vp =>
      let sw := vp.dpW
      let sh := vp.dpH
      let zoneFull := interactionZoneRect sw sh canonicalStatusBarDp canonicalGestureReserveDp
      let zoneNav := interactionZoneRect sw sh canonicalStatusBarDp canonicalBottomNavSafeDp
      allControlsInZoneB zoneFull (lockScreenControls sw sh) &&
      allControlsInZoneB zoneFull (homeLauncherControls sw sh) &&
      allControlsInZoneB zoneNav (systemSettingsRows sw sh) &&
      allControlsInZoneB zoneNav (cameraViewfinderControls sw sh) &&
      allControlsInZoneB zoneNav (dialerInteractiveControls sw sh) &&
      allControlsInZoneB zoneNav (clefPdfViewerControls sw sh) &&
      allControlsInZoneB zoneNav (localApkActionControls sw sh) &&
      allControlsInZoneB zoneFull (canonicalOskControls sw sh) &&
      rectContainsB zoneFull (waylandBrowserOmniboxClosed sw sh).renderRect &&
      rectContainsB zoneFull (waylandBrowserOmniboxOpen sw sh).renderRect) = true := by
  decide

theorem all_primary_thumb_controls_in_full_interaction_zone_all_viewports :
    allReferenceViewports.all (fun vp =>
      let sw := vp.dpW
      let sh := vp.dpH
      let z := fullInteractionZoneRect sw sh
      allControlsInZoneB z (lockScreenControls sw sh) &&
      allControlsInZoneB z (homeLauncherControls sw sh) &&
      allControlsInZoneB z (systemSettingsRows sw sh) &&
      allControlsInZoneB z (cameraViewfinderControls sw sh) &&
      allControlsInZoneB z (dialerInteractiveControls sw sh) &&
      allControlsInZoneB z (clefPdfViewerControls sw sh) &&
      allControlsInZoneB z (localApkActionControls sw sh) &&
      allControlsInZoneB z (canonicalOskControls sw sh) &&
      rectContainsB z (waylandBrowserOmniboxClosed sw sh).renderRect &&
      rectContainsB z (waylandBrowserOmniboxOpen sw sh).renderRect) = true := by
  decide

theorem splitClefAndDialer_matches_computeSplitPanes_any (sw sh : Nat) (hsh : 552 ≤ sh) :
    ∃ p : SplitPanes,
      computeSplitPanes (sh - 104) splitDividerDp splitMinPaneDp .half = some p ∧
      splitClefAndDialerControls sw sh =
        [ mkCtrl 0 (48 + p.primaryTop) sw p.primaryH false zAppSurface,
          mkCtrl 0 (48 + p.dividerTop) sw p.dividerH true zSplitDivider,
          mkCtrl 0 (48 + p.secondaryTop) sw p.secondaryH false zAppSurface ] := by
  have hSuf : 2 * splitMinPaneDp + splitDividerDp ≤ sh - 104 := by
    unfold splitMinPaneDp splitDividerDp; omega
  have hPos : 0 < splitMinPaneDp := by decide
  have hSome := computeSplitPanes_some_when_sufficient (sh - 104) splitDividerDp splitMinPaneDp .half hPos hSuf
  cases hp : computeSplitPanes (sh - 104) splitDividerDp splitMinPaneDp .half with
  | none => simp [hp] at hSome
  | some p =>
    refine ⟨p, rfl, ?_⟩
    unfold computeSplitPanes at hp
    have hnz : splitMinPaneDp ≠ 0 := by decide
    have hns : ¬ (sh - 104 < 2 * splitMinPaneDp + splitDividerDp) := by omega
    simp only [hnz, decide_false, hns, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hp
    injection hp with heq
    subst heq
    unfold splitClefAndDialerControls targetPrimaryHeight clampNat
    dsimp only
    have hlo : ¬ ((sh - 104 - splitDividerDp) / 2 < splitMinPaneDp) := by
      unfold splitMinPaneDp splitDividerDp; omega
    have hhi : ¬ ((sh - 104 - splitDividerDp) / 2 > sh - 104 - splitDividerDp - splitMinPaneDp) := by
      unfold splitMinPaneDp splitDividerDp; omega
    simp only [hlo, hhi, ↓reduceIte]
    simp only [Nat.add_zero, Nat.add_assoc]

theorem splitClefAndDialer_matches_computeSplitPanes_all_viewports :
    allReferenceViewports.all (fun vp =>
      let sw := vp.dpW
      let sh := vp.dpH
      let usableH := sh - 104
      match computeSplitPanes usableH splitDividerDp splitMinPaneDp .half with
      | none => false
      | some p =>
        splitClefAndDialerControls sw sh ==
          [ mkCtrl 0 (48 + p.primaryTop) sw p.primaryH false zAppSurface,
            mkCtrl 0 (48 + p.dividerTop) sw p.dividerH true zSplitDivider,
            mkCtrl 0 (48 + p.secondaryTop) sw p.secondaryH false zAppSurface ]) = true := by
  rw [List.all_eq_true]
  intro vp hmem
  have hsh : 552 ≤ vp.dpH := by
    simp only [allReferenceViewports, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨p, hp, hEq⟩ := splitClefAndDialer_matches_computeSplitPanes_any vp.dpW vp.dpH hsh
  simp only [hp, hEq, beq_self_eq_true]

theorem waylandBrowser_omnibox_open_above_osk_with_gap (sw sh : Nat)
    (hsh : 200 ≤ sh) :
    let omni := (waylandBrowserOmniboxOpen sw sh).renderRect
    omni.y + omni.h + canonicalImeGapDp = canonicalOskY sh ∧
      omni.y + omni.h + 8 ≤ canonicalOskY sh := by
  unfold waylandBrowserOmniboxOpen mkCtrl canonicalOskY canonicalOskH
    canonicalOskRawH canonicalOskMaxH canonicalImeGapDp canonicalOmniboxHDp
    canonicalGestureReserveDp canonicalOskMaxHeightPct
  dsimp only
  omega

theorem waylandBrowser_omnibox_closed_above_gesture_reserve (sw sh : Nat)
    (hsh : canonicalGestureReserveDp + canonicalOmniboxHDp ≤ sh) :
    let omni := (waylandBrowserOmniboxClosed sw sh).renderRect
    omni.y + omni.h = sh - canonicalGestureReserveDp ∧
      omni.y + omni.h ≤ sh - canonicalGestureReserveDp := by
  unfold waylandBrowserOmniboxClosed mkCtrl canonicalGestureReserveDp canonicalOmniboxHDp at *
  dsimp only
  omega

theorem waylandBrowser_omnibox_all_viewports_verified :
    allReferenceViewports.all (fun vp =>
      let oOpen := (waylandBrowserOmniboxOpen vp.dpW vp.dpH).renderRect
      let oClosed := (waylandBrowserOmniboxClosed vp.dpW vp.dpH).renderRect
      decide (oOpen.y + oOpen.h + canonicalImeGapDp = canonicalOskY vp.dpH ∧
        oClosed.y + oClosed.h ≤ vp.dpH - canonicalGestureReserveDp)) = true := by
  decide

theorem canonicalOsk_panel_y_ge_half_sh (sw sh : Nat) (hsh : 40 ≤ sh) :
    sh / 2 ≤ (canonicalOskPanelRect sw sh).y := by
  unfold canonicalOskPanelRect canonicalOskY canonicalOskH canonicalOskMaxH canonicalGestureReserveDp
  dsimp only
  omega

theorem canonicalOsk_shift_and_bar_ge_48dp_all_viewports :
    allReferenceViewports.all (fun vp =>
      let iw := canonicalOskInnerW vp.dpW
      let shiftW := ((iw * canonicalOskShiftPct) / 100) - canonicalOskKeyGapDp
      let barH := canonicalOskBarH vp.dpH
      decide (48 ≤ shiftW ∧ 48 ≤ barH)) = true := by
  decide

theorem zOrder_strict_monotonicity_unified :
    zWallpaper < zSplitDivider ∧
      zSplitDivider < zOskOverlay ∧
      zOskOverlay < zQuickSettings ∧
      zQuickSettings < zSystemPermission ∧
      zSystemPermission < zSystemHud ∧
      zSystemHud < zHardwareOverlay := by
  decide

theorem zOrder_unified_values :
    zWallpaper = 0 ∧
      zSplitDivider = 300 ∧
      zOskOverlay = 400 ∧
      zQuickSettings = 500 ∧
      zSystemPermission = 600 ∧
      zSystemHud = 1000 ∧
      zHardwareOverlay = 1100 := by
  decide

theorem zSystemHud_strictly_above_app_osk_shade_permission :
    zAppSurface < zSystemHud ∧
      zOskOverlay < zSystemHud ∧
      zQuickSettings < zSystemHud ∧
      zSystemPermission < zSystemHud := by
  decide

inductive DeviceLockState where
  | bfu
  | screenLocked
  | emergencyWiped
  | unlocked
  deriving DecidableEq, Repr

def isEmergencyNumber (digits : String) : Bool :=
  digits == "112" || digits == "911" || digits == "999" || digits == "000"

inductive NowBarGlanceStatus where
  | redactedPqcOnly
  | wipedBanner
  | fullLiveStatus
  deriving DecidableEq, Repr

def lockScreenNowBarStatus (s : DeviceLockState) : NowBarGlanceStatus :=
  match s with
  | .bfu => .redactedPqcOnly
  | .screenLocked => .redactedPqcOnly
  | .emergencyWiped => .wipedBanner
  | .unlocked => .fullLiveStatus

structure LockScreenModel where
  lockState : DeviceLockState
  shadeOpen : Bool
  oskVisible : Bool
  privateSpaceOpen : Bool
  callActive : Bool
  dialedNumber : String
  deriving DecidableEq, Repr

def tryOpenShade (m : LockScreenModel) (want : Bool) : LockScreenModel :=
  match m.lockState with
  | .unlocked => { m with shadeOpen := want }
  | _ => { m with shadeOpen := false }

def tryShowOsk (m : LockScreenModel) (want : Bool) : LockScreenModel :=
  match m.lockState with
  | .unlocked => { m with oskVisible := want }
  | _ => { m with oskVisible := false }

def tryTogglePrivateSpace (m : LockScreenModel) : LockScreenModel :=
  match m.lockState with
  | .unlocked => { m with privateSpaceOpen := !m.privateSpaceOpen }
  | _ => { m with privateSpaceOpen := false }

def tryPlaceCall (m : LockScreenModel) (digits : String) : LockScreenModel :=
  if m.lockState == .unlocked || isEmergencyNumber digits then
    { m with callActive := true, dialedNumber := digits }
  else
    { m with callActive := false, dialedNumber := "" }

def tryUnlockDevice (m : LockScreenModel) (authVerified : Bool) : LockScreenModel :=
  if !authVerified then
    m
  else
    match m.lockState with
    | .bfu => { m with lockState := .unlocked }
    | .screenLocked => { m with lockState := .unlocked }
    | .emergencyWiped => m
    | .unlocked => m

def triggerEmergencyWipe (_m : LockScreenModel) : LockScreenModel :=
  { lockState := .emergencyWiped
    shadeOpen := false
    oskVisible := false
    privateSpaceOpen := false
    callActive := false
    dialedNumber := "" }

theorem isEmergencyNumber_allows_canonical_codes :
    isEmergencyNumber "112" = true ∧
      isEmergencyNumber "911" = true ∧
      isEmergencyNumber "999" = true ∧
      isEmergencyNumber "000" = true := by
  decide

theorem isEmergencyNumber_rejects_non_emergency :
    isEmergencyNumber "" = false ∧
      isEmergencyNumber "123" = false ∧
      isEmergencyNumber "5550199" = false := by
  decide

theorem lockScreen_blocks_shade_when_not_unlocked (m : LockScreenModel) (want : Bool)
    (h : m.lockState ≠ .unlocked) :
    (tryOpenShade m want).shadeOpen = false := by
  cases hls : m.lockState <;> simp [tryOpenShade, hls] at h ⊢

theorem lockScreen_blocks_osk_when_not_unlocked (m : LockScreenModel) (want : Bool)
    (h : m.lockState ≠ .unlocked) :
    (tryShowOsk m want).oskVisible = false := by
  cases hls : m.lockState <;> simp [tryShowOsk, hls] at h ⊢

theorem lockScreen_blocks_private_space_when_not_unlocked (m : LockScreenModel)
    (h : m.lockState ≠ .unlocked) :
    (tryTogglePrivateSpace m).privateSpaceOpen = false := by
  cases hls : m.lockState <;> simp [tryTogglePrivateSpace, hls] at h ⊢

theorem lockScreen_blocks_non_emergency_call_when_not_unlocked
    (m : LockScreenModel) (digits : String)
    (h : m.lockState ≠ .unlocked)
    (hne : isEmergencyNumber digits = false) :
    (tryPlaceCall m digits).callActive = false := by
  unfold tryPlaceCall
  cases hls : m.lockState <;> simp [hls, hne] at h ⊢

theorem lockScreen_permits_emergency_call_any_state
    (m : LockScreenModel) (digits : String)
    (he : isEmergencyNumber digits = true) :
    (tryPlaceCall m digits).callActive = true ∧
      (tryPlaceCall m digits).dialedNumber = digits := by
  simp [tryPlaceCall, he]

theorem lockScreen_permits_all_four_emergency_codes_all_states :
    ([DeviceLockState.bfu, .screenLocked, .emergencyWiped, .unlocked]).all (fun st =>
      (["112", "911", "999", "000"]).all (fun code =>
        let m : LockScreenModel :=
          { lockState := st, shadeOpen := false, oskVisible := false,
            privateSpaceOpen := false, callActive := false, dialedNumber := "" }
        (tryPlaceCall m code).callActive)) = true := by
  decide

theorem emergencyWiped_is_terminal_under_unlock (m : LockScreenModel) (auth : Bool)
    (hw : m.lockState = .emergencyWiped) :
    (tryUnlockDevice m auth).lockState = .emergencyWiped := by
  unfold tryUnlockDevice
  cases auth <;> simp [hw]

theorem lockScreen_nowBar_status_all_states :
    lockScreenNowBarStatus .bfu = .redactedPqcOnly ∧
      lockScreenNowBarStatus .screenLocked = .redactedPqcOnly ∧
      lockScreenNowBarStatus .emergencyWiped = .wipedBanner ∧
      lockScreenNowBarStatus .unlocked = .fullLiveStatus := by
  decide

theorem triggerEmergencyWipe_locks_all_surfaces (m : LockScreenModel) :
    let w := triggerEmergencyWipe m
    w.lockState = .emergencyWiped ∧
      w.shadeOpen = false ∧
      w.oskVisible = false ∧
      w.privateSpaceOpen = false ∧
      w.callActive = false := by
  simp [triggerEmergencyWipe]

inductive QuickPanelMode where
  | unified
  | split
  deriving DecidableEq, Repr

inductive QuickPanelSplitPage where
  | quick
  | notif
  deriving DecidableEq, Repr

structure QuickPanelState where
  mode : QuickPanelMode
  openShade : Bool
  activeSplitPage : QuickPanelSplitPage
  radio : RadioControllerState
  longevityCap80 : Bool
  settingsLongevityCap80 : Bool
  ltpoAnimSnappy : Bool
  authVerifiedForRearm : Bool
  isLocked : Bool
  deriving DecidableEq

def defaultQuickPanelState : QuickPanelState :=
  { mode := .unified
    openShade := false
    activeSplitPage := .quick
    radio :=
      { wifiDesired := false
        btDesired := false
        cellDesired := false
        airplaneEnabled := false
        killSwitchLatched := false
        radioPowered := false
        dmaDetached := true }
    longevityCap80 := true
    settingsLongevityCap80 := true
    ltpoAnimSnappy := false
    authVerifiedForRearm := false
    isLocked := false }

def toggleQuickPanelMode (s : QuickPanelState) : QuickPanelState :=
  { s with
    mode := match s.mode with
      | .unified => .split
      | .split => .unified }

def engageQuickPanelKillSwitch (s : QuickPanelState) : QuickPanelState :=
  { s with radio := applyControllerKillSwitch s.radio }

def rearmQuickPanelKillSwitch (s : QuickPanelState) (role : CallerRole) (dwellMs : Nat) : QuickPanelState :=
  if s.isLocked then
    s
  else
    let nextRadio := rearmControllerAfterAuthenticatedUser s.radio role s.authVerifiedForRearm dwellMs
    if nextRadio.killSwitchLatched == false && s.radio.killSwitchLatched == true then
      { s with radio := nextRadio, authVerifiedForRearm := false }
    else
      { s with radio := nextRadio }

def setQuickPanelWifi (s : QuickPanelState) (want : Bool) : QuickPanelState :=
  { s with radio := setWifiDesired s.radio want }

def setQuickPanelBt (s : QuickPanelState) (want : Bool) : QuickPanelState :=
  { s with radio := setBtDesired s.radio want }

def setQuickPanelCell (s : QuickPanelState) (want : Bool) : QuickPanelState :=
  { s with radio := setCellDesired s.radio want }

def setQuickPanelAirplane (s : QuickPanelState) (enabled : Bool) : QuickPanelState :=
  { s with radio := setAirplaneEnabled s.radio enabled }

def toggleLongevityCap80 (s : QuickPanelState) : QuickPanelState :=
  let next := !s.longevityCap80
  { s with longevityCap80 := next, settingsLongevityCap80 := next }

theorem defaultQuickPanelMode_is_unified :
    defaultQuickPanelState.mode = .unified := by
  rfl

theorem toggleQuickPanelMode_involution (s : QuickPanelState) :
    toggleQuickPanelMode (toggleQuickPanelMode s) = s := by
  cases s with
  | mk mode o p r l1 l2 lt auth lk =>
    cases mode <;> rfl

theorem toggleQuickPanelMode_preserves_radio_and_killSwitch (s : QuickPanelState) :
    (toggleQuickPanelMode s).radio = s.radio ∧
      (toggleQuickPanelMode s).radio.killSwitchLatched = s.radio.killSwitchLatched ∧
      (toggleQuickPanelMode s).longevityCap80 = s.longevityCap80 := by
  exact ⟨rfl, rfl, rfl⟩

theorem engageQuickPanelKillSwitch_detaches_all_radios_and_dma (s : QuickPanelState) :
    let r := (engageQuickPanelKillSwitch s).radio
    r.killSwitchLatched = true ∧
      r.wifiDesired = false ∧
      r.btDesired = false ∧
      r.cellDesired = false ∧
      r.radioPowered = false ∧
      r.dmaDetached = true := by
  simp [engageQuickPanelKillSwitch, applyControllerKillSwitch]

theorem killSwitchLatched_invariant_under_all_radio_toggles
    (s : QuickPanelState) (want : Bool)
    (hl : s.radio.killSwitchLatched = true)
    (hClean : s.radio.wifiDesired = false ∧ s.radio.btDesired = false ∧ s.radio.cellDesired = false) :
    let rw := (setQuickPanelWifi s want).radio
    let rb := (setQuickPanelBt s want).radio
    let rc := (setQuickPanelCell s want).radio
    let ra := (setQuickPanelAirplane s want).radio
    (rw.killSwitchLatched = true ∧ !rw.wifiDesired && !rw.btDesired && !rw.cellDesired && !rw.radioPowered && rw.dmaDetached) ∧
    (rb.killSwitchLatched = true ∧ !rb.wifiDesired && !rb.btDesired && !rb.cellDesired && !rb.radioPowered && rb.dmaDetached) ∧
    (rc.killSwitchLatched = true ∧ !rc.wifiDesired && !rc.btDesired && !rc.cellDesired && !rc.radioPowered && rc.dmaDetached) ∧
    (ra.killSwitchLatched = true ∧ !ra.wifiDesired && !ra.btDesired && !ra.cellDesired && !ra.radioPowered && ra.dmaDetached) := by
  rcases hClean with ⟨hw, hb, hc⟩
  simp [setQuickPanelWifi, setQuickPanelBt, setQuickPanelCell, setQuickPanelAirplane,
    setWifiDesired, setBtDesired, setCellDesired, setAirplaneEnabled, hl, hw, hb, hc]

theorem rearmQuickPanel_requires_system_unlocked_auth_and_dwell
    (s : QuickPanelState) (role : CallerRole) (dwellMs : Nat)
    (hLatched : s.radio.killSwitchLatched = true)
    (hCleared : (rearmQuickPanelKillSwitch s role dwellMs).radio.killSwitchLatched = false) :
    role = .systemCompositor ∧
      s.isLocked = false ∧
      s.authVerifiedForRearm = true ∧
      minPromptDwellMs ≤ dwellMs := by
  unfold rearmQuickPanelKillSwitch at hCleared
  cases hlk : s.isLocked
  · simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hCleared
    cases role with
    | systemCompositor =>
      cases hauth : s.authVerifiedForRearm
      · simp [rearmControllerAfterAuthenticatedUser, hauth, hLatched] at hCleared
      · by_cases hd : dwellMs ≥ minPromptDwellMs
        · exact ⟨rfl, rfl, rfl, hd⟩
        · simp [rearmControllerAfterAuthenticatedUser, hauth, hd, hLatched] at hCleared
    | nativeApp =>
      simp [rearmControllerAfterAuthenticatedUser, hLatched] at hCleared
    | waylandClient =>
      simp [rearmControllerAfterAuthenticatedUser, hLatched] at hCleared
  · simp [hlk, hLatched] at hCleared

theorem rearmQuickPanel_rejects_dwell_249 (s : QuickPanelState) (role : CallerRole)
    (hLatched : s.radio.killSwitchLatched = true) :
    (rearmQuickPanelKillSwitch s role 249).radio.killSwitchLatched = true := by
  by_cases hc : (rearmQuickPanelKillSwitch s role 249).radio.killSwitchLatched = false
  · have hr := rearmQuickPanel_requires_system_unlocked_auth_and_dwell s role 249 hLatched hc
    unfold minPromptDwellMs at hr
    omega
  · cases hval : (rearmQuickPanelKillSwitch s role 249).radio.killSwitchLatched
    · exact absurd hval hc
    · rfl

theorem rearmQuickPanel_clears_one_shot_auth (s : QuickPanelState) (dwellMs : Nat)
    (hLatched : s.radio.killSwitchLatched = true)
    (hUnlocked : s.isLocked = false)
    (hAuth : s.authVerifiedForRearm = true)
    (hDwell : minPromptDwellMs ≤ dwellMs) :
    (rearmQuickPanelKillSwitch s .systemCompositor dwellMs).radio.killSwitchLatched = false ∧
      (rearmQuickPanelKillSwitch s .systemCompositor dwellMs).authVerifiedForRearm = false := by
  simp [rearmQuickPanelKillSwitch, rearmControllerAfterAuthenticatedUser,
    hLatched, hUnlocked, hAuth, hDwell]

theorem toggleLongevityCap80_keeps_sync (s : QuickPanelState) :
    (toggleLongevityCap80 s).longevityCap80 = (toggleLongevityCap80 s).settingsLongevityCap80 := by
  rfl

theorem permissionTap_antiTapjack_iff (c : PromptTapCheck) :
    validatePermissionTap c = true ↔
      c.isSynthetic = false ∧
        c.occludingOverlayCount = 0 ∧
        c.unoccludedDwellMs ≥ minPromptDwellMs ∧
        c.tapInAcceptBtn = true := by
  constructor
  · exact validatePermissionTap_sound c
  · rintro ⟨h1, h2, h3, h4⟩
    exact validatePermissionTap_complete c h1 h2 h3 h4

theorem permissionSheet_preempts_osk_unconditionally
    (osk : OskState) (showPermissionSheet : Bool)
    (h : showPermissionSheet = true) :
    oskEffectiveVisible osk showPermissionSheet = false :=
  oskEffectiveVisible_suppressed osk showPermissionSheet h

theorem permissionSheet_preempts_osk_hitTest_none
    (visible : Bool) (sw sh scaleQ8 : Nat) (px py : Int) :
    oskHitTest visible true sw sh scaleQ8 px py = none :=
  oskHitTest_permission_sheet_none visible sw sh scaleQ8 px py

structure WlTextInputState where
  pendingEnabled : Bool
  pendingDomainId : Nat
  pendingContentPurpose : Nat
  committedEnabled : Bool
  imeOskRequested : Bool
  imeActiveDomainId : Nat
  imeContentPurpose : Nat
  focusedDomainId : Nat
  privateLockedDomain : Nat
  lockedDomainIds : List Nat
  deriving DecidableEq, Repr

def wlTextInputEnable (s : WlTextInputState) (domainId : Nat) : WlTextInputState :=
  { s with pendingEnabled := true, pendingDomainId := domainId }

def wlTextInputDisable (s : WlTextInputState) : WlTextInputState :=
  { s with pendingEnabled := false, pendingDomainId := 0 }

def wlTextInputSetContentType (s : WlTextInputState) (purpose : Nat) : WlTextInputState :=
  { s with pendingContentPurpose := purpose }

def wlDomainLocked (s : WlTextInputState) (dom : Nat) : Bool :=
  dom == s.privateLockedDomain || s.lockedDomainIds.contains dom

def wlTextInputCommit (s : WlTextInputState) : WlTextInputState :=
  if s.pendingEnabled then
    if s.pendingDomainId != 0 &&
        s.pendingDomainId == s.focusedDomainId &&
        !wlDomainLocked s s.pendingDomainId then
      { s with
        committedEnabled := true
        imeOskRequested := true
        imeActiveDomainId := s.pendingDomainId
        imeContentPurpose := s.pendingContentPurpose }
    else
      { s with
        committedEnabled := false
        imeOskRequested := false
        imeActiveDomainId := 0 }
  else
    { s with
      committedEnabled := false
      imeOskRequested := false
      imeActiveDomainId := 0 }

def wlImeOskEffectiveVisible (s : WlTextInputState) (showPermissionSheet : Bool) : Bool :=
  !showPermissionSheet &&
    s.imeOskRequested &&
    s.imeActiveDomainId != 0 &&
    s.imeActiveDomainId != s.privateLockedDomain &&
    !s.lockedDomainIds.contains s.imeActiveDomainId &&
    s.focusedDomainId != 0 &&
    s.focusedDomainId == s.imeActiveDomainId

theorem wlTextInputEnable_only_mutates_pending (s : WlTextInputState) (dom : Nat) :
    let s' := wlTextInputEnable s dom
    s'.committedEnabled = s.committedEnabled ∧
      s'.imeOskRequested = s.imeOskRequested ∧
      s'.imeActiveDomainId = s.imeActiveDomainId ∧
      s'.imeContentPurpose = s.imeContentPurpose := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem wlTextInputDisable_only_mutates_pending (s : WlTextInputState) :
    let s' := wlTextInputDisable s
    s'.committedEnabled = s.committedEnabled ∧
      s'.imeOskRequested = s.imeOskRequested ∧
      s'.imeActiveDomainId = s.imeActiveDomainId ∧
      s'.imeContentPurpose = s.imeContentPurpose := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem wlTextInputSetContentType_only_mutates_pending (s : WlTextInputState) (purpose : Nat) :
    let s' := wlTextInputSetContentType s purpose
    s'.committedEnabled = s.committedEnabled ∧
      s'.imeOskRequested = s.imeOskRequested ∧
      s'.imeActiveDomainId = s.imeActiveDomainId ∧
      s'.imeContentPurpose = s.imeContentPurpose := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem wlImeOskEffectiveVisible_iff (s : WlTextInputState) (showPermissionSheet : Bool) :
    wlImeOskEffectiveVisible s showPermissionSheet = true ↔
      showPermissionSheet = false ∧
        s.imeOskRequested = true ∧
        s.imeActiveDomainId ≠ 0 ∧
        s.imeActiveDomainId ≠ s.privateLockedDomain ∧
        s.lockedDomainIds.contains s.imeActiveDomainId = false ∧
        s.focusedDomainId ≠ 0 ∧
        s.focusedDomainId = s.imeActiveDomainId := by
  unfold wlImeOskEffectiveVisible
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

theorem wlImeOskEffectiveVisible_false_when_permission_sheet (s : WlTextInputState) :
    wlImeOskEffectiveVisible s true = false := by
  simp [wlImeOskEffectiveVisible]

theorem wlImeOskEffectiveVisible_false_when_unfocused (s : WlTextInputState)
    (showPermissionSheet : Bool) (h : s.focusedDomainId = 0) :
    wlImeOskEffectiveVisible s showPermissionSheet = false := by
  simp [wlImeOskEffectiveVisible, h]

theorem wlImeOskEffectiveVisible_false_when_domain_locked (s : WlTextInputState)
    (showPermissionSheet : Bool) (h : s.lockedDomainIds.contains s.imeActiveDomainId = true) :
    wlImeOskEffectiveVisible s showPermissionSheet = false := by
  unfold wlImeOskEffectiveVisible
  rw [h]
  simp

theorem wlTextInputCommit_latches_when_focused_and_unlocked
    (s : WlTextInputState) (dom purpose : Nat)
    (hNz : dom ≠ 0)
    (hFocus : s.focusedDomainId = dom)
    (hUnlocked : wlDomainLocked s dom = false) :
    let s' := wlTextInputCommit (wlTextInputSetContentType (wlTextInputEnable s dom) purpose)
    s'.imeOskRequested = true ∧
      s'.imeActiveDomainId = dom ∧
      s'.imeContentPurpose = purpose ∧
      wlImeOskEffectiveVisible s' false = true := by
  unfold wlDomainLocked at hUnlocked
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnlocked
  have hNePriv : dom ≠ s.privateLockedDomain := hUnlocked.1
  have hNotCont : s.lockedDomainIds.contains dom = false := hUnlocked.2
  have hBneNz : (dom != 0) = true := bne_iff_ne.mpr hNz
  have hBeqPriv : (dom == s.privateLockedDomain) = false := beq_eq_false_iff_ne.mpr hNePriv
  have hBnePriv : (dom != s.privateLockedDomain) = true := bne_iff_ne.mpr hNePriv
  dsimp only
  unfold wlTextInputCommit wlTextInputSetContentType wlTextInputEnable wlDomainLocked
  simp only [↓reduceIte, hFocus, beq_self_eq_true, hBneNz, hBeqPriv, hNotCont,
    Bool.false_or, Bool.not_false, Bool.and_self, true_and]
  unfold wlImeOskEffectiveVisible
  simp only [Bool.not_false, hBneNz, hBnePriv, hNotCont,
    beq_self_eq_true, Bool.and_self]

def oskShiftNextLayer : OskLayer → OskLayer
  | .lower => .upper
  | .upper => .lower
  | .urlSymbols => .upper

def oskSymNextLayer : OskLayer → OskLayer
  | .urlSymbols => .lower
  | .lower => .urlSymbols
  | .upper => .urlSymbols

theorem oskShiftNextLayer_transitions :
    oskShiftNextLayer .lower = .upper ∧
      oskShiftNextLayer .upper = .lower ∧
      oskShiftNextLayer .urlSymbols = .upper := by
  decide

theorem oskSymNextLayer_transitions :
    oskSymNextLayer .urlSymbols = .lower ∧
      oskSymNextLayer .lower = .urlSymbols ∧
      oskSymNextLayer .upper = .urlSymbols := by
  decide

structure ScanoutFrameGate where
  bgRendered : Bool
  surfacesComposited : Bool
  oskConsidered : Bool
  hudZ1000Sealed : Bool
  pixelCount : Nat
  deriving DecidableEq, Repr

def scanoutGateReady (g : ScanoutFrameGate) : Bool :=
  g.bgRendered &&
    g.surfacesComposited &&
    g.oskConsidered &&
    g.hudZ1000Sealed &&
    decide (0 < g.pixelCount)

structure DoubleBufferFb where
  backBuf : List Nat
  liveFb : List Nat
  deriving DecidableEq, Repr

def renderIntermediateClearBackbuf (fb : DoubleBufferFb) (clearColor : Nat) : DoubleBufferFb :=
  { fb with backBuf := List.replicate fb.backBuf.length clearColor }

def presentAtomicBackbuffer (g : ScanoutFrameGate) (fb : DoubleBufferFb) : Option DoubleBufferFb :=
  if scanoutGateReady g &&
      decide (g.pixelCount ≤ fb.backBuf.length) &&
      decide (g.pixelCount ≤ fb.liveFb.length) then
    some { fb with liveFb := fb.backBuf.take g.pixelCount ++ fb.liveFb.drop g.pixelCount }
  else
    none

theorem doubleBuffer_clear_never_mutates_liveFb (fb : DoubleBufferFb) (clearColor : Nat) :
    (renderIntermediateClearBackbuf fb clearColor).liveFb = fb.liveFb := by
  rfl

theorem presentAtomicBackbuffer_requires_all_gates
    (g : ScanoutFrameGate) (fb fb' : DoubleBufferFb)
    (h : presentAtomicBackbuffer g fb = some fb') :
    g.bgRendered = true ∧
      g.surfacesComposited = true ∧
      g.oskConsidered = true ∧
      g.hudZ1000Sealed = true ∧
      0 < g.pixelCount ∧
      g.pixelCount ≤ fb.backBuf.length ∧
      g.pixelCount ≤ fb.liveFb.length := by
  unfold presentAtomicBackbuffer scanoutGateReady at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1.1.1.1.1.1, hcond.1.1.1.1.1.2, hcond.1.1.1.1.2,
      hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2⟩
  · cases h

theorem presentAtomicBackbuffer_rejects_incomplete_gate
    (g : ScanoutFrameGate) (fb : DoubleBufferFb)
    (h : g.bgRendered = false ∨ g.surfacesComposited = false ∨
      g.oskConsidered = false ∨ g.hudZ1000Sealed = false ∨ g.pixelCount = 0) :
    presentAtomicBackbuffer g fb = none := by
  unfold presentAtomicBackbuffer scanoutGateReady
  rcases h with h1 | h2 | h3 | h4 | h5
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · simp [h5]

theorem presentAtomicBackbuffer_rejects_undersized_buf
    (g : ScanoutFrameGate) (fb : DoubleBufferFb)
    (h : fb.backBuf.length < g.pixelCount ∨ fb.liveFb.length < g.pixelCount) :
    presentAtomicBackbuffer g fb = none := by
  unfold presentAtomicBackbuffer
  rcases h with hb | hl
  · have hnb : ¬ (g.pixelCount ≤ fb.backBuf.length) := by omega
    simp [hnb]
  · have hnl : ¬ (g.pixelCount ≤ fb.liveFb.length) := by omega
    simp [hnl]

theorem presentAtomicBackbuffer_commits_exact_backbuf_when_ready
    (g : ScanoutFrameGate) (fb : DoubleBufferFb)
    (hReady : scanoutGateReady g = true)
    (hLenBack : fb.backBuf.length = g.pixelCount)
    (hLenLive : fb.liveFb.length = g.pixelCount) :
    presentAtomicBackbuffer g fb = some { fb with liveFb := fb.backBuf } := by
  unfold presentAtomicBackbuffer
  have hb : g.pixelCount ≤ fb.backBuf.length := by omega
  have hl : g.pixelCount ≤ fb.liveFb.length := by omega
  have hTake : fb.backBuf.take g.pixelCount = fb.backBuf := List.take_of_length_le (by omega)
  have hDrop : fb.liveFb.drop g.pixelCount = [] := List.drop_eq_nil_of_le (by omega)
  simp only [hReady, hb, hl, decide_true, Bool.and_self, ↓reduceIte, hTake, hDrop, List.append_nil]

theorem witness_clear_then_unsealed_present_preserves_liveFb :
    let fb0 : DoubleBufferFb := { backBuf := [1, 2, 3, 4], liveFb := [9, 9, 9, 9] }
    let fbCleared := renderIntermediateClearBackbuf fb0 0
    let unsealedGate : ScanoutFrameGate :=
      { bgRendered := true, surfacesComposited := true, oskConsidered := true,
        hudZ1000Sealed := false, pixelCount := 4 }
    fbCleared.liveFb = [9, 9, 9, 9] ∧
      presentAtomicBackbuffer unsealedGate fbCleared = none := by
  decide

end BraceUx
