import BraceUx.NavLayoutTheme
import BraceUx.SecureHudNotify
import BraceUx.VectorGfxTypography

set_option autoImplicit false

namespace BraceUx

def expandHitRect48dp (scalePx visualW visualH : Nat) : Nat × Nat :=
  (max visualW scalePx, max visualH scalePx)

def expandHitRectCentered (x y visualW visualH scalePx : Nat) : RectI32 :=
  let targetW := max visualW scalePx
  let targetH := max visualH scalePx
  let padX := (targetW - visualW) / 2
  let padY := (targetH - visualH) / 2
  { x := Int.ofNat x - Int.ofNat padX
    y := Int.ofNat y - Int.ofNat padY
    w := Int.ofNat targetW
    h := Int.ofNat targetH }

theorem expandHitRect48dp_ge_scale (scalePx visualW visualH : Nat) (_h : 48 ≤ scalePx) :
    (expandHitRect48dp scalePx visualW visualH).1 ≥ scalePx ∧
      (expandHitRect48dp scalePx visualW visualH).2 ≥ scalePx := by
  unfold expandHitRect48dp
  exact ⟨Nat.le_max_right visualW scalePx, Nat.le_max_right visualH scalePx⟩

theorem expandHitRect48dp_ge_48 (scalePx visualW visualH : Nat) (h : 48 ≤ scalePx) :
    (expandHitRect48dp scalePx visualW visualH).1 ≥ minTouchTargetDp ∧
      (expandHitRect48dp scalePx visualW visualH).2 ≥ minTouchTargetDp := by
  have hs := expandHitRect48dp_ge_scale scalePx visualW visualH h
  unfold minTouchTargetDp
  exact ⟨Nat.le_trans h hs.1, Nat.le_trans h hs.2⟩

theorem expandHitRect48dp_ge_visual (scalePx visualW visualH : Nat) :
    (expandHitRect48dp scalePx visualW visualH).1 ≥ visualW ∧
      (expandHitRect48dp scalePx visualW visualH).2 ≥ visualH := by
  unfold expandHitRect48dp
  exact ⟨Nat.le_max_left visualW scalePx, Nat.le_max_left visualH scalePx⟩

theorem expandHitRect48dp_preserves_w (scalePx visualW visualH : Nat) (hw : scalePx ≤ visualW) :
    (expandHitRect48dp scalePx visualW visualH).1 = visualW := by
  unfold expandHitRect48dp
  exact Nat.max_eq_left hw

theorem expandHitRect48dp_preserves_h (scalePx visualW visualH : Nat) (hh : scalePx ≤ visualH) :
    (expandHitRect48dp scalePx visualW visualH).2 = visualH := by
  unfold expandHitRect48dp
  exact Nat.max_eq_left hh

theorem expandHitRect48dp_preserves_larger (scalePx visualW visualH : Nat)
    (hw : scalePx ≤ visualW) (hh : scalePx ≤ visualH) :
    expandHitRect48dp scalePx visualW visualH = (visualW, visualH) := by
  unfold expandHitRect48dp
  rw [Nat.max_eq_left hw, Nat.max_eq_left hh]

theorem expandHitRect48dp_idempotent (scalePx visualW visualH : Nat) :
    expandHitRect48dp scalePx
      (expandHitRect48dp scalePx visualW visualH).1
      (expandHitRect48dp scalePx visualW visualH).2 =
    expandHitRect48dp scalePx visualW visualH := by
  unfold expandHitRect48dp
  dsimp only
  simp only [Prod.mk.injEq]
  omega

theorem expandHitRectCentered_ge_scale (x y visualW visualH scalePx : Nat) :
    (expandHitRectCentered x y visualW visualH scalePx).w ≥ Int.ofNat scalePx ∧
      (expandHitRectCentered x y visualW visualH scalePx).h ≥ Int.ofNat scalePx := by
  unfold expandHitRectCentered
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  omega

theorem expandHitRectCentered_contains_visual (x y visualW visualH scalePx : Nat) (px py : Int)
    (hin : inBounds { x := Int.ofNat x, y := Int.ofNat y, w := Int.ofNat visualW, h := Int.ofNat visualH } px py) :
    inBounds (expandHitRectCentered x y visualW visualH scalePx) px py := by
  unfold inBounds expandHitRectCentered at *
  dsimp only at *
  simp only [Int.ofNat_eq_natCast] at *
  omega

structure UiPalette where
  bg : Nat
  surface : Nat
  accent : Nat
  ink : Nat
  deriving DecidableEq

def darkGlassPalette : UiPalette :=
  { bg := 300, surface := 850, accent := 2200, ink := 9500 }

def wcagAaTextContrast (l1 l2 : Nat) : Bool :=
  let hi := max l1 l2
  let lo := min l1 l2
  decide (10 * (hi + wcagOffset) ≥ 45 * (lo + wcagOffset))

def wcagAaUiContrast (l1 l2 : Nat) : Bool :=
  let hi := max l1 l2
  let lo := min l1 l2
  decide (10 * (hi + wcagOffset) ≥ 30 * (lo + wcagOffset))

theorem wcagAaTextContrast_symm (l1 l2 : Nat) :
    wcagAaTextContrast l1 l2 = wcagAaTextContrast l2 l1 := by
  unfold wcagAaTextContrast
  dsimp only
  rw [Nat.max_comm, Nat.min_comm]

theorem wcagAaTextContrast_implies_ui (l1 l2 : Nat) (h : wcagAaTextContrast l1 l2 = true) :
    wcagAaUiContrast l1 l2 = true := by
  unfold wcagAaTextContrast wcagAaUiContrast at *
  dsimp only at *
  simp [decide_eq_true_eq] at h ⊢
  omega

theorem wcagAaTextContrast_eq_meetsWcagAA_Text (l1 l2 : Nat)
    (h1 : l1 ≤ maxLuminance) (h2 : l2 ≤ maxLuminance) :
    wcagAaTextContrast l1 l2 = meetsWcagAA_Text l1 l2 := by
  unfold wcagAaTextContrast meetsWcagAA_Text
  rw [clampLuminance_eq_self l1 h1, clampLuminance_eq_self l2 h2]
  dsimp only
  rw [Nat.mul_comm (max l1 l2 + wcagOffset) 10]

theorem darkGlass_ink_on_bg_wcag_aa :
    wcagAaTextContrast darkGlassPalette.ink darkGlassPalette.bg = true := by
  decide

theorem darkGlass_ink_on_surface_wcag_aa :
    wcagAaTextContrast darkGlassPalette.ink darkGlassPalette.surface = true := by
  decide

theorem darkGlass_accent_on_bg_wcag_ui :
    wcagAaUiContrast darkGlassPalette.accent darkGlassPalette.bg = true := by
  decide

theorem darkGlass_ink_on_accent_wcag_ui :
    wcagAaUiContrast darkGlassPalette.ink darkGlassPalette.accent = true := by
  decide

theorem darkGlass_ink_on_accent_fails_text_aa :
    wcagAaTextContrast darkGlassPalette.ink darkGlassPalette.accent = false := by
  decide

theorem darkGlass_resolved_onAccent_is_black :
    resolveAccessibleInk darkGlassPalette.accent darkGlassPalette.ink = 0 := by
  decide

theorem darkGlass_resolved_onAccent_wcag_aa :
    wcagAaTextContrast darkGlassPalette.accent
      (resolveAccessibleInk darkGlassPalette.accent darkGlassPalette.ink) = true := by
  decide

theorem darkGlass_all_text_surfaces_pass :
    wcagAaTextContrast darkGlassPalette.ink darkGlassPalette.bg = true ∧
      wcagAaTextContrast darkGlassPalette.ink darkGlassPalette.surface = true ∧
      wcagAaTextContrast darkGlassPalette.accent
        (resolveAccessibleInk darkGlassPalette.accent darkGlassPalette.ink) = true := by
  exact ⟨darkGlass_ink_on_bg_wcag_aa,
    darkGlass_ink_on_surface_wcag_aa,
    darkGlass_resolved_onAccent_wcag_aa⟩

theorem darkGlass_dynamicPalette_passes_all_aa :
    let dp := resolveDynamicPalette
      darkGlassPalette.surface darkGlassPalette.ink
      darkGlassPalette.accent darkGlassPalette.ink
    wcagAaTextContrast dp.surfaceL dp.onSurfaceL = true ∧
      wcagAaTextContrast dp.accentL dp.onAccentL = true := by
  decide

abbrev PixelColor := Nat
abbrev PixelBuffer := Int → Int → PixelColor
abbrev ZPixelBuffer := Int → Int → Nat × PixelColor

structure PaintOp where
  zOrder : Nat
  rect : RectI32
  color : PixelColor
  deriving DecidableEq

def applyPaintOp (buf : PixelBuffer) (op : PaintOp) : PixelBuffer :=
  fun x y => if inBoundsB op.rect x y then op.color else buf x y

def paintOps (buf : PixelBuffer) : List PaintOp → PixelBuffer
  | [] => buf
  | op :: ops => paintOps (applyPaintOp buf op) ops

def paintFrameWithPrivacyHud
    (base : PixelBuffer)
    (ops : List PaintOp)
    (privacyActive : Bool)
    (capsuleRect : RectI32)
    (privacyColor : PixelColor) : PixelBuffer :=
  let afterLow := paintOps base ops
  if privacyActive then
    applyPaintOp afterLow { zOrder := zSystemHud, rect := capsuleRect, color := privacyColor }
  else
    afterLow

def applyZPaintOp (zbuf : ZPixelBuffer) (op : PaintOp) : ZPixelBuffer :=
  fun x y =>
    if inBoundsB op.rect x y && decide (op.zOrder ≥ (zbuf x y).1) then
      (op.zOrder, op.color)
    else
      zbuf x y

def zPaintOps (zbuf : ZPixelBuffer) : List PaintOp → ZPixelBuffer
  | [] => zbuf
  | op :: ops => zPaintOps (applyZPaintOp zbuf op) ops

theorem applyPaintOp_inside (buf : PixelBuffer) (op : PaintOp) (x y : Int)
    (hin : inBounds op.rect x y) :
    applyPaintOp buf op x y = op.color := by
  unfold applyPaintOp
  have hb : inBoundsB op.rect x y = true := (inBoundsB_eq_true_iff op.rect x y).mpr hin
  simp [hb]

theorem applyPaintOp_outside (buf : PixelBuffer) (op : PaintOp) (x y : Int)
    (hout : ¬ inBounds op.rect x y) :
    applyPaintOp buf op x y = buf x y := by
  unfold applyPaintOp
  have hnb : inBoundsB op.rect x y = false := by
    cases h : inBoundsB op.rect x y
    · rfl
    · exact False.elim (hout ((inBoundsB_eq_true_iff op.rect x y).mp h))
  simp [hnb]

theorem paintOps_nil (buf : PixelBuffer) :
    paintOps buf [] = buf := by
  rfl

theorem paintOps_append (buf : PixelBuffer) (a b : List PaintOp) :
    paintOps buf (a ++ b) = paintOps (paintOps buf a) b := by
  induction a generalizing buf with
  | nil =>
    rfl
  | cons op ops ih =>
    exact ih (applyPaintOp buf op)

theorem paintOps_preserves_outside (buf : PixelBuffer) (ops : List PaintOp) (x y : Int)
    (hout : ∀ op ∈ ops, ¬ inBounds op.rect x y) :
    paintOps buf ops x y = buf x y := by
  induction ops generalizing buf with
  | nil =>
    rfl
  | cons op rest ih =>
    have hop : ¬ inBounds op.rect x y := hout op (List.mem_cons_self)
    have hrest : ∀ o ∈ rest, ¬ inBounds o.rect x y := fun o hm => hout o (List.mem_cons_of_mem op hm)
    simp only [paintOps]
    rw [ih (applyPaintOp buf op) hrest]
    exact applyPaintOp_outside buf op x y hop

theorem paintFrameWithPrivacyHud_non_occlusion
    (base : PixelBuffer)
    (ops : List PaintOp)
    (capsuleRect : RectI32)
    (privacyColor : PixelColor)
    (x y : Int)
    (hin : inBounds capsuleRect x y) :
    paintFrameWithPrivacyHud base ops true capsuleRect privacyColor x y = privacyColor := by
  unfold paintFrameWithPrivacyHud
  simp only [↓reduceIte]
  exact applyPaintOp_inside (paintOps base ops)
    { zOrder := zSystemHud, rect := capsuleRect, color := privacyColor } x y hin

theorem paintFrameWithPrivacyHud_outside_eq
    (base : PixelBuffer)
    (ops : List PaintOp)
    (privacyActive : Bool)
    (capsuleRect : RectI32)
    (privacyColor : PixelColor)
    (x y : Int)
    (hout : ¬ inBounds capsuleRect x y) :
    paintFrameWithPrivacyHud base ops privacyActive capsuleRect privacyColor x y =
      paintOps base ops x y := by
  unfold paintFrameWithPrivacyHud
  cases privacyActive
  · rfl
  · simp only [↓reduceIte]
    exact applyPaintOp_outside (paintOps base ops)
      { zOrder := zSystemHud, rect := capsuleRect, color := privacyColor } x y hout

theorem paintFrameWithPrivacyHud_dormant_eq
    (base : PixelBuffer)
    (ops : List PaintOp)
    (capsuleRect : RectI32)
    (privacyColor : PixelColor) :
    paintFrameWithPrivacyHud base ops false capsuleRect privacyColor = paintOps base ops := by
  rfl

theorem zPaintOp_z_mono (zbuf : ZPixelBuffer) (op : PaintOp) (x y : Int) :
    (zbuf x y).1 ≤ (applyZPaintOp zbuf op x y).1 := by
  unfold applyZPaintOp
  split
  · rename_i hcond
    simp [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hcond.2
  · exact Nat.le_refl _

theorem zPaintOps_z_mono (zbuf : ZPixelBuffer) (ops : List PaintOp) (x y : Int) :
    (zbuf x y).1 ≤ (zPaintOps zbuf ops x y).1 := by
  induction ops generalizing zbuf with
  | nil =>
    exact Nat.le_refl _
  | cons op rest ih =>
    exact Nat.le_trans (zPaintOp_z_mono zbuf op x y) (ih (applyZPaintOp zbuf op))

theorem zPaintOp_cannot_occlude_hud (zbuf : ZPixelBuffer) (op : PaintOp) (x y : Int)
    (hhud : (zbuf x y).1 ≥ zSystemHud) (hlow : op.zOrder < zSystemHud) :
    applyZPaintOp zbuf op x y = zbuf x y := by
  unfold applyZPaintOp
  have hnot : ¬ op.zOrder ≥ (zbuf x y).1 := by omega
  simp [hnot]

theorem zPaintOps_cannot_occlude_hud (zbuf : ZPixelBuffer) (ops : List PaintOp) (x y : Int)
    (hhud : (zbuf x y).1 ≥ zSystemHud) (hlow : ∀ op ∈ ops, op.zOrder < zSystemHud) :
    zPaintOps zbuf ops x y = zbuf x y := by
  induction ops generalizing zbuf with
  | nil =>
    rfl
  | cons op rest ih =>
    have hop : op.zOrder < zSystemHud := hlow op (List.mem_cons_self)
    have hrest : ∀ o ∈ rest, o.zOrder < zSystemHud := fun o hm => hlow o (List.mem_cons_of_mem op hm)
    have hstep := zPaintOp_cannot_occlude_hud zbuf op x y hhud hop
    have hhud' : (applyZPaintOp zbuf op x y).1 ≥ zSystemHud := by
      rw [hstep]
      exact hhud
    simp only [zPaintOps]
    rw [ih (applyZPaintOp zbuf op) hhud' hrest]
    exact hstep

theorem zPaintFrame_privacy_hud_first_non_occlusion
    (zbuf : ZPixelBuffer)
    (ops : List PaintOp)
    (capsuleRect : RectI32)
    (privacyColor : PixelColor)
    (x y : Int)
    (hinit : (zbuf x y).1 ≤ zSystemHud)
    (hin : inBounds capsuleRect x y)
    (hlow : ∀ op ∈ ops, op.zOrder < zSystemHud) :
    zPaintOps
      (applyZPaintOp zbuf { zOrder := zSystemHud, rect := capsuleRect, color := privacyColor })
      ops x y = (zSystemHud, privacyColor) := by
  have hb : inBoundsB capsuleRect x y = true := (inBoundsB_eq_true_iff capsuleRect x y).mpr hin
  have hh :
      applyZPaintOp zbuf { zOrder := zSystemHud, rect := capsuleRect, color := privacyColor } x y =
      (zSystemHud, privacyColor) := by
    unfold applyZPaintOp
    simp [hb, hinit]
  have hge :
      (applyZPaintOp zbuf { zOrder := zSystemHud, rect := capsuleRect, color := privacyColor } x y).1 ≥
      zSystemHud := by
    rw [hh]
    exact Nat.le_refl zSystemHud
  rw [zPaintOps_cannot_occlude_hud _ ops x y hge hlow]
  exact hh

theorem chrome_layers_below_hud :
    zWallpaper < zSystemHud ∧
      zAppSurface < zSystemHud ∧
      zAppPopover < zSystemHud ∧
      zSplitDivider < zSystemHud ∧
      zImeKeyboard < zSystemHud ∧
      zQuickSettings < zSystemHud ∧
      zSystemPermission < zSystemHud := by
  decide

def predictiveBackScale (p : Nat) : Nat :=
  previewScalePermille p

theorem predictiveBackScale_bounds (p : Nat) :
    850 ≤ predictiveBackScale p ∧ predictiveBackScale p ≤ 1000 := by
  unfold predictiveBackScale previewScalePermille
  omega

theorem predictiveBackScale_antitone (p1 p2 : Nat) (h : p1 ≤ p2) :
    predictiveBackScale p2 ≤ predictiveBackScale p1 := by
  unfold predictiveBackScale previewScalePermille
  omega

theorem predictiveBackScale_start :
    predictiveBackScale 0 = 1000 := by
  decide

theorem predictiveBackScale_midpoint :
    predictiveBackScale 500 = 925 := by
  decide

theorem predictiveBackScale_end :
    predictiveBackScale 1000 = 850 := by
  decide

theorem predictiveBackScale_clamped (p : Nat) (h : p ≥ 1000) :
    predictiveBackScale p = 850 := by
  unfold predictiveBackScale previewScalePermille
  omega

theorem predictiveBackScale_pos (p : Nat) :
    0 < predictiveBackScale p := by
  have hb := predictiveBackScale_bounds p
  omega

inductive AppScreenKind where
  | lock
  | home
  | settings
  | dialer
  | camera
  | clefPdf
  | apkInstaller
  | splitScreen
  deriving DecidableEq, Repr

inductive BottomNavSlot where
  | back
  | home
  | split
  deriving DecidableEq, Repr

def bottomNavVisible (s : AppScreenKind) : Bool :=
  match s with
  | .lock => false
  | .home => false
  | .settings => true
  | .dialer => true
  | .camera => true
  | .clefPdf => true
  | .apkInstaller => true
  | .splitScreen => true

def bottomNavSlotIndex (slot : BottomNavSlot) : Nat :=
  match slot with
  | .back => 0
  | .home => 1
  | .split => 2

def bottomNavBarRect (sw sh gutter barH botPad : Nat) : RectI32 :=
  { x := Int.ofNat gutter
    y := Int.ofNat (sh - botPad - barH)
    w := Int.ofNat (sw - 2 * gutter)
    h := Int.ofNat barH }

def bottomNavSlotVisualRect (sw sh gutter barH botPad : Nat) (slot : BottomNavSlot) : RectI32 :=
  let slotW := (sw - 2 * gutter) / 3
  let idx := bottomNavSlotIndex slot
  { x := Int.ofNat (gutter + idx * slotW)
    y := Int.ofNat (sh - botPad - barH)
    w := Int.ofNat slotW
    h := Int.ofNat barH }

def bottomNavSlotHitSize (scalePx sw gutter barH : Nat) : Nat × Nat :=
  expandHitRect48dp scalePx ((sw - 2 * gutter) / 3) barH

theorem bottomNavVisible_every_subscreen (s : AppScreenKind)
    (hNotLock : s ≠ .lock) (hNotHome : s ≠ .home) :
    bottomNavVisible s = true := by
  cases s with
  | lock => exact absurd rfl hNotLock
  | home => exact absurd rfl hNotHome
  | settings => rfl
  | dialer => rfl
  | camera => rfl
  | clefPdf => rfl
  | apkInstaller => rfl
  | splitScreen => rfl

theorem bottomNavHidden_on_lock_and_home :
    bottomNavVisible .lock = false ∧ bottomNavVisible .home = false := by
  decide

theorem bottomNavSlotHitSize_ge_48 (scalePx sw gutter barH : Nat) (hs : 48 ≤ scalePx) :
    (bottomNavSlotHitSize scalePx sw gutter barH).1 ≥ minTouchTargetDp ∧
      (bottomNavSlotHitSize scalePx sw gutter barH).2 ≥ minTouchTargetDp := by
  unfold bottomNavSlotHitSize
  exact expandHitRect48dp_ge_48 scalePx ((sw - 2 * gutter) / 3) barH hs

theorem bottomNavSlots_disjoint_x (sw sh gutter barH botPad : Nat) (_hw : 2 * gutter ≤ sw) :
    let b := bottomNavSlotVisualRect sw sh gutter barH botPad .back
    let h := bottomNavSlotVisualRect sw sh gutter barH botPad .home
    let sp := bottomNavSlotVisualRect sw sh gutter barH botPad .split
    b.x + b.w ≤ h.x ∧ h.x + h.w ≤ sp.x := by
  dsimp only [bottomNavSlotVisualRect, bottomNavSlotIndex]
  simp only [Int.ofNat_eq_natCast]
  omega

theorem bottomNavSlots_within_bar (sw sh gutter barH botPad : Nat)
    (hw : 2 * gutter + 3 ≤ sw) (hh : botPad + barH ≤ sh) (slot : BottomNavSlot) :
    let r := bottomNavSlotVisualRect sw sh gutter barH botPad slot
    Int.ofNat gutter ≤ r.x ∧
      r.x + r.w ≤ Int.ofNat (sw - gutter) ∧
      r.y ≥ 0 ∧
      r.y + r.h ≤ Int.ofNat sh := by
  cases slot <;>
    dsimp only [bottomNavSlotVisualRect, bottomNavSlotIndex] <;>
    simp only [Int.ofNat_eq_natCast] <;>
    omega

theorem bottomNavBar_disjoint_top_hud (sw sh gutter barH botPad hudBottom : Nat)
    (hsep : hudBottom + botPad + barH ≤ sh) :
    Int.ofNat hudBottom ≤ (bottomNavBarRect sw sh gutter barH botPad).y := by
  dsimp only [bottomNavBarRect]
  simp only [Int.ofNat_eq_natCast]
  omega

end BraceUx
