import BraceUx.SecureHudNotify
import BraceUx.VectorGfxTypography

set_option autoImplicit false

namespace BraceUx

def zOskOverlay : Nat := 400
def oskInputMaxBytes : Nat := 128

theorem zOskOverlay_eq_zImeKeyboard : zOskOverlay = zImeKeyboard := by
  decide

theorem zOskOverlay_lt_zQuickSettings : zOskOverlay < zQuickSettings := by
  decide

theorem zOskOverlay_lt_zSystemPermission : zOskOverlay < zSystemPermission := by
  decide

theorem zOskOverlay_lt_zSystemHud : zOskOverlay < zSystemHud := by
  decide

theorem zOskOverlay_layer_ordering :
    zOskOverlay = zImeKeyboard ∧
      zOskOverlay < zQuickSettings ∧
      zOskOverlay < zSystemPermission ∧
      zOskOverlay < zSystemHud := by
  decide

def clampScaleQ8 (scaleQ8 : Nat) : Nat :=
  if scaleQ8 = 0 then 256
  else if scaleQ8 > 65536 then 65536
  else scaleQ8

def scaleDpNat (scaleQ8 dp : Nat) : Nat :=
  (dp * clampScaleQ8 scaleQ8 + 128) / 256

def dpMinNat (scaleQ8 dp minPx : Nat) : Nat :=
  max (scaleDpNat scaleQ8 dp) minPx

def topHudBottomPx (scaleQ8 : Nat) : Nat :=
  dpMinNat scaleQ8 10 4 + dpMinNat scaleQ8 32 22

def gestureBarTopPx (sh scaleQ8 : Nat) : Nat :=
  sh - dpMinNat scaleQ8 14 6

def oskPanelHeightNat (sh scaleQ8 : Nat) : Nat :=
  let gestureReserve := dpMinNat scaleQ8 20 10
  let rawH := (sh * 34) / 100
  let maxBySh := sh - gestureReserve - sh / 2
  min rawH maxBySh

def oskPanelRect (sw sh scaleQ8 : Nat) : RectI32 :=
  let margin := dpMinNat scaleQ8 6 2
  let gestureReserve := dpMinNat scaleQ8 20 10
  let panelH := oskPanelHeightNat sh scaleQ8
  let panelY := sh - gestureReserve - panelH
  let panelW := sw - 2 * margin
  { x := Int.ofNat margin
    y := Int.ofNat panelY
    w := Int.ofNat panelW
    h := Int.ofNat panelH }

theorem oskPanelHeightNat_le_34pct (sh scaleQ8 : Nat) :
    oskPanelHeightNat sh scaleQ8 ≤ (sh * 34) / 100 := by
  unfold oskPanelHeightNat
  exact Nat.min_le_left _ _

theorem oskPanelHeightNat_le_max (sh scaleQ8 : Nat) :
    oskPanelHeightNat sh scaleQ8 ≤ sh - dpMinNat scaleQ8 20 10 - sh / 2 := by
  unfold oskPanelHeightNat
  exact Nat.min_le_right _ _

theorem oskPanelRect_y_ge_half_sh (sw sh scaleQ8 : Nat)
    (hres : dpMinNat scaleQ8 20 10 ≤ sh / 2) :
    Int.ofNat (sh / 2) ≤ (oskPanelRect sw sh scaleQ8).y := by
  unfold oskPanelRect oskPanelHeightNat
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  omega

theorem oskPanelRect_disjoint_top_hud (sw sh scaleQ8 : Nat)
    (_hsh : 640 ≤ sh)
    (hhud : topHudBottomPx scaleQ8 ≤ sh / 2)
    (hres : dpMinNat scaleQ8 20 10 ≤ sh / 2) :
    Int.ofNat (topHudBottomPx scaleQ8) ≤ (oskPanelRect sw sh scaleQ8).y := by
  have hy := oskPanelRect_y_ge_half_sh sw sh scaleQ8 hres
  simp only [Int.ofNat_eq_natCast] at hy ⊢
  omega

theorem oskPanelRect_disjoint_top_hud_default_dpi (sw sh scaleQ8 : Nat)
    (hsh : 640 ≤ sh)
    (hscale : scaleQ8 ≤ 1024) :
    Int.ofNat (topHudBottomPx scaleQ8) ≤ (oskPanelRect sw sh scaleQ8).y := by
  apply oskPanelRect_disjoint_top_hud sw sh scaleQ8 hsh
  · unfold topHudBottomPx dpMinNat scaleDpNat clampScaleQ8
    split
    · omega
    · split <;> omega
  · unfold dpMinNat scaleDpNat clampScaleQ8
    split
    · omega
    · split <;> omega

theorem oskPanelRect_non_empty (sw sh scaleQ8 : Nat)
    (_hsw : 320 ≤ sw) (_hsh : 640 ≤ sh)
    (hm : 2 * dpMinNat scaleQ8 6 2 < sw)
    (hres : dpMinNat scaleQ8 20 10 < sh / 2) :
    (oskPanelRect sw sh scaleQ8).w > 0 ∧ (oskPanelRect sw sh scaleQ8).h > 0 := by
  unfold oskPanelRect oskPanelHeightNat
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  omega

theorem oskPanelRect_within_screen (sw sh scaleQ8 : Nat)
    (hm : 2 * dpMinNat scaleQ8 6 2 ≤ sw)
    (hres : dpMinNat scaleQ8 20 10 ≤ sh / 2) :
    let r := oskPanelRect sw sh scaleQ8
    0 ≤ r.x ∧ r.x + r.w ≤ Int.ofNat sw ∧ 0 ≤ r.y ∧ r.y + r.h ≤ Int.ofNat sh := by
  unfold oskPanelRect oskPanelHeightNat
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  omega

theorem oskPanelRect_above_gesture_bar (sw sh scaleQ8 : Nat)
    (hres : dpMinNat scaleQ8 20 10 ≤ sh)
    (hg : dpMinNat scaleQ8 14 6 ≤ dpMinNat scaleQ8 20 10) :
    let r := oskPanelRect sw sh scaleQ8
    r.y + r.h ≤ Int.ofNat (gestureBarTopPx sh scaleQ8) := by
  unfold oskPanelRect oskPanelHeightNat gestureBarTopPx
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  omega

theorem oskPanelRect_disjoint_top_hud_1080x2340 :
    Int.ofNat (topHudBottomPx 720) ≤ (oskPanelRect 1080 2340 720).y := by
  decide

theorem oskPanelRect_disjoint_top_hud_540x1170 :
    Int.ofNat (topHudBottomPx 360) ≤ (oskPanelRect 540 1170 360).y := by
  decide

theorem oskPanelRect_disjoint_top_hud_320x640 :
    Int.ofNat (topHudBottomPx 256) ≤ (oskPanelRect 320 640 256).y := by
  decide

theorem oskPanelRect_above_gesture_bar_1080x2340 :
    (oskPanelRect 1080 2340 720).y + (oskPanelRect 1080 2340 720).h ≤
      Int.ofNat (gestureBarTopPx 2340 720) := by
  decide

theorem oskPanelRect_above_gesture_bar_540x1170 :
    (oskPanelRect 540 1170 360).y + (oskPanelRect 540 1170 360).h ≤
      Int.ofNat (gestureBarTopPx 1170 360) := by
  decide

inductive OskLayer where
  | lower
  | upper
  | urlSymbols
  deriving DecidableEq, Repr

structure OskKeyOutput where
  asciiByte : Nat
  linuxKeycode : Nat
  isSubmit : Bool
  isBackspace : Bool
  isDismiss : Bool
  deriving DecidableEq, Repr

structure OskInputBuffer where
  bytes : List Nat
  len : Nat
  deriving DecidableEq, Repr

def oskInputNew : OskInputBuffer :=
  { bytes := [], len := 0 }

def oskInputPushKey (buf : OskInputBuffer) (b : Nat) : OskInputBuffer :=
  if buf.len ≥ oskInputMaxBytes then
    { bytes := buf.bytes, len := oskInputMaxBytes }
  else
    { bytes := buf.bytes ++ [b], len := buf.len + 1 }

def oskInputBackspace (buf : OskInputBuffer) : OskInputBuffer :=
  if buf.len = 0 then
    buf
  else
    let next := if buf.len > oskInputMaxBytes then oskInputMaxBytes - 1 else buf.len - 1
    { bytes := buf.bytes.take next, len := next }

def oskInputClear (_buf : OskInputBuffer) : OskInputBuffer :=
  { bytes := [], len := 0 }

theorem oskInputNew_le_max : oskInputNew.len ≤ oskInputMaxBytes := by
  decide

theorem oskInputPushKey_le_max (buf : OskInputBuffer) (b : Nat) :
    (oskInputPushKey buf b).len ≤ oskInputMaxBytes := by
  unfold oskInputPushKey oskInputMaxBytes
  split <;> dsimp only <;> omega

theorem oskInputPushKey_clamps (buf : OskInputBuffer) (b : Nat)
    (hfull : buf.len ≥ oskInputMaxBytes) :
    (oskInputPushKey buf b).len = oskInputMaxBytes := by
  unfold oskInputPushKey
  simp [hfull]

theorem oskInputBackspace_le_max (buf : OskInputBuffer) :
    (oskInputBackspace buf).len ≤ oskInputMaxBytes := by
  unfold oskInputBackspace oskInputMaxBytes
  by_cases h0 : buf.len = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    split <;> omega

theorem oskInputBackspace_zero (buf : OskInputBuffer) (h0 : buf.len = 0) :
    oskInputBackspace buf = buf := by
  unfold oskInputBackspace
  simp [h0]

theorem oskInputClear_le_max (buf : OskInputBuffer) :
    (oskInputClear buf).len ≤ oskInputMaxBytes := by
  unfold oskInputClear oskInputMaxBytes
  dsimp only
  omega

theorem oskInputClear_eq_zero (buf : OskInputBuffer) :
    (oskInputClear buf).len = 0 := by
  rfl

theorem oskInputPushKey_bytes_inv (buf : OskInputBuffer) (b : Nat)
    (hinv : buf.bytes.length = buf.len ∧ buf.len ≤ oskInputMaxBytes) :
    (oskInputPushKey buf b).bytes.length = (oskInputPushKey buf b).len ∧
      (oskInputPushKey buf b).len ≤ oskInputMaxBytes := by
  unfold oskInputPushKey
  split
  · next hge =>
    dsimp only
    constructor
    · omega
    · exact Nat.le_refl _
  · next hlt =>
    dsimp only
    simp [List.length_append]
    omega

theorem oskInputBackspace_bytes_inv (buf : OskInputBuffer)
    (hinv : buf.bytes.length = buf.len ∧ buf.len ≤ oskInputMaxBytes) :
    (oskInputBackspace buf).bytes.length = (oskInputBackspace buf).len ∧
      (oskInputBackspace buf).len ≤ oskInputMaxBytes := by
  unfold oskInputBackspace
  split
  · exact hinv
  · next hne =>
    dsimp only
    have hle : ¬ buf.len > oskInputMaxBytes := by omega
    simp only [hle, ↓reduceIte, List.length_take]
    omega

theorem oskInputClear_bytes_inv (buf : OskInputBuffer) :
    (oskInputClear buf).bytes.length = (oskInputClear buf).len ∧
      (oskInputClear buf).len ≤ oskInputMaxBytes := by
  unfold oskInputClear oskInputMaxBytes
  simp

structure OskState where
  visible : Bool
  layer : OskLayer
  input : OskInputBuffer
  deriving DecidableEq, Repr

def oskEffectiveVisible (state : OskState) (showPermissionSheet : Bool) : Bool :=
  if showPermissionSheet then false else state.visible

theorem oskEffectiveVisible_permission_sheet_hides (state : OskState) :
    oskEffectiveVisible state true = false := by
  rfl

theorem oskEffectiveVisible_suppressed (state : OskState) (showPermissionSheet : Bool)
    (h : showPermissionSheet = true) :
    oskEffectiveVisible state showPermissionSheet = false := by
  subst h
  rfl

theorem oskEffectiveVisible_visible_when_no_sheet (state : OskState) :
    oskEffectiveVisible state false = state.visible := by
  rfl

theorem oskEffectiveVisible_implies_not_sheet (state : OskState) (showPermissionSheet : Bool)
    (h : oskEffectiveVisible state showPermissionSheet = true) :
    showPermissionSheet = false ∧ state.visible = true := by
  unfold oskEffectiveVisible at h
  cases showPermissionSheet
  · simp at h
    exact ⟨rfl, h⟩
  · simp at h

def oskBandRect (panel : RectI32) (pad rowGap bandIdx : Nat) : RectI32 :=
  let innerX := panel.x + Int.ofNat pad
  let innerW := panel.w - Int.ofNat (2 * pad)
  let innerY := panel.y + Int.ofNat pad
  let totalH := panel.h.toNat - (2 * pad + 4 * rowGap)
  let barH := (totalH * 16) / 100
  let keyH := (totalH - barH) / 4
  if bandIdx = 0 then
    { x := innerX, y := innerY, w := innerW, h := Int.ofNat barH }
  else
    let kIdx := min bandIdx 4
    let y := innerY + Int.ofNat (barH + rowGap + (kIdx - 1) * (keyH + rowGap))
    { x := innerX, y := y, w := innerW, h := Int.ofNat keyH }

def oskSpanRect (band : RectI32) (keyGap startPct endPct : Nat) (trimRight : Bool) : RectI32 :=
  let x0 := band.x + Int.ofNat ((band.w.toNat * startPct) / 100)
  let x1 := band.x + Int.ofNat ((band.w.toNat * endPct) / 100)
  let rawW := x1 - x0
  let w := if trimRight then rawW - Int.ofNat keyGap else rawW
  { x := x0, y := band.y, w := max w 0, h := band.h }

def oskEqualKeyRect (band : RectI32) (keyGap idx count : Nat) : RectI32 :=
  let x0 := band.x + Int.ofNat ((band.w.toNat * idx) / count)
  let x1 := band.x + Int.ofNat ((band.w.toNat * (idx + 1)) / count)
  let rawW := x1 - x0
  let trim := if idx + 1 < count then Int.ofNat keyGap else 0
  let w := rawW - trim
  { x := x0, y := band.y, w := max w 0, h := band.h }

theorem oskBands_disjoint (panel : RectI32) (pad rowGap i : Nat) (hi : i < 4) :
    (oskBandRect panel pad rowGap i).y + (oskBandRect panel pad rowGap i).h ≤
      (oskBandRect panel pad rowGap (i + 1)).y := by
  match i, hi with
  | 0, _ =>
    simp [oskBandRect]
    omega
  | 1, _ =>
    simp [oskBandRect]
    omega
  | 2, _ =>
    simp [oskBandRect]
    omega
  | 3, _ =>
    simp [oskBandRect]
    omega

theorem oskEqualKeyRect_disjoint (band : RectI32) (keyGap i count : Nat)
    (_hcnt : 0 < count) (hi : i + 1 < count) :
    (oskEqualKeyRect band keyGap i count).x + (oskEqualKeyRect band keyGap i count).w ≤
      (oskEqualKeyRect band keyGap (i + 1) count).x := by
  unfold oskEqualKeyRect
  dsimp only
  have htrim : i + 1 < count := hi
  simp only [htrim, ↓reduceIte, Int.ofNat_eq_natCast]
  have hmono : (band.w.toNat * i) / count ≤ (band.w.toNat * (i + 1)) / count := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left band.w.toNat (Nat.le_succ i)
  omega

theorem oskEqualKeyRect_non_overlapping_any (band : RectI32) (keyGap i j count : Nat)
    (_hcnt : 0 < count) (hij : i < j) (hj : j < count) (px py : Int)
    (h1 : inBounds (oskEqualKeyRect band keyGap i count) px py)
    (h2 : inBounds (oskEqualKeyRect band keyGap j count) px py) : False := by
  unfold inBounds oskEqualKeyRect at h1 h2
  dsimp only at h1 h2
  have hi_lt : i + 1 < count := by omega
  simp only [hi_lt, ↓reduceIte, Int.ofNat_eq_natCast] at h1
  simp only [Int.ofNat_eq_natCast] at h2
  have hmono1 : (band.w.toNat * i) / count ≤ (band.w.toNat * (i + 1)) / count := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left band.w.toNat (Nat.le_succ i)
  have hmono2 : (band.w.toNat * (i + 1)) / count ≤ (band.w.toNat * j) / count := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left band.w.toNat (by omega)
  omega

theorem oskEqualKeyRect_hit_unique (band : RectI32) (keyGap i j count : Nat)
    (hi : i < count) (hj : j < count) (px py : Int)
    (h1 : inBounds (oskEqualKeyRect band keyGap i count) px py)
    (h2 : inBounds (oskEqualKeyRect band keyGap j count) px py) : i = j := by
  by_cases heq : i = j
  · exact heq
  · have hcnt : 0 < count := by omega
    by_cases hlt : i < j
    · exact False.elim (oskEqualKeyRect_non_overlapping_any band keyGap i j count hcnt hlt hj px py h1 h2)
    · have hgt : j < i := by omega
      exact False.elim (oskEqualKeyRect_non_overlapping_any band keyGap j i count hcnt hgt hi px py h2 h1)

def oskRow2KeyRect (band : RectI32) (keyGap idx : Nat) : RectI32 :=
  if idx = 0 then
    oskSpanRect band keyGap 0 15 true
  else if idx ≥ 8 then
    oskSpanRect band keyGap 85 100 false
  else
    let s := 15 + (idx - 1) * 10
    oskSpanRect band keyGap s (s + 10) true

def oskRow3KeyRect (band : RectI32) (keyGap idx : Nat) : RectI32 :=
  if idx = 0 then
    oskSpanRect band keyGap 0 20 true
  else if idx = 1 then
    oskSpanRect band keyGap 20 76 true
  else
    oskSpanRect band keyGap 76 100 false

theorem oskRow2_keys_disjoint (band : RectI32) (keyGap i : Nat) (hi : i < 8) :
    (oskRow2KeyRect band keyGap i).x + (oskRow2KeyRect band keyGap i).w ≤
      (oskRow2KeyRect band keyGap (i + 1)).x := by
  have hle : ∀ a b : Nat, a ≤ b → (band.w.toNat * a) / 100 ≤ (band.w.toNat * b) / 100 := by
    intro a b hab
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left band.w.toNat hab
  match i, hi with
  | 0, _ =>
    have hm := hle 0 15 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega
  | 1, _ =>
    have hm := hle 15 25 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega
  | 2, _ =>
    have hm := hle 25 35 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega
  | 3, _ =>
    have hm := hle 35 45 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega
  | 4, _ =>
    have hm := hle 45 55 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega
  | 5, _ =>
    have hm := hle 55 65 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega
  | 6, _ =>
    have hm := hle 65 75 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega
  | 7, _ =>
    have hm := hle 75 85 (by omega)
    simp [oskRow2KeyRect, oskSpanRect]
    omega

theorem oskRow3_keys_disjoint (band : RectI32) (keyGap : Nat) :
    (oskRow3KeyRect band keyGap 0).x + (oskRow3KeyRect band keyGap 0).w ≤
        (oskRow3KeyRect band keyGap 1).x ∧
      (oskRow3KeyRect band keyGap 1).x + (oskRow3KeyRect band keyGap 1).w ≤
        (oskRow3KeyRect band keyGap 2).x := by
  have hle : ∀ a b : Nat, a ≤ b → (band.w.toNat * a) / 100 ≤ (band.w.toNat * b) / 100 := by
    intro a b hab
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left band.w.toNat hab
  constructor
  · have hm := hle 0 20 (by omega)
    simp [oskRow3KeyRect, oskSpanRect]
    omega
  · have hm := hle 20 76 (by omega)
    simp [oskRow3KeyRect, oskSpanRect]
    omega

inductive OskHitKey where
  | dismiss
  | row0 (col : Nat)
  | row1 (col : Nat)
  | shift
  | row2 (col : Nat)
  | backspace
  | sym
  | space
  | enter
  deriving DecidableEq, Repr

def findInEqualRow (band : RectI32) (keyGap count px py : Int) (wrap : Nat → OskHitKey) : Nat → Option OskHitKey
  | 0 => none
  | n + 1 =>
    let idx := count.toNat - (n + 1)
    if inBoundsB (oskEqualKeyRect band keyGap.toNat idx count.toNat) px py then
      some (wrap idx)
    else
      findInEqualRow band keyGap count px py wrap n

def oskHitTest (visible : Bool) (showPermissionSheet : Bool) (sw sh scaleQ8 : Nat) (px py : Int) : Option OskHitKey :=
  if !oskEffectiveVisible { visible := visible, layer := .lower, input := oskInputNew } showPermissionSheet then
    none
  else
    let panel := oskPanelRect sw sh scaleQ8
    if !inBoundsB panel px py then
      none
    else
      let pad := dpMinNat scaleQ8 6 3
      let rowGap := dpMinNat scaleQ8 5 2
      let keyGap := dpMinNat scaleQ8 4 2
      let b0 := oskBandRect panel pad rowGap 0
      if inBoundsB (oskSpanRect b0 0 82 100 false) px py then
        some .dismiss
      else
        let b1 := oskBandRect panel pad rowGap 1
        match findInEqualRow b1 (Int.ofNat keyGap) 10 px py OskHitKey.row0 10 with
        | some k => some k
        | none =>
          let b2 := oskBandRect panel pad rowGap 2
          match findInEqualRow b2 (Int.ofNat keyGap) 9 px py OskHitKey.row1 9 with
          | some k => some k
          | none =>
            let b3 := oskBandRect panel pad rowGap 3
            if inBoundsB (oskRow2KeyRect b3 keyGap 0) px py then some .shift
            else if inBoundsB (oskRow2KeyRect b3 keyGap 1) px py then some (.row2 0)
            else if inBoundsB (oskRow2KeyRect b3 keyGap 2) px py then some (.row2 1)
            else if inBoundsB (oskRow2KeyRect b3 keyGap 3) px py then some (.row2 2)
            else if inBoundsB (oskRow2KeyRect b3 keyGap 4) px py then some (.row2 3)
            else if inBoundsB (oskRow2KeyRect b3 keyGap 5) px py then some (.row2 4)
            else if inBoundsB (oskRow2KeyRect b3 keyGap 6) px py then some (.row2 5)
            else if inBoundsB (oskRow2KeyRect b3 keyGap 7) px py then some (.row2 6)
            else if inBoundsB (oskRow2KeyRect b3 keyGap 8) px py then some .backspace
            else
              let b4 := oskBandRect panel pad rowGap 4
              if inBoundsB (oskRow3KeyRect b4 keyGap 0) px py then some .sym
              else if inBoundsB (oskRow3KeyRect b4 keyGap 1) px py then some .space
              else if inBoundsB (oskRow3KeyRect b4 keyGap 2) px py then some .enter
              else none

theorem oskHitTest_hidden_none (showPermissionSheet : Bool) (sw sh scaleQ8 : Nat) (px py : Int) :
    oskHitTest false showPermissionSheet sw sh scaleQ8 px py = none := by
  unfold oskHitTest oskEffectiveVisible
  cases showPermissionSheet <;> rfl

theorem oskHitTest_permission_sheet_none (visible : Bool) (sw sh scaleQ8 : Nat) (px py : Int) :
    oskHitTest visible true sw sh scaleQ8 px py = none := by
  unfold oskHitTest oskEffectiveVisible
  rfl

theorem oskHitTest_outside_panel_none (visible showPermissionSheet : Bool)
    (sw sh scaleQ8 : Nat) (px py : Int)
    (hout : ¬ inBounds (oskPanelRect sw sh scaleQ8) px py) :
    oskHitTest visible showPermissionSheet sw sh scaleQ8 px py = none := by
  unfold oskHitTest
  have hnb : inBoundsB (oskPanelRect sw sh scaleQ8) px py = false := by
    cases hb : inBoundsB (oskPanelRect sw sh scaleQ8) px py
    · rfl
    · exact False.elim (hout ((inBoundsB_eq_true_iff _ px py).mp hb))
  cases hvis : oskEffectiveVisible { visible := visible, layer := .lower, input := oskInputNew } showPermissionSheet
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnb, Bool.not_false]

theorem oskHitTest_deterministic (visible showPermissionSheet : Bool)
    (sw sh scaleQ8 : Nat) (px py : Int) (k1 k2 : OskHitKey)
    (h1 : oskHitTest visible showPermissionSheet sw sh scaleQ8 px py = some k1)
    (h2 : oskHitTest visible showPermissionSheet sw sh scaleQ8 px py = some k2) :
    k1 = k2 := by
  rw [h1] at h2
  injection h2

def oskAsciiNeedsShift (ch : Nat) : Bool :=
  if 65 ≤ ch ∧ ch ≤ 90 then true
  else if ch = 95 ∨ ch = 43 ∨ ch = 58 ∨ ch = 63 ∨ ch = 38 ∨
      ch = 64 ∨ ch = 35 ∨ ch = 37 ∨ ch = 126 ∨ ch = 33 then true
  else false

theorem oskAsciiNeedsShift_colon_and_upper :
    oskAsciiNeedsShift 58 = true ∧
    oskAsciiNeedsShift 65 = true ∧
    oskAsciiNeedsShift 90 = true := by
  decide

theorem oskAsciiNeedsShift_false_for_lower_and_slash_dot :
    oskAsciiNeedsShift 97 = false ∧
    oskAsciiNeedsShift 122 = false ∧
    oskAsciiNeedsShift 47 = false ∧
    oskAsciiNeedsShift 46 = false := by
  decide

end BraceUx
