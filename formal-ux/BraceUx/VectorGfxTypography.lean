set_option autoImplicit false

namespace BraceUx

def sdfAaHalfQ8 : Int := 128
def maxColorChannel : Nat := 255

def coverageFromSdfQ8 (d : Int) : Nat :=
  if d ≤ -sdfAaHalfQ8 then
    maxColorChannel
  else if d ≥ sdfAaHalfQ8 then
    0
  else
    (sdfAaHalfQ8 - d).toNat * maxColorChannel / 256

theorem coverageFromSdfQ8_solid (d : Int) (h : d ≤ -128) :
    coverageFromSdfQ8 d = 255 := by
  unfold coverageFromSdfQ8 sdfAaHalfQ8 maxColorChannel
  have h1 : d ≤ -128 := h
  simp [h1]

theorem coverageFromSdfQ8_empty (d : Int) (h : d ≥ 128) :
    coverageFromSdfQ8 d = 0 := by
  unfold coverageFromSdfQ8 sdfAaHalfQ8 maxColorChannel
  have hnot : ¬ d ≤ -128 := by omega
  simp [hnot, h]

theorem coverageFromSdfQ8_le_255 (d : Int) :
    coverageFromSdfQ8 d ≤ 255 := by
  unfold coverageFromSdfQ8 sdfAaHalfQ8 maxColorChannel
  split
  · exact Nat.le_refl 255
  · split
    · exact Nat.zero_le 255
    · omega

theorem coverageFromSdfQ8_antitone (d1 d2 : Int) (h : d1 ≤ d2) :
    coverageFromSdfQ8 d2 ≤ coverageFromSdfQ8 d1 := by
  unfold coverageFromSdfQ8 sdfAaHalfQ8 maxColorChannel
  by_cases h1 : d1 ≤ -128
  · simp [h1]
    split
    · exact Nat.le_refl 255
    · split
      · exact Nat.zero_le 255
      · omega
  · by_cases h2 : d2 ≥ 128
    · have hn2 : ¬ d2 ≤ -128 := by omega
      simp [hn2, h2]
    · have h1r : ¬ d1 ≥ 128 := by omega
      have hn2 : ¬ d2 ≤ -128 := by omega
      simp [h1, h1r, hn2, h2]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right 255 (by omega))

theorem coverageFromSdfQ8_midpoint :
    coverageFromSdfQ8 0 = 127 := by
  decide

theorem coverageFromSdfQ8_boundary_neg :
    coverageFromSdfQ8 (-128) = 255 := by
  decide

theorem coverageFromSdfQ8_boundary_pos :
    coverageFromSdfQ8 128 = 0 := by
  decide

theorem coverageFromSdfQ8_in_band_lt_255 (d : Int) (hlo : -128 < d) (hhi : d < 128) :
    coverageFromSdfQ8 d < 255 := by
  unfold coverageFromSdfQ8 sdfAaHalfQ8 maxColorChannel
  have h1 : ¬ d ≤ -128 := by omega
  have h2 : ¬ d ≥ 128 := by omega
  simp [h1, h2]
  omega

theorem coverageFromSdfQ8_zero_of_ge_127 (d : Int) (h : d ≥ 127) :
    coverageFromSdfQ8 d = 0 := by
  have hmono := coverageFromSdfQ8_antitone 127 d h
  have h127 : coverageFromSdfQ8 127 = 0 := by decide
  omega

theorem coverageFromSdfQ8_nonpos_ge_127 (d : Int) (h : d ≤ 0) :
    coverageFromSdfQ8 d ≥ 127 := by
  have hmono := coverageFromSdfQ8_antitone d 0 h
  have h0 : coverageFromSdfQ8 0 = 127 := by decide
  omega

def blendChannel (src dst a : Nat) : Nat :=
  (src * a + dst * (255 - a) + 127) / 255

theorem blendChannel_le_255 (src dst a : Nat)
    (hs : src ≤ 255) (hd : dst ≤ 255) (ha : a ≤ 255) :
    blendChannel src dst a ≤ 255 := by
  unfold blendChannel
  have hmul1 : src * a ≤ 255 * a := Nat.mul_le_mul_right a hs
  have hmul2 : dst * (255 - a) ≤ 255 * (255 - a) := Nat.mul_le_mul_right (255 - a) hd
  have hsum : src * a + dst * (255 - a) ≤ 255 * 255 := by
    have hdist : 255 * a + 255 * (255 - a) = 255 * (a + (255 - a)) := by
      rw [← Nat.mul_add]
    have ha255 : a + (255 - a) = 255 := Nat.add_sub_of_le ha
    omega
  omega

theorem blendChannel_opaque (src dst : Nat) (_hs : src ≤ 255) :
    blendChannel src dst 255 = src := by
  unfold blendChannel
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  omega

theorem blendChannel_transparent (src dst : Nat) (_hd : dst ≤ 255) :
    blendChannel src dst 0 = dst := by
  unfold blendChannel
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
  omega

theorem blendChannel_same (c a : Nat) (_hc : c ≤ 255) (ha : a ≤ 255) :
    blendChannel c c a = c := by
  unfold blendChannel
  have hdist : c * a + c * (255 - a) = c * (a + (255 - a)) := by
    rw [← Nat.mul_add]
  have ha255 : a + (255 - a) = 255 := Nat.add_sub_of_le ha
  rw [hdist, ha255]
  omega

theorem blendChannel_comm_alpha (src dst a : Nat) (ha : a ≤ 255) :
    blendChannel src dst a = blendChannel dst src (255 - a) := by
  unfold blendChannel
  have hsub : 255 - (255 - a) = a := by omega
  rw [hsub]
  rw [Nat.add_comm (src * a) (dst * (255 - a))]

theorem blendChannel_mono_src (s1 s2 dst a : Nat) (hs : s1 ≤ s2) :
    blendChannel s1 dst a ≤ blendChannel s2 dst a := by
  unfold blendChannel
  have hm : s1 * a ≤ s2 * a := Nat.mul_le_mul_right a hs
  exact Nat.div_le_div_right (by omega)

theorem blendChannel_mono_dst (src d1 d2 a : Nat) (hd : d1 ≤ d2) :
    blendChannel src d1 a ≤ blendChannel src d2 a := by
  unfold blendChannel
  have hm : d1 * (255 - a) ≤ d2 * (255 - a) := Nat.mul_le_mul_right (255 - a) hd
  exact Nat.div_le_div_right (by omega)

theorem blendChannel_le_max (src dst a : Nat) (ha : a ≤ 255) :
    blendChannel src dst a ≤ max src dst := by
  have hs : src ≤ max src dst := Nat.le_max_left src dst
  have hd : dst ≤ max src dst := Nat.le_max_right src dst
  unfold blendChannel
  have h1 : src * a ≤ max src dst * a := Nat.mul_le_mul_right a hs
  have h2 : dst * (255 - a) ≤ max src dst * (255 - a) := Nat.mul_le_mul_right (255 - a) hd
  have hdist : max src dst * a + max src dst * (255 - a) = max src dst * (a + (255 - a)) := by
    rw [← Nat.mul_add]
  have ha255 : a + (255 - a) = 255 := Nat.add_sub_of_le ha
  have hle : src * a + dst * (255 - a) ≤ max src dst * 255 := by
    exact Nat.le_trans (Nat.add_le_add h1 h2) (by rw [hdist, ha255]; exact Nat.le_refl _)
  omega

theorem blendChannel_ge_min (src dst a : Nat) (ha : a ≤ 255) :
    min src dst ≤ blendChannel src dst a := by
  have hs : min src dst ≤ src := Nat.min_le_left src dst
  have hd : min src dst ≤ dst := Nat.min_le_right src dst
  unfold blendChannel
  have h1 : min src dst * a ≤ src * a := Nat.mul_le_mul_right a hs
  have h2 : min src dst * (255 - a) ≤ dst * (255 - a) := Nat.mul_le_mul_right (255 - a) hd
  have hdist : min src dst * a + min src dst * (255 - a) = min src dst * (a + (255 - a)) := by
    rw [← Nat.mul_add]
  have ha255 : a + (255 - a) = 255 := Nat.add_sub_of_le ha
  have hge : min src dst * 255 ≤ src * a + dst * (255 - a) := by
    exact Nat.le_trans (by rw [hdist, ha255]; exact Nat.le_refl _) (Nat.add_le_add h1 h2)
  omega

structure RectI32 where
  x : Int
  y : Int
  w : Int
  h : Int
  deriving DecidableEq

def RectI32.empty : RectI32 :=
  { x := 0, y := 0, w := 0, h := 0 }

def RectI32.isEmpty (r : RectI32) : Bool :=
  decide (r.w ≤ 0) || decide (r.h ≤ 0)

def inBounds (r : RectI32) (px py : Int) : Prop :=
  r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h

def inBoundsB (r : RectI32) (px py : Int) : Bool :=
  decide (r.x ≤ px) && decide (px < r.x + r.w) && decide (r.y ≤ py) && decide (py < r.y + r.h)

theorem inBoundsB_eq_true_iff (r : RectI32) (px py : Int) :
    inBoundsB r px py = true ↔ inBounds r px py := by
  unfold inBoundsB inBounds
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

def intersectRect (a b : RectI32) : RectI32 :=
  if a.w ≤ 0 ∨ a.h ≤ 0 ∨ b.w ≤ 0 ∨ b.h ≤ 0 then
    RectI32.empty
  else
    let x0 := max a.x b.x
    let y0 := max a.y b.y
    let x1 := min (a.x + a.w) (b.x + b.w)
    let y1 := min (a.y + a.h) (b.y + b.h)
    if x1 ≤ x0 ∨ y1 ≤ y0 then
      RectI32.empty
    else
      { x := x0, y := y0, w := x1 - x0, h := y1 - y0 }

def screenClip (w h : Int) : RectI32 :=
  { x := 0, y := 0, w := w, h := h }

theorem inBounds_empty_false (px py : Int) :
    ¬ inBounds RectI32.empty px py := by
  unfold inBounds RectI32.empty
  dsimp only
  omega

theorem intersectRect_empty_left (a b : RectI32) (ha : a.isEmpty = true) :
    intersectRect a b = RectI32.empty := by
  unfold RectI32.isEmpty at ha
  simp [Bool.or_eq_true, decide_eq_true_eq] at ha
  unfold intersectRect
  split
  · rfl
  · rename_i hneg
    rcases ha with hw | hh
    · exact False.elim (hneg (Or.inl hw))
    · exact False.elim (hneg (Or.inr (Or.inl hh)))

theorem intersectRect_empty_right (a b : RectI32) (hb : b.isEmpty = true) :
    intersectRect a b = RectI32.empty := by
  unfold RectI32.isEmpty at hb
  simp [Bool.or_eq_true, decide_eq_true_eq] at hb
  unfold intersectRect
  split
  · rfl
  · rename_i hneg
    rcases hb with hw | hh
    · exact False.elim (hneg (Or.inr (Or.inr (Or.inl hw))))
    · exact False.elim (hneg (Or.inr (Or.inr (Or.inr hh))))

theorem intersectRect_inBounds_left (a b : RectI32) (px py : Int)
    (h : inBounds (intersectRect a b) px py) :
    inBounds a px py := by
  unfold intersectRect at h
  split at h
  · exact False.elim (inBounds_empty_false px py h)
  · dsimp only at h
    split at h
    · exact False.elim (inBounds_empty_false px py h)
    · unfold inBounds at h ⊢
      dsimp only at h
      omega

theorem intersectRect_inBounds_right (a b : RectI32) (px py : Int)
    (h : inBounds (intersectRect a b) px py) :
    inBounds b px py := by
  unfold intersectRect at h
  split at h
  · exact False.elim (inBounds_empty_false px py h)
  · dsimp only at h
    split at h
    · exact False.elim (inBounds_empty_false px py h)
    · unfold inBounds at h ⊢
      dsimp only at h
      omega

theorem intersectRect_inBounds_iff (a b : RectI32) (px py : Int) :
    inBounds (intersectRect a b) px py ↔ inBounds a px py ∧ inBounds b px py := by
  constructor
  · intro h
    exact ⟨intersectRect_inBounds_left a b px py h, intersectRect_inBounds_right a b px py h⟩
  · intro ⟨ha, hb⟩
    unfold intersectRect
    unfold inBounds at ha hb
    split
    · omega
    · dsimp only
      split
      · omega
      · unfold inBounds
        dsimp only
        omega

theorem intersectRect_nonneg_dims (a b : RectI32) :
    0 ≤ (intersectRect a b).w ∧ 0 ≤ (intersectRect a b).h := by
  unfold intersectRect
  split
  · unfold RectI32.empty
    dsimp only
    omega
  · dsimp only
    split
    · unfold RectI32.empty
      dsimp only
      omega
    · dsimp only
      omega

theorem intersectRect_comm (a b : RectI32) :
    intersectRect a b = intersectRect b a := by
  unfold intersectRect
  by_cases ha : a.w ≤ 0 ∨ a.h ≤ 0
  · have h1 : a.w ≤ 0 ∨ a.h ≤ 0 ∨ b.w ≤ 0 ∨ b.h ≤ 0 := by omega
    have h2 : b.w ≤ 0 ∨ b.h ≤ 0 ∨ a.w ≤ 0 ∨ a.h ≤ 0 := by omega
    simp [h1, h2]
  · by_cases hb : b.w ≤ 0 ∨ b.h ≤ 0
    · have h1 : a.w ≤ 0 ∨ a.h ≤ 0 ∨ b.w ≤ 0 ∨ b.h ≤ 0 := by omega
      have h2 : b.w ≤ 0 ∨ b.h ≤ 0 ∨ a.w ≤ 0 ∨ a.h ≤ 0 := by omega
      simp [h1, h2]
    · have h1 : ¬ (a.w ≤ 0 ∨ a.h ≤ 0 ∨ b.w ≤ 0 ∨ b.h ≤ 0) := by omega
      have h2 : ¬ (b.w ≤ 0 ∨ b.h ≤ 0 ∨ a.w ≤ 0 ∨ a.h ≤ 0) := by omega
      simp [h1, h2, Int.max_comm, Int.min_comm]

theorem intersectRect_self_nonempty (r : RectI32) (hw : 0 < r.w) (hh : 0 < r.h) :
    intersectRect r r = r := by
  unfold intersectRect
  have h1 : ¬ (r.w ≤ 0 ∨ r.h ≤ 0 ∨ r.w ≤ 0 ∨ r.h ≤ 0) := by omega
  simp [h1]
  have h2 : ¬ (r.x + r.w ≤ r.x ∨ r.y + r.h ≤ r.y) := by omega
  simp [h2]
  cases r
  simp only [RectI32.mk.injEq, true_and]
  omega

theorem intersectRect_screenClip_oob_free (w h : Int) (r : RectI32) (px py : Int)
    (hin : inBounds (intersectRect (screenClip w h) r) px py) :
    0 ≤ px ∧ px < w ∧ 0 ≤ py ∧ py < h := by
  have hl := intersectRect_inBounds_left (screenClip w h) r px py hin
  unfold inBounds screenClip at hl
  dsimp only at hl
  omega

theorem safePixelWrite_index_lt (w h : Nat) (r : RectI32) (px py : Int)
    (hin : inBounds (intersectRect (screenClip (Int.ofNat w) (Int.ofNat h)) r) px py) :
    py.toNat * w + px.toNat < w * h := by
  have hb := intersectRect_screenClip_oob_free (Int.ofNat w) (Int.ofNat h) r px py hin
  have hpx : px.toNat < w := by
    have : (px.toNat : Int) < (w : Int) := by
      have h0 : 0 ≤ px := hb.1
      have h1 : px < (w : Int) := hb.2.1
      omega
    exact Int.ofNat_lt.mp this
  have hpy : py.toNat < h := by
    have : (py.toNat : Int) < (h : Int) := by
      have h0 : 0 ≤ py := hb.2.2.1
      have h1 : py < (h : Int) := hb.2.2.2
      omega
    exact Int.ofNat_lt.mp this
  have hstep : (py.toNat + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
  have hdist : (py.toNat + 1) * w = py.toNat * w + w := Nat.succ_mul py.toNat w
  have hcomm : h * w = w * h := Nat.mul_comm h w
  omega

def glyphAdvancePx (scalePx : Nat) (isWide : Bool) : Nat :=
  if isWide then scalePx else (scalePx * 6 + 5) / 10

def monoAdvancePx (scalePx : Nat) : Nat :=
  glyphAdvancePx scalePx false

def measureTextPx (scalePx : Nat) : List Bool → Nat
  | [] => 0
  | g :: gs => glyphAdvancePx scalePx g + measureTextPx scalePx gs

def measureMonoPx (scalePx count : Nat) : Nat :=
  measureTextPx scalePx (List.replicate count false)

theorem glyphAdvancePx_nonneg (scalePx : Nat) (isWide : Bool) :
    0 ≤ glyphAdvancePx scalePx isWide := by
  exact Nat.zero_le _

theorem glyphAdvancePx_pos_of_pos (scalePx : Nat) (isWide : Bool) (h : 0 < scalePx) :
    0 < glyphAdvancePx scalePx isWide := by
  unfold glyphAdvancePx
  cases isWide
  · simp
    omega
  · simp [h]

theorem glyphAdvancePx_le_scale (scalePx : Nat) (isWide : Bool) :
    glyphAdvancePx scalePx isWide ≤ scalePx := by
  unfold glyphAdvancePx
  cases isWide
  · simp
    omega
  · simp

theorem measureTextPx_nonneg (scalePx : Nat) (glyphs : List Bool) :
    0 ≤ measureTextPx scalePx glyphs := by
  exact Nat.zero_le _

theorem measureTextPx_nil (scalePx : Nat) :
    measureTextPx scalePx [] = 0 := by
  rfl

theorem measureTextPx_append (scalePx : Nat) (a b : List Bool) :
    measureTextPx scalePx (a ++ b) = measureTextPx scalePx a + measureTextPx scalePx b := by
  induction a with
  | nil =>
    simp [measureTextPx]
  | cons g gs ih =>
    simp [measureTextPx, ih, Nat.add_assoc]

theorem measureTextPx_append_mono_left (scalePx : Nat) (a b : List Bool) :
    measureTextPx scalePx a ≤ measureTextPx scalePx (a ++ b) := by
  rw [measureTextPx_append]
  exact Nat.le_add_right _ _

theorem measureTextPx_append_mono_right (scalePx : Nat) (a b : List Bool) :
    measureTextPx scalePx b ≤ measureTextPx scalePx (a ++ b) := by
  rw [measureTextPx_append]
  exact Nat.le_add_left _ _

theorem measureTextPx_mono_scale (s1 s2 : Nat) (glyphs : List Bool) (hs : s1 ≤ s2) :
    measureTextPx s1 glyphs ≤ measureTextPx s2 glyphs := by
  induction glyphs with
  | nil =>
    simp [measureTextPx]
  | cons g gs ih =>
    unfold measureTextPx
    have hg : glyphAdvancePx s1 g ≤ glyphAdvancePx s2 g := by
      unfold glyphAdvancePx
      cases g <;> simp <;> omega
    exact Nat.add_le_add hg ih

theorem measureMonoPx_linear (scalePx count : Nat) :
    measureMonoPx scalePx count = count * monoAdvancePx scalePx := by
  unfold measureMonoPx monoAdvancePx
  induction count with
  | zero =>
    simp [List.replicate, measureTextPx]
  | succ n ih =>
    simp [List.replicate_succ, measureTextPx, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem measureMonoPx_add (scalePx m n : Nat) :
    measureMonoPx scalePx (m + n) = measureMonoPx scalePx m + measureMonoPx scalePx n := by
  rw [measureMonoPx_linear, measureMonoPx_linear, measureMonoPx_linear, Nat.add_mul]

theorem measureTextPx_le_len_mul_scale (scalePx : Nat) (glyphs : List Bool) :
    measureTextPx scalePx glyphs ≤ glyphs.length * scalePx := by
  induction glyphs with
  | nil =>
    simp [measureTextPx]
  | cons g gs ih =>
    simp only [measureTextPx, List.length_cons, Nat.succ_mul]
    have hg := glyphAdvancePx_le_scale scalePx g
    omega

theorem measureTextPx_zero_scale (glyphs : List Bool) :
    measureTextPx 0 glyphs = 0 := by
  have h := measureTextPx_le_len_mul_scale 0 glyphs
  simp at h
  exact h

end BraceUx
