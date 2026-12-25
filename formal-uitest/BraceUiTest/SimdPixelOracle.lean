set_option autoImplicit false

namespace BraceUiTest

def div255MaxExact : Nat := 65534
def alphaTransparent : Nat := 0
def alphaOpaque : Nat := 255
def simdFastSkipPixels : Nat := 16
def boxBlurPasses : Nat := 3
def maxTestFbWidth : Nat := 128
def maxTestFbHeight : Nat := 128
def pngMagicHi : Nat := 0x89504E47
def pngMagicLo : Nat := 0x0D0A1A0A
def zSplitDivider : Nat := 300
def zSystemHud : Nat := 1000
def zHardwareOverlay : Nat := 1100

theorem div255MaxExact_covers_sq_255 : 255 * 255 ≤ div255MaxExact := by
  decide

theorem z_layer_strict_ordering : zSplitDivider < zSystemHud ∧ zSystemHud < zHardwareOverlay := by
  decide

theorem alpha_bounds_valid : alphaTransparent < alphaOpaque ∧ alphaOpaque = 255 := by
  decide

theorem pngMagic_distinct_nonzero : pngMagicHi ≠ 0 ∧ pngMagicLo ≠ 0 ∧ pngMagicHi ≠ pngMagicLo := by
  decide

theorem simdFastSkipPixels_four_quads : simdFastSkipPixels = 4 * 4 ∧ 0 < simdFastSkipPixels := by
  decide

theorem boxBlurPasses_eq_three : boxBlurPasses = 3 := by
  rfl

theorem maxTestFb_dims_valid :
    0 < maxTestFbWidth ∧ 0 < maxTestFbHeight ∧ maxTestFbWidth * maxTestFbHeight = 16384 := by
  decide

def div255Fast (x : Nat) : Nat :=
  (x + 1 + x / 256) / 256

def div255Bv32 (x : BitVec 32) : BitVec 32 :=
  (x + 1#32 + (x >>> 8)) >>> 8

def div255Bv16 (x : BitVec 16) : BitVec 16 :=
  (x + 1#16 + (x >>> 8)) >>> 8

theorem div255Fast_eq_div255 (x : Nat) (hx : x ≤ div255MaxExact) :
    div255Fast x = x / 255 := by
  unfold div255Fast div255MaxExact at *
  omega

theorem div255Bv32_toNat_eq_div255Fast (x : BitVec 32) (hx : x.toNat ≤ div255MaxExact) :
    (div255Bv32 x).toNat = div255Fast x.toNat := by
  unfold div255Bv32 div255Fast div255MaxExact at *
  have h1 : (x >>> 8).toNat = x.toNat / 256 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (x + 1#32).toNat = x.toNat + 1 := by
    simp [BitVec.toNat_add]
    omega
  have h3 : (x + 1#32 + (x >>> 8)).toNat = x.toNat + 1 + x.toNat / 256 := by
    simp [BitVec.toNat_add, h1, h2]
    omega
  simp [BitVec.toNat_ushiftRight, h3, Nat.shiftRight_eq_div_pow]

theorem div255Bv32_eq_div255 (x : BitVec 32) (hx : x.toNat ≤ div255MaxExact) :
    (div255Bv32 x).toNat = x.toNat / 255 := by
  rw [div255Bv32_toNat_eq_div255Fast x hx]
  exact div255Fast_eq_div255 x.toNat hx

theorem div255Bv16_toNat_eq_div255Fast (x : BitVec 16) (hx : x.toNat ≤ 65025) :
    (div255Bv16 x).toNat = div255Fast x.toNat := by
  unfold div255Bv16 div255Fast
  have h1 : (x >>> 8).toNat = x.toNat / 256 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (x + 1#16).toNat = x.toNat + 1 := by
    simp [BitVec.toNat_add]
    omega
  have h3 : (x + 1#16 + (x >>> 8)).toNat = x.toNat + 1 + x.toNat / 256 := by
    simp [BitVec.toNat_add, h1, h2]
    omega
  simp [BitVec.toNat_ushiftRight, h3, Nat.shiftRight_eq_div_pow]

theorem div255Bv16_eq_div255 (x : BitVec 16) (hx : x.toNat ≤ 65025) :
    (div255Bv16 x).toNat = x.toNat / 255 := by
  rw [div255Bv16_toNat_eq_div255Fast x hx]
  have hb : x.toNat ≤ div255MaxExact := by
    unfold div255MaxExact
    omega
  exact div255Fast_eq_div255 x.toNat hb

theorem div255Bv16_overflow_at_65280 :
    (div255Bv16 65280#16).toNat = 0 ∧ 65280 / 255 = 256 := by
  decide

theorem div255Fast_exact_at_65534 :
    div255Fast 65534 = 256 ∧ 65534 / 255 = 256 := by
  decide

theorem div255Fast_boundary_65535 :
    div255Fast 65535 = 256 ∧ div255Fast 65535 ≠ 65535 / 255 := by
  decide

theorem div255Fast_boundary_65535_exact :
    div255Fast 65535 = 256 ∧ 65535 / 255 = 257 ∧ div255Fast 65535 ≠ 65535 / 255 := by
  decide

theorem div255Bv32_boundary_65535 :
    (div255Bv32 65535#32).toNat = 256 ∧ (div255Bv32 65535#32).toNat ≠ 65535 / 255 := by
  decide

theorem naive_shift_fails_at_65025 :
    (255 * 255) / 256 = 254 ∧ (255 * 255) / 256 ≠ 255 ∧ div255Fast (255 * 255) = 255 := by
  decide

theorem div255Fast_zero : div255Fast 0 = 0 := by
  decide

theorem div255Fast_mul_255_id (x : Nat) (hx : x ≤ 255) :
    div255Fast (255 * x) = x := by
  have hb : 255 * x ≤ div255MaxExact := by
    unfold div255MaxExact
    omega
  rw [div255Fast_eq_div255 (255 * x) hb]
  omega

theorem div255Fast_mul_255_id_right (x : Nat) (hx : x ≤ 255) :
    div255Fast (x * 255) = x := by
  have hcomm : x * 255 = 255 * x := Nat.mul_comm x 255
  rw [hcomm]
  exact div255Fast_mul_255_id x hx

def effectiveAlpha (sa cov : Nat) : Nat :=
  div255Fast (sa * cov)

def effectiveAlphaClipped (sa cov clip : Nat) : Nat :=
  div255Fast (clip * effectiveAlpha sa cov)

theorem effectiveAlpha_le_255 (sa cov : Nat) (hsa : sa ≤ 255) (hcov : cov ≤ 255) :
    effectiveAlpha sa cov ≤ 255 := by
  unfold effectiveAlpha
  have hp : sa * cov ≤ 255 * 255 := Nat.mul_le_mul hsa hcov
  have hb : sa * cov ≤ div255MaxExact := by
    unfold div255MaxExact
    omega
  rw [div255Fast_eq_div255 (sa * cov) hb]
  omega

theorem effectiveAlpha_zero_left (cov : Nat) :
    effectiveAlpha 0 cov = 0 := by
  simp [effectiveAlpha, div255Fast_zero]

theorem effectiveAlpha_zero_right (sa : Nat) :
    effectiveAlpha sa 0 = 0 := by
  simp [effectiveAlpha, div255Fast_zero]

theorem effectiveAlpha_opaque_left (cov : Nat) (hcov : cov ≤ 255) :
    effectiveAlpha alphaOpaque cov = cov := by
  unfold effectiveAlpha alphaOpaque
  exact div255Fast_mul_255_id cov hcov

theorem effectiveAlpha_opaque_right (sa : Nat) (hsa : sa ≤ 255) :
    effectiveAlpha sa alphaOpaque = sa := by
  unfold effectiveAlpha alphaOpaque
  exact div255Fast_mul_255_id_right sa hsa

theorem effectiveAlpha_comm (a b : Nat) :
    effectiveAlpha a b = effectiveAlpha b a := by
  unfold effectiveAlpha
  rw [Nat.mul_comm]

theorem effectiveAlphaClipped_le_255 (sa cov clip : Nat)
    (hsa : sa ≤ 255) (hcov : cov ≤ 255) (hclip : clip ≤ 255) :
    effectiveAlphaClipped sa cov clip ≤ 255 := by
  unfold effectiveAlphaClipped
  have hea : effectiveAlpha sa cov ≤ 255 := effectiveAlpha_le_255 sa cov hsa hcov
  have hp : clip * effectiveAlpha sa cov ≤ 255 * 255 := Nat.mul_le_mul hclip hea
  have hb : clip * effectiveAlpha sa cov ≤ div255MaxExact := by
    unfold div255MaxExact
    omega
  rw [div255Fast_eq_div255 (clip * effectiveAlpha sa cov) hb]
  omega

def blendChannel (src dst ea : Nat) : Nat :=
  div255Fast (src * ea + dst * (255 - ea))

theorem blendChannel_input_bound (src dst ea : Nat)
    (hsrc : src ≤ 255) (hdst : dst ≤ 255) (hea : ea ≤ 255) :
    src * ea + dst * (255 - ea) ≤ 65025 := by
  have h1 : src * ea ≤ 255 * ea := Nat.mul_le_mul_right ea hsrc
  have h2 : dst * (255 - ea) ≤ 255 * (255 - ea) := Nat.mul_le_mul_right (255 - ea) hdst
  have hsum : src * ea + dst * (255 - ea) ≤ 255 * ea + 255 * (255 - ea) := Nat.add_le_add h1 h2
  have hfactor : 255 * ea + 255 * (255 - ea) = 255 * 255 := by
    omega
  omega

theorem blendChannel_eq_exact (src dst ea : Nat)
    (hsrc : src ≤ 255) (hdst : dst ≤ 255) (hea : ea ≤ 255) :
    blendChannel src dst ea = (src * ea + dst * (255 - ea)) / 255 := by
  unfold blendChannel
  have hb : src * ea + dst * (255 - ea) ≤ div255MaxExact := by
    have h := blendChannel_input_bound src dst ea hsrc hdst hea
    unfold div255MaxExact
    omega
  exact div255Fast_eq_div255 (src * ea + dst * (255 - ea)) hb

theorem blendChannel_le_255 (src dst ea : Nat)
    (hsrc : src ≤ 255) (hdst : dst ≤ 255) (hea : ea ≤ 255) :
    blendChannel src dst ea ≤ 255 := by
  rw [blendChannel_eq_exact src dst ea hsrc hdst hea]
  have h := blendChannel_input_bound src dst ea hsrc hdst hea
  omega

theorem blendChannel_transparent_id (src dst : Nat) (hdst : dst ≤ 255) :
    blendChannel src dst alphaTransparent = dst := by
  unfold blendChannel alphaTransparent
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
  exact div255Fast_mul_255_id_right dst hdst

theorem blendChannel_opaque_src (src dst : Nat) (hsrc : src ≤ 255) :
    blendChannel src dst alphaOpaque = src := by
  unfold blendChannel alphaOpaque
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  exact div255Fast_mul_255_id_right src hsrc

theorem blendChannel_same_color (c ea : Nat) (hc : c ≤ 255) (hea : ea ≤ 255) :
    blendChannel c c ea = c := by
  rw [blendChannel_eq_exact c c ea hc hc hea]
  have hfactor : c * ea + c * (255 - ea) = 255 * c := by
    calc
      c * ea + c * (255 - ea) = c * (ea + (255 - ea)) := by rw [← Nat.mul_add]
      _ = c * 255 := by congr 1; omega
      _ = 255 * c := Nat.mul_comm c 255
  rw [hfactor]
  omega

theorem srcOverAlpha_eq_blendChannel (sa da : Nat) (hsa : sa ≤ 255) (hda : da ≤ 255) :
    sa + div255Fast (da * (255 - sa)) = blendChannel alphaOpaque da sa := by
  have hp : da * (255 - sa) ≤ 255 * 255 := Nat.mul_le_mul hda (by omega)
  have hb1 : da * (255 - sa) ≤ div255MaxExact := by
    unfold div255MaxExact
    omega
  rw [div255Fast_eq_div255 (da * (255 - sa)) hb1]
  rw [blendChannel_eq_exact alphaOpaque da sa (by decide) hda hsa]
  unfold alphaOpaque
  have heq : 255 * sa + da * (255 - sa) = da * (255 - sa) + sa * 255 := by omega
  rw [heq, Nat.add_mul_div_right _ _ (by decide : 0 < 255)]
  omega

theorem blendChannel_witness_mid : blendChannel 200 100 128 = 150 := by
  decide

structure Rgba where
  r : Nat
  g : Nat
  b : Nat
  a : Nat
  deriving Repr, DecidableEq

def validRgba (c : Rgba) : Prop :=
  c.r ≤ 255 ∧ c.g ≤ 255 ∧ c.b ≤ 255 ∧ c.a ≤ 255

def validRgbaBool (c : Rgba) : Bool :=
  decide (c.r ≤ 255 ∧ c.g ≤ 255 ∧ c.b ≤ 255 ∧ c.a ≤ 255)

def blendPixelLerp (src dst : Rgba) (ea : Nat) : Rgba :=
  { r := blendChannel src.r dst.r ea
    g := blendChannel src.g dst.g ea
    b := blendChannel src.b dst.b ea
    a := blendChannel src.a dst.a ea }

def blendPixelSrcOverOpaqueAlpha (src dst : Rgba) (ea : Nat) : Rgba :=
  { r := blendChannel src.r dst.r ea
    g := blendChannel src.g dst.g ea
    b := blendChannel src.b dst.b ea
    a := blendChannel alphaOpaque dst.a ea }

def blendPixel (src dst : Rgba) (ea : Nat) : Rgba :=
  blendPixelSrcOverOpaqueAlpha src dst ea

def blendPixelSrcOverStraight (src dst : Rgba) : Rgba :=
  if src.a == alphaTransparent then
    dst
  else if src.a == alphaOpaque then
    src
  else
    blendPixelSrcOverOpaqueAlpha src dst src.a

theorem blendPixelSrcOverOpaqueAlpha_valid (src dst : Rgba) (ea : Nat)
    (hsrc : validRgba src) (hdst : validRgba dst) (hea : ea ≤ 255) :
    validRgba (blendPixelSrcOverOpaqueAlpha src dst ea) := by
  rcases hsrc with ⟨hsr, hsg, hsb, _⟩
  rcases hdst with ⟨hdr, hdg, hdb, hda⟩
  have h255 : alphaOpaque ≤ 255 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact blendChannel_le_255 src.r dst.r ea hsr hdr hea
  · exact blendChannel_le_255 src.g dst.g ea hsg hdg hea
  · exact blendChannel_le_255 src.b dst.b ea hsb hdb hea
  · exact blendChannel_le_255 alphaOpaque dst.a ea h255 hda hea

theorem blendPixel_valid (src dst : Rgba) (ea : Nat)
    (hsrc : validRgba src) (hdst : validRgba dst) (hea : ea ≤ 255) :
    validRgba (blendPixel src dst ea) :=
  blendPixelSrcOverOpaqueAlpha_valid src dst ea hsrc hdst hea

theorem blendPixel_transparent_id (src dst : Rgba) (hdst : validRgba dst) :
    blendPixel src dst alphaTransparent = dst := by
  cases dst with
  | mk dr dg db da =>
    rcases hdst with ⟨hdr, hdg, hdb, hda⟩
    simp only [blendPixel, blendPixelSrcOverOpaqueAlpha,
      blendChannel_transparent_id src.r dr hdr,
      blendChannel_transparent_id src.g dg hdg,
      blendChannel_transparent_id src.b db hdb,
      blendChannel_transparent_id alphaOpaque da hda]

theorem blendPixel_opaque_src (src dst : Rgba) (hsrc : validRgba src) :
    blendPixel src dst alphaOpaque = { src with a := alphaOpaque } := by
  cases src with
  | mk sr sg sb sa =>
    rcases hsrc with ⟨hsr, hsg, hsb, _⟩
    simp only [blendPixel, blendPixelSrcOverOpaqueAlpha,
      blendChannel_opaque_src sr dst.r hsr,
      blendChannel_opaque_src sg dst.g hsg,
      blendChannel_opaque_src sb dst.b hsb,
      blendChannel_opaque_src alphaOpaque dst.a (by decide)]

theorem blendPixel_opaque_src_of_opaque_alpha (src dst : Rgba)
    (hsrc : validRgba src) (ha : src.a = alphaOpaque) :
    blendPixel src dst alphaOpaque = src := by
  rw [blendPixel_opaque_src src dst hsrc]
  cases src
  simp only at ha
  subst ha
  rfl

theorem blendPixel_alpha_ge_ea (src dst : Rgba) (ea : Nat)
    (hdst : dst.a ≤ 255) (hea : ea ≤ 255) :
    ea ≤ (blendPixel src dst ea).a := by
  unfold blendPixel blendPixelSrcOverOpaqueAlpha
  dsimp only
  rw [← srcOverAlpha_eq_blendChannel ea dst.a hea hdst]
  omega

theorem blendPixel_alpha_ge_dst (src dst : Rgba) (ea : Nat)
    (hdst : dst.a ≤ 255) (hea : ea ≤ 255) :
    dst.a ≤ (blendPixel src dst ea).a := by
  unfold blendPixel blendPixelSrcOverOpaqueAlpha
  dsimp only
  rw [blendChannel_eq_exact alphaOpaque dst.a ea (by decide) hdst hea]
  unfold alphaOpaque
  have h1 : 255 * dst.a ≤ 255 * ea + dst.a * (255 - ea) := by
    have hmul : dst.a * ea ≤ 255 * ea := Nat.mul_le_mul_right ea hdst
    have hadd : dst.a * ea + dst.a * (255 - ea) = 255 * dst.a := by
      calc
        dst.a * ea + dst.a * (255 - ea) = dst.a * (ea + (255 - ea)) := by rw [← Nat.mul_add]
        _ = dst.a * 255 := by congr 1; omega
        _ = 255 * dst.a := Nat.mul_comm dst.a 255
    omega
  omega

theorem blendPixelSrcOverStraight_eq_blendPixel (src dst : Rgba)
    (hsrc : validRgba src) (hdst : validRgba dst) :
    blendPixelSrcOverStraight src dst = blendPixel src dst src.a := by
  unfold blendPixelSrcOverStraight
  by_cases h0 : src.a = alphaTransparent
  · simp [h0, blendPixel_transparent_id src dst hdst]
  · by_cases h255 : src.a = alphaOpaque
    · have hne : (alphaOpaque == alphaTransparent) = false := by decide
      simp [h255, hne, blendPixel_opaque_src_of_opaque_alpha src dst hsrc h255]
    · simp [h0, h255, blendPixel]

theorem blendPixelSrcOverStraight_witness_opaque_dst :
    blendPixelSrcOverStraight
      { r := 200, g := 100, b := 50, a := 128 }
      { r := 40, g := 80, b := 120, a := 255 } =
      { r := 120, g := 90, b := 84, a := 255 } := by
  decide

theorem blendPixelSrcOverStraight_witness_translucent :
    (blendPixelSrcOverStraight
      { r := 200, g := 100, b := 50, a := 128 }
      { r := 40, g := 80, b := 120, a := 128 }).a = 191 := by
  decide

theorem blendPixelSrcOver_alpha_no_squaring :
    (blendPixel { r := 255, g := 0, b := 0, a := 128 } { r := 0, g := 0, b := 255, a := 0 } 128).a = 128 ∧
    (blendPixelLerp { r := 255, g := 0, b := 0, a := 128 } { r := 0, g := 0, b := 255, a := 0 } 128).a = 64 := by
  decide

def blendSpan (src : Rgba) : List (Rgba × Nat) → List Rgba
  | [] => []
  | (dst, ea) :: rest => blendPixel src dst ea :: blendSpan src rest

def fastSkipSpan (src : Rgba) (span : List (Rgba × Nat)) : List Rgba :=
  if span.length = simdFastSkipPixels ∧ span.all (fun p => p.2 == alphaTransparent) then
    span.map Prod.fst
  else if span.length = simdFastSkipPixels ∧ span.all (fun p => p.2 == alphaOpaque) then
    span.map (fun _ => { src with a := alphaOpaque })
  else
    blendSpan src span

theorem blendSpan_length (src : Rgba) (span : List (Rgba × Nat)) :
    (blendSpan src span).length = span.length := by
  induction span with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    simp [blendSpan, ih]

theorem blendSpan_transparent_eq_dst (src : Rgba) (span : List (Rgba × Nat))
    (h : ∀ p ∈ span, validRgba p.1 ∧ p.2 = alphaTransparent) :
    blendSpan src span = span.map Prod.fst := by
  induction span with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk d ea =>
      have hhd := h (d, ea) (by simp)
      have htl : ∀ p ∈ tl, validRgba p.1 ∧ p.2 = alphaTransparent := by
        intro p hp
        exact h p (by simp [hp])
      have hpix : blendPixel src d ea = d := by
        dsimp only at hhd
        rw [hhd.2]
        exact blendPixel_transparent_id src d hhd.1
      simp [blendSpan, hpix, ih htl]

theorem blendSpan_opaque_eq_src (src : Rgba) (span : List (Rgba × Nat))
    (hsrc : validRgba src) (h : ∀ p ∈ span, p.2 = alphaOpaque) :
    blendSpan src span = span.map (fun _ => { src with a := alphaOpaque }) := by
  induction span with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk d ea =>
      have hhd := h (d, ea) (by simp)
      have htl : ∀ p ∈ tl, p.2 = alphaOpaque := by
        intro p hp
        exact h p (by simp [hp])
      have hpix : blendPixel src d ea = { src with a := alphaOpaque } := by
        dsimp only at hhd
        rw [hhd]
        exact blendPixel_opaque_src src d hsrc
      simp [blendSpan, hpix, ih htl]

theorem blendSpan_valid (src : Rgba) (span : List (Rgba × Nat))
    (hsrc : validRgba src) (h : ∀ p ∈ span, validRgba p.1 ∧ p.2 ≤ 255) :
    ∀ c ∈ blendSpan src span, validRgba c := by
  induction span with
  | nil =>
    intro c hc
    cases hc
  | cons hd tl ih =>
    cases hd with
    | mk d ea =>
      have hhd := h (d, ea) (by simp)
      have htl : ∀ p ∈ tl, validRgba p.1 ∧ p.2 ≤ 255 := by
        intro p hp
        exact h p (by simp [hp])
      intro c hc
      simp only [blendSpan, List.mem_cons] at hc
      rcases hc with rfl | hmem
      · exact blendPixel_valid src d ea hsrc hhd.1 hhd.2
      · exact ih htl c hmem

theorem blendSpan_append (src : Rgba) (a b : List (Rgba × Nat)) :
    blendSpan src (a ++ b) = blendSpan src a ++ blendSpan src b := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    simp [blendSpan, ih]

theorem fastSkipSpan_eq_blendSpan (src : Rgba) (span : List (Rgba × Nat))
    (hsrc : validRgba src) (hdst : ∀ p ∈ span, validRgba p.1) :
    fastSkipSpan src span = blendSpan src span := by
  unfold fastSkipSpan
  split
  · rename_i ht
    have hall : ∀ p ∈ span, validRgba p.1 ∧ p.2 = alphaTransparent := by
      intro p hp
      have heq : (p.2 == alphaTransparent) = true := List.all_eq_true.mp ht.2 p hp
      exact ⟨hdst p hp, eq_of_beq heq⟩
    exact (blendSpan_transparent_eq_dst src span hall).symm
  · split
    · rename_i ho
      have hall : ∀ p ∈ span, p.2 = alphaOpaque := by
        intro p hp
        have heq : (p.2 == alphaOpaque) = true := List.all_eq_true.mp ho.2 p hp
        exact eq_of_beq heq
      exact (blendSpan_opaque_eq_src src span hsrc hall).symm
    · rfl

def fastSkipMultiSpanAux (src : Rgba) : Nat → List (Rgba × Nat) → List Rgba
  | 0, span => blendSpan src span
  | k + 1, span =>
    if span.length < simdFastSkipPixels then
      blendSpan src span
    else
      fastSkipSpan src (span.take simdFastSkipPixels) ++
        fastSkipMultiSpanAux src k (span.drop simdFastSkipPixels)

def fastSkipMultiSpan (src : Rgba) (span : List (Rgba × Nat)) : List Rgba :=
  fastSkipMultiSpanAux src span.length span

theorem fastSkipMultiSpanAux_eq_blendSpan (src : Rgba) (fuel : Nat) (span : List (Rgba × Nat))
    (hsrc : validRgba src) (hdst : ∀ p ∈ span, validRgba p.1) :
    fastSkipMultiSpanAux src fuel span = blendSpan src span := by
  induction fuel generalizing span with
  | zero => rfl
  | succ k ih =>
    unfold fastSkipMultiSpanAux
    by_cases hlt : span.length < simdFastSkipPixels
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have htake : ∀ p ∈ span.take simdFastSkipPixels, validRgba p.1 := by
        intro p hp
        exact hdst p (List.mem_of_mem_take hp)
      have hdrop : ∀ p ∈ span.drop simdFastSkipPixels, validRgba p.1 := by
        intro p hp
        exact hdst p (List.mem_of_mem_drop hp)
      rw [fastSkipSpan_eq_blendSpan src (span.take simdFastSkipPixels) hsrc htake]
      rw [ih (span.drop simdFastSkipPixels) hdrop]
      rw [← blendSpan_append, List.take_append_drop]

theorem fastSkipMultiSpan_eq_blendSpan (src : Rgba) (span : List (Rgba × Nat))
    (hsrc : validRgba src) (hdst : ∀ p ∈ span, validRgba p.1) :
    fastSkipMultiSpan src span = blendSpan src span :=
  fastSkipMultiSpanAux_eq_blendSpan src span.length span hsrc hdst

theorem simd16_transparent_skip_identity (src : Rgba) (span : List (Rgba × Nat))
    (hlen : span.length = simdFastSkipPixels)
    (h : ∀ p ∈ span, validRgba p.1 ∧ p.2 = alphaTransparent) :
    fastSkipSpan src span = span.map Prod.fst ∧ blendSpan src span = span.map Prod.fst := by
  have hall : span.all (fun p => p.2 == alphaTransparent) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    exact beq_iff_eq.mpr (h p hp).2
  have hf : fastSkipSpan src span = span.map Prod.fst := by
    unfold fastSkipSpan
    rw [ite_eq_left (⟨hlen, hall⟩ : _)]
  exact ⟨hf, blendSpan_transparent_eq_dst src span h⟩

theorem simd16_opaque_skip_stores_src (src : Rgba) (span : List (Rgba × Nat))
    (hsrc : validRgba src) (hlen : span.length = simdFastSkipPixels)
    (h : ∀ p ∈ span, p.2 = alphaOpaque) :
    fastSkipSpan src span = span.map (fun _ => { src with a := alphaOpaque }) ∧
      blendSpan src span = span.map (fun _ => { src with a := alphaOpaque }) := by
  have hnot : ¬ (span.length = simdFastSkipPixels ∧
      span.all (fun p => p.2 == alphaTransparent) = true) := by
    intro hbad
    cases span with
    | nil =>
      simp [simdFastSkipPixels] at hlen
    | cons hd tl =>
      have ht : hd.2 = alphaTransparent :=
        eq_of_beq (List.all_eq_true.mp hbad.2 hd (by simp))
      have ho : hd.2 = alphaOpaque := h hd (by simp)
      rw [ht] at ho
      exact absurd ho (by decide)
  have hall : span.all (fun p => p.2 == alphaOpaque) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    exact beq_iff_eq.mpr (h p hp)
  have hf : fastSkipSpan src span = span.map (fun _ => { src with a := alphaOpaque }) := by
    unfold fastSkipSpan
    rw [ite_eq_right hnot, ite_eq_left (⟨hlen, hall⟩ : _)]
  exact ⟨hf, blendSpan_opaque_eq_src src span hsrc h⟩

def witnessSrcColor : Rgba := { r := 200, g := 100, b := 50, a := 255 }
def witnessDstColor : Rgba := { r := 10, g := 20, b := 30, a := 255 }

theorem simd16_witness_transparent_skip :
    let span := List.replicate simdFastSkipPixels (witnessDstColor, alphaTransparent)
    fastSkipSpan witnessSrcColor span = List.replicate simdFastSkipPixels witnessDstColor := by
  decide

theorem simd16_witness_opaque_skip :
    let span := List.replicate simdFastSkipPixels (witnessDstColor, alphaOpaque)
    fastSkipSpan witnessSrcColor span = List.replicate simdFastSkipPixels witnessSrcColor := by
  decide

def clampedSample (xs : List Nat) (idx : Int) : Nat :=
  match xs with
  | [] => 0
  | d :: _ =>
    if idx < 0 then d
    else if idx.toNat < xs.length then xs.getD idx.toNat d
    else xs.getD (xs.length - 1) d

def windowSumAux (xs : List Nat) (start : Int) : Nat → Nat
  | 0 => 0
  | count + 1 => clampedSample xs start + windowSumAux xs (start + 1) count

def boxBlurPass1D (radius : Nat) (xs : List Nat) : List Nat :=
  let width := 2 * radius + 1
  (List.range xs.length).map (fun (i : Nat) =>
    windowSumAux xs ((i : Int) - (radius : Int)) width / width)

def boxBlurSlidingAux (radius width : Nat) (xs : List Nat) (i : Nat) (acc : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let outVal := acc / width
    let dropIdx : Int := (i : Int) - (radius : Int)
    let addIdx : Int := (i : Int) + (radius : Int) + 1
    let nextAcc := acc - clampedSample xs dropIdx + clampedSample xs addIdx
    outVal :: boxBlurSlidingAux radius width xs (i + 1) nextAcc k

def boxBlurPass1DSliding (radius : Nat) (xs : List Nat) : List Nat :=
  let width := 2 * radius + 1
  let initAcc := windowSumAux xs (-(radius : Int)) width
  boxBlurSlidingAux radius width xs 0 initAcc xs.length

def boxBlurNPasses (radius : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | k + 1, xs => boxBlurNPasses radius k (boxBlurPass1D radius xs)

def boxBlur3Pass (radius : Nat) (xs : List Nat) : List Nat :=
  boxBlurNPasses radius boxBlurPasses xs

def transposeGrid (grid : List (List Nat)) : List (List Nat) :=
  match grid with
  | [] => []
  | r0 :: _ =>
    (List.range r0.length).map (fun c =>
      grid.map (fun row => row.getD c 0))

def boxBlurPass2D (radius : Nat) (grid : List (List Nat)) : List (List Nat) :=
  let hPass := grid.map (boxBlurPass1D radius)
  let tPass := transposeGrid hPass
  let vPass := tPass.map (boxBlurPass1D radius)
  transposeGrid vPass

def boxBlurNPasses2D (radius : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, grid => grid
  | k + 1, grid => boxBlurNPasses2D radius k (boxBlurPass2D radius grid)

def boxBlur3Pass2D (radius : Nat) (grid : List (List Nat)) : List (List Nat) :=
  boxBlurNPasses2D radius boxBlurPasses grid

def blurAvg3 (a b c : Nat) : Nat :=
  (a + b + c) / 3

theorem blurAvg3_le_255 (a b c : Nat) (ha : a ≤ 255) (hb : b ≤ 255) (hc : c ≤ 255) :
    blurAvg3 a b c ≤ 255 := by
  unfold blurAvg3
  omega

theorem blurAvg3_const (c : Nat) : blurAvg3 c c c = c := by
  unfold blurAvg3
  omega

private theorem getD_mem_of_lt (xs : List Nat) (i d : Nat) (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  induction xs generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hi
      have hk : k < tl.length := by omega
      exact List.mem_cons_of_mem hd (by simpa [List.getD_cons_succ] using ih k hk)

theorem clampedSample_le (xs : List Nat) (idx : Int) (c : Nat) (h : ∀ x ∈ xs, x ≤ c) :
    clampedSample xs idx ≤ c := by
  cases xs with
  | nil =>
    simp [clampedSample]
  | cons d tl =>
    unfold clampedSample
    dsimp only
    have hd : d ≤ c := h d (by simp)
    split
    · exact hd
    · split
      · rename_i hlt
        exact h _ (getD_mem_of_lt (d :: tl) idx.toNat d hlt)
      · have hlast : (d :: tl).length - 1 < (d :: tl).length := by
          simp
        exact h _ (getD_mem_of_lt (d :: tl) ((d :: tl).length - 1) d hlast)

theorem clampedSample_const (xs : List Nat) (idx : Int) (c : Nat)
    (hne : xs ≠ []) (h : ∀ x ∈ xs, x = c) :
    clampedSample xs idx = c := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons d tl =>
    unfold clampedSample
    dsimp only
    have hd : d = c := h d (by simp)
    split
    · exact hd
    · split
      · rename_i hlt
        exact h _ (getD_mem_of_lt (d :: tl) idx.toNat d hlt)
      · have hlast : (d :: tl).length - 1 < (d :: tl).length := by
          simp
        exact h _ (getD_mem_of_lt (d :: tl) ((d :: tl).length - 1) d hlast)

theorem windowSumAux_le (xs : List Nat) (start : Int) (count c : Nat)
    (h : ∀ x ∈ xs, x ≤ c) :
    windowSumAux xs start count ≤ count * c := by
  induction count generalizing start with
  | zero => simp [windowSumAux]
  | succ k ih =>
    simp only [windowSumAux]
    have h1 : clampedSample xs start ≤ c := clampedSample_le xs start c h
    have h2 : windowSumAux xs (start + 1) k ≤ k * c := ih (start + 1)
    have hrhs : (k + 1) * c = c + k * c := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hrhs]
    exact Nat.add_le_add h1 h2

theorem windowSumAux_const (xs : List Nat) (start : Int) (count c : Nat)
    (hne : xs ≠ []) (h : ∀ x ∈ xs, x = c) :
    windowSumAux xs start count = count * c := by
  induction count generalizing start with
  | zero => simp [windowSumAux]
  | succ k ih =>
    simp only [windowSumAux]
    have h1 : clampedSample xs start = c := clampedSample_const xs start c hne h
    have h2 : windowSumAux xs (start + 1) k = k * c := ih (start + 1)
    rw [h1, h2, Nat.succ_mul, Nat.add_comm]

theorem windowSumAux_shift_one (xs : List Nat) (start : Int) (count : Nat) (hpos : 0 < count) :
    windowSumAux xs (start + 1) count =
      windowSumAux xs start count - clampedSample xs start +
        clampedSample xs (start + count) := by
  cases count with
  | zero => omega
  | succ k =>
    have hsub : windowSumAux xs start (k + 1) - clampedSample xs start =
        windowSumAux xs (start + 1) k := by
      simp [windowSumAux]
    have hrec : ∀ (s : Int) (n : Nat),
        windowSumAux xs s (n + 1) =
          windowSumAux xs s n + clampedSample xs (s + (n : Int)) := by
      intro s n
      induction n generalizing s with
      | zero => simp [windowSumAux]
      | succ n' ihn =>
        have hstep := ihn (s + 1)
        have harg : s + 1 + (n' : Int) = s + ((n' + 1 : Nat) : Int) := by omega
        rw [harg] at hstep
        show clampedSample xs s + windowSumAux xs (s + 1) (n' + 1) =
          clampedSample xs s + windowSumAux xs (s + 1) n' + clampedSample xs (s + ((n' + 1 : Nat) : Int))
        rw [hstep, Nat.add_assoc]
    have htail := hrec (start + 1) k
    have harg2 : start + 1 + (k : Int) = start + ((k + 1 : Nat) : Int) := by omega
    rw [harg2] at htail
    rw [hsub, htail]

private theorem boxBlurSlidingAux_eq_map (radius : Nat) (xs : List Nat) (i k : Nat) :
    boxBlurSlidingAux radius (2 * radius + 1) xs i
        (windowSumAux xs ((i : Int) - (radius : Int)) (2 * radius + 1)) k =
      (List.range k).map (fun d =>
        windowSumAux xs (((i + d : Nat) : Int) - (radius : Int)) (2 * radius + 1) /
          (2 * radius + 1)) := by
  induction k generalizing i with
  | zero => simp [boxBlurSlidingAux]
  | succ m ih =>
    unfold boxBlurSlidingAux
    dsimp only
    have hshift := windowSumAux_shift_one xs ((i : Int) - (radius : Int)) (2 * radius + 1) (Nat.succ_pos _)
    have h1 : (i : Int) - (radius : Int) + 1 = ((i + 1 : Nat) : Int) - (radius : Int) := by omega
    have h2 : (i : Int) - (radius : Int) + ((2 * radius + 1 : Nat) : Int) =
        (i : Int) + (radius : Int) + 1 := by omega
    rw [h1, h2] at hshift
    rw [← hshift]
    rw [ih (i + 1)]
    have hrange : List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
      rw [List.range_succ_eq_map]
    rw [hrange]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro d _
    have hidx : i + 1 + d = i + d.succ := by omega
    simp [hidx]

theorem boxBlurPass1DSliding_eq (radius : Nat) (xs : List Nat) :
    boxBlurPass1DSliding radius xs = boxBlurPass1D radius xs := by
  unfold boxBlurPass1DSliding boxBlurPass1D
  have h0 : ((0 : Nat) : Int) - (radius : Int) = -(radius : Int) := by omega
  rw [← h0]
  rw [boxBlurSlidingAux_eq_map radius xs 0 xs.length]
  simp

theorem boxBlurPass1D_length (radius : Nat) (xs : List Nat) :
    (boxBlurPass1D radius xs).length = xs.length := by
  simp [boxBlurPass1D]

theorem boxBlurPass1D_le (radius : Nat) (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, x ≤ c) :
    ∀ y ∈ boxBlurPass1D radius xs, y ≤ c := by
  intro y hy
  simp only [boxBlurPass1D, List.mem_map, List.mem_range] at hy
  rcases hy with ⟨i, _, rfl⟩
  have hsum : windowSumAux xs ((i : Int) - (radius : Int)) (2 * radius + 1) ≤
      (2 * radius + 1) * c :=
    windowSumAux_le xs ((i : Int) - (radius : Int)) (2 * radius + 1) c h
  have hpos : 0 < 2 * radius + 1 := Nat.succ_pos (2 * radius)
  have hdiv : windowSumAux xs ((i : Int) - (radius : Int)) (2 * radius + 1) / (2 * radius + 1) ≤
      ((2 * radius + 1) * c) / (2 * radius + 1) :=
    Nat.div_le_div_right hsum
  rw [Nat.mul_div_cancel_left c hpos] at hdiv
  exact hdiv

theorem boxBlurPass1D_le_255 (radius : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ 255) :
    ∀ y ∈ boxBlurPass1D radius xs, y ≤ 255 :=
  boxBlurPass1D_le radius xs 255 h

theorem boxBlurPass1D_const_eq_replicate (radius : Nat) (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, x = c) :
    boxBlurPass1D radius xs = List.replicate xs.length c := by
  cases xs with
  | nil => simp [boxBlurPass1D]
  | cons d tl =>
    have hne : d :: tl ≠ [] := List.cons_ne_nil d tl
    have hpos : 0 < 2 * radius + 1 := Nat.succ_pos (2 * radius)
    apply List.ext_getElem
    · simp [boxBlurPass1D]
    · intro i hi1 hi2
      simp only [boxBlurPass1D, List.getElem_map, List.getElem_range, List.getElem_replicate]
      rw [windowSumAux_const (d :: tl) ((i : Int) - (radius : Int)) (2 * radius + 1) c hne h]
      exact Nat.mul_div_cancel_left c hpos

theorem boxBlurPass1D_const_fixed (radius : Nat) (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, x = c) :
    boxBlurPass1D radius xs = xs := by
  rw [boxBlurPass1D_const_eq_replicate radius xs c h]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_replicate]
    exact (h xs[i] (List.getElem_mem hi2)).symm

theorem transposeGrid_le (grid : List (List Nat)) (c : Nat)
    (h : ∀ row ∈ grid, ∀ x ∈ row, x ≤ c) :
    ∀ row ∈ transposeGrid grid, ∀ x ∈ row, x ≤ c := by
  cases grid with
  | nil =>
    intro row hrow
    simp [transposeGrid] at hrow
  | cons r0 rs =>
    intro row hrow x hx
    simp only [transposeGrid, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨col, _, rfl⟩
    simp only [List.mem_map] at hx
    rcases hx with ⟨srcRow, hsrc, rfl⟩
    by_cases hlt : col < srcRow.length
    · exact h srcRow hsrc _ (getD_mem_of_lt srcRow col 0 hlt)
    · have hget : srcRow.getD col 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget]
      exact Nat.zero_le c

theorem boxBlurPass2D_le_255 (radius : Nat) (grid : List (List Nat))
    (h : ∀ row ∈ grid, ∀ x ∈ row, x ≤ 255) :
    ∀ row ∈ boxBlurPass2D radius grid, ∀ x ∈ row, x ≤ 255 := by
  unfold boxBlurPass2D
  apply transposeGrid_le
  intro row hrow x hx
  simp only [List.mem_map] at hrow
  rcases hrow with ⟨tRow, htRow, rfl⟩
  apply boxBlurPass1D_le_255 radius tRow _ x hx
  apply transposeGrid_le (grid.map (boxBlurPass1D radius)) 255 _ tRow htRow
  · intro hRow hhRow y hy
    simp only [List.mem_map] at hhRow
    rcases hhRow with ⟨origRow, horig, rfl⟩
    exact boxBlurPass1D_le_255 radius origRow (h origRow horig) y hy

theorem boxBlur3Pass2D_le_255 (radius : Nat) (grid : List (List Nat))
    (h : ∀ row ∈ grid, ∀ x ∈ row, x ≤ 255) :
    ∀ row ∈ boxBlur3Pass2D radius grid, ∀ x ∈ row, x ≤ 255 := by
  unfold boxBlur3Pass2D boxBlurPasses boxBlurNPasses2D
  exact boxBlurPass2D_le_255 radius _ (boxBlurPass2D_le_255 radius _ (boxBlurPass2D_le_255 radius grid h))

theorem boxBlurNPasses_length (radius passes : Nat) (xs : List Nat) :
    (boxBlurNPasses radius passes xs).length = xs.length := by
  induction passes generalizing xs with
  | zero => rfl
  | succ k ih =>
    simp only [boxBlurNPasses]
    rw [ih, boxBlurPass1D_length]

theorem boxBlurNPasses_le_255 (radius passes : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ 255) :
    ∀ y ∈ boxBlurNPasses radius passes xs, y ≤ 255 := by
  induction passes generalizing xs with
  | zero => exact h
  | succ k ih =>
    simp only [boxBlurNPasses]
    exact ih (boxBlurPass1D radius xs) (boxBlurPass1D_le_255 radius xs h)

theorem boxBlurNPasses_const_fixed (radius passes : Nat) (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, x = c) :
    boxBlurNPasses radius passes xs = xs := by
  induction passes generalizing xs with
  | zero => rfl
  | succ k ih =>
    simp only [boxBlurNPasses]
    rw [boxBlurPass1D_const_fixed radius xs c h]
    exact ih xs h

theorem boxBlur3Pass_length (radius : Nat) (xs : List Nat) :
    (boxBlur3Pass radius xs).length = xs.length :=
  boxBlurNPasses_length radius boxBlurPasses xs

theorem boxBlur3Pass_le_255 (radius : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ 255) :
    ∀ y ∈ boxBlur3Pass radius xs, y ≤ 255 :=
  boxBlurNPasses_le_255 radius boxBlurPasses xs h

theorem boxBlur3Pass_const_fixed (radius : Nat) (xs : List Nat) (c : Nat)
    (h : ∀ x ∈ xs, x = c) :
    boxBlur3Pass radius xs = xs :=
  boxBlurNPasses_const_fixed radius boxBlurPasses xs c h

theorem boxBlur3Pass_replicate_fixed (radius n c : Nat) :
    boxBlur3Pass radius (List.replicate n c) = List.replicate n c := by
  apply boxBlur3Pass_const_fixed radius (List.replicate n c) c
  intro x hx
  exact List.eq_of_mem_replicate hx

theorem boxBlur3Pass2D_witness_solid :
    let g := List.replicate 4 (List.replicate 4 42)
    boxBlur3Pass2D 1 g = g := by
  decide

theorem boxBlurPass1D_radius1_interior (xs : List Nat) (i : Nat)
    (hlo : 1 ≤ i) (hhi : i + 1 < xs.length) :
    (boxBlurPass1D 1 xs).getD i 0 =
      blurAvg3 (xs.getD (i - 1) 0) (xs.getD i 0) (xs.getD (i + 1) 0) := by
  cases xs with
  | nil => simp at hhi
  | cons d tl =>
    have hi_len : i < (d :: tl).length := by omega
    have hprev_len : i - 1 < (d :: tl).length := by omega
    have hnext_len : i + 1 < (d :: tl).length := hhi
    have hc1 : clampedSample (d :: tl) ((i : Int) - 1) = (d :: tl).getD (i - 1) 0 := by
      unfold clampedSample
      dsimp only
      have hn : ¬ ((i : Int) - 1 < 0) := by omega
      have ht : ((i : Int) - 1).toNat = i - 1 := by omega
      have hlt : ((i : Int) - 1).toNat < (d :: tl).length := by omega
      rw [ite_eq_right hn, ite_eq_left hlt, ht]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprev_len]
    have hc2 : clampedSample (d :: tl) (((i : Int) - 1) + 1) = (d :: tl).getD i 0 := by
      unfold clampedSample
      dsimp only
      have hn : ¬ ((((i : Int) - 1) + 1) < 0) := by omega
      have ht : (((i : Int) - 1) + 1).toNat = i := by omega
      have hlt : (((i : Int) - 1) + 1).toNat < (d :: tl).length := by omega
      rw [ite_eq_right hn, ite_eq_left hlt, ht]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
    have hc3 : clampedSample (d :: tl) ((((i : Int) - 1) + 1) + 1) = (d :: tl).getD (i + 1) 0 := by
      unfold clampedSample
      dsimp only
      have hn : ¬ (((((i : Int) - 1) + 1) + 1) < 0) := by omega
      have ht : ((((i : Int) - 1) + 1) + 1).toNat = i + 1 := by omega
      have hlt : ((((i : Int) - 1) + 1) + 1).toNat < (d :: tl).length := by omega
      rw [ite_eq_right hn, ite_eq_left hlt, ht]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnext_len]
    have hmap_len : i < (boxBlurPass1D 1 (d :: tl)).length := by
      rw [boxBlurPass1D_length]
      exact hi_len
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmap_len, Option.getD_some]
    simp only [boxBlurPass1D, List.getElem_map, List.getElem_range]
    simp only [windowSumAux, Nat.add_zero, Int.ofNat_one]
    rw [hc1, hc2, hc3]
    simp only [blurAvg3, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hprev_len,
      List.getElem?_eq_getElem hi_len,
      List.getElem?_eq_getElem hnext_len,
      Option.getD_some]
    omega

theorem boxBlur3Pass_witness_impulse :
    boxBlur3Pass 1 [0, 0, 255, 0, 0] = [37, 56, 65, 56, 37] := by
  decide

theorem boxBlur3Pass_impulse_energy_drift :
    ([0, 0, 255, 0, 0] : List Nat).sum = 255 ∧
    (boxBlur3Pass 1 [0, 0, 255, 0, 0]).sum = 251 := by
  decide

structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  deriving Repr, DecidableEq

def inRect (r : Rect) (px py : Nat) : Bool :=
  decide (r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h)

def testFbRect : Rect :=
  { x := 0, y := 0, w := maxTestFbWidth, h := maxTestFbHeight }

def rectsDisjoint (a b : Rect) : Bool :=
  decide (a.x + a.w ≤ b.x ∨ b.x + b.w ≤ a.x ∨ a.y + a.h ≤ b.y ∨ b.y + b.h ≤ a.y)

abbrev PixelFn := Nat → Nat → Rgba

def blitClipped (fb : PixelFn) (dirty : Rect) (src : PixelFn) : PixelFn :=
  fun px py => if inRect dirty px py then src px py else fb px py

def blitClippedFb (fb : PixelFn) (dirty : Rect) (src : PixelFn) : PixelFn :=
  fun px py => if inRect testFbRect px py && inRect dirty px py then src px py else fb px py

theorem inRect_empty_width (x y h px py : Nat) :
    inRect { x := x, y := y, w := 0, h := h } px py = false := by
  unfold inRect
  simp only [Nat.add_zero, decide_eq_false_iff_not]
  omega

theorem inRect_empty_height (x y w px py : Nat) :
    inRect { x := x, y := y, w := w, h := 0 } px py = false := by
  unfold inRect
  simp only [Nat.add_zero, decide_eq_false_iff_not]
  omega

theorem blitClipped_outside_unchanged (fb : PixelFn) (dirty : Rect) (src : PixelFn)
    (px py : Nat) (hout : inRect dirty px py = false) :
    blitClipped fb dirty src px py = fb px py := by
  simp [blitClipped, hout]

theorem blitClipped_inside_writes_src (fb : PixelFn) (dirty : Rect) (src : PixelFn)
    (px py : Nat) (hin : inRect dirty px py = true) :
    blitClipped fb dirty src px py = src px py := by
  simp [blitClipped, hin]

theorem blitClipped_idempotent (fb : PixelFn) (dirty : Rect) (src : PixelFn) (px py : Nat) :
    blitClipped (blitClipped fb dirty src) dirty src px py = blitClipped fb dirty src px py := by
  unfold blitClipped
  cases inRect dirty px py <;> rfl

theorem blitClippedFb_outside_fb_unchanged (fb : PixelFn) (dirty : Rect) (src : PixelFn)
    (px py : Nat) (hout : px ≥ maxTestFbWidth ∨ py ≥ maxTestFbHeight) :
    blitClippedFb fb dirty src px py = fb px py := by
  unfold blitClippedFb
  have hfb : inRect testFbRect px py = false := by
    unfold inRect testFbRect
    simp only [decide_eq_false_iff_not]
    omega
  simp [hfb]

theorem blitClipped_disjoint_comm (fb src1 src2 : PixelFn) (r1 r2 : Rect)
    (hdisj : rectsDisjoint r1 r2 = true) (px py : Nat) :
    blitClipped (blitClipped fb r1 src1) r2 src2 px py =
      blitClipped (blitClipped fb r2 src2) r1 src1 px py := by
  unfold rectsDisjoint at hdisj
  simp only [decide_eq_true_eq] at hdisj
  unfold blitClipped
  by_cases h1 : inRect r1 px py = true
  · have h2 : inRect r2 px py = false := by
      unfold inRect at h1 ⊢
      simp only [decide_eq_true_eq] at h1
      simp only [decide_eq_false_iff_not]
      omega
    simp [h1, h2]
  · have h1f : inRect r1 px py = false := by
      cases hx : inRect r1 px py <;> simp_all
    by_cases h2 : inRect r2 px py = true
    · simp [h1f, h2]
    · have h2f : inRect r2 px py = false := by
        cases hx : inRect r2 px py <;> simp_all
      simp [h1f, h2f]

structure SurfaceLayout where
  width : Nat
  height : Nat
  stride : Nat
  z : Nat
  isOpaque : Bool
  isTrustedSystem : Bool
  deriving Repr, DecidableEq

def acceptLayerZ (isTrustedSystem : Bool) (z : Nat) : Bool :=
  if isTrustedSystem then decide (z ≤ zHardwareOverlay) else decide (z < zSplitDivider)

def surfInBounds (surf : SurfaceLayout) : Bool :=
  decide (surf.width ≤ maxTestFbWidth ∧ surf.height ≤ maxTestFbHeight)

def canDirectZeroCopy (surf : SurfaceLayout) : Bool :=
  surf.isOpaque && decide (surf.stride ≥ surf.width * 4) &&
  acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf

def renderBlitComposite (fb src : PixelFn) (surf : SurfaceLayout) : PixelFn :=
  let fullRect : Rect := { x := 0, y := 0, w := surf.width, h := surf.height }
  if acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf then
    fun px py =>
      if inRect fullRect px py then
        let s := src px py
        let ea := if surf.isOpaque then alphaOpaque else s.a
        blendPixelSrcOverOpaqueAlpha s (fb px py) ea
      else
        fb px py
  else
    fb

def renderDirectZeroCopy (fb src : PixelFn) (surf : SurfaceLayout) : PixelFn :=
  let fullRect : Rect := { x := 0, y := 0, w := surf.width, h := surf.height }
  if canDirectZeroCopy surf then
    blitClipped fb fullRect src
  else
    renderBlitComposite fb src surf

theorem directZeroCopy_eq_blitComposite (fb src : PixelFn) (surf : SurfaceLayout)
    (hopaque : surf.isOpaque = true) (hstride : surf.stride ≥ surf.width * 4)
    (hvalid : ∀ px py, validRgba (src px py))
    (hsrcOpaque : ∀ px py, (src px py).a = alphaOpaque)
    (px py : Nat) :
    renderDirectZeroCopy fb src surf px py = renderBlitComposite fb src surf px py := by
  unfold renderDirectZeroCopy renderBlitComposite canDirectZeroCopy blitClipped
  rw [hopaque]
  simp only [Bool.true_and, hstride, decide_true]
  by_cases hok : (acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf) = true
  · simp only [hok, ↓reduceIte]
    split
    · exact (blendPixel_opaque_src_of_opaque_alpha (src px py) (fb px py) (hvalid px py) (hsrcOpaque px py)).symm
    · rfl
  · have hf : (acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf) = false := by
      cases hx : acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf <;> simp_all
    simp [hf]

theorem untrusted_app_z_ge_split_rejected (z : Nat) (hz : z ≥ zSplitDivider) :
    acceptLayerZ false z = false := by
  unfold acceptLayerZ
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
  omega

theorem renderDirectZeroCopy_rejects_untrusted_z (fb src : PixelFn) (surf : SurfaceLayout)
    (huntrust : surf.isTrustedSystem = false) (hz : surf.z ≥ zSplitDivider) (px py : Nat) :
    renderDirectZeroCopy fb src surf px py = fb px py := by
  have hacc : acceptLayerZ surf.isTrustedSystem surf.z = false := by
    rw [huntrust]
    exact untrusted_app_z_ge_split_rejected surf.z hz
  simp [renderDirectZeroCopy, renderBlitComposite, canDirectZeroCopy, hacc]

theorem renderBlitComposite_rejects_untrusted_z (fb src : PixelFn) (surf : SurfaceLayout)
    (huntrust : surf.isTrustedSystem = false) (hz : surf.z ≥ zSplitDivider) (px py : Nat) :
    renderBlitComposite fb src surf px py = fb px py := by
  have hacc : acceptLayerZ surf.isTrustedSystem surf.z = false := by
    rw [huntrust]
    exact untrusted_app_z_ge_split_rejected surf.z hz
  simp [renderBlitComposite, hacc]

theorem renderBlitComposite_rejects_oob (fb src : PixelFn) (surf : SurfaceLayout)
    (hoob : surf.width > maxTestFbWidth ∨ surf.height > maxTestFbHeight) (px py : Nat) :
    renderBlitComposite fb src surf px py = fb px py := by
  have hnb : surfInBounds surf = false := by
    unfold surfInBounds
    simp only [decide_eq_false_iff_not]
    omega
  simp [renderBlitComposite, hnb]

theorem renderBlitComposite_respects_transparent_src_alpha (fb src : PixelFn) (surf : SurfaceLayout)
    (hnop : surf.isOpaque = false) (px py : Nat)
    (hsrcA : (src px py).a = alphaTransparent) (hdst : validRgba (fb px py)) :
    renderBlitComposite fb src surf px py = fb px py := by
  unfold renderBlitComposite
  by_cases hok : (acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf) = true
  · simp only [hok, ↓reduceIte]
    by_cases hin : inRect { x := 0, y := 0, w := surf.width, h := surf.height } px py = true
    · simp only [hin, ↓reduceIte, hnop, Bool.false_eq_true, hsrcA]
      exact blendPixel_transparent_id (src px py) (fb px py) hdst
    · have hinf : inRect { x := 0, y := 0, w := surf.width, h := surf.height } px py = false := by
        cases hx : inRect { x := 0, y := 0, w := surf.width, h := surf.height } px py <;> simp_all
      simp [hinf]
  · have hokf : (acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf) = false := by
      cases hx : acceptLayerZ surf.isTrustedSystem surf.z && surfInBounds surf <;> simp_all
    simp [hokf]

theorem canDirectZeroCopy_accepts_padded_stride :
    canDirectZeroCopy { width := 16, height := 16, stride := 128, z := 100, isOpaque := true, isTrustedSystem := false } = true := by
  decide

def layerPriority (isTrustedSystem : Bool) (z : Nat) : Nat :=
  if isTrustedSystem && z == zHardwareOverlay then 3
  else if isTrustedSystem && z == zSystemHud then 2
  else if z == zSplitDivider then 1
  else 0

theorem layerPriority_strict_order :
    layerPriority true zHardwareOverlay > layerPriority true zSystemHud ∧
    layerPriority true zSystemHud > layerPriority true zSplitDivider ∧
    layerPriority true zSplitDivider > layerPriority false 200 := by
  decide

def renderWithPrivacyCapsule (appBuf : PixelFn) (capsuleRect : Rect)
    (capsuleColor : Rgba) (privacyActive : Bool) : PixelFn :=
  fun px py => if privacyActive && inRect capsuleRect px py then capsuleColor else appBuf px py

def renderWithPrivacyCapsuleZ (appBuf : PixelFn) (appZ : Nat) (capsuleRect : Rect)
    (capsuleColor : Rgba) (privacyActive : Bool) : Option PixelFn :=
  if acceptLayerZ false appZ && validRgbaBool capsuleColor && capsuleColor.a == alphaOpaque then
    some (renderWithPrivacyCapsule appBuf capsuleRect capsuleColor privacyActive)
  else
    none

theorem privacyCapsule_active_no_bleed (appBuf : PixelFn) (capsuleRect : Rect)
    (capsuleColor : Rgba) (px py : Nat) (hin : inRect capsuleRect px py = true) :
    renderWithPrivacyCapsule appBuf capsuleRect capsuleColor true px py = capsuleColor := by
  simp [renderWithPrivacyCapsule, hin]

theorem privacyCapsule_inactive_preserves_app (appBuf : PixelFn) (capsuleRect : Rect)
    (capsuleColor : Rgba) (px py : Nat) :
    renderWithPrivacyCapsule appBuf capsuleRect capsuleColor false px py = appBuf px py := by
  simp [renderWithPrivacyCapsule]

theorem privacyCapsule_outside_preserves_app (appBuf : PixelFn) (capsuleRect : Rect)
    (capsuleColor : Rgba) (privacyActive : Bool) (px py : Nat)
    (hout : inRect capsuleRect px py = false) :
    renderWithPrivacyCapsule appBuf capsuleRect capsuleColor privacyActive px py = appBuf px py := by
  simp [renderWithPrivacyCapsule, hout]

theorem privacyCapsule_non_interference (appBuf1 appBuf2 : PixelFn) (capsuleRect : Rect)
    (capsuleColor : Rgba) (px py : Nat) (hin : inRect capsuleRect px py = true) :
    renderWithPrivacyCapsule appBuf1 capsuleRect capsuleColor true px py =
      renderWithPrivacyCapsule appBuf2 capsuleRect capsuleColor true px py := by
  rw [privacyCapsule_active_no_bleed appBuf1 capsuleRect capsuleColor px py hin]
  rw [privacyCapsule_active_no_bleed appBuf2 capsuleRect capsuleColor px py hin]

theorem untrusted_app_cannot_reach_system_hud :
    acceptLayerZ false zSystemHud = false :=
  untrusted_app_z_ge_split_rejected zSystemHud (by decide)

theorem untrusted_app_cannot_reach_hardware_overlay :
    acceptLayerZ false zHardwareOverlay = false :=
  untrusted_app_z_ge_split_rejected zHardwareOverlay (by decide)

theorem system_layers_accepted :
    acceptLayerZ true zSystemHud = true ∧ acceptLayerZ true zHardwareOverlay = true := by
  decide

theorem privacyCapsuleZ_rejects_elevated_app (appBuf : PixelFn) (appZ : Nat)
    (capsuleRect : Rect) (capsuleColor : Rgba) (privacyActive : Bool)
    (hz : appZ ≥ zSplitDivider) :
    renderWithPrivacyCapsuleZ appBuf appZ capsuleRect capsuleColor privacyActive = none := by
  unfold renderWithPrivacyCapsuleZ
  rw [untrusted_app_z_ge_split_rejected appZ hz]
  simp

theorem privacyCapsuleZ_rejects_non_opaque_capsule (appBuf : PixelFn) (appZ : Nat)
    (capsuleRect : Rect) (capsuleColor : Rgba) (privacyActive : Bool)
    (ha : capsuleColor.a ≠ alphaOpaque) :
    renderWithPrivacyCapsuleZ appBuf appZ capsuleRect capsuleColor privacyActive = none := by
  unfold renderWithPrivacyCapsuleZ
  simp [ha]

theorem privacyCapsuleZ_active_no_bleed (appBuf : PixelFn) (appZ : Nat)
    (capsuleRect : Rect) (capsuleColor : Rgba) (out : PixelFn)
    (hok : renderWithPrivacyCapsuleZ appBuf appZ capsuleRect capsuleColor true = some out)
    (px py : Nat) (hin : inRect capsuleRect px py = true) :
    out px py = capsuleColor := by
  unfold renderWithPrivacyCapsuleZ at hok
  split at hok
  · cases hok
    exact privacyCapsule_active_no_bleed appBuf capsuleRect capsuleColor px py hin
  · cases hok

def isValidPngMagic (hi lo : Nat) : Bool :=
  (hi == pngMagicHi) && (lo == pngMagicLo)

def isValidPngHeader (hi lo w h bitDepth colorType : Nat) : Bool :=
  isValidPngMagic hi lo &&
  decide (0 < w ∧ w ≤ maxTestFbWidth ∧ 0 < h ∧ h ≤ maxTestFbHeight) &&
  bitDepth == 8 && colorType == 6

theorem png_magic_witness_valid :
    isValidPngMagic 0x89504E47 0x0D0A1A0A = true ∧
      isValidPngMagic 0x89504E48 0x0D0A1A0A = false := by
  decide

theorem png_header_witness_valid :
    isValidPngHeader 0x89504E47 0x0D0A1A0A 64 64 8 6 = true ∧
    isValidPngHeader 0x89504E47 0x0D0A1A0A 256 64 8 6 = false ∧
    isValidPngHeader 0x89504E47 0x0D0A1A0A 64 64 4 6 = false := by
  decide

theorem privacyCapsule_witness_no_bleed :
    let capsule : Rect := { x := 48, y := 4, w := 32, h := 12 }
    let secretApp : PixelFn := fun _ _ => { r := 255, g := 0, b := 0, a := 255 }
    let capsuleDot : Rgba := { r := 0, g := 220, b := 90, a := 255 }
    renderWithPrivacyCapsule secretApp capsule capsuleDot true 60 8 = capsuleDot ∧
      renderWithPrivacyCapsule secretApp capsule capsuleDot true 10 8 = secretApp 10 8 := by
  decide

end BraceUiTest
