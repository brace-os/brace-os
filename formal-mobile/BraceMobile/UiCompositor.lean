set_option autoImplicit false

namespace BraceMobile

def drmFormatXrgb8888 : BitVec 32 := 0x34325258#32
def drmFormatArgb8888 : BitVec 32 := 0x34325241#32
def maxSurfaceDim : BitVec 32 := 8192#32
def maxBufferBytes : BitVec 64 := 0xFFFFFFFF#64
def ringCapacity : Nat := 64
def ringMask : BitVec 64 := 63#64
def wlHeaderBytes : Nat := 8

structure DamageRect where
  x : BitVec 32
  y : BitVec 32
  w : BitVec 32
  h : BitVec 32
  deriving DecidableEq, Repr

structure FrameCommit where
  surfaceId : BitVec 32
  backingObjId : BitVec 64
  dmaSlot : BitVec 32
  width : BitVec 32
  height : BitVec 32
  strideBytes : BitVec 32
  bufSizeBytes : BitVec 64
  format : BitVec 32
  damage : DamageRect
  acquireFenceSeq : BitVec 64
  isOpaque : Bool
  deriving DecidableEq, Repr

inductive UiProtoError where
  | zeroDimension
  | dimensionTooLarge
  | unsupportedFormat
  | badStride
  | bufferTooSmall
  | damageOutOfBounds
  | ringFull
  | invalidHandle
  deriving DecidableEq, Repr

inductive WlWireError where
  | truncatedHeader
  | sizeTooSmall
  | unalignedSize
  | truncatedPayload
  | invalidPoolBounds
  | bufferTooSmall
  deriving DecidableEq, Repr

structure WlHeader where
  objectId : BitVec 32
  sizeBytes : BitVec 16
  opcode : BitVec 16
  deriving DecidableEq, Repr

inductive ScanoutMode where
  | directZeroCopy (surfaceId : BitVec 32)
  | blitComposite (dirtyCount : Nat)
  | idleNoDamage
  deriving DecidableEq, Repr

structure SurfaceState where
  active : Bool
  surfaceId : BitVec 32
  domainId : BitVec 32
  x : BitVec 32
  y : BitVec 32
  width : BitVec 32
  height : BitVec 32
  strideBytes : BitVec 32
  format : BitVec 32
  isOpaque : Bool
  zOrder : BitVec 32
  backingObjId : BitVec 64
  dirty : Bool
  deriving DecidableEq, Repr

structure TouchPoint where
  xPx : BitVec 32
  yPx : BitVec 32
  deriving DecidableEq, Repr

structure ClipResult where
  startDx : BitVec 32
  startDy : BitVec 32
  copyW : BitVec 32
  copyH : BitVec 32
  deriving DecidableEq, Repr

structure NativeUiRing where
  headProd : BitVec 64
  tailCons : BitVec 64
  consArmed : Bool
  entries : Nat -> FrameCommit

structure TwoThreadSbExec where
  prodHasDmbIsh : Bool
  consHasDmbIsh : Bool
  prodSeesArmed : Bool
  consSeesPublished : Bool
  deriving DecidableEq, Repr

def sbModelValid (e : TwoThreadSbExec) : Prop :=
  e.prodHasDmbIsh = true -> e.consHasDmbIsh = true ->
    e.prodSeesArmed = true ∨ e.consSeesPublished = true

def lostWakeup (e : TwoThreadSbExec) : Bool :=
  !e.prodSeesArmed && !e.consSeesPublished

def hasBackingActive (s : SurfaceState) : Bool :=
  s.active && s.backingObjId != 0#64

def isSupportedFormat (fmt : BitVec 32) : Bool :=
  fmt == drmFormatXrgb8888 || fmt == drmFormatArgb8888

def validateDamage (width height : BitVec 32) (rect : DamageRect) : Except UiProtoError Unit :=
  if rect.w == 0#32 || rect.h == 0#32 then
    Except.error UiProtoError.zeroDimension
  else if rect.w > maxSurfaceDim || rect.h > maxSurfaceDim then
    Except.error UiProtoError.dimensionTooLarge
  else if rect.x > width || rect.w > width - rect.x then
    Except.error UiProtoError.damageOutOfBounds
  else if rect.y > height || rect.h > height - rect.y then
    Except.error UiProtoError.damageOutOfBounds
  else
    Except.ok ()

def naiveDamageBoundCheck (x rw w : BitVec 32) : Bool :=
  x + rw <= w

def validateFrameCommit (commit : FrameCommit) : Except UiProtoError Unit :=
  if commit.backingObjId == 0#64 || commit.surfaceId == 0#32 then
    Except.error UiProtoError.invalidHandle
  else if !isSupportedFormat commit.format then
    Except.error UiProtoError.unsupportedFormat
  else if commit.format == drmFormatXrgb8888 && !commit.isOpaque then
    Except.error UiProtoError.unsupportedFormat
  else if commit.width == 0#32 || commit.height == 0#32 then
    Except.error UiProtoError.zeroDimension
  else if commit.width > maxSurfaceDim || commit.height > maxSurfaceDim then
    Except.error UiProtoError.dimensionTooLarge
  else
    let minStride := commit.width * 4#32
    if commit.strideBytes < minStride || (commit.strideBytes &&& 3#32) != 0#32 then
      Except.error UiProtoError.badStride
    else
      let h64 : BitVec 64 := commit.height.zeroExtend 64
      let s64 : BitVec 64 := commit.strideBytes.zeroExtend 64
      if h64 > maxBufferBytes / s64 || h64 > commit.bufSizeBytes / s64 then
        Except.error UiProtoError.bufferTooSmall
      else
        validateDamage commit.width commit.height commit.damage

def ringUsed (r : NativeUiRing) : Nat :=
  (r.headProd - r.tailCons).toNat

def ringSlot (idx : BitVec 64) : Nat :=
  (idx &&& ringMask).toNat

def ringInv (r : NativeUiRing) : Prop :=
  ringUsed r <= ringCapacity ∧
  ∀ k : Nat, k < ringUsed r ->
    validateFrameCommit (r.entries (ringSlot (r.tailCons + BitVec.ofNat 64 k))) = Except.ok ()

def writeSlot (entries : Nat -> FrameCommit) (slot : Nat) (val : FrameCommit) : Nat -> FrameCommit :=
  fun i => if i == slot then val else entries i

def ringInit (empty : FrameCommit) : NativeUiRing :=
  { headProd := 0#64
    tailCons := 0#64
    consArmed := false
    entries := fun _ => empty }

def pushCommit (r : NativeUiRing) (commit : FrameCommit) : Except UiProtoError (NativeUiRing × Bool) :=
  match validateFrameCommit commit with
  | Except.error err => Except.error err
  | Except.ok () =>
    if ringUsed r >= ringCapacity then
      Except.error UiProtoError.ringFull
    else
      let slot := ringSlot r.headProd
      let r' : NativeUiRing :=
        { headProd := r.headProd + 1#64
          tailCons := r.tailCons
          consArmed := r.consArmed
          entries := writeSlot r.entries slot commit }
      Except.ok (r', r.consArmed)

def popCommit (r : NativeUiRing) : Option (FrameCommit × NativeUiRing) :=
  if r.headProd == r.tailCons then
    none
  else
    let slot := ringSlot r.tailCons
    let item := r.entries slot
    let r' : NativeUiRing :=
      { headProd := r.headProd
        tailCons := r.tailCons + 1#64
        consArmed := r.consArmed
        entries := r.entries }
    some (item, r')

private theorem bv64_sub_toNat_of_le (a b : BitVec 64) (h : b.toNat <= a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub]
  omega

private theorem bv32_sub_toNat_of_le (a b : BitVec 32) (h : b.toNat <= a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub]
  omega

private theorem bv32_add_toNat_of_lt (a b : BitVec 32) (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  omega

private theorem bv64_sub_add_one (a b : BitVec 64) (h : (a - b).toNat < 2 ^ 64 - 1) :
    ((a + 1#64) - b).toNat = (a - b).toNat + 1 := by
  have h1 : (a + 1#64) - b = (a - b) + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    have hb := b.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h1, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem bv64_sub_sub_one (a b : BitVec 64) (h : (a - b).toNat > 0) :
    (a - (b + 1#64)).toNat = (a - b).toNat - 1 := by
  have h1 : a - (b + 1#64) = (a - b) - 1#64 := by
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    have hb := b.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h1, BitVec.toNat_sub]
  have hd := (a - b).isLt
  simp only [BitVec.toNat_ofNat]
  omega

private theorem bv64_add_ofNat_eq_head (head tail : BitVec 64) (k : Nat)
    (hk : k = (head - tail).toNat) :
    tail + BitVec.ofNat 64 k = head := by
  apply BitVec.eq_of_toNat_eq
  have hh := head.isLt
  have ht := tail.isLt
  rw [hk, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

private theorem ringSlot_add_ofNat_ne_head (head tail : BitVec 64) (k : Nat)
    (hUsed : (head - tail).toNat < ringCapacity) (hk : k < (head - tail).toNat) :
    ringSlot (tail + BitVec.ofNat 64 k) ≠ ringSlot head := by
  intro heq
  unfold ringSlot ringMask at heq
  unfold ringCapacity at hUsed
  have hmod : ∀ x : BitVec 64, (x &&& 63#64).toNat = x.toNat % 64 := by
    intro x
    rw [BitVec.toNat_and]
    have h63 : (63#64).toNat = 63 := rfl
    rw [h63]
    have hm := Nat.and_two_pow_sub_one_eq_mod x.toNat 6
    simpa using hm
  rw [hmod, hmod] at heq
  have hh := head.isLt
  have ht := tail.isLt
  have hsub := BitVec.toNat_sub head tail
  have hadd := BitVec.toNat_add tail (BitVec.ofNat 64 k)
  rw [BitVec.toNat_ofNat] at hadd
  omega

private theorem bv64_tail_add_one_shift (tail : BitVec 64) (k : Nat) :
    (tail + 1#64) + BitVec.ofNat 64 k = tail + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have ht := tail.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ringSlot_lt_capacity (idx : BitVec 64) : ringSlot idx < ringCapacity := by
  unfold ringSlot ringMask ringCapacity
  rw [BitVec.toNat_and]
  have h := Nat.and_le_right (n := idx.toNat) (m := (63#64).toNat)
  have hm : (63#64).toNat = 63 := by rfl
  omega

theorem ringInit_inv (empty : FrameCommit) : ringInv (ringInit empty) := by
  unfold ringInv ringUsed ringInit
  refine ⟨by simp, ?_⟩
  intro k hk
  simp at hk

theorem ringUsed_push (r : NativeUiRing) (hUsed : ringUsed r < ringCapacity) :
    ((r.headProd + 1#64) - r.tailCons).toNat = ringUsed r + 1 := by
  unfold ringUsed at hUsed ⊢
  unfold ringCapacity at hUsed
  exact bv64_sub_add_one r.headProd r.tailCons (by omega)

theorem pushCommit_preserves_inv (r r' : NativeUiRing) (c : FrameCommit) (armed : Bool)
    (hInv : ringInv r) (hOk : pushCommit r c = Except.ok (r', armed)) :
    ringInv r' := by
  rcases hInv with ⟨hCap, hValidSlots⟩
  unfold pushCommit at hOk
  cases hv : validateFrameCommit c with
  | error e =>
    simp [hv] at hOk
  | ok u =>
    cases u
    simp [hv] at hOk
    by_cases hFull : ringUsed r >= ringCapacity
    · simp [hFull] at hOk
    · simp [hFull] at hOk
      rcases hOk with ⟨hr', _⟩
      subst hr'
      have hlt : ringUsed r < ringCapacity := by omega
      have hlt' : (r.headProd - r.tailCons).toNat < ringCapacity := hlt
      have hstep := ringUsed_push r hlt
      refine ⟨?_, ?_⟩
      · unfold ringUsed at hstep ⊢
        dsimp only
        omega
      · intro k hk
        unfold ringUsed at hstep hk
        dsimp only at hk ⊢
        by_cases hEq : k = (r.headProd - r.tailCons).toNat
        · have hIdx := bv64_add_ofNat_eq_head r.headProd r.tailCons k hEq
          rw [hIdx]
          unfold writeSlot
          simp [hv]
        · have hKlt : k < (r.headProd - r.tailCons).toNat := by omega
          have hSlotNe := ringSlot_add_ofNat_ne_head r.headProd r.tailCons k hlt' hKlt
          unfold writeSlot
          simp [hSlotNe]
          exact hValidSlots k hKlt

theorem pushCommit_valid_commit (r r' : NativeUiRing) (c : FrameCommit) (armed : Bool)
    (hOk : pushCommit r c = Except.ok (r', armed)) :
    validateFrameCommit c = Except.ok () := by
  unfold pushCommit at hOk
  cases hv : validateFrameCommit c with
  | error e => simp [hv] at hOk
  | ok u => cases u; rfl

theorem pushCommit_rejects_full (r : NativeUiRing) (c : FrameCommit)
    (hVal : validateFrameCommit c = Except.ok ()) (hFull : ringUsed r = ringCapacity) :
    pushCommit r c = Except.error UiProtoError.ringFull := by
  unfold pushCommit
  simp [hVal, hFull]

theorem pushCommit_increments_used (r r' : NativeUiRing) (c : FrameCommit) (armed : Bool)
    (hOk : pushCommit r c = Except.ok (r', armed)) :
    ringUsed r' = ringUsed r + 1 := by
  unfold pushCommit at hOk
  cases hv : validateFrameCommit c with
  | error e => simp [hv] at hOk
  | ok u =>
    simp [hv] at hOk
    by_cases hFull : ringUsed r >= ringCapacity
    · simp [hFull] at hOk
    · simp [hFull] at hOk
      rcases hOk with ⟨hr', _⟩
      subst hr'
      unfold ringUsed
      exact ringUsed_push r (by omega)

theorem ringUsed_pop (r : NativeUiRing) (hNonEmpty : r.headProd ≠ r.tailCons) :
    (r.headProd - (r.tailCons + 1#64)).toNat = ringUsed r - 1 := by
  unfold ringUsed
  have hPos : (r.headProd - r.tailCons).toNat > 0 := by
    cases Nat.eq_zero_or_pos (r.headProd - r.tailCons).toNat with
    | inl hz =>
      have hEqSub : r.headProd - r.tailCons = 0#64 := BitVec.eq_of_toNat_eq hz
      have hEq : r.headProd = r.tailCons := by
        have ha := r.headProd.isLt
        have hb := r.tailCons.isLt
        have hSub := congrArg BitVec.toNat hEqSub
        rw [BitVec.toNat_sub] at hSub
        simp only [BitVec.toNat_ofNat] at hSub
        apply BitVec.eq_of_toNat_eq
        omega
      exact absurd hEq hNonEmpty
    | inr hp => exact hp
  exact bv64_sub_sub_one r.headProd r.tailCons hPos

theorem popCommit_preserves_inv (r r' : NativeUiRing) (c : FrameCommit)
    (hInv : ringInv r) (hOk : popCommit r = some (c, r')) :
    ringInv r' := by
  rcases hInv with ⟨hCap, hValidSlots⟩
  unfold popCommit at hOk
  by_cases hEq : r.headProd == r.tailCons
  · simp [hEq] at hOk
  · simp [hEq] at hOk
    rcases hOk with ⟨_, hr'⟩
    subst hr'
    have hNe : r.headProd ≠ r.tailCons := by
      intro heq
      apply hEq
      exact beq_iff_eq.mpr heq
    have hstep := ringUsed_pop r hNe
    refine ⟨?_, ?_⟩
    · unfold ringUsed at hCap hstep ⊢
      dsimp only
      omega
    · intro k hk
      unfold ringUsed at hstep hk
      dsimp only at hk ⊢
      rw [bv64_tail_add_one_shift]
      have hk' : k + 1 < ringUsed r := by
        unfold ringUsed
        omega
      exact hValidSlots (k + 1) hk'

theorem popCommit_returns_valid_commit (r r' : NativeUiRing) (c : FrameCommit)
    (hInv : ringInv r) (hOk : popCommit r = some (c, r')) :
    validateFrameCommit c = Except.ok () := by
  rcases hInv with ⟨_, hValidSlots⟩
  unfold popCommit at hOk
  by_cases hEq : r.headProd == r.tailCons
  · simp [hEq] at hOk
  · simp [hEq] at hOk
    rcases hOk with ⟨hc, _⟩
    subst hc
    have hNe : r.headProd ≠ r.tailCons := by
      intro heq
      apply hEq
      exact beq_iff_eq.mpr heq
    have hPos : 0 < ringUsed r := by
      unfold ringUsed
      cases Nat.eq_zero_or_pos (r.headProd - r.tailCons).toNat with
      | inl hz =>
        exfalso
        apply hNe
        have ha := r.headProd.isLt
        have hb := r.tailCons.isLt
        rw [BitVec.toNat_sub] at hz
        apply BitVec.eq_of_toNat_eq
        omega
      | inr hp => exact hp
    have h0 := hValidSlots 0 hPos
    have hZero : r.tailCons + BitVec.ofNat 64 0 = r.tailCons := by simp
    rw [hZero] at h0
    exact h0

theorem popCommit_empty_none (r : NativeUiRing) (hEq : r.headProd = r.tailCons) :
    popCommit r = none := by
  unfold popCommit
  simp [hEq]

theorem writeSlot_preserves_other_slots (entries : Nat -> FrameCommit) (slot other : Nat)
    (val : FrameCommit) (hNe : other ≠ slot) :
    writeSlot entries slot val other = entries other := by
  unfold writeSlot
  simp [hNe]

theorem pushCommit_preserves_other_slots (r r' : NativeUiRing) (c : FrameCommit) (armed : Bool)
    (other : Nat) (hOk : pushCommit r c = Except.ok (r', armed))
    (hNe : other ≠ ringSlot r.headProd) :
    r'.entries other = r.entries other := by
  unfold pushCommit at hOk
  cases hv : validateFrameCommit c with
  | error e => simp [hv] at hOk
  | ok u =>
    simp [hv] at hOk
    by_cases hFull : ringUsed r >= ringCapacity
    · simp [hFull] at hOk
    · simp [hFull] at hOk
      rcases hOk with ⟨hr', _⟩
      subst hr'
      exact writeSlot_preserves_other_slots r.entries (ringSlot r.headProd) other c hNe

theorem push_pop_single_roundtrip (empty c : FrameCommit)
    (hVal : validateFrameCommit c = Except.ok ()) :
    ∃ r1 armed r2,
      pushCommit (ringInit empty) c = Except.ok (r1, armed) ∧
      popCommit r1 = some (c, r2) ∧
      r2.headProd = r2.tailCons := by
  let r0 := ringInit empty
  refine ⟨{ headProd := 1#64, tailCons := 0#64, consArmed := false, entries := writeSlot r0.entries (ringSlot 0#64) c }, false,
          { headProd := 1#64, tailCons := 1#64, consArmed := false, entries := writeSlot r0.entries (ringSlot 0#64) c }, ?_, ?_, rfl⟩
  · unfold pushCommit
    simp [hVal, r0, ringInit, ringUsed, ringCapacity]
  · unfold popCommit
    simp [writeSlot]

theorem push_pop_wraparound_roundtrip (idx : BitVec 64) (empty c : FrameCommit)
    (hVal : validateFrameCommit c = Except.ok ()) :
    let r0 : NativeUiRing := { headProd := idx, tailCons := idx, consArmed := true, entries := fun _ => empty }
    ∃ r1 armed r2,
      pushCommit r0 c = Except.ok (r1, armed) ∧
      popCommit r1 = some (c, r2) ∧
      r2.headProd = r2.tailCons := by
  intro r0
  have hUsed0 : ringUsed r0 = 0 := by
    unfold ringUsed r0
    simp
  have hNotFull : ¬ (ringUsed r0 >= ringCapacity) := by
    unfold ringCapacity
    omega
  have hNe : idx + 1#64 ≠ idx := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    have hi := idx.isLt
    rw [BitVec.toNat_add] at h1
    simp only [BitVec.toNat_ofNat] at h1
    omega
  refine ⟨{ headProd := idx + 1#64, tailCons := idx, consArmed := true, entries := writeSlot r0.entries (ringSlot idx) c }, true,
          { headProd := idx + 1#64, tailCons := idx + 1#64, consArmed := true, entries := writeSlot r0.entries (ringSlot idx) c }, ?_, ?_, rfl⟩
  · unfold pushCommit
    simp [hVal, hNotFull, r0]
  · unfold popCommit
    simp [hNe, writeSlot]

theorem push_pop_two_wraparound_roundtrip (empty c1 c2 : FrameCommit)
    (hVal1 : validateFrameCommit c1 = Except.ok ())
    (hVal2 : validateFrameCommit c2 = Except.ok ()) :
    let r0 : NativeUiRing :=
      { headProd := 0xFFFFFFFFFFFFFFFF#64
        tailCons := 0xFFFFFFFFFFFFFFFF#64
        consArmed := true
        entries := fun _ => empty }
    ∃ r1 r2 r3 r4 a1 a2,
      pushCommit r0 c1 = Except.ok (r1, a1) ∧
      pushCommit r1 c2 = Except.ok (r2, a2) ∧
      popCommit r2 = some (c1, r3) ∧
      popCommit r3 = some (c2, r4) ∧
      r4.headProd = r4.tailCons := by
  intro r0
  have hUsed0 : ringUsed r0 = 0 := by unfold ringUsed r0; simp
  have hSlot63 : ringSlot 0xFFFFFFFFFFFFFFFF#64 = 63 := by rfl
  have hSlot0 : ringSlot 0#64 = 0 := by rfl
  have hAdd0 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) + 1#64 = 0#64 := by rfl
  have hAdd1 : (0#64 : BitVec 64) + 1#64 = 1#64 := by rfl
  have hSub1 : (0#64 : BitVec 64) - 0xFFFFFFFFFFFFFFFF#64 = 1#64 := by rfl
  have hNe0 : (0#64 == 0xFFFFFFFFFFFFFFFF#64) = false := by rfl
  have hNe1 : (1#64 == 0xFFFFFFFFFFFFFFFF#64) = false := by rfl
  have hNe2 : (1#64 == 0#64) = false := by rfl
  let r1 : NativeUiRing :=
    { headProd := 0#64
      tailCons := 0xFFFFFFFFFFFFFFFF#64
      consArmed := true
      entries := writeSlot r0.entries 63 c1 }
  let r2 : NativeUiRing :=
    { headProd := 1#64
      tailCons := 0xFFFFFFFFFFFFFFFF#64
      consArmed := true
      entries := writeSlot r1.entries 0 c2 }
  let r3 : NativeUiRing :=
    { headProd := 1#64
      tailCons := 0#64
      consArmed := true
      entries := r2.entries }
  let r4 : NativeUiRing :=
    { headProd := 1#64
      tailCons := 1#64
      consArmed := true
      entries := r2.entries }
  have h1 : pushCommit r0 c1 = Except.ok (r1, true) := by
    unfold pushCommit
    have hNotFull0 : ¬ (ringUsed r0 >= ringCapacity) := by rw [hUsed0]; unfold ringCapacity; omega
    simp only [hVal1, hNotFull0, ↓reduceIte, r0, r1, hSlot63, hAdd0]
  have hUsed1 : ringUsed r1 = 1 := by
    unfold ringUsed r1; rw [hSub1]; rfl
  have h2 : pushCommit r1 c2 = Except.ok (r2, true) := by
    unfold pushCommit
    have hNotFull1 : ¬ (ringUsed r1 >= ringCapacity) := by rw [hUsed1]; unfold ringCapacity; omega
    simp only [hVal2, hNotFull1, ↓reduceIte, r1, r2, hSlot0, hAdd1]
  refine ⟨r1, r2, r3, r4, true, true, h1, h2, ?_, ?_, rfl⟩
  · unfold popCommit
    simp only [r2, r3, r1, hNe1, Bool.false_eq_true, ↓reduceIte, hSlot63, hAdd0, writeSlot]
    simp
  · unfold popCommit
    simp only [r3, r4, r2, r1, hNe2, Bool.false_eq_true, ↓reduceIte, hSlot0, hAdd1, writeSlot]
    simp

theorem sb_with_full_dmb_ish_no_lost_wakeup (e : TwoThreadSbExec)
    (hValid : sbModelValid e)
    (hProd : e.prodHasDmbIsh = true)
    (hCons : e.consHasDmbIsh = true) :
    lostWakeup e = false := by
  have h := hValid hProd hCons
  unfold lostWakeup
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

theorem sb_without_barrier_permits_lost_wakeup :
    ∃ e : TwoThreadSbExec,
      sbModelValid e ∧
      (e.prodHasDmbIsh = false ∨ e.consHasDmbIsh = false) ∧
      lostWakeup e = true := by
  refine ⟨{ prodHasDmbIsh := false, consHasDmbIsh := true, prodSeesArmed := false, consSeesPublished := false },
          ?_, Or.inl rfl, rfl⟩
  intro hp
  cases hp

theorem ring_recheck_with_dmb_no_lost_wakeup (r r' : NativeUiRing) (c : FrameCommit)
    (armed : Bool) (e : TwoThreadSbExec)
    (hPush : pushCommit r c = Except.ok (r', armed))
    (hValid : sbModelValid e)
    (hProdDmb : e.prodHasDmbIsh = true)
    (hConsDmb : e.consHasDmbIsh = true)
    (hRecheckMatch : armed = e.prodSeesArmed) :
    armed = true ∨ e.consSeesPublished = true := by
  have h := hValid hProdDmb hConsDmb
  have hPushValid := pushCommit_valid_commit r r' c armed hPush
  have _ := hPushValid
  rw [hRecheckMatch]
  exact h

theorem sc_interleaving_no_lost_wakeup (tProdPub tProdRead tConsArm tConsRead : Nat)
    (hProdOrder : tProdPub < tProdRead)
    (hConsOrder : tConsArm < tConsRead) :
    tConsArm < tProdRead ∨ tProdPub < tConsRead := by
  omega

theorem validateDamage_sound_nat (w h : BitVec 32) (rect : DamageRect)
    (hOk : validateDamage w h rect = Except.ok ()) :
    rect.w.toNat > 0 ∧
    rect.h.toNat > 0 ∧
    rect.w.toNat ≤ 8192 ∧
    rect.h.toNat ≤ 8192 ∧
    rect.x.toNat + rect.w.toNat ≤ w.toNat ∧
    rect.y.toNat + rect.h.toNat ≤ h.toNat := by
  unfold validateDamage at hOk
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt] at hOk
  by_cases hZero : rect.w = 0#32 ∨ rect.h = 0#32
  · simp [hZero] at hOk
  · simp [hZero] at hOk
    by_cases hDim : maxSurfaceDim < rect.w ∨ maxSurfaceDim < rect.h
    · simp [hDim] at hOk
    · simp [hDim] at hOk
      by_cases hXBad : w < rect.x ∨ w - rect.x < rect.w
      · simp [hXBad] at hOk
      · simp [hXBad] at hOk
        have hwNe : rect.w ≠ 0#32 := (not_or.mp hZero).1
        have hhNe : rect.h ≠ 0#32 := (not_or.mp hZero).2
        have hwPos : rect.w.toNat > 0 := by
          cases Nat.eq_zero_or_pos rect.w.toNat with
          | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hwNe
          | inr hp => exact hp
        have hhPos : rect.h.toNat > 0 := by
          cases Nat.eq_zero_or_pos rect.h.toNat with
          | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hhNe
          | inr hp => exact hp
        have hm8192 : (8192#32).toNat = 8192 := rfl
        have hwLeMax : rect.w.toNat ≤ 8192 := by
          have := (not_or.mp hDim).1; rw [BitVec.lt_def] at this; unfold maxSurfaceDim at this; rw [hm8192] at this; omega
        have hhLeMax : rect.h.toNat ≤ 8192 := by
          have := (not_or.mp hDim).2; rw [BitVec.lt_def] at this; unfold maxSurfaceDim at this; rw [hm8192] at this; omega
        have hxLeNat : rect.x.toNat ≤ w.toNat := by
          have := (not_or.mp hXBad).1; rw [BitVec.lt_def] at this; omega
        have hyLeNat : rect.y.toNat ≤ h.toNat := by
          have := hOk.1; rw [BitVec.le_def] at this; exact this
        have hrwLeNat : rect.w.toNat ≤ (w - rect.x).toNat := by
          have := (not_or.mp hXBad).2; rw [BitVec.lt_def] at this; omega
        have hrhLeNat : rect.h.toNat ≤ (h - rect.y).toNat := by
          have := hOk.2; rw [BitVec.le_def] at this; exact this
        rw [bv32_sub_toNat_of_le w rect.x hxLeNat] at hrwLeNat
        rw [bv32_sub_toNat_of_le h rect.y hyLeNat] at hrhLeNat
        exact ⟨hwPos, hhPos, hwLeMax, hhLeMax, by omega, by omega⟩

theorem validateDamage_complete (w h : BitVec 32) (rect : DamageRect)
    (hwPos : rect.w.toNat > 0) (hhPos : rect.h.toNat > 0)
    (hwLe : rect.w.toNat ≤ 8192) (hhLe : rect.h.toNat ≤ 8192)
    (hx : rect.x.toNat + rect.w.toNat ≤ w.toNat)
    (hy : rect.y.toNat + rect.h.toNat ≤ h.toNat) :
    validateDamage w h rect = Except.ok () := by
  unfold validateDamage
  have hwNe : rect.w ≠ 0#32 := by
    intro heq
    have := congrArg BitVec.toNat heq
    simp at this
    omega
  have hhNe : rect.h ≠ 0#32 := by
    intro heq
    have := congrArg BitVec.toNat heq
    simp at this
    omega
  have hm8192 : (8192#32).toNat = 8192 := rfl
  have hnotWBig : ¬ (maxSurfaceDim < rect.w) := by
    rw [BitVec.lt_def]; unfold maxSurfaceDim; rw [hm8192]; omega
  have hnotHBig : ¬ (maxSurfaceDim < rect.h) := by
    rw [BitVec.lt_def]; unfold maxSurfaceDim; rw [hm8192]; omega
  have hnotX : ¬ (w < rect.x) := by
    rw [BitVec.lt_def]; omega
  have hnotRw : ¬ (w - rect.x < rect.w) := by
    rw [BitVec.lt_def, bv32_sub_toNat_of_le w rect.x (by omega)]; omega
  have hnotY : ¬ (h < rect.y) := by
    rw [BitVec.lt_def]; omega
  have hnotRh : ¬ (h - rect.y < rect.h) := by
    rw [BitVec.lt_def, bv32_sub_toNat_of_le h rect.y (by omega)]; omega
  simp [hwNe, hhNe, hnotWBig, hnotHBig, hnotX, hnotRw, hnotY, hnotRh]

theorem validateDamage_rejects_zero_w (w h x y rh : BitVec 32) :
    validateDamage w h { x := x, y := y, w := 0#32, h := rh } = Except.error UiProtoError.zeroDimension := by
  unfold validateDamage
  simp

theorem validateDamage_rejects_zero_h (w h x y rw : BitVec 32) :
    validateDamage w h { x := x, y := y, w := rw, h := 0#32 } = Except.error UiProtoError.zeroDimension := by
  unfold validateDamage
  simp

theorem validateDamage_rejects_oversized_w (w h x y rw rh : BitVec 32)
    (hrwPos : rw ≠ 0#32) (hrhPos : rh ≠ 0#32) (hBig : rw > maxSurfaceDim) :
    validateDamage w h { x := x, y := y, w := rw, h := rh } = Except.error UiProtoError.dimensionTooLarge := by
  unfold validateDamage
  simp [hrwPos, hrhPos, hBig]

def wrapDamageX : DamageRect :=
  { x := 0xFFFFFFF0#32, y := 0#32, w := 0x20#32, h := 1#32 }

def wrapDamageY : DamageRect :=
  { x := 0#32, y := 0xFFFFFFF0#32, w := 1#32, h := 0x20#32 }

theorem naiveDamageCheck_accepts_wraparound :
    naiveDamageBoundCheck 0xFFFFFFF0#32 0x20#32 1080#32 = true ∧
    (0xFFFFFFF0#32).toNat + (0x20#32).toNat > (1080#32).toNat := by
  decide

theorem validateDamage_rejects_wraparound :
    validateDamage 1080#32 2400#32 wrapDamageX = Except.error UiProtoError.damageOutOfBounds := by
  rfl

theorem validateDamage_rejects_y_wraparound :
    validateDamage 1080#32 2400#32 wrapDamageY = Except.error UiProtoError.damageOutOfBounds := by
  rfl

theorem width_mul_four_no_overflow (w : BitVec 32) (hLe : w ≤ maxSurfaceDim) :
    (w * 4#32).toNat = w.toNat * 4 := by
  unfold maxSurfaceDim at hLe
  rw [BitVec.le_def] at hLe
  rw [BitVec.toNat_mul]
  have hm : (8192#32).toNat = 8192 := rfl
  have h4 : (4#32).toNat = 4 := rfl
  rw [hm] at hLe
  rw [h4]
  exact Nat.mod_eq_of_lt (by omega)

theorem validateFrameCommit_sound (c : FrameCommit)
    (hOk : validateFrameCommit c = Except.ok ()) :
    c.backingObjId ≠ 0#64 ∧
    c.surfaceId ≠ 0#32 ∧
    isSupportedFormat c.format = true ∧
    (c.format = drmFormatXrgb8888 -> c.isOpaque = true) ∧
    c.width.toNat > 0 ∧
    c.width.toNat ≤ 8192 ∧
    c.height.toNat > 0 ∧
    c.height.toNat ≤ 8192 ∧
    c.strideBytes.toNat ≥ c.width.toNat * 4 ∧
    c.strideBytes.toNat % 4 = 0 ∧
    c.height.toNat * c.strideBytes.toNat < 2 ^ 32 ∧
    c.height.toNat * c.strideBytes.toNat ≤ c.bufSizeBytes.toNat ∧
    c.damage.x.toNat + c.damage.w.toNat ≤ c.width.toNat ∧
    c.damage.y.toNat + c.damage.h.toNat ≤ c.height.toNat := by
  unfold validateFrameCommit at hOk
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at hOk
  by_cases hH : c.backingObjId = 0#64 ∨ c.surfaceId = 0#32
  · simp [hH] at hOk
  · simp [hH] at hOk
    have hBackNe : c.backingObjId ≠ 0#64 := (not_or.mp hH).1
    have hSurfNe : c.surfaceId ≠ 0#32 := (not_or.mp hH).2
    by_cases hFmt : isSupportedFormat c.format = false
    · simp [hFmt] at hOk
    · have hFmtOk : isSupportedFormat c.format = true := by
        cases hc : isSupportedFormat c.format <;> simp [hc] at hFmt ⊢
      simp [hFmtOk] at hOk
      by_cases hXrgbAlpha : c.format = drmFormatXrgb8888 ∧ c.isOpaque = false
      · simp [hXrgbAlpha] at hOk
      · have hXrgbOp : c.format = drmFormatXrgb8888 -> c.isOpaque = true := by
          intro hxf
          cases ho : c.isOpaque
          · exact absurd ⟨hxf, ho⟩ hXrgbAlpha
          · rfl
        have hNoXA : ¬ (c.format = drmFormatXrgb8888 ∧ c.isOpaque = false) := hXrgbAlpha
        simp [hNoXA] at hOk
        by_cases hZero : c.width = 0#32 ∨ c.height = 0#32
        · simp [hZero] at hOk
        · simp [hZero] at hOk
          have hwNe : c.width ≠ 0#32 := (not_or.mp hZero).1
          have hhNe : c.height ≠ 0#32 := (not_or.mp hZero).2
          by_cases hBig : c.width > maxSurfaceDim ∨ c.height > maxSurfaceDim
          · simp [hBig] at hOk
          · simp [hBig] at hOk
            by_cases hStr : c.strideBytes < c.width * 4#32 ∨ c.strideBytes &&& 3#32 ≠ 0#32
            · simp [hStr] at hOk
            · simp [hStr] at hOk
              have hStrGe : ¬ (c.strideBytes < c.width * 4#32) := (not_or.mp hStr).1
              have hStrAl : c.strideBytes &&& 3#32 = 0#32 := by
                have hne := (not_or.mp hStr).2
                cases hc : (c.strideBytes &&& 3#32 == 0#32)
                · exfalso; apply hne; intro heq; rw [heq] at hc; simp at hc
                · exact beq_iff_eq.mp hc
              by_cases hBuf : maxBufferBytes / c.strideBytes.zeroExtend 64 < c.height.zeroExtend 64 ∨
                              c.bufSizeBytes / c.strideBytes.zeroExtend 64 < c.height.zeroExtend 64
              · simp [hBuf] at hOk
              · simp [hBuf] at hOk
                have hDmg := validateDamage_sound_nat c.width c.height c.damage hOk
                have hwLeMax : c.width ≤ maxSurfaceDim := by
                  rw [BitVec.le_def]
                  have h1 : ¬ (c.width > maxSurfaceDim) := (not_or.mp hBig).1
                  rw [gt_iff_lt, BitVec.lt_def] at h1
                  omega
                have hhLeMax : c.height ≤ maxSurfaceDim := by
                  rw [BitVec.le_def]
                  have h1 : ¬ (c.height > maxSurfaceDim) := (not_or.mp hBig).2
                  rw [gt_iff_lt, BitVec.lt_def] at h1
                  omega
                have hNoOvf := width_mul_four_no_overflow c.width hwLeMax
                have hStrGeNat : c.strideBytes.toNat ≥ c.width.toNat * 4 := by
                  rw [BitVec.lt_def] at hStrGe
                  omega
                have hStrMod : c.strideBytes.toNat % 4 = 0 := by
                  have hAnd : (c.strideBytes &&& 3#32).toNat = 0 := by
                    rw [hStrAl]; rfl
                  rw [BitVec.toNat_and] at hAnd
                  have h3 : (3#32).toNat = 3 := rfl
                  rw [h3] at hAnd
                  have hMod := Nat.and_two_pow_sub_one_eq_mod c.strideBytes.toNat 2
                  simp at hMod
                  omega
                have hwPos : c.width.toNat > 0 := by
                  cases Nat.eq_zero_or_pos c.width.toNat with
                  | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hwNe
                  | inr hp => exact hp
                have hhPos : c.height.toNat > 0 := by
                  cases Nat.eq_zero_or_pos c.height.toNat with
                  | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hhNe
                  | inr hp => exact hp
                have hwNatLe : c.width.toNat ≤ 8192 := by
                  rw [BitVec.le_def] at hwLeMax; exact hwLeMax
                have hhNatLe : c.height.toNat ≤ 8192 := by
                  rw [BitVec.le_def] at hhLeMax; exact hhLeMax
                have hhLt64 : c.height.toNat < 2 ^ 64 := by have := c.height.isLt; omega
                have hsLt64 : c.strideBytes.toNat < 2 ^ 64 := by have := c.strideBytes.isLt; omega
                have hU32Div : c.height.toNat ≤ (0xFFFFFFFF#64).toNat / c.strideBytes.toNat := by
                  have h1 := (not_or.mp hBuf).1
                  rw [BitVec.lt_def, BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h1
                  rw [Nat.mod_eq_of_lt hhLt64, Nat.mod_eq_of_lt hsLt64] at h1
                  unfold maxBufferBytes at h1
                  omega
                have hBufDiv : c.height.toNat ≤ c.bufSizeBytes.toNat / c.strideBytes.toNat := by
                  have h1 := (not_or.mp hBuf).2
                  rw [BitVec.lt_def, BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h1
                  rw [Nat.mod_eq_of_lt hhLt64, Nat.mod_eq_of_lt hsLt64] at h1
                  omega
                have hU32Prod : c.height.toNat * c.strideBytes.toNat < 2 ^ 32 := by
                  have hm : c.height.toNat * c.strideBytes.toNat ≤
                      ((0xFFFFFFFF#64).toNat / c.strideBytes.toNat) * c.strideBytes.toNat :=
                    Nat.mul_le_mul_right c.strideBytes.toNat hU32Div
                  have hd := Nat.div_mul_le_self (0xFFFFFFFF#64).toNat c.strideBytes.toNat
                  have hmax : (0xFFFFFFFF#64).toNat = 4294967295 := rfl
                  omega
                have hBufProd : c.height.toNat * c.strideBytes.toNat ≤ c.bufSizeBytes.toNat := by
                  calc c.height.toNat * c.strideBytes.toNat
                    _ ≤ (c.bufSizeBytes.toNat / c.strideBytes.toNat) * c.strideBytes.toNat :=
                      Nat.mul_le_mul_right c.strideBytes.toNat hBufDiv
                    _ ≤ c.bufSizeBytes.toNat := Nat.div_mul_le_self _ _
                exact ⟨hBackNe, hSurfNe, hFmtOk, hXrgbOp, hwPos, hwNatLe, hhPos, hhNatLe,
                       hStrGeNat, hStrMod, hU32Prod, hBufProd, hDmg.2.2.2.2.1, hDmg.2.2.2.2.2⟩

theorem validateFrameCommit_rejects_oversized_width (c : FrameCommit)
    (hBack : c.backingObjId ≠ 0#64)
    (hSurf : c.surfaceId ≠ 0#32)
    (hFmt : isSupportedFormat c.format = true)
    (hXrgb : c.format = drmFormatXrgb8888 -> c.isOpaque = true)
    (hHeight : c.height ≠ 0#32)
    (hBig : c.width > maxSurfaceDim) :
    validateFrameCommit c = Except.error UiProtoError.dimensionTooLarge := by
  have hwNe : c.width ≠ 0#32 := by
    intro heq
    rw [heq, gt_iff_lt, BitVec.lt_def] at hBig
    unfold maxSurfaceDim at hBig
    simp at hBig
  have hNoXA : ¬ (c.format = drmFormatXrgb8888 ∧ c.isOpaque = false) := by
    intro ⟨hx, ho⟩
    have := hXrgb hx
    rw [ho] at this
    cases this
  unfold validateFrameCommit
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
             decide_eq_true_eq]
  simp [hBack, hSurf, hFmt, hNoXA, hwNe, hHeight, hBig]

def phoneFhdCommit : FrameCommit :=
  { surfaceId := 1#32
    backingObjId := 42#64
    dmaSlot := 0#32
    width := 1080#32
    height := 2400#32
    strideBytes := 4320#32
    bufSizeBytes := 10368000#64
    format := drmFormatXrgb8888
    damage := { x := 0#32, y := 0#32, w := 1080#32, h := 2400#32 }
    acquireFenceSeq := 1#64
    isOpaque := true }

theorem validateFrameCommit_accepts_phone_fhd :
    validateFrameCommit phoneFhdCommit = Except.ok () := rfl

theorem validateFrameCommit_rejects_null_backing :
    validateFrameCommit { phoneFhdCommit with backingObjId := 0#64 } =
      Except.error UiProtoError.invalidHandle := rfl

theorem validateFrameCommit_rejects_bad_format :
    validateFrameCommit { phoneFhdCommit with format := 0xDEADBEEF#32 } =
      Except.error UiProtoError.unsupportedFormat := rfl

theorem validateFrameCommit_rejects_xrgb_non_opaque :
    validateFrameCommit { phoneFhdCommit with isOpaque := false } =
      Except.error UiProtoError.unsupportedFormat := rfl

theorem validateFrameCommit_rejects_unaligned_stride :
    validateFrameCommit { phoneFhdCommit with strideBytes := 4322#32 } =
      Except.error UiProtoError.badStride := rfl

theorem validateFrameCommit_rejects_stride_u32_mul_overflow :
    validateFrameCommit { phoneFhdCommit with strideBytes := 0xFFFFFFFC#32, bufSizeBytes := 0xFFFFFFFFFFFFFFFF#64 } =
      Except.error UiProtoError.bufferTooSmall := rfl

theorem validateFrameCommit_rejects_small_buf_size :
    validateFrameCommit { phoneFhdCommit with bufSizeBytes := 4096#64 } =
      Except.error UiProtoError.bufferTooSmall := rfl

theorem validateFrameCommit_rejects_oversized_dim :
    validateFrameCommit { phoneFhdCommit with width := 8193#32, strideBytes := 32772#32 } =
      Except.error UiProtoError.dimensionTooLarge := rfl

theorem validateFrameCommit_rejects_short_stride :
    validateFrameCommit { phoneFhdCommit with strideBytes := 4096#32 } =
      Except.error UiProtoError.badStride := rfl

theorem push_pop_phone_fhd_witness :
    ∃ r1 armed r2,
      pushCommit (ringInit phoneFhdCommit) phoneFhdCommit = Except.ok (r1, armed) ∧
      popCommit r1 = some (phoneFhdCommit, r2) ∧
      r2.headProd = r2.tailCons :=
  push_pop_single_roundtrip phoneFhdCommit phoneFhdCommit validateFrameCommit_accepts_phone_fhd

def byteAt (buf : List (BitVec 8)) (idx : Nat) : BitVec 8 :=
  match buf.drop idx with
  | b :: _ => b
  | [] => 0#8

def packU32Le (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (b0.zeroExtend 32) |||
  ((b1.zeroExtend 32) <<< 8) |||
  ((b2.zeroExtend 32) <<< 16) |||
  ((b3.zeroExtend 32) <<< 24)

def writeU32LeBytes (val : BitVec 32) : List (BitVec 8) :=
  [ (val &&& 0xFF#32).truncate 8,
    ((val >>> 8) &&& 0xFF#32).truncate 8,
    ((val >>> 16) &&& 0xFF#32).truncate 8,
    ((val >>> 24) &&& 0xFF#32).truncate 8 ]

def encodeWlHeader (hdr : WlHeader) : Except WlWireError (List (BitVec 8)) :=
  if hdr.sizeBytes < 8#16 then
    Except.error WlWireError.sizeTooSmall
  else if (hdr.sizeBytes &&& 3#16) != 0#16 then
    Except.error WlWireError.unalignedSize
  else
    let word1 : BitVec 32 := ((hdr.sizeBytes.zeroExtend 32) <<< 16) ||| (hdr.opcode.zeroExtend 32)
    Except.ok (writeU32LeBytes hdr.objectId ++ writeU32LeBytes word1)

def parseWlHeader (buf : List (BitVec 8)) : Except WlWireError WlHeader :=
  if buf.length < wlHeaderBytes then
    Except.error WlWireError.truncatedHeader
  else
    let objectId := packU32Le (byteAt buf 0) (byteAt buf 1) (byteAt buf 2) (byteAt buf 3)
    let word1 := packU32Le (byteAt buf 4) (byteAt buf 5) (byteAt buf 6) (byteAt buf 7)
    let opcode : BitVec 16 := (word1 &&& 0xFFFF#32).truncate 16
    let sizeBytes : BitVec 16 := ((word1 >>> 16) &&& 0xFFFF#32).truncate 16
    if sizeBytes < 8#16 then
      Except.error WlWireError.sizeTooSmall
    else if (sizeBytes &&& 3#16) != 0#16 then
      Except.error WlWireError.unalignedSize
    else if buf.length < sizeBytes.toNat then
      Except.error WlWireError.truncatedPayload
    else
      Except.ok { objectId := objectId, sizeBytes := sizeBytes, opcode := opcode }

private theorem ff_getLsbD_true (k : Nat) (hk : k < 8) : (0xFF#32).getLsbD k = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem ffff_getLsbD_true (k : Nat) (hk : k < 16) : (0xFFFF#32).getLsbD k = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
         k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pack_writeU32Le (v : BitVec 32) :
    packU32Le
      ((v &&& 0xFF#32).truncate 8)
      (((v >>> 8) &&& 0xFF#32).truncate 8)
      (((v >>> 16) &&& 0xFF#32).truncate 8)
      (((v >>> 24) &&& 0xFF#32).truncate 8) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold packU32Le
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h0 : i < 8
  · have hff := ff_getLsbD_true i h0
    simp [h0, hi, hff, show i < 16 by omega, show i < 24 by omega]
  · by_cases h1 : i < 16
    · have hs : i - 8 < 8 := by omega
      have hff := ff_getLsbD_true (i - 8) hs
      have heq : 8 + (i - 8) = i := by omega
      simp [h0, h1, hs, hi, hff, heq, show i - 8 < 32 by omega,
            show i < 24 by omega]
    · by_cases h2 : i < 24
      · have hs : i - 16 < 8 := by omega
        have hff := ff_getLsbD_true (i - 16) hs
        have heq : 16 + (i - 16) = i := by omega
        simp [h0, h1, h2, hs, hi, hff, heq, show i - 16 < 32 by omega,
              show ¬ (i - 8 < 8) by omega]
      · have hs : i - 24 < 8 := by omega
        have hff := ff_getLsbD_true (i - 24) hs
        have heq : 24 + (i - 24) = i := by omega
        simp [h0, h1, h2, hs, hi, hff, heq, show i - 24 < 32 by omega,
              show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega]

private theorem unpack_opcode_word1 (sz op : BitVec 16) :
    (((((sz.zeroExtend 32) <<< 16) ||| (op.zeroExtend 32)) &&& 0xFFFF#32).truncate 16) = op := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft]
  have h32 : i < 32 := by omega
  have hff := ffff_getLsbD_true i hi
  simp [hi, h32, hff]

private theorem unpack_size_word1 (sz op : BitVec 16) :
    ((((((sz.zeroExtend 32) <<< 16) ||| (op.zeroExtend 32)) >>> 16) &&& 0xFFFF#32).truncate 16) = sz := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h16lt : 16 + i < 32 := by omega
  have hnotOp : ¬ (16 + i < 16) := by omega
  have hsub : 16 + i - 16 = i := by omega
  have h32 : i < 32 := by omega
  have hff := ffff_getLsbD_true i hi
  simp [hi, h16lt, hnotOp, hsub, h32, hff]

theorem encodeWlHeader_length (hdr : WlHeader) (bs : List (BitVec 8))
    (hOk : encodeWlHeader hdr = Except.ok bs) :
    bs.length = wlHeaderBytes := by
  unfold encodeWlHeader at hOk
  simp only [bne_iff_ne] at hOk
  by_cases hSmall : hdr.sizeBytes < 8#16
  · simp [hSmall] at hOk
  · simp [hSmall] at hOk
    by_cases hAl : hdr.sizeBytes &&& 3#16 = 0#16
    · simp [hAl] at hOk
      subst hOk
      simp [writeU32LeBytes, wlHeaderBytes]
    · simp [hAl] at hOk

theorem parseWlHeader_encodeWlHeader_roundtrip (hdr : WlHeader) (hdrBytes payload : List (BitVec 8))
    (hEnc : encodeWlHeader hdr = Except.ok hdrBytes)
    (hLen : hdrBytes.length + payload.length ≥ hdr.sizeBytes.toNat) :
    parseWlHeader (hdrBytes ++ payload) = Except.ok hdr := by
  unfold encodeWlHeader at hEnc
  simp only [bne_iff_ne] at hEnc
  by_cases hSmall : hdr.sizeBytes < 8#16
  · simp [hSmall] at hEnc
  · simp [hSmall] at hEnc
    by_cases hAl : hdr.sizeBytes &&& 3#16 = 0#16
    · simp [hAl] at hEnc
      subst hEnc
      have hBufLen : (writeU32LeBytes hdr.objectId ++ writeU32LeBytes ((hdr.sizeBytes.zeroExtend 32 <<< 16) ||| hdr.opcode.zeroExtend 32) ++ payload).length ≥ wlHeaderBytes := by
        simp [writeU32LeBytes, wlHeaderBytes]
      have hNotShort : ¬ ((writeU32LeBytes hdr.objectId ++ writeU32LeBytes ((hdr.sizeBytes.zeroExtend 32 <<< 16) ||| hdr.opcode.zeroExtend 32) ++ payload).length < wlHeaderBytes) := by
        omega
      unfold parseWlHeader
      simp only [hNotShort, ↓reduceIte]
      have hb0 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes ((hdr.sizeBytes.zeroExtend 32 <<< 16) ||| hdr.opcode.zeroExtend 32) ++ payload) 0 = (hdr.objectId &&& 0xFF#32).truncate 8 := rfl
      have hb1 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes ((hdr.sizeBytes.zeroExtend 32 <<< 16) ||| hdr.opcode.zeroExtend 32) ++ payload) 1 = ((hdr.objectId >>> 8) &&& 0xFF#32).truncate 8 := rfl
      have hb2 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes ((hdr.sizeBytes.zeroExtend 32 <<< 16) ||| hdr.opcode.zeroExtend 32) ++ payload) 2 = ((hdr.objectId >>> 16) &&& 0xFF#32).truncate 8 := rfl
      have hb3 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes ((hdr.sizeBytes.zeroExtend 32 <<< 16) ||| hdr.opcode.zeroExtend 32) ++ payload) 3 = ((hdr.objectId >>> 24) &&& 0xFF#32).truncate 8 := rfl
      let word1 : BitVec 32 := (hdr.sizeBytes.zeroExtend 32 <<< 16) ||| hdr.opcode.zeroExtend 32
      have hb4 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes word1 ++ payload) 4 = (word1 &&& 0xFF#32).truncate 8 := rfl
      have hb5 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes word1 ++ payload) 5 = ((word1 >>> 8) &&& 0xFF#32).truncate 8 := rfl
      have hb6 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes word1 ++ payload) 6 = ((word1 >>> 16) &&& 0xFF#32).truncate 8 := rfl
      have hb7 : byteAt (writeU32LeBytes hdr.objectId ++ writeU32LeBytes word1 ++ payload) 7 = ((word1 >>> 24) &&& 0xFF#32).truncate 8 := rfl
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      rw [pack_writeU32Le hdr.objectId, pack_writeU32Le word1]
      rw [unpack_opcode_word1 hdr.sizeBytes hdr.opcode, unpack_size_word1 hdr.sizeBytes hdr.opcode]
      simp [writeU32LeBytes] at hLen ⊢
      simp [hSmall, hAl]
      omega
    · simp [hAl] at hEnc

theorem parseWlHeader_rejects_short_buf (buf : List (BitVec 8)) (hShort : buf.length < wlHeaderBytes) :
    parseWlHeader buf = Except.error WlWireError.truncatedHeader := by
  unfold parseWlHeader
  simp [hShort]

theorem encodeWlHeader_rejects_size_lt_8 (hdr : WlHeader) (hSmall : hdr.sizeBytes < 8#16) :
    encodeWlHeader hdr = Except.error WlWireError.sizeTooSmall := by
  unfold encodeWlHeader
  simp [hSmall]

theorem encodeWlHeader_rejects_unaligned (hdr : WlHeader)
    (hGe : ¬ (hdr.sizeBytes < 8#16)) (hUn : (hdr.sizeBytes &&& 3#16) ≠ 0#16) :
    encodeWlHeader hdr = Except.error WlWireError.unalignedSize := by
  unfold encodeWlHeader
  simp [hGe, hUn]

theorem parseWlHeader_rejects_size_lt_8_witness :
    parseWlHeader [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 4#8, 0#8] =
      Except.error WlWireError.sizeTooSmall := rfl

theorem parseWlHeader_rejects_unaligned_witness :
    parseWlHeader [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 10#8, 0#8, 0#8, 0#8, 0#8, 0#8] =
      Except.error WlWireError.unalignedSize := rfl

theorem parseWlHeader_rejects_truncated_payload_witness :
    parseWlHeader [7#8, 0#8, 0#8, 0#8, 0#8, 0#8, 32#8, 0#8] =
      Except.error WlWireError.truncatedPayload := rfl

theorem wlHeader_roundtrip_witness :
    let hdr : WlHeader := { objectId := 7#32, sizeBytes := 32#16, opcode := 0#16 }
    ∃ bs, encodeWlHeader hdr = Except.ok bs ∧
      parseWlHeader (bs ++ List.replicate 24 0#8) = Except.ok hdr := by
  exact ⟨writeU32LeBytes 7#32 ++ writeU32LeBytes (((32#16).zeroExtend 32 <<< 16) ||| (0#16).zeroExtend 32), rfl, rfl⟩

def validateShmBufferSlice (poolBytes : BitVec 64) (offset width height stride : BitVec 32) :
    Except WlWireError Unit :=
  if width == 0#32 || height == 0#32 || stride == 0#32 then
    Except.error WlWireError.invalidPoolBounds
  else if width > maxSurfaceDim || height > maxSurfaceDim then
    Except.error WlWireError.invalidPoolBounds
  else if (offset &&& 3#32) != 0#32 then
    Except.error WlWireError.invalidPoolBounds
  else
    let minStride : BitVec 64 := (width.zeroExtend 64) * 4#64
    if (stride.zeroExtend 64) < minStride || (stride &&& 3#32) != 0#32 then
      Except.error WlWireError.invalidPoolBounds
    else
      let off64 : BitVec 64 := offset.zeroExtend 64
      if off64 > poolBytes then
        Except.error WlWireError.invalidPoolBounds
      else
        let rem : BitVec 64 := poolBytes - off64
        let h64 : BitVec 64 := height.zeroExtend 64
        let s64 : BitVec 64 := stride.zeroExtend 64
        if h64 > rem / s64 then
          Except.error WlWireError.invalidPoolBounds
        else
          Except.ok ()

def naiveShmBoundsCheck (poolBytes : BitVec 64) (offset _width height stride : BitVec 32) : Bool :=
  (offset.zeroExtend 64) + ((height * stride).zeroExtend 64) <= poolBytes

theorem validateShmBufferSlice_sound_nat (poolBytes : BitVec 64) (offset width height stride : BitVec 32)
    (hOk : validateShmBufferSlice poolBytes offset width height stride = Except.ok ()) :
    width.toNat > 0 ∧
    width.toNat ≤ 8192 ∧
    height.toNat > 0 ∧
    height.toNat ≤ 8192 ∧
    stride.toNat > 0 ∧
    stride.toNat ≥ width.toNat * 4 ∧
    stride.toNat % 4 = 0 ∧
    offset.toNat % 4 = 0 ∧
    offset.toNat + height.toNat * stride.toNat ≤ poolBytes.toNat := by
  unfold validateShmBufferSlice at hOk
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hOk
  by_cases hZero : (width = 0#32 ∨ height = 0#32) ∨ stride = 0#32
  · simp [hZero] at hOk
  · simp [hZero] at hOk
    have hwNe : width ≠ 0#32 := (not_or.mp (not_or.mp hZero).1).1
    have hhNe : height ≠ 0#32 := (not_or.mp (not_or.mp hZero).1).2
    have hsNe : stride ≠ 0#32 := (not_or.mp hZero).2
    by_cases hDim : maxSurfaceDim < width ∨ maxSurfaceDim < height
    · simp [hDim] at hOk
    · simp [hDim] at hOk
      by_cases hOffUn : offset &&& 3#32 ≠ 0#32
      · simp [hOffUn] at hOk
      · have hOffAl : offset &&& 3#32 = 0#32 := by
          cases hc : (offset &&& 3#32 == 0#32)
          · exfalso; apply hOffUn; intro heq; rw [heq] at hc; simp at hc
          · exact beq_iff_eq.mp hc
        simp [hOffAl] at hOk
        by_cases hStrBad : stride.zeroExtend 64 < width.zeroExtend 64 * 4#64 ∨ stride &&& 3#32 ≠ 0#32
        · simp [hStrBad] at hOk
        · simp [hStrBad] at hOk
          have hStrGe : ¬ (stride.zeroExtend 64 < width.zeroExtend 64 * 4#64) := (not_or.mp hStrBad).1
          have hStrAl : stride &&& 3#32 = 0#32 := by
            have hne := (not_or.mp hStrBad).2
            cases hc : (stride &&& 3#32 == 0#32)
            · exfalso; apply hne; intro heq; rw [heq] at hc; simp at hc
            · exact beq_iff_eq.mp hc
          by_cases hOff : poolBytes < offset.zeroExtend 64
          · simp [hOff] at hOk
          · simp [hOff] at hOk
            have hwPos : width.toNat > 0 := by
              cases Nat.eq_zero_or_pos width.toNat with
              | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hwNe
              | inr hp => exact hp
            have hhPos : height.toNat > 0 := by
              cases Nat.eq_zero_or_pos height.toNat with
              | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hhNe
              | inr hp => exact hp
            have hsPos : stride.toNat > 0 := by
              cases Nat.eq_zero_or_pos stride.toNat with
              | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hsNe
              | inr hp => exact hp
            have hm8192 : (8192#32).toNat = 8192 := rfl
            have hwLe : width.toNat ≤ 8192 := by
              have := (not_or.mp hDim).1; rw [BitVec.lt_def] at this; unfold maxSurfaceDim at this; rw [hm8192] at this; omega
            have hhLe : height.toNat ≤ 8192 := by
              have := (not_or.mp hDim).2; rw [BitVec.lt_def] at this; unfold maxSurfaceDim at this; rw [hm8192] at this; omega
            have hMinStr : (width.zeroExtend 64 * 4#64).toNat = width.toNat * 4 := by
              rw [BitVec.toNat_mul, BitVec.toNat_setWidth]
              have hwLt := width.isLt
              have h4 : (4#64).toNat = 4 := rfl
              rw [h4, Nat.mod_eq_of_lt (by omega : width.toNat < 2 ^ 64)]
              exact Nat.mod_eq_of_lt (by omega)
            have hStrGeNat : stride.toNat ≥ width.toNat * 4 := by
              rw [BitVec.lt_def, BitVec.toNat_setWidth] at hStrGe
              have hsLt := stride.isLt
              rw [Nat.mod_eq_of_lt (by omega : stride.toNat < 2 ^ 64), hMinStr] at hStrGe
              omega
            have hStrMod : stride.toNat % 4 = 0 := by
              have hAnd : (stride &&& 3#32).toNat = 0 := by rw [hStrAl]; rfl
              rw [BitVec.toNat_and] at hAnd
              have h3 : (3#32).toNat = 3 := rfl
              rw [h3] at hAnd
              have hMod := Nat.and_two_pow_sub_one_eq_mod stride.toNat 2
              simp at hMod; omega
            have hOffMod : offset.toNat % 4 = 0 := by
              have hAnd : (offset &&& 3#32).toNat = 0 := by rw [hOffAl]; rfl
              rw [BitVec.toNat_and] at hAnd
              have h3 : (3#32).toNat = 3 := rfl
              rw [h3] at hAnd
              have hMod := Nat.and_two_pow_sub_one_eq_mod offset.toNat 2
              simp at hMod; omega
            have hOffLe : offset.toNat ≤ poolBytes.toNat := by
              rw [BitVec.lt_def, BitVec.toNat_setWidth] at hOff
              have hoLt := offset.isLt
              rw [Nat.mod_eq_of_lt (by omega : offset.toNat < 2 ^ 64)] at hOff
              omega
            have hDiv : height.toNat ≤ (poolBytes.toNat - offset.toNat) / stride.toNat := by
              have hHLe : height.zeroExtend 64 ≤ (poolBytes - offset.zeroExtend 64) / stride.zeroExtend 64 := hOk
              rw [BitVec.le_def, BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
                  bv64_sub_toNat_of_le poolBytes (offset.zeroExtend 64)] at hHLe
              · rw [BitVec.toNat_setWidth] at hHLe
                have hoLt := offset.isLt
                have hhLt := height.isLt
                have hsLt := stride.isLt
                rw [Nat.mod_eq_of_lt (by omega : offset.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : height.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : stride.toNat < 2 ^ 64)] at hHLe
                exact hHLe
              · rw [BitVec.toNat_setWidth]
                have hoLt := offset.isLt
                rw [Nat.mod_eq_of_lt (by omega : offset.toNat < 2 ^ 64)]
                exact hOffLe
            have hMul : height.toNat * stride.toNat ≤ poolBytes.toNat - offset.toNat := by
              calc height.toNat * stride.toNat
                _ ≤ ((poolBytes.toNat - offset.toNat) / stride.toNat) * stride.toNat := Nat.mul_le_mul_right stride.toNat hDiv
                _ ≤ poolBytes.toNat - offset.toNat := Nat.div_mul_le_self _ _
            exact ⟨hwPos, hwLe, hhPos, hhLe, hsPos, hStrGeNat, hStrMod, hOffMod, by omega⟩

theorem validateShmBufferSlice_rejects_u32_mul_overflow :
    naiveShmBoundsCheck 0x20000#64 0#32 16384#32 0x10001#32 0x10000#32 = true ∧
    (0x10001#32).toNat * (0x10000#32).toNat > (0x20000#64).toNat ∧
    validateShmBufferSlice 0x20000#64 0#32 16384#32 0x10001#32 0x10000#32 =
      Except.error WlWireError.invalidPoolBounds :=
  ⟨rfl, by decide, rfl⟩

theorem validateShmBufferSlice_rejects_unaligned_offset :
    validateShmBufferSlice 1048576#64 1#32 16#32 16#32 64#32 =
      Except.error WlWireError.invalidPoolBounds := rfl

theorem validateShmBufferSlice_rejects_oversized_dim :
    validateShmBufferSlice 0x40000000#64 0#32 16384#32 16#32 65536#32 =
      Except.error WlWireError.invalidPoolBounds := rfl

theorem validateShmBufferSlice_rejects_offset_overflow :
    validateShmBufferSlice 4096#64 8192#32 16#32 16#32 64#32 =
      Except.error WlWireError.invalidPoolBounds := rfl

theorem validateShmBufferSlice_rejects_zero_dim :
    validateShmBufferSlice 4096#64 0#32 0#32 16#32 64#32 =
      Except.error WlWireError.invalidPoolBounds := rfl

theorem validateShmBufferSlice_rejects_unaligned_stride :
    validateShmBufferSlice 1048576#64 0#32 16#32 16#32 66#32 =
      Except.error WlWireError.invalidPoolBounds := rfl

theorem validateShmBufferSlice_accepts_fhd_witness :
    validateShmBufferSlice 10368000#64 0#32 1080#32 2400#32 4320#32 = Except.ok () := rfl

def screenParamsValid (screenW screenH screenStride : BitVec 32) : Bool :=
  screenW != 0#32 &&
  screenH != 0#32 &&
  screenW <= maxSurfaceDim &&
  screenH <= maxSurfaceDim &&
  screenStride.zeroExtend 64 >= screenW.zeroExtend 64 * 4#64 &&
  (screenStride &&& 3#32) == 0#32

def surfaceIdsUnique : List SurfaceState -> Bool
  | [] => true
  | s :: rest => rest.all (fun t => t.surfaceId != s.surfaceId) && surfaceIdsUnique rest

def scanoutFmtOk (s : SurfaceState) : Bool :=
  s.format == drmFormatXrgb8888 && s.isOpaque

def isEligibleDirectSurface (screenW screenH screenStride : BitVec 32) (s : SurfaceState) : Bool :=
  hasBackingActive s &&
  s.dirty &&
  s.x == 0#32 &&
  s.y == 0#32 &&
  s.width == screenW &&
  s.height == screenH &&
  s.strideBytes == screenStride &&
  scanoutFmtOk s

def countGeZ (surfaces : List SurfaceState) (z : BitVec 32) : Nat :=
  (surfaces.filter (fun s => hasBackingActive s && s.zOrder >= z)).length

def isStrictlyUnoccluded (surfaces : List SurfaceState) (top : SurfaceState) : Bool :=
  hasBackingActive top && countGeZ surfaces top.zOrder == 1

def dirtyCount (surfaces : List SurfaceState) : Nat :=
  (surfaces.filter (fun s => hasBackingActive s && s.dirty)).length

def findDirectCandidate (screenW screenH screenStride : BitVec 32)
    (all : List SurfaceState) : List SurfaceState -> Option (BitVec 32)
  | [] => none
  | s :: rest =>
    if isEligibleDirectSurface screenW screenH screenStride s && isStrictlyUnoccluded all s then
      some s.surfaceId
    else
      findDirectCandidate screenW screenH screenStride all rest

def selectPresentMode (screenW screenH screenStride : BitVec 32) (surfaces : List SurfaceState) : ScanoutMode :=
  let dc := dirtyCount surfaces
  if dc == 0 then
    ScanoutMode.idleNoDamage
  else if !screenParamsValid screenW screenH screenStride || !surfaceIdsUnique surfaces then
    ScanoutMode.blitComposite dc
  else
    match findDirectCandidate screenW screenH screenStride surfaces surfaces with
    | some sid => ScanoutMode.directZeroCopy sid
    | none => ScanoutMode.blitComposite dc

private theorem findDirectCandidate_sound (screenW screenH screenStride : BitVec 32)
    (all cur : List SurfaceState) (sid : BitVec 32)
    (h : findDirectCandidate screenW screenH screenStride all cur = some sid) :
    ∃ s, s ∈ cur ∧
      s.surfaceId = sid ∧
      isEligibleDirectSurface screenW screenH screenStride s = true ∧
      isStrictlyUnoccluded all s = true := by
  induction cur with
  | nil => simp [findDirectCandidate] at h
  | cons x xs ih =>
    unfold findDirectCandidate at h
    by_cases hx : isEligibleDirectSurface screenW screenH screenStride x && isStrictlyUnoccluded all x
    · simp [hx] at h
      subst h
      have h1 : isEligibleDirectSurface screenW screenH screenStride x = true := by
        cases hc : isEligibleDirectSurface screenW screenH screenStride x <;> simp [hc] at hx
        rfl
      have h2 : isStrictlyUnoccluded all x = true := by
        cases hc : isStrictlyUnoccluded all x <;> simp [hc] at hx
        rfl
      exact ⟨x, List.mem_cons_self, rfl, h1, h2⟩
    · simp [hx] at h
      rcases ih h with ⟨s, hsMem, hsId, hsEl, hsUn⟩
      exact ⟨s, List.mem_cons_of_mem x hsMem, hsId, hsEl, hsUn⟩

private theorem filter_length_ge_two_of_two_indices {α : Type} (p : α -> Bool) (xs : List α)
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hpi : p xs[i] = true) (hpj : p xs[j] = true) :
    (xs.filter p).length ≥ 2 := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp at hpi hpj hj
        have hpos : (xs.filter p).length ≥ 1 := by
          have hmem : xs[j'] ∈ xs.filter p := List.mem_filter.mpr ⟨List.getElem_mem hj, hpj⟩
          cases hf : xs.filter p with
          | nil => rw [hf] at hmem; cases hmem
          | cons _ _ => simp
        simp [hpi]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp at hpi hpj hi
        have hpos : (xs.filter p).length ≥ 1 := by
          have hmem : xs[i'] ∈ xs.filter p := List.mem_filter.mpr ⟨List.getElem_mem hi, hpi⟩
          cases hf : xs.filter p with
          | nil => rw [hf] at hmem; cases hmem
          | cons _ _ => simp
        simp [hpj]
        omega
      | succ j' =>
        simp at hpi hpj hi hj
        have hsub := ih i' j' hi hj (by omega) hpi hpj
        cases hpx : p x <;> simp [hpx] <;> omega

theorem selectPresentMode_direct_sound (screenW screenH screenStride : BitVec 32)
    (surfaces : List SurfaceState) (sid : BitVec 32)
    (hOk : selectPresentMode screenW screenH screenStride surfaces = ScanoutMode.directZeroCopy sid) :
    dirtyCount surfaces > 0 ∧
    screenParamsValid screenW screenH screenStride = true ∧
    surfaceIdsUnique surfaces = true ∧
    ∃ top, top ∈ surfaces ∧
      top.surfaceId = sid ∧
      top.active = true ∧
      top.backingObjId ≠ 0#64 ∧
      top.dirty = true ∧
      top.x = 0#32 ∧
      top.y = 0#32 ∧
      top.width = screenW ∧
      top.height = screenH ∧
      top.strideBytes = screenStride ∧
      top.format = drmFormatXrgb8888 ∧
      top.isOpaque = true ∧
      countGeZ surfaces top.zOrder = 1 := by
  unfold selectPresentMode at hOk
  by_cases hIdle : (dirtyCount surfaces == 0) = true
  · simp [hIdle] at hOk
  · simp [hIdle] at hOk
    have hDcPos : dirtyCount surfaces > 0 := Nat.pos_of_ne_zero (by
      intro hz; apply hIdle; simp [hz])
    by_cases hGuard : !screenParamsValid screenW screenH screenStride || !surfaceIdsUnique surfaces
    · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hGuard
      simp [hGuard] at hOk
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hGuard
      have hScr : screenParamsValid screenW screenH screenStride = true := by
        cases hc : screenParamsValid screenW screenH screenStride <;> simp_all
      have hUniq : surfaceIdsUnique surfaces = true := by
        cases hc : surfaceIdsUnique surfaces <;> simp_all
      simp only [hScr, hUniq] at hOk
      cases hf : findDirectCandidate screenW screenH screenStride surfaces surfaces with
      | none => simp [hf] at hOk
      | some sid' =>
        simp [hf] at hOk
        subst hOk
        rcases findDirectCandidate_sound screenW screenH screenStride surfaces surfaces sid' hf with
          ⟨top, hMem, hId, hEl, hUn⟩
        unfold isEligibleDirectSurface hasBackingActive scanoutFmtOk at hEl
        unfold isStrictlyUnoccluded hasBackingActive at hUn
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hEl hUn
        exact ⟨hDcPos, hScr, hUniq, top, hMem, hId, hEl.1.1.1.1.1.1.1.1, hEl.1.1.1.1.1.1.1.2,
               hEl.1.1.1.1.1.1.2, hEl.1.1.1.1.1.2, hEl.1.1.1.1.2, hEl.1.1.1.2,
               hEl.1.1.2, hEl.1.2, hEl.2.1, hEl.2.2, hUn.2⟩

theorem selectPresentMode_direct_no_occluder (screenW screenH screenStride : BitVec 32)
    (surfaces : List SurfaceState) (sid : BitVec 32)
    (hOk : selectPresentMode screenW screenH screenStride surfaces = ScanoutMode.directZeroCopy sid) :
    ∃ i, ∃ (hi : i < surfaces.length),
      surfaces[i].surfaceId = sid ∧
      ∀ j, ∀ (hj : j < surfaces.length), j ≠ i →
        hasBackingActive surfaces[j] = true →
        surfaces[j].zOrder < surfaces[i].zOrder := by
  rcases selectPresentMode_direct_sound screenW screenH screenStride surfaces sid hOk with
    ⟨_, _, _, top, hMem, hId, hAct, hBack, _, _, _, _, _, _, _, _, hCnt⟩
  rcases List.getElem_of_mem hMem with ⟨i, hi, hGet⟩
  refine ⟨i, hi, by rw [hGet]; exact hId, ?_⟩
  intro j hj hNe hBackJ
  cases Nat.lt_or_ge surfaces[j].zOrder.toNat surfaces[i].zOrder.toNat with
  | inl hlt =>
    rw [BitVec.lt_def]
    exact hlt
  | inr hge =>
    have hGe : surfaces[j].zOrder ≥ surfaces[i].zOrder := by
      rw [ge_iff_le, BitVec.le_def]
      exact hge
    have hPi : (fun s => hasBackingActive s && s.zOrder >= top.zOrder) surfaces[i] = true := by
      rw [hGet]
      simp [hasBackingActive, hAct, hBack]
    have hPj : (fun s => hasBackingActive s && s.zOrder >= top.zOrder) surfaces[j] = true := by
      rw [← hGet]
      simp [hBackJ, hGe]
    have hTwo := filter_length_ge_two_of_two_indices
      (fun s => hasBackingActive s && s.zOrder >= top.zOrder) surfaces i j hi hj (Ne.symm hNe) hPi hPj
    unfold countGeZ at hCnt
    omega

def baseFullscreenSurface : SurfaceState :=
  { active := true
    surfaceId := 1#32
    domainId := 1#32
    x := 0#32
    y := 0#32
    width := 1080#32
    height := 2400#32
    strideBytes := 4320#32
    format := drmFormatXrgb8888
    isOpaque := true
    zOrder := 10#32
    backingObjId := 100#64
    dirty := true }

def equalZSurface : SurfaceState :=
  { baseFullscreenSurface with surfaceId := 2#32, domainId := 2#32, zOrder := 10#32, backingObjId := 200#64 }

def overlayHigherZSurface : SurfaceState :=
  { active := true
    surfaceId := 3#32
    domainId := 2#32
    x := 0#32
    y := 0#32
    width := 1080#32
    height := 96#32
    strideBytes := 4320#32
    format := drmFormatArgb8888
    isOpaque := false
    zOrder := 20#32
    backingObjId := 300#64
    dirty := false }

def badStrideSurface : SurfaceState :=
  { baseFullscreenSurface with strideBytes := 4352#32 }

theorem selectPresentMode_direct_witness :
    selectPresentMode 1080#32 2400#32 4320#32 [baseFullscreenSurface] =
      ScanoutMode.directZeroCopy 1#32 := by
  decide

theorem selectPresentMode_equal_z_rejected :
    selectPresentMode 1080#32 2400#32 4320#32 [baseFullscreenSurface, equalZSurface] =
      ScanoutMode.blitComposite 2 := by
  decide

theorem selectPresentMode_overlay_occlusion_rejected :
    selectPresentMode 1080#32 2400#32 4320#32 [baseFullscreenSurface, overlayHigherZSurface] =
      ScanoutMode.blitComposite 1 := by
  decide

theorem selectPresentMode_mismatched_stride_rejected :
    selectPresentMode 1080#32 2400#32 4320#32 [badStrideSurface] =
      ScanoutMode.blitComposite 1 := by
  decide

theorem selectPresentMode_rejects_bad_screen_stride :
    selectPresentMode 1080#32 2400#32 4#32 [{ baseFullscreenSurface with strideBytes := 4#32 }] =
      ScanoutMode.blitComposite 1 := by
  decide

theorem selectPresentMode_rejects_argb_spoofed_opaque :
    selectPresentMode 1080#32 2400#32 4320#32
      [{ baseFullscreenSurface with format := drmFormatArgb8888, isOpaque := true }] =
      ScanoutMode.blitComposite 1 := by
  decide

theorem selectPresentMode_rejects_clean_top_over_dirty_lower :
    let topClean : SurfaceState := { baseFullscreenSurface with surfaceId := 2#32, zOrder := 20#32, dirty := false }
    selectPresentMode 1080#32 2400#32 4320#32 [baseFullscreenSurface, topClean] =
      ScanoutMode.blitComposite 1 := by
  decide

theorem selectPresentMode_idle_witness :
    selectPresentMode 1080#32 2400#32 4320#32 [{ baseFullscreenSurface with dirty := false }] =
      ScanoutMode.idleNoDamage := by
  decide

def clipBlitBounds (dstW dstH srcW srcH dstX dstY : BitVec 32) (dmg : DamageRect) : Option ClipResult :=
  if dstX >= dstW || dstY >= dstH then
    none
  else if dmg.x >= srcW || dmg.y >= srcH || dmg.w == 0#32 || dmg.h == 0#32 then
    none
  else if dmg.x > dstW || dstX > dstW - dmg.x then
    none
  else if dmg.y > dstH || dstY > dstH - dmg.y then
    none
  else
    let srcMaxW := srcW - dmg.x
    let srcMaxH := srcH - dmg.y
    let copyW0 := if dmg.w < srcMaxW then dmg.w else srcMaxW
    let copyH0 := if dmg.h < srcMaxH then dmg.h else srcMaxH
    let startDx := dstX + dmg.x
    let startDy := dstY + dmg.y
    if startDx >= dstW || startDy >= dstH then
      none
    else
      let dstRemW := dstW - startDx
      let dstRemH := dstH - startDy
      let copyW := if copyW0 < dstRemW then copyW0 else dstRemW
      let copyH := if copyH0 < dstRemH then copyH0 else dstRemH
      if copyW == 0#32 || copyH == 0#32 then
        none
      else
        some { startDx := startDx, startDy := startDy, copyW := copyW, copyH := copyH }

private theorem bv32_if_lt_le_left (a b : BitVec 32) :
    (if a < b then a else b).toNat ≤ a.toNat := by
  by_cases h : a < b
  · simp [h]
  · simp [h]
    rw [BitVec.lt_def] at h
    omega

private theorem bv32_if_lt_le_right (a b : BitVec 32) :
    (if a < b then a else b).toNat ≤ b.toNat := by
  by_cases h : a < b
  · simp [h]
    rw [BitVec.lt_def] at h
    omega
  · simp [h]

theorem clipBlitBounds_sound (dstW dstH srcW srcH dstX dstY : BitVec 32) (dmg : DamageRect)
    (res : ClipResult) (hOk : clipBlitBounds dstW dstH srcW srcH dstX dstY dmg = some res) :
    res.startDx.toNat = dstX.toNat + dmg.x.toNat ∧
    res.startDy.toNat = dstY.toNat + dmg.y.toNat ∧
    dmg.x.toNat + res.copyW.toNat ≤ srcW.toNat ∧
    dmg.y.toNat + res.copyH.toNat ≤ srcH.toNat ∧
    res.startDx.toNat + res.copyW.toNat ≤ dstW.toNat ∧
    res.startDy.toNat + res.copyH.toNat ≤ dstH.toNat := by
  unfold clipBlitBounds at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · dsimp only at hOk
          split at hOk
          · cases hOk
          · rename_i h1 h2 h3 h4 h5
            have h6raw : ((if (if dmg.w < srcW - dmg.x then dmg.w else srcW - dmg.x) < dstW - (dstX + dmg.x)
                              then (if dmg.w < srcW - dmg.x then dmg.w else srcW - dmg.x)
                              else dstW - (dstX + dmg.x)) == 0#32 ||
                          (if (if dmg.h < srcH - dmg.y then dmg.h else srcH - dmg.y) < dstH - (dstY + dmg.y)
                              then (if dmg.h < srcH - dmg.y then dmg.h else srcH - dmg.y)
                              else dstH - (dstY + dmg.y)) == 0#32) = false := by
              cases hc : ((if (if dmg.w < srcW - dmg.x then dmg.w else srcW - dmg.x) < dstW - (dstX + dmg.x)
                              then (if dmg.w < srcW - dmg.x then dmg.w else srcW - dmg.x)
                              else dstW - (dstX + dmg.x)) == 0#32 ||
                          (if (if dmg.h < srcH - dmg.y then dmg.h else srcH - dmg.y) < dstH - (dstY + dmg.y)
                              then (if dmg.h < srcH - dmg.y then dmg.h else srcH - dmg.y)
                              else dstH - (dstY + dmg.y)) == 0#32)
              · rfl
              · rw [hc] at hOk; simp at hOk
            rw [h6raw] at hOk
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hOk
            subst hOk
            dsimp only
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le, gt_iff_lt, not_or] at h1 h2 h3 h4 h5
            have hdxLt : dmg.x.toNat ≤ dstW.toNat := by
              have := h3.1; rw [BitVec.lt_def] at this; omega
            have hdyLt : dmg.y.toNat ≤ dstH.toNat := by
              have := h4.1; rw [BitVec.lt_def] at this; omega
            have hdstXLe : dstX.toNat ≤ dstW.toNat - dmg.x.toNat := by
              have := h3.2; rw [BitVec.lt_def, bv32_sub_toNat_of_le dstW dmg.x hdxLt] at this; omega
            have hdstYLe : dstY.toNat ≤ dstH.toNat - dmg.y.toNat := by
              have := h4.2; rw [BitVec.lt_def, bv32_sub_toNat_of_le dstH dmg.y hdyLt] at this; omega
            have hsDx : (dstX + dmg.x).toNat = dstX.toNat + dmg.x.toNat := by
              apply bv32_add_toNat_of_lt
              have := dstW.isLt; omega
            have hsDy : (dstY + dmg.y).toNat = dstY.toNat + dmg.y.toNat := by
              apply bv32_add_toNat_of_lt
              have := dstH.isLt; omega
            have hDmgXSrc : dmg.x.toNat ≤ srcW.toNat := by
              have := h2.1.1.1; rw [BitVec.le_def] at this; omega
            have hDmgYSrc : dmg.y.toNat ≤ srcH.toNat := by
              have := h2.1.1.2; rw [BitVec.le_def] at this; omega
            have hsDxLe : (dstX + dmg.x).toNat ≤ dstW.toNat := by
              have := h5.1; rw [BitVec.le_def] at this; omega
            have hsDyLe : (dstY + dmg.y).toNat ≤ dstH.toNat := by
              have := h5.2; rw [BitVec.le_def] at this; omega
            have hSrcMaxW : (srcW - dmg.x).toNat = srcW.toNat - dmg.x.toNat := bv32_sub_toNat_of_le srcW dmg.x hDmgXSrc
            have hSrcMaxH : (srcH - dmg.y).toNat = srcH.toNat - dmg.y.toNat := bv32_sub_toNat_of_le srcH dmg.y hDmgYSrc
            have hDstRemW : (dstW - (dstX + dmg.x)).toNat = dstW.toNat - (dstX + dmg.x).toNat := bv32_sub_toNat_of_le dstW (dstX + dmg.x) hsDxLe
            have hDstRemH : (dstH - (dstY + dmg.y)).toNat = dstH.toNat - (dstY + dmg.y).toNat := bv32_sub_toNat_of_le dstH (dstY + dmg.y) hsDyLe
            have hCopyW0Le := bv32_if_lt_le_right dmg.w (srcW - dmg.x)
            have hCopyH0Le := bv32_if_lt_le_right dmg.h (srcH - dmg.y)
            have hCopyWLeW0 := bv32_if_lt_le_left (if dmg.w < srcW - dmg.x then dmg.w else srcW - dmg.x) (dstW - (dstX + dmg.x))
            have hCopyHLeH0 := bv32_if_lt_le_left (if dmg.h < srcH - dmg.y then dmg.h else srcH - dmg.y) (dstH - (dstY + dmg.y))
            have hCopyWLeDst := bv32_if_lt_le_right (if dmg.w < srcW - dmg.x then dmg.w else srcW - dmg.x) (dstW - (dstX + dmg.x))
            have hCopyHLeDst := bv32_if_lt_le_right (if dmg.h < srcH - dmg.y then dmg.h else srcH - dmg.y) (dstH - (dstY + dmg.y))
            exact ⟨hsDx, hsDy, by omega, by omega, by omega, by omega⟩

theorem clipBlitBounds_pixel_index_safe (dstW dstH srcW srcH dstX dstY : BitVec 32)
    (dmg : DamageRect) (res : ClipResult) (srcStride dstStride row col : Nat)
    (hOk : clipBlitBounds dstW dstH srcW srcH dstX dstY dmg = some res)
    (hSrcStr : srcW.toNat ≤ srcStride)
    (hDstStr : dstW.toNat ≤ dstStride)
    (hRow : row < res.copyH.toNat)
    (hCol : col < res.copyW.toNat) :
    (dmg.y.toNat + row) * srcStride + (dmg.x.toNat + col) < srcH.toNat * srcStride ∧
    (res.startDy.toNat + row) * dstStride + (res.startDx.toNat + col) < dstH.toNat * dstStride := by
  rcases clipBlitBounds_sound dstW dstH srcW srcH dstX dstY dmg res hOk with
    ⟨_, _, hSW, hSH, hDW, hDH⟩
  constructor
  · have hRowLt : dmg.y.toNat + row + 1 ≤ srcH.toNat := by omega
    have hColLt : dmg.x.toNat + col < srcStride := by omega
    calc (dmg.y.toNat + row) * srcStride + (dmg.x.toNat + col)
      _ < (dmg.y.toNat + row) * srcStride + srcStride := by omega
      _ = (dmg.y.toNat + row + 1) * srcStride := by simp [Nat.add_mul]
      _ ≤ srcH.toNat * srcStride := Nat.mul_le_mul_right srcStride hRowLt
  · have hRowLt : res.startDy.toNat + row + 1 ≤ dstH.toNat := by omega
    have hColLt : res.startDx.toNat + col < dstStride := by omega
    calc (res.startDy.toNat + row) * dstStride + (res.startDx.toNat + col)
      _ < (res.startDy.toNat + row) * dstStride + dstStride := by omega
      _ = (res.startDy.toNat + row + 1) * dstStride := by simp [Nat.add_mul]
      _ ≤ dstH.toNat * dstStride := Nat.mul_le_mul_right dstStride hRowLt

theorem clipBlitBounds_rejects_dst_x_wraparound :
    clipBlitBounds 1080#32 2400#32 0xFFFFFFFF#32 100#32 10#32 0#32
      { x := 0xFFFFFFF8#32, y := 0#32, w := 4#32, h := 4#32 } = none := by
  decide

theorem clipBlitBounds_fhd_witness :
    clipBlitBounds 1080#32 2400#32 600#32 600#32 500#32 100#32
      { x := 100#32, y := 50#32, w := 500#32, h := 200#32 } =
      some { startDx := 600#32, startDy := 150#32, copyW := 480#32, copyH := 200#32 } := by
  decide

def surfaceContainsPoint (s : SurfaceState) (pt : TouchPoint) : Bool :=
  hasBackingActive s &&
  pt.xPx >= s.x && (pt.xPx - s.x) < s.width &&
  pt.yPx >= s.y && (pt.yPx - s.y) < s.height

inductive TouchHitAux where
  | none
  | unique (s : SurfaceState)
  | ambiguous (z : BitVec 32)
  deriving DecidableEq, Repr

def routeTouchHitTestAux (pt : TouchPoint) : List SurfaceState -> TouchHitAux -> TouchHitAux
  | [], acc => acc
  | s :: rest, acc =>
    if surfaceContainsPoint s pt then
      match acc with
      | TouchHitAux.none => routeTouchHitTestAux pt rest (TouchHitAux.unique s)
      | TouchHitAux.unique b =>
        if s.zOrder > b.zOrder then
          routeTouchHitTestAux pt rest (TouchHitAux.unique s)
        else if s.zOrder < b.zOrder then
          routeTouchHitTestAux pt rest (TouchHitAux.unique b)
        else if s.domainId == b.domainId then
          routeTouchHitTestAux pt rest (TouchHitAux.unique s)
        else
          routeTouchHitTestAux pt rest (TouchHitAux.ambiguous s.zOrder)
      | TouchHitAux.ambiguous z =>
        if s.zOrder > z then
          routeTouchHitTestAux pt rest (TouchHitAux.unique s)
        else
          routeTouchHitTestAux pt rest (TouchHitAux.ambiguous z)
    else
      routeTouchHitTestAux pt rest acc

def routeTouchHitTest (surfaces : List SurfaceState) (pt : TouchPoint) : Option SurfaceState :=
  match routeTouchHitTestAux pt surfaces TouchHitAux.none with
  | TouchHitAux.unique s => some s
  | _ => none

theorem surfaceContainsPoint_iff_nat (s : SurfaceState) (pt : TouchPoint) :
    surfaceContainsPoint s pt = true ↔
      s.active = true ∧
      s.backingObjId ≠ 0#64 ∧
      s.x.toNat ≤ pt.xPx.toNat ∧
      pt.xPx.toNat - s.x.toNat < s.width.toNat ∧
      s.y.toNat ≤ pt.yPx.toNat ∧
      pt.yPx.toNat - s.y.toNat < s.height.toNat := by
  unfold surfaceContainsPoint hasBackingActive
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hAct, hBack⟩, hx⟩, hdx⟩, hy⟩, hdy⟩
    have hxN : s.x.toNat ≤ pt.xPx.toNat := by rw [ge_iff_le, BitVec.le_def] at hx; exact hx
    have hyN : s.y.toNat ≤ pt.yPx.toNat := by rw [ge_iff_le, BitVec.le_def] at hy; exact hy
    rw [BitVec.lt_def, bv32_sub_toNat_of_le pt.xPx s.x hxN] at hdx
    rw [BitVec.lt_def, bv32_sub_toNat_of_le pt.yPx s.y hyN] at hdy
    exact ⟨hAct, hBack, hxN, hdx, hyN, hdy⟩
  · rintro ⟨hAct, hBack, hxN, hdx, hyN, hdy⟩
    have hx : s.x ≤ pt.xPx := by rw [BitVec.le_def]; exact hxN
    have hy : s.y ≤ pt.yPx := by rw [BitVec.le_def]; exact hyN
    have hdxB : pt.xPx - s.x < s.width := by
      rw [BitVec.lt_def, bv32_sub_toNat_of_le pt.xPx s.x hxN]
      exact hdx
    have hdyB : pt.yPx - s.y < s.height := by
      rw [BitVec.lt_def, bv32_sub_toNat_of_le pt.yPx s.y hyN]
      exact hdy
    exact ⟨⟨⟨⟨⟨hAct, hBack⟩, hx⟩, hdxB⟩, hy⟩, hdyB⟩

private def accZLe (acc : TouchHitAux) (z : BitVec 32) : Prop :=
  match acc with
  | TouchHitAux.none => True
  | TouchHitAux.unique b => b.zOrder ≤ z ∧ (b.zOrder = z -> True)
  | TouchHitAux.ambiguous az => az < z

private theorem routeTouchHitTestAux_unique_inv (pt : TouchPoint)
    (surfaces : List SurfaceState) (acc : TouchHitAux) (hit : SurfaceState)
    (hAccValid : ∀ b, acc = TouchHitAux.unique b -> surfaceContainsPoint b pt = true)
    (hOk : routeTouchHitTestAux pt surfaces acc = TouchHitAux.unique hit) :
    ((∃ b, acc = TouchHitAux.unique b ∧ hit = b) ∨ hit ∈ surfaces) ∧
    surfaceContainsPoint hit pt = true ∧
    (∀ b, acc = TouchHitAux.unique b ->
      b.zOrder ≤ hit.zOrder ∧ (b.domainId ≠ hit.domainId -> b.zOrder < hit.zOrder)) ∧
    (∀ az, acc = TouchHitAux.ambiguous az -> az < hit.zOrder) ∧
    ∀ t, t ∈ surfaces -> surfaceContainsPoint t pt = true ->
      t.zOrder ≤ hit.zOrder ∧ (t.domainId ≠ hit.domainId -> t.zOrder < hit.zOrder) := by
  induction surfaces generalizing acc with
  | nil =>
    simp [routeTouchHitTestAux] at hOk
    subst hOk
    refine ⟨Or.inl ⟨hit, rfl, rfl⟩, hAccValid hit rfl, ?_, ?_, by simp⟩
    · intro b hb
      injection hb with heq
      subst heq
      exact ⟨by rw [BitVec.le_def]; exact Nat.le_refl _, fun hne => absurd rfl hne⟩
    · intro az haz; cases haz
  | cons s rest ih =>
    unfold routeTouchHitTestAux at hOk
    by_cases hs : surfaceContainsPoint s pt = true
    · simp only [hs, ↓reduceIte] at hOk
      cases acc with
      | none =>
        rcases ih (TouchHitAux.unique s)
          (fun _ h => by injection h with he; exact he ▸ hs) hOk with
          ⟨hMem, hCont, hB, _, hRest⟩
        have hsB := hB s rfl
        refine ⟨?_, hCont, ?_, ?_, ?_⟩
        · rcases hMem with ⟨b, hb, rfl⟩ | hIn
          · injection hb with heq; subst heq; exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem s hIn)
        · intro _ h; cases h
        · intro _ h; cases h
        · intro t ht htc
          rcases List.mem_cons.mp ht with rfl | hIn
          · exact hsB
          · exact hRest t hIn htc
      | unique b =>
        by_cases hgt : s.zOrder > b.zOrder
        · simp only [hgt, ↓reduceIte] at hOk
          rcases ih (TouchHitAux.unique s)
            (fun _ h => by injection h with he; exact he ▸ hs) hOk with
            ⟨hMem, hCont, hB, _, hRest⟩
          have hsB := hB s rfl
          refine ⟨?_, hCont, ?_, ?_, ?_⟩
          · rcases hMem with ⟨b', hb', rfl⟩ | hIn
            · injection hb' with heq; subst heq; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem s hIn)
          · intro b0 hb0
            injection hb0 with heq; subst heq
            rw [gt_iff_lt, BitVec.lt_def] at hgt
            have hle := hsB.1; rw [BitVec.le_def] at hle
            exact ⟨by rw [BitVec.le_def]; omega, fun _ => by rw [BitVec.lt_def]; omega⟩
          · intro _ h; cases h
          · intro t ht htc
            rcases List.mem_cons.mp ht with rfl | hIn
            · exact hsB
            · exact hRest t hIn htc
        · simp only [hgt, ↓reduceIte] at hOk
          by_cases hlt : s.zOrder < b.zOrder
          · simp only [hlt, ↓reduceIte] at hOk
            rcases ih (TouchHitAux.unique b)
              (fun _ h => by injection h with he; subst he; exact hAccValid b rfl) hOk with
              ⟨hMem, hCont, hB, _, hRest⟩
            have hbB := hB b rfl
            refine ⟨?_, hCont, ?_, ?_, ?_⟩
            · rcases hMem with ⟨b', hb', rfl⟩ | hIn
              · injection hb' with heq; subst heq; exact Or.inl ⟨b, rfl, rfl⟩
              · exact Or.inr (List.mem_cons_of_mem s hIn)
            · intro b0 hb0
              injection hb0 with heq; subst heq; exact hbB
            · intro _ h; cases h
            · intro t ht htc
              rcases List.mem_cons.mp ht with rfl | hIn
              · rw [BitVec.lt_def] at hlt
                have hle := hbB.1; rw [BitVec.le_def] at hle
                exact ⟨by rw [BitVec.le_def]; omega, fun _ => by rw [BitVec.lt_def]; omega⟩
              · exact hRest t hIn htc
          · simp only [hlt, ↓reduceIte] at hOk
            have hzEq : s.zOrder = b.zOrder := by
              rw [gt_iff_lt, BitVec.lt_def] at hgt
              rw [BitVec.lt_def] at hlt
              exact BitVec.eq_of_toNat_eq (by omega)
            by_cases hDomEq : (s.domainId == b.domainId) = true
            · simp only [hDomEq, ↓reduceIte] at hOk
              have hDom : s.domainId = b.domainId := beq_iff_eq.mp hDomEq
              rcases ih (TouchHitAux.unique s)
                (fun _ h => by injection h with he; exact he ▸ hs) hOk with
                ⟨hMem, hCont, hB, _, hRest⟩
              have hsB := hB s rfl
              refine ⟨?_, hCont, ?_, ?_, ?_⟩
              · rcases hMem with ⟨b', hb', rfl⟩ | hIn
                · injection hb' with heq; subst heq; exact Or.inr List.mem_cons_self
                · exact Or.inr (List.mem_cons_of_mem s hIn)
              · intro b0 hb0
                injection hb0 with heq; subst heq
                rw [← hzEq, ← hDom]; exact hsB
              · intro _ h; cases h
              · intro t ht htc
                rcases List.mem_cons.mp ht with rfl | hIn
                · exact hsB
                · exact hRest t hIn htc
            · simp only [hDomEq] at hOk
              rcases ih (TouchHitAux.ambiguous s.zOrder)
                (fun _ h => nomatch h) hOk with
                ⟨hMem, hCont, _, hAz, hRest⟩
              have hSlt : s.zOrder < hit.zOrder := hAz s.zOrder rfl
              refine ⟨?_, hCont, ?_, ?_, ?_⟩
              · rcases hMem with ⟨_, h, _⟩ | hIn
                · cases h
                · exact Or.inr (List.mem_cons_of_mem s hIn)
              · intro b0 hb0
                injection hb0 with heq; subst heq
                rw [← hzEq]
                exact ⟨by rw [BitVec.le_def]; rw [BitVec.lt_def] at hSlt; omega, fun _ => hSlt⟩
              · intro _ h; cases h
              · intro t ht htc
                rcases List.mem_cons.mp ht with rfl | hIn
                · exact ⟨by rw [BitVec.le_def]; rw [BitVec.lt_def] at hSlt; omega, fun _ => hSlt⟩
                · exact hRest t hIn htc
      | ambiguous z =>
        by_cases hgt : s.zOrder > z
        · simp only [hgt, ↓reduceIte] at hOk
          rcases ih (TouchHitAux.unique s)
            (fun _ h => by injection h with he; exact he ▸ hs) hOk with
            ⟨hMem, hCont, hB, _, hRest⟩
          have hsB := hB s rfl
          refine ⟨?_, hCont, ?_, ?_, ?_⟩
          · rcases hMem with ⟨b', hb', rfl⟩ | hIn
            · injection hb' with heq; subst heq; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem s hIn)
          · intro _ h; cases h
          · intro az haz
            injection haz with heq; subst heq
            rw [gt_iff_lt, BitVec.lt_def] at hgt
            have hle := hsB.1; rw [BitVec.le_def] at hle
            rw [BitVec.lt_def]; omega
          · intro t ht htc
            rcases List.mem_cons.mp ht with rfl | hIn
            · exact hsB
            · exact hRest t hIn htc
        · simp only [hgt, ↓reduceIte] at hOk
          rcases ih (TouchHitAux.ambiguous z)
            (fun _ h => nomatch h) hOk with
            ⟨hMem, hCont, _, hAz, hRest⟩
          refine ⟨?_, hCont, ?_, ?_, ?_⟩
          · rcases hMem with ⟨_, h, _⟩ | hIn
            · cases h
            · exact Or.inr (List.mem_cons_of_mem s hIn)
          · intro _ h; cases h
          · intro az haz
            injection haz with heq; subst heq; exact hAz z rfl
          · intro t ht htc
            rcases List.mem_cons.mp ht with rfl | hIn
            · have hzlt := hAz z rfl
              rw [gt_iff_lt, BitVec.lt_def] at hgt
              rw [BitVec.lt_def] at hzlt
              exact ⟨by rw [BitVec.le_def]; omega, fun _ => by rw [BitVec.lt_def]; omega⟩
            · exact hRest t hIn htc
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hOk
      rcases ih acc hAccValid hOk with
        ⟨hMem, hCont, hB, hAz, hRest⟩
      refine ⟨?_, hCont, hB, hAz, ?_⟩
      · rcases hMem with hAcc | hIn
        · exact Or.inl hAcc
        · exact Or.inr (List.mem_cons_of_mem s hIn)
      · intro t ht htc
        rcases List.mem_cons.mp ht with rfl | hIn
        · exact absurd htc hs
        · exact hRest t hIn htc

theorem routeTouchHitTest_sound (surfaces : List SurfaceState) (pt : TouchPoint) (hit : SurfaceState)
    (hOk : routeTouchHitTest surfaces pt = some hit) :
    hit ∈ surfaces ∧
    hit.active = true ∧
    hit.backingObjId ≠ 0#64 ∧
    surfaceContainsPoint hit pt = true ∧
    ∀ t, t ∈ surfaces -> surfaceContainsPoint t pt = true ->
      t.zOrder ≤ hit.zOrder ∧ (t.domainId ≠ hit.domainId -> t.zOrder < hit.zOrder) := by
  unfold routeTouchHitTest at hOk
  cases haux : routeTouchHitTestAux pt surfaces TouchHitAux.none with
  | none => simp [haux] at hOk
  | ambiguous _ => simp [haux] at hOk
  | unique s =>
    simp only [haux, Option.some.injEq] at hOk
    subst hOk
    rcases routeTouchHitTestAux_unique_inv pt surfaces TouchHitAux.none s
      (fun _ h => nomatch h) haux with
      ⟨hMem, hCont, _, _, hAll⟩
    have hIn : s ∈ surfaces := by
      rcases hMem with ⟨_, h, _⟩ | hm
      · cases h
      · exact hm
    have hNat := (surfaceContainsPoint_iff_nat s pt).mp hCont
    exact ⟨hIn, hNat.1, hNat.2.1, hCont, hAll⟩

theorem routeTouchHitTest_cross_domain_isolation (surfaces : List SurfaceState) (pt : TouchPoint)
    (hit other : SurfaceState)
    (hOk : routeTouchHitTest surfaces pt = some hit)
    (hMem : other ∈ surfaces)
    (hOtherDom : other.domainId ≠ hit.domainId)
    (hGeZ : other.zOrder ≥ hit.zOrder) :
    surfaceContainsPoint other pt = false := by
  rcases routeTouchHitTest_sound surfaces pt hit hOk with ⟨_, _, _, _, hAll⟩
  cases hc : surfaceContainsPoint other pt
  · rfl
  · have hStrict := (hAll other hMem hc).2 hOtherDom
    rw [BitVec.lt_def] at hStrict
    rw [ge_iff_le, BitVec.le_def] at hGeZ
    omega

theorem routeTouchHitTest_none_of_all_miss (surfaces : List SurfaceState) (pt : TouchPoint)
    (hAll : ∀ s, s ∈ surfaces -> surfaceContainsPoint s pt = false) :
    routeTouchHitTest surfaces pt = none := by
  unfold routeTouchHitTest
  have hAux : routeTouchHitTestAux pt surfaces TouchHitAux.none = TouchHitAux.none := by
    induction surfaces with
    | nil => rfl
    | cons s rest ih =>
      unfold routeTouchHitTestAux
      rw [hAll s List.mem_cons_self]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun t ht => hAll t (List.mem_cons_of_mem s ht))
  rw [hAux]

theorem routeTouchHitTest_never_returns_out_of_bounds (surfaces : List SurfaceState)
    (pt : TouchPoint) (other : SurfaceState)
    (hOob : surfaceContainsPoint other pt = false) :
    routeTouchHitTest surfaces pt ≠ some other := by
  intro hOk
  rcases routeTouchHitTest_sound surfaces pt other hOk with ⟨_, _, _, hCont, _⟩
  rw [hOob] at hCont
  cases hCont

theorem routeTouchHitTest_equal_z_cross_domain_rejected :
    let domA : SurfaceState := { baseFullscreenSurface with surfaceId := 1#32, domainId := 1#32, zOrder := 10#32 }
    let domB : SurfaceState := { baseFullscreenSurface with surfaceId := 2#32, domainId := 2#32, zOrder := 10#32 }
    routeTouchHitTest [domA, domB] { xPx := 100#32, yPx := 100#32 } = none ∧
    routeTouchHitTest [domB, domA] { xPx := 100#32, yPx := 100#32 } = none := by
  decide

theorem routeTouchHitTest_unbacked_surface_ignored :
    let ghost : SurfaceState := { baseFullscreenSurface with surfaceId := 99#32, domainId := 2#32, zOrder := 999#32, backingObjId := 0#64 }
    (routeTouchHitTest [baseFullscreenSurface, ghost] { xPx := 100#32, yPx := 100#32 }).map (·.surfaceId) = some 1#32 := by
  decide

def domainBTopRightPanel : SurfaceState :=
  { active := true
    surfaceId := 9#32
    domainId := 2#32
    x := 600#32
    y := 0#32
    width := 480#32
    height := 400#32
    strideBytes := 1920#32
    format := drmFormatXrgb8888
    isOpaque := true
    zOrder := 50#32
    backingObjId := 900#64
    dirty := false }

theorem routeTouchHitTest_domain_witness :
    (routeTouchHitTest [baseFullscreenSurface, domainBTopRightPanel] { xPx := 200#32, yPx := 200#32 }).map (·.domainId) = some 1#32 ∧
    (routeTouchHitTest [baseFullscreenSurface, domainBTopRightPanel] { xPx := 700#32, yPx := 100#32 }).map (·.domainId) = some 2#32 ∧
    routeTouchHitTest [domainBTopRightPanel] { xPx := 200#32, yPx := 200#32 } = none := by
  decide

end BraceMobile
