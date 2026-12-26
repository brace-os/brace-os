import BraceDex.StaveIrLowering

set_option autoImplicit false

namespace BraceDex

def maxHeapSlots : Nat := 128

def mteTagMin : Nat := 1

def mteTagMax : Nat := 15

def maxGenEpoch : Nat := 0xFFFF

def maxParcelBytes : Nat := 4096

def maxParcelCaps : Nat := 16

def maxJniLocalRefs : Nat := 64

def maxJniGlobalRefs : Nat := 64

def maxJniFrameDepth : Nat := 16

def zSplitDivider : Nat := 300

def zSystemHud : Nat := 1000

theorem maxHeapSlots_pos : 0 < maxHeapSlots := by decide

theorem mteTagRange_valid : mteTagMin ≤ mteTagMax := by decide

theorem zSplitDivider_lt_zSystemHud : zSplitDivider < zSystemHud := by decide

structure DecodedHandle where
  slotIdx : Nat
  genEpoch : Nat
  mteTag : Nat
  deriving DecidableEq, Repr

structure HeapSlot where
  occupied : Bool
  quarantined : Bool
  genEpoch : Nat
  mteTag : Nat
  isOldGen : Bool
  refChildren : List (BitVec 64)
  marked : Bool
  deriving DecidableEq, Repr

private def packHandleNat (slotIdx genEpoch mteTag : Nat) : Nat :=
  slotIdx ||| (genEpoch <<< 32) ||| (mteTag <<< 48)

private theorem packHandleNat_lt_pow64 (s g t : Nat)
    (hs : s < maxHeapSlots) (hg : g ≤ maxGenEpoch) (ht : t ≤ mteTagMax) :
    packHandleNat s g t < 2 ^ 64 := by
  have hs32 : s < 2 ^ 32 := by unfold maxHeapSlots at hs; omega
  have hg16 : g < 2 ^ 16 := by unfold maxGenEpoch at hg; omega
  have ht4 : t < 2 ^ 4 := by unfold mteTagMax at ht; omega
  have hgShift : g <<< 32 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have htShift : t <<< 48 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have hs64 : s < 2 ^ 64 := by omega
  unfold packHandleNat
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hs64 hgShift) htShift

private theorem testBit_packHandleNat_slot (s g t i : Nat)
    (hi : i < 32) :
    (packHandleNat s g t).testBit i = s.testBit i := by
  unfold packHandleNat
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have h32 : ¬ (32 ≤ i) := by omega
  have h48 : ¬ (48 ≤ i) := by omega
  simp [h32, h48]

private theorem testBit_packHandleNat_epoch (s g t i : Nat)
    (hs : s < 2 ^ 32) (hi : i < 16) :
    (packHandleNat s g t).testBit (32 + i) = g.testBit i := by
  unfold packHandleNat
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hsBit : s.testBit (32 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
  have h32 : 32 ≤ 32 + i := by omega
  have h48 : ¬ (48 ≤ 32 + i) := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp [hsBit, h32, h48, hsub]

private theorem testBit_packHandleNat_tag (s g t i : Nat)
    (hs : s < 2 ^ 32) (hg : g < 2 ^ 16) (hi : i < 4) :
    (packHandleNat s g t).testBit (48 + i) = t.testBit i := by
  unfold packHandleNat
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hsBit : s.testBit (48 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
  have h32 : 32 ≤ 48 + i := by omega
  have hsub32 : 48 + i - 32 = 16 + i := by omega
  have hgBit : g.testBit (16 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by omega)))
  have h48 : 48 ≤ 48 + i := by omega
  have hsub48 : 48 + i - 48 = i := by omega
  simp [hsBit, h32, hsub32, hgBit, h48, hsub48]

private theorem testBit_packHandleNat_high (s g t i : Nat)
    (hs : s < 2 ^ 32) (hg : g < 2 ^ 16) (ht : t < 16) :
    (packHandleNat s g t).testBit (52 + i) = false := by
  unfold packHandleNat
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hsBit : s.testBit (52 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
  have h32 : 32 ≤ 52 + i := by omega
  have hsub32 : 52 + i - 32 = 20 + i := by omega
  have hgBit : g.testBit (20 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by omega)))
  have h48 : 48 ≤ 52 + i := by omega
  have hsub48 : 52 + i - 48 = 4 + i := by omega
  have htBit : t.testBit (4 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht (by
      have h16 : (16 : Nat) = 2 ^ 4 := by decide
      rw [h16]
      exact Nat.pow_le_pow_right (by decide) (by omega)))
  simp [hsBit, h32, hsub32, hgBit, h48, hsub48, htBit]

private theorem extract_slot_packHandleNat (s g t : Nat) (hs : s < 2 ^ 32) :
    packHandleNat s g t &&& 0xFFFFFFFF = s := by
  have hMask : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · simp [hi, testBit_packHandleNat_slot s g t i hi]
  · have hsBit : s.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hsBit]

private theorem extract_epoch_packHandleNat (s g t : Nat) (hs : s < 2 ^ 32) (hg : g < 2 ^ 16) :
    (packHandleNat s g t >>> 32) &&& 0xFFFF = g := by
  have hMask : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 16
  · simp [hi, Nat.testBit_shiftRight, testBit_packHandleNat_epoch s g t i hs hi]
  · have hgBit : g.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hgBit]

private theorem extract_tag_packHandleNat (s g t : Nat) (hs : s < 2 ^ 32) (hg : g < 2 ^ 16) (ht : t < 16) :
    (packHandleNat s g t >>> 48) &&& 0xF = t := by
  have hMask : (0xF : Nat) = 2 ^ 4 - 1 := by decide
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · simp [hi, Nat.testBit_shiftRight, testBit_packHandleNat_tag s g t i hs hg hi]
  · have htBit : t.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht (by
        have h16 : (16 : Nat) = 2 ^ 4 := by decide
        rw [h16]
        exact Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, htBit]

private theorem extract_high_packHandleNat (s g t : Nat) (hs : s < 2 ^ 32) (hg : g < 2 ^ 16) (ht : t < 16) :
    packHandleNat s g t >>> 52 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.zero_testBit]
  exact testBit_packHandleNat_high s g t i hs hg ht

def encodeHandle (slotIdx genEpoch mteTag : Nat) : Option (BitVec 64) :=
  if slotIdx < maxHeapSlots && genEpoch ≤ maxGenEpoch && mteTagMin ≤ mteTag && mteTag ≤ mteTagMax then
    some (BitVec.ofNat 64 (packHandleNat slotIdx genEpoch mteTag))
  else
    none

def decodeHandle (h : BitVec 64) : Option DecodedHandle :=
  if h == nullObjHandle then
    none
  else
    let raw := h.toNat
    let slotIdx := raw &&& 0xFFFFFFFF
    let genEpoch := (raw >>> 32) &&& 0xFFFF
    let mteTag := (raw >>> 48) &&& 0xF
    let highBits := raw >>> 52
    if highBits == 0 && mteTagMin ≤ mteTag && mteTag ≤ mteTagMax && slotIdx < maxHeapSlots then
      some { slotIdx := slotIdx, genEpoch := genEpoch, mteTag := mteTag }
    else
      none

theorem decodeHandle_null : decodeHandle nullObjHandle = none := by
  simp [decodeHandle]

theorem decodeHandle_zero_tag (h : BitVec 64) (hz : (h.toNat >>> 48) &&& 0xF = 0) :
    decodeHandle h = none := by
  unfold decodeHandle
  by_cases hnull : h == nullObjHandle
  · simp [hnull]
  · simp [hnull, hz, mteTagMin]

theorem encodeHandle_ne_null (s g t : Nat) (h : BitVec 64)
    (he : encodeHandle s g t = some h) :
    h ≠ nullObjHandle := by
  unfold encodeHandle at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he; subst he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hs32 : s < 2 ^ 32 := by unfold maxHeapSlots at hcond; omega
    have hg16 : g < 2 ^ 16 := by unfold maxGenEpoch at hcond; omega
    have ht16 : t < 16 := by unfold mteTagMax at hcond; omega
    have hlt := packHandleNat_lt_pow64 s g t hcond.1.1.1 hcond.1.1.2 hcond.2
    intro heq
    have hnat : (BitVec.ofNat 64 (packHandleNat s g t)).toNat = 0 := by rw [heq]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
    have htag := extract_tag_packHandleNat s g t hs32 hg16 ht16
    rw [hnat] at htag
    simp at htag
    have htMin := hcond.1.2
    unfold mteTagMin at htMin
    omega
  · simp at he

theorem encodeHandle_decodeHandle_roundtrip (s g t : Nat) (h : BitVec 64)
    (he : encodeHandle s g t = some h) :
    decodeHandle h = some { slotIdx := s, genEpoch := g, mteTag := t } := by
  have hne : h ≠ nullObjHandle := encodeHandle_ne_null s g t h he
  unfold encodeHandle at he
  split at he
  · rename_i hcond
    simp only [Option.some.injEq] at he; subst he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hs32 : s < 2 ^ 32 := by unfold maxHeapSlots at hcond; omega
    have hg16 : g < 2 ^ 16 := by unfold maxGenEpoch at hcond; omega
    have ht16 : t < 16 := by unfold mteTagMax at hcond; omega
    have hlt := packHandleNat_lt_pow64 s g t hcond.1.1.1 hcond.1.1.2 hcond.2
    unfold decodeHandle
    have hbeq : (BitVec.ofNat 64 (packHandleNat s g t) == nullObjHandle) = false := by simp [hne]
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [extract_slot_packHandleNat s g t hs32,
        extract_epoch_packHandleNat s g t hs32 hg16,
        extract_tag_packHandleNat s g t hs32 hg16 ht16,
        extract_high_packHandleNat s g t hs32 hg16 ht16]
    simp [hcond.1.1.1, hcond.1.2, hcond.2]
  · simp at he

theorem decodeHandle_encodeHandle_roundtrip (h : BitVec 64) (d : DecodedHandle)
    (hd : decodeHandle h = some d) :
    encodeHandle d.slotIdx d.genEpoch d.mteTag = some h := by
  unfold decodeHandle at hd
  split at hd
  · simp at hd
  · dsimp only at hd
    split at hd
    · rename_i _ hcond
      simp only [Option.some.injEq] at hd; subst hd
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      have hhigh := hcond.1.1.1
      have htMin := hcond.1.1.2
      have htMax := hcond.1.2
      have hs := hcond.2
      have hg : (h.toNat >>> 32) &&& 0xFFFF ≤ maxGenEpoch := by
        have hMask : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
        rw [hMask, Nat.and_two_pow_sub_one_eq_mod]; unfold maxGenEpoch; omega
      unfold encodeHandle
      have hok : ((h.toNat &&& 0xFFFFFFFF < maxHeapSlots) &&
        ((h.toNat >>> 32) &&& 0xFFFF ≤ maxGenEpoch) &&
        (mteTagMin ≤ (h.toNat >>> 48) &&& 0xF) &&
        ((h.toNat >>> 48) &&& 0xF ≤ mteTagMax)) = true := by
        simp [hs, hg, htMin, htMax]
      simp only [hok, ↓reduceIte, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      have hnatEq : packHandleNat (h.toNat &&& 0xFFFFFFFF) ((h.toNat >>> 32) &&& 0xFFFF)
          ((h.toNat >>> 48) &&& 0xF) = h.toNat := by
        apply Nat.eq_of_testBit_eq
        intro i
        have hslotLt : h.toNat &&& 0xFFFFFFFF < 2 ^ 32 := by unfold maxHeapSlots at hs; omega
        have hepochLt : (h.toNat >>> 32) &&& 0xFFFF < 2 ^ 16 := by unfold maxGenEpoch at hg; omega
        have htagLt : (h.toNat >>> 48) &&& 0xF < 16 := by unfold mteTagMax at htMax; omega
        by_cases h1 : i < 32
        · rw [testBit_packHandleNat_slot _ _ _ i h1]
          have hMask : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
          rw [hMask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]; simp [h1]
        · by_cases h2 : i < 48
          · have hk : i = 32 + (i - 32) := by omega
            have hki : i - 32 < 16 := by omega
            rw [hk, testBit_packHandleNat_epoch _ _ _ (i - 32) hslotLt hki]
            have hMask : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
            rw [hMask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
            simp [hki, Nat.testBit_shiftRight]
          · by_cases h3 : i < 52
            · have hk : i = 48 + (i - 48) := by omega
              have hki : i - 48 < 4 := by omega
              rw [hk, testBit_packHandleNat_tag _ _ _ (i - 48) hslotLt hepochLt hki]
              have hMask : (0xF : Nat) = 2 ^ 4 - 1 := by decide
              rw [hMask, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
              simp [hki, Nat.testBit_shiftRight]
            · have hk : i = 52 + (i - 52) := by omega
              rw [hk, testBit_packHandleNat_high _ _ _ (i - 52) hslotLt hepochLt htagLt]
              have hz := congrArg (fun n => n.testBit (i - 52)) hhigh
              rw [Nat.testBit_shiftRight, Nat.zero_testBit] at hz
              exact hz.symm
      rw [BitVec.toNat_ofNat, hnatEq, Nat.mod_eq_of_lt h.isLt]
    · simp at hd

theorem encodeHandle_injective (s1 g1 t1 s2 g2 t2 : Nat) (h : BitVec 64)
    (he1 : encodeHandle s1 g1 t1 = some h)
    (he2 : encodeHandle s2 g2 t2 = some h) :
    s1 = s2 ∧ g1 = g2 ∧ t1 = t2 := by
  have hd1 := encodeHandle_decodeHandle_roundtrip s1 g1 t1 h he1
  have hd2 := encodeHandle_decodeHandle_roundtrip s2 g2 t2 h he2
  rw [hd1] at hd2
  simp only [Option.some.injEq, DecodedHandle.mk.injEq] at hd2
  exact hd2

theorem encodeHandle_rejects_bad_slot (s g t : Nat) (hs : s ≥ maxHeapSlots) :
    encodeHandle s g t = none := by
  unfold encodeHandle
  have h : ¬ (s < maxHeapSlots) := by omega
  simp only [decide_eq_false h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem encodeHandle_rejects_bad_tag (s g t : Nat) (ht : t < mteTagMin ∨ t > mteTagMax) :
    encodeHandle s g t = none := by
  unfold encodeHandle
  cases ht with
  | inl hlt =>
    have h : ¬ (mteTagMin ≤ t) := by omega
    simp only [decide_eq_false h, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | inr hgt =>
    have h : ¬ (t ≤ mteTagMax) := by omega
    simp only [decide_eq_false h, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

def rotateMteTag (t : Nat) : Nat :=
  if t < mteTagMin || t ≥ mteTagMax then mteTagMin else t + 1

theorem rotateMteTag_in_bounds (t : Nat) :
    mteTagMin ≤ rotateMteTag t ∧ rotateMteTag t ≤ mteTagMax := by
  unfold rotateMteTag
  split
  · decide
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at h
    unfold mteTagMin mteTagMax at *; omega

theorem rotateMteTag_ne_self (t : Nat) : rotateMteTag t ≠ t := by
  unfold rotateMteTag
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    unfold mteTagMin mteTagMax at *; omega
  · omega

def getSlot (heap : List HeapSlot) (idx : Nat) : Option HeapSlot :=
  heap[idx]?

def setSlot (heap : List HeapSlot) (idx : Nat) (slot : HeapSlot) : List HeapSlot :=
  heap.set idx slot

def derefSlot (heap : List HeapSlot) (h : BitVec 64) : Option HeapSlot :=
  match decodeHandle h with
  | none => none
  | some d =>
    match getSlot heap d.slotIdx with
    | none => none
    | some slot =>
      if slot.occupied && !slot.quarantined && slot.genEpoch == d.genEpoch && slot.mteTag == d.mteTag then
        some slot
      else
        none

def reclaimSlotData (slot : HeapSlot) : HeapSlot :=
  if slot.genEpoch < maxGenEpoch then
    let nextEpoch := slot.genEpoch + 1
    { occupied := false
      quarantined := decide (nextEpoch ≥ maxGenEpoch)
      genEpoch := nextEpoch
      mteTag := rotateMteTag slot.mteTag
      isOldGen := false
      refChildren := []
      marked := false }
  else
    { occupied := false
      quarantined := true
      genEpoch := slot.genEpoch
      mteTag := slot.mteTag
      isOldGen := false
      refChildren := []
      marked := false }

def reclaimSlot (heap : List HeapSlot) (idx : Nat) : Option (List HeapSlot) :=
  match getSlot heap idx with
  | none => none
  | some slot =>
    if slot.occupied && !slot.quarantined && slot.genEpoch < maxGenEpoch then
      some (setSlot heap idx (reclaimSlotData slot))
    else
      none

def reallocReclaimedSlot (heap : List HeapSlot) (idx : Nat) (isOld : Bool) : Option (List HeapSlot) :=
  if idx < maxHeapSlots then
    match getSlot heap idx with
    | none => none
    | some slot =>
      if !slot.occupied && !slot.quarantined && slot.genEpoch < maxGenEpoch &&
          mteTagMin ≤ slot.mteTag && slot.mteTag ≤ mteTagMax then
        let live : HeapSlot := {
          occupied := true
          quarantined := false
          genEpoch := slot.genEpoch
          mteTag := slot.mteTag
          isOldGen := isOld
          refChildren := []
          marked := false
        }
        some (setSlot heap idx live)
      else
        none
  else
    none

theorem derefSlot_null (heap : List HeapSlot) :
    derefSlot heap nullObjHandle = none := by
  simp [derefSlot, decodeHandle_null]

theorem reclaimSlot_exhaustion_rejected (heap : List HeapSlot) (idx : Nat) (slot : HeapSlot)
    (hget : getSlot heap idx = some slot) (hexh : slot.genEpoch ≥ maxGenEpoch) :
    reclaimSlot heap idx = none := by
  unfold reclaimSlot; rw [hget]
  have hnot : ¬ (slot.genEpoch < maxGenEpoch) := by omega
  simp [hnot]

theorem reallocReclaimedSlot_rejects_oob_slot (heap : List HeapSlot) (idx : Nat) (isOld : Bool)
    (hoob : idx ≥ maxHeapSlots) :
    reallocReclaimedSlot heap idx isOld = none := by
  unfold reallocReclaimedSlot
  have hnot : ¬ (idx < maxHeapSlots) := by omega
  simp [hnot]

theorem reallocReclaimedSlot_rejects_quarantined (heap : List HeapSlot) (idx : Nat)
    (slot : HeapSlot) (isOld : Bool)
    (hget : getSlot heap idx = some slot) (hq : slot.quarantined = true) :
    reallocReclaimedSlot heap idx isOld = none := by
  unfold reallocReclaimedSlot
  by_cases hlt : idx < maxHeapSlots
  · simp [hlt, hget, hq]
  · simp [hlt]

theorem reallocReclaimedSlot_rejects_maxEpoch (heap : List HeapSlot) (idx : Nat)
    (slot : HeapSlot) (isOld : Bool)
    (hget : getSlot heap idx = some slot) (hexh : slot.genEpoch ≥ maxGenEpoch) :
    reallocReclaimedSlot heap idx isOld = none := by
  unfold reallocReclaimedSlot
  by_cases hlt : idx < maxHeapSlots
  · have hnot : ¬ (slot.genEpoch < maxGenEpoch) := by omega
    simp [hlt, hget, hnot]
  · simp [hlt]

theorem reclaimSlot_advances_epoch_and_tag (heap heap' : List HeapSlot) (idx : Nat) (oldSlot : HeapSlot)
    (hget : getSlot heap idx = some oldSlot)
    (hrec : reclaimSlot heap idx = some heap') :
    ∃ newSlot,
      getSlot heap' idx = some newSlot ∧
      newSlot.occupied = false ∧
      newSlot.genEpoch = oldSlot.genEpoch + 1 ∧
      newSlot.mteTag = rotateMteTag oldSlot.mteTag ∧
      newSlot.mteTag ≠ oldSlot.mteTag ∧
      mteTagMin ≤ newSlot.mteTag ∧
      newSlot.mteTag ≤ mteTagMax := by
  have hidxLt : idx < heap.length := by
    unfold getSlot at hget; exact (List.getElem?_eq_some_iff.mp hget).1
  unfold reclaimSlot at hrec; rw [hget] at hrec; dsimp only at hrec
  split at hrec
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.some.injEq] at hrec; subst hrec
    refine ⟨reclaimSlotData oldSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold getSlot setSlot; simp [hidxLt]
    · simp [reclaimSlotData, hcond.2]
    · simp [reclaimSlotData, hcond.2]
    · simp [reclaimSlotData, hcond.2]
    · simp [reclaimSlotData, hcond.2, rotateMteTag_ne_self]
    · simp [reclaimSlotData, hcond.2, (rotateMteTag_in_bounds _).1]
    · simp [reclaimSlotData, hcond.2, (rotateMteTag_in_bounds _).2]
  · simp at hrec

theorem reclaimSlot_invalidates_old_handle (heap heap' : List HeapSlot) (h : BitVec 64)
    (d : DecodedHandle) (oldSlot : HeapSlot)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some oldSlot)
    (hrec : reclaimSlot heap d.slotIdx = some heap') :
    derefSlot heap' h = none := by
  have hget : getSlot heap d.slotIdx = some oldSlot := by
    unfold derefSlot at hderef; rw [hd] at hderef
    cases hg : getSlot heap d.slotIdx with
    | none => simp [hg] at hderef
    | some s =>
      simp only [hg] at hderef
      split at hderef
      · simp only [Option.some.injEq] at hderef; rw [hderef]
      · simp at hderef
  obtain ⟨newSlot, hget', hocc, _, _, _, _, _⟩ :=
    reclaimSlot_advances_epoch_and_tag heap heap' d.slotIdx oldSlot hget hrec
  unfold derefSlot; rw [hd]; dsimp only; rw [hget']; simp [hocc]

theorem reallocReclaimedSlot_still_rejects_old_handle
    (heap heap' heap'' : List HeapSlot) (h : BitVec 64) (d : DecodedHandle) (oldSlot : HeapSlot)
    (isOld : Bool)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some oldSlot)
    (hrec : reclaimSlot heap d.slotIdx = some heap')
    (halloc : reallocReclaimedSlot heap' d.slotIdx isOld = some heap'') :
    derefSlot heap'' h = none := by
  have hgetAndMatch : getSlot heap d.slotIdx = some oldSlot ∧
      oldSlot.genEpoch = d.genEpoch ∧ oldSlot.mteTag = d.mteTag := by
    unfold derefSlot at hderef; rw [hd] at hderef
    cases hg : getSlot heap d.slotIdx with
    | none => simp [hg] at hderef
    | some s =>
      simp only [hg] at hderef
      split at hderef
      · rename_i hm
        simp only [Option.some.injEq] at hderef; subst hderef
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact ⟨rfl, hm.1.2, hm.2⟩
      · simp at hderef
  obtain ⟨hget, hepoch, htag⟩ := hgetAndMatch
  obtain ⟨newSlot, hget', _, hnewEpoch, _, htagNe, _, _⟩ :=
    reclaimSlot_advances_epoch_and_tag heap heap' d.slotIdx oldSlot hget hrec
  have hidxLt' : d.slotIdx < heap'.length := by
    unfold getSlot at hget'; exact (List.getElem?_eq_some_iff.mp hget').1
  unfold reallocReclaimedSlot at halloc
  split at halloc
  · rw [hget'] at halloc; dsimp only at halloc
    split at halloc
    · simp only [Option.some.injEq] at halloc; subst halloc
      unfold derefSlot; rw [hd]; dsimp only; unfold getSlot setSlot
      simp only [List.getElem?_set_self hidxLt']
      have hneEpoch : newSlot.genEpoch ≠ d.genEpoch := by omega
      have hneTag : newSlot.mteTag ≠ d.mteTag := by rw [← htag]; exact htagNe
      simp [hneEpoch, hneTag]
    · simp at halloc
  · simp at halloc

theorem reclaimSlot_preserves_other_handle (heap heap' : List HeapSlot) (idx : Nat)
    (h : BitVec 64) (d : DecodedHandle)
    (hd : decodeHandle h = some d)
    (hne : d.slotIdx ≠ idx)
    (hrec : reclaimSlot heap idx = some heap') :
    derefSlot heap' h = derefSlot heap h := by
  unfold reclaimSlot at hrec
  cases hg : getSlot heap idx with
  | none => simp [hg] at hrec
  | some slot =>
    rw [hg] at hrec; dsimp only at hrec
    split at hrec
    · simp only [Option.some.injEq] at hrec; subst hrec
      unfold derefSlot; rw [hd]; dsimp only; unfold getSlot setSlot
      rw [List.getElem?_set_ne (Ne.symm hne)]
    · simp at hrec

theorem staleHandleAttackWitness :
    ∃ (heap heap' heap'' : List HeapSlot) (h : BitVec 64) (slot : HeapSlot),
      encodeHandle 0 1 3 = some h ∧
      derefSlot heap h = some slot ∧
      reclaimSlot heap 0 = some heap' ∧
      derefSlot heap' h = none ∧
      reallocReclaimedSlot heap' 0 false = some heap'' ∧
      derefSlot heap'' h = none := by
  let s0 : HeapSlot := {
    occupied := true, quarantined := false, genEpoch := 1, mteTag := 3,
    isOldGen := false, refChildren := [], marked := false
  }
  let h : BitVec 64 := BitVec.ofNat 64 (packHandleNat 0 1 3)
  let s1 := reclaimSlotData s0
  let s2 : HeapSlot := {
    occupied := true, quarantined := false, genEpoch := 2, mteTag := 4,
    isOldGen := false, refChildren := [], marked := false
  }
  refine ⟨[s0], [s1], [s2], h, s0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def getCard (cards : List Bool) (idx : Nat) : Bool :=
  cards[idx]?.getD false

def setCard (cards : List Bool) (idx : Nat) (dirty : Bool) : List Bool :=
  cards.set idx dirty

def validCardTable (heap : List HeapSlot) (cards : List Bool) : Bool :=
  decide (heap.length ≤ cards.length)

def writeFieldWithBarrier (heap : List HeapSlot) (cards : List Bool)
    (parentIdx : Nat) (childHandle : BitVec 64) : Option (List HeapSlot × List Bool) :=
  if parentIdx < heap.length && parentIdx < cards.length then
    match getSlot heap parentIdx, derefSlot heap childHandle with
    | some parent, some child =>
      if parent.occupied && !parent.quarantined then
        let updatedParent := { parent with refChildren := childHandle :: parent.refChildren }
        let heap' := setSlot heap parentIdx updatedParent
        let cards' :=
          if parent.isOldGen && !child.isOldGen then
            setCard cards parentIdx true
          else
            cards
        some (heap', cards')
      else
        none
    | _, _ => none
  else
    none

def writeFieldNoBarrier (heap : List HeapSlot) (cards : List Bool)
    (parentIdx : Nat) (childHandle : BitVec 64) : Option (List HeapSlot × List Bool) :=
  match getSlot heap parentIdx, derefSlot heap childHandle with
  | some parent, some _ =>
    let updatedParent := { parent with refChildren := childHandle :: parent.refChildren }
    some (setSlot heap parentIdx updatedParent, cards)
  | _, _ => none

theorem writeFieldWithBarrier_rejects_short_cards
    (heap : List HeapSlot) (cards : List Bool) (parentIdx : Nat) (childHandle : BitVec 64)
    (hshort : parentIdx ≥ cards.length) :
    writeFieldWithBarrier heap cards parentIdx childHandle = none := by
  unfold writeFieldWithBarrier
  have hnot : ¬ (parentIdx < cards.length) := by omega
  simp [hnot]

theorem writeFieldWithBarrier_sets_card_old_to_young
    (heap heap' : List HeapSlot) (cards cards' : List Bool)
    (parentIdx : Nat) (childHandle : BitVec 64) (parent child : HeapSlot)
    (hparent : getSlot heap parentIdx = some parent)
    (hchild : derefSlot heap childHandle = some child)
    (hOld : parent.isOldGen = true)
    (hYoung : child.isOldGen = false)
    (hw : writeFieldWithBarrier heap cards parentIdx childHandle = some (heap', cards')) :
    getCard cards' parentIdx = true := by
  unfold writeFieldWithBarrier at hw
  split at hw
  · rename_i hbounds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
    rw [hparent, hchild] at hw; dsimp only at hw
    split at hw
    · simp only [Option.some.injEq, Prod.mk.injEq] at hw
      rw [← hw.2]; simp [hOld, hYoung, getCard, setCard, hbounds.2]
    · simp at hw
  · simp at hw

theorem writeFieldWithBarrier_rejects_stale_child
    (heap : List HeapSlot) (cards : List Bool) (parentIdx : Nat) (staleHandle : BitVec 64)
    (hstale : derefSlot heap staleHandle = none) :
    writeFieldWithBarrier heap cards parentIdx staleHandle = none := by
  unfold writeFieldWithBarrier
  split
  · rw [hstale]
    cases getSlot heap parentIdx <;> rfl
  · rfl

theorem stale_refChild_handle_rejected_after_reclaim_realloc :
    ∃ (heap heap' heap'' : List HeapSlot) (childH : BitVec 64) (parentSlot : HeapSlot),
      encodeHandle 1 1 2 = some childH ∧
      parentSlot.refChildren = [childH] ∧
      reclaimSlot heap 1 = some heap' ∧
      reallocReclaimedSlot heap' 1 false = some heap'' ∧
      derefSlot heap childH ≠ none ∧
      derefSlot heap'' childH = none := by
  let childH : BitVec 64 := BitVec.ofNat 64 (packHandleNat 1 1 2)
  let p0 : HeapSlot := {
    occupied := true, quarantined := false, genEpoch := 1, mteTag := 1,
    isOldGen := true, refChildren := [childH], marked := false
  }
  let c0 : HeapSlot := {
    occupied := true, quarantined := false, genEpoch := 1, mteTag := 2,
    isOldGen := false, refChildren := [], marked := false
  }
  let c1 := reclaimSlotData c0
  let c2 : HeapSlot := {
    occupied := true, quarantined := false, genEpoch := 2, mteTag := 3,
    isOldGen := false, refChildren := [], marked := false
  }
  refine ⟨[p0, c0], [p0, c1], [p0, c2], childH, p0, by decide, rfl, by decide, by decide, by decide, by decide⟩

def decodeLiveChildren (heap : List HeapSlot) (handles : List (BitVec 64)) : List Nat :=
  handles.filterMap fun h =>
    match decodeHandle h, derefSlot heap h with
    | some d, some _ => some d.slotIdx
    | _, _ => none

theorem decodeLiveChildren_length_le (heap : List HeapSlot) (handles : List (BitVec 64)) :
    (decodeLiveChildren heap handles).length ≤ handles.length := by
  unfold decodeLiveChildren
  exact List.length_filterMap_le _ _

theorem mem_decodeLiveChildren_of_edge (heap : List HeapSlot) (handles : List (BitVec 64))
    (ch : BitVec 64) (d : DecodedHandle) (sv : HeapSlot)
    (hmem : ch ∈ handles) (hd : decodeHandle ch = some d) (hderef : derefSlot heap ch = some sv) :
    d.slotIdx ∈ decodeLiveChildren heap handles := by
  unfold decodeLiveChildren
  rw [List.mem_filterMap]
  exact ⟨ch, hmem, by simp [hd, hderef]⟩

def setMarked (heap : List HeapSlot) (idx : Nat) : List HeapSlot :=
  match getSlot heap idx with
  | none => heap
  | some slot => setSlot heap idx { slot with marked := true }

def unmarkedOccupiedCount (heap : List HeapSlot) : Nat :=
  heap.foldl (fun acc s => if s.occupied && !s.quarantined && !s.marked then acc + 1 else acc) 0

def unmarkedEdgeCount (heap : List HeapSlot) : Nat :=
  heap.foldl (fun acc s => if s.occupied && !s.quarantined && !s.marked then acc + s.refChildren.length else acc) 0

def markFuelBound (heap : List HeapSlot) (worklist : List Nat) : Nat :=
  worklist.length + unmarkedOccupiedCount heap + unmarkedEdgeCount heap

def markWorklist (fuel : Nat) (heap : List HeapSlot) (worklist : List Nat) : List HeapSlot :=
  match fuel with
  | 0 => heap
  | fuel' + 1 =>
    match worklist with
    | [] => heap
    | idx :: rest =>
      match getSlot heap idx with
      | none => markWorklist fuel' heap rest
      | some slot =>
        if !slot.occupied || slot.quarantined || slot.marked then
          markWorklist fuel' heap rest
        else
          let heap' := setMarked heap idx
          let children := decodeLiveChildren heap slot.refChildren
          markWorklist fuel' heap' (children ++ rest)

theorem setMarked_preserves_length (heap : List HeapSlot) (idx : Nat) :
    (setMarked heap idx).length = heap.length := by
  unfold setMarked
  cases getSlot heap idx <;> simp [setSlot]

theorem markWorklist_preserves_length (fuel : Nat) (heap : List HeapSlot) (worklist : List Nat) :
    (markWorklist fuel heap worklist).length = heap.length := by
  induction fuel generalizing heap worklist with
  | zero => rfl
  | succ fuel' ih =>
    cases worklist with
    | nil => rfl
    | cons idx rest =>
      simp only [markWorklist]
      cases getSlot heap idx with
      | none => exact ih heap rest
      | some slot =>
        dsimp only
        split
        · exact ih heap rest
        · rw [ih, setMarked_preserves_length]

theorem setMarked_preserves_metadata (heap : List HeapSlot) (targetIdx i : Nat) (s : HeapSlot)
    (hget : getSlot heap i = some s) :
    ∃ s', getSlot (setMarked heap targetIdx) i = some s' ∧
      s'.occupied = s.occupied ∧
      s'.quarantined = s.quarantined ∧
      s'.genEpoch = s.genEpoch ∧
      s'.mteTag = s.mteTag ∧
      s'.isOldGen = s.isOldGen ∧
      s'.refChildren = s.refChildren ∧
      (s.marked = true → s'.marked = true) := by
  unfold setMarked
  cases ht : getSlot heap targetIdx with
  | none => exact ⟨s, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩
  | some tSlot =>
    by_cases heq : targetIdx = i
    · subst heq
      rw [hget] at ht; simp only [Option.some.injEq] at ht; subst ht
      have hlt : targetIdx < heap.length := by
        unfold getSlot at hget; exact (List.getElem?_eq_some_iff.mp hget).1
      refine ⟨{ s with marked := true }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      unfold getSlot setSlot; simp [hlt]
    · refine ⟨s, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩
      unfold getSlot setSlot; rw [List.getElem?_set_ne heq]; exact hget

theorem markWorklist_monotone (fuel : Nat) (heap : List HeapSlot) (worklist : List Nat)
    (i : Nat) (s : HeapSlot)
    (hget : getSlot heap i = some s) :
    ∃ s', getSlot (markWorklist fuel heap worklist) i = some s' ∧
      s'.occupied = s.occupied ∧
      s'.quarantined = s.quarantined ∧
      s'.genEpoch = s.genEpoch ∧
      s'.mteTag = s.mteTag ∧
      s'.isOldGen = s.isOldGen ∧
      s'.refChildren = s.refChildren ∧
      (s.marked = true → s'.marked = true) := by
  induction fuel generalizing heap worklist s with
  | zero => exact ⟨s, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩
  | succ fuel' ih =>
    cases worklist with
    | nil => exact ⟨s, hget, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩
    | cons idx rest =>
      simp only [markWorklist]
      cases ht : getSlot heap idx with
      | none => exact ih heap rest s hget
      | some tSlot =>
        dsimp only
        split
        · exact ih heap rest s hget
        · obtain ⟨sm, hsmGet, hocc, hq, hepoch, htag, hold, href, hmark⟩ :=
            setMarked_preserves_metadata heap idx i s hget
          obtain ⟨sf, hsfGet, hocc2, hq2, hepoch2, htag2, hold2, href2, hmark2⟩ :=
            ih (setMarked heap idx) (decodeLiveChildren heap tSlot.refChildren ++ rest) sm hsmGet
          exact ⟨sf, hsfGet, hocc2.trans hocc, hq2.trans hq, hepoch2.trans hepoch,
            htag2.trans htag, hold2.trans hold, href2.trans href, fun hm => hmark2 (hmark hm)⟩

private theorem foldl_sum_add (f : HeapSlot → Nat) :
    ∀ (xs : List HeapSlot) (init : Nat),
      xs.foldl (fun acc s => acc + f s) init = init + xs.foldl (fun acc s => acc + f s) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_sum_add f xs (init + f x), foldl_sum_add f xs (f x)]
    omega

private theorem foldl_cond_eq_sum (p : HeapSlot → Bool) (w : HeapSlot → Nat) (xs : List HeapSlot) :
    xs.foldl (fun acc s => if p s then acc + w s else acc) 0 =
    xs.foldl (fun acc s => acc + (if p s then w s else 0)) 0 := by
  have aux : ∀ (ys : List HeapSlot) (init : Nat),
      ys.foldl (fun acc s => if p s then acc + w s else acc) init =
      ys.foldl (fun acc s => acc + (if p s then w s else 0)) init := by
    intro ys
    induction ys with
    | nil => intro init; rfl
    | cons y ys ih =>
      intro init
      simp only [List.foldl_cons]
      cases p y <;> simp [ih]
  exact aux xs 0

private theorem sum_set_drop (f : HeapSlot → Nat) :
    ∀ (xs : List HeapSlot) (idx : Nat) (old new : HeapSlot),
      xs[idx]? = some old →
      f new ≤ f old →
      (xs.set idx new).foldl (fun acc s => acc + f s) 0 + (f old - f new) =
      xs.foldl (fun acc s => acc + f s) 0
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, old, new, h, hle => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    rw [← h] at hle ⊢
    simp only [List.set_cons_zero, List.foldl_cons, Nat.zero_add]
    rw [foldl_sum_add f xs (f new), foldl_sum_add f xs (f x)]
    omega
  | x :: xs, k + 1, old, new, h, hle => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, List.foldl_cons, Nat.zero_add]
    rw [foldl_sum_add f (xs.set k new) (f x), foldl_sum_add f xs (f x)]
    have ih := sum_set_drop f xs k old new h hle
    omega

private theorem unmarkedOccupiedCount_setMarked_drop (heap : List HeapSlot) (idx : Nat) (slot : HeapSlot)
    (hget : getSlot heap idx = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false) (hm : slot.marked = false) :
    unmarkedOccupiedCount (setMarked heap idx) + 1 = unmarkedOccupiedCount heap := by
  unfold unmarkedOccupiedCount setMarked
  rw [hget]
  let f : HeapSlot → Nat := fun s => if s.occupied && !s.quarantined && !s.marked then 1 else 0
  have h1 := foldl_cond_eq_sum (fun s => s.occupied && !s.quarantined && !s.marked) (fun _ => 1)
    (setSlot heap idx { slot with marked := true })
  have h2 := foldl_cond_eq_sum (fun s => s.occupied && !s.quarantined && !s.marked) (fun _ => 1) heap
  rw [h1, h2]
  have hfOld : f slot = 1 := by simp [f, hocc, hq, hm]
  have hfNew : f { slot with marked := true } = 0 := by simp [f]
  have hdrop := sum_set_drop f heap idx slot { slot with marked := true } hget (by simp [hfOld, hfNew])
  rw [hfOld, hfNew] at hdrop
  simpa [f, setSlot] using hdrop

private theorem unmarkedEdgeCount_setMarked_drop (heap : List HeapSlot) (idx : Nat) (slot : HeapSlot)
    (hget : getSlot heap idx = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false) (hm : slot.marked = false) :
    unmarkedEdgeCount (setMarked heap idx) + slot.refChildren.length = unmarkedEdgeCount heap := by
  unfold unmarkedEdgeCount setMarked
  rw [hget]
  let f : HeapSlot → Nat := fun s => if s.occupied && !s.quarantined && !s.marked then s.refChildren.length else 0
  have h1 := foldl_cond_eq_sum (fun s => s.occupied && !s.quarantined && !s.marked) (fun s => s.refChildren.length)
    (setSlot heap idx { slot with marked := true })
  have h2 := foldl_cond_eq_sum (fun s => s.occupied && !s.quarantined && !s.marked) (fun s => s.refChildren.length) heap
  rw [h1, h2]
  have hfOld : f slot = slot.refChildren.length := by simp [f, hocc, hq, hm]
  have hfNew : f { slot with marked := true } = 0 := by simp [f]
  have hdrop := sum_set_drop f heap idx slot { slot with marked := true } hget (by simp [hfOld, hfNew])
  rw [hfOld, hfNew] at hdrop
  simpa [f, setSlot] using hdrop

def isMarkedSlot (heap : List HeapSlot) (idx : Nat) : Prop :=
  ∃ s, getSlot heap idx = some s ∧ s.occupied = true ∧ s.quarantined = false ∧ s.marked = true

def edgeStep (heap : List HeapSlot) (u v : Nat) : Prop :=
  ∃ su ch d sv,
    getSlot heap u = some su ∧
    su.occupied = true ∧
    su.quarantined = false ∧
    ch ∈ su.refChildren ∧
    decodeHandle ch = some d ∧
    d.slotIdx = v ∧
    derefSlot heap ch = some sv ∧
    sv.occupied = true ∧
    sv.quarantined = false

def markClosureInv (heap : List HeapSlot) (worklist : List Nat) : Prop :=
  ∀ u v, isMarkedSlot heap u → edgeStep heap u v → isMarkedSlot heap v ∨ v ∈ worklist

theorem markWorklist_sound_complete (fuel : Nat) (heap : List HeapSlot) (worklist : List Nat)
    (hfuel : markFuelBound heap worklist ≤ fuel)
    (hinv : markClosureInv heap worklist) :
    (∀ r ∈ worklist, ∀ s, getSlot heap r = some s → s.occupied = true → s.quarantined = false →
      isMarkedSlot (markWorklist fuel heap worklist) r) ∧
    (∀ u v, isMarkedSlot (markWorklist fuel heap worklist) u →
      edgeStep (markWorklist fuel heap worklist) u v →
      isMarkedSlot (markWorklist fuel heap worklist) v) := by
  induction fuel generalizing heap worklist with
  | zero =>
    unfold markFuelBound at hfuel
    have hnil : worklist = [] := by
      cases worklist with
      | nil => rfl
      | cons _ _ => simp at hfuel
    rw [hnil] at hinv ⊢
    refine ⟨(fun _ hr => nomatch hr), ?_⟩
    intro u v hu he
    rcases hinv u v hu he with hm | hw
    · exact hm
    · cases hw
  | succ fuel' ih =>
    cases worklist with
    | nil =>
      refine ⟨(fun _ hr => nomatch hr), ?_⟩
      intro u v hu he
      rcases hinv u v hu he with hm | hw
      · exact hm
      · cases hw
    | cons idx rest =>
      simp only [markWorklist]
      cases hget : getSlot heap idx with
      | none =>
        have hfuel' : markFuelBound heap rest ≤ fuel' := by
          unfold markFuelBound at hfuel ⊢; simp at hfuel; omega
        have hinv' : markClosureInv heap rest := by
          intro u v hu he
          rcases hinv u v hu he with hm | hw
          · exact Or.inl hm
          · rcases List.mem_cons.mp hw with rfl | hrest
            · rcases he with ⟨_, _, _, sv, _, _, _, _, hd, hslot, hdv, _, _⟩
              unfold derefSlot at hdv; rw [hd] at hdv; dsimp only at hdv
              rw [hslot, hget] at hdv; simp at hdv
            · exact Or.inr hrest
        obtain ⟨hroots, hclosed⟩ := ih heap rest hfuel' hinv'
        refine ⟨?_, hclosed⟩
        intro r hr s hrs hocc hq
        rcases List.mem_cons.mp hr with rfl | hrest
        · rw [hget] at hrs; simp at hrs
        · exact hroots r hrest s hrs hocc hq
      | some slot =>
        dsimp only
        by_cases hskip : (!slot.occupied || slot.quarantined || slot.marked) = true
        · rw [ite_eq_left hskip]
          have hfuel' : markFuelBound heap rest ≤ fuel' := by
            unfold markFuelBound at hfuel ⊢; simp at hfuel; omega
          have hinv' : markClosureInv heap rest := by
            intro u v hu he
            rcases hinv u v hu he with hm | hw
            · exact Or.inl hm
            · rcases List.mem_cons.mp hw with rfl | hrest
              · rcases he with ⟨_, _, _, sv, _, _, _, _, hd, hslot, hdv, hvo, hvq⟩
                unfold derefSlot at hdv; rw [hd] at hdv; dsimp only at hdv
                rw [hslot, hget] at hdv; dsimp only at hdv
                split at hdv
                · simp only [Option.some.injEq] at hdv; subst hdv
                  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
                  rcases hskip with (hno | hqu) | hmk
                  · rw [hno] at hvo; cases hvo
                  · rw [hqu] at hvq; cases hvq
                  · exact Or.inl ⟨slot, hget, hvo, hvq, hmk⟩
                · simp at hdv
              · exact Or.inr hrest
          obtain ⟨hroots, hclosed⟩ := ih heap rest hfuel' hinv'
          refine ⟨?_, hclosed⟩
          intro r hr s hrs hocc hq
          rcases List.mem_cons.mp hr with rfl | hrest
          · rw [hget] at hrs; simp only [Option.some.injEq] at hrs; subst hrs
            have hmk : slot.marked = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
              rcases hskip with (hno | hqu) | hmk
              · rw [hno] at hocc; cases hocc
              · rw [hqu] at hq; cases hq
              · exact hmk
            obtain ⟨sf, hsf, hsfo, hsfq, _, _, _, _, hsfm⟩ :=
              markWorklist_monotone fuel' heap rest r slot hget
            exact ⟨sf, hsf, hsfo.trans hocc, hsfq.trans hq, hsfm hmk⟩
          · exact hroots r hrest s hrs hocc hq
        · rw [ite_eq_right hskip]
          have hocc : slot.occupied = true := by
            cases ho : slot.occupied
            · simp [ho] at hskip
            · rfl
          have hq : slot.quarantined = false := by
            cases hqt : slot.quarantined
            · rfl
            · simp [hqt] at hskip
          have hmf : slot.marked = false := by
            cases hmt : slot.marked
            · rfl
            · simp [hmt] at hskip
          let heap' := setMarked heap idx
          let children := decodeLiveChildren heap slot.refChildren
          have hoccDrop := unmarkedOccupiedCount_setMarked_drop heap idx slot hget hocc hq hmf
          have hedgeDrop := unmarkedEdgeCount_setMarked_drop heap idx slot hget hocc hq hmf
          have hchLe : children.length ≤ slot.refChildren.length :=
            decodeLiveChildren_length_le heap slot.refChildren
          have hfuel' : markFuelBound heap' (children ++ rest) ≤ fuel' := by
            unfold markFuelBound at hfuel ⊢
            simp only [List.length_cons, List.length_append] at hfuel ⊢
            change children.length + rest.length + unmarkedOccupiedCount (setMarked heap idx) +
              unmarkedEdgeCount (setMarked heap idx) ≤ fuel'
            omega
          have hlt : idx < heap.length := by
            unfold getSlot at hget; exact (List.getElem?_eq_some_iff.mp hget).1
          have hnewGet : getSlot heap' idx = some { slot with marked := true } := by
            change getSlot (setMarked heap idx) idx = some { slot with marked := true }
            unfold setMarked
            rw [hget]
            unfold getSlot setSlot
            simp [hlt]
          have hidxMarked : isMarkedSlot heap' idx :=
            ⟨{ slot with marked := true }, hnewGet, hocc, hq, rfl⟩
          have hderef_iff : ∀ ch, (∃ sv, derefSlot heap' ch = some sv) ↔ (∃ sv, derefSlot heap ch = some sv) := by
            intro ch
            unfold derefSlot
            cases hd : decodeHandle ch with
            | none => simp
            | some d =>
              dsimp only
              by_cases heq : d.slotIdx = idx
              · rw [heq, hnewGet, hget]
                simp [hocc, hq]
              · have hne : getSlot heap' d.slotIdx = getSlot heap d.slotIdx := by
                  change getSlot (setMarked heap idx) d.slotIdx = getSlot heap d.slotIdx
                  unfold setMarked
                  rw [hget]
                  unfold getSlot setSlot
                  exact List.getElem?_set_ne (Ne.symm heq)
                rw [hne]
          have hinv' : markClosureInv heap' (children ++ rest) := by
            intro u v hu he
            by_cases huEq : u = idx
            · rcases he with ⟨su, ch, d, sv, hsu, _, _, hchMem, hd, hslot, hdv, _, _⟩
              rw [huEq, hnewGet] at hsu
              have hsuEq : su = { slot with marked := true } := Option.some.inj hsu.symm
              subst hsuEq
              obtain ⟨svOrig, hdvOrig⟩ := (hderef_iff ch).mp ⟨sv, hdv⟩
              have hvMem : v ∈ children := by
                rw [← hslot]
                exact mem_decodeLiveChildren_of_edge heap slot.refChildren ch d svOrig hchMem hd hdvOrig
              exact Or.inr (List.mem_append_left rest hvMem)
            · rcases hu with ⟨su0, hsu0, hsu0o, hsu0q, hsu0m⟩
              have hsuOrig : getSlot heap u = some su0 := by
                have hne : getSlot heap' u = getSlot heap u := by
                  change getSlot (setMarked heap idx) u = getSlot heap u
                  unfold setMarked
                  rw [hget]
                  unfold getSlot setSlot
                  exact List.getElem?_set_ne (Ne.symm huEq)
                rw [← hne]; exact hsu0
              rcases he with ⟨su1, ch, d, sv, hsu1, h1o, h1q, hchMem, hd, hslot, hdv, hvo, hvq⟩
              have hsu1Eq : su1 = su0 := Option.some.inj (hsu1.symm.trans hsu0)
              rw [hsu1Eq] at hchMem
              obtain ⟨svOrig, hdvOrig⟩ := (hderef_iff ch).mp ⟨sv, hdv⟩
              have hvOrigProps : svOrig.occupied = true ∧ svOrig.quarantined = false := by
                unfold derefSlot at hdvOrig; rw [hd] at hdvOrig; dsimp only at hdvOrig
                cases hgv : getSlot heap d.slotIdx with
                | none => simp [hgv] at hdvOrig
                | some s0 =>
                  rw [hgv] at hdvOrig; dsimp only at hdvOrig
                  split at hdvOrig
                  · rename_i hm
                    simp only [Option.some.injEq] at hdvOrig; subst hdvOrig
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
                    exact ⟨hm.1.1.1, hm.1.1.2⟩
                  · simp at hdvOrig
              have heOrig : edgeStep heap u v :=
                ⟨su0, ch, d, svOrig, hsuOrig, hsu0o, hsu0q, hchMem, hd, hslot, hdvOrig, hvOrigProps.1, hvOrigProps.2⟩
              rcases hinv u v ⟨su0, hsuOrig, hsu0o, hsu0q, hsu0m⟩ heOrig with hm | hw
              · rcases hm with ⟨sv0, hsv0, hsv0o, hsv0q, hsv0m⟩
                obtain ⟨sv', hsv', hso', hsq', _, _, _, _, hsm'⟩ :=
                  setMarked_preserves_metadata heap idx v sv0 hsv0
                exact Or.inl ⟨sv', hsv', hso'.trans hsv0o, hsq'.trans hsv0q, hsm' hsv0m⟩
              · rcases List.mem_cons.mp hw with rfl | hrest
                · exact Or.inl hidxMarked
                · exact Or.inr (List.mem_append_right children hrest)
          obtain ⟨hroots, hclosed⟩ := ih heap' (children ++ rest) hfuel' hinv'
          refine ⟨?_, hclosed⟩
          intro r hr s hrs hsocc hsq
          rcases List.mem_cons.mp hr with rfl | hrest
          · obtain ⟨sf, hsf, hsfo, hsfq, _, _, _, _, hsfm⟩ :=
              markWorklist_monotone fuel' heap' (children ++ rest) r { slot with marked := true } hnewGet
            exact ⟨sf, hsf, hsfo.trans hocc, hsfq.trans hq, hsfm rfl⟩
          · obtain ⟨sm, hsmGet, hmo, hmq, _, _, _, _, _⟩ :=
              setMarked_preserves_metadata heap idx r s hrs
            exact hroots r (List.mem_append_right children hrest) sm hsmGet (hmo.trans hsocc) (hmq.trans hsq)

inductive Reachable (heap : List HeapSlot) (roots : List Nat) : Nat → Prop where
  | root (r : Nat) (hr : r ∈ roots) (s : HeapSlot) (hg : getSlot heap r = some s)
      (ho : s.occupied = true) (hq : s.quarantined = false) : Reachable heap roots r
  | step (u v : Nat) (hru : Reachable heap roots u) (he : edgeStep heap u v) : Reachable heap roots v

theorem markWorklist_marks_all_reachable (fuel : Nat) (heap : List HeapSlot) (roots : List Nat)
    (hunmarked : ∀ i s, getSlot heap i = some s → s.marked = false)
    (hfuel : markFuelBound heap roots ≤ fuel) :
    ∀ target, Reachable heap roots target → isMarkedSlot (markWorklist fuel heap roots) target := by
  have hinv0 : markClosureInv heap roots := by
    intro u _ hu _
    rcases hu with ⟨su, hsu, _, _, hsm⟩
    have hf := hunmarked u su hsu
    rw [hsm] at hf; cases hf
  obtain ⟨hroots, hclosed⟩ := markWorklist_sound_complete fuel heap roots hfuel hinv0
  have hpresEdge : ∀ u v, edgeStep heap u v → edgeStep (markWorklist fuel heap roots) u v := by
    intro u v he
    rcases he with ⟨su, ch, d, sv, hsu, hso, hsq, hchMem, hd, hslot, hdv, hvo, hvq⟩
    obtain ⟨su', hsu', huo', huq', _, _, _, hur', _⟩ :=
      markWorklist_monotone fuel heap roots u su hsu
    have hdv' : ∃ sv', derefSlot (markWorklist fuel heap roots) ch = some sv' ∧
        sv'.occupied = true ∧ sv'.quarantined = false := by
      unfold derefSlot at hdv ⊢; rw [hd] at hdv ⊢; dsimp only at hdv ⊢
      cases hg : getSlot heap d.slotIdx with
      | none => simp [hg] at hdv
      | some s0 =>
        rw [hg] at hdv; dsimp only at hdv
        split at hdv
        · rename_i hm
          simp only [Option.some.injEq] at hdv; subst hdv
          obtain ⟨sv', hsv', hso', hsq', hse', hst', _, _, _⟩ :=
            markWorklist_monotone fuel heap roots d.slotIdx s0 hg
          rw [hsv']; dsimp only
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          refine ⟨sv', ?_, hso'.trans hvo, hsq'.trans hvq⟩
          simp [hso', hsq', hse', hst', hm.1.1.1, hm.1.1.2, hm.1.2, hm.2]
        · simp at hdv
    obtain ⟨sv', hdv', hvo', hvq'⟩ := hdv'
    refine ⟨su', ch, d, sv', hsu', huo'.trans hso, huq'.trans hsq, ?_, hd, hslot, hdv', hvo', hvq'⟩
    rw [hur']; exact hchMem
  intro target hreach
  induction hreach with
  | root r hr s hg ho hq => exact hroots r hr s hg ho hq
  | step u v _ he ih => exact hclosed u v ih (hpresEdge u v he)

def dirtyCardRoots (heap : List HeapSlot) (cards : List Bool) : List Nat :=
  (List.range cards.length).flatMap fun idx =>
    if getCard cards idx then
      match getSlot heap idx with
      | some slot =>
        if slot.occupied && !slot.quarantined && slot.isOldGen then
          decodeLiveChildren heap slot.refChildren
        else
          []
      | none => []
    else
      []

def sweepSlot (slot : HeapSlot) : HeapSlot :=
  if slot.occupied && !slot.quarantined && slot.marked then
    { slot with marked := false }
  else if slot.occupied && !slot.quarantined && !slot.marked then
    reclaimSlotData slot
  else
    slot

def sweepHeap (heap : List HeapSlot) : List HeapSlot :=
  heap.map sweepSlot

def sweepYoungHeap (heap : List HeapSlot) : List HeapSlot :=
  heap.map fun slot =>
    if slot.isOldGen then
      { slot with marked := false }
    else
      sweepSlot slot

def minorGcFuelBound (heap : List HeapSlot) (cards : List Bool) (roots : List Nat) : Nat :=
  markFuelBound heap (roots ++ dirtyCardRoots heap cards)

def minorGc (fuel : Nat) (heap : List HeapSlot) (cards : List Bool) (roots : List Nat) : List HeapSlot :=
  let cardRoots := dirtyCardRoots heap cards
  let markedHeap := markWorklist fuel heap (roots ++ cardRoots)
  sweepYoungHeap markedHeap

theorem sweepHeap_maxEpoch_quarantines (heap : List HeapSlot) (i : Nat) (slot : HeapSlot)
    (hget : getSlot heap i = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false)
    (hmark : slot.marked = false) (hexh : slot.genEpoch ≥ maxGenEpoch) :
    ∃ s', getSlot (sweepHeap heap) i = some s' ∧
      s'.occupied = false ∧ s'.quarantined = true ∧
      s'.genEpoch = slot.genEpoch ∧ s'.mteTag = slot.mteTag ∧
      reallocReclaimedSlot (sweepHeap heap) i false = none := by
  have hnot : ¬ (slot.genEpoch < maxGenEpoch) := by omega
  have hsw : getSlot (sweepHeap heap) i = some (reclaimSlotData slot) := by
    unfold getSlot sweepHeap at *
    rw [List.getElem?_map, hget]
    simp [sweepSlot, hocc, hq, hmark]
  refine ⟨reclaimSlotData slot, hsw, ?_, ?_, ?_, ?_, ?_⟩
  · simp [reclaimSlotData, hnot]
  · simp [reclaimSlotData, hnot]
  · simp [reclaimSlotData, hnot]
  · simp [reclaimSlotData, hnot]
  · exact reallocReclaimedSlot_rejects_quarantined (sweepHeap heap) i (reclaimSlotData slot) false hsw
      (by simp [reclaimSlotData, hnot])

theorem sweepYoungHeap_maxEpoch_quarantines (heap : List HeapSlot) (i : Nat) (slot : HeapSlot)
    (hget : getSlot heap i = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false)
    (hold : slot.isOldGen = false) (hmark : slot.marked = false)
    (hexh : slot.genEpoch ≥ maxGenEpoch) :
    ∃ s', getSlot (sweepYoungHeap heap) i = some s' ∧
      s'.occupied = false ∧ s'.quarantined = true ∧
      s'.genEpoch = slot.genEpoch ∧ s'.mteTag = slot.mteTag ∧
      reallocReclaimedSlot (sweepYoungHeap heap) i false = none := by
  have hnot : ¬ (slot.genEpoch < maxGenEpoch) := by omega
  have hsw : getSlot (sweepYoungHeap heap) i = some (reclaimSlotData slot) := by
    unfold getSlot sweepYoungHeap at *
    rw [List.getElem?_map, hget]
    simp [hold, sweepSlot, hocc, hq, hmark]
  refine ⟨reclaimSlotData slot, hsw, ?_, ?_, ?_, ?_, ?_⟩
  · simp [reclaimSlotData, hnot]
  · simp [reclaimSlotData, hnot]
  · simp [reclaimSlotData, hnot]
  · simp [reclaimSlotData, hnot]
  · exact reallocReclaimedSlot_rejects_quarantined (sweepYoungHeap heap) i (reclaimSlotData slot) false hsw
      (by simp [reclaimSlotData, hnot])

theorem sweepHeap_realloc_rejects_old_handle (heap : List HeapSlot) (h : BitVec 64)
    (d : DecodedHandle) (oldSlot : HeapSlot)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some oldSlot)
    (hmark : oldSlot.marked = false) :
    derefSlot (sweepHeap heap) h = none ∧
    reallocReclaimedSlot (sweepHeap heap) d.slotIdx false = none ∨
    (∃ heap'', reallocReclaimedSlot (sweepHeap heap) d.slotIdx false = some heap'' ∧
      derefSlot heap'' h = none) := by
  have hgm : getSlot heap d.slotIdx = some oldSlot ∧ oldSlot.occupied = true ∧
      oldSlot.quarantined = false ∧ oldSlot.genEpoch = d.genEpoch ∧ oldSlot.mteTag = d.mteTag := by
    unfold derefSlot at hderef; rw [hd] at hderef
    cases hg : getSlot heap d.slotIdx with
    | none => simp [hg] at hderef
    | some s =>
      simp only [hg] at hderef
      split at hderef
      · rename_i hm
        simp only [Option.some.injEq] at hderef; subst hderef
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
        exact ⟨rfl, hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩
      · simp at hderef
  obtain ⟨hget, hocc, hq, hepoch, htag⟩ := hgm
  have hsw : getSlot (sweepHeap heap) d.slotIdx = some (reclaimSlotData oldSlot) := by
    unfold getSlot sweepHeap at *; rw [List.getElem?_map, hget]
    simp [sweepSlot, hocc, hq, hmark]
  by_cases hlt : oldSlot.genEpoch < maxGenEpoch
  · by_cases hre : (reallocReclaimedSlot (sweepHeap heap) d.slotIdx false) = none
    · exact Or.inl ⟨by
        unfold derefSlot; rw [hd]; dsimp only; rw [hsw]
        simp [reclaimSlotData, hlt], hre⟩
    · right
      cases ha : reallocReclaimedSlot (sweepHeap heap) d.slotIdx false with
      | none => exact absurd ha hre
      | some heap'' =>
        refine ⟨heap'', rfl, ?_⟩
        unfold reallocReclaimedSlot at ha
        split at ha
        · rw [hsw] at ha; dsimp only at ha
          split at ha
          · simp only [Option.some.injEq] at ha; subst ha
            have hidxLt : d.slotIdx < (sweepHeap heap).length := by
              unfold getSlot at hsw; exact (List.getElem?_eq_some_iff.mp hsw).1
            unfold derefSlot; rw [hd]; dsimp only; unfold getSlot setSlot
            simp only [List.getElem?_set_self hidxLt]
            have hneEpoch : (reclaimSlotData oldSlot).genEpoch ≠ d.genEpoch := by
              simp [reclaimSlotData, hlt]; omega
            simp [hneEpoch]
          · simp at ha
        · simp at ha
  · left
    refine ⟨?_, ?_⟩
    · unfold derefSlot; rw [hd]; dsimp only; rw [hsw]
      simp [reclaimSlotData, hlt]
    · exact reallocReclaimedSlot_rejects_quarantined (sweepHeap heap) d.slotIdx
        (reclaimSlotData oldSlot) false hsw (by simp [reclaimSlotData, hlt])

def iterSweepHeap : Nat → List HeapSlot → List HeapSlot
  | 0, h => h
  | n + 1, h => iterSweepHeap n (sweepHeap h)

theorem sweepHeap_no_mte_wrap_aba_15_cycles :
    let s0 : HeapSlot := {
      occupied := true, quarantined := false, genEpoch := maxGenEpoch, mteTag := 1,
      isOldGen := false, refChildren := [], marked := false
    }
    let staleH : BitVec 64 := BitVec.ofNat 64 (packHandleNat 0 maxGenEpoch 1)
    let after1 := sweepHeap [s0]
    let after15 := iterSweepHeap 15 [s0]
    derefSlot [s0] staleH = some s0 ∧
    derefSlot after1 staleH = none ∧
    reallocReclaimedSlot after1 0 false = none ∧
    derefSlot after15 staleH = none ∧
    reallocReclaimedSlot after15 0 false = none := by
  decide

theorem sweepHeap_preserves_marked (heap : List HeapSlot) (i : Nat) (slot : HeapSlot)
    (hget : getSlot heap i = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false) (hmark : slot.marked = true) :
    getSlot (sweepHeap heap) i = some { slot with marked := false } := by
  unfold getSlot sweepHeap at *; rw [List.getElem?_map, hget]; simp [sweepSlot, hocc, hq, hmark]

theorem sweepHeap_reclaims_unmarked (heap : List HeapSlot) (i : Nat) (slot : HeapSlot)
    (hget : getSlot heap i = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false) (hmark : slot.marked = false) :
    ∃ s', getSlot (sweepHeap heap) i = some s' ∧ s'.occupied = false := by
  unfold getSlot sweepHeap at *; rw [List.getElem?_map, hget]; simp [sweepSlot, hocc, hq, hmark]
  simp [reclaimSlotData]; split <;> rfl

theorem sweepYoungHeap_preserves_marked (heap : List HeapSlot) (i : Nat) (slot : HeapSlot)
    (hget : getSlot heap i = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false) (hmark : slot.marked = true) :
    getSlot (sweepYoungHeap heap) i = some { slot with marked := false } := by
  unfold getSlot sweepYoungHeap at *; rw [List.getElem?_map, hget]
  cases hold : slot.isOldGen <;> simp [sweepSlot, hocc, hq, hmark, hold]

theorem minorGc_preserves_all_reachable (fuel : Nat) (heap : List HeapSlot) (cards : List Bool)
    (roots : List Nat) (target : Nat)
    (hunmarked : ∀ i s, getSlot heap i = some s → s.marked = false)
    (hfuel : minorGcFuelBound heap cards roots ≤ fuel)
    (hreach : Reachable heap (roots ++ dirtyCardRoots heap cards) target) :
    ∃ s', getSlot (minorGc fuel heap cards roots) target = some s' ∧
      s'.occupied = true ∧ s'.quarantined = false := by
  unfold minorGc
  have hmk := markWorklist_marks_all_reachable fuel heap (roots ++ dirtyCardRoots heap cards)
    hunmarked hfuel target hreach
  rcases hmk with ⟨s, hs, hso, hsq, hsm⟩
  refine ⟨{ s with marked := false }, sweepYoungHeap_preserves_marked _ target s hs hso hsq hsm, hso, hsq⟩

theorem missingBarrier_counterexample :
    ∃ (heapNoB heapWithB : List HeapSlot) (cardsNoB cardsWithB : List Bool),
      let childH : BitVec 64 := BitVec.ofNat 64 (packHandleNat 1 1 2)
      let oldParent : HeapSlot := {
        occupied := true, quarantined := false, genEpoch := 1, mteTag := 1,
        isOldGen := true, refChildren := [], marked := false
      }
      let youngChild : HeapSlot := {
        occupied := true, quarantined := false, genEpoch := 1, mteTag := 2,
        isOldGen := false, refChildren := [], marked := false
      }
      writeFieldNoBarrier [oldParent, youngChild] [false, false] 0 childH = some (heapNoB, cardsNoB) ∧
      writeFieldWithBarrier [oldParent, youngChild] [false, false] 0 childH = some (heapWithB, cardsWithB) ∧
      getCard cardsNoB 0 = false ∧
      getCard cardsWithB 0 = true ∧
      (getSlot (minorGc 8 heapNoB cardsNoB []) 1).map (·.occupied) = some false ∧
      (getSlot (minorGc 8 heapWithB cardsWithB []) 1).map (·.occupied) = some true := by
  let childH : BitVec 64 := BitVec.ofNat 64 (packHandleNat 1 1 2)
  let oldParent : HeapSlot := {
    occupied := true, quarantined := false, genEpoch := 1, mteTag := 1,
    isOldGen := true, refChildren := [], marked := false
  }
  let youngChild : HeapSlot := {
    occupied := true, quarantined := false, genEpoch := 1, mteTag := 2,
    isOldGen := false, refChildren := [], marked := false
  }
  let updatedParent : HeapSlot := { oldParent with refChildren := [childH] }
  refine ⟨[updatedParent, youngChild], [updatedParent, youngChild], [false, false], [true, false],
    by decide, by decide, by decide, by decide, by decide, by decide⟩

structure SafepointState where
  remainingFuel : Nat
  pollCount : Nat
  safepointReached : Bool
  deriving DecidableEq, Repr

def safepointPollStep (s : SafepointState) : SafepointState :=
  if s.safepointReached then s
  else if s.remainingFuel ≤ 1 then
    { remainingFuel := 0, pollCount := s.pollCount + 1, safepointReached := true }
  else
    { remainingFuel := s.remainingFuel - 1, pollCount := s.pollCount + 1, safepointReached := false }

def runSafepointLoop (steps : Nat) (s : SafepointState) : SafepointState :=
  match steps with
  | 0 => s
  | steps' + 1 => runSafepointLoop steps' (safepointPollStep s)

theorem safepointPollStep_budget_invariant (s : SafepointState) (limit : Nat)
    (hinv : s.pollCount + s.remainingFuel ≤ limit)
    (hpos : s.safepointReached = false → 0 < s.remainingFuel) :
    (safepointPollStep s).pollCount + (safepointPollStep s).remainingFuel ≤ limit ∧
      ((safepointPollStep s).safepointReached = false → 0 < (safepointPollStep s).remainingFuel) := by
  unfold safepointPollStep
  split
  · exact ⟨hinv, hpos⟩
  · rename_i hnot
    have hf : s.safepointReached = false := by
      cases hr : s.safepointReached
      · rfl
      · exact absurd hr hnot
    have hp := hpos hf
    split
    · exact ⟨by dsimp only; omega, fun h => by cases h⟩
    · exact ⟨by dsimp only; omega, fun _ => by dsimp only; omega⟩

theorem runSafepointLoop_pollCount_le (steps safepointFuel : Nat) :
    let init : SafepointState := { remainingFuel := safepointFuel, pollCount := 0, safepointReached := false }
    0 < safepointFuel →
    (runSafepointLoop steps init).pollCount ≤ safepointFuel := by
  intro init hpos
  have aux : ∀ n s,
      s.pollCount + s.remainingFuel ≤ safepointFuel →
      (s.safepointReached = false → 0 < s.remainingFuel) →
      (runSafepointLoop n s).pollCount ≤ safepointFuel := by
    intro n
    induction n with
    | zero => intro s hinv _; unfold runSafepointLoop; omega
    | succ n' ih =>
      intro s hinv hp; unfold runSafepointLoop
      obtain ⟨hinv', hp'⟩ := safepointPollStep_budget_invariant s safepointFuel hinv hp
      exact ih (safepointPollStep s) hinv' hp'
  exact aux steps init (by simp [init]) (fun _ => hpos)

theorem runSafepointLoop_reaches_safepoint (steps : Nat) (s : SafepointState)
    (hreach : s.safepointReached = true ∨ s.remainingFuel ≤ steps)
    (hpos : s.safepointReached = false → 0 < s.remainingFuel) :
    (runSafepointLoop steps s).safepointReached = true := by
  induction steps generalizing s with
  | zero =>
    unfold runSafepointLoop
    cases hreach with
    | inl h => exact h
    | inr h =>
      cases hs : s.safepointReached
      · have hp := hpos hs; omega
      · rfl
  | succ steps' ih =>
    unfold runSafepointLoop
    apply ih
    · unfold safepointPollStep
      split
      · exact Or.inl (by assumption)
      · split
        · exact Or.inl rfl
        · right; dsimp only
          have hle : s.remainingFuel ≤ steps' + 1 := by
            cases hreach with
            | inl h => exact absurd h (by assumption)
            | inr hr => exact hr
          omega
    · unfold safepointPollStep
      split
      · exact hpos
      · split
        · intro hf; cases hf
        · intro _; dsimp only; omega

theorem runSafepointLoop_terminates_within_fuel (safepointFuel : Nat) (hpos : 0 < safepointFuel) :
    let init : SafepointState := { remainingFuel := safepointFuel, pollCount := 0, safepointReached := false }
    (runSafepointLoop safepointFuel init).safepointReached = true ∧
    (runSafepointLoop safepointFuel init).pollCount ≤ safepointFuel := by
  refine ⟨?_, runSafepointLoop_pollCount_le safepointFuel safepointFuel hpos⟩
  exact runSafepointLoop_reaches_safepoint safepointFuel _ (Or.inr (Nat.le_refl _)) (fun _ => hpos)

inductive JniRef where
  | local (frameIdx : Nat) (frameEpoch : Nat) (slotIdx : Nat)
  | global (slotIdx : Nat) (genEpoch : Nat)
  deriving DecidableEq, Repr

structure JniFrame where
  epoch : Nat
  refs : List (Option (BitVec 64))
  deriving DecidableEq, Repr

structure JniGlobalSlot where
  occupied : Bool
  epoch : Nat
  handle : BitVec 64
  deriving DecidableEq, Repr

structure JniTable where
  localFrames : List JniFrame
  globalRefs : List JniGlobalSlot
  nextFrameEpoch : Nat
  deriving DecidableEq, Repr

def totalLocalRefs (t : JniTable) : Nat :=
  t.localFrames.foldl (fun acc frame => acc + frame.refs.length) 0

def activeGlobalRefs (t : JniTable) : Nat :=
  t.globalRefs.foldl (fun acc s => if s.occupied then acc + 1 else acc) 0

def pushLocalFrame (t : JniTable) : Option JniTable :=
  if t.localFrames.length < maxJniFrameDepth then
    let newFrame : JniFrame := { epoch := t.nextFrameEpoch, refs := [] }
    some { t with localFrames := t.localFrames ++ [newFrame], nextFrameEpoch := t.nextFrameEpoch + 1 }
  else
    none

def popLocalFrame (t : JniTable) : Option JniTable :=
  if t.localFrames.length > 1 then
    some { t with localFrames := t.localFrames.dropLast }
  else
    none

def newLocalRef (t : JniTable) (h : BitVec 64) : Option (JniTable × JniRef) :=
  if totalLocalRefs t < maxJniLocalRefs then
    match t.localFrames.getLast? with
    | none => none
    | some top =>
      let fi := t.localFrames.length - 1
      let si := top.refs.length
      let newTop : JniFrame := { top with refs := top.refs ++ [some h] }
      let newFrames := t.localFrames.dropLast ++ [newTop]
      some ({ t with localFrames := newFrames }, JniRef.local fi top.epoch si)
  else
    none

def deleteLocalRef (t : JniTable) (fi fe si : Nat) : Option JniTable :=
  match t.localFrames[fi]? with
  | none => none
  | some frame =>
    if frame.epoch == fe && si < frame.refs.length then
      let newFrame := { frame with refs := frame.refs.set si none }
      some { t with localFrames := t.localFrames.set fi newFrame }
    else
      none

def newGlobalRef (t : JniTable) (h : BitVec 64) : Option (JniTable × JniRef) :=
  match t.globalRefs.findIdx? (fun s => !s.occupied) with
  | some si =>
    match t.globalRefs[si]? with
    | none => none
    | some old =>
      let newSlot : JniGlobalSlot := { occupied := true, epoch := old.epoch, handle := h }
      some ({ t with globalRefs := t.globalRefs.set si newSlot }, JniRef.global si old.epoch)
  | none =>
    if t.globalRefs.length < maxJniGlobalRefs then
      let si := t.globalRefs.length
      let newSlot : JniGlobalSlot := { occupied := true, epoch := 1, handle := h }
      some ({ t with globalRefs := t.globalRefs ++ [newSlot] }, JniRef.global si 1)
    else
      none

def deleteGlobalRef (t : JniTable) (si ge : Nat) : Option JniTable :=
  match t.globalRefs[si]? with
  | none => none
  | some slot =>
    if slot.occupied && slot.epoch == ge then
      let dead : JniGlobalSlot := { occupied := false, epoch := slot.epoch + 1, handle := nullObjHandle }
      some { t with globalRefs := t.globalRefs.set si dead }
    else
      none

def resolveJniRef (t : JniTable) (ref : JniRef) : Option (BitVec 64) :=
  match ref with
  | JniRef.local fi fe si =>
    match t.localFrames[fi]? with
    | none => none
    | some frame =>
      if frame.epoch == fe then
        (frame.refs[si]?).join
      else
        none
  | JniRef.global si ge =>
    match t.globalRefs[si]? with
    | none => none
    | some slot =>
      if slot.occupied && slot.epoch == ge then some slot.handle else none

def jniRootHandles (t : JniTable) : List (BitVec 64) :=
  let locals := t.localFrames.flatMap (fun f => f.refs.filterMap id)
  let globals := t.globalRefs.filterMap (fun s => if s.occupied then some s.handle else none)
  locals ++ globals

def jniRootSlotIndices (heap : List HeapSlot) (t : JniTable) : List Nat :=
  decodeLiveChildren heap (jniRootHandles t)

theorem pushLocalFrame_rejects_overflow (t : JniTable)
    (hfull : t.localFrames.length ≥ maxJniFrameDepth) :
    pushLocalFrame t = none := by
  unfold pushLocalFrame
  have hnot : ¬ (t.localFrames.length < maxJniFrameDepth) := by omega
  simp [hnot]

theorem pushLocalFrame_depth_le (t t' : JniTable)
    (hp : pushLocalFrame t = some t') :
    t'.localFrames.length ≤ maxJniFrameDepth := by
  unfold pushLocalFrame at hp
  split at hp
  · rename_i hlt; simp only [Option.some.injEq] at hp; subst hp
    simp only [List.length_append, List.length_singleton]; omega
  · simp at hp

theorem popLocalFrame_protects_base_frame (t : JniTable)
    (hbase : t.localFrames.length ≤ 1) :
    popLocalFrame t = none := by
  unfold popLocalFrame
  have hnot : ¬ (t.localFrames.length > 1) := by omega
  simp [hnot]

theorem newLocalRef_respects_cap (t : JniTable) (h : BitVec 64)
    (hfull : totalLocalRefs t ≥ maxJniLocalRefs) :
    newLocalRef t h = none := by
  unfold newLocalRef
  have hnot : ¬ (totalLocalRefs t < maxJniLocalRefs) := by omega
  simp [hnot]

theorem newGlobalRef_respects_cap (t : JniTable) (h : BitVec 64)
    (hfull : t.globalRefs.length ≥ maxJniGlobalRefs)
    (hallOcc : ∀ s ∈ t.globalRefs, s.occupied = true) :
    newGlobalRef t h = none := by
  unfold newGlobalRef
  have hnone : t.globalRefs.findIdx? (fun s => !s.occupied) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro s hs; simp [hallOcc s hs]
  rw [hnone]
  have hnot : ¬ (t.globalRefs.length < maxJniGlobalRefs) := by omega
  simp [hnot]

theorem popLocalFrame_invalidates_inner_frame (t t' : JniTable) (fe si : Nat)
    (hp : popLocalFrame t = some t') :
    resolveJniRef t' (JniRef.local (t.localFrames.length - 1) fe si) = none := by
  unfold popLocalFrame at hp
  split at hp
  · simp only [Option.some.injEq] at hp; subst hp
    unfold resolveJniRef
    have hlen : t.localFrames.dropLast.length = t.localFrames.length - 1 := List.length_dropLast
    have hnone : t.localFrames.dropLast[t.localFrames.length - 1]? = none :=
      List.getElem?_eq_none (by omega)
    dsimp only; rw [hnone]
  · simp at hp

theorem newLocalRef_resolves (t t' : JniTable) (h : BitVec 64) (r : JniRef)
    (hn : newLocalRef t h = some (t', r)) :
    resolveJniRef t' r = some h := by
  unfold newLocalRef at hn
  split at hn
  · cases hlast : t.localFrames.getLast? with
    | none => simp [hlast] at hn
    | some top =>
      simp only [hlast, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨ht', hr⟩ := hn; subst ht' hr
      unfold resolveJniRef
      have hpos : 0 < t.localFrames.length := by
        cases hf : t.localFrames with
        | nil => simp [hf] at hlast
        | cons _ _ => simp
      have hidx : t.localFrames.length - 1 = t.localFrames.dropLast.length :=
        List.length_dropLast.symm
      rw [hidx]; simp
  · simp at hn

theorem newLocalRef_preserves_outer_ref (t t' : JniTable) (h : BitVec 64) (r : JniRef)
    (fi fe si : Nat) (houter : fi < t.localFrames.length - 1)
    (hn : newLocalRef t h = some (t', r)) :
    resolveJniRef t' (JniRef.local fi fe si) = resolveJniRef t (JniRef.local fi fe si) := by
  unfold newLocalRef at hn
  split at hn
  · cases hlast : t.localFrames.getLast? with
    | none => simp [hlast] at hn
    | some top =>
      simp only [hlast, Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨ht', _⟩ := hn; subst ht'
      unfold resolveJniRef
      have hdropLen : t.localFrames.dropLast.length = t.localFrames.length - 1 := List.length_dropLast
      have hlt : fi < t.localFrames.dropLast.length := by omega
      have happ : (t.localFrames.dropLast ++ [{ top with refs := top.refs ++ [some h] }])[fi]? =
          t.localFrames.dropLast[fi]? := List.getElem?_append_left hlt
      have hdl : t.localFrames.dropLast[fi]? = t.localFrames[fi]? := by
        rw [List.getElem?_dropLast]; simp [houter]
      simp [happ, hdl]
  · simp at hn

theorem popLocalFrame_preserves_outer_local_ref (t t' : JniTable) (fi fe si : Nat)
    (houter : fi < t.localFrames.length - 1)
    (hp : popLocalFrame t = some t') :
    resolveJniRef t' (JniRef.local fi fe si) = resolveJniRef t (JniRef.local fi fe si) := by
  unfold popLocalFrame at hp
  split at hp
  · simp only [Option.some.injEq] at hp; subst hp
    unfold resolveJniRef
    have hdropEq : t.localFrames.dropLast[fi]? = t.localFrames[fi]? := by
      rw [List.getElem?_dropLast]; simp [houter]
    simp [hdropEq]
  · simp at hp

theorem popLocalFrame_preserves_global_ref (t t' : JniTable) (si ge : Nat)
    (hp : popLocalFrame t = some t') :
    resolveJniRef t' (JniRef.global si ge) = resolveJniRef t (JniRef.global si ge) := by
  unfold popLocalFrame at hp
  split at hp
  · simp only [Option.some.injEq] at hp; subst hp; rfl
  · simp at hp

theorem pushLocalFrame_preserves_outer_local_ref (t t' : JniTable) (fi fe si : Nat)
    (hfi : fi < t.localFrames.length)
    (hp : pushLocalFrame t = some t') :
    resolveJniRef t' (JniRef.local fi fe si) = resolveJniRef t (JniRef.local fi fe si) := by
  unfold pushLocalFrame at hp
  split at hp
  · simp only [Option.some.injEq] at hp; subst hp
    unfold resolveJniRef
    simp [List.getElem?_append_left hfi]
  · simp at hp

theorem pushLocalFrame_preserves_global_ref (t t' : JniTable) (si ge : Nat)
    (hp : pushLocalFrame t = some t') :
    resolveJniRef t' (JniRef.global si ge) = resolveJniRef t (JniRef.global si ge) := by
  unfold pushLocalFrame at hp
  split at hp
  · simp only [Option.some.injEq] at hp; subst hp; rfl
  · simp at hp

theorem deleteGlobalRef_invalidates (t t' : JniTable) (si ge : Nat)
    (hd : deleteGlobalRef t si ge = some t') :
    resolveJniRef t' (JniRef.global si ge) = none := by
  unfold deleteGlobalRef at hd
  cases hg : t.globalRefs[si]? with
  | none => simp [hg] at hd
  | some slot =>
    rw [hg] at hd; dsimp only at hd
    split at hd
    · simp only [Option.some.injEq] at hd; subst hd
      have hlt : si < t.globalRefs.length := (List.getElem?_eq_some_iff.mp hg).1
      unfold resolveJniRef; simp [hlt]
    · simp at hd

theorem popPush_stale_localRef_rejected :
    ∃ (t1 t2 t3 t4 t5 : JniTable) (staleRef freshRef : JniRef),
      let hSecret : BitVec 64 := BitVec.ofNat 64 (packHandleNat 1 1 1)
      let hOther : BitVec 64 := BitVec.ofNat 64 (packHandleNat 2 1 2)
      let t0 : JniTable := { localFrames := [{ epoch := 1, refs := [] }], globalRefs := [], nextFrameEpoch := 2 }
      pushLocalFrame t0 = some t1 ∧
      newLocalRef t1 hSecret = some (t2, staleRef) ∧
      popLocalFrame t2 = some t3 ∧
      pushLocalFrame t3 = some t4 ∧
      newLocalRef t4 hOther = some (t5, freshRef) ∧
      resolveJniRef t2 staleRef = some hSecret ∧
      resolveJniRef t3 staleRef = none ∧
      resolveJniRef t5 staleRef = none ∧
      resolveJniRef t5 freshRef = some hOther := by
  let hSecret : BitVec 64 := BitVec.ofNat 64 (packHandleNat 1 1 1)
  let hOther : BitVec 64 := BitVec.ofNat 64 (packHandleNat 2 1 2)
  let t1 : JniTable := { localFrames := [{ epoch := 1, refs := [] }, { epoch := 2, refs := [] }], globalRefs := [], nextFrameEpoch := 3 }
  let t2 : JniTable := { localFrames := [{ epoch := 1, refs := [] }, { epoch := 2, refs := [some hSecret] }], globalRefs := [], nextFrameEpoch := 3 }
  let t3 : JniTable := { localFrames := [{ epoch := 1, refs := [] }], globalRefs := [], nextFrameEpoch := 3 }
  let t4 : JniTable := { localFrames := [{ epoch := 1, refs := [] }, { epoch := 3, refs := [] }], globalRefs := [], nextFrameEpoch := 4 }
  let t5 : JniTable := { localFrames := [{ epoch := 1, refs := [] }, { epoch := 3, refs := [some hOther] }], globalRefs := [], nextFrameEpoch := 4 }
  refine ⟨t1, t2, t3, t4, t5, JniRef.local 1 2 0, JniRef.local 1 3 0,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem minorGc_preserves_jni_root (fuel : Nat) (heap : List HeapSlot) (cards : List Bool)
    (roots : List Nat) (t : JniTable) (h : BitVec 64) (d : DecodedHandle) (sv : HeapSlot)
    (hunmarked : ∀ i s, getSlot heap i = some s → s.marked = false)
    (hfuel : minorGcFuelBound heap cards (roots ++ jniRootSlotIndices heap t) ≤ fuel)
    (hmem : h ∈ jniRootHandles t)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some sv) :
    ∃ s', getSlot (minorGc fuel heap cards (roots ++ jniRootSlotIndices heap t)) d.slotIdx = some s' ∧
      s'.occupied = true ∧ s'.quarantined = false := by
  have hslotMem : d.slotIdx ∈ jniRootSlotIndices heap t :=
    mem_decodeLiveChildren_of_edge heap (jniRootHandles t) h d sv hmem hd hderef
  have hgm : getSlot heap d.slotIdx = some sv ∧ sv.occupied = true ∧ sv.quarantined = false := by
    unfold derefSlot at hderef; rw [hd] at hderef
    cases hg : getSlot heap d.slotIdx with
    | none => simp [hg] at hderef
    | some s =>
      simp only [hg] at hderef
      split at hderef
      · rename_i hm
        simp only [Option.some.injEq] at hderef; subst hderef
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact ⟨rfl, hm.1.1.1, hm.1.1.2⟩
      · simp at hderef
  have hreach : Reachable heap ((roots ++ jniRootSlotIndices heap t) ++ dirtyCardRoots heap cards) d.slotIdx :=
    Reachable.root d.slotIdx
      (List.mem_append_left _ (List.mem_append_right _ hslotMem))
      sv hgm.1 hgm.2.1 hgm.2.2
  exact minorGc_preserves_all_reachable fuel heap cards (roots ++ jniRootSlotIndices heap t)
    d.slotIdx hunmarked hfuel hreach

structure CapEntry where
  capId : Nat
  ownerDomain : Nat
  canGrant : Bool
  deriving DecidableEq, Repr

structure BinderParcel where
  payloadBytes : Nat
  capCount : Nat
  caps : List Nat
  deriving DecidableEq, Repr

def capIdsUnique (table : List CapEntry) : Bool :=
  nodupNat (table.map (·.capId))

def validateCapGrant (table : List CapEntry) (senderDomain capId : Nat) : Bool :=
  capIdsUnique table &&
  table.any fun entry =>
    entry.capId == capId && entry.ownerDomain == senderDomain && entry.canGrant

def validateParcelBounds (p : BinderParcel) : Bool :=
  p.payloadBytes ≤ maxParcelBytes && p.capCount ≤ maxParcelCaps && p.caps.length == p.capCount

def validateParcelCaps (table : List CapEntry) (senderDomain : Nat) (p : BinderParcel) : Bool :=
  validateParcelBounds p &&
  nodupNat p.caps &&
  p.caps.all (fun cid => validateCapGrant table senderDomain cid)

def transferParcelCap (table : List CapEntry) (senderDomain receiverDomain capId : Nat)
    (attenuateGrant : Bool) : Option (List CapEntry) :=
  if validateCapGrant table senderDomain capId then
    some (table.map fun entry =>
      if entry.capId == capId then
        { entry with ownerDomain := receiverDomain, canGrant := entry.canGrant && !attenuateGrant }
      else
        entry)
  else
    none

structure AshmemMapping where
  regionId : Nat
  ownerDomain : Nat
  protWrite : Bool
  protExec : Bool
  deriving DecidableEq, Repr

def validateAshmemProt (protWrite protExec : Bool) : Bool :=
  !(protWrite && protExec)

def validateAshmemMappingSet (existing : List AshmemMapping) (callerPrivileged : Bool)
    (newMap : AshmemMapping) : Bool :=
  validateAshmemProt newMap.protWrite newMap.protExec &&
  (!newMap.protExec || callerPrivileged) &&
  existing.all fun m =>
    if m.regionId == newMap.regionId then
      !((m.protWrite || newMap.protWrite) && (m.protExec || newMap.protExec))
    else
      true

def registerAndroidSurface (requestedZ : Nat) : Option Nat :=
  if requestedZ < zSplitDivider then some requestedZ else none

def registerAndroidSurfaceI32 (isSystemSurface : Bool) (requestedZ : BitVec 32) : Option (BitVec 32) :=
  let z := requestedZ.toInt
  if z < 0 then
    none
  else if isSystemSurface then
    if z < (zSystemHud : Int) then some requestedZ else none
  else
    if z < (zSplitDivider : Int) then some requestedZ else none

theorem validateCapGrant_sound (table : List CapEntry) (senderDomain capId : Nat) :
    validateCapGrant table senderDomain capId = true ↔
      capIdsUnique table = true ∧
      ∃ entry ∈ table, entry.capId = capId ∧ entry.ownerDomain = senderDomain ∧ entry.canGrant = true := by
  unfold validateCapGrant
  simp [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, and_assoc]

theorem validateCapGrant_rejects_empty (senderDomain capId : Nat) :
    validateCapGrant [] senderDomain capId = false := rfl

theorem validateCapGrant_rejects_duplicate_capId :
    let table : List CapEntry :=
      [{ capId := 7, ownerDomain := 1, canGrant := false },
       { capId := 7, ownerDomain := 2, canGrant := true }]
    validateCapGrant table 2 7 = false := by
  decide

theorem validateCapGrant_rejects_wrong_owner (table : List CapEntry) (senderDomain capId : Nat)
    (hnone : ∀ entry ∈ table, entry.capId = capId → entry.ownerDomain ≠ senderDomain) :
    validateCapGrant table senderDomain capId = false := by
  cases hb : validateCapGrant table senderDomain capId
  · rfl
  · obtain ⟨_, entry, hmem, hcid, hown, _⟩ := (validateCapGrant_sound table senderDomain capId).mp hb
    exact absurd hown (hnone entry hmem hcid)

theorem validateCapGrant_rejects_non_grantable (table : List CapEntry) (senderDomain capId : Nat)
    (hnone : ∀ entry ∈ table, entry.capId = capId → entry.ownerDomain = senderDomain → entry.canGrant = false) :
    validateCapGrant table senderDomain capId = false := by
  cases hb : validateCapGrant table senderDomain capId
  · rfl
  · obtain ⟨_, entry, hmem, hcid, hown, hgrant⟩ := (validateCapGrant_sound table senderDomain capId).mp hb
    have hf := hnone entry hmem hcid hown
    rw [hgrant] at hf; cases hf

theorem confusedDeputyAttackWitness_wrongOwner :
    validateCapGrant [{ capId := 7, ownerDomain := 1, canGrant := true }] 2 7 = false := by decide

theorem confusedDeputyAttackWitness_noGrant :
    validateCapGrant [{ capId := 7, ownerDomain := 1, canGrant := false }] 1 7 = false := by decide

theorem validateCapGrant_accepts_authorized :
    validateCapGrant [{ capId := 7, ownerDomain := 1, canGrant := true }] 1 7 = true := by decide

theorem validateParcelBounds_sound (p : BinderParcel)
    (hv : validateParcelBounds p = true) :
    p.payloadBytes ≤ maxParcelBytes ∧ p.capCount ≤ maxParcelCaps ∧ p.caps.length = p.capCount := by
  unfold validateParcelBounds at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1, hv.1.2, hv.2⟩

theorem validateParcelBounds_rejects_oversize_bytes (p : BinderParcel)
    (hov : p.payloadBytes > maxParcelBytes) :
    validateParcelBounds p = false := by
  unfold validateParcelBounds
  have hnot : ¬ (p.payloadBytes ≤ maxParcelBytes) := by omega
  simp [hnot]

theorem validateParcelBounds_rejects_oversize_caps (p : BinderParcel)
    (hov : p.capCount > maxParcelCaps) :
    validateParcelBounds p = false := by
  unfold validateParcelBounds
  have hnot : ¬ (p.capCount ≤ maxParcelCaps) := by omega
  simp [hnot]

theorem validateParcelCaps_sound (table : List CapEntry) (senderDomain : Nat) (p : BinderParcel)
    (hv : validateParcelCaps table senderDomain p = true) :
    validateParcelBounds p = true ∧
    nodupNat p.caps = true ∧
    ∀ cid ∈ p.caps, validateCapGrant table senderDomain cid = true := by
  unfold validateParcelCaps at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact ⟨hv.1.1, hv.1.2, hv.2⟩

theorem validateParcelCaps_rejects_duplicate_cap :
    let table : List CapEntry := [{ capId := 7, ownerDomain := 1, canGrant := true }]
    let parcel : BinderParcel := { payloadBytes := 16, capCount := 2, caps := [7, 7] }
    validateParcelCaps table 1 parcel = false := by
  decide

theorem transferParcelCap_attenuates_rights :
    let table : List CapEntry := [{ capId := 7, ownerDomain := 1, canGrant := true }]
    transferParcelCap table 1 2 7 true =
      some [{ capId := 7, ownerDomain := 2, canGrant := false }] := by
  decide

theorem validateAshmemProt_rejects_rwx : validateAshmemProt true true = false := by decide
theorem validateAshmemProt_allows_ro : validateAshmemProt false false = true := by decide
theorem validateAshmemProt_allows_rw : validateAshmemProt true false = true := by decide
theorem validateAshmemProt_allows_rx : validateAshmemProt false true = true := by decide

theorem validateAshmemProt_wx_invariant (protWrite protExec : Bool)
    (hv : validateAshmemProt protWrite protExec = true) :
    ¬ (protWrite = true ∧ protExec = true) := by
  intro ⟨hw, hx⟩; rw [hw, hx] at hv; cases hv

theorem validateAshmemMappingSet_rejects_dual_alias_wx :
    let rwMap : AshmemMapping := { regionId := 42, ownerDomain := 1, protWrite := true, protExec := false }
    let rxMap : AshmemMapping := { regionId := 42, ownerDomain := 1, protWrite := false, protExec := true }
    validateAshmemMappingSet [rwMap] true rxMap = false := by
  decide

theorem validateAshmemMappingSet_rejects_unprivileged_exec :
    let rxMap : AshmemMapping := { regionId := 42, ownerDomain := 2, protWrite := false, protExec := true }
    validateAshmemMappingSet [] false rxMap = false := by
  decide

theorem registerAndroidSurface_below_divider (requestedZ z : Nat)
    (hr : registerAndroidSurface requestedZ = some z) :
    z < zSplitDivider := by
  unfold registerAndroidSurface at hr
  split at hr
  · rename_i hlt; simp only [Option.some.injEq] at hr; subst hr; exact hlt
  · simp at hr

theorem registerAndroidSurface_below_hud (requestedZ z : Nat)
    (hr : registerAndroidSurface requestedZ = some z) :
    z < zSystemHud := by
  have hlt := registerAndroidSurface_below_divider requestedZ z hr
  have hdiv := zSplitDivider_lt_zSystemHud; omega

theorem registerAndroidSurface_rejects_divider_or_above (requestedZ : Nat)
    (hge : requestedZ ≥ zSplitDivider) :
    registerAndroidSurface requestedZ = none := by
  unfold registerAndroidSurface
  have hnot : ¬ (requestedZ < zSplitDivider) := by omega
  simp [hnot]

theorem registerAndroidSurfaceI32_rejects_negative_z :
    registerAndroidSurfaceI32 false 0xFFFFFFFF#32 = none := by
  decide

theorem registerAndroidSurfaceI32_rejects_divider_or_above :
    registerAndroidSurfaceI32 false 300#32 = none := by
  decide

theorem surfaceOcclusionAttackWitness :
    registerAndroidSurface zSplitDivider = none ∧
    registerAndroidSurface zSystemHud = none := by
  decide

structure ManagedArraySlot where
  occupied : Bool
  quarantined : Bool
  genEpoch : Nat
  mteTag : Nat
  isOldGen : Bool
  isBackingArray : Bool
  marked : Bool
  length : Nat
  scalarVal : Int
  refChildren : List (BitVec 64)
  deriving DecidableEq, Repr

def derefArraySlot (heap : List ManagedArraySlot) (h : BitVec 64) : Option (Nat × ManagedArraySlot) :=
  match decodeHandle h with
  | none => none
  | some d =>
    match heap[d.slotIdx]? with
    | none => none
    | some slot =>
      if slot.occupied && !slot.quarantined && slot.genEpoch == d.genEpoch && slot.mteTag == d.mteTag then
        some (d.slotIdx, slot)
      else
        none

def findFreeArraySlotAux : Nat → List ManagedArraySlot → Option Nat
  | _, [] => none
  | i, s :: rest =>
    if !s.occupied && !s.quarantined && s.genEpoch < maxGenEpoch then
      some i
    else
      findFreeArraySlotAux (i + 1) rest

def allocManagedI32Array (heap : List ManagedArraySlot) (cards : List Bool)
    (backingWords : List Int) (backingUsed length : Nat) :
    Option (List ManagedArraySlot × List Bool × List Int × Nat × BitVec 64) :=
  if backingUsed ≤ backingWords.length && length ≤ backingWords.length - backingUsed then
    match findFreeArraySlotAux 0 heap with
    | none => none
    | some idx =>
      match heap[idx]? with
      | none => none
      | some oldSlot =>
        let tag := if mteTagMin ≤ oldSlot.mteTag && oldSlot.mteTag ≤ mteTagMax then oldSlot.mteTag else mteTagMin
        match encodeHandle idx oldSlot.genEpoch tag with
        | none => none
        | some h =>
          let newSlot : ManagedArraySlot := {
            occupied := true
            quarantined := false
            genEpoch := oldSlot.genEpoch
            mteTag := tag
            isOldGen := false
            isBackingArray := true
            marked := false
            length := length
            scalarVal := Int.ofNat backingUsed
            refChildren := []
          }
          let rec zeroRange : Nat → Nat → List Int → List Int
            | _, 0, ws => ws
            | off, n + 1, ws => zeroRange (off + 1) n (ws.set off 0)
          let backingWords' := zeroRange backingUsed length backingWords
          some (heap.set idx newSlot, cards.set idx false, backingWords', backingUsed + length, h)
  else
    none

def writeScalarFieldArray (heap : List ManagedArraySlot) (h : BitVec 64) (val : Int) :
    Option (List ManagedArraySlot) :=
  match derefArraySlot heap h with
  | none => none
  | some (idx, slot) =>
    if slot.isBackingArray || slot.length > 0 then
      none
    else
      some (heap.set idx { slot with scalarVal := val })

def readManagedI32Elem (heap : List ManagedArraySlot) (h : BitVec 64) (elemIdx : Nat)
    (backingWords : List Int) : Option Int :=
  match derefArraySlot heap h with
  | none => none
  | some (_, slot) =>
    if elemIdx ≥ slot.length then
      none
    else if !slot.isBackingArray || slot.scalarVal < 0 then
      none
    else
      let baseOff := slot.scalarVal.toNat
      if baseOff ≤ backingWords.length && elemIdx < backingWords.length - baseOff then
        backingWords[baseOff + elemIdx]?
      else
        none

def writeManagedI32Elem (heap : List ManagedArraySlot) (h : BitVec 64) (elemIdx : Nat)
    (val : Int) (backingWords : List Int) : Option (List Int) :=
  match derefArraySlot heap h with
  | none => none
  | some (_, slot) =>
    if elemIdx ≥ slot.length then
      none
    else if !slot.isBackingArray || slot.scalarVal < 0 then
      none
    else
      let baseOff := slot.scalarVal.toNat
      if baseOff ≤ backingWords.length && elemIdx < backingWords.length - baseOff then
        some (backingWords.set (baseOff + elemIdx) val)
      else
        none

def releaseMallocSlot (heap : List ManagedArraySlot) (h : BitVec 64) : Option (List ManagedArraySlot) :=
  match derefArraySlot heap h with
  | none => none
  | some (idx, slot) =>
    if slot.isBackingArray then
      none
    else
      let nextEpoch := if slot.genEpoch < maxGenEpoch then slot.genEpoch + 1 else maxGenEpoch
      let nextSlot : ManagedArraySlot := {
        occupied := false
        quarantined := decide (nextEpoch ≥ maxGenEpoch)
        genEpoch := nextEpoch
        mteTag := rotateMteTag slot.mteTag
        isOldGen := false
        isBackingArray := false
        marked := false
        length := 0
        scalarVal := 0
        refChildren := []
      }
      some (heap.set idx nextSlot)

theorem allocManagedI32Array_bounds_sound (heap heap' : List ManagedArraySlot)
    (cards cards' : List Bool) (bw bw' : List Int) (used used' len : Nat) (h : BitVec 64)
    (ha : allocManagedI32Array heap cards bw used len = some (heap', cards', bw', used', h)) :
    used + len ≤ bw.length ∧ used' = used + len := by
  unfold allocManagedI32Array at ha
  split at ha
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    cases hf : findFreeArraySlotAux 0 heap with
    | none => simp [hf] at ha
    | some idx =>
      rw [hf] at ha; dsimp only at ha
      cases hg : heap[idx]? with
      | none => simp [hg] at ha
      | some oldSlot =>
        rw [hg] at ha; dsimp only at ha
        split at ha
        · simp at ha
        · simp only [Option.some.injEq, Prod.mk.injEq] at ha
          exact ⟨by omega, ha.2.2.2.1.symm⟩
  · simp at ha

theorem allocManagedI32Array_rejects_backing_overflow
    (heap : List ManagedArraySlot) (cards : List Bool) (bw : List Int) (used len : Nat)
    (hov : used > bw.length ∨ len > bw.length - used) :
    allocManagedI32Array heap cards bw used len = none := by
  unfold allocManagedI32Array
  have hnot : ¬ (used ≤ bw.length ∧ len ≤ bw.length - used) := by omega
  simp [hnot]

theorem allocManagedI32Array_attack_u32_len_overflow :
    let freeSlot : ManagedArraySlot := {
      occupied := false, quarantined := false, genEpoch := 0, mteTag := 1,
      isOldGen := false, isBackingArray := false, marked := false,
      length := 0, scalarVal := 0, refChildren := []
    }
    allocManagedI32Array [freeSlot] [false] [0, 0, 0, 0] 2 3 = none := by
  decide

theorem writeScalarField_rejects_backing_array_exploit :
    let arrSlot : ManagedArraySlot := {
      occupied := true, quarantined := false, genEpoch := 1, mteTag := 2,
      isOldGen := false, isBackingArray := true, marked := false,
      length := 4, scalarVal := 0, refChildren := []
    }
    let h := BitVec.ofNat 64 (packHandleNat 0 1 2)
    writeScalarFieldArray [arrSlot] h 999 = none := by
  decide

theorem releaseMallocSlot_rejects_backing_array_exploit :
    let arrSlot : ManagedArraySlot := {
      occupied := true, quarantined := false, genEpoch := 1, mteTag := 2,
      isOldGen := false, isBackingArray := true, marked := false,
      length := 4, scalarVal := 0, refChildren := []
    }
    let h := BitVec.ofNat 64 (packHandleNat 0 1 2)
    releaseMallocSlot [arrSlot] h = none := by
  decide

theorem readManagedI32Elem_rejects_oob_and_negative_base :
    let arrSlot : ManagedArraySlot := {
      occupied := true, quarantined := false, genEpoch := 1, mteTag := 2,
      isOldGen := false, isBackingArray := true, marked := false,
      length := 4, scalarVal := 0, refChildren := []
    }
    let badBaseSlot : ManagedArraySlot := { arrSlot with scalarVal := -1 }
    let h := BitVec.ofNat 64 (packHandleNat 0 1 2)
    readManagedI32Elem [arrSlot] h 4 [10, 20, 30, 40] = none ∧
    readManagedI32Elem [badBaseSlot] h 0 [10, 20, 30, 40] = none := by
  decide

theorem sweepHeap_reachable_epoch_range (fuel : Nat) (heap : List HeapSlot) (roots : List Nat)
    (target epoch : Nat) (htgt : HeapSlot)
    (hunmarked : ∀ i s, getSlot heap i = some s → s.marked = false)
    (hfuel : markFuelBound heap roots ≤ fuel)
    (hreach : Reachable heap roots target)
    (hget : getSlot heap target = some htgt)
    (hepoch_le : epoch ≤ maxGenEpoch)
    (hepoch_eq : htgt.genEpoch = epoch) :
    ∃ s', getSlot (sweepHeap (markWorklist fuel heap roots)) target = some s' ∧
      s'.occupied = true ∧ s'.quarantined = false ∧ s'.genEpoch = epoch ∧
      s'.mteTag = htgt.mteTag ∧ s'.marked = false := by
  have _ := hepoch_le
  have hmk := markWorklist_marks_all_reachable fuel heap roots hunmarked hfuel target hreach
  rcases hmk with ⟨sm, hsm, hsmo, hsmq, hsmm⟩
  obtain ⟨sm', hsm', _, _, hsme, hsmt, _, _, _⟩ :=
    markWorklist_monotone fuel heap roots target htgt hget
  rw [hsm] at hsm'
  cases hsm'
  refine ⟨{ sm with marked := false }, sweepHeap_preserves_marked _ target sm hsm hsmo hsmq hsmm,
    hsmo, hsmq, hepoch_eq ▸ hsme, hsmt, rfl⟩

theorem sweepHeap_unreachable_epoch_range (heap : List HeapSlot) (idx epoch : Nat)
    (slot : HeapSlot) (h : BitVec 64)
    (hget : getSlot heap idx = some slot)
    (hocc : slot.occupied = true) (hq : slot.quarantined = false) (hmark : slot.marked = false)
    (_hepoch_le : epoch ≤ maxGenEpoch) (hepoch_eq : slot.genEpoch = epoch)
    (hidx_lt : idx < maxHeapSlots)
    (htag_lo : mteTagMin ≤ slot.mteTag) (htag_hi : slot.mteTag ≤ mteTagMax)
    (henc : encodeHandle idx epoch slot.mteTag = some h) :
    derefSlot (sweepHeap heap) h = none ∧
    ((epoch < maxGenEpoch →
      ∃ s', getSlot (sweepHeap heap) idx = some s' ∧
        s'.occupied = false ∧ s'.genEpoch = epoch + 1 ∧ s'.mteTag ≠ slot.mteTag) ∧
     (epoch = maxGenEpoch →
      ∃ s', getSlot (sweepHeap heap) idx = some s' ∧
        s'.occupied = false ∧ s'.quarantined = true ∧ reallocReclaimedSlot (sweepHeap heap) idx false = none)) := by
  have _ := hidx_lt
  have _ := htag_lo
  have _ := htag_hi
  have hd := encodeHandle_decodeHandle_roundtrip idx epoch slot.mteTag h henc
  have hsw : getSlot (sweepHeap heap) idx = some (reclaimSlotData slot) := by
    unfold getSlot sweepHeap at *; rw [List.getElem?_map, hget]
    simp [sweepSlot, hocc, hq, hmark]
  refine ⟨?_, ?_, ?_⟩
  · unfold derefSlot; rw [hd]; dsimp only; rw [hsw]
    simp [reclaimSlotData]; split <;> simp
  · intro hlt
    have hlt' : slot.genEpoch < maxGenEpoch := by omega
    refine ⟨reclaimSlotData slot, hsw, ?_, ?_, ?_⟩
    · simp [reclaimSlotData, hlt']
    · simp [reclaimSlotData, hepoch_eq, hlt]
    · simp [reclaimSlotData, hlt', rotateMteTag_ne_self]
  · intro heq
    have hexh : slot.genEpoch ≥ maxGenEpoch := by omega
    obtain ⟨s', hs', ho', hq', _, _, hre⟩ :=
      sweepHeap_maxEpoch_quarantines heap idx slot hget hocc hq hmark hexh
    exact ⟨s', hs', ho', hq', hre⟩

end BraceDex
