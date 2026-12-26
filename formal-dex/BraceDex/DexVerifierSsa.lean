set_option autoImplicit false

namespace BraceDex

def dexMagic039 : BitVec 32 := 0x6465780A#32
def dexEndianConst : BitVec 32 := 0x12345678#32
def dexHeaderMinSize : Nat := 112
def dexFileSizeMax : Nat := 0xFFFFFFFF
def codeItemHeaderBytes : Nat := 16
def mapListMinBytes : Nat := 4
def maxCodeItemInsns : Nat := 65536
def maxDexRegs : Nat := 64
def maxBasicBlocks : Nat := 64
def maxTryItems : Nat := 16

structure DexHeader where
  magic : BitVec 32
  endianTag : BitVec 32
  fileSize : Nat
  headerSize : Nat
  mapOff : Nat
  stringIdsOff : Nat
  stringIdsSize : Nat
  typeIdsOff : Nat
  typeIdsSize : Nat
  protoIdsOff : Nat
  protoIdsSize : Nat
  fieldIdsOff : Nat
  fieldIdsSize : Nat
  methodIdsOff : Nat
  methodIdsSize : Nat
  classDefsOff : Nat
  classDefsSize : Nat
  dataOff : Nat
  dataSize : Nat
  codeItemOff : Nat
deriving Repr, DecidableEq

structure CodeItem where
  registersSize : Nat
  insSize : Nat
  outsSize : Nat
  triesSize : Nat
  insnsSize : Nat
deriving Repr, DecidableEq

def validateSectionRangeU64 (fileSize off len : BitVec 64) : Bool :=
  off <= fileSize && len <= fileSize - off

def validateScaledSectionRangeU64 (fileSize off count elemSize : BitVec 64) : Bool :=
  if elemSize == 0#64 then
    off <= fileSize
  else if count == 0#64 then
    off <= fileSize
  else
    off <= fileSize && count <= (fileSize - off) / elemSize

def validateSectionRangeNat (fileSize off len : Nat) : Bool :=
  off <= fileSize && len <= fileSize - off

def validateScaledSectionRangeNat (fileSize off count elemSize : Nat) : Bool :=
  if elemSize == 0 || count == 0 then
    off <= fileSize
  else
    off <= fileSize && count <= (fileSize - off) / elemSize

def isAligned4 (off : Nat) : Bool :=
  off % 4 == 0

def rangesDisjoint (off1 len1 off2 len2 : Nat) : Bool :=
  if len1 == 0 || len2 == 0 then
    true
  else
    decide (off1 + len1 <= off2 || off2 + len2 <= off1)

def allRangesDisjoint : List (Nat × Nat) -> Bool
  | [] => true
  | (o, l) :: rest =>
    rest.all (fun p => rangesDisjoint o l p.1 p.2) && allRangesDisjoint rest

def validateTableSection (fileSize headerSize off count elemSize : Nat) : Bool :=
  if count == 0 then
    true
  else
    decide (headerSize <= off) &&
    isAligned4 off &&
    validateScaledSectionRangeNat fileSize off count elemSize

def validateDexHeader (h : DexHeader) : Bool :=
  let tableRanges : List (Nat × Nat) :=
    [ (h.stringIdsOff, h.stringIdsSize * 4),
      (h.typeIdsOff, h.typeIdsSize * 4),
      (h.protoIdsOff, h.protoIdsSize * 12),
      (h.fieldIdsOff, h.fieldIdsSize * 8),
      (h.methodIdsOff, h.methodIdsSize * 8),
      (h.classDefsOff, h.classDefsSize * 32),
      (h.dataOff, h.dataSize) ]
  h.magic == dexMagic039 &&
  h.endianTag == dexEndianConst &&
  h.headerSize == dexHeaderMinSize &&
  decide (h.headerSize <= h.fileSize && h.fileSize <= dexFileSizeMax) &&
  validateTableSection h.fileSize h.headerSize h.stringIdsOff h.stringIdsSize 4 &&
  validateTableSection h.fileSize h.headerSize h.typeIdsOff h.typeIdsSize 4 &&
  validateTableSection h.fileSize h.headerSize h.protoIdsOff h.protoIdsSize 12 &&
  validateTableSection h.fileSize h.headerSize h.fieldIdsOff h.fieldIdsSize 8 &&
  validateTableSection h.fileSize h.headerSize h.methodIdsOff h.methodIdsSize 8 &&
  validateTableSection h.fileSize h.headerSize h.classDefsOff h.classDefsSize 32 &&
  (h.dataSize == 0 || (decide (h.headerSize <= h.dataOff) && isAligned4 h.dataOff && validateSectionRangeNat h.fileSize h.dataOff h.dataSize)) &&
  allRangesDisjoint tableRanges &&
  decide (h.headerSize <= h.mapOff) &&
  isAligned4 h.mapOff &&
  validateSectionRangeNat h.fileSize h.mapOff mapListMinBytes &&
  decide (h.headerSize <= h.codeItemOff) &&
  isAligned4 h.codeItemOff &&
  validateSectionRangeNat h.fileSize h.codeItemOff codeItemHeaderBytes

def validateCodeItem (c : CodeItem) : Bool :=
  decide (c.registersSize <= maxDexRegs) &&
  decide (c.insSize <= c.registersSize) &&
  decide (c.outsSize <= maxDexRegs) &&
  decide (c.triesSize <= maxTryItems) &&
  decide (0 < c.insnsSize && c.insnsSize <= maxCodeItemInsns)

def validateCodeItemInFile (fileSize codeItemOff : Nat) (c : CodeItem) : Bool :=
  validateCodeItem c &&
  decide (dexHeaderMinSize <= codeItemOff) &&
  isAligned4 codeItemOff &&
  validateSectionRangeNat fileSize codeItemOff codeItemHeaderBytes &&
  validateScaledSectionRangeNat fileSize (codeItemOff + codeItemHeaderBytes) c.insnsSize 2

def validateBasicBlockCount (count : Nat) : Bool :=
  decide (0 < count && count <= maxBasicBlocks)

theorem validateSectionRangeU64_sound (fileSize off len : BitVec 64)
    (h : validateSectionRangeU64 fileSize off len = true) :
    off.toNat + len.toNat <= fileSize.toNat := by
  unfold validateSectionRangeU64 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hoff, hlen⟩
  have h1 : off.toNat <= fileSize.toNat := BitVec.le_def.mp hoff
  have h2 : len.toNat <= (fileSize - off).toNat := BitVec.le_def.mp hlen
  rw [BitVec.toNat_sub_of_le hoff] at h2
  omega

theorem validateSectionRangeU64_complete (fileSize off len : BitVec 64)
    (h : off.toNat + len.toNat <= fileSize.toNat) :
    validateSectionRangeU64 fileSize off len = true := by
  unfold validateSectionRangeU64
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hoff : off <= fileSize := BitVec.le_def.mpr (by omega)
  refine ⟨hoff, ?_⟩
  apply BitVec.le_def.mpr
  rw [BitVec.toNat_sub_of_le hoff]
  omega

theorem validateSectionRangeU64_iff (fileSize off len : BitVec 64) :
    validateSectionRangeU64 fileSize off len = true <-> off.toNat + len.toNat <= fileSize.toNat :=
  ⟨validateSectionRangeU64_sound fileSize off len, validateSectionRangeU64_complete fileSize off len⟩

theorem validateScaledSectionRangeU64_sound (fileSize off count elemSize : BitVec 64)
    (h : validateScaledSectionRangeU64 fileSize off count elemSize = true) :
    off.toNat + count.toNat * elemSize.toNat <= fileSize.toNat := by
  unfold validateScaledSectionRangeU64 at h
  by_cases he : elemSize == 0#64
  · rw [ite_eq_left he] at h
    have he0 : elemSize.toNat = 0 := by
      have := beq_iff_eq.mp he
      rw [this]; rfl
    have hoff : off.toNat <= fileSize.toNat := BitVec.le_def.mp (by simpa using h)
    rw [he0]; omega
  · rw [ite_eq_right he] at h
    by_cases hc : count == 0#64
    · rw [ite_eq_left hc] at h
      have hc0 : count.toNat = 0 := by
        have := beq_iff_eq.mp hc
        rw [this]; rfl
      have hoff : off.toNat <= fileSize.toNat := BitVec.le_def.mp (by simpa using h)
      rw [hc0]; omega
    · rw [ite_eq_right hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hoff, hdiv⟩
      have hoffNat : off.toNat <= fileSize.toNat := BitVec.le_def.mp hoff
      have hdivNat : count.toNat <= ((fileSize - off) / elemSize).toNat := BitVec.le_def.mp hdiv
      rw [BitVec.toNat_udiv, BitVec.toNat_sub_of_le hoff] at hdivNat
      have hePos : 0 < elemSize.toNat := by
        cases h0 : elemSize.toNat with
        | zero =>
          have : elemSize = 0#64 := BitVec.eq_of_toNat_eq h0
          exact absurd (beq_iff_eq.mpr this) he
        | succ k => omega
      have hmul : count.toNat * elemSize.toNat <= ((fileSize.toNat - off.toNat) / elemSize.toNat) * elemSize.toNat :=
        Nat.mul_le_mul_right elemSize.toNat hdivNat
      have hmod : ((fileSize.toNat - off.toNat) / elemSize.toNat) * elemSize.toNat <= fileSize.toNat - off.toNat := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (fileSize.toNat - off.toNat) elemSize.toNat
      omega

theorem validateScaledSectionRangeU64_attack_mul_overflow :
    validateScaledSectionRangeU64 0x1000#64 0x100#64 0x4000000000000001#64 4#64 = false := rfl

theorem validateSectionRangeNat_sound (fileSize off len : Nat)
    (h : validateSectionRangeNat fileSize off len = true) :
    off + len <= fileSize := by
  unfold validateSectionRangeNat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem validateSectionRangeNat_complete (fileSize off len : Nat)
    (h : off + len <= fileSize) :
    validateSectionRangeNat fileSize off len = true := by
  unfold validateSectionRangeNat
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem validateSectionRangeNat_iff (fileSize off len : Nat) :
    validateSectionRangeNat fileSize off len = true <-> off + len <= fileSize :=
  ⟨validateSectionRangeNat_sound fileSize off len, validateSectionRangeNat_complete fileSize off len⟩

theorem validateScaledSectionRangeNat_sound (fileSize off count elemSize : Nat)
    (h : validateScaledSectionRangeNat fileSize off count elemSize = true) :
    off + count * elemSize <= fileSize := by
  unfold validateScaledSectionRangeNat at h
  by_cases hec : (elemSize == 0 || count == 0) = true
  · rw [ite_eq_left hec] at h
    have hoff : off <= fileSize := by simpa using h
    simp only [Bool.or_eq_true, beq_iff_eq] at hec
    cases hec with
    | inl h0 => subst h0; omega
    | inr h0 => subst h0; omega
  · rw [ite_eq_right hec] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hmul : count * elemSize <= ((fileSize - off) / elemSize) * elemSize :=
      Nat.mul_le_mul_right elemSize h.2
    have hmod : ((fileSize - off) / elemSize) * elemSize <= fileSize - off := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (fileSize - off) elemSize
    omega

theorem validateSectionRangeU64_attack_wraparound :
    validateSectionRangeU64 0x0000000000001000#64 0xFFFFFFFFFFFFFFF0#64 0x20#64 = false := rfl

theorem validateSectionRangeU64_attack_max_fileSize_wrap :
    validateSectionRangeU64 0xFFFFFFFFFFFFFFFF#64 0xFFFFFFFFFFFFFFF0#64 0x20#64 = false := rfl

theorem validateSectionRangeU64_attack_naive_add_wraps :
    ((0xFFFFFFFFFFFFFFF0#64 + 0x20#64) <= 0x0000000000001000#64) /\
    validateSectionRangeU64 0x0000000000001000#64 0xFFFFFFFFFFFFFFF0#64 0x20#64 = false := by
  exact ⟨by decide, rfl⟩

theorem validateSectionRangeU64_zero_len_at_end :
    validateSectionRangeU64 0x1000#64 0x1000#64 0x0#64 = true := rfl

theorem validateSectionRangeU64_attack_one_past_end :
    validateSectionRangeU64 0x1000#64 0x1000#64 0x1#64 = false := rfl

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true /\ b = true := by
  cases a <;> cases b <;> simp at h ⊢

theorem validateDexHeader_magic (h : DexHeader)
    (hv : validateDexHeader h = true) : h.magic = dexMagic039 := by
  unfold validateDexHeader at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem validateDexHeader_endian (h : DexHeader)
    (hv : validateDexHeader h = true) : h.endianTag = dexEndianConst := by
  unfold validateDexHeader at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem validateDexHeader_header_fits (h : DexHeader)
    (hv : validateDexHeader h = true) :
    h.headerSize = dexHeaderMinSize /\ h.headerSize <= h.fileSize /\ h.fileSize <= dexFileSizeMax := by
  unfold validateDexHeader at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact ⟨hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1,
    hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2⟩

theorem validateDexHeader_stringIds_bounds (h : DexHeader)
    (hv : validateDexHeader h = true) :
    h.stringIdsSize = 0 \/
      (h.headerSize <= h.stringIdsOff /\ h.stringIdsOff % 4 = 0 /\ h.stringIdsOff + h.stringIdsSize * 4 <= h.fileSize) := by
  unfold validateDexHeader at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  have hs := hv.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  unfold validateTableSection at hs
  by_cases hz : h.stringIdsSize = 0
  · exact Or.inl hz
  · have hbz : (h.stringIdsSize == 0) = false := by simp [hz]
    rw [hbz] at hs
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, isAligned4, beq_iff_eq] at hs
    exact Or.inr ⟨hs.1.1, hs.1.2, validateScaledSectionRangeNat_sound h.fileSize h.stringIdsOff h.stringIdsSize 4 hs.2⟩

theorem validateDexHeader_mapOff_aligned_and_bounded (h : DexHeader)
    (hv : validateDexHeader h = true) :
    h.headerSize <= h.mapOff /\ h.mapOff % 4 = 0 /\ h.mapOff + mapListMinBytes <= h.fileSize := by
  unfold validateDexHeader at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, isAligned4] at hv
  exact ⟨hv.1.1.1.1.1.2, hv.1.1.1.1.2, validateSectionRangeNat_sound h.fileSize h.mapOff mapListMinBytes hv.1.1.1.2⟩

theorem validateDexHeader_codeItemOff_aligned_and_bounded (h : DexHeader)
    (hv : validateDexHeader h = true) :
    h.headerSize <= h.codeItemOff /\ h.codeItemOff % 4 = 0 /\ h.codeItemOff + codeItemHeaderBytes <= h.fileSize := by
  unfold validateDexHeader at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, isAligned4] at hv
  exact ⟨hv.1.1.2, hv.1.2, validateSectionRangeNat_sound h.fileSize h.codeItemOff codeItemHeaderBytes hv.2⟩

def validSampleDexHeader : DexHeader := {
  magic := dexMagic039
  endianTag := dexEndianConst
  fileSize := 512
  headerSize := 112
  mapOff := 400
  stringIdsOff := 112
  stringIdsSize := 4
  typeIdsOff := 128
  typeIdsSize := 4
  protoIdsOff := 144
  protoIdsSize := 2
  fieldIdsOff := 168
  fieldIdsSize := 2
  methodIdsOff := 184
  methodIdsSize := 2
  classDefsOff := 200
  classDefsSize := 1
  dataOff := 232
  dataSize := 168
  codeItemOff := 256
}

theorem validateDexHeader_valid_witness :
    validateDexHeader validSampleDexHeader = true := rfl

theorem validateDexHeader_attack_bad_magic :
    validateDexHeader { validSampleDexHeader with magic := 0x6465780B#32 } = false := rfl

theorem validateDexHeader_attack_bad_endian :
    validateDexHeader { validSampleDexHeader with endianTag := 0x78563412#32 } = false := rfl

theorem validateDexHeader_attack_stringIds_overflow :
    validateDexHeader { validSampleDexHeader with stringIdsOff := 500, stringIdsSize := 4 } = false := rfl

theorem validateDexHeader_attack_header_alias_mapOff :
    validateDexHeader { validSampleDexHeader with mapOff := 0 } = false := rfl

theorem validateDexHeader_attack_header_alias_stringIds :
    validateDexHeader { validSampleDexHeader with stringIdsOff := 0 } = false := rfl

theorem validateDexHeader_attack_codeItem_at_eof :
    validateDexHeader { validSampleDexHeader with codeItemOff := 512 } = false := rfl

theorem validateDexHeader_attack_codeItem_unaligned :
    validateDexHeader { validSampleDexHeader with codeItemOff := 258 } = false := rfl

theorem validateDexHeader_attack_section_overlap :
    validateDexHeader { validSampleDexHeader with typeIdsOff := 120 } = false := rfl

theorem validateDexHeader_attack_fileSize_exceeds_u32 :
    validateDexHeader { validSampleDexHeader with fileSize := 0x100000000 } = false := rfl

theorem validateCodeItem_param_bounds (c : CodeItem)
    (hv : validateCodeItem c = true) :
    c.insSize <= c.registersSize /\ c.registersSize <= maxDexRegs /\ c.outsSize <= maxDexRegs := by
  unfold validateCodeItem at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.1.1.1.2, hv.1.1.1.1, hv.1.1.2⟩

theorem validateCodeItem_ins_le_max (c : CodeItem)
    (hv : validateCodeItem c = true) : c.insSize <= maxDexRegs := by
  have hb := validateCodeItem_param_bounds c hv
  exact Nat.le_trans hb.1 hb.2.1

theorem validateCodeItem_tries_bound (c : CodeItem)
    (hv : validateCodeItem c = true) : c.triesSize <= maxTryItems := by
  unfold validateCodeItem at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.2

theorem validateCodeItem_nonempty_insns (c : CodeItem)
    (hv : validateCodeItem c = true) : 0 < c.insnsSize /\ c.insnsSize <= maxCodeItemInsns := by
  unfold validateCodeItem at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.2

theorem validateCodeItemInFile_insns_fit (fileSize codeItemOff : Nat) (c : CodeItem)
    (hv : validateCodeItemInFile fileSize codeItemOff c = true) :
    codeItemOff + codeItemHeaderBytes + c.insnsSize * 2 <= fileSize := by
  unfold validateCodeItemInFile at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact validateScaledSectionRangeNat_sound fileSize (codeItemOff + codeItemHeaderBytes) c.insnsSize 2 hv.2

theorem validateCodeItem_attack_too_many_regs :
    validateCodeItem { registersSize := 65, insSize := 2, outsSize := 2, triesSize := 0, insnsSize := 4 } = false := rfl

theorem validateCodeItem_attack_ins_exceeds_regs :
    validateCodeItem { registersSize := 4, insSize := 5, outsSize := 0, triesSize := 0, insnsSize := 4 } = false := rfl

theorem validateCodeItem_attack_too_many_outs :
    validateCodeItem { registersSize := 4, insSize := 1, outsSize := 4294967295, triesSize := 0, insnsSize := 4 } = false := rfl

theorem validateCodeItem_attack_too_many_tries :
    validateCodeItem { registersSize := 4, insSize := 1, outsSize := 1, triesSize := 17, insnsSize := 4 } = false := rfl

theorem validateCodeItem_attack_empty_insns :
    validateCodeItem { registersSize := 4, insSize := 1, outsSize := 1, triesSize := 0, insnsSize := 0 } = false := rfl

theorem validateCodeItem_attack_huge_insns :
    validateCodeItem { registersSize := 4, insSize := 1, outsSize := 1, triesSize := 0, insnsSize := 999999999999 } = false := rfl

theorem validateCodeItemInFile_attack_trunc :
    validateCodeItemInFile 280 256 { registersSize := 4, insSize := 1, outsSize := 1, triesSize := 0, insnsSize := 5 } = false := rfl

theorem validateBasicBlockCount_sound (n : Nat)
    (hv : validateBasicBlockCount n = true) : 0 < n /\ n <= maxBasicBlocks := by
  unfold validateBasicBlockCount at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv

inductive DexType where
  | uninit
  | int32
  | float32
  | wideLo64
  | wideHi64
  | objRef
  | nullRef
  | conflict
deriving Repr, DecidableEq

def isScalar32Type : DexType -> Bool
  | .int32 => true
  | .float32 => true
  | .objRef => true
  | .nullRef => true
  | _ => false

def meetDexType (a b : DexType) : DexType :=
  match a, b with
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .nullRef, .objRef => .objRef
  | .objRef, .nullRef => .objRef
  | x, y => if x == y then x else .conflict

def dexTypeLe (a b : DexType) : Bool :=
  meetDexType a b == b

theorem meetDexType_comm (a b : DexType) : meetDexType a b = meetDexType b a := by
  cases a <;> cases b <;> rfl

theorem meetDexType_idem (a : DexType) : meetDexType a a = a := by
  cases a <;> rfl

theorem meetDexType_assoc (a b c : DexType) :
    meetDexType (meetDexType a b) c = meetDexType a (meetDexType b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem meetDexType_conflict_left (a : DexType) : meetDexType .conflict a = .conflict := rfl

theorem meetDexType_conflict_right (a : DexType) : meetDexType a .conflict = .conflict := by
  cases a <;> rfl

theorem meetDexType_uninit_self : meetDexType .uninit .uninit = .uninit := rfl

theorem meetDexType_uninit_left_conflict (a : DexType) (h : a ≠ .uninit) :
    meetDexType .uninit a = .conflict := by
  cases a <;> simp [meetDexType] at h ⊢

theorem meetDexType_uninit_right_conflict (a : DexType) (h : a ≠ .uninit) :
    meetDexType a .uninit = .conflict := by
  cases a <;> simp [meetDexType] at h ⊢

theorem meetDexType_null_obj : meetDexType .nullRef .objRef = .objRef := rfl

theorem meetDexType_obj_null : meetDexType .objRef .nullRef = .objRef := rfl

theorem dexTypeLe_refl (a : DexType) : dexTypeLe a a = true := by
  cases a <;> rfl

theorem dexTypeLe_antisymm (a b : DexType)
    (hab : dexTypeLe a b = true) (hba : dexTypeLe b a = true) : a = b := by
  cases a <;> cases b <;> simp [dexTypeLe, meetDexType] at hab hba ⊢

theorem dexTypeLe_trans (a b c : DexType)
    (hab : dexTypeLe a b = true) (hbc : dexTypeLe b c = true) : dexTypeLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp [dexTypeLe, meetDexType] at hab hbc ⊢

theorem meetDexType_is_lub (a b u : DexType) :
    (dexTypeLe a (meetDexType a b) = true /\ dexTypeLe b (meetDexType a b) = true) /\
    (dexTypeLe a u = true -> dexTypeLe b u = true -> dexTypeLe (meetDexType a b) u = true) := by
  cases a <;> cases b <;> cases u <;> decide

def wellFormedWidePairs : List DexType -> Bool
  | [] => true
  | .wideLo64 :: .wideHi64 :: rest => wellFormedWidePairs rest
  | .wideLo64 :: _ => false
  | .wideHi64 :: _ => false
  | _ :: rest => wellFormedWidePairs rest

def poisonOrphanAfterWrite32 (frame : List DexType) (idx : Nat) : List DexType :=
  match frame[idx]? with
  | some .wideLo64 =>
    match frame[idx + 1]? with
    | some .wideHi64 => frame.set (idx + 1) .conflict
    | _ => frame
  | some .wideHi64 =>
    if idx > 0 then
      match frame[idx - 1]? with
      | some .wideLo64 => frame.set (idx - 1) .conflict
      | _ => frame
    else
      frame
  | _ => frame

def writeReg32 (frame : List DexType) (idx : Nat) (ty : DexType) : Option (List DexType) :=
  if frame.length <= maxDexRegs && idx < frame.length && isScalar32Type ty then
    some ((poisonOrphanAfterWrite32 frame idx).set idx ty)
  else
    none

def writeRegWide64 (frame : List DexType) (idx : Nat) : Option (List DexType) :=
  if frame.length <= maxDexRegs && idx + 1 < frame.length then
    let f1 := poisonOrphanAfterWrite32 frame idx
    let f2 := poisonOrphanAfterWrite32 f1 (idx + 1)
    some ((f2.set idx .wideLo64).set (idx + 1) .wideHi64)
  else
    none

def canReadWide64 (frame : List DexType) (idx : Nat) : Bool :=
  match frame[idx]?, frame[idx + 1]? with
  | some .wideLo64, some .wideHi64 => true
  | _, _ => false

theorem poisonOrphanAfterWrite32_length (frame : List DexType) (idx : Nat) :
    (poisonOrphanAfterWrite32 frame idx).length = frame.length := by
  unfold poisonOrphanAfterWrite32
  split
  · split <;> simp [List.length_set]
  · split
    · split <;> simp [List.length_set]
    · rfl
  · rfl

theorem writeReg32_length (frame out : List DexType) (idx : Nat) (ty : DexType)
    (h : writeReg32 frame idx ty = some out) : out.length = frame.length := by
  unfold writeReg32 at h
  split at h
  · injection h with hEq
    subst hEq
    simp [List.length_set, poisonOrphanAfterWrite32_length]
  · contradiction

theorem writeReg32_requires_scalar32 (frame out : List DexType) (idx : Nat) (ty : DexType)
    (h : writeReg32 frame idx ty = some out) : isScalar32Type ty = true := by
  unfold writeReg32 at h
  split at h
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  next => contradiction

theorem writeReg32_requires_in_bounds (frame out : List DexType) (idx : Nat) (ty : DexType)
    (h : writeReg32 frame idx ty = some out) : idx < frame.length /\ frame.length <= maxDexRegs := by
  unfold writeReg32 at h
  split at h
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.2, hc.1.1⟩
  next => contradiction

theorem writeRegWide64_length (frame out : List DexType) (idx : Nat)
    (h : writeRegWide64 frame idx = some out) : out.length = frame.length := by
  unfold writeRegWide64 at h
  split at h
  · injection h with hEq
    subst hEq
    simp [List.length_set, poisonOrphanAfterWrite32_length]
  · contradiction

theorem writeRegWide64_requires_in_bounds (frame out : List DexType) (idx : Nat)
    (h : writeRegWide64 frame idx = some out) : idx + 1 < frame.length /\ frame.length <= maxDexRegs := by
  unfold writeRegWide64 at h
  split at h
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1⟩
  next => contradiction

theorem writeRegWide64_readable (frame out : List DexType) (idx : Nat)
    (h : writeRegWide64 frame idx = some out) : canReadWide64 out idx = true := by
  unfold writeRegWide64 at h
  split at h
  next hlt =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    injection h with hEq
    subst hEq
    unfold canReadWide64
    have hlen : (poisonOrphanAfterWrite32 (poisonOrphanAfterWrite32 frame idx) (idx + 1)).length = frame.length := by
      simp [poisonOrphanAfterWrite32_length]
    have h0 : idx < (poisonOrphanAfterWrite32 (poisonOrphanAfterWrite32 frame idx) (idx + 1)).length := by
      rw [hlen]; omega
    have h1 : idx + 1 < ((poisonOrphanAfterWrite32 (poisonOrphanAfterWrite32 frame idx) (idx + 1)).set idx .wideLo64).length := by
      rw [List.length_set, hlen]; exact hlt.2
    rw [List.getElem?_set_ne (by omega : idx + 1 ≠ idx)]
    rw [List.getElem?_set_self h0]
    rw [List.getElem?_set_self h1]
  next => contradiction

theorem writeRegWide64_attack_last_slot :
    writeRegWide64 [.int32, .int32] 1 = none := rfl

theorem writeReg32_attack_clobber_hi_poisons_lo :
    writeReg32 [.wideLo64, .wideHi64] 1 .int32 = some [.conflict, .int32] := rfl

theorem writeReg32_attack_clobber_lo_poisons_hi :
    writeReg32 [.wideLo64, .wideHi64] 0 .int32 = some [.int32, .conflict] := rfl

theorem writeReg32_attack_forge_wideLo_rejected :
    writeReg32 [.int32, .int32] 0 .wideLo64 = none := rfl

theorem writeReg32_attack_forge_wideHi_rejected :
    writeReg32 [.int32, .int32] 1 .wideHi64 = none := rfl

theorem writeReg32_attack_oob_rejected :
    writeReg32 [.int32] 99 .objRef = none := rfl

theorem writeReg32_attack_uninit_rejected :
    writeReg32 [.int32] 0 .uninit = none := rfl

theorem writeReg32_attack_conflict_rejected :
    writeReg32 [.int32] 0 .conflict = none := rfl

theorem writeRegWide64_attack_overlap_poisons_both_orphans :
    writeRegWide64 [.wideLo64, .wideHi64, .wideLo64, .wideHi64] 1 =
    some [.conflict, .wideLo64, .wideHi64, .conflict] := rfl

theorem wellFormedWidePairs_cons_nonwide {x : DexType} {rest : List DexType}
    (hx : x ≠ .wideLo64) (hy : x ≠ .wideHi64) :
    wellFormedWidePairs (x :: rest) = wellFormedWidePairs rest := by
  cases x <;> simp [wellFormedWidePairs] at hx hy ⊢

private theorem set_scalar_at_nonwide_preserves_wf :
    ∀ (frame : List DexType) (idx : Nat) (ty : DexType),
      wellFormedWidePairs frame = true ->
      ty ≠ .wideLo64 -> ty ≠ .wideHi64 ->
      (frame[idx]? = some .wideLo64 -> False) ->
      (frame[idx]? = some .wideHi64 -> False) ->
      wellFormedWidePairs (frame.set idx ty) = true
  | [], _, _, _, _, _, _, _ => rfl
  | x :: xs, 0, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_zero]
    rw [wellFormedWidePairs_cons_nonwide hlo hhi]
    cases x with
    | wideLo64 => exact absurd rfl hnotLo
    | wideHi64 => exact absurd rfl hnotHi
    | uninit | int32 | float32 | objRef | nullRef | conflict =>
      exact hwf
  | .wideLo64 :: .wideHi64 :: xs, 1, ty, _, _, _, _, hnotHi => by
    simp at hnotHi
  | .wideLo64 :: .wideHi64 :: xs, k + 2, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_scalar_at_nonwide_preserves_wf xs k ty hwf hlo hhi hnotLo hnotHi
  | .wideLo64 :: [], 1, _, hwf, _, _, _, _ => by
    simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: [], k + 2, _, hwf, _, _, _, _ => by
    simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .uninit :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .int32 :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .float32 :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .wideLo64 :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .objRef :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .nullRef :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .conflict :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideHi64 :: _, _, _, hwf, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .uninit :: xs, k + 1, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_scalar_at_nonwide_preserves_wf xs k ty hwf hlo hhi hnotLo hnotHi
  | .int32 :: xs, k + 1, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_scalar_at_nonwide_preserves_wf xs k ty hwf hlo hhi hnotLo hnotHi
  | .float32 :: xs, k + 1, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_scalar_at_nonwide_preserves_wf xs k ty hwf hlo hhi hnotLo hnotHi
  | .objRef :: xs, k + 1, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_scalar_at_nonwide_preserves_wf xs k ty hwf hlo hhi hnotLo hnotHi
  | .nullRef :: xs, k + 1, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_scalar_at_nonwide_preserves_wf xs k ty hwf hlo hhi hnotLo hnotHi
  | .conflict :: xs, k + 1, ty, hwf, hlo, hhi, hnotLo, hnotHi => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_scalar_at_nonwide_preserves_wf xs k ty hwf hlo hhi hnotLo hnotHi

private theorem set_pair_scalars_preserves_wf :
    ∀ (frame : List DexType) (idx : Nat) (t1 t2 : DexType),
      wellFormedWidePairs frame = true ->
      t1 ≠ .wideLo64 -> t1 ≠ .wideHi64 ->
      t2 ≠ .wideLo64 -> t2 ≠ .wideHi64 ->
      frame[idx]? = some .wideLo64 ->
      frame[idx + 1]? = some .wideHi64 ->
      wellFormedWidePairs ((frame.set (idx + 1) t2).set idx t1) = true
  | [], _, _, _, _, _, _, _, _, h0, _ => by simp at h0
  | .wideLo64 :: .wideHi64 :: xs, 0, t1, t2, hwf, h1l, h1h, h2l, h2h, _, _ => by
    simp only [List.set_cons_succ, List.set_cons_zero]
    rw [wellFormedWidePairs_cons_nonwide h1l h1h, wellFormedWidePairs_cons_nonwide h2l h2h]
    exact hwf
  | .wideLo64 :: .wideHi64 :: xs, 1, _, _, _, _, _, _, _, h0, _ => by
    simp at h0
  | .wideLo64 :: .wideHi64 :: xs, k + 2, t1, t2, hwf, h1l, h1h, h2l, h2h, h0, h1 => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_pair_scalars_preserves_wf xs k t1 t2 hwf h1l h1h h2l h2h h0 h1
  | .wideLo64 :: [], _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .uninit :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .int32 :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .float32 :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .wideLo64 :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .objRef :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .nullRef :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .conflict :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideHi64 :: _, _, _, _, hwf, _, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .uninit :: xs, 0, _, _, _, _, _, _, _, h0, _ => by simp at h0
  | .int32 :: xs, 0, _, _, _, _, _, _, _, h0, _ => by simp at h0
  | .float32 :: xs, 0, _, _, _, _, _, _, _, h0, _ => by simp at h0
  | .objRef :: xs, 0, _, _, _, _, _, _, _, h0, _ => by simp at h0
  | .nullRef :: xs, 0, _, _, _, _, _, _, _, h0, _ => by simp at h0
  | .conflict :: xs, 0, _, _, _, _, _, _, _, h0, _ => by simp at h0
  | .uninit :: xs, k + 1, t1, t2, hwf, h1l, h1h, h2l, h2h, h0, h1 => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_pair_scalars_preserves_wf xs k t1 t2 hwf h1l h1h h2l h2h h0 h1
  | .int32 :: xs, k + 1, t1, t2, hwf, h1l, h1h, h2l, h2h, h0, h1 => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_pair_scalars_preserves_wf xs k t1 t2 hwf h1l h1h h2l h2h h0 h1
  | .float32 :: xs, k + 1, t1, t2, hwf, h1l, h1h, h2l, h2h, h0, h1 => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_pair_scalars_preserves_wf xs k t1 t2 hwf h1l h1h h2l h2h h0 h1
  | .objRef :: xs, k + 1, t1, t2, hwf, h1l, h1h, h2l, h2h, h0, h1 => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_pair_scalars_preserves_wf xs k t1 t2 hwf h1l h1h h2l h2h h0 h1
  | .nullRef :: xs, k + 1, t1, t2, hwf, h1l, h1h, h2l, h2h, h0, h1 => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_pair_scalars_preserves_wf xs k t1 t2 hwf h1l h1h h2l h2h h0 h1
  | .conflict :: xs, k + 1, t1, t2, hwf, h1l, h1h, h2l, h2h, h0, h1 => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_pair_scalars_preserves_wf xs k t1 t2 hwf h1l h1h h2l h2h h0 h1

private theorem wellFormedWidePairs_hi_has_lo :
    ∀ (frame : List DexType) (idx : Nat),
      wellFormedWidePairs frame = true ->
      frame[idx]? = some .wideHi64 ->
      0 < idx /\ frame[idx - 1]? = some .wideLo64
  | [], _, _, h => by simp at h
  | .wideHi64 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .wideHi64 :: _, 0, _, h => by simp at h
  | .wideLo64 :: .wideHi64 :: _, 1, _, _ => ⟨by omega, rfl⟩
  | .wideLo64 :: .wideHi64 :: xs, k + 2, hwf, h => by
    simp only [wellFormedWidePairs] at hwf
    have hr := wellFormedWidePairs_hi_has_lo xs k hwf h
    cases k with
    | zero => exact absurd (Nat.lt_irrefl 0) (fun h0 => by cases hr.1)
    | succ k' => exact ⟨by omega, hr.2⟩
  | .wideLo64 :: [], _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .uninit :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .int32 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .float32 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .wideLo64 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .objRef :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .nullRef :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .conflict :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .uninit :: _, 0, _, h => by simp at h
  | .int32 :: _, 0, _, h => by simp at h
  | .float32 :: _, 0, _, h => by simp at h
  | .objRef :: _, 0, _, h => by simp at h
  | .nullRef :: _, 0, _, h => by simp at h
  | .conflict :: _, 0, _, h => by simp at h
  | .uninit :: xs, k + 1, hwf, h => by
    have hr := wellFormedWidePairs_hi_has_lo xs k hwf h
    cases k with
    | zero => exact absurd hr.1 (by omega)
    | succ k' => exact ⟨by omega, hr.2⟩
  | .int32 :: xs, k + 1, hwf, h => by
    have hr := wellFormedWidePairs_hi_has_lo xs k hwf h
    cases k with
    | zero => exact absurd hr.1 (by omega)
    | succ k' => exact ⟨by omega, hr.2⟩
  | .float32 :: xs, k + 1, hwf, h => by
    have hr := wellFormedWidePairs_hi_has_lo xs k hwf h
    cases k with
    | zero => exact absurd hr.1 (by omega)
    | succ k' => exact ⟨by omega, hr.2⟩
  | .objRef :: xs, k + 1, hwf, h => by
    have hr := wellFormedWidePairs_hi_has_lo xs k hwf h
    cases k with
    | zero => exact absurd hr.1 (by omega)
    | succ k' => exact ⟨by omega, hr.2⟩
  | .nullRef :: xs, k + 1, hwf, h => by
    have hr := wellFormedWidePairs_hi_has_lo xs k hwf h
    cases k with
    | zero => exact absurd hr.1 (by omega)
    | succ k' => exact ⟨by omega, hr.2⟩
  | .conflict :: xs, k + 1, hwf, h => by
    have hr := wellFormedWidePairs_hi_has_lo xs k hwf h
    cases k with
    | zero => exact absurd hr.1 (by omega)
    | succ k' => exact ⟨by omega, hr.2⟩

private theorem wellFormedWidePairs_lo_has_hi :
    ∀ (frame : List DexType) (idx : Nat),
      wellFormedWidePairs frame = true ->
      frame[idx]? = some .wideLo64 ->
      frame[idx + 1]? = some .wideHi64
  | [], _, _, h => by simp at h
  | .wideHi64 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .wideHi64 :: _, 0, _, _ => rfl
  | .wideLo64 :: .wideHi64 :: _, 1, _, h => by simp at h
  | .wideLo64 :: .wideHi64 :: xs, k + 2, hwf, h =>
    wellFormedWidePairs_lo_has_hi xs k hwf h
  | .wideLo64 :: [], _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .uninit :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .int32 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .float32 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .wideLo64 :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .objRef :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .nullRef :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .conflict :: _, _, hwf, _ => by simp [wellFormedWidePairs] at hwf
  | .uninit :: _, 0, _, h => by simp at h
  | .int32 :: _, 0, _, h => by simp at h
  | .float32 :: _, 0, _, h => by simp at h
  | .objRef :: _, 0, _, h => by simp at h
  | .nullRef :: _, 0, _, h => by simp at h
  | .conflict :: _, 0, _, h => by simp at h
  | .uninit :: xs, k + 1, hwf, h => wellFormedWidePairs_lo_has_hi xs k hwf h
  | .int32 :: xs, k + 1, hwf, h => wellFormedWidePairs_lo_has_hi xs k hwf h
  | .float32 :: xs, k + 1, hwf, h => wellFormedWidePairs_lo_has_hi xs k hwf h
  | .objRef :: xs, k + 1, hwf, h => wellFormedWidePairs_lo_has_hi xs k hwf h
  | .nullRef :: xs, k + 1, hwf, h => wellFormedWidePairs_lo_has_hi xs k hwf h
  | .conflict :: xs, k + 1, hwf, h => wellFormedWidePairs_lo_has_hi xs k hwf h

theorem poisonAndSetScalar_preserves_wf (frame : List DexType) (idx : Nat) (ty : DexType)
    (hwf : wellFormedWidePairs frame = true)
    (hlo : ty ≠ .wideLo64) (hhi : ty ≠ .wideHi64) :
    wellFormedWidePairs ((poisonOrphanAfterWrite32 frame idx).set idx ty) = true := by
  unfold poisonOrphanAfterWrite32
  cases hget : frame[idx]? with
  | none =>
    exact set_scalar_at_nonwide_preserves_wf frame idx ty hwf hlo hhi
      (by simp [hget]) (by simp [hget])
  | some v =>
    cases v with
    | wideLo64 =>
      have hnext := wellFormedWidePairs_lo_has_hi frame idx hwf hget
      dsimp only
      rw [hnext]
      exact set_pair_scalars_preserves_wf frame idx ty .conflict hwf hlo hhi
        (by decide) (by decide) hget hnext
    | wideHi64 =>
      have ⟨hpos, hprev⟩ := wellFormedWidePairs_hi_has_lo frame idx hwf hget
      dsimp only
      rw [ite_eq_left hpos, hprev]
      have heq : idx = (idx - 1) + 1 := by omega
      have hprev' : frame[idx - 1]? = some .wideLo64 := hprev
      have hget' : frame[(idx - 1) + 1]? = some .wideHi64 := by rw [← heq]; exact hget
      have hcomm : (frame.set (idx - 1) .conflict).set idx ty =
          (frame.set ((idx - 1) + 1) ty).set (idx - 1) .conflict := by
        rw [← heq, List.set_comm .conflict ty (by omega : idx - 1 ≠ idx)]
      rw [hcomm]
      exact set_pair_scalars_preserves_wf frame (idx - 1) .conflict ty hwf
        (by decide) (by decide) hlo hhi hprev' hget'
    | uninit | int32 | float32 | objRef | nullRef | conflict =>
      exact set_scalar_at_nonwide_preserves_wf frame idx ty hwf hlo hhi
        (by simp [hget]) (by simp [hget])

theorem writeReg32_preserves_wellFormedWidePairs (frame out : List DexType) (idx : Nat) (ty : DexType)
    (hwf : wellFormedWidePairs frame = true)
    (hw : writeReg32 frame idx ty = some out) :
    wellFormedWidePairs out = true := by
  have hsc := writeReg32_requires_scalar32 frame out idx ty hw
  have hlo : ty ≠ .wideLo64 := by cases ty <;> simp [isScalar32Type] at hsc ⊢
  have hhi : ty ≠ .wideHi64 := by cases ty <;> simp [isScalar32Type] at hsc ⊢
  unfold writeReg32 at hw
  split at hw
  · injection hw with hEq
    subst hEq
    exact poisonAndSetScalar_preserves_wf frame idx ty hwf hlo hhi
  · contradiction

private theorem set_wide_pair_over_scalars_preserves_wf :
    ∀ (frame : List DexType) (idx : Nat),
      wellFormedWidePairs frame = true ->
      idx + 1 < frame.length ->
      frame[idx]? ≠ some .wideLo64 -> frame[idx]? ≠ some .wideHi64 ->
      frame[idx + 1]? ≠ some .wideLo64 -> frame[idx + 1]? ≠ some .wideHi64 ->
      wellFormedWidePairs ((frame.set idx .wideLo64).set (idx + 1) .wideHi64) = true
  | [], _, _, hlt, _, _, _, _ => by simp at hlt
  | [_], 0, _, hlt, _, _, _, _ => by simp at hlt
  | [_], _ + 1, _, hlt, _, _, _, _ => by simp at hlt
  | x :: y :: xs, 0, hwf, _, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_zero, List.set_cons_succ, wellFormedWidePairs]
    cases x with
    | wideLo64 => exact absurd rfl h0l
    | wideHi64 => exact absurd rfl h0h
    | uninit | int32 | float32 | objRef | nullRef | conflict =>
      cases y with
      | wideLo64 => exact absurd rfl h1l
      | wideHi64 => exact absurd rfl h1h
      | uninit | int32 | float32 | objRef | nullRef | conflict =>
        exact hwf
  | .wideLo64 :: .wideHi64 :: _, 1, _, _, h0l, h0h, _, _ => by simp at h0h
  | .wideLo64 :: .wideHi64 :: xs, k + 2, hwf, hlt, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_wide_pair_over_scalars_preserves_wf xs k hwf (by simp at hlt; omega) h0l h0h h1l h1h
  | .wideLo64 :: .uninit :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .int32 :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .float32 :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .wideLo64 :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .objRef :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .nullRef :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideLo64 :: .conflict :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .wideHi64 :: _, _, hwf, _, _, _, _, _ => by simp [wellFormedWidePairs] at hwf
  | .uninit :: xs, k + 1, hwf, hlt, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_wide_pair_over_scalars_preserves_wf xs k hwf (by simp at hlt; omega) h0l h0h h1l h1h
  | .int32 :: xs, k + 1, hwf, hlt, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_wide_pair_over_scalars_preserves_wf xs k hwf (by simp at hlt; omega) h0l h0h h1l h1h
  | .float32 :: xs, k + 1, hwf, hlt, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_wide_pair_over_scalars_preserves_wf xs k hwf (by simp at hlt; omega) h0l h0h h1l h1h
  | .objRef :: xs, k + 1, hwf, hlt, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_wide_pair_over_scalars_preserves_wf xs k hwf (by simp at hlt; omega) h0l h0h h1l h1h
  | .nullRef :: xs, k + 1, hwf, hlt, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_wide_pair_over_scalars_preserves_wf xs k hwf (by simp at hlt; omega) h0l h0h h1l h1h
  | .conflict :: xs, k + 1, hwf, hlt, h0l, h0h, h1l, h1h => by
    simp only [List.set_cons_succ, wellFormedWidePairs] at hwf ⊢
    exact set_wide_pair_over_scalars_preserves_wf xs k hwf (by simp at hlt; omega) h0l h0h h1l h1h

theorem writeRegWide64_preserves_wellFormedWidePairs (frame out : List DexType) (idx : Nat)
    (hwf : wellFormedWidePairs frame = true)
    (hw : writeRegWide64 frame idx = some out) :
    wellFormedWidePairs out = true := by
  have ⟨hlt, _⟩ := writeRegWide64_requires_in_bounds frame out idx hw
  unfold writeRegWide64 at hw
  split at hw
  next =>
    injection hw with hEq
    subst hEq
    let f1 := poisonOrphanAfterWrite32 frame idx
    let f2 := poisonOrphanAfterWrite32 f1 (idx + 1)
    have hlen1 : f1.length = frame.length := poisonOrphanAfterWrite32_length frame idx
    have hlen2 : f2.length = frame.length := by
      simpa [f2, hlen1] using poisonOrphanAfterWrite32_length f1 (idx + 1)
    have hstep1 : wellFormedWidePairs (f1.set idx .conflict) = true :=
      poisonAndSetScalar_preserves_wf frame idx .conflict hwf (by decide) (by decide)
    have hstep2 : wellFormedWidePairs ((poisonOrphanAfterWrite32 (f1.set idx .conflict) (idx + 1)).set (idx + 1) .conflict) = true :=
      poisonAndSetScalar_preserves_wf (f1.set idx .conflict) (idx + 1) .conflict hstep1 (by decide) (by decide)
    have hclean_eq :
        (f2.set idx .conflict).set (idx + 1) .conflict =
        (poisonOrphanAfterWrite32 (f1.set idx .conflict) (idx + 1)).set (idx + 1) .conflict := by
      cases hget0 : frame[idx]? with
      | none =>
        have hle := List.getElem?_eq_none_iff.mp hget0
        omega
      | some v0 =>
        cases v0 with
        | wideLo64 =>
          have hnext := wellFormedWidePairs_lo_has_hi frame idx hwf hget0
          have hf1 : f1 = frame.set (idx + 1) .conflict := by
            simp [f1, poisonOrphanAfterWrite32, hget0, hnext]
          have hf1_at : f1[idx + 1]? = some .conflict := by
            rw [hf1, List.getElem?_set_self (by omega : idx + 1 < frame.length)]
          have hf1c_at : (f1.set idx .conflict)[idx + 1]? = some .conflict := by
            rw [List.getElem?_set_ne (by omega : idx ≠ idx + 1), hf1_at]
          have hf2 : f2 = f1 := by simp [f2, poisonOrphanAfterWrite32, hf1_at]
          rw [hf2]
          simp [poisonOrphanAfterWrite32, hf1c_at]
        | wideHi64 =>
          have ⟨hpos, hprev⟩ := wellFormedWidePairs_hi_has_lo frame idx hwf hget0
          have hf1 : f1 = frame.set (idx - 1) .conflict := by
            simp [f1, poisonOrphanAfterWrite32, hget0, hpos, hprev]
          have hf1_1 : f1[idx + 1]? = frame[idx + 1]? := by
            rw [hf1, List.getElem?_set_ne (by omega : idx - 1 ≠ idx + 1)]
          have hf1c_1 : (f1.set idx .conflict)[idx + 1]? = frame[idx + 1]? := by
            rw [List.getElem?_set_ne (by omega : idx ≠ idx + 1), hf1_1]
          cases hget1 : frame[idx + 1]? with
          | none =>
            simp [f2, poisonOrphanAfterWrite32, hf1_1, hf1c_1, hget1]
          | some v1 =>
            cases v1 with
            | wideLo64 =>
              have hnext1 := wellFormedWidePairs_lo_has_hi frame (idx + 1) hwf hget1
              have hf1_2 : f1[idx + 2]? = some .wideHi64 := by
                rw [hf1, List.getElem?_set_ne (by omega : idx - 1 ≠ idx + 2)]; exact hnext1
              have hf1c_2 : (f1.set idx .conflict)[idx + 2]? = some .wideHi64 := by
                rw [List.getElem?_set_ne (by omega : idx ≠ idx + 2), hf1_2]
              have heq_f2 : f2 = f1.set (idx + 2) .conflict := by
                simp [f2, poisonOrphanAfterWrite32, hf1_1, hget1, hf1_2]
              have heq_r : poisonOrphanAfterWrite32 (f1.set idx .conflict) (idx + 1) =
                  (f1.set idx .conflict).set (idx + 2) .conflict := by
                simp [poisonOrphanAfterWrite32, hf1c_1, hget1, hf1c_2]
              rw [heq_f2, heq_r, List.set_comm DexType.conflict DexType.conflict (by omega : idx + 2 ≠ idx)]
            | wideHi64 =>
              have hf1_0 : f1[idx]? = some .wideHi64 := by
                rw [hf1, List.getElem?_set_ne (by omega : idx - 1 ≠ idx), hget0]
              have hf1c_0 : (f1.set idx .conflict)[idx]? = some .conflict := by
                rw [List.getElem?_set_self (by rw [hlen1]; omega)]
              have heq_f2 : f2 = f1 := by
                unfold f2 poisonOrphanAfterWrite32
                rw [hf1_1, hget1]; dsimp only
                rw [ite_eq_left (by omega : idx + 1 > 0)]
                have hsub : idx + 1 - 1 = idx := by omega
                rw [hsub, hf1_0]
              have heq_r : poisonOrphanAfterWrite32 (f1.set idx .conflict) (idx + 1) = f1.set idx .conflict := by
                unfold poisonOrphanAfterWrite32
                rw [hf1c_1, hget1]; dsimp only
                rw [ite_eq_left (by omega : idx + 1 > 0)]
                have hsub : idx + 1 - 1 = idx := by omega
                rw [hsub, hf1c_0]
              rw [heq_f2, heq_r]
            | uninit | int32 | float32 | objRef | nullRef | conflict =>
              simp [f2, poisonOrphanAfterWrite32, hf1_1, hf1c_1, hget1]
        | uninit | int32 | float32 | objRef | nullRef | conflict =>
          have hf1 : f1 = frame := by simp [f1, poisonOrphanAfterWrite32, hget0]
          have hf1c_1 : (f1.set idx .conflict)[idx + 1]? = frame[idx + 1]? := by
            rw [hf1, List.getElem?_set_ne (by omega : idx ≠ idx + 1)]
          cases hget1 : frame[idx + 1]? with
          | none =>
            simp [f2, poisonOrphanAfterWrite32, hf1, hget1]
          | some v1 =>
            cases v1 with
            | wideLo64 =>
              have hnext1 := wellFormedWidePairs_lo_has_hi frame (idx + 1) hwf hget1
              have hf1c_2 : (frame.set idx .conflict)[idx + 2]? = some .wideHi64 := by
                rw [List.getElem?_set_ne (by omega : idx ≠ idx + 2)]; exact hnext1
              simp [f2, poisonOrphanAfterWrite32, hf1, hget1, hnext1, hf1c_2]
              rw [List.set_comm DexType.conflict DexType.conflict (by omega : idx + 2 ≠ idx)]
            | wideHi64 =>
              have ⟨_, hprev1⟩ := wellFormedWidePairs_hi_has_lo frame (idx + 1) hwf hget1
              have hprev1' : frame[idx]? = some .wideLo64 := hprev1
              rw [hget0] at hprev1'; cases hprev1'
            | uninit | int32 | float32 | objRef | nullRef | conflict =>
              simp [f2, poisonOrphanAfterWrite32, hf1, hget1]
    have hwf_clean : wellFormedWidePairs ((f2.set idx .conflict).set (idx + 1) .conflict) = true := by
      rw [hclean_eq]; exact hstep2
    have hrepl : (f2.set idx .wideLo64).set (idx + 1) .wideHi64 =
        (((f2.set idx .conflict).set (idx + 1) .conflict).set idx .wideLo64).set (idx + 1) .wideHi64 := by
      have hc1 : ((f2.set idx .conflict).set (idx + 1) .conflict).set idx .wideLo64 =
          (f2.set idx .wideLo64).set (idx + 1) .conflict := by
        rw [List.set_comm DexType.conflict DexType.wideLo64 (by omega : idx + 1 ≠ idx)]
        simp [List.set_set]
      rw [hc1, List.set_set]
    rw [hrepl]
    apply set_wide_pair_over_scalars_preserves_wf _ idx hwf_clean
    · simp [List.length_set, hlen2]; exact hlt
    · rw [List.getElem?_set_ne (by omega : idx + 1 ≠ idx),
          List.getElem?_set_self (by rw [hlen2]; omega)]; decide
    · rw [List.getElem?_set_ne (by omega : idx + 1 ≠ idx),
          List.getElem?_set_self (by rw [hlen2]; omega)]; decide
    · rw [List.getElem?_set_self (by rw [List.length_set, hlen2]; omega)]; decide
    · rw [List.getElem?_set_self (by rw [List.length_set, hlen2]; omega)]; decide
  next => contradiction

def mergeFrames : List DexType -> List DexType -> Option (List DexType)
  | [], [] => some []
  | a :: as, b :: bs =>
    match mergeFrames as bs with
    | some rest => some (meetDexType a b :: rest)
    | none => none
  | _, _ => none

def mergeFramesSafe (a b : List DexType) : Option (List DexType) :=
  match mergeFrames a b with
  | some m =>
    if m.length <= maxDexRegs && wellFormedWidePairs m && !m.contains .conflict then
      some m
    else
      none
  | none => none

theorem mergeFrames_comm (a b : List DexType) : mergeFrames a b = mergeFrames b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      unfold mergeFrames
      rw [ih ys, meetDexType_comm x y]

theorem mergeFrames_idem (a : List DexType) : mergeFrames a a = some a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    unfold mergeFrames
    rw [ih, meetDexType_idem x]

theorem mergeFrames_length (a b m : List DexType)
    (h : mergeFrames a b = some m) : a.length = m.length /\ b.length = m.length := by
  induction a generalizing b m with
  | nil =>
    cases b with
    | nil => simp [mergeFrames] at h; subst h; exact ⟨rfl, rfl⟩
    | cons _ _ => simp [mergeFrames] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [mergeFrames] at h
    | cons y ys =>
      unfold mergeFrames at h
      cases hr : mergeFrames xs ys with
      | none => rw [hr] at h; contradiction
      | some rest =>
        rw [hr] at h
        injection h with hEq
        subst hEq
        have hlen := ih ys rest hr
        exact ⟨congrArg Nat.succ hlen.1, congrArg Nat.succ hlen.2⟩

theorem mergeFrames_preserves_wellFormedWidePairs :
    ∀ (a b m : List DexType),
      wellFormedWidePairs a = true ->
      wellFormedWidePairs b = true ->
      mergeFrames a b = some m ->
      .conflict ∉ m ->
      wellFormedWidePairs m = true
  | [], [], m, _, _, hm, _ => by
    simp [mergeFrames] at hm; subst hm; rfl
  | a :: as, b :: bs, m, ha, hb, hm, hnc => by
    unfold mergeFrames at hm
    cases hr : mergeFrames as bs with
    | none => rw [hr] at hm; contradiction
    | some rest =>
      rw [hr] at hm
      injection hm with hEq; subst hEq
      have hheadNc : meetDexType a b ≠ .conflict := fun hc => hnc (hc ▸ List.mem_cons_self)
      have hrestNc : .conflict ∉ rest := fun hc => hnc (List.mem_cons_of_mem _ hc)
      cases a with
      | wideLo64 =>
        cases as with
        | nil => simp [wellFormedWidePairs] at ha
        | cons a2 as2 =>
          cases a2 with
          | wideHi64 =>
            cases b with
            | wideLo64 =>
              cases bs with
              | nil => simp [wellFormedWidePairs] at hb
              | cons b2 bs2 =>
                cases b2 with
                | wideHi64 =>
                  unfold mergeFrames at hr
                  cases hr2 : mergeFrames as2 bs2 with
                  | none => rw [hr2] at hr; contradiction
                  | some rest2 =>
                    rw [hr2] at hr; injection hr with hEq2; subst hEq2
                    have hrest2Nc : .conflict ∉ rest2 := fun hc => hrestNc (List.mem_cons_of_mem _ hc)
                    simp only [meetDexType, wellFormedWidePairs] at ha hb ⊢
                    exact mergeFrames_preserves_wellFormedWidePairs as2 bs2 rest2 ha hb hr2 hrest2Nc
                | _ => simp [wellFormedWidePairs] at hb
            | _ => simp [meetDexType] at hheadNc
          | _ => simp [wellFormedWidePairs] at ha
      | wideHi64 => simp [wellFormedWidePairs] at ha
      | uninit | int32 | float32 | objRef | nullRef | conflict =>
        have hwa : wellFormedWidePairs as = true := by
          simp only [wellFormedWidePairs] at ha; exact ha
        cases b with
        | wideLo64 => simp [meetDexType] at hheadNc
        | wideHi64 => simp [wellFormedWidePairs] at hb
        | conflict => simp [meetDexType] at hheadNc
        | uninit | int32 | float32 | objRef | nullRef =>
          have hwb : wellFormedWidePairs bs = true := by
            simp only [wellFormedWidePairs] at hb; exact hb
          have hmrec := mergeFrames_preserves_wellFormedWidePairs as bs rest hwa hwb hr hrestNc
          all_goals
            simp [meetDexType] at hheadNc ⊢
            try exact hmrec
  | [], _ :: _, _, _, _, hm, _ => by simp [mergeFrames] at hm
  | _ :: _, [], _, _, _, hm, _ => by simp [mergeFrames] at hm

theorem mergeFrames_attack_length_mismatch :
    mergeFrames [.int32] [.int32, .float32] = none := rfl

theorem mergeFrames_attack_uninit_obj_conflict :
    mergeFrames [.objRef] [.uninit] = some [.conflict] /\
    mergeFramesSafe [.objRef] [.uninit] = none := by
  exact ⟨rfl, rfl⟩

theorem mergeFrames_attack_forged_wide_rejected :
    mergeFrames [.wideLo64, .uninit] [.uninit, .wideHi64] = some [.conflict, .conflict] /\
    mergeFramesSafe [.wideLo64, .uninit] [.uninit, .wideHi64] = none := by
  exact ⟨rfl, rfl⟩

def checkClassCastOutcome (srcClassId targetClassId : Nat)
    (subtypePairs : List (Nat × Nat)) : Bool :=
  srcClassId == targetClassId || subtypePairs.contains (srcClassId, targetClassId)

theorem checkClassCastOutcome_refl (cls : Nat) (pairs : List (Nat × Nat)) :
    checkClassCastOutcome cls cls pairs = true := by
  simp [checkClassCastOutcome]

theorem checkClassCastOutcome_attack_unrelated :
    checkClassCastOutcome 1 2 [(1, 3), (3, 4)] = false := rfl

inductive PrevInsnKind where
  | other
  | invoke
  | filledNewArray
deriving Repr, DecidableEq

inductive InvokeRetKind where
  | void
  | int32
  | wide64
  | objRef
deriving Repr, DecidableEq

inductive MoveResultKind where
  | int32
  | wide64
  | objRef
deriving Repr, DecidableEq

def checkMoveResultAdjacent (prevKind : PrevInsnKind) (curIsMoveResult : Bool) : Bool :=
  if curIsMoveResult then
    match prevKind with
    | .invoke => true
    | .filledNewArray => true
    | .other => false
  else
    true

def checkMoveResultAdjacentStrict (prevKind : PrevInsnKind) (prevRet : InvokeRetKind)
    (isBranchTarget : Bool) (moveKind : Option MoveResultKind) : Bool :=
  match moveKind with
  | none => true
  | some mk =>
    if isBranchTarget then
      false
    else
      match prevKind, prevRet, mk with
      | .invoke, .int32, .int32 => true
      | .invoke, .wide64, .wide64 => true
      | .invoke, .objRef, .objRef => true
      | .filledNewArray, .objRef, .objRef => true
      | _, _, _ => false

def checkMoveExceptionFirst (isHandlerEntry : Bool) (hasPriorInsn : Bool) (curIsMoveExc : Bool) : Bool :=
  if curIsMoveExc then
    isHandlerEntry && !hasPriorInsn
  else
    true

def checkMoveExceptionFirstStrict (isHandlerEntry hasPriorInsn hasNormalPred : Bool)
    (curIsMoveExc : Bool) : Bool :=
  if curIsMoveExc then
    isHandlerEntry && !hasPriorInsn && !hasNormalPred
  else
    true

def isStrictlyAscendingNat : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyAscendingNat (b :: rest)

def insnStartsValid (insnsSize : Nat) (insnStarts : List Nat) : Bool :=
  match insnStarts with
  | [] => false
  | h :: _ =>
    (h == 0) &&
    isStrictlyAscendingNat insnStarts &&
    insnStarts.all (fun off => decide (off < insnsSize))

def validBranchTarget (insnsSize target : Nat) (insnStarts : List Nat) : Bool :=
  decide (target < insnsSize) && insnStarts.contains target

def validBranchTargetStrict (insnsSize target : Nat) (insnStarts : List Nat) : Bool :=
  insnStartsValid insnsSize insnStarts && validBranchTarget insnsSize target insnStarts

theorem checkMoveResultAdjacent_sound (prevKind : PrevInsnKind)
    (h : checkMoveResultAdjacent prevKind true = true) :
    prevKind = .invoke \/ prevKind = .filledNewArray := by
  cases prevKind with
  | invoke => exact Or.inl rfl
  | filledNewArray => exact Or.inr rfl
  | other => simp [checkMoveResultAdjacent] at h

theorem checkMoveResultAdjacentStrict_rejects_void :
    checkMoveResultAdjacentStrict .invoke .void false (some .int32) = false := rfl

theorem checkMoveResultAdjacentStrict_rejects_width_mismatch :
    checkMoveResultAdjacentStrict .invoke .int32 false (some .wide64) = false := rfl

theorem checkMoveResultAdjacentStrict_rejects_branch_target :
    checkMoveResultAdjacentStrict .invoke .int32 true (some .int32) = false := rfl

theorem checkMoveResultAdjacentStrict_rejects_filled_new_array_int :
    checkMoveResultAdjacentStrict .filledNewArray .objRef false (some .int32) = false := rfl

theorem checkMoveResultAdjacentStrict_accepts_valid_invoke :
    checkMoveResultAdjacentStrict .invoke .objRef false (some .objRef) = true := rfl

theorem checkMoveResultAdjacent_attack_after_other :
    checkMoveResultAdjacent .other true = false := rfl

theorem checkMoveResultAdjacent_valid_after_invoke :
    checkMoveResultAdjacent .invoke true = true := rfl

theorem checkMoveResultAdjacent_valid_after_filled_new_array :
    checkMoveResultAdjacent .filledNewArray true = true := rfl

theorem checkMoveExceptionFirst_sound (isHandlerEntry hasPriorInsn : Bool)
    (h : checkMoveExceptionFirst isHandlerEntry hasPriorInsn true = true) :
    isHandlerEntry = true /\ hasPriorInsn = false := by
  cases isHandlerEntry <;> cases hasPriorInsn <;> simp [checkMoveExceptionFirst] at h ⊢

theorem checkMoveExceptionFirstStrict_sound (isHandlerEntry hasPriorInsn hasNormalPred : Bool)
    (h : checkMoveExceptionFirstStrict isHandlerEntry hasPriorInsn hasNormalPred true = true) :
    isHandlerEntry = true /\ hasPriorInsn = false /\ hasNormalPred = false := by
  cases isHandlerEntry <;> cases hasPriorInsn <;> cases hasNormalPred <;>
    simp [checkMoveExceptionFirstStrict] at h ⊢

theorem checkMoveExceptionFirstStrict_attack_normal_fallthrough :
    checkMoveExceptionFirstStrict true false true true = false := rfl

theorem checkMoveExceptionFirst_attack_non_handler :
    checkMoveExceptionFirst false false true = false := rfl

theorem checkMoveExceptionFirst_attack_after_prior :
    checkMoveExceptionFirst true true true = false := rfl

theorem checkMoveExceptionFirst_valid_entry :
    checkMoveExceptionFirst true false true = true := rfl

theorem validBranchTarget_sound (insnsSize target : Nat) (insnStarts : List Nat)
    (h : validBranchTarget insnsSize target insnStarts = true) :
    target < insnsSize /\ target ∈ insnStarts := by
  unfold validBranchTarget at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
  exact h

theorem validBranchTarget_complete (insnsSize target : Nat) (insnStarts : List Nat)
    (hbound : target < insnsSize) (hmem : target ∈ insnStarts) :
    validBranchTarget insnsSize target insnStarts = true := by
  unfold validBranchTarget
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
  exact ⟨hbound, hmem⟩

theorem validBranchTargetStrict_attack_unsorted :
    validBranchTargetStrict 10 4 [0, 4, 2, 7] = false := rfl

theorem validBranchTargetStrict_attack_no_zero_start :
    validBranchTargetStrict 10 4 [2, 4, 7] = false := rfl

theorem validBranchTarget_attack_mid_insn :
    validBranchTarget 10 3 [0, 2, 4, 7] = false := rfl

theorem validBranchTarget_attack_oob :
    validBranchTarget 10 10 [0, 2, 4, 7, 10] = false := rfl

inductive SsaType where
  | i32
  | f32
  | i64
  | objHandle
deriving Repr, DecidableEq

def ssaWidth : SsaType -> Nat
  | .i64 => 2
  | _ => 1

def totalSsaWidth : List SsaType -> Nat
  | [] => 0
  | t :: rest => ssaWidth t + totalSsaWidth rest

def frameToSsaParams : List DexType -> Option (List SsaType)
  | [] => some []
  | .int32 :: rest =>
    match frameToSsaParams rest with
    | some params => some (.i32 :: params)
    | none => none
  | .float32 :: rest =>
    match frameToSsaParams rest with
    | some params => some (.f32 :: params)
    | none => none
  | .objRef :: rest =>
    match frameToSsaParams rest with
    | some params => some (.objHandle :: params)
    | none => none
  | .nullRef :: rest =>
    match frameToSsaParams rest with
    | some params => some (.objHandle :: params)
    | none => none
  | .wideLo64 :: .wideHi64 :: rest =>
    match frameToSsaParams rest with
    | some params => some (.i64 :: params)
    | none => none
  | _ :: _ => none

theorem frameToSsaParams_cases {frame : List DexType} {params : List SsaType}
    (h : frameToSsaParams frame = some params) :
    (frame = [] /\ params = []) \/
    (∃ r p, frame = .int32 :: r /\ params = .i32 :: p /\ frameToSsaParams r = some p) \/
    (∃ r p, frame = .float32 :: r /\ params = .f32 :: p /\ frameToSsaParams r = some p) \/
    (∃ r p, frame = .objRef :: r /\ params = .objHandle :: p /\ frameToSsaParams r = some p) \/
    (∃ r p, frame = .nullRef :: r /\ params = .objHandle :: p /\ frameToSsaParams r = some p) \/
    (∃ r p, frame = .wideLo64 :: .wideHi64 :: r /\ params = .i64 :: p /\ frameToSsaParams r = some p) := by
  cases frame with
  | nil =>
    simp [frameToSsaParams] at h
    exact Or.inl ⟨rfl, h⟩
  | cons x xs =>
    cases x with
    | int32 =>
      unfold frameToSsaParams at h
      cases hr : frameToSsaParams xs with
      | none => rw [hr] at h; contradiction
      | some p =>
        rw [hr] at h; injection h with hp
        exact Or.inr (Or.inl ⟨xs, p, rfl, hp.symm, hr⟩)
    | float32 =>
      unfold frameToSsaParams at h
      cases hr : frameToSsaParams xs with
      | none => rw [hr] at h; contradiction
      | some p =>
        rw [hr] at h; injection h with hp
        exact Or.inr (Or.inr (Or.inl ⟨xs, p, rfl, hp.symm, hr⟩))
    | objRef =>
      unfold frameToSsaParams at h
      cases hr : frameToSsaParams xs with
      | none => rw [hr] at h; contradiction
      | some p =>
        rw [hr] at h; injection h with hp
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, p, rfl, hp.symm, hr⟩)))
    | nullRef =>
      unfold frameToSsaParams at h
      cases hr : frameToSsaParams xs with
      | none => rw [hr] at h; contradiction
      | some p =>
        rw [hr] at h; injection h with hp
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, p, rfl, hp.symm, hr⟩))))
    | wideLo64 =>
      cases xs with
      | nil => simp [frameToSsaParams] at h
      | cons x2 xs2 =>
        cases x2 with
        | wideHi64 =>
          unfold frameToSsaParams at h
          cases hr : frameToSsaParams xs2 with
          | none => rw [hr] at h; contradiction
          | some p =>
            rw [hr] at h; injection h with hp
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨xs2, p, rfl, hp.symm, hr⟩))))
        | _ => simp [frameToSsaParams] at h
    | uninit => simp [frameToSsaParams] at h
    | wideHi64 => simp [frameToSsaParams] at h
    | conflict => simp [frameToSsaParams] at h

theorem frameToSsaParams_implies_wellFormedWidePairs (frame : List DexType) (params : List SsaType)
    (h : frameToSsaParams frame = some params) :
    wellFormedWidePairs frame = true := by
  induction params generalizing frame with
  | nil =>
    rcases frameToSsaParams_cases h with ⟨rfl, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> try contradiction
    rfl
  | cons p ps ih =>
    rcases frameToSsaParams_cases h with ⟨_, hc⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩
    · contradiction
    · injection heq with _ hq; subst hq; exact ih r hr
    · injection heq with _ hq; subst hq; exact ih r hr
    · injection heq with _ hq; subst hq; exact ih r hr
    · injection heq with _ hq; subst hq; exact ih r hr
    · injection heq with _ hq; subst hq; exact ih r hr

theorem frameToSsaParams_width_eq (frame : List DexType) (params : List SsaType)
    (h : frameToSsaParams frame = some params) :
    totalSsaWidth params = frame.length := by
  induction params generalizing frame with
  | nil =>
    rcases frameToSsaParams_cases h with ⟨rfl, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> try contradiction
    rfl
  | cons p ps ih =>
    rcases frameToSsaParams_cases h with ⟨_, hc⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩ | ⟨r, q, rfl, heq, hr⟩
    · contradiction
    · injection heq with hp hq; subst hp hq
      have hw := ih r hr; simp [totalSsaWidth, ssaWidth, hw]; omega
    · injection heq with hp hq; subst hp hq
      have hw := ih r hr; simp [totalSsaWidth, ssaWidth, hw]; omega
    · injection heq with hp hq; subst hp hq
      have hw := ih r hr; simp [totalSsaWidth, ssaWidth, hw]; omega
    · injection heq with hp hq; subst hp hq
      have hw := ih r hr; simp [totalSsaWidth, ssaWidth, hw]; omega
    · injection heq with hp hq; subst hp hq
      have hw := ih r hr; simp [totalSsaWidth, ssaWidth, hw]; omega

theorem totalSsaWidth_ge_length (params : List SsaType) :
    params.length <= totalSsaWidth params := by
  induction params with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    cases p <;> simp [totalSsaWidth, ssaWidth] <;> omega

theorem totalSsaWidth_gt_length_of_i64 (params : List SsaType)
    (h : .i64 ∈ params) : params.length < totalSsaWidth params := by
  induction params with
  | nil => cases h
  | cons p ps ih =>
    cases p with
    | i64 =>
      have hge := totalSsaWidth_ge_length ps
      simp [totalSsaWidth, ssaWidth]; omega
    | i32 =>
      cases h with
      | tail _ hmem =>
        have hlt := ih hmem; simp [totalSsaWidth, ssaWidth]; omega
    | f32 =>
      cases h with
      | tail _ hmem =>
        have hlt := ih hmem; simp [totalSsaWidth, ssaWidth]; omega
    | objHandle =>
      cases h with
      | tail _ hmem =>
        have hlt := ih hmem; simp [totalSsaWidth, ssaWidth]; omega

theorem frameToSsaParams_arity_le_length (frame : List DexType) (params : List SsaType)
    (h : frameToSsaParams frame = some params) :
    params.length <= frame.length := by
  have hw := frameToSsaParams_width_eq frame params h
  have hge := totalSsaWidth_ge_length params
  omega

theorem frameToSsaParams_wide_collapses (frame : List DexType) (params : List SsaType)
    (h : frameToSsaParams frame = some params)
    (hi64 : .i64 ∈ params) :
    params.length < frame.length := by
  have hw := frameToSsaParams_width_eq frame params h
  have hlt := totalSsaWidth_gt_length_of_i64 params hi64
  omega

theorem frameToSsaParams_merge_of_eq (a b : List DexType) (p : List SsaType)
    (ha : frameToSsaParams a = some p)
    (hb : frameToSsaParams b = some p) :
    ∃ m, mergeFrames a b = some m /\ frameToSsaParams m = some p := by
  induction p generalizing a b with
  | nil =>
    have ha' : a = [] := by
      rcases frameToSsaParams_cases ha with ⟨r, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩
      · exact r
      · cases hc
      · cases hc
      · cases hc
      · cases hc
      · cases hc
    have hb' : b = [] := by
      rcases frameToSsaParams_cases hb with ⟨r, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩
      · exact r
      · cases hc
      · cases hc
      · cases hc
      · cases hc
      · cases hc
    subst ha' hb'
    exact ⟨[], rfl, rfl⟩
  | cons t ts ih =>
    rcases frameToSsaParams_cases ha with ⟨_, hc⟩ | ⟨ra, pa, hfa, hpa, hra⟩ | ⟨ra, pa, hfa, hpa, hra⟩ | ⟨ra, pa, hfa, hpa, hra⟩ | ⟨ra, pa, hfa, hpa, hra⟩ | ⟨ra, pa, hfa, hpa, hra⟩
    · cases hc
    · injection hpa with ht hts; subst ht hts hfa
      rcases frameToSsaParams_cases hb with ⟨_, hc⟩ | ⟨rb, pb, hfb, hpb, hrb⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩
      · cases hc
      · injection hpb with _ hts2; subst hts2 hfb
        rcases ih ra rb hra hrb with ⟨m, hm, hpm⟩
        exact ⟨.int32 :: m, by simp [mergeFrames, hm, meetDexType], by simp [frameToSsaParams, hpm]⟩
      · cases hc
      · cases hc
      · cases hc
      · cases hc
    · injection hpa with ht hts; subst ht hts hfa
      rcases frameToSsaParams_cases hb with ⟨_, hc⟩ | ⟨_, _, _, hc, _⟩ | ⟨rb, pb, hfb, hpb, hrb⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩
      · cases hc
      · cases hc
      · injection hpb with _ hts2; subst hts2 hfb
        rcases ih ra rb hra hrb with ⟨m, hm, hpm⟩
        exact ⟨.float32 :: m, by simp [mergeFrames, hm, meetDexType], by simp [frameToSsaParams, hpm]⟩
      · cases hc
      · cases hc
      · cases hc
    · injection hpa with ht hts; subst ht hts hfa
      rcases frameToSsaParams_cases hb with ⟨_, hc⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨rb, pb, hfb, hpb, hrb⟩ | ⟨rb, pb, hfb, hpb, hrb⟩ | ⟨_, _, _, hc, _⟩
      · cases hc
      · cases hc
      · cases hc
      · injection hpb with _ hts2; subst hts2 hfb
        rcases ih ra rb hra hrb with ⟨m, hm, hpm⟩
        exact ⟨.objRef :: m, by simp [mergeFrames, hm, meetDexType], by simp [frameToSsaParams, hpm]⟩
      · injection hpb with _ hts2; subst hts2 hfb
        rcases ih ra rb hra hrb with ⟨m, hm, hpm⟩
        exact ⟨.objRef :: m, by simp [mergeFrames, hm, meetDexType], by simp [frameToSsaParams, hpm]⟩
      · cases hc
    · injection hpa with ht hts; subst ht hts hfa
      rcases frameToSsaParams_cases hb with ⟨_, hc⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨rb, pb, hfb, hpb, hrb⟩ | ⟨rb, pb, hfb, hpb, hrb⟩ | ⟨_, _, _, hc, _⟩
      · cases hc
      · cases hc
      · cases hc
      · injection hpb with _ hts2; subst hts2 hfb
        rcases ih ra rb hra hrb with ⟨m, hm, hpm⟩
        exact ⟨.objRef :: m, by simp [mergeFrames, hm, meetDexType], by simp [frameToSsaParams, hpm]⟩
      · injection hpb with _ hts2; subst hts2 hfb
        rcases ih ra rb hra hrb with ⟨m, hm, hpm⟩
        exact ⟨.nullRef :: m, by simp [mergeFrames, hm, meetDexType], by simp [frameToSsaParams, hpm]⟩
      · cases hc
    · injection hpa with ht hts; subst ht hts hfa
      rcases frameToSsaParams_cases hb with ⟨_, hc⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨rb, pb, hfb, hpb, hrb⟩
      · cases hc
      · cases hc
      · cases hc
      · cases hc
      · cases hc
      · injection hpb with _ hts2; subst hts2 hfb
        rcases ih ra rb hra hrb with ⟨m, hm, hpm⟩
        exact ⟨.wideLo64 :: .wideHi64 :: m, by simp [mergeFrames, hm, meetDexType], by simp [frameToSsaParams, hpm]⟩

theorem frameToSsaParams_preserves_merged_compat (a b m : List DexType) (pa pb pm : List SsaType)
    (ha : frameToSsaParams a = some pa)
    (hb : frameToSsaParams b = some pb)
    (hm : mergeFrames a b = some m)
    (hpm : frameToSsaParams m = some pm) :
    pa = pm /\ pb = pm := by
  induction pm generalizing a b m pa pb with
  | nil =>
    have hmNil : m = [] := by
      rcases frameToSsaParams_cases hpm with ⟨r, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> try contradiction
      exact r
    subst hmNil
    have hlen := mergeFrames_length a b [] hm
    have haNil : a = [] := List.eq_nil_of_length_eq_zero hlen.1
    have hbNil : b = [] := List.eq_nil_of_length_eq_zero hlen.2
    subst haNil hbNil
    simp [frameToSsaParams] at ha hb
    exact ⟨ha, hb⟩
  | cons tm tms ih =>
    rcases frameToSsaParams_cases ha with ⟨rfl, rfl⟩ | ⟨ra, qA, rfl, rfl, hra⟩ | ⟨ra, qA, rfl, rfl, hra⟩ | ⟨ra, qA, rfl, rfl, hra⟩ | ⟨ra, qA, rfl, rfl, hra⟩ | ⟨ra, qA, rfl, rfl, hra⟩
    · cases b with
      | nil => simp [mergeFrames] at hm; subst hm; simp [frameToSsaParams] at hpm
      | cons _ _ => simp [mergeFrames] at hm
    · rcases frameToSsaParams_cases hb with ⟨rfl, rfl⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩
      · simp [mergeFrames] at hm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm =>
          rw [hr] at hm; injection hm with hEq; subst hEq
          simp [meetDexType, frameToSsaParams] at hpm
          cases hrm : frameToSsaParams rm with
          | none => rw [hrm] at hpm; contradiction
          | some qm =>
            rw [hrm] at hpm; injection hpm with hp
            injection hp with ht hts; subst ht hts
            have hs := ih ra rb rm qA qB hra hrb hr hrm
            exact ⟨congrArg (List.cons .i32) hs.1, congrArg (List.cons .i32) hs.2⟩
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra (.wideHi64 :: rb) with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
    · rcases frameToSsaParams_cases hb with ⟨rfl, rfl⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩
      · simp [mergeFrames] at hm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm =>
          rw [hr] at hm; injection hm with hEq; subst hEq
          simp [meetDexType, frameToSsaParams] at hpm
          cases hrm : frameToSsaParams rm with
          | none => rw [hrm] at hpm; contradiction
          | some qm =>
            rw [hrm] at hpm; injection hpm with hp
            injection hp with ht hts; subst ht hts
            have hs := ih ra rb rm qA qB hra hrb hr hrm
            exact ⟨congrArg (List.cons .f32) hs.1, congrArg (List.cons .f32) hs.2⟩
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra (.wideHi64 :: rb) with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
    · rcases frameToSsaParams_cases hb with ⟨rfl, rfl⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩
      · simp [mergeFrames] at hm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm =>
          rw [hr] at hm; injection hm with hEq; subst hEq
          simp [meetDexType, frameToSsaParams] at hpm
          cases hrm : frameToSsaParams rm with
          | none => rw [hrm] at hpm; contradiction
          | some qm =>
            rw [hrm] at hpm; injection hpm with hp
            injection hp with ht hts; subst ht hts
            have hs := ih ra rb rm qA qB hra hrb hr hrm
            exact ⟨congrArg (List.cons .objHandle) hs.1, congrArg (List.cons .objHandle) hs.2⟩
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm =>
          rw [hr] at hm; injection hm with hEq; subst hEq
          simp [meetDexType, frameToSsaParams] at hpm
          cases hrm : frameToSsaParams rm with
          | none => rw [hrm] at hpm; contradiction
          | some qm =>
            rw [hrm] at hpm; injection hpm with hp
            injection hp with ht hts; subst ht hts
            have hs := ih ra rb rm qA qB hra hrb hr hrm
            exact ⟨congrArg (List.cons .objHandle) hs.1, congrArg (List.cons .objHandle) hs.2⟩
      · unfold mergeFrames at hm; cases hr : mergeFrames ra (.wideHi64 :: rb) with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
    · rcases frameToSsaParams_cases hb with ⟨rfl, rfl⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩
      · simp [mergeFrames] at hm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm =>
          rw [hr] at hm; injection hm with hEq; subst hEq
          simp [meetDexType, frameToSsaParams] at hpm
          cases hrm : frameToSsaParams rm with
          | none => rw [hrm] at hpm; contradiction
          | some qm =>
            rw [hrm] at hpm; injection hpm with hp
            injection hp with ht hts; subst ht hts
            have hs := ih ra rb rm qA qB hra hrb hr hrm
            exact ⟨congrArg (List.cons .objHandle) hs.1, congrArg (List.cons .objHandle) hs.2⟩
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => rw [hr] at hm; contradiction
        | some rm =>
          rw [hr] at hm; injection hm with hEq; subst hEq
          simp [meetDexType, frameToSsaParams] at hpm
          cases hrm : frameToSsaParams rm with
          | none => rw [hrm] at hpm; contradiction
          | some qm =>
            rw [hrm] at hpm; injection hpm with hp
            injection hp with ht hts; subst ht hts
            have hs := ih ra rb rm qA qB hra hrb hr hrm
            exact ⟨congrArg (List.cons .objHandle) hs.1, congrArg (List.cons .objHandle) hs.2⟩
      · unfold mergeFrames at hm; cases hr : mergeFrames ra (.wideHi64 :: rb) with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
    · rcases frameToSsaParams_cases hb with ⟨rfl, rfl⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩ | ⟨rb, qB, rfl, rfl, hrb⟩
      · simp [mergeFrames] at hm
      · unfold mergeFrames at hm; cases hr : mergeFrames (.wideHi64 :: ra) rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames (.wideHi64 :: ra) rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames (.wideHi64 :: ra) rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames (.wideHi64 :: ra) rb with
        | none => rw [hr] at hm; contradiction
        | some rm => rw [hr] at hm; injection hm with hEq; subst hEq; simp [meetDexType, frameToSsaParams] at hpm
      · unfold mergeFrames at hm; cases hr : mergeFrames ra rb with
        | none => simp only [mergeFrames, hr] at hm; contradiction
        | some rm =>
          simp only [mergeFrames, hr] at hm; injection hm with hEq; subst hEq
          simp [meetDexType, frameToSsaParams] at hpm
          cases hrm : frameToSsaParams rm with
          | none => rw [hrm] at hpm; contradiction
          | some qm =>
            rw [hrm] at hpm; injection hpm with hp
            injection hp with ht hts; subst ht hts
            have hs := ih ra rb rm qA qB hra hrb hr hrm
            exact ⟨congrArg (List.cons .i64) hs.1, congrArg (List.cons .i64) hs.2⟩

theorem frameToSsaParams_witness_collapse :
    frameToSsaParams [.int32, .wideLo64, .wideHi64, .objRef] =
    some [.i32, .i64, .objHandle] := rfl

theorem frameToSsaParams_witness_arity :
    ([.int32, .wideLo64, .wideHi64, .objRef] : List DexType).length = 4 /\
    ([.i32, .i64, .objHandle] : List SsaType).length = 3 := by
  exact ⟨rfl, rfl⟩

theorem frameToSsaParams_witness_null_obj_merge :
    mergeFrames [.nullRef, .wideLo64, .wideHi64] [.objRef, .wideLo64, .wideHi64] =
    some [.objRef, .wideLo64, .wideHi64] /\
    frameToSsaParams [.objRef, .wideLo64, .wideHi64] = some [.objHandle, .i64] := by
  exact ⟨rfl, rfl⟩

theorem frameToSsaParams_attack_conflict :
    frameToSsaParams [.int32, .conflict] = none := rfl

theorem frameToSsaParams_attack_uninit :
    frameToSsaParams [.uninit, .int32] = none := rfl

theorem frameToSsaParams_attack_orphan_lo :
    frameToSsaParams [.wideLo64, .int32] = none := rfl

theorem frameToSsaParams_attack_orphan_lo_end :
    frameToSsaParams [.int32, .wideLo64] = none := rfl

theorem frameToSsaParams_attack_orphan_hi :
    frameToSsaParams [.wideHi64, .int32] = none := rfl

theorem frameToSsaParams_attack_clobbered_hi_rejected :
    (writeReg32 [.wideLo64, .wideHi64] 1 .int32).bind frameToSsaParams = none := rfl

theorem frameToSsaParams_attack_clobbered_lo_rejected :
    (writeReg32 [.wideLo64, .wideHi64] 0 .int32).bind frameToSsaParams = none := rfl

def dexInsnWidthUnits (op : Nat) : Nat :=
  if op == 0x00 || op == 0x01 || op == 0x04 || op == 0x07
      || op == 0x0A || op == 0x0B || op == 0x0C || op == 0x0D
      || op == 0x0E || op == 0x0F || op == 0x10 || op == 0x11
      || op == 0x12 || op == 0x27 || op == 0x28
      || (0x7B ≤ op && op ≤ 0x8F)
      || (0xB0 ≤ op && op ≤ 0xCF) then 1
  else if op == 0x02 || op == 0x05 || op == 0x08
      || op == 0x13 || op == 0x15 || op == 0x16 || op == 0x19
      || op == 0x29
      || (0x32 ≤ op && op ≤ 0x3D)
      || (0x44 ≤ op && op ≤ 0x4B)
      || (0x52 ≤ op && op ≤ 0x59)
      || (0x90 ≤ op && op ≤ 0xAF)
      || (0xD0 ≤ op && op ≤ 0xE2) then 2
  else if op == 0x03 || op == 0x06 || op == 0x09
      || op == 0x14 || op == 0x17 || op == 0x2A
      || op == 0x2B || op == 0x2C
      || (0x6E ≤ op && op ≤ 0x72)
      || (0x74 ≤ op && op ≤ 0x78) then 3
  else if op == 0x18 then 5
  else 0

theorem dexInsnWidthUnits_exact_2_and_3 :
    dexInsnWidthUnits 0x02 = 2 ∧
    dexInsnWidthUnits 0x13 = 2 ∧
    dexInsnWidthUnits 0x29 = 2 ∧
    dexInsnWidthUnits 0x32 = 2 ∧
    dexInsnWidthUnits 0x44 = 2 ∧
    dexInsnWidthUnits 0x52 = 2 ∧
    dexInsnWidthUnits 0x90 = 2 ∧
    dexInsnWidthUnits 0xD8 = 2 ∧
    dexInsnWidthUnits 0x03 = 3 ∧
    dexInsnWidthUnits 0x14 = 3 ∧
    dexInsnWidthUnits 0x2A = 3 ∧
    dexInsnWidthUnits 0x2B = 3 ∧
    dexInsnWidthUnits 0x2C = 3 ∧
    dexInsnWidthUnits 0x6E = 3 ∧
    dexInsnWidthUnits 0x74 = 3 ∧
    dexInsnWidthUnits 0x18 = 5 := by
  decide

structure DexHeaderStrict where
  magic : BitVec 32
  endianTag : BitVec 32
  totalLen : Nat
  fileSize : Nat
  headerSize : Nat
  linkOff : Nat
  linkSize : Nat
  mapOff : Nat
  mapCount : Nat
  stringIdsOff : Nat
  stringIdsSize : Nat
  typeIdsOff : Nat
  typeIdsSize : Nat
  protoIdsOff : Nat
  protoIdsSize : Nat
  fieldIdsOff : Nat
  fieldIdsSize : Nat
  methodIdsOff : Nat
  methodIdsSize : Nat
  classDefsOff : Nat
  classDefsSize : Nat
  dataOff : Nat
  dataSize : Nat
  deriving DecidableEq, Repr

def validateTableRangeStrict (fileSize count entryBytes off : Nat) : Bool :=
  if count == 0 then
    off == 0
  else
    decide (entryBytes > 0) &&
    decide (dexHeaderMinSize ≤ off) &&
    isAligned4 off &&
    validateScaledSectionRangeNat fileSize off count entryBytes

def validateDexHeaderStrict (h : DexHeaderStrict) : Bool :=
  let mapLen := mapListMinBytes + h.mapCount * 12
  let nineSections : List (Nat × Nat) :=
    [ (h.stringIdsOff, h.stringIdsSize * 4),
      (h.typeIdsOff, h.typeIdsSize * 4),
      (h.protoIdsOff, h.protoIdsSize * 12),
      (h.fieldIdsOff, h.fieldIdsSize * 8),
      (h.methodIdsOff, h.methodIdsSize * 8),
      (h.classDefsOff, h.classDefsSize * 32),
      (h.dataOff, h.dataSize),
      (h.linkOff, h.linkSize),
      (h.mapOff, mapLen) ]
  h.magic == dexMagic039 &&
  h.endianTag == dexEndianConst &&
  h.headerSize == dexHeaderMinSize &&
  decide (dexHeaderMinSize ≤ h.fileSize && h.fileSize ≤ dexFileSizeMax) &&
  decide (h.fileSize == h.totalLen) &&
  validateTableRangeStrict h.fileSize h.linkSize 1 h.linkOff &&
  decide (h.mapOff ≠ 0 && dexHeaderMinSize ≤ h.mapOff) &&
  isAligned4 h.mapOff &&
  validateSectionRangeNat h.fileSize h.mapOff mapListMinBytes &&
  validateSectionRangeNat h.fileSize h.mapOff mapLen &&
  validateTableRangeStrict h.fileSize h.stringIdsSize 4 h.stringIdsOff &&
  validateTableRangeStrict h.fileSize h.typeIdsSize 4 h.typeIdsOff &&
  validateTableRangeStrict h.fileSize h.protoIdsSize 12 h.protoIdsOff &&
  validateTableRangeStrict h.fileSize h.fieldIdsSize 8 h.fieldIdsOff &&
  validateTableRangeStrict h.fileSize h.methodIdsSize 8 h.methodIdsOff &&
  validateTableRangeStrict h.fileSize h.classDefsSize 32 h.classDefsOff &&
  validateTableRangeStrict h.fileSize h.dataSize 1 h.dataOff &&
  allRangesDisjoint nineSections

def validSampleDexHeaderStrict : DexHeaderStrict := {
  magic := dexMagic039
  endianTag := dexEndianConst
  totalLen := 512
  fileSize := 512
  headerSize := 112
  linkOff := 0
  linkSize := 0
  mapOff := 400
  mapCount := 1
  stringIdsOff := 112
  stringIdsSize := 4
  typeIdsOff := 128
  typeIdsSize := 4
  protoIdsOff := 144
  protoIdsSize := 2
  fieldIdsOff := 168
  fieldIdsSize := 2
  methodIdsOff := 184
  methodIdsSize := 2
  classDefsOff := 200
  classDefsSize := 1
  dataOff := 232
  dataSize := 168
}

theorem validateDexHeaderStrict_valid_witness :
    validateDexHeaderStrict validSampleDexHeaderStrict = true := rfl

theorem validateDexHeaderStrict_exact_file_size (h : DexHeaderStrict)
    (hv : validateDexHeaderStrict h = true) :
    h.fileSize = h.totalLen ∧ dexHeaderMinSize ≤ h.fileSize := by
  unfold validateDexHeaderStrict at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.1⟩

theorem validateDexHeaderStrict_9_sections_disjoint (h : DexHeaderStrict)
    (hv : validateDexHeaderStrict h = true) :
    allRangesDisjoint
      [ (h.stringIdsOff, h.stringIdsSize * 4),
        (h.typeIdsOff, h.typeIdsSize * 4),
        (h.protoIdsOff, h.protoIdsSize * 12),
        (h.fieldIdsOff, h.fieldIdsSize * 8),
        (h.methodIdsOff, h.methodIdsSize * 8),
        (h.classDefsOff, h.classDefsSize * 32),
        (h.dataOff, h.dataSize),
        (h.linkOff, h.linkSize),
        (h.mapOff, mapListMinBytes + h.mapCount * 12) ] = true := by
  unfold validateDexHeaderStrict at hv
  simp only [Bool.and_eq_true] at hv
  exact hv.2

theorem parseDexHeaderStrict_attack_trailing_bytes :
    validateDexHeaderStrict { validSampleDexHeaderStrict with totalLen := 520 } = false := rfl

theorem parseDexHeaderStrict_attack_nonzero_empty_link :
    validateDexHeaderStrict { validSampleDexHeaderStrict with linkOff := 400, linkSize := 0 } = false := rfl

theorem parseDexHeaderStrict_attack_link_map_overlap :
    validateDexHeaderStrict { validSampleDexHeaderStrict with linkOff := 400, linkSize := 8 } = false := rfl

theorem parseDexHeaderStrict_attack_data_map_overlap :
    validateDexHeaderStrict { validSampleDexHeaderStrict with dataOff := 232, dataSize := 180 } = false := rfl

def markInteriorAux (pc width n : Nat) (isInterior : List Bool) : List Bool :=
  let rec go : Nat → List Bool → List Bool
    | 0, acc => acc
    | u + 1, acc =>
      let pos := pc + (u + 1)
      if pos < n then go u (acc.set pos true) else go u acc
  go (width - 1) isInterior

def validateInsnStartsNoInterior (insns : List Nat) : Option (List Bool × List Bool) :=
  let n := insns.length
  let rec go (fuel pc : Nat) (isInsn isInterior : List Bool) : Option (List Bool × List Bool) :=
    match fuel with
    | 0 => if pc == n then some (isInsn, isInterior) else none
    | fuel' + 1 =>
      if pc ≥ n then some (isInsn, isInterior)
      else
        let op := insns[pc]?.getD 0 &&& 0xFF
        let w := dexInsnWidthUnits op
        if w == 0 || w > n - pc then none
        else if isInterior[pc]?.getD false then none
        else
          let isInsn' := isInsn.set pc true
          let isInterior' := markInteriorAux pc w n isInterior
          go fuel' (pc + w) isInsn' isInterior'
  go n 0 (List.replicate n false) (List.replicate n false)

def isValidJumpTargetStrict (insns : List Nat) (tgt : Nat) : Bool :=
  match validateInsnStartsNoInterior insns with
  | none => false
  | some (isInsn, isInterior) =>
    decide (tgt < insns.length) &&
    isInsn[tgt]?.getD false &&
    !(isInterior[tgt]?.getD false)

theorem validateCfg_attack_interior_jump_2unit :
    isValidJumpTargetStrict [0x0013, 0x0001, 0xFF28] 1 = false := by
  decide

theorem validateCfg_attack_interior_jump_3unit :
    isValidJumpTargetStrict [0x0014, 0x1234, 0x5678, 0x000F] 2 = false := by
  decide

theorem validateCfg_valid_boundary_jump_3unit :
    isValidJumpTargetStrict [0x0014, 0x1234, 0x5678, 0x000F] 3 = true := by
  decide

def cfgMergeTwoBranches (b1 b2 : List DexType) (readRegIdx : Nat) : Bool :=
  match mergeFramesSafe b1 b2 with
  | none => false
  | some merged =>
    match merged[readRegIdx]? with
    | none => false
    | some ty => isScalar32Type ty

theorem cfgWorklist_attack_uninit_branch_merge_rejected :
    cfgMergeTwoBranches [.int32, .uninit] [.int32, .int32] 1 = false := by
  decide

theorem cfgWorklist_attack_type_conflict_merge_rejected :
    cfgMergeTwoBranches [.int32, .float32] [.int32, .int32] 1 = false := by
  decide

def verifyZipExtractJanusAndGap (firstSigIsLfh eocdUnique lfhCdMatch zeroLfhSeen gapValid : Bool) : Bool :=
  firstSigIsLfh && eocdUnique && lfhCdMatch && zeroLfhSeen && gapValid

theorem verifyZipExtract_attack_janus_prefix_rejected :
    verifyZipExtractJanusAndGap false true true true true = false := by
  decide

theorem verifyZipExtract_attack_nonzero_lfh_rejected :
    verifyZipExtractJanusAndGap true true true false true = false := by
  decide

theorem verifyZipExtract_attack_arbitrary_gap_rejected :
    verifyZipExtractJanusAndGap true true true true false = false := by
  decide

end BraceDex
