import BraceDex.DexVerifierSsa

set_option autoImplicit false

namespace BraceDex

def int32MinBits : BitVec 32 := 0x80000000#32
def int64MinBits : BitVec 64 := 0x8000000000000000#64
def int32MaxBits : BitVec 32 := 0x7FFFFFFF#32
def int64MaxBits : BitVec 64 := 0x7FFFFFFFFFFFFFFF#64
def int32NegOneBits : BitVec 32 := 0xFFFFFFFF#32
def int64NegOneBits : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
def int32ShiftMask : BitVec 32 := 0x1F#32
def int64ShiftMask : BitVec 64 := 0x3F#64
def nullObjHandle : BitVec 64 := 0#64

def excNone : Nat := 0
def excNullPtr : Nat := 1
def excBounds : Nat := 2
def excArithmetic : Nat := 3
def excClassCast : Nat := 4
def excUserThrow : Nat := 5

theorem exc_codes_distinct_none_null : excNone ≠ excNullPtr := by decide
theorem exc_codes_distinct_none_bounds : excNone ≠ excBounds := by decide
theorem exc_codes_distinct_none_arith : excNone ≠ excArithmetic := by decide
theorem exc_codes_distinct_none_cast : excNone ≠ excClassCast := by decide
theorem exc_codes_distinct_none_user : excNone ≠ excUserThrow := by decide
theorem exc_codes_distinct_null_bounds : excNullPtr ≠ excBounds := by decide
theorem exc_codes_distinct_arith_null : excArithmetic ≠ excNullPtr := by decide
theorem exc_codes_distinct_null_cast : excNullPtr ≠ excClassCast := by decide
theorem exc_codes_distinct_null_user : excNullPtr ≠ excUserThrow := by decide
theorem exc_codes_distinct_arith_bounds : excArithmetic ≠ excBounds := by decide
theorem exc_codes_distinct_bounds_cast : excBounds ≠ excClassCast := by decide
theorem exc_codes_distinct_bounds_user : excBounds ≠ excUserThrow := by decide
theorem exc_codes_distinct_arith_cast : excArithmetic ≠ excClassCast := by decide
theorem exc_codes_distinct_arith_user : excArithmetic ≠ excUserThrow := by decide
theorem exc_codes_distinct_cast_user : excClassCast ≠ excUserThrow := by decide

theorem exc_codes_all_distinct :
    [excNone, excNullPtr, excBounds, excArithmetic, excClassCast, excUserThrow].Nodup := by
  decide

def inSigned32Range (x : Int) : Bool :=
  decide (-(2147483648 : Int) ≤ x ∧ x ≤ 2147483647)

def inSigned64Range (x : Int) : Bool :=
  decide (-(9223372036854775808 : Int) ≤ x ∧ x ≤ 9223372036854775807)

def irAddTrap (a b : BitVec 32) : Option (BitVec 32) :=
  if inSigned32Range (a.toInt + b.toInt) then some (a + b) else none

def irSubTrap (a b : BitVec 32) : Option (BitVec 32) :=
  if inSigned32Range (a.toInt - b.toInt) then some (a - b) else none

def irMulTrap (a b : BitVec 32) : Option (BitVec 32) :=
  if inSigned32Range (a.toInt * b.toInt) then some (a * b) else none

def irNegTrap32 (a : BitVec 32) : Option (BitVec 32) :=
  if inSigned32Range (-a.toInt) then some (0#32 - a) else none

def irAddTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if inSigned64Range (a.toInt + b.toInt) then some (a + b) else none

def irSubTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if inSigned64Range (a.toInt - b.toInt) then some (a - b) else none

def irMulTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if inSigned64Range (a.toInt * b.toInt) then some (a * b) else none

def irNegTrap64 (a : BitVec 64) : Option (BitVec 64) :=
  if inSigned64Range (-a.toInt) then some (0#64 - a) else none

def irAddWrap32 (a b : BitVec 32) : BitVec 32 := a + b
def irSubWrap32 (a b : BitVec 32) : BitVec 32 := a - b
def irMulWrap32 (a b : BitVec 32) : BitVec 32 := a * b
def irNegWrap32 (a : BitVec 32) : BitVec 32 := 0#32 - a

def irAddWrap64 (a b : BitVec 64) : BitVec 64 := a + b
def irSubWrap64 (a b : BitVec 64) : BitVec 64 := a - b
def irMulWrap64 (a b : BitVec 64) : BitVec 64 := a * b
def irNegWrap64 (a : BitVec 64) : BitVec 64 := 0#64 - a

def dexAddInt (a b : BitVec 32) : BitVec 32 := BitVec.ofInt 32 (a.toInt + b.toInt)
def dexSubInt (a b : BitVec 32) : BitVec 32 := BitVec.ofInt 32 (a.toInt - b.toInt)
def dexMulInt (a b : BitVec 32) : BitVec 32 := BitVec.ofInt 32 (a.toInt * b.toInt)
def dexNegInt (a : BitVec 32) : BitVec 32 := BitVec.ofInt 32 (-a.toInt)

def dexAddLong (a b : BitVec 64) : BitVec 64 := BitVec.ofInt 64 (a.toInt + b.toInt)
def dexSubLong (a b : BitVec 64) : BitVec 64 := BitVec.ofInt 64 (a.toInt - b.toInt)
def dexMulLong (a b : BitVec 64) : BitVec 64 := BitVec.ofInt 64 (a.toInt * b.toInt)
def dexNegLong (a : BitVec 64) : BitVec 64 := BitVec.ofInt 64 (-a.toInt)

def lowerDexAddInt (a b : BitVec 32) : Option (BitVec 32) := some (irAddWrap32 a b)
def lowerDexSubInt (a b : BitVec 32) : Option (BitVec 32) := some (irSubWrap32 a b)
def lowerDexMulInt (a b : BitVec 32) : Option (BitVec 32) := some (irMulWrap32 a b)
def lowerDexNegInt (a : BitVec 32) : Option (BitVec 32) := some (irNegWrap32 a)

def lowerDexAddLong (a b : BitVec 64) : Option (BitVec 64) := some (irAddWrap64 a b)
def lowerDexSubLong (a b : BitVec 64) : Option (BitVec 64) := some (irSubWrap64 a b)
def lowerDexMulLong (a b : BitVec 64) : Option (BitVec 64) := some (irMulWrap64 a b)
def lowerDexNegLong (a : BitVec 64) : Option (BitVec 64) := some (irNegWrap64 a)

theorem irAddTrap_overflow_counterexample :
    irAddTrap int32MaxBits 1#32 = none := by
  decide

theorem lowerDexAddInt_overflow_witness :
    lowerDexAddInt int32MaxBits 1#32 = some int32MinBits := by
  decide

theorem irAddTrap_vs_lowerDexAddInt_mismatch :
    irAddTrap int32MaxBits 1#32 ≠ lowerDexAddInt int32MaxBits 1#32 := by
  decide

theorem irSubTrap_underflow_counterexample :
    irSubTrap int32MinBits 1#32 = none := by
  decide

theorem lowerDexSubInt_underflow_witness :
    lowerDexSubInt int32MinBits 1#32 = some int32MaxBits := by
  decide

theorem irMulTrap_overflow_counterexample :
    irMulTrap 0x10000#32 0x10000#32 = none := by
  decide

theorem lowerDexMulInt_overflow_witness :
    lowerDexMulInt 0x10000#32 0x10000#32 = some 0#32 := by
  decide

theorem irNegTrap32_min_traps :
    irNegTrap32 int32MinBits = none := by
  decide

theorem lowerDexNegInt_min_wraps :
    lowerDexNegInt int32MinBits = some int32MinBits := by
  decide

theorem irAddTrap64_overflow_counterexample :
    irAddTrap64 int64MaxBits 1#64 = none := by
  decide

theorem irSubTrap64_underflow_counterexample :
    irSubTrap64 int64MinBits 1#64 = none := by
  decide

theorem irMulTrap64_overflow_counterexample :
    irMulTrap64 0x100000000#64 0x100000000#64 = none := by
  decide

theorem irNegTrap64_min_traps :
    irNegTrap64 int64MinBits = none := by
  decide

theorem lowerDexNegLong_min_wraps :
    lowerDexNegLong int64MinBits = some int64MinBits := by
  decide

theorem irAddWrap32_eq_dexAddInt (a b : BitVec 32) :
    irAddWrap32 a b = dexAddInt a b := by
  unfold irAddWrap32 dexAddInt
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_add, BitVec.toInt_ofInt]

theorem irSubWrap32_eq_dexSubInt (a b : BitVec 32) :
    irSubWrap32 a b = dexSubInt a b := by
  unfold irSubWrap32 dexSubInt
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

theorem irMulWrap32_eq_dexMulInt (a b : BitVec 32) :
    irMulWrap32 a b = dexMulInt a b := by
  unfold irMulWrap32 dexMulInt
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_mul, BitVec.toInt_ofInt]

theorem irNegWrap32_eq_dexNegInt (a : BitVec 32) :
    irNegWrap32 a = dexNegInt a := by
  unfold irNegWrap32 dexNegInt
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_neg, BitVec.toInt_ofInt]

theorem irAddWrap64_eq_dexAddLong (a b : BitVec 64) :
    irAddWrap64 a b = dexAddLong a b := by
  unfold irAddWrap64 dexAddLong
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_add, BitVec.toInt_ofInt]

theorem irSubWrap64_eq_dexSubLong (a b : BitVec 64) :
    irSubWrap64 a b = dexSubLong a b := by
  unfold irSubWrap64 dexSubLong
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

theorem irMulWrap64_eq_dexMulLong (a b : BitVec 64) :
    irMulWrap64 a b = dexMulLong a b := by
  unfold irMulWrap64 dexMulLong
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_mul, BitVec.toInt_ofInt]

theorem irNegWrap64_eq_dexNegLong (a : BitVec 64) :
    irNegWrap64 a = dexNegLong a := by
  unfold irNegWrap64 dexNegLong
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_neg, BitVec.toInt_ofInt]

theorem lowerDexAddInt_exact (a b : BitVec 32) :
    lowerDexAddInt a b = some (dexAddInt a b) := by
  unfold lowerDexAddInt; rw [irAddWrap32_eq_dexAddInt]

theorem lowerDexSubInt_exact (a b : BitVec 32) :
    lowerDexSubInt a b = some (dexSubInt a b) := by
  unfold lowerDexSubInt; rw [irSubWrap32_eq_dexSubInt]

theorem lowerDexMulInt_exact (a b : BitVec 32) :
    lowerDexMulInt a b = some (dexMulInt a b) := by
  unfold lowerDexMulInt; rw [irMulWrap32_eq_dexMulInt]

theorem lowerDexNegInt_exact (a : BitVec 32) :
    lowerDexNegInt a = some (dexNegInt a) := by
  unfold lowerDexNegInt; rw [irNegWrap32_eq_dexNegInt]

theorem lowerDexAddLong_exact (a b : BitVec 64) :
    lowerDexAddLong a b = some (dexAddLong a b) := by
  unfold lowerDexAddLong; rw [irAddWrap64_eq_dexAddLong]

theorem lowerDexSubLong_exact (a b : BitVec 64) :
    lowerDexSubLong a b = some (dexSubLong a b) := by
  unfold lowerDexSubLong; rw [irSubWrap64_eq_dexSubLong]

theorem lowerDexMulLong_exact (a b : BitVec 64) :
    lowerDexMulLong a b = some (dexMulLong a b) := by
  unfold lowerDexMulLong; rw [irMulWrap64_eq_dexMulLong]

theorem lowerDexNegLong_exact (a : BitVec 64) :
    lowerDexNegLong a = some (dexNegLong a) := by
  unfold lowerDexNegLong; rw [irNegWrap64_eq_dexNegLong]

theorem irAddTrap_agrees_when_in_range (a b : BitVec 32)
    (h : inSigned32Range (a.toInt + b.toInt) = true) :
    irAddTrap a b = lowerDexAddInt a b := by
  unfold irAddTrap lowerDexAddInt irAddWrap32
  simp [h]

theorem irAddTrap64_agrees_when_in_range (a b : BitVec 64)
    (h : inSigned64Range (a.toInt + b.toInt) = true) :
    irAddTrap64 a b = lowerDexAddLong a b := by
  unfold irAddTrap64 lowerDexAddLong irAddWrap64
  simp [h]

theorem irNegTrap32_agrees_when_in_range (a : BitVec 32)
    (h : inSigned32Range (-a.toInt) = true) :
    irNegTrap32 a = lowerDexNegInt a := by
  unfold irNegTrap32 lowerDexNegInt irNegWrap32
  simp [h]

theorem irNegTrap64_agrees_when_in_range (a : BitVec 64)
    (h : inSigned64Range (-a.toInt) = true) :
    irNegTrap64 a = lowerDexNegLong a := by
  unfold irNegTrap64 lowerDexNegLong irNegWrap64
  simp [h]

def irShlTrap32 (a b : BitVec 32) : Option (BitVec 32) :=
  if b.toNat < 32 then some (a <<< b.toNat) else none

def irShrTrap32 (a b : BitVec 32) : Option (BitVec 32) :=
  if b.toNat < 32 then some (a.sshiftRight b.toNat) else none

def irUshrTrap32 (a b : BitVec 32) : Option (BitVec 32) :=
  if b.toNat < 32 then some (a.ushiftRight b.toNat) else none

def irShlTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if b.toNat < 64 then some (a <<< b.toNat) else none

def irShrTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if b.toNat < 64 then some (a.sshiftRight b.toNat) else none

def irUshrTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if b.toNat < 64 then some (a.ushiftRight b.toNat) else none

def castWrapI32ToU32 (x : BitVec 32) : BitVec 32 := x
def castWrapU32ToI32 (x : BitVec 32) : BitVec 32 := x
def castWrapI64ToU64 (x : BitVec 64) : BitVec 64 := x
def castWrapU64ToI64 (x : BitVec 64) : BitVec 64 := x

def irShlWrap32 (a b : BitVec 32) : BitVec 32 :=
  a <<< (b &&& int32ShiftMask).toNat

def irShrWrap32 (isSigned : Bool) (a b : BitVec 32) : BitVec 32 :=
  if isSigned then
    a.sshiftRight (b &&& int32ShiftMask).toNat
  else
    castWrapU32ToI32 ((castWrapI32ToU32 a).ushiftRight ((castWrapI32ToU32 b) &&& int32ShiftMask).toNat)

def irShlWrap64 (a b : BitVec 64) : BitVec 64 :=
  a <<< (b &&& int64ShiftMask).toNat

def irShrWrap64 (isSigned : Bool) (a b : BitVec 64) : BitVec 64 :=
  if isSigned then
    a.sshiftRight (b &&& int64ShiftMask).toNat
  else
    castWrapU64ToI64 ((castWrapI64ToU64 a).ushiftRight ((castWrapI64ToU64 b) &&& int64ShiftMask).toNat)

def dexShlInt (a b : BitVec 32) : BitVec 32 := a <<< (b.toNat % 32)
def dexShrInt (a b : BitVec 32) : BitVec 32 := a.sshiftRight (b.toNat % 32)
def dexUshrInt (a b : BitVec 32) : BitVec 32 := a.ushiftRight (b.toNat % 32)

def dexShlLong (a b : BitVec 64) : BitVec 64 := a <<< (b.toNat % 64)
def dexShrLong (a b : BitVec 64) : BitVec 64 := a.sshiftRight (b.toNat % 64)
def dexUshrLong (a b : BitVec 64) : BitVec 64 := a.ushiftRight (b.toNat % 64)

theorem shiftMask32_toNat (b : BitVec 32) :
    (b &&& int32ShiftMask).toNat = b.toNat % 32 := by
  unfold int32ShiftMask
  rw [BitVec.toNat_and]
  have hm : (0x1F#32).toNat = 2 ^ 5 - 1 := by decide
  rw [hm]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5

theorem shiftMask64_toNat (b : BitVec 64) :
    (b &&& int64ShiftMask).toNat = b.toNat % 64 := by
  unfold int64ShiftMask
  rw [BitVec.toNat_and]
  have hm : (0x3F#64).toNat = 2 ^ 6 - 1 := by decide
  rw [hm]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

theorem shiftMask32_lt_32 (b : BitVec 32) :
    (b &&& int32ShiftMask).toNat < 32 := by
  rw [shiftMask32_toNat]
  exact Nat.mod_lt b.toNat (by decide)

theorem shiftMask64_lt_64 (b : BitVec 64) :
    (b &&& int64ShiftMask).toNat < 64 := by
  rw [shiftMask64_toNat]
  exact Nat.mod_lt b.toNat (by decide)

theorem irShlWrap32_eq_dexShlInt (a b : BitVec 32) :
    irShlWrap32 a b = dexShlInt a b := by
  unfold irShlWrap32 dexShlInt
  rw [shiftMask32_toNat]

theorem irShrWrap32_signed_eq_dexShrInt (a b : BitVec 32) :
    irShrWrap32 true a b = dexShrInt a b := by
  unfold irShrWrap32 dexShrInt
  rw [ite_eq_left rfl, shiftMask32_toNat]

theorem irShrWrap32_unsigned_eq_dexUshrInt (a b : BitVec 32) :
    irShrWrap32 false a b = dexUshrInt a b := by
  unfold irShrWrap32 castWrapU32ToI32 castWrapI32ToU32 dexUshrInt
  rw [ite_eq_right (by decide), shiftMask32_toNat]

theorem irShlWrap64_eq_dexShlLong (a b : BitVec 64) :
    irShlWrap64 a b = dexShlLong a b := by
  unfold irShlWrap64 dexShlLong
  rw [shiftMask64_toNat]

theorem irShrWrap64_signed_eq_dexShrLong (a b : BitVec 64) :
    irShrWrap64 true a b = dexShrLong a b := by
  unfold irShrWrap64 dexShrLong
  rw [ite_eq_left rfl, shiftMask64_toNat]

theorem irShrWrap64_unsigned_eq_dexUshrLong (a b : BitVec 64) :
    irShrWrap64 false a b = dexUshrLong a b := by
  unfold irShrWrap64 castWrapU64ToI64 castWrapI64ToU64 dexUshrLong
  rw [ite_eq_right (by decide), shiftMask64_toNat]

theorem masked_shl32_never_traps (a b : BitVec 32) :
    irShlTrap32 a (b &&& int32ShiftMask) = some (dexShlInt a b) := by
  unfold irShlTrap32 dexShlInt
  rw [ite_eq_left (shiftMask32_lt_32 b), shiftMask32_toNat]

theorem masked_shr32_never_traps (a b : BitVec 32) :
    irShrTrap32 a (b &&& int32ShiftMask) = some (dexShrInt a b) := by
  unfold irShrTrap32 dexShrInt
  rw [ite_eq_left (shiftMask32_lt_32 b), shiftMask32_toNat]

theorem masked_ushr32_never_traps (a b : BitVec 32) :
    irUshrTrap32 a (b &&& int32ShiftMask) = some (dexUshrInt a b) := by
  unfold irUshrTrap32 dexUshrInt
  rw [ite_eq_left (shiftMask32_lt_32 b), shiftMask32_toNat]

theorem masked_shl64_never_traps (a b : BitVec 64) :
    irShlTrap64 a (b &&& int64ShiftMask) = some (dexShlLong a b) := by
  unfold irShlTrap64 dexShlLong
  rw [ite_eq_left (shiftMask64_lt_64 b), shiftMask64_toNat]

theorem masked_shr64_never_traps (a b : BitVec 64) :
    irShrTrap64 a (b &&& int64ShiftMask) = some (dexShrLong a b) := by
  unfold irShrTrap64 dexShrLong
  rw [ite_eq_left (shiftMask64_lt_64 b), shiftMask64_toNat]

theorem masked_ushr64_never_traps (a b : BitVec 64) :
    irUshrTrap64 a (b &&& int64ShiftMask) = some (dexUshrLong a b) := by
  unfold irUshrTrap64 dexUshrLong
  rw [ite_eq_left (shiftMask64_lt_64 b), shiftMask64_toNat]

theorem shift32_trap_witness_33 :
    irShlTrap32 1#32 33#32 = none := by
  decide

theorem shift64_trap_witness_65 :
    irShrTrap64 1#64 65#64 = none /\ irUshrTrap64 1#64 65#64 = none := by
  decide

theorem shift32_wrap_witness_33_eq_1 (a : BitVec 32) :
    irShlWrap32 a 33#32 = irShlWrap32 a 1#32 := by
  unfold irShlWrap32 int32ShiftMask
  have h : ((33#32 : BitVec 32) &&& 0x1F#32).toNat = ((1#32 : BitVec 32) &&& 0x1F#32).toNat := by
    decide
  rw [h]

theorem shift64_wrap_witness_65_eq_1 (a : BitVec 64) :
    irShlWrap64 a 65#64 = irShlWrap64 a 1#64 := by
  unfold irShlWrap64 int64ShiftMask
  have h : ((65#64 : BitVec 64) &&& 0x3F#64).toNat = ((1#64 : BitVec 64) &&& 0x3F#64).toNat := by
    decide
  rw [h]

inductive DivOutcome (α : Type) where
  | ok (v : α)
  | throwExc (code : Nat)
  deriving DecidableEq, Repr

def irDivTrap32 (a b : BitVec 32) : Option (BitVec 32) :=
  if b == 0#32 || (a == int32MinBits && b == int32NegOneBits) then none
  else some (a.sdiv b)

def irRemTrap32 (a b : BitVec 32) : Option (BitVec 32) :=
  if b == 0#32 || (a == int32MinBits && b == int32NegOneBits) then none
  else some (a.srem b)

def irDivTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if b == 0#64 || (a == int64MinBits && b == int64NegOneBits) then none
  else some (a.sdiv b)

def irRemTrap64 (a b : BitVec 64) : Option (BitVec 64) :=
  if b == 0#64 || (a == int64MinBits && b == int64NegOneBits) then none
  else some (a.srem b)

def lowerDexDivInt (a b : BitVec 32) : DivOutcome (BitVec 32) :=
  if b == 0#32 then DivOutcome.throwExc excArithmetic
  else if a == int32MinBits && b == int32NegOneBits then DivOutcome.ok int32MinBits
  else DivOutcome.ok (a.sdiv b)

def lowerDexRemInt (a b : BitVec 32) : DivOutcome (BitVec 32) :=
  if b == 0#32 then DivOutcome.throwExc excArithmetic
  else if a == int32MinBits && b == int32NegOneBits then DivOutcome.ok 0#32
  else DivOutcome.ok (a.srem b)

def lowerDexDivLong (a b : BitVec 64) : DivOutcome (BitVec 64) :=
  if b == 0#64 then DivOutcome.throwExc excArithmetic
  else if a == int64MinBits && b == int64NegOneBits then DivOutcome.ok int64MinBits
  else DivOutcome.ok (a.sdiv b)

def lowerDexRemLong (a b : BitVec 64) : DivOutcome (BitVec 64) :=
  if b == 0#64 then DivOutcome.throwExc excArithmetic
  else if a == int64MinBits && b == int64NegOneBits then DivOutcome.ok 0#64
  else DivOutcome.ok (a.srem b)

theorem lowerDexDivInt_throws_iff_zero (a b : BitVec 32) :
    lowerDexDivInt a b = DivOutcome.throwExc excArithmetic ↔ b = 0#32 := by
  unfold lowerDexDivInt
  by_cases hz : b = 0#32
  · simp [hz]
  · have hbz : (b == 0#32) = false := by simp [hz]
    by_cases hov : (a == int32MinBits && b == int32NegOneBits) = true <;> simp [hbz, hov, hz]

theorem lowerDexRemInt_throws_iff_zero (a b : BitVec 32) :
    lowerDexRemInt a b = DivOutcome.throwExc excArithmetic ↔ b = 0#32 := by
  unfold lowerDexRemInt
  by_cases hz : b = 0#32
  · simp [hz]
  · have hbz : (b == 0#32) = false := by simp [hz]
    by_cases hov : (a == int32MinBits && b == int32NegOneBits) = true <;> simp [hbz, hov, hz]

theorem lowerDexDivLong_throws_iff_zero (a b : BitVec 64) :
    lowerDexDivLong a b = DivOutcome.throwExc excArithmetic ↔ b = 0#64 := by
  unfold lowerDexDivLong
  by_cases hz : b = 0#64
  · simp [hz]
  · have hbz : (b == 0#64) = false := by simp [hz]
    by_cases hov : (a == int64MinBits && b == int64NegOneBits) = true <;> simp [hbz, hov, hz]

theorem lowerDexRemLong_throws_iff_zero (a b : BitVec 64) :
    lowerDexRemLong a b = DivOutcome.throwExc excArithmetic ↔ b = 0#64 := by
  unfold lowerDexRemLong
  by_cases hz : b = 0#64
  · simp [hz]
  · have hbz : (b == 0#64) = false := by simp [hz]
    by_cases hov : (a == int64MinBits && b == int64NegOneBits) = true <;> simp [hbz, hov, hz]

theorem lowerDexDivInt_min_neg_one :
    lowerDexDivInt int32MinBits int32NegOneBits = DivOutcome.ok int32MinBits := by decide

theorem lowerDexRemInt_min_neg_one :
    lowerDexRemInt int32MinBits int32NegOneBits = DivOutcome.ok 0#32 := by decide

theorem lowerDexDivLong_min_neg_one :
    lowerDexDivLong int64MinBits int64NegOneBits = DivOutcome.ok int64MinBits := by decide

theorem lowerDexRemLong_min_neg_one :
    lowerDexRemLong int64MinBits int64NegOneBits = DivOutcome.ok 0#64 := by decide

theorem irDivTrap32_min_neg_one_traps :
    irDivTrap32 int32MinBits int32NegOneBits = none := by decide

theorem lowerDexDivInt_never_invokes_trap (a b : BitVec 32) :
    lowerDexDivInt a b = DivOutcome.throwExc excArithmetic ∨
    (a = int32MinBits ∧ b = int32NegOneBits ∧ lowerDexDivInt a b = DivOutcome.ok int32MinBits) ∨
    (∃ v, irDivTrap32 a b = some v ∧ lowerDexDivInt a b = DivOutcome.ok v) := by
  unfold lowerDexDivInt irDivTrap32
  by_cases hz : b = 0#32
  · left; simp [hz]
  · have hbz : (b == 0#32) = false := by simp [hz]
    by_cases hov : (a == int32MinBits && b == int32NegOneBits) = true
    · right; left
      have hpair : a = int32MinBits ∧ b = int32NegOneBits := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hov
      exact ⟨hpair.1, hpair.2, by simp [hbz, hov]⟩
    · right; right
      exact ⟨a.sdiv b, by simp [hbz, hov], by simp [hbz, hov]⟩

theorem lowerDexDivLong_never_invokes_trap (a b : BitVec 64) :
    lowerDexDivLong a b = DivOutcome.throwExc excArithmetic ∨
    (a = int64MinBits ∧ b = int64NegOneBits ∧ lowerDexDivLong a b = DivOutcome.ok int64MinBits) ∨
    (∃ v, irDivTrap64 a b = some v ∧ lowerDexDivLong a b = DivOutcome.ok v) := by
  unfold lowerDexDivLong irDivTrap64
  by_cases hz : b = 0#64
  · left; simp [hz]
  · have hbz : (b == 0#64) = false := by simp [hz]
    by_cases hov : (a == int64MinBits && b == int64NegOneBits) = true
    · right; left
      have hpair : a = int64MinBits ∧ b = int64NegOneBits := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hov
      exact ⟨hpair.1, hpair.2, by simp [hbz, hov]⟩
    · right; right
      exact ⟨a.sdiv b, by simp [hbz, hov], by simp [hbz, hov]⟩

theorem lowerDexRemInt_never_invokes_trap (a b : BitVec 32) :
    lowerDexRemInt a b = DivOutcome.throwExc excArithmetic ∨
    (a = int32MinBits ∧ b = int32NegOneBits ∧ lowerDexRemInt a b = DivOutcome.ok 0#32) ∨
    (∃ v, irRemTrap32 a b = some v ∧ lowerDexRemInt a b = DivOutcome.ok v) := by
  unfold lowerDexRemInt irRemTrap32
  by_cases hz : b = 0#32
  · left; simp [hz]
  · have hbz : (b == 0#32) = false := by simp [hz]
    by_cases hov : (a == int32MinBits && b == int32NegOneBits) = true
    · right; left
      have hpair : a = int32MinBits ∧ b = int32NegOneBits := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hov
      exact ⟨hpair.1, hpair.2, by simp [hbz, hov]⟩
    · right; right
      exact ⟨a.srem b, by simp [hbz, hov], by simp [hbz, hov]⟩

theorem lowerDexRemLong_never_invokes_trap (a b : BitVec 64) :
    lowerDexRemLong a b = DivOutcome.throwExc excArithmetic ∨
    (a = int64MinBits ∧ b = int64NegOneBits ∧ lowerDexRemLong a b = DivOutcome.ok 0#64) ∨
    (∃ v, irRemTrap64 a b = some v ∧ lowerDexRemLong a b = DivOutcome.ok v) := by
  unfold lowerDexRemLong irRemTrap64
  by_cases hz : b = 0#64
  · left; simp [hz]
  · have hbz : (b == 0#64) = false := by simp [hz]
    by_cases hov : (a == int64MinBits && b == int64NegOneBits) = true
    · right; left
      have hpair : a = int64MinBits ∧ b = int64NegOneBits := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hov
      exact ⟨hpair.1, hpair.2, by simp [hbz, hov]⟩
    · right; right
      exact ⟨a.srem b, by simp [hbz, hov], by simp [hbz, hov]⟩

def lowerArrayAccess (handle : BitVec 64) (idx : BitVec 32) (len : Nat) : DivOutcome Nat :=
  if handle == nullObjHandle then DivOutcome.throwExc excNullPtr
  else if idx.toInt < 0 then DivOutcome.throwExc excBounds
  else if idx.toNat ≥ len then DivOutcome.throwExc excBounds
  else DivOutcome.ok idx.toNat

def lowerNewArray (size : BitVec 32) : DivOutcome Nat :=
  if size.toInt < 0 then DivOutcome.throwExc excBounds
  else DivOutcome.ok size.toNat

def checkBoundsTrap (idx len : Nat) : Option Nat :=
  if idx < len then some idx else none

theorem lowerArrayAccess_ok_spec (handle : BitVec 64) (idx : BitVec 32) (len res : Nat)
    (h : lowerArrayAccess handle idx len = DivOutcome.ok res) :
    handle ≠ nullObjHandle ∧ 0 ≤ idx.toInt ∧ res < len ∧ res = idx.toNat := by
  unfold lowerArrayAccess at h
  by_cases hn : handle = nullObjHandle
  · simp [hn] at h
  · have hbn : (handle == nullObjHandle) = false := by simp [hn]
    simp only [hbn] at h
    by_cases hneg : idx.toInt < 0
    · simp [hneg] at h
    · simp only [hneg, ↓reduceIte] at h
      by_cases hb : idx.toNat ≥ len
      · simp [hb] at h
      · have hlt : idx.toNat < len := Nat.lt_of_not_ge hb
        simp [hb] at h
        subst h
        exact ⟨hn, by omega, hlt, rfl⟩

theorem lowerArrayAccess_ok_checkBounds_dominates (handle : BitVec 64) (idx : BitVec 32) (len res : Nat)
    (h : lowerArrayAccess handle idx len = DivOutcome.ok res) :
    checkBoundsTrap res len = some res := by
  have ⟨_, _, hlt, _⟩ := lowerArrayAccess_ok_spec handle idx len res h
  unfold checkBoundsTrap
  rw [ite_eq_left hlt]

theorem lowerArrayAccess_null_throws_iff (handle : BitVec 64) (idx : BitVec 32) (len : Nat) :
    lowerArrayAccess handle idx len = DivOutcome.throwExc excNullPtr ↔ handle = nullObjHandle := by
  unfold lowerArrayAccess
  by_cases hn : handle = nullObjHandle
  · simp [hn]
  · have hbn : (handle == nullObjHandle) = false := by simp [hn]
    simp only [hbn]
    by_cases hneg : idx.toInt < 0
    · simp [hneg, hn, excBounds, excNullPtr]
    · by_cases hb : idx.toNat ≥ len <;> simp [hneg, hb, hn, excBounds, excNullPtr]

theorem lowerArrayAccess_negative_index_throws :
    lowerArrayAccess 1#64 0xFFFFFFFF#32 10 = DivOutcome.throwExc excBounds := by
  decide

theorem lowerNewArray_negative_size_throws :
    lowerNewArray 0xFFFFFFFF#32 = DivOutcome.throwExc excBounds := by
  decide

theorem lowerNewArray_ok_spec (size : BitVec 32) (res : Nat)
    (h : lowerNewArray size = DivOutcome.ok res) :
    0 ≤ size.toInt ∧ res = size.toNat := by
  unfold lowerNewArray at h
  by_cases hneg : size.toInt < 0
  · simp [hneg] at h
  · simp [hneg] at h
    exact ⟨by omega, h.symm⟩

theorem lowerArrayAccess_null_witness :
    lowerArrayAccess 0#64 0#32 10 = DivOutcome.throwExc excNullPtr := by decide

theorem lowerArrayAccess_null_before_bounds_witness :
    lowerArrayAccess 0#64 10#32 10 = DivOutcome.throwExc excNullPtr := by decide

theorem lowerArrayAccess_bounds_witness :
    lowerArrayAccess 1#64 5#32 5 = DivOutcome.throwExc excBounds := by decide

theorem lowerArrayAccess_valid_witness :
    lowerArrayAccess 1#64 4#32 5 = DivOutcome.ok 4 := by decide

structure TryItem where
  startPc : Nat
  endPc : Nat
  handlerPc : Nat
  catchAll : Bool
  catchType : Nat
  deriving DecidableEq, Repr

def tryItemValid (insnsSize : Nat) (insnStarts : List Nat) (item : TryItem) : Bool :=
  decide (item.startPc < item.endPc) &&
  decide (item.endPc ≤ insnsSize) &&
  validBranchTarget insnsSize item.handlerPc insnStarts &&
  (item.catchAll || decide (item.catchType ≠ excNone))

def tryOrderValidAux : Bool → Option (Nat × Nat) → List Nat → List TryItem → Bool
  | _, _, _, [] => true
  | seenCatchAll, prevRange, seenTypes, h :: rest =>
    let curRange := (h.startPc, h.endPc)
    match prevRange with
    | none =>
      if h.catchAll then
        tryOrderValidAux true (some curRange) [] rest
      else
        tryOrderValidAux false (some curRange) [h.catchType] rest
    | some pr =>
      if curRange == pr then
        if seenCatchAll then
          false
        else if h.catchAll then
          tryOrderValidAux true (some curRange) seenTypes rest
        else if seenTypes.contains h.catchType then
          false
        else
          tryOrderValidAux false (some curRange) (h.catchType :: seenTypes) rest
      else if pr.1 ≤ curRange.1 then
        if h.catchAll then
          tryOrderValidAux true (some curRange) [] rest
        else
          tryOrderValidAux false (some curRange) [h.catchType] rest
      else
        false

def tryTableValid (insnsSize : Nat) (insnStarts : List Nat) (items : List TryItem) : Bool :=
  decide (items.length ≤ maxTryItems) &&
  items.all (tryItemValid insnsSize insnStarts) &&
  tryOrderValidAux false none [] items

def tryItemMatches (pc excType : Nat) (item : TryItem) : Bool :=
  decide (item.startPc ≤ pc ∧ pc < item.endPc) &&
  (item.catchAll || decide (item.catchType = excType))

def routeTryCatch (pc excType : Nat) : List TryItem → Option Nat
  | [] => none
  | h :: rest =>
    if tryItemMatches pc excType h then some h.handlerPc
    else routeTryCatch pc excType rest

def routeTryCatchChecked (insnsSize : Nat) (insnStarts : List Nat)
    (pc excType : Nat) (items : List TryItem) : Option (Option Nat) :=
  if tryTableValid insnsSize insnStarts items then
    some (routeTryCatch pc excType items)
  else
    none

theorem tryTableValid_length_le_max (insnsSize : Nat) (insnStarts : List Nat) (items : List TryItem)
    (hv : tryTableValid insnsSize insnStarts items = true) :
    items.length ≤ maxTryItems := by
  unfold tryTableValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1

theorem routeTryCatchChecked_attack_catchAll_shadow :
    routeTryCatchChecked 200 [0, 10, 20, 100, 150] 10 excNullPtr
      [ { startPc := 0, endPc := 20, handlerPc := 150, catchAll := true, catchType := excNone },
        { startPc := 0, endPc := 20, handlerPc := 100, catchAll := false, catchType := excNullPtr } ] = none := by
  decide

theorem routeTryCatchChecked_attack_too_many_items :
    tryTableValid 200 [0, 10, 20, 100]
      (List.replicate 17 { startPc := 0, endPc := 20, handlerPc := 100, catchAll := true, catchType := excNone }) = false := by
  decide

theorem routeTryCatchChecked_attack_inverted_range :
    tryTableValid 200 [0, 10, 20, 100]
      [ { startPc := 20, endPc := 10, handlerPc := 100, catchAll := true, catchType := excNone } ] = false := by
  decide

theorem routeTryCatchChecked_attack_typed_excNone :
    tryTableValid 200 [0, 10, 20, 100]
      [ { startPc := 0, endPc := 20, handlerPc := 100, catchAll := false, catchType := excNone } ] = false := by
  decide

theorem routeTryCatch_head_match (pc excType : Nat) (h : TryItem) (rest : List TryItem)
    (hm : tryItemMatches pc excType h = true) :
    routeTryCatch pc excType (h :: rest) = some h.handlerPc := by
  simp [routeTryCatch, hm]

theorem routeTryCatch_first_match_spec (pc excType target : Nat) :
    ∀ handlers : List TryItem,
      routeTryCatch pc excType handlers = some target →
      ∃ pre h post,
        handlers = pre ++ h :: post ∧
        tryItemMatches pc excType h = true ∧
        h.handlerPc = target ∧
        ∀ p ∈ pre, tryItemMatches pc excType p = false
  | [], hres => by
    simp [routeTryCatch] at hres
  | hd :: rest, hres => by
    unfold routeTryCatch at hres
    cases hm : tryItemMatches pc excType hd
    · simp [hm] at hres
      obtain ⟨pre, h, post, heq, hmatch, htarget, hpre⟩ :=
        routeTryCatch_first_match_spec pc excType target rest hres
      refine ⟨hd :: pre, h, post, ?_, hmatch, htarget, ?_⟩
      · simp [heq]
      · intro p hp
        cases hp with
        | head => exact hm
        | tail _ hmem => exact hpre p hmem
    · simp [hm] at hres
      refine ⟨[], hd, rest, rfl, hm, hres, ?_⟩
      intro p hp; cases hp

theorem routeTryCatch_none_iff (pc excType : Nat) :
    ∀ handlers : List TryItem,
      routeTryCatch pc excType handlers = none ↔
      ∀ h ∈ handlers, tryItemMatches pc excType h = false
  | [] => by simp [routeTryCatch]
  | hd :: rest => by
    unfold routeTryCatch
    cases hm : tryItemMatches pc excType hd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [routeTryCatch_none_iff pc excType rest]
      constructor
      · intro hrest p hp
        cases hp with
        | head => exact hm
        | tail _ hmem => exact hrest p hmem
      · intro hall p hp
        exact hall p (List.mem_cons_of_mem hd hp)
    · simp [hm]

theorem routeTryCatch_out_of_range (pc excType : Nat) (handlers : List TryItem)
    (hoob : ∀ h ∈ handlers, pc < h.startPc ∨ h.endPc ≤ pc) :
    routeTryCatch pc excType handlers = none := by
  rw [routeTryCatch_none_iff]
  intro h hmem
  unfold tryItemMatches
  have hnot : ¬ (h.startPc ≤ pc ∧ pc < h.endPc) := by
    cases hoob h hmem with
    | inl hlt => intro ⟨hle, _⟩; exact Nat.not_lt_of_ge hle hlt
    | inr hge => intro ⟨_, hlt⟩; exact Nat.not_lt_of_ge hge hlt
  simp [hnot]

theorem routeTryCatch_catchAll_matches (pc excType : Nat) (h : TryItem) (rest : List TryItem)
    (hlo : h.startPc ≤ pc) (hhi : pc < h.endPc) (hall : h.catchAll = true) :
    routeTryCatch pc excType (h :: rest) = some h.handlerPc := by
  apply routeTryCatch_head_match
  unfold tryItemMatches
  simp [hlo, hhi, hall]

theorem routeTryCatch_first_match_witness :
    routeTryCatch 10 excNullPtr
      [ { startPc := 0, endPc := 20, handlerPc := 100, catchAll := false, catchType := excNullPtr },
        { startPc := 0, endPc := 20, handlerPc := 200, catchAll := true, catchType := excNone } ] = some 100 := by
  decide

theorem routeTryCatch_catchAll_fallback_witness :
    routeTryCatch 10 excBounds
      [ { startPc := 0, endPc := 20, handlerPc := 100, catchAll := false, catchType := excNullPtr },
        { startPc := 0, endPc := 20, handlerPc := 200, catchAll := true, catchType := excNone } ] = some 200 := by
  decide

theorem routeTryCatch_out_of_range_witness :
    routeTryCatch 20 excNullPtr
      [ { startPc := 0, endPc := 20, handlerPc := 100, catchAll := true, catchType := excNone } ] = none := by
  decide

structure VTableEntry where
  classId : Nat
  methodTarget : Nat
  deriving DecidableEq, Repr

def vtableClassIdsUniqueAux : List Nat → List VTableEntry → Bool
  | _, [] => true
  | seen, e :: rest =>
    if seen.contains e.classId then false
    else vtableClassIdsUniqueAux (e.classId :: seen) rest

def vtableUnique (vtable : List VTableEntry) : Bool :=
  vtableClassIdsUniqueAux [] vtable

def lookupVTable (cls : Nat) : List VTableEntry → Option Nat
  | [] => none
  | e :: rest => if e.classId = cls then some e.methodTarget else lookupVTable cls rest

def chaUniqueTarget (isClosedWorld : Bool) (subclasses : List Nat)
    (vtable : List VTableEntry) (candidate : Nat) : Bool :=
  isClosedWorld &&
  vtableUnique vtable &&
  !subclasses.isEmpty &&
  subclasses.all (fun cls => lookupVTable cls vtable == some candidate)

def lowerVirtualCall (isClosedWorld : Bool) (cls : Nat) (subclasses : List Nat)
    (vtable : List VTableEntry) (chaCandidate : Option Nat) : Option Nat :=
  match chaCandidate with
  | some target =>
    if chaUniqueTarget isClosedWorld subclasses vtable target then some target
    else lookupVTable cls vtable
  | none => lookupVTable cls vtable

theorem cha_devirt_sound (isClosedWorld : Bool) (subclasses : List Nat)
    (vtable : List VTableEntry) (candidate cls : Nat)
    (hcha : chaUniqueTarget isClosedWorld subclasses vtable candidate = true)
    (hmem : cls ∈ subclasses) :
    isClosedWorld = true ∧ vtableUnique vtable = true ∧ lookupVTable cls vtable = some candidate := by
  unfold chaUniqueTarget at hcha
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at hcha
  exact ⟨hcha.1.1.1, hcha.1.1.2, hcha.2 cls hmem⟩

theorem lowerVirtualCall_eq_vtable (isClosedWorld : Bool) (cls : Nat) (subclasses : List Nat)
    (vtable : List VTableEntry) (chaCandidate : Option Nat) (hmem : cls ∈ subclasses) :
    lowerVirtualCall isClosedWorld cls subclasses vtable chaCandidate = lookupVTable cls vtable := by
  cases chaCandidate with
  | none => rfl
  | some target =>
    unfold lowerVirtualCall
    cases hcha : chaUniqueTarget isClosedWorld subclasses vtable target
    · simp [hcha]
    · simp [(cha_devirt_sound isClosedWorld subclasses vtable target cls hcha hmem).2.2]

theorem cha_devirt_witness :
    lowerVirtualCall true 2 [1, 2]
      [ { classId := 1, methodTarget := 42 }, { classId := 2, methodTarget := 42 } ]
      (some 42) = some 42 := by
  decide

theorem cha_rejects_override_witness :
    chaUniqueTarget true [1, 2]
      [ { classId := 1, methodTarget := 42 }, { classId := 2, methodTarget := 99 } ]
      42 = false := by
  decide

theorem cha_rejects_open_world_witness :
    chaUniqueTarget false [1, 2]
      [ { classId := 1, methodTarget := 42 }, { classId := 2, methodTarget := 42 } ]
      42 = false := by
  decide

theorem cha_rejects_duplicate_class_vtable_witness :
    chaUniqueTarget true [1, 2]
      [ { classId := 1, methodTarget := 42 },
        { classId := 1, methodTarget := 99 },
        { classId := 2, methodTarget := 42 } ]
      42 = false := by
  decide

inductive IrMode where
  | debug
  | release
  deriving DecidableEq, Repr

inductive IrLevel where
  | lowered
  | checked
  | opt
  deriving DecidableEq, Repr

def headerModeLevelValid (mode : IrMode) (level : IrLevel) : Bool :=
  match level with
  | IrLevel.opt => mode == IrMode.release
  | _ => true

def claimsAllowed (level : IrLevel) (hasClaims : Bool) : Bool :=
  match level with
  | IrLevel.lowered => !hasClaims
  | _ => true

inductive IrOpKind where
  | slot
  | addTrap
  | subTrap
  | mulTrap
  | negTrap
  | divTrap
  | remTrap
  | shlTrap
  | shrTrap
  | addWrap
  | subWrap
  | mulWrap
  | shlWrap
  | shrWrap (isSigned : Bool)
  | castWrap
  | checkBounds
  | addrElem
  | sliceLen
  | slicePtr
  | load
  | store
  | call
  | callInd
  | panic (kind : String)
  deriving DecidableEq, Repr

def irOpSpelling : IrOpKind → String
  | IrOpKind.slot => "slot"
  | IrOpKind.addTrap => "add"
  | IrOpKind.subTrap => "sub"
  | IrOpKind.mulTrap => "mul"
  | IrOpKind.negTrap => "neg"
  | IrOpKind.divTrap => "div"
  | IrOpKind.remTrap => "rem"
  | IrOpKind.shlTrap => "shl"
  | IrOpKind.shrTrap => "shr"
  | IrOpKind.addWrap => "add.wrap"
  | IrOpKind.subWrap => "sub.wrap"
  | IrOpKind.mulWrap => "mul.wrap"
  | IrOpKind.shlWrap => "shl.wrap"
  | IrOpKind.shrWrap _ => "shr.wrap"
  | IrOpKind.castWrap => "cast.wrap"
  | IrOpKind.checkBounds => "check.bounds"
  | IrOpKind.addrElem => "addr.elem"
  | IrOpKind.sliceLen => "slice.len"
  | IrOpKind.slicePtr => "slice.ptr"
  | IrOpKind.load => "load"
  | IrOpKind.store => "store"
  | IrOpKind.call => "call"
  | IrOpKind.callInd => "call.ind"
  | IrOpKind.panic k => "panic." ++ k

def isUncheckedTrapOp : IrOpKind → Bool
  | IrOpKind.addTrap => true
  | IrOpKind.subTrap => true
  | IrOpKind.mulTrap => true
  | IrOpKind.negTrap => true
  | IrOpKind.divTrap => true
  | IrOpKind.remTrap => true
  | IrOpKind.shlTrap => true
  | IrOpKind.shrTrap => true
  | _ => false

def isSlotOp : IrOpKind → Bool
  | IrOpKind.slot => true
  | _ => false

inductive DexInsn where
  | addInt
  | subInt
  | mulInt
  | negInt
  | shlInt
  | shrInt
  | ushrInt
  | divInt
  | remInt
  | arrayLoad
  | arrayStore
  | invokeDirect
  | invokeVirtual
  deriving DecidableEq, Repr

def lowerDexInsnToIr : DexInsn → List IrOpKind
  | DexInsn.addInt => [IrOpKind.addWrap]
  | DexInsn.subInt => [IrOpKind.subWrap]
  | DexInsn.mulInt => [IrOpKind.mulWrap]
  | DexInsn.negInt => [IrOpKind.subWrap]
  | DexInsn.shlInt => [IrOpKind.shlWrap]
  | DexInsn.shrInt => [IrOpKind.shrWrap true]
  | DexInsn.ushrInt => [IrOpKind.castWrap, IrOpKind.shrWrap false, IrOpKind.castWrap]
  | DexInsn.divInt => [IrOpKind.call]
  | DexInsn.remInt => [IrOpKind.call]
  | DexInsn.arrayLoad => [IrOpKind.sliceLen, IrOpKind.checkBounds, IrOpKind.slicePtr, IrOpKind.addrElem, IrOpKind.load]
  | DexInsn.arrayStore => [IrOpKind.sliceLen, IrOpKind.checkBounds, IrOpKind.slicePtr, IrOpKind.addrElem, IrOpKind.store]
  | DexInsn.invokeDirect => [IrOpKind.call]
  | DexInsn.invokeVirtual => [IrOpKind.callInd]

theorem lowerDexInsnToIr_no_unchecked_trap (insn : DexInsn) (op : IrOpKind)
    (hmem : op ∈ lowerDexInsnToIr insn) :
    isUncheckedTrapOp op = false := by
  cases insn <;> simp [lowerDexInsnToIr] at hmem
  all_goals
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    all_goals rfl

theorem lowerDexInsnToIr_ushr_uses_cast_wrap :
    lowerDexInsnToIr DexInsn.ushrInt = [IrOpKind.castWrap, IrOpKind.shrWrap false, IrOpKind.castWrap] := rfl

theorem lowerDexInsnToIr_neg_uses_sub_wrap :
    lowerDexInsnToIr DexInsn.negInt = [IrOpKind.subWrap] := rfl

def slotsArePrefixAux : Bool → List IrOpKind → Bool
  | _, [] => true
  | true, op :: rest =>
    if isSlotOp op then slotsArePrefixAux true rest
    else slotsArePrefixAux false rest
  | false, op :: rest =>
    if isSlotOp op then false
    else slotsArePrefixAux false rest

def slotsArePrefix (ops : List IrOpKind) : Bool :=
  slotsArePrefixAux true ops

theorem slotsArePrefix_no_slots_body :
    ∀ ops : List IrOpKind,
      (∀ op ∈ ops, isSlotOp op = false) →
      slotsArePrefixAux false ops = true
  | [], _ => rfl
  | op :: rest, hns => by
    unfold slotsArePrefixAux
    have hhead : isSlotOp op = false := hns op List.mem_cons_self
    simp only [hhead, Bool.false_eq_true, ↓reduceIte]
    exact slotsArePrefix_no_slots_body rest (fun x hx => hns x (List.mem_cons_of_mem op hx))

theorem slotsArePrefix_prefix_slots (k : Nat) (body : List IrOpKind)
    (hns : ∀ op ∈ body, isSlotOp op = false) :
    slotsArePrefix (List.replicate k IrOpKind.slot ++ body) = true := by
  unfold slotsArePrefix
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases body with
    | nil => rfl
    | cons op rest =>
      rw [slotsArePrefixAux]
      have hhead : isSlotOp op = false := hns op List.mem_cons_self
      simp only [hhead, Bool.false_eq_true, ↓reduceIte]
      exact slotsArePrefix_no_slots_body rest (fun x hx => hns x (List.mem_cons_of_mem op hx))
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, slotsArePrefixAux]
    simp only [isSlotOp, ↓reduceIte]
    exact ih

theorem attack_slot_after_nonslot_ops_rejected :
    slotsArePrefix [IrOpKind.addWrap, IrOpKind.slot] = false := by decide

theorem headerModeLevelValid_opt_requires_release (mode : IrMode) :
    headerModeLevelValid mode IrLevel.opt = true ↔ mode = IrMode.release := by
  cases mode <;> decide

theorem attack_debug_opt_rejected :
    headerModeLevelValid IrMode.debug IrLevel.opt = false := by decide

theorem attack_lowered_claims_rejected :
    claimsAllowed IrLevel.lowered true = false := by decide

inductive IrTermKind where
  | br
  | cbr
  | switch
  | ret
  | unreachable
  deriving DecidableEq, Repr

structure IrBlock where
  id : Nat
  paramCount : Nat
  ops : List IrOpKind
  term : IrTermKind
  targets : List Nat
  deriving DecidableEq, Repr

structure IrFn where
  instId : Nat
  paramCount : Nat
  hasBody : Bool
  blocks : List IrBlock
  hasClaims : Bool
  claimParamIndices : List Nat
  isKnown : Bool
  knownNameValid : Bool
  deriving DecidableEq, Repr

def termArityValid (term : IrTermKind) (targetCount : Nat) : Bool :=
  match term with
  | IrTermKind.br => targetCount == 1
  | IrTermKind.cbr => targetCount == 2
  | IrTermKind.switch => decide (1 ≤ targetCount)
  | IrTermKind.ret => targetCount == 0
  | IrTermKind.unreachable => targetCount == 0

def blocksSlotsOnlyPrefixB0 : List IrBlock → Bool
  | [] => true
  | b0 :: rest =>
    (b0.id == 0) &&
    slotsArePrefix b0.ops &&
    rest.all (fun b => b.ops.all (fun op => !isSlotOp op))

def b0HasNoPredecessors (blocks : List IrBlock) : Bool :=
  blocks.all (fun b => !b.targets.contains 0)

def allTermsValid (blocks : List IrBlock) : Bool :=
  blocks.all (fun b => termArityValid b.term b.targets.length)

def nodupNatAux : List Nat → List Nat → Bool
  | _, [] => true
  | seen, x :: xs => if seen.contains x then false else nodupNatAux (x :: seen) xs

def nodupNat (xs : List Nat) : Bool :=
  nodupNatAux [] xs

def findBlockTargets (blocks : List IrBlock) (bid : Nat) : List Nat :=
  match blocks.find? (fun b => b.id == bid) with
  | some b => b.targets
  | none => []

def reachableBlocksAux (blocks : List IrBlock) : Nat → List Nat → List Nat → List Nat
  | 0, visited, _ => visited
  | _, visited, [] => visited
  | fuel + 1, visited, bid :: rest =>
    if visited.contains bid then
      reachableBlocksAux blocks fuel visited rest
    else
      let succs := findBlockTargets blocks bid
      reachableBlocksAux blocks fuel (bid :: visited) (succs ++ rest)

def allBlockTargetsExist (blocks : List IrBlock) : Bool :=
  let ids := blocks.map (·.id)
  blocks.all (fun b => b.targets.all (fun t => ids.contains t))

def allBlocksReachableFromB0 (blocks : List IrBlock) : Bool :=
  match blocks with
  | [] => false
  | b0 :: _ =>
    let ids := blocks.map (·.id)
    let totalEdges := blocks.foldl (fun acc b => acc + b.targets.length) 0
    let visited := reachableBlocksAux blocks (blocks.length + totalEdges + 1) [] [b0.id]
    b0.id == 0 && nodupNat ids && allBlockTargetsExist blocks && ids.all (fun id => visited.contains id)

def fnEntryB0MatchesSig (fn : IrFn) : Bool :=
  if !fn.hasBody then
    fn.blocks.isEmpty
  else
    match fn.blocks with
    | [] => false
    | b0 :: _ => b0.id == 0 && b0.paramCount == fn.paramCount

def claimParamsValid (fn : IrFn) : Bool :=
  if !fn.hasClaims then
    fn.claimParamIndices.isEmpty
  else
    fn.claimParamIndices.all (fun i => decide (i < fn.paramCount))

def fnValid (level : IrLevel) (fn : IrFn) : Bool :=
  claimsAllowed level fn.hasClaims &&
  claimParamsValid fn &&
  (!fn.isKnown || fn.knownNameValid) &&
  fnEntryB0MatchesSig fn &&
  (!fn.hasBody ||
    (blocksSlotsOnlyPrefixB0 fn.blocks &&
     b0HasNoPredecessors fn.blocks &&
     allTermsValid fn.blocks &&
     allBlocksReachableFromB0 fn.blocks &&
     fn.blocks.all (fun b => b.ops.all (fun op => !isUncheckedTrapOp op))))

def isPowerOfTwoNat (n : Nat) : Bool :=
  decide (0 < n) && ((n &&& (n - 1)) == 0)

def sliceAlignValid (a : Nat) : Bool :=
  isPowerOfTwoNat a && decide (a ≤ 1048576)

def isDenseFrom : Nat → List Nat → Bool
  | _, [] => true
  | k, x :: xs => (x == k) && isDenseFrom (k + 1) xs

def isDenseIds (ids : List Nat) : Bool :=
  isDenseFrom 0 ids

def isStrictlyAscending : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyAscending (b :: rest)

def isValidSectionId (s : Nat) : Bool :=
  decide (1 ≤ s ∧ s ≤ 10)

def sectionsCanonical (secs : List Nat) : Bool :=
  secs.head? == some 1 && isStrictlyAscending secs && secs.all isValidSectionId

def canonicalSections : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def makeDenseIds (n : Nat) : List Nat :=
  List.range n

theorem isDenseFrom_rangeLoop (k : Nat) :
    ∀ n : Nat, isDenseFrom k (List.range' k n) = true
  | 0 => rfl
  | n + 1 => by
    simp only [List.range', isDenseFrom, beq_self_eq_true, Bool.true_and]
    exact isDenseFrom_rangeLoop (k + 1) n

theorem isDenseIds_makeDenseIds (n : Nat) :
    isDenseIds (makeDenseIds n) = true := by
  unfold isDenseIds makeDenseIds
  rw [List.range_eq_range']
  exact isDenseFrom_rangeLoop 0 n

theorem canonicalSections_valid :
    sectionsCanonical canonicalSections = true := by decide

theorem sectionsCanonical_requires_header (secs : List Nat)
    (hv : sectionsCanonical secs = true) :
    secs.head? = some 1 := by
  unfold sectionsCanonical at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1

structure IrModule where
  version : Nat
  mode : IrMode
  level : IrLevel
  declIds : List Nat
  typeIds : List Nat
  shapeIds : List Nat
  strIds : List Nat
  siteIds : List Nat
  staticIds : List Nat
  nodeIds : List Nat
  declRefs : List Nat
  typeRefs : List Nat
  strRefs : List Nat
  siteRefs : List Nat
  dataRanges : List (Nat × Nat)
  sectionOrder : List Nat
  fns : List IrFn
  sliceAlignments : List Nat
  deriving DecidableEq, Repr

def refsInTable (refs table : List Nat) : Bool :=
  refs.all (fun r => table.contains r)

def staveIrStructureValid (m : IrModule) : Bool :=
  (m.version == 4) &&
  headerModeLevelValid m.mode m.level &&
  isStrictlyAscending m.declIds &&
  isDenseIds m.typeIds &&
  isStrictlyAscending m.shapeIds &&
  isDenseIds m.strIds &&
  isDenseIds m.siteIds &&
  isDenseIds m.staticIds &&
  isDenseIds m.nodeIds &&
  refsInTable m.declRefs m.declIds &&
  refsInTable m.typeRefs m.typeIds &&
  refsInTable m.strRefs m.strIds &&
  refsInTable m.siteRefs m.siteIds &&
  allRangesDisjoint m.dataRanges &&
  sectionsCanonical m.sectionOrder &&
  m.sliceAlignments.all sliceAlignValid &&
  m.fns.all (fnValid m.level)

def defaultValidFn (paramCount : Nat) : IrFn := {
  instId := 0
  paramCount := paramCount
  hasBody := true
  blocks := [
    { id := 0
      paramCount := paramCount
      ops := [IrOpKind.slot, IrOpKind.addWrap]
      term := IrTermKind.ret
      targets := [] }
  ]
  hasClaims := false
  claimParamIndices := []
  isKnown := false
  knownNameValid := false
}

def emitStaveIrModule (mode : IrMode) (level : IrLevel) (numTypes numStrs numSites : Nat) : IrModule :=
  {
    version := 4
    mode := mode
    level := level
    declIds := []
    typeIds := makeDenseIds numTypes
    shapeIds := []
    strIds := makeDenseIds numStrs
    siteIds := makeDenseIds numSites
    staticIds := []
    nodeIds := []
    declRefs := []
    typeRefs := []
    strRefs := []
    siteRefs := []
    dataRanges := []
    sectionOrder := canonicalSections
    fns := [defaultValidFn 1]
    sliceAlignments := [8]
  }

theorem emitStaveIrModule_valid (mode : IrMode) (level : IrLevel)
    (numTypes numStrs numSites : Nat)
    (hml : headerModeLevelValid mode level = true) :
    staveIrStructureValid (emitStaveIrModule mode level numTypes numStrs numSites) = true := by
  unfold staveIrStructureValid emitStaveIrModule
  cases level <;> simp [hml, isDenseIds_makeDenseIds, canonicalSections_valid, isStrictlyAscending,
    refsInTable, allRangesDisjoint, sliceAlignValid, isPowerOfTwoNat,
    fnValid, claimsAllowed, claimParamsValid, fnEntryB0MatchesSig,
    blocksSlotsOnlyPrefixB0, slotsArePrefix, slotsArePrefixAux, isSlotOp,
    b0HasNoPredecessors, allTermsValid, termArityValid,
    allBlocksReachableFromB0, reachableBlocksAux, findBlockTargets,
    nodupNat, nodupNatAux, allBlockTargetsExist, isUncheckedTrapOp, defaultValidFn] <;> rfl

theorem staveIrStructureValid_implies_v4 (m : IrModule)
    (hv : staveIrStructureValid m = true) :
    m.version = 4 := by
  unfold staveIrStructureValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem staveIrStructureValid_implies_header_present (m : IrModule)
    (hv : staveIrStructureValid m = true) :
    m.sectionOrder.head? = some 1 := by
  unfold staveIrStructureValid at hv
  simp only [Bool.and_eq_true] at hv
  exact sectionsCanonical_requires_header m.sectionOrder hv.1.1.2

theorem attack_wrong_version_3_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with version := 3 } = false := by
  decide

theorem attack_wrong_version_5_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.release IrLevel.checked 2 1 1 with version := 5 } = false := by
  decide

theorem attack_empty_sections_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 0 0 0 with sectionOrder := [] } = false := by
  decide

theorem attack_headerless_sections_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 0 0 0 with sectionOrder := [10] } = false := by
  decide

theorem attack_nondense_typeIds_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with typeIds := [0, 2] } = false := by
  decide

theorem attack_nondense_strIds_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 2 1 with strIds := [1, 2] } = false := by
  decide

theorem attack_nondense_siteIds_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 3 with siteIds := [0, 1, 3] } = false := by
  decide

theorem attack_slot_in_b1_rejected :
    let badFn : IrFn := {
      defaultValidFn 1 with
      blocks := [
        { id := 0, paramCount := 1, ops := [IrOpKind.slot], term := IrTermKind.br, targets := [1] },
        { id := 1, paramCount := 0, ops := [IrOpKind.slot], term := IrTermKind.ret, targets := [] }
      ]
    }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_backedge_to_b0_rejected :
    let badFn : IrFn := {
      defaultValidFn 1 with
      blocks := [
        { id := 0, paramCount := 1, ops := [IrOpKind.slot], term := IrTermKind.cbr, targets := [0, 1] },
        { id := 1, paramCount := 0, ops := [IrOpKind.addWrap], term := IrTermKind.ret, targets := [] }
      ]
    }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_slot_after_nonslot_module_rejected :
    let badFn : IrFn := {
      defaultValidFn 1 with
      blocks := [
        { id := 0, paramCount := 1, ops := [IrOpKind.addWrap, IrOpKind.slot], term := IrTermKind.ret, targets := [] }
      ]
    }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_out_of_order_sections_rejected :
    staveIrStructureValid
      { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with sectionOrder := [1, 3, 2, 4, 5, 6, 7, 8, 9, 10] } = false := by
  decide

theorem attack_duplicate_section_rejected :
    staveIrStructureValid
      { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with sectionOrder := [1, 2, 2, 3, 4] } = false := by
  decide

theorem attack_section_out_of_range_rejected :
    staveIrStructureValid
      { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with sectionOrder := [1, 2, 11] } = false := by
  decide

theorem attack_unreachable_block_rejected :
    let badFn : IrFn := {
      defaultValidFn 1 with
      blocks := [
        { id := 0, paramCount := 1, ops := [IrOpKind.addWrap], term := IrTermKind.ret, targets := [] },
        { id := 1, paramCount := 0, ops := [IrOpKind.addWrap], term := IrTermKind.ret, targets := [] }
      ]
    }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_entry_sig_mismatch_rejected :
    let badFn : IrFn := { defaultValidFn 2 with blocks := [{ id := 0, paramCount := 1, ops := [], term := IrTermKind.ret, targets := [] }] }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_invalid_terminator_rejected :
    let badFn : IrFn := { defaultValidFn 1 with blocks := [{ id := 0, paramCount := 1, ops := [], term := IrTermKind.cbr, targets := [0] }] }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_module_debug_opt_rejected :
    staveIrStructureValid (emitStaveIrModule IrMode.debug IrLevel.opt 1 1 1) = false := by
  decide

theorem attack_module_lowered_claims_rejected :
    let badFn : IrFn := { defaultValidFn 1 with hasClaims := true, claimParamIndices := [0] }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 1 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_claim_param_oob_rejected :
    let badFn : IrFn := { defaultValidFn 1 with hasClaims := true, claimParamIndices := [1] }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.checked 1 1 1 with fns := [badFn] } = false := by
  decide

theorem attack_dangling_type_ref_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with typeRefs := [2] } = false := by
  decide

theorem attack_overlapping_data_ranges_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with dataRanges := [(0, 8), (4, 8)] } = false := by
  decide

theorem attack_bad_slice_align_rejected :
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with sliceAlignments := [6] } = false := by
  decide

theorem attack_unchecked_trap_op_in_fn_rejected :
    let badFn : IrFn := {
      defaultValidFn 1 with
      blocks := [{ id := 0, paramCount := 1, ops := [IrOpKind.addTrap], term := IrTermKind.ret, targets := [] }]
    }
    staveIrStructureValid { emitStaveIrModule IrMode.debug IrLevel.lowered 2 1 1 with fns := [badFn] } = false := by
  decide

end BraceDex
