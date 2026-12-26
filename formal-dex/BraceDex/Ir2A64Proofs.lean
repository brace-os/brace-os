import Arm64.Decode
import Arm64.Step
import Arm64.Roundtrip
import BraceDex.StaveIrLowering

set_option autoImplicit false

namespace BraceDex

def a64BtiC : BitVec 32 := 0xD503245F#32
def a64Paciasp : BitVec 32 := 0xD503233F#32
def a64Autiasp : BitVec 32 := 0xD50323BF#32
def a64Ret : BitVec 32 := 0xD65F03C0#32
def a64Nop : BitVec 32 := 0xD503201F#32
def a64Brk0 : BitVec 32 := 0xD4200000#32
def a64BrkBounds : BitVec 32 := 0xD4200020#32
def a64BrkUnreachable : BitVec 32 := 0xD4200040#32

def reg5 (r : BitVec 5) : BitVec 32 := BitVec.zeroExtend 32 r

def sfBit32 (is64 : Bool) : BitVec 32 :=
  if is64 then 0x80000000#32 else 0#32

def encBtiC : BitVec 32 := a64BtiC
def encPaciasp : BitVec 32 := a64Paciasp
def encAutiasp : BitVec 32 := a64Autiasp
def encRet : BitVec 32 := a64Ret
def encNop : BitVec 32 := a64Nop

def encBrk (imm16 : BitVec 16) : BitVec 32 :=
  a64Brk0 ||| (BitVec.zeroExtend 32 imm16 <<< 5)

def encMovReg (is64 : Bool) (rd rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x2A0003E0#32 ||| (reg5 rm <<< 16) ||| reg5 rd

def encMovSp (rd rn : BitVec 5) : BitVec 32 :=
  0x91000000#32 ||| (reg5 rn <<< 5) ||| reg5 rd

def encMovz (is64 : Bool) (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 :=
  let hwBits : BitVec 32 := if is64 then BitVec.zeroExtend 32 hw else BitVec.zeroExtend 32 (hw &&& 1#2)
  sfBit32 is64 ||| 0x52800000#32 ||| (hwBits <<< 21) ||| (BitVec.zeroExtend 32 imm16 <<< 5) ||| reg5 rd

def encMovk (is64 : Bool) (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 :=
  let hwBits : BitVec 32 := if is64 then BitVec.zeroExtend 32 hw else BitVec.zeroExtend 32 (hw &&& 1#2)
  sfBit32 is64 ||| 0x72800000#32 ||| (hwBits <<< 21) ||| (BitVec.zeroExtend 32 imm16 <<< 5) ||| reg5 rd

def encMovn (is64 : Bool) (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 :=
  let hwBits : BitVec 32 := if is64 then BitVec.zeroExtend 32 hw else BitVec.zeroExtend 32 (hw &&& 1#2)
  sfBit32 is64 ||| 0x12800000#32 ||| (hwBits <<< 21) ||| (BitVec.zeroExtend 32 imm16 <<< 5) ||| reg5 rd

def encAddImm (is64 : Bool) (rd rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  sfBit32 is64 ||| 0x11000000#32 ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd

def encSubImm (is64 : Bool) (rd rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  sfBit32 is64 ||| 0x51000000#32 ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd

def encSubsImm (is64 : Bool) (rd rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  sfBit32 is64 ||| 0x71000000#32 ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd

def encAddRegShift (is64 : Bool) (rd rn rm : BitVec 5) (imm6 : BitVec 6) : Option (BitVec 32) :=
  if !is64 && imm6.toNat ≥ 32 then none
  else some (sfBit32 is64 ||| 0x0B000000#32 ||| (reg5 rm <<< 16) ||| (BitVec.zeroExtend 32 imm6 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd)

def encSubReg (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x4B000000#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encSubsReg (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x6B000000#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encAndReg (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x0A000000#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encOrrReg (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x2A000000#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encEorReg (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x4A000000#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encMadd (is64 : Bool) (rd rn rm ra : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x1B000000#32 ||| (reg5 rm <<< 16) ||| (reg5 ra <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd

def encMsub (is64 : Bool) (rd rn rm ra : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x1B008000#32 ||| (reg5 rm <<< 16) ||| (reg5 ra <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd

def encUdiv (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x1AC00800#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encSdiv (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x1AC00C00#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encLslv (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x1AC02000#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encLsrv (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x1AC02400#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encAsrv (is64 : Bool) (rd rn rm : BitVec 5) : BitVec 32 :=
  sfBit32 is64 ||| 0x1AC02800#32 ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd

def encCsinc (is64 : Bool) (rd rn rm : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  sfBit32 is64 ||| 0x1A800400#32 ||| (reg5 rm <<< 16) ||| (BitVec.zeroExtend 32 cond <<< 12) ||| (reg5 rn <<< 5) ||| reg5 rd

def encCset (is64 : Bool) (rd : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  encCsinc is64 rd 31#5 31#5 (cond ^^^ 1#4)

def encSxtw (rd rn : BitVec 5) : BitVec 32 :=
  0x93407C00#32 ||| (reg5 rn <<< 5) ||| reg5 rd

def encLdrUimm (is64 : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  let base : BitVec 32 := if is64 then 0xF9400000#32 else 0xB9400000#32
  base ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encStrUimm (is64 : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  let base : BitVec 32 := if is64 then 0xF9000000#32 else 0xB9000000#32
  base ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encLdrbUimm (signed : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  let base : BitVec 32 := if signed then 0x39C00000#32 else 0x39400000#32
  base ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encStrbUimm (rt rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  0x39000000#32 ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encLdrhUimm (signed : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  let base : BitVec 32 := if signed then 0x79C00000#32 else 0x79400000#32
  base ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encStrhUimm (rt rn : BitVec 5) (imm12 : BitVec 12) : BitVec 32 :=
  0x79000000#32 ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encStpPre64 (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xA9800000#32 ||| (BitVec.zeroExtend 32 imm7 <<< 15) ||| (reg5 rt2 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encStpOff64 (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xA9000000#32 ||| (BitVec.zeroExtend 32 imm7 <<< 15) ||| (reg5 rt2 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encLdpOff64 (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xA9400000#32 ||| (BitVec.zeroExtend 32 imm7 <<< 15) ||| (reg5 rt2 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encLdpPost64 (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) : BitVec 32 :=
  0xA8C00000#32 ||| (BitVec.zeroExtend 32 imm7 <<< 15) ||| (reg5 rt2 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt

def encB (imm26 : BitVec 26) : BitVec 32 :=
  0x14000000#32 ||| BitVec.zeroExtend 32 imm26

def encBl (imm26 : BitVec 26) : BitVec 32 :=
  0x94000000#32 ||| BitVec.zeroExtend 32 imm26

def encBlr (rn : BitVec 5) : BitVec 32 :=
  0xD63F0000#32 ||| (reg5 rn <<< 5)

def encBCond (cond : BitVec 4) (imm19 : BitVec 19) : BitVec 32 :=
  0x54000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 cond

def encCbz (is64 : Bool) (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 :=
  sfBit32 is64 ||| 0x34000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| reg5 rt

def encCbnz (is64 : Bool) (rt : BitVec 5) (imm19 : BitVec 19) : BitVec 32 :=
  sfBit32 is64 ||| 0x35000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| reg5 rt

def encAdr (rd : BitVec 5) (imm21 : BitVec 21) : BitVec 32 :=
  let immlo : BitVec 32 := BitVec.zeroExtend 32 (BitVec.extractLsb' 0 2 imm21)
  let immhi : BitVec 32 := BitVec.zeroExtend 32 (BitVec.extractLsb' 2 19 imm21)
  (immlo <<< 29) ||| 0x10000000#32 ||| (immhi <<< 5) ||| reg5 rd

private theorem getLsbD_shl_field {w : Nat} (v : BitVec w) (sh k : Nat) (hk : k < 32) :
    (BitVec.zeroExtend 32 v <<< sh).getLsbD k =
      if sh ≤ k ∧ k < sh + w then v.getLsbD (k - sh) else false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases hsh : sh ≤ k
  · by_cases hw : k < sh + w
    · simp only [show ¬(k < sh) by omega, decide_false, Bool.not_false, Bool.true_and,
        show k - sh < 32 by omega, decide_true, hsh, hw, and_self, ite_true]
    · have hge : v.getLsbD (k - sh) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [show ¬(sh ≤ k ∧ k < sh + w) by omega, ite_false, hge, Bool.and_false]
  · simp only [show k < sh by omega, decide_true, Bool.not_true, Bool.false_and,
      show ¬(sh ≤ k ∧ k < sh + w) by omega, ite_false]

private theorem getLsbD_reg5 (r : BitVec 5) (k : Nat) (hk : k < 32) :
    (reg5 r).getLsbD k = if k < 5 then r.getLsbD k else false := by
  by_cases h5 : k < 5
  · simpa [reg5, h5] using getLsbD_shl_field r 0 k hk
  · simpa [reg5, h5] using getLsbD_shl_field r 0 k hk

private theorem getLsbD_reg5_shl (r : BitVec 5) (sh k : Nat) (hk : k < 32) :
    (reg5 r <<< sh).getLsbD k = if sh ≤ k ∧ k < sh + 5 then r.getLsbD (k - sh) else false :=
  getLsbD_shl_field r sh k hk

private theorem getLsbD_sfBit32 (is64 : Bool) (k : Nat) (hk : k < 32) :
    (sfBit32 is64).getLsbD k = if k = 31 then is64 else false := by
  cases is64
  · simp [sfBit32, BitVec.getLsbD_zero]
  · simp only [sfBit32]
    by_cases h31 : k = 31
    · subst h31; decide
    · have : ∀ j : Fin 31, (0x80000000#32 : BitVec 32).getLsbD j.val = false := by decide
      simp [h31, this ⟨k, by omega⟩]

private theorem getLsbD_mask31 (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (x &&& 0x7FFFFFFF#32).getLsbD k = if k < 31 then x.getLsbD k else false := by
  by_cases h31 : k < 31
  · have hm : (0x7FFFFFFF#32 : BitVec 32).getLsbD k = true := by
      have : ∀ j : Fin 31, (0x7FFFFFFF#32 : BitVec 32).getLsbD j.val = true := by decide
      exact this ⟨k, h31⟩
    simp [BitVec.getLsbD_and, hm, h31]
  · have hk31 : k = 31 := by omega
    subst hk31; simp

private theorem getLsbD_append_right {wa wb : Nat} (a : BitVec wa) (b : BitVec wb) (k : Nat) (hk : k < wb) :
    (a ++ b).getLsbD k = b.getLsbD k := by
  simp [hk]

private theorem getLsbD_append_left {wa wb : Nat} (a : BitVec wa) (b : BitVec wb) (k : Nat) (hk : wb ≤ k) :
    (a ++ b).getLsbD k = a.getLsbD (k - wb) := by
  simp [BitVec.getLsbD_append, show ¬(k < wb) by omega]

private theorem boolToBit1_eq_ite (b : Bool) : Arm64.boolToBit1 b = if b then 1#1 else 0#1 := by
  cases b <;> rfl

theorem encBtiC_exact :
    Arm64.encodeInst (.branchSys (.bti .c)) = some encBtiC ∧
    Arm64.decodeInst encBtiC = some (.branchSys (.bti .c)) := by
  decide

theorem encPaciasp_exact :
    Arm64.encodeInst (.branchSys .paciasp) = some encPaciasp ∧
    Arm64.decodeInst encPaciasp = some (.branchSys .paciasp) := by
  decide

theorem encAutiasp_exact :
    Arm64.encodeInst (.branchSys .autiasp) = some encAutiasp ∧
    Arm64.decodeInst encAutiasp = some (.branchSys .autiasp) := by
  decide

theorem encRet_exact :
    Arm64.encodeInst (.branchSys (.ret 30#5)) = some encRet ∧
    Arm64.decodeInst encRet = some (.branchSys (.ret 30#5)) := by
  decide

theorem encNop_exact :
    Arm64.encodeInst (.branchSys .nop) = some encNop ∧
    Arm64.decodeInst encNop = some (.branchSys .nop) := by
  decide

theorem encBrk_bounds_exact :
    Arm64.encodeInst (.branchSys (.brk 1#16)) = some a64BrkBounds ∧
    Arm64.decodeInst a64BrkBounds = some (.branchSys (.brk 1#16)) := by
  decide

theorem encBrk_unreachable_exact :
    Arm64.encodeInst (.branchSys (.brk 2#16)) = some a64BrkUnreachable ∧
    Arm64.decodeInst a64BrkUnreachable = some (.branchSys (.brk 2#16)) := by
  decide

theorem encBrk_exact (imm16 : BitVec 16) :
    Arm64.encodeBranchSys (.brk imm16) = some (encBrk imm16) ∧
    Arm64.decodeInst (encBrk imm16) = some (.branchSys (.brk imm16)) := by
  constructor
  · rfl
  · have htop : BitVec.extractLsb' 24 8 (encBrk imm16) = 0xd4#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hc : (0xd4200000#32 : BitVec 32).getLsbD (24 + k) = (0xd4#8 : BitVec 8).getLsbD k := by
        have : ∀ j : Fin 8, (0xd4200000#32 : BitVec 32).getLsbD (24 + j.val) = (0xd4#8 : BitVec 8).getLsbD j.val := by decide
        exact this ⟨k, hk⟩
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, encBrk, a64Brk0,
        BitVec.getLsbD_or, getLsbD_shl_field _ _ _ (by omega : 24 + k < 32),
        show ¬(5 ≤ 24 + k ∧ 24 + k < 5 + 16) by omega, ite_false, Bool.or_false, hc]
    have hmask : (encBrk imm16 &&& 0xffe0001f#32) = 0xd4200000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [encBrk, a64Brk0, BitVec.getLsbD_and, BitVec.getLsbD_or, getLsbD_shl_field _ _ _ hk]
      by_cases hrange : 5 ≤ k ∧ k < 21
      · have hm : (0xffe0001f#32 : BitVec 32).getLsbD k = false := by
          have : ∀ j : Fin 32, 5 ≤ j.val → j.val < 21 → (0xffe0001f#32 : BitVec 32).getLsbD j.val = false := by decide
          exact this ⟨k, hk⟩ hrange.1 hrange.2
        have hz : (0xd4200000#32 : BitVec 32).getLsbD k = false := by
          have : ∀ j : Fin 32, 5 ≤ j.val → j.val < 21 → (0xd4200000#32 : BitVec 32).getLsbD j.val = false := by decide
          exact this ⟨k, hk⟩ hrange.1 hrange.2
        simp [hm, hz]
      · have hm : (0xffe0001f#32 : BitVec 32).getLsbD k = true := by
          have : ∀ j : Fin 32, ¬(5 ≤ j.val ∧ j.val < 21) → (0xffe0001f#32 : BitVec 32).getLsbD j.val = true := by decide
          exact this ⟨k, hk⟩ hrange
        simp [show ¬(5 ≤ k ∧ k < 5 + 16) by omega, hm]
    have himm : BitVec.extractLsb' 5 16 (encBrk imm16) = imm16 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hz : (0xd4200000#32 : BitVec 32).getLsbD (5 + k) = false := by
        have : ∀ j : Fin 16, (0xd4200000#32 : BitVec 32).getLsbD (5 + j.val) = false := by decide
        exact this ⟨k, hk⟩
      simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, encBrk, a64Brk0,
        BitVec.getLsbD_or, getLsbD_shl_field _ _ _ (by omega : 5 + k < 32),
        show 5 ≤ 5 + k ∧ 5 + k < 5 + 16 by omega, and_self, ite_true, hz, Bool.false_or, Nat.add_sub_cancel_left]
    have hop0 : BitVec.extractLsb' 25 4 (encBrk imm16) = 0b1010#4 := by
      have h25 : BitVec.extractLsb' 25 4 (encBrk imm16) = BitVec.extractLsb' 1 4 (BitVec.extractLsb' 24 8 (encBrk imm16)) := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
          show 1 + k < 8 by omega, show 24 + (1 + k) = 25 + k by omega]
      rw [h25, htop]; decide
    have hclrex : Arm64.isClrexEncoding (encBrk imm16) = false := by
      unfold Arm64.isClrexEncoding
      rw [beq_eq_false_iff_ne]
      intro hcl
      have h1 : BitVec.extractLsb' 24 8 (encBrk imm16 &&& 0xfffff0ff#32) = 0xd5#8 := by rw [hcl]; decide
      have h2 : BitVec.extractLsb' 24 8 (encBrk imm16 &&& 0xfffff0ff#32) = 0xd4#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have htop_k := congrArg (fun x => x.getLsbD k) htop
        simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] at htop_k
        have hm : (0xfffff0ff#32 : BitVec 32).getLsbD (24 + k) = true := by
          have : ∀ j : Fin 8, (0xfffff0ff#32 : BitVec 32).getLsbD (24 + j.val) = true := by decide
          exact this ⟨k, hk⟩
        simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
          BitVec.getLsbD_and, hm, Bool.and_true, htop_k]
      rw [h1] at h2; cases h2
    unfold Arm64.decodeInst Arm64.decodeBranchSys Arm64.decodeExcGroup
    simp [hop0, hclrex, htop, hmask, himm]

theorem encBlr_exact (rn : BitVec 5) :
    Arm64.encodeInst (.branchSys (.blr rn)) = some (encBlr rn) := by
  rfl

theorem encRet_exec_sets_pc_clears_btype (s : Arm64.ArchState) (hil : s.pstate.il = false) :
    Arm64.execBranchSys (.ret 30#5) s =
      Except.ok ({ s with pc := Arm64.readGpr64 s 30#5, pstate := { s.pstate with btype := 0#2 } }, none) := by
  simp [Arm64.execBranchSys, Arm64.checkIllegalState, hil]

theorem encBlr_exec_sets_btype_2 (s : Arm64.ArchState) (rn : BitVec 5) (hil : s.pstate.il = false) :
    let s1 := Arm64.writeGpr64 s 30#5 (s.pc + 4#64)
    Arm64.execBranchSys (.blr rn) s =
      Except.ok ({ s1 with pc := Arm64.readGpr64 s rn, pstate := { s1.pstate with btype := 2#2 } }, none) := by
  simp [Arm64.execBranchSys, Arm64.checkIllegalState, hil]

theorem blr_to_non_bti_traps_bti (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = encNop) :
    Arm64.stepPe st =
      { st with pe := Arm64.takeException st.pe (Arm64.mkFault .ecBti 2#25 0#64 0#64) .sync } :=
  Arm64.stepPe_bti_violation_traps st hirq hil hpc hno_mmu hbtype hcode

theorem blr_to_bti_c_prologue_steps_cleanly (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = encBtiC) :
    (Arm64.stepPe st).pe.pstate.btype = 0#2 ∧ (Arm64.stepPe st).pe.pc = 4#64 :=
  Arm64.stepPe_bti_c_accepts_blr st hirq hil hpc hno_mmu hbtype hcode

theorem blr_to_paciasp_steps_cleanly (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = encPaciasp) :
    (Arm64.stepPe st).pe.pstate.btype = 0#2 ∧ (Arm64.stepPe st).pe.pc = 4#64 :=
  Arm64.stepPe_paciasp_implicit_bti_c st hirq hil hpc hno_mmu hbtype hcode

theorem blr_to_add_traps_bti (st : Arm64.SystemState)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : st.vmsaCfg.mmuEnabled = false)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0x8B020020#32) :
    Arm64.stepPe st =
      { st with pe := Arm64.takeException st.pe (Arm64.mkFault .ecBti 2#25 0#64 0#64) .sync } := by
  have hdec : Arm64.decodeInst 0x8B020020#32 = some (.dataProcReg (.addShifted true 0#5 1#5 2#5 .lsl 0#6)) := by
    decide
  simp [Arm64.stepPe, hirq, hil, hpc, Arm64.isAligned, Arm64.translateVa, hno_mmu, hcode, hdec,
    hbtype, Arm64.isBtiCompatibleInst]

theorem encB_exact (imm26 : BitVec 26) :
    Arm64.encodeInst (.branchSys (.b imm26)) = some (encB imm26) ∧
    Arm64.decodeInst (encB imm26) = some (.branchSys (.b imm26)) :=
  ⟨rfl, Arm64.decodeInst_branchSys_b imm26⟩

theorem encBl_exact (imm26 : BitVec 26) :
    Arm64.encodeInst (.branchSys (.bl imm26)) = some (encBl imm26) :=
  rfl

theorem encBCond_exact (cond : Arm64.Cond) (imm19 : BitVec 19) :
    Arm64.encodeInst (.branchSys (.bCond cond imm19)) = some (encBCond cond.toBits imm19) :=
  rfl

theorem encCbz_exact (is64 : Bool) (rt : BitVec 5) (imm19 : BitVec 19) :
    Arm64.encodeInst (.branchSys (.cbz is64 imm19 rt)) = some (encCbz is64 rt imm19) := by
  cases is64 <;> rfl

theorem encCbnz_exact (is64 : Bool) (rt : BitVec 5) (imm19 : BitVec 19) :
    Arm64.encodeInst (.branchSys (.cbnz is64 imm19 rt)) = some (encCbnz is64 rt imm19) := by
  cases is64 <;> rfl

theorem encAdr_exact (rd : BitVec 5) (imm21 : BitVec 21) :
    Arm64.encodeInst (.dataProcImm (.adr imm21 rd)) = some (encAdr rd imm21) := by
  simp only [Arm64.encodeInst, Arm64.encodeDataProcImm, encAdr]
  apply congrArg some
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_shl_field _ _ _ hk, getLsbD_reg5 _ _ hk]
  by_cases h5 : k < 5
  · have hc : (0x10000000#32 : BitVec 32).getLsbD k = false := by
      have : ∀ j : Fin 5, (0x10000000#32 : BitVec 32).getLsbD j.val = false := by decide
      exact this ⟨k, h5⟩
    simp [getLsbD_append_right _ _ _ h5, h5, show ¬(29 ≤ k ∧ k < 29 + 2) by omega,
      show ¬(5 ≤ k ∧ k < 5 + 19) by omega, hc]
  · rw [getLsbD_append_left _ _ _ (by omega)]
    by_cases h24 : k < 24
    · have hc : (0x10000000#32 : BitVec 32).getLsbD k = false := by
        have : ∀ j : Fin 24, (0x10000000#32 : BitVec 32).getLsbD j.val = false := by decide
        exact this ⟨k, h24⟩
      simp [getLsbD_append_right _ _ _ (by omega : k - 5 < 19), h5,
        show ¬(29 ≤ k ∧ k < 29 + 2) by omega, show 5 ≤ k ∧ k < 5 + 19 by omega, hc]
    · rw [getLsbD_append_left _ _ _ (by omega)]
      by_cases h29 : k < 29
      · have hc : (0x10000000#32 : BitVec 32).getLsbD k = (16#5 : BitVec 5).getLsbD (k - 5 - 19) := by
          have : ∀ j : Fin 32, 24 ≤ j.val → j.val < 29 → (0x10000000#32 : BitVec 32).getLsbD j.val = (16#5 : BitVec 5).getLsbD (j.val - 5 - 19) := by decide
          exact this ⟨k, hk⟩ (by dsimp; omega) (by dsimp; omega)
        simp [getLsbD_append_right _ _ _ (by omega : k - 5 - 19 < 5), h5,
          show ¬(29 ≤ k ∧ k < 29 + 2) by omega, show ¬(5 ≤ k ∧ k < 5 + 19) by omega, hc]
      · rw [getLsbD_append_left _ _ _ (by omega)]
        by_cases h31 : k < 31
        · have hc : (0x10000000#32 : BitVec 32).getLsbD k = false := by
            have : ∀ j : Fin 32, 29 ≤ j.val → j.val < 31 → (0x10000000#32 : BitVec 32).getLsbD j.val = false := by decide
            exact this ⟨k, hk⟩ (by dsimp; omega) (by dsimp; omega)
          simp [getLsbD_append_right _ _ _ (by omega : k - 5 - 19 - 5 < 2), h5,
            show 29 ≤ k ∧ k < 29 + 2 by omega, show ¬(5 ≤ k ∧ k < 5 + 19) by omega, hc,
            show k - 29 = k - 5 - 19 - 5 by omega]
        · have hk31 : k = 31 := by omega
          subst hk31
          rw [getLsbD_append_left _ _ 2 (by omega)]
          simp only [show ¬(29 ≤ 31 ∧ 31 < 29 + 2) by omega, ite_false,
            show ¬(5 ≤ 31 ∧ 31 < 5 + 19) by omega, show ¬(31 < 5) by omega, Bool.or_false,
            Bool.false_or, BitVec.getLsbD_zero]
          decide

private theorem bv32_eq_addSubImm (is64 : Bool) (op s : BitVec 1) (base : BitVec 32)
    (hbase : base = (if is64 then 1#1 else 0#1) ++ op ++ s ++ 0x22#6 ++ 0#1 ++ 0#12 ++ 0#5 ++ 0#5)
    (imm12 : BitVec 12) (rn rd : BitVec 5) :
    (sfBit32 is64 ||| (base &&& 0x7FFFFFFF#32) ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd) =
      (Arm64.boolToBit1 is64 ++ op ++ s ++ 0x22#6 ++ 0#1 ++ imm12 ++ rn ++ rd) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_sfBit32 _ _ hk, getLsbD_mask31 _ _ hk,
    getLsbD_shl_field _ _ _ hk, getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk, boolToBit1_eq_ite]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(10 ≤ k ∧ k < 22) by omega, show ¬(5 ≤ k ∧ k < 10) by omega,
      show k < 31 by omega, show k ≠ 31 by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(10 ≤ k ∧ k < 22) by omega, show 5 ≤ k ∧ k < 10 by omega,
        show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h22 : k < 22
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, h22, show 10 ≤ k ∧ k < 22 by omega,
          show k < 31 by omega, show k ≠ 31 by omega, show k - 10 = k - 5 - 5 by omega, BitVec.getLsbD_zero]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        by_cases h31 : k < 31
        · simp [h5, h10, h22, h31, show k ≠ 31 by omega]
        · have hk31 : k = 31 := by omega
          subst hk31
          repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
          repeat (first | rw [Bool.or_false] | rw [Bool.false_or])
          repeat rw [getLsbD_append_left _ _ _ (by omega)]
          cases is64 <;> rfl

theorem encAddImm_exact (is64 : Bool) (rd rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.dataProcImm (.addImm is64 false imm12 rn rd)) = some (encAddImm is64 rd rn imm12) := by
  apply congrArg some
  have hb : (0x11000000#32 : BitVec 32) = ((if is64 then 1#1 else 0#1) ++ 0#1 ++ 0#1 ++ 0x22#6 ++ 0#1 ++ 0#12 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have h := bv32_eq_addSubImm is64 0#1 0#1 ((if is64 then 1#1 else 0#1) ++ 0#1 ++ 0#1 ++ 0x22#6 ++ 0#1 ++ 0#12 ++ 0#5 ++ 0#5) rfl imm12 rn rd
  rw [← hb] at h
  exact h.symm

theorem encSubImm_exact (is64 : Bool) (rd rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.dataProcImm (.subImm is64 false imm12 rn rd)) = some (encSubImm is64 rd rn imm12) := by
  apply congrArg some
  have hb : (0x51000000#32 : BitVec 32) = ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 0#1 ++ 0x22#6 ++ 0#1 ++ 0#12 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have h := bv32_eq_addSubImm is64 1#1 0#1 ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 0#1 ++ 0x22#6 ++ 0#1 ++ 0#12 ++ 0#5 ++ 0#5) rfl imm12 rn rd
  rw [← hb] at h
  exact h.symm

theorem encSubsImm_exact (is64 : Bool) (rd rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.dataProcImm (.subsImm is64 false imm12 rn rd)) = some (encSubsImm is64 rd rn imm12) := by
  apply congrArg some
  have hb : (0x71000000#32 : BitVec 32) = ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 1#1 ++ 0x22#6 ++ 0#1 ++ 0#12 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have h := bv32_eq_addSubImm is64 1#1 1#1 ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 1#1 ++ 0x22#6 ++ 0#1 ++ 0#12 ++ 0#5 ++ 0#5) rfl imm12 rn rd
  rw [← hb] at h
  exact h.symm

theorem encMovSp_exact (rd rn : BitVec 5) :
    Arm64.encodeInst (.dataProcImm (.addImm true false 0#12 rn rd)) = some (encMovSp rd rn) := by
  have h := encAddImm_exact true rd rn 0#12
  simpa [encAddImm, encMovSp, sfBit32] using h

theorem encSxtw_exact (rd rn : BitVec 5) :
    Arm64.encodeInst (.dataProcImm (.sbfm true 1#1 0#6 31#6 rn rd)) = some (encSxtw rd rn) := by
  have hv : Arm64.validBitfield true 1#1 0#6 31#6 = true := by decide
  simp only [Arm64.encodeInst, Arm64.encodeDataProcImm, hv, ↓reduceIte]
  apply congrArg some
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [encSxtw, BitVec.getLsbD_or, getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk]
  by_cases h5 : k < 5
  · have hc : (0x93407C00#32 : BitVec 32).getLsbD k = false := by
      have : ∀ j : Fin 5, (0x93407C00#32 : BitVec 32).getLsbD j.val = false := by decide
      exact this ⟨k, h5⟩
    rw [getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(5 ≤ k ∧ k < 5 + 5) by omega, hc]
  · rw [getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · have hc : (0x93407C00#32 : BitVec 32).getLsbD k = false := by
        have : ∀ j : Fin 10, (0x93407C00#32 : BitVec 32).getLsbD j.val = false := by decide
        exact this ⟨k, h10⟩
      rw [getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, show 5 ≤ k ∧ k < 5 + 5 by omega, hc]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega)]
      have hc : (0x93407C00#32 : BitVec 32).getLsbD k =
          (Arm64.boolToBit1 true ++ 0#2 ++ 0x26#6 ++ 1#1 ++ 0#6 ++ 31#6).getLsbD (k - 5 - 5) := by
        have : ∀ j : Fin 32, 10 ≤ j.val → (0x93407C00#32 : BitVec 32).getLsbD j.val =
            (Arm64.boolToBit1 true ++ 0#2 ++ 0x26#6 ++ 1#1 ++ 0#6 ++ 31#6).getLsbD (j.val - 5 - 5) := by decide
        exact this ⟨k, hk⟩ (by dsimp; omega)
      simp [h5, h10, hc]

private theorem bv32_eq_moveWide (is64 : Bool) (opc : BitVec 2) (base : BitVec 32)
    (hbase : base = (if is64 then 1#1 else 0#1) ++ opc ++ 0x25#6 ++ 0#2 ++ 0#16 ++ 0#5)
    (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (vhw : Arm64.validMoveWideHw is64 hw = true) :
    let hwBits : BitVec 32 := if is64 then BitVec.zeroExtend 32 hw else BitVec.zeroExtend 32 (hw &&& 1#2)
    (sfBit32 is64 ||| (base &&& 0x7FFFFFFF#32) ||| (hwBits <<< 21) ||| (BitVec.zeroExtend 32 imm16 <<< 5) ||| reg5 rd) =
      (Arm64.boolToBit1 is64 ++ opc ++ 0x25#6 ++ hw ++ imm16 ++ rd) := by
  subst hbase
  dsimp only
  have hhw : (if is64 then hw else hw &&& 1#2) = hw := by
    cases is64
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hhw1 : hw.getLsbD 1 = false := by simpa [Arm64.validMoveWideHw] using vhw
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      match j, hj with
      | 0, _ => simp only [BitVec.getLsbD_and, show (1#2 : BitVec 2).getLsbD 0 = true by decide, Bool.and_true]
      | 1, _ => simp only [BitVec.getLsbD_and, hhw1]; rfl
    · rfl
  have hhwBits : (if is64 then BitVec.zeroExtend 32 hw else BitVec.zeroExtend 32 (hw &&& 1#2)) = BitVec.zeroExtend 32 hw := by
    cases is64
    · simp only [Bool.false_eq_true, ↓reduceIte] at hhw ⊢
      rw [hhw]
    · rfl
  rw [hhwBits]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_sfBit32 _ _ hk, getLsbD_mask31 _ _ hk,
    getLsbD_shl_field _ _ _ hk, getLsbD_reg5 _ _ hk, boolToBit1_eq_ite]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(21 ≤ k ∧ k < 21 + 2) by omega, show ¬(5 ≤ k ∧ k < 5 + 16) by omega,
      show k < 31 by omega, show k ≠ 31 by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h21 : k < 21
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h21, show ¬(21 ≤ k ∧ k < 21 + 2) by omega, show 5 ≤ k ∧ k < 5 + 16 by omega,
        show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h23 : k < 23
      · rw [getLsbD_append_right _ _ (k - 5 - 16) (by omega), getLsbD_append_right _ _ (k - 5 - 16) (by omega)]
        simp [h5, h21, h23, show 21 ≤ k ∧ k < 21 + 2 by omega,
          show k < 31 by omega, show k ≠ 31 by omega, show k - 21 = k - 5 - 16 by omega, BitVec.getLsbD_zero]
      · rw [getLsbD_append_left _ _ (k - 5 - 16) (by omega), getLsbD_append_left _ _ (k - 5 - 16) (by omega)]
        by_cases h31 : k < 31
        · simp [h5, h21, h23, h31, show k ≠ 31 by omega]
        · have hk31 : k = 31 := by omega
          subst hk31
          repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
          repeat (first | rw [Bool.or_false] | rw [Bool.false_or])
          repeat rw [getLsbD_append_left _ _ _ (by omega)]
          cases is64 <;> rfl

theorem encMovz_exact (is64 : Bool) (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (vhw : Arm64.validMoveWideHw is64 hw = true) :
    Arm64.encodeInst (.dataProcImm (.movz is64 hw imm16 rd)) = some (encMovz is64 rd imm16 hw) := by
  simp only [Arm64.encodeInst, Arm64.encodeDataProcImm, vhw, ↓reduceIte]
  apply congrArg some
  have hb : (0x52800000#32 : BitVec 32) = ((if is64 then 1#1 else 0#1) ++ 2#2 ++ 0x25#6 ++ 0#2 ++ 0#16 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have h := bv32_eq_moveWide is64 2#2 ((if is64 then 1#1 else 0#1) ++ 2#2 ++ 0x25#6 ++ 0#2 ++ 0#16 ++ 0#5) rfl rd imm16 hw vhw
  dsimp only at h
  rw [← hb] at h
  exact h.symm

theorem encMovk_exact (is64 : Bool) (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (vhw : Arm64.validMoveWideHw is64 hw = true) :
    Arm64.encodeInst (.dataProcImm (.movk is64 hw imm16 rd)) = some (encMovk is64 rd imm16 hw) := by
  simp only [Arm64.encodeInst, Arm64.encodeDataProcImm, vhw, ↓reduceIte]
  apply congrArg some
  have hb : (0x72800000#32 : BitVec 32) = ((if is64 then 1#1 else 0#1) ++ 3#2 ++ 0x25#6 ++ 0#2 ++ 0#16 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have h := bv32_eq_moveWide is64 3#2 ((if is64 then 1#1 else 0#1) ++ 3#2 ++ 0x25#6 ++ 0#2 ++ 0#16 ++ 0#5) rfl rd imm16 hw vhw
  dsimp only at h
  rw [← hb] at h
  exact h.symm

theorem encMovn_exact (is64 : Bool) (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2)
    (vhw : Arm64.validMoveWideHw is64 hw = true) :
    Arm64.encodeInst (.dataProcImm (.movn is64 hw imm16 rd)) = some (encMovn is64 rd imm16 hw) := by
  simp only [Arm64.encodeInst, Arm64.encodeDataProcImm, vhw, ↓reduceIte]
  apply congrArg some
  have hb : (0x12800000#32 : BitVec 32) = ((if is64 then 1#1 else 0#1) ++ 0#2 ++ 0x25#6 ++ 0#2 ++ 0#16 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have h := bv32_eq_moveWide is64 0#2 ((if is64 then 1#1 else 0#1) ++ 0#2 ++ 0x25#6 ++ 0#2 ++ 0#16 ++ 0#5) rfl rd imm16 hw vhw
  dsimp only at h
  rw [← hb] at h
  exact h.symm

private theorem bv32_eq_addSubShift (is64 : Bool) (op s : BitVec 1) (base : BitVec 32)
    (hbase : base = (if is64 then 1#1 else 0#1) ++ op ++ s ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5)
    (rd rn rm : BitVec 5) (imm6 : BitVec 6) :
    (sfBit32 is64 ||| (base &&& 0x7FFFFFFF#32) ||| (reg5 rm <<< 16) ||| (BitVec.zeroExtend 32 imm6 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd) =
      (Arm64.boolToBit1 is64 ++ op ++ s ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_sfBit32 _ _ hk, getLsbD_mask31 _ _ hk,
    getLsbD_shl_field _ _ _ hk, getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk, boolToBit1_eq_ite]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(10 ≤ k ∧ k < 10 + 6) by omega,
      show ¬(5 ≤ k ∧ k < 5 + 5) by omega, show k < 31 by omega, show k ≠ 31 by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(10 ≤ k ∧ k < 10 + 6) by omega,
        show 5 ≤ k ∧ k < 5 + 5 by omega, show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h16 : k < 16
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, h16, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show 10 ≤ k ∧ k < 10 + 6 by omega,
          show k < 31 by omega, show k ≠ 31 by omega,
          show k - 10 = k - 5 - 5 by omega, BitVec.getLsbD_zero]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        by_cases h21 : k < 21
        · rw [getLsbD_append_right _ _ (k - 5 - 5 - 6) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 6) (by omega)]
          simp [h5, h10, h16, h21, show 16 ≤ k ∧ k < 16 + 5 by omega,
            show k < 31 by omega, show k ≠ 31 by omega,
            show k - 16 = k - 5 - 5 - 6 by omega, BitVec.getLsbD_zero]
        · rw [getLsbD_append_left _ _ (k - 5 - 5 - 6) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 6) (by omega)]
          by_cases h31 : k < 31
          · simp [h5, h10, h16, h21, h31, show k ≠ 31 by omega]
          · have hk31 : k = 31 := by omega
            subst hk31
            repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
            repeat (first | rw [Bool.or_false] | rw [Bool.false_or])
            repeat rw [getLsbD_append_left _ _ _ (by omega)]
            cases is64 <;> rfl

theorem encSubReg_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.subShifted is64 rd rn rm .lsl 0#6)) = some (encSubReg is64 rd rn rm) := by
  simp only [Arm64.encodeInst, Arm64.encodeDataProcReg]
  have hcond : (Arm64.ShiftType.lsl == Arm64.ShiftType.ror || (!is64 && (0#6 : BitVec 6).toNat ≥ 32)) = false := by
    cases is64 <;> decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  apply congrArg some
  have hb : (0x4B000000#32 : BitVec 32) =
      ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 0#1 ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have hz : (BitVec.zeroExtend 32 (0#6 : BitVec 6) <<< 10) = 0#32 := by decide
  have h := bv32_eq_addSubShift is64 1#1 0#1
    ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 0#1 ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5)
    rfl rd rn rm 0#6
  rw [← hb, hz, BitVec.or_zero] at h
  exact h.symm

theorem encAddRegShift_exact (is64 : Bool) (rd rn rm : BitVec 5) (imm6 : BitVec 6)
    (hsh : is64 = true ∨ imm6.toNat < 32) :
    ∃ w, encAddRegShift is64 rd rn rm imm6 = some w ∧
      Arm64.encodeInst (.dataProcReg (.addShifted is64 rd rn rm .lsl imm6)) = some w := by
  have hcond1 : (!is64 && decide (imm6.toNat ≥ 32)) = false := by
    cases hsh with
    | inl h64 => simp [h64]
    | inr hlt => simp [show ¬(imm6.toNat ≥ 32) by omega]
  have hcond2 : (Arm64.ShiftType.lsl == Arm64.ShiftType.ror || (!is64 && decide (imm6.toNat ≥ 32))) = false := by
    simp [hcond1]
  refine ⟨sfBit32 is64 ||| 0x0B000000#32 ||| (reg5 rm <<< 16) ||| (BitVec.zeroExtend 32 imm6 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd, ?_, ?_⟩
  · unfold encAddRegShift; simp [hcond1]
  · simp only [Arm64.encodeInst, Arm64.encodeDataProcReg, hcond2, Bool.false_eq_true, ↓reduceIte]
    apply congrArg some
    have hb : (0x0B000000#32 : BitVec 32) =
        ((if is64 then 1#1 else 0#1) ++ 0#1 ++ 0#1 ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32 := by
      cases is64 <;> decide
    have h := bv32_eq_addSubShift is64 0#1 0#1
      ((if is64 then 1#1 else 0#1) ++ 0#1 ++ 0#1 ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5)
      rfl rd rn rm imm6
    rw [← hb] at h
    exact h.symm

private theorem encode_alu_two_src_eq (is64 : Bool) (base : BitVec 32) (opcode : BitVec 6)
    (hbase : base = ((if is64 then 1#1 else 0#1) ++ 0b0011010110#10 ++ 0#5 ++ opcode ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32)
    (rd rn rm : BitVec 5) :
    (sfBit32 is64 ||| base ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd) =
      (Arm64.boolToBit1 is64 ++ 0b0011010110#10 ++ rm ++ opcode ++ rn ++ rd) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_sfBit32 _ _ hk, getLsbD_mask31 _ _ hk,
    getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk, boolToBit1_eq_ite]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(5 ≤ k ∧ k < 5 + 5) by omega,
      show k < 31 by omega, show k ≠ 31 by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show 5 ≤ k ∧ k < 5 + 5 by omega,
        show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h16 : k < 16
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega,
          show k < 31 by omega, show k ≠ 31 by omega]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        by_cases h21 : k < 21
        · rw [getLsbD_append_right _ _ (k - 5 - 5 - 6) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 6) (by omega)]
          simp [h5, h10, h21, show 16 ≤ k ∧ k < 16 + 5 by omega,
            show k < 31 by omega, show k ≠ 31 by omega, show k - 16 = k - 5 - 5 - 6 by omega, BitVec.getLsbD_zero]
        · rw [getLsbD_append_left _ _ (k - 5 - 5 - 6) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 6) (by omega)]
          by_cases h31 : k < 31
          · simp [h5, h10, h21, h31, show k ≠ 31 by omega]
          · have hk31 : k = 31 := by omega
            subst hk31
            repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
            repeat (first | rw [Bool.or_false] | rw [Bool.false_or])
            repeat rw [getLsbD_append_left _ _ _ (by omega)]
            cases is64 <;> rfl

theorem encUdiv_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.udiv is64 rd rn rm)) = some (encUdiv is64 rd rn rm) := by
  apply congrArg some
  exact (encode_alu_two_src_eq is64 0x1AC00800#32 0x02#6 (by cases is64 <;> decide) rd rn rm).symm

theorem encSdiv_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.sdiv is64 rd rn rm)) = some (encSdiv is64 rd rn rm) := by
  apply congrArg some
  exact (encode_alu_two_src_eq is64 0x1AC00C00#32 0x03#6 (by cases is64 <;> decide) rd rn rm).symm

theorem encLslv_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.lslv is64 rd rn rm)) = some (encLslv is64 rd rn rm) := by
  apply congrArg some
  exact (encode_alu_two_src_eq is64 0x1AC02000#32 0x08#6 (by cases is64 <;> decide) rd rn rm).symm

theorem encLsrv_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.lsrv is64 rd rn rm)) = some (encLsrv is64 rd rn rm) := by
  apply congrArg some
  exact (encode_alu_two_src_eq is64 0x1AC02400#32 0x09#6 (by cases is64 <;> decide) rd rn rm).symm

theorem encAsrv_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.asrv is64 rd rn rm)) = some (encAsrv is64 rd rn rm) := by
  apply congrArg some
  exact (encode_alu_two_src_eq is64 0x1AC02800#32 0x0a#6 (by cases is64 <;> decide) rd rn rm).symm

theorem encSubsReg_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.subsShifted is64 rd rn rm .lsl 0#6)) = some (encSubsReg is64 rd rn rm) := by
  simp only [Arm64.encodeInst, Arm64.encodeDataProcReg]
  have hcond : (Arm64.ShiftType.lsl == Arm64.ShiftType.ror || (!is64 && (0#6 : BitVec 6).toNat ≥ 32)) = false := by
    cases is64 <;> decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  apply congrArg some
  have hb : (0x6B000000#32 : BitVec 32) =
      ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 1#1 ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  have hz : (BitVec.zeroExtend 32 (0#6 : BitVec 6) <<< 10) = 0#32 := by decide
  have h := bv32_eq_addSubShift is64 1#1 1#1
    ((if is64 then 1#1 else 0#1) ++ 1#1 ++ 1#1 ++ 0b01011#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5)
    rfl rd rn rm 0#6
  rw [← hb, hz, BitVec.or_zero] at h
  exact h.symm

private theorem encode_logical_eq (is64 : Bool) (base : BitVec 32) (opc : BitVec 2)
    (hbase : base = ((if is64 then 1#1 else 0#1) ++ opc ++ 0b01010#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ 0#5 ++ 0#6 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32)
    (rd rn rm : BitVec 5) :
    (sfBit32 is64 ||| base ||| (reg5 rm <<< 16) ||| (reg5 rn <<< 5) ||| reg5 rd) =
      (Arm64.boolToBit1 is64 ++ opc ++ 0b01010#5 ++ (0#2 : BitVec 2) ++ 0#1 ++ rm ++ 0#6 ++ rn ++ rd) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_sfBit32 _ _ hk, getLsbD_mask31 _ _ hk,
    getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk, boolToBit1_eq_ite]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(5 ≤ k ∧ k < 5 + 5) by omega,
      show k < 31 by omega, show k ≠ 31 by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show 5 ≤ k ∧ k < 5 + 5 by omega,
        show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h16 : k < 16
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega,
          show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        by_cases h21 : k < 21
        · rw [getLsbD_append_right _ _ (k - 5 - 5 - 6) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 6) (by omega)]
          simp [h5, h10, h21, show 16 ≤ k ∧ k < 16 + 5 by omega,
            show k < 31 by omega, show k ≠ 31 by omega, show k - 16 = k - 5 - 5 - 6 by omega, BitVec.getLsbD_zero]
        · rw [getLsbD_append_left _ _ (k - 5 - 5 - 6) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 6) (by omega)]
          by_cases h31 : k < 31
          · simp [h5, h10, h21, h31, show k ≠ 31 by omega]
          · have hk31 : k = 31 := by omega
            subst hk31
            repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
            repeat (first | rw [Bool.or_false] | rw [Bool.false_or])
            repeat rw [getLsbD_append_left _ _ _ (by omega)]
            cases is64 <;> rfl

theorem encAndReg_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.andShifted is64 rd rn rm .lsl 0#6)) = some (encAndReg is64 rd rn rm) := by
  have hcond : (!is64 && decide ((0#6 : BitVec 6).toNat ≥ 32)) = false := by cases is64 <;> decide
  simp only [Arm64.encodeInst, Arm64.encodeDataProcReg, hcond, Bool.false_eq_true, ↓reduceIte, encAndReg]
  apply congrArg some
  exact (encode_logical_eq is64 0x0A000000#32 0#2 (by cases is64 <;> decide) rd rn rm).symm

theorem encOrrReg_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.orrShifted is64 rd rn rm .lsl 0#6)) = some (encOrrReg is64 rd rn rm) := by
  have hcond : (!is64 && decide ((0#6 : BitVec 6).toNat ≥ 32)) = false := by cases is64 <;> decide
  simp only [Arm64.encodeInst, Arm64.encodeDataProcReg, hcond, Bool.false_eq_true, ↓reduceIte, encOrrReg]
  apply congrArg some
  exact (encode_logical_eq is64 0x2A000000#32 1#2 (by cases is64 <;> decide) rd rn rm).symm

theorem encEorReg_exact (is64 : Bool) (rd rn rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.eorShifted is64 rd rn rm .lsl 0#6)) = some (encEorReg is64 rd rn rm) := by
  have hcond : (!is64 && decide ((0#6 : BitVec 6).toNat ≥ 32)) = false := by cases is64 <;> decide
  simp only [Arm64.encodeInst, Arm64.encodeDataProcReg, hcond, Bool.false_eq_true, ↓reduceIte, encEorReg]
  apply congrArg some
  exact (encode_logical_eq is64 0x4A000000#32 2#2 (by cases is64 <;> decide) rd rn rm).symm

theorem encMovReg_exact (is64 : Bool) (rd rm : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.orrShifted is64 rd 31#5 rm .lsl 0#6)) = some (encMovReg is64 rd rm) := by
  have h := encOrrReg_exact is64 rd 31#5 rm
  have heq : encOrrReg is64 rd 31#5 rm = encMovReg is64 rd rm := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hconst : (0x2A000000#32 ||| (reg5 31#5 <<< 5) : BitVec 32) = 0x2A0003E0#32 := by decide
    simp only [encOrrReg, encMovReg]
    rw [← hconst]
    simp [BitVec.getLsbD_or, Bool.or_left_comm, Bool.or_comm]
  rw [← heq]
  exact h

private theorem encode_madd_msub_eq (is64 : Bool) (base : BitVec 32) (o0 : BitVec 1)
    (hbase : base = ((if is64 then 1#1 else 0#1) ++ 0b0011011#7 ++ 0#3 ++ 0#5 ++ o0 ++ 0#5 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32)
    (rd rn rm ra : BitVec 5) :
    (sfBit32 is64 ||| base ||| (reg5 rm <<< 16) ||| (reg5 ra <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rd) =
      (Arm64.boolToBit1 is64 ++ 0b0011011#7 ++ 0#3 ++ rm ++ o0 ++ ra ++ rn ++ rd) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_sfBit32 _ _ hk, getLsbD_mask31 _ _ hk,
    getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk, boolToBit1_eq_ite]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(10 ≤ k ∧ k < 10 + 5) by omega,
      show ¬(5 ≤ k ∧ k < 5 + 5) by omega, show k < 31 by omega, show k ≠ 31 by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(10 ≤ k ∧ k < 10 + 5) by omega,
        show 5 ≤ k ∧ k < 5 + 5 by omega, show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h15 : k < 15
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, h15, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show 10 ≤ k ∧ k < 10 + 5 by omega,
          show k < 31 by omega, show k ≠ 31 by omega,
          show k - 10 = k - 5 - 5 by omega, BitVec.getLsbD_zero]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        by_cases h16 : k < 16
        · rw [getLsbD_append_right _ _ (k - 5 - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 5) (by omega)]
          simp [h5, h10, h15, show ¬(16 ≤ k ∧ k < 16 + 5) by omega,
            show k < 31 by omega, show k ≠ 31 by omega]
        · rw [getLsbD_append_left _ _ (k - 5 - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 5) (by omega)]
          by_cases h21 : k < 21
          · rw [getLsbD_append_right _ _ (k - 5 - 5 - 5 - 1) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 5 - 1) (by omega)]
            simp [h5, h10, h15, h21, show 16 ≤ k ∧ k < 16 + 5 by omega,
              show k < 31 by omega, show k ≠ 31 by omega,
              show k - 16 = k - 5 - 5 - 5 - 1 by omega, BitVec.getLsbD_zero]
          · rw [getLsbD_append_left _ _ (k - 5 - 5 - 5 - 1) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 5 - 1) (by omega)]
            by_cases h31 : k < 31
            · simp [h5, h10, h15, h21, h31, show k ≠ 31 by omega]
            · have hk31 : k = 31 := by omega
              subst hk31
              repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
              repeat (first | rw [Bool.or_false] | rw [Bool.false_or])
              repeat rw [getLsbD_append_left _ _ _ (by omega)]
              cases is64 <;> rfl

theorem encMadd_exact (is64 : Bool) (rd rn rm ra : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.madd is64 rd rn rm ra)) = some (encMadd is64 rd rn rm ra) := by
  apply congrArg some
  exact (encode_madd_msub_eq is64 0x1B000000#32 0#1 (by cases is64 <;> decide) rd rn rm ra).symm

theorem encMsub_exact (is64 : Bool) (rd rn rm ra : BitVec 5) :
    Arm64.encodeInst (.dataProcReg (.msub is64 rd rn rm ra)) = some (encMsub is64 rd rn rm ra) := by
  apply congrArg some
  exact (encode_madd_msub_eq is64 0x1B008000#32 1#1 (by cases is64 <;> decide) rd rn rm ra).symm

theorem encCsinc_exact (is64 : Bool) (rd rn rm : BitVec 5) (cond : Arm64.Cond) :
    Arm64.encodeInst (.dataProcReg (.csinc is64 rd rn rm cond)) = some (encCsinc is64 rd rn rm cond.toBits) := by
  change some ((if is64 then 1#1 else 0#1) ++ 0#1 ++ 0b011010100#9 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ rd) =
    some (encCsinc is64 rd rn rm cond.toBits)
  apply congrArg some
  have hb : (0x1A800400#32 : BitVec 32) =
      ((if is64 then 1#1 else 0#1) ++ 0#1 ++ 0b011010100#9 ++ 0#5 ++ 0#4 ++ 1#2 ++ 0#5 ++ 0#5) &&& 0x7FFFFFFF#32 := by
    cases is64 <;> decide
  simp only [encCsinc]
  rw [hb]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_sfBit32 _ _ hk, getLsbD_mask31 _ _ hk,
    getLsbD_shl_field _ _ _ hk, getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(12 ≤ k ∧ k < 12 + 4) by omega,
      show ¬(5 ≤ k ∧ k < 5 + 5) by omega, show k < 31 by omega, show k ≠ 31 by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(12 ≤ k ∧ k < 12 + 4) by omega,
        show 5 ≤ k ∧ k < 5 + 5 by omega, show k < 31 by omega, show k ≠ 31 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h12 : k < 12
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show ¬(12 ≤ k ∧ k < 12 + 4) by omega,
          show k < 31 by omega, show k ≠ 31 by omega]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        by_cases h16 : k < 16
        · rw [getLsbD_append_right _ _ (k - 5 - 5 - 2) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 2) (by omega)]
          simp [h5, h10, h16, show ¬(16 ≤ k ∧ k < 16 + 5) by omega, show 12 ≤ k ∧ k < 12 + 4 by omega,
            show k < 31 by omega, show k ≠ 31 by omega,
            show k - 12 = k - 5 - 5 - 2 by omega, BitVec.getLsbD_zero]
        · rw [getLsbD_append_left _ _ (k - 5 - 5 - 2) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 2) (by omega)]
          by_cases h21 : k < 21
          · rw [getLsbD_append_right _ _ (k - 5 - 5 - 2 - 4) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 2 - 4) (by omega)]
            simp [h5, h10, h16, h21, show 16 ≤ k ∧ k < 16 + 5 by omega,
              show k < 31 by omega, show k ≠ 31 by omega,
              show k - 16 = k - 5 - 5 - 2 - 4 by omega, BitVec.getLsbD_zero]
          · rw [getLsbD_append_left _ _ (k - 5 - 5 - 2 - 4) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 2 - 4) (by omega)]
            by_cases h31 : k < 31
            · simp [h5, h10, h16, h21, h31, show k ≠ 31 by omega]
            · have hk31 : k = 31 := by omega
              subst hk31
              repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left rfl])
              repeat (first | rw [Bool.or_false] | rw [Bool.false_or])
              repeat rw [getLsbD_append_left _ _ _ (by omega)]
              cases is64 <;> rfl

theorem encCset_exact (is64 : Bool) (rd : BitVec 5) (cond : Arm64.Cond) :
    Arm64.encodeInst (.dataProcReg (.csinc is64 rd 31#5 31#5 (Arm64.Cond.fromBits (cond.toBits ^^^ 1#4)))) =
      some (encCset is64 rd cond.toBits) := by
  have hrt : (Arm64.Cond.fromBits (cond.toBits ^^^ 1#4)).toBits = cond.toBits ^^^ 1#4 := by
    cases cond <;> decide
  have h := encCsinc_exact is64 rd 31#5 31#5 (Arm64.Cond.fromBits (cond.toBits ^^^ 1#4))
  rw [hrt] at h
  exact h

private theorem encode_ldst_uimm_eq (base : BitVec 32) (sz : Arm64.AccessSize) (opc : BitVec 2)
    (hbase : base = sz.toBits ++ 0b111001#6 ++ opc ++ 0#12 ++ 0#5 ++ 0#5)
    (rt rn : BitVec 5) (imm12 : BitVec 12) :
    (base ||| (BitVec.zeroExtend 32 imm12 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt) =
      (sz.toBits ++ 0b111001#6 ++ opc ++ imm12 ++ rn ++ rt) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_shl_field _ _ _ hk, getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(10 ≤ k ∧ k < 10 + 12) by omega, show ¬(5 ≤ k ∧ k < 5 + 5) by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(10 ≤ k ∧ k < 10 + 12) by omega, show 5 ≤ k ∧ k < 5 + 5 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h22 : k < 22
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, h22, show 10 ≤ k ∧ k < 10 + 12 by omega,
          show k - 10 = k - 5 - 5 by omega, BitVec.getLsbD_zero]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, h22]

theorem encLdrUimm_exact (is64 : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.loadStore (.ldstReg true false false (if is64 then .x64 else .w32) rt rn (.uimm imm12))) =
      some (encLdrUimm is64 rt rn imm12) := by
  cases is64
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0xB9400000#32 .w32 1#2 (by decide) rt rn imm12).symm
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0xF9400000#32 .x64 1#2 (by decide) rt rn imm12).symm

theorem encStrUimm_exact (is64 : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.loadStore (.ldstReg false false false (if is64 then .x64 else .w32) rt rn (.uimm imm12))) =
      some (encStrUimm is64 rt rn imm12) := by
  cases is64
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0xB9000000#32 .w32 0#2 (by decide) rt rn imm12).symm
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0xF9000000#32 .x64 0#2 (by decide) rt rn imm12).symm

theorem encLdrbUimm_exact (signed : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.loadStore (.ldstReg true signed false .b8 rt rn (.uimm imm12))) =
      some (encLdrbUimm signed rt rn imm12) := by
  cases signed
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0x39400000#32 .b8 1#2 (by decide) rt rn imm12).symm
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0x39C00000#32 .b8 3#2 (by decide) rt rn imm12).symm

theorem encStrbUimm_exact (rt rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.loadStore (.ldstReg false false false .b8 rt rn (.uimm imm12))) =
      some (encStrbUimm rt rn imm12) := by
  apply congrArg some
  exact (encode_ldst_uimm_eq 0x39000000#32 .b8 0#2 (by decide) rt rn imm12).symm

theorem encLdrhUimm_exact (signed : Bool) (rt rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.loadStore (.ldstReg true signed false .h16 rt rn (.uimm imm12))) =
      some (encLdrhUimm signed rt rn imm12) := by
  cases signed
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0x79400000#32 .h16 1#2 (by decide) rt rn imm12).symm
  · apply congrArg some
    exact (encode_ldst_uimm_eq 0x79C00000#32 .h16 3#2 (by decide) rt rn imm12).symm

theorem encStrhUimm_exact (rt rn : BitVec 5) (imm12 : BitVec 12) :
    Arm64.encodeInst (.loadStore (.ldstReg false false false .h16 rt rn (.uimm imm12))) =
      some (encStrhUimm rt rn imm12) := by
  apply congrArg some
  exact (encode_ldst_uimm_eq 0x79000000#32 .h16 0#2 (by decide) rt rn imm12).symm

private theorem encode_pair_64_eq (base : BitVec 32) (mBits : BitVec 2) (lBit : BitVec 1)
    (hbase : base = Arm64.PairWidth.x64.toOpc ++ 0b10100#5 ++ mBits ++ lBit ++ 0#7 ++ 0#5 ++ 0#5 ++ 0#5)
    (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    (base ||| (BitVec.zeroExtend 32 imm7 <<< 15) ||| (reg5 rt2 <<< 10) ||| (reg5 rn <<< 5) ||| reg5 rt) =
      (Arm64.PairWidth.x64.toOpc ++ 0b10100#5 ++ mBits ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_shl_field _ _ _ hk, getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(15 ≤ k ∧ k < 15 + 7) by omega, show ¬(10 ≤ k ∧ k < 10 + 5) by omega,
      show ¬(5 ≤ k ∧ k < 5 + 5) by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show ¬(15 ≤ k ∧ k < 15 + 7) by omega, show ¬(10 ≤ k ∧ k < 10 + 5) by omega,
        show 5 ≤ k ∧ k < 5 + 5 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      by_cases h15 : k < 15
      · rw [getLsbD_append_right _ _ (k - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5) (by omega)]
        simp [h5, h10, h15, show ¬(15 ≤ k ∧ k < 15 + 7) by omega, show 10 ≤ k ∧ k < 10 + 5 by omega,
          show k - 10 = k - 5 - 5 by omega, BitVec.getLsbD_zero]
      · rw [getLsbD_append_left _ _ (k - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5) (by omega)]
        by_cases h22 : k < 22
        · rw [getLsbD_append_right _ _ (k - 5 - 5 - 5) (by omega), getLsbD_append_right _ _ (k - 5 - 5 - 5) (by omega)]
          simp [h5, h10, h15, h22, show 15 ≤ k ∧ k < 15 + 7 by omega,
            show k - 15 = k - 5 - 5 - 5 by omega, BitVec.getLsbD_zero]
        · rw [getLsbD_append_left _ _ (k - 5 - 5 - 5) (by omega), getLsbD_append_left _ _ (k - 5 - 5 - 5) (by omega)]
          simp [h5, h10, h15, h22]

theorem encStpPre64_exact (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    Arm64.encodeInst (.loadStore (.stp .x64 rt rt2 rn (.preIndex imm7))) =
      some (encStpPre64 rt rt2 rn imm7) := by
  apply congrArg some
  exact (encode_pair_64_eq 0xA9800000#32 3#2 0#1 (by decide) rt rt2 rn imm7).symm

theorem encStpOff64_exact (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    Arm64.encodeInst (.loadStore (.stp .x64 rt rt2 rn (.signedOffset imm7))) =
      some (encStpOff64 rt rt2 rn imm7) := by
  apply congrArg some
  exact (encode_pair_64_eq 0xA9000000#32 2#2 0#1 (by decide) rt rt2 rn imm7).symm

theorem encLdpOff64_exact (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    Arm64.encodeInst (.loadStore (.ldp .x64 rt rt2 rn (.signedOffset imm7))) =
      some (encLdpOff64 rt rt2 rn imm7) := by
  apply congrArg some
  exact (encode_pair_64_eq 0xA9400000#32 2#2 1#1 (by decide) rt rt2 rn imm7).symm

theorem encLdpPost64_exact (rt rt2 rn : BitVec 5) (imm7 : BitVec 7) :
    Arm64.encodeInst (.loadStore (.ldp .x64 rt rt2 rn (.postIndex imm7))) =
      some (encLdpPost64 rt rt2 rn imm7) := by
  apply congrArg some
  exact (encode_pair_64_eq 0xA8C00000#32 1#2 1#1 (by decide) rt rt2 rn imm7).symm

def elfPageSize : Nat := 4096
def maxElfBytes : Nat := 131072
def pfX : BitVec 32 := 1#32
def pfW : BitVec 32 := 2#32
def pfR : BitVec 32 := 4#32
def ptLoad : BitVec 32 := 1#32

structure ElfPhdr where
  pType : BitVec 32
  pFlags : BitVec 32
  pOffset : Nat
  pVaddr : Nat
  pFilesz : Nat
  pMemsz : Nat
  pAlign : Nat
deriving DecidableEq, Repr

structure Elf64ImageSpec where
  eMachine : Nat
  eEntry : Nat
  baseVaddr : Nat
  phdrs : List ElfPhdr
  entryInsn : BitVec 32
deriving DecidableEq, Repr

def alignUp4k (v : Nat) : Nat :=
  ((v + 4095) / 4096) * 4096

def rangesDisjointNat (aStart aLen bStart bLen : Nat) : Bool :=
  if aLen == 0 || bLen == 0 then true
  else decide (aStart + aLen ≤ bStart ∨ bStart + bLen ≤ aStart)

def phdrWxSafe (p : ElfPhdr) : Bool :=
  if p.pType == ptLoad then
    ((p.pFlags &&& (pfW ||| pfX)) != (pfW ||| pfX)) &&
    decide (p.pAlign ≥ elfPageSize) &&
    decide (p.pVaddr % elfPageSize == 0) &&
    decide (p.pOffset % elfPageSize == 0) &&
    decide (p.pFilesz ≤ p.pMemsz)
  else
    true

def phdrsPairwiseDisjoint : List ElfPhdr → Bool
  | [] => true
  | p :: rest =>
    rest.all (fun q =>
      rangesDisjointNat p.pVaddr p.pMemsz q.pVaddr q.pMemsz &&
      rangesDisjointNat p.pOffset p.pFilesz q.pOffset q.pFilesz) &&
    phdrsPairwiseDisjoint rest

def emitElf64WxSpec (rodataLen codeWords dataLen bssSize entryWordOff baseVaddr : Nat)
    (entryInsn : BitVec 32) : Option Elf64ImageSpec :=
  if codeWords == 0 then none
  else if baseVaddr % elfPageSize ≠ 0 then none
  else if entryWordOff ≥ codeWords || entryInsn != a64BtiC then none
  else
    let roFilesz := 512 + rodataLen
    let textOff := alignUp4k roFilesz
    let textFilesz := codeWords * 4
    let dataOff := alignUp4k (textOff + textFilesz)
    let rwMemsz := max elfPageSize (dataLen + bssSize)
    if dataOff + dataLen > maxElfBytes then none
    else
      let roPh : ElfPhdr := {
        pType := ptLoad, pFlags := pfR, pOffset := 0, pVaddr := baseVaddr,
        pFilesz := roFilesz, pMemsz := roFilesz, pAlign := elfPageSize
      }
      let rxPh : ElfPhdr := {
        pType := ptLoad, pFlags := pfR ||| pfX, pOffset := textOff, pVaddr := baseVaddr + textOff,
        pFilesz := textFilesz, pMemsz := textFilesz, pAlign := elfPageSize
      }
      let rwPh : ElfPhdr := {
        pType := ptLoad, pFlags := pfR ||| pfW, pOffset := dataOff, pVaddr := baseVaddr + dataOff,
        pFilesz := dataLen, pMemsz := rwMemsz, pAlign := elfPageSize
      }
      some {
        eMachine := 183
        eEntry := baseVaddr + textOff + entryWordOff * 4
        baseVaddr := baseVaddr
        phdrs := [roPh, rxPh, rwPh]
        entryInsn := entryInsn
      }

def validateElf64WxSpec (img : Elf64ImageSpec) : Bool :=
  decide (img.eMachine = 183) &&
  img.phdrs.all phdrWxSafe &&
  phdrsPairwiseDisjoint img.phdrs &&
  img.phdrs.any (fun p =>
    p.pType == ptLoad &&
    ((p.pFlags &&& pfX) != 0#32) &&
    ((p.pFlags &&& pfW) == 0#32) &&
    decide (p.pVaddr ≤ img.eEntry ∧ img.eEntry + 4 ≤ p.pVaddr + p.pFilesz)) &&
  (img.entryInsn == a64BtiC)

theorem alignUp4k_spec (v : Nat) :
    alignUp4k v % 4096 = 0 ∧ v ≤ alignUp4k v := by
  unfold alignUp4k
  constructor
  · omega
  · omega

theorem emitElf64WxSpec_valid (rodataLen codeWords dataLen bssSize entryWordOff baseVaddr : Nat)
    (entryInsn : BitVec 32) (img : Elf64ImageSpec)
    (h : emitElf64WxSpec rodataLen codeWords dataLen bssSize entryWordOff baseVaddr entryInsn = some img) :
    validateElf64WxSpec img = true ∧
    img.entryInsn = a64BtiC ∧
    (∀ p ∈ img.phdrs, (p.pFlags &&& (pfW ||| pfX)) ≠ (pfW ||| pfX) ∧
      p.pVaddr % elfPageSize = 0 ∧ p.pOffset % elfPageSize = 0) := by
  unfold emitElf64WxSpec at h
  by_cases hcw : codeWords = 0
  · simp [hcw] at h
  · have hcwB : (codeWords == 0) = false := by simp [hcw]
    simp only [hcwB, Bool.false_eq_true, ↓reduceIte] at h
    by_cases halign : baseVaddr % elfPageSize ≠ 0
    · simp [halign] at h
    · simp only [halign, ↓reduceIte] at h
      have hba : baseVaddr % 4096 = 0 := by
        unfold elfPageSize at halign; omega
      by_cases hent : (entryWordOff ≥ codeWords || entryInsn != a64BtiC) = true
      · simp [hent] at h
      · simp only [hent, Bool.false_eq_true, ↓reduceIte] at h
        have hent' : entryWordOff < codeWords ∧ entryInsn = a64BtiC := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hent
          exact ⟨by omega, Classical.not_not.mp hent.2⟩
        split at h
        · cases h
        · rename_i hmax
          cases h
          have ha1 := alignUp4k_spec (512 + rodataLen)
          have ha2 := alignUp4k_spec (alignUp4k (512 + rodataLen) + codeWords * 4)
          let roPh : ElfPhdr := {
            pType := ptLoad, pFlags := pfR, pOffset := 0, pVaddr := baseVaddr,
            pFilesz := 512 + rodataLen, pMemsz := 512 + rodataLen, pAlign := elfPageSize
          }
          let rxPh : ElfPhdr := {
            pType := ptLoad, pFlags := pfR ||| pfX, pOffset := alignUp4k (512 + rodataLen),
            pVaddr := baseVaddr + alignUp4k (512 + rodataLen),
            pFilesz := codeWords * 4, pMemsz := codeWords * 4, pAlign := elfPageSize
          }
          let rwPh : ElfPhdr := {
            pType := ptLoad, pFlags := pfR ||| pfW,
            pOffset := alignUp4k (alignUp4k (512 + rodataLen) + codeWords * 4),
            pVaddr := baseVaddr + alignUp4k (alignUp4k (512 + rodataLen) + codeWords * 4),
            pFilesz := dataLen, pMemsz := max elfPageSize (dataLen + bssSize),
            pAlign := elfPageSize
          }
          have hdisj_lem : ∀ a1 aLen b1 bLen, a1 + aLen ≤ b1 → rangesDisjointNat a1 aLen b1 bLen = true := by
            intro a1 aLen b1 bLen hle
            unfold rangesDisjointNat
            split <;> simp [hle]
          have hdisj : phdrsPairwiseDisjoint [roPh, rxPh, rwPh] = true := by
            simp only [phdrsPairwiseDisjoint, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · exact ⟨hdisj_lem _ _ _ _ (by dsimp only [roPh, rxPh]; omega),
                hdisj_lem _ _ _ _ (by dsimp only [roPh, rxPh]; omega)⟩
            · exact ⟨hdisj_lem _ _ _ _ (by dsimp only [roPh, rwPh]; omega),
                hdisj_lem _ _ _ _ (by dsimp only [roPh, rwPh]; omega)⟩
            · exact ⟨hdisj_lem _ _ _ _ (by dsimp only [rxPh, rwPh]; omega),
                hdisj_lem _ _ _ _ (by dsimp only [rxPh, rwPh]; omega)⟩
          have hsafe : List.all [roPh, rxPh, rwPh] phdrWxSafe = true := by
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
            refine ⟨?_, ?_, ?_⟩
            · unfold phdrWxSafe; simp [roPh, ptLoad, pfR, pfW, pfX, elfPageSize, hba]
            · unfold phdrWxSafe; simp [rxPh, ptLoad, pfR, pfW, pfX, elfPageSize, ha1.1, Nat.add_mod, hba]
            · unfold phdrWxSafe; simp [rwPh, ptLoad, pfR, pfW, pfX, elfPageSize, ha2.1, Nat.add_mod, hba]
              exact decide_eq_true (Nat.le_trans (Nat.le_add_right dataLen bssSize) (Nat.le_max_right elfPageSize (dataLen + bssSize)))
          refine ⟨?_, hent'.2, ?_⟩
          · unfold validateElf64WxSpec
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            refine ⟨⟨⟨⟨trivial, hsafe⟩, hdisj⟩, ?_⟩, hent'.2⟩
            simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
            right; left
            simp [ptLoad, pfR, pfX, pfW]
            omega
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · refine ⟨?_, hba, by simp [elfPageSize]⟩
              dsimp only [roPh, pfR, pfW, pfX]; decide
            · refine ⟨?_, ?_, ?_⟩
              · dsimp only [rxPh, pfR, pfW, pfX]; decide
              · dsimp only [rxPh, elfPageSize]; omega
              · dsimp only [rxPh, elfPageSize]; exact ha1.1
            · refine ⟨?_, ?_, ?_⟩
              · dsimp only [rwPh, pfR, pfW, pfX]; decide
              · dsimp only [rwPh, elfPageSize]; omega
              · dsimp only [rwPh, elfPageSize]; exact ha2.1

theorem validateElf64WxSpec_rejects_rwx (img : Elf64ImageSpec) (p : ElfPhdr)
    (hp : p ∈ img.phdrs) (htype : p.pType = ptLoad)
    (hrwx : (p.pFlags &&& (pfW ||| pfX)) = (pfW ||| pfX)) :
    validateElf64WxSpec img = false := by
  unfold validateElf64WxSpec
  have hnot : img.phdrs.all phdrWxSafe = false := by
    by_cases hall : img.phdrs.all phdrWxSafe = true
    · have hps := List.all_eq_true.mp hall p hp
      unfold phdrWxSafe at hps
      simp [htype, hrwx] at hps
    · exact Bool.eq_false_iff.mpr hall
  simp [hnot]

theorem emitElf64WxSpec_rejects_missing_bti (rodataLen codeWords dataLen bssSize entryWordOff baseVaddr : Nat)
    (entryInsn : BitVec 32) (hno : entryInsn ≠ a64BtiC) :
    emitElf64WxSpec rodataLen codeWords dataLen bssSize entryWordOff baseVaddr entryInsn = none := by
  unfold emitElf64WxSpec
  split
  · rfl
  · split
    · rfl
    · have hb : (entryWordOff ≥ codeWords || entryInsn != a64BtiC) = true := by
        simp [hno]
      simp [hb]

theorem validateElf64WxSpec_rejects_non_bti_entry (img : Elf64ImageSpec)
    (hno : img.entryInsn ≠ a64BtiC) :
    validateElf64WxSpec img = false := by
  unfold validateElf64WxSpec
  simp [hno]

theorem validateElf64WxSpec_rejects_unaligned_segment (img : Elf64ImageSpec) (p : ElfPhdr)
    (hp : p ∈ img.phdrs) (htype : p.pType = ptLoad) (hun : p.pVaddr % elfPageSize ≠ 0) :
    validateElf64WxSpec img = false := by
  unfold validateElf64WxSpec
  have hnot : img.phdrs.all phdrWxSafe = false := by
    by_cases hall : img.phdrs.all phdrWxSafe = true
    · have hps := List.all_eq_true.mp hall p hp
      unfold phdrWxSafe at hps
      simp [htype, hun] at hps
    · exact Bool.eq_false_iff.mpr hall
  simp [hnot]

inductive IrAluOp where
  | addWrap
  | subWrap
  | mulWrap
  | shlWrap
  | shrWrap (isSigned : Bool)
  | bitAnd
  | bitOr
  | bitXor
  | div (isSigned : Bool)
  | rem (isSigned : Bool)
  deriving DecidableEq, Repr

def evalIrAlu32 (op : IrAluOp) (a b : BitVec 32) : BitVec 32 :=
  match op with
  | .addWrap => irAddWrap32 a b
  | .subWrap => irSubWrap32 a b
  | .mulWrap => irMulWrap32 a b
  | .shlWrap => irShlWrap32 a b
  | .shrWrap isSigned => irShrWrap32 isSigned a b
  | .bitAnd => a &&& b
  | .bitOr => a ||| b
  | .bitXor => a ^^^ b
  | .div true => Arm64.sdiv32 a b
  | .div false => Arm64.udiv32 a b
  | .rem true => a - Arm64.sdiv32 a b * b
  | .rem false => a - Arm64.udiv32 a b * b

def evalA64Alu32 (op : IrAluOp) (rd rn rm : BitVec 5) (s : Arm64.ArchState) :
    Except Arm64.Fault Arm64.ArchState :=
  match op with
  | .addWrap => Arm64.execDataProcReg (.addShifted false rd rn rm .lsl 0#6) s
  | .subWrap => Arm64.execDataProcReg (.subShifted false rd rn rm .lsl 0#6) s
  | .mulWrap => Arm64.execDataProcReg (.madd false rd rn rm 31#5) s
  | .shlWrap => Arm64.execDataProcReg (.lslv false rd rn rm) s
  | .shrWrap true => Arm64.execDataProcReg (.asrv false rd rn rm) s
  | .shrWrap false => Arm64.execDataProcReg (.lsrv false rd rn rm) s
  | .bitAnd => Arm64.execDataProcReg (.andShifted false rd rn rm .lsl 0#6) s
  | .bitOr => Arm64.execDataProcReg (.orrShifted false rd rn rm .lsl 0#6) s
  | .bitXor => Arm64.execDataProcReg (.eorShifted false rd rn rm .lsl 0#6) s
  | .div true => Arm64.execDataProcReg (.sdiv false rd rn rm) s
  | .div false => Arm64.execDataProcReg (.udiv false rd rn rm) s
  | .rem true =>
    match Arm64.execDataProcReg (.sdiv false 0#5 rn rm) s with
    | Except.ok s1 => Arm64.execDataProcReg (.msub false rd 0#5 rm rn) s1
    | Except.error f => Except.error f
  | .rem false =>
    match Arm64.execDataProcReg (.udiv false 0#5 rn rm) s with
    | Except.ok s1 => Arm64.execDataProcReg (.msub false rd 0#5 rm rn) s1
    | Except.error f => Except.error f

private theorem addWithCarry32_add (x y : BitVec 32) :
    (Arm64.addWithCarry32 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [Arm64.addWithCarry32, BitVec.toNat_add]

private theorem addWithCarry32_sub (x y : BitVec 32) :
    (Arm64.addWithCarry32 x (~~~y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  have hnot : (~~~y).toNat = 2 ^ 32 - 1 - y.toNat := BitVec.toNat_not
  have hsub : (x - y).toNat = (x.toNat + (2 ^ 32 - y.toNat)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
  simp only [Arm64.addWithCarry32, BitVec.toNat_ofNat, ite_true, hnot, hsub]
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have h1 : x.toNat + (2 ^ 32 - 1 - y.toNat) + 1 = x.toNat + (2 ^ 32 - y.toNat) := by omega
  rw [h1]

private theorem shiftLeft_mod32_eq_and1f (a b : BitVec 32) :
    a <<< (b.toNat % 32) = a <<< (b &&& 0x1F#32).toNat := by
  rw [show (b &&& 0x1F#32).toNat = b.toNat % 32 from shiftMask32_toNat b]

private theorem mod32_eq_and31 (b : BitVec 32) :
    b.toNat % 32 = b.toNat &&& 31 := by
  have h := shiftMask32_toNat b
  unfold int32ShiftMask at h
  rw [BitVec.toNat_and] at h
  exact h.symm

private theorem readGpr32_writeGpr32_same (s : Arm64.ArchState) (rd : BitVec 5) (v : BitVec 32)
    (hrd : rd.toNat < 31) :
    Arm64.readGpr32 (Arm64.writeGpr32 s rd v) rd = v := by
  simp [Arm64.readGpr32, Arm64.readGpr64, Arm64.writeGpr32, Arm64.writeGpr64, hrd]

private theorem readGpr64_writeGpr32_ne (s : Arm64.ArchState) (rd r : BitVec 5) (v : BitVec 32)
    (hrd : rd.toNat < 31) (hne : r ≠ rd) :
    Arm64.readGpr64 (Arm64.writeGpr32 s rd v) r = Arm64.readGpr64 s r := by
  have hrn : r.toNat ≠ rd.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq)
  simp [Arm64.readGpr64, Arm64.writeGpr32, Arm64.writeGpr64, hrd, hrn]

theorem lower_alu32_preserves_dex_semantics (op : IrAluOp) (rd rn rm : BitVec 5)
    (s : Arm64.ArchState) (hrd : rd ≠ 31#5)
    (hrem_regs : (op = .rem true ∨ op = .rem false) → rn ≠ 0#5 ∧ rm ≠ 0#5) :
    let a := Arm64.readGpr32 s rn
    let b := Arm64.readGpr32 s rm
    ∃ s', evalA64Alu32 op rd rn rm s = Except.ok s' ∧
      Arm64.readGpr32 s' rd = evalIrAlu32 op a b ∧
      (∀ r : BitVec 5, r ≠ rd → ((op ≠ .rem true ∧ op ≠ .rem false) ∨ r ≠ 0#5) →
        Arm64.readGpr64 s' r = Arm64.readGpr64 s r) := by
  have hrdLt : rd.toNat < 31 := by
    have hlt := rd.isLt
    have hne : rd.toNat ≠ 31 := fun heq => hrd (BitVec.eq_of_toNat_eq heq)
    omega
  cases op with
  | addWrap =>
    refine ⟨Arm64.writeGpr32 s rd (Arm64.addWithCarry32 (Arm64.readGpr32 s rn) (Arm64.ShiftType.shift32 .lsl (Arm64.readGpr32 s rm) ((0#6 : BitVec 6).toNat % 32)) false).1, rfl, ?_, ?_⟩
    · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
      simp [Arm64.ShiftType.shift32, addWithCarry32_add, evalIrAlu32, irAddWrap32]
    · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | subWrap =>
    refine ⟨Arm64.writeGpr32 s rd (Arm64.addWithCarry32 (Arm64.readGpr32 s rn) (~~~(Arm64.ShiftType.shift32 .lsl (Arm64.readGpr32 s rm) ((0#6 : BitVec 6).toNat % 32))) true).1, rfl, ?_, ?_⟩
    · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
      simp [Arm64.ShiftType.shift32, addWithCarry32_sub, evalIrAlu32, irSubWrap32]
    · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | mulWrap =>
    have hxzr : Arm64.readGpr32 s 31#5 = 0#32 := by simp [Arm64.readGpr32, Arm64.readGpr64]
    refine ⟨Arm64.writeGpr32 s rd (Arm64.readGpr32 s 31#5 + Arm64.readGpr32 s rn * Arm64.readGpr32 s rm), rfl, ?_, ?_⟩
    · rw [readGpr32_writeGpr32_same _ _ _ hrdLt, hxzr]
      simp [evalIrAlu32, irMulWrap32]
    · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | shlWrap =>
    refine ⟨Arm64.writeGpr32 s rd (Arm64.readGpr32 s rn <<< ((Arm64.readGpr32 s rm).toNat % 32)), rfl, ?_, ?_⟩
    · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
      simp [evalIrAlu32, irShlWrap32, int32ShiftMask, mod32_eq_and31]
    · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | shrWrap isSigned =>
    cases isSigned
    · refine ⟨Arm64.writeGpr32 s rd (Arm64.readGpr32 s rn >>> ((Arm64.readGpr32 s rm).toNat % 32)), rfl, ?_, ?_⟩
      · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
        simp [evalIrAlu32, irShrWrap32, castWrapU32ToI32, castWrapI32ToU32, int32ShiftMask, mod32_eq_and31]
      · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
    · refine ⟨Arm64.writeGpr32 s rd ((Arm64.readGpr32 s rn).sshiftRight ((Arm64.readGpr32 s rm).toNat % 32)), rfl, ?_, ?_⟩
      · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
        simp [evalIrAlu32, irShrWrap32, int32ShiftMask, mod32_eq_and31]
      · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | bitAnd =>
    refine ⟨Arm64.writeGpr32 s rd (Arm64.readGpr32 s rn &&& Arm64.ShiftType.shift32 .lsl (Arm64.readGpr32 s rm) ((0#6 : BitVec 6).toNat % 32)), rfl, ?_, ?_⟩
    · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
      simp [Arm64.ShiftType.shift32, evalIrAlu32]
    · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | bitOr =>
    refine ⟨Arm64.writeGpr32 s rd (Arm64.readGpr32 s rn ||| Arm64.ShiftType.shift32 .lsl (Arm64.readGpr32 s rm) ((0#6 : BitVec 6).toNat % 32)), rfl, ?_, ?_⟩
    · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
      simp [Arm64.ShiftType.shift32, evalIrAlu32]
    · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | bitXor =>
    refine ⟨Arm64.writeGpr32 s rd (Arm64.readGpr32 s rn ^^^ Arm64.ShiftType.shift32 .lsl (Arm64.readGpr32 s rm) ((0#6 : BitVec 6).toNat % 32)), rfl, ?_, ?_⟩
    · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
      simp [Arm64.ShiftType.shift32, evalIrAlu32]
    · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | div isSigned =>
    cases isSigned
    · refine ⟨Arm64.writeGpr32 s rd (Arm64.udiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm)), rfl, ?_, ?_⟩
      · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]; rfl
      · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
    · refine ⟨Arm64.writeGpr32 s rd (Arm64.sdiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm)), rfl, ?_, ?_⟩
      · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]; rfl
      · intro r hr _; exact readGpr64_writeGpr32_ne s rd r _ hrdLt hr
  | rem isSigned =>
    have hreg := hrem_regs (by cases isSigned <;> simp)
    have hrn0 : rn.toNat ≠ 0 := fun h => hreg.1 (BitVec.eq_of_toNat_eq h)
    have hrm0 : rm.toNat ≠ 0 := fun h => hreg.2 (BitVec.eq_of_toNat_eq h)
    have h0nz : (0#5 : BitVec 5) ≠ 31#5 := by decide
    have h0lt : (0#5 : BitVec 5).toNat < 31 := by decide
    have hrd_read_rn : Arm64.readGpr32 (Arm64.writeGpr32 s 0#5 (if isSigned then Arm64.sdiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) else Arm64.udiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm))) rn = Arm64.readGpr32 s rn := by
      simp [Arm64.readGpr32, Arm64.readGpr64, Arm64.writeGpr32, Arm64.writeGpr64, hrn0]
    have hrd_read_rm : Arm64.readGpr32 (Arm64.writeGpr32 s 0#5 (if isSigned then Arm64.sdiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) else Arm64.udiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm))) rm = Arm64.readGpr32 s rm := by
      simp [Arm64.readGpr32, Arm64.readGpr64, Arm64.writeGpr32, Arm64.writeGpr64, hrm0]
    have hrd_read_0 : Arm64.readGpr32 (Arm64.writeGpr32 s 0#5 (if isSigned then Arm64.sdiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) else Arm64.udiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm))) 0#5 =
        if isSigned then Arm64.sdiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) else Arm64.udiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) := by
      exact readGpr32_writeGpr32_same _ _ _ h0lt
    cases isSigned
    · let s1 := Arm64.writeGpr32 s 0#5 (Arm64.udiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm))
      refine ⟨Arm64.writeGpr32 s1 rd (Arm64.readGpr32 s1 rn - Arm64.readGpr32 s1 0#5 * Arm64.readGpr32 s1 rm), ?_, ?_, ?_⟩
      · simp only [evalA64Alu32, Arm64.execDataProcReg, ite_false, Bool.false_eq_true]
        rfl
      · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
        have h1 : Arm64.readGpr32 s1 0#5 = Arm64.udiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) := by
          simpa [s1] using hrd_read_0
        have h2 : Arm64.readGpr32 s1 rm = Arm64.readGpr32 s rm := by simpa [s1] using hrd_read_rm
        have h3 : Arm64.readGpr32 s1 rn = Arm64.readGpr32 s rn := by simpa [s1] using hrd_read_rn
        rw [h1, h2, h3]; rfl
      · intro r hr hpres
        rcases hpres with hne | hr0
        · simp at hne
        · rw [readGpr64_writeGpr32_ne s1 rd r _ hrdLt hr]
          exact readGpr64_writeGpr32_ne s 0#5 r _ h0lt hr0
    · let s1 := Arm64.writeGpr32 s 0#5 (Arm64.sdiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm))
      refine ⟨Arm64.writeGpr32 s1 rd (Arm64.readGpr32 s1 rn - Arm64.readGpr32 s1 0#5 * Arm64.readGpr32 s1 rm), ?_, ?_, ?_⟩
      · simp only [evalA64Alu32, Arm64.execDataProcReg, ite_false, Bool.false_eq_true]
        rfl
      · rw [readGpr32_writeGpr32_same _ _ _ hrdLt]
        have h1 : Arm64.readGpr32 s1 0#5 = Arm64.sdiv32 (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) := by
          simpa [s1] using hrd_read_0
        have h2 : Arm64.readGpr32 s1 rm = Arm64.readGpr32 s rm := by simpa [s1] using hrd_read_rm
        have h3 : Arm64.readGpr32 s1 rn = Arm64.readGpr32 s rn := by simpa [s1] using hrd_read_rn
        rw [h1, h2, h3]; rfl
      · intro r hr hpres
        rcases hpres with hne | hr0
        · simp at hne
        · rw [readGpr64_writeGpr32_ne s1 rd r _ hrdLt hr]
          exact readGpr64_writeGpr32_ne s 0#5 r _ h0lt hr0

theorem lower_alu32_matches_dex_int (rd rn rm : BitVec 5) (s : Arm64.ArchState) :
    let a := Arm64.readGpr32 s rn
    let b := Arm64.readGpr32 s rm
    (evalA64Alu32 .addWrap rd rn rm s = Except.ok (Arm64.writeGpr32 s rd (dexAddInt a b))) ∧
    (evalA64Alu32 .subWrap rd rn rm s = Except.ok (Arm64.writeGpr32 s rd (dexSubInt a b))) ∧
    (evalA64Alu32 .mulWrap rd rn rm s = Except.ok (Arm64.writeGpr32 s rd (dexMulInt a b))) ∧
    (evalA64Alu32 .shlWrap rd rn rm s = Except.ok (Arm64.writeGpr32 s rd (dexShlInt a b))) ∧
    (evalA64Alu32 (.shrWrap true) rd rn rm s = Except.ok (Arm64.writeGpr32 s rd (dexShrInt a b))) ∧
    (evalA64Alu32 (.shrWrap false) rd rn rm s = Except.ok (Arm64.writeGpr32 s rd (dexUshrInt a b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Except.ok (Arm64.writeGpr32 s rd (Arm64.addWithCarry32 (Arm64.readGpr32 s rn) (Arm64.ShiftType.shift32 .lsl (Arm64.readGpr32 s rm) ((0#6 : BitVec 6).toNat % 32)) false).1) = _
    simp [Arm64.ShiftType.shift32, addWithCarry32_add, ← irAddWrap32_eq_dexAddInt, irAddWrap32]
  · change Except.ok (Arm64.writeGpr32 s rd (Arm64.addWithCarry32 (Arm64.readGpr32 s rn) (~~~(Arm64.ShiftType.shift32 .lsl (Arm64.readGpr32 s rm) ((0#6 : BitVec 6).toNat % 32))) true).1) = _
    simp [Arm64.ShiftType.shift32, addWithCarry32_sub, ← irSubWrap32_eq_dexSubInt, irSubWrap32]
  · have hxzr : Arm64.readGpr32 s 31#5 = 0#32 := by simp [Arm64.readGpr32, Arm64.readGpr64]
    simp [evalA64Alu32, Arm64.execDataProcReg, hxzr, ← irMulWrap32_eq_dexMulInt, irMulWrap32]
  · simp [evalA64Alu32, Arm64.execDataProcReg, ← irShlWrap32_eq_dexShlInt, irShlWrap32,
      int32ShiftMask, mod32_eq_and31]
  · simp [evalA64Alu32, Arm64.execDataProcReg, ← irShrWrap32_signed_eq_dexShrInt, irShrWrap32,
      int32ShiftMask, mod32_eq_and31]
  · simp [evalA64Alu32, Arm64.execDataProcReg, ← irShrWrap32_unsigned_eq_dexUshrInt, irShrWrap32,
      castWrapU32ToI32, castWrapI32ToU32, int32ShiftMask, mod32_eq_and31]

private theorem bitvec32_ofInt_tdiv_eq_sdiv (a b : BitVec 32) :
    BitVec.ofInt 32 (a.toInt.tdiv b.toInt) = a.sdiv b := by
  rw [← BitVec.ofInt_toInt (x := a.sdiv b), BitVec.toInt_sdiv]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt, Int.bmod_def]
  split <;> omega

theorem lower_sdiv32_matches_dex_div_when_nonzero (rd rn rm : BitVec 5) (s : Arm64.ArchState)
    (hbnz : Arm64.readGpr32 s rm ≠ 0#32) :
    ∃ v, lowerDexDivInt (Arm64.readGpr32 s rn) (Arm64.readGpr32 s rm) = DivOutcome.ok v ∧
      evalA64Alu32 (.div true) rd rn rm s = Except.ok (Arm64.writeGpr32 s rd v) := by
  unfold lowerDexDivInt evalA64Alu32 Arm64.execDataProcReg Arm64.sdiv32
  have hbz : (Arm64.readGpr32 s rm == 0#32) = false := beq_eq_false_iff_ne.mpr hbnz
  simp only [hbz, Bool.false_eq_true, ↓reduceIte]
  by_cases hov : (Arm64.readGpr32 s rn == int32MinBits && Arm64.readGpr32 s rm == int32NegOneBits) = true
  · have hmin : (Arm64.readGpr32 s rn == 0x80000000#32 && Arm64.readGpr32 s rm == 0xffffffff#32) = true := by
      simpa [int32MinBits, int32NegOneBits] using hov
    exact ⟨int32MinBits, by simp [hov], by simp [hmin, int32MinBits]⟩
  · have hmin : (Arm64.readGpr32 s rn == 0x80000000#32 && Arm64.readGpr32 s rm == 0xffffffff#32) = false := by
      simpa [int32MinBits, int32NegOneBits] using hov
    refine ⟨(Arm64.readGpr32 s rn).sdiv (Arm64.readGpr32 s rm), by simp [hov], ?_⟩
    simp only [hmin, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun v => Except.ok (Arm64.writeGpr32 s rd v)) (bitvec32_ofInt_tdiv_eq_sdiv _ _)

private theorem addr_add_ne_bv {addr o1 o2 : BitVec 64} (hne : o1 ≠ o2) :
    addr + o1 ≠ addr + o2 := by
  intro heq
  apply hne
  have := congrArg (fun x => x - addr) heq
  simpa using this

private theorem memMap_readByte_writeByte_same (m : Arm64.MemMap) (a : BitVec 64) (v : BitVec 8) :
    (Arm64.MemMap.writeByte m a v).readByte a = v := by
  simp [Arm64.MemMap.writeByte]

private theorem memMap_readByte_writeByte_ne (m : Arm64.MemMap) (a b : BitVec 64) (v : BitVec 8) (hne : b ≠ a) :
    (Arm64.MemMap.writeByte m a v).readByte b = m.readByte b := by
  simp [Arm64.MemMap.writeByte, hne]

private theorem memMap_readByte_writeByte_off_ne (m : Arm64.MemMap) (addr o1 o2 : BitVec 64)
    (v : BitVec 8) (hne : o1 ≠ o2) :
    (Arm64.MemMap.writeByte m (addr + o1) v).readByte (addr + o2) = m.readByte (addr + o2) :=
  memMap_readByte_writeByte_ne m (addr + o1) (addr + o2) v (addr_add_ne_bv hne).symm

private theorem memMap_readByte_writeByte_zero_ne (m : Arm64.MemMap) (addr o2 : BitVec 64)
    (v : BitVec 8) (hne : o2 ≠ 0#64) :
    (Arm64.MemMap.writeByte m addr v).readByte (addr + o2) = m.readByte (addr + o2) :=
  memMap_readByte_writeByte_ne m addr (addr + o2) v (by simpa [BitVec.add_zero] using addr_add_ne_bv (addr := addr) hne)

private theorem memMap_readByte_writeLe64_offset (m : Arm64.MemMap) (addr val : BitVec 64) (k : Nat)
    (hk : k < 8) :
    (Arm64.MemMap.writeLe64 m addr val).readByte (addr + BitVec.ofNat 64 k) =
      BitVec.extractLsb' (k * 8) 8 val := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Arm64.MemMap.writeLe64; dsimp only)
  · rw [memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      BitVec.add_zero, memMap_readByte_writeByte_same]
  · rw [memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_same]
  · rw [memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_same]
  · rw [memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_same]
  · rw [memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_same]
  · rw [memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_same]
  · rw [memMap_readByte_writeByte_off_ne _ _ _ _ _ (by decide),
      memMap_readByte_writeByte_same]
  · rw [memMap_readByte_writeByte_same]

theorem memMap_readLe64_writeLe64 (m : Arm64.MemMap) (addr val : BitVec 64) :
    (Arm64.MemMap.writeLe64 m addr val).readLe64 addr = val := by
  unfold Arm64.MemMap.readLe64
  have h0 : (Arm64.MemMap.writeLe64 m addr val).readByte addr = BitVec.extractLsb' 0 8 val := by
    have h0' := memMap_readByte_writeLe64_offset m addr val 0 (by decide)
    simpa [BitVec.add_zero] using h0'
  have h1 := memMap_readByte_writeLe64_offset m addr val 1 (by decide)
  have h2 := memMap_readByte_writeLe64_offset m addr val 2 (by decide)
  have h3 := memMap_readByte_writeLe64_offset m addr val 3 (by decide)
  have h4 := memMap_readByte_writeLe64_offset m addr val 4 (by decide)
  have h5 := memMap_readByte_writeLe64_offset m addr val 5 (by decide)
  have h6 := memMap_readByte_writeLe64_offset m addr val 6 (by decide)
  have h7 := memMap_readByte_writeLe64_offset m addr val 7 (by decide)
  simp only [show (1 : Nat) * 8 = 8 by decide, show (2 : Nat) * 8 = 16 by decide,
    show (3 : Nat) * 8 = 24 by decide, show (4 : Nat) * 8 = 32 by decide,
    show (5 : Nat) * 8 = 40 by decide, show (6 : Nat) * 8 = 48 by decide,
    show (7 : Nat) * 8 = 56 by decide] at h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases b0 : i < 8
  · simp only [b0, ↓reduceIte, decide_true, Bool.true_and, Nat.zero_add]
  · by_cases b1 : i < 16
    · simp only [b0, ↓reduceIte, show i - 8 < 8 by omega, decide_true, Bool.true_and,
        show 8 + (i - 8) = i by omega]
    · by_cases b2 : i < 24
      · simp only [b0, ↓reduceIte, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          decide_true, Bool.true_and, show 16 + (i - 8 - 8) = i by omega]
      · by_cases b3 : i < 32
        · simp only [b0, ↓reduceIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
            show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases b4 : i < 40
          · simp only [b0, ↓reduceIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              decide_true, Bool.true_and, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases b5 : i < 48
            · simp only [b0, ↓reduceIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
                show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases b6 : i < 56
              · simp only [b0, ↓reduceIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp only [b0, ↓reduceIte, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and,
                  show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

theorem lower_store_load_roundtrip_64 (rt rn : BitVec 5) (imm12 : BitVec 12) (s : Arm64.ArchState)
    (hrt : rt ≠ 31#5) (hrn : rn ≠ 31#5) (hrtrn : rt ≠ rn) :
    let stInst := Arm64.LoadStoreInst.ldstReg false false false .x64 rt rn (.uimm imm12)
    let ldInst := Arm64.LoadStoreInst.ldstReg true false false .x64 rt rn (.uimm imm12)
    ∃ s1 s2,
      Arm64.execLoadStore (Arm64.flatMemBus) stInst s = Except.ok s1 ∧
      Arm64.execLoadStore (Arm64.flatMemBus) ldInst s1 = Except.ok s2 ∧
      Arm64.readGpr64 s2 rt = Arm64.readGpr64 s rt := by
  have hrtLt : rt.toNat < 31 := by
    have hlt := rt.isLt
    have hne : rt.toNat ≠ 31 := fun heq => hrt (BitVec.eq_of_toNat_eq heq)
    omega
  have hrnLt : rn.toNat < 31 := by
    have hlt := rn.isLt
    have hne : rn.toNat ≠ 31 := fun heq => hrn (BitVec.eq_of_toNat_eq heq)
    omega
  have _ := hrtrn
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [Arm64.AccessSize.scale,
    Arm64.AccessSize.bytes, Arm64.AccessSize.bits, Arm64.applyWriteback,
    Arm64.clearExclOnStore, Arm64.writeMemLe, Arm64.readMemLe, Arm64.loadResultToGpr,
    Arm64.maskToWidth, Arm64.readGprOrSp64, hrnLt, dite_eq_left, Bool.false_eq_true, ↓reduceIte]
  have hmask : BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 (Arm64.readGpr64 s rt)) = Arm64.readGpr64 s rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  split
  · rw [memMap_readLe64_writeLe64, hmask, hmask]
    exact Arm64.readGpr64_write_same _ rt (Arm64.readGpr64 s rt) hrtLt
  · rw [memMap_readLe64_writeLe64, hmask, hmask]
    exact Arm64.readGpr64_write_same _ rt (Arm64.readGpr64 s rt) hrtLt

theorem lower_cbr_cbz_semantics (rt : BitVec 5) (imm19 : BitVec 19) (s : Arm64.ArchState)
    (hil : s.pstate.il = false) :
    let off := BitVec.signExtend 64 imm19 <<< 2
    (Arm64.readGpr32 s rt = 0#32 →
      Arm64.execBranchSys (.cbz false imm19 rt) s = Except.ok ({ s with pc := s.pc + off }, none)) ∧
    (Arm64.readGpr32 s rt ≠ 0#32 →
      Arm64.execBranchSys (.cbz false imm19 rt) s = Except.ok ({ s with pc := s.pc + 4#64 }, none)) := by
  constructor
  · intro hz
    simp [Arm64.execBranchSys, Arm64.checkIllegalState, hil, hz]
  · intro hnz
    have hbf : (Arm64.readGpr32 s rt == 0#32) = false := beq_eq_false_iff_ne.mpr hnz
    simp [Arm64.execBranchSys, Arm64.checkIllegalState, hil, hbf]

structure CodeEmitTrace where
  words : List (BitVec 32)
  safepointOffsets : List Nat
  btiOffsets : List Nat
deriving DecidableEq, Repr

def safepointPollWords : List (BitVec 32) :=
  [ encLdrUimm true 16#5 28#5 0#12,
    encCbnz true 16#5 2#19,
    encB 2#26,
    encBl 0#26 ]

def emitSafepointPollSpec (tr : CodeEmitTrace) : CodeEmitTrace :=
  { words := tr.words ++ safepointPollWords
    safepointOffsets := tr.safepointOffsets ++ [tr.words.length * 4]
    btiOffsets := tr.btiOffsets }

def emitBlockJumpSpec (tr : CodeEmitTrace) (curBlk tgtBlk : Nat) : CodeEmitTrace :=
  let tr1 := if tgtBlk ≤ curBlk then emitSafepointPollSpec tr else tr
  { tr1 with words := tr1.words ++ [encB 0#26] }

theorem safepointPollWords_valid_a64 :
    safepointPollWords =
      [ encLdrUimm true 16#5 28#5 0#12,
        encCbnz true 16#5 2#19,
        encB 2#26,
        encBl 0#26 ] ∧
    safepointPollWords.length = 4 ∧
    Arm64.encodeInst (.loadStore (.ldstReg true false false .x64 16#5 28#5 (.uimm 0#12))) =
      some safepointPollWords[0]! ∧
    Arm64.encodeInst (.branchSys (.cbnz true 2#19 16#5)) =
      some safepointPollWords[1]! ∧
    Arm64.encodeInst (.branchSys (.b 2#26)) =
      some safepointPollWords[2]! ∧
    Arm64.encodeInst (.branchSys (.bl 0#26)) =
      some safepointPollWords[3]! := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact encLdrUimm_exact true 16#5 28#5 0#12
  · exact encCbnz_exact true 16#5 2#19
  · exact (encB_exact 2#26).1
  · exact encBl_exact 0#26

theorem backEdge_always_inserts_safepoint_poll (tr : CodeEmitTrace) (curBlk tgtBlk : Nat)
    (hback : tgtBlk ≤ curBlk) :
    let tr' := emitBlockJumpSpec tr curBlk tgtBlk
    (tr.words.length * 4) ∈ tr'.safepointOffsets ∧
    tr'.safepointOffsets.length = tr.safepointOffsets.length + 1 ∧
    tr'.words = tr.words ++ safepointPollWords ++ [encB 0#26] := by
  unfold emitBlockJumpSpec emitSafepointPollSpec
  simp [hback]

theorem forwardEdge_no_extra_safepoint (tr : CodeEmitTrace) (curBlk tgtBlk : Nat)
    (hfwd : curBlk < tgtBlk) :
    let tr' := emitBlockJumpSpec tr curBlk tgtBlk
    tr'.safepointOffsets = tr.safepointOffsets ∧
    tr'.words = tr.words ++ [encB 0#26] := by
  unfold emitBlockJumpSpec
  have hnot : ¬ (tgtBlk ≤ curBlk) := by omega
  simp [hnot]

def numAllocRegs : Nat := 16
def numCallerSaved : Nat := 7

def physRegForPoolIdx (idx : Nat) : Nat :=
  if idx == 0 then 9
  else if idx == 1 then 10
  else if idx == 2 then 11
  else if idx == 3 then 12
  else if idx == 4 then 13
  else if idx == 5 then 14
  else if idx == 6 then 15
  else if idx == 7 then 19
  else if idx == 8 then 20
  else if idx == 9 then 21
  else if idx == 10 then 22
  else if idx == 11 then 23
  else if idx == 12 then 24
  else if idx == 13 then 25
  else if idx == 14 then 26
  else 27

def isCallerSavedPoolIdx (idx : Nat) : Bool :=
  decide (idx < numCallerSaved)

def isCalleeSavedGpr (r : Nat) : Bool :=
  decide (19 ≤ r ∧ r ≤ 27)

inductive RegHome where
  | reg (hwReg : Nat) (poolIdx : Nat)
  | spill (slot : Nat)
deriving DecidableEq, Repr

def crossesCallInterval (defPos lastUse : Nat) (callPositions : List Nat) : Bool :=
  callPositions.any (fun cpos => decide (defPos < cpos ∧ cpos ≤ lastUse))

def chooseFreePoolIdx (crossesCall : Bool) (freePool : List Nat) : Option Nat :=
  let startIdx := if crossesCall then numCallerSaved else 0
  freePool.find? (fun idx => decide (startIdx ≤ idx ∧ idx < numAllocRegs))

def assignValHome (defPos lastUse : Nat) (callPositions : List Nat) (freePool : List Nat)
    (nextSpill : Nat) : RegHome × Nat :=
  let crosses := crossesCallInterval defPos lastUse callPositions
  match chooseFreePoolIdx crosses freePool with
  | some idx => (RegHome.reg (physRegForPoolIdx idx) idx, 0)
  | none => (RegHome.spill nextSpill, 0)

def assignValHomeCalleeMask (defPos lastUse : Nat) (callPositions : List Nat) (freePool : List Nat)
    (nextSpill : Nat) : RegHome × Nat :=
  let crosses := crossesCallInterval defPos lastUse callPositions
  match chooseFreePoolIdx crosses freePool with
  | some idx =>
    let mask := if idx ≥ numCallerSaved then 1 <<< (idx - numCallerSaved) else 0
    (RegHome.reg (physRegForPoolIdx idx) idx, mask)
  | none => (RegHome.spill nextSpill, 0)

theorem physRegForPoolIdx_callee_saved_of_ge7 (idx : Nat)
    (hlo : numCallerSaved ≤ idx) (hhi : idx < numAllocRegs) :
    isCalleeSavedGpr (physRegForPoolIdx idx) = true := by
  have hcases : idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by
    unfold numCallerSaved at hlo
    unfold numAllocRegs at hhi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem callCrossing_never_uses_caller_saved (defPos lastUse : Nat)
    (callPositions : List Nat) (freePool : List Nat) (nextSpill : Nat)
    (cpos : Nat) (hc : cpos ∈ callPositions) (hdef : defPos < cpos) (hlast : cpos ≤ lastUse) :
    let (home, mask) := assignValHomeCalleeMask defPos lastUse callPositions freePool nextSpill
    (∀ hw idx, home = RegHome.reg hw idx →
      numCallerSaved ≤ idx ∧ idx < numAllocRegs ∧ isCalleeSavedGpr hw = true ∧
      mask = 1 <<< (idx - numCallerSaved)) ∨
    home = RegHome.spill nextSpill := by
  have hcross : crossesCallInterval defPos lastUse callPositions = true := by
    unfold crossesCallInterval
    rw [List.any_eq_true]
    exact ⟨cpos, hc, by simp [hdef, hlast]⟩
  dsimp only [assignValHomeCalleeMask]
  rw [hcross]
  cases hfind : chooseFreePoolIdx true freePool with
  | none =>
    right; rfl
  | some idx =>
    left
    intro hw idx' heq
    cases heq
    unfold chooseFreePoolIdx at hfind
    have hpred := List.find?_some hfind
    simp only [↓reduceIte, decide_eq_true_eq] at hpred
    have hcs := physRegForPoolIdx_callee_saved_of_ge7 idx hpred.1 hpred.2
    dsimp only
    exact ⟨hpred.1, hpred.2, hcs, by simp [hpred.1]⟩

theorem prologue_saves_and_epilogue_restores_all_callee_mask_bits (mask : Nat)
    (hbound : mask < 512) :
    (∀ idx, numCallerSaved ≤ idx → idx < numAllocRegs →
      (mask &&& (1 <<< (idx - numCallerSaved))) ≠ 0 →
      (if idx - numCallerSaved ≤ 1 then (mask &&& 0x0003) ≠ 0
       else if idx - numCallerSaved ≤ 3 then (mask &&& 0x000C) ≠ 0
       else if idx - numCallerSaved ≤ 5 then (mask &&& 0x0030) ≠ 0
       else if idx - numCallerSaved ≤ 7 then (mask &&& 0x00C0) ≠ 0
       else (mask &&& 0x0100) ≠ 0)) := by
  let _ := hbound
  intro idx hlo hhi hbit
  have hcases : idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by
    unfold numCallerSaved at hlo
    unfold numAllocRegs at hhi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [numCallerSaved] at hbit ⊢
  · simp only [show (7 - 7 ≤ 1) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (7 - 7))) = (mask &&& 3) &&& 1 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (8 - 7 ≤ 1) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (8 - 7))) = (mask &&& 3) &&& 2 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (9 - 7 ≤ 1) = false by decide, show (9 - 7 ≤ 3) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (9 - 7))) = (mask &&& 12) &&& 4 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (10 - 7 ≤ 1) = false by decide, show (10 - 7 ≤ 3) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (10 - 7))) = (mask &&& 12) &&& 8 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (11 - 7 ≤ 1) = false by decide, show (11 - 7 ≤ 3) = false by decide, show (11 - 7 ≤ 5) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (11 - 7))) = (mask &&& 48) &&& 16 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (12 - 7 ≤ 1) = false by decide, show (12 - 7 ≤ 3) = false by decide, show (12 - 7 ≤ 5) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (12 - 7))) = (mask &&& 48) &&& 32 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (13 - 7 ≤ 1) = false by decide, show (13 - 7 ≤ 3) = false by decide, show (13 - 7 ≤ 5) = false by decide, show (13 - 7 ≤ 7) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (13 - 7))) = (mask &&& 192) &&& 64 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (14 - 7 ≤ 1) = false by decide, show (14 - 7 ≤ 3) = false by decide, show (14 - 7 ≤ 5) = false by decide, show (14 - 7 ≤ 7) = true by decide, ↓reduceIte]
    intro hz
    have hsub : (mask &&& (1 <<< (14 - 7))) = (mask &&& 192) &&& 128 := by
      rw [Nat.and_assoc]; rfl
    rw [hsub, hz] at hbit
    exact hbit rfl
  · simp only [show (15 - 7 ≤ 1) = false by decide, show (15 - 7 ≤ 3) = false by decide, show (15 - 7 ≤ 5) = false by decide, show (15 - 7 ≤ 7) = false by decide]
    intro hz
    have hsub : (mask &&& (1 <<< (15 - 7))) = (mask &&& 0x0100) := rfl
    rw [hsub, hz] at hbit
    exact hbit rfl

def encUxtb (rd rn : BitVec 5) : BitVec 32 :=
  0x53001C00#32 ||| (reg5 rn <<< 5) ||| reg5 rd

def encUxth (rd rn : BitVec 5) : BitVec 32 :=
  0x53003C00#32 ||| (reg5 rn <<< 5) ||| reg5 rd

def encSxtb (is64 : Bool) (rd rn : BitVec 5) : BitVec 32 :=
  let base : BitVec 32 := if is64 then 0x93401C00#32 else 0x13001C00#32
  base ||| (reg5 rn <<< 5) ||| reg5 rd

def encSxth (is64 : Bool) (rd rn : BitVec 5) : BitVec 32 :=
  let base : BitVec 32 := if is64 then 0x93403C00#32 else 0x13003C00#32
  base ||| (reg5 rn <<< 5) ||| reg5 rd

private theorem encode_bfm_eq (base : BitVec 32) (is64 : Bool) (opc : BitVec 2) (nBit : BitVec 1)
    (immr imms : BitVec 6)
    (hbase : base = Arm64.boolToBit1 is64 ++ opc ++ 0x26#6 ++ nBit ++ immr ++ imms ++ 0#5 ++ 0#5)
    (rd rn : BitVec 5) :
    (base ||| (reg5 rn <<< 5) ||| reg5 rd) =
      (Arm64.boolToBit1 is64 ++ opc ++ 0x26#6 ++ nBit ++ immr ++ imms ++ rn ++ rd) := by
  subst hbase
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_reg5_shl _ _ _ hk, getLsbD_reg5 _ _ hk]
  by_cases h5 : k < 5
  · rw [getLsbD_append_right _ _ k h5, getLsbD_append_right _ _ k h5]
    simp [h5, show ¬(5 ≤ k ∧ k < 5 + 5) by omega]
  · rw [getLsbD_append_left _ _ k (by omega), getLsbD_append_left _ _ k (by omega)]
    by_cases h10 : k < 10
    · rw [getLsbD_append_right _ _ (k - 5) (by omega), getLsbD_append_right _ _ (k - 5) (by omega)]
      simp [h5, h10, show 5 ≤ k ∧ k < 5 + 5 by omega, BitVec.getLsbD_zero]
    · rw [getLsbD_append_left _ _ (k - 5) (by omega), getLsbD_append_left _ _ (k - 5) (by omega)]
      simp [h5, h10]

theorem encUxtb_exact (rd rn : BitVec 5) :
    Arm64.encodeInst (.dataProcImm (.ubfm false 0#1 0#6 7#6 rn rd)) = some (encUxtb rd rn) := by
  have hv : Arm64.validBitfield false 0#1 0#6 7#6 = true := by decide
  simp only [Arm64.encodeInst, Arm64.encodeDataProcImm, hv, ↓reduceIte]
  apply congrArg some
  exact (encode_bfm_eq 0x53001C00#32 false 2#2 0#1 0#6 7#6 (by decide) rd rn).symm

theorem encUxth_exact (rd rn : BitVec 5) :
    Arm64.encodeInst (.dataProcImm (.ubfm false 0#1 0#6 15#6 rn rd)) = some (encUxth rd rn) := by
  have hv : Arm64.validBitfield false 0#1 0#6 15#6 = true := by decide
  simp only [Arm64.encodeInst, Arm64.encodeDataProcImm, hv, ↓reduceIte]
  apply congrArg some
  exact (encode_bfm_eq 0x53003C00#32 false 2#2 0#1 0#6 15#6 (by decide) rd rn).symm

theorem encSxtb_exact (is64 : Bool) (rd rn : BitVec 5) :
    Arm64.encodeInst (.dataProcImm (.sbfm is64 (if is64 then 1#1 else 0#1) 0#6 7#6 rn rd)) =
      some (encSxtb is64 rd rn) := by
  cases is64
  · simp only [Arm64.encodeInst, Arm64.encodeDataProcImm]
    apply congrArg some
    exact (encode_bfm_eq 0x13001C00#32 false 0#2 0#1 0#6 7#6 (by decide) rd rn).symm
  · simp only [Arm64.encodeInst, Arm64.encodeDataProcImm]
    apply congrArg some
    exact (encode_bfm_eq 0x93401C00#32 true 0#2 1#1 0#6 7#6 (by decide) rd rn).symm

theorem encSxth_exact (is64 : Bool) (rd rn : BitVec 5) :
    Arm64.encodeInst (.dataProcImm (.sbfm is64 (if is64 then 1#1 else 0#1) 0#6 15#6 rn rd)) =
      some (encSxth is64 rd rn) := by
  cases is64
  · simp only [Arm64.encodeInst, Arm64.encodeDataProcImm]
    apply congrArg some
    exact (encode_bfm_eq 0x13003C00#32 false 0#2 0#1 0#6 15#6 (by decide) rd rn).symm
  · simp only [Arm64.encodeInst, Arm64.encodeDataProcImm]
    apply congrArg some
    exact (encode_bfm_eq 0x93403C00#32 true 0#2 1#1 0#6 15#6 (by decide) rd rn).symm

def reg5Checked (r : Nat) : Option (BitVec 5) :=
  if r < 32 then some (BitVec.ofNat 5 r) else none

theorem reg5Checked_attack_32_rejected :
    reg5Checked 32 = none := by
  decide

def evalSubwordWrap (bits : Nat) (isSigned : Bool) (v : BitVec 64) : BitVec 64 :=
  if bits == 8 then
    let b : BitVec 8 := BitVec.truncate 8 v
    if isSigned then BitVec.signExtend 64 b else BitVec.zeroExtend 64 b
  else if bits == 16 then
    let h : BitVec 16 := BitVec.truncate 16 v
    if isSigned then BitVec.signExtend 64 h else BitVec.zeroExtend 64 h
  else if bits == 32 then
    let w : BitVec 32 := BitVec.truncate 32 v
    if isSigned then BitVec.signExtend 64 w else BitVec.zeroExtend 64 w
  else
    v

def lowerCastWrapSpec (dstBits : Nat) (dstSigned srcIsImm : Bool) (srcBits : Nat)
    (srcSigned : Bool) (val : BitVec 64) : BitVec 64 :=
  if dstBits == 8 || dstBits == 16 then
    evalSubwordWrap dstBits dstSigned val
  else if dstBits == 32 then
    BitVec.zeroExtend 64 (BitVec.truncate 32 val)
  else if srcIsImm || srcBits == 64 then
    val
  else
    evalSubwordWrap srcBits srcSigned val

theorem lowerCastWrapSpec_imm64_preserves_4294967296 :
    lowerCastWrapSpec 64 false true 64 false 0x0000000100000000#64 = 0x0000000100000000#64 := by
  decide

theorem lowerCastWrapSpec_subword_i8_to_i64 :
    lowerCastWrapSpec 64 true false 8 true 0x00000000000000FB#64 = 0xFFFFFFFFFFFFFFFB#64 := by
  decide

theorem lowerCastWrapSpec_subword_u8_wrap :
    lowerCastWrapSpec 8 false false 32 false 0x0000000000000105#64 = 5#64 := by
  decide

def alignUp8 (n : Nat) : Nat :=
  let raw := if n < 8 then 8 else n
  ((raw + 7) / 8) * 8

def allocStackSlotsSpec (slotRawSizes : List Nat) : Option (List (Nat × Nat) × Nat) :=
  let rec go (total : Nat) : List Nat → Option (List (Nat × Nat) × Nat)
    | [] => some ([], total)
    | rsz :: rest =>
      let ssz := alignUp8 rsz
      if ssz > 4096 - total then none
      else
        match go (total + ssz) rest with
        | none => none
        | some (pairs, finalTotal) => some ((total, ssz) :: pairs, finalTotal)
  go 0 slotRawSizes

def frameSizeValidSpec (calleeBytes spillCount totalSlotBytes : Nat) : Option Nat :=
  let spillBytes := spillCount * 8
  let rawLocals := spillBytes + totalSlotBytes
  let alignedLocals := ((rawLocals + 15) / 16) * 16
  let frameSize := 16 + calleeBytes + alignedLocals
  if frameSize ≤ 4095 then some frameSize else none

theorem allocStackSlotsSpec_disjoint_and_bounded (slotRawSizes : List Nat)
    (pairs : List (Nat × Nat)) (finalTotal : Nat)
    (h : allocStackSlotsSpec slotRawSizes = some (pairs, finalTotal)) :
    finalTotal ≤ 4096 ∧
    allRangesDisjoint pairs = true ∧
    (∀ p ∈ pairs, p.1 + p.2 ≤ finalTotal) := by
  unfold allocStackSlotsSpec at h
  have aux : ∀ (total : Nat) (xs : List Nat) (ps : List (Nat × Nat)) (ft : Nat),
      total ≤ 4096 →
      allocStackSlotsSpec.go total xs = some (ps, ft) →
      ft ≤ 4096 ∧ allRangesDisjoint ps = true ∧
      (∀ p ∈ ps, total ≤ p.1 ∧ p.1 + p.2 ≤ ft) := by
    intro total xs
    induction xs generalizing total with
    | nil =>
      intro ps ft hle hgo
      simp only [allocStackSlotsSpec.go, Option.some.injEq, Prod.mk.injEq] at hgo
      obtain ⟨rfl, rfl⟩ := hgo
      refine ⟨hle, rfl, ?_⟩
      intro p hp; cases hp
    | cons rsz rest ih =>
      intro ps ft hle hgo
      unfold allocStackSlotsSpec.go at hgo
      dsimp only at hgo
      split at hgo
      · simp at hgo
      · rename_i hnot
        have hsle : alignUp8 rsz ≤ 4096 - total := Nat.le_of_not_lt hnot
        cases hg2 : allocStackSlotsSpec.go (total + alignUp8 rsz) rest with
        | none => simp [hg2] at hgo
        | some res =>
          rw [hg2] at hgo
          simp only [Option.some.injEq, Prod.mk.injEq] at hgo
          obtain ⟨rfl, rfl⟩ := hgo
          obtain ⟨hft, hdisj, hbounds⟩ := ih (total + alignUp8 rsz) res.1 res.2 (by omega) hg2
          refine ⟨hft, ?_, ?_⟩
          · unfold allRangesDisjoint
            simp only [Bool.and_eq_true, hdisj, and_true, List.all_eq_true]
            intro q hq
            have hqb := hbounds q hq
            unfold rangesDisjoint
            split
            · rfl
            · simp [hqb.1]
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | htail
            · have hft_ge : total + alignUp8 rsz ≤ res.2 := by
                clear hdisj
                have aux2 : ∀ t ys ps0 ft0, allocStackSlotsSpec.go t ys = some (ps0, ft0) → t ≤ ft0 := by
                  intro t ys
                  induction ys generalizing t with
                  | nil =>
                    intro ps0 ft0 hg
                    simp [allocStackSlotsSpec.go] at hg
                    omega
                  | cons y ys ih2 =>
                    intro ps0 ft0 hg
                    unfold allocStackSlotsSpec.go at hg
                    dsimp only at hg
                    split at hg
                    · simp at hg
                    · cases hg3 : allocStackSlotsSpec.go (t + alignUp8 y) ys with
                      | none => simp [hg3] at hg
                      | some r3 =>
                        rw [hg3] at hg; simp only [Option.some.injEq, Prod.mk.injEq] at hg
                        have hsub := ih2 (t + alignUp8 y) r3.1 r3.2 hg3
                        omega
                exact aux2 (total + alignUp8 rsz) rest res.1 res.2 hg2
              exact ⟨Nat.le_refl total, by omega⟩
            · have hb := hbounds p htail
              exact ⟨by omega, hb.2⟩
  obtain ⟨h1, h2, h3⟩ := aux 0 slotRawSizes pairs finalTotal (by omega) h
  exact ⟨h1, h2, fun p hp => (h3 p hp).2⟩

theorem allocStackSlotsSpec_attack_oversize_array_rejected :
    allocStackSlotsSpec [4800] = none := by
  decide

theorem allocStackSlotsSpec_array_then_scalar_disjoint :
    allocStackSlotsSpec [128, 4] = some ([(0, 128), (128, 8)], 136) := by
  decide

def safepointPollWordsSafe : List (BitVec 32) :=
  [ encCbz true 28#5 5#19,
    encLdrUimm true 16#5 28#5 0#12,
    encCbnz true 16#5 2#19,
    encB 2#26,
    encBl 0#26 ]

theorem safepointPollWordsSafe_valid_a64 :
    safepointPollWordsSafe.length = 5 ∧
    Arm64.encodeInst (.branchSys (.cbz true 5#19 28#5)) = some safepointPollWordsSafe[0]! ∧
    Arm64.encodeInst (.loadStore (.ldstReg true false false .x64 16#5 28#5 (.uimm 0#12))) =
      some safepointPollWordsSafe[1]! ∧
    Arm64.encodeInst (.branchSys (.cbnz true 2#19 16#5)) = some safepointPollWordsSafe[2]! ∧
    Arm64.encodeInst (.branchSys (.b 2#26)) = some safepointPollWordsSafe[3]! ∧
    Arm64.encodeInst (.branchSys (.bl 0#26)) = some safepointPollWordsSafe[4]! := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact encCbz_exact true 28#5 5#19
  · exact encLdrUimm_exact true 16#5 28#5 0#12
  · exact encCbnz_exact true 16#5 2#19
  · exact (encB_exact 2#26).1
  · exact encBl_exact 0#26

theorem cbz_x28_zero_skips_ldr_safely (s : Arm64.ArchState) (hil : s.pstate.il = false)
    (hx28 : Arm64.readGpr64 s 28#5 = 0#64) :
    Arm64.execBranchSys (.cbz true 5#19 28#5) s =
      Except.ok ({ s with pc := s.pc + 20#64 }, none) := by
  simp [Arm64.execBranchSys, Arm64.checkIllegalState, hil, hx28]

theorem callCrossing_includes_at_call_pos (defPos callPos : Nat)
    (hdef : defPos < callPos) :
    crossesCallInterval defPos callPos [callPos] = true := by
  unfold crossesCallInterval
  simp [hdef]

def isSafepointFnHeaderValid (name : String) (paramCount : Nat) (hasRet : Bool) : Bool :=
  (name == "dex.safepoint_poll" || name == "safepoint_poll") &&
  (paramCount == 0) &&
  !hasRet

theorem isSafepointFnHeaderValid_attack_evil_substring_rejected :
    isSafepointFnHeaderValid "dex.evil_safepoint" 0 false = false ∧
    isSafepointFnHeaderValid "dex.safepoint_poll" 1 false = false ∧
    isSafepointFnHeaderValid "dex.safepoint_poll" 0 true = false := by
  decide

def ptGnuStack : BitVec 32 := 0x6474E551#32
def u64MaxBv : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

structure ElfPhdrBv64 where
  pType : BitVec 32
  pFlags : BitVec 32
  pOffset : BitVec 64
  pVaddr : BitVec 64
  pFilesz : BitVec 64
  pMemsz : BitVec 64
  pAlign : BitVec 64
  deriving DecidableEq, Repr

def rangesOverlapBv64 (aStart aLen bStart bLen : BitVec 64) : Bool :=
  if aLen == 0#64 || bLen == 0#64 then false
  else if aStart == bStart then true
  else if aStart < bStart then (bStart - aStart) < aLen
  else (aStart - bStart) < bLen

def phdrWxSafeBv64 (fileLen : BitVec 64) (p : ElfPhdrBv64) : Bool :=
  if p.pType == ptGnuStack then
    (p.pFlags &&& pfX) == 0#32
  else if p.pType == ptLoad then
    ((p.pFlags &&& (pfW ||| pfX)) != (pfW ||| pfX)) &&
    (4096#64 ≤ p.pAlign) &&
    ((p.pAlign &&& (p.pAlign - 1#64)) == 0#64) &&
    ((p.pVaddr &&& 4095#64) == 0#64) &&
    ((p.pOffset &&& 4095#64) == 0#64) &&
    ((p.pVaddr &&& (p.pAlign - 1#64)) == (p.pOffset &&& (p.pAlign - 1#64))) &&
    (p.pFilesz ≤ p.pMemsz) &&
    (p.pMemsz ≤ u64MaxBv - p.pVaddr) &&
    (p.pOffset ≤ fileLen) &&
    (p.pFilesz ≤ fileLen - p.pOffset)
  else
    true

def phdrsPairwiseWxSafeBv64 : List ElfPhdrBv64 → Bool
  | [] => true
  | p :: rest =>
    (if p.pType == ptLoad then
      rest.all (fun q =>
        if q.pType == ptLoad then
          !rangesOverlapBv64 p.pVaddr p.pMemsz q.pVaddr q.pMemsz &&
          !rangesOverlapBv64 p.pOffset p.pFilesz q.pOffset q.pFilesz &&
          (let xVsW := (((p.pFlags &&& pfX) != 0#32) && ((q.pFlags &&& pfW) != 0#32)) ||
                       (((p.pFlags &&& pfW) != 0#32) && ((q.pFlags &&& pfX) != 0#32))
           if xVsW && p.pMemsz > 0#64 && q.pMemsz > 0#64 then
             let pageAl := if p.pAlign > q.pAlign then p.pAlign else q.pAlign
             let aFirst := p.pVaddr / pageAl
             let aLast := (p.pVaddr + p.pMemsz - 1#64) / pageAl
             let bFirst := q.pVaddr / pageAl
             let bLast := (q.pVaddr + q.pMemsz - 1#64) / pageAl
             !(aFirst ≤ bLast && bFirst ≤ aLast)
           else true)
        else true)
    else true) &&
    phdrsPairwiseWxSafeBv64 rest

def validateElf64WxBv64 (fileLen eEntry : BitVec 64) (entryInsn : BitVec 32)
    (phdrs : List ElfPhdrBv64) : Bool :=
  phdrs.all (phdrWxSafeBv64 fileLen) &&
  phdrsPairwiseWxSafeBv64 phdrs &&
  phdrs.any (fun p =>
    p.pType == ptLoad &&
    ((p.pFlags &&& pfX) != 0#32) &&
    ((p.pFlags &&& pfW) == 0#32) &&
    (p.pVaddr ≤ eEntry) &&
    (eEntry - p.pVaddr < p.pFilesz) &&
    (((eEntry - p.pVaddr) &&& 3#64) == 0#64) &&
    (4#64 ≤ p.pFilesz - (eEntry - p.pVaddr))) &&
  (entryInsn == a64BtiC)

def validSampleElfPhdrs64 : List ElfPhdrBv64 :=
  [ { pType := ptLoad, pFlags := pfR, pOffset := 0#64, pVaddr := 0x400000#64,
      pFilesz := 512#64, pMemsz := 512#64, pAlign := 4096#64 },
    { pType := ptLoad, pFlags := pfR ||| pfX, pOffset := 4096#64, pVaddr := 0x401000#64,
      pFilesz := 64#64, pMemsz := 64#64, pAlign := 4096#64 },
    { pType := ptLoad, pFlags := pfR ||| pfW, pOffset := 8192#64, pVaddr := 0x402000#64,
      pFilesz := 0#64, pMemsz := 4096#64, pAlign := 4096#64 } ]

theorem validateElf64WxBv64_valid_witness :
    validateElf64WxBv64 16384#64 0x401000#64 a64BtiC validSampleElfPhdrs64 = true := by
  decide

theorem validateElf64WxBv64_sound_no_u64_wrap (fileLen : BitVec 64) (p : ElfPhdrBv64)
    (ht : p.pType = ptLoad) (hs : phdrWxSafeBv64 fileLen p = true) :
    p.pVaddr.toNat + p.pMemsz.toNat < 2 ^ 64 ∧
    p.pOffset.toNat + p.pFilesz.toNat ≤ fileLen.toNat ∧
    (p.pFlags &&& (pfW ||| pfX)) ≠ (pfW ||| pfX) := by
  unfold phdrWxSafeBv64 at hs
  have hnot : (p.pType == ptGnuStack) = false := by rw [ht]; decide
  have hload : (p.pType == ptLoad) = true := by rw [ht]; decide
  rw [hnot, hload] at hs
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
  have hm := BitVec.le_def.mp hs.1.1.2
  have ho := BitVec.le_def.mp hs.1.2
  have hf := BitVec.le_def.mp hs.2
  have hsub1 : (u64MaxBv - p.pVaddr).toNat = 2 ^ 64 - 1 - p.pVaddr.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by unfold u64MaxBv; have := p.pVaddr.isLt; simp; omega))]
    rfl
  rw [hsub1] at hm
  rw [BitVec.toNat_sub_of_le hs.1.2] at hf
  exact ⟨by omega, by omega, hs.1.1.1.1.1.1.1.1.1⟩

theorem validateElf64WxBv64_attack_u64_vaddr_wrap :
    let badPhdrs : List ElfPhdrBv64 :=
      [ { pType := ptLoad, pFlags := pfR ||| pfX, pOffset := 4096#64, pVaddr := 0xFFFFFFFFFFFF0000#64,
          pFilesz := 64#64, pMemsz := 0x20000#64, pAlign := 4096#64 } ]
    validateElf64WxBv64 16384#64 0xFFFFFFFFFFFF0000#64 a64BtiC badPhdrs = false := by
  decide

theorem validateElf64WxBv64_attack_exec_gnu_stack :
    let badPhdrs := validSampleElfPhdrs64 ++
      [{ pType := ptGnuStack, pFlags := pfR ||| pfW ||| pfX, pOffset := 0#64, pVaddr := 0#64,
         pFilesz := 0#64, pMemsz := 0#64, pAlign := 16#64 }]
    validateElf64WxBv64 16384#64 0x401000#64 a64BtiC badPhdrs = false := by
  decide

theorem validateElf64WxBv64_attack_nonpow2_align :
    let badPhdrs : List ElfPhdrBv64 :=
      [ { pType := ptLoad, pFlags := pfR ||| pfX, pOffset := 4096#64, pVaddr := 0x401000#64,
          pFilesz := 64#64, pMemsz := 64#64, pAlign := 0x3000#64 } ]
    validateElf64WxBv64 16384#64 0x401000#64 a64BtiC badPhdrs = false := by
  decide

theorem validateElf64WxBv64_attack_64k_page_wx_alias :
    let badPhdrs : List ElfPhdrBv64 :=
      [ { pType := ptLoad, pFlags := pfR ||| pfX, pOffset := 4096#64, pVaddr := 0x400000#64,
          pFilesz := 64#64, pMemsz := 64#64, pAlign := 65536#64 },
        { pType := ptLoad, pFlags := pfR ||| pfW, pOffset := 8192#64, pVaddr := 0x402000#64,
          pFilesz := 64#64, pMemsz := 64#64, pAlign := 65536#64 } ]
    validateElf64WxBv64 16384#64 0x400000#64 a64BtiC badPhdrs = false := by
  decide

end BraceDex

