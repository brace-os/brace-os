set_option autoImplicit false

namespace BraceSec

def gf256Xtime (a : BitVec 8) : BitVec 8 :=
  let y := if a.toNat ≥ 128 then (a <<< 1) ^^^ 0x1b#8 else a <<< 1
  if y.toNat < 256 then y else 0#8

def gf256XtimePow : Nat → BitVec 8 → BitVec 8
  | 0, a => a
  | n + 1, a => gf256Xtime (gf256XtimePow n a)

def gf256Mul (a b : BitVec 8) : BitVec 8 :=
  let a0 := a
  let r0 := if b.getLsbD 0 then a0 else 0#8
  let a1 := gf256Xtime a0
  let r1 := if b.getLsbD 1 then r0 ^^^ a1 else r0
  let a2 := gf256Xtime a1
  let r2 := if b.getLsbD 2 then r1 ^^^ a2 else r1
  let a3 := gf256Xtime a2
  let r3 := if b.getLsbD 3 then r2 ^^^ a3 else r2
  let a4 := gf256Xtime a3
  let r4 := if b.getLsbD 4 then r3 ^^^ a4 else r3
  let a5 := gf256Xtime a4
  let r5 := if b.getLsbD 5 then r4 ^^^ a5 else r4
  let a6 := gf256Xtime a5
  let r6 := if b.getLsbD 6 then r5 ^^^ a6 else r5
  let a7 := gf256Xtime a6
  if b.getLsbD 7 then r6 ^^^ a7 else r6

def gf256Mul02 (a : BitVec 8) : BitVec 8 := gf256Xtime a

def gf256Mul03 (a : BitVec 8) : BitVec 8 := gf256Xtime a ^^^ a

def gf256Mul09 (a : BitVec 8) : BitVec 8 :=
  let a1 := gf256Xtime a
  let a2 := gf256Xtime a1
  let a3 := gf256Xtime a2
  a3 ^^^ a

def gf256Mul0b (a : BitVec 8) : BitVec 8 :=
  let a1 := gf256Xtime a
  let a2 := gf256Xtime a1
  let a3 := gf256Xtime a2
  a3 ^^^ a1 ^^^ a

def gf256Mul0d (a : BitVec 8) : BitVec 8 :=
  let a1 := gf256Xtime a
  let a2 := gf256Xtime a1
  let a3 := gf256Xtime a2
  a3 ^^^ a2 ^^^ a

def gf256Mul0e (a : BitVec 8) : BitVec 8 :=
  let a1 := gf256Xtime a
  let a2 := gf256Xtime a1
  let a3 := gf256Xtime a2
  a3 ^^^ a2 ^^^ a1

def gf256Inv (a : BitVec 8) : BitVec 8 :=
  let p2 := gf256Mul a a
  let p4 := gf256Mul p2 p2
  let p8 := gf256Mul p4 p4
  let p16 := gf256Mul p8 p8
  let p32 := gf256Mul p16 p16
  let p64 := gf256Mul p32 p32
  let p128 := gf256Mul p64 p64
  gf256Mul (gf256Mul (gf256Mul p2 p4) (gf256Mul p8 p16)) (gf256Mul p32 (gf256Mul p64 p128))

private def gf256Rotl8 (x : BitVec 8) (s : Nat) : BitVec 8 :=
  (x <<< s) ||| (x >>> (8 - s))

def aesSboxFormula (b : BitVec 8) : BitVec 8 :=
  let inv := gf256Inv b
  inv ^^^ gf256Rotl8 inv 1 ^^^ gf256Rotl8 inv 2 ^^^ gf256Rotl8 inv 3 ^^^ gf256Rotl8 inv 4 ^^^ 0x63#8

private theorem bv8_ext_lsb (a b : BitVec 8) (h : ∀ i, i < 8 → a.getLsbD i = b.getLsbD i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

private theorem gf256Xtime_unfold (a : BitVec 8) :
    gf256Xtime a = if a.toNat ≥ 128 then (a <<< 1) ^^^ 0x1b#8 else a <<< 1 := by
  unfold gf256Xtime
  have hlt : ∀ y : BitVec 8, y.toNat < 256 := fun y => y.isLt
  simp [hlt]

private theorem bv8_ge_128_eq_getLsbD7 (a : BitVec 8) : decide (a.toNat ≥ 128) = a.getLsbD 7 := by
  change decide (a.toNat ≥ 128) = a.toNat.testBit 7
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : a.toNat < 256 := a.isLt
  by_cases h : a.toNat ≥ 128
  · have hd : a.toNat / 2 ^ 7 = 1 := by omega
    simp [h, hd]
  · have hd : a.toNat / 2 ^ 7 = 0 := by omega
    simp [h, hd]

private theorem gf256Xtime_eq_ite (a : BitVec 8) :
    gf256Xtime a = if a.getLsbD 7 then (a <<< 1) ^^^ 0x1b#8 else a <<< 1 := by
  rw [gf256Xtime_unfold]
  have h := bv8_ge_128_eq_getLsbD7 a
  by_cases hge : a.toNat ≥ 128
  · rw [ite_eq_left hge, ite_eq_left (by rw [← h]; exact decide_eq_true hge)]
  · rw [ite_eq_right hge, ite_eq_right (by rw [← h]; exact by simp [hge])]

private theorem gf256Xtime_getLsbD (a : BitVec 8) (i : Nat) :
    (gf256Xtime a).getLsbD i =
      xor ((a <<< 1).getLsbD i) (a.getLsbD 7 && (0x1b#8 : BitVec 8).getLsbD i) := by
  rw [gf256Xtime_eq_ite]
  cases a.getLsbD 7 <;> simp [BitVec.getLsbD_xor]

private theorem b8_ite_xor_getLsbD (c : Bool) (x y : BitVec 8) (i : Nat) :
    (if c then x ^^^ y else x).getLsbD i = xor (x.getLsbD i) (c && y.getLsbD i) := by
  cases c <;> simp [BitVec.getLsbD_xor]

private theorem b8_ite_zero_getLsbD (c : Bool) (x : BitVec 8) (i : Nat) :
    (if c then x else 0#8).getLsbD i = (c && x.getLsbD i) := by
  cases c <;> simp

private theorem gf256Mul_getLsbD (a b : BitVec 8) (i : Nat) :
    (gf256Mul a b).getLsbD i =
      xor (xor (xor (xor (xor (xor (xor
        (b.getLsbD 0 && (gf256XtimePow 0 a).getLsbD i)
        (b.getLsbD 1 && (gf256XtimePow 1 a).getLsbD i))
        (b.getLsbD 2 && (gf256XtimePow 2 a).getLsbD i))
        (b.getLsbD 3 && (gf256XtimePow 3 a).getLsbD i))
        (b.getLsbD 4 && (gf256XtimePow 4 a).getLsbD i))
        (b.getLsbD 5 && (gf256XtimePow 5 a).getLsbD i))
        (b.getLsbD 6 && (gf256XtimePow 6 a).getLsbD i))
        (b.getLsbD 7 && (gf256XtimePow 7 a).getLsbD i) := by
  unfold gf256Mul
  simp only [b8_ite_xor_getLsbD, b8_ite_zero_getLsbD, gf256XtimePow]

theorem gf256Xtime_zero : gf256Xtime 0#8 = 0#8 := rfl

theorem gf256Xtime_xor (a b : BitVec 8) :
    gf256Xtime (a ^^^ b) = gf256Xtime a ^^^ gf256Xtime b := by
  apply bv8_ext_lsb
  intro i hi
  simp only [gf256Xtime_getLsbD, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0
    simp only [Nat.zero_lt_one, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_xor]
    cases a.getLsbD 7 <;> cases b.getLsbD 7 <;> cases (0x1b#8 : BitVec 8).getLsbD 0 <;> rfl
  · have hlo : ¬ i < 1 := by omega
    simp only [hlo, decide_false, Bool.not_false, Bool.true_and, hi, decide_true]
    cases a.getLsbD (i - 1) <;> cases b.getLsbD (i - 1) <;>
    cases a.getLsbD 7 <;> cases b.getLsbD 7 <;>
    cases (0x1b#8 : BitVec 8).getLsbD i <;> rfl

private theorem gf256XtimePow_zero (k : Nat) : gf256XtimePow k 0#8 = 0#8 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gf256XtimePow, ih, gf256Xtime_zero]

private theorem gf256XtimePow_xor (k : Nat) (a b : BitVec 8) :
    gf256XtimePow k (a ^^^ b) = gf256XtimePow k a ^^^ gf256XtimePow k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gf256XtimePow, ih, gf256Xtime_xor]

theorem gf256Mul_zero_left (b : BitVec 8) : gf256Mul 0#8 b = 0#8 := by
  apply bv8_ext_lsb
  intro i _
  simp [gf256Mul_getLsbD, gf256XtimePow_zero]

theorem gf256Mul_zero_right (a : BitVec 8) : gf256Mul a 0#8 = 0#8 := by
  apply bv8_ext_lsb
  intro i _
  simp [gf256Mul_getLsbD]

theorem gf256Mul_one_left (b : BitVec 8) : gf256Mul 1#8 b = b := by
  apply bv8_ext_lsb
  intro i hi
  rw [gf256Mul_getLsbD]
  have h0 : gf256XtimePow 0 1#8 = 0x01#8 := rfl
  have h1 : gf256XtimePow 1 1#8 = 0x02#8 := rfl
  have h2 : gf256XtimePow 2 1#8 = 0x04#8 := rfl
  have h3 : gf256XtimePow 3 1#8 = 0x08#8 := rfl
  have h4 : gf256XtimePow 4 1#8 = 0x10#8 := rfl
  have h5 : gf256XtimePow 5 1#8 = 0x20#8 := rfl
  have h6 : gf256XtimePow 6 1#8 = 0x40#8 := rfl
  have h7 : gf256XtimePow 7 1#8 = 0x80#8 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp

theorem gf256Mul_one_right (a : BitVec 8) : gf256Mul a 1#8 = a := by
  apply bv8_ext_lsb
  intro i _
  rw [gf256Mul_getLsbD]
  simp [gf256XtimePow]

private theorem bool_xor_distrib_and_left (c a b : Bool) :
    (c && xor a b) = xor (c && a) (c && b) := by
  cases c <;> cases a <;> cases b <;> rfl

private theorem bool_xor_distrib_and_right (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private instance : Std.Associative (α := BitVec 8) (· ^^^ ·) := ⟨BitVec.xor_assoc⟩
private instance : Std.Commutative (α := BitVec 8) (· ^^^ ·) := ⟨BitVec.xor_comm⟩
private instance : Std.Associative xor := ⟨Bool.xor_assoc⟩
private instance : Std.Commutative xor := ⟨Bool.xor_comm⟩

theorem gf256Mul_xor_left (a b c : BitVec 8) :
    gf256Mul (a ^^^ b) c = gf256Mul a c ^^^ gf256Mul b c := by
  apply bv8_ext_lsb
  intro i _
  simp only [gf256Mul_getLsbD, BitVec.getLsbD_xor, gf256XtimePow_xor, bool_xor_distrib_and_left]
  ac_rfl

theorem gf256Mul_xor_right (a b c : BitVec 8) :
    gf256Mul a (b ^^^ c) = gf256Mul a b ^^^ gf256Mul a c := by
  apply bv8_ext_lsb
  intro i _
  simp only [gf256Mul_getLsbD, BitVec.getLsbD_xor, bool_xor_distrib_and_right]
  ac_rfl

theorem gf256Mul_xtime_left (a b : BitVec 8) :
    gf256Mul (gf256Xtime a) b = gf256Xtime (gf256Mul a b) := by
  have step : ∀ (c : Bool) (x y : BitVec 8),
      (if c then gf256Xtime x ^^^ gf256Xtime y else gf256Xtime x) =
      gf256Xtime (if c then x ^^^ y else x) := by
    intro c x y; cases c <;> simp [gf256Xtime_xor]
  have step0 : ∀ (c : Bool) (y : BitVec 8),
      (if c then gf256Xtime y else 0#8) = gf256Xtime (if c then y else 0#8) := by
    intro c y; cases c <;> simp [gf256Xtime_zero]
  unfold gf256Mul
  simp only [step0, step]

private theorem gf256Mul_xtime_pow_left (k : Nat) (a b : BitVec 8) :
    gf256Mul (gf256XtimePow k a) b = gf256XtimePow k (gf256Mul a b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gf256XtimePow, gf256Mul_xtime_left, ih]

private theorem gf256XtimePow_add (m n : Nat) (a : BitVec 8) :
    gf256XtimePow m (gf256XtimePow n a) = gf256XtimePow (m + n) a := by
  induction m with
  | zero => simp [gf256XtimePow]
  | succ m ih => simp [gf256XtimePow, Nat.succ_add, ih]

private theorem gf256XtimePow_comm (m n : Nat) (a : BitVec 8) :
    gf256XtimePow m (gf256XtimePow n a) = gf256XtimePow n (gf256XtimePow m a) := by
  rw [gf256XtimePow_add, gf256XtimePow_add, Nat.add_comm]

private theorem gf256BitDecomp8 (a : BitVec 8) :
    a = (if a.getLsbD 0 then gf256XtimePow 0 1#8 else 0#8) ^^^
        (if a.getLsbD 1 then gf256XtimePow 1 1#8 else 0#8) ^^^
        (if a.getLsbD 2 then gf256XtimePow 2 1#8 else 0#8) ^^^
        (if a.getLsbD 3 then gf256XtimePow 3 1#8 else 0#8) ^^^
        (if a.getLsbD 4 then gf256XtimePow 4 1#8 else 0#8) ^^^
        (if a.getLsbD 5 then gf256XtimePow 5 1#8 else 0#8) ^^^
        (if a.getLsbD 6 then gf256XtimePow 6 1#8 else 0#8) ^^^
        (if a.getLsbD 7 then gf256XtimePow 7 1#8 else 0#8) := by
  have h0 : gf256XtimePow 0 1#8 = 0x01#8 := rfl
  have h1 : gf256XtimePow 1 1#8 = 0x02#8 := rfl
  have h2 : gf256XtimePow 2 1#8 = 0x04#8 := rfl
  have h3 : gf256XtimePow 3 1#8 = 0x08#8 := rfl
  have h4 : gf256XtimePow 4 1#8 = 0x10#8 := rfl
  have h5 : gf256XtimePow 5 1#8 = 0x20#8 := rfl
  have h6 : gf256XtimePow 6 1#8 = 0x40#8 := rfl
  have h7 : gf256XtimePow 7 1#8 = 0x80#8 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  apply bv8_ext_lsb
  intro i hi
  simp only [BitVec.getLsbD_xor, b8_ite_zero_getLsbD]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp

theorem gf256Mul_xtime_right (a b : BitVec 8) :
    gf256Mul a (gf256Xtime b) = gf256Xtime (gf256Mul a b) := by
  have itemul : ∀ (c : Bool) (m : Nat),
      gf256Mul (if c then gf256XtimePow m 1#8 else 0#8) (gf256Xtime b) =
      gf256Xtime (gf256Mul (if c then gf256XtimePow m 1#8 else 0#8) b) := by
    intro c m
    cases c
    · simp [gf256Mul_zero_left, gf256Xtime_zero]
    · simp only [↓reduceIte, gf256Mul_xtime_pow_left, gf256Mul_one_left]
      exact gf256XtimePow_comm m 1 b
  have hl : gf256Mul a (gf256Xtime b) =
      gf256Mul ((if a.getLsbD 0 then gf256XtimePow 0 1#8 else 0#8) ^^^
        (if a.getLsbD 1 then gf256XtimePow 1 1#8 else 0#8) ^^^
        (if a.getLsbD 2 then gf256XtimePow 2 1#8 else 0#8) ^^^
        (if a.getLsbD 3 then gf256XtimePow 3 1#8 else 0#8) ^^^
        (if a.getLsbD 4 then gf256XtimePow 4 1#8 else 0#8) ^^^
        (if a.getLsbD 5 then gf256XtimePow 5 1#8 else 0#8) ^^^
        (if a.getLsbD 6 then gf256XtimePow 6 1#8 else 0#8) ^^^
        (if a.getLsbD 7 then gf256XtimePow 7 1#8 else 0#8)) (gf256Xtime b) :=
    congrArg (fun x => gf256Mul x (gf256Xtime b)) (gf256BitDecomp8 a)
  have hr : gf256Xtime (gf256Mul a b) =
      gf256Xtime (gf256Mul ((if a.getLsbD 0 then gf256XtimePow 0 1#8 else 0#8) ^^^
        (if a.getLsbD 1 then gf256XtimePow 1 1#8 else 0#8) ^^^
        (if a.getLsbD 2 then gf256XtimePow 2 1#8 else 0#8) ^^^
        (if a.getLsbD 3 then gf256XtimePow 3 1#8 else 0#8) ^^^
        (if a.getLsbD 4 then gf256XtimePow 4 1#8 else 0#8) ^^^
        (if a.getLsbD 5 then gf256XtimePow 5 1#8 else 0#8) ^^^
        (if a.getLsbD 6 then gf256XtimePow 6 1#8 else 0#8) ^^^
        (if a.getLsbD 7 then gf256XtimePow 7 1#8 else 0#8)) b) :=
    congrArg (fun x => gf256Xtime (gf256Mul x b)) (gf256BitDecomp8 a)
  rw [hl, hr]
  simp only [gf256Mul_xor_left, gf256Xtime_xor, itemul]

private theorem gf256Mul_basis_comm (a : BitVec 8) (k : Nat) :
    gf256Mul (gf256XtimePow k 1#8) a = gf256Mul a (gf256XtimePow k 1#8) := by
  rw [gf256Mul_xtime_pow_left, gf256Mul_one_left]
  induction k with
  | zero => exact (gf256Mul_one_right a).symm
  | succ k ih =>
    simp only [gf256XtimePow]
    rw [gf256Mul_xtime_right, ih]

theorem gf256Mul_comm (a b : BitVec 8) : gf256Mul a b = gf256Mul b a := by
  have itemul : ∀ (c : Bool) (m : Nat),
      gf256Mul (if c then gf256XtimePow m 1#8 else 0#8) b =
      gf256Mul b (if c then gf256XtimePow m 1#8 else 0#8) := by
    intro c m
    cases c
    · simp [gf256Mul_zero_left, gf256Mul_zero_right]
    · simp only [↓reduceIte]
      exact gf256Mul_basis_comm b m
  have hl : gf256Mul a b =
      gf256Mul ((if a.getLsbD 0 then gf256XtimePow 0 1#8 else 0#8) ^^^
        (if a.getLsbD 1 then gf256XtimePow 1 1#8 else 0#8) ^^^
        (if a.getLsbD 2 then gf256XtimePow 2 1#8 else 0#8) ^^^
        (if a.getLsbD 3 then gf256XtimePow 3 1#8 else 0#8) ^^^
        (if a.getLsbD 4 then gf256XtimePow 4 1#8 else 0#8) ^^^
        (if a.getLsbD 5 then gf256XtimePow 5 1#8 else 0#8) ^^^
        (if a.getLsbD 6 then gf256XtimePow 6 1#8 else 0#8) ^^^
        (if a.getLsbD 7 then gf256XtimePow 7 1#8 else 0#8)) b :=
    congrArg (fun x => gf256Mul x b) (gf256BitDecomp8 a)
  have hr : gf256Mul b a =
      gf256Mul b ((if a.getLsbD 0 then gf256XtimePow 0 1#8 else 0#8) ^^^
        (if a.getLsbD 1 then gf256XtimePow 1 1#8 else 0#8) ^^^
        (if a.getLsbD 2 then gf256XtimePow 2 1#8 else 0#8) ^^^
        (if a.getLsbD 3 then gf256XtimePow 3 1#8 else 0#8) ^^^
        (if a.getLsbD 4 then gf256XtimePow 4 1#8 else 0#8) ^^^
        (if a.getLsbD 5 then gf256XtimePow 5 1#8 else 0#8) ^^^
        (if a.getLsbD 6 then gf256XtimePow 6 1#8 else 0#8) ^^^
        (if a.getLsbD 7 then gf256XtimePow 7 1#8 else 0#8)) :=
    congrArg (fun x => gf256Mul b x) (gf256BitDecomp8 a)
  rw [hl, hr]
  simp only [gf256Mul_xor_left, gf256Mul_xor_right, itemul]

theorem gf256Mul_02_eq (a : BitVec 8) : gf256Mul a 0x02#8 = gf256Mul02 a := by
  apply bv8_ext_lsb; intro i _; simp [gf256Mul_getLsbD, gf256Mul02, gf256XtimePow]

theorem gf256Mul_03_eq (a : BitVec 8) : gf256Mul a 0x03#8 = gf256Mul03 a := by
  apply bv8_ext_lsb; intro i _; simp [gf256Mul_getLsbD, gf256Mul03, gf256XtimePow, BitVec.getLsbD_xor, Bool.xor_comm]

theorem gf256Mul_09_eq (a : BitVec 8) : gf256Mul a 0x09#8 = gf256Mul09 a := by
  apply bv8_ext_lsb; intro i _; simp [gf256Mul_getLsbD, gf256Mul09, gf256XtimePow, BitVec.getLsbD_xor, Bool.xor_comm]

theorem gf256Mul_0b_eq (a : BitVec 8) : gf256Mul a 0x0b#8 = gf256Mul0b a := by
  apply bv8_ext_lsb; intro i _; simp [gf256Mul_getLsbD, gf256Mul0b, gf256XtimePow, BitVec.getLsbD_xor]; grind

theorem gf256Mul_0d_eq (a : BitVec 8) : gf256Mul a 0x0d#8 = gf256Mul0d a := by
  apply bv8_ext_lsb; intro i _; simp [gf256Mul_getLsbD, gf256Mul0d, gf256XtimePow, BitVec.getLsbD_xor]; grind

theorem gf256Mul_0e_eq (a : BitVec 8) : gf256Mul a 0x0e#8 = gf256Mul0e a := by
  apply bv8_ext_lsb; intro i _; simp [gf256Mul_getLsbD, gf256Mul0e, gf256XtimePow, BitVec.getLsbD_xor]; grind

theorem gf256MixInv_diag :
    gf256Mul 0x0e#8 0x02#8 ^^^ gf256Mul 0x0b#8 0x01#8 ^^^
    gf256Mul 0x0d#8 0x01#8 ^^^ gf256Mul 0x09#8 0x03#8 = 0x01#8 := rfl

theorem gf256MixInv_off1 :
    gf256Mul 0x0e#8 0x03#8 ^^^ gf256Mul 0x0b#8 0x02#8 ^^^
    gf256Mul 0x0d#8 0x01#8 ^^^ gf256Mul 0x09#8 0x01#8 = 0x00#8 := rfl

theorem gf256MixInv_off2 :
    gf256Mul 0x0e#8 0x01#8 ^^^ gf256Mul 0x0b#8 0x03#8 ^^^
    gf256Mul 0x0d#8 0x02#8 ^^^ gf256Mul 0x09#8 0x01#8 = 0x00#8 := rfl

theorem gf256MixInv_off3 :
    gf256Mul 0x0e#8 0x01#8 ^^^ gf256Mul 0x0b#8 0x01#8 ^^^
    gf256Mul 0x0d#8 0x03#8 ^^^ gf256Mul 0x09#8 0x02#8 = 0x00#8 := rfl

theorem gf256Mul_0x57_0x83 : gf256Mul 0x57#8 0x83#8 = 0xc1#8 := rfl

theorem gf256Inv_zero : gf256Inv 0#8 = 0#8 := rfl

private def gf256CheckInvNat (n : Nat) : Bool :=
  if n == 0 then gf256Inv 0#8 == 0#8
  else
    let a := BitVec.ofNat 8 n
    gf256Mul a (gf256Inv a) == 1#8

private theorem gf256CheckInv_c (base : Nat)
    (h0 : gf256CheckInvNat (base + 0) = true) (h1 : gf256CheckInvNat (base + 1) = true)
    (h2 : gf256CheckInvNat (base + 2) = true) (h3 : gf256CheckInvNat (base + 3) = true)
    (h4 : gf256CheckInvNat (base + 4) = true) (h5 : gf256CheckInvNat (base + 5) = true)
    (h6 : gf256CheckInvNat (base + 6) = true) (h7 : gf256CheckInvNat (base + 7) = true)
    (h8 : gf256CheckInvNat (base + 8) = true) (h9 : gf256CheckInvNat (base + 9) = true)
    (h10 : gf256CheckInvNat (base + 10) = true) (h11 : gf256CheckInvNat (base + 11) = true)
    (h12 : gf256CheckInvNat (base + 12) = true) (h13 : gf256CheckInvNat (base + 13) = true)
    (h14 : gf256CheckInvNat (base + 14) = true) (h15 : gf256CheckInvNat (base + 15) = true) :
    ∀ k, k < 16 → gf256CheckInvNat (base + k) = true := by
  intro k hk
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | k + 16, h => omega

private theorem gf256Inv_c0 : ∀ k, k < 16 → gf256CheckInvNat (0 + k) = true :=
  gf256CheckInv_c 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c1 : ∀ k, k < 16 → gf256CheckInvNat (16 + k) = true :=
  gf256CheckInv_c 16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c2 : ∀ k, k < 16 → gf256CheckInvNat (32 + k) = true :=
  gf256CheckInv_c 32 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c3 : ∀ k, k < 16 → gf256CheckInvNat (48 + k) = true :=
  gf256CheckInv_c 48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c4 : ∀ k, k < 16 → gf256CheckInvNat (64 + k) = true :=
  gf256CheckInv_c 64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c5 : ∀ k, k < 16 → gf256CheckInvNat (80 + k) = true :=
  gf256CheckInv_c 80 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c6 : ∀ k, k < 16 → gf256CheckInvNat (96 + k) = true :=
  gf256CheckInv_c 96 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c7 : ∀ k, k < 16 → gf256CheckInvNat (112 + k) = true :=
  gf256CheckInv_c 112 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c8 : ∀ k, k < 16 → gf256CheckInvNat (128 + k) = true :=
  gf256CheckInv_c 128 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c9 : ∀ k, k < 16 → gf256CheckInvNat (144 + k) = true :=
  gf256CheckInv_c 144 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c10 : ∀ k, k < 16 → gf256CheckInvNat (160 + k) = true :=
  gf256CheckInv_c 160 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c11 : ∀ k, k < 16 → gf256CheckInvNat (176 + k) = true :=
  gf256CheckInv_c 176 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c12 : ∀ k, k < 16 → gf256CheckInvNat (192 + k) = true :=
  gf256CheckInv_c 192 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c13 : ∀ k, k < 16 → gf256CheckInvNat (208 + k) = true :=
  gf256CheckInv_c 208 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c14 : ∀ k, k < 16 → gf256CheckInvNat (224 + k) = true :=
  gf256CheckInv_c 224 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem gf256Inv_c15 : ∀ k, k < 16 → gf256CheckInvNat (240 + k) = true :=
  gf256CheckInv_c 240 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem gf256CheckInv_all (n : Nat) (hn : n < 256) : gf256CheckInvNat n = true := by
  by_cases h0 : n < 16
  · have := gf256Inv_c0 n h0; simpa using this
  by_cases h1 : n < 32
  · have := gf256Inv_c1 (n - 16) (by omega); have he : 16 + (n - 16) = n := by omega
    rwa [he] at this
  by_cases h2 : n < 48
  · have := gf256Inv_c2 (n - 32) (by omega); have he : 32 + (n - 32) = n := by omega
    rwa [he] at this
  by_cases h3 : n < 64
  · have := gf256Inv_c3 (n - 48) (by omega); have he : 48 + (n - 48) = n := by omega
    rwa [he] at this
  by_cases h4 : n < 80
  · have := gf256Inv_c4 (n - 64) (by omega); have he : 64 + (n - 64) = n := by omega
    rwa [he] at this
  by_cases h5 : n < 96
  · have := gf256Inv_c5 (n - 80) (by omega); have he : 80 + (n - 80) = n := by omega
    rwa [he] at this
  by_cases h6 : n < 112
  · have := gf256Inv_c6 (n - 96) (by omega); have he : 96 + (n - 96) = n := by omega
    rwa [he] at this
  by_cases h7 : n < 128
  · have := gf256Inv_c7 (n - 112) (by omega); have he : 112 + (n - 112) = n := by omega
    rwa [he] at this
  by_cases h8 : n < 144
  · have := gf256Inv_c8 (n - 128) (by omega); have he : 128 + (n - 128) = n := by omega
    rwa [he] at this
  by_cases h9 : n < 160
  · have := gf256Inv_c9 (n - 144) (by omega); have he : 144 + (n - 144) = n := by omega
    rwa [he] at this
  by_cases h10 : n < 176
  · have := gf256Inv_c10 (n - 160) (by omega); have he : 160 + (n - 160) = n := by omega
    rwa [he] at this
  by_cases h11 : n < 192
  · have := gf256Inv_c11 (n - 176) (by omega); have he : 176 + (n - 176) = n := by omega
    rwa [he] at this
  by_cases h12 : n < 208
  · have := gf256Inv_c12 (n - 192) (by omega); have he : 192 + (n - 192) = n := by omega
    rwa [he] at this
  by_cases h13 : n < 224
  · have := gf256Inv_c13 (n - 208) (by omega); have he : 208 + (n - 208) = n := by omega
    rwa [he] at this
  by_cases h14 : n < 240
  · have := gf256Inv_c14 (n - 224) (by omega); have he : 224 + (n - 224) = n := by omega
    rwa [he] at this
  · have := gf256Inv_c15 (n - 240) (by omega); have he : 240 + (n - 240) = n := by omega
    rwa [he] at this

theorem gf256Inv_mul_self (a : BitVec 8) (ha : a ≠ 0#8) : gf256Mul a (gf256Inv a) = 1#8 := by
  have hne : a.toNat ≠ 0 := fun h => ha (BitVec.eq_of_toNat_eq h)
  have h := gf256CheckInv_all a.toNat a.isLt
  unfold gf256CheckInvNat at h
  have hbeq : (a.toNat == 0) = false := beq_false_of_ne hne
  rw [hbeq] at h
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h

private def aesSboxRowNat : Nat → Nat
  | 0 => 0x637c777bf26b6fc53001672bfed7ab76
  | 1 => 0xca82c97dfa5947f0add4a2af9ca472c0
  | 2 => 0xb7fd9326363ff7cc34a5e5f171d83115
  | 3 => 0x04c723c31896059a071280e2eb27b275
  | 4 => 0x09832c1a1b6e5aa0523bd6b329e32f84
  | 5 => 0x53d100ed20fcb15b6acbbe394a4c58cf
  | 6 => 0xd0efaafb434d338545f9027f503c9fa8
  | 7 => 0x51a3408f929d38f5bcb6da2110fff3d2
  | 8 => 0xcd0c13ec5f974417c4a77e3d645d1973
  | 9 => 0x60814fdc222a908846eeb814de5e0bdb
  | 10 => 0xe0323a0a4906245cc2d3ac629195e479
  | 11 => 0xe7c8376d8dd54ea96c56f4ea657aae08
  | 12 => 0xba78252e1ca6b4c6e8dd741f4bbd8b8a
  | 13 => 0x703eb5664803f60e613557b986c11d9e
  | 14 => 0xe1f8981169d98e949b1e87e9ce5528df
  | 15 => 0x8ca1890dbfe6426841992d0fb054bb16
  | _ => 0

private def aesInvSboxRowNat : Nat → Nat
  | 0 => 0x52096ad53036a538bf40a39e81f3d7fb
  | 1 => 0x7ce339829b2fff87348e4344c4dee9cb
  | 2 => 0x547b9432a6c2233dee4c950b42fac34e
  | 3 => 0x082ea16628d924b2765ba2496d8bd125
  | 4 => 0x72f8f66486689816d4a45ccc5d65b692
  | 5 => 0x6c704850fdedb9da5e154657a78d9d84
  | 6 => 0x90d8ab008cbcd30af7e45805b8b34506
  | 7 => 0xd02c1e8fca3f0f02c1afbd0301138a6b
  | 8 => 0x3a9111414f67dcea97f2cfcef0b4e673
  | 9 => 0x96ac7422e7ad3585e2f937e81c75df6e
  | 10 => 0x47f11a711d29c5896fb7620eaa18be1b
  | 11 => 0xfc563e4bc6d279209adbc0fe78cd5af4
  | 12 => 0x1fdda8338807c731b11210592780ec5f
  | 13 => 0x60517fa919b54a0d2de57a9f93c99cef
  | 14 => 0xa0e03b4dae2af5b0c8ebbb3c83539961
  | 15 => 0x172b047eba77d626e169146355210c7d
  | _ => 0

private def aesPow256 (k : Nat) : Nat :=
  match k with
  | 0 => 0x1000000000000000000000000000000
  | 1 => 0x10000000000000000000000000000
  | 2 => 0x100000000000000000000000000
  | 3 => 0x1000000000000000000000000
  | 4 => 0x10000000000000000000000
  | 5 => 0x100000000000000000000
  | 6 => 0x1000000000000000000
  | 7 => 0x10000000000000000
  | 8 => 0x100000000000000
  | 9 => 0x1000000000000
  | 10 => 0x10000000000
  | 11 => 0x100000000
  | 12 => 0x1000000
  | 13 => 0x10000
  | 14 => 0x100
  | _ => 0x1

def aesSbox (b : BitVec 8) : BitVec 8 :=
  let n := b.toNat
  let hi := n / 16
  let lo := n % 16
  let row := aesSboxRowNat hi
  BitVec.ofNat 8 ((row / aesPow256 lo) % 256)

def aesInvSbox (b : BitVec 8) : BitVec 8 :=
  let n := b.toNat
  let hi := n / 16
  let lo := n % 16
  let row := aesInvSboxRowNat hi
  BitVec.ofNat 8 ((row / aesPow256 lo) % 256)

private def checkSboxByte (n : Nat) : Bool :=
  let b := BitVec.ofNat 8 n
  aesInvSbox (aesSbox b) == b &&
  aesSbox (aesInvSbox b) == b &&
  aesSbox b == aesSboxFormula b

private theorem checkSbox_c (base : Nat)
    (h0 : checkSboxByte (base + 0) = true) (h1 : checkSboxByte (base + 1) = true)
    (h2 : checkSboxByte (base + 2) = true) (h3 : checkSboxByte (base + 3) = true)
    (h4 : checkSboxByte (base + 4) = true) (h5 : checkSboxByte (base + 5) = true)
    (h6 : checkSboxByte (base + 6) = true) (h7 : checkSboxByte (base + 7) = true)
    (h8 : checkSboxByte (base + 8) = true) (h9 : checkSboxByte (base + 9) = true)
    (h10 : checkSboxByte (base + 10) = true) (h11 : checkSboxByte (base + 11) = true)
    (h12 : checkSboxByte (base + 12) = true) (h13 : checkSboxByte (base + 13) = true)
    (h14 : checkSboxByte (base + 14) = true) (h15 : checkSboxByte (base + 15) = true) :
    ∀ k, k < 16 → checkSboxByte (base + k) = true := by
  intro k hk
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | k + 16, h => omega

private theorem sbox_c0 : ∀ k, k < 16 → checkSboxByte (0 + k) = true :=
  checkSbox_c 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c1 : ∀ k, k < 16 → checkSboxByte (16 + k) = true :=
  checkSbox_c 16 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c2 : ∀ k, k < 16 → checkSboxByte (32 + k) = true :=
  checkSbox_c 32 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c3 : ∀ k, k < 16 → checkSboxByte (48 + k) = true :=
  checkSbox_c 48 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c4 : ∀ k, k < 16 → checkSboxByte (64 + k) = true :=
  checkSbox_c 64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c5 : ∀ k, k < 16 → checkSboxByte (80 + k) = true :=
  checkSbox_c 80 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c6 : ∀ k, k < 16 → checkSboxByte (96 + k) = true :=
  checkSbox_c 96 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c7 : ∀ k, k < 16 → checkSboxByte (112 + k) = true :=
  checkSbox_c 112 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c8 : ∀ k, k < 16 → checkSboxByte (128 + k) = true :=
  checkSbox_c 128 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c9 : ∀ k, k < 16 → checkSboxByte (144 + k) = true :=
  checkSbox_c 144 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c10 : ∀ k, k < 16 → checkSboxByte (160 + k) = true :=
  checkSbox_c 160 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c11 : ∀ k, k < 16 → checkSboxByte (176 + k) = true :=
  checkSbox_c 176 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c12 : ∀ k, k < 16 → checkSboxByte (192 + k) = true :=
  checkSbox_c 192 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c13 : ∀ k, k < 16 → checkSboxByte (208 + k) = true :=
  checkSbox_c 208 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c14 : ∀ k, k < 16 → checkSboxByte (224 + k) = true :=
  checkSbox_c 224 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
private theorem sbox_c15 : ∀ k, k < 16 → checkSboxByte (240 + k) = true :=
  checkSbox_c 240 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem checkSbox_all (n : Nat) (hn : n < 256) : checkSboxByte n = true := by
  by_cases h0 : n < 16
  · have := sbox_c0 n h0; simpa using this
  by_cases h1 : n < 32
  · have := sbox_c1 (n - 16) (by omega); have he : 16 + (n - 16) = n := by omega
    rwa [he] at this
  by_cases h2 : n < 48
  · have := sbox_c2 (n - 32) (by omega); have he : 32 + (n - 32) = n := by omega
    rwa [he] at this
  by_cases h3 : n < 64
  · have := sbox_c3 (n - 48) (by omega); have he : 48 + (n - 48) = n := by omega
    rwa [he] at this
  by_cases h4 : n < 80
  · have := sbox_c4 (n - 64) (by omega); have he : 64 + (n - 64) = n := by omega
    rwa [he] at this
  by_cases h5 : n < 96
  · have := sbox_c5 (n - 80) (by omega); have he : 80 + (n - 80) = n := by omega
    rwa [he] at this
  by_cases h6 : n < 112
  · have := sbox_c6 (n - 96) (by omega); have he : 96 + (n - 96) = n := by omega
    rwa [he] at this
  by_cases h7 : n < 128
  · have := sbox_c7 (n - 112) (by omega); have he : 112 + (n - 112) = n := by omega
    rwa [he] at this
  by_cases h8 : n < 144
  · have := sbox_c8 (n - 128) (by omega); have he : 128 + (n - 128) = n := by omega
    rwa [he] at this
  by_cases h9 : n < 160
  · have := sbox_c9 (n - 144) (by omega); have he : 144 + (n - 144) = n := by omega
    rwa [he] at this
  by_cases h10 : n < 176
  · have := sbox_c10 (n - 160) (by omega); have he : 160 + (n - 160) = n := by omega
    rwa [he] at this
  by_cases h11 : n < 192
  · have := sbox_c11 (n - 176) (by omega); have he : 176 + (n - 176) = n := by omega
    rwa [he] at this
  by_cases h12 : n < 208
  · have := sbox_c12 (n - 192) (by omega); have he : 192 + (n - 192) = n := by omega
    rwa [he] at this
  by_cases h13 : n < 224
  · have := sbox_c13 (n - 208) (by omega); have he : 208 + (n - 208) = n := by omega
    rwa [he] at this
  by_cases h14 : n < 240
  · have := sbox_c14 (n - 224) (by omega); have he : 224 + (n - 224) = n := by omega
    rwa [he] at this
  · have := sbox_c15 (n - 240) (by omega); have he : 240 + (n - 240) = n := by omega
    rwa [he] at this

theorem aesInvSbox_aesSbox (b : BitVec 8) : aesInvSbox (aesSbox b) = b := by
  have h := checkSbox_all b.toNat b.isLt
  unfold checkSboxByte at h
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h.1.1

theorem aesSbox_aesInvSbox (b : BitVec 8) : aesSbox (aesInvSbox b) = b := by
  have h := checkSbox_all b.toNat b.isLt
  unfold checkSboxByte at h
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h.1.2

theorem aesSbox_matches_formula (b : BitVec 8) : aesSbox b = aesSboxFormula b := by
  have h := checkSbox_all b.toNat b.isLt
  unfold checkSboxByte at h
  simp only [Bool.and_eq_true, beq_iff_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h.2

theorem aesSbox_injective (a b : BitVec 8) (h : aesSbox a = aesSbox b) : a = b := by
  have := congrArg aesInvSbox h
  rwa [aesInvSbox_aesSbox, aesInvSbox_aesSbox] at this

theorem aesSbox_zero : aesSbox 0x00#8 = 0x63#8 := rfl

theorem aesInvSbox_63 : aesInvSbox 0x63#8 = 0x00#8 := rfl

theorem aesSbox_53 : aesSbox 0x53#8 = 0xed#8 := rfl

structure AesBlock where
  s0 : BitVec 8
  s1 : BitVec 8
  s2 : BitVec 8
  s3 : BitVec 8
  s4 : BitVec 8
  s5 : BitVec 8
  s6 : BitVec 8
  s7 : BitVec 8
  s8 : BitVec 8
  s9 : BitVec 8
  s10 : BitVec 8
  s11 : BitVec 8
  s12 : BitVec 8
  s13 : BitVec 8
  s14 : BitVec 8
  s15 : BitVec 8
  deriving DecidableEq, Repr

def aesBlockZero : AesBlock :=
  ⟨0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8⟩

def aesBlockToBytes (b : AesBlock) : List (BitVec 8) :=
  [b.s0, b.s1, b.s2, b.s3, b.s4, b.s5, b.s6, b.s7,
   b.s8, b.s9, b.s10, b.s11, b.s12, b.s13, b.s14, b.s15]

def aesBlockOfBytes : List (BitVec 8) → Option AesBlock
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    some ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  | _ => none

def aesBlockToBitVec128 (b : AesBlock) : BitVec 128 :=
  BitVec.ofNat 128
    (b.s0.toNat  * 0x1000000000000000000000000000000 +
     b.s1.toNat  * 0x10000000000000000000000000000 +
     b.s2.toNat  * 0x100000000000000000000000000 +
     b.s3.toNat  * 0x1000000000000000000000000 +
     b.s4.toNat  * 0x10000000000000000000000 +
     b.s5.toNat  * 0x100000000000000000000 +
     b.s6.toNat  * 0x1000000000000000000 +
     b.s7.toNat  * 0x10000000000000000 +
     b.s8.toNat  * 0x100000000000000 +
     b.s9.toNat  * 0x1000000000000 +
     b.s10.toNat * 0x10000000000 +
     b.s11.toNat * 0x100000000 +
     b.s12.toNat * 0x1000000 +
     b.s13.toNat * 0x10000 +
     b.s14.toNat * 0x100 +
     b.s15.toNat)

def aesBlockOfBitVec128 (x : BitVec 128) : AesBlock :=
  let n := x.toNat
  ⟨BitVec.ofNat 8 ((n / 0x1000000000000000000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x10000000000000000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x100000000000000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x1000000000000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x10000000000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x100000000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x1000000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x10000000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x100000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x1000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x10000000000) % 256),
   BitVec.ofNat 8 ((n / 0x100000000) % 256),
   BitVec.ofNat 8 ((n / 0x1000000) % 256),
   BitVec.ofNat 8 ((n / 0x10000) % 256),
   BitVec.ofNat 8 ((n / 0x100) % 256),
   BitVec.ofNat 8 (n % 256)⟩

def aesBlockXor (a b : AesBlock) : AesBlock :=
  ⟨a.s0 ^^^ b.s0, a.s1 ^^^ b.s1, a.s2 ^^^ b.s2, a.s3 ^^^ b.s3,
   a.s4 ^^^ b.s4, a.s5 ^^^ b.s5, a.s6 ^^^ b.s6, a.s7 ^^^ b.s7,
   a.s8 ^^^ b.s8, a.s9 ^^^ b.s9, a.s10 ^^^ b.s10, a.s11 ^^^ b.s11,
   a.s12 ^^^ b.s12, a.s13 ^^^ b.s13, a.s14 ^^^ b.s14, a.s15 ^^^ b.s15⟩

def aesAddRoundKey (state rk : AesBlock) : AesBlock :=
  aesBlockXor state rk

def aesSubBytes (b : AesBlock) : AesBlock :=
  ⟨aesSbox b.s0, aesSbox b.s1, aesSbox b.s2, aesSbox b.s3,
   aesSbox b.s4, aesSbox b.s5, aesSbox b.s6, aesSbox b.s7,
   aesSbox b.s8, aesSbox b.s9, aesSbox b.s10, aesSbox b.s11,
   aesSbox b.s12, aesSbox b.s13, aesSbox b.s14, aesSbox b.s15⟩

def aesInvSubBytes (b : AesBlock) : AesBlock :=
  ⟨aesInvSbox b.s0, aesInvSbox b.s1, aesInvSbox b.s2, aesInvSbox b.s3,
   aesInvSbox b.s4, aesInvSbox b.s5, aesInvSbox b.s6, aesInvSbox b.s7,
   aesInvSbox b.s8, aesInvSbox b.s9, aesInvSbox b.s10, aesInvSbox b.s11,
   aesInvSbox b.s12, aesInvSbox b.s13, aesInvSbox b.s14, aesInvSbox b.s15⟩

def aesShiftRows (b : AesBlock) : AesBlock :=
  ⟨b.s0, b.s5, b.s10, b.s15,
   b.s4, b.s9, b.s14, b.s3,
   b.s8, b.s13, b.s2, b.s7,
   b.s12, b.s1, b.s6, b.s11⟩

def aesInvShiftRows (b : AesBlock) : AesBlock :=
  ⟨b.s0, b.s13, b.s10, b.s7,
   b.s4, b.s1, b.s14, b.s11,
   b.s8, b.s5, b.s2, b.s15,
   b.s12, b.s9, b.s6, b.s3⟩

def aesMixColumns (b : AesBlock) : AesBlock :=
  let c00 := gf256Xtime b.s0 ^^^ gf256Xtime b.s1 ^^^ b.s1 ^^^ b.s2 ^^^ b.s3
  let c01 := b.s0 ^^^ gf256Xtime b.s1 ^^^ gf256Xtime b.s2 ^^^ b.s2 ^^^ b.s3
  let c02 := b.s0 ^^^ b.s1 ^^^ gf256Xtime b.s2 ^^^ gf256Xtime b.s3 ^^^ b.s3
  let c03 := gf256Xtime b.s0 ^^^ b.s0 ^^^ b.s1 ^^^ b.s2 ^^^ gf256Xtime b.s3
  let c10 := gf256Xtime b.s4 ^^^ gf256Xtime b.s5 ^^^ b.s5 ^^^ b.s6 ^^^ b.s7
  let c11 := b.s4 ^^^ gf256Xtime b.s5 ^^^ gf256Xtime b.s6 ^^^ b.s6 ^^^ b.s7
  let c12 := b.s4 ^^^ b.s5 ^^^ gf256Xtime b.s6 ^^^ gf256Xtime b.s7 ^^^ b.s7
  let c13 := gf256Xtime b.s4 ^^^ b.s4 ^^^ b.s5 ^^^ b.s6 ^^^ gf256Xtime b.s7
  let c20 := gf256Xtime b.s8 ^^^ gf256Xtime b.s9 ^^^ b.s9 ^^^ b.s10 ^^^ b.s11
  let c21 := b.s8 ^^^ gf256Xtime b.s9 ^^^ gf256Xtime b.s10 ^^^ b.s10 ^^^ b.s11
  let c22 := b.s8 ^^^ b.s9 ^^^ gf256Xtime b.s10 ^^^ gf256Xtime b.s11 ^^^ b.s11
  let c23 := gf256Xtime b.s8 ^^^ b.s8 ^^^ b.s9 ^^^ b.s10 ^^^ gf256Xtime b.s11
  let c30 := gf256Xtime b.s12 ^^^ gf256Xtime b.s13 ^^^ b.s13 ^^^ b.s14 ^^^ b.s15
  let c31 := b.s12 ^^^ gf256Xtime b.s13 ^^^ gf256Xtime b.s14 ^^^ b.s14 ^^^ b.s15
  let c32 := b.s12 ^^^ b.s13 ^^^ gf256Xtime b.s14 ^^^ gf256Xtime b.s15 ^^^ b.s15
  let c33 := gf256Xtime b.s12 ^^^ b.s12 ^^^ b.s13 ^^^ b.s14 ^^^ gf256Xtime b.s15
  ⟨c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33⟩

def aesInvMixColumns (b : AesBlock) : AesBlock :=
  let c00 := gf256Mul0e b.s0 ^^^ gf256Mul0b b.s1 ^^^ gf256Mul0d b.s2 ^^^ gf256Mul09 b.s3
  let c01 := gf256Mul09 b.s0 ^^^ gf256Mul0e b.s1 ^^^ gf256Mul0b b.s2 ^^^ gf256Mul0d b.s3
  let c02 := gf256Mul0d b.s0 ^^^ gf256Mul09 b.s1 ^^^ gf256Mul0e b.s2 ^^^ gf256Mul0b b.s3
  let c03 := gf256Mul0b b.s0 ^^^ gf256Mul0d b.s1 ^^^ gf256Mul09 b.s2 ^^^ gf256Mul0e b.s3
  let c10 := gf256Mul0e b.s4 ^^^ gf256Mul0b b.s5 ^^^ gf256Mul0d b.s6 ^^^ gf256Mul09 b.s7
  let c11 := gf256Mul09 b.s4 ^^^ gf256Mul0e b.s5 ^^^ gf256Mul0b b.s6 ^^^ gf256Mul0d b.s7
  let c12 := gf256Mul0d b.s4 ^^^ gf256Mul09 b.s5 ^^^ gf256Mul0e b.s6 ^^^ gf256Mul0b b.s7
  let c13 := gf256Mul0b b.s4 ^^^ gf256Mul0d b.s5 ^^^ gf256Mul09 b.s6 ^^^ gf256Mul0e b.s7
  let c20 := gf256Mul0e b.s8 ^^^ gf256Mul0b b.s9 ^^^ gf256Mul0d b.s10 ^^^ gf256Mul09 b.s11
  let c21 := gf256Mul09 b.s8 ^^^ gf256Mul0e b.s9 ^^^ gf256Mul0b b.s10 ^^^ gf256Mul0d b.s11
  let c22 := gf256Mul0d b.s8 ^^^ gf256Mul09 b.s9 ^^^ gf256Mul0e b.s10 ^^^ gf256Mul0b b.s11
  let c23 := gf256Mul0b b.s8 ^^^ gf256Mul0d b.s9 ^^^ gf256Mul09 b.s10 ^^^ gf256Mul0e b.s11
  let c30 := gf256Mul0e b.s12 ^^^ gf256Mul0b b.s13 ^^^ gf256Mul0d b.s14 ^^^ gf256Mul09 b.s15
  let c31 := gf256Mul09 b.s12 ^^^ gf256Mul0e b.s13 ^^^ gf256Mul0b b.s14 ^^^ gf256Mul0d b.s15
  let c32 := gf256Mul0d b.s12 ^^^ gf256Mul09 b.s13 ^^^ gf256Mul0e b.s14 ^^^ gf256Mul0b b.s15
  let c33 := gf256Mul0b b.s12 ^^^ gf256Mul0d b.s13 ^^^ gf256Mul09 b.s14 ^^^ gf256Mul0e b.s15
  ⟨c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33⟩

def aesEncRound (state rk : AesBlock) : AesBlock :=
  aesAddRoundKey (aesMixColumns (aesShiftRows (aesSubBytes state))) rk

def aesDecRound (state rk : AesBlock) : AesBlock :=
  aesInvSubBytes (aesInvShiftRows (aesInvMixColumns (aesAddRoundKey state rk)))

def aesFinalEncRound (state rk : AesBlock) : AesBlock :=
  aesAddRoundKey (aesShiftRows (aesSubBytes state)) rk

def aesInvFinalEncRound (state rk : AesBlock) : AesBlock :=
  aesInvSubBytes (aesInvShiftRows (aesAddRoundKey state rk))

theorem aesBlockToBytes_length (b : AesBlock) : (aesBlockToBytes b).length = 16 := by
  cases b; rfl

theorem aesBlockOfBytes_toBytes (b : AesBlock) : aesBlockOfBytes (aesBlockToBytes b) = some b := by
  cases b; rfl

theorem aesBlockToBytes_ofBytes (bs : List (BitVec 8)) (b : AesBlock)
    (h : aesBlockOfBytes bs = some b) : aesBlockToBytes b = bs := by
  cases bs with
  | nil => simp [aesBlockOfBytes] at h
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [aesBlockOfBytes] at h
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [aesBlockOfBytes] at h
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [aesBlockOfBytes] at h
        | cons b3 t3 =>
          cases t3 with
          | nil => simp [aesBlockOfBytes] at h
          | cons b4 t4 =>
            cases t4 with
            | nil => simp [aesBlockOfBytes] at h
            | cons b5 t5 =>
              cases t5 with
              | nil => simp [aesBlockOfBytes] at h
              | cons b6 t6 =>
                cases t6 with
                | nil => simp [aesBlockOfBytes] at h
                | cons b7 t7 =>
                  cases t7 with
                  | nil => simp [aesBlockOfBytes] at h
                  | cons b8 t8 =>
                    cases t8 with
                    | nil => simp [aesBlockOfBytes] at h
                    | cons b9 t9 =>
                      cases t9 with
                      | nil => simp [aesBlockOfBytes] at h
                      | cons b10 t10 =>
                        cases t10 with
                        | nil => simp [aesBlockOfBytes] at h
                        | cons b11 t11 =>
                          cases t11 with
                          | nil => simp [aesBlockOfBytes] at h
                          | cons b12 t12 =>
                            cases t12 with
                            | nil => simp [aesBlockOfBytes] at h
                            | cons b13 t13 =>
                              cases t13 with
                              | nil => simp [aesBlockOfBytes] at h
                              | cons b14 t14 =>
                                cases t14 with
                                | nil => simp [aesBlockOfBytes] at h
                                | cons b15 t15 =>
                                  cases t15 with
                                  | nil =>
                                    simp [aesBlockOfBytes] at h
                                    subst h; rfl
                                  | cons _ _ => simp [aesBlockOfBytes] at h

theorem aesBlockXor_self (a b : AesBlock) : aesBlockXor (aesBlockXor a b) b = a := by
  cases a; cases b
  simp only [aesBlockXor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem aesBlockXor_comm (a b : AesBlock) : aesBlockXor a b = aesBlockXor b a := by
  cases a; cases b
  simp only [aesBlockXor, BitVec.xor_comm]

theorem aesBlockXor_assoc (a b c : AesBlock) :
    aesBlockXor (aesBlockXor a b) c = aesBlockXor a (aesBlockXor b c) := by
  cases a; cases b; cases c
  simp only [aesBlockXor, BitVec.xor_assoc]

theorem aesBlockXor_zero_left (a : AesBlock) : aesBlockXor aesBlockZero a = a := by
  cases a; simp [aesBlockXor, aesBlockZero]

theorem aesBlockXor_zero_right (a : AesBlock) : aesBlockXor a aesBlockZero = a := by
  cases a; simp [aesBlockXor, aesBlockZero]

theorem aesAddRoundKey_self (state rk : AesBlock) :
    aesAddRoundKey (aesAddRoundKey state rk) rk = state :=
  aesBlockXor_self state rk

theorem aesInvSubBytes_aesSubBytes (b : AesBlock) : aesInvSubBytes (aesSubBytes b) = b := by
  cases b; simp [aesInvSubBytes, aesSubBytes, aesInvSbox_aesSbox]

theorem aesSubBytes_aesInvSubBytes (b : AesBlock) : aesSubBytes (aesInvSubBytes b) = b := by
  cases b; simp [aesInvSubBytes, aesSubBytes, aesSbox_aesInvSbox]

theorem aesInvShiftRows_aesShiftRows (b : AesBlock) : aesInvShiftRows (aesShiftRows b) = b := by
  cases b; rfl

theorem aesShiftRows_aesInvShiftRows (b : AesBlock) : aesShiftRows (aesInvShiftRows b) = b := by
  cases b; rfl

private theorem bv8_xor_congr {a1 a2 b1 b2 : BitVec 8} (h1 : a1 = a2) (h2 : b1 = b2) :
    a1 ^^^ b1 = a2 ^^^ b2 := by
  rw [h1, h2]

private theorem gf256Mul0e_xor (x y : BitVec 8) :
    gf256Mul0e (x ^^^ y) = gf256Mul0e x ^^^ gf256Mul0e y := by
  simp only [gf256Mul0e, gf256Xtime_xor]; ac_rfl

private theorem gf256Mul0b_xor (x y : BitVec 8) :
    gf256Mul0b (x ^^^ y) = gf256Mul0b x ^^^ gf256Mul0b y := by
  simp only [gf256Mul0b, gf256Xtime_xor]; ac_rfl

private theorem gf256Mul0d_xor (x y : BitVec 8) :
    gf256Mul0d (x ^^^ y) = gf256Mul0d x ^^^ gf256Mul0d y := by
  simp only [gf256Mul0d, gf256Xtime_xor]; ac_rfl

private theorem gf256Mul09_xor (x y : BitVec 8) :
    gf256Mul09 (x ^^^ y) = gf256Mul09 x ^^^ gf256Mul09 y := by
  simp only [gf256Mul09, gf256Xtime_xor]; ac_rfl

private theorem gf256MixLinear5 (c0 c1 c2 c3 c4 r : BitVec 8)
    (hk : c0 ^^^ c1 ^^^ c2 ^^^ c3 ^^^ c4 = r) (x : BitVec 8) :
    gf256Mul x c0 ^^^ gf256Mul x c1 ^^^ gf256Mul x c2 ^^^ gf256Mul x c3 ^^^ gf256Mul x c4 =
      gf256Mul x r := by
  rw [← gf256Mul_xor_right, ← gf256Mul_xor_right, ← gf256Mul_xor_right, ← gf256Mul_xor_right, hk]

private theorem gf256_comb_diag (x : BitVec 8) :
    gf256Mul0e (gf256Xtime x) ^^^ gf256Mul0b x ^^^ gf256Mul0d x ^^^ gf256Mul09 (gf256Xtime x) ^^^ gf256Mul09 x = x := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_0b_eq, ← gf256Mul_0d_eq, ← gf256Mul_09_eq, ← gf256Mul_09_eq,
      gf256Mul_xtime_left, ← gf256Mul_xtime_right, gf256Mul_xtime_left, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 1#8 rfl x, gf256Mul_one_right]

private theorem gf256_comb_off1 (x : BitVec 8) :
    gf256Mul0e (gf256Xtime x) ^^^ gf256Mul0e x ^^^ gf256Mul0b (gf256Xtime x) ^^^ gf256Mul0d x ^^^ gf256Mul09 x = 0#8 := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_0e_eq, ← gf256Mul_0b_eq, ← gf256Mul_0d_eq, ← gf256Mul_09_eq,
      gf256Mul_xtime_left, ← gf256Mul_xtime_right, gf256Mul_xtime_left, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 0#8 rfl x, gf256Mul_zero_right]

private theorem gf256_comb_off2 (x : BitVec 8) :
    gf256Mul0e x ^^^ gf256Mul0b (gf256Xtime x) ^^^ gf256Mul0b x ^^^ gf256Mul0d (gf256Xtime x) ^^^ gf256Mul09 x = 0#8 := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_0b_eq, ← gf256Mul_0b_eq, ← gf256Mul_0d_eq, ← gf256Mul_09_eq,
      gf256Mul_xtime_left, ← gf256Mul_xtime_right, gf256Mul_xtime_left, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 0#8 rfl x, gf256Mul_zero_right]

private theorem gf256_comb_off3 (x : BitVec 8) :
    gf256Mul0e x ^^^ gf256Mul0b x ^^^ gf256Mul0d (gf256Xtime x) ^^^ gf256Mul0d x ^^^ gf256Mul09 (gf256Xtime x) = 0#8 := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_0b_eq, ← gf256Mul_0d_eq, ← gf256Mul_0d_eq, ← gf256Mul_09_eq,
      gf256Mul_xtime_left, ← gf256Mul_xtime_right, gf256Mul_xtime_left, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 0#8 rfl x, gf256Mul_zero_right]

private theorem aesMixCol_inv_0 (a0 a1 a2 a3 : BitVec 8) :
    gf256Mul0e (gf256Xtime a0 ^^^ gf256Xtime a1 ^^^ a1 ^^^ a2 ^^^ a3) ^^^
    gf256Mul0b (a0 ^^^ gf256Xtime a1 ^^^ gf256Xtime a2 ^^^ a2 ^^^ a3) ^^^
    gf256Mul0d (a0 ^^^ a1 ^^^ gf256Xtime a2 ^^^ gf256Xtime a3 ^^^ a3) ^^^
    gf256Mul09 (gf256Xtime a0 ^^^ a0 ^^^ a1 ^^^ a2 ^^^ gf256Xtime a3) = a0 := by
  simp only [gf256Mul0e_xor, gf256Mul0b_xor, gf256Mul0d_xor, gf256Mul09_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_comb_diag a0) (gf256_comb_off1 a1))
    (bv8_xor_congr (gf256_comb_off2 a2) (gf256_comb_off3 a3))
  simp only [BitVec.xor_zero] at h
  exact Eq.trans (by ac_rfl) h

private theorem aesMixCol_inv_1 (a0 a1 a2 a3 : BitVec 8) :
    gf256Mul09 (gf256Xtime a0 ^^^ gf256Xtime a1 ^^^ a1 ^^^ a2 ^^^ a3) ^^^
    gf256Mul0e (a0 ^^^ gf256Xtime a1 ^^^ gf256Xtime a2 ^^^ a2 ^^^ a3) ^^^
    gf256Mul0b (a0 ^^^ a1 ^^^ gf256Xtime a2 ^^^ gf256Xtime a3 ^^^ a3) ^^^
    gf256Mul0d (gf256Xtime a0 ^^^ a0 ^^^ a1 ^^^ a2 ^^^ gf256Xtime a3) = a1 := by
  simp only [gf256Mul0e_xor, gf256Mul0b_xor, gf256Mul0d_xor, gf256Mul09_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_comb_off3 a0) (gf256_comb_diag a1))
    (bv8_xor_congr (gf256_comb_off1 a2) (gf256_comb_off2 a3))
  simp only [BitVec.xor_zero, BitVec.zero_xor] at h
  exact Eq.trans (by ac_rfl) h

private theorem aesMixCol_inv_2 (a0 a1 a2 a3 : BitVec 8) :
    gf256Mul0d (gf256Xtime a0 ^^^ gf256Xtime a1 ^^^ a1 ^^^ a2 ^^^ a3) ^^^
    gf256Mul09 (a0 ^^^ gf256Xtime a1 ^^^ gf256Xtime a2 ^^^ a2 ^^^ a3) ^^^
    gf256Mul0e (a0 ^^^ a1 ^^^ gf256Xtime a2 ^^^ gf256Xtime a3 ^^^ a3) ^^^
    gf256Mul0b (gf256Xtime a0 ^^^ a0 ^^^ a1 ^^^ a2 ^^^ gf256Xtime a3) = a2 := by
  simp only [gf256Mul0e_xor, gf256Mul0b_xor, gf256Mul0d_xor, gf256Mul09_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_comb_off2 a0) (gf256_comb_off3 a1))
    (bv8_xor_congr (gf256_comb_diag a2) (gf256_comb_off1 a3))
  simp only [BitVec.xor_zero, BitVec.zero_xor] at h
  exact Eq.trans (by ac_rfl) h

private theorem aesMixCol_inv_3 (a0 a1 a2 a3 : BitVec 8) :
    gf256Mul0b (gf256Xtime a0 ^^^ gf256Xtime a1 ^^^ a1 ^^^ a2 ^^^ a3) ^^^
    gf256Mul0d (a0 ^^^ gf256Xtime a1 ^^^ gf256Xtime a2 ^^^ a2 ^^^ a3) ^^^
    gf256Mul09 (a0 ^^^ a1 ^^^ gf256Xtime a2 ^^^ gf256Xtime a3 ^^^ a3) ^^^
    gf256Mul0e (gf256Xtime a0 ^^^ a0 ^^^ a1 ^^^ a2 ^^^ gf256Xtime a3) = a3 := by
  simp only [gf256Mul0e_xor, gf256Mul0b_xor, gf256Mul0d_xor, gf256Mul09_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_comb_off1 a0) (gf256_comb_off2 a1))
    (bv8_xor_congr (gf256_comb_off3 a2) (gf256_comb_diag a3))
  simp only [BitVec.xor_zero, BitVec.zero_xor] at h
  exact Eq.trans (by ac_rfl) h

private theorem gf256_fcomb_diag (x : BitVec 8) :
    gf256Xtime (gf256Mul0e x) ^^^ gf256Xtime (gf256Mul09 x) ^^^ gf256Mul09 x ^^^ gf256Mul0d x ^^^ gf256Mul0b x = x := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_09_eq, ← gf256Mul_0d_eq, ← gf256Mul_0b_eq,
      ← gf256Mul_xtime_right, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 1#8 rfl x, gf256Mul_one_right]

private theorem gf256_fcomb_off1 (x : BitVec 8) :
    gf256Xtime (gf256Mul0b x) ^^^ gf256Xtime (gf256Mul0e x) ^^^ gf256Mul0e x ^^^ gf256Mul09 x ^^^ gf256Mul0d x = 0#8 := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_09_eq, ← gf256Mul_0d_eq, ← gf256Mul_0b_eq,
      ← gf256Mul_xtime_right, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 0#8 rfl x, gf256Mul_zero_right]

private theorem gf256_fcomb_off2 (x : BitVec 8) :
    gf256Xtime (gf256Mul0d x) ^^^ gf256Xtime (gf256Mul0b x) ^^^ gf256Mul0b x ^^^ gf256Mul0e x ^^^ gf256Mul09 x = 0#8 := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_09_eq, ← gf256Mul_0d_eq, ← gf256Mul_0b_eq,
      ← gf256Mul_xtime_right, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 0#8 rfl x, gf256Mul_zero_right]

private theorem gf256_fcomb_off3 (x : BitVec 8) :
    gf256Xtime (gf256Mul09 x) ^^^ gf256Xtime (gf256Mul0d x) ^^^ gf256Mul0d x ^^^ gf256Mul0b x ^^^ gf256Mul0e x = 0#8 := by
  rw [← gf256Mul_0e_eq, ← gf256Mul_09_eq, ← gf256Mul_0d_eq, ← gf256Mul_0b_eq,
      ← gf256Mul_xtime_right, ← gf256Mul_xtime_right]
  rw [gf256MixLinear5 _ _ _ _ _ 0#8 rfl x, gf256Mul_zero_right]

private theorem aesMixCol_fwd_0 (a0 a1 a2 a3 : BitVec 8) :
    gf256Xtime (gf256Mul0e a0 ^^^ gf256Mul0b a1 ^^^ gf256Mul0d a2 ^^^ gf256Mul09 a3) ^^^
    gf256Xtime (gf256Mul09 a0 ^^^ gf256Mul0e a1 ^^^ gf256Mul0b a2 ^^^ gf256Mul0d a3) ^^^
    (gf256Mul09 a0 ^^^ gf256Mul0e a1 ^^^ gf256Mul0b a2 ^^^ gf256Mul0d a3) ^^^
    (gf256Mul0d a0 ^^^ gf256Mul09 a1 ^^^ gf256Mul0e a2 ^^^ gf256Mul0b a3) ^^^
    (gf256Mul0b a0 ^^^ gf256Mul0d a1 ^^^ gf256Mul09 a2 ^^^ gf256Mul0e a3) = a0 := by
  simp only [gf256Xtime_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_fcomb_diag a0) (gf256_fcomb_off1 a1))
    (bv8_xor_congr (gf256_fcomb_off2 a2) (gf256_fcomb_off3 a3))
  simp only [BitVec.xor_zero] at h
  exact Eq.trans (by ac_rfl) h

private theorem aesMixCol_fwd_1 (a0 a1 a2 a3 : BitVec 8) :
    (gf256Mul0e a0 ^^^ gf256Mul0b a1 ^^^ gf256Mul0d a2 ^^^ gf256Mul09 a3) ^^^
    gf256Xtime (gf256Mul09 a0 ^^^ gf256Mul0e a1 ^^^ gf256Mul0b a2 ^^^ gf256Mul0d a3) ^^^
    gf256Xtime (gf256Mul0d a0 ^^^ gf256Mul09 a1 ^^^ gf256Mul0e a2 ^^^ gf256Mul0b a3) ^^^
    (gf256Mul0d a0 ^^^ gf256Mul09 a1 ^^^ gf256Mul0e a2 ^^^ gf256Mul0b a3) ^^^
    (gf256Mul0b a0 ^^^ gf256Mul0d a1 ^^^ gf256Mul09 a2 ^^^ gf256Mul0e a3) = a1 := by
  simp only [gf256Xtime_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_fcomb_off3 a0) (gf256_fcomb_diag a1))
    (bv8_xor_congr (gf256_fcomb_off1 a2) (gf256_fcomb_off2 a3))
  simp only [BitVec.xor_zero, BitVec.zero_xor] at h
  exact Eq.trans (by ac_rfl) h

private theorem aesMixCol_fwd_2 (a0 a1 a2 a3 : BitVec 8) :
    (gf256Mul0e a0 ^^^ gf256Mul0b a1 ^^^ gf256Mul0d a2 ^^^ gf256Mul09 a3) ^^^
    (gf256Mul09 a0 ^^^ gf256Mul0e a1 ^^^ gf256Mul0b a2 ^^^ gf256Mul0d a3) ^^^
    gf256Xtime (gf256Mul0d a0 ^^^ gf256Mul09 a1 ^^^ gf256Mul0e a2 ^^^ gf256Mul0b a3) ^^^
    gf256Xtime (gf256Mul0b a0 ^^^ gf256Mul0d a1 ^^^ gf256Mul09 a2 ^^^ gf256Mul0e a3) ^^^
    (gf256Mul0b a0 ^^^ gf256Mul0d a1 ^^^ gf256Mul09 a2 ^^^ gf256Mul0e a3) = a2 := by
  simp only [gf256Xtime_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_fcomb_off2 a0) (gf256_fcomb_off3 a1))
    (bv8_xor_congr (gf256_fcomb_diag a2) (gf256_fcomb_off1 a3))
  simp only [BitVec.xor_zero, BitVec.zero_xor] at h
  exact Eq.trans (by ac_rfl) h

private theorem aesMixCol_fwd_3 (a0 a1 a2 a3 : BitVec 8) :
    gf256Xtime (gf256Mul0e a0 ^^^ gf256Mul0b a1 ^^^ gf256Mul0d a2 ^^^ gf256Mul09 a3) ^^^
    (gf256Mul0e a0 ^^^ gf256Mul0b a1 ^^^ gf256Mul0d a2 ^^^ gf256Mul09 a3) ^^^
    (gf256Mul09 a0 ^^^ gf256Mul0e a1 ^^^ gf256Mul0b a2 ^^^ gf256Mul0d a3) ^^^
    (gf256Mul0d a0 ^^^ gf256Mul09 a1 ^^^ gf256Mul0e a2 ^^^ gf256Mul0b a3) ^^^
    gf256Xtime (gf256Mul0b a0 ^^^ gf256Mul0d a1 ^^^ gf256Mul09 a2 ^^^ gf256Mul0e a3) = a3 := by
  simp only [gf256Xtime_xor]
  have h := bv8_xor_congr
    (bv8_xor_congr (gf256_fcomb_off1 a0) (gf256_fcomb_off2 a1))
    (bv8_xor_congr (gf256_fcomb_off3 a2) (gf256_fcomb_diag a3))
  simp only [BitVec.xor_zero, BitVec.zero_xor] at h
  exact Eq.trans (by ac_rfl) h

theorem aesInvMixColumns_aesMixColumns (b : AesBlock) : aesInvMixColumns (aesMixColumns b) = b := by
  cases b
  simp only [aesInvMixColumns, aesMixColumns, aesMixCol_inv_0, aesMixCol_inv_1, aesMixCol_inv_2, aesMixCol_inv_3]

theorem aesMixColumns_aesInvMixColumns (b : AesBlock) : aesMixColumns (aesInvMixColumns b) = b := by
  cases b
  simp only [aesInvMixColumns, aesMixColumns, aesMixCol_fwd_0, aesMixCol_fwd_1, aesMixCol_fwd_2, aesMixCol_fwd_3]

theorem aesDecRound_aesEncRound (state rk : AesBlock) :
    aesDecRound (aesEncRound state rk) rk = state := by
  simp only [aesDecRound, aesEncRound, aesAddRoundKey_self, aesInvMixColumns_aesMixColumns,
    aesInvShiftRows_aesShiftRows, aesInvSubBytes_aesSubBytes]

theorem aesEncRound_aesDecRound (state rk : AesBlock) :
    aesEncRound (aesDecRound state rk) rk = state := by
  simp only [aesDecRound, aesEncRound, aesSubBytes_aesInvSubBytes, aesShiftRows_aesInvShiftRows,
    aesMixColumns_aesInvMixColumns, aesAddRoundKey_self]

theorem aesInvFinalEncRound_aesFinalEncRound (state rk : AesBlock) :
    aesInvFinalEncRound (aesFinalEncRound state rk) rk = state := by
  simp only [aesInvFinalEncRound, aesFinalEncRound, aesAddRoundKey_self,
    aesInvShiftRows_aesShiftRows, aesInvSubBytes_aesSubBytes]

theorem aesFinalEncRound_aesInvFinalEncRound (state rk : AesBlock) :
    aesFinalEncRound (aesInvFinalEncRound state rk) rk = state := by
  simp only [aesInvFinalEncRound, aesFinalEncRound, aesSubBytes_aesInvSubBytes,
    aesShiftRows_aesInvShiftRows, aesAddRoundKey_self]

private def aesPackWord (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat * 0x1000000 + b1.toNat * 0x10000 + b2.toNat * 0x100 + b3.toNat)

private def aesWordByte0 (w : BitVec 32) : BitVec 8 := BitVec.ofNat 8 ((w.toNat / 0x1000000) % 256)
private def aesWordByte1 (w : BitVec 32) : BitVec 8 := BitVec.ofNat 8 ((w.toNat / 0x10000) % 256)
private def aesWordByte2 (w : BitVec 32) : BitVec 8 := BitVec.ofNat 8 ((w.toNat / 0x100) % 256)
private def aesWordByte3 (w : BitVec 32) : BitVec 8 := BitVec.ofNat 8 (w.toNat % 256)

private def aesRotWord (w : BitVec 32) : BitVec 32 :=
  aesPackWord (aesWordByte1 w) (aesWordByte2 w) (aesWordByte3 w) (aesWordByte0 w)

private def aesSubWord (w : BitVec 32) : BitVec 32 :=
  aesPackWord
    (aesSbox (aesWordByte0 w))
    (aesSbox (aesWordByte1 w))
    (aesSbox (aesWordByte2 w))
    (aesSbox (aesWordByte3 w))

private def aesBlockOfWords (w0 w1 w2 w3 : BitVec 32) : AesBlock :=
  ⟨aesWordByte0 w0, aesWordByte1 w0, aesWordByte2 w0, aesWordByte3 w0,
   aesWordByte0 w1, aesWordByte1 w1, aesWordByte2 w1, aesWordByte3 w1,
   aesWordByte0 w2, aesWordByte1 w2, aesWordByte2 w2, aesWordByte3 w2,
   aesWordByte0 w3, aesWordByte1 w3, aesWordByte2 w3, aesWordByte3 w3⟩

structure Aes256Schedule where
  rk0 : AesBlock
  rk1 : AesBlock
  rk2 : AesBlock
  rk3 : AesBlock
  rk4 : AesBlock
  rk5 : AesBlock
  rk6 : AesBlock
  rk7 : AesBlock
  rk8 : AesBlock
  rk9 : AesBlock
  rk10 : AesBlock
  rk11 : AesBlock
  rk12 : AesBlock
  rk13 : AesBlock
  rk14 : AesBlock
  deriving DecidableEq, Repr

private def aes256WordsOfBlock (b : AesBlock) : List (BitVec 32) :=
  [aesPackWord b.s0 b.s1 b.s2 b.s3,
   aesPackWord b.s4 b.s5 b.s6 b.s7,
   aesPackWord b.s8 b.s9 b.s10 b.s11,
   aesPackWord b.s12 b.s13 b.s14 b.s15]

def aes256ScheduleWords (s : Aes256Schedule) : List (BitVec 32) :=
  aes256WordsOfBlock s.rk0 ++ aes256WordsOfBlock s.rk1 ++ aes256WordsOfBlock s.rk2 ++
  aes256WordsOfBlock s.rk3 ++ aes256WordsOfBlock s.rk4 ++ aes256WordsOfBlock s.rk5 ++
  aes256WordsOfBlock s.rk6 ++ aes256WordsOfBlock s.rk7 ++ aes256WordsOfBlock s.rk8 ++
  aes256WordsOfBlock s.rk9 ++ aes256WordsOfBlock s.rk10 ++ aes256WordsOfBlock s.rk11 ++
  aes256WordsOfBlock s.rk12 ++ aes256WordsOfBlock s.rk13 ++ aes256WordsOfBlock s.rk14

private def aes256ExpandStep (w0 w1 w2 w3 w4 w5 w6 w7 rcon : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 ×
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := w0 ^^^ aesSubWord (aesRotWord w7) ^^^ rcon
  let b := w1 ^^^ a
  let c := w2 ^^^ b
  let d := w3 ^^^ c
  let e := w4 ^^^ aesSubWord d
  let f := w5 ^^^ e
  let g := w6 ^^^ f
  let h := w7 ^^^ g
  (a, b, c, d, e, f, g, h)

def aes256ExpandKey : List (BitVec 8) → Option Aes256Schedule
  | [k0, k1, k2, k3, k4, k5, k6, k7,
     k8, k9, k10, k11, k12, k13, k14, k15,
     k16, k17, k18, k19, k20, k21, k22, k23,
     k24, k25, k26, k27, k28, k29, k30, k31] =>
    let w0  := aesPackWord k0  k1  k2  k3
    let w1  := aesPackWord k4  k5  k6  k7
    let w2  := aesPackWord k8  k9  k10 k11
    let w3  := aesPackWord k12 k13 k14 k15
    let w4  := aesPackWord k16 k17 k18 k19
    let w5  := aesPackWord k20 k21 k22 k23
    let w6  := aesPackWord k24 k25 k26 k27
    let w7  := aesPackWord k28 k29 k30 k31
    let (w8,  w9,  w10, w11, w12, w13, w14, w15) := aes256ExpandStep w0  w1  w2  w3  w4  w5  w6  w7  0x01000000#32
    let (w16, w17, w18, w19, w20, w21, w22, w23) := aes256ExpandStep w8  w9  w10 w11 w12 w13 w14 w15 0x02000000#32
    let (w24, w25, w26, w27, w28, w29, w30, w31) := aes256ExpandStep w16 w17 w18 w19 w20 w21 w22 w23 0x04000000#32
    let (w32, w33, w34, w35, w36, w37, w38, w39) := aes256ExpandStep w24 w25 w26 w27 w28 w29 w30 w31 0x08000000#32
    let (w40, w41, w42, w43, w44, w45, w46, w47) := aes256ExpandStep w32 w33 w34 w35 w36 w37 w38 w39 0x10000000#32
    let (w48, w49, w50, w51, w52, w53, w54, w55) := aes256ExpandStep w40 w41 w42 w43 w44 w45 w46 w47 0x20000000#32
    let (w56, w57, w58, w59, _,   _,   _,   _)   := aes256ExpandStep w48 w49 w50 w51 w52 w53 w54 w55 0x40000000#32
    some ⟨aesBlockOfWords w0  w1  w2  w3,
          aesBlockOfWords w4  w5  w6  w7,
          aesBlockOfWords w8  w9  w10 w11,
          aesBlockOfWords w12 w13 w14 w15,
          aesBlockOfWords w16 w17 w18 w19,
          aesBlockOfWords w20 w21 w22 w23,
          aesBlockOfWords w24 w25 w26 w27,
          aesBlockOfWords w28 w29 w30 w31,
          aesBlockOfWords w32 w33 w34 w35,
          aesBlockOfWords w36 w37 w38 w39,
          aesBlockOfWords w40 w41 w42 w43,
          aesBlockOfWords w44 w45 w46 w47,
          aesBlockOfWords w48 w49 w50 w51,
          aesBlockOfWords w52 w53 w54 w55,
          aesBlockOfWords w56 w57 w58 w59⟩
  | _ => none

def aes256EncryptWithSchedule (s : Aes256Schedule) (pt : AesBlock) : AesBlock :=
  let x0  := aesAddRoundKey pt s.rk0
  let x1  := aesEncRound x0 s.rk1
  let x2  := aesEncRound x1 s.rk2
  let x3  := aesEncRound x2 s.rk3
  let x4  := aesEncRound x3 s.rk4
  let x5  := aesEncRound x4 s.rk5
  let x6  := aesEncRound x5 s.rk6
  let x7  := aesEncRound x6 s.rk7
  let x8  := aesEncRound x7 s.rk8
  let x9  := aesEncRound x8 s.rk9
  let x10 := aesEncRound x9 s.rk10
  let x11 := aesEncRound x10 s.rk11
  let x12 := aesEncRound x11 s.rk12
  let x13 := aesEncRound x12 s.rk13
  aesFinalEncRound x13 s.rk14

def aes256DecryptWithSchedule (s : Aes256Schedule) (ct : AesBlock) : AesBlock :=
  let x13 := aesInvFinalEncRound ct s.rk14
  let x12 := aesDecRound x13 s.rk13
  let x11 := aesDecRound x12 s.rk12
  let x10 := aesDecRound x11 s.rk11
  let x9  := aesDecRound x10 s.rk10
  let x8  := aesDecRound x9 s.rk9
  let x7  := aesDecRound x8 s.rk8
  let x6  := aesDecRound x7 s.rk7
  let x5  := aesDecRound x6 s.rk6
  let x4  := aesDecRound x5 s.rk5
  let x3  := aesDecRound x4 s.rk4
  let x2  := aesDecRound x3 s.rk3
  let x1  := aesDecRound x2 s.rk2
  let x0  := aesDecRound x1 s.rk1
  aesAddRoundKey x0 s.rk0

def aes256EncryptBlock (key : List (BitVec 8)) (pt : AesBlock) : Option AesBlock :=
  match aes256ExpandKey key with
  | some s => some (aes256EncryptWithSchedule s pt)
  | none => none

def aes256DecryptBlock (key : List (BitVec 8)) (ct : AesBlock) : Option AesBlock :=
  match aes256ExpandKey key with
  | some s => some (aes256DecryptWithSchedule s ct)
  | none => none

theorem aes256ScheduleWords_length (s : Aes256Schedule) :
    (aes256ScheduleWords s).length = 60 := by
  cases s; rfl

theorem aes256ExpandKey_none_of_ne_32 (key : List (BitVec 8)) (h : key.length ≠ 32) :
    aes256ExpandKey key = none := by
  unfold aes256ExpandKey
  split
  · simp at h
  · rfl

theorem aes256ExpandKey_isSome_iff (key : List (BitVec 8)) :
    (aes256ExpandKey key).isSome = true ↔ key.length = 32 := by
  unfold aes256ExpandKey
  split
  · simp
  · rename_i h
    constructor
    · intro hs; simp at hs
    · intro hl
      cases key with
      | nil => simp at hl
      | cons a0 t0 =>
      match t0, hl with
      | [a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31], _ =>
        exact False.elim (h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 rfl)

theorem aes256ExpandKey_rejects_aes128 (key : List (BitVec 8)) (h : key.length = 16) :
    aes256ExpandKey key = none :=
  aes256ExpandKey_none_of_ne_32 key (by omega)

theorem aes256ExpandKey_rejects_aes192 (key : List (BitVec 8)) (h : key.length = 24) :
    aes256ExpandKey key = none :=
  aes256ExpandKey_none_of_ne_32 key (by omega)

theorem aes256ExpandKey_rejects_empty : aes256ExpandKey [] = none := rfl

theorem aes256EncryptBlock_isSome_iff (key : List (BitVec 8)) (pt : AesBlock) :
    (aes256EncryptBlock key pt).isSome = true ↔ key.length = 32 := by
  unfold aes256EncryptBlock
  cases hk : aes256ExpandKey key with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hl
    have hs := (aes256ExpandKey_isSome_iff key).mpr hl
    rw [hk] at hs
    simp at hs
  | some s =>
    simp only [Option.isSome_some, true_iff]
    exact (aes256ExpandKey_isSome_iff key).mp (by rw [hk]; rfl)

theorem aes256DecryptBlock_isSome_iff (key : List (BitVec 8)) (ct : AesBlock) :
    (aes256DecryptBlock key ct).isSome = true ↔ key.length = 32 := by
  unfold aes256DecryptBlock
  cases hk : aes256ExpandKey key with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hl
    have hs := (aes256ExpandKey_isSome_iff key).mpr hl
    rw [hk] at hs
    simp at hs
  | some s =>
    simp only [Option.isSome_some, true_iff]
    exact (aes256ExpandKey_isSome_iff key).mp (by rw [hk]; rfl)

theorem aes256EncryptBlock_rejects_aes128 (key : List (BitVec 8)) (pt : AesBlock)
    (h : key.length = 16) : aes256EncryptBlock key pt = none := by
  simp [aes256EncryptBlock, aes256ExpandKey_rejects_aes128 key h]

theorem aes256EncryptBlock_rejects_aes192 (key : List (BitVec 8)) (pt : AesBlock)
    (h : key.length = 24) : aes256EncryptBlock key pt = none := by
  simp [aes256EncryptBlock, aes256ExpandKey_rejects_aes192 key h]

theorem aes256DecryptWithSchedule_encryptWithSchedule (s : Aes256Schedule) (pt : AesBlock) :
    aes256DecryptWithSchedule s (aes256EncryptWithSchedule s pt) = pt := by
  simp only [aes256DecryptWithSchedule, aes256EncryptWithSchedule,
    aesInvFinalEncRound_aesFinalEncRound, aesDecRound_aesEncRound, aesAddRoundKey_self]

theorem aes256EncryptWithSchedule_decryptWithSchedule (s : Aes256Schedule) (ct : AesBlock) :
    aes256EncryptWithSchedule s (aes256DecryptWithSchedule s ct) = ct := by
  simp only [aes256DecryptWithSchedule, aes256EncryptWithSchedule,
    aesAddRoundKey_self, aesEncRound_aesDecRound, aesFinalEncRound_aesInvFinalEncRound]

theorem aes256DecryptBlock_encryptBlock (key : List (BitVec 8)) (pt : AesBlock)
    (h : key.length = 32) :
    (aes256EncryptBlock key pt).bind (aes256DecryptBlock key) = some pt := by
  cases hk : aes256ExpandKey key with
  | none =>
    have hs := (aes256ExpandKey_isSome_iff key).mpr h
    rw [hk] at hs; simp at hs
  | some s =>
    simp [aes256EncryptBlock, aes256DecryptBlock, hk, aes256DecryptWithSchedule_encryptWithSchedule]

theorem aes256EncryptBlock_decryptBlock (key : List (BitVec 8)) (ct : AesBlock)
    (h : key.length = 32) :
    (aes256DecryptBlock key ct).bind (aes256EncryptBlock key) = some ct := by
  cases hk : aes256ExpandKey key with
  | none =>
    have hs := (aes256ExpandKey_isSome_iff key).mpr h
    rw [hk] at hs; simp at hs
  | some s =>
    simp [aes256EncryptBlock, aes256DecryptBlock, hk, aes256EncryptWithSchedule_decryptWithSchedule]

def fips197C3Key : List (BitVec 8) :=
  [0x00#8, 0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8,
   0x08#8, 0x09#8, 0x0a#8, 0x0b#8, 0x0c#8, 0x0d#8, 0x0e#8, 0x0f#8,
   0x10#8, 0x11#8, 0x12#8, 0x13#8, 0x14#8, 0x15#8, 0x16#8, 0x17#8,
   0x18#8, 0x19#8, 0x1a#8, 0x1b#8, 0x1c#8, 0x1d#8, 0x1e#8, 0x1f#8]

def fips197C3Pt : AesBlock :=
  ⟨0x00#8, 0x11#8, 0x22#8, 0x33#8, 0x44#8, 0x55#8, 0x66#8, 0x77#8,
   0x88#8, 0x99#8, 0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8, 0xee#8, 0xff#8⟩

def fips197C3Ct : AesBlock :=
  ⟨0x8e#8, 0xa2#8, 0xb7#8, 0xca#8, 0x51#8, 0x67#8, 0x45#8, 0xbf#8,
   0xea#8, 0xfc#8, 0x49#8, 0x90#8, 0x4b#8, 0x49#8, 0x60#8, 0x89#8⟩

private theorem aes256ExpandKey_eq_of_steps
    {k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
     k16 k17 k18 k19 k20 k21 k22 k23 k24 k25 k26 k27 k28 k29 k30 k31 : BitVec 8}
    {w0 w1 w2 w3 w4 w5 w6 w7
     w8 w9 w10 w11 w12 w13 w14 w15
     w16 w17 w18 w19 w20 w21 w22 w23
     w24 w25 w26 w27 w28 w29 w30 w31
     w32 w33 w34 w35 w36 w37 w38 w39
     w40 w41 w42 w43 w44 w45 w46 w47
     w48 w49 w50 w51 w52 w53 w54 w55
     w56 w57 w58 w59 w60 w61 w62 w63 : BitVec 32}
    (hp0 : aesPackWord k0 k1 k2 k3 = w0) (hp1 : aesPackWord k4 k5 k6 k7 = w1)
    (hp2 : aesPackWord k8 k9 k10 k11 = w2) (hp3 : aesPackWord k12 k13 k14 k15 = w3)
    (hp4 : aesPackWord k16 k17 k18 k19 = w4) (hp5 : aesPackWord k20 k21 k22 k23 = w5)
    (hp6 : aesPackWord k24 k25 k26 k27 = w6) (hp7 : aesPackWord k28 k29 k30 k31 = w7)
    (hs0 : aes256ExpandStep w0 w1 w2 w3 w4 w5 w6 w7 0x01000000#32 = (w8, w9, w10, w11, w12, w13, w14, w15))
    (hs1 : aes256ExpandStep w8 w9 w10 w11 w12 w13 w14 w15 0x02000000#32 = (w16, w17, w18, w19, w20, w21, w22, w23))
    (hs2 : aes256ExpandStep w16 w17 w18 w19 w20 w21 w22 w23 0x04000000#32 = (w24, w25, w26, w27, w28, w29, w30, w31))
    (hs3 : aes256ExpandStep w24 w25 w26 w27 w28 w29 w30 w31 0x08000000#32 = (w32, w33, w34, w35, w36, w37, w38, w39))
    (hs4 : aes256ExpandStep w32 w33 w34 w35 w36 w37 w38 w39 0x10000000#32 = (w40, w41, w42, w43, w44, w45, w46, w47))
    (hs5 : aes256ExpandStep w40 w41 w42 w43 w44 w45 w46 w47 0x20000000#32 = (w48, w49, w50, w51, w52, w53, w54, w55))
    (hs6 : aes256ExpandStep w48 w49 w50 w51 w52 w53 w54 w55 0x40000000#32 = (w56, w57, w58, w59, w60, w61, w62, w63)) :
    aes256ExpandKey [k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,
                     k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31] =
      some ⟨aesBlockOfWords w0 w1 w2 w3, aesBlockOfWords w4 w5 w6 w7,
            aesBlockOfWords w8 w9 w10 w11, aesBlockOfWords w12 w13 w14 w15,
            aesBlockOfWords w16 w17 w18 w19, aesBlockOfWords w20 w21 w22 w23,
            aesBlockOfWords w24 w25 w26 w27, aesBlockOfWords w28 w29 w30 w31,
            aesBlockOfWords w32 w33 w34 w35, aesBlockOfWords w36 w37 w38 w39,
            aesBlockOfWords w40 w41 w42 w43, aesBlockOfWords w44 w45 w46 w47,
            aesBlockOfWords w48 w49 w50 w51, aesBlockOfWords w52 w53 w54 w55,
            aesBlockOfWords w56 w57 w58 w59⟩ := by
  simp only [aes256ExpandKey, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hs0, hs1, hs2, hs3, hs4, hs5, hs6]

private def fips197C3Sched : Aes256Schedule :=
  ⟨⟨0x00#8, 0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8, 0x09#8, 0x0a#8, 0x0b#8, 0x0c#8, 0x0d#8, 0x0e#8, 0x0f#8⟩,
   ⟨0x10#8, 0x11#8, 0x12#8, 0x13#8, 0x14#8, 0x15#8, 0x16#8, 0x17#8, 0x18#8, 0x19#8, 0x1a#8, 0x1b#8, 0x1c#8, 0x1d#8, 0x1e#8, 0x1f#8⟩,
   ⟨0xa5#8, 0x73#8, 0xc2#8, 0x9f#8, 0xa1#8, 0x76#8, 0xc4#8, 0x98#8, 0xa9#8, 0x7f#8, 0xce#8, 0x93#8, 0xa5#8, 0x72#8, 0xc0#8, 0x9c#8⟩,
   ⟨0x16#8, 0x51#8, 0xa8#8, 0xcd#8, 0x02#8, 0x44#8, 0xbe#8, 0xda#8, 0x1a#8, 0x5d#8, 0xa4#8, 0xc1#8, 0x06#8, 0x40#8, 0xba#8, 0xde#8⟩,
   ⟨0xae#8, 0x87#8, 0xdf#8, 0xf0#8, 0x0f#8, 0xf1#8, 0x1b#8, 0x68#8, 0xa6#8, 0x8e#8, 0xd5#8, 0xfb#8, 0x03#8, 0xfc#8, 0x15#8, 0x67#8⟩,
   ⟨0x6d#8, 0xe1#8, 0xf1#8, 0x48#8, 0x6f#8, 0xa5#8, 0x4f#8, 0x92#8, 0x75#8, 0xf8#8, 0xeb#8, 0x53#8, 0x73#8, 0xb8#8, 0x51#8, 0x8d#8⟩,
   ⟨0xc6#8, 0x56#8, 0x82#8, 0x7f#8, 0xc9#8, 0xa7#8, 0x99#8, 0x17#8, 0x6f#8, 0x29#8, 0x4c#8, 0xec#8, 0x6c#8, 0xd5#8, 0x59#8, 0x8b#8⟩,
   ⟨0x3d#8, 0xe2#8, 0x3a#8, 0x75#8, 0x52#8, 0x47#8, 0x75#8, 0xe7#8, 0x27#8, 0xbf#8, 0x9e#8, 0xb4#8, 0x54#8, 0x07#8, 0xcf#8, 0x39#8⟩,
   ⟨0x0b#8, 0xdc#8, 0x90#8, 0x5f#8, 0xc2#8, 0x7b#8, 0x09#8, 0x48#8, 0xad#8, 0x52#8, 0x45#8, 0xa4#8, 0xc1#8, 0x87#8, 0x1c#8, 0x2f#8⟩,
   ⟨0x45#8, 0xf5#8, 0xa6#8, 0x60#8, 0x17#8, 0xb2#8, 0xd3#8, 0x87#8, 0x30#8, 0x0d#8, 0x4d#8, 0x33#8, 0x64#8, 0x0a#8, 0x82#8, 0x0a#8⟩,
   ⟨0x7c#8, 0xcf#8, 0xf7#8, 0x1c#8, 0xbe#8, 0xb4#8, 0xfe#8, 0x54#8, 0x13#8, 0xe6#8, 0xbb#8, 0xf0#8, 0xd2#8, 0x61#8, 0xa7#8, 0xdf#8⟩,
   ⟨0xf0#8, 0x1a#8, 0xfa#8, 0xfe#8, 0xe7#8, 0xa8#8, 0x29#8, 0x79#8, 0xd7#8, 0xa5#8, 0x64#8, 0x4a#8, 0xb3#8, 0xaf#8, 0xe6#8, 0x40#8⟩,
   ⟨0x25#8, 0x41#8, 0xfe#8, 0x71#8, 0x9b#8, 0xf5#8, 0x00#8, 0x25#8, 0x88#8, 0x13#8, 0xbb#8, 0xd5#8, 0x5a#8, 0x72#8, 0x1c#8, 0x0a#8⟩,
   ⟨0x4e#8, 0x5a#8, 0x66#8, 0x99#8, 0xa9#8, 0xf2#8, 0x4f#8, 0xe0#8, 0x7e#8, 0x57#8, 0x2b#8, 0xaa#8, 0xcd#8, 0xf8#8, 0xcd#8, 0xea#8⟩,
   ⟨0x24#8, 0xfc#8, 0x79#8, 0xcc#8, 0xbf#8, 0x09#8, 0x79#8, 0xe9#8, 0x37#8, 0x1a#8, 0xc2#8, 0x3c#8, 0x6d#8, 0x68#8, 0xde#8, 0x36#8⟩⟩
private theorem fips197C3_expand_eq : aes256ExpandKey fips197C3Key = some fips197C3Sched := by
  unfold fips197C3Key
  have hs0 : aes256ExpandStep 0x00010203#32 0x04050607#32 0x08090a0b#32 0x0c0d0e0f#32 0x10111213#32 0x14151617#32 0x18191a1b#32 0x1c1d1e1f#32 0x01000000#32 = (0xa573c29f#32, 0xa176c498#32, 0xa97fce93#32, 0xa572c09c#32, 0x1651a8cd#32, 0x0244beda#32, 0x1a5da4c1#32, 0x0640bade#32) := rfl
  have hs1 : aes256ExpandStep 0xa573c29f#32 0xa176c498#32 0xa97fce93#32 0xa572c09c#32 0x1651a8cd#32 0x0244beda#32 0x1a5da4c1#32 0x0640bade#32 0x02000000#32 = (0xae87dff0#32, 0x0ff11b68#32, 0xa68ed5fb#32, 0x03fc1567#32, 0x6de1f148#32, 0x6fa54f92#32, 0x75f8eb53#32, 0x73b8518d#32) := rfl
  have hs2 : aes256ExpandStep 0xae87dff0#32 0x0ff11b68#32 0xa68ed5fb#32 0x03fc1567#32 0x6de1f148#32 0x6fa54f92#32 0x75f8eb53#32 0x73b8518d#32 0x04000000#32 = (0xc656827f#32, 0xc9a79917#32, 0x6f294cec#32, 0x6cd5598b#32, 0x3de23a75#32, 0x524775e7#32, 0x27bf9eb4#32, 0x5407cf39#32) := rfl
  have hs3 : aes256ExpandStep 0xc656827f#32 0xc9a79917#32 0x6f294cec#32 0x6cd5598b#32 0x3de23a75#32 0x524775e7#32 0x27bf9eb4#32 0x5407cf39#32 0x08000000#32 = (0x0bdc905f#32, 0xc27b0948#32, 0xad5245a4#32, 0xc1871c2f#32, 0x45f5a660#32, 0x17b2d387#32, 0x300d4d33#32, 0x640a820a#32) := rfl
  have hs4 : aes256ExpandStep 0x0bdc905f#32 0xc27b0948#32 0xad5245a4#32 0xc1871c2f#32 0x45f5a660#32 0x17b2d387#32 0x300d4d33#32 0x640a820a#32 0x10000000#32 = (0x7ccff71c#32, 0xbeb4fe54#32, 0x13e6bbf0#32, 0xd261a7df#32, 0xf01afafe#32, 0xe7a82979#32, 0xd7a5644a#32, 0xb3afe640#32) := rfl
  have hs5 : aes256ExpandStep 0x7ccff71c#32 0xbeb4fe54#32 0x13e6bbf0#32 0xd261a7df#32 0xf01afafe#32 0xe7a82979#32 0xd7a5644a#32 0xb3afe640#32 0x20000000#32 = (0x2541fe71#32, 0x9bf50025#32, 0x8813bbd5#32, 0x5a721c0a#32, 0x4e5a6699#32, 0xa9f24fe0#32, 0x7e572baa#32, 0xcdf8cdea#32) := rfl
  have hs6 : aes256ExpandStep 0x2541fe71#32 0x9bf50025#32 0x8813bbd5#32 0x5a721c0a#32 0x4e5a6699#32 0xa9f24fe0#32 0x7e572baa#32 0xcdf8cdea#32 0x40000000#32 = (0x24fc79cc#32, 0xbf0979e9#32, 0x371ac23c#32, 0x6d68de36#32, 0x721f7b9c#32, 0xdbed347c#32, 0xa5ba1fd6#32, 0x6842d23c#32) := rfl
  have hp0 : aesPackWord 0x00#8 0x01#8 0x02#8 0x03#8 = 0x00010203#32 := rfl
  have hp1 : aesPackWord 0x04#8 0x05#8 0x06#8 0x07#8 = 0x04050607#32 := rfl
  have hp2 : aesPackWord 0x08#8 0x09#8 0x0a#8 0x0b#8 = 0x08090a0b#32 := rfl
  have hp3 : aesPackWord 0x0c#8 0x0d#8 0x0e#8 0x0f#8 = 0x0c0d0e0f#32 := rfl
  have hp4 : aesPackWord 0x10#8 0x11#8 0x12#8 0x13#8 = 0x10111213#32 := rfl
  have hp5 : aesPackWord 0x14#8 0x15#8 0x16#8 0x17#8 = 0x14151617#32 := rfl
  have hp6 : aesPackWord 0x18#8 0x19#8 0x1a#8 0x1b#8 = 0x18191a1b#32 := rfl
  have hp7 : aesPackWord 0x1c#8 0x1d#8 0x1e#8 0x1f#8 = 0x1c1d1e1f#32 := rfl
  exact aes256ExpandKey_eq_of_steps hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hs0 hs1 hs2 hs3 hs4 hs5 hs6

private theorem fips197C3_enc_eq : aes256EncryptWithSchedule fips197C3Sched ⟨0x00#8, 0x11#8, 0x22#8, 0x33#8, 0x44#8, 0x55#8, 0x66#8, 0x77#8, 0x88#8, 0x99#8, 0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8, 0xee#8, 0xff#8⟩ = ⟨0x8e#8, 0xa2#8, 0xb7#8, 0xca#8, 0x51#8, 0x67#8, 0x45#8, 0xbf#8, 0xea#8, 0xfc#8, 0x49#8, 0x90#8, 0x4b#8, 0x49#8, 0x60#8, 0x89#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0x00#8, 0x11#8, 0x22#8, 0x33#8, 0x44#8, 0x55#8, 0x66#8, 0x77#8, 0x88#8, 0x99#8, 0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8, 0xee#8, 0xff#8⟩ fips197C3Sched.rk0 = ⟨0x00#8, 0x10#8, 0x20#8, 0x30#8, 0x40#8, 0x50#8, 0x60#8, 0x70#8, 0x80#8, 0x90#8, 0xa0#8, 0xb0#8, 0xc0#8, 0xd0#8, 0xe0#8, 0xf0#8⟩ := rfl
  have h1 : aesEncRound ⟨0x00#8, 0x10#8, 0x20#8, 0x30#8, 0x40#8, 0x50#8, 0x60#8, 0x70#8, 0x80#8, 0x90#8, 0xa0#8, 0xb0#8, 0xc0#8, 0xd0#8, 0xe0#8, 0xf0#8⟩ fips197C3Sched.rk1 = ⟨0x4f#8, 0x63#8, 0x76#8, 0x06#8, 0x43#8, 0xe0#8, 0xaa#8, 0x85#8, 0xef#8, 0xa7#8, 0x21#8, 0x32#8, 0x01#8, 0xa4#8, 0xe7#8, 0x05#8⟩ := rfl
  have h2 : aesEncRound ⟨0x4f#8, 0x63#8, 0x76#8, 0x06#8, 0x43#8, 0xe0#8, 0xaa#8, 0x85#8, 0xef#8, 0xa7#8, 0x21#8, 0x32#8, 0x01#8, 0xa4#8, 0xe7#8, 0x05#8⟩ fips197C3Sched.rk2 = ⟨0x18#8, 0x59#8, 0xfb#8, 0xc2#8, 0x8a#8, 0x1c#8, 0x00#8, 0xa0#8, 0x78#8, 0xed#8, 0x8a#8, 0xad#8, 0xc4#8, 0x2f#8, 0x61#8, 0x09#8⟩ := rfl
  have h3 : aesEncRound ⟨0x18#8, 0x59#8, 0xfb#8, 0xc2#8, 0x8a#8, 0x1c#8, 0x00#8, 0xa0#8, 0x78#8, 0xed#8, 0x8a#8, 0xad#8, 0xc4#8, 0x2f#8, 0x61#8, 0x09#8⟩ fips197C3Sched.rk3 = ⟨0x97#8, 0x5c#8, 0x66#8, 0xc1#8, 0xcb#8, 0x9f#8, 0x3f#8, 0xa8#8, 0xa9#8, 0x3a#8, 0x28#8, 0xdf#8, 0x8e#8, 0xe1#8, 0x0f#8, 0x63#8⟩ := rfl
  have h4 : aesEncRound ⟨0x97#8, 0x5c#8, 0x66#8, 0xc1#8, 0xcb#8, 0x9f#8, 0x3f#8, 0xa8#8, 0xa9#8, 0x3a#8, 0x28#8, 0xdf#8, 0x8e#8, 0xe1#8, 0x0f#8, 0x63#8⟩ fips197C3Sched.rk4 = ⟨0x1c#8, 0x05#8, 0xf2#8, 0x71#8, 0xa4#8, 0x17#8, 0xe0#8, 0x4f#8, 0xf9#8, 0x21#8, 0xc5#8, 0xc1#8, 0x04#8, 0x70#8, 0x15#8, 0x54#8⟩ := rfl
  have h5 : aesEncRound ⟨0x1c#8, 0x05#8, 0xf2#8, 0x71#8, 0xa4#8, 0x17#8, 0xe0#8, 0x4f#8, 0xf9#8, 0x21#8, 0xc5#8, 0xc1#8, 0x04#8, 0x70#8, 0x15#8, 0x54#8⟩ fips197C3Sched.rk5 = ⟨0xc3#8, 0x57#8, 0xaa#8, 0xe1#8, 0x1b#8, 0x45#8, 0xb7#8, 0xb0#8, 0xa2#8, 0xc7#8, 0xbd#8, 0x28#8, 0xa8#8, 0xdc#8, 0x99#8, 0xfa#8⟩ := rfl
  have h6 : aesEncRound ⟨0xc3#8, 0x57#8, 0xaa#8, 0xe1#8, 0x1b#8, 0x45#8, 0xb7#8, 0xb0#8, 0xa2#8, 0xc7#8, 0xbd#8, 0x28#8, 0xa8#8, 0xdc#8, 0x99#8, 0xfa#8⟩ fips197C3Sched.rk6 = ⟨0x7f#8, 0x07#8, 0x41#8, 0x43#8, 0xcb#8, 0x4e#8, 0x24#8, 0x3e#8, 0xc1#8, 0x0c#8, 0x81#8, 0x5d#8, 0x83#8, 0x75#8, 0xd5#8, 0x4c#8⟩ := rfl
  have h7 : aesEncRound ⟨0x7f#8, 0x07#8, 0x41#8, 0x43#8, 0xcb#8, 0x4e#8, 0x24#8, 0x3e#8, 0xc1#8, 0x0c#8, 0x81#8, 0x5d#8, 0x83#8, 0x75#8, 0xd5#8, 0x4c#8⟩ fips197C3Sched.rk7 = ⟨0xd6#8, 0x53#8, 0xa4#8, 0x69#8, 0x6c#8, 0xa0#8, 0xbc#8, 0x0f#8, 0x5a#8, 0xca#8, 0xab#8, 0x5d#8, 0xb9#8, 0x6c#8, 0x5e#8, 0x7d#8⟩ := rfl
  have h8 : aesEncRound ⟨0xd6#8, 0x53#8, 0xa4#8, 0x69#8, 0x6c#8, 0xa0#8, 0xbc#8, 0x0f#8, 0x5a#8, 0xca#8, 0xab#8, 0x5d#8, 0xb9#8, 0x6c#8, 0x5e#8, 0x7d#8⟩ fips197C3Sched.rk8 = ⟨0x5a#8, 0xa8#8, 0x58#8, 0x39#8, 0x5f#8, 0xd2#8, 0x8d#8, 0x7d#8, 0x05#8, 0xe1#8, 0xa3#8, 0x88#8, 0x68#8, 0xf3#8, 0xb9#8, 0xc5#8⟩ := rfl
  have h9 : aesEncRound ⟨0x5a#8, 0xa8#8, 0x58#8, 0x39#8, 0x5f#8, 0xd2#8, 0x8d#8, 0x7d#8, 0x05#8, 0xe1#8, 0xa3#8, 0x88#8, 0x68#8, 0xf3#8, 0xb9#8, 0xc5#8⟩ fips197C3Sched.rk9 = ⟨0x4a#8, 0x82#8, 0x48#8, 0x51#8, 0xc5#8, 0x7e#8, 0x7e#8, 0x47#8, 0x64#8, 0x3d#8, 0xe5#8, 0x0c#8, 0x2a#8, 0xf3#8, 0xe8#8, 0xc9#8⟩ := rfl
  have h10 : aesEncRound ⟨0x4a#8, 0x82#8, 0x48#8, 0x51#8, 0xc5#8, 0x7e#8, 0x7e#8, 0x47#8, 0x64#8, 0x3d#8, 0xe5#8, 0x0c#8, 0x2a#8, 0xf3#8, 0xe8#8, 0xc9#8⟩ fips197C3Sched.rk10 = ⟨0xc1#8, 0x49#8, 0x07#8, 0xf6#8, 0xca#8, 0x3b#8, 0x3a#8, 0xa0#8, 0x70#8, 0xe9#8, 0xaa#8, 0x31#8, 0x3b#8, 0x52#8, 0xb5#8, 0xec#8⟩ := rfl
  have h11 : aesEncRound ⟨0xc1#8, 0x49#8, 0x07#8, 0xf6#8, 0xca#8, 0x3b#8, 0x3a#8, 0xa0#8, 0x70#8, 0xe9#8, 0xaa#8, 0x31#8, 0x3b#8, 0x52#8, 0xb5#8, 0xec#8⟩ fips197C3Sched.rk11 = ⟨0x5f#8, 0x9c#8, 0x6a#8, 0xbf#8, 0xba#8, 0xc6#8, 0x34#8, 0xaa#8, 0x50#8, 0x40#8, 0x9f#8, 0xa7#8, 0x66#8, 0x67#8, 0x76#8, 0x53#8⟩ := rfl
  have h12 : aesEncRound ⟨0x5f#8, 0x9c#8, 0x6a#8, 0xbf#8, 0xba#8, 0xc6#8, 0x34#8, 0xaa#8, 0x50#8, 0x40#8, 0x9f#8, 0xa7#8, 0x66#8, 0x67#8, 0x76#8, 0x53#8⟩ fips197C3Sched.rk12 = ⟨0x51#8, 0x66#8, 0x04#8, 0x95#8, 0x43#8, 0x53#8, 0x95#8, 0x03#8, 0x14#8, 0xfb#8, 0x86#8, 0xe4#8, 0x01#8, 0x92#8, 0x25#8, 0x21#8⟩ := rfl
  have h13 : aesEncRound ⟨0x51#8, 0x66#8, 0x04#8, 0x95#8, 0x43#8, 0x53#8, 0x95#8, 0x03#8, 0x14#8, 0xfb#8, 0x86#8, 0xe4#8, 0x01#8, 0x92#8, 0x25#8, 0x21#8⟩ fips197C3Sched.rk13 = ⟨0x62#8, 0x7b#8, 0xce#8, 0xb9#8, 0x99#8, 0x9d#8, 0x5a#8, 0xaa#8, 0xc9#8, 0x45#8, 0xec#8, 0xf4#8, 0x23#8, 0xf5#8, 0x6d#8, 0xa5#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0x62#8, 0x7b#8, 0xce#8, 0xb9#8, 0x99#8, 0x9d#8, 0x5a#8, 0xaa#8, 0xc9#8, 0x45#8, 0xec#8, 0xf4#8, 0x23#8, 0xf5#8, 0x6d#8, 0xa5#8⟩ fips197C3Sched.rk14 = ⟨0x8e#8, 0xa2#8, 0xb7#8, 0xca#8, 0x51#8, 0x67#8, 0x45#8, 0xbf#8, 0xea#8, 0xfc#8, 0x49#8, 0x90#8, 0x4b#8, 0x49#8, 0x60#8, 0x89#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

theorem aes256_fips197_c3_encrypt :
    aes256EncryptBlock fips197C3Key fips197C3Pt = some fips197C3Ct := by
  unfold aes256EncryptBlock
  rw [fips197C3_expand_eq]
  exact congrArg some fips197C3_enc_eq

theorem aes256_fips197_c3_decrypt :
    aes256DecryptBlock fips197C3Key fips197C3Ct = some fips197C3Pt := by
  have h := aes256DecryptBlock_encryptBlock fips197C3Key fips197C3Pt rfl
  rw [aes256_fips197_c3_encrypt] at h
  exact h

def gf128R : BitVec 128 := 0xe1000000000000000000000000000000#128

def gf128One : BitVec 128 := 0x80000000000000000000000000000000#128

def gf128Mod : Nat := 0x100000000000000000000000000000000

def gf128Add (x y : BitVec 128) : BitVec 128 := x ^^^ y

def gf128MulLoop : Nat → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128 × BitVec 128
  | 0, x, z, v => (x, z, v)
  | n + 1, x, z, v =>
    let xBit := Nat.ble 0x80000000000000000000000000000000 x.toNat
    let z' := if xBit then z ^^^ v else z
    let vLsb := (v.toNat % 2) == 1
    let vHalf := BitVec.ofNat 128 (v.toNat / 2)
    let v' := if vLsb then vHalf ^^^ gf128R else vHalf
    let x' := BitVec.ofNat 128 ((x.toNat * 2) % gf128Mod)
    if x'.toNat < gf128Mod && z'.toNat < gf128Mod && v'.toNat < gf128Mod then
      gf128MulLoop n x' z' v'
    else
      (x', z', v')

def gf128Mul (x y : BitVec 128) : BitVec 128 :=
  let (x1, z1, v1) := gf128MulLoop 64 x 0#128 y
  if x1.toNat < gf128Mod && z1.toNat < gf128Mod && v1.toNat < gf128Mod then
    (gf128MulLoop 64 x1 z1 v1).2.1
  else
    z1

theorem gf128Add_self (x : BitVec 128) : gf128Add x x = 0#128 := BitVec.xor_self

theorem gf128Add_comm (x y : BitVec 128) : gf128Add x y = gf128Add y x := BitVec.xor_comm x y

theorem gf128Add_assoc (x y z : BitVec 128) :
    gf128Add (gf128Add x y) z = gf128Add x (gf128Add y z) := BitVec.xor_assoc x y z

theorem gf128Add_zero_left (x : BitVec 128) : gf128Add 0#128 x = x := BitVec.zero_xor

theorem gf128Add_zero_right (x : BitVec 128) : gf128Add x 0#128 = x := BitVec.xor_zero

private theorem bv128_ext_lsb (a b : BitVec 128) (h : ∀ i, i < 128 → a.getLsbD i = b.getLsbD i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

private theorem gf128_ble_eq_msb (x : BitVec 128) :
    Nat.ble 0x80000000000000000000000000000000 x.toNat = x.getLsbD 127 := by
  change Nat.ble 0x80000000000000000000000000000000 x.toNat = x.toNat.testBit 127
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : x.toNat < 2 ^ 128 := x.isLt
  have hpow : 0x80000000000000000000000000000000 = 2 ^ 127 := by decide
  rw [hpow]
  by_cases h : 2 ^ 127 ≤ x.toNat
  · have hb : Nat.ble (2 ^ 127) x.toNat = true := Nat.ble_eq.mpr h
    have hd : x.toNat / 2 ^ 127 = 1 := by
      have h1 : 1 ≤ x.toNat / 2 ^ 127 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      have h2 : x.toNat / 2 ^ 127 < 2 := Nat.div_lt_of_lt_mul (by
        have : 2 ^ 127 * 2 = 2 ^ 128 := by rw [← Nat.pow_succ]
        omega)
      omega
    simp [hb, hd]
  · have hb : Nat.ble (2 ^ 127) x.toNat = false := by
      cases hc : Nat.ble (2 ^ 127) x.toNat
      · rfl
      · exact absurd (Nat.ble_eq.mp hc) h
    have hd : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hb, hd]

private theorem gf128_lsb_eq (v : BitVec 128) :
    ((v.toNat % 2) == 1) = v.getLsbD 0 := by
  change ((v.toNat % 2) == 1) = v.toNat.testBit 0
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp [BEq.beq]

private theorem gf128_half_eq (v : BitVec 128) :
    BitVec.ofNat 128 (v.toNat / 2) = v >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]

private theorem gf128_dbl_eq (x : BitVec 128) :
    BitVec.ofNat 128 ((x.toNat * 2) % gf128Mod) = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp [gf128Mod]

private theorem bv128_shl_shl (x : BitVec 128) (m n : Nat) :
    (x <<< m) <<< n = x <<< (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]

private theorem bv128_shr_shr (x : BitVec 128) (m n : Nat) :
    (x >>> m) >>> n = x >>> (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private instance : Std.Associative (α := BitVec 128) (· ^^^ ·) := ⟨BitVec.xor_assoc⟩
private instance : Std.Commutative (α := BitVec 128) (· ^^^ ·) := ⟨BitVec.xor_comm⟩

private theorem gf128MulLoop_succ (n : Nat) (x z v : BitVec 128) :
    gf128MulLoop (n + 1) x z v =
      let z' := if x.getLsbD 127 then z ^^^ v else z
      let v' := if v.getLsbD 0 then (v >>> 1) ^^^ gf128R else v >>> 1
      gf128MulLoop n (x <<< 1) z' v' := by
  have hz : ∀ a : BitVec 128, a.toNat < gf128Mod := fun a => a.isLt
  rw [gf128MulLoop.eq_2]
  simp only [gf128_ble_eq_msb, gf128_lsb_eq, gf128_half_eq, gf128_dbl_eq, hz,
    decide_true, Bool.and_self, ↓reduceIte]

private theorem gf128MulLoop_zero_x (n : Nat) (z v : BitVec 128) :
    gf128MulLoop n 0#128 z v = (0#128, z, (gf128MulLoop n 0#128 z v).2.2) := by
  induction n generalizing z v with
  | zero => rfl
  | succ n ih =>
    rw [gf128MulLoop_succ]
    simp only [BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte, BitVec.zero_shiftLeft]
    exact ih z _

theorem gf128Mul_zero_left (y : BitVec 128) : gf128Mul 0#128 y = 0#128 := by
  have hz : ∀ a : BitVec 128, a.toNat < gf128Mod := fun a => a.isLt
  unfold gf128Mul
  simp only [hz, decide_true, Bool.and_self, ↓reduceIte]
  rw [gf128MulLoop_zero_x 64 0#128 y]
  rw [gf128MulLoop_zero_x 64 0#128 _]

private theorem gf128MulLoop_zero_v (n : Nat) (x z : BitVec 128) :
    gf128MulLoop n x z 0#128 = (x <<< n, z, 0#128) := by
  induction n generalizing x z with
  | zero => simp [gf128MulLoop]
  | succ n ih =>
    rw [gf128MulLoop_succ]
    simp only [BitVec.xor_zero, ite_self, BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte,
      BitVec.zero_ushiftRight]
    rw [ih (x <<< 1) z, bv128_shl_shl]
    have : 1 + n = n + 1 := by omega
    rw [this]

theorem gf128Mul_zero_right (x : BitVec 128) : gf128Mul x 0#128 = 0#128 := by
  have hz : ∀ a : BitVec 128, a.toNat < gf128Mod := fun a => a.isLt
  unfold gf128Mul
  simp only [hz, decide_true, Bool.and_self, ↓reduceIte, gf128MulLoop_zero_v]

theorem gf128Mul_one_left (y : BitVec 128) : gf128Mul gf128One y = y := by
  have hz : ∀ a : BitVec 128, a.toNat < gf128Mod := fun a => a.isLt
  unfold gf128Mul
  simp only [hz, decide_true, Bool.and_self, ↓reduceIte]
  have h1 := gf128MulLoop_succ 63 gf128One 0#128 y
  have hb : gf128One.getLsbD 127 = true := by
    rw [← gf128_ble_eq_msb]; decide
  have hs : gf128One <<< 1 = 0#128 := by
    apply BitVec.eq_of_toNat_eq; decide
  dsimp only at h1
  rw [hb, ite_eq_left rfl, BitVec.zero_xor, hs] at h1
  rw [h1]
  rw [gf128MulLoop_zero_x 63 y _]
  rw [gf128MulLoop_zero_x 64 y _]

private theorem gf128ShiftOne (k : Nat) (hk : k < 127) :
    (if (gf128One >>> k).getLsbD 0 then ((gf128One >>> k) >>> 1) ^^^ gf128R else (gf128One >>> k) >>> 1) =
    gf128One >>> (k + 1) := by
  have hbit : (gf128One >>> k).getLsbD 0 = false := by
    rw [BitVec.getLsbD_ushiftRight]
    unfold gf128One
    rw [BitVec.getLsbD_ofNat]
    have heq : 0x80000000000000000000000000000000 = 2 ^ 127 := by decide
    rw [heq, Nat.testBit_two_pow]
    have hne : ¬ (127 = k) := by omega
    simp [hne]
  simp only [hbit, Bool.false_eq_true, ↓reduceIte, bv128_shr_shr]

private theorem gf128MulLoop_one_right (n : Nat) (x : BitVec 128) (k : Nat)
    (hk : k + n ≤ 128) (z : BitVec 128) :
    (gf128MulLoop n x z (gf128One >>> k)).1 = x <<< n ∧
    (gf128MulLoop n x z (gf128One >>> k)).2.1 =
      BitVec.ofNat 128 (z.toNat ^^^ ((x.toNat >>> (128 - n)) <<< (128 - k - n))) ∧
    (k + n < 128 → (gf128MulLoop n x z (gf128One >>> k)).2.2 = gf128One >>> (k + n)) := by
  induction n generalizing x k z with
  | zero =>
    have hzero : x.toNat >>> 128 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt x.isLt
    refine ⟨?_, ?_, ?_⟩
    · simp [gf128MulLoop]
    · change z = BitVec.ofNat 128 (z.toNat ^^^ ((x.toNat >>> 128) <<< (128 - k - 0)))
      rw [hzero, Nat.zero_shiftLeft, Nat.xor_zero]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · intro _; simp [gf128MulLoop]
  | succ n ih =>
    have hstep_fst : (gf128MulLoop (n + 1) x z (gf128One >>> k)).1 = x <<< (n + 1) := by
      rw [gf128MulLoop_succ]
      dsimp only
      by_cases hkn : k < 127
      · rw [gf128ShiftOne k hkn]
        have := (ih (x <<< 1) (k + 1) (by omega)
          (if x.getLsbD 127 then z ^^^ gf128One >>> k else z)).1
        rw [bv128_shl_shl] at this
        have hadd : 1 + n = n + 1 := by omega
        rwa [hadd] at this
      · have hk127 : k = 127 := by omega
        have hn0 : n = 0 := by omega
        subst hk127; subst hn0; rfl
    refine ⟨hstep_fst, ?_, ?_⟩
    · rw [gf128MulLoop_succ]
      dsimp only
      have hres_z :
          (gf128MulLoop n (x <<< 1)
            (if x.getLsbD 127 then z ^^^ gf128One >>> k else z)
            (if (gf128One >>> k).getLsbD 0 then gf128One >>> k >>> 1 ^^^ gf128R else gf128One >>> k >>> 1)).2.1 =
          BitVec.ofNat 128 ((if x.getLsbD 127 then z ^^^ gf128One >>> k else z).toNat ^^^
            (((x <<< 1).toNat >>> (128 - n)) <<< (128 - (k + 1) - n))) := by
        cases n with
        | zero =>
          have hzero : (x <<< 1).toNat >>> 128 = 0 := by
            rw [Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt (x <<< 1).isLt
          change (if x.getLsbD 127 then z ^^^ gf128One >>> k else z) =
            BitVec.ofNat 128 ((if x.getLsbD 127 then z ^^^ gf128One >>> k else z).toNat ^^^
              (((x <<< 1).toNat >>> 128) <<< (128 - (k + 1) - 0)))
          rw [hzero, Nat.zero_shiftLeft, Nat.xor_zero]
          simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        | succ m =>
          have hlt127 : k < 127 := by omega
          rw [gf128ShiftOne k hlt127]
          exact (ih (x <<< 1) (k + 1) (by omega) _).2.1
      rw [hres_z]
      apply bv128_ext_lsb
      intro i hi
      have hgf1 : ∀ j, gf128One.toNat.testBit (k + j) = decide (j = 127 - k) := by
        intro j
        change (0x80000000000000000000000000000000).testBit (k + j) = decide (j = 127 - k)
        have heq : 0x80000000000000000000000000000000 = 2 ^ 127 := by decide
        rw [heq, Nat.testBit_two_pow]
        apply decide_eq_decide.mpr
        omega
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_xor,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, BitVec.toNat_shiftLeft,
        Nat.testBit_mod_two_pow]
      have hlo : 128 - (k + 1) - n = 128 - k - (n + 1) := by omega
      rw [hlo]
      cases hx : x.getLsbD 127
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases htop : i = 127 - k
        · subst htop
          have hfalse : x.toNat.testBit 127 = false := hx
          have hc1 : 128 - k - (n + 1) ≤ 127 - k := by omega
          have hc2 : 128 - (n + 1) + (127 - k - (128 - k - (n + 1))) = 127 := by omega
          have hge : 128 - n + (127 - k - (128 - k - (n + 1))) = 128 := by omega
          simp only [hc1, decide_true, Bool.true_and, hc2, hfalse, Bool.xor_false, hge,
            Nat.lt_irrefl, decide_false, Bool.false_and]
        · by_cases hrange : 128 - k - (n + 1) ≤ i
          · by_cases hlt_top : i < 127 - k
            · have hlt1 : 128 - n + (i - (128 - k - (n + 1))) < 128 := by omega
              have hlt2 : 128 - n + (i - (128 - k - (n + 1))) - 1 = 128 - (n + 1) + (i - (128 - k - (n + 1))) := by omega
              have hge1 : 1 ≤ 128 - n + (i - (128 - k - (n + 1))) := by omega
              simp [hrange, hlt1, hge1, hlt2]
            · have hgt2 : 128 ≤ 127 - n + (i - (128 - k - (n + 1))) := by omega
              have hxt : x.toNat.testBit (127 - n + (i - (128 - k - (n + 1)))) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hgt2))
              have hnf : ¬ 128 - n + (i - (128 - k - (n + 1))) < 128 := by omega
              simp [hrange, hxt, hnf]
          · simp [hrange]
      · simp only [↓reduceIte, BitVec.toNat_xor, Nat.testBit_xor, BitVec.toNat_ushiftRight,
          Nat.testBit_shiftRight]
        rw [hgf1 i]
        by_cases htop : i = 127 - k
        · subst htop
          have htrue : x.toNat.testBit 127 = true := hx
          have hc1 : 128 - k - (n + 1) ≤ 127 - k := by omega
          have hc2 : 128 - (n + 1) + (127 - k - (128 - k - (n + 1))) = 127 := by omega
          have hge : 128 - n + (127 - k - (128 - k - (n + 1))) = 128 := by omega
          simp only [hc1, decide_true, Bool.true_and, hc2, hge, htrue, Nat.lt_irrefl,
            decide_false, Bool.false_and, Bool.xor_false]
        · by_cases hrange : 128 - k - (n + 1) ≤ i
          · by_cases hlt_top : i < 127 - k
            · have hlt1 : 128 - n + (i - (128 - k - (n + 1))) < 128 := by omega
              have hlt2 : 128 - n + (i - (128 - k - (n + 1))) - 1 = 128 - (n + 1) + (i - (128 - k - (n + 1))) := by omega
              have hge1 : 1 ≤ 128 - n + (i - (128 - k - (n + 1))) := by omega
              simp [htop, hrange, hlt1, hge1, hlt2]
            · have hgt2 : 128 ≤ 127 - n + (i - (128 - k - (n + 1))) := by omega
              have hxt : x.toNat.testBit (127 - n + (i - (128 - k - (n + 1)))) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hgt2))
              have hnf : ¬ 128 - n + (i - (128 - k - (n + 1))) < 128 := by omega
              simp [htop, hrange, hxt, hnf]
          · simp [htop, hrange]
    · intro hlt128
      rw [gf128MulLoop_succ]
      dsimp only
      have hlt127 : k < 127 := by omega
      rw [gf128ShiftOne k hlt127]
      have h := (ih (x <<< 1) (k + 1) (by omega)
        (if x.getLsbD 127 then z ^^^ gf128One >>> k else z)).2.2 (by omega)
      have hadd : k + 1 + n = k + (n + 1) := by omega
      rwa [hadd] at h

theorem gf128Mul_one_right (x : BitVec 128) : gf128Mul x gf128One = x := by
  have hz : ∀ a : BitVec 128, a.toNat < gf128Mod := fun a => a.isLt
  unfold gf128Mul
  simp only [hz, decide_true, Bool.and_self, ↓reduceIte]
  have ⟨hx1, hz1, hv1⟩ := gf128MulLoop_one_right 64 x 0 (by omega) 0#128
  have hv1' : (gf128MulLoop 64 x 0#128 gf128One).2.2 = gf128One >>> 64 := hv1 (by omega)
  simp only [BitVec.ushiftRight_zero] at hx1 hz1
  simp only [BitVec.toNat_zero, Nat.zero_xor] at hz1
  rw [hx1, hz1, hv1']
  have h2 := (gf128MulLoop_one_right 64 (x <<< 64) 64 (by omega)
    (BitVec.ofNat 128 ((x.toNat >>> 64) <<< 64))).2.1
  rw [h2]
  apply bv128_ext_lsb
  intro i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, BitVec.toNat_shiftLeft,
    Nat.testBit_mod_two_pow]
  have hlt_l : (x.toNat >>> 64) <<< 64 < 2 ^ 128 := by
    rw [Nat.shiftLeft_eq]
    have : x.toNat >>> 64 < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by
        have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
        omega)
    have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_l, Nat.testBit_shiftLeft]
  change (xor (decide (64 ≤ i) && (x.toNat >>> 64).testBit (i - 64))
    (decide (0 ≤ i) && (decide (64 + i < 128) && (decide (64 ≤ 64 + i) && x.toNat.testBit (64 + i - 64))))) =
    x.toNat.testBit i
  by_cases h64 : i < 64
  · have hge : ¬ 64 ≤ i := by omega
    have hlt128 : 64 + i < 128 := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hge, hlt128, hsub]
  · have hge : 64 ≤ i := by omega
    have hge128 : ¬ 64 + i < 128 := by omega
    have hsub : 64 + (i - 64) = i := by omega
    simp [hge, hge128, Nat.testBit_shiftRight, hsub]

private theorem gf128MulLoop_fst (n : Nat) (x z v : BitVec 128) :
    (gf128MulLoop n x z v).1 = x <<< n := by
  induction n generalizing x z v with
  | zero => simp [gf128MulLoop]
  | succ n ih =>
    rw [gf128MulLoop_succ, ih, bv128_shl_shl]
    congr 1; omega

private theorem gf128MulLoop_snd_indep (n : Nat) (x1 x2 z1 z2 v : BitVec 128) :
    (gf128MulLoop n x1 z1 v).2.2 = (gf128MulLoop n x2 z2 v).2.2 := by
  induction n generalizing x1 x2 z1 z2 v with
  | zero => rfl
  | succ n ih =>
    simp only [gf128MulLoop_succ]
    exact ih _ _ _ _ _

private theorem gf128MulLoop_xor_left (n : Nat) (x1 x2 z1 z2 v : BitVec 128) :
    (gf128MulLoop n (x1 ^^^ x2) (z1 ^^^ z2) v).2.1 =
    (gf128MulLoop n x1 z1 v).2.1 ^^^ (gf128MulLoop n x2 z2 v).2.1 := by
  induction n generalizing x1 x2 z1 z2 v with
  | zero => rfl
  | succ n ih =>
    simp only [gf128MulLoop_succ, BitVec.getLsbD_xor]
    have hsh : (x1 ^^^ x2) <<< 1 = (x1 <<< 1) ^^^ (x2 <<< 1) := by
      apply bv128_ext_lsb; intro i hi
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
      by_cases h0 : i < 1 <;> simp [h0]
    have hstep :
        (if xor (x1.getLsbD 127) (x2.getLsbD 127) then (z1 ^^^ z2) ^^^ v else z1 ^^^ z2) =
        (if x1.getLsbD 127 then z1 ^^^ v else z1) ^^^ (if x2.getLsbD 127 then z2 ^^^ v else z2) := by
      cases x1.getLsbD 127 <;> cases x2.getLsbD 127
      · rfl
      · simp only [Bool.false_xor, Bool.false_eq_true, ite_true, ite_false]; ac_rfl
      · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; ac_rfl
      · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
        have : (z1 ^^^ v) ^^^ (z2 ^^^ v) = z1 ^^^ z2 := by
          have h1 : (z1 ^^^ v) ^^^ (z2 ^^^ v) = (z1 ^^^ z2) ^^^ (v ^^^ v) := by ac_rfl
          rw [h1, BitVec.xor_self, BitVec.xor_zero]
        exact this.symm
    rw [hsh, hstep]
    exact ih _ _ _ _ _

theorem gf128Mul_xor_left (x1 x2 y : BitVec 128) :
    gf128Mul (x1 ^^^ x2) y = gf128Mul x1 y ^^^ gf128Mul x2 y := by
  have hz : ∀ a : BitVec 128, a.toNat < gf128Mod := fun a => a.isLt
  unfold gf128Mul
  simp only [hz, decide_true, Bool.and_self, ↓reduceIte]
  have hf := gf128MulLoop_xor_left 64 x1 x2 0#128 0#128 y
  simp only [BitVec.zero_xor] at hf
  have hsh : (x1 ^^^ x2) <<< 64 = (x1 <<< 64) ^^^ (x2 <<< 64) := by
    apply bv128_ext_lsb; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
    by_cases h0 : i < 64 <;> simp [h0]
  have hx1 := gf128MulLoop_fst 64 x1 0#128 y
  have hx2 := gf128MulLoop_fst 64 x2 0#128 y
  have hxx := gf128MulLoop_fst 64 (x1 ^^^ x2) 0#128 y
  have hs1 := gf128MulLoop_snd_indep 64 (x1 ^^^ x2) x1 0#128 0#128 y
  have hs2 := gf128MulLoop_snd_indep 64 x2 x1 0#128 0#128 y
  rw [hf, hxx, hsh, ← hx1, ← hx2, hs1, ← hs2]
  exact gf128MulLoop_xor_left 64 _ _ _ _ _

private theorem bv128_xor_zip4 (a b c d : BitVec 128) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply bv128_ext_lsb; intro i _; simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem gf128_step_v_xor (v1 v2 : BitVec 128) :
    (if xor (v1.getLsbD 0) (v2.getLsbD 0) then ((v1 ^^^ v2) >>> 1) ^^^ gf128R else (v1 ^^^ v2) >>> 1) =
    (if v1.getLsbD 0 then (v1 >>> 1) ^^^ gf128R else v1 >>> 1) ^^^
    (if v2.getLsbD 0 then (v2 >>> 1) ^^^ gf128R else v2 >>> 1) := by
  have hshr : (v1 ^^^ v2) >>> 1 = (v1 >>> 1) ^^^ (v2 >>> 1) := by
    apply bv128_ext_lsb; intro i _
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
  cases h1 : v1.getLsbD 0 <;> cases h2 : v2.getLsbD 0
  · simp [hshr]
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, hshr]; ac_rfl
  · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hshr]; ac_rfl
  · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshr]
    rw [bv128_xor_zip4, BitVec.xor_self, BitVec.xor_zero]

private theorem gf128MulLoop_xor_right (n : Nat) (x z1 z2 v1 v2 : BitVec 128) :
    (gf128MulLoop n x (z1 ^^^ z2) (v1 ^^^ v2)).2.1 =
    (gf128MulLoop n x z1 v1).2.1 ^^^ (gf128MulLoop n x z2 v2).2.1 := by
  induction n generalizing x z1 z2 v1 v2 with
  | zero => rfl
  | succ n ih =>
    simp only [gf128MulLoop_succ, BitVec.getLsbD_xor]
    have hz' :
        (if x.getLsbD 127 then (z1 ^^^ z2) ^^^ (v1 ^^^ v2) else z1 ^^^ z2) =
        (if x.getLsbD 127 then z1 ^^^ v1 else z1) ^^^ (if x.getLsbD 127 then z2 ^^^ v2 else z2) := by
      cases x.getLsbD 127
      · rfl
      · exact bv128_xor_zip4 z1 z2 v1 v2
    rw [hz', gf128_step_v_xor]
    exact ih _ _ _ _ _

private theorem gf128MulLoop_snd_xor (n : Nat) (x z z1 z2 v1 v2 : BitVec 128) :
    (gf128MulLoop n x z (v1 ^^^ v2)).2.2 =
    (gf128MulLoop n x z1 v1).2.2 ^^^ (gf128MulLoop n x z2 v2).2.2 := by
  induction n generalizing x z z1 z2 v1 v2 with
  | zero => rfl
  | succ n ih =>
    simp only [gf128MulLoop_succ, BitVec.getLsbD_xor, gf128_step_v_xor]
    exact ih _ _ _ _ _ _

theorem gf128Mul_xor_right (x y1 y2 : BitVec 128) :
    gf128Mul x (y1 ^^^ y2) = gf128Mul x y1 ^^^ gf128Mul x y2 := by
  have hz : ∀ a : BitVec 128, a.toNat < gf128Mod := fun a => a.isLt
  unfold gf128Mul
  simp only [hz, decide_true, Bool.and_self, ↓reduceIte]
  have hf := gf128MulLoop_xor_right 64 x 0#128 0#128 y1 y2
  simp only [BitVec.zero_xor] at hf
  have hx1 := gf128MulLoop_fst 64 x 0#128 y1
  have hx2 := gf128MulLoop_fst 64 x 0#128 y2
  have hx := gf128MulLoop_fst 64 x 0#128 (y1 ^^^ y2)
  have hs := gf128MulLoop_snd_xor 64 x 0#128 0#128 0#128 y1 y2
  rw [hf, hs, hx, hx1, hx2]
  have hfinal := gf128MulLoop_xor_right 64 (x <<< 64)
    (gf128MulLoop 64 x 0#128 y1).2.1
    (gf128MulLoop 64 x 0#128 y2).2.1
    (gf128MulLoop 64 x 0#128 y1).2.2
    (gf128MulLoop 64 x 0#128 y2).2.2
  rw [hfinal]

def ghashBlocks (h : BitVec 128) (acc : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => acc
  | blk :: rest => ghashBlocks h (gf128Mul (acc ^^^ blk) h) rest

theorem ghashBlocks_nil (h acc : BitVec 128) : ghashBlocks h acc [] = acc := rfl

theorem ghashBlocks_cons (h acc blk : BitVec 128) (rest : List (BitVec 128)) :
    ghashBlocks h acc (blk :: rest) = ghashBlocks h (gf128Mul (acc ^^^ blk) h) rest := rfl

theorem ghashBlocks_append (h acc : BitVec 128) (bs1 bs2 : List (BitVec 128)) :
    ghashBlocks h acc (bs1 ++ bs2) = ghashBlocks h (ghashBlocks h acc bs1) bs2 := by
  induction bs1 generalizing acc with
  | nil => rfl
  | cons blk rest ih => simp [ghashBlocks, ih]

theorem ghashBlocks_zero_key (acc : BitVec 128) (bs : List (BitVec 128))
    (hne : bs ≠ []) : ghashBlocks 0#128 acc bs = 0#128 := by
  have haux : ∀ (r : List (BitVec 128)), ghashBlocks 0#128 0#128 r = 0#128 := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simp only [ghashBlocks, BitVec.zero_xor, gf128Mul_zero_right, ih]
  cases bs with
  | nil => exact absurd rfl hne
  | cons blk rest =>
    simp only [ghashBlocks, gf128Mul_zero_right, haux]

def gcmPad16 (bs : List (BitVec 8)) : List (BitVec 8) :=
  let r := bs.length % 16
  if r = 0 then bs else bs ++ List.replicate (16 - r) 0#8

private def gcmPow256Nat : Nat → Nat
  | 0 => 1
  | 1 => 0x100
  | 2 => 0x10000
  | 3 => 0x1000000
  | 4 => 0x100000000
  | 5 => 0x10000000000
  | 6 => 0x1000000000000
  | _ => 0x100000000000000

def gcmBe64 (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 ((n / 0x100000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x1000000000000) % 256),
   BitVec.ofNat 8 ((n / 0x10000000000) % 256),
   BitVec.ofNat 8 ((n / 0x100000000) % 256),
   BitVec.ofNat 8 ((n / 0x1000000) % 256),
   BitVec.ofNat 8 ((n / 0x10000) % 256),
   BitVec.ofNat 8 ((n / 0x100) % 256),
   BitVec.ofNat 8 (n % 256)]

def gcmFormatAuthData (aad ct : List (BitVec 8)) : List (BitVec 8) :=
  gcmPad16 aad ++ gcmPad16 ct ++ gcmBe64 (aad.length * 8) ++ gcmBe64 (ct.length * 8)

theorem gcmPad16_length_mod_16 (bs : List (BitVec 8)) : (gcmPad16 bs).length % 16 = 0 := by
  unfold gcmPad16
  dsimp only
  split
  · assumption
  · simp only [List.length_append, List.length_replicate]; omega

theorem gcmPad16_length_ge (bs : List (BitVec 8)) : bs.length ≤ (gcmPad16 bs).length := by
  unfold gcmPad16
  dsimp only
  split <;> simp [List.length_append, List.length_replicate]

theorem gcmPad16_length_lt (bs : List (BitVec 8)) : (gcmPad16 bs).length < bs.length + 16 := by
  unfold gcmPad16
  dsimp only
  split <;> simp [List.length_append, List.length_replicate] <;> omega

theorem gcmPad16_take (bs : List (BitVec 8)) : (gcmPad16 bs).take bs.length = bs := by
  unfold gcmPad16
  dsimp only
  split
  · simp
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem gcmBe64_length (n : Nat) : (gcmBe64 n).length = 8 := rfl

private theorem gcmBe64_reconstruct (n : Nat) (hn : n < 2 ^ 64) :
    ((n / 0x100000000000000) % 256) * 0x100000000000000 +
    ((n / 0x1000000000000) % 256) * 0x1000000000000 +
    ((n / 0x10000000000) % 256) * 0x10000000000 +
    ((n / 0x100000000) % 256) * 0x100000000 +
    ((n / 0x1000000) % 256) * 0x1000000 +
    ((n / 0x10000) % 256) * 0x10000 +
    ((n / 0x100) % 256) * 0x100 +
    (n % 256) = n := by
  omega

theorem gcmBe64_injective_lt (m n : Nat) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64)
    (heq : gcmBe64 m = gcmBe64 n) : m = n := by
  unfold gcmBe64 at heq
  simp only [List.cons.injEq, and_true] at heq
  obtain ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩ := heq
  have e7 : (m / 0x100000000000000) % 256 = (n / 0x100000000000000) % 256 := by
    have := congrArg BitVec.toNat h7; simpa [BitVec.toNat_ofNat] using this
  have e6 : (m / 0x1000000000000) % 256 = (n / 0x1000000000000) % 256 := by
    have := congrArg BitVec.toNat h6; simpa [BitVec.toNat_ofNat] using this
  have e5 : (m / 0x10000000000) % 256 = (n / 0x10000000000) % 256 := by
    have := congrArg BitVec.toNat h5; simpa [BitVec.toNat_ofNat] using this
  have e4 : (m / 0x100000000) % 256 = (n / 0x100000000) % 256 := by
    have := congrArg BitVec.toNat h4; simpa [BitVec.toNat_ofNat] using this
  have e3 : (m / 0x1000000) % 256 = (n / 0x1000000) % 256 := by
    have := congrArg BitVec.toNat h3; simpa [BitVec.toNat_ofNat] using this
  have e2 : (m / 0x10000) % 256 = (n / 0x10000) % 256 := by
    have := congrArg BitVec.toNat h2; simpa [BitVec.toNat_ofNat] using this
  have e1 : (m / 0x100) % 256 = (n / 0x100) % 256 := by
    have := congrArg BitVec.toNat h1; simpa [BitVec.toNat_ofNat] using this
  have e0 : m % 256 = n % 256 := by
    have := congrArg BitVec.toNat h0; simpa [BitVec.toNat_ofNat] using this
  rw [← gcmBe64_reconstruct m hm, ← gcmBe64_reconstruct n hn,
      e7, e6, e5, e4, e3, e2, e1, e0]

theorem gcmFormatAuthData_length_mod_16 (aad ct : List (BitVec 8)) :
    (gcmFormatAuthData aad ct).length % 16 = 0 := by
  unfold gcmFormatAuthData
  simp only [List.length_append, gcmBe64_length]
  have ha := gcmPad16_length_mod_16 aad
  have hc := gcmPad16_length_mod_16 ct
  omega

private theorem list_append_cancel_right_eq {α : Type} (a1 b1 a2 b2 : List α)
    (heq : a1 ++ b1 = a2 ++ b2) (hlen : b1.length = b2.length) :
    a1 = a2 ∧ b1 = b2 := by
  have hla : a1.length = a2.length := by
    have := congrArg List.length heq
    simp only [List.length_append] at this
    omega
  constructor
  · have := congrArg (List.take a1.length) heq
    simpa [hla, List.take_left] using this
  · have := congrArg (List.drop a1.length) heq
    simpa [hla, List.drop_left] using this

theorem gcmFormatAuthData_injective (aad1 ct1 aad2 ct2 : List (BitVec 8))
    (ha1 : aad1.length * 8 < 2 ^ 64) (hc1 : ct1.length * 8 < 2 ^ 64)
    (ha2 : aad2.length * 8 < 2 ^ 64) (hc2 : ct2.length * 8 < 2 ^ 64)
    (heq : gcmFormatAuthData aad1 ct1 = gcmFormatAuthData aad2 ct2) :
    aad1 = aad2 ∧ ct1 = ct2 := by
  unfold gcmFormatAuthData at heq
  obtain ⟨h1, hct_len_bytes⟩ := list_append_cancel_right_eq _ _ _ _ heq rfl
  obtain ⟨h2, haad_len_bytes⟩ := list_append_cancel_right_eq _ _ _ _ h1 rfl
  have hct_mul := gcmBe64_injective_lt _ _ hc1 hc2 hct_len_bytes
  have haad_mul := gcmBe64_injective_lt _ _ ha1 ha2 haad_len_bytes
  have hct_len : ct1.length = ct2.length := by omega
  have haad_len : aad1.length = aad2.length := by omega
  have hpad_ct_len : (gcmPad16 ct1).length = (gcmPad16 ct2).length := by
    unfold gcmPad16
    dsimp only
    by_cases h0 : ct1.length % 16 = 0
    · have h0' : ct2.length % 16 = 0 := by rwa [← hct_len]
      simp [h0', hct_len]
    · have h0' : ct2.length % 16 ≠ 0 := by rwa [← hct_len]
      simp [h0', hct_len]
  obtain ⟨hpad_aad, hpad_ct⟩ := list_append_cancel_right_eq _ _ _ _ h2 hpad_ct_len
  constructor
  · have := congrArg (List.take aad1.length) hpad_aad
    rwa [gcmPad16_take aad1, haad_len, gcmPad16_take aad2] at this
  · have := congrArg (List.take ct1.length) hpad_ct
    rwa [gcmPad16_take ct1, hct_len, gcmPad16_take ct2] at this

def gcmBytesToBlocks : List (BitVec 8) → List (BitVec 128)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest =>
    aesBlockToBitVec128 ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ ::
      gcmBytesToBlocks rest
  | _ => []

def gcmInc32 (blk : AesBlock) : AesBlock :=
  let c : BitVec 32 := aesPackWord blk.s12 blk.s13 blk.s14 blk.s15
  let c' : BitVec 32 := c + 1#32
  ⟨blk.s0, blk.s1, blk.s2, blk.s3,
   blk.s4, blk.s5, blk.s6, blk.s7,
   blk.s8, blk.s9, blk.s10, blk.s11,
   aesWordByte0 c', aesWordByte1 c', aesWordByte2 c', aesWordByte3 c'⟩

def gcmJ0 : List (BitVec 8) → Option AesBlock
  | [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11] =>
    some ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩
  | _ => none

def gcmXorZip : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)
  | [], _ => []
  | _, [] => []
  | d :: ds, k :: ks => (d ^^^ k) :: gcmXorZip ds ks

def gcmCtrXorFuel (sched : Aes256Schedule) : Nat → AesBlock → List (BitVec 8) → List (BitVec 8)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, ctr, data =>
    let ks := aesBlockToBytes (aes256EncryptWithSchedule sched ctr)
    gcmXorZip data ks ++ gcmCtrXorFuel sched n (gcmInc32 ctr) (data.drop 16)

def aes256GcmCtrXor (sched : Aes256Schedule) (j0 : AesBlock) (data : List (BitVec 8)) :
    List (BitVec 8) :=
  gcmCtrXorFuel sched data.length (gcmInc32 j0) data

private def gcmTagDiffAcc : List (BitVec 8) → List (BitVec 8) → BitVec 8 → BitVec 8
  | a :: as, b :: bs, acc => gcmTagDiffAcc as bs (acc ||| (a ^^^ b))
  | _, _, acc => acc

def gcmTagEq16 (a b : List (BitVec 8)) : Bool :=
  a.length == 16 && b.length == 16 && (gcmTagDiffAcc a b 0#8 == 0#8)

private def gcmComputeTag (sched : Aes256Schedule) (j0 : AesBlock)
    (aad ct : List (BitVec 8)) : List (BitVec 8) :=
  let h := aesBlockToBitVec128 (aes256EncryptWithSchedule sched aesBlockZero)
  let auth := gcmFormatAuthData aad ct
  let s := ghashBlocks h 0#128 (gcmBytesToBlocks auth)
  let ej0 := aes256EncryptWithSchedule sched j0
  aesBlockToBytes (aesBlockXor (aesBlockOfBitVec128 s) ej0)

def gcmMaxPtLen : Nat := 68719476704

def gcmMaxAadLen : Nat := 2 ^ 61 - 1

def aes256GcmSeal (key iv aad pt : List (BitVec 8)) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  if pt.length > gcmMaxPtLen || aad.length > gcmMaxAadLen then
    none
  else
    match aes256ExpandKey key, gcmJ0 iv with
    | some sched, some j0 =>
      let ct := aes256GcmCtrXor sched j0 pt
      let tag := gcmComputeTag sched j0 aad ct
      some (ct, tag)
    | _, _ => none

def aes256GcmOpen (key iv aad ct tag : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if ct.length > gcmMaxPtLen || aad.length > gcmMaxAadLen then
    none
  else
    match aes256ExpandKey key, gcmJ0 iv with
    | some sched, some j0 =>
      let expected := gcmComputeTag sched j0 aad ct
      if gcmTagEq16 expected tag then
        some (aes256GcmCtrXor sched j0 ct)
      else
        none
    | _, _ => none

private theorem list_take12_cons (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : BitVec 8)
    (r : List (BitVec 8)) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r).take 12 =
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := rfl

theorem gcmInc32_preserves_iv (blk : AesBlock) :
    (aesBlockToBytes (gcmInc32 blk)).take 12 = (aesBlockToBytes blk).take 12 := by
  unfold aesBlockToBytes gcmInc32
  rw [list_take12_cons, list_take12_cons]

theorem gcmJ0_isSome_iff (iv : List (BitVec 8)) : (gcmJ0 iv).isSome = true ↔ iv.length = 12 := by
  unfold gcmJ0
  split
  · simp
  · rename_i h
    constructor
    · intro hs; simp at hs
    · intro hl
      match iv, hl with
      | [i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,i10,i11], _ =>
        exact False.elim (h i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 rfl)

theorem gcmJ0_rejects_non12 (iv : List (BitVec 8)) (h : iv.length ≠ 12) : gcmJ0 iv = none := by
  unfold gcmJ0
  split
  · simp at h
  · rfl

theorem gcmXorZip_length (d k : List (BitVec 8)) :
    (gcmXorZip d k).length = min d.length k.length := by
  induction d generalizing k with
  | nil => simp [gcmXorZip]
  | cons d ds ih =>
    cases k with
    | nil => simp [gcmXorZip]
    | cons k ks => simp [gcmXorZip, ih, Nat.succ_min_succ]

theorem gcmXorZip_involution (d k : List (BitVec 8)) :
    gcmXorZip (gcmXorZip d k) k = d.take k.length := by
  induction d generalizing k with
  | nil => simp [gcmXorZip]
  | cons d ds ih =>
    cases k with
    | nil => simp [gcmXorZip]
    | cons k ks =>
      simp [gcmXorZip, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, ih]

private theorem gcmXorZip_take (d k : List (BitVec 8)) :
    gcmXorZip d k = gcmXorZip (d.take k.length) k := by
  induction d generalizing k with
  | nil => simp [gcmXorZip]
  | cons d ds ih =>
    cases k with
    | nil => simp [gcmXorZip]
    | cons k ks => simp [gcmXorZip, ih]

private theorem gcmCtrXorFuel_length (sched : Aes256Schedule) (fuel : Nat) (ctr : AesBlock)
    (data : List (BitVec 8)) (hfuel : data.length ≤ fuel) :
    (gcmCtrXorFuel sched fuel ctr data).length = data.length := by
  induction fuel generalizing ctr data with
  | zero =>
    cases data with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ n ih =>
    cases data with
    | nil => rfl
    | cons hd tl =>
      simp only [gcmCtrXorFuel, List.length_append, gcmXorZip_length, aesBlockToBytes_length]
      have hdrop : ((hd :: tl).drop 16).length ≤ n := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        omega
      rw [ih (gcmInc32 ctr) ((hd :: tl).drop 16) hdrop]
      simp only [List.length_drop, List.length_cons]
      omega

theorem aes256GcmCtrXor_length (sched : Aes256Schedule) (j0 : AesBlock) (data : List (BitVec 8)) :
    (aes256GcmCtrXor sched j0 data).length = data.length :=
  gcmCtrXorFuel_length sched data.length (gcmInc32 j0) data (Nat.le_refl _)

private theorem gcmCtrXorFuel_involution (sched : Aes256Schedule) (fuel : Nat) (ctr : AesBlock)
    (data : List (BitVec 8)) (hfuel : data.length ≤ fuel) :
    gcmCtrXorFuel sched fuel ctr (gcmCtrXorFuel sched fuel ctr data) = data := by
  induction fuel generalizing ctr data with
  | zero =>
    cases data with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | succ n ih =>
    cases data with
    | nil => rfl
    | cons hd tl =>
      let ks := aesBlockToBytes (aes256EncryptWithSchedule sched ctr)
      have hks : ks.length = 16 := aesBlockToBytes_length _
      have hdrop_len : ((hd :: tl).drop 16).length ≤ n := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        omega
      have hhead_len : (gcmXorZip (hd :: tl) ks).length = min (hd :: tl).length 16 := by
        rw [gcmXorZip_length, hks]
      cases hrem : (gcmXorZip (hd :: tl) ks ++ gcmCtrXorFuel sched n (gcmInc32 ctr) ((hd :: tl).drop 16)) with
      | nil =>
        have hl := congrArg List.length hrem
        simp only [List.length_append, hhead_len, List.length_cons, List.length_nil] at hl
        omega
      | cons rhd rtl =>
        have hstep : gcmCtrXorFuel sched (n + 1) ctr (rhd :: rtl) =
            gcmXorZip (rhd :: rtl) ks ++
              gcmCtrXorFuel sched n (gcmInc32 ctr) ((rhd :: rtl).drop 16) := rfl
        have houter : gcmCtrXorFuel sched (n + 1) ctr (hd :: tl) = rhd :: rtl := hrem
        rw [houter, hstep, ← hrem]
        by_cases h16 : (hd :: tl).length ≤ 16
        · have hdrop_nil : (hd :: tl).drop 16 = [] := List.drop_eq_nil_of_le h16
          have htail_nil : gcmCtrXorFuel sched n (gcmInc32 ctr) ((hd :: tl).drop 16) = [] := by
            rw [hdrop_nil]; cases n <;> rfl
          rw [htail_nil, List.append_nil]
          have hdrop_zip : (gcmXorZip (hd :: tl) ks).drop 16 = [] :=
            List.drop_eq_nil_of_le (by rw [hhead_len]; exact Nat.min_le_right _ _)
          rw [hdrop_zip]
          have htail_nil2 : gcmCtrXorFuel sched n (gcmInc32 ctr) [] = [] := by cases n <;> rfl
          rw [htail_nil2, List.append_nil, gcmXorZip_involution, hks, List.take_of_length_le h16]
        · have hge16 : 16 ≤ (hd :: tl).length := by omega
          have hzip16 : (gcmXorZip (hd :: tl) ks).length = 16 := by
            rw [hhead_len]; exact Nat.min_eq_right hge16
          have htake : (gcmXorZip (hd :: tl) ks ++ gcmCtrXorFuel sched n (gcmInc32 ctr) ((hd :: tl).drop 16)).take ks.length =
              gcmXorZip (hd :: tl) ks := by
            rw [hks, ← hzip16, List.take_left]
          have hfirst :
              gcmXorZip (gcmXorZip (hd :: tl) ks ++ gcmCtrXorFuel sched n (gcmInc32 ctr) ((hd :: tl).drop 16)) ks =
              (hd :: tl).take 16 := by
            rw [gcmXorZip_take, htake, gcmXorZip_involution, hks]
          have hdrop :
              (gcmXorZip (hd :: tl) ks ++ gcmCtrXorFuel sched n (gcmInc32 ctr) ((hd :: tl).drop 16)).drop 16 =
              gcmCtrXorFuel sched n (gcmInc32 ctr) ((hd :: tl).drop 16) := by
            rw [← hzip16, List.drop_left]
          rw [hfirst, hdrop, ih (gcmInc32 ctr) ((hd :: tl).drop 16) hdrop_len, List.take_append_drop]

theorem aes256GcmCtrXor_involution (sched : Aes256Schedule) (j0 : AesBlock) (data : List (BitVec 8)) :
    aes256GcmCtrXor sched j0 (aes256GcmCtrXor sched j0 data) = data := by
  unfold aes256GcmCtrXor
  rw [gcmCtrXorFuel_length sched data.length (gcmInc32 j0) data (Nat.le_refl _)]
  exact gcmCtrXorFuel_involution sched data.length (gcmInc32 j0) data (Nat.le_refl _)

private theorem bitvec8_or_eq_zero (a b : BitVec 8) :
    (a ||| b) = 0#8 ↔ a = 0#8 ∧ b = 0#8 := by
  constructor
  · intro h
    constructor
    · apply bv8_ext_lsb; intro i _
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
    · apply bv8_ext_lsb; intro i _
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this ⊢
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bitvec8_xor_eq_zero_iff (a b : BitVec 8) : a ^^^ b = 0#8 ↔ a = b := by
  constructor
  · intro h
    apply bv8_ext_lsb; intro i _
    have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro rfl; exact BitVec.xor_self

private theorem gcmTagDiffAcc_eq_zero_iff (a b : List (BitVec 8)) (acc : BitVec 8)
    (hlen : a.length = b.length) :
    gcmTagDiffAcc a b acc = 0#8 ↔ acc = 0#8 ∧ a = b := by
  induction a generalizing b acc with
  | nil =>
    cases b with
    | nil => simp [gcmTagDiffAcc]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [gcmTagDiffAcc, ih ys _ hlen, bitvec8_or_eq_zero, bitvec8_xor_eq_zero_iff,
        List.cons.injEq]
      constructor
      · rintro ⟨⟨ha, hxy⟩, hrest⟩; exact ⟨ha, hxy, hrest⟩
      · rintro ⟨ha, hxy, hrest⟩; exact ⟨⟨ha, hxy⟩, hrest⟩

theorem gcmTagEq16_iff (a b : List (BitVec 8)) :
    gcmTagEq16 a b = true ↔ a.length = 16 ∧ a = b := by
  unfold gcmTagEq16
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hacc⟩
    have hlen : a.length = b.length := by rw [ha, hb]
    exact ⟨ha, ((gcmTagDiffAcc_eq_zero_iff a b 0#8 hlen).mp hacc).2⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, ha⟩, (gcmTagDiffAcc_eq_zero_iff a a 0#8 rfl).mpr ⟨rfl, rfl⟩⟩

theorem gcmTagEq16_refl (a : List (BitVec 8)) (h : a.length = 16) : gcmTagEq16 a a = true :=
  (gcmTagEq16_iff a a).mpr ⟨h, rfl⟩

theorem gcmTagEq16_symm (a b : List (BitVec 8)) : gcmTagEq16 a b = gcmTagEq16 b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [gcmTagEq16_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩

theorem gcmTagEq16_ne_false (a b : List (BitVec 8)) (hne : a ≠ b) : gcmTagEq16 a b = false := by
  cases h : gcmTagEq16 a b
  · rfl
  · exfalso; exact hne ((gcmTagEq16_iff a b).mp h).2

private theorem gcmComputeTag_length (sched : Aes256Schedule) (j0 : AesBlock)
    (aad ct : List (BitVec 8)) : (gcmComputeTag sched j0 aad ct).length = 16 :=
  aesBlockToBytes_length _

theorem aes256GcmSeal_rejects_oversized_pt (key iv aad pt : List (BitVec 8))
    (h : pt.length > gcmMaxPtLen) :
    aes256GcmSeal key iv aad pt = none := by
  simp [aes256GcmSeal, h]

theorem aes256GcmSeal_rejects_oversized_aad (key iv aad pt : List (BitVec 8))
    (h : aad.length > gcmMaxAadLen) :
    aes256GcmSeal key iv aad pt = none := by
  simp [aes256GcmSeal, h]

theorem aes256GcmOpen_rejects_oversized_ct (key iv aad ct tag : List (BitVec 8))
    (h : ct.length > gcmMaxPtLen) :
    aes256GcmOpen key iv aad ct tag = none := by
  simp [aes256GcmOpen, h]

theorem aes256GcmOpen_rejects_oversized_aad (key iv aad ct tag : List (BitVec 8))
    (h : aad.length > gcmMaxAadLen) :
    aes256GcmOpen key iv aad ct tag = none := by
  simp [aes256GcmOpen, h]

theorem aes256GcmSeal_accepted_lengths_safe (key iv aad pt ct tag : List (BitVec 8))
    (h : aes256GcmSeal key iv aad pt = some (ct, tag)) :
    pt.length ≤ gcmMaxPtLen ∧ aad.length ≤ gcmMaxAadLen ∧
    pt.length * 8 < 2 ^ 64 ∧ aad.length * 8 < 2 ^ 64 := by
  unfold aes256GcmSeal at h
  by_cases hlen : (pt.length > gcmMaxPtLen || aad.length > gcmMaxAadLen) = true
  · simp [hlen] at h
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlen
    unfold gcmMaxPtLen gcmMaxAadLen at hlen ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem aes256GcmSeal_rejects_aes128 (key iv aad pt : List (BitVec 8)) (h : key.length = 16) :
    aes256GcmSeal key iv aad pt = none := by
  unfold aes256GcmSeal
  split
  · rfl
  · simp [aes256ExpandKey_rejects_aes128 key h]

theorem aes256GcmSeal_rejects_aes192 (key iv aad pt : List (BitVec 8)) (h : key.length = 24) :
    aes256GcmSeal key iv aad pt = none := by
  unfold aes256GcmSeal
  split
  · rfl
  · simp [aes256ExpandKey_rejects_aes192 key h]

theorem aes256GcmSeal_rejects_bad_iv (key iv aad pt : List (BitVec 8)) (h : iv.length ≠ 12) :
    aes256GcmSeal key iv aad pt = none := by
  unfold aes256GcmSeal
  split
  · rfl
  · simp [gcmJ0_rejects_non12 iv h]

theorem aes256GcmOpen_rejects_aes128 (key iv aad ct tag : List (BitVec 8)) (h : key.length = 16) :
    aes256GcmOpen key iv aad ct tag = none := by
  unfold aes256GcmOpen
  split
  · rfl
  · simp [aes256ExpandKey_rejects_aes128 key h]

theorem aes256GcmOpen_rejects_aes192 (key iv aad ct tag : List (BitVec 8)) (h : key.length = 24) :
    aes256GcmOpen key iv aad ct tag = none := by
  unfold aes256GcmOpen
  split
  · rfl
  · simp [aes256ExpandKey_rejects_aes192 key h]

theorem aes256GcmOpen_rejects_bad_iv (key iv aad ct tag : List (BitVec 8)) (h : iv.length ≠ 12) :
    aes256GcmOpen key iv aad ct tag = none := by
  unfold aes256GcmOpen
  split
  · rfl
  · simp [gcmJ0_rejects_non12 iv h]

theorem aes256GcmSeal_ct_length (key iv aad pt ct tag : List (BitVec 8))
    (h : aes256GcmSeal key iv aad pt = some (ct, tag)) : ct.length = pt.length := by
  unfold aes256GcmSeal at h
  by_cases hlen : (pt.length > gcmMaxPtLen || aad.length > gcmMaxAadLen) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    cases hk : aes256ExpandKey key <;> cases hj : gcmJ0 iv <;> simp [hk, hj] at h
    rw [← h.1]
    exact aes256GcmCtrXor_length _ _ _

theorem aes256GcmSeal_tag_length (key iv aad pt ct tag : List (BitVec 8))
    (h : aes256GcmSeal key iv aad pt = some (ct, tag)) : tag.length = 16 := by
  unfold aes256GcmSeal at h
  by_cases hlen : (pt.length > gcmMaxPtLen || aad.length > gcmMaxAadLen) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    cases hk : aes256ExpandKey key <;> cases hj : gcmJ0 iv <;> simp [hk, hj] at h
    rw [← h.2]
    exact gcmComputeTag_length _ _ _ _

theorem aes256GcmOpen_seal_roundtrip (key iv aad pt ct tag : List (BitVec 8))
    (h : aes256GcmSeal key iv aad pt = some (ct, tag)) :
    aes256GcmOpen key iv aad ct tag = some pt := by
  have hct_len : ct.length = pt.length := aes256GcmSeal_ct_length key iv aad pt ct tag h
  unfold aes256GcmSeal at h
  unfold aes256GcmOpen
  by_cases hlen : (pt.length > gcmMaxPtLen || aad.length > gcmMaxAadLen) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    rw [hct_len]
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    cases hk : aes256ExpandKey key <;> cases hj : gcmJ0 iv <;> simp [hk, hj] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    rw [gcmTagEq16_refl _ (gcmComputeTag_length _ _ _ _)]
    simp [aes256GcmCtrXor_involution]

theorem aes256GcmOpen_rejects_bad_tag (key iv aad pt ct tag badTag : List (BitVec 8))
    (h : aes256GcmSeal key iv aad pt = some (ct, tag)) (hne : badTag ≠ tag) :
    aes256GcmOpen key iv aad ct badTag = none := by
  have hct_len : ct.length = pt.length := aes256GcmSeal_ct_length key iv aad pt ct tag h
  unfold aes256GcmSeal at h
  unfold aes256GcmOpen
  by_cases hlen : (pt.length > gcmMaxPtLen || aad.length > gcmMaxAadLen) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    rw [hct_len]
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    cases hk : aes256ExpandKey key <;> cases hj : gcmJ0 iv <;> simp [hk, hj] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    have hne' : gcmComputeTag _ _ aad (aes256GcmCtrXor _ _ pt) ≠ badTag := fun he => hne he.symm
    rw [gcmTagEq16_ne_false _ _ hne']

theorem aes256GcmOpen_rejects_wrong_tag_len (key iv aad ct tag : List (BitVec 8))
    (h : tag.length ≠ 16) : aes256GcmOpen key iv aad ct tag = none := by
  unfold aes256GcmOpen
  by_cases hlen : (ct.length > gcmMaxPtLen || aad.length > gcmMaxAadLen) = true
  · simp [hlen]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    cases hk : aes256ExpandKey key <;> cases hj : gcmJ0 iv <;> simp
    have hf : ∀ expected, gcmTagEq16 expected tag = false := by
      intro expected
      cases heq : gcmTagEq16 expected tag
      · rfl
      · exfalso
        obtain ⟨hl, he⟩ := (gcmTagEq16_iff expected tag).mp heq
        rw [he] at hl
        exact h hl
    rw [hf]

def gcmNistTc13Key : List (BitVec 8) := List.replicate 32 0x00#8
def gcmNistTc13Iv  : List (BitVec 8) := List.replicate 12 0x00#8
def gcmNistTc13Tag : List (BitVec 8) :=
  [0x53#8, 0x0f#8, 0x8a#8, 0xfb#8, 0xc7#8, 0x45#8, 0x36#8, 0xb9#8,
   0xa9#8, 0x63#8, 0xb4#8, 0xf1#8, 0xc4#8, 0xcb#8, 0x73#8, 0x8b#8]

def gcmNistTc14Pt : List (BitVec 8) := List.replicate 16 0x00#8
def gcmNistTc14Ct : List (BitVec 8) :=
  [0xce#8, 0xa7#8, 0x40#8, 0x3d#8, 0x4d#8, 0x60#8, 0x6b#8, 0x6e#8,
   0x07#8, 0x4e#8, 0xc5#8, 0xd3#8, 0xba#8, 0xf3#8, 0x9d#8, 0x18#8]
def gcmNistTc14Tag : List (BitVec 8) :=
  [0xd0#8, 0xd1#8, 0xc8#8, 0xa7#8, 0x99#8, 0x99#8, 0x6b#8, 0xf0#8,
   0x26#8, 0x5b#8, 0x98#8, 0xb5#8, 0xd4#8, 0x8a#8, 0xb9#8, 0x19#8]

def gcmNistTc15Key : List (BitVec 8) :=
  [0xfe#8, 0xff#8, 0xe9#8, 0x92#8, 0x86#8, 0x65#8, 0x73#8, 0x1c#8,
   0x6d#8, 0x6a#8, 0x8f#8, 0x94#8, 0x67#8, 0x30#8, 0x83#8, 0x08#8,
   0xfe#8, 0xff#8, 0xe9#8, 0x92#8, 0x86#8, 0x65#8, 0x73#8, 0x1c#8,
   0x6d#8, 0x6a#8, 0x8f#8, 0x94#8, 0x67#8, 0x30#8, 0x83#8, 0x08#8]

def gcmNistTc15Iv : List (BitVec 8) :=
  [0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8,
   0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8]

def gcmNistTc15Pt : List (BitVec 8) :=
  [0xd9#8, 0x31#8, 0x32#8, 0x25#8, 0xf8#8, 0x84#8, 0x06#8, 0xe5#8,
   0xa5#8, 0x59#8, 0x09#8, 0xc5#8, 0xaf#8, 0xf5#8, 0x26#8, 0x9a#8,
   0x86#8, 0xa7#8, 0xa9#8, 0x53#8, 0x15#8, 0x34#8, 0xf7#8, 0xda#8,
   0x2e#8, 0x4c#8, 0x30#8, 0x3d#8, 0x8a#8, 0x31#8, 0x8a#8, 0x72#8,
   0x1c#8, 0x3c#8, 0x0c#8, 0x95#8, 0x95#8, 0x68#8, 0x09#8, 0x53#8,
   0x2f#8, 0xcf#8, 0x0e#8, 0x24#8, 0x49#8, 0xa6#8, 0xb5#8, 0x25#8,
   0xb1#8, 0x6a#8, 0xed#8, 0xf5#8, 0xaa#8, 0x0d#8, 0xe6#8, 0x57#8,
   0xba#8, 0x63#8, 0x7b#8, 0x39#8, 0x1a#8, 0xaf#8, 0xd2#8, 0x55#8]

def gcmNistTc15Ct : List (BitVec 8) :=
  [0x52#8, 0x2d#8, 0xc1#8, 0xf0#8, 0x99#8, 0x56#8, 0x7d#8, 0x07#8,
   0xf4#8, 0x7f#8, 0x37#8, 0xa3#8, 0x2a#8, 0x84#8, 0x42#8, 0x7d#8,
   0x64#8, 0x3a#8, 0x8c#8, 0xdc#8, 0xbf#8, 0xe5#8, 0xc0#8, 0xc9#8,
   0x75#8, 0x98#8, 0xa2#8, 0xbd#8, 0x25#8, 0x55#8, 0xd1#8, 0xaa#8,
   0x8c#8, 0xb0#8, 0x8e#8, 0x48#8, 0x59#8, 0x0d#8, 0xbb#8, 0x3d#8,
   0xa7#8, 0xb0#8, 0x8b#8, 0x10#8, 0x56#8, 0x82#8, 0x88#8, 0x38#8,
   0xc5#8, 0xf6#8, 0x1e#8, 0x63#8, 0x93#8, 0xba#8, 0x7a#8, 0x0a#8,
   0xbc#8, 0xc9#8, 0xf6#8, 0x62#8, 0x89#8, 0x80#8, 0x15#8, 0xad#8]

def gcmNistTc15Tag : List (BitVec 8) :=
  [0xb0#8, 0x94#8, 0xda#8, 0xc5#8, 0xd9#8, 0x34#8, 0x71#8, 0xbd#8,
   0xec#8, 0x1a#8, 0x50#8, 0x22#8, 0x70#8, 0xe3#8, 0xcc#8, 0x6c#8]

def gcmNistTc16Aad : List (BitVec 8) :=
  [0xfe#8, 0xed#8, 0xfa#8, 0xce#8, 0xde#8, 0xad#8, 0xbe#8, 0xef#8,
   0xfe#8, 0xed#8, 0xfa#8, 0xce#8, 0xde#8, 0xad#8, 0xbe#8, 0xef#8,
   0xab#8, 0xad#8, 0xda#8, 0xd2#8]

def gcmNistTc16Pt : List (BitVec 8) :=
  [0xd9#8, 0x31#8, 0x32#8, 0x25#8, 0xf8#8, 0x84#8, 0x06#8, 0xe5#8,
   0xa5#8, 0x59#8, 0x09#8, 0xc5#8, 0xaf#8, 0xf5#8, 0x26#8, 0x9a#8,
   0x86#8, 0xa7#8, 0xa9#8, 0x53#8, 0x15#8, 0x34#8, 0xf7#8, 0xda#8,
   0x2e#8, 0x4c#8, 0x30#8, 0x3d#8, 0x8a#8, 0x31#8, 0x8a#8, 0x72#8,
   0x1c#8, 0x3c#8, 0x0c#8, 0x95#8, 0x95#8, 0x68#8, 0x09#8, 0x53#8,
   0x2f#8, 0xcf#8, 0x0e#8, 0x24#8, 0x49#8, 0xa6#8, 0xb5#8, 0x25#8,
   0xb1#8, 0x6a#8, 0xed#8, 0xf5#8, 0xaa#8, 0x0d#8, 0xe6#8, 0x57#8,
   0xba#8, 0x63#8, 0x7b#8, 0x39#8]

def gcmNistTc16Ct : List (BitVec 8) :=
  [0x52#8, 0x2d#8, 0xc1#8, 0xf0#8, 0x99#8, 0x56#8, 0x7d#8, 0x07#8,
   0xf4#8, 0x7f#8, 0x37#8, 0xa3#8, 0x2a#8, 0x84#8, 0x42#8, 0x7d#8,
   0x64#8, 0x3a#8, 0x8c#8, 0xdc#8, 0xbf#8, 0xe5#8, 0xc0#8, 0xc9#8,
   0x75#8, 0x98#8, 0xa2#8, 0xbd#8, 0x25#8, 0x55#8, 0xd1#8, 0xaa#8,
   0x8c#8, 0xb0#8, 0x8e#8, 0x48#8, 0x59#8, 0x0d#8, 0xbb#8, 0x3d#8,
   0xa7#8, 0xb0#8, 0x8b#8, 0x10#8, 0x56#8, 0x82#8, 0x88#8, 0x38#8,
   0xc5#8, 0xf6#8, 0x1e#8, 0x63#8, 0x93#8, 0xba#8, 0x7a#8, 0x0a#8,
   0xbc#8, 0xc9#8, 0xf6#8, 0x62#8]

def gcmNistTc16Tag : List (BitVec 8) :=
  [0x76#8, 0xfc#8, 0x6e#8, 0xce#8, 0x0f#8, 0x4e#8, 0x17#8, 0x68#8,
   0xcd#8, 0xdf#8, 0x88#8, 0x53#8, 0xbb#8, 0x2d#8, 0x55#8, 0x1b#8]

private def gcmNistTc13Sched : Aes256Schedule :=
  ⟨⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩,
   ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩,
   ⟨0x62#8, 0x63#8, 0x63#8, 0x63#8, 0x62#8, 0x63#8, 0x63#8, 0x63#8, 0x62#8, 0x63#8, 0x63#8, 0x63#8, 0x62#8, 0x63#8, 0x63#8, 0x63#8⟩,
   ⟨0xaa#8, 0xfb#8, 0xfb#8, 0xfb#8, 0xaa#8, 0xfb#8, 0xfb#8, 0xfb#8, 0xaa#8, 0xfb#8, 0xfb#8, 0xfb#8, 0xaa#8, 0xfb#8, 0xfb#8, 0xfb#8⟩,
   ⟨0x6f#8, 0x6c#8, 0x6c#8, 0xcf#8, 0x0d#8, 0x0f#8, 0x0f#8, 0xac#8, 0x6f#8, 0x6c#8, 0x6c#8, 0xcf#8, 0x0d#8, 0x0f#8, 0x0f#8, 0xac#8⟩,
   ⟨0x7d#8, 0x8d#8, 0x8d#8, 0x6a#8, 0xd7#8, 0x76#8, 0x76#8, 0x91#8, 0x7d#8, 0x8d#8, 0x8d#8, 0x6a#8, 0xd7#8, 0x76#8, 0x76#8, 0x91#8⟩,
   ⟨0x53#8, 0x54#8, 0xed#8, 0xc1#8, 0x5e#8, 0x5b#8, 0xe2#8, 0x6d#8, 0x31#8, 0x37#8, 0x8e#8, 0xa2#8, 0x3c#8, 0x38#8, 0x81#8, 0x0e#8⟩,
   ⟨0x96#8, 0x8a#8, 0x81#8, 0xc1#8, 0x41#8, 0xfc#8, 0xf7#8, 0x50#8, 0x3c#8, 0x71#8, 0x7a#8, 0x3a#8, 0xeb#8, 0x07#8, 0x0c#8, 0xab#8⟩,
   ⟨0x9e#8, 0xaa#8, 0x8f#8, 0x28#8, 0xc0#8, 0xf1#8, 0x6d#8, 0x45#8, 0xf1#8, 0xc6#8, 0xe3#8, 0xe7#8, 0xcd#8, 0xfe#8, 0x62#8, 0xe9#8⟩,
   ⟨0x2b#8, 0x31#8, 0x2b#8, 0xdf#8, 0x6a#8, 0xcd#8, 0xdc#8, 0x8f#8, 0x56#8, 0xbc#8, 0xa6#8, 0xb5#8, 0xbd#8, 0xbb#8, 0xaa#8, 0x1e#8⟩,
   ⟨0x64#8, 0x06#8, 0xfd#8, 0x52#8, 0xa4#8, 0xf7#8, 0x90#8, 0x17#8, 0x55#8, 0x31#8, 0x73#8, 0xf0#8, 0x98#8, 0xcf#8, 0x11#8, 0x19#8⟩,
   ⟨0x6d#8, 0xbb#8, 0xa9#8, 0x0b#8, 0x07#8, 0x76#8, 0x75#8, 0x84#8, 0x51#8, 0xca#8, 0xd3#8, 0x31#8, 0xec#8, 0x71#8, 0x79#8, 0x2f#8⟩,
   ⟨0xe7#8, 0xb0#8, 0xe8#8, 0x9c#8, 0x43#8, 0x47#8, 0x78#8, 0x8b#8, 0x16#8, 0x76#8, 0x0b#8, 0x7b#8, 0x8e#8, 0xb9#8, 0x1a#8, 0x62#8⟩,
   ⟨0x74#8, 0xed#8, 0x0b#8, 0xa1#8, 0x73#8, 0x9b#8, 0x7e#8, 0x25#8, 0x22#8, 0x51#8, 0xad#8, 0x14#8, 0xce#8, 0x20#8, 0xd4#8, 0x3b#8⟩,
   ⟨0x10#8, 0xf8#8, 0x0a#8, 0x17#8, 0x53#8, 0xbf#8, 0x72#8, 0x9c#8, 0x45#8, 0xc9#8, 0x79#8, 0xe7#8, 0xcb#8, 0x70#8, 0x63#8, 0x85#8⟩⟩
private theorem gcmNistTc13_expand_eq : aes256ExpandKey gcmNistTc13Key = some gcmNistTc13Sched := by
  unfold gcmNistTc13Key
  have hs0 : aes256ExpandStep 0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32 0x01000000#32 = (0x62636363#32, 0x62636363#32, 0x62636363#32, 0x62636363#32, 0xaafbfbfb#32, 0xaafbfbfb#32, 0xaafbfbfb#32, 0xaafbfbfb#32) := rfl
  have hs1 : aes256ExpandStep 0x62636363#32 0x62636363#32 0x62636363#32 0x62636363#32 0xaafbfbfb#32 0xaafbfbfb#32 0xaafbfbfb#32 0xaafbfbfb#32 0x02000000#32 = (0x6f6c6ccf#32, 0x0d0f0fac#32, 0x6f6c6ccf#32, 0x0d0f0fac#32, 0x7d8d8d6a#32, 0xd7767691#32, 0x7d8d8d6a#32, 0xd7767691#32) := rfl
  have hs2 : aes256ExpandStep 0x6f6c6ccf#32 0x0d0f0fac#32 0x6f6c6ccf#32 0x0d0f0fac#32 0x7d8d8d6a#32 0xd7767691#32 0x7d8d8d6a#32 0xd7767691#32 0x04000000#32 = (0x5354edc1#32, 0x5e5be26d#32, 0x31378ea2#32, 0x3c38810e#32, 0x968a81c1#32, 0x41fcf750#32, 0x3c717a3a#32, 0xeb070cab#32) := rfl
  have hs3 : aes256ExpandStep 0x5354edc1#32 0x5e5be26d#32 0x31378ea2#32 0x3c38810e#32 0x968a81c1#32 0x41fcf750#32 0x3c717a3a#32 0xeb070cab#32 0x08000000#32 = (0x9eaa8f28#32, 0xc0f16d45#32, 0xf1c6e3e7#32, 0xcdfe62e9#32, 0x2b312bdf#32, 0x6acddc8f#32, 0x56bca6b5#32, 0xbdbbaa1e#32) := rfl
  have hs4 : aes256ExpandStep 0x9eaa8f28#32 0xc0f16d45#32 0xf1c6e3e7#32 0xcdfe62e9#32 0x2b312bdf#32 0x6acddc8f#32 0x56bca6b5#32 0xbdbbaa1e#32 0x10000000#32 = (0x6406fd52#32, 0xa4f79017#32, 0x553173f0#32, 0x98cf1119#32, 0x6dbba90b#32, 0x07767584#32, 0x51cad331#32, 0xec71792f#32) := rfl
  have hs5 : aes256ExpandStep 0x6406fd52#32 0xa4f79017#32 0x553173f0#32 0x98cf1119#32 0x6dbba90b#32 0x07767584#32 0x51cad331#32 0xec71792f#32 0x20000000#32 = (0xe7b0e89c#32, 0x4347788b#32, 0x16760b7b#32, 0x8eb91a62#32, 0x74ed0ba1#32, 0x739b7e25#32, 0x2251ad14#32, 0xce20d43b#32) := rfl
  have hs6 : aes256ExpandStep 0xe7b0e89c#32 0x4347788b#32 0x16760b7b#32 0x8eb91a62#32 0x74ed0ba1#32 0x739b7e25#32 0x2251ad14#32 0xce20d43b#32 0x40000000#32 = (0x10f80a17#32, 0x53bf729c#32, 0x45c979e7#32, 0xcb706385#32, 0x6bbcf036#32, 0x18278e13#32, 0x3a762307#32, 0xf456f73c#32) := rfl
  have hp0 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  have hp1 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  have hp2 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  have hp3 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  have hp4 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  have hp5 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  have hp6 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  have hp7 : aesPackWord 0x00#8 0x00#8 0x00#8 0x00#8 = 0x00000000#32 := rfl
  exact aes256ExpandKey_eq_of_steps hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hs0 hs1 hs2 hs3 hs4 hs5 hs6

private theorem tc13_h_eq : aes256EncryptWithSchedule gcmNistTc13Sched ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩ = ⟨0xdc#8, 0x95#8, 0xc0#8, 0x78#8, 0xa2#8, 0x40#8, 0x89#8, 0x89#8, 0xad#8, 0x48#8, 0xa2#8, 0x14#8, 0x92#8, 0x84#8, 0x20#8, 0x87#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩ gcmNistTc13Sched.rk0 = ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩ := rfl
  have h1 : aesEncRound ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩ gcmNistTc13Sched.rk1 = ⟨0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8⟩ := rfl
  have h2 : aesEncRound ⟨0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8⟩ gcmNistTc13Sched.rk2 = ⟨0x99#8, 0x98#8, 0x98#8, 0x98#8, 0x99#8, 0x98#8, 0x98#8, 0x98#8, 0x99#8, 0x98#8, 0x98#8, 0x98#8, 0x99#8, 0x98#8, 0x98#8, 0x98#8⟩ := rfl
  have h3 : aesEncRound ⟨0x99#8, 0x98#8, 0x98#8, 0x98#8, 0x99#8, 0x98#8, 0x98#8, 0x98#8, 0x99#8, 0x98#8, 0x98#8, 0x98#8, 0x99#8, 0x98#8, 0x98#8, 0x98#8⟩ gcmNistTc13Sched.rk3 = ⟨0xa7#8, 0x15#8, 0x15#8, 0x5e#8, 0xa7#8, 0x15#8, 0x15#8, 0x5e#8, 0xa7#8, 0x15#8, 0x15#8, 0x5e#8, 0xa7#8, 0x15#8, 0x15#8, 0x5e#8⟩ := rfl
  have h4 : aesEncRound ⟨0xa7#8, 0x15#8, 0x15#8, 0x5e#8, 0xa7#8, 0x15#8, 0x15#8, 0x5e#8, 0xa7#8, 0x15#8, 0x15#8, 0x5e#8, 0xa7#8, 0x15#8, 0x15#8, 0x5e#8⟩ gcmNistTc13Sched.rk4 = ⟨0x3d#8, 0x31#8, 0x33#8, 0x9b#8, 0x5f#8, 0x52#8, 0x50#8, 0xf8#8, 0x3d#8, 0x31#8, 0x33#8, 0x9b#8, 0x5f#8, 0x52#8, 0x50#8, 0xf8#8⟩ := rfl
  have h5 : aesEncRound ⟨0x3d#8, 0x31#8, 0x33#8, 0x9b#8, 0x5f#8, 0x52#8, 0x50#8, 0xf8#8, 0x3d#8, 0x31#8, 0x33#8, 0x9b#8, 0x5f#8, 0x52#8, 0x50#8, 0xf8#8⟩ gcmNistTc13Sched.rk5 = ⟨0xb1#8, 0xb5#8, 0xf4#8, 0x42#8, 0x47#8, 0xcd#8, 0xe4#8, 0x67#8, 0xb1#8, 0xb5#8, 0xf4#8, 0x42#8, 0x47#8, 0xcd#8, 0xe4#8, 0x67#8⟩ := rfl
  have h6 : aesEncRound ⟨0xb1#8, 0xb5#8, 0xf4#8, 0x42#8, 0x47#8, 0xcd#8, 0xe4#8, 0x67#8, 0xb1#8, 0xb5#8, 0xf4#8, 0x42#8, 0x47#8, 0xcd#8, 0xe4#8, 0x67#8⟩ gcmNistTc13Sched.rk6 = ⟨0x3e#8, 0xa2#8, 0x69#8, 0x91#8, 0x24#8, 0xdd#8, 0x31#8, 0x72#8, 0x5c#8, 0xc1#8, 0x0a#8, 0xf2#8, 0x46#8, 0xbe#8, 0x52#8, 0x11#8⟩ := rfl
  have h7 : aesEncRound ⟨0x3e#8, 0xa2#8, 0x69#8, 0x91#8, 0x24#8, 0xdd#8, 0x31#8, 0x72#8, 0x5c#8, 0xc1#8, 0x0a#8, 0xf2#8, 0x46#8, 0xbe#8, 0x52#8, 0x11#8⟩ gcmNistTc13Sched.rk7 = ⟨0x54#8, 0x8a#8, 0xa1#8, 0xb5#8, 0x24#8, 0xbb#8, 0x21#8, 0x6b#8, 0xf8#8, 0x2c#8, 0xb7#8, 0x33#8, 0x5f#8, 0xf2#8, 0x79#8, 0xb1#8⟩ := rfl
  have h8 : aesEncRound ⟨0x54#8, 0x8a#8, 0xa1#8, 0xb5#8, 0x24#8, 0xbb#8, 0x21#8, 0x6b#8, 0xf8#8, 0x2c#8, 0xb7#8, 0x33#8, 0x5f#8, 0xf2#8, 0x79#8, 0xb1#8⟩ gcmNistTc13Sched.rk8 = ⟨0x9a#8, 0x6d#8, 0x4f#8, 0x80#8, 0x5c#8, 0x31#8, 0x39#8, 0x69#8, 0xbe#8, 0xa7#8, 0xce#8, 0x61#8, 0xf4#8, 0x12#8, 0x6c#8, 0xbd#8⟩ := rfl
  have h9 : aesEncRound ⟨0x9a#8, 0x6d#8, 0x4f#8, 0x80#8, 0x5c#8, 0x31#8, 0x39#8, 0x69#8, 0xbe#8, 0xa7#8, 0xce#8, 0x61#8, 0xf4#8, 0x12#8, 0x6c#8, 0xbd#8⟩ gcmNistTc13Sched.rk9 = ⟨0xe3#8, 0xe0#8, 0xd7#8, 0xb4#8, 0x87#8, 0x02#8, 0x26#8, 0xdc#8, 0x2c#8, 0xf5#8, 0xc2#8, 0xf8#8, 0x61#8, 0xa5#8, 0x27#8, 0x2f#8⟩ := rfl
  have h10 : aesEncRound ⟨0xe3#8, 0xe0#8, 0xd7#8, 0xb4#8, 0x87#8, 0x02#8, 0x26#8, 0xdc#8, 0x2c#8, 0xf5#8, 0xc2#8, 0xf8#8, 0x61#8, 0xa5#8, 0x27#8, 0x2f#8⟩ gcmNistTc13Sched.rk10 = ⟨0xef#8, 0x83#8, 0xee#8, 0x19#8, 0xfa#8, 0xf5#8, 0x6e#8, 0x05#8, 0x35#8, 0xd8#8, 0x89#8, 0x7c#8, 0xd3#8, 0xba#8, 0x29#8, 0xa7#8⟩ := rfl
  have h11 : aesEncRound ⟨0xef#8, 0x83#8, 0xee#8, 0x19#8, 0xfa#8, 0xf5#8, 0x6e#8, 0x05#8, 0x35#8, 0xd8#8, 0x89#8, 0x7c#8, 0xd3#8, 0xba#8, 0x29#8, 0xa7#8⟩ gcmNistTc13Sched.rk11 = ⟨0x02#8, 0x1d#8, 0x21#8, 0x88#8, 0x8f#8, 0xb9#8, 0x0f#8, 0x84#8, 0x22#8, 0xbc#8, 0x5c#8, 0x9a#8, 0x80#8, 0x7e#8, 0xe6#8, 0xd6#8⟩ := rfl
  have h12 : aesEncRound ⟨0x02#8, 0x1d#8, 0x21#8, 0x88#8, 0x8f#8, 0xb9#8, 0x0f#8, 0x84#8, 0x22#8, 0xbc#8, 0x5c#8, 0x9a#8, 0x80#8, 0x7e#8, 0xe6#8, 0xd6#8⟩ gcmNistTc13Sched.rk12 = ⟨0x4f#8, 0x43#8, 0x5c#8, 0xee#8, 0x40#8, 0xb3#8, 0x3e#8, 0x66#8, 0x87#8, 0x5b#8, 0x6b#8, 0x65#8, 0x36#8, 0x05#8, 0x4c#8, 0x97#8⟩ := rfl
  have h13 : aesEncRound ⟨0x4f#8, 0x43#8, 0x5c#8, 0xee#8, 0x40#8, 0xb3#8, 0x3e#8, 0x66#8, 0x87#8, 0x5b#8, 0x6b#8, 0x65#8, 0x36#8, 0x05#8, 0x4c#8, 0x97#8⟩ gcmNistTc13Sched.rk13 = ⟨0x27#8, 0xba#8, 0x9f#8, 0x2f#8, 0x2b#8, 0xb3#8, 0x64#8, 0x7e#8, 0xc8#8, 0x7d#8, 0x10#8, 0x6a#8, 0x15#8, 0x91#8, 0x63#8, 0x06#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0x27#8, 0xba#8, 0x9f#8, 0x2f#8, 0x2b#8, 0xb3#8, 0x64#8, 0x7e#8, 0xc8#8, 0x7d#8, 0x10#8, 0x6a#8, 0x15#8, 0x91#8, 0x63#8, 0x06#8⟩ gcmNistTc13Sched.rk14 = ⟨0xdc#8, 0x95#8, 0xc0#8, 0x78#8, 0xa2#8, 0x40#8, 0x89#8, 0x89#8, 0xad#8, 0x48#8, 0xa2#8, 0x14#8, 0x92#8, 0x84#8, 0x20#8, 0x87#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc13_ej0_eq : aes256EncryptWithSchedule gcmNistTc13Sched ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ = ⟨0x53#8, 0x0f#8, 0x8a#8, 0xfb#8, 0xc7#8, 0x45#8, 0x36#8, 0xb9#8, 0xa9#8, 0x63#8, 0xb4#8, 0xf1#8, 0xc4#8, 0xcb#8, 0x73#8, 0x8b#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ gcmNistTc13Sched.rk0 = ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ := rfl
  have h1 : aesEncRound ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ gcmNistTc13Sched.rk1 = ⟨0x7c#8, 0x7c#8, 0x42#8, 0x5d#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8⟩ := rfl
  have h2 : aesEncRound ⟨0x7c#8, 0x7c#8, 0x42#8, 0x5d#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8⟩ gcmNistTc13Sched.rk2 = ⟨0x54#8, 0x73#8, 0x73#8, 0xbe#8, 0x2e#8, 0x2f#8, 0x5a#8, 0xed#8, 0x4e#8, 0xfa#8, 0x2d#8, 0x4f#8, 0xbf#8, 0x55#8, 0x73#8, 0x73#8⟩ := rfl
  have h3 : aesEncRound ⟨0x54#8, 0x73#8, 0x73#8, 0xbe#8, 0x2e#8, 0x2f#8, 0x5a#8, 0xed#8, 0x4e#8, 0xfa#8, 0x2d#8, 0x4f#8, 0xbf#8, 0x55#8, 0x73#8, 0x73#8⟩ gcmNistTc13Sched.rk3 = ⟨0x82#8, 0x0d#8, 0xef#8, 0x53#8, 0x9e#8, 0xb4#8, 0x0b#8, 0x4d#8, 0x31#8, 0xe8#8, 0xd2#8, 0x53#8, 0x0a#8, 0xab#8, 0x8c#8, 0xc1#8⟩ := rfl
  have h4 : aesEncRound ⟨0x82#8, 0x0d#8, 0xef#8, 0x53#8, 0x9e#8, 0xb4#8, 0x0b#8, 0x4d#8, 0x31#8, 0xe8#8, 0xd2#8, 0x53#8, 0x0a#8, 0xab#8, 0x8c#8, 0xc1#8⟩ gcmNistTc13Sched.rk4 = ⟨0x08#8, 0xc2#8, 0x0b#8, 0x32#8, 0x24#8, 0x68#8, 0x7b#8, 0x8f#8, 0x60#8, 0xf6#8, 0x52#8, 0xfd#8, 0x67#8, 0x4d#8, 0xc5#8, 0x38#8⟩ := rfl
  have h5 : aesEncRound ⟨0x08#8, 0xc2#8, 0x0b#8, 0x32#8, 0x24#8, 0x68#8, 0x7b#8, 0x8f#8, 0x60#8, 0xf6#8, 0x52#8, 0xfd#8, 0x67#8, 0x4d#8, 0xc5#8, 0x38#8⟩ gcmNistTc13Sched.rk5 = ⟨0xd5#8, 0x30#8, 0xf1#8, 0x71#8, 0xf8#8, 0x16#8, 0x30#8, 0x69#8, 0xa0#8, 0x8e#8, 0x7d#8, 0x2f#8, 0xdc#8, 0x8e#8, 0x68#8, 0xa9#8⟩ := rfl
  have h6 : aesEncRound ⟨0xd5#8, 0x30#8, 0xf1#8, 0x71#8, 0xf8#8, 0x16#8, 0x30#8, 0x69#8, 0xa0#8, 0x8e#8, 0x7d#8, 0x2f#8, 0xdc#8, 0x8e#8, 0x68#8, 0xa9#8⟩ gcmNistTc13Sched.rk6 = ⟨0xb0#8, 0x10#8, 0x22#8, 0xc1#8, 0x11#8, 0x44#8, 0xce#8, 0xaf#8, 0x99#8, 0xe4#8, 0x3e#8, 0xc8#8, 0x36#8, 0xaf#8, 0x34#8, 0xb5#8⟩ := rfl
  have h7 : aesEncRound ⟨0xb0#8, 0x10#8, 0x22#8, 0xc1#8, 0x11#8, 0x44#8, 0xce#8, 0xaf#8, 0x99#8, 0xe4#8, 0x3e#8, 0xc8#8, 0x36#8, 0xaf#8, 0x34#8, 0xb5#8⟩ gcmNistTc13Sched.rk7 = ⟨0x09#8, 0x43#8, 0x66#8, 0xeb#8, 0x85#8, 0xfc#8, 0xa4#8, 0x4c#8, 0x9a#8, 0xba#8, 0x5b#8, 0x0b#8, 0xc7#8, 0xe3#8, 0xed#8, 0x2e#8⟩ := rfl
  have h8 : aesEncRound ⟨0x09#8, 0x43#8, 0x66#8, 0xeb#8, 0x85#8, 0xfc#8, 0xa4#8, 0x4c#8, 0x9a#8, 0xba#8, 0x5b#8, 0x0b#8, 0xc7#8, 0xe3#8, 0xed#8, 0x2e#8⟩ gcmNistTc13Sched.rk8 = ⟨0x5f#8, 0xaa#8, 0x1f#8, 0xc0#8, 0x4e#8, 0x83#8, 0x84#8, 0x8f#8, 0xb3#8, 0x20#8, 0x57#8, 0x44#8, 0x16#8, 0xfc#8, 0x51#8, 0xbd#8⟩ := rfl
  have h9 : aesEncRound ⟨0x5f#8, 0xaa#8, 0x1f#8, 0xc0#8, 0x4e#8, 0x83#8, 0x84#8, 0x8f#8, 0xb3#8, 0x20#8, 0x57#8, 0x44#8, 0x16#8, 0xfc#8, 0x51#8, 0xbd#8⟩ gcmNistTc13Sched.rk9 = ⟨0xa0#8, 0xaa#8, 0x30#8, 0xd6#8, 0x9d#8, 0x45#8, 0x28#8, 0xf7#8, 0xf4#8, 0x82#8, 0x75#8, 0x94#8, 0x98#8, 0x45#8, 0xd2#8, 0x12#8⟩ := rfl
  have h10 : aesEncRound ⟨0xa0#8, 0xaa#8, 0x30#8, 0xd6#8, 0x9d#8, 0x45#8, 0x28#8, 0xf7#8, 0xf4#8, 0x82#8, 0x75#8, 0x94#8, 0x98#8, 0x45#8, 0xd2#8, 0x12#8⟩ gcmNistTc13Sched.rk10 = ⟨0x59#8, 0x4f#8, 0x12#8, 0x13#8, 0x6e#8, 0xbd#8, 0xad#8, 0xa4#8, 0xee#8, 0x36#8, 0x12#8, 0x90#8, 0xed#8, 0xb4#8, 0xf5#8, 0x0f#8⟩ := rfl
  have h11 : aesEncRound ⟨0x59#8, 0x4f#8, 0x12#8, 0x13#8, 0x6e#8, 0xbd#8, 0xad#8, 0xa4#8, 0xee#8, 0x36#8, 0x12#8, 0x90#8, 0xed#8, 0xb4#8, 0xf5#8, 0x0f#8⟩ gcmNistTc13Sched.rk11 = ⟨0xd1#8, 0xb2#8, 0x0b#8, 0x12#8, 0xb6#8, 0xaf#8, 0xbf#8, 0x27#8, 0x0d#8, 0xea#8, 0x24#8, 0x9f#8, 0x24#8, 0xf3#8, 0x39#8, 0x01#8⟩ := rfl
  have h12 : aesEncRound ⟨0xd1#8, 0xb2#8, 0x0b#8, 0x12#8, 0xb6#8, 0xaf#8, 0xbf#8, 0x27#8, 0x0d#8, 0xea#8, 0x24#8, 0x9f#8, 0x24#8, 0xf3#8, 0x39#8, 0x01#8⟩ gcmNistTc13Sched.rk12 = ⟨0x5a#8, 0x5a#8, 0x47#8, 0x69#8, 0x96#8, 0xe3#8, 0xd5#8, 0x45#8, 0x53#8, 0x0a#8, 0xc8#8, 0xbc#8, 0x68#8, 0x22#8, 0x7d#8, 0xaa#8⟩ := rfl
  have h13 : aesEncRound ⟨0x5a#8, 0x5a#8, 0x47#8, 0x69#8, 0x96#8, 0xe3#8, 0xd5#8, 0x45#8, 0x53#8, 0x0a#8, 0xc8#8, 0xbc#8, 0x68#8, 0x22#8, 0x7d#8, 0xaa#8⟩ gcmNistTc13Sched.rk13 = ⟨0x64#8, 0xfe#8, 0x80#8, 0xc2#8, 0xe7#8, 0x26#8, 0x7c#8, 0xff#8, 0x83#8, 0x14#8, 0x3a#8, 0xd7#8, 0xfb#8, 0x62#8, 0x86#8, 0x83#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0x64#8, 0xfe#8, 0x80#8, 0xc2#8, 0xe7#8, 0x26#8, 0x7c#8, 0xff#8, 0x83#8, 0x14#8, 0x3a#8, 0xd7#8, 0xfb#8, 0x62#8, 0x86#8, 0x83#8⟩ gcmNistTc13Sched.rk14 = ⟨0x53#8, 0x0f#8, 0x8a#8, 0xfb#8, 0xc7#8, 0x45#8, 0x36#8, 0xb9#8, 0xa9#8, 0x63#8, 0xb4#8, 0xf1#8, 0xc4#8, 0xcb#8, 0x73#8, 0x8b#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc13_ghash_eq : ghashBlocks 0xdc95c078a2408989ad48a21492842087#128 0#128 [0x00000000000000000000000000000000#128] = 0x00000000000000000000000000000000#128 := by
  simp only [ghashBlocks, BitVec.zero_xor, gf128Mul_zero_left]

private theorem tc14_ks0_eq : aes256EncryptWithSchedule gcmNistTc13Sched ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ = ⟨0xce#8, 0xa7#8, 0x40#8, 0x3d#8, 0x4d#8, 0x60#8, 0x6b#8, 0x6e#8, 0x07#8, 0x4e#8, 0xc5#8, 0xd3#8, 0xba#8, 0xf3#8, 0x9d#8, 0x18#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ gcmNistTc13Sched.rk0 = ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ := rfl
  have h1 : aesEncRound ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ gcmNistTc13Sched.rk1 = ⟨0x77#8, 0x77#8, 0x5f#8, 0x4b#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8⟩ := rfl
  have h2 : aesEncRound ⟨0x77#8, 0x77#8, 0x5f#8, 0x4b#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8, 0x63#8⟩ gcmNistTc13Sched.rk2 = ⟨0x85#8, 0x96#8, 0x96#8, 0x8a#8, 0xd1#8, 0xd0#8, 0x40#8, 0x08#8, 0xad#8, 0xc4#8, 0xf0#8, 0xac#8, 0x8b#8, 0x84#8, 0x96#8, 0x96#8⟩ := rfl
  have h3 : aesEncRound ⟨0x85#8, 0x96#8, 0x96#8, 0x8a#8, 0xd1#8, 0xd0#8, 0x40#8, 0x08#8, 0xad#8, 0xc4#8, 0xf0#8, 0xac#8, 0x8b#8, 0x84#8, 0x96#8, 0x96#8⟩ gcmNistTc13Sched.rk3 = ⟨0x13#8, 0x93#8, 0xb4#8, 0x9e#8, 0x1c#8, 0x28#8, 0x60#8, 0xc9#8, 0xda#8, 0x4b#8, 0x5a#8, 0xf0#8, 0xe3#8, 0x77#8, 0xec#8, 0x1c#8⟩ := rfl
  have h4 : aesEncRound ⟨0x13#8, 0x93#8, 0xb4#8, 0x9e#8, 0x1c#8, 0x28#8, 0x60#8, 0xc9#8, 0xda#8, 0x4b#8, 0x5a#8, 0xf0#8, 0xe3#8, 0x77#8, 0xec#8, 0x1c#8⟩ gcmNistTc13Sched.rk4 = ⟨0xeb#8, 0x3c#8, 0xfd#8, 0xe1#8, 0x25#8, 0xac#8, 0xba#8, 0x78#8, 0x95#8, 0x9b#8, 0xb3#8, 0xef#8, 0x0c#8, 0x5a#8, 0xf6#8, 0x90#8⟩ := rfl
  have h5 : aesEncRound ⟨0xeb#8, 0x3c#8, 0xfd#8, 0xe1#8, 0x25#8, 0xac#8, 0xba#8, 0x78#8, 0x95#8, 0x9b#8, 0xb3#8, 0xef#8, 0x0c#8, 0x5a#8, 0xf6#8, 0x90#8⟩ gcmNistTc13Sched.rk5 = ⟨0x11#8, 0x8a#8, 0x8f#8, 0x76#8, 0x2f#8, 0x5f#8, 0xca#8, 0x6d#8, 0x18#8, 0x80#8, 0x6e#8, 0x9d#8, 0x3d#8, 0x9d#8, 0xea#8, 0x32#8⟩ := rfl
  have h6 : aesEncRound ⟨0x11#8, 0x8a#8, 0x8f#8, 0x76#8, 0x2f#8, 0x5f#8, 0xca#8, 0x6d#8, 0x18#8, 0x80#8, 0x6e#8, 0x9d#8, 0x3d#8, 0x9d#8, 0xea#8, 0x32#8⟩ gcmNistTc13Sched.rk6 = ⟨0xba#8, 0xca#8, 0xe0#8, 0x4a#8, 0x87#8, 0x65#8, 0x67#8, 0x68#8, 0xdd#8, 0x8f#8, 0xdf#8, 0x1b#8, 0xda#8, 0x21#8, 0xd2#8, 0xd1#8⟩ := rfl
  have h7 : aesEncRound ⟨0xba#8, 0xca#8, 0xe0#8, 0x4a#8, 0x87#8, 0x65#8, 0x67#8, 0x68#8, 0xdd#8, 0x8f#8, 0xdf#8, 0x1b#8, 0xda#8, 0x21#8, 0xd2#8, 0xd1#8⟩ gcmNistTc13Sched.rk7 = ⟨0x12#8, 0x63#8, 0x5d#8, 0x69#8, 0x99#8, 0x1f#8, 0x83#8, 0x18#8, 0x1d#8, 0x2c#8, 0x50#8, 0xf4#8, 0xf3#8, 0x83#8, 0xd4#8, 0xe6#8⟩ := rfl
  have h8 : aesEncRound ⟨0x12#8, 0x63#8, 0x5d#8, 0x69#8, 0x99#8, 0x1f#8, 0x83#8, 0x18#8, 0x1d#8, 0x2c#8, 0x50#8, 0xf4#8, 0xf3#8, 0x83#8, 0xd4#8, 0xe6#8⟩ gcmNistTc13Sched.rk8 = ⟨0x91#8, 0x83#8, 0xa9#8, 0xfc#8, 0x25#8, 0xdc#8, 0x72#8, 0xbc#8, 0x6c#8, 0xd8#8, 0xdf#8, 0xf1#8, 0x92#8, 0x8e#8, 0x8d#8, 0x8c#8⟩ := rfl
  have h9 : aesEncRound ⟨0x91#8, 0x83#8, 0xa9#8, 0xfc#8, 0x25#8, 0xdc#8, 0x72#8, 0xbc#8, 0x6c#8, 0xd8#8, 0xdf#8, 0xf1#8, 0x92#8, 0x8e#8, 0x8d#8, 0x8c#8⟩ gcmNistTc13Sched.rk9 = ⟨0x59#8, 0x7a#8, 0xa7#8, 0x97#8, 0x5a#8, 0x67#8, 0xf3#8, 0x89#8, 0x6b#8, 0xd5#8, 0xfd#8, 0x45#8, 0xed#8, 0x56#8, 0x71#8, 0x3a#8⟩ := rfl
  have h10 : aesEncRound ⟨0x59#8, 0x7a#8, 0xa7#8, 0x97#8, 0x5a#8, 0x67#8, 0xf3#8, 0x89#8, 0x6b#8, 0xd5#8, 0xfd#8, 0x45#8, 0xed#8, 0x56#8, 0x71#8, 0x3a#8⟩ gcmNistTc13Sched.rk10 = ⟨0xa9#8, 0xa0#8, 0x80#8, 0xde#8, 0xed#8, 0x39#8, 0xf3#8, 0x65#8, 0x98#8, 0x74#8, 0xf7#8, 0xc9#8, 0x24#8, 0x4c#8, 0x36#8, 0xed#8⟩ := rfl
  have h11 : aesEncRound ⟨0xa9#8, 0xa0#8, 0x80#8, 0xde#8, 0xed#8, 0x39#8, 0xf3#8, 0x65#8, 0x98#8, 0x74#8, 0xf7#8, 0xc9#8, 0x24#8, 0x4c#8, 0x36#8, 0xed#8⟩ gcmNistTc13Sched.rk11 = ⟨0xdb#8, 0xa1#8, 0x47#8, 0xb5#8, 0x18#8, 0x0e#8, 0x9f#8, 0xd6#8, 0x26#8, 0xdf#8, 0xea#8, 0x85#8, 0x6b#8, 0x56#8, 0xc9#8, 0x39#8⟩ := rfl
  have h12 : aesEncRound ⟨0xdb#8, 0xa1#8, 0x47#8, 0xb5#8, 0x18#8, 0x0e#8, 0x9f#8, 0xd6#8, 0x26#8, 0xdf#8, 0xea#8, 0x85#8, 0x6b#8, 0x56#8, 0xc9#8, 0x39#8⟩ gcmNistTc13Sched.rk12 = ⟨0xfd#8, 0xc4#8, 0xd9#8, 0x44#8, 0xb3#8, 0x64#8, 0x8e#8, 0x95#8, 0x7d#8, 0xf5#8, 0x17#8, 0x9f#8, 0x6a#8, 0x43#8, 0x58#8, 0x3f#8⟩ := rfl
  have h13 : aesEncRound ⟨0xfd#8, 0xc4#8, 0xd9#8, 0x44#8, 0xb3#8, 0x64#8, 0x8e#8, 0x95#8, 0x7d#8, 0xf5#8, 0x17#8, 0x9f#8, 0x6a#8, 0x43#8, 0x58#8, 0x3f#8⟩ gcmNistTc13Sched.rk13 = ⟨0x9c#8, 0x41#8, 0x78#8, 0x04#8, 0xe9#8, 0x84#8, 0x0c#8, 0x28#8, 0xf6#8, 0xef#8, 0x5c#8, 0x75#8, 0x2c#8, 0xea#8, 0x8e#8, 0x95#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0x9c#8, 0x41#8, 0x78#8, 0x04#8, 0xe9#8, 0x84#8, 0x0c#8, 0x28#8, 0xf6#8, 0xef#8, 0x5c#8, 0x75#8, 0x2c#8, 0xea#8, 0x8e#8, 0x95#8⟩ gcmNistTc13Sched.rk14 = ⟨0xce#8, 0xa7#8, 0x40#8, 0x3d#8, 0x4d#8, 0x60#8, 0x6b#8, 0x6e#8, 0x07#8, 0x4e#8, 0xc5#8, 0xd3#8, 0xba#8, 0xf3#8, 0x9d#8, 0x18#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc14_ghash_eq : ghashBlocks 0xdc95c078a2408989ad48a21492842087#128 0#128 [0xcea7403d4d606b6e074ec5d3baf39d18#128, 0x00000000000000000000000000000080#128] = 0x83de425c5edc5d498f382c441041ca92#128 := by
  have g0 : gf128Mul (0x00000000000000000000000000000000#128 ^^^ 0xcea7403d4d606b6e074ec5d3baf39d18#128) 0xdc95c078a2408989ad48a21492842087#128 = 0xfd6ab7586e556dba06d69cfe6223b262#128 := rfl
  have g1 : gf128Mul (0xfd6ab7586e556dba06d69cfe6223b262#128 ^^^ 0x00000000000000000000000000000080#128) 0xdc95c078a2408989ad48a21492842087#128 = 0x83de425c5edc5d498f382c441041ca92#128 := rfl
  simp only [ghashBlocks, g0, g1]

private def gcmNistTc15Sched : Aes256Schedule :=
  ⟨⟨0xfe#8, 0xff#8, 0xe9#8, 0x92#8, 0x86#8, 0x65#8, 0x73#8, 0x1c#8, 0x6d#8, 0x6a#8, 0x8f#8, 0x94#8, 0x67#8, 0x30#8, 0x83#8, 0x08#8⟩,
   ⟨0xfe#8, 0xff#8, 0xe9#8, 0x92#8, 0x86#8, 0x65#8, 0x73#8, 0x1c#8, 0x6d#8, 0x6a#8, 0x8f#8, 0x94#8, 0x67#8, 0x30#8, 0x83#8, 0x08#8⟩,
   ⟨0xfb#8, 0x13#8, 0xd9#8, 0x17#8, 0x7d#8, 0x76#8, 0xaa#8, 0x0b#8, 0x10#8, 0x1c#8, 0x25#8, 0x9f#8, 0x77#8, 0x2c#8, 0xa6#8, 0x97#8⟩,
   ⟨0x0b#8, 0x8e#8, 0xcd#8, 0x1a#8, 0x8d#8, 0xeb#8, 0xbe#8, 0x06#8, 0xe0#8, 0x81#8, 0x31#8, 0x92#8, 0x87#8, 0xb1#8, 0xb2#8, 0x9a#8⟩,
   ⟨0x31#8, 0x24#8, 0x61#8, 0x00#8, 0x4c#8, 0x52#8, 0xcb#8, 0x0b#8, 0x5c#8, 0x4e#8, 0xee#8, 0x94#8, 0x2b#8, 0x62#8, 0x48#8, 0x03#8⟩,
   ⟨0xfa#8, 0x24#8, 0x9f#8, 0x61#8, 0x77#8, 0xcf#8, 0x21#8, 0x67#8, 0x97#8, 0x4e#8, 0x10#8, 0xf5#8, 0x10#8, 0xff#8, 0xa2#8, 0x6f#8⟩,
   ⟨0x23#8, 0x1e#8, 0xc9#8, 0xca#8, 0x6f#8, 0x4c#8, 0x02#8, 0xc1#8, 0x33#8, 0x02#8, 0xec#8, 0x55#8, 0x18#8, 0x60#8, 0xa4#8, 0x56#8⟩,
   ⟨0x57#8, 0xf4#8, 0xd6#8, 0xd0#8, 0x20#8, 0x3b#8, 0xf7#8, 0xb7#8, 0xb7#8, 0x75#8, 0xe7#8, 0x42#8, 0xa7#8, 0x8a#8, 0x45#8, 0x2d#8⟩,
   ⟨0x55#8, 0x70#8, 0x11#8, 0x96#8, 0x3a#8, 0x3c#8, 0x13#8, 0x57#8, 0x09#8, 0x3e#8, 0xff#8, 0x02#8, 0x11#8, 0x5e#8, 0x5b#8, 0x54#8⟩,
   ⟨0xd5#8, 0xac#8, 0xef#8, 0xf0#8, 0xf5#8, 0x97#8, 0x18#8, 0x47#8, 0x42#8, 0xe2#8, 0xff#8, 0x05#8, 0xe5#8, 0x68#8, 0xba#8, 0x28#8⟩,
   ⟨0x00#8, 0x84#8, 0x25#8, 0x4f#8, 0x3a#8, 0xb8#8, 0x36#8, 0x18#8, 0x33#8, 0x86#8, 0xc9#8, 0x1a#8, 0x22#8, 0xd8#8, 0x92#8, 0x4e#8⟩,
   ⟨0x46#8, 0xcd#8, 0xa0#8, 0xdf#8, 0xb3#8, 0x5a#8, 0xb8#8, 0x98#8, 0xf1#8, 0xb8#8, 0x47#8, 0x9d#8, 0x14#8, 0xd0#8, 0xfd#8, 0xb5#8⟩,
   ⟨0x50#8, 0xd0#8, 0xf0#8, 0xb5#8, 0x6a#8, 0x68#8, 0xc6#8, 0xad#8, 0x59#8, 0xee#8, 0x0f#8, 0xb7#8, 0x7b#8, 0x36#8, 0x9d#8, 0xf9#8⟩,
   ⟨0x67#8, 0xc8#8, 0xfe#8, 0x46#8, 0xd4#8, 0x92#8, 0x46#8, 0xde#8, 0x25#8, 0x2a#8, 0x01#8, 0x43#8, 0x31#8, 0xfa#8, 0xfc#8, 0xf6#8⟩,
   ⟨0x3d#8, 0x60#8, 0xb2#8, 0x72#8, 0x57#8, 0x08#8, 0x74#8, 0xdf#8, 0x0e#8, 0xe6#8, 0x7b#8, 0x68#8, 0x75#8, 0xd0#8, 0xe6#8, 0x91#8⟩⟩
private theorem gcmNistTc15_expand_eq : aes256ExpandKey gcmNistTc15Key = some gcmNistTc15Sched := by
  unfold gcmNistTc15Key
  have hs0 : aes256ExpandStep 0xfeffe992#32 0x8665731c#32 0x6d6a8f94#32 0x67308308#32 0xfeffe992#32 0x8665731c#32 0x6d6a8f94#32 0x67308308#32 0x01000000#32 = (0xfb13d917#32, 0x7d76aa0b#32, 0x101c259f#32, 0x772ca697#32, 0x0b8ecd1a#32, 0x8debbe06#32, 0xe0813192#32, 0x87b1b29a#32) := rfl
  have hs1 : aes256ExpandStep 0xfb13d917#32 0x7d76aa0b#32 0x101c259f#32 0x772ca697#32 0x0b8ecd1a#32 0x8debbe06#32 0xe0813192#32 0x87b1b29a#32 0x02000000#32 = (0x31246100#32, 0x4c52cb0b#32, 0x5c4eee94#32, 0x2b624803#32, 0xfa249f61#32, 0x77cf2167#32, 0x974e10f5#32, 0x10ffa26f#32) := rfl
  have hs2 : aes256ExpandStep 0x31246100#32 0x4c52cb0b#32 0x5c4eee94#32 0x2b624803#32 0xfa249f61#32 0x77cf2167#32 0x974e10f5#32 0x10ffa26f#32 0x04000000#32 = (0x231ec9ca#32, 0x6f4c02c1#32, 0x3302ec55#32, 0x1860a456#32, 0x57f4d6d0#32, 0x203bf7b7#32, 0xb775e742#32, 0xa78a452d#32) := rfl
  have hs3 : aes256ExpandStep 0x231ec9ca#32 0x6f4c02c1#32 0x3302ec55#32 0x1860a456#32 0x57f4d6d0#32 0x203bf7b7#32 0xb775e742#32 0xa78a452d#32 0x08000000#32 = (0x55701196#32, 0x3a3c1357#32, 0x093eff02#32, 0x115e5b54#32, 0xd5aceff0#32, 0xf5971847#32, 0x42e2ff05#32, 0xe568ba28#32) := rfl
  have hs4 : aes256ExpandStep 0x55701196#32 0x3a3c1357#32 0x093eff02#32 0x115e5b54#32 0xd5aceff0#32 0xf5971847#32 0x42e2ff05#32 0xe568ba28#32 0x10000000#32 = (0x0084254f#32, 0x3ab83618#32, 0x3386c91a#32, 0x22d8924e#32, 0x46cda0df#32, 0xb35ab898#32, 0xf1b8479d#32, 0x14d0fdb5#32) := rfl
  have hs5 : aes256ExpandStep 0x0084254f#32 0x3ab83618#32 0x3386c91a#32 0x22d8924e#32 0x46cda0df#32 0xb35ab898#32 0xf1b8479d#32 0x14d0fdb5#32 0x20000000#32 = (0x50d0f0b5#32, 0x6a68c6ad#32, 0x59ee0fb7#32, 0x7b369df9#32, 0x67c8fe46#32, 0xd49246de#32, 0x252a0143#32, 0x31fafcf6#32) := rfl
  have hs6 : aes256ExpandStep 0x50d0f0b5#32 0x6a68c6ad#32 0x59ee0fb7#32 0x7b369df9#32 0x67c8fe46#32 0xd49246de#32 0x252a0143#32 0x31fafcf6#32 0x40000000#32 = (0x3d60b272#32, 0x570874df#32, 0x0ee67b68#32, 0x75d0e691#32, 0xfab870c7#32, 0x2e2a3619#32, 0x0b00375a#32, 0x3afacbac#32) := rfl
  have hp0 : aesPackWord 0xfe#8 0xff#8 0xe9#8 0x92#8 = 0xfeffe992#32 := rfl
  have hp1 : aesPackWord 0x86#8 0x65#8 0x73#8 0x1c#8 = 0x8665731c#32 := rfl
  have hp2 : aesPackWord 0x6d#8 0x6a#8 0x8f#8 0x94#8 = 0x6d6a8f94#32 := rfl
  have hp3 : aesPackWord 0x67#8 0x30#8 0x83#8 0x08#8 = 0x67308308#32 := rfl
  have hp4 : aesPackWord 0xfe#8 0xff#8 0xe9#8 0x92#8 = 0xfeffe992#32 := rfl
  have hp5 : aesPackWord 0x86#8 0x65#8 0x73#8 0x1c#8 = 0x8665731c#32 := rfl
  have hp6 : aesPackWord 0x6d#8 0x6a#8 0x8f#8 0x94#8 = 0x6d6a8f94#32 := rfl
  have hp7 : aesPackWord 0x67#8 0x30#8 0x83#8 0x08#8 = 0x67308308#32 := rfl
  exact aes256ExpandKey_eq_of_steps hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hs0 hs1 hs2 hs3 hs4 hs5 hs6

private theorem tc15_h_eq : aes256EncryptWithSchedule gcmNistTc15Sched ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩ = ⟨0xac#8, 0xbe#8, 0xf2#8, 0x05#8, 0x79#8, 0xb4#8, 0xb8#8, 0xeb#8, 0xce#8, 0x88#8, 0x9b#8, 0xac#8, 0x87#8, 0x32#8, 0xda#8, 0xd7#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8⟩ gcmNistTc15Sched.rk0 = ⟨0xfe#8, 0xff#8, 0xe9#8, 0x92#8, 0x86#8, 0x65#8, 0x73#8, 0x1c#8, 0x6d#8, 0x6a#8, 0x8f#8, 0x94#8, 0x67#8, 0x30#8, 0x83#8, 0x08#8⟩ := rfl
  have h1 : aesEncRound ⟨0xfe#8, 0xff#8, 0xe9#8, 0x92#8, 0x86#8, 0x65#8, 0x73#8, 0x1c#8, 0x6d#8, 0x6a#8, 0x8f#8, 0x94#8, 0x67#8, 0x30#8, 0x83#8, 0x08#8⟩ gcmNistTc15Sched.rk1 = ⟨0x07#8, 0x7b#8, 0xa9#8, 0x1a#8, 0xab#8, 0x45#8, 0x27#8, 0xa0#8, 0x9b#8, 0xe0#8, 0x34#8, 0xe9#8, 0xe1#8, 0x31#8, 0x73#8, 0x41#8⟩ := rfl
  have h2 : aesEncRound ⟨0x07#8, 0x7b#8, 0xa9#8, 0x1a#8, 0xab#8, 0x45#8, 0x27#8, 0xa0#8, 0x9b#8, 0xe0#8, 0x34#8, 0xe9#8, 0xe1#8, 0x31#8, 0x73#8, 0x41#8⟩ gcmNistTc15Sched.rk2 = ⟨0x43#8, 0xa1#8, 0xdc#8, 0x28#8, 0xac#8, 0xe5#8, 0xd1#8, 0x9c#8, 0x59#8, 0x13#8, 0x70#8, 0x6c#8, 0x2d#8, 0xc7#8, 0xde#8, 0x55#8⟩ := rfl
  have h3 : aesEncRound ⟨0x43#8, 0xa1#8, 0xdc#8, 0x28#8, 0xac#8, 0xe5#8, 0xd1#8, 0x9c#8, 0x59#8, 0x13#8, 0x70#8, 0x6c#8, 0x2d#8, 0xc7#8, 0xde#8, 0x55#8⟩ gcmNistTc15Sched.rk3 = ⟨0xe2#8, 0x32#8, 0xb3#8, 0x5f#8, 0x1a#8, 0x93#8, 0x34#8, 0xa6#8, 0x64#8, 0x92#8, 0x52#8, 0x33#8, 0x14#8, 0x1f#8, 0xd4#8, 0x45#8⟩ := rfl
  have h4 : aesEncRound ⟨0xe2#8, 0x32#8, 0xb3#8, 0x5f#8, 0x1a#8, 0x93#8, 0x34#8, 0xa6#8, 0x64#8, 0x92#8, 0x52#8, 0x33#8, 0x14#8, 0x1f#8, 0xd4#8, 0x45#8⟩ gcmNistTc15Sched.rk4 = ⟨0x0b#8, 0x71#8, 0x97#8, 0xb3#8, 0x45#8, 0x79#8, 0xfc#8, 0x74#8, 0xc8#8, 0x05#8, 0xdb#8, 0xb4#8, 0x7a#8, 0x35#8, 0xff#8, 0xb0#8⟩ := rfl
  have h5 : aesEncRound ⟨0x0b#8, 0x71#8, 0x97#8, 0xb3#8, 0x45#8, 0x79#8, 0xfc#8, 0x74#8, 0xc8#8, 0x05#8, 0xdb#8, 0xb4#8, 0x7a#8, 0x35#8, 0xff#8, 0xb0#8⟩ gcmNistTc15Sched.rk5 = ⟨0x33#8, 0x4f#8, 0x59#8, 0xc6#8, 0x6d#8, 0x20#8, 0xbf#8, 0x72#8, 0xe7#8, 0x80#8, 0xc8#8, 0xf7#8, 0x7c#8, 0x3e#8, 0x2c#8, 0x08#8⟩ := rfl
  have h6 : aesEncRound ⟨0x33#8, 0x4f#8, 0x59#8, 0xc6#8, 0x6d#8, 0x20#8, 0xbf#8, 0x72#8, 0xe7#8, 0x80#8, 0xc8#8, 0xf7#8, 0x7c#8, 0x3e#8, 0x2c#8, 0x08#8⟩ gcmNistTc15Sched.rk6 = ⟨0xa4#8, 0xbb#8, 0x26#8, 0xab#8, 0x9e#8, 0xd6#8, 0xd6#8, 0x4a#8, 0x46#8, 0xef#8, 0x87#8, 0x0b#8, 0xcf#8, 0x13#8, 0x98#8, 0x3a#8⟩ := rfl
  have h7 : aesEncRound ⟨0xa4#8, 0xbb#8, 0x26#8, 0xab#8, 0x9e#8, 0xd6#8, 0xd6#8, 0x4a#8, 0x46#8, 0xef#8, 0x87#8, 0x0b#8, 0xcf#8, 0x13#8, 0x98#8, 0x3a#8⟩ gcmNistTc15Sched.rk7 = ⟨0x53#8, 0xf3#8, 0xdc#8, 0xf1#8, 0x68#8, 0x3d#8, 0x09#8, 0xf7#8, 0xa5#8, 0x01#8, 0x54#8, 0x91#8, 0x50#8, 0xe5#8, 0xaf#8, 0xe2#8⟩ := rfl
  have h8 : aesEncRound ⟨0x53#8, 0xf3#8, 0xdc#8, 0xf1#8, 0x68#8, 0x3d#8, 0x09#8, 0xf7#8, 0xa5#8, 0x01#8, 0x54#8, 0x91#8, 0x50#8, 0xe5#8, 0xaf#8, 0xe2#8⟩ gcmNistTc15Sched.rk8 = ⟨0x45#8, 0x2b#8, 0x28#8, 0x96#8, 0xec#8, 0xab#8, 0x20#8, 0xc4#8, 0x9b#8, 0x68#8, 0x8f#8, 0x87#8, 0x20#8, 0x95#8, 0x9f#8, 0xb4#8⟩ := rfl
  have h9 : aesEncRound ⟨0x45#8, 0x2b#8, 0x28#8, 0x96#8, 0xec#8, 0xab#8, 0x20#8, 0xc4#8, 0x9b#8, 0x68#8, 0x8f#8, 0x87#8, 0x20#8, 0x95#8, 0x9f#8, 0xb4#8⟩ gcmNistTc15Sched.rk9 = ⟨0x51#8, 0x1e#8, 0x89#8, 0x52#8, 0xf6#8, 0x35#8, 0x95#8, 0xab#8, 0x3c#8, 0xe2#8, 0x8d#8, 0x1f#8, 0x38#8, 0xf3#8, 0xb0#8, 0x82#8⟩ := rfl
  have h10 : aesEncRound ⟨0x51#8, 0x1e#8, 0x89#8, 0x52#8, 0xf6#8, 0x35#8, 0x95#8, 0xab#8, 0x3c#8, 0xe2#8, 0x8d#8, 0x1f#8, 0x38#8, 0xf3#8, 0xb0#8, 0x82#8⟩ gcmNistTc15Sched.rk10 = ⟨0x56#8, 0x96#8, 0xed#8, 0xca#8, 0xea#8, 0xe3#8, 0x39#8, 0xa1#8, 0x2c#8, 0xe7#8, 0xdc#8, 0x52#8, 0x50#8, 0x85#8, 0xe8#8, 0x84#8⟩ := rfl
  have h11 : aesEncRound ⟨0x56#8, 0x96#8, 0xed#8, 0xca#8, 0xea#8, 0xe3#8, 0x39#8, 0xa1#8, 0x2c#8, 0xe7#8, 0xdc#8, 0x52#8, 0x50#8, 0x85#8, 0xe8#8, 0x84#8⟩ gcmNistTc15Sched.rk11 = ⟨0xd5#8, 0x90#8, 0xf6#8, 0x3e#8, 0xee#8, 0x2c#8, 0x1a#8, 0xed#8, 0xd6#8, 0x31#8, 0x5d#8, 0xa8#8, 0x0b#8, 0x8e#8, 0x1a#8, 0xc2#8⟩ := rfl
  have h12 : aesEncRound ⟨0xd5#8, 0x90#8, 0xf6#8, 0x3e#8, 0xee#8, 0x2c#8, 0x1a#8, 0xed#8, 0xd6#8, 0x31#8, 0x5d#8, 0xa8#8, 0x0b#8, 0x8e#8, 0x1a#8, 0xc2#8⟩ gcmNistTc15Sched.rk12 = ⟨0xac#8, 0xc0#8, 0x75#8, 0xc7#8, 0x78#8, 0x9a#8, 0xbb#8, 0xcf#8, 0x92#8, 0xb9#8, 0x9b#8, 0x47#8, 0xed#8, 0xe2#8, 0xd4#8, 0xd9#8⟩ := rfl
  have h13 : aesEncRound ⟨0xac#8, 0xc0#8, 0x75#8, 0xc7#8, 0x78#8, 0x9a#8, 0xbb#8, 0xcf#8, 0x92#8, 0xb9#8, 0x9b#8, 0x47#8, 0xed#8, 0xe2#8, 0xd4#8, 0xd9#8⟩ gcmNistTc15Sched.rk13 = ⟨0xac#8, 0x3b#8, 0xa0#8, 0x28#8, 0xc3#8, 0x9c#8, 0x6d#8, 0x88#8, 0x1f#8, 0x78#8, 0x72#8, 0x98#8, 0x04#8, 0x45#8, 0x27#8, 0x02#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0xac#8, 0x3b#8, 0xa0#8, 0x28#8, 0xc3#8, 0x9c#8, 0x6d#8, 0x88#8, 0x1f#8, 0x78#8, 0x72#8, 0x98#8, 0x04#8, 0x45#8, 0x27#8, 0x02#8⟩ gcmNistTc15Sched.rk14 = ⟨0xac#8, 0xbe#8, 0xf2#8, 0x05#8, 0x79#8, 0xb4#8, 0xb8#8, 0xeb#8, 0xce#8, 0x88#8, 0x9b#8, 0xac#8, 0x87#8, 0x32#8, 0xda#8, 0xd7#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc15_ej0_eq : aes256EncryptWithSchedule gcmNistTc15Sched ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ = ⟨0xfd#8, 0x2c#8, 0xaa#8, 0x16#8, 0xa5#8, 0x83#8, 0x2e#8, 0x76#8, 0xaa#8, 0x13#8, 0x2c#8, 0x14#8, 0x53#8, 0xee#8, 0xda#8, 0x7e#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ gcmNistTc15Sched.rk0 = ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x09#8⟩ := rfl
  have h1 : aesEncRound ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x09#8⟩ gcmNistTc15Sched.rk1 = ⟨0x9c#8, 0x26#8, 0x61#8, 0x2f#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ := rfl
  have h2 : aesEncRound ⟨0x9c#8, 0x26#8, 0x61#8, 0x2f#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ gcmNistTc15Sched.rk2 = ⟨0xec#8, 0x77#8, 0x89#8, 0x59#8, 0x30#8, 0x10#8, 0x78#8, 0xd3#8, 0x60#8, 0xd0#8, 0xe0#8, 0x43#8, 0xa9#8, 0x61#8, 0x92#8, 0xb3#8⟩ := rfl
  have h3 : aesEncRound ⟨0xec#8, 0x77#8, 0x89#8, 0x59#8, 0x30#8, 0x10#8, 0x78#8, 0xd3#8, 0x60#8, 0xd0#8, 0xe0#8, 0x43#8, 0xa9#8, 0x61#8, 0x92#8, 0xb3#8⟩ gcmNistTc15Sched.rk3 = ⟨0x45#8, 0x9a#8, 0xa7#8, 0xa2#8, 0x91#8, 0x15#8, 0x12#8, 0xb8#8, 0xb0#8, 0x00#8, 0xf1#8, 0x7d#8, 0x98#8, 0x56#8, 0xd9#8, 0x89#8⟩ := rfl
  have h4 : aesEncRound ⟨0x45#8, 0x9a#8, 0xa7#8, 0xa2#8, 0x91#8, 0x15#8, 0x12#8, 0xb8#8, 0xb0#8, 0x00#8, 0xf1#8, 0x7d#8, 0x98#8, 0x56#8, 0xd9#8, 0x89#8⟩ gcmNistTc15Sched.rk4 = ⟨0x00#8, 0xa7#8, 0xfd#8, 0x1f#8, 0xff#8, 0x70#8, 0x0d#8, 0xb1#8, 0x71#8, 0x58#8, 0xb4#8, 0x93#8, 0x42#8, 0xf0#8, 0x25#8, 0x5d#8⟩ := rfl
  have h5 : aesEncRound ⟨0x00#8, 0xa7#8, 0xfd#8, 0x1f#8, 0xff#8, 0x70#8, 0x0d#8, 0xb1#8, 0x71#8, 0x58#8, 0xb4#8, 0x93#8, 0x42#8, 0xf0#8, 0x25#8, 0x5d#8⟩ gcmNistTc15Sched.rk5 = ⟨0x0e#8, 0x25#8, 0x78#8, 0x80#8, 0x1a#8, 0x8c#8, 0x78#8, 0x93#8, 0xd9#8, 0xda#8, 0xd4#8, 0x58#8, 0xa7#8, 0xd5#8, 0x18#8, 0x33#8⟩ := rfl
  have h6 : aesEncRound ⟨0x0e#8, 0x25#8, 0x78#8, 0x80#8, 0x1a#8, 0x8c#8, 0x78#8, 0x93#8, 0xd9#8, 0xda#8, 0xd4#8, 0x58#8, 0xa7#8, 0xd5#8, 0x18#8, 0x33#8⟩ gcmNistTc15Sched.rk6 = ⟨0x49#8, 0x66#8, 0xc8#8, 0x9d#8, 0xa9#8, 0x61#8, 0xfa#8, 0x47#8, 0x3c#8, 0x32#8, 0xc6#8, 0x16#8, 0x37#8, 0xf7#8, 0x1a#8, 0xe5#8⟩ := rfl
  have h7 : aesEncRound ⟨0x49#8, 0x66#8, 0xc8#8, 0x9d#8, 0xa9#8, 0x61#8, 0xfa#8, 0x47#8, 0x3c#8, 0x32#8, 0xc6#8, 0x16#8, 0x37#8, 0xf7#8, 0x1a#8, 0xe5#8⟩ gcmNistTc15Sched.rk7 = ⟨0x66#8, 0x14#8, 0x01#8, 0x6f#8, 0x04#8, 0x0d#8, 0xba#8, 0xe4#8, 0x8a#8, 0xcd#8, 0x54#8, 0xbf#8, 0xb7#8, 0x46#8, 0x7f#8, 0x08#8⟩ := rfl
  have h8 : aesEncRound ⟨0x66#8, 0x14#8, 0x01#8, 0x6f#8, 0x04#8, 0x0d#8, 0xba#8, 0xe4#8, 0x8a#8, 0xcd#8, 0x54#8, 0xbf#8, 0xb7#8, 0x46#8, 0x7f#8, 0x08#8⟩ gcmNistTc15Sched.rk8 = ⟨0x41#8, 0xa6#8, 0xe5#8, 0x54#8, 0x63#8, 0x6a#8, 0x00#8, 0x7e#8, 0x0e#8, 0x19#8, 0x98#8, 0x74#8, 0xb1#8, 0x17#8, 0xe3#8, 0xaa#8⟩ := rfl
  have h9 : aesEncRound ⟨0x41#8, 0xa6#8, 0xe5#8, 0x54#8, 0x63#8, 0x6a#8, 0x00#8, 0x7e#8, 0x0e#8, 0x19#8, 0x98#8, 0x74#8, 0xb1#8, 0x17#8, 0xe3#8, 0xaa#8⟩ gcmNistTc15Sched.rk9 = ⟨0x24#8, 0x4d#8, 0x0d#8, 0x69#8, 0x4e#8, 0xcc#8, 0x75#8, 0xd4#8, 0x2e#8, 0x31#8, 0x03#8, 0x37#8, 0xf3#8, 0xdf#8, 0x3d#8, 0x13#8⟩ := rfl
  have h10 : aesEncRound ⟨0x24#8, 0x4d#8, 0x0d#8, 0x69#8, 0x4e#8, 0xcc#8, 0x75#8, 0xd4#8, 0x2e#8, 0x31#8, 0x03#8, 0x37#8, 0xf3#8, 0xdf#8, 0x3d#8, 0x13#8⟩ gcmNistTc15Sched.rk10 = ⟨0xb7#8, 0xd4#8, 0x29#8, 0xdf#8, 0xe8#8, 0x92#8, 0x80#8, 0x60#8, 0x77#8, 0xba#8, 0x0b#8, 0x90#8, 0x01#8, 0x2e#8, 0xe8#8, 0x08#8⟩ := rfl
  have h11 : aesEncRound ⟨0xb7#8, 0xd4#8, 0x29#8, 0xdf#8, 0xe8#8, 0x92#8, 0x80#8, 0x60#8, 0x77#8, 0xba#8, 0x0b#8, 0x90#8, 0x01#8, 0x2e#8, 0xe8#8, 0x08#8⟩ gcmNistTc15Sched.rk11 = ⟨0xc5#8, 0xb7#8, 0x40#8, 0x3b#8, 0x9c#8, 0x1a#8, 0x43#8, 0x66#8, 0x26#8, 0x0b#8, 0xb9#8, 0xb6#8, 0x99#8, 0x10#8, 0xe8#8, 0x74#8⟩ := rfl
  have h12 : aesEncRound ⟨0xc5#8, 0xb7#8, 0x40#8, 0x3b#8, 0x9c#8, 0x1a#8, 0x43#8, 0x66#8, 0x26#8, 0x0b#8, 0xb9#8, 0xb6#8, 0x99#8, 0x10#8, 0xe8#8, 0x74#8⟩ gcmNistTc15Sched.rk12 = ⟨0x3e#8, 0x41#8, 0xf5#8, 0x8f#8, 0xc9#8, 0xb4#8, 0x23#8, 0xbb#8, 0xd3#8, 0xbe#8, 0x75#8, 0x10#8, 0x08#8, 0xf1#8, 0x3c#8, 0xff#8⟩ := rfl
  have h13 : aesEncRound ⟨0x3e#8, 0x41#8, 0xf5#8, 0x8f#8, 0xc9#8, 0xb4#8, 0x23#8, 0xbb#8, 0xd3#8, 0xbe#8, 0x75#8, 0x10#8, 0x08#8, 0xf1#8, 0x3c#8, 0xff#8⟩ gcmNistTc15Sched.rk13 = ⟨0x1f#8, 0xd1#8, 0xda#8, 0xb7#8, 0x04#8, 0x5d#8, 0x6d#8, 0x01#8, 0x1d#8, 0xce#8, 0x34#8, 0x61#8, 0x23#8, 0x77#8, 0x46#8, 0x8c#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0x1f#8, 0xd1#8, 0xda#8, 0xb7#8, 0x04#8, 0x5d#8, 0x6d#8, 0x01#8, 0x1d#8, 0xce#8, 0x34#8, 0x61#8, 0x23#8, 0x77#8, 0x46#8, 0x8c#8⟩ gcmNistTc15Sched.rk14 = ⟨0xfd#8, 0x2c#8, 0xaa#8, 0x16#8, 0xa5#8, 0x83#8, 0x2e#8, 0x76#8, 0xaa#8, 0x13#8, 0x2c#8, 0x14#8, 0x53#8, 0xee#8, 0xda#8, 0x7e#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc15_ks0_eq : aes256EncryptWithSchedule gcmNistTc15Sched ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ = ⟨0x8b#8, 0x1c#8, 0xf3#8, 0xd5#8, 0x61#8, 0xd2#8, 0x7b#8, 0xe2#8, 0x51#8, 0x26#8, 0x3e#8, 0x66#8, 0x85#8, 0x71#8, 0x64#8, 0xe7#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ gcmNistTc15Sched.rk0 = ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0a#8⟩ := rfl
  have h1 : aesEncRound ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0a#8⟩ gcmNistTc15Sched.rk1 = ⟨0xfa#8, 0x40#8, 0xcb#8, 0xe3#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ := rfl
  have h2 : aesEncRound ⟨0xfa#8, 0x40#8, 0xcb#8, 0xe3#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ gcmNistTc15Sched.rk2 = ⟨0x11#8, 0x84#8, 0x7a#8, 0x57#8, 0x34#8, 0x14#8, 0x74#8, 0xdb#8, 0x90#8, 0xdb#8, 0x1b#8, 0xb3#8, 0xb0#8, 0x86#8, 0x6c#8, 0x4d#8⟩ := rfl
  have h3 : aesEncRound ⟨0x11#8, 0x84#8, 0x7a#8, 0x57#8, 0x34#8, 0x14#8, 0x74#8, 0xdb#8, 0x90#8, 0xdb#8, 0x1b#8, 0xb3#8, 0xb0#8, 0x86#8, 0x6c#8, 0x4d#8⟩ gcmNistTc15Sched.rk3 = ⟨0x4d#8, 0xea#8, 0xce#8, 0x0f#8, 0x66#8, 0x31#8, 0x52#8, 0x71#8, 0x8f#8, 0xa5#8, 0x6a#8, 0xc5#8, 0x4c#8, 0x28#8, 0x82#8, 0xbf#8⟩ := rfl
  have h4 : aesEncRound ⟨0x4d#8, 0xea#8, 0xce#8, 0x0f#8, 0x66#8, 0x31#8, 0x52#8, 0x71#8, 0x8f#8, 0xa5#8, 0x6a#8, 0xc5#8, 0x4c#8, 0x28#8, 0x82#8, 0xbf#8⟩ gcmNistTc15Sched.rk4 = ⟨0xb4#8, 0x5c#8, 0x59#8, 0xeb#8, 0x45#8, 0x2e#8, 0x42#8, 0xa7#8, 0xce#8, 0x70#8, 0x5a#8, 0xe3#8, 0x4d#8, 0xf8#8, 0x17#8, 0xa8#8⟩ := rfl
  have h5 : aesEncRound ⟨0xb4#8, 0x5c#8, 0x59#8, 0xeb#8, 0x45#8, 0x2e#8, 0x42#8, 0xa7#8, 0xce#8, 0x70#8, 0x5a#8, 0xe3#8, 0x4d#8, 0xf8#8, 0x17#8, 0xa8#8⟩ gcmNistTc15Sched.rk5 = ⟨0xd4#8, 0xd0#8, 0x19#8, 0xfd#8, 0x41#8, 0xe1#8, 0xc5#8, 0xbd#8, 0xce#8, 0x5d#8, 0xb3#8, 0x41#8, 0x2e#8, 0xed#8, 0x60#8, 0x15#8⟩ := rfl
  have h6 : aesEncRound ⟨0xd4#8, 0xd0#8, 0x19#8, 0xfd#8, 0x41#8, 0xe1#8, 0xc5#8, 0xbd#8, 0xce#8, 0x5d#8, 0xb3#8, 0x41#8, 0x2e#8, 0xed#8, 0x60#8, 0x15#8⟩ gcmNistTc15Sched.rk6 = ⟨0x94#8, 0x53#8, 0x48#8, 0x35#8, 0x22#8, 0x68#8, 0x8a#8, 0x6b#8, 0x6f#8, 0x3e#8, 0x0f#8, 0xa6#8, 0xcf#8, 0xc3#8, 0x2c#8, 0xce#8⟩ := rfl
  have h7 : aesEncRound ⟨0x94#8, 0x53#8, 0x48#8, 0x35#8, 0x22#8, 0x68#8, 0x8a#8, 0x6b#8, 0x6f#8, 0x3e#8, 0x0f#8, 0xa6#8, 0xcf#8, 0xc3#8, 0x2c#8, 0xce#8⟩ gcmNistTc15Sched.rk7 = ⟨0x21#8, 0x4d#8, 0xdb#8, 0x88#8, 0x37#8, 0xd2#8, 0x95#8, 0xed#8, 0xa3#8, 0x08#8, 0x44#8, 0x23#8, 0xde#8, 0x67#8, 0xb2#8, 0x73#8⟩ := rfl
  have h8 : aesEncRound ⟨0x21#8, 0x4d#8, 0xdb#8, 0x88#8, 0x37#8, 0xd2#8, 0x95#8, 0xed#8, 0xa3#8, 0x08#8, 0x44#8, 0x23#8, 0xde#8, 0x67#8, 0xb2#8, 0x73#8⟩ gcmNistTc15Sched.rk8 = ⟨0xe4#8, 0x5e#8, 0xe5#8, 0x21#8, 0xb6#8, 0x5b#8, 0x80#8, 0x76#8, 0x65#8, 0xa0#8, 0xe6#8, 0x8a#8, 0x19#8, 0xc6#8, 0x9b#8, 0xf6#8⟩ := rfl
  have h9 : aesEncRound ⟨0xe4#8, 0x5e#8, 0xe5#8, 0x21#8, 0xb6#8, 0x5b#8, 0x80#8, 0x76#8, 0x65#8, 0xa0#8, 0xe6#8, 0x8a#8, 0x19#8, 0xc6#8, 0x9b#8, 0xf6#8⟩ gcmNistTc15Sched.rk9 = ⟨0x80#8, 0x7c#8, 0x7e#8, 0x78#8, 0xbb#8, 0xc3#8, 0x82#8, 0x80#8, 0xfe#8, 0x94#8, 0xe7#8, 0xcf#8, 0x0d#8, 0x3e#8, 0x35#8, 0x26#8⟩ := rfl
  have h10 : aesEncRound ⟨0x80#8, 0x7c#8, 0x7e#8, 0x78#8, 0xbb#8, 0xc3#8, 0x82#8, 0x80#8, 0xfe#8, 0x94#8, 0xe7#8, 0xcf#8, 0x0d#8, 0x3e#8, 0x35#8, 0x26#8⟩ gcmNistTc15Sched.rk10 = ⟨0x90#8, 0x45#8, 0xf7#8, 0x4c#8, 0xb9#8, 0x0b#8, 0x16#8, 0xea#8, 0xad#8, 0x81#8, 0x71#8, 0x0c#8, 0x3e#8, 0x90#8, 0xf6#8, 0x20#8⟩ := rfl
  have h11 : aesEncRound ⟨0x90#8, 0x45#8, 0xf7#8, 0x4c#8, 0xb9#8, 0x0b#8, 0x16#8, 0xea#8, 0xad#8, 0x81#8, 0x71#8, 0x0c#8, 0x3e#8, 0x90#8, 0xf6#8, 0x20#8⟩ gcmNistTc15Sched.rk11 = ⟨0xef#8, 0xb2#8, 0x74#8, 0x82#8, 0x60#8, 0xfb#8, 0x1d#8, 0x7e#8, 0x8f#8, 0xd2#8, 0xf0#8, 0x24#8, 0x60#8, 0x89#8, 0xb6#8, 0xb6#8⟩ := rfl
  have h12 : aesEncRound ⟨0xef#8, 0xb2#8, 0x74#8, 0x82#8, 0x60#8, 0xfb#8, 0x1d#8, 0x7e#8, 0x8f#8, 0xd2#8, 0xf0#8, 0x24#8, 0x60#8, 0x89#8, 0xb6#8, 0xb6#8⟩ gcmNistTc15Sched.rk12 = ⟨0x26#8, 0xd0#8, 0xf1#8, 0xd0#8, 0x48#8, 0x08#8, 0x0a#8, 0x1b#8, 0x2c#8, 0x96#8, 0xea#8, 0xea#8, 0x0b#8, 0x49#8, 0x73#8, 0x6d#8⟩ := rfl
  have h13 : aesEncRound ⟨0x26#8, 0xd0#8, 0xf1#8, 0xd0#8, 0x48#8, 0x08#8, 0x0a#8, 0x1b#8, 0x2c#8, 0x96#8, 0xea#8, 0xea#8, 0x0b#8, 0x49#8, 0x73#8, 0x6d#8⟩ gcmNistTc15Sched.rk13 = ⟨0x79#8, 0xf1#8, 0x68#8, 0x8b#8, 0x24#8, 0x01#8, 0x11#8, 0xd7#8, 0x84#8, 0x7a#8, 0xf8#8, 0x0f#8, 0x17#8, 0x1f#8, 0xfb#8, 0x89#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0x79#8, 0xf1#8, 0x68#8, 0x8b#8, 0x24#8, 0x01#8, 0x11#8, 0xd7#8, 0x84#8, 0x7a#8, 0xf8#8, 0x0f#8, 0x17#8, 0x1f#8, 0xfb#8, 0x89#8⟩ gcmNistTc15Sched.rk14 = ⟨0x8b#8, 0x1c#8, 0xf3#8, 0xd5#8, 0x61#8, 0xd2#8, 0x7b#8, 0xe2#8, 0x51#8, 0x26#8, 0x3e#8, 0x66#8, 0x85#8, 0x71#8, 0x64#8, 0xe7#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc15_ks1_eq : aes256EncryptWithSchedule gcmNistTc15Sched ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8⟩ = ⟨0xe2#8, 0x9d#8, 0x25#8, 0x8f#8, 0xaa#8, 0xd1#8, 0x37#8, 0x13#8, 0x5b#8, 0xd4#8, 0x92#8, 0x80#8, 0xaf#8, 0x64#8, 0x5b#8, 0xd8#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8⟩ gcmNistTc15Sched.rk0 = ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0b#8⟩ := rfl
  have h1 : aesEncRound ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0b#8⟩ gcmNistTc15Sched.rk1 = ⟨0xb6#8, 0x0c#8, 0x1f#8, 0x7b#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ := rfl
  have h2 : aesEncRound ⟨0xb6#8, 0x0c#8, 0x1f#8, 0x7b#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ gcmNistTc15Sched.rk2 = ⟨0xd7#8, 0xe7#8, 0x19#8, 0xf2#8, 0x04#8, 0x24#8, 0x24#8, 0xbb#8, 0x4f#8, 0xa1#8, 0xbe#8, 0x6c#8, 0xb2#8, 0x73#8, 0x9b#8, 0xba#8⟩ := rfl
  have h3 : aesEncRound ⟨0xd7#8, 0xe7#8, 0x19#8, 0xf2#8, 0x04#8, 0x24#8, 0x24#8, 0xbb#8, 0x4f#8, 0xa1#8, 0xbe#8, 0x6c#8, 0xb2#8, 0x73#8, 0x9b#8, 0xba#8⟩ gcmNistTc15Sched.rk3 = ⟨0x17#8, 0xf1#8, 0xb5#8, 0x63#8, 0xb9#8, 0xc8#8, 0xd6#8, 0x24#8, 0x47#8, 0x8d#8, 0xac#8, 0x91#8, 0x28#8, 0xbf#8, 0x8d#8, 0xc1#8⟩ := rfl
  have h4 : aesEncRound ⟨0x17#8, 0xf1#8, 0xb5#8, 0x63#8, 0xb9#8, 0xc8#8, 0xd6#8, 0x24#8, 0x47#8, 0x8d#8, 0xac#8, 0x91#8, 0x28#8, 0xbf#8, 0x8d#8, 0xc1#8⟩ gcmNistTc15Sched.rk4 = ⟨0x00#8, 0xcf#8, 0xc8#8, 0x82#8, 0xa1#8, 0xa2#8, 0x6c#8, 0x1c#8, 0xfc#8, 0xac#8, 0xad#8, 0xde#8, 0xcc#8, 0x8f#8, 0xb2#8, 0x11#8⟩ := rfl
  have h5 : aesEncRound ⟨0x00#8, 0xcf#8, 0xc8#8, 0x82#8, 0xa1#8, 0xa2#8, 0x6c#8, 0x1c#8, 0xfc#8, 0xac#8, 0xad#8, 0xde#8, 0xcc#8, 0x8f#8, 0xb2#8, 0x11#8⟩ gcmNistTc15Sched.rk5 = ⟨0x65#8, 0x15#8, 0x6a#8, 0x74#8, 0x9f#8, 0x8e#8, 0xd9#8, 0xb1#8, 0x0d#8, 0xa7#8, 0xa7#8, 0x86#8, 0x4e#8, 0x56#8, 0xe4#8, 0x52#8⟩ := rfl
  have h6 : aesEncRound ⟨0x65#8, 0x15#8, 0x6a#8, 0x74#8, 0x9f#8, 0x8e#8, 0xd9#8, 0xb1#8, 0x0d#8, 0xa7#8, 0xa7#8, 0x86#8, 0x4e#8, 0x56#8, 0xe4#8, 0x52#8⟩ gcmNistTc15Sched.rk6 = ⟨0xce#8, 0x85#8, 0x25#8, 0x58#8, 0xdd#8, 0x06#8, 0xfa#8, 0xbd#8, 0x84#8, 0x62#8, 0xcd#8, 0x0f#8, 0xdc#8, 0xe6#8, 0x74#8, 0xc3#8⟩ := rfl
  have h7 : aesEncRound ⟨0xce#8, 0x85#8, 0x25#8, 0x58#8, 0xdd#8, 0x06#8, 0xfa#8, 0xbd#8, 0x84#8, 0x62#8, 0xcd#8, 0x0f#8, 0xdc#8, 0xe6#8, 0x74#8, 0xc3#8⟩ gcmNistTc15Sched.rk7 = ⟨0x78#8, 0x53#8, 0x21#8, 0xd8#8, 0xa4#8, 0x72#8, 0x1d#8, 0x03#8, 0xc5#8, 0x16#8, 0xc6#8, 0xe6#8, 0x49#8, 0x38#8, 0x94#8, 0xea#8⟩ := rfl
  have h8 : aesEncRound ⟨0x78#8, 0x53#8, 0x21#8, 0xd8#8, 0xa4#8, 0x72#8, 0x1d#8, 0x03#8, 0xc5#8, 0x16#8, 0xc6#8, 0xe6#8, 0x49#8, 0x38#8, 0x94#8, 0xea#8⟩ gcmNistTc15Sched.rk8 = ⟨0xc5#8, 0x0c#8, 0x0c#8, 0xa8#8, 0x22#8, 0xfc#8, 0xfa#8, 0x2b#8, 0xd1#8, 0xf1#8, 0x32#8, 0xff#8, 0x61#8, 0xdd#8, 0x57#8, 0x57#8⟩ := rfl
  have h9 : aesEncRound ⟨0xc5#8, 0x0c#8, 0x0c#8, 0xa8#8, 0x22#8, 0xfc#8, 0xfa#8, 0x2b#8, 0xd1#8, 0xf1#8, 0x32#8, 0xff#8, 0x61#8, 0xdd#8, 0x57#8, 0x57#8⟩ gcmNistTc15Sched.rk9 = ⟨0x31#8, 0x4f#8, 0x52#8, 0x24#8, 0xa9#8, 0x72#8, 0xc1#8, 0x8c#8, 0x69#8, 0xad#8, 0xef#8, 0x81#8, 0x02#8, 0x01#8, 0xcb#8, 0xfd#8⟩ := rfl
  have h10 : aesEncRound ⟨0x31#8, 0x4f#8, 0x52#8, 0x24#8, 0xa9#8, 0x72#8, 0xc1#8, 0x8c#8, 0x69#8, 0xad#8, 0xef#8, 0x81#8, 0x02#8, 0x01#8, 0xcb#8, 0xfd#8⟩ gcmNistTc15Sched.rk10 = ⟨0xde#8, 0xed#8, 0xfb#8, 0x2a#8, 0x0a#8, 0x4d#8, 0x14#8, 0x90#8, 0x3a#8, 0xe3#8, 0xe0#8, 0xbe#8, 0x2f#8, 0x38#8, 0x85#8, 0x33#8⟩ := rfl
  have h11 : aesEncRound ⟨0xde#8, 0xed#8, 0xfb#8, 0x2a#8, 0x0a#8, 0x4d#8, 0x14#8, 0x90#8, 0x3a#8, 0xe3#8, 0xe0#8, 0xbe#8, 0x2f#8, 0x38#8, 0x85#8, 0x33#8⟩ gcmNistTc15Sched.rk11 = ⟨0x60#8, 0xf6#8, 0xd9#8, 0x67#8, 0x3c#8, 0x58#8, 0xcf#8, 0x66#8, 0x8c#8, 0x47#8, 0x7e#8, 0xce#8, 0x95#8, 0xd4#8, 0xbb#8, 0x62#8⟩ := rfl
  have h12 : aesEncRound ⟨0x60#8, 0xf6#8, 0xd9#8, 0x67#8, 0x3c#8, 0x58#8, 0xcf#8, 0x66#8, 0x8c#8, 0x47#8, 0x7e#8, 0xce#8, 0x95#8, 0xd4#8, 0xbb#8, 0x62#8⟩ gcmNistTc15Sched.rk12 = ⟨0x0c#8, 0x70#8, 0x52#8, 0x08#8, 0x33#8, 0x78#8, 0xd6#8, 0xd0#8, 0x4f#8, 0x76#8, 0x1c#8, 0x00#8, 0xe8#8, 0x96#8, 0x7c#8, 0x42#8⟩ := rfl
  have h13 : aesEncRound ⟨0x0c#8, 0x70#8, 0x52#8, 0x08#8, 0x33#8, 0x78#8, 0xd6#8, 0xd0#8, 0x4f#8, 0x76#8, 0x1c#8, 0x00#8, 0xe8#8, 0x96#8, 0x7c#8, 0x42#8⟩ gcmNistTc15Sched.rk13 = ⟨0xef#8, 0xc6#8, 0xeb#8, 0x27#8, 0x21#8, 0x21#8, 0xcd#8, 0xc8#8, 0xed#8, 0xe5#8, 0x85#8, 0xa4#8, 0x7a#8, 0xa1#8, 0x64#8, 0x21#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0xef#8, 0xc6#8, 0xeb#8, 0x27#8, 0x21#8, 0x21#8, 0xcd#8, 0xc8#8, 0xed#8, 0xe5#8, 0x85#8, 0xa4#8, 0x7a#8, 0xa1#8, 0x64#8, 0x21#8⟩ gcmNistTc15Sched.rk14 = ⟨0xe2#8, 0x9d#8, 0x25#8, 0x8f#8, 0xaa#8, 0xd1#8, 0x37#8, 0x13#8, 0x5b#8, 0xd4#8, 0x92#8, 0x80#8, 0xaf#8, 0x64#8, 0x5b#8, 0xd8#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc15_ks2_eq : aes256EncryptWithSchedule gcmNistTc15Sched ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8⟩ = ⟨0x90#8, 0x8c#8, 0x82#8, 0xdd#8, 0xcc#8, 0x65#8, 0xb2#8, 0x6e#8, 0x88#8, 0x7f#8, 0x85#8, 0x34#8, 0x1f#8, 0x24#8, 0x3d#8, 0x1d#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8⟩ gcmNistTc15Sched.rk0 = ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0c#8⟩ := rfl
  have h1 : aesEncRound ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0c#8⟩ gcmNistTc15Sched.rk1 = ⟨0x63#8, 0xd9#8, 0x7b#8, 0xca#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ := rfl
  have h2 : aesEncRound ⟨0x63#8, 0xd9#8, 0x7b#8, 0xca#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ gcmNistTc15Sched.rk2 = ⟨0xa6#8, 0x52#8, 0xac#8, 0x36#8, 0x51#8, 0x71#8, 0xdb#8, 0x11#8, 0xae#8, 0x99#8, 0x67#8, 0x8d#8, 0xf4#8, 0xfe#8, 0x50#8, 0x71#8⟩ := rfl
  have h3 : aesEncRound ⟨0xa6#8, 0x52#8, 0xac#8, 0x36#8, 0x51#8, 0x71#8, 0xdb#8, 0x11#8, 0xae#8, 0x99#8, 0x67#8, 0x8d#8, 0xf4#8, 0xfe#8, 0x50#8, 0x71#8⟩ gcmNistTc15Sched.rk3 = ⟨0x9b#8, 0xc0#8, 0xa5#8, 0x0d#8, 0x4b#8, 0x0d#8, 0x28#8, 0xd9#8, 0xf6#8, 0x22#8, 0xca#8, 0x90#8, 0x06#8, 0x83#8, 0x83#8, 0x43#8⟩ := rfl
  have h4 : aesEncRound ⟨0x9b#8, 0xc0#8, 0xa5#8, 0x0d#8, 0x4b#8, 0x0d#8, 0x28#8, 0xd9#8, 0xf6#8, 0x22#8, 0xca#8, 0x90#8, 0x06#8, 0x83#8, 0x83#8, 0x43#8⟩ gcmNistTc15Sched.rk4 = ⟨0x15#8, 0x03#8, 0x64#8, 0xab#8, 0xa4#8, 0x24#8, 0x4a#8, 0x0f#8, 0xc4#8, 0xf0#8, 0x13#8, 0xd2#8, 0x74#8, 0x5e#8, 0x55#8, 0xfc#8⟩ := rfl
  have h5 : aesEncRound ⟨0x15#8, 0x03#8, 0x64#8, 0xab#8, 0xa4#8, 0x24#8, 0x4a#8, 0x0f#8, 0xc4#8, 0xf0#8, 0x13#8, 0xd2#8, 0x74#8, 0x5e#8, 0x55#8, 0xfc#8⟩ gcmNistTc15Sched.rk5 = ⟨0xdf#8, 0x26#8, 0xc1#8, 0xba#8, 0xf4#8, 0xf8#8, 0xa1#8, 0x08#8, 0x72#8, 0x51#8, 0x48#8, 0x26#8, 0xc1#8, 0x4f#8, 0x38#8, 0x1e#8⟩ := rfl
  have h6 : aesEncRound ⟨0xdf#8, 0x26#8, 0xc1#8, 0xba#8, 0xf4#8, 0xf8#8, 0xa1#8, 0x08#8, 0x72#8, 0x51#8, 0x48#8, 0x26#8, 0xc1#8, 0x4f#8, 0x38#8, 0x1e#8⟩ gcmNistTc15Sched.rk6 = ⟨0xe7#8, 0x86#8, 0x24#8, 0x84#8, 0x91#8, 0xb7#8, 0x65#8, 0x3e#8, 0x6c#8, 0xe9#8, 0x88#8, 0x09#8, 0x2f#8, 0x4c#8, 0x4d#8, 0xee#8⟩ := rfl
  have h7 : aesEncRound ⟨0xe7#8, 0x86#8, 0x24#8, 0x84#8, 0x91#8, 0xb7#8, 0x65#8, 0x3e#8, 0x6c#8, 0xe9#8, 0x88#8, 0x09#8, 0x2f#8, 0x4c#8, 0x4d#8, 0xee#8⟩ gcmNistTc15Sched.rk7 = ⟨0x68#8, 0x56#8, 0x00#8, 0x4a#8, 0xa7#8, 0xe7#8, 0x54#8, 0x6c#8, 0xe8#8, 0x9f#8, 0x3f#8, 0xd2#8, 0x0d#8, 0xc1#8, 0x8d#8, 0x19#8⟩ := rfl
  have h8 : aesEncRound ⟨0x68#8, 0x56#8, 0x00#8, 0x4a#8, 0xa7#8, 0xe7#8, 0x54#8, 0x6c#8, 0xe8#8, 0x9f#8, 0x3f#8, 0xd2#8, 0x0d#8, 0xc1#8, 0x8d#8, 0x19#8⟩ gcmNistTc15Sched.rk8 = ⟨0xd9#8, 0x4d#8, 0x4d#8, 0x0b#8, 0x7f#8, 0xfc#8, 0x4f#8, 0x82#8, 0x9f#8, 0xa0#8, 0x2a#8, 0x0f#8, 0xf9#8, 0x25#8, 0xb9#8, 0xd6#8⟩ := rfl
  have h9 : aesEncRound ⟨0xd9#8, 0x4d#8, 0x4d#8, 0x0b#8, 0x7f#8, 0xfc#8, 0x4f#8, 0x82#8, 0x9f#8, 0xa0#8, 0x2a#8, 0x0f#8, 0xf9#8, 0x25#8, 0xb9#8, 0xd6#8⟩ gcmNistTc15Sched.rk9 = ⟨0x67#8, 0x20#8, 0xba#8, 0x0d#8, 0x0c#8, 0x4f#8, 0xfb#8, 0xca#8, 0x5e#8, 0x6a#8, 0xf3#8, 0x89#8, 0x00#8, 0xcd#8, 0x49#8, 0x13#8⟩ := rfl
  have h10 : aesEncRound ⟨0x67#8, 0x20#8, 0xba#8, 0x0d#8, 0x0c#8, 0x4f#8, 0xfb#8, 0xca#8, 0x5e#8, 0x6a#8, 0xf3#8, 0x89#8, 0x00#8, 0xcd#8, 0x49#8, 0x13#8⟩ gcmNistTc15Sched.rk10 = ⟨0xf6#8, 0x78#8, 0xb9#8, 0xa8#8, 0x37#8, 0xd8#8, 0xde#8, 0x8d#8, 0xdf#8, 0xcc#8, 0x43#8, 0x53#8, 0x8e#8, 0x78#8, 0xaa#8, 0x06#8⟩ := rfl
  have h11 : aesEncRound ⟨0xf6#8, 0x78#8, 0xb9#8, 0xa8#8, 0x37#8, 0xd8#8, 0xde#8, 0x8d#8, 0xdf#8, 0xcc#8, 0x43#8, 0x53#8, 0x8e#8, 0x78#8, 0xaa#8, 0x06#8⟩ gcmNistTc15Sched.rk11 = ⟨0x14#8, 0x0c#8, 0x06#8, 0xbc#8, 0x2f#8, 0x7b#8, 0x77#8, 0x55#8, 0x02#8, 0xe2#8, 0x2e#8, 0x74#8, 0x09#8, 0x60#8, 0x4e#8, 0xfe#8⟩ := rfl
  have h12 : aesEncRound ⟨0x14#8, 0x0c#8, 0x06#8, 0xbc#8, 0x2f#8, 0x7b#8, 0x77#8, 0x55#8, 0x02#8, 0xe2#8, 0x2e#8, 0x74#8, 0x09#8, 0x60#8, 0x4e#8, 0xfe#8⟩ gcmNistTc15Sched.rk12 = ⟨0x56#8, 0x80#8, 0x9f#8, 0xdd#8, 0xb9#8, 0x42#8, 0xba#8, 0xef#8, 0x4f#8, 0x6f#8, 0x69#8, 0x72#8, 0x07#8, 0x46#8, 0x3e#8, 0xce#8⟩ := rfl
  have h13 : aesEncRound ⟨0x56#8, 0x80#8, 0x9f#8, 0xdd#8, 0xb9#8, 0x42#8, 0xba#8, 0xef#8, 0x4f#8, 0x6f#8, 0x69#8, 0x72#8, 0x07#8, 0x46#8, 0x3e#8, 0xce#8⟩ gcmNistTc15Sched.rk13 = ⟨0x18#8, 0xba#8, 0x0c#8, 0x56#8, 0xe8#8, 0x83#8, 0x9f#8, 0xa7#8, 0xdc#8, 0xb3#8, 0x08#8, 0xf0#8, 0x58#8, 0xf9#8, 0xc7#8, 0x1b#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0x18#8, 0xba#8, 0x0c#8, 0x56#8, 0xe8#8, 0x83#8, 0x9f#8, 0xa7#8, 0xdc#8, 0xb3#8, 0x08#8, 0xf0#8, 0x58#8, 0xf9#8, 0xc7#8, 0x1b#8⟩ gcmNistTc15Sched.rk14 = ⟨0x90#8, 0x8c#8, 0x82#8, 0xdd#8, 0xcc#8, 0x65#8, 0xb2#8, 0x6e#8, 0x88#8, 0x7f#8, 0x85#8, 0x34#8, 0x1f#8, 0x24#8, 0x3d#8, 0x1d#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc15_ks3_eq : aes256EncryptWithSchedule gcmNistTc15Sched ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x05#8⟩ = ⟨0x74#8, 0x9c#8, 0xf3#8, 0x96#8, 0x39#8, 0xb7#8, 0x9c#8, 0x5d#8, 0x06#8, 0xaa#8, 0x8d#8, 0x5b#8, 0x93#8, 0x2f#8, 0xc7#8, 0xf8#8⟩ := by
  unfold aes256EncryptWithSchedule
  have h0 : aesAddRoundKey ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x05#8⟩ gcmNistTc15Sched.rk0 = ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0d#8⟩ := rfl
  have h1 : aesEncRound ⟨0x34#8, 0x01#8, 0x53#8, 0x2c#8, 0x7c#8, 0xab#8, 0xa8#8, 0xb1#8, 0xb3#8, 0xa0#8, 0x77#8, 0x1c#8, 0x67#8, 0x30#8, 0x83#8, 0x0d#8⟩ gcmNistTc15Sched.rk1 = ⟨0x4a#8, 0xf0#8, 0x00#8, 0x98#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ := rfl
  have h2 : aesEncRound ⟨0x4a#8, 0xf0#8, 0x00#8, 0x98#8, 0x00#8, 0xf0#8, 0xd3#8, 0xc2#8, 0x9e#8, 0xeb#8, 0x64#8, 0x41#8, 0xac#8, 0x8c#8, 0x5a#8, 0x01#8⟩ gcmNistTc15Sched.rk2 = ⟨0xfc#8, 0x7f#8, 0x81#8, 0x41#8, 0x63#8, 0x43#8, 0x8d#8, 0x75#8, 0xec#8, 0x5f#8, 0xe3#8, 0xcf#8, 0x24#8, 0x97#8, 0xe9#8, 0xc8#8⟩ := rfl
  have h3 : aesEncRound ⟨0xfc#8, 0x7f#8, 0x81#8, 0x41#8, 0x63#8, 0x43#8, 0x8d#8, 0x75#8, 0xec#8, 0x5f#8, 0xe3#8, 0xcf#8, 0x24#8, 0x97#8, 0xe9#8, 0xc8#8⟩ gcmNistTc15Sched.rk3 = ⟨0xa7#8, 0xd1#8, 0x66#8, 0x11#8, 0xb7#8, 0x34#8, 0x28#8, 0xdc#8, 0x75#8, 0xcd#8, 0xd3#8, 0x7e#8, 0x51#8, 0x55#8, 0x69#8, 0x40#8⟩ := rfl
  have h4 : aesEncRound ⟨0xa7#8, 0xd1#8, 0x66#8, 0x11#8, 0xb7#8, 0x34#8, 0x28#8, 0xdc#8, 0x75#8, 0xcd#8, 0xd3#8, 0x7e#8, 0x51#8, 0x55#8, 0x69#8, 0x40#8⟩ gcmNistTc15Sched.rk4 = ⟨0xce#8, 0xeb#8, 0xf2#8, 0x88#8, 0xa2#8, 0x08#8, 0xab#8, 0xb0#8, 0xd7#8, 0xe3#8, 0x78#8, 0xf0#8, 0x17#8, 0x60#8, 0xc1#8, 0x9c#8⟩ := rfl
  have h5 : aesEncRound ⟨0xce#8, 0xeb#8, 0xf2#8, 0x88#8, 0xa2#8, 0x08#8, 0xab#8, 0xb0#8, 0xd7#8, 0xe3#8, 0x78#8, 0xf0#8, 0x17#8, 0x60#8, 0xc1#8, 0x9c#8⟩ gcmNistTc15Sched.rk5 = ⟨0xc5#8, 0xce#8, 0x3e#8, 0xcc#8, 0x8c#8, 0x9b#8, 0xad#8, 0xd3#8, 0x8e#8, 0x9c#8, 0xf5#8, 0x6b#8, 0x25#8, 0xec#8, 0xf0#8, 0xec#8⟩ := rfl
  have h6 : aesEncRound ⟨0xc5#8, 0xce#8, 0x3e#8, 0xcc#8, 0x8c#8, 0x9b#8, 0xad#8, 0xd3#8, 0x8e#8, 0x9c#8, 0xf5#8, 0x6b#8, 0x25#8, 0xec#8, 0xf0#8, 0xec#8⟩ gcmNistTc15Sched.rk6 = ⟨0x60#8, 0x6f#8, 0xe5#8, 0x4e#8, 0x19#8, 0x4b#8, 0x66#8, 0xa9#8, 0x9c#8, 0x37#8, 0xee#8, 0xce#8, 0x0a#8, 0x89#8, 0xa0#8, 0xf7#8⟩ := rfl
  have h7 : aesEncRound ⟨0x60#8, 0x6f#8, 0xe5#8, 0x4e#8, 0x19#8, 0x4b#8, 0x66#8, 0xa9#8, 0x9c#8, 0x37#8, 0xee#8, 0xce#8, 0x0a#8, 0x89#8, 0xa0#8, 0xf7#8⟩ gcmNistTc15Sched.rk7 = ⟨0x62#8, 0x49#8, 0x5d#8, 0xf0#8, 0xe9#8, 0xd4#8, 0x13#8, 0xf4#8, 0xe8#8, 0x5d#8, 0x59#8, 0xf8#8, 0x32#8, 0x78#8, 0x6a#8, 0x12#8⟩ := rfl
  have h8 : aesEncRound ⟨0x62#8, 0x49#8, 0x5d#8, 0xf0#8, 0xe9#8, 0xd4#8, 0x13#8, 0xf4#8, 0xe8#8, 0x5d#8, 0x59#8, 0xf8#8, 0x32#8, 0x78#8, 0x6a#8, 0x12#8⟩ gcmNistTc15Sched.rk8 = ⟨0xc0#8, 0xc5#8, 0x3e#8, 0x79#8, 0x5c#8, 0x30#8, 0xca#8, 0x38#8, 0x08#8, 0xad#8, 0x9a#8, 0x21#8, 0x26#8, 0xcd#8, 0x7a#8, 0xf5#8⟩ := rfl
  have h9 : aesEncRound ⟨0xc0#8, 0xc5#8, 0x3e#8, 0x79#8, 0x5c#8, 0x30#8, 0xca#8, 0x38#8, 0x08#8, 0xad#8, 0x9a#8, 0x21#8, 0x26#8, 0xcd#8, 0x7a#8, 0xf5#8⟩ gcmNistTc15Sched.rk9 = ⟨0xe8#8, 0x2b#8, 0x0b#8, 0x4e#8, 0xa9#8, 0x2f#8, 0xa9#8, 0xa1#8, 0x4b#8, 0x79#8, 0x04#8, 0x54#8, 0x68#8, 0xa9#8, 0x1f#8, 0x19#8⟩ := rfl
  have h10 : aesEncRound ⟨0xe8#8, 0x2b#8, 0x0b#8, 0x4e#8, 0xa9#8, 0x2f#8, 0xa9#8, 0xa1#8, 0x4b#8, 0x79#8, 0x04#8, 0x54#8, 0x68#8, 0xa9#8, 0x1f#8, 0x19#8⟩ gcmNistTc15Sched.rk10 = ⟨0x34#8, 0xec#8, 0x33#8, 0xad#8, 0xa9#8, 0x68#8, 0xb9#8, 0x5e#8, 0x39#8, 0xc7#8, 0xa9#8, 0x48#8, 0x53#8, 0x2a#8, 0xfb#8, 0xe3#8⟩ := rfl
  have h11 : aesEncRound ⟨0x34#8, 0xec#8, 0x33#8, 0xad#8, 0xa9#8, 0x68#8, 0xb9#8, 0x5e#8, 0x39#8, 0xc7#8, 0xa9#8, 0x48#8, 0x53#8, 0x2a#8, 0xfb#8, 0xe3#8⟩ gcmNistTc15Sched.rk11 = ⟨0x7b#8, 0x20#8, 0x73#8, 0x43#8, 0xc5#8, 0x9a#8, 0x17#8, 0x0e#8, 0x7a#8, 0x7d#8, 0xc5#8, 0x3d#8, 0x98#8, 0x12#8, 0x84#8, 0xa5#8⟩ := rfl
  have h12 : aesEncRound ⟨0x7b#8, 0x20#8, 0x73#8, 0x43#8, 0xc5#8, 0x9a#8, 0x17#8, 0x0e#8, 0x7a#8, 0x7d#8, 0xc5#8, 0x3d#8, 0x98#8, 0x12#8, 0x84#8, 0xa5#8⟩ gcmNistTc15Sched.rk12 = ⟨0x61#8, 0x6d#8, 0x34#8, 0xc4#8, 0x62#8, 0xd0#8, 0x0f#8, 0xc8#8, 0x92#8, 0x9c#8, 0xff#8, 0xc9#8, 0xe2#8, 0x29#8, 0xfe#8, 0x3a#8⟩ := rfl
  have h13 : aesEncRound ⟨0x61#8, 0x6d#8, 0x34#8, 0xc4#8, 0x62#8, 0xd0#8, 0x0f#8, 0xc8#8, 0x92#8, 0x9c#8, 0xff#8, 0xc9#8, 0xe2#8, 0x29#8, 0xfe#8, 0x3a#8⟩ gcmNistTc15Sched.rk13 = ⟨0xa4#8, 0x7d#8, 0xd6#8, 0x11#8, 0x45#8, 0x55#8, 0x7b#8, 0x66#8, 0xbf#8, 0xf4#8, 0xf8#8, 0xe4#8, 0xf5#8, 0x5d#8, 0xc8#8, 0xae#8⟩ := rfl
  have h14 : aesFinalEncRound ⟨0xa4#8, 0x7d#8, 0xd6#8, 0x11#8, 0x45#8, 0x55#8, 0x7b#8, 0x66#8, 0xbf#8, 0xf4#8, 0xf8#8, 0xe4#8, 0xf5#8, 0x5d#8, 0xc8#8, 0xae#8⟩ gcmNistTc15Sched.rk14 = ⟨0x74#8, 0x9c#8, 0xf3#8, 0x96#8, 0x39#8, 0xb7#8, 0x9c#8, 0x5d#8, 0x06#8, 0xaa#8, 0x8d#8, 0x5b#8, 0x93#8, 0x2f#8, 0xc7#8, 0xf8#8⟩ := rfl
  dsimp only; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem tc15_ghash_eq : ghashBlocks 0xacbef20579b4b8ebce889bac8732dad7#128 0#128 [0x522dc1f099567d07f47f37a32a84427d#128, 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128, 0x8cb08e48590dbb3da7b08b1056828838#128, 0xc5f61e6393ba7a0abcc9f662898015ad#128, 0x00000000000000000000000000000200#128] = 0x4db870d37cb75fcb46097c36230d1612#128 := by
  have g0 : gf128Mul (0x00000000000000000000000000000000#128 ^^^ 0x522dc1f099567d07f47f37a32a84427d#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0xfcbefb78635d598eddaf982310670f35#128 := rfl
  have g1 : gf128Mul (0xfcbefb78635d598eddaf982310670f35#128 ^^^ 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x29de812309d3116a6eff7ec844484f3e#128 := rfl
  have g2 : gf128Mul (0x29de812309d3116a6eff7ec844484f3e#128 ^^^ 0x8cb08e48590dbb3da7b08b1056828838#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x45fad9deeda9ea561b8f199c3613845b#128 := rfl
  have g3 : gf128Mul (0x45fad9deeda9ea561b8f199c3613845b#128 ^^^ 0xc5f61e6393ba7a0abcc9f662898015ad#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0xed95f8e164bf3213febc740f0bd9c6af#128 := rfl
  have g4 : gf128Mul (0xed95f8e164bf3213febc740f0bd9c6af#128 ^^^ 0x00000000000000000000000000000200#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x4db870d37cb75fcb46097c36230d1612#128 := rfl
  simp only [ghashBlocks, g0, g1, g2, g3, g4]

private theorem tc16_ghash_eq : ghashBlocks 0xacbef20579b4b8ebce889bac8732dad7#128 0#128 [0xfeedfacedeadbeeffeedfacedeadbeef#128, 0xabaddad2000000000000000000000000#128, 0x522dc1f099567d07f47f37a32a84427d#128, 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128, 0x8cb08e48590dbb3da7b08b1056828838#128, 0xc5f61e6393ba7a0abcc9f66200000000#128, 0x00000000000000a000000000000001e0#128] = 0x8bd0c4d8aacd391e67cca447e8c38f65#128 := by
  have g0 : gf128Mul (0x00000000000000000000000000000000#128 ^^^ 0xfeedfacedeadbeeffeedfacedeadbeef#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x5165d242c2592c0a6375e2622cf925d2#128 := rfl
  have g1 : gf128Mul (0x5165d242c2592c0a6375e2622cf925d2#128 ^^^ 0xabaddad2000000000000000000000000#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x8efa30ce83298b85fe71abefc0cdd01d#128 := rfl
  have g2 : gf128Mul (0x8efa30ce83298b85fe71abefc0cdd01d#128 ^^^ 0x522dc1f099567d07f47f37a32a84427d#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0xabe07e0bb62354177480b550f9f6cdcc#128 := rfl
  have g3 : gf128Mul (0xabe07e0bb62354177480b550f9f6cdcc#128 ^^^ 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x3978e4f141b95f3b4699756b1c3c2082#128 := rfl
  have g4 : gf128Mul (0x3978e4f141b95f3b4699756b1c3c2082#128 ^^^ 0x8cb08e48590dbb3da7b08b1056828838#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x8abf3c48901debe76837d8a05c7d6e87#128 := rfl
  have g5 : gf128Mul (0x8abf3c48901debe76837d8a05c7d6e87#128 ^^^ 0xc5f61e6393ba7a0abcc9f66200000000#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x9249beaf520c48b912fa120bbf391dc8#128 := rfl
  have g6 : gf128Mul (0x9249beaf520c48b912fa120bbf391dc8#128 ^^^ 0x00000000000000a000000000000001e0#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x8bd0c4d8aacd391e67cca447e8c38f65#128 := rfl
  simp only [ghashBlocks, g0, g1, g2, g3, g4, g5, g6]


private theorem gcmCtrXorFuel_succ_cons (sched : Aes256Schedule) (n : Nat) (ctr : AesBlock)
    (hd : BitVec 8) (tl : List (BitVec 8)) :
    gcmCtrXorFuel sched (n + 1) ctr (hd :: tl) =
      gcmXorZip (hd :: tl) (aesBlockToBytes (aes256EncryptWithSchedule sched ctr)) ++
        gcmCtrXorFuel sched n (gcmInc32 ctr) ((hd :: tl).drop 16) := rfl

private theorem gcmCtrXor_tc14 :
    aes256GcmCtrXor gcmNistTc13Sched ⟨0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x01#8⟩ gcmNistTc14Pt = gcmNistTc14Ct := by
  unfold aes256GcmCtrXor gcmNistTc14Pt
  have hinc : gcmInc32 ⟨0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x01#8⟩ =
    ⟨0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x02#8⟩ := rfl
  rw [hinc]
  have hrep : List.replicate 16 (0x00#8 : BitVec 8) = [0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8] := rfl
  rw [hrep]
  dsimp only [List.length_cons, List.length_nil]
  rw [gcmCtrXorFuel_succ_cons, tc14_ks0_eq]
  rfl

private theorem list_drop16_cons (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : BitVec 8)
    (rest : List (BitVec 8)) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest).drop 16 = rest := rfl

private theorem gcmCtrXor_tc15 :
    aes256GcmCtrXor gcmNistTc15Sched
      ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩
      gcmNistTc15Pt = gcmNistTc15Ct := by
  unfold aes256GcmCtrXor gcmNistTc15Pt
  have hi0 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ := rfl
  have hi1 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8⟩ := rfl
  have hi2 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8⟩ := rfl
  have hi3 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x05#8⟩ := rfl
  dsimp only [List.length_cons, List.length_nil]
  rw [hi0, gcmCtrXorFuel_succ_cons, tc15_ks0_eq, hi1, list_drop16_cons]
  rw [gcmCtrXorFuel_succ_cons, tc15_ks1_eq, hi2, list_drop16_cons]
  rw [gcmCtrXorFuel_succ_cons, tc15_ks2_eq, hi3, list_drop16_cons]
  rw [gcmCtrXorFuel_succ_cons, tc15_ks3_eq]
  rfl

private theorem gcmCtrXor_tc16 :
    aes256GcmCtrXor gcmNistTc15Sched
      ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩
      gcmNistTc16Pt = gcmNistTc16Ct := by
  unfold aes256GcmCtrXor gcmNistTc16Pt
  have hi0 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ := rfl
  have hi1 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x02#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8⟩ := rfl
  have hi2 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x03#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8⟩ := rfl
  have hi3 : gcmInc32 ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x04#8⟩ =
    ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x05#8⟩ := rfl
  dsimp only [List.length_cons, List.length_nil]
  rw [hi0, gcmCtrXorFuel_succ_cons, tc15_ks0_eq, hi1, list_drop16_cons]
  rw [gcmCtrXorFuel_succ_cons, tc15_ks1_eq, hi2, list_drop16_cons]
  rw [gcmCtrXorFuel_succ_cons, tc15_ks2_eq, hi3, list_drop16_cons]
  rw [gcmCtrXorFuel_succ_cons, tc15_ks3_eq]
  rfl

theorem aes256Gcm_nist_tc13_seal :
    aes256GcmSeal gcmNistTc13Key gcmNistTc13Iv [] [] = some ([], gcmNistTc13Tag) := by
  unfold aes256GcmSeal gcmComputeTag
  rw [gcmNistTc13_expand_eq]
  have hj : gcmJ0 gcmNistTc13Iv = some ⟨0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x01#8⟩ := rfl
  rw [hj]
  dsimp only [aes256GcmCtrXor, gcmCtrXorFuel, aesBlockZero]
  rw [tc13_h_eq, tc13_ej0_eq]
  have hb : gcmBytesToBlocks (gcmFormatAuthData [] []) = [0x00000000000000000000000000000000#128] := rfl
  have hh : aesBlockToBitVec128 (⟨0xdc#8, 0x95#8, 0xc0#8, 0x78#8, 0xa2#8, 0x40#8, 0x89#8, 0x89#8, 0xad#8, 0x48#8, 0xa2#8, 0x14#8, 0x92#8, 0x84#8, 0x20#8, 0x87#8⟩) = 0xdc95c078a2408989ad48a21492842087#128 := rfl
  have hnil : gcmCtrXorFuel gcmNistTc13Sched ([] : List (BitVec 8)).length (gcmInc32 ⟨0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x01#8⟩) [] = [] := rfl
  rw [hnil, hb, hh, tc13_ghash_eq]
  rfl

theorem aes256Gcm_nist_tc13_open :
    aes256GcmOpen gcmNistTc13Key gcmNistTc13Iv [] [] gcmNistTc13Tag = some [] :=
  aes256GcmOpen_seal_roundtrip _ _ _ _ _ _ aes256Gcm_nist_tc13_seal

theorem aes256Gcm_nist_tc14_seal :
    aes256GcmSeal gcmNistTc13Key gcmNistTc13Iv [] gcmNistTc14Pt =
      some (gcmNistTc14Ct, gcmNistTc14Tag) := by
  unfold aes256GcmSeal gcmComputeTag
  rw [gcmNistTc13_expand_eq]
  have hj : gcmJ0 gcmNistTc13Iv = some ⟨0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x01#8⟩ := rfl
  rw [hj]
  dsimp only
  rw [gcmCtrXor_tc14]
  change some (gcmNistTc14Ct, aesBlockToBytes (aesBlockXor (aesBlockOfBitVec128 (ghashBlocks (aesBlockToBitVec128 (aes256EncryptWithSchedule gcmNistTc13Sched aesBlockZero)) 0#128 (gcmBytesToBlocks (gcmFormatAuthData [] gcmNistTc14Ct)))) (aes256EncryptWithSchedule gcmNistTc13Sched ⟨0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x00#8,0x01#8⟩))) = some (gcmNistTc14Ct, gcmNistTc14Tag)
  unfold aesBlockZero
  rw [tc13_h_eq, tc13_ej0_eq]
  have hb : gcmBytesToBlocks (gcmFormatAuthData [] gcmNistTc14Ct) = [0xcea7403d4d606b6e074ec5d3baf39d18#128, 0x00000000000000000000000000000080#128] := rfl
  have hh : aesBlockToBitVec128 (⟨0xdc#8, 0x95#8, 0xc0#8, 0x78#8, 0xa2#8, 0x40#8, 0x89#8, 0x89#8, 0xad#8, 0x48#8, 0xa2#8, 0x14#8, 0x92#8, 0x84#8, 0x20#8, 0x87#8⟩) = 0xdc95c078a2408989ad48a21492842087#128 := rfl
  rw [hb, hh, tc14_ghash_eq]
  rfl

theorem aes256Gcm_nist_tc14_open :
    aes256GcmOpen gcmNistTc13Key gcmNistTc13Iv [] gcmNistTc14Ct gcmNistTc14Tag =
      some gcmNistTc14Pt :=
  aes256GcmOpen_seal_roundtrip _ _ _ _ _ _ aes256Gcm_nist_tc14_seal

theorem aes256Gcm_nist_tc15_seal :
    aes256GcmSeal gcmNistTc15Key gcmNistTc15Iv [] gcmNistTc15Pt =
      some (gcmNistTc15Ct, gcmNistTc15Tag) := by
  unfold aes256GcmSeal gcmComputeTag
  rw [gcmNistTc15_expand_eq]
  have hj : gcmJ0 gcmNistTc15Iv = some ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ := rfl
  rw [hj]
  dsimp only
  rw [gcmCtrXor_tc15]
  unfold aesBlockZero
  rw [tc15_h_eq, tc15_ej0_eq]
  have hh : aesBlockToBitVec128 (⟨0xac#8, 0xbe#8, 0xf2#8, 0x05#8, 0x79#8, 0xb4#8, 0xb8#8, 0xeb#8, 0xce#8, 0x88#8, 0x9b#8, 0xac#8, 0x87#8, 0x32#8, 0xda#8, 0xd7#8⟩) = 0xacbef20579b4b8ebce889bac8732dad7#128 := rfl
  have hb : gcmBytesToBlocks (gcmFormatAuthData [] gcmNistTc15Ct) =
    [0x522dc1f099567d07f47f37a32a84427d#128, 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128,
     0x8cb08e48590dbb3da7b08b1056828838#128, 0xc5f61e6393ba7a0abcc9f662898015ad#128,
     0x00000000000000000000000000000200#128] := rfl
  rw [hb, hh, tc15_ghash_eq]
  rfl

theorem aes256Gcm_nist_tc15_open :
    aes256GcmOpen gcmNistTc15Key gcmNistTc15Iv [] gcmNistTc15Ct gcmNistTc15Tag =
      some gcmNistTc15Pt :=
  aes256GcmOpen_seal_roundtrip _ _ _ _ _ _ aes256Gcm_nist_tc15_seal

theorem aes256Gcm_nist_tc16_seal :
    aes256GcmSeal gcmNistTc15Key gcmNistTc15Iv gcmNistTc16Aad gcmNistTc16Pt =
      some (gcmNistTc16Ct, gcmNistTc16Tag) := by
  unfold aes256GcmSeal gcmComputeTag
  rw [gcmNistTc15_expand_eq]
  have hj : gcmJ0 gcmNistTc15Iv = some ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ := rfl
  rw [hj]
  dsimp only
  rw [gcmCtrXor_tc16]
  unfold aesBlockZero
  rw [tc15_h_eq, tc15_ej0_eq]
  have hh : aesBlockToBitVec128 (⟨0xac#8, 0xbe#8, 0xf2#8, 0x05#8, 0x79#8, 0xb4#8, 0xb8#8, 0xeb#8, 0xce#8, 0x88#8, 0x9b#8, 0xac#8, 0x87#8, 0x32#8, 0xda#8, 0xd7#8⟩) = 0xacbef20579b4b8ebce889bac8732dad7#128 := rfl
  have hb : gcmBytesToBlocks (gcmFormatAuthData gcmNistTc16Aad gcmNistTc16Ct) =
    [0xfeedfacedeadbeeffeedfacedeadbeef#128, 0xabaddad2000000000000000000000000#128,
     0x522dc1f099567d07f47f37a32a84427d#128, 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128,
     0x8cb08e48590dbb3da7b08b1056828838#128, 0xc5f61e6393ba7a0abcc9f66200000000#128,
     0x00000000000000a000000000000001e0#128] := rfl
  rw [hb, hh, tc16_ghash_eq]
  rfl

theorem aes256Gcm_nist_tc16_open :
    aes256GcmOpen gcmNistTc15Key gcmNistTc15Iv gcmNistTc16Aad gcmNistTc16Ct gcmNistTc16Tag =
      some gcmNistTc16Pt :=
  aes256GcmOpen_seal_roundtrip _ _ _ _ _ _ aes256Gcm_nist_tc16_seal

theorem aes256Gcm_nist_tc14_bad_tag_rejected :
    aes256GcmOpen gcmNistTc13Key gcmNistTc13Iv [] gcmNistTc14Ct gcmNistTc13Tag = none :=
  aes256GcmOpen_rejects_bad_tag _ _ _ _ _ _ _ aes256Gcm_nist_tc14_seal (by decide)

theorem aes256Gcm_nist_tc16_bad_aad_rejected :
    aes256GcmOpen gcmNistTc15Key gcmNistTc15Iv [] gcmNistTc16Ct gcmNistTc16Tag = none := by
  unfold aes256GcmOpen gcmComputeTag
  rw [gcmNistTc15_expand_eq]
  have hj : gcmJ0 gcmNistTc15Iv = some ⟨0xca#8, 0xfe#8, 0xba#8, 0xbe#8, 0xfa#8, 0xce#8, 0xdb#8, 0xad#8, 0xde#8, 0xca#8, 0xf8#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8⟩ := rfl
  rw [hj]
  dsimp only
  unfold aesBlockZero
  rw [tc15_h_eq, tc15_ej0_eq]
  have hh : aesBlockToBitVec128 (⟨0xac#8, 0xbe#8, 0xf2#8, 0x05#8, 0x79#8, 0xb4#8, 0xb8#8, 0xeb#8, 0xce#8, 0x88#8, 0x9b#8, 0xac#8, 0x87#8, 0x32#8, 0xda#8, 0xd7#8⟩) = 0xacbef20579b4b8ebce889bac8732dad7#128 := rfl
  have hb : gcmBytesToBlocks (gcmFormatAuthData [] gcmNistTc16Ct) =
    [0x522dc1f099567d07f47f37a32a84427d#128, 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128,
     0x8cb08e48590dbb3da7b08b1056828838#128, 0xc5f61e6393ba7a0abcc9f66200000000#128,
     0x000000000000000000000000000001e0#128] := rfl
  rw [hb, hh]
  have g0 : gf128Mul (0x00000000000000000000000000000000#128 ^^^ 0x522dc1f099567d07f47f37a32a84427d#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0xfcbefb78635d598eddaf982310670f35#128 := rfl
  have g1 : gf128Mul (0xfcbefb78635d598eddaf982310670f35#128 ^^^ 0x643a8cdcbfe5c0c97598a2bd2555d1aa#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x29de812309d3116a6eff7ec844484f3e#128 := rfl
  have g2 : gf128Mul (0x29de812309d3116a6eff7ec844484f3e#128 ^^^ 0x8cb08e48590dbb3da7b08b1056828838#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x45fad9deeda9ea561b8f199c3613845b#128 := rfl
  have g3 : gf128Mul (0x45fad9deeda9ea561b8f199c3613845b#128 ^^^ 0xc5f61e6393ba7a0abcc9f66200000000#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x6ba358b209431e5be2728943d2c23e57#128 := rfl
  have g4 : gf128Mul (0x6ba358b209431e5be2728943d2c23e57#128 ^^^ 0x000000000000000000000000000001e0#128) 0xacbef20579b4b8ebce889bac8732dad7#128 = 0x16b3d37a28b641b5b0971f9c1887b531#128 := rfl
  simp only [ghashBlocks, g0, g1, g2, g3, g4]
  rfl

end BraceSec
