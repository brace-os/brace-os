set_option autoImplicit false

namespace BraceSec

def mlKemQ : Nat := 3329
def mlKemN : Nat := 256
def mlKemK : Nat := 4
def mlKemEta1 : Nat := 2
def mlKemEta2 : Nat := 2
def mlKemDu : Nat := 11
def mlKemDv : Nat := 5
def mlKemZeta : Nat := 17
def mlKemInv128 : Nat := 3303
def mlKemInv2 : Nat := 1665

def mlKem1024EkBytes : Nat := 384 * mlKemK + 32
def mlKem1024DkBytes : Nat := 768 * mlKemK + 96
def mlKem1024CtBytes : Nat := 32 * (mlKemDu * mlKemK + mlKemDv)
def mlKem1024SsBytes : Nat := 32

def mlKemAcceptsParams (q n k eta1 eta2 du dv : Nat) : Bool :=
  q == mlKemQ &&
  n == mlKemN &&
  k == mlKemK &&
  eta1 == mlKemEta1 &&
  eta2 == mlKemEta2 &&
  du == mlKemDu &&
  dv == mlKemDv

theorem mlKem1024EkBytes_eq : mlKem1024EkBytes = 1568 := rfl

theorem mlKem1024DkBytes_eq : mlKem1024DkBytes = 3168 := rfl

theorem mlKem1024CtBytes_eq : mlKem1024CtBytes = 1568 := rfl

theorem mlKem1024SsBytes_eq : mlKem1024SsBytes = 32 := rfl

theorem mlKemAcceptsParams_mlKem1024 :
    mlKemAcceptsParams 3329 256 4 2 2 11 5 = true := rfl

theorem mlKemRejectsMlKem512 :
    mlKemAcceptsParams 3329 256 2 3 2 10 4 = false := rfl

theorem mlKemRejectsMlKem768 :
    mlKemAcceptsParams 3329 256 3 2 2 10 4 = false := rfl

theorem mlKemRejectsInvalidK (q n k eta1 eta2 du dv : Nat) (hk : k ≠ 4) :
    mlKemAcceptsParams q n k eta1 eta2 du dv = false := by
  unfold mlKemAcceptsParams mlKemK
  cases h : (k == 4) with
  | false => simp
  | true =>
    have heq : k = 4 := eq_of_beq h
    exact False.elim (hk heq)

theorem mlKemAcceptsParams_implies_k4 (q n k eta1 eta2 du dv : Nat)
    (h : mlKemAcceptsParams q n k eta1 eta2 du dv = true) :
    k = 4 ∧ q = 3329 ∧ n = 256 ∧ eta1 = 2 ∧ eta2 = 2 ∧ du = 11 ∧ dv = 5 := by
  unfold mlKemAcceptsParams mlKemQ mlKemN mlKemK mlKemEta1 mlKemEta2 mlKemDu mlKemDv at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

structure MlKemZq where
  val : Nat
  hLt : val < mlKemQ
  deriving DecidableEq

@[ext]
theorem MlKemZq.ext {a b : MlKemZq} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def mlKemAddNat (a b : Nat) : Nat := (a + b) % mlKemQ
def mlKemNegNat (a : Nat) : Nat := (mlKemQ - (a % mlKemQ)) % mlKemQ
def mlKemSubNat (a b : Nat) : Nat := (a + mlKemNegNat b) % mlKemQ
def mlKemMulNat (a b : Nat) : Nat := (a * b) % mlKemQ

theorem mlKemAddNat_lt (a b : Nat) : mlKemAddNat a b < mlKemQ :=
  Nat.mod_lt _ (by decide)

theorem mlKemNegNat_lt (a : Nat) : mlKemNegNat a < mlKemQ :=
  Nat.mod_lt _ (by decide)

theorem mlKemSubNat_lt (a b : Nat) : mlKemSubNat a b < mlKemQ :=
  Nat.mod_lt _ (by decide)

theorem mlKemMulNat_lt (a b : Nat) : mlKemMulNat a b < mlKemQ :=
  Nat.mod_lt _ (by decide)

def MlKemZq.zero : MlKemZq := ⟨0, by decide⟩
def MlKemZq.one : MlKemZq := ⟨1, by decide⟩
def MlKemZq.ofNat (x : Nat) : MlKemZq := ⟨x % mlKemQ, Nat.mod_lt _ (by decide)⟩
def MlKemZq.add (a b : MlKemZq) : MlKemZq := ⟨mlKemAddNat a.val b.val, mlKemAddNat_lt a.val b.val⟩
def MlKemZq.neg (a : MlKemZq) : MlKemZq := ⟨mlKemNegNat a.val, mlKemNegNat_lt a.val⟩
def MlKemZq.sub (a b : MlKemZq) : MlKemZq := ⟨mlKemSubNat a.val b.val, mlKemSubNat_lt a.val b.val⟩
def MlKemZq.mul (a b : MlKemZq) : MlKemZq := ⟨mlKemMulNat a.val b.val, mlKemMulNat_lt a.val b.val⟩

theorem mlKemZq_add_comm (a b : MlKemZq) : MlKemZq.add a b = MlKemZq.add b a := by
  apply MlKemZq.ext
  change (a.val + b.val) % mlKemQ = (b.val + a.val) % mlKemQ
  rw [Nat.add_comm]

theorem mlKemZq_add_assoc (a b c : MlKemZq) :
    MlKemZq.add (MlKemZq.add a b) c = MlKemZq.add a (MlKemZq.add b c) := by
  apply MlKemZq.ext
  change ((a.val + b.val) % mlKemQ + c.val) % mlKemQ = (a.val + (b.val + c.val) % mlKemQ) % mlKemQ
  rw [Nat.add_mod ((a.val + b.val) % mlKemQ) c.val, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod a.val ((b.val + c.val) % mlKemQ), Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

theorem mlKemZq_add_zero (a : MlKemZq) : MlKemZq.add a MlKemZq.zero = a := by
  apply MlKemZq.ext
  change (a.val + 0) % mlKemQ = a.val
  rw [Nat.add_zero]
  exact Nat.mod_eq_of_lt a.hLt

theorem mlKemZq_zero_add (a : MlKemZq) : MlKemZq.add MlKemZq.zero a = a := by
  rw [mlKemZq_add_comm]
  exact mlKemZq_add_zero a

theorem mlKemZq_add_neg (a : MlKemZq) : MlKemZq.add a (MlKemZq.neg a) = MlKemZq.zero := by
  apply MlKemZq.ext
  have ha := a.hLt
  change (a.val + (mlKemQ - a.val % mlKemQ) % mlKemQ) % mlKemQ = 0
  rw [Nat.mod_eq_of_lt ha]
  unfold mlKemQ at ha ⊢
  omega

theorem mlKemZq_sub_add_cancel (a b : MlKemZq) :
    MlKemZq.add (MlKemZq.sub a b) b = a := by
  apply MlKemZq.ext
  have ha := a.hLt
  have hb := b.hLt
  change ((a.val + (mlKemQ - b.val % mlKemQ) % mlKemQ) % mlKemQ + b.val) % mlKemQ = a.val
  rw [Nat.mod_eq_of_lt hb, Nat.add_mod ((a.val + (mlKemQ - b.val) % mlKemQ) % mlKemQ) b.val,
      Nat.mod_mod, ← Nat.add_mod]
  unfold mlKemQ at ha hb ⊢
  omega

theorem mlKemZq_mul_comm (a b : MlKemZq) : MlKemZq.mul a b = MlKemZq.mul b a := by
  apply MlKemZq.ext
  change (a.val * b.val) % mlKemQ = (b.val * a.val) % mlKemQ
  rw [Nat.mul_comm]

theorem mlKemZq_mul_assoc (a b c : MlKemZq) :
    MlKemZq.mul (MlKemZq.mul a b) c = MlKemZq.mul a (MlKemZq.mul b c) := by
  apply MlKemZq.ext
  change ((a.val * b.val) % mlKemQ * c.val) % mlKemQ = (a.val * ((b.val * c.val) % mlKemQ)) % mlKemQ
  rw [Nat.mul_mod ((a.val * b.val) % mlKemQ) c.val, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod a.val ((b.val * c.val) % mlKemQ), Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_assoc]

theorem mlKemZq_mul_one (a : MlKemZq) : MlKemZq.mul a MlKemZq.one = a := by
  apply MlKemZq.ext
  change (a.val * 1) % mlKemQ = a.val
  rw [Nat.mul_one]
  exact Nat.mod_eq_of_lt a.hLt

theorem mlKemZq_one_mul (a : MlKemZq) : MlKemZq.mul MlKemZq.one a = a := by
  rw [mlKemZq_mul_comm]
  exact mlKemZq_mul_one a

theorem mlKemZq_mul_add (a b c : MlKemZq) :
    MlKemZq.mul a (MlKemZq.add b c) = MlKemZq.add (MlKemZq.mul a b) (MlKemZq.mul a c) := by
  apply MlKemZq.ext
  change (a.val * ((b.val + c.val) % mlKemQ)) % mlKemQ =
         ((a.val * b.val) % mlKemQ + (a.val * c.val) % mlKemQ) % mlKemQ
  rw [Nat.mul_mod a.val ((b.val + c.val) % mlKemQ), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  rw [Nat.add_mod]

theorem mlKemZq_add_mul (a b c : MlKemZq) :
    MlKemZq.mul (MlKemZq.add a b) c = MlKemZq.add (MlKemZq.mul a c) (MlKemZq.mul b c) := by
  rw [mlKemZq_mul_comm, mlKemZq_mul_add, mlKemZq_mul_comm c a, mlKemZq_mul_comm c b]

theorem mlKemZq_neg_add (a b : MlKemZq) :
    MlKemZq.neg (MlKemZq.add a b) = MlKemZq.add (MlKemZq.neg a) (MlKemZq.neg b) := by
  apply MlKemZq.ext
  have ha := a.hLt
  have hb := b.hLt
  change (mlKemQ - ((a.val + b.val) % mlKemQ) % mlKemQ) % mlKemQ =
         ((mlKemQ - a.val % mlKemQ) % mlKemQ + (mlKemQ - b.val % mlKemQ) % mlKemQ) % mlKemQ
  rw [Nat.mod_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  unfold mlKemQ at ha hb ⊢
  omega

theorem mlKemZq_mul_neg (a b : MlKemZq) :
    MlKemZq.mul a (MlKemZq.neg b) = MlKemZq.neg (MlKemZq.mul a b) := by
  apply MlKemZq.ext
  have ha := a.hLt
  have hb := b.hLt
  by_cases hbz : b.val = 0
  · change (a.val * ((mlKemQ - b.val % mlKemQ) % mlKemQ)) % mlKemQ =
           (mlKemQ - (a.val * b.val) % mlKemQ % mlKemQ) % mlKemQ
    rw [hbz]; simp [mlKemQ]
  · have hsum : MlKemZq.add (MlKemZq.mul a b) (MlKemZq.mul a (MlKemZq.neg b)) = MlKemZq.zero := by
      rw [← mlKemZq_mul_add, mlKemZq_add_neg]
      apply MlKemZq.ext; change (a.val * 0) % mlKemQ = 0; simp
    have h1 : MlKemZq.add (MlKemZq.mul a b) (MlKemZq.neg (MlKemZq.mul a b)) = MlKemZq.zero :=
      mlKemZq_add_neg (MlKemZq.mul a b)
    have hval : MlKemZq.mul a (MlKemZq.neg b) =
        MlKemZq.add (MlKemZq.neg (MlKemZq.mul a b))
          (MlKemZq.add (MlKemZq.mul a b) (MlKemZq.mul a (MlKemZq.neg b))) := by
      rw [← mlKemZq_add_assoc, mlKemZq_add_comm (MlKemZq.neg _) _, mlKemZq_add_neg, mlKemZq_zero_add]
    rw [hsum, mlKemZq_add_zero] at hval
    exact congrArg MlKemZq.val hval

theorem mlKemZq_sub_eq_add_neg (a b : MlKemZq) :
    MlKemZq.sub a b = MlKemZq.add a (MlKemZq.neg b) := rfl

def mlKemPowModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc % mlKemQ
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc % mlKemQ
    else
      let b := base % mlKemQ
      let acc' := if exp % 2 == 1 then (acc * b) % mlKemQ else acc % mlKemQ
      let b' := (b * b) % mlKemQ
      mlKemPowModAux fuel b' (exp / 2) acc'

def mlKemPowMod (base exp : Nat) : Nat :=
  mlKemPowModAux 10 base exp 1

theorem mlKemPowModAux_spec (fuel base exp acc : Nat) (hExp : exp < 2 ^ fuel) :
    mlKemPowModAux fuel base exp acc = (acc * base ^ exp) % mlKemQ := by
  induction fuel generalizing base exp acc with
  | zero =>
    simp only [Nat.pow_zero] at hExp
    have he : exp = 0 := by omega
    subst he
    simp [mlKemPowModAux]
  | succ fuel ih =>
    unfold mlKemPowModAux
    by_cases he : exp = 0
    · subst he; simp
    · have hBeq : (exp == 0) = false := by
        cases h : (exp == 0) with
        | false => rfl
        | true => exact False.elim (he (eq_of_beq h))
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have hHalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hExp; omega
      rw [ih _ _ _ hHalf]
      have hPow : base ^ exp = base ^ (exp % 2) * (base * base) ^ (exp / 2) := by
        have hSplit : exp = exp % 2 + 2 * (exp / 2) := by omega
        calc base ^ exp
            = base ^ (exp % 2 + 2 * (exp / 2)) := by rw [← hSplit]
          _ = base ^ (exp % 2) * (base ^ 2) ^ (exp / 2) := by rw [Nat.pow_add, Nat.pow_mul]
          _ = base ^ (exp % 2) * (base * base) ^ (exp / 2) := by rw [Nat.pow_two]
      have hBasePow : ∀ (k : Nat), ((base % mlKemQ) * (base % mlKemQ) % mlKemQ) ^ k % mlKemQ =
          (base * base) ^ k % mlKemQ := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk]
          simp only [Nat.mul_mod, Nat.mod_mod]
      by_cases hOdd : exp % 2 = 1
      · have hModT : (exp % 2 == 1) = true := by simp [hOdd]
        simp only [hModT, ↓reduceIte]
        rw [hPow, hOdd, Nat.pow_one]
        calc acc * (base % mlKemQ) % mlKemQ * (base % mlKemQ * (base % mlKemQ) % mlKemQ) ^ (exp / 2) % mlKemQ
            = (acc * (base % mlKemQ) % mlKemQ) % mlKemQ *
                ((base % mlKemQ * (base % mlKemQ) % mlKemQ) ^ (exp / 2) % mlKemQ) % mlKemQ := by
                  rw [Nat.mul_mod]
          _ = (acc * (base % mlKemQ)) % mlKemQ * ((base * base) ^ (exp / 2) % mlKemQ) % mlKemQ := by
                  rw [Nat.mod_mod, hBasePow]
          _ = (acc * (base % mlKemQ)) * ((base * base) ^ (exp / 2)) % mlKemQ := by
                  rw [← Nat.mul_mod]
          _ = (acc * ((base * base) ^ (exp / 2))) * (base % mlKemQ) % mlKemQ := by
                  rw [Nat.mul_right_comm]
          _ = ((acc * ((base * base) ^ (exp / 2))) % mlKemQ) * (base % mlKemQ % mlKemQ) % mlKemQ := by
                  rw [Nat.mul_mod]
          _ = ((acc * ((base * base) ^ (exp / 2))) % mlKemQ) * (base % mlKemQ) % mlKemQ := by
                  rw [Nat.mod_mod]
          _ = (acc * ((base * base) ^ (exp / 2))) * base % mlKemQ := by
                  rw [← Nat.mul_mod]
          _ = acc * (base * (base * base) ^ (exp / 2)) % mlKemQ := by
                  rw [Nat.mul_right_comm, Nat.mul_assoc]
      · have hEven : exp % 2 = 0 := by omega
        have hModF : (exp % 2 == 1) = false := by simp [hEven]
        simp only [hModF, Bool.false_eq_true, ↓reduceIte]
        rw [hPow, hEven, Nat.pow_zero, Nat.one_mul]
        rw [Nat.mul_mod (acc % mlKemQ), Nat.mod_mod, hBasePow, ← Nat.mul_mod]

theorem mlKemPowMod_spec (base exp : Nat) (hExp : exp < 1024) :
    mlKemPowMod base exp = (base ^ exp) % mlKemQ := by
  unfold mlKemPowMod
  have h := mlKemPowModAux_spec 10 base exp 1 (by omega)
  simpa using h

theorem mlKemZeta_pow_128 : (mlKemZeta ^ 128) % mlKemQ = 3328 := by
  rw [← mlKemPowMod_spec mlKemZeta 128 (by decide)]
  rfl

theorem mlKemZeta_pow_256 : (mlKemZeta ^ 256) % mlKemQ = 1 := by
  rw [← mlKemPowMod_spec mlKemZeta 256 (by decide)]
  rfl

theorem mlKemZeta_pow_64_ne_one : (mlKemZeta ^ 64) % mlKemQ ≠ 1 := by
  rw [← mlKemPowMod_spec mlKemZeta 64 (by decide)]
  decide

theorem mlKemZeta_pow_128_ne_one : (mlKemZeta ^ 128) % mlKemQ ≠ 1 := by
  rw [mlKemZeta_pow_128]
  decide

theorem mlKemInv128_correct : (128 * mlKemInv128) % mlKemQ = 1 := rfl

theorem mlKemInv2_correct : (2 * mlKemInv2) % mlKemQ = 1 := rfl

def mlKemInv2Zq : MlKemZq := ⟨mlKemInv2, by decide⟩
def mlKemTwoZq : MlKemZq := ⟨2, by decide⟩
def mlKemInv128Zq : MlKemZq := ⟨mlKemInv128, by decide⟩
def mlKem128Zq : MlKemZq := ⟨128, by decide⟩

theorem mlKemTwo_mul_inv2 : MlKemZq.mul mlKemTwoZq mlKemInv2Zq = MlKemZq.one := by
  apply MlKemZq.ext; rfl

theorem mlKem128_mul_inv128 : MlKemZq.mul mlKem128Zq mlKemInv128Zq = MlKemZq.one := by
  apply MlKemZq.ext; rfl

def mlKemFwdButterfly (a b zeta : MlKemZq) : MlKemZq × MlKemZq :=
  let t := MlKemZq.mul zeta b
  (MlKemZq.add a t, MlKemZq.sub a t)

def mlKemInvButterflyUnscaled (a b zetaInv : MlKemZq) : MlKemZq × MlKemZq :=
  (MlKemZq.add a b, MlKemZq.mul zetaInv (MlKemZq.sub a b))

def mlKemInvButterflyScaled (a b zetaInv : MlKemZq) : MlKemZq × MlKemZq :=
  (MlKemZq.mul mlKemInv2Zq (MlKemZq.add a b),
   MlKemZq.mul mlKemInv2Zq (MlKemZq.mul zetaInv (MlKemZq.sub a b)))

theorem mlKemZq_add_sub_eq_two (a t : MlKemZq) :
    MlKemZq.add (MlKemZq.add a t) (MlKemZq.sub a t) = MlKemZq.mul mlKemTwoZq a := by
  apply MlKemZq.ext
  have ha := a.hLt
  have ht := t.hLt
  change ((a.val + t.val) % mlKemQ + (a.val + (mlKemQ - t.val % mlKemQ) % mlKemQ) % mlKemQ) % mlKemQ =
         (2 * a.val) % mlKemQ
  rw [Nat.mod_eq_of_lt ht, Nat.add_mod ((a.val + t.val) % mlKemQ), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  unfold mlKemQ at ha ht ⊢
  omega

theorem mlKemZq_sub_sub_eq_two (a t : MlKemZq) :
    MlKemZq.sub (MlKemZq.add a t) (MlKemZq.sub a t) = MlKemZq.mul mlKemTwoZq t := by
  apply MlKemZq.ext
  have ha := a.hLt
  have ht := t.hLt
  change ((a.val + t.val) % mlKemQ +
          (mlKemQ - (a.val + (mlKemQ - t.val % mlKemQ) % mlKemQ) % mlKemQ % mlKemQ) % mlKemQ) % mlKemQ =
         (2 * t.val) % mlKemQ
  rw [Nat.mod_eq_of_lt ht, Nat.mod_mod]
  unfold mlKemQ at ha ht ⊢
  omega

theorem mlKemButterfly_unscaled_roundtrip (a b zeta zetaInv : MlKemZq)
    (hInv : MlKemZq.mul zetaInv zeta = MlKemZq.one) :
    let p := mlKemFwdButterfly a b zeta
    mlKemInvButterflyUnscaled p.1 p.2 zetaInv =
      (MlKemZq.mul mlKemTwoZq a, MlKemZq.mul mlKemTwoZq b) := by
  simp only [mlKemFwdButterfly, mlKemInvButterflyUnscaled]
  apply Prod.ext
  · exact mlKemZq_add_sub_eq_two a (MlKemZq.mul zeta b)
  · rw [mlKemZq_sub_sub_eq_two a (MlKemZq.mul zeta b)]
    rw [mlKemZq_mul_comm mlKemTwoZq (MlKemZq.mul zeta b)]
    rw [← mlKemZq_mul_assoc zetaInv (MlKemZq.mul zeta b) mlKemTwoZq]
    rw [← mlKemZq_mul_assoc zetaInv zeta b]
    rw [hInv, mlKemZq_one_mul, mlKemZq_mul_comm b mlKemTwoZq]

theorem mlKemButterfly_bijection (a b zeta zetaInv : MlKemZq)
    (hInv : MlKemZq.mul zetaInv zeta = MlKemZq.one) :
    let p := mlKemFwdButterfly a b zeta
    mlKemInvButterflyScaled p.1 p.2 zetaInv = (a, b) := by
  have hu := mlKemButterfly_unscaled_roundtrip a b zeta zetaInv hInv
  simp only [mlKemFwdButterfly, mlKemInvButterflyUnscaled] at hu
  have h1 : MlKemZq.add (MlKemZq.add a (MlKemZq.mul zeta b)) (MlKemZq.sub a (MlKemZq.mul zeta b)) =
      MlKemZq.mul mlKemTwoZq a := congrArg Prod.fst hu
  have h2 : MlKemZq.mul zetaInv
      (MlKemZq.sub (MlKemZq.add a (MlKemZq.mul zeta b)) (MlKemZq.sub a (MlKemZq.mul zeta b))) =
      MlKemZq.mul mlKemTwoZq b := congrArg Prod.snd hu
  simp only [mlKemFwdButterfly, mlKemInvButterflyScaled]
  apply Prod.ext
  · show MlKemZq.mul mlKemInv2Zq
        (MlKemZq.add (MlKemZq.add a (MlKemZq.mul zeta b)) (MlKemZq.sub a (MlKemZq.mul zeta b))) = a
    rw [h1, ← mlKemZq_mul_assoc, mlKemZq_mul_comm mlKemInv2Zq mlKemTwoZq, mlKemTwo_mul_inv2, mlKemZq_one_mul]
  · show MlKemZq.mul mlKemInv2Zq
        (MlKemZq.mul zetaInv
          (MlKemZq.sub (MlKemZq.add a (MlKemZq.mul zeta b)) (MlKemZq.sub a (MlKemZq.mul zeta b)))) = b
    rw [h2, ← mlKemZq_mul_assoc, mlKemZq_mul_comm mlKemInv2Zq mlKemTwoZq, mlKemTwo_mul_inv2, mlKemZq_one_mul]

def MlKemPolyTree : Nat → Type
  | 0 => MlKemZq
  | d + 1 => MlKemPolyTree d × MlKemPolyTree d

def mlKemTreeMap {d : Nat} (f : MlKemZq → MlKemZq) : MlKemPolyTree d → MlKemPolyTree d :=
  match d with
  | 0 => f
  | _ + 1 => fun (l, r) => (mlKemTreeMap f l, mlKemTreeMap f r)

def mlKemTreeZipWith {d : Nat} (f : MlKemZq → MlKemZq → MlKemZq) :
    MlKemPolyTree d → MlKemPolyTree d → MlKemPolyTree d :=
  match d with
  | 0 => f
  | _ + 1 => fun (l1, r1) (l2, r2) => (mlKemTreeZipWith f l1 l2, mlKemTreeZipWith f r1 r2)

def mlKemTreeFwdLayer (d : Nat) (zeta : MlKemZq) : MlKemPolyTree (d + 1) → MlKemPolyTree (d + 1)
  | (l, r) =>
    let t := mlKemTreeMap (fun x => MlKemZq.mul zeta x) r
    (mlKemTreeZipWith MlKemZq.add l t, mlKemTreeZipWith MlKemZq.sub l t)

def mlKemTreeInvLayerScaled (d : Nat) (zetaInv : MlKemZq) : MlKemPolyTree (d + 1) → MlKemPolyTree (d + 1)
  | (l, r) =>
    (mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.add a b)) l r,
     mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.mul zetaInv (MlKemZq.sub a b))) l r)

def mlKemTreeInvLayerUnscaled (d : Nat) (zetaInv : MlKemZq) : MlKemPolyTree (d + 1) → MlKemPolyTree (d + 1)
  | (l, r) =>
    (mlKemTreeZipWith MlKemZq.add l r,
     mlKemTreeZipWith (fun a b => MlKemZq.mul zetaInv (MlKemZq.sub a b)) l r)

theorem mlKemTreeLayer_scaled_roundtrip (d : Nat) (zeta zetaInv : MlKemZq)
    (hInv : MlKemZq.mul zetaInv zeta = MlKemZq.one) (p : MlKemPolyTree (d + 1)) :
    mlKemTreeInvLayerScaled d zetaInv (mlKemTreeFwdLayer d zeta p) = p := by
  cases p with
  | mk l r =>
    simp only [mlKemTreeFwdLayer, mlKemTreeInvLayerScaled]
    have hRec : ∀ (k : Nat) (x y : MlKemPolyTree k),
        (mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.add a b))
            (mlKemTreeZipWith MlKemZq.add x (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y))
            (mlKemTreeZipWith MlKemZq.sub x (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y)) = x) ∧
        (mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.mul zetaInv (MlKemZq.sub a b)))
            (mlKemTreeZipWith MlKemZq.add x (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y))
            (mlKemTreeZipWith MlKemZq.sub x (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y)) = y) := by
      intro k
      induction k with
      | zero =>
        intro x y
        have hb := mlKemButterfly_bijection x y zeta zetaInv hInv
        simp only [mlKemFwdButterfly, mlKemInvButterflyScaled] at hb
        exact ⟨congrArg Prod.fst hb, congrArg Prod.snd hb⟩
      | succ k ih =>
        intro x y
        cases x with | mk x1 x2 =>
        cases y with | mk y1 y2 =>
        have h1 := ih x1 y1
        have h2 := ih x2 y2
        constructor
        · change (mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.add a b))
                    (mlKemTreeZipWith MlKemZq.add x1 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y1))
                    (mlKemTreeZipWith MlKemZq.sub x1 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y1)),
                  mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.add a b))
                    (mlKemTreeZipWith MlKemZq.add x2 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y2))
                    (mlKemTreeZipWith MlKemZq.sub x2 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y2))) = (x1, x2)
          exact Prod.ext h1.1 h2.1
        · change (mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.mul zetaInv (MlKemZq.sub a b)))
                    (mlKemTreeZipWith MlKemZq.add x1 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y1))
                    (mlKemTreeZipWith MlKemZq.sub x1 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y1)),
                  mlKemTreeZipWith (fun a b => MlKemZq.mul mlKemInv2Zq (MlKemZq.mul zetaInv (MlKemZq.sub a b)))
                    (mlKemTreeZipWith MlKemZq.add x2 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y2))
                    (mlKemTreeZipWith MlKemZq.sub x2 (mlKemTreeMap (fun c => MlKemZq.mul zeta c) y2))) = (y1, y2)
          exact Prod.ext h1.2 h2.2
    have hPair := hRec d l r
    exact Prod.ext hPair.1 hPair.2

def mlKemZetaZq : MlKemZq := ⟨mlKemZeta, by decide⟩

def mlKemTwiddle (idx : Nat) : MlKemZq :=
  ⟨mlKemPowMod mlKemZeta (idx % 256), by
    rw [mlKemPowMod_spec _ _ (by omega)]
    exact Nat.mod_lt _ (by decide)⟩

def mlKemTwiddleInv (idx : Nat) : MlKemZq :=
  ⟨mlKemPowMod mlKemZeta ((256 - (idx % 256)) % 256), by
    rw [mlKemPowMod_spec _ _ (by omega)]
    exact Nat.mod_lt _ (by decide)⟩

theorem mlKemTwiddle_inv_64 : MlKemZq.mul (mlKemTwiddle 64) (mlKemTwiddleInv 64) = MlKemZq.one := by
  apply MlKemZq.ext; rfl
theorem mlKemTwiddle_inv_32 : MlKemZq.mul (mlKemTwiddle 32) (mlKemTwiddleInv 32) = MlKemZq.one := by
  apply MlKemZq.ext; rfl
theorem mlKemTwiddle_inv_16 : MlKemZq.mul (mlKemTwiddle 16) (mlKemTwiddleInv 16) = MlKemZq.one := by
  apply MlKemZq.ext; rfl
theorem mlKemTwiddle_inv_8  : MlKemZq.mul (mlKemTwiddle 8)  (mlKemTwiddleInv 8)  = MlKemZq.one := by
  apply MlKemZq.ext; rfl
theorem mlKemTwiddle_inv_4  : MlKemZq.mul (mlKemTwiddle 4)  (mlKemTwiddleInv 4)  = MlKemZq.one := by
  apply MlKemZq.ext; rfl
theorem mlKemTwiddle_inv_2  : MlKemZq.mul (mlKemTwiddle 2)  (mlKemTwiddleInv 2)  = MlKemZq.one := by
  apply MlKemZq.ext; rfl
theorem mlKemTwiddle_inv_1  : MlKemZq.mul (mlKemTwiddle 1)  (mlKemTwiddleInv 1)  = MlKemZq.one := by
  apply MlKemZq.ext; rfl

def mlKemStageTwiddle (d : Nat) : MlKemZq :=
  match d with
  | 0 => mlKemTwiddle 64
  | 1 => mlKemTwiddle 32
  | 2 => mlKemTwiddle 16
  | 3 => mlKemTwiddle 8
  | 4 => mlKemTwiddle 4
  | 5 => mlKemTwiddle 2
  | _ => mlKemTwiddle 1

def mlKemStageTwiddleInv (d : Nat) : MlKemZq :=
  match d with
  | 0 => mlKemTwiddleInv 64
  | 1 => mlKemTwiddleInv 32
  | 2 => mlKemTwiddleInv 16
  | 3 => mlKemTwiddleInv 8
  | 4 => mlKemTwiddleInv 4
  | 5 => mlKemTwiddleInv 2
  | _ => mlKemTwiddleInv 1

theorem mlKemStageTwiddle_inv (d : Nat) :
    MlKemZq.mul (mlKemStageTwiddleInv d) (mlKemStageTwiddle d) = MlKemZq.one := by
  rw [mlKemZq_mul_comm]
  match d with
  | 0 => exact mlKemTwiddle_inv_64
  | 1 => exact mlKemTwiddle_inv_32
  | 2 => exact mlKemTwiddle_inv_16
  | 3 => exact mlKemTwiddle_inv_8
  | 4 => exact mlKemTwiddle_inv_4
  | 5 => exact mlKemTwiddle_inv_2
  | _ + 6 => exact mlKemTwiddle_inv_1

def mlKemNttStages : (d : Nat) → MlKemPolyTree (d + 1) → MlKemPolyTree (d + 1)
  | 0, p => p
  | d + 1, p =>
    let (l, r) := mlKemTreeFwdLayer (d + 1) (mlKemStageTwiddle d) p
    (mlKemNttStages d l, mlKemNttStages d r)

def mlKemInvNttStages : (d : Nat) → MlKemPolyTree (d + 1) → MlKemPolyTree (d + 1)
  | 0, p => p
  | d + 1, p =>
    let (l, r) := p
    mlKemTreeInvLayerScaled (d + 1) (mlKemStageTwiddleInv d) (mlKemInvNttStages d l, mlKemInvNttStages d r)

def mlKemNtt256 (p : MlKemPolyTree 8) : MlKemPolyTree 8 := mlKemNttStages 7 p
def mlKemInvNtt256 (p : MlKemPolyTree 8) : MlKemPolyTree 8 := mlKemInvNttStages 7 p

theorem mlKemNtt256_roundtrip (p : MlKemPolyTree 8) :
    mlKemInvNtt256 (mlKemNtt256 p) = p := by
  have hStage : ∀ (d : Nat) (x : MlKemPolyTree (d + 1)),
      mlKemInvNttStages d (mlKemNttStages d x) = x := by
    intro d
    induction d with
    | zero => intro x; rfl
    | succ d ih =>
      intro x
      simp only [mlKemNttStages, mlKemInvNttStages]
      have hStep := mlKemTreeLayer_scaled_roundtrip (d + 1)
        (mlKemStageTwiddle d) (mlKemStageTwiddleInv d) (mlKemStageTwiddle_inv d) x
      cases hf : mlKemTreeFwdLayer (d + 1) (mlKemStageTwiddle d) x with
      | mk l r =>
        rw [hf] at hStep
        dsimp only
        rw [ih l, ih r]
        exact hStep
  exact hStage 7 p

def mlKemTreeToList {d : Nat} : MlKemPolyTree d → List Nat :=
  match d with
  | 0 => fun x => [x.val]
  | _ + 1 => fun (l, r) => mlKemTreeToList l ++ mlKemTreeToList r

theorem mlKemTreeToList_length (d : Nat) (p : MlKemPolyTree d) :
    (mlKemTreeToList p).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases p with | mk l r =>
    simp only [mlKemTreeToList, List.length_append, ih l, ih r, Nat.pow_succ]
    omega

def mlKemSamplePoly (d : Nat) (seed : Nat) : MlKemPolyTree d :=
  match d with
  | 0 => ⟨(seed * 137 + 29) % mlKemQ, Nat.mod_lt _ (by decide)⟩
  | k + 1 => (mlKemSamplePoly k seed, mlKemSamplePoly k (seed + 2 ^ k))

theorem mlKemNtt256_witness_length :
    (mlKemTreeToList (mlKemSamplePoly 8 0)).length = 256 :=
  mlKemTreeToList_length 8 (mlKemSamplePoly 8 0)

theorem mlKemNtt256_witness_roundtrip :
    mlKemInvNtt256 (mlKemNtt256 (mlKemSamplePoly 8 0)) = mlKemSamplePoly 8 0 :=
  mlKemNtt256_roundtrip (mlKemSamplePoly 8 0)

def mlKemByteEncode12 (d0 d1 : Nat) : Nat × Nat × Nat :=
  (d0 % 256, (d0 / 256) + (d1 % 16) * 16, d1 / 16)

def mlKemByteDecode12Checked (b0 b1 b2 : Nat) : Option (Nat × Nat) :=
  let d0 := b0 + (b1 % 16) * 256
  let d1 := (b1 / 16) + b2 * 16
  if b0 < 256 && b1 < 256 && b2 < 256 && d0 < mlKemQ && d1 < mlKemQ then
    some (d0, d1)
  else
    none

theorem mlKemByteDecode12Checked_roundtrip (d0 d1 : Nat) (h0 : d0 < mlKemQ) (h1 : d1 < mlKemQ) :
    let (b0, b1, b2) := mlKemByteEncode12 d0 d1
    mlKemByteDecode12Checked b0 b1 b2 = some (d0, d1) := by
  dsimp only [mlKemByteEncode12, mlKemByteDecode12Checked]
  unfold mlKemQ at h0 h1 ⊢
  by_cases hc : (d0 % 256 < 256 && d0 / 256 + d1 % 16 * 16 < 256 && d1 / 16 < 256 &&
      d0 % 256 + (d0 / 256 + d1 % 16 * 16) % 16 * 256 < 3329 &&
      (d0 / 256 + d1 % 16 * 16) / 16 + d1 / 16 * 16 < 3329) = true
  · simp only [hc, ↓reduceIte]
    apply congrArg some
    apply Prod.ext <;> omega
  · exfalso
    apply hc
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem mlKemByteDecode12Checked_rejects_high_d0 (b0 b1 b2 : Nat)
    (hge : mlKemQ ≤ b0 + (b1 % 16) * 256) :
    mlKemByteDecode12Checked b0 b1 b2 = none := by
  dsimp only [mlKemByteDecode12Checked]
  by_cases hc : (b0 < 256 && b1 < 256 && b2 < 256 && b0 + b1 % 16 * 256 < mlKemQ &&
      b1 / 16 + b2 * 16 < mlKemQ) = true
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem mlKemByteDecode12Checked_rejects_high_d1 (b0 b1 b2 : Nat)
    (hge : mlKemQ ≤ (b1 / 16) + b2 * 16) :
    mlKemByteDecode12Checked b0 b1 b2 = none := by
  dsimp only [mlKemByteDecode12Checked]
  by_cases hc : (b0 < 256 && b1 < 256 && b2 < 256 && b0 + b1 % 16 * 256 < mlKemQ &&
      b1 / 16 + b2 * 16 < mlKemQ) = true
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem mlKemByteDecode12Checked_accept_bounds (b0 b1 b2 d0 d1 : Nat)
    (h : mlKemByteDecode12Checked b0 b1 b2 = some (d0, d1)) :
    d0 < mlKemQ ∧ d1 < mlKemQ := by
  dsimp only [mlKemByteDecode12Checked] at h
  by_cases hc : (b0 < 256 && b1 < 256 && b2 < 256 && b0 + b1 % 16 * 256 < mlKemQ &&
      b1 / 16 + b2 * 16 < mlKemQ) = true
  · simp only [hc, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    exact ⟨hc.1.2, hc.2⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases h

def mlKemByteDecode12VecChecked : List (Nat × Nat × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | (b0, b1, b2) :: rest =>
    match mlKemByteDecode12Checked b0 b1 b2, mlKemByteDecode12VecChecked rest with
    | some p, some ps => some (p :: ps)
    | _, _ => none

theorem mlKemByteDecode12VecChecked_roundtrip (ps : List (Nat × Nat))
    (hAll : ∀ p ∈ ps, p.1 < mlKemQ ∧ p.2 < mlKemQ) :
    mlKemByteDecode12VecChecked (ps.map (fun p => mlKemByteEncode12 p.1 p.2)) = some ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have hp := hAll p (List.mem_cons_self)
    have hrest : ∀ q ∈ rest, q.1 < mlKemQ ∧ q.2 < mlKemQ :=
      fun q hq => hAll q (List.mem_cons_of_mem p hq)
    simp only [List.map_cons, mlKemByteDecode12VecChecked]
    have hd := mlKemByteDecode12Checked_roundtrip p.1 p.2 hp.1 hp.2
    cases he : mlKemByteEncode12 p.1 p.2 with
    | mk b0 r =>
      cases r with | mk b1 b2 =>
      rw [he] at hd
      simp only [hd, ih hrest]

theorem mlKemByteDecode12VecChecked_rejects_noncanonical (pre post : List (Nat × Nat × Nat))
    (bad : Nat × Nat × Nat) (hbad : mlKemByteDecode12Checked bad.1 bad.2.1 bad.2.2 = none) :
    mlKemByteDecode12VecChecked (pre ++ bad :: post) = none := by
  induction pre with
  | nil =>
    cases bad with | mk b0 r =>
    cases r with | mk b1 b2 =>
    simp only [List.nil_append, mlKemByteDecode12VecChecked]
    rw [hbad]
  | cons x xs ih =>
    cases x with | mk b0 r =>
    cases r with | mk b1 b2 =>
    simp only [List.cons_append, mlKemByteDecode12VecChecked, ih]
    cases mlKemByteDecode12Checked b0 b1 b2 <;> rfl

def mlKemCompressD (d x : Nat) : Nat :=
  ((x * 2 ^ d + 1664) / mlKemQ) % (2 ^ d)

def mlKemDecompressD (d y : Nat) : Nat :=
  (mlKemQ * y + 2 ^ (d - 1)) / (2 ^ d)

def mlKemCompress1 (x : Nat) : Bool :=
  mlKemCompressD 1 x == 1

def mlKemDecompress1 (bit : Bool) : Nat :=
  if bit then mlKemDecompressD 1 1 else mlKemDecompressD 1 0

theorem mlKemCompressD_lt (d x : Nat) : mlKemCompressD d x < 2 ^ d :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem mlKemDecompress1_false : mlKemDecompress1 false = 0 := rfl

theorem mlKemDecompress1_true : mlKemDecompress1 true = 1665 := rfl

theorem mlKemDecompressD_lt_q (d y : Nat) (hd : d ∈ ([1, 5, 11] : List Nat)) (hy : y < 2 ^ d) :
    mlKemDecompressD d y < mlKemQ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> (unfold mlKemDecompressD mlKemQ; omega)

theorem mlKemCompress1_decompress1_roundtrip (bit : Bool) :
    mlKemCompress1 (mlKemDecompress1 bit) = bit := by
  cases bit <;> rfl

theorem mlKemCompress5_decompress5_roundtrip (y : Nat) (hy : y < 32) :
    mlKemCompressD 5 (mlKemDecompressD 5 y) = y := by
  change (((3329 * y + 16) / 32) * 32 + 1664) / 3329 % 32 = y
  have hDm := Nat.div_add_mod (3329 * y + 16) 32
  have hModLt : (3329 * y + 16) % 32 < 32 := Nat.mod_lt _ (by decide)
  have hQuot : ((3329 * y + 16) / 32 * 32 + 1664) / 3329 = y :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hQuot]
  exact Nat.mod_eq_of_lt hy

theorem mlKemCompress11_decompress11_roundtrip (y : Nat) (hy : y < 2048) :
    mlKemCompressD 11 (mlKemDecompressD 11 y) = y := by
  change (((3329 * y + 1024) / 2048) * 2048 + 1664) / 3329 % 2048 = y
  have hDm := Nat.div_add_mod (3329 * y + 1024) 2048
  have hModLt : (3329 * y + 1024) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hQuot : ((3329 * y + 1024) / 2048 * 2048 + 1664) / 3329 = y :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hQuot]
  exact Nat.mod_eq_of_lt hy

theorem mlKemCompress1_noise_margin_pos (bit : Bool) (err : Nat) (herr : err < 832) :
    mlKemCompress1 ((mlKemDecompress1 bit + err) % mlKemQ) = bit := by
  cases bit
  · change (((0 + err) % 3329 * 2 + 1664) / 3329 % 2 == 1) = false
    have h0 : ((0 + err) % 3329 * 2 + 1664) / 3329 % 2 = 0 := by omega
    rw [h0]; rfl
  · change (((1665 + err) % 3329 * 2 + 1664) / 3329 % 2 == 1) = true
    have h1 : ((1665 + err) % 3329 * 2 + 1664) / 3329 % 2 = 1 := by omega
    rw [h1]; rfl

theorem mlKemCompress1_noise_margin_neg (bit : Bool) (err : Nat) (herr : err < 832) :
    mlKemCompress1 ((mlKemDecompress1 bit + (mlKemQ - err)) % mlKemQ) = bit := by
  cases bit
  · change (((0 + (3329 - err)) % 3329 * 2 + 1664) / 3329 % 2 == 1) = false
    have h0 : ((0 + (3329 - err)) % 3329 * 2 + 1664) / 3329 % 2 = 0 := by omega
    rw [h0]; rfl
  · change (((1665 + (3329 - err)) % 3329 * 2 + 1664) / 3329 % 2 == 1) = true
    have h1 : ((1665 + (3329 - err)) % 3329 * 2 + 1664) / 3329 % 2 = 1 := by omega
    rw [h1]; rfl

def fips202InternalOnly : Bool := true
def fips202InternalOsGeneralHashAllowed : Bool := false
def fips202InternalRounds : Nat := 24
def fips202InternalLaneBits : Nat := 64
def fips202InternalStateLanes : Nat := 25
def fips202InternalWidthBits : Nat := fips202InternalStateLanes * fips202InternalLaneBits

def fips202InternalShake128Rate : Nat := 1344
def fips202InternalShake128Cap : Nat := 256
def fips202InternalShake256Rate : Nat := 1088
def fips202InternalShake256Cap : Nat := 512
def fips202InternalSha3Digest32Rate : Nat := 1088
def fips202InternalSha3Digest32Cap : Nat := 512
def fips202InternalSha3Digest64Rate : Nat := 576
def fips202InternalSha3Digest64Cap : Nat := 1024

def fips202InternalRoundConstants : List (BitVec 64) :=
  [ BitVec.ofNat 64 0x0000000000000001, BitVec.ofNat 64 0x0000000000008082,
    BitVec.ofNat 64 0x800000000000808a, BitVec.ofNat 64 0x8000000080008000,
    BitVec.ofNat 64 0x000000000000808b, BitVec.ofNat 64 0x0000000080000001,
    BitVec.ofNat 64 0x8000000080008081, BitVec.ofNat 64 0x8000000000008009,
    BitVec.ofNat 64 0x000000000000008a, BitVec.ofNat 64 0x0000000000000088,
    BitVec.ofNat 64 0x0000000080008009, BitVec.ofNat 64 0x000000008000000a,
    BitVec.ofNat 64 0x000000008000808b, BitVec.ofNat 64 0x800000000000008b,
    BitVec.ofNat 64 0x8000000000008089, BitVec.ofNat 64 0x8000000000008003,
    BitVec.ofNat 64 0x8000000000008002, BitVec.ofNat 64 0x8000000000000080,
    BitVec.ofNat 64 0x000000000000800a, BitVec.ofNat 64 0x800000008000000a,
    BitVec.ofNat 64 0x8000000080008081, BitVec.ofNat 64 0x8000000000008080,
    BitVec.ofNat 64 0x0000000080000001, BitVec.ofNat 64 0x8000000080008008 ]

def fips202InternalRhoOffsets : List Nat :=
  [ 0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14 ]

def fips202InternalPiSrc : List Nat :=
  [ 0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21 ]

def fips202InternalRotl64 (x : BitVec 64) (r : Nat) : BitVec 64 :=
  let s := r % 64
  if s == 0 then x else (x <<< s) ||| (x >>> (64 - s))

def fips202InternalGetLane (st : List (BitVec 64)) (idx : Nat) : BitVec 64 :=
  st.getD idx (BitVec.ofNat 64 0)

def fips202InternalTheta (st : List (BitVec 64)) : List (BitVec 64) :=
  let colXor (x : Nat) :=
    fips202InternalGetLane st x ^^^
    fips202InternalGetLane st (x + 5) ^^^
    fips202InternalGetLane st (x + 10) ^^^
    fips202InternalGetLane st (x + 15) ^^^
    fips202InternalGetLane st (x + 20)
  (List.range 25).map fun idx =>
    let x := idx % 5
    let d := colXor ((x + 4) % 5) ^^^ fips202InternalRotl64 (colXor ((x + 1) % 5)) 1
    fips202InternalGetLane st idx ^^^ d

def fips202InternalRho (st : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun idx =>
    fips202InternalRotl64 (fips202InternalGetLane st idx) (fips202InternalRhoOffsets.getD idx 0)

def fips202InternalPi (st : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun idx =>
    fips202InternalGetLane st (fips202InternalPiSrc.getD idx 0)

def fips202InternalChi (st : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun idx =>
    let x := idx % 5
    let y := idx / 5
    let a := fips202InternalGetLane st (x + 5 * y)
    let b := fips202InternalGetLane st (((x + 1) % 5) + 5 * y)
    let c := fips202InternalGetLane st (((x + 2) % 5) + 5 * y)
    a ^^^ ((~~~ b) &&& c)

def fips202InternalIota (st : List (BitVec 64)) (round : Nat) : List (BitVec 64) :=
  let rc := fips202InternalRoundConstants.getD round (BitVec.ofNat 64 0)
  (List.range 25).map fun idx =>
    if idx == 0 then fips202InternalGetLane st 0 ^^^ rc else fips202InternalGetLane st idx

def fips202InternalKeccakF1600Round (st : List (BitVec 64)) (round : Nat) : List (BitVec 64) :=
  fips202InternalIota
    (fips202InternalChi
      (fips202InternalPi
        (fips202InternalRho
          (fips202InternalTheta st)))) round

def fips202InternalKeccakF1600Loop (st : List (BitVec 64)) (round : Nat) : Nat → List (BitVec 64)
  | 0 => st
  | n + 1 => fips202InternalKeccakF1600Loop (fips202InternalKeccakF1600Round st round) (round + 1) n

def fips202InternalKeccakF1600 (st : List (BitVec 64)) : List (BitVec 64) :=
  fips202InternalKeccakF1600Loop st 0 fips202InternalRounds

theorem fips202InternalOnly_eq_true : fips202InternalOnly = true := rfl

theorem fips202InternalNotOsGeneralHash : fips202InternalOsGeneralHashAllowed = false := rfl

theorem fips202InternalWidthBits_eq : fips202InternalWidthBits = 1600 := rfl

theorem fips202InternalRoundConstants_length : fips202InternalRoundConstants.length = 24 := rfl

theorem fips202InternalRhoOffsets_length : fips202InternalRhoOffsets.length = 25 := rfl

theorem fips202InternalPiSrc_length : fips202InternalPiSrc.length = 25 := rfl

theorem fips202InternalRates_sum_1600 :
    fips202InternalShake128Rate + fips202InternalShake128Cap = 1600 ∧
    fips202InternalShake256Rate + fips202InternalShake256Cap = 1600 ∧
    fips202InternalSha3Digest32Rate + fips202InternalSha3Digest32Cap = 1600 ∧
    fips202InternalSha3Digest64Rate + fips202InternalSha3Digest64Cap = 1600 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fips202InternalRound_preserves_length (st : List (BitVec 64)) (round : Nat) :
    (fips202InternalKeccakF1600Round st round).length = 25 := by
  simp [fips202InternalKeccakF1600Round, fips202InternalIota]

theorem fips202InternalKeccakF1600_preserves_length (st : List (BitVec 64)) (h : st.length = 25) :
    (fips202InternalKeccakF1600 st).length = 25 := by
  unfold fips202InternalKeccakF1600 fips202InternalRounds
  have hLoop : ∀ (n r : Nat) (s : List (BitVec 64)), s.length = 25 →
      (fips202InternalKeccakF1600Loop s r n).length = 25 := by
    intro n
    induction n with
    | zero => intro _ s hs; exact hs
    | succ n ih =>
      intro r s _
      exact ih (r + 1) _ (fips202InternalRound_preserves_length s r)
  exact hLoop 24 0 st h

structure MlKemFoOracles (Ek Sk Seed Ct Ss Hash Coins : Type) [DecidableEq Ct] where
  hHash : Ek → Hash
  gExpand : Seed → Hash → Ss × Coins
  jReject : Seed → Ct → Ss
  pkeEnc : Ek → Seed → Coins → Ct
  pkeDec : Sk → Ct → Seed
  decEncCorrect : ∀ (ek : Ek) (sk : Sk) (m : Seed) (r : Coins),
    pkeDec sk (pkeEnc ek m r) = m

structure MlKemFoDk (Ek Sk Seed Hash : Type) where
  sk : Sk
  ek : Ek
  hEk : Hash
  zReject : Seed
  kParam : Nat

structure MlKemFoEncapsResult (Ct Ss : Type) where
  ss : Ss
  ct : Ct

def mlKemFoEncaps {Ek Sk Seed Ct Ss Hash Coins : Type} [DecidableEq Ct]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins) (ek : Ek) (m : Seed) :
    MlKemFoEncapsResult Ct Ss :=
  let (kShared, rCoins) := o.gExpand m (o.hHash ek)
  ⟨kShared, o.pkeEnc ek m rCoins⟩

def mlKemFoDecaps {Ek Sk Seed Ct Ss Hash Coins : Type} [DecidableEq Ct]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins)
    (dk : MlKemFoDk Ek Sk Seed Hash) (ct : Ct) : Ss :=
  let mPrime := o.pkeDec dk.sk ct
  let (kPrime, rPrime) := o.gExpand mPrime dk.hEk
  let kBar := o.jReject dk.zReject ct
  let ctPrime := o.pkeEnc dk.ek mPrime rPrime
  if ctPrime == ct then kPrime else kBar

def mlKemFoEncapsChecked {Ek Sk Seed Ct Ss Hash Coins : Type} [DecidableEq Ct]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins) (kParam : Nat) (ek : Ek) (m : Seed) :
    Option (MlKemFoEncapsResult Ct Ss) :=
  if kParam == mlKemK then some (mlKemFoEncaps o ek m) else none

def mlKemFoDecapsChecked {Ek Sk Seed Ct Ss Hash Coins : Type}
    [DecidableEq Ct] [DecidableEq Hash]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins)
    (dk : MlKemFoDk Ek Sk Seed Hash) (ct : Ct) : Option Ss :=
  if dk.kParam == mlKemK && dk.hEk == o.hHash dk.ek then
    some (mlKemFoDecaps o dk ct)
  else
    none

theorem mlKemFoDecaps_honest_roundtrip {Ek Sk Seed Ct Ss Hash Coins : Type} [DecidableEq Ct]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins)
    (dk : MlKemFoDk Ek Sk Seed Hash) (m : Seed) (hHashOk : dk.hEk = o.hHash dk.ek) :
    let res := mlKemFoEncaps o dk.ek m
    mlKemFoDecaps o dk res.ct = res.ss := by
  simp only [mlKemFoEncaps, mlKemFoDecaps, hHashOk]
  rw [o.decEncCorrect dk.ek dk.sk m (o.gExpand m (o.hHash dk.ek)).2]
  simp

theorem mlKemFoDecaps_tampered_implicit_rejection {Ek Sk Seed Ct Ss Hash Coins : Type} [DecidableEq Ct]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins)
    (dk : MlKemFoDk Ek Sk Seed Hash) (ctTampered : Ct)
    (hMismatch :
      let mPrime := o.pkeDec dk.sk ctTampered
      let rPrime := (o.gExpand mPrime dk.hEk).2
      o.pkeEnc dk.ek mPrime rPrime ≠ ctTampered) :
    mlKemFoDecaps o dk ctTampered = o.jReject dk.zReject ctTampered := by
  unfold mlKemFoDecaps
  have hFalse :
      (o.pkeEnc dk.ek (o.pkeDec dk.sk ctTampered)
        (o.gExpand (o.pkeDec dk.sk ctTampered) dk.hEk).2 == ctTampered) = false := by
    cases h : (o.pkeEnc dk.ek (o.pkeDec dk.sk ctTampered)
        (o.gExpand (o.pkeDec dk.sk ctTampered) dk.hEk).2 == ctTampered) with
    | false => rfl
    | true => exact False.elim (hMismatch (eq_of_beq h))
  simp only [hFalse, Bool.false_eq_true, ↓reduceIte]

theorem mlKemFoDecaps_rejection_binds_ct {Ek Sk Seed Ct Ss Hash Coins : Type} [DecidableEq Ct]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins)
    (dk : MlKemFoDk Ek Sk Seed Hash) (ct1 ct2 : Ct)
    (hJInj : ∀ c1 c2, o.jReject dk.zReject c1 = o.jReject dk.zReject c2 → c1 = c2)
    (hM1 : o.pkeEnc dk.ek (o.pkeDec dk.sk ct1) (o.gExpand (o.pkeDec dk.sk ct1) dk.hEk).2 ≠ ct1)
    (hM2 : o.pkeEnc dk.ek (o.pkeDec dk.sk ct2) (o.gExpand (o.pkeDec dk.sk ct2) dk.hEk).2 ≠ ct2)
    (hNe : ct1 ≠ ct2) :
    mlKemFoDecaps o dk ct1 ≠ mlKemFoDecaps o dk ct2 := by
  rw [mlKemFoDecaps_tampered_implicit_rejection o dk ct1 hM1,
      mlKemFoDecaps_tampered_implicit_rejection o dk ct2 hM2]
  intro heq
  exact hNe (hJInj ct1 ct2 heq)

theorem mlKemFoEncapsChecked_rejects_bad_k {Ek Sk Seed Ct Ss Hash Coins : Type} [DecidableEq Ct]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins) (kParam : Nat) (ek : Ek) (m : Seed)
    (hk : kParam ≠ 4) :
    mlKemFoEncapsChecked o kParam ek m = none := by
  unfold mlKemFoEncapsChecked mlKemK
  have hFalse : (kParam == 4) = false := by
    cases h : (kParam == 4) with
    | false => rfl
    | true => exact False.elim (hk (eq_of_beq h))
  simp [hFalse]

theorem mlKemFoDecapsChecked_rejects_bad_k {Ek Sk Seed Ct Ss Hash Coins : Type}
    [DecidableEq Ct] [DecidableEq Hash]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins)
    (dk : MlKemFoDk Ek Sk Seed Hash) (ct : Ct) (hk : dk.kParam ≠ 4) :
    mlKemFoDecapsChecked o dk ct = none := by
  unfold mlKemFoDecapsChecked mlKemK
  have hFalse : (dk.kParam == 4) = false := by
    cases h : (dk.kParam == 4) with
    | false => rfl
    | true => exact False.elim (hk (eq_of_beq h))
  simp [hFalse]

theorem mlKemFoDecapsChecked_rejects_bad_hEk {Ek Sk Seed Ct Ss Hash Coins : Type}
    [DecidableEq Ct] [DecidableEq Hash]
    (o : MlKemFoOracles Ek Sk Seed Ct Ss Hash Coins)
    (dk : MlKemFoDk Ek Sk Seed Hash) (ct : Ct) (hh : dk.hEk ≠ o.hHash dk.ek) :
    mlKemFoDecapsChecked o dk ct = none := by
  unfold mlKemFoDecapsChecked
  have hFalse : (dk.hEk == o.hHash dk.ek) = false := by
    cases h : (dk.hEk == o.hHash dk.ek) with
    | false => rfl
    | true => exact False.elim (hh (eq_of_beq h))
  simp [hFalse]

def mlDsaQ : Nat := 8380417
def mlDsaN : Nat := 256
def mlDsaK : Nat := 8
def mlDsaL : Nat := 7
def mlDsaD : Nat := 13
def mlDsaTau : Nat := 60
def mlDsaEta : Nat := 2
def mlDsaGamma1 : Nat := 524288
def mlDsaGamma2 : Nat := 261888
def mlDsaAlpha : Nat := 523776
def mlDsaBeta : Nat := 120
def mlDsaOmega : Nat := 75
def mlDsaLambda : Nat := 256
def mlDsaZeta : Nat := 1753
def mlDsaInv256 : Nat := 8347681

def mlDsaZBound : Nat := mlDsaGamma1 - mlDsaBeta
def mlDsaR0Bound : Nat := mlDsaGamma2 - mlDsaBeta

def mlDsa87PkBytes : Nat := 32 + 32 * mlDsaK * 10
def mlDsa87SkBytes : Nat := 32 + 32 + 64 + 32 * (mlDsaL + mlDsaK) * 3 + 32 * mlDsaK * 13
def mlDsa87SigBytes : Nat := 64 + 32 * mlDsaL * 20 + (mlDsaOmega + mlDsaK)

inductive MlDsaSchemeKind where
  | mlDsa44
  | mlDsa65
  | mlDsa87
  | slhDsa
  deriving DecidableEq

def mlDsaSchemeAllowed (s : MlDsaSchemeKind) : Bool :=
  match s with
  | .mlDsa87 => true
  | _ => false

def mlDsaAcceptsParams (q n k l d tau gamma1 gamma2 beta omega : Nat) : Bool :=
  q == mlDsaQ &&
  n == mlDsaN &&
  k == mlDsaK &&
  l == mlDsaL &&
  d == mlDsaD &&
  tau == mlDsaTau &&
  gamma1 == mlDsaGamma1 &&
  gamma2 == mlDsaGamma2 &&
  beta == mlDsaBeta &&
  omega == mlDsaOmega

theorem mlDsa87PkBytes_eq : mlDsa87PkBytes = 2592 := rfl

theorem mlDsa87SkBytes_eq : mlDsa87SkBytes = 4896 := rfl

theorem mlDsa87SigBytes_eq : mlDsa87SigBytes = 4627 := rfl

theorem mlDsaZBound_eq : mlDsaZBound = 524168 := rfl

theorem mlDsaR0Bound_eq : mlDsaR0Bound = 261768 := rfl

theorem mlDsaAlpha_eq_two_gamma2 : mlDsaAlpha = 2 * mlDsaGamma2 := rfl

theorem mlDsaQ_minus_one_div_alpha :
    (mlDsaQ - 1) / mlDsaAlpha = 16 ∧ (mlDsaQ - 1) % mlDsaAlpha = 0 := ⟨rfl, rfl⟩

theorem mlDsaAcceptsParams_mlDsa87 :
    mlDsaAcceptsParams 8380417 256 8 7 13 60 524288 261888 120 75 = true := rfl

theorem mlDsaRejectsMlDsa44 :
    mlDsaAcceptsParams 8380417 256 4 4 13 39 131072 95232 78 80 = false := rfl

theorem mlDsaRejectsMlDsa65 :
    mlDsaAcceptsParams 8380417 256 6 5 13 49 524288 261888 196 55 = false := rfl

theorem mlDsaRejectsSlhDsa : mlDsaSchemeAllowed .slhDsa = false := rfl

theorem mlDsaAllowsOnlyMlDsa87 (s : MlDsaSchemeKind) (h : mlDsaSchemeAllowed s = true) :
    s = .mlDsa87 := by
  cases s <;> simp [mlDsaSchemeAllowed] at h ⊢

structure MlDsaZq where
  val : Nat
  hLt : val < mlDsaQ
  deriving DecidableEq

@[ext]
theorem MlDsaZq.ext {a b : MlDsaZq} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def mlDsaAddNat (a b : Nat) : Nat := (a + b) % mlDsaQ
def mlDsaNegNat (a : Nat) : Nat := (mlDsaQ - (a % mlDsaQ)) % mlDsaQ
def mlDsaSubNat (a b : Nat) : Nat := (a + mlDsaNegNat b) % mlDsaQ
def mlDsaMulNat (a b : Nat) : Nat := (a * b) % mlDsaQ

theorem mlDsaAddNat_lt (a b : Nat) : mlDsaAddNat a b < mlDsaQ :=
  Nat.mod_lt _ (by decide)

theorem mlDsaNegNat_lt (a : Nat) : mlDsaNegNat a < mlDsaQ :=
  Nat.mod_lt _ (by decide)

theorem mlDsaSubNat_lt (a b : Nat) : mlDsaSubNat a b < mlDsaQ :=
  Nat.mod_lt _ (by decide)

theorem mlDsaMulNat_lt (a b : Nat) : mlDsaMulNat a b < mlDsaQ :=
  Nat.mod_lt _ (by decide)

def MlDsaZq.zero : MlDsaZq := ⟨0, by decide⟩
def MlDsaZq.one : MlDsaZq := ⟨1, by decide⟩
def MlDsaZq.add (a b : MlDsaZq) : MlDsaZq := ⟨mlDsaAddNat a.val b.val, mlDsaAddNat_lt a.val b.val⟩
def MlDsaZq.neg (a : MlDsaZq) : MlDsaZq := ⟨mlDsaNegNat a.val, mlDsaNegNat_lt a.val⟩
def MlDsaZq.sub (a b : MlDsaZq) : MlDsaZq := ⟨mlDsaSubNat a.val b.val, mlDsaSubNat_lt a.val b.val⟩
def MlDsaZq.mul (a b : MlDsaZq) : MlDsaZq := ⟨mlDsaMulNat a.val b.val, mlDsaMulNat_lt a.val b.val⟩

theorem mlDsaZq_add_comm (a b : MlDsaZq) : MlDsaZq.add a b = MlDsaZq.add b a := by
  apply MlDsaZq.ext
  change (a.val + b.val) % mlDsaQ = (b.val + a.val) % mlDsaQ
  rw [Nat.add_comm]

theorem mlDsaZq_add_assoc (a b c : MlDsaZq) :
    MlDsaZq.add (MlDsaZq.add a b) c = MlDsaZq.add a (MlDsaZq.add b c) := by
  apply MlDsaZq.ext
  change ((a.val + b.val) % mlDsaQ + c.val) % mlDsaQ = (a.val + (b.val + c.val) % mlDsaQ) % mlDsaQ
  rw [Nat.add_mod ((a.val + b.val) % mlDsaQ) c.val, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod a.val ((b.val + c.val) % mlDsaQ), Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_assoc]

theorem mlDsaZq_add_zero (a : MlDsaZq) : MlDsaZq.add a MlDsaZq.zero = a := by
  apply MlDsaZq.ext; change (a.val + 0) % mlDsaQ = a.val
  rw [Nat.add_zero]; exact Nat.mod_eq_of_lt a.hLt

theorem mlDsaZq_add_neg (a : MlDsaZq) : MlDsaZq.add a (MlDsaZq.neg a) = MlDsaZq.zero := by
  apply MlDsaZq.ext
  have ha := a.hLt
  change (a.val + (mlDsaQ - a.val % mlDsaQ) % mlDsaQ) % mlDsaQ = 0
  rw [Nat.mod_eq_of_lt ha]
  unfold mlDsaQ at ha ⊢
  omega

theorem mlDsaZq_mul_comm (a b : MlDsaZq) : MlDsaZq.mul a b = MlDsaZq.mul b a := by
  apply MlDsaZq.ext; change (a.val * b.val) % mlDsaQ = (b.val * a.val) % mlDsaQ; rw [Nat.mul_comm]

theorem mlDsaZq_mul_assoc (a b c : MlDsaZq) :
    MlDsaZq.mul (MlDsaZq.mul a b) c = MlDsaZq.mul a (MlDsaZq.mul b c) := by
  apply MlDsaZq.ext
  change ((a.val * b.val) % mlDsaQ * c.val) % mlDsaQ = (a.val * ((b.val * c.val) % mlDsaQ)) % mlDsaQ
  rw [Nat.mul_mod ((a.val * b.val) % mlDsaQ) c.val, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_mod a.val ((b.val * c.val) % mlDsaQ), Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_assoc]

theorem mlDsaZq_mul_one (a : MlDsaZq) : MlDsaZq.mul a MlDsaZq.one = a := by
  apply MlDsaZq.ext; change (a.val * 1) % mlDsaQ = a.val
  rw [Nat.mul_one]; exact Nat.mod_eq_of_lt a.hLt

theorem mlDsaZq_mul_add (a b c : MlDsaZq) :
    MlDsaZq.mul a (MlDsaZq.add b c) = MlDsaZq.add (MlDsaZq.mul a b) (MlDsaZq.mul a c) := by
  apply MlDsaZq.ext
  change (a.val * ((b.val + c.val) % mlDsaQ)) % mlDsaQ =
         ((a.val * b.val) % mlDsaQ + (a.val * c.val) % mlDsaQ) % mlDsaQ
  rw [Nat.mul_mod a.val ((b.val + c.val) % mlDsaQ), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  rw [Nat.add_mod]

def mlDsaPowModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc % mlDsaQ
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc % mlDsaQ
    else
      let b := base % mlDsaQ
      let acc' := if exp % 2 == 1 then (acc * b) % mlDsaQ else acc % mlDsaQ
      let b' := (b * b) % mlDsaQ
      mlDsaPowModAux fuel b' (exp / 2) acc'

def mlDsaPowMod (base exp : Nat) : Nat :=
  mlDsaPowModAux 10 base exp 1

theorem mlDsaPowModAux_spec (fuel base exp acc : Nat) (hExp : exp < 2 ^ fuel) :
    mlDsaPowModAux fuel base exp acc = (acc * base ^ exp) % mlDsaQ := by
  induction fuel generalizing base exp acc with
  | zero =>
    simp only [Nat.pow_zero] at hExp
    have he : exp = 0 := by omega
    subst he; simp [mlDsaPowModAux]
  | succ fuel ih =>
    unfold mlDsaPowModAux
    by_cases he : exp = 0
    · subst he; simp
    · have hBeq : (exp == 0) = false := by
        cases h : (exp == 0) with
        | false => rfl
        | true => exact False.elim (he (eq_of_beq h))
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have hHalf : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hExp; omega
      rw [ih _ _ _ hHalf]
      have hPow : base ^ exp = base ^ (exp % 2) * (base * base) ^ (exp / 2) := by
        have hSplit : exp = exp % 2 + 2 * (exp / 2) := by omega
        calc base ^ exp
            = base ^ (exp % 2 + 2 * (exp / 2)) := by rw [← hSplit]
          _ = base ^ (exp % 2) * (base ^ 2) ^ (exp / 2) := by rw [Nat.pow_add, Nat.pow_mul]
          _ = base ^ (exp % 2) * (base * base) ^ (exp / 2) := by rw [Nat.pow_two]
      have hBasePow : ∀ (k : Nat), ((base % mlDsaQ) * (base % mlDsaQ) % mlDsaQ) ^ k % mlDsaQ =
          (base * base) ^ k % mlDsaQ := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk]
          simp only [Nat.mul_mod, Nat.mod_mod]
      by_cases hOdd : exp % 2 = 1
      · have hModT : (exp % 2 == 1) = true := by simp [hOdd]
        simp only [hModT, ↓reduceIte]
        rw [hPow, hOdd, Nat.pow_one]
        calc acc * (base % mlDsaQ) % mlDsaQ * (base % mlDsaQ * (base % mlDsaQ) % mlDsaQ) ^ (exp / 2) % mlDsaQ
            = (acc * (base % mlDsaQ) % mlDsaQ) % mlDsaQ *
                ((base % mlDsaQ * (base % mlDsaQ) % mlDsaQ) ^ (exp / 2) % mlDsaQ) % mlDsaQ := by
                  rw [Nat.mul_mod]
          _ = (acc * (base % mlDsaQ)) % mlDsaQ * ((base * base) ^ (exp / 2) % mlDsaQ) % mlDsaQ := by
                  rw [Nat.mod_mod, hBasePow]
          _ = (acc * (base % mlDsaQ)) * ((base * base) ^ (exp / 2)) % mlDsaQ := by
                  rw [← Nat.mul_mod]
          _ = (acc * ((base * base) ^ (exp / 2))) * (base % mlDsaQ) % mlDsaQ := by
                  rw [Nat.mul_right_comm]
          _ = ((acc * ((base * base) ^ (exp / 2))) % mlDsaQ) * (base % mlDsaQ % mlDsaQ) % mlDsaQ := by
                  rw [Nat.mul_mod]
          _ = ((acc * ((base * base) ^ (exp / 2))) % mlDsaQ) * (base % mlDsaQ) % mlDsaQ := by
                  rw [Nat.mod_mod]
          _ = (acc * ((base * base) ^ (exp / 2))) * base % mlDsaQ := by
                  rw [← Nat.mul_mod]
          _ = acc * (base * (base * base) ^ (exp / 2)) % mlDsaQ := by
                  rw [Nat.mul_right_comm, Nat.mul_assoc]
      · have hEven : exp % 2 = 0 := by omega
        have hModF : (exp % 2 == 1) = false := by simp [hEven]
        simp only [hModF, Bool.false_eq_true, ↓reduceIte]
        rw [hPow, hEven, Nat.pow_zero, Nat.one_mul]
        rw [Nat.mul_mod (acc % mlDsaQ), Nat.mod_mod, hBasePow, ← Nat.mul_mod]

theorem mlDsaPowMod_spec (base exp : Nat) (hExp : exp < 1024) :
    mlDsaPowMod base exp = (base ^ exp) % mlDsaQ := by
  unfold mlDsaPowMod
  have h := mlDsaPowModAux_spec 10 base exp 1 (by omega)
  simpa using h

theorem mlDsaZeta_pow_256 : (mlDsaZeta ^ 256) % mlDsaQ = 8380416 := by
  rw [← mlDsaPowMod_spec mlDsaZeta 256 (by decide)]
  rfl

theorem mlDsaZeta_pow_512 : (mlDsaZeta ^ 512) % mlDsaQ = 1 := by
  rw [← mlDsaPowMod_spec mlDsaZeta 512 (by decide)]
  rfl

theorem mlDsaZeta_pow_128_ne_one : (mlDsaZeta ^ 128) % mlDsaQ ≠ 1 := by
  rw [← mlDsaPowMod_spec mlDsaZeta 128 (by decide)]
  decide

theorem mlDsaZeta_pow_256_ne_one : (mlDsaZeta ^ 256) % mlDsaQ ≠ 1 := by
  rw [mlDsaZeta_pow_256]
  decide

theorem mlDsaInv256_correct : (256 * mlDsaInv256) % mlDsaQ = 1 := rfl

def mlDsaPower2Round (r : Nat) : Nat × Int :=
  let rem := r % 8192
  let r0 : Int := if rem > 4096 then (rem : Int) - 8192 else (rem : Int)
  let r1 : Nat := (((r : Int) - r0) / 8192).toNat
  (r1, r0)

theorem mlDsaPower2Round_reconstruct (r : Nat) (hr : r < mlDsaQ) :
    let (r1, r0) := mlDsaPower2Round r
    (r1 : Int) * 8192 + r0 = (r : Int) := by
  dsimp only [mlDsaPower2Round]
  unfold mlDsaQ at hr
  split <;> omega

theorem mlDsaPower2Round_r0_bounds (r : Nat) :
    let (_, r0) := mlDsaPower2Round r
    (-4096 : Int) < r0 ∧ r0 ≤ 4096 := by
  dsimp only [mlDsaPower2Round]
  split <;> omega

theorem mlDsaPower2Round_r1_bounds (r : Nat) (hr : r < mlDsaQ) :
    (mlDsaPower2Round r).1 < 1024 := by
  dsimp only [mlDsaPower2Round]
  unfold mlDsaQ at hr
  split <;> omega

def mlDsaDecompose (r : Nat) : Nat × Int :=
  let rem := r % mlDsaAlpha
  let r0 : Int := if rem > mlDsaGamma2 then (rem : Int) - (mlDsaAlpha : Int) else (rem : Int)
  if (r : Int) - r0 == ((mlDsaQ - 1 : Nat) : Int) then
    (0, r0 - 1)
  else
    ((((r : Int) - r0) / (mlDsaAlpha : Int)).toNat, r0)

def mlDsaHighBits (r : Nat) : Nat := (mlDsaDecompose r).1
def mlDsaLowBits (r : Nat) : Int := (mlDsaDecompose r).2

def mlDsaAddIntMod (r : Nat) (z : Int) : Nat :=
  (((r : Int) + z) % (mlDsaQ : Int)).toNat

def mlDsaMakeHint (z : Int) (r : Nat) : Bool :=
  mlDsaHighBits r != mlDsaHighBits (mlDsaAddIntMod r z)

def mlDsaUseHint (h : Bool) (r : Nat) : Nat :=
  let (r1, r0) := mlDsaDecompose r
  if h then
    if r0 > 0 then (r1 + 1) % 16 else (r1 + 15) % 16
  else
    r1

theorem mlDsaDecompose_r1_lt (r : Nat) (hr : r < mlDsaQ) :
    (mlDsaDecompose r).1 < 16 := by
  dsimp only [mlDsaDecompose, mlDsaQ, mlDsaAlpha, mlDsaGamma2] at hr ⊢
  by_cases h1 : r % 523776 > 261888 <;> simp only [h1, ↓reduceIte]
  · by_cases h2 : ((r : Int) - ((r % 523776 : Nat) - ((523776 : Nat) : Int)) == ((8380417 - 1 : Nat) : Int)) = true
    · rw [ite_eq_left h2]; dsimp only; omega
    · rw [ite_eq_right h2]; dsimp only
      have hne : (r : Int) - ((r % 523776 : Nat) - ((523776 : Nat) : Int)) ≠ ((8380417 - 1 : Nat) : Int) :=
        fun h => h2 (beq_iff_eq.mpr h)
      omega
  · by_cases h2 : ((r : Int) - (r % 523776 : Nat) == ((8380417 - 1 : Nat) : Int)) = true
    · rw [ite_eq_left h2]; dsimp only; omega
    · rw [ite_eq_right h2]; dsimp only
      have hne : (r : Int) - (r % 523776 : Nat) ≠ ((8380417 - 1 : Nat) : Int) :=
        fun h => h2 (beq_iff_eq.mpr h)
      omega

theorem mlDsaDecompose_r0_bounds (r : Nat) (_hr : r < mlDsaQ) :
    let r0 := (mlDsaDecompose r).2
    (-261888 : Int) ≤ r0 ∧ r0 ≤ 261888 := by
  dsimp only [mlDsaDecompose, mlDsaQ, mlDsaAlpha, mlDsaGamma2]
  by_cases h1 : r % 523776 > 261888 <;> simp only [h1, ↓reduceIte]
  · by_cases h2 : ((r : Int) - ((r % 523776 : Nat) - ((523776 : Nat) : Int)) == ((8380417 - 1 : Nat) : Int)) = true
    · rw [ite_eq_left h2]; dsimp only; omega
    · rw [ite_eq_right h2]; dsimp only; omega
  · by_cases h2 : ((r : Int) - (r % 523776 : Nat) == ((8380417 - 1 : Nat) : Int)) = true
    · rw [ite_eq_left h2]; dsimp only; omega
    · rw [ite_eq_right h2]; dsimp only; omega

theorem mlDsaDecompose_reconstruct_mod (r : Nat) (hr : r < mlDsaQ) :
    let (r1, r0) := mlDsaDecompose r
    (((r1 : Int) * (mlDsaAlpha : Int) + r0) % (mlDsaQ : Int)) = (r : Int) := by
  dsimp only [mlDsaDecompose, mlDsaQ, mlDsaAlpha, mlDsaGamma2] at hr ⊢
  by_cases h1 : r % 523776 > 261888 <;> simp only [h1, ↓reduceIte]
  · by_cases h2 : ((r : Int) - ((r % 523776 : Nat) - ((523776 : Nat) : Int)) == ((8380417 - 1 : Nat) : Int)) = true
    · rw [ite_eq_left h2]; dsimp only
      have heq : (r : Int) - ((r % 523776 : Nat) - ((523776 : Nat) : Int)) = 8380416 := eq_of_beq h2
      omega
    · rw [ite_eq_right h2]; dsimp only; omega
  · by_cases h2 : ((r : Int) - (r % 523776 : Nat) == ((8380417 - 1 : Nat) : Int)) = true
    · rw [ite_eq_left h2]; dsimp only
      have heq : (r : Int) - (r % 523776 : Nat) = 8380416 := eq_of_beq h2
      omega
    · rw [ite_eq_right h2]; dsimp only; omega

theorem mlDsaUseHint_false_eq_highBits (r : Nat) :
    mlDsaUseHint false r = mlDsaHighBits r := rfl

theorem mlDsaMakeHint_zero_eq_false (r : Nat) (hr : r < mlDsaQ) :
    mlDsaMakeHint 0 r = false := by
  dsimp only [mlDsaMakeHint, mlDsaAddIntMod]
  unfold mlDsaQ at hr
  have hMod : (((r : Int) + 0) % (mlDsaQ : Int)).toNat = r := by
    change (((r : Int) + 0) % (8380417 : Int)).toNat = r
    omega
  rw [hMod]
  simp

theorem mlDsaMakeHint_correct (r : Nat) (z : Int)
    (hr : r < mlDsaQ) (hzLo : -(mlDsaGamma2 : Int) ≤ z) (hzHi : z ≤ (mlDsaGamma2 : Int)) :
    mlDsaUseHint (mlDsaMakeHint z r) r = mlDsaHighBits (mlDsaAddIntMod r z) := by
  dsimp only [mlDsaUseHint, mlDsaMakeHint, mlDsaHighBits, mlDsaAddIntMod]
  have hq : mlDsaQ = 8380417 := rfl
  have hr' : r < 8380417 := by rw [← hq]; exact hr
  have hzLo' : (-261888 : Int) ≤ z := hzLo
  have hzHi' : z ≤ (261888 : Int) := hzHi
  have hReconstructExact : ∀ (x : Nat), x < mlDsaQ →
      (((mlDsaDecompose x).1 : Int) * 523776 + (mlDsaDecompose x).2 = (x : Int) ∧
        -261887 ≤ (mlDsaDecompose x).2 ∧ (mlDsaDecompose x).2 ≤ 261888) ∨
      ((mlDsaDecompose x).1 = 0 ∧ (mlDsaDecompose x).2 = (x : Int) - 8380417 ∧
        -261888 ≤ (mlDsaDecompose x).2 ∧ (mlDsaDecompose x).2 ≤ -1) := by
    intro x hx
    dsimp only [mlDsaDecompose, mlDsaQ, mlDsaAlpha, mlDsaGamma2] at hx ⊢
    by_cases h1 : x % 523776 > 261888 <;> simp only [h1, ↓reduceIte]
    · by_cases h2 : ((x : Int) - ((x % 523776 : Nat) - ((523776 : Nat) : Int)) == ((8380417 - 1 : Nat) : Int)) = true
      · rw [ite_eq_left h2]; dsimp only
        have heq : (x : Int) - ((x % 523776 : Nat) - ((523776 : Nat) : Int)) = 8380416 := eq_of_beq h2
        exact Or.inr ⟨rfl, by omega, by omega, by omega⟩
      · rw [ite_eq_right h2]; dsimp only; exact Or.inl ⟨by omega, by omega, by omega⟩
    · by_cases h2 : ((x : Int) - (x % 523776 : Nat) == ((8380417 - 1 : Nat) : Int)) = true
      · rw [ite_eq_left h2]; dsimp only
        have heq : (x : Int) - (x % 523776 : Nat) = 8380416 := eq_of_beq h2
        exact Or.inr ⟨rfl, by omega, by omega, by omega⟩
      · rw [ite_eq_right h2]; dsimp only; exact Or.inl ⟨by omega, by omega, by omega⟩
  have hRzLt : (((r : Int) + z) % (mlDsaQ : Int)).toNat < mlDsaQ := by
    rw [hq]; omega
  let rz : Nat := (((r : Int) + z) % (mlDsaQ : Int)).toNat
  have hEx1 := hReconstructExact r hr
  have hEx2 := hReconstructExact rz hRzLt
  have hDecR1 := mlDsaDecompose_r1_lt r hr
  have hDecS1 := mlDsaDecompose_r1_lt rz hRzLt
  have hRzEq : (rz : Int) = (r : Int) + z ∨
               (rz : Int) = (r : Int) + z + 8380417 ∨
               (rz : Int) = (r : Int) + z - 8380417 := by
    have hRzDef : (rz : Int) = (((r : Int) + z) % (8380417 : Int)) := by
      show ((((r : Int) + z) % (mlDsaQ : Int)).toNat : Int) = _
      rw [hq]; omega
    omega
  change (if (mlDsaDecompose r).1 != (mlDsaDecompose rz).1 then
      if (mlDsaDecompose r).2 > 0 then ((mlDsaDecompose r).1 + 1) % 16 else ((mlDsaDecompose r).1 + 15) % 16
    else (mlDsaDecompose r).1) = (mlDsaDecompose rz).1
  by_cases hEq : (mlDsaDecompose r).1 = (mlDsaDecompose rz).1
  · simp [hEq]
  · simp only [bne_iff_ne, ne_eq, hEq, not_false_eq_true, ↓reduceIte]
    by_cases hPos : (mlDsaDecompose r).2 > 0
    · simp only [hPos, ↓reduceIte]
      rcases hEx1 with h1 | h1 <;> rcases hEx2 with h2 | h2 <;> rcases hRzEq with h3 | h3 | h3 <;> omega
    · simp only [hPos, ↓reduceIte]
      rcases hEx1 with h1 | h1 <;> rcases hEx2 with h2 | h2 <;> rcases hRzEq with h3 | h3 | h3 <;> omega

def mlDsaInfNorm : List Int → Nat
  | [] => 0
  | x :: xs => max x.natAbs (mlDsaInfNorm xs)

def mlDsaCheckZNorm (z : List Int) : Bool :=
  z.all (fun x => decide (x.natAbs < mlDsaZBound))

def mlDsaCheckR0Norm (r0 : List Int) : Bool :=
  r0.all (fun x => decide (x.natAbs < mlDsaR0Bound))

theorem mlDsaInfNorm_ge_of_mem (z : List Int) (x : Int) (hx : x ∈ z) :
    x.natAbs ≤ mlDsaInfNorm z := by
  induction z with
  | nil => cases hx
  | cons y ys ih =>
    simp only [mlDsaInfNorm]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hys) (Nat.le_max_right _ _)

theorem mlDsaCheckZNorm_iff (z : List Int) :
    mlDsaCheckZNorm z = true ↔ ∀ x ∈ z, x.natAbs < mlDsaZBound := by
  unfold mlDsaCheckZNorm
  simp [List.all_eq_true]

theorem mlDsaCheckZNorm_rejects_elem_ge_bound (z : List Int) (x : Int)
    (hx : x ∈ z) (hge : x.natAbs ≥ mlDsaZBound) :
    mlDsaCheckZNorm z = false := by
  cases h : mlDsaCheckZNorm z with
  | false => rfl
  | true =>
    have hlt := (mlDsaCheckZNorm_iff z).mp h x hx
    omega

theorem mlDsaCheckZNorm_rejects_ge_bound (z : List Int) (hge : mlDsaInfNorm z ≥ mlDsaZBound) :
    mlDsaCheckZNorm z = false := by
  cases h : mlDsaCheckZNorm z with
  | false => rfl
  | true =>
    have hAll := (mlDsaCheckZNorm_iff z).mp h
    have hLt : ∀ (l : List Int), (∀ x ∈ l, x.natAbs < mlDsaZBound) → mlDsaInfNorm l < mlDsaZBound := by
      intro l
      induction l with
      | nil => intro _; unfold mlDsaInfNorm mlDsaZBound mlDsaGamma1 mlDsaBeta; decide
      | cons y ys ih =>
        intro ha
        simp only [mlDsaInfNorm]
        have hy := ha y List.mem_cons_self
        have hys := ih (fun w hw => ha w (List.mem_cons_of_mem y hw))
        omega
    have := hLt z hAll
    omega

theorem mlDsaCheckR0Norm_iff (r0 : List Int) :
    mlDsaCheckR0Norm r0 = true ↔ ∀ x ∈ r0, x.natAbs < mlDsaR0Bound := by
  unfold mlDsaCheckR0Norm
  simp [List.all_eq_true]

theorem mlDsaCheckR0Norm_rejects_elem_ge_bound (r0 : List Int) (x : Int)
    (hx : x ∈ r0) (hge : x.natAbs ≥ mlDsaR0Bound) :
    mlDsaCheckR0Norm r0 = false := by
  cases h : mlDsaCheckR0Norm r0 with
  | false => rfl
  | true =>
    have hlt := (mlDsaCheckR0Norm_iff r0).mp h x hx
    omega

def mlDsaStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && mlDsaStrictlyInc (b :: rest)

def mlDsaHintSlice (y : List Nat) (start stop : Nat) : List Nat :=
  (y.drop start).take (stop - start)

def mlDsaHintUnpackSegs (y : List Nat) (polyIdx : Nat) (count : Nat) (prevEnd : Nat) :
    Option (List (List Nat)) :=
  match count with
  | 0 => some []
  | c + 1 =>
    let endPtr := y.getD (mlDsaOmega + polyIdx) 256
    if endPtr < prevEnd || endPtr > mlDsaOmega then
      none
    else
      let seg := mlDsaHintSlice y prevEnd endPtr
      if !mlDsaStrictlyInc seg then
        none
      else
        match mlDsaHintUnpackSegs y (polyIdx + 1) c endPtr with
        | some rest => some (seg :: rest)
        | none => none

def mlDsaHintCheckPadding (y : List Nat) (usedCount : Nat) : Bool :=
  (mlDsaHintSlice y usedCount mlDsaOmega).all (fun b => b == 0)

def mlDsaHintBytesValid (y : List Nat) : Bool :=
  y.length == mlDsaOmega + mlDsaK && y.all (fun b => decide (b < 256))

def mlDsaHintBitUnpack (y : List Nat) : Option (List (List Nat)) :=
  if !mlDsaHintBytesValid y then
    none
  else
    let totalCount := y.getD (mlDsaOmega + mlDsaK - 1) 256
    if !mlDsaHintCheckPadding y totalCount then
      none
    else
      mlDsaHintUnpackSegs y 0 mlDsaK 0

def mlDsaHintPackSegs : List (List Nat) → Nat → List Nat × List Nat
  | [], _ => ([], [])
  | seg :: rest, acc =>
    let newEnd := acc + seg.length
    let (dataRest, ptrsRest) := mlDsaHintPackSegs rest newEnd
    (seg ++ dataRest, newEnd :: ptrsRest)

def mlDsaHintBitPack (segs : List (List Nat)) : List Nat :=
  let (data, ptrs) := mlDsaHintPackSegs segs 0
  let pad := List.replicate (mlDsaOmega - data.length) 0
  data ++ pad ++ ptrs

theorem mlDsaHintBitUnpack_rejects_wrong_len (y : List Nat)
    (hlen : y.length ≠ mlDsaOmega + mlDsaK) :
    mlDsaHintBitUnpack y = none := by
  unfold mlDsaHintBitUnpack mlDsaHintBytesValid
  have hf : (y.length == mlDsaOmega + mlDsaK) = false := by
    cases h : (y.length == mlDsaOmega + mlDsaK) with
    | false => rfl
    | true => exact False.elim (hlen (eq_of_beq h))
  simp [hf]

theorem mlDsaHintUnpackSegs_length (y : List Nat) (polyIdx count prevEnd : Nat)
    (res : List (List Nat))
    (h : mlDsaHintUnpackSegs y polyIdx count prevEnd = some res) :
    res.length = count := by
  induction count generalizing polyIdx prevEnd res with
  | zero =>
    unfold mlDsaHintUnpackSegs at h
    cases h; rfl
  | succ c ih =>
    unfold mlDsaHintUnpackSegs at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hs : mlDsaHintUnpackSegs y (polyIdx + 1) c (y.getD (mlDsaOmega + polyIdx) 256) with
        | none => rw [hs] at h; cases h
        | some rest =>
          rw [hs] at h; cases h
          simp only [List.length_cons, ih _ _ _ hs]

theorem mlDsaHintUnpackSegs_end_mono (y : List Nat) (polyIdx count prevEnd : Nat)
    (res : List (List Nat))
    (h : mlDsaHintUnpackSegs y polyIdx count prevEnd = some res) :
    ∀ k, k < count →
      let endK := y.getD (mlDsaOmega + polyIdx + k) 256
      prevEnd ≤ endK ∧ endK ≤ mlDsaOmega := by
  induction count generalizing polyIdx prevEnd res with
  | zero => intro k hk; omega
  | succ c ih =>
    unfold mlDsaHintUnpackSegs at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hBad
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hBad
      split at h
      · cases h
      · cases hs : mlDsaHintUnpackSegs y (polyIdx + 1) c (y.getD (mlDsaOmega + polyIdx) 256) with
        | none => rw [hs] at h; cases h
        | some rest =>
          rw [hs] at h; cases h
          intro k hk
          cases k with
          | zero =>
            simp only [Nat.add_zero]
            exact hBad
          | succ k' =>
            have hIdx : mlDsaOmega + polyIdx + (k' + 1) = mlDsaOmega + (polyIdx + 1) + k' := by omega
            have hRec := ih (polyIdx + 1) (y.getD (mlDsaOmega + polyIdx) 256) rest hs k' (by omega)
            rw [hIdx]
            exact ⟨Nat.le_trans hBad.1 hRec.1, hRec.2⟩

theorem mlDsaHintBitUnpack_accept_len_eq_k (y : List Nat) (h : List (List Nat))
    (hOk : mlDsaHintBitUnpack y = some h) :
    h.length = mlDsaK := by
  unfold mlDsaHintBitUnpack at hOk
  dsimp only at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · exact mlDsaHintUnpackSegs_length y 0 mlDsaK 0 h hOk

theorem mlDsaHintBitUnpack_rejects_count_gt_omega (y : List Nat)
    (hgt : y.getD (mlDsaOmega + mlDsaK - 1) 256 > mlDsaOmega) :
    mlDsaHintBitUnpack y = none := by
  cases h : mlDsaHintBitUnpack y with
  | none => rfl
  | some res =>
    unfold mlDsaHintBitUnpack at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hBounds := mlDsaHintUnpackSegs_end_mono y 0 mlDsaK 0 res h (mlDsaK - 1) (by decide)
        have hIdx : mlDsaOmega + 0 + (mlDsaK - 1) = mlDsaOmega + mlDsaK - 1 := by decide
        rw [hIdx] at hBounds
        omega

theorem mlDsaHintBitUnpack_rejects_decreasing_end (y : List Nat) (i : Nat)
    (hi1 : 1 ≤ i) (hi2 : i < mlDsaK)
    (hDec : y.getD (mlDsaOmega + i) 256 < y.getD (mlDsaOmega + (i - 1)) 256) :
    mlDsaHintBitUnpack y = none := by
  cases h : mlDsaHintBitUnpack y with
  | none => rfl
  | some res =>
    unfold mlDsaHintBitUnpack at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hRec : ∀ (polyIdx count prevEnd : Nat) (r : List (List Nat)),
            mlDsaHintUnpackSegs y polyIdx count prevEnd = some r →
            ∀ j, polyIdx + 1 ≤ j → j < polyIdx + count →
              y.getD (mlDsaOmega + (j - 1)) 256 ≤ y.getD (mlDsaOmega + j) 256 := by
          intro polyIdx count
          induction count generalizing polyIdx with
          | zero => intro _ _ _ j hj1 hj2; omega
          | succ c ih =>
            intro prevEnd r hu j hj1 hj2
            unfold mlDsaHintUnpackSegs at hu
            dsimp only at hu
            split at hu
            · cases hu
            · split at hu
              · cases hu
              · cases hs : mlDsaHintUnpackSegs y (polyIdx + 1) c (y.getD (mlDsaOmega + polyIdx) 256) with
                | none => rw [hs] at hu; cases hu
                | some rest =>
                  rw [hs] at hu; cases hu
                  by_cases hEq : j = polyIdx + 1
                  · subst hEq
                    have hB := mlDsaHintUnpackSegs_end_mono y (polyIdx + 1) c
                      (y.getD (mlDsaOmega + polyIdx) 256) rest hs 0 (by omega)
                    simp only [Nat.add_zero, Nat.add_sub_cancel] at hB ⊢
                    exact hB.1
                  · exact ih (polyIdx + 1) _ rest hs j (by omega) (by omega)
        have hMono := hRec 0 mlDsaK 0 res h i (by omega) (by omega)
        omega

theorem mlDsaHintBitUnpack_rejects_nonzero_pad (y : List Nat)
    (hNz : mlDsaHintCheckPadding y (y.getD (mlDsaOmega + mlDsaK - 1) 256) = false) :
    mlDsaHintBitUnpack y = none := by
  unfold mlDsaHintBitUnpack
  dsimp only
  split
  · rfl
  · rw [hNz]; rfl

theorem mlDsaHintBitUnpack_rejects_noninc_index (y : List Nat) (i : Nat)
    (hi : i < mlDsaK)
    (hBad :
      let startPtr := if i == 0 then 0 else y.getD (mlDsaOmega + (i - 1)) 256
      let endPtr := y.getD (mlDsaOmega + i) 256
      mlDsaStrictlyInc (mlDsaHintSlice y startPtr endPtr) = false) :
    mlDsaHintBitUnpack y = none := by
  cases h : mlDsaHintBitUnpack y with
  | none => rfl
  | some res =>
    unfold mlDsaHintBitUnpack at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · have hInc : ∀ (polyIdx count prevEnd : Nat) (r : List (List Nat)),
            mlDsaHintUnpackSegs y polyIdx count prevEnd = some r →
            ∀ j, polyIdx ≤ j → j < polyIdx + count →
              mlDsaStrictlyInc (mlDsaHintSlice y
                (if j == polyIdx then prevEnd else y.getD (mlDsaOmega + (j - 1)) 256)
                (y.getD (mlDsaOmega + j) 256)) = true := by
          intro polyIdx count
          induction count generalizing polyIdx with
          | zero => intro _ _ _ j hj1 hj2; omega
          | succ c ih =>
            intro prevEnd r hu j hj1 hj2
            unfold mlDsaHintUnpackSegs at hu
            dsimp only at hu
            split at hu
            · cases hu
            · split at hu
              · cases hu
              · rename_i hSegOk
                have hSegTrue : mlDsaStrictlyInc (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256)) = true := by
                  cases hsc : mlDsaStrictlyInc (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256)) with
                  | true => rfl
                  | false =>
                    rw [hsc] at hSegOk
                    cases hSegOk rfl
                cases hs : mlDsaHintUnpackSegs y (polyIdx + 1) c (y.getD (mlDsaOmega + polyIdx) 256) with
                | none => rw [hs] at hu; cases hu
                | some rest =>
                  rw [hs] at hu; cases hu
                  by_cases hEq : j = polyIdx
                  · subst hEq
                    simpa using hSegTrue
                  · have hRec := ih (polyIdx + 1) _ rest hs j (by omega) (by omega)
                    by_cases hNext : j = polyIdx + 1
                    · subst hNext
                      simpa using hRec
                    · have hF1 : (j == polyIdx + 1) = false := by
                        cases hb : (j == polyIdx + 1) with
                        | false => rfl
                        | true => exact False.elim (hNext (eq_of_beq hb))
                      have hF2 : (j == polyIdx) = false := by
                        cases hb : (j == polyIdx) with
                        | false => rfl
                        | true => exact False.elim (hEq (eq_of_beq hb))
                      rw [hF1] at hRec
                      rw [hF2]
                      exact hRec
        have hTrue := hInc 0 mlDsaK 0 res h i (by omega) (by omega)
        dsimp only at hBad
        simp only [hTrue] at hBad
        cases hBad

theorem mlDsaHintUnpackSegs_flatten_length (y : List Nat) (polyIdx count prevEnd : Nat)
    (res : List (List Nat)) (hLen : y.length = mlDsaOmega + mlDsaK)
    (h : mlDsaHintUnpackSegs y polyIdx count prevEnd = some res) :
    (res.flatten).length + prevEnd =
      if count == 0 then prevEnd else y.getD (mlDsaOmega + polyIdx + count - 1) 256 := by
  induction count generalizing polyIdx prevEnd res with
  | zero =>
    unfold mlDsaHintUnpackSegs at h
    cases h; simp
  | succ c ih =>
    unfold mlDsaHintUnpackSegs at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hBad
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hBad
      split at h
      · cases h
      · cases hs : mlDsaHintUnpackSegs y (polyIdx + 1) c (y.getD (mlDsaOmega + polyIdx) 256) with
        | none => rw [hs] at h; cases h
        | some rest =>
          rw [hs] at h; cases h
          have hSegLen : (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256)).length =
              y.getD (mlDsaOmega + polyIdx) 256 - prevEnd := by
            unfold mlDsaHintSlice
            rw [List.length_take, List.length_drop, hLen]
            omega
          have hRest := ih (polyIdx + 1) (y.getD (mlDsaOmega + polyIdx) 256) rest hs
          simp only [List.flatten_cons, List.length_append, hSegLen]
          cases c with
          | zero =>
            simp only [beq_self_eq_true, ↓reduceIte] at hRest
            have hIdx : mlDsaOmega + polyIdx + 1 - 1 = mlDsaOmega + polyIdx := by omega
            have hNz : (0 + 1 == 0) = false := rfl
            rw [hNz]
            simp only [Bool.false_eq_true, ↓reduceIte, hIdx]
            omega
          | succ c' =>
            have hIdx : mlDsaOmega + (polyIdx + 1) + (c' + 1) - 1 =
                        mlDsaOmega + polyIdx + (c' + 1 + 1) - 1 := by omega
            have hNz1 : (c' + 1 == 0) = false := rfl
            have hNz2 : (c' + 1 + 1 == 0) = false := rfl
            rw [hNz1] at hRest
            rw [hNz2]
            simp only [Bool.false_eq_true, ↓reduceIte] at hRest ⊢
            rw [hIdx] at hRest
            omega

theorem mlDsaHintBitUnpack_accept_total_le_omega (y : List Nat) (h : List (List Nat))
    (hOk : mlDsaHintBitUnpack y = some h) :
    h.flatten.length ≤ mlDsaOmega := by
  unfold mlDsaHintBitUnpack mlDsaHintBytesValid at hOk
  dsimp only at hOk
  split at hOk
  · cases hOk
  · rename_i hBytes
    have hLen : y.length = mlDsaOmega + mlDsaK := by
      cases hl : (y.length == mlDsaOmega + mlDsaK) with
      | true => exact eq_of_beq hl
      | false => simp [hl] at hBytes
    split at hOk
    · cases hOk
    · have hF := mlDsaHintUnpackSegs_flatten_length y 0 mlDsaK 0 h hLen hOk
      have hB := mlDsaHintUnpackSegs_end_mono y 0 mlDsaK 0 h hOk (mlDsaK - 1) (by decide)
      have hIdx1 : mlDsaOmega + 0 + mlDsaK - 1 = mlDsaOmega + mlDsaK - 1 := by decide
      have hIdx2 : mlDsaOmega + 0 + (mlDsaK - 1) = mlDsaOmega + mlDsaK - 1 := by decide
      rw [hIdx2] at hB
      have hNz : (mlDsaK == 0) = false := rfl
      rw [hNz] at hF
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hF
      omega

theorem mlDsaHintUnpackSegs_reconstruct_elem (y : List Nat) (polyIdx count prevEnd : Nat)
    (res : List (List Nat)) (hLen : y.length = mlDsaOmega + mlDsaK)
    (h : mlDsaHintUnpackSegs y polyIdx count prevEnd = some res) :
    let finalEnd := if count == 0 then prevEnd else y.getD (mlDsaOmega + polyIdx + count - 1) 256
    (∀ j, prevEnd ≤ j → j < finalEnd →
      y.getD j 0 = res.flatten.getD (j - prevEnd) 0) ∧
    (∀ i, i < count →
      y.getD (mlDsaOmega + polyIdx + i) 256 =
        prevEnd + ((res.take (i + 1)).flatten).length) := by
  induction count generalizing polyIdx prevEnd res with
  | zero =>
    unfold mlDsaHintUnpackSegs at h
    cases h
    constructor
    · intro j h1 h2; simp at h2; omega
    · intro i hi; omega
  | succ c ih =>
    unfold mlDsaHintUnpackSegs at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hBad
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hBad
      split at h
      · cases h
      · cases hs : mlDsaHintUnpackSegs y (polyIdx + 1) c (y.getD (mlDsaOmega + polyIdx) 256) with
        | none => rw [hs] at h; cases h
        | some rest =>
          rw [hs] at h; cases h
          have hSegLen : (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256)).length =
              y.getD (mlDsaOmega + polyIdx) 256 - prevEnd := by
            unfold mlDsaHintSlice
            rw [List.length_take, List.length_drop, hLen]
            omega
          have hRec := ih (polyIdx + 1) (y.getD (mlDsaOmega + polyIdx) 256) rest hs
          constructor
          · intro j hj1 hj2
            simp only [List.flatten_cons]
            by_cases hInSeg : j < y.getD (mlDsaOmega + polyIdx) 256
            · have hIdx : j - prevEnd < (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256)).length := by omega
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hIdx]
              have hDropTake : (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256))[j - prevEnd]'hIdx = y[j]'(by omega) := by
                simp only [mlDsaHintSlice, List.getElem_take, List.getElem_drop]
                congr 1; omega
              rw [List.getElem?_eq_getElem hIdx, List.getElem?_eq_getElem (by omega), hDropTake]
            · have hGe : (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256)).length ≤ j - prevEnd := by omega
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right hGe, ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
              have hSub : j - prevEnd - (mlDsaHintSlice y prevEnd (y.getD (mlDsaOmega + polyIdx) 256)).length =
                  j - y.getD (mlDsaOmega + polyIdx) 256 := by omega
              rw [hSub]
              cases c with
              | zero =>
                have hEndEq : (if (0 + 1 == 0) then prevEnd else y.getD (mlDsaOmega + polyIdx + (0 + 1) - 1) 256) =
                    y.getD (mlDsaOmega + polyIdx) 256 := by
                  simp
                rw [hEndEq] at hj2
                omega
              | succ c' =>
                have hEndEq : (if ((c' + 1) == 0) then y.getD (mlDsaOmega + polyIdx) 256 else y.getD (mlDsaOmega + (polyIdx + 1) + (c' + 1) - 1) 256) =
                              (if ((c' + 1 + 1) == 0) then prevEnd else y.getD (mlDsaOmega + polyIdx + (c' + 1 + 1) - 1) 256) := by
                  have hNz1 : (c' + 1 == 0) = false := rfl
                  have hNz2 : (c' + 1 + 1 == 0) = false := rfl
                  rw [hNz1, hNz2]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  congr 1; omega
                exact hRec.1 j (by omega) (by rw [hEndEq]; exact hj2)
          · intro i hi
            cases i with
            | zero =>
              simp only [Nat.add_zero, List.take_succ_cons, List.take_zero, List.flatten_cons,
                         List.flatten_nil, List.append_nil]
              omega
            | succ i' =>
              have hR2 := hRec.2 i' (by omega)
              have hIdx : mlDsaOmega + polyIdx + (i' + 1) = mlDsaOmega + (polyIdx + 1) + i' := by omega
              rw [hIdx, hR2]
              simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
              omega

theorem mlDsaHintBitUnpack_injective (y1 y2 : List Nat) (h : List (List Nat))
    (h1 : mlDsaHintBitUnpack y1 = some h)
    (h2 : mlDsaHintBitUnpack y2 = some h) :
    y1 = y2 := by
  have hInfo : ∀ (y : List Nat), mlDsaHintBitUnpack y = some h →
      y.length = mlDsaOmega + mlDsaK ∧
      mlDsaHintUnpackSegs y 0 mlDsaK 0 = some h ∧
      mlDsaHintCheckPadding y (y.getD (mlDsaOmega + mlDsaK - 1) 256) = true := by
    intro y hy
    unfold mlDsaHintBitUnpack mlDsaHintBytesValid at hy
    dsimp only at hy
    split at hy
    · cases hy
    · rename_i hBytes
      have hLen : y.length = mlDsaOmega + mlDsaK := by
        cases hl : (y.length == mlDsaOmega + mlDsaK) with
        | true => exact eq_of_beq hl
        | false => simp [hl] at hBytes
      split at hy
      · cases hy
      · rename_i hPad
        have hPadTrue : mlDsaHintCheckPadding y (y.getD (mlDsaOmega + mlDsaK - 1) 256) = true := by
          cases hp : mlDsaHintCheckPadding y (y.getD (mlDsaOmega + mlDsaK - 1) 256) with
          | true => rfl
          | false =>
            rw [hp] at hPad
            cases hPad rfl
        exact ⟨hLen, hy, hPadTrue⟩
  have i1 := hInfo y1 h1
  have i2 := hInfo y2 h2
  have r1 := mlDsaHintUnpackSegs_reconstruct_elem y1 0 mlDsaK 0 h i1.1 i1.2.1
  have r2 := mlDsaHintUnpackSegs_reconstruct_elem y2 0 mlDsaK 0 h i2.1 i2.2.1
  have f1 := mlDsaHintUnpackSegs_flatten_length y1 0 mlDsaK 0 h i1.1 i1.2.1
  have f2 := mlDsaHintUnpackSegs_flatten_length y2 0 mlDsaK 0 h i2.1 i2.2.1
  have hNzK : (mlDsaK == 0) = false := rfl
  rw [hNzK] at f1 f2 r1 r2
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at f1 f2 r1 r2
  have hTot1 : y1.getD (mlDsaOmega + mlDsaK - 1) 256 = h.flatten.length := f1.symm
  have hTot2 : y2.getD (mlDsaOmega + mlDsaK - 1) 256 = h.flatten.length := f2.symm
  have hTotLe : h.flatten.length ≤ mlDsaOmega := mlDsaHintBitUnpack_accept_total_le_omega y1 h h1
  have hPadZero : ∀ (y : List Nat) (len : Nat), y.length = mlDsaOmega + mlDsaK →
      mlDsaHintCheckPadding y len = true → len ≤ mlDsaOmega →
      ∀ j, len ≤ j → j < mlDsaOmega → y.getD j 0 = 0 := by
    intro y len hyl hp hle j hj1 hj2
    unfold mlDsaHintCheckPadding mlDsaHintSlice at hp
    simp only [List.all_eq_true, beq_iff_eq] at hp
    have hMem : y[j]'(by omega) ∈ (y.drop len).take (mlDsaOmega - len) := by
      have hIdx : j - len < ((y.drop len).take (mlDsaOmega - len)).length := by
        rw [List.length_take, List.length_drop, hyl]; omega
      have hEq : ((y.drop len).take (mlDsaOmega - len))[j - len]'hIdx = y[j]'(by omega) := by
        simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← hEq]
      exact List.getElem_mem hIdx
    have hZ := hp (y[j]'(by omega)) hMem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hZ
  apply List.ext_getElem (by omega)
  intro j hj1 hj2
  have hGetEq : y1.getD j 0 = y2.getD j 0 := by
    by_cases hInData : j < h.flatten.length
    · have g1 := r1.1 j (Nat.zero_le j) (by rw [hTot1]; exact hInData)
      have g2 := r2.1 j (Nat.zero_le j) (by rw [hTot2]; exact hInData)
      simp only [Nat.sub_zero] at g1 g2
      rw [g1, g2]
    · by_cases hInPad : j < mlDsaOmega
      · have z1 := hPadZero y1 _ i1.1 i1.2.2 (by omega) j (by omega) hInPad
        have z2 := hPadZero y2 _ i2.1 i2.2.2 (by omega) j (by omega) hInPad
        rw [z1, z2]
      · have hIdx : j - mlDsaOmega < mlDsaK := by omega
        have p1 := r1.2 (j - mlDsaOmega) hIdx
        have p2 := r2.2 (j - mlDsaOmega) hIdx
        have hEqIdx : mlDsaOmega + (j - mlDsaOmega) = j := by omega
        rw [hEqIdx] at p1 p2
        have hB1 : y1.getD j 256 = y1.getD j 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]; rfl
        have hB2 : y2.getD j 256 = y2.getD j 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]; rfl
        rw [← hB1, ← hB2, p1, p2]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hGetEq
  exact hGetEq

def mlDsaPurePrefix (ctx msg : List Nat) : Option (List Nat) :=
  if ctx.length > 255 then
    none
  else
    some (0 :: ctx.length :: (ctx ++ msg))

def mlDsaPreHashPrefix (ctx oid ph : List Nat) : Option (List Nat) :=
  if ctx.length > 255 then
    none
  else
    some (1 :: ctx.length :: (ctx ++ oid ++ ph))

theorem mlDsaPurePrefix_rejects_long_ctx (ctx msg : List Nat) (hLong : ctx.length > 255) :
    mlDsaPurePrefix ctx msg = none := by
  unfold mlDsaPurePrefix
  simp [hLong]

theorem mlDsaPurePrefix_accepts_valid_ctx (ctx msg : List Nat) (hOk : ctx.length ≤ 255) :
    mlDsaPurePrefix ctx msg = some (0 :: ctx.length :: (ctx ++ msg)) := by
  unfold mlDsaPurePrefix
  have hNot : ¬ (ctx.length > 255) := by omega
  simp [hNot]

theorem mlDsaPurePrefix_injective (ctx1 msg1 ctx2 msg2 out : List Nat)
    (h1 : mlDsaPurePrefix ctx1 msg1 = some out)
    (h2 : mlDsaPurePrefix ctx2 msg2 = some out) :
    ctx1 = ctx2 ∧ msg1 = msg2 := by
  unfold mlDsaPurePrefix at h1 h2
  split at h1
  · cases h1
  · split at h2
    · cases h2
    · cases h1
      injection h2 with hList
      injection hList with _ hTail
      injection hTail with hLenEq hAppEq
      have hCtx : ctx1 = ctx2 := by
        have ht1 := congrArg (List.take ctx1.length) hAppEq
        rw [List.take_left] at ht1
        rw [← hLenEq, List.take_left] at ht1
        exact ht1.symm
      subst hCtx
      exact ⟨rfl, (List.append_cancel_left hAppEq).symm⟩

theorem mlDsaPurePrefix_domain_sep_prehash (ctx1 msg ctx2 oid ph out : List Nat)
    (h1 : mlDsaPurePrefix ctx1 msg = some out) :
    mlDsaPreHashPrefix ctx2 oid ph ≠ some out := by
  unfold mlDsaPurePrefix at h1
  unfold mlDsaPreHashPrefix
  split at h1
  · cases h1
  · cases h1
    split
    · intro h; cases h
    · intro h; cases h

structure LmsHash384 (Digest : Type) where
  digestBytes : Nat
  hashStep : Digest → Digest
  hashNode : Digest → Digest → Digest
  hashLeaf : Nat → Digest → Digest
  nodeInjective : ∀ a b c d, hashNode a b = hashNode c d → a = c ∧ b = d
  leafInjective : ∀ q a b, hashLeaf q a = hashLeaf q b → a = b

def lmsDigestBytes : Nat := 48

def lmsAcceptsDigestLen (m : Nat) : Bool := m == lmsDigestBytes

theorem lmsAcceptsDigestLen_48 : lmsAcceptsDigestLen 48 = true := rfl

theorem lmsRejectsNon48DigestLen (m : Nat) (hm : m ≠ 48) : lmsAcceptsDigestLen m = false := by
  unfold lmsAcceptsDigestLen lmsDigestBytes
  cases h : (m == 48) with
  | false => rfl
  | true => exact False.elim (hm (eq_of_beq h))

structure LmsOtsParams where
  w : Nat
  u : Nat
  v : Nat
  ls : Nat
  p : Nat
  deriving DecidableEq

def lmsSha384W1 : LmsOtsParams := ⟨1, 384, 9, 7, 393⟩
def lmsSha384W2 : LmsOtsParams := ⟨2, 192, 5, 6, 197⟩
def lmsSha384W4 : LmsOtsParams := ⟨4, 96, 3, 4, 99⟩
def lmsSha384W8 : LmsOtsParams := ⟨8, 48, 2, 0, 50⟩

theorem lmsSha384_w1_params :
    lmsSha384W1.u * lmsSha384W1.w = 384 ∧
    lmsSha384W1.u + lmsSha384W1.v = lmsSha384W1.p ∧
    lmsSha384W1.u * (2 ^ lmsSha384W1.w - 1) < 2 ^ (lmsSha384W1.v * lmsSha384W1.w) := by decide

theorem lmsSha384_w2_params :
    lmsSha384W2.u * lmsSha384W2.w = 384 ∧
    lmsSha384W2.u + lmsSha384W2.v = lmsSha384W2.p ∧
    lmsSha384W2.u * (2 ^ lmsSha384W2.w - 1) < 2 ^ (lmsSha384W2.v * lmsSha384W2.w) := by decide

theorem lmsSha384_w4_params :
    lmsSha384W4.u * lmsSha384W4.w = 384 ∧
    lmsSha384W4.u + lmsSha384W4.v = lmsSha384W4.p ∧
    lmsSha384W4.u * (2 ^ lmsSha384W4.w - 1) < 2 ^ (lmsSha384W4.v * lmsSha384W4.w) := by decide

theorem lmsSha384_w8_params :
    lmsSha384W8.u * lmsSha384W8.w = 384 ∧
    lmsSha384W8.u + lmsSha384W8.v = lmsSha384W8.p ∧
    lmsSha384W8.u * (2 ^ lmsSha384W8.w - 1) < 2 ^ (lmsSha384W8.v * lmsSha384W8.w) := by decide

def lmsChecksum (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (2 ^ w - 1 - x) + lmsChecksum w xs

theorem lmsChecksum_strict_anti (w : Nat) (d1 d2 : List Nat)
    (hLen : d1.length = d2.length)
    (hB1 : ∀ x ∈ d1, x < 2 ^ w)
    (hB2 : ∀ x ∈ d2, x < 2 ^ w)
    (hLe : ∀ i (h1 : i < d1.length) (h2 : i < d2.length), d1[i]'h1 ≤ d2[i]'h2)
    (hNe : d1 ≠ d2) :
    lmsChecksum w d2 < lmsChecksum w d1 := by
  induction d1 generalizing d2 with
  | nil =>
    cases d2 with
    | nil => exact False.elim (hNe rfl)
    | cons _ _ => cases hLen
  | cons a as ih =>
    cases d2 with
    | nil => cases hLen
    | cons b bs =>
      have hTailLen : as.length = bs.length := Nat.succ.inj hLen
      have ha : a < 2 ^ w := hB1 a List.mem_cons_self
      have hb : b < 2 ^ w := hB2 b List.mem_cons_self
      have hHeadLe : a ≤ b := hLe 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hTailLe : ∀ i (h1 : i < as.length) (h2 : i < bs.length), as[i]'h1 ≤ bs[i]'h2 :=
        fun i h1 h2 => hLe (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simp only [lmsChecksum]
      by_cases hHeadEq : a = b
      · subst hHeadEq
        have hTailNe : as ≠ bs := fun heq => hNe (congrArg (List.cons a) heq)
        have hRec := ih bs hTailLen
          (fun x hx => hB1 x (List.mem_cons_of_mem a hx))
          (fun x hx => hB2 x (List.mem_cons_of_mem a hx))
          hTailLe hTailNe
        omega
      · have hTailSumLe : ∀ (l1 l2 : List Nat), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 ≤ l2[i]'h2) →
            lmsChecksum w l2 ≤ lmsChecksum w l1 := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 with | nil => exact Nat.le_refl 0 | cons _ _ => cases hl
          | cons x xs ih2 =>
            intro l2 hl hle
            cases l2 with
            | nil => cases hl
            | cons y ys =>
              simp only [lmsChecksum]
              have hxy : x ≤ y := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              have hxs := ih2 ys (Nat.succ.inj hl) (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
              omega
        have hSum := hTailSumLe as bs hTailLen hTailLe
        omega

def lmsToBaseW (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | v + 1, c => (c % 2 ^ w) :: lmsToBaseW w v (c / 2 ^ w)

def lmsFromBaseW (w : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + 2 ^ w * lmsFromBaseW w ds

theorem lmsToBaseW_length (w v c : Nat) : (lmsToBaseW w v c).length = v := by
  induction v generalizing c with
  | zero => rfl
  | succ v ih => simp only [lmsToBaseW, List.length_cons, ih]

theorem lmsToBaseW_roundtrip (w v c : Nat) (hLt : c < (2 ^ w) ^ v) :
    lmsFromBaseW w (lmsToBaseW w v c) = c := by
  induction v generalizing c with
  | zero => simp only [Nat.pow_zero] at hLt; simp only [lmsToBaseW, lmsFromBaseW]; omega
  | succ v ih =>
    have hBasePos : 0 < 2 ^ w := Nat.pow_pos (by decide)
    have hDivLt : c / 2 ^ w < (2 ^ w) ^ v := by
      rw [Nat.pow_succ] at hLt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hLt)
    simp only [lmsToBaseW, lmsFromBaseW, ih (c / 2 ^ w) hDivLt]
    rw [Nat.add_comm]
    exact Nat.div_add_mod c (2 ^ w)

theorem lmsFromBaseW_mono (w : Nat) (d1 d2 : List Nat) (hLen : d1.length = d2.length)
    (hLe : ∀ i (h1 : i < d1.length) (h2 : i < d2.length), d1[i]'h1 ≤ d2[i]'h2) :
    lmsFromBaseW w d1 ≤ lmsFromBaseW w d2 := by
  induction d1 generalizing d2 with
  | nil => cases d2 with | nil => exact Nat.le_refl 0 | cons _ _ => cases hLen
  | cons a as ih =>
    cases d2 with
    | nil => cases hLen
    | cons b bs =>
      simp only [lmsFromBaseW]
      have h0 : a ≤ b := hLe 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have ht := ih bs (Nat.succ.inj hLen) (fun i h1 h2 => hLe (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      have hm := Nat.mul_le_mul_left (2 ^ w) ht
      exact Nat.add_le_add h0 hm

theorem lmsToBaseW_has_strict_decrease (w v c1 c2 : Nat)
    (h1 : c1 < (2 ^ w) ^ v) (h2 : c2 < (2 ^ w) ^ v) (hLt : c2 < c1) :
    ∃ k, ∃ (hk1 : k < (lmsToBaseW w v c1).length) (hk2 : k < (lmsToBaseW w v c2).length),
      (lmsToBaseW w v c2)[k]'hk2 < (lmsToBaseW w v c1)[k]'hk1 := by
  by_cases hEx : ∃ k, ∃ (hk1 : k < (lmsToBaseW w v c1).length) (hk2 : k < (lmsToBaseW w v c2).length),
      (lmsToBaseW w v c2)[k]'hk2 < (lmsToBaseW w v c1)[k]'hk1
  · exact hEx
  · exfalso
    have hAllLe : ∀ i (hi1 : i < (lmsToBaseW w v c1).length) (hi2 : i < (lmsToBaseW w v c2).length),
        (lmsToBaseW w v c1)[i]'hi1 ≤ (lmsToBaseW w v c2)[i]'hi2 := by
      intro i hi1 hi2
      cases Nat.lt_or_ge ((lmsToBaseW w v c2)[i]'hi2) ((lmsToBaseW w v c1)[i]'hi1) with
      | inl hlt => exact False.elim (hEx ⟨i, hi1, hi2, hlt⟩)
      | inr hge => exact hge
    have hLen : (lmsToBaseW w v c1).length = (lmsToBaseW w v c2).length := by
      rw [lmsToBaseW_length, lmsToBaseW_length]
    have hMono := lmsFromBaseW_mono w (lmsToBaseW w v c1) (lmsToBaseW w v c2) hLen hAllLe
    rw [lmsToBaseW_roundtrip w v c1 h1, lmsToBaseW_roundtrip w v c2 h2] at hMono
    omega

def lmsFullDigits (w v : Nat) (d : List Nat) : List Nat :=
  d ++ lmsToBaseW w v (lmsChecksum w d)

theorem lmsWinternitz_checksum_monotonicity (w v : Nat) (d1 d2 : List Nat)
    (hLen : d1.length = d2.length)
    (hB1 : ∀ x ∈ d1, x < 2 ^ w)
    (hB2 : ∀ x ∈ d2, x < 2 ^ w)
    (hC1 : lmsChecksum w d1 < (2 ^ w) ^ v)
    (hC2 : lmsChecksum w d2 < (2 ^ w) ^ v)
    (hNe : d1 ≠ d2) :
    ∃ i, ∃ (hi1 : i < (lmsFullDigits w v d1).length) (hi2 : i < (lmsFullDigits w v d2).length),
      (lmsFullDigits w v d2)[i]'hi2 < (lmsFullDigits w v d1)[i]'hi1 := by
  by_cases hMsgDec : ∃ i, ∃ (hi1 : i < d1.length) (hi2 : i < d2.length), d2[i]'hi2 < d1[i]'hi1
  · rcases hMsgDec with ⟨i, hi1, hi2, hlt⟩
    refine ⟨i, ?_, ?_, ?_⟩
    · simp only [lmsFullDigits, List.length_append]; omega
    · simp only [lmsFullDigits, List.length_append]; omega
    · simp only [lmsFullDigits, List.getElem_append_left hi1, List.getElem_append_left hi2]
      exact hlt
  · have hAllLe : ∀ i (hi1 : i < d1.length) (hi2 : i < d2.length), d1[i]'hi1 ≤ d2[i]'hi2 := by
      intro i hi1 hi2
      cases Nat.lt_or_ge (d2[i]'hi2) (d1[i]'hi1) with
      | inl hlt => exact False.elim (hMsgDec ⟨i, hi1, hi2, hlt⟩)
      | inr hge => exact hge
    have hCsLt : lmsChecksum w d2 < lmsChecksum w d1 :=
      lmsChecksum_strict_anti w d1 d2 hLen hB1 hB2 hAllLe hNe
    rcases lmsToBaseW_has_strict_decrease w v (lmsChecksum w d1) (lmsChecksum w d2) hC1 hC2 hCsLt
      with ⟨k, hk1, hk2, hlt⟩
    refine ⟨d1.length + k, ?_, ?_, ?_⟩
    · simp only [lmsFullDigits, List.length_append]; omega
    · simp only [lmsFullDigits, List.length_append]; omega
    · have hGe1 : d1.length ≤ d1.length + k := Nat.le_add_right _ _
      have hGe2 : d2.length ≤ d1.length + k := by omega
      simp only [lmsFullDigits, List.getElem_append_right hGe1, List.getElem_append_right hGe2]
      have hSub1 : d1.length + k - d1.length = k := by omega
      have hSub2 : d1.length + k - d2.length = k := by omega
      simpa only [hSub1, hSub2] using hlt

def lmsHashIter {α : Type} (step : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => lmsHashIter step n (step x)

theorem lmsHashIter_add {α : Type} (step : α → α) (a b : Nat) (x : α) :
    lmsHashIter step (a + b) x = lmsHashIter step b (lmsHashIter step a x) := by
  induction a generalizing x with
  | zero => simp [lmsHashIter]
  | succ a ih =>
    simp only [Nat.succ_add, lmsHashIter]
    exact ih (step x)

theorem lmsWinternitz_chain_forward_eq {α : Type} (step : α → α) (maxD d1 d2 : Nat)
    (y : α) (h12 : d1 ≤ d2) (h2m : d2 ≤ maxD) :
    lmsHashIter step (maxD - d2) (lmsHashIter step (d2 - d1) y) = lmsHashIter step (maxD - d1) y := by
  rw [← lmsHashIter_add]
  congr 1
  omega

inductive LmsMerkleTree (Digest : Type) : Nat → Type where
  | leaf : Digest → LmsMerkleTree Digest 0
  | node : {h : Nat} → LmsMerkleTree Digest h → LmsMerkleTree Digest h → LmsMerkleTree Digest (h + 1)

def lmsTreeRoot {Digest : Type} (hFn : LmsHash384 Digest) : {h : Nat} → LmsMerkleTree Digest h → Digest
  | 0, .leaf d => d
  | _ + 1, .node l r => hFn.hashNode (lmsTreeRoot hFn l) (lmsTreeRoot hFn r)

def lmsTreeLeafAt {Digest : Type} : {h : Nat} → LmsMerkleTree Digest h → Nat → Digest
  | 0, .leaf d, _ => d
  | h + 1, .node l r, idx =>
    if idx < 2 ^ h then lmsTreeLeafAt l idx else lmsTreeLeafAt r (idx - 2 ^ h)

def lmsTreeAuthPath {Digest : Type} (hFn : LmsHash384 Digest) :
    {h : Nat} → LmsMerkleTree Digest h → Nat → List Digest
  | 0, .leaf _, _ => []
  | h + 1, .node l r, idx =>
    if idx < 2 ^ h then
      lmsTreeAuthPath hFn l idx ++ [lmsTreeRoot hFn r]
    else
      lmsTreeAuthPath hFn r (idx - 2 ^ h) ++ [lmsTreeRoot hFn l]

def lmsMerkleComputeRoot {Digest : Type} (hFn : LmsHash384 Digest) :
    (h : Nat) → Nat → List Digest → Digest → Digest
  | 0, _, _, cur => cur
  | h + 1, idx, path, cur =>
    let sib := path.getD h cur
    if idx < 2 ^ h then
      hFn.hashNode (lmsMerkleComputeRoot hFn h idx path cur) sib
    else
      hFn.hashNode sib (lmsMerkleComputeRoot hFn h (idx - 2 ^ h) path cur)

def lmsMerkleVerify {Digest : Type} [DecidableEq Digest] (hFn : LmsHash384 Digest)
    (h : Nat) (expectedRoot : Digest) (idx : Nat) (path : List Digest) (leaf : Digest) : Bool :=
  decide (idx < 2 ^ h) &&
  lmsAcceptsDigestLen hFn.digestBytes &&
  path.length == h &&
  lmsMerkleComputeRoot hFn h idx path leaf == expectedRoot

theorem lmsTreeAuthPath_length {Digest : Type} (hFn : LmsHash384 Digest)
    {h : Nat} (t : LmsMerkleTree Digest h) (idx : Nat) :
    (lmsTreeAuthPath hFn t idx).length = h := by
  induction t generalizing idx with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [lmsTreeAuthPath]
    split <;> simp [ihl, ihr]

theorem lmsMerkleComputeRoot_ignore_extra {Digest : Type} (hFn : LmsHash384 Digest)
    (h : Nat) (idx : Nat) (path extra : List Digest) (cur : Digest) (hLen : h ≤ path.length) :
    lmsMerkleComputeRoot hFn h idx (path ++ extra) cur = lmsMerkleComputeRoot hFn h idx path cur := by
  induction h generalizing idx with
  | zero => rfl
  | succ h ih =>
    simp only [lmsMerkleComputeRoot]
    have hg : (path ++ extra).getD h cur = path.getD h cur := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rw [hg]
    split
    · rw [ih idx (by omega)]
    · rw [ih (idx - 2 ^ h) (by omega)]

theorem lmsMerkleComputeRoot_honest {Digest : Type} (hFn : LmsHash384 Digest)
    {h : Nat} (t : LmsMerkleTree Digest h) (idx : Nat) :
    lmsMerkleComputeRoot hFn h idx (lmsTreeAuthPath hFn t idx) (lmsTreeLeafAt t idx) =
      lmsTreeRoot hFn t := by
  induction t generalizing idx with
  | leaf d => rfl
  | node l r ihl ihr =>
    rename_i h'
    simp only [lmsTreeAuthPath, lmsTreeLeafAt, lmsTreeRoot]
    split
    · rename_i hLeft
      simp only [lmsMerkleComputeRoot, hLeft, ↓reduceIte]
      have hLenL : (lmsTreeAuthPath hFn l idx).length = h' := lmsTreeAuthPath_length hFn l idx
      have hSib : (lmsTreeAuthPath hFn l idx ++ [lmsTreeRoot hFn r]).getD h' (lmsTreeLeafAt l idx) =
          lmsTreeRoot hFn r := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hLenL]
      rw [hSib, lmsMerkleComputeRoot_ignore_extra hFn h' idx _ _ _ (by omega), ihl idx]
    · rename_i hRight
      simp only [lmsMerkleComputeRoot, hRight, ↓reduceIte]
      have hLenR : (lmsTreeAuthPath hFn r (idx - 2 ^ h')).length = h' :=
        lmsTreeAuthPath_length hFn r (idx - 2 ^ h')
      have hSib : (lmsTreeAuthPath hFn r (idx - 2 ^ h') ++ [lmsTreeRoot hFn l]).getD h'
          (lmsTreeLeafAt r (idx - 2 ^ h')) = lmsTreeRoot hFn l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hLenR]
      rw [hSib, lmsMerkleComputeRoot_ignore_extra hFn h' (idx - 2 ^ h') _ _ _ (by omega),
          ihr (idx - 2 ^ h')]

theorem lmsMerkleVerify_honest {Digest : Type} [DecidableEq Digest] (hFn : LmsHash384 Digest)
    {h : Nat} (t : LmsMerkleTree Digest h) (idx : Nat)
    (hIdx : idx < 2 ^ h) (hDig : hFn.digestBytes = lmsDigestBytes) :
    lmsMerkleVerify hFn h (lmsTreeRoot hFn t) idx (lmsTreeAuthPath hFn t idx) (lmsTreeLeafAt t idx) = true := by
  unfold lmsMerkleVerify lmsAcceptsDigestLen
  simp [hIdx, hDig, lmsTreeAuthPath_length hFn t idx, lmsMerkleComputeRoot_honest hFn t idx]

theorem lmsMerkleVerify_rejects_oob_idx {Digest : Type} [DecidableEq Digest] (hFn : LmsHash384 Digest)
    (h : Nat) (expectedRoot : Digest) (idx : Nat) (path : List Digest) (leaf : Digest)
    (hOob : idx ≥ 2 ^ h) :
    lmsMerkleVerify hFn h expectedRoot idx path leaf = false := by
  unfold lmsMerkleVerify
  simp [show ¬(idx < 2 ^ h) by omega]

theorem lmsMerkleVerify_rejects_bad_digest_len {Digest : Type} [DecidableEq Digest] (hFn : LmsHash384 Digest)
    (h : Nat) (expectedRoot : Digest) (idx : Nat) (path : List Digest) (leaf : Digest)
    (hBad : hFn.digestBytes ≠ lmsDigestBytes) :
    lmsMerkleVerify hFn h expectedRoot idx path leaf = false := by
  unfold lmsMerkleVerify lmsAcceptsDigestLen
  have hFalse : (hFn.digestBytes == lmsDigestBytes) = false := by
    cases hd : (hFn.digestBytes == lmsDigestBytes) with
    | false => rfl
    | true => exact False.elim (hBad (eq_of_beq hd))
  simp [hFalse]

theorem lmsMerkleVerify_sound_under_cr {Digest : Type} [DecidableEq Digest] (hFn : LmsHash384 Digest)
    {h : Nat} (t : LmsMerkleTree Digest h) (idx : Nat) (path : List Digest) (leaf : Digest)
    (hOk : lmsMerkleVerify hFn h (lmsTreeRoot hFn t) idx path leaf = true) :
    idx < 2 ^ h ∧ hFn.digestBytes = lmsDigestBytes ∧ leaf = lmsTreeLeafAt t idx := by
  unfold lmsMerkleVerify lmsAcceptsDigestLen at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
  have hRec : ∀ {k : Nat} (tr : LmsMerkleTree Digest k) (i : Nat) (p : List Digest) (lf : Digest),
      lmsMerkleComputeRoot hFn k i p lf = lmsTreeRoot hFn tr → lf = lmsTreeLeafAt tr i := by
    intro k tr
    induction tr with
    | leaf d => intro _ _ _ heq; exact heq
    | node l r ihl ihr =>
      intro i p lf heq
      simp only [lmsMerkleComputeRoot, lmsTreeRoot] at heq
      simp only [lmsTreeLeafAt]
      split at heq
      · rename_i hLeft
        simp only [hLeft, ↓reduceIte]
        exact ihl i p lf (hFn.nodeInjective _ _ _ _ heq).1
      · rename_i hRight
        simp only [hRight, ↓reduceIte]
        exact ihr (i - 2 ^ _) p lf (hFn.nodeInjective _ _ _ _ heq).2
  exact ⟨hOk.1.1.1, hOk.1.1.2, hRec t idx path leaf hOk.2⟩

structure LmsSignerState (Digest : Type) where
  height : Nat
  maxLeaves : Nat
  nextQ : Nat
  exhausted : Bool
  used : Nat → Option Digest

def lmsInitState (Digest : Type) (height : Nat) : LmsSignerState Digest :=
  ⟨height, 2 ^ height, 0, false, fun _ => none⟩

def LmsStateValid {Digest : Type} (st : LmsSignerState Digest) : Prop :=
  st.maxLeaves = 2 ^ st.height ∧
  st.nextQ ≤ st.maxLeaves ∧
  st.exhausted = (st.nextQ == st.maxLeaves) ∧
  (∀ q, (st.used q).isSome ↔ q < st.nextQ)

def lmsSignStep {Digest : Type} (st : LmsSignerState Digest) (fwDigest : Digest) :
    Option (Nat × LmsSignerState Digest) :=
  if st.exhausted || st.nextQ ≥ st.maxLeaves then
    none
  else
    let q := st.nextQ
    let nextQ := q + 1
    let used' := fun i => if i == q then some fwDigest else st.used i
    some (q, ⟨st.height, st.maxLeaves, nextQ, nextQ == st.maxLeaves, used'⟩)

theorem lmsInitState_valid (Digest : Type) (height : Nat) :
    LmsStateValid (lmsInitState Digest height) := by
  refine ⟨rfl, Nat.zero_le _, ?_, ?_⟩
  · have hPos : 0 < 2 ^ height := Nat.pow_pos (by decide)
    have hNe : (0 == 2 ^ height) = false := by
      cases h : (0 == 2 ^ height) with
      | false => rfl
      | true => have := eq_of_beq h; omega
    simp [lmsInitState, hNe]
  · intro q; simp [lmsInitState]

theorem lmsSignStep_rejects_exhausted {Digest : Type} (st : LmsSignerState Digest) (fwDigest : Digest)
    (hEx : st.nextQ ≥ st.maxLeaves) :
    lmsSignStep st fwDigest = none := by
  unfold lmsSignStep
  have ht : decide (st.nextQ ≥ st.maxLeaves) = true := decide_eq_true hEx
  simp [ht]

theorem lmsSignStep_strict_mono {Digest : Type} (st st' : LmsSignerState Digest)
    (q : Nat) (fwDigest : Digest)
    (hOk : lmsSignStep st fwDigest = some (q, st')) :
    q = st.nextQ ∧ st'.nextQ = st.nextQ + 1 ∧ st.nextQ < st'.nextQ ∧ st.nextQ < st.maxLeaves := by
  unfold lmsSignStep at hOk
  split at hOk
  · cases hOk
  · rename_i hCond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hCond
    cases hOk
    exact ⟨rfl, rfl, Nat.lt_succ_self _, by omega⟩

theorem lmsSignStep_preserves_valid {Digest : Type} (st st' : LmsSignerState Digest)
    (q : Nat) (fwDigest : Digest)
    (hValid : LmsStateValid st)
    (hOk : lmsSignStep st fwDigest = some (q, st')) :
    LmsStateValid st' := by
  unfold lmsSignStep at hOk
  split at hOk
  · cases hOk
  · rename_i hCond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hCond
    cases hOk
    refine ⟨hValid.1, by dsimp only; omega, rfl, ?_⟩
    intro i
    by_cases hEq : i = st.nextQ
    · subst hEq; simp
    · have hf : (i == st.nextQ) = false := by
        cases h : (i == st.nextQ) with
        | false => rfl
        | true => exact False.elim (hEq (eq_of_beq h))
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hValid.2.2.2 i]
      omega

theorem lmsSignStep_no_leaf_reuse {Digest : Type} (st st' : LmsSignerState Digest)
    (q prevQ : Nat) (fwDigest : Digest)
    (hOk : lmsSignStep st fwDigest = some (q, st'))
    (hPrev : prevQ < st.nextQ) :
    prevQ ≠ q ∧ st'.used prevQ = st.used prevQ ∧ st'.used q = some fwDigest := by
  unfold lmsSignStep at hOk
  split at hOk
  · cases hOk
  · cases hOk
    have hNe : prevQ ≠ st.nextQ := by omega
    have hf : (prevQ == st.nextQ) = false := by
      cases h : (prevQ == st.nextQ) with
      | false => rfl
      | true => exact False.elim (hNe (eq_of_beq h))
    exact ⟨hNe, by simp [hf], by simp⟩

theorem lmsSignStep_fresh_leaf_unused {Digest : Type} (st st' : LmsSignerState Digest)
    (q : Nat) (fwDigest : Digest)
    (hValid : LmsStateValid st)
    (hOk : lmsSignStep st fwDigest = some (q, st')) :
    st.used q = none := by
  have hQ := (lmsSignStep_strict_mono st st' q fwDigest hOk).1
  subst hQ
  cases hu : st.used st.nextQ with
  | none => rfl
  | some d =>
    have hLt := (hValid.2.2.2 st.nextQ).mp (by simp [hu])
    exact False.elim (Nat.lt_irrefl _ hLt)

theorem lmsSignStep_exhausted_iff {Digest : Type} (st st' : LmsSignerState Digest)
    (q : Nat) (fwDigest : Digest)
    (hOk : lmsSignStep st fwDigest = some (q, st')) :
    st'.exhausted = true ↔ st'.nextQ = st'.maxLeaves := by
  unfold lmsSignStep at hOk
  split at hOk
  · cases hOk
  · cases hOk
    exact beq_iff_eq

theorem lmsSignStep_two_consecutive_distinct {Digest : Type} (st0 st1 st2 : LmsSignerState Digest)
    (q1 q2 : Nat) (img1 img2 : Digest)
    (h1 : lmsSignStep st0 img1 = some (q1, st1))
    (h2 : lmsSignStep st1 img2 = some (q2, st2)) :
    q1 < q2 ∧ q1 ≠ q2 ∧ st2.used q1 = some img1 ∧ st2.used q2 = some img2 := by
  have m1 := lmsSignStep_strict_mono st0 st1 q1 img1 h1
  have m2 := lmsSignStep_strict_mono st1 st2 q2 img2 h2
  have hLt : q1 < q2 := by omega
  have hNe : q1 ≠ q2 := by omega
  unfold lmsSignStep at h1 h2
  split at h1; · cases h1
  split at h2; · cases h2
  cases h1; cases h2
  have hf : (st0.nextQ == st0.nextQ + 1) = false := by
    cases hb : (st0.nextQ == st0.nextQ + 1) with
    | false => rfl
    | true => have := eq_of_beq hb; omega
  exact ⟨hLt, hNe, by simp [hf], by simp⟩

structure KemDecapsScratch where
  ekZeroed : Bool
  hStoredZeroed : Bool
  zZeroed : Bool
  hCalcZeroed : Bool
  mPrimeZeroed : Bool
  krPrimeZeroed : Bool
  kPrimeZeroed : Bool
  rPrimeZeroed : Bool
  kBarZeroed : Bool
  ctPrimeZeroed : Bool
deriving DecidableEq, Repr

def kemDecapsAllSecretsZeroed (sc : KemDecapsScratch) : Prop :=
  sc.ekZeroed = true ∧
  sc.hStoredZeroed = true ∧
  sc.zZeroed = true ∧
  sc.hCalcZeroed = true ∧
  sc.mPrimeZeroed = true ∧
  sc.krPrimeZeroed = true ∧
  sc.kPrimeZeroed = true ∧
  sc.rPrimeZeroed = true ∧
  sc.kBarZeroed = true ∧
  sc.ctPrimeZeroed = true

def kemCtDiffByte (ct ctPrime : List (BitVec 8)) : BitVec 8 :=
  (List.zipWith (fun a b => a ^^^ b) ct ctPrime).foldl (· ||| ·) 0#8

def kemEqMaskFromDiff (diff : BitVec 8) : BitVec 8 :=
  let d32 : BitVec 32 := BitVec.setWidth 32 diff
  let nz : BitVec 32 := (d32 ||| (0#32 - d32)) >>> 31
  BitVec.setWidth 8 ((nz - 1#32) &&& 0xFF#32)

def kemSelectSharedSecret (kPrime kBar : List (BitVec 8)) (eqMask : BitVec 8) : List (BitVec 8) :=
  let neqMask := ~~~eqMask
  List.zipWith (fun kp kb => (kp &&& eqMask) ||| (kb &&& neqMask)) kPrime kBar

def mlKem1024DecapsChecked (hCalcEqHStored kpkeEncOk : Bool)
    (ct ctPrime kPrime kBar : List (BitVec 8)) :
    Bool × List (BitVec 8) × KemDecapsScratch :=
  if !hCalcEqHStored then
    (false, [], {
      ekZeroed := true, hStoredZeroed := true, zZeroed := true, hCalcZeroed := true,
      mPrimeZeroed := true, krPrimeZeroed := true, kPrimeZeroed := true,
      rPrimeZeroed := true, kBarZeroed := true, ctPrimeZeroed := true
    })
  else if !kpkeEncOk then
    (false, [], {
      ekZeroed := true, hStoredZeroed := true, zZeroed := true, hCalcZeroed := true,
      mPrimeZeroed := true, krPrimeZeroed := true, kPrimeZeroed := true,
      rPrimeZeroed := true, kBarZeroed := true, ctPrimeZeroed := true
    })
  else
    let diff := kemCtDiffByte ct ctPrime
    let eqMask := kemEqMaskFromDiff diff
    let ss := kemSelectSharedSecret kPrime kBar eqMask
    (true, ss, {
      ekZeroed := true, hStoredZeroed := true, zZeroed := true, hCalcZeroed := true,
      mPrimeZeroed := true, krPrimeZeroed := true, kPrimeZeroed := true,
      rPrimeZeroed := true, kBarZeroed := true, ctPrimeZeroed := true
    })

theorem kemEqMaskFromDiff_zero :
    kemEqMaskFromDiff 0#8 = 0xFF#8 := by
  decide

theorem kemEqMaskFromDiff_nonzero_eq_zero (diff : BitVec 8) (hne : diff ≠ 0#8) :
    kemEqMaskFromDiff diff = 0#8 := by
  have h : ∀ d : BitVec 8, d ≠ 0#8 → kemEqMaskFromDiff d = 0#8 := by decide
  exact h diff hne

theorem kemCtDiffByte_eq_list_eq (a b : List (BitVec 8)) (hlen : a.length = b.length)
    (hne : a ≠ b) :
    kemCtDiffByte a b ≠ 0#8 := by
  unfold kemCtDiffByte
  have hfold : ∀ (xs : List (BitVec 8)) (acc : BitVec 8),
      (xs.foldl (· ||| ·) acc = 0#8) ↔ (acc = 0#8 ∧ ∀ x ∈ xs, x = 0#8) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      constructor
      · rintro ⟨hor, hall⟩
        have ha : acc = 0#8 := by
          apply BitVec.eq_of_toNat_eq
          have ht := congrArg BitVec.toNat hor
          rw [BitVec.toNat_or] at ht
          have hz0 : (0#8).toNat = 0 := rfl
          have hle : acc.toNat ≤ acc.toNat ||| y.toNat := Nat.left_le_or
          omega
        have hy : y = 0#8 := by
          apply BitVec.eq_of_toNat_eq
          have ht := congrArg BitVec.toNat hor
          rw [BitVec.toNat_or] at ht
          have hz0 : (0#8).toNat = 0 := rfl
          have hle : y.toNat ≤ acc.toNat ||| y.toNat := Nat.right_le_or
          omega
        exact ⟨ha, fun z hz => hz.elim (fun he => he ▸ hy) (hall z)⟩
      · rintro ⟨rfl, hall⟩
        have hy : y = 0#8 := hall y (.inl rfl)
        subst hy
        exact ⟨rfl, fun z hz => hall z (.inr hz)⟩
  intro hz
  have hall := ((hfold (List.zipWith (· ^^^ ·) a b) 0#8).mp hz).2
  have hzw : ∀ (xs ys : List (BitVec 8)), xs.length = ys.length →
      (∀ z ∈ List.zipWith (· ^^^ ·) xs ys, z = 0#8) → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys hlen _
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro ys hlen hall'
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hxy0 : x ^^^ y = 0#8 := hall' (x ^^^ y) (by simp)
        have hxy : x = y := by
          apply BitVec.eq_of_getLsbD_eq
          intro i _
          have hi := congrArg (fun v : BitVec 8 => v.getLsbD i) hxy0
          rw [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
          cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
        have hrest := ih ys hlen (fun _ hz' => hall' _ (by simp [hz']))
        rw [hxy, hrest]
  exact hne (hzw a b hlen hall)

theorem mlKemDecaps_zeroizes_all_secrets_on_all_paths
    (hCalcEqHStored kpkeEncOk : Bool)
    (ct ctPrime kPrime kBar : List (BitVec 8)) :
    kemDecapsAllSecretsZeroed (mlKem1024DecapsChecked hCalcEqHStored kpkeEncOk ct ctPrime kPrime kBar).2.2 := by
  by_cases h1 : hCalcEqHStored <;> by_cases h2 : kpkeEncOk <;>
    simp [mlKem1024DecapsChecked, kemDecapsAllSecretsZeroed, h1, h2]

theorem mlKemDecaps_rejects_bad_ek_hash_and_zeroizes
    (kpkeEncOk : Bool) (ct ctPrime kPrime kBar : List (BitVec 8)) :
    let r := mlKem1024DecapsChecked false kpkeEncOk ct ctPrime kPrime kBar
    r.1 = false ∧ r.2.1 = [] ∧ kemDecapsAllSecretsZeroed r.2.2 := by
  unfold mlKem1024DecapsChecked kemDecapsAllSecretsZeroed
  simp

theorem mlKemDecaps_rejects_reencrypt_failure_and_zeroizes
    (ct ctPrime kPrime kBar : List (BitVec 8)) :
    let r := mlKem1024DecapsChecked true false ct ctPrime kPrime kBar
    r.1 = false ∧ r.2.1 = [] ∧ kemDecapsAllSecretsZeroed r.2.2 := by
  unfold mlKem1024DecapsChecked kemDecapsAllSecretsZeroed
  simp

theorem mlKemDecaps_fo_implicit_reject_returns_kBar
    (ct ctPrime kPrime kBar : List (BitVec 8))
    (hCtLen : ct.length = ctPrime.length)
    (hKeyLen : kPrime.length = kBar.length)
    (hTamper : ct ≠ ctPrime) :
    let r := mlKem1024DecapsChecked true true ct ctPrime kPrime kBar
    r.1 = true ∧ r.2.1 = kBar ∧ kemDecapsAllSecretsZeroed r.2.2 := by
  have hDiff : kemCtDiffByte ct ctPrime ≠ 0#8 := kemCtDiffByte_eq_list_eq ct ctPrime hCtLen hTamper
  have hMask : kemEqMaskFromDiff (kemCtDiffByte ct ctPrime) = 0#8 :=
    kemEqMaskFromDiff_nonzero_eq_zero _ hDiff
  refine ⟨rfl, ?_, by simp [mlKem1024DecapsChecked, kemDecapsAllSecretsZeroed]⟩
  simp only [mlKem1024DecapsChecked, kemSelectSharedSecret, hMask]
  change List.zipWith (fun kp kb => (kp &&& 0#8) ||| (kb &&& ~~~0#8)) kPrime kBar = kBar
  have hSel : ∀ kp kb : BitVec 8, (kp &&& 0#8) ||| (kb &&& ~~~0#8) = kb := by
    intro kp kb
    have hk : ∀ x : BitVec 8, x &&& 0#8 = 0#8 := by decide
    have ho : ∀ x : BitVec 8, x &&& ~~~0#8 = x := by decide
    rw [hk kp, BitVec.zero_or, ho kb]
  induction kPrime generalizing kBar with
  | nil =>
    cases kBar with
    | nil => rfl
    | cons _ _ => simp at hKeyLen
  | cons kp kps ih =>
    cases kBar with
    | nil => simp at hKeyLen
    | cons kb kbs =>
      simp only [List.length_cons, Nat.succ.injEq] at hKeyLen
      rw [List.zipWith_cons_cons, hSel kp kb, ih kbs hKeyLen]

end BraceSec
