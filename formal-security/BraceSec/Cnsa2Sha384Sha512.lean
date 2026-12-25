set_option autoImplicit false

namespace BraceSec

def cnsa2Rotr64 (x : BitVec 64) (n : Nat) : BitVec 64 :=
  BitVec.rotateRight x n

def cnsa2Rotl64 (x : BitVec 64) (n : Nat) : BitVec 64 :=
  BitVec.rotateLeft x n

def shaCh64 (x y z : BitVec 64) : BitVec 64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def shaMaj64 (x y z : BitVec 64) : BitVec 64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def sha512BigSigma0 (x : BitVec 64) : BitVec 64 :=
  cnsa2Rotr64 x 28 ^^^ cnsa2Rotr64 x 34 ^^^ cnsa2Rotr64 x 39

def sha512BigSigma1 (x : BitVec 64) : BitVec 64 :=
  cnsa2Rotr64 x 14 ^^^ cnsa2Rotr64 x 18 ^^^ cnsa2Rotr64 x 41

def sha512SmallSigma0 (x : BitVec 64) : BitVec 64 :=
  cnsa2Rotr64 x 1 ^^^ cnsa2Rotr64 x 8 ^^^ (x >>> 7)

def sha512SmallSigma1 (x : BitVec 64) : BitVec 64 :=
  cnsa2Rotr64 x 19 ^^^ cnsa2Rotr64 x 61 ^^^ (x >>> 6)

theorem cnsa2Rotr64_zero (x : BitVec 64) :
    cnsa2Rotr64 x 0 = x := by
  ext i hi
  simp [cnsa2Rotr64, hi]

theorem cnsa2Rotl64_zero (x : BitVec 64) :
    cnsa2Rotl64 x 0 = x := by
  ext i hi
  simp [cnsa2Rotl64]

theorem cnsa2Rotr64_64 (x : BitVec 64) :
    cnsa2Rotr64 x 64 = x := by
  ext i hi
  simp [cnsa2Rotr64, hi]

theorem cnsa2Rotl64_64 (x : BitVec 64) :
    cnsa2Rotl64 x 64 = x := by
  ext i hi
  simp [cnsa2Rotl64]

theorem cnsa2Rotr64_mod_64 (x : BitVec 64) (n : Nat) :
    cnsa2Rotr64 x (n % 64) = cnsa2Rotr64 x n := by
  ext i hi
  simp [cnsa2Rotr64]

theorem cnsa2Rotl64_mod_64 (x : BitVec 64) (n : Nat) :
    cnsa2Rotl64 x (n % 64) = cnsa2Rotl64 x n := by
  ext i hi
  simp [cnsa2Rotl64]

theorem cnsa2Rotr64_cnsa2Rotl64 (x : BitVec 64) (n : Nat) :
    cnsa2Rotr64 (cnsa2Rotl64 x n) n = x := by
  ext i hi
  simp only [cnsa2Rotr64, cnsa2Rotl64, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  by_cases h1 : i < 64 - n % 64
  · rw [dite_eq_left h1, dite_eq_right (by omega)]
    congr 1; omega
  · rw [dite_eq_right h1, dite_eq_left (by omega)]
    congr 1; omega

theorem cnsa2Rotl64_cnsa2Rotr64 (x : BitVec 64) (n : Nat) :
    cnsa2Rotl64 (cnsa2Rotr64 x n) n = x := by
  ext i hi
  simp only [cnsa2Rotr64, cnsa2Rotl64, BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  by_cases h1 : i < n % 64
  · rw [dite_eq_left h1, dite_eq_right (by omega)]
    congr 1; omega
  · rw [dite_eq_right h1, dite_eq_left (by omega)]
    congr 1; omega

theorem cnsa2Rotr64_add (x : BitVec 64) (m n : Nat) :
    cnsa2Rotr64 (cnsa2Rotr64 x m) n = cnsa2Rotr64 x (m + n) := by
  ext i hi
  simp only [cnsa2Rotr64, BitVec.getElem_rotateRight]
  have hm : m % 64 < 64 := Nat.mod_lt m (by omega)
  have hn : n % 64 < 64 := Nat.mod_lt n (by omega)
  have hmn : (m + n) % 64 = (m % 64 + n % 64) % 64 := Nat.add_mod m n 64
  by_cases h1 : i < 64 - n % 64
  · rw [dite_eq_left h1]
    by_cases h2 : n % 64 + i < 64 - m % 64
    · rw [dite_eq_left h2, dite_eq_left (by omega)]
      congr 1; omega
    · rw [dite_eq_right h2]
      by_cases h3 : i < 64 - (m + n) % 64
      · rw [dite_eq_left h3]; congr 1; omega
      · rw [dite_eq_right h3]; congr 1; omega
  · rw [dite_eq_right h1]
    by_cases h2 : i - (64 - n % 64) < 64 - m % 64
    · rw [dite_eq_left h2]
      by_cases h3 : i < 64 - (m + n) % 64
      · rw [dite_eq_left h3]; congr 1; omega
      · rw [dite_eq_right h3]; congr 1; omega
    · rw [dite_eq_right h2, dite_eq_right (by omega)]
      congr 1; omega

theorem cnsa2Rotl64_add (x : BitVec 64) (m n : Nat) :
    cnsa2Rotl64 (cnsa2Rotl64 x m) n = cnsa2Rotl64 x (m + n) := by
  ext i hi
  simp only [cnsa2Rotl64, BitVec.getElem_rotateLeft]
  have hm : m % 64 < 64 := Nat.mod_lt m (by omega)
  have hn : n % 64 < 64 := Nat.mod_lt n (by omega)
  have hmn : (m + n) % 64 = (m % 64 + n % 64) % 64 := Nat.add_mod m n 64
  by_cases h1 : i < n % 64
  · rw [dite_eq_left h1]
    by_cases h2 : 64 - n % 64 + i < m % 64
    · rw [dite_eq_left h2, dite_eq_left (by omega)]
      congr 1; omega
    · rw [dite_eq_right h2]
      by_cases h3 : i < (m + n) % 64
      · rw [dite_eq_left h3]; congr 1; omega
      · rw [dite_eq_right h3]; congr 1; omega
  · rw [dite_eq_right h1]
    by_cases h2 : i - n % 64 < m % 64
    · rw [dite_eq_left h2]
      by_cases h3 : i < (m + n) % 64
      · rw [dite_eq_left h3]; congr 1; omega
      · rw [dite_eq_right h3]; congr 1; omega
    · rw [dite_eq_right h2, dite_eq_right (by omega)]
      congr 1; omega

theorem cnsa2Rotr64_xor (x y : BitVec 64) (n : Nat) :
    cnsa2Rotr64 (x ^^^ y) n = cnsa2Rotr64 x n ^^^ cnsa2Rotr64 y n := by
  ext i hi
  simp only [cnsa2Rotr64, BitVec.getElem_rotateRight, BitVec.getElem_xor]
  by_cases h : i < 64 - n % 64 <;> simp [h]

theorem cnsa2Rotl64_xor (x y : BitVec 64) (n : Nat) :
    cnsa2Rotl64 (x ^^^ y) n = cnsa2Rotl64 x n ^^^ cnsa2Rotl64 y n := by
  ext i hi
  simp only [cnsa2Rotl64, BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  by_cases h : i < n % 64 <;> simp [h]

theorem cnsa2Rotr64_injective (n : Nat) {x y : BitVec 64}
    (h : cnsa2Rotr64 x n = cnsa2Rotr64 y n) : x = y := by
  have := congrArg (fun v => cnsa2Rotl64 v n) h
  simpa [cnsa2Rotl64_cnsa2Rotr64] using this

theorem cnsa2Rotl64_injective (n : Nat) {x y : BitVec 64}
    (h : cnsa2Rotl64 x n = cnsa2Rotl64 y n) : x = y := by
  have := congrArg (fun v => cnsa2Rotr64 v n) h
  simpa [cnsa2Rotr64_cnsa2Rotl64] using this

theorem shaCh64_eq_mux (x y z : BitVec 64) (i : Nat) (hi : i < 64) :
    (shaCh64 x y z)[i] = if x[i] then y[i] else z[i] := by
  simp only [shaCh64, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem shaCh64_same (x y : BitVec 64) :
    shaCh64 x y y = y := by
  ext i hi
  rw [shaCh64_eq_mux x y y i hi]
  cases x[i] <;> rfl

theorem shaCh64_allOnes (y z : BitVec 64) :
    shaCh64 (BitVec.allOnes 64) y z = y := by
  ext i hi
  rw [shaCh64_eq_mux _ y z i hi, BitVec.getElem_allOnes]
  simp

theorem shaCh64_zero (y z : BitVec 64) :
    shaCh64 0#64 y z = z := by
  ext i hi
  rw [shaCh64_eq_mux _ y z i hi]
  simp

theorem shaMaj64_bit_eq (x y z : BitVec 64) (i : Nat) (hi : i < 64) :
    (shaMaj64 x y z)[i] = ((x[i] && y[i]) || (x[i] && z[i]) || (y[i] && z[i])) := by
  simp only [shaMaj64, BitVec.getElem_xor, BitVec.getElem_and]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem shaMaj64_comm_12 (x y z : BitVec 64) :
    shaMaj64 x y z = shaMaj64 y x z := by
  ext i hi
  rw [shaMaj64_bit_eq x y z i hi, shaMaj64_bit_eq y x z i hi]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem shaMaj64_comm_23 (x y z : BitVec 64) :
    shaMaj64 x y z = shaMaj64 x z y := by
  ext i hi
  rw [shaMaj64_bit_eq x y z i hi, shaMaj64_bit_eq x z y i hi]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem shaMaj64_comm_13 (x y z : BitVec 64) :
    shaMaj64 x y z = shaMaj64 z y x := by
  ext i hi
  rw [shaMaj64_bit_eq x y z i hi, shaMaj64_bit_eq z y x i hi]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

theorem shaMaj64_idem_12 (x z : BitVec 64) :
    shaMaj64 x x z = x := by
  ext i hi
  rw [shaMaj64_bit_eq x x z i hi]
  cases x[i] <;> cases z[i] <;> rfl

theorem shaMaj64_idem_13 (x y : BitVec 64) :
    shaMaj64 x y x = x := by
  ext i hi
  rw [shaMaj64_bit_eq x y x i hi]
  cases x[i] <;> cases y[i] <;> rfl

theorem shaMaj64_idem_23 (x y : BitVec 64) :
    shaMaj64 x y y = y := by
  ext i hi
  rw [shaMaj64_bit_eq x y y i hi]
  cases x[i] <;> cases y[i] <;> rfl

theorem shaMaj64_idem_all (x : BitVec 64) :
    shaMaj64 x x x = x := by
  exact shaMaj64_idem_12 x x

theorem sha512BigSigma0_xor (x y : BitVec 64) :
    sha512BigSigma0 (x ^^^ y) = sha512BigSigma0 x ^^^ sha512BigSigma0 y := by
  ext i hi
  simp only [sha512BigSigma0, cnsa2Rotr64_xor, BitVec.getElem_xor]
  cases (cnsa2Rotr64 x 28)[i] <;> cases (cnsa2Rotr64 y 28)[i] <;>
  cases (cnsa2Rotr64 x 34)[i] <;> cases (cnsa2Rotr64 y 34)[i] <;>
  cases (cnsa2Rotr64 x 39)[i] <;> cases (cnsa2Rotr64 y 39)[i] <;> rfl

theorem sha512BigSigma1_xor (x y : BitVec 64) :
    sha512BigSigma1 (x ^^^ y) = sha512BigSigma1 x ^^^ sha512BigSigma1 y := by
  ext i hi
  simp only [sha512BigSigma1, cnsa2Rotr64_xor, BitVec.getElem_xor]
  cases (cnsa2Rotr64 x 14)[i] <;> cases (cnsa2Rotr64 y 14)[i] <;>
  cases (cnsa2Rotr64 x 18)[i] <;> cases (cnsa2Rotr64 y 18)[i] <;>
  cases (cnsa2Rotr64 x 41)[i] <;> cases (cnsa2Rotr64 y 41)[i] <;> rfl

def sha512Be64ToBytes (w : BitVec 64) : List (BitVec 8) :=
  [ BitVec.ofNat 8 (w.toNat / 0x0100000000000000),
    BitVec.ofNat 8 (w.toNat / 0x0001000000000000),
    BitVec.ofNat 8 (w.toNat / 0x0000010000000000),
    BitVec.ofNat 8 (w.toNat / 0x0000000100000000),
    BitVec.ofNat 8 (w.toNat / 0x0000000001000000),
    BitVec.ofNat 8 (w.toNat / 0x0000000000010000),
    BitVec.ofNat 8 (w.toNat / 0x0000000000000100),
    BitVec.ofNat 8 w.toNat ]

def sha512BytesToBe64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat * 0x0100000000000000 +
     b1.toNat * 0x0001000000000000 +
     b2.toNat * 0x0000010000000000 +
     b3.toNat * 0x0000000100000000 +
     b4.toNat * 0x0000000001000000 +
     b5.toNat * 0x0000000000010000 +
     b6.toNat * 0x0000000000000100 +
     b7.toNat)

def sha512BytesToBe64Opt : List (BitVec 8) → Option (BitVec 64)
  | [b0, b1, b2, b3, b4, b5, b6, b7] => some (sha512BytesToBe64 b0 b1 b2 b3 b4 b5 b6 b7)
  | _ => none

def sha512Be128ToBytes (w : BitVec 128) : List (BitVec 8) :=
  sha512Be64ToBytes (BitVec.ofNat 64 (w.toNat / 0x10000000000000000)) ++
    sha512Be64ToBytes (BitVec.ofNat 64 w.toNat)

def sha512BytesToBe128Opt (bs : List (BitVec 8)) : Option (BitVec 128) :=
  match sha512BytesToBe64Opt (bs.take 8), sha512BytesToBe64Opt (bs.drop 8) with
  | some hi, some lo => some (BitVec.ofNat 128 (hi.toNat * 0x10000000000000000 + lo.toNat))
  | _, _ => none

def sha512NatToBe128Bytes (n : Nat) : List (BitVec 8) :=
  sha512Be128ToBytes (BitVec.ofNat 128 n)

def sha512BytesToNatBe128 (bs : List (BitVec 8)) : Option Nat :=
  match sha512BytesToBe128Opt bs with
  | some w => some w.toNat
  | none => none

theorem sha512Be64ToBytes_length (w : BitVec 64) :
    (sha512Be64ToBytes w).length = 8 := by
  rfl

theorem sha512Be64_roundtrip (w : BitVec 64) :
    sha512BytesToBe64Opt (sha512Be64ToBytes w) = some w := by
  have hw := w.isLt
  simp only [sha512Be64ToBytes, sha512BytesToBe64Opt, sha512BytesToBe64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem sha512Be64_bytes_roundtrip (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    sha512Be64ToBytes (sha512BytesToBe64 b0 b1 b2 b3 b4 b5 b6 b7) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.isLt
  have h1 := b1.isLt
  have h2 := b2.isLt
  have h3 := b3.isLt
  have h4 := b4.isLt
  have h5 := b5.isLt
  have h6 := b6.isLt
  have h7 := b7.isLt
  simp only [sha512Be64ToBytes, sha512BytesToBe64]
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), ?_⟩
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), ?_⟩
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), ?_⟩
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), ?_⟩
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), ?_⟩
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), ?_⟩
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), ?_⟩
  refine (List.cons.injEq ..).mpr ⟨BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega), rfl⟩

theorem sha512Be64ToBytes_injective {w1 w2 : BitVec 64}
    (h : sha512Be64ToBytes w1 = sha512Be64ToBytes w2) : w1 = w2 := by
  have h1 := sha512Be64_roundtrip w1
  have h2 := sha512Be64_roundtrip w2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

theorem sha512Be64_bytes_roundtrip_opt {bs : List (BitVec 8)} {w : BitVec 64}
    (h : sha512BytesToBe64Opt bs = some w) : sha512Be64ToBytes w = bs := by
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    simp only [sha512BytesToBe64Opt] at h
    cases h
    exact sha512Be64_bytes_roundtrip b0 b1 b2 b3 b4 b5 b6 b7
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [sha512BytesToBe64Opt] at h

theorem sha512Be128ToBytes_length (w : BitVec 128) :
    (sha512Be128ToBytes w).length = 16 := by
  simp [sha512Be128ToBytes, sha512Be64ToBytes_length]

theorem sha512Be128_roundtrip (w : BitVec 128) :
    sha512BytesToBe128Opt (sha512Be128ToBytes w) = some w := by
  have hw := w.isLt
  have htake : (sha512Be128ToBytes w).take 8 =
      sha512Be64ToBytes (BitVec.ofNat 64 (w.toNat / 0x10000000000000000)) := by
    simp [sha512Be128ToBytes, sha512Be64ToBytes_length]
  have hdrop : (sha512Be128ToBytes w).drop 8 =
      sha512Be64ToBytes (BitVec.ofNat 64 w.toNat) := by
    simp [sha512Be128ToBytes, sha512Be64ToBytes_length]
  rw [sha512BytesToBe128Opt, htake, hdrop, sha512Be64_roundtrip, sha512Be64_roundtrip]
  dsimp only
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem sha512Be128_bytes_roundtrip {bs : List (BitVec 8)} {w : BitVec 128}
    (h : sha512BytesToBe128Opt bs = some w) : sha512Be128ToBytes w = bs := by
  simp only [sha512BytesToBe128Opt] at h
  cases hhi : sha512BytesToBe64Opt (bs.take 8) with
  | none => simp [hhi] at h
  | some hi =>
    cases hlo : sha512BytesToBe64Opt (bs.drop 8) with
    | none => simp [hhi, hlo] at h
    | some lo =>
      simp only [hhi, hlo, Option.some.injEq] at h
      subst h
      have hhiL := hi.isLt
      have hloL := lo.isLt
      have h1 : BitVec.ofNat 64
          ((BitVec.ofNat 128 (hi.toNat * 0x10000000000000000 + lo.toNat)).toNat /
            0x10000000000000000) = hi := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        omega
      have h2 : BitVec.ofNat 64
          (BitVec.ofNat 128 (hi.toNat * 0x10000000000000000 + lo.toNat)).toNat = lo := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        omega
      rw [sha512Be128ToBytes, h1, h2,
          sha512Be64_bytes_roundtrip_opt hhi,
          sha512Be64_bytes_roundtrip_opt hlo,
          List.take_append_drop]

theorem sha512Be128ToBytes_injective {w1 w2 : BitVec 128}
    (h : sha512Be128ToBytes w1 = sha512Be128ToBytes w2) : w1 = w2 := by
  have h1 := sha512Be128_roundtrip w1
  have h2 := sha512Be128_roundtrip w2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

theorem sha512NatToBe128Bytes_length (n : Nat) :
    (sha512NatToBe128Bytes n).length = 16 := by
  exact sha512Be128ToBytes_length (BitVec.ofNat 128 n)

theorem sha512NatToBe128_roundtrip (n : Nat) (hn : n < 2^128) :
    sha512BytesToNatBe128 (sha512NatToBe128Bytes n) = some n := by
  simp only [sha512BytesToNatBe128, sha512NatToBe128Bytes, sha512Be128_roundtrip]
  congr 1
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

theorem sha512NatToBe128Bytes_injective {n1 n2 : Nat}
    (h1 : n1 < 2^128) (h2 : n2 < 2^128)
    (heq : sha512NatToBe128Bytes n1 = sha512NatToBe128Bytes n2) : n1 = n2 := by
  have hr1 := sha512NatToBe128_roundtrip n1 h1
  have hr2 := sha512NatToBe128_roundtrip n2 h2
  rw [heq, hr2] at hr1
  exact Option.some.inj hr1.symm

structure Sha512State where
  h0 : BitVec 64
  h1 : BitVec 64
  h2 : BitVec 64
  h3 : BitVec 64
  h4 : BitVec 64
  h5 : BitVec 64
  h6 : BitVec 64
  h7 : BitVec 64
  deriving DecidableEq, Repr

structure Sha512StateN where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  h6 : Nat
  h7 : Nat
  deriving DecidableEq, Repr

structure Sha512W16N where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  w8 : Nat
  w9 : Nat
  w10 : Nat
  w11 : Nat
  w12 : Nat
  w13 : Nat
  w14 : Nat
  w15 : Nat
  deriving DecidableEq, Repr

def sha512Mask64 : Nat := 0xffffffffffffffff
def sha512Pow64 : Nat := 0x10000000000000000

def sha512BlockSize : Nat := 128
def sha384DigestLen : Nat := 48
def sha512DigestLen : Nat := 64

def sha384Iv : List (BitVec 64) :=
  [ 0xcbbb9d5dc1059ed8#64, 0x629a292a367cd507#64, 0x9159015a3070dd17#64, 0x152fecd8f70e5939#64,
    0x67332667ffc00b31#64, 0x8eb44a8768581511#64, 0xdb0c2e0d64f98fa7#64, 0x47b5481dbefa4fa4#64 ]

def sha512Iv : List (BitVec 64) :=
  [ 0x6a09e667f3bcc908#64, 0xbb67ae8584caa73b#64, 0x3c6ef372fe94f82b#64, 0xa54ff53a5f1d36f1#64,
    0x510e527fade682d1#64, 0x9b05688c2b3e6c1f#64, 0x1f83d9abfb41bd6b#64, 0x5be0cd19137e2179#64 ]

def sha384InitState : Sha512State :=
  { h0 := 0xcbbb9d5dc1059ed8#64, h1 := 0x629a292a367cd507#64
    h2 := 0x9159015a3070dd17#64, h3 := 0x152fecd8f70e5939#64
    h4 := 0x67332667ffc00b31#64, h5 := 0x8eb44a8768581511#64
    h6 := 0xdb0c2e0d64f98fa7#64, h7 := 0x47b5481dbefa4fa4#64 }

def sha512InitState : Sha512State :=
  { h0 := 0x6a09e667f3bcc908#64, h1 := 0xbb67ae8584caa73b#64
    h2 := 0x3c6ef372fe94f82b#64, h3 := 0xa54ff53a5f1d36f1#64
    h4 := 0x510e527fade682d1#64, h5 := 0x9b05688c2b3e6c1f#64
    h6 := 0x1f83d9abfb41bd6b#64, h7 := 0x5be0cd19137e2179#64 }

def sha384InitStateN : Sha512StateN :=
  { h0 := 0xcbbb9d5dc1059ed8, h1 := 0x629a292a367cd507
    h2 := 0x9159015a3070dd17, h3 := 0x152fecd8f70e5939
    h4 := 0x67332667ffc00b31, h5 := 0x8eb44a8768581511
    h6 := 0xdb0c2e0d64f98fa7, h7 := 0x47b5481dbefa4fa4 }

def sha512InitStateN : Sha512StateN :=
  { h0 := 0x6a09e667f3bcc908, h1 := 0xbb67ae8584caa73b
    h2 := 0x3c6ef372fe94f82b, h3 := 0xa54ff53a5f1d36f1
    h4 := 0x510e527fade682d1, h5 := 0x9b05688c2b3e6c1f
    h6 := 0x1f83d9abfb41bd6b, h7 := 0x5be0cd19137e2179 }

def sha512KChunk0 : List Nat :=
  [ 0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694 ]

def sha512KChunk1 : List Nat :=
  [ 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70 ]

def sha512KChunk2 : List Nat :=
  [ 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8 ]

def sha512KChunk3 : List Nat :=
  [ 0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b ]

def sha512KChunk4 : List Nat :=
  [ 0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817 ]

def sha512K : List (BitVec 64) :=
  (sha512KChunk0 ++ sha512KChunk1 ++ sha512KChunk2 ++ sha512KChunk3 ++ sha512KChunk4).map
    (BitVec.ofNat 64)

theorem sha384Iv_length : sha384Iv.length = 8 := by rfl

theorem sha512Iv_length : sha512Iv.length = 8 := by rfl

theorem sha512K_length : sha512K.length = 80 := by rfl

theorem sha384Iv_ne_sha512Iv : sha384Iv ≠ sha512Iv := by decide

theorem sha384InitState_ne_sha512InitState : sha384InitState ≠ sha512InitState := by decide

theorem sha384InitState_h0_ne_sha512InitState_h0 :
    sha384InitState.h0 ≠ sha512InitState.h0 := by decide

theorem sha384DigestLen_lt_sha512DigestLen :
    sha384DigestLen < sha512DigestLen := by decide

theorem sha512BlockSize_eq : sha512BlockSize = 128 := by rfl

def sha512Len8 (acc : Nat) : List (BitVec 8) → Nat
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => sha512Len8 (acc + 8) rest
  | bs => acc + bs.length

theorem sha512Len8_eq (acc : Nat) (bs : List (BitVec 8)) :
    sha512Len8 acc bs = acc + bs.length := by
  induction acc, bs using sha512Len8.induct with
  | case1 acc b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    simp only [sha512Len8, List.length_cons]
    rw [ih]
    omega
  | case2 acc bs _ =>
    simp [sha512Len8]

def sha512PadZeroLen (msgLen : Nat) : Nat :=
  (240 - (msgLen + 1) % 128) % 128

def sha512ZeroBytes16 : List (BitVec 8) :=
  [ 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8 ]

def sha512Zeros16Chunks : Nat → List (BitVec 8)
  | 0 => []
  | k + 1 => sha512ZeroBytes16 ++ sha512Zeros16Chunks k

theorem sha512Zeros16Chunks_length (k : Nat) : (sha512Zeros16Chunks k).length = k * 16 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sha512Zeros16Chunks, List.length_append, show sha512ZeroBytes16.length = 16 from rfl, ih]
    omega

def sha512ZerosChunked (n : Nat) : List (BitVec 8) :=
  sha512Zeros16Chunks (n / 16) ++ List.replicate (n % 16) 0x00#8

theorem sha512ZerosChunked_length (n : Nat) : (sha512ZerosChunked n).length = n := by
  simp only [sha512ZerosChunked, List.length_append, sha512Zeros16Chunks_length,
    List.length_replicate]
  omega

def sha512Pad (m : List (BitVec 8)) : List (BitVec 8) :=
  let len := sha512Len8 0 m
  m ++ [0x80#8] ++ sha512ZerosChunked (sha512PadZeroLen len) ++
    sha512NatToBe128Bytes (len * 8)

theorem sha512Pad_eq_expanded (m : List (BitVec 8)) :
    sha512Pad m =
      m ++ [0x80#8] ++ sha512ZerosChunked (sha512PadZeroLen m.length) ++
        sha512NatToBe128Bytes (m.length * 8) := by
  simp only [sha512Pad, sha512Len8_eq, Nat.zero_add]

theorem sha512Pad_length_eq (m : List (BitVec 8)) :
    (sha512Pad m).length = m.length + 1 + sha512PadZeroLen m.length + 16 := by
  rw [sha512Pad_eq_expanded]
  simp only [List.length_append, List.length_singleton, sha512ZerosChunked_length,
    sha512NatToBe128Bytes_length]

theorem sha512Pad_len_mod_128 (m : List (BitVec 8)) :
    (sha512Pad m).length % 128 = 0 := by
  rw [sha512Pad_length_eq]
  simp only [sha512PadZeroLen]
  have hlt : (m.length + 1) % 128 < 128 := Nat.mod_lt (m.length + 1) (by omega)
  by_cases hc : (m.length + 1) % 128 ≤ 112
  · have hz : (240 - (m.length + 1) % 128) % 128 = 112 - (m.length + 1) % 128 := by omega
    rw [hz]
    omega
  · have hz : (240 - (m.length + 1) % 128) % 128 = 240 - (m.length + 1) % 128 := by omega
    rw [hz]
    omega

theorem sha512Pad_len_pos (m : List (BitVec 8)) :
    0 < (sha512Pad m).length := by
  rw [sha512Pad_length_eq]
  omega

theorem sha512Pad_len_ge_128 (m : List (BitVec 8)) :
    128 ≤ (sha512Pad m).length := by
  have hm := sha512Pad_len_mod_128 m
  have hp := sha512Pad_len_pos m
  omega

theorem sha512Pad_suffix_bitlen (m : List (BitVec 8)) :
    (sha512Pad m).drop ((sha512Pad m).length - 16) = sha512NatToBe128Bytes (m.length * 8) := by
  have hlen := sha512Pad_length_eq m
  have hprefix : (m ++ [0x80#8] ++ sha512ZerosChunked (sha512PadZeroLen m.length)).length =
      (sha512Pad m).length - 16 := by
    simp only [List.length_append, List.length_singleton, sha512ZerosChunked_length, hlen]
    omega
  rw [sha512Pad_eq_expanded] at hprefix ⊢
  have hd : (m ++ [0x80#8] ++ sha512ZerosChunked (sha512PadZeroLen m.length) ++
      sha512NatToBe128Bytes (m.length * 8)).drop
        (m ++ [0x80#8] ++ sha512ZerosChunked (sha512PadZeroLen m.length)).length =
      sha512NatToBe128Bytes (m.length * 8) := List.drop_left
  rw [hprefix] at hd
  exact hd

theorem sha512Pad_prefix_eq (m : List (BitVec 8)) :
    (sha512Pad m).take m.length = m := by
  rw [sha512Pad_eq_expanded]
  simp [List.append_assoc]

theorem sha512Pad_injective {m1 m2 : List (BitVec 8)}
    (h1 : m1.length < 2^125) (h2 : m2.length < 2^125)
    (heq : sha512Pad m1 = sha512Pad m2) : m1 = m2 := by
  have hs1 := sha512Pad_suffix_bitlen m1
  have hs2 := sha512Pad_suffix_bitlen m2
  rw [heq, hs2] at hs1
  have hb1 : m1.length * 8 < 2^128 := by omega
  have hb2 : m2.length * 8 < 2^128 := by omega
  have hmul : m1.length * 8 = m2.length * 8 :=
    sha512NatToBe128Bytes_injective hb1 hb2 hs1.symm
  have hlen : m1.length = m2.length := by omega
  have hp1 := sha512Pad_prefix_eq m1
  have hp2 := sha512Pad_prefix_eq m2
  rw [heq, hlen, hp2] at hp1
  exact hp1.symm

def sha512Nat64ToBytes (n : Nat) : List (BitVec 8) :=
  [ BitVec.ofNat 8 (n / 0x0100000000000000),
    BitVec.ofNat 8 (n / 0x0001000000000000),
    BitVec.ofNat 8 (n / 0x0000010000000000),
    BitVec.ofNat 8 (n / 0x0000000100000000),
    BitVec.ofNat 8 (n / 0x0000000001000000),
    BitVec.ofNat 8 (n / 0x0000000000010000),
    BitVec.ofNat 8 (n / 0x0000000000000100),
    BitVec.ofNat 8 n ]

def sha512StateNToBytes64 (s : Sha512StateN) : List (BitVec 8) :=
  sha512Nat64ToBytes s.h0 ++ sha512Nat64ToBytes s.h1 ++
  sha512Nat64ToBytes s.h2 ++ sha512Nat64ToBytes s.h3 ++
  sha512Nat64ToBytes s.h4 ++ sha512Nat64ToBytes s.h5 ++
  sha512Nat64ToBytes s.h6 ++ sha512Nat64ToBytes s.h7

def sha512StateNToBytes48 (s : Sha512StateN) : List (BitVec 8) :=
  sha512Nat64ToBytes s.h0 ++ sha512Nat64ToBytes s.h1 ++
  sha512Nat64ToBytes s.h2 ++ sha512Nat64ToBytes s.h3 ++
  sha512Nat64ToBytes s.h4 ++ sha512Nat64ToBytes s.h5

theorem sha512Nat64ToBytes_length (n : Nat) :
    (sha512Nat64ToBytes n).length = 8 := by rfl

theorem sha512StateNToBytes64_length (s : Sha512StateN) :
    (sha512StateNToBytes64 s).length = 64 := by
  simp [sha512StateNToBytes64, sha512Nat64ToBytes_length]

theorem sha512StateNToBytes48_length (s : Sha512StateN) :
    (sha512StateNToBytes48 s).length = 48 := by
  simp [sha512StateNToBytes48, sha512Nat64ToBytes_length]

theorem sha512StateNToBytes48_eq_take48 (s : Sha512StateN) :
    sha512StateNToBytes48 s = (sha512StateNToBytes64 s).take 48 := by
  have hp : (sha512StateNToBytes48 s).length = 48 := sha512StateNToBytes48_length s
  have h64 : sha512StateNToBytes64 s =
      sha512StateNToBytes48 s ++ (sha512Nat64ToBytes s.h6 ++ sha512Nat64ToBytes s.h7) := by
    simp [sha512StateNToBytes64, sha512StateNToBytes48, List.append_assoc]
  rw [h64, ← hp, List.take_left]

def sha512Rotr64N (x n : Nat) : Nat :=
  (x >>> n) ||| ((x <<< (64 - n)) % sha512Pow64)

def sha512Ch64N (x y z : Nat) : Nat :=
  (x &&& y) ^^^ ((sha512Mask64 ^^^ x) &&& z)

def sha512Maj64N (x y z : Nat) : Nat :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def sha512BigSigma0N (x : Nat) : Nat :=
  sha512Rotr64N x 28 ^^^ sha512Rotr64N x 34 ^^^ sha512Rotr64N x 39

def sha512BigSigma1N (x : Nat) : Nat :=
  sha512Rotr64N x 14 ^^^ sha512Rotr64N x 18 ^^^ sha512Rotr64N x 41

def sha512SmallSigma0N (x : Nat) : Nat :=
  sha512Rotr64N x 1 ^^^ sha512Rotr64N x 8 ^^^ (x >>> 7)

def sha512SmallSigma1N (x : Nat) : Nat :=
  sha512Rotr64N x 19 ^^^ sha512Rotr64N x 61 ^^^ (x >>> 6)

theorem sha512Rotr64N_eq_cnsa2Rotr64 (x : BitVec 64) {n : Nat} (_hn1 : 0 < n) (hn2 : n < 64) :
    BitVec.ofNat 64 (sha512Rotr64N x.toNat n) = cnsa2Rotr64 x n := by
  ext i hi
  have hpow : sha512Pow64 = 2 ^ 64 := by decide
  have hmod : n % 64 = n := Nat.mod_eq_of_lt hn2
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and, sha512Rotr64N, hpow,
    Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    cnsa2Rotr64, BitVec.getElem_rotateRight, hmod]
  by_cases hlt : i < 64 - n
  · rw [dite_eq_left hlt]
    have hg : ¬ i ≥ 64 - n := by omega
    simp only [hg, decide_false, Bool.false_and, Bool.or_false]
    rw [BitVec.getElem_eq_testBit_toNat, Nat.add_comm]
  · rw [dite_eq_right hlt]
    have hg : i ≥ 64 - n := by omega
    have hf : x.toNat.testBit (n + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hg, decide_true, Bool.true_and, hf, Bool.false_or]
    rw [BitVec.getElem_eq_testBit_toNat]

theorem sha512Ch64N_eq_shaCh64 (x y z : BitVec 64) :
    BitVec.ofNat 64 (sha512Ch64N x.toNat y.toNat z.toNat) = shaCh64 x y z := by
  ext i hi
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
      BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  have hm : (0xffffffffffffffff : Nat).testBit i = true := by
    have : (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp only [hi, decide_true, Bool.true_and, sha512Ch64N, sha512Mask64, shaCh64,
    BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_not,
    Nat.testBit_xor, Nat.testBit_and, hm, Bool.true_xor]
  have hsub : (2 ^ 64 - 1 - x.toNat).testBit i = !x.toNat.testBit i := by
    have h := BitVec.getElem_not (x := x) (i := i) hi
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_not] at h
    exact h
  rw [hsub]

theorem sha512Maj64N_eq_shaMaj64 (x y z : BitVec 64) :
    BitVec.ofNat 64 (sha512Maj64N x.toNat y.toNat z.toNat) = shaMaj64 x y z := by
  ext i hi
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
      BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and, sha512Maj64N, shaMaj64,
    BitVec.toNat_xor, BitVec.toNat_and, Nat.testBit_xor, Nat.testBit_and]

def sha512StepN (s : Sha512StateN) (w : Sha512W16N) (k : Nat) : Sha512StateN × Sha512W16N :=
  let t1 := (s.h7 + sha512BigSigma1N s.h4 + sha512Ch64N s.h4 s.h5 s.h6 + k + w.w0) % sha512Pow64
  let t2 := (sha512BigSigma0N s.h0 + sha512Maj64N s.h0 s.h1 s.h2) % sha512Pow64
  let a := (t1 + t2) % sha512Pow64
  let e := (s.h3 + t1) % sha512Pow64
  let nw := (sha512SmallSigma1N w.w14 + w.w9 + sha512SmallSigma0N w.w1 + w.w0) % sha512Pow64
  ({ h0 := a, h1 := s.h0, h2 := s.h1, h3 := s.h2,
     h4 := e, h5 := s.h4, h6 := s.h5, h7 := s.h6 },
   { w0 := w.w1, w1 := w.w2, w2 := w.w3, w3 := w.w4,
     w4 := w.w5, w5 := w.w6, w6 := w.w7, w7 := w.w8,
     w8 := w.w9, w9 := w.w10, w10 := w.w11, w11 := w.w12,
     w12 := w.w13, w13 := w.w14, w14 := w.w15, w15 := nw })

def sha512RoundsChunkN (s : Sha512StateN) (w : Sha512W16N) : List Nat → Sha512StateN × Sha512W16N
  | [] => (s, w)
  | k :: ks =>
    let p := sha512StepN s w k
    if p.1.h0 < sha512Pow64 then
      if p.1.h4 < sha512Pow64 then
        if p.2.w15 < sha512Pow64 then
          sha512RoundsChunkN p.1 p.2 ks
        else p
      else p
    else p

def sha512BytesToBe64N (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Nat :=
  b0.toNat * 0x0100000000000000 +
  b1.toNat * 0x0001000000000000 +
  b2.toNat * 0x0000010000000000 +
  b3.toNat * 0x0000000100000000 +
  b4.toNat * 0x0000000001000000 +
  b5.toNat * 0x0000000000010000 +
  b6.toNat * 0x0000000000000100 +
  b7.toNat

def sha512TakeWordN (bs : List (BitVec 8)) : Nat × List (BitVec 8) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (sha512BytesToBe64N b0 b1 b2 b3 b4 b5 b6 b7, rest)
  | _ => (0, [])

def sha512ParseBlockN (bs : List (BitVec 8)) : Sha512W16N × List (BitVec 8) :=
  let (w0, r0) := sha512TakeWordN bs
  let (w1, r1) := sha512TakeWordN r0
  let (w2, r2) := sha512TakeWordN r1
  let (w3, r3) := sha512TakeWordN r2
  let (w4, r4) := sha512TakeWordN r3
  let (w5, r5) := sha512TakeWordN r4
  let (w6, r6) := sha512TakeWordN r5
  let (w7, r7) := sha512TakeWordN r6
  let (w8, r8) := sha512TakeWordN r7
  let (w9, r9) := sha512TakeWordN r8
  let (w10, r10) := sha512TakeWordN r9
  let (w11, r11) := sha512TakeWordN r10
  let (w12, r12) := sha512TakeWordN r11
  let (w13, r13) := sha512TakeWordN r12
  let (w14, r14) := sha512TakeWordN r13
  let (w15, r15) := sha512TakeWordN r14
  ({ w0 := w0, w1 := w1, w2 := w2, w3 := w3,
     w4 := w4, w5 := w5, w6 := w6, w7 := w7,
     w8 := w8, w9 := w9, w10 := w10, w11 := w11,
     w12 := w12, w13 := w13, w14 := w14, w15 := w15 }, r15)

def sha512CompressN (s : Sha512StateN) (w : Sha512W16N) : Sha512StateN :=
  let p0 := sha512RoundsChunkN s w sha512KChunk0
  let p1 := sha512RoundsChunkN p0.1 p0.2 sha512KChunk1
  let p2 := sha512RoundsChunkN p1.1 p1.2 sha512KChunk2
  let p3 := sha512RoundsChunkN p2.1 p2.2 sha512KChunk3
  let p4 := sha512RoundsChunkN p3.1 p3.2 sha512KChunk4
  let r0 := (s.h0 + p4.1.h0) % sha512Pow64
  let r1 := (s.h1 + p4.1.h1) % sha512Pow64
  let r2 := (s.h2 + p4.1.h2) % sha512Pow64
  let r3 := (s.h3 + p4.1.h3) % sha512Pow64
  let r4 := (s.h4 + p4.1.h4) % sha512Pow64
  let r5 := (s.h5 + p4.1.h5) % sha512Pow64
  let r6 := (s.h6 + p4.1.h6) % sha512Pow64
  let r7 := (s.h7 + p4.1.h7) % sha512Pow64
  if r0 < sha512Pow64 then
    if r1 < sha512Pow64 then
      if r2 < sha512Pow64 then
        if r3 < sha512Pow64 then
          if r4 < sha512Pow64 then
            if r5 < sha512Pow64 then
              if r6 < sha512Pow64 then
                if r7 < sha512Pow64 then
                  { h0 := r0, h1 := r1, h2 := r2, h3 := r3,
                    h4 := r4, h5 := r5, h6 := r6, h7 := r7 }
                else s
              else s
            else s
          else s
        else s
      else s
    else s
  else s

def sha512ProcessBlocksN (s : Sha512StateN) : Nat → List (BitVec 8) → Sha512StateN
  | 0, _ => s
  | fuel + 1, bs =>
    match bs with
    | [] => s
    | _ :: _ =>
      let (w, rest) := sha512ParseBlockN bs
      let s' := sha512CompressN s w
      if s'.h0 < sha512Pow64 then
        if s'.h4 < sha512Pow64 then
          sha512ProcessBlocksN s' fuel rest
        else s'
      else s'

def sha512PadBlockCount (msgLen : Nat) : Nat :=
  (msgLen + 1 + sha512PadZeroLen msgLen + 16) / 128

theorem sha512PadBlockCount_eq (m : List (BitVec 8)) :
    sha512PadBlockCount m.length = (sha512Pad m).length / 128 := by
  simp only [sha512PadBlockCount, sha512Pad_length_eq]

def sha512ProcessPaddedN (iv : Sha512StateN) (padded : List (BitVec 8)) : Sha512StateN :=
  sha512ProcessBlocksN iv (padded.length / 128) padded

def sha512DigestStateN (m : List (BitVec 8)) : Sha512StateN :=
  sha512ProcessBlocksN sha512InitStateN (sha512PadBlockCount (sha512Len8 0 m)) (sha512Pad m)

def sha384DigestStateN (m : List (BitVec 8)) : Sha512StateN :=
  sha512ProcessBlocksN sha384InitStateN (sha512PadBlockCount (sha512Len8 0 m)) (sha512Pad m)

def sha512Bytes (m : List (BitVec 8)) : List (BitVec 8) :=
  sha512StateNToBytes64 (sha512DigestStateN m)

def sha384Bytes (m : List (BitVec 8)) : List (BitVec 8) :=
  sha512StateNToBytes48 (sha384DigestStateN m)

theorem sha512Bytes_length (m : List (BitVec 8)) :
    (sha512Bytes m).length = 64 := by
  exact sha512StateNToBytes64_length _

theorem sha384Bytes_length (m : List (BitVec 8)) :
    (sha384Bytes m).length = 48 := by
  exact sha512StateNToBytes48_length _

theorem sha384Bytes_eq_take48_of_iv (m : List (BitVec 8)) :
    sha384Bytes m =
      (sha512StateNToBytes64 (sha512ProcessPaddedN sha384InitStateN (sha512Pad m))).take 48 := by
  simp only [sha384Bytes, sha384DigestStateN, sha512Len8_eq, Nat.zero_add,
    sha512ProcessPaddedN, ← sha512PadBlockCount_eq]
  exact sha512StateNToBytes48_eq_take48 _

def hmacIpadByteCnsa2 : BitVec 8 := 0x36#8
def hmacOpadByteCnsa2 : BitVec 8 := 0x5c#8

def hmacMapXor8 (pad : BitVec 8) : List (BitVec 8) → List (BitVec 8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (b0 ^^^ pad) :: (b1 ^^^ pad) :: (b2 ^^^ pad) :: (b3 ^^^ pad) ::
    (b4 ^^^ pad) :: (b5 ^^^ pad) :: (b6 ^^^ pad) :: (b7 ^^^ pad) :: hmacMapXor8 pad rest
  | bs => bs.map (fun b => b ^^^ pad)

theorem hmacMapXor8_eq (pad : BitVec 8) (bs : List (BitVec 8)) :
    hmacMapXor8 pad bs = bs.map (fun b => b ^^^ pad) := by
  induction bs using hmacMapXor8.induct with
  | case1 b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    simp [hmacMapXor8, ih]
  | case2 bs _ =>
    simp [hmacMapXor8]

def hmacNormalizeKey384 (key : List (BitVec 8)) : List (BitVec 8) :=
  let len := sha512Len8 0 key
  if len > 128 then
    sha384Bytes key ++ sha512ZerosChunked 80
  else
    key ++ sha512ZerosChunked (128 - len)

def hmacNormalizeKey512 (key : List (BitVec 8)) : List (BitVec 8) :=
  let len := sha512Len8 0 key
  if len > 128 then
    sha512Bytes key ++ sha512ZerosChunked 64
  else
    key ++ sha512ZerosChunked (128 - len)

def hmacSha384StateN (key msg : List (BitVec 8)) : Sha512StateN :=
  let k := hmacNormalizeKey384 key
  let innerS := sha384DigestStateN (hmacMapXor8 hmacIpadByteCnsa2 k ++ msg)
  if innerS.h0 < sha512Pow64 then
    if innerS.h1 < sha512Pow64 then
      if innerS.h2 < sha512Pow64 then
        if innerS.h3 < sha512Pow64 then
          if innerS.h4 < sha512Pow64 then
            if innerS.h5 < sha512Pow64 then
              sha384DigestStateN (hmacMapXor8 hmacOpadByteCnsa2 k ++ sha512StateNToBytes48 innerS)
            else innerS
          else innerS
        else innerS
      else innerS
    else innerS
  else innerS

def hmacSha512StateN (key msg : List (BitVec 8)) : Sha512StateN :=
  let k := hmacNormalizeKey512 key
  let innerS := sha512DigestStateN (hmacMapXor8 hmacIpadByteCnsa2 k ++ msg)
  if innerS.h0 < sha512Pow64 then
    if innerS.h1 < sha512Pow64 then
      if innerS.h2 < sha512Pow64 then
        if innerS.h3 < sha512Pow64 then
          if innerS.h4 < sha512Pow64 then
            if innerS.h5 < sha512Pow64 then
              if innerS.h6 < sha512Pow64 then
                if innerS.h7 < sha512Pow64 then
                  sha512DigestStateN (hmacMapXor8 hmacOpadByteCnsa2 k ++ sha512StateNToBytes64 innerS)
                else innerS
              else innerS
            else innerS
          else innerS
        else innerS
      else innerS
    else innerS
  else innerS

def hmacSha384 (key msg : List (BitVec 8)) : List (BitVec 8) :=
  sha512StateNToBytes48 (hmacSha384StateN key msg)

def hmacSha512 (key msg : List (BitVec 8)) : List (BitVec 8) :=
  sha512StateNToBytes64 (hmacSha512StateN key msg)

theorem hmac_ipad_ne_opad_cnsa2 (b : BitVec 8) :
    (b ^^^ 0x36#8) ≠ (b ^^^ 0x5c#8) := by
  intro h
  have := congrArg (fun x => x ^^^ b) h
  have h1 : (b ^^^ 0x36#8) ^^^ b = 0x36#8 := by
    rw [BitVec.xor_comm b 0x36#8, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have h2 : (b ^^^ 0x5c#8) ^^^ b = 0x5c#8 := by
    rw [BitVec.xor_comm b 0x5c#8, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [h1, h2] at this
  exact (by decide : (0x36#8 : BitVec 8) ≠ 0x5c#8) this

theorem hmacIpad_ne_hmacOpad_cnsa2 :
    hmacIpadByteCnsa2 ≠ hmacOpadByteCnsa2 := by decide

theorem hmacNormalizeKey384_length (key : List (BitVec 8)) :
    (hmacNormalizeKey384 key).length = 128 := by
  simp only [hmacNormalizeKey384, sha512Len8_eq, Nat.zero_add]
  split
  · simp [sha384Bytes_length, sha512ZerosChunked_length]
  · simp only [List.length_append, sha512ZerosChunked_length]
    omega

theorem hmacNormalizeKey512_length (key : List (BitVec 8)) :
    (hmacNormalizeKey512 key).length = 128 := by
  simp only [hmacNormalizeKey512, sha512Len8_eq, Nat.zero_add]
  split
  · simp [sha512Bytes_length, sha512ZerosChunked_length]
  · simp only [List.length_append, sha512ZerosChunked_length]
    omega

theorem hmacSha384_length (key msg : List (BitVec 8)) :
    (hmacSha384 key msg).length = 48 := by
  exact sha512StateNToBytes48_length _

theorem hmacSha512_length (key msg : List (BitVec 8)) :
    (hmacSha512 key msg).length = 64 := by
  exact sha512StateNToBytes64_length _

theorem hmacPad_xor_distinct_of_nonempty {k : List (BitVec 8)} (hk : k ≠ []) :
    k.map (fun b => b ^^^ hmacIpadByteCnsa2) ≠ k.map (fun b => b ^^^ hmacOpadByteCnsa2) := by
  cases k with
  | nil => exact absurd rfl hk
  | cons b bs =>
    intro h
    simp only [List.map_cons, List.cons.injEq] at h
    exact hmac_ipad_ne_opad_cnsa2 b h.1

def hkdfSha384MaxOutLen : Nat := 255 * 48

def hkdfSha384ExtractStateN (salt ikm : List (BitVec 8)) : Sha512StateN :=
  if salt.isEmpty then
    hmacSha384StateN (sha512ZerosChunked 48) ikm
  else
    hmacSha384StateN salt ikm

def hkdfSha384Extract (salt ikm : List (BitVec 8)) : List (BitVec 8) :=
  sha512StateNToBytes48 (hkdfSha384ExtractStateN salt ikm)

def hkdfSha384ExpandLoop (prk info prev : List (BitVec 8)) (counter : Nat) :
    Nat → List (BitVec 8)
  | 0 => []
  | blocks + 1 =>
    let ts := hmacSha384StateN prk (prev ++ info ++ [BitVec.ofNat 8 counter])
    let t := sha512StateNToBytes48 ts
    if ts.h0 < sha512Pow64 then
      if ts.h1 < sha512Pow64 then
        if ts.h2 < sha512Pow64 then
          if ts.h3 < sha512Pow64 then
            if ts.h4 < sha512Pow64 then
              if ts.h5 < sha512Pow64 then
                t ++ hkdfSha384ExpandLoop prk info t (counter + 1) blocks
              else t ++ hkdfSha384ExpandLoop prk info t (counter + 1) blocks
            else t ++ hkdfSha384ExpandLoop prk info t (counter + 1) blocks
          else t ++ hkdfSha384ExpandLoop prk info t (counter + 1) blocks
        else t ++ hkdfSha384ExpandLoop prk info t (counter + 1) blocks
      else t ++ hkdfSha384ExpandLoop prk info t (counter + 1) blocks
    else t ++ hkdfSha384ExpandLoop prk info t (counter + 1) blocks

def hkdfSha384Take8 : Nat → List (BitVec 8) → List (BitVec 8)
  | n + 8, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: hkdfSha384Take8 n rest
  | n, bs => bs.take n

theorem hkdfSha384Take8_eq (n : Nat) (bs : List (BitVec 8)) :
    hkdfSha384Take8 n bs = bs.take n := by
  induction n, bs using hkdfSha384Take8.induct with
  | case1 n b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    simp [hkdfSha384Take8, ih]
  | case2 n bs _ =>
    simp [hkdfSha384Take8]

def hkdfSha384Expand (prk info : List (BitVec 8)) (outLen : Nat) : Option (List (BitVec 8)) :=
  if outLen > hkdfSha384MaxOutLen then
    none
  else if outLen = 0 then
    some []
  else
    let blocks := (outLen + 47) / 48
    some (hkdfSha384Take8 outLen (hkdfSha384ExpandLoop prk info [] 1 blocks))

def hkdfSha384 (salt ikm info : List (BitVec 8)) (outLen : Nat) : Option (List (BitVec 8)) :=
  let prkS := hkdfSha384ExtractStateN salt ikm
  let prk := sha512StateNToBytes48 prkS
  if prkS.h0 < sha512Pow64 then
    if prkS.h1 < sha512Pow64 then
      if prkS.h2 < sha512Pow64 then
        if prkS.h3 < sha512Pow64 then
          if prkS.h4 < sha512Pow64 then
            if prkS.h5 < sha512Pow64 then
              hkdfSha384Expand prk info outLen
            else hkdfSha384Expand prk info outLen
          else hkdfSha384Expand prk info outLen
        else hkdfSha384Expand prk info outLen
      else hkdfSha384Expand prk info outLen
    else hkdfSha384Expand prk info outLen
  else hkdfSha384Expand prk info outLen

theorem hkdfSha384MaxOutLen_eq : hkdfSha384MaxOutLen = 12240 := by rfl

theorem hkdfExtractSha384_length (salt ikm : List (BitVec 8)) :
    (hkdfSha384Extract salt ikm).length = 48 := by
  exact sha512StateNToBytes48_length _

theorem hkdfSha384ExpandLoop_length (prk info prev : List (BitVec 8)) (counter blocks : Nat) :
    (hkdfSha384ExpandLoop prk info prev counter blocks).length = blocks * 48 := by
  induction blocks generalizing prev counter with
  | zero => simp [hkdfSha384ExpandLoop]
  | succ b ih =>
    simp only [hkdfSha384ExpandLoop]
    repeat split
    all_goals
      simp only [List.length_append, sha512StateNToBytes48_length, ih]
      omega

theorem hkdfExpandSha384_none_of_gt (prk info : List (BitVec 8)) {outLen : Nat}
    (hgt : outLen > 255 * 48) : hkdfSha384Expand prk info outLen = none := by
  simp only [hkdfSha384Expand, hkdfSha384MaxOutLen, hgt, ite_true]

theorem hkdfExpandSha384_zero (prk info : List (BitVec 8)) :
    hkdfSha384Expand prk info 0 = some [] := by
  rfl

theorem hkdfExpandSha384_length_of_le (prk info : List (BitVec 8)) {outLen : Nat}
    (hle : outLen ≤ 255 * 48) :
    ∃ okm, hkdfSha384Expand prk info outLen = some okm ∧ okm.length = outLen := by
  simp only [hkdfSha384Expand, hkdfSha384MaxOutLen]
  rw [ite_eq_right (by omega)]
  by_cases hz : outLen = 0
  · subst hz; exact ⟨[], by simp, rfl⟩
  · rw [ite_eq_right hz]
    refine ⟨_, rfl, ?_⟩
    rw [hkdfSha384Take8_eq, List.length_take, hkdfSha384ExpandLoop_length]
    omega

theorem hkdfSha384_none_of_gt (salt ikm info : List (BitVec 8)) {outLen : Nat}
    (hgt : outLen > 255 * 48) : hkdfSha384 salt ikm info outLen = none := by
  simp only [hkdfSha384]
  repeat split
  all_goals exact hkdfExpandSha384_none_of_gt _ _ hgt

theorem hkdfSha384_length_of_le (salt ikm info : List (BitVec 8)) {outLen : Nat}
    (hle : outLen ≤ 255 * 48) :
    ∃ okm, hkdfSha384 salt ikm info outLen = some okm ∧ okm.length = outLen := by
  simp only [hkdfSha384]
  repeat split
  all_goals exact hkdfExpandSha384_length_of_le _ _ hle

theorem hkdfExpandSha384_isSome_iff (prk info : List (BitVec 8)) (outLen : Nat) :
    (hkdfSha384Expand prk info outLen).isSome = true ↔ outLen ≤ 255 * 48 := by
  constructor
  · intro h
    by_cases hgt : outLen > 255 * 48
    · rw [hkdfExpandSha384_none_of_gt prk info hgt] at h
      cases h
    · omega
  · intro hle
    obtain ⟨okm, heq, _⟩ := hkdfExpandSha384_length_of_le prk info hle
    simp [heq]

def tls13LabelPrefix384 : List (BitVec 8) :=
  [0x74#8, 0x6c#8, 0x73#8, 0x31#8, 0x33#8, 0x20#8]

def tls13EncodeHkdfLabel384 (outLen : Nat) (label ctx : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  if outLen ≥ 65536 || label.length > 249 || ctx.length > 255 then
    none
  else
    some
      ([BitVec.ofNat 8 (outLen / 256),
        BitVec.ofNat 8 (outLen % 256),
        BitVec.ofNat 8 (6 + label.length)] ++
       tls13LabelPrefix384 ++ label ++
       [BitVec.ofNat 8 ctx.length] ++ ctx)

def tls13HkdfExpandLabel384 (secret label ctx : List (BitVec 8)) (outLen : Nat) :
    Option (List (BitVec 8)) :=
  match tls13EncodeHkdfLabel384 outLen label ctx with
  | none => none
  | some info => hkdfSha384Expand secret info outLen

theorem tls13LabelPrefix384_length : tls13LabelPrefix384.length = 6 := by rfl

theorem tls13EncodeHkdfLabel384_none_of_outLen_ge {outLen : Nat}
    (label ctx : List (BitVec 8)) (h : outLen ≥ 65536) :
    tls13EncodeHkdfLabel384 outLen label ctx = none := by
  simp only [tls13EncodeHkdfLabel384]
  have hc : (decide (outLen ≥ 65536) || decide (label.length > 249) ||
      decide (ctx.length > 255)) = true := by
    simp [h]
  simp [hc]

theorem tls13EncodeHkdfLabel384_none_of_label_gt (outLen : Nat)
    {label : List (BitVec 8)} (ctx : List (BitVec 8)) (h : label.length > 249) :
    tls13EncodeHkdfLabel384 outLen label ctx = none := by
  simp only [tls13EncodeHkdfLabel384]
  have hc : (decide (outLen ≥ 65536) || decide (label.length > 249) ||
      decide (ctx.length > 255)) = true := by
    simp [h]
  simp [hc]

theorem tls13EncodeHkdfLabel384_none_of_ctx_gt (outLen : Nat)
    (label : List (BitVec 8)) {ctx : List (BitVec 8)} (h : ctx.length > 255) :
    tls13EncodeHkdfLabel384 outLen label ctx = none := by
  simp only [tls13EncodeHkdfLabel384]
  have hc : (decide (outLen ≥ 65536) || decide (label.length > 249) ||
      decide (ctx.length > 255)) = true := by
    simp [h]
  simp [hc]

theorem tls13EncodeHkdfLabel384_isSome_iff (outLen : Nat) (label ctx : List (BitVec 8)) :
    (tls13EncodeHkdfLabel384 outLen label ctx).isSome = true ↔
      outLen < 65536 ∧ label.length ≤ 249 ∧ ctx.length ≤ 255 := by
  simp only [tls13EncodeHkdfLabel384]
  constructor
  · intro h
    by_cases h1 : outLen ≥ 65536
    · simp [h1] at h
    · by_cases h2 : label.length > 249
      · simp [h1, h2] at h
      · by_cases h3 : ctx.length > 255
        · simp [h1, h2, h3] at h
        · omega
  · intro ⟨h1, h2, h3⟩
    have hc : (decide (outLen ≥ 65536) || decide (label.length > 249) ||
        decide (ctx.length > 255)) = false := by
      simp [show ¬ outLen ≥ 65536 by omega, show ¬ label.length > 249 by omega,
        show ¬ ctx.length > 255 by omega]
    simp [hc]

theorem tls13EncodeHkdfLabel384_length {outLen : Nat} {label ctx enc : List (BitVec 8)}
    (h : tls13EncodeHkdfLabel384 outLen label ctx = some enc) :
    enc.length = 10 + label.length + ctx.length := by
  simp only [tls13EncodeHkdfLabel384] at h
  split at h
  · cases h
  · cases h
    simp [tls13LabelPrefix384_length]
    omega

theorem tls13EncodeHkdfLabel384_injective
    {l1 l2 : Nat} {lab1 lab2 ctx1 ctx2 enc : List (BitVec 8)}
    (h1 : tls13EncodeHkdfLabel384 l1 lab1 ctx1 = some enc)
    (h2 : tls13EncodeHkdfLabel384 l2 lab2 ctx2 = some enc) :
    l1 = l2 ∧ lab1 = lab2 ∧ ctx1 = ctx2 := by
  simp only [tls13EncodeHkdfLabel384] at h1 h2
  split at h1
  · cases h1
  rename_i hb1
  split at h2
  · cases h2
  rename_i hb2
  have hb1' : l1 < 65536 ∧ lab1.length ≤ 249 ∧ ctx1.length ≤ 255 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb1; omega
  have hb2' : l2 < 65536 ∧ lab2.length ≤ 249 ∧ ctx2.length ≤ 255 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb2; omega
  rw [Option.some.injEq] at h1 h2
  have heq :
      [BitVec.ofNat 8 (l1 / 256), BitVec.ofNat 8 (l1 % 256), BitVec.ofNat 8 (6 + lab1.length)] ++
        tls13LabelPrefix384 ++ lab1 ++ [BitVec.ofNat 8 ctx1.length] ++ ctx1 =
      [BitVec.ofNat 8 (l2 / 256), BitVec.ofNat 8 (l2 % 256), BitVec.ofNat 8 (6 + lab2.length)] ++
        tls13LabelPrefix384 ++ lab2 ++ [BitVec.ofNat 8 ctx2.length] ++ ctx2 :=
    h1.trans h2.symm
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at heq
  obtain ⟨hhi, hlo, hlablen, heq⟩ := heq
  have hlen_eq : l1 = l2 := by
    have hhiN := congrArg BitVec.toNat hhi
    have hloN := congrArg BitVec.toNat hlo
    simp only [BitVec.toNat_ofNat] at hhiN hloN
    omega
  have hlab_len_eq : lab1.length = lab2.length := by
    have hn := congrArg BitVec.toNat hlablen
    simp only [BitVec.toNat_ofNat] at hn
    omega
  simp only [tls13LabelPrefix384, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at heq
  have hlab_eq : lab1 = lab2 := by
    have ht := congrArg (List.take lab1.length) heq
    rw [List.take_left, hlab_len_eq, List.take_left] at ht
    exact ht
  have htail := congrArg (List.drop lab1.length) heq
  rw [List.drop_left, hlab_len_eq, List.drop_left] at htail
  simp only [List.cons.injEq] at htail
  exact ⟨hlen_eq, hlab_eq, htail.2⟩

theorem tls13EncodeHkdfLabel384_ne_of_label_ne
    {l1 l2 : Nat} {lab1 lab2 ctx1 ctx2 enc1 enc2 : List (BitVec 8)}
    (h1 : tls13EncodeHkdfLabel384 l1 lab1 ctx1 = some enc1)
    (h2 : tls13EncodeHkdfLabel384 l2 lab2 ctx2 = some enc2)
    (hne : lab1 ≠ lab2) : enc1 ≠ enc2 := by
  intro heq
  subst heq
  exact hne (tls13EncodeHkdfLabel384_injective h1 h2).2.1

theorem tls13EncodeHkdfLabel384_ne_of_ctx_ne
    {l1 l2 : Nat} {lab1 lab2 ctx1 ctx2 enc1 enc2 : List (BitVec 8)}
    (h1 : tls13EncodeHkdfLabel384 l1 lab1 ctx1 = some enc1)
    (h2 : tls13EncodeHkdfLabel384 l2 lab2 ctx2 = some enc2)
    (hne : ctx1 ≠ ctx2) : enc1 ≠ enc2 := by
  intro heq
  subst heq
  exact hne (tls13EncodeHkdfLabel384_injective h1 h2).2.2

theorem tls13HkdfExpandLabel384_none_of_outLen_gt
    (secret label ctx : List (BitVec 8)) {outLen : Nat}
    (hgt : outLen > 255 * 48) :
    tls13HkdfExpandLabel384 secret label ctx outLen = none := by
  simp only [tls13HkdfExpandLabel384]
  cases tls13EncodeHkdfLabel384 outLen label ctx with
  | none => rfl
  | some info => exact hkdfExpandSha384_none_of_gt secret info hgt

theorem tls13HkdfExpandLabel384_length_of_valid
    (secret label ctx : List (BitVec 8)) {outLen : Nat}
    (hlab : label.length ≤ 249) (hctx : ctx.length ≤ 255) (hlen : outLen ≤ 255 * 48) :
    ∃ okm, tls13HkdfExpandLabel384 secret label ctx outLen = some okm ∧ okm.length = outLen := by
  have hisSome : (tls13EncodeHkdfLabel384 outLen label ctx).isSome = true :=
    (tls13EncodeHkdfLabel384_isSome_iff outLen label ctx).mpr ⟨by omega, hlab, hctx⟩
  cases henc : tls13EncodeHkdfLabel384 outLen label ctx with
  | none => simp [henc] at hisSome
  | some info =>
    simp only [tls13HkdfExpandLabel384, henc]
    exact hkdfExpandSha384_length_of_le secret info hlen

def sha512VecAbc : List (BitVec 8) :=
  [0x61#8, 0x62#8, 0x63#8]

def sha512VecTwoBlock : List (BitVec 8) :=
  [ 0x61#8, 0x62#8, 0x63#8, 0x64#8, 0x65#8, 0x66#8, 0x67#8, 0x68#8, 0x62#8, 0x63#8, 0x64#8, 0x65#8,
    0x66#8, 0x67#8, 0x68#8, 0x69#8, 0x63#8, 0x64#8, 0x65#8, 0x66#8, 0x67#8, 0x68#8, 0x69#8, 0x6a#8,
    0x64#8, 0x65#8, 0x66#8, 0x67#8, 0x68#8, 0x69#8, 0x6a#8, 0x6b#8, 0x65#8, 0x66#8, 0x67#8, 0x68#8,
    0x69#8, 0x6a#8, 0x6b#8, 0x6c#8, 0x66#8, 0x67#8, 0x68#8, 0x69#8, 0x6a#8, 0x6b#8, 0x6c#8, 0x6d#8,
    0x67#8, 0x68#8, 0x69#8, 0x6a#8, 0x6b#8, 0x6c#8, 0x6d#8, 0x6e#8, 0x68#8, 0x69#8, 0x6a#8, 0x6b#8,
    0x6c#8, 0x6d#8, 0x6e#8, 0x6f#8, 0x69#8, 0x6a#8, 0x6b#8, 0x6c#8, 0x6d#8, 0x6e#8, 0x6f#8, 0x70#8,
    0x6a#8, 0x6b#8, 0x6c#8, 0x6d#8, 0x6e#8, 0x6f#8, 0x70#8, 0x71#8, 0x6b#8, 0x6c#8, 0x6d#8, 0x6e#8,
    0x6f#8, 0x70#8, 0x71#8, 0x72#8, 0x6c#8, 0x6d#8, 0x6e#8, 0x6f#8, 0x70#8, 0x71#8, 0x72#8, 0x73#8,
    0x6d#8, 0x6e#8, 0x6f#8, 0x70#8, 0x71#8, 0x72#8, 0x73#8, 0x74#8, 0x6e#8, 0x6f#8, 0x70#8, 0x71#8,
    0x72#8, 0x73#8, 0x74#8, 0x75#8 ]

theorem sha384_vector_empty :
    sha384Bytes [] =
      [ 0x38#8, 0xb0#8, 0x60#8, 0xa7#8, 0x51#8, 0xac#8, 0x96#8, 0x38#8, 0x4c#8, 0xd9#8, 0x32#8, 0x7e#8,
        0xb1#8, 0xb1#8, 0xe3#8, 0x6a#8, 0x21#8, 0xfd#8, 0xb7#8, 0x11#8, 0x14#8, 0xbe#8, 0x07#8, 0x43#8,
        0x4c#8, 0x0c#8, 0xc7#8, 0xbf#8, 0x63#8, 0xf6#8, 0xe1#8, 0xda#8, 0x27#8, 0x4e#8, 0xde#8, 0xbf#8,
        0xe7#8, 0x6f#8, 0x65#8, 0xfb#8, 0xd5#8, 0x1a#8, 0xd2#8, 0xf1#8, 0x48#8, 0x98#8, 0xb9#8, 0x5b#8 ] := rfl

theorem sha384_vector_abc :
    sha384Bytes sha512VecAbc =
      [ 0xcb#8, 0x00#8, 0x75#8, 0x3f#8, 0x45#8, 0xa3#8, 0x5e#8, 0x8b#8, 0xb5#8, 0xa0#8, 0x3d#8, 0x69#8,
        0x9a#8, 0xc6#8, 0x50#8, 0x07#8, 0x27#8, 0x2c#8, 0x32#8, 0xab#8, 0x0e#8, 0xde#8, 0xd1#8, 0x63#8,
        0x1a#8, 0x8b#8, 0x60#8, 0x5a#8, 0x43#8, 0xff#8, 0x5b#8, 0xed#8, 0x80#8, 0x86#8, 0x07#8, 0x2b#8,
        0xa1#8, 0xe7#8, 0xcc#8, 0x23#8, 0x58#8, 0xba#8, 0xec#8, 0xa1#8, 0x34#8, 0xc8#8, 0x25#8, 0xa7#8 ] := rfl

theorem sha384_vector_two_block :
    sha384Bytes sha512VecTwoBlock =
      [ 0x09#8, 0x33#8, 0x0c#8, 0x33#8, 0xf7#8, 0x11#8, 0x47#8, 0xe8#8, 0x3d#8, 0x19#8, 0x2f#8, 0xc7#8,
        0x82#8, 0xcd#8, 0x1b#8, 0x47#8, 0x53#8, 0x11#8, 0x1b#8, 0x17#8, 0x3b#8, 0x3b#8, 0x05#8, 0xd2#8,
        0x2f#8, 0xa0#8, 0x80#8, 0x86#8, 0xe3#8, 0xb0#8, 0xf7#8, 0x12#8, 0xfc#8, 0xc7#8, 0xc7#8, 0x1a#8,
        0x55#8, 0x7e#8, 0x2d#8, 0xb9#8, 0x66#8, 0xc3#8, 0xe9#8, 0xfa#8, 0x91#8, 0x74#8, 0x60#8, 0x39#8 ] := rfl

theorem sha512_vector_empty :
    sha512Bytes [] =
      [ 0xcf#8, 0x83#8, 0xe1#8, 0x35#8, 0x7e#8, 0xef#8, 0xb8#8, 0xbd#8, 0xf1#8, 0x54#8, 0x28#8, 0x50#8,
        0xd6#8, 0x6d#8, 0x80#8, 0x07#8, 0xd6#8, 0x20#8, 0xe4#8, 0x05#8, 0x0b#8, 0x57#8, 0x15#8, 0xdc#8,
        0x83#8, 0xf4#8, 0xa9#8, 0x21#8, 0xd3#8, 0x6c#8, 0xe9#8, 0xce#8, 0x47#8, 0xd0#8, 0xd1#8, 0x3c#8,
        0x5d#8, 0x85#8, 0xf2#8, 0xb0#8, 0xff#8, 0x83#8, 0x18#8, 0xd2#8, 0x87#8, 0x7e#8, 0xec#8, 0x2f#8,
        0x63#8, 0xb9#8, 0x31#8, 0xbd#8, 0x47#8, 0x41#8, 0x7a#8, 0x81#8, 0xa5#8, 0x38#8, 0x32#8, 0x7a#8,
        0xf9#8, 0x27#8, 0xda#8, 0x3e#8 ] := rfl

theorem sha512_vector_abc :
    sha512Bytes sha512VecAbc =
      [ 0xdd#8, 0xaf#8, 0x35#8, 0xa1#8, 0x93#8, 0x61#8, 0x7a#8, 0xba#8, 0xcc#8, 0x41#8, 0x73#8, 0x49#8,
        0xae#8, 0x20#8, 0x41#8, 0x31#8, 0x12#8, 0xe6#8, 0xfa#8, 0x4e#8, 0x89#8, 0xa9#8, 0x7e#8, 0xa2#8,
        0x0a#8, 0x9e#8, 0xee#8, 0xe6#8, 0x4b#8, 0x55#8, 0xd3#8, 0x9a#8, 0x21#8, 0x92#8, 0x99#8, 0x2a#8,
        0x27#8, 0x4f#8, 0xc1#8, 0xa8#8, 0x36#8, 0xba#8, 0x3c#8, 0x23#8, 0xa3#8, 0xfe#8, 0xeb#8, 0xbd#8,
        0x45#8, 0x4d#8, 0x44#8, 0x23#8, 0x64#8, 0x3c#8, 0xe8#8, 0x0e#8, 0x2a#8, 0x9a#8, 0xc9#8, 0x4f#8,
        0xa5#8, 0x4c#8, 0xa4#8, 0x9f#8 ] := rfl

theorem sha512_vector_two_block :
    sha512Bytes sha512VecTwoBlock =
      [ 0x8e#8, 0x95#8, 0x9b#8, 0x75#8, 0xda#8, 0xe3#8, 0x13#8, 0xda#8, 0x8c#8, 0xf4#8, 0xf7#8, 0x28#8,
        0x14#8, 0xfc#8, 0x14#8, 0x3f#8, 0x8f#8, 0x77#8, 0x79#8, 0xc6#8, 0xeb#8, 0x9f#8, 0x7f#8, 0xa1#8,
        0x72#8, 0x99#8, 0xae#8, 0xad#8, 0xb6#8, 0x88#8, 0x90#8, 0x18#8, 0x50#8, 0x1d#8, 0x28#8, 0x9e#8,
        0x49#8, 0x00#8, 0xf7#8, 0xe4#8, 0x33#8, 0x1b#8, 0x99#8, 0xde#8, 0xc4#8, 0xb5#8, 0x43#8, 0x3a#8,
        0xc7#8, 0xd3#8, 0x29#8, 0xee#8, 0xb6#8, 0xdd#8, 0x26#8, 0x54#8, 0x5e#8, 0x96#8, 0xe5#8, 0x5b#8,
        0x87#8, 0x4b#8, 0xe9#8, 0x09#8 ] := rfl

def hmacSha512VecKey1 : List (BitVec 8) :=
  [ 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8,
    0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8 ]
def hmacSha512VecData1 : List (BitVec 8) :=
  [0x48#8, 0x69#8, 0x20#8, 0x54#8, 0x68#8, 0x65#8, 0x72#8, 0x65#8]
def hmacSha512VecKey2 : List (BitVec 8) :=
  [0x4a#8, 0x65#8, 0x66#8, 0x65#8]
def hmacSha512VecData2 : List (BitVec 8) :=
  [ 0x77#8, 0x68#8, 0x61#8, 0x74#8, 0x20#8, 0x64#8, 0x6f#8, 0x20#8, 0x79#8, 0x61#8, 0x20#8, 0x77#8,
    0x61#8, 0x6e#8, 0x74#8, 0x20#8, 0x66#8, 0x6f#8, 0x72#8, 0x20#8, 0x6e#8, 0x6f#8, 0x74#8, 0x68#8,
    0x69#8, 0x6e#8, 0x67#8, 0x3f#8 ]

theorem hmacSha384_vector_rfc4231_tc1 :
    hmacSha384 hmacSha512VecKey1 hmacSha512VecData1 =
      [ 0xaf#8, 0xd0#8, 0x39#8, 0x44#8, 0xd8#8, 0x48#8, 0x95#8, 0x62#8, 0x6b#8, 0x08#8, 0x25#8, 0xf4#8,
        0xab#8, 0x46#8, 0x90#8, 0x7f#8, 0x15#8, 0xf9#8, 0xda#8, 0xdb#8, 0xe4#8, 0x10#8, 0x1e#8, 0xc6#8,
        0x82#8, 0xaa#8, 0x03#8, 0x4c#8, 0x7c#8, 0xeb#8, 0xc5#8, 0x9c#8, 0xfa#8, 0xea#8, 0x9e#8, 0xa9#8,
        0x07#8, 0x6e#8, 0xde#8, 0x7f#8, 0x4a#8, 0xf1#8, 0x52#8, 0xe8#8, 0xb2#8, 0xfa#8, 0x9c#8, 0xb6#8 ] := rfl

theorem hmacSha384_vector_rfc4231_tc2 :
    hmacSha384 hmacSha512VecKey2 hmacSha512VecData2 =
      [ 0xaf#8, 0x45#8, 0xd2#8, 0xe3#8, 0x76#8, 0x48#8, 0x40#8, 0x31#8, 0x61#8, 0x7f#8, 0x78#8, 0xd2#8,
        0xb5#8, 0x8a#8, 0x6b#8, 0x1b#8, 0x9c#8, 0x7e#8, 0xf4#8, 0x64#8, 0xf5#8, 0xa0#8, 0x1b#8, 0x47#8,
        0xe4#8, 0x2e#8, 0xc3#8, 0x73#8, 0x63#8, 0x22#8, 0x44#8, 0x5e#8, 0x8e#8, 0x22#8, 0x40#8, 0xca#8,
        0x5e#8, 0x69#8, 0xe2#8, 0xc7#8, 0x8b#8, 0x32#8, 0x39#8, 0xec#8, 0xfa#8, 0xb2#8, 0x16#8, 0x49#8 ] := rfl

theorem hmacSha512_vector_rfc4231_tc1 :
    hmacSha512 hmacSha512VecKey1 hmacSha512VecData1 =
      [ 0x87#8, 0xaa#8, 0x7c#8, 0xde#8, 0xa5#8, 0xef#8, 0x61#8, 0x9d#8, 0x4f#8, 0xf0#8, 0xb4#8, 0x24#8,
        0x1a#8, 0x1d#8, 0x6c#8, 0xb0#8, 0x23#8, 0x79#8, 0xf4#8, 0xe2#8, 0xce#8, 0x4e#8, 0xc2#8, 0x78#8,
        0x7a#8, 0xd0#8, 0xb3#8, 0x05#8, 0x45#8, 0xe1#8, 0x7c#8, 0xde#8, 0xda#8, 0xa8#8, 0x33#8, 0xb7#8,
        0xd6#8, 0xb8#8, 0xa7#8, 0x02#8, 0x03#8, 0x8b#8, 0x27#8, 0x4e#8, 0xae#8, 0xa3#8, 0xf4#8, 0xe4#8,
        0xbe#8, 0x9d#8, 0x91#8, 0x4e#8, 0xeb#8, 0x61#8, 0xf1#8, 0x70#8, 0x2e#8, 0x69#8, 0x6c#8, 0x20#8,
        0x3a#8, 0x12#8, 0x68#8, 0x54#8 ] := rfl

theorem hmacSha512_vector_rfc4231_tc2 :
    hmacSha512 hmacSha512VecKey2 hmacSha512VecData2 =
      [ 0x16#8, 0x4b#8, 0x7a#8, 0x7b#8, 0xfc#8, 0xf8#8, 0x19#8, 0xe2#8, 0xe3#8, 0x95#8, 0xfb#8, 0xe7#8,
        0x3b#8, 0x56#8, 0xe0#8, 0xa3#8, 0x87#8, 0xbd#8, 0x64#8, 0x22#8, 0x2e#8, 0x83#8, 0x1f#8, 0xd6#8,
        0x10#8, 0x27#8, 0x0c#8, 0xd7#8, 0xea#8, 0x25#8, 0x05#8, 0x54#8, 0x97#8, 0x58#8, 0xbf#8, 0x75#8,
        0xc0#8, 0x5a#8, 0x99#8, 0x4a#8, 0x6d#8, 0x03#8, 0x4f#8, 0x65#8, 0xf8#8, 0xf0#8, 0xe6#8, 0xfd#8,
        0xca#8, 0xea#8, 0xb1#8, 0xa3#8, 0x4d#8, 0x4a#8, 0x6b#8, 0x4b#8, 0x63#8, 0x6e#8, 0x07#8, 0x0a#8,
        0x38#8, 0xbc#8, 0xe7#8, 0x37#8 ] := rfl

def hkdfSha384VecIkm : List (BitVec 8) :=
  [ 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8,
    0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8, 0x0b#8 ]
def hkdfSha384VecSalt : List (BitVec 8) :=
  [ 0x00#8, 0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8,
    0x08#8, 0x09#8, 0x0a#8, 0x0b#8, 0x0c#8 ]
def hkdfSha384VecInfo : List (BitVec 8) :=
  [ 0xf0#8, 0xf1#8, 0xf2#8, 0xf3#8, 0xf4#8, 0xf5#8, 0xf6#8, 0xf7#8, 0xf8#8, 0xf9#8 ]

theorem hkdfSha384_vector_extract :
    hkdfSha384Extract hkdfSha384VecSalt hkdfSha384VecIkm =
      [ 0x70#8, 0x4b#8, 0x39#8, 0x99#8, 0x07#8, 0x79#8, 0xce#8, 0x1d#8, 0xc5#8, 0x48#8, 0x05#8, 0x2c#8,
        0x7d#8, 0xc3#8, 0x9f#8, 0x30#8, 0x35#8, 0x70#8, 0xdd#8, 0x13#8, 0xfb#8, 0x39#8, 0xf7#8, 0xac#8,
        0xc5#8, 0x64#8, 0x68#8, 0x0b#8, 0xef#8, 0x80#8, 0xe8#8, 0xde#8, 0xc7#8, 0x0e#8, 0xe9#8, 0xa7#8,
        0xe1#8, 0xf3#8, 0xe2#8, 0x93#8, 0xef#8, 0x68#8, 0xec#8, 0xeb#8, 0x07#8, 0x2a#8, 0x5a#8, 0xde#8 ] := rfl

theorem hkdfSha384_vector_expand_42 :
    hkdfSha384 hkdfSha384VecSalt hkdfSha384VecIkm hkdfSha384VecInfo 42 =
      some [ 0x9b#8, 0x50#8, 0x97#8, 0xa8#8, 0x60#8, 0x38#8, 0xb8#8, 0x05#8, 0x30#8, 0x90#8, 0x76#8, 0xa4#8,
             0x4b#8, 0x3a#8, 0x9f#8, 0x38#8, 0x06#8, 0x3e#8, 0x25#8, 0xb5#8, 0x16#8, 0xdc#8, 0xbf#8, 0x36#8,
             0x9f#8, 0x39#8, 0x4c#8, 0xfa#8, 0xb4#8, 0x36#8, 0x85#8, 0xf7#8, 0x48#8, 0xb6#8, 0x45#8, 0x77#8,
             0x63#8, 0xe4#8, 0xf0#8, 0x20#8, 0x4f#8, 0xc5#8 ] := rfl

theorem hkdfSha384_vector_expand_60 :
    hkdfSha384 hkdfSha384VecSalt hkdfSha384VecIkm hkdfSha384VecInfo 60 =
      some [ 0x9b#8, 0x50#8, 0x97#8, 0xa8#8, 0x60#8, 0x38#8, 0xb8#8, 0x05#8, 0x30#8, 0x90#8, 0x76#8, 0xa4#8,
             0x4b#8, 0x3a#8, 0x9f#8, 0x38#8, 0x06#8, 0x3e#8, 0x25#8, 0xb5#8, 0x16#8, 0xdc#8, 0xbf#8, 0x36#8,
             0x9f#8, 0x39#8, 0x4c#8, 0xfa#8, 0xb4#8, 0x36#8, 0x85#8, 0xf7#8, 0x48#8, 0xb6#8, 0x45#8, 0x77#8,
             0x63#8, 0xe4#8, 0xf0#8, 0x20#8, 0x4f#8, 0xc5#8, 0xd9#8, 0x5d#8, 0x1d#8, 0xa3#8, 0xe6#8, 0x25#8,
             0x87#8, 0xb2#8, 0x2e#8, 0xb8#8, 0x94#8, 0x3d#8, 0x0f#8, 0xab#8, 0x6b#8, 0xb6#8, 0x31#8, 0xa2#8 ] := rfl

theorem tls13EncodeHkdfLabel384_vector_key :
    tls13EncodeHkdfLabel384 16 [0x6b#8, 0x65#8, 0x79#8] [] =
      some [ 0x00#8, 0x10#8, 0x09#8, 0x74#8, 0x6c#8, 0x73#8, 0x31#8, 0x33#8,
             0x20#8, 0x6b#8, 0x65#8, 0x79#8, 0x00#8 ] := rfl

theorem tls13EncodeHkdfLabel384_vector_iv :
    tls13EncodeHkdfLabel384 12 [0x69#8, 0x76#8] [] =
      some [ 0x00#8, 0x0c#8, 0x08#8, 0x74#8, 0x6c#8, 0x73#8, 0x31#8, 0x33#8,
             0x20#8, 0x69#8, 0x76#8, 0x00#8 ] := rfl

theorem tls13EncodeHkdfLabel384_vector_finished_ctx :
    tls13EncodeHkdfLabel384 48
      [0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x73#8, 0x68#8, 0x65#8, 0x64#8]
      [0x01#8, 0x02#8] =
      some [ 0x00#8, 0x30#8, 0x0e#8, 0x74#8, 0x6c#8, 0x73#8, 0x31#8, 0x33#8, 0x20#8, 0x66#8, 0x69#8, 0x6e#8,
             0x69#8, 0x73#8, 0x68#8, 0x65#8, 0x64#8, 0x02#8, 0x01#8, 0x02#8 ] := rfl

end BraceSec
