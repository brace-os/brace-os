set_option autoImplicit false

namespace BracePlatform

def avbMagic : BitVec 32 := 0x41564230#32
def bootRootAlgCnsa2LmsSha384 : BitVec 32 := 0x4C4D5333#32
def verityDigestBytes : Nat := 48
def verityBlockBytes : Nat := 4096
def maxAbBootTries : Nat := 3
def slotA : Nat := 0
def slotB : Nat := 1
def authMaxBioFails : Nat := 3
def authBioTimeoutHours : Nat := 48
def authPinBackoff5Sec : Nat := 30
def authPinBackoff10Sec : Nat := 3600
def authPinAutoWipeTries : Nat := 15

def merkleLeafTag : BitVec 8 := 0x00#8
def merkleNodeRightTag : BitVec 8 := 0x01#8
def merkleNodeLeftTag : BitVec 8 := 0x02#8
def maxMerkleDepth : Nat := 32
def maxU32 : Nat := 4294967295
def maxU64 : Nat := 18446744073709551615

def isValidSlot (s : Nat) : Bool :=
  s == slotA || s == slotB

def alternateSlot (s : Nat) : Nat :=
  if s == slotA then slotB else slotA

theorem avbMagic_toNat : avbMagic.toNat = 0x41564230 := by
  decide

theorem bootRootAlgCnsa2LmsSha384_toNat : bootRootAlgCnsa2LmsSha384.toNat = 0x4C4D5333 := by
  decide

theorem verityDigestBytes_eq_48 : verityDigestBytes = 48 := rfl

inductive BootRootAlgDecision where
  | ok
  | errClassicalCryptoForbidden
  deriving DecidableEq, Repr

def verifyBootRootAlgCnsa2 (algId : BitVec 32) : BootRootAlgDecision :=
  if algId == bootRootAlgCnsa2LmsSha384 then
    BootRootAlgDecision.ok
  else
    BootRootAlgDecision.errClassicalCryptoForbidden

theorem verifyBootRootAlgCnsa2_accept_iff (algId : BitVec 32) :
    verifyBootRootAlgCnsa2 algId = BootRootAlgDecision.ok ↔
      algId = bootRootAlgCnsa2LmsSha384 := by
  unfold verifyBootRootAlgCnsa2
  by_cases h : algId = bootRootAlgCnsa2LmsSha384
  · simp [h]
  · simp [h]

theorem verifyBootRootAlgCnsa2_rejects_classical (algId : BitVec 32)
    (hne : algId ≠ bootRootAlgCnsa2LmsSha384) :
    verifyBootRootAlgCnsa2 algId = BootRootAlgDecision.errClassicalCryptoForbidden := by
  unfold verifyBootRootAlgCnsa2
  simp [hne]

theorem witness_bootRootAlg_rejects_classical_ids :
    verifyBootRootAlgCnsa2 bootRootAlgCnsa2LmsSha384 = BootRootAlgDecision.ok ∧
    verifyBootRootAlgCnsa2 0x52534132#32 = BootRootAlgDecision.errClassicalCryptoForbidden ∧
    verifyBootRootAlgCnsa2 0x45434453#32 = BootRootAlgDecision.errClassicalCryptoForbidden ∧
    verifyBootRootAlgCnsa2 0x45443235#32 = BootRootAlgDecision.errClassicalCryptoForbidden := by
  decide

abbrev Digest384 := BitVec 384

theorem slots_distinct : slotA ≠ slotB := by
  decide

theorem alternateSlot_valid (s : Nat) (h : isValidSlot s = true) :
    isValidSlot (alternateSlot s) = true := by
  unfold isValidSlot at h ⊢
  unfold alternateSlot
  simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
  cases h with
  | inl ha =>
    subst ha
    right
    rfl
  | inr hb =>
    subst hb
    left
    rfl

theorem alternateSlot_ne_self (s : Nat) (h : isValidSlot s = true) :
    alternateSlot s ≠ s := by
  unfold isValidSlot at h
  unfold alternateSlot
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  cases h with
  | inl ha =>
    subst ha
    decide
  | inr hb =>
    subst hb
    decide

theorem alternateSlot_involutive (s : Nat) (h : isValidSlot s = true) :
    alternateSlot (alternateSlot s) = s := by
  unfold isValidSlot at h
  unfold alternateSlot
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  cases h with
  | inl ha =>
    subst ha
    decide
  | inr hb =>
    subst hb
    decide

theorem verityBlockBytes_sector_aligned :
    verityBlockBytes = 4096 ∧ verityBlockBytes % 512 = 0 := by
  decide

theorem pin_backoff_constants_ordered :
    0 < authPinBackoff5Sec ∧ authPinBackoff5Sec < authPinBackoff10Sec := by
  decide

abbrev LeafHashFn := BitVec 8 → Digest384 → Digest384
abbrev NodeHashFn := BitVec 8 → Digest384 → Digest384 → Digest384

def CollisionFree (hashLeaf : LeafHashFn) (hashNode : NodeHashFn) : Prop :=
  (∀ t1 t2 x1 x2, hashLeaf t1 x1 = hashLeaf t2 x2 → t1 = t2 ∧ x1 = x2) ∧
  (∀ t1 t2 a1 b1 a2 b2, hashNode t1 a1 b1 = hashNode t2 a2 b2 → t1 = t2 ∧ a1 = a2 ∧ b1 = b2) ∧
  (∀ t1 t2 x a b, hashLeaf t1 x ≠ hashNode t2 a b)

structure AvbHeader where
  magic : BitVec 32
  rollbackIdx : Nat
  rootHash : Digest384
  signatureValid : Bool
  deriving DecidableEq, Repr

structure MerkleStep where
  sibling : Digest384
  siblingOnRight : Bool
  deriving DecidableEq, Repr

structure VerityBlockCheck where
  header : AvbHeader
  blockSize : Nat
  blockIndex : Nat
  blockHash : Digest384
  expectedLeaf : Digest384
  steps : List MerkleStep
  deriving DecidableEq, Repr

inductive VerityDecision where
  | accept
  | rejectBadMagic
  | rejectUnsignedRoot
  | rejectRollback
  | rejectBadBlockSize
  | rejectBadDepth
  | rejectBadIndex
  | rejectInvalidProof
  | rejectHashMismatch
  deriving DecidableEq, Repr

def verifyAvbHeader (h : AvbHeader) (hwFuseIdx : Nat) : Bool :=
  h.magic == avbMagic && h.signatureValid && decide (h.rollbackIdx ≥ hwFuseIdx)

def verifyVerityBlock (rootSignedOk : Bool) (blockHash expectedLeaf : Digest384) : Bool :=
  rootSignedOk && (blockHash == expectedLeaf)

def pathMatchesIndex (idx : Nat) (steps : List MerkleStep) : Bool :=
  match steps with
  | [] => idx == 0
  | step :: rest =>
    step.siblingOnRight == (idx % 2 == 0) && pathMatchesIndex (idx / 2) rest

def nodeTagFor (siblingOnRight : Bool) : BitVec 8 :=
  if siblingOnRight then merkleNodeRightTag else merkleNodeLeftTag

def foldMerkleNodes (hashNode : NodeHashFn) (current : Digest384) (steps : List MerkleStep) : Digest384 :=
  match steps with
  | [] => current
  | step :: rest =>
    let next :=
      if step.siblingOnRight then
        hashNode merkleNodeRightTag current step.sibling
      else
        hashNode merkleNodeLeftTag step.sibling current
    foldMerkleNodes hashNode next rest

def foldMerklePath (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (blockHash : Digest384) (steps : List MerkleStep) : Digest384 :=
  foldMerkleNodes hashNode (hashLeaf merkleLeafTag blockHash) steps

def foldMerkleRev (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (blockHash : Digest384) (steps : List MerkleStep) : Digest384 :=
  match steps with
  | [] => hashLeaf merkleLeafTag blockHash
  | step :: rest =>
    let child := foldMerkleRev hashLeaf hashNode blockHash rest
    if step.siblingOnRight then
      hashNode merkleNodeRightTag child step.sibling
    else
      hashNode merkleNodeLeftTag step.sibling child

def foldMerklePathTop (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (blockHash : Digest384) (steps : List MerkleStep) : Digest384 :=
  foldMerklePath hashLeaf hashNode blockHash steps

def verifyMerkleBlock (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (rootSignedOk : Bool) (trustedRoot blockHash : Digest384)
    (blockIndex : Nat) (steps : List MerkleStep) : Bool :=
  rootSignedOk &&
  decide (steps.length ≤ maxMerkleDepth) &&
  pathMatchesIndex blockIndex steps &&
  (foldMerklePathTop hashLeaf hashNode blockHash steps == trustedRoot)

def verifyVerityBlockFull (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck) : VerityDecision :=
  if c.header.magic != avbMagic then
    VerityDecision.rejectBadMagic
  else if !c.header.signatureValid then
    VerityDecision.rejectUnsignedRoot
  else if c.header.rollbackIdx < hwFuseIdx then
    VerityDecision.rejectRollback
  else if c.blockSize != verityBlockBytes then
    VerityDecision.rejectBadBlockSize
  else if c.steps.length > maxMerkleDepth then
    VerityDecision.rejectBadDepth
  else if !pathMatchesIndex c.blockIndex c.steps then
    VerityDecision.rejectBadIndex
  else if foldMerklePathTop hashLeaf hashNode c.blockHash c.steps != c.header.rootHash then
    VerityDecision.rejectInvalidProof
  else if c.blockHash != c.expectedLeaf then
    VerityDecision.rejectHashMismatch
  else
    VerityDecision.accept

theorem merkle_domain_tags_distinct :
    merkleLeafTag ≠ merkleNodeRightTag ∧
    merkleLeafTag ≠ merkleNodeLeftTag ∧
    merkleNodeRightTag ≠ merkleNodeLeftTag := by
  decide

theorem verifyVerityBlock_iff (rootSignedOk : Bool) (blockHash expectedLeaf : Digest384) :
    verifyVerityBlock rootSignedOk blockHash expectedLeaf = true ↔
      rootSignedOk = true ∧ blockHash = expectedLeaf := by
  unfold verifyVerityBlock
  simp only [Bool.and_eq_true, beq_iff_eq]

theorem verifyVerityBlock_rejects_unsigned (blockHash expectedLeaf : Digest384) :
    verifyVerityBlock false blockHash expectedLeaf = false := by
  unfold verifyVerityBlock
  rfl

theorem verifyVerityBlock_rejects_hash_mismatch (rootSignedOk : Bool)
    (h1 h2 : Digest384) (hne : h1 ≠ h2) :
    verifyVerityBlock rootSignedOk h1 h2 = false := by
  unfold verifyVerityBlock
  have hbeq : (h1 == h2) = false := beq_false_of_ne hne
  rw [hbeq, Bool.and_false]

theorem pathMatchesIndex_injective (steps : List MerkleStep) :
    ∀ idx1 idx2 : Nat,
      pathMatchesIndex idx1 steps = true →
      pathMatchesIndex idx2 steps = true →
      idx1 = idx2 := by
  induction steps with
  | nil =>
    intro idx1 idx2 h1 h2
    unfold pathMatchesIndex at h1 h2
    simp only [beq_iff_eq] at h1 h2
    rw [h1, h2]
  | cons step rest ih =>
    intro idx1 idx2 h1 h2
    unfold pathMatchesIndex at h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    have hdiv : idx1 / 2 = idx2 / 2 := ih (idx1 / 2) (idx2 / 2) h1.2 h2.2
    have hmod_bool : (idx1 % 2 == 0) = (idx2 % 2 == 0) := by
      rw [← h1.1, ← h2.1]
    have hmod : idx1 % 2 = idx2 % 2 := by
      have hm1 : idx1 % 2 = 0 ∨ idx1 % 2 = 1 := Nat.mod_two_eq_zero_or_one idx1
      have hm2 : idx2 % 2 = 0 ∨ idx2 % 2 = 1 := Nat.mod_two_eq_zero_or_one idx2
      cases hm1 with
      | inl z1 =>
        cases hm2 with
        | inl z2 => rw [z1, z2]
        | inr o2 => simp [z1, o2] at hmod_bool
      | inr o1 =>
        cases hm2 with
        | inl z2 => simp [o1, z2] at hmod_bool
        | inr o2 => rw [o1, o2]
    omega

private theorem foldMerkleNodes_snoc (hashNode : NodeHashFn)
    (cur : Digest384) (steps : List MerkleStep) (s : MerkleStep) :
    foldMerkleNodes hashNode cur (steps ++ [s]) =
      if s.siblingOnRight then
        hashNode merkleNodeRightTag (foldMerkleNodes hashNode cur steps) s.sibling
      else
        hashNode merkleNodeLeftTag s.sibling (foldMerkleNodes hashNode cur steps) := by
  induction steps generalizing cur with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, foldMerkleNodes]
    exact ih _

theorem foldMerklePath_eq_rev_rev (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (blockHash : Digest384) (rs : List MerkleStep) :
    foldMerklePath hashLeaf hashNode blockHash rs.reverse =
      foldMerkleRev hashLeaf hashNode blockHash rs := by
  unfold foldMerklePath
  induction rs with
  | nil => rfl
  | cons s tl ih =>
    rw [List.reverse_cons, foldMerkleNodes_snoc, foldMerkleRev, ih]

theorem foldMerklePath_eq_rev (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (blockHash : Digest384) (steps : List MerkleStep) :
    foldMerklePath hashLeaf hashNode blockHash steps =
      foldMerkleRev hashLeaf hashNode blockHash steps.reverse := by
  have h := foldMerklePath_eq_rev_rev hashLeaf hashNode blockHash steps.reverse
  rwa [List.reverse_reverse] at h

private theorem foldMerkleRev_collision_resistant
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hcf : CollisionFree hashLeaf hashNode) :
    ∀ (steps1 steps2 : List MerkleStep) (b1 b2 : Digest384),
      foldMerkleRev hashLeaf hashNode b1 steps1 =
      foldMerkleRev hashLeaf hashNode b2 steps2 →
      b1 = b2 ∧ steps1 = steps2 := by
  intro steps1
  induction steps1 with
  | nil =>
    intro steps2 b1 b2 heq
    cases steps2 with
    | nil =>
      unfold foldMerkleRev at heq
      exact ⟨(hcf.1 _ _ _ _ heq).2, rfl⟩
    | cons s2 r2 =>
      unfold foldMerkleRev at heq
      cases hs2 : s2.siblingOnRight <;> simp [hs2] at heq
      · exact absurd heq (hcf.2.2 _ _ _ _ _)
      · exact absurd heq (hcf.2.2 _ _ _ _ _)
  | cons s1 r1 ih =>
    intro steps2 b1 b2 heq
    cases steps2 with
    | nil =>
      unfold foldMerkleRev at heq
      cases hs1 : s1.siblingOnRight <;> simp [hs1] at heq
      · exact absurd heq.symm (hcf.2.2 _ _ _ _ _)
      · exact absurd heq.symm (hcf.2.2 _ _ _ _ _)
    | cons s2 r2 =>
      unfold foldMerkleRev at heq
      cases hs1 : s1.siblingOnRight <;> cases hs2 : s2.siblingOnRight <;>
        simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true] at heq
      · have hpair := hcf.2.1 _ _ _ _ _ _ heq
        have ⟨hb, hr⟩ := ih r2 b1 b2 hpair.2.2
        have hs : s1 = s2 := by
          cases s1
          cases s2
          simp only at hs1 hs2 hpair
          subst hs1
          subst hs2
          rw [hpair.2.1]
        exact ⟨hb, by rw [hs, hr]⟩
      · have hpair := hcf.2.1 _ _ _ _ _ _ heq
        have htag : merkleNodeLeftTag = merkleNodeRightTag := hpair.1
        exact absurd htag merkle_domain_tags_distinct.2.2.symm
      · have hpair := hcf.2.1 _ _ _ _ _ _ heq
        have htag : merkleNodeRightTag = merkleNodeLeftTag := hpair.1
        exact absurd htag merkle_domain_tags_distinct.2.2
      · have hpair := hcf.2.1 _ _ _ _ _ _ heq
        have ⟨hb, hr⟩ := ih r2 b1 b2 hpair.2.1
        have hs : s1 = s2 := by
          cases s1
          cases s2
          simp only at hs1 hs2 hpair
          subst hs1
          subst hs2
          rw [hpair.2.2]
        exact ⟨hb, by rw [hs, hr]⟩

theorem foldMerklePathTop_collision_resistant
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hcf : CollisionFree hashLeaf hashNode) :
    ∀ (steps1 steps2 : List MerkleStep) (b1 b2 : Digest384),
      foldMerklePathTop hashLeaf hashNode b1 steps1 =
      foldMerklePathTop hashLeaf hashNode b2 steps2 →
      b1 = b2 ∧ steps1 = steps2 := by
  intro steps1 steps2 b1 b2 heq
  unfold foldMerklePathTop at heq
  rw [foldMerklePath_eq_rev, foldMerklePath_eq_rev] at heq
  have ⟨hb, hrev⟩ := foldMerkleRev_collision_resistant hashLeaf hashNode hcf steps1.reverse steps2.reverse b1 b2 heq
  exact ⟨hb, List.reverse_inj.mp hrev⟩

theorem verifyMerkleBlock_sound_against_tamper
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hcf : CollisionFree hashLeaf hashNode)
    (rootSignedOk : Bool) (hSigned : rootSignedOk = true)
    (trustedRoot b1 b2 : Digest384)
    (idx1 idx2 : Nat)
    (steps1 steps2 : List MerkleStep)
    (h1 : verifyMerkleBlock hashLeaf hashNode rootSignedOk trustedRoot b1 idx1 steps1 = true)
    (h2 : verifyMerkleBlock hashLeaf hashNode rootSignedOk trustedRoot b2 idx2 steps2 = true) :
    b1 = b2 ∧ steps1 = steps2 ∧ idx1 = idx2 := by
  unfold verifyMerkleBlock at h1 h2
  simp only [hSigned, Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
  have hroot : foldMerklePathTop hashLeaf hashNode b1 steps1 =
               foldMerklePathTop hashLeaf hashNode b2 steps2 := by
    rw [h1.2, h2.2]
  have ⟨hb, hst⟩ := foldMerklePathTop_collision_resistant hashLeaf hashNode hcf steps1 steps2 b1 b2 hroot
  subst hst
  have hidx := pathMatchesIndex_injective steps1 idx1 idx2 h1.1.2 h2.1.2
  exact ⟨hb, rfl, hidx⟩

theorem verifyMerkleBlock_rejects_unsigned
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (trustedRoot blockHash : Digest384) (idx : Nat) (steps : List MerkleStep) :
    verifyMerkleBlock hashLeaf hashNode false trustedRoot blockHash idx steps = false := by
  unfold verifyMerkleBlock
  rfl

theorem verifyVerityBlockFull_accept_iff
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.accept ↔
      c.header.magic = avbMagic ∧
      c.header.signatureValid = true ∧
      c.header.rollbackIdx ≥ hwFuseIdx ∧
      c.blockSize = verityBlockBytes ∧
      c.steps.length ≤ maxMerkleDepth ∧
      pathMatchesIndex c.blockIndex c.steps = true ∧
      foldMerklePathTop hashLeaf hashNode c.blockHash c.steps = c.header.rootHash ∧
      c.blockHash = c.expectedLeaf := by
  unfold verifyVerityBlockFull
  by_cases hm : c.header.magic = avbMagic
  · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases hs : c.header.signatureValid
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : c.header.rollbackIdx < hwFuseIdx
      · simp [hr]; omega
      · have hge : c.header.rollbackIdx ≥ hwFuseIdx := Nat.le_of_not_lt hr
        simp only [hr, ↓reduceIte]
        by_cases hb : c.blockSize = verityBlockBytes
        · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hd : c.steps.length > maxMerkleDepth
          · simp [hd]; omega
          · have hdle : c.steps.length ≤ maxMerkleDepth := Nat.le_of_not_lt hd
            simp only [hd, ↓reduceIte]
            cases hi : pathMatchesIndex c.blockIndex c.steps
            · simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hp : foldMerklePathTop hashLeaf hashNode c.blockHash c.steps = c.header.rootHash
              · simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                by_cases hh : c.blockHash = c.expectedLeaf
                · simp [hh, hge, hdle]
                · have hne : (c.blockHash != c.expectedLeaf) = true := bne_iff_ne.mpr hh
                  simp [hne, hh]
              · have hne : (foldMerklePathTop hashLeaf hashNode c.blockHash c.steps != c.header.rootHash) = true :=
                  bne_iff_ne.mpr hp
                simp [hne, hp]
        · have hne : (c.blockSize != verityBlockBytes) = true := bne_iff_ne.mpr hb
          simp [hne, hb]
  · have hne : (c.header.magic != avbMagic) = true := bne_iff_ne.mpr hm
    simp [hne, hm]

theorem verifyVerityBlockFull_implies_basic
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (h : verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.accept) :
    verifyVerityBlock c.header.signatureValid c.blockHash c.expectedLeaf = true := by
  have ⟨_, hs, _, _, _, _, _, hh⟩ := (verifyVerityBlockFull_accept_iff hashLeaf hashNode hwFuseIdx c).mp h
  exact (verifyVerityBlock_iff _ _ _).mpr ⟨hs, hh⟩

theorem verifyVerityBlockFull_implies_avbHeader
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (h : verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.accept) :
    verifyAvbHeader c.header hwFuseIdx = true := by
  have ⟨hm, hs, hr, _, _, _, _, _⟩ := (verifyVerityBlockFull_accept_iff hashLeaf hashNode hwFuseIdx c).mp h
  unfold verifyAvbHeader
  simp [hm, hs, hr]

theorem verifyVerityBlockFull_implies_merkle
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (h : verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.accept) :
    verifyMerkleBlock hashLeaf hashNode c.header.signatureValid c.header.rootHash
      c.blockHash c.blockIndex c.steps = true := by
  have ⟨_, hs, _, _, hd, hi, hp, _⟩ := (verifyVerityBlockFull_accept_iff hashLeaf hashNode hwFuseIdx c).mp h
  unfold verifyMerkleBlock
  simp [hs, hd, hi, hp]

theorem verifyVerityBlockFull_rejects_bad_magic
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic ≠ avbMagic) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectBadMagic := by
  unfold verifyVerityBlockFull
  have hne : (c.header.magic != avbMagic) = true := bne_iff_ne.mpr hm
  simp [hne]

theorem verifyVerityBlockFull_rejects_unsigned
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic = avbMagic) (hs : c.header.signatureValid = false) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectUnsignedRoot := by
  unfold verifyVerityBlockFull
  simp [hm, hs]

theorem verifyVerityBlockFull_rejects_rollback
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic = avbMagic) (hs : c.header.signatureValid = true)
    (hr : c.header.rollbackIdx < hwFuseIdx) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectRollback := by
  unfold verifyVerityBlockFull
  simp [hm, hs, hr]

theorem verifyVerityBlockFull_rejects_bad_block_size
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic = avbMagic) (hs : c.header.signatureValid = true)
    (hr : c.header.rollbackIdx ≥ hwFuseIdx)
    (hb : c.blockSize ≠ verityBlockBytes) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectBadBlockSize := by
  unfold verifyVerityBlockFull
  have hnlt : ¬ (c.header.rollbackIdx < hwFuseIdx) := Nat.not_lt_of_ge hr
  have hne : (c.blockSize != verityBlockBytes) = true := bne_iff_ne.mpr hb
  simp [hm, hs, hnlt, hne]

theorem verifyVerityBlockFull_rejects_bad_depth
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic = avbMagic) (hs : c.header.signatureValid = true)
    (hr : c.header.rollbackIdx ≥ hwFuseIdx)
    (hb : c.blockSize = verityBlockBytes)
    (hd : c.steps.length > maxMerkleDepth) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectBadDepth := by
  unfold verifyVerityBlockFull
  have hnlt : ¬ (c.header.rollbackIdx < hwFuseIdx) := Nat.not_lt_of_ge hr
  simp [hm, hs, hnlt, hb, hd]

theorem verifyVerityBlockFull_rejects_bad_index
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic = avbMagic) (hs : c.header.signatureValid = true)
    (hr : c.header.rollbackIdx ≥ hwFuseIdx)
    (hb : c.blockSize = verityBlockBytes)
    (hd : c.steps.length ≤ maxMerkleDepth)
    (hi : pathMatchesIndex c.blockIndex c.steps = false) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectBadIndex := by
  unfold verifyVerityBlockFull
  have hnlt : ¬ (c.header.rollbackIdx < hwFuseIdx) := Nat.not_lt_of_ge hr
  have hng : ¬ (c.steps.length > maxMerkleDepth) := Nat.not_lt_of_ge hd
  simp [hm, hs, hnlt, hb, hng, hi]

theorem verifyVerityBlockFull_rejects_invalid_proof
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic = avbMagic) (hs : c.header.signatureValid = true)
    (hr : c.header.rollbackIdx ≥ hwFuseIdx)
    (hb : c.blockSize = verityBlockBytes)
    (hd : c.steps.length ≤ maxMerkleDepth)
    (hi : pathMatchesIndex c.blockIndex c.steps = true)
    (hp : foldMerklePathTop hashLeaf hashNode c.blockHash c.steps ≠ c.header.rootHash) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectInvalidProof := by
  unfold verifyVerityBlockFull
  have hnlt : ¬ (c.header.rollbackIdx < hwFuseIdx) := Nat.not_lt_of_ge hr
  have hng : ¬ (c.steps.length > maxMerkleDepth) := Nat.not_lt_of_ge hd
  have hne : (foldMerklePathTop hashLeaf hashNode c.blockHash c.steps != c.header.rootHash) = true :=
    bne_iff_ne.mpr hp
  simp [hm, hs, hnlt, hb, hng, hi, hne]

theorem verifyVerityBlockFull_rejects_leaf_swap
    (hashLeaf : LeafHashFn) (hashNode : NodeHashFn)
    (hwFuseIdx : Nat) (c : VerityBlockCheck)
    (hm : c.header.magic = avbMagic) (hs : c.header.signatureValid = true)
    (hr : c.header.rollbackIdx ≥ hwFuseIdx)
    (hb : c.blockSize = verityBlockBytes)
    (hd : c.steps.length ≤ maxMerkleDepth)
    (hi : pathMatchesIndex c.blockIndex c.steps = true)
    (hp : foldMerklePathTop hashLeaf hashNode c.blockHash c.steps = c.header.rootHash)
    (hh : c.blockHash ≠ c.expectedLeaf) :
    verifyVerityBlockFull hashLeaf hashNode hwFuseIdx c = VerityDecision.rejectHashMismatch := by
  unfold verifyVerityBlockFull
  have hnlt : ¬ (c.header.rollbackIdx < hwFuseIdx) := Nat.not_lt_of_ge hr
  have hng : ¬ (c.steps.length > maxMerkleDepth) := Nat.not_lt_of_ge hd
  have hne : (c.blockHash != c.expectedLeaf) = true := bne_iff_ne.mpr hh
  simp [hm, hs, hnlt, hb, hng, hi, hp, hne]

def testLeafHash (tag : BitVec 8) (x : Digest384) : Digest384 :=
  (tag.zeroExtend 384) ^^^ x

def testNodeHash (tag : BitVec 8) (a b : Digest384) : Digest384 :=
  (tag.zeroExtend 384) ^^^ (a.rotateLeft 7) ^^^ (b.rotateLeft 13)

theorem witness_verityFull_rejects_forged_rollback :
    let forgedHeader : AvbHeader := {
      magic := avbMagic, rollbackIdx := 0, rootHash := 1#384, signatureValid := true
    }
    let c : VerityBlockCheck := {
      header := forgedHeader, blockSize := verityBlockBytes, blockIndex := 0,
      blockHash := 1#384, expectedLeaf := 1#384, steps := []
    }
    verifyVerityBlockFull testLeafHash testNodeHash 5 c = VerityDecision.rejectRollback := by
  decide

theorem witness_verityFull_rejects_wrong_rootHash :
    let badHeader : AvbHeader := {
      magic := avbMagic, rollbackIdx := 5, rootHash := 99#384, signatureValid := true
    }
    let c : VerityBlockCheck := {
      header := badHeader, blockSize := verityBlockBytes, blockIndex := 0,
      blockHash := 1#384, expectedLeaf := 1#384, steps := []
    }
    verifyVerityBlockFull testLeafHash testNodeHash 5 c = VerityDecision.rejectInvalidProof := by
  decide

theorem witness_verityFull_accepts_valid_root :
    let goodHeader : AvbHeader := {
      magic := avbMagic, rollbackIdx := 5, rootHash := testLeafHash merkleLeafTag 42#384, signatureValid := true
    }
    let c : VerityBlockCheck := {
      header := goodHeader, blockSize := verityBlockBytes, blockIndex := 0,
      blockHash := 42#384, expectedLeaf := 42#384, steps := []
    }
    verifyVerityBlockFull testLeafHash testNodeHash 5 c = VerityDecision.accept := by
  decide

theorem verifyAvbHeader_iff (h : AvbHeader) (hwFuseIdx : Nat) :
    verifyAvbHeader h hwFuseIdx = true ↔
      h.magic = avbMagic ∧ h.signatureValid = true ∧ h.rollbackIdx ≥ hwFuseIdx := by
  unfold verifyAvbHeader
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem verifyAvbHeader_rejects_downgrade (h : AvbHeader) (hwFuseIdx : Nat)
    (hlow : h.rollbackIdx < hwFuseIdx) :
    verifyAvbHeader h hwFuseIdx = false := by
  unfold verifyAvbHeader
  have hdec : decide (h.rollbackIdx ≥ hwFuseIdx) = false :=
    decide_eq_false (Nat.not_le_of_gt hlow)
  rw [hdec, Bool.and_false]

theorem avb_downgrade_attack_witness :
    verifyAvbHeader ⟨avbMagic, 4, 0xaaaa0000bbbb1111#384, true⟩ 5 = false := by
  decide

structure SlotMeta where
  bootable : Bool
  verified : Bool
  successful : Bool
  triesRemaining : Nat
  rollbackIdx : Nat
  deriving DecidableEq, Repr

structure BootState where
  slotAMeta : SlotMeta
  slotBMeta : SlotMeta
  activeSlot : Nat
  hwFuseIdx : Nat
  deriving DecidableEq, Repr

def SlotMetaU32Valid (m : SlotMeta) : Prop :=
  m.triesRemaining ≤ maxAbBootTries ∧ m.rollbackIdx ≤ maxU32

def BootStateU32Valid (st : BootState) : Prop :=
  isValidSlot st.activeSlot = true ∧
  st.hwFuseIdx ≤ maxU32 ∧
  SlotMetaU32Valid st.slotAMeta ∧
  SlotMetaU32Valid st.slotBMeta

inductive BootOutcome where
  | bootSlot (slot : Nat) (nextState : BootState)
  | fallbackToSlot (fromSlot : Nat) (toSlot : Nat) (nextState : BootState)
  | haltNoBootableSlot (nextState : BootState)
  deriving DecidableEq, Repr

def getSlot (st : BootState) (s : Nat) : SlotMeta :=
  if s == slotA then st.slotAMeta else st.slotBMeta

def setSlot (st : BootState) (s : Nat) (m : SlotMeta) : BootState :=
  if s == slotA then { st with slotAMeta := m } else { st with slotBMeta := m }

def slotEligible (m : SlotMeta) (hwFuseIdx : Nat) : Bool :=
  m.bootable &&
  m.verified &&
  decide (m.rollbackIdx ≥ hwFuseIdx) &&
  (m.successful || decide (m.triesRemaining > 0))

def slotCanPromote (m : SlotMeta) (hwFuseIdx : Nat) : Bool :=
  m.bootable &&
  m.verified &&
  decide (m.rollbackIdx ≥ hwFuseIdx)

theorem slotEligible_implies_slotCanPromote (m : SlotMeta) (hwFuseIdx : Nat)
    (h : slotEligible m hwFuseIdx = true) :
    slotCanPromote m hwFuseIdx = true := by
  unfold slotEligible at h
  unfold slotCanPromote
  simp only [Bool.and_eq_true] at h ⊢
  exact h.1

def consumeTry (m : SlotMeta) : SlotMeta :=
  if m.successful then
    m
  else if m.triesRemaining > 0 then
    { m with triesRemaining := m.triesRemaining - 1 }
  else
    m

def selectBootSlot (st : BootState) : BootOutcome :=
  if !isValidSlot st.activeSlot then
    BootOutcome.haltNoBootableSlot st
  else
    let cur := st.activeSlot
    let curMeta := getSlot st cur
    if slotEligible curMeta st.hwFuseIdx then
      let nextMeta := consumeTry curMeta
      let nextState := setSlot st cur nextMeta
      BootOutcome.bootSlot cur nextState
    else
      let alt := alternateSlot cur
      let altMeta := getSlot st alt
      if slotEligible altMeta st.hwFuseIdx then
        let nextAltMeta := consumeTry altMeta
        let nextState := setSlot { st with activeSlot := alt } alt nextAltMeta
        BootOutcome.fallbackToSlot cur alt nextState
      else
        BootOutcome.haltNoBootableSlot st

def outcomeState (o : BootOutcome) : BootState :=
  match o with
  | BootOutcome.bootSlot _ ns => ns
  | BootOutcome.fallbackToSlot _ _ ns => ns
  | BootOutcome.haltNoBootableSlot ns => ns

def markBootSuccessfulAttested (st : BootState) (postBootHealthy : Bool) : BootState :=
  if !postBootHealthy then
    st
  else if !isValidSlot st.activeSlot then
    st
  else
    let cur := st.activeSlot
    let curMeta := getSlot st cur
    if slotCanPromote curMeta st.hwFuseIdx then
      let promoted : SlotMeta := { curMeta with successful := true, triesRemaining := maxAbBootTries }
      let nextFuse := Nat.max st.hwFuseIdx curMeta.rollbackIdx
      { setSlot st cur promoted with hwFuseIdx := nextFuse }
    else
      st

def markBootSuccessful (st : BootState) : BootState :=
  markBootSuccessfulAttested st true

def stageUpdate (st : BootState) (newRollbackIdx : Nat) (verified : Bool) : BootState :=
  if !isValidSlot st.activeSlot then
    st
  else if !verified then
    st
  else if newRollbackIdx < st.hwFuseIdx then
    st
  else if newRollbackIdx < (getSlot st st.activeSlot).rollbackIdx then
    st
  else if (getSlot st (alternateSlot st.activeSlot)).verified &&
      newRollbackIdx < (getSlot st (alternateSlot st.activeSlot)).rollbackIdx then
    st
  else if newRollbackIdx > maxU32 then
    st
  else
    let target := alternateSlot st.activeSlot
    let staged : SlotMeta := {
      bootable := true,
      verified := true,
      successful := false,
      triesRemaining := maxAbBootTries,
      rollbackIdx := newRollbackIdx
    }
    setSlot { st with activeSlot := target } target staged

def runBoots (n : Nat) (st : BootState) : BootOutcome :=
  match n with
  | 0 => BootOutcome.haltNoBootableSlot st
  | 1 => selectBootSlot st
  | k + 1 => runBoots k (outcomeState (selectBootSlot st))

def runBootsState (n : Nat) (st : BootState) : BootState :=
  match n with
  | 0 => st
  | k + 1 => runBootsState k (outcomeState (selectBootSlot st))

inductive BootOp where
  | boot
  | markOk (healthy : Bool)
  | stage (newRollbackIdx : Nat) (verified : Bool)
  deriving DecidableEq, Repr

def stepBootOp (st : BootState) (op : BootOp) : BootState :=
  match op with
  | .boot => outcomeState (selectBootSlot st)
  | .markOk h => markBootSuccessfulAttested st h
  | .stage rb vf => stageUpdate st rb vf

def runBootTrace (st : BootState) (ops : List BootOp) : BootState :=
  ops.foldl stepBootOp st

theorem getSlot_setSlot_same (st : BootState) (s : Nat) (m : SlotMeta)
    (hv : isValidSlot s = true) :
    getSlot (setSlot st s m) s = m := by
  unfold isValidSlot at hv
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  cases hv with
  | inl ha =>
    subst ha
    unfold getSlot setSlot
    simp
  | inr hb =>
    subst hb
    unfold getSlot setSlot
    simp [slotA, slotB]

theorem getSlot_setSlot_other (st : BootState) (s t : Nat) (m : SlotMeta)
    (hs : isValidSlot s = true) (ht : isValidSlot t = true) (hne : s ≠ t) :
    getSlot (setSlot st s m) t = getSlot st t := by
  unfold isValidSlot at hs ht
  simp only [Bool.or_eq_true, beq_iff_eq] at hs ht
  cases hs with
  | inl ha =>
    cases ht with
    | inl ha2 => exact absurd (ha.trans ha2.symm) hne
    | inr hb2 =>
      subst ha hb2
      unfold getSlot setSlot
      simp [slotA, slotB]
  | inr hb =>
    cases ht with
    | inl ha2 =>
      subst hb ha2
      unfold getSlot setSlot
      simp [slotA, slotB]
    | inr hb2 => exact absurd (hb.trans hb2.symm) hne

theorem setSlot_preserves_fuse (st : BootState) (s : Nat) (m : SlotMeta) :
    (setSlot st s m).hwFuseIdx = st.hwFuseIdx := by
  unfold setSlot
  split <;> rfl

theorem setSlot_preserves_activeSlot (st : BootState) (s : Nat) (m : SlotMeta) :
    (setSlot st s m).activeSlot = st.activeSlot := by
  unfold setSlot
  split <;> rfl

theorem consumeTry_preserves_immutable_fields (m : SlotMeta) :
    (consumeTry m).bootable = m.bootable ∧
    (consumeTry m).verified = m.verified ∧
    (consumeTry m).successful = m.successful ∧
    (consumeTry m).rollbackIdx = m.rollbackIdx := by
  unfold consumeTry
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem consumeTry_preserves_u32 (m : SlotMeta) (hm : SlotMetaU32Valid m) :
    SlotMetaU32Valid (consumeTry m) := by
  unfold SlotMetaU32Valid at hm ⊢
  unfold consumeTry
  split
  · exact hm
  · split
    · dsimp only
      exact ⟨by omega, hm.2⟩
    · exact hm

theorem slotEligible_iff (m : SlotMeta) (hwFuseIdx : Nat) :
    slotEligible m hwFuseIdx = true ↔
      m.bootable = true ∧
      m.verified = true ∧
      m.rollbackIdx ≥ hwFuseIdx ∧
      (m.successful = true ∨ m.triesRemaining > 0) := by
  unfold slotEligible
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem setSlot_preserves_u32 (st : BootState) (s : Nat) (m : SlotMeta)
    (hst : BootStateU32Valid st) (hm : SlotMetaU32Valid m) :
    BootStateU32Valid (setSlot st s m) := by
  unfold BootStateU32Valid at hst ⊢
  unfold setSlot
  split
  · exact ⟨hst.1, hst.2.1, hm, hst.2.2.2⟩
  · exact ⟨hst.1, hst.2.1, hst.2.2.1, hm⟩

theorem selectBootSlot_boot_safe (st : BootState) (s : Nat) (ns : BootState)
    (h : selectBootSlot st = BootOutcome.bootSlot s ns) :
    isValidSlot s = true ∧
    (getSlot ns s).bootable = true ∧
    (getSlot ns s).verified = true ∧
    (getSlot ns s).rollbackIdx ≥ st.hwFuseIdx ∧
    ns.hwFuseIdx = st.hwFuseIdx := by
  unfold selectBootSlot at h
  split at h
  · contradiction
  · rename_i hval
    have hv : isValidSlot st.activeSlot = true := by
      cases hc : isValidSlot st.activeSlot
      · simp [hc] at hval
      · rfl
    dsimp only at h
    split at h
    · rename_i helig
      cases h
      have ⟨hb, hvf, hrb, _⟩ := (slotEligible_iff _ _).mp helig
      have hsame := getSlot_setSlot_same st st.activeSlot (consumeTry (getSlot st st.activeSlot)) hv
      have hcons := consumeTry_preserves_immutable_fields (getSlot st st.activeSlot)
      refine ⟨hv, ?_, ?_, ?_, setSlot_preserves_fuse _ _ _⟩
      · rw [hsame, hcons.1]; exact hb
      · rw [hsame, hcons.2.1]; exact hvf
      · rw [hsame, hcons.2.2.2]; exact hrb
    · split at h <;> contradiction

theorem selectBootSlot_fallback_safe (st : BootState) (fs ts : Nat) (ns : BootState)
    (h : selectBootSlot st = BootOutcome.fallbackToSlot fs ts ns) :
    ts = alternateSlot fs ∧
    isValidSlot ts = true ∧
    (getSlot ns ts).bootable = true ∧
    (getSlot ns ts).verified = true ∧
    (getSlot ns ts).rollbackIdx ≥ st.hwFuseIdx ∧
    ns.hwFuseIdx = st.hwFuseIdx := by
  unfold selectBootSlot at h
  split at h
  · contradiction
  · rename_i hval
    have hv : isValidSlot st.activeSlot = true := by
      cases hc : isValidSlot st.activeSlot
      · simp [hc] at hval
      · rfl
    dsimp only at h
    split at h
    · contradiction
    · split at h
      · rename_i hAltElig
        cases h
        have hAltVal := alternateSlot_valid st.activeSlot hv
        have ⟨hb, hvf, hrb, _⟩ := (slotEligible_iff _ _).mp hAltElig
        have hsame := getSlot_setSlot_same { st with activeSlot := alternateSlot st.activeSlot }
          (alternateSlot st.activeSlot) (consumeTry (getSlot st (alternateSlot st.activeSlot))) hAltVal
        have hcons := consumeTry_preserves_immutable_fields (getSlot st (alternateSlot st.activeSlot))
        refine ⟨rfl, hAltVal, ?_, ?_, ?_, setSlot_preserves_fuse _ _ _⟩
        · rw [hsame, hcons.1]; exact hb
        · rw [hsame, hcons.2.1]; exact hvf
        · rw [hsame, hcons.2.2.2]; exact hrb
      · contradiction

theorem selectBootSlot_preserves_fuse (st : BootState) :
    (outcomeState (selectBootSlot st)).hwFuseIdx = st.hwFuseIdx := by
  unfold selectBootSlot
  split
  · rfl
  · dsimp only
    split
    · exact setSlot_preserves_fuse _ _ _
    · split
      · exact setSlot_preserves_fuse _ _ _
      · rfl

theorem selectBootSlot_preserves_valid_active (st : BootState)
    (hv : isValidSlot st.activeSlot = true) :
    isValidSlot (outcomeState (selectBootSlot st)).activeSlot = true := by
  unfold selectBootSlot
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · dsimp [outcomeState]
    rw [setSlot_preserves_activeSlot]
    exact hv
  · split
    · dsimp [outcomeState]
      rw [setSlot_preserves_activeSlot]
      exact alternateSlot_valid st.activeSlot hv
    · exact hv

theorem selectBootSlot_preserves_u32 (st : BootState) (hst : BootStateU32Valid st) :
    BootStateU32Valid (outcomeState (selectBootSlot st)) := by
  unfold selectBootSlot
  simp only [hst.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hmeta : ∀ s, SlotMetaU32Valid (getSlot st s) := by
    intro s
    unfold getSlot
    split
    · exact hst.2.2.1
    · exact hst.2.2.2
  split
  · exact setSlot_preserves_u32 st _ _ hst (consumeTry_preserves_u32 _ (hmeta _))
  · split
    · have hstAlt : BootStateU32Valid { st with activeSlot := alternateSlot st.activeSlot } :=
        ⟨alternateSlot_valid st.activeSlot hst.1, hst.2.1, hst.2.2.1, hst.2.2.2⟩
      exact setSlot_preserves_u32 _ _ _ hstAlt (consumeTry_preserves_u32 _ (hmeta _))
    · exact hst

theorem selectBootSlot_halts_on_invalid_active (st : BootState)
    (hi : isValidSlot st.activeSlot = false) :
    selectBootSlot st = BootOutcome.haltNoBootableSlot st := by
  unfold selectBootSlot
  simp [hi]

theorem selectBootSlot_halts_when_both_downgraded (st : BootState)
    (ha : st.slotAMeta.rollbackIdx < st.hwFuseIdx)
    (hb : st.slotBMeta.rollbackIdx < st.hwFuseIdx) :
    selectBootSlot st = BootOutcome.haltNoBootableSlot st := by
  unfold selectBootSlot
  split
  · rfl
  · have hA : slotEligible st.slotAMeta st.hwFuseIdx = false := by
      unfold slotEligible
      have hd : decide (st.slotAMeta.rollbackIdx ≥ st.hwFuseIdx) = false :=
        decide_eq_false (Nat.not_le_of_gt ha)
      simp [hd]
    have hB : slotEligible st.slotBMeta st.hwFuseIdx = false := by
      unfold slotEligible
      have hd : decide (st.slotBMeta.rollbackIdx ≥ st.hwFuseIdx) = false :=
        decide_eq_false (Nat.not_le_of_gt hb)
      simp [hd]
    have hCur : slotEligible (getSlot st st.activeSlot) st.hwFuseIdx = false := by
      unfold getSlot
      split <;> assumption
    have hAlt : slotEligible (getSlot st (alternateSlot st.activeSlot)) st.hwFuseIdx = false := by
      unfold getSlot
      split <;> assumption
    simp [hCur, hAlt]

theorem selectBootSlot_decrements_unconfirmed_try (st : BootState) (s : Nat) (ns : BootState)
    (h : selectBootSlot st = BootOutcome.bootSlot s ns)
    (hunsuc : (getSlot st s).successful = false) :
    (getSlot ns s).triesRemaining + 1 = (getSlot st s).triesRemaining := by
  unfold selectBootSlot at h
  split at h
  · contradiction
  · rename_i hval
    have hv : isValidSlot st.activeSlot = true := by
      cases hc : isValidSlot st.activeSlot
      · simp [hc] at hval
      · rfl
    dsimp only at h
    split at h
    · rename_i helig
      cases h
      have ⟨_, _, _, htr⟩ := (slotEligible_iff _ _).mp helig
      have hpos : (getSlot st st.activeSlot).triesRemaining > 0 := by
        cases htr with
        | inl hs => rw [hunsuc] at hs; contradiction
        | inr hp => exact hp
      rw [getSlot_setSlot_same st st.activeSlot (consumeTry (getSlot st st.activeSlot)) hv]
      unfold consumeTry
      simp only [hunsuc, Bool.false_eq_true, ↓reduceIte, hpos]
      omega
    · split at h <;> contradiction

theorem selectBootSlot_fallback_decrements_unconfirmed_try (st : BootState) (fs ts : Nat) (ns : BootState)
    (h : selectBootSlot st = BootOutcome.fallbackToSlot fs ts ns)
    (hunsuc : (getSlot st ts).successful = false) :
    (getSlot ns ts).triesRemaining + 1 = (getSlot st ts).triesRemaining := by
  unfold selectBootSlot at h
  split at h
  · contradiction
  · rename_i hval
    have hv : isValidSlot st.activeSlot = true := by
      cases hc : isValidSlot st.activeSlot
      · simp [hc] at hval
      · rfl
    dsimp only at h
    split at h
    · contradiction
    · split at h
      · rename_i hAltElig
        cases h
        have hAltVal := alternateSlot_valid st.activeSlot hv
        have ⟨_, _, _, htr⟩ := (slotEligible_iff _ _).mp hAltElig
        have hpos : (getSlot st (alternateSlot st.activeSlot)).triesRemaining > 0 := by
          cases htr with
          | inl hs => rw [hunsuc] at hs; contradiction
          | inr hp => exact hp
        rw [getSlot_setSlot_same { st with activeSlot := alternateSlot st.activeSlot }
          (alternateSlot st.activeSlot) (consumeTry (getSlot st (alternateSlot st.activeSlot))) hAltVal]
        unfold consumeTry
        simp only [hunsuc, Bool.false_eq_true, ↓reduceIte, hpos]
        omega
      · contradiction

theorem selectBootSlot_fallback_preserves_old_slot_meta (st : BootState) (fs ts : Nat) (ns : BootState)
    (h : selectBootSlot st = BootOutcome.fallbackToSlot fs ts ns) :
    getSlot ns fs = getSlot st fs := by
  unfold selectBootSlot at h
  split at h
  · contradiction
  · rename_i hval
    have hv : isValidSlot st.activeSlot = true := by
      cases hc : isValidSlot st.activeSlot
      · simp [hc] at hval
      · rfl
    dsimp only at h
    split at h
    · contradiction
    · split at h
      · cases h
        have hAltVal := alternateSlot_valid st.activeSlot hv
        have hne := alternateSlot_ne_self st.activeSlot hv
        exact getSlot_setSlot_other { st with activeSlot := alternateSlot st.activeSlot }
          (alternateSlot st.activeSlot) st.activeSlot
          (consumeTry (getSlot st (alternateSlot st.activeSlot)))
          hAltVal hv hne
      · contradiction

theorem unconfirmed_slot_exhausts_then_falls_back :
    ∀ (k : Nat) (st : BootState),
      isValidSlot st.activeSlot = true →
      (getSlot st st.activeSlot).bootable = true →
      (getSlot st st.activeSlot).verified = true →
      (getSlot st st.activeSlot).rollbackIdx ≥ st.hwFuseIdx →
      (getSlot st st.activeSlot).successful = false →
      (getSlot st st.activeSlot).triesRemaining = k →
      slotEligible (getSlot st (alternateSlot st.activeSlot)) st.hwFuseIdx = true →
      let after := runBootsState k st
      after.activeSlot = st.activeSlot ∧
      (getSlot after after.activeSlot).triesRemaining = 0 ∧
      ∃ ns, selectBootSlot after = BootOutcome.fallbackToSlot st.activeSlot (alternateSlot st.activeSlot) ns := by
  intro k
  induction k with
  | zero =>
    intro st hv _ _ _ hunsuc htr hAltElig
    refine ⟨rfl, htr, ?_⟩
    have hnotElig : slotEligible (getSlot st st.activeSlot) st.hwFuseIdx = false := by
      unfold slotEligible
      simp [hunsuc, htr]
    unfold selectBootSlot runBootsState
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotElig, hAltElig]
    exact ⟨_, rfl⟩
  | succ m ih =>
    intro st hv hboot hver hrb hunsuc htr hAltElig
    have hElig : slotEligible (getSlot st st.activeSlot) st.hwFuseIdx = true := by
      unfold slotEligible
      simp [hboot, hver, hrb, htr]
    have hStep : outcomeState (selectBootSlot st) =
        setSlot st st.activeSlot (consumeTry (getSlot st st.activeSlot)) := by
      unfold selectBootSlot
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hElig]
      rfl
    let st1 := setSlot st st.activeSlot (consumeTry (getSlot st st.activeSlot))
    have hsame : getSlot st1 st.activeSlot = consumeTry (getSlot st st.activeSlot) :=
      getSlot_setSlot_same st st.activeSlot _ hv
    have hact1 : st1.activeSlot = st.activeSlot := setSlot_preserves_activeSlot st _ _
    have hfuse1 : st1.hwFuseIdx = st.hwFuseIdx := setSlot_preserves_fuse st _ _
    have hcons := consumeTry_preserves_immutable_fields (getSlot st st.activeSlot)
    have htr1 : (getSlot st1 st1.activeSlot).triesRemaining = m := by
      rw [hact1, hsame]
      unfold consumeTry
      simp [hunsuc, htr]
    have hAlt1 : getSlot st1 (alternateSlot st1.activeSlot) = getSlot st (alternateSlot st.activeSlot) := by
      rw [hact1]
      exact getSlot_setSlot_other st st.activeSlot (alternateSlot st.activeSlot) _
        hv (alternateSlot_valid st.activeSlot hv) (alternateSlot_ne_self st.activeSlot hv).symm
    have hrec := ih st1 (by rw [hact1]; exact hv)
      (by rw [hact1, hsame, hcons.1]; exact hboot)
      (by rw [hact1, hsame, hcons.2.1]; exact hver)
      (by rw [hact1, hsame, hcons.2.2.2, hfuse1]; exact hrb)
      (by rw [hact1, hsame, hcons.2.2.1]; exact hunsuc)
      htr1
      (by rw [hAlt1, hfuse1]; exact hAltElig)
    simpa [runBootsState, hStep, st1, hact1] using hrec

theorem markBootSuccessfulAttested_requires_health (st : BootState) :
    markBootSuccessfulAttested st false = st := by
  unfold markBootSuccessfulAttested
  rfl

theorem markBootSuccessfulAttested_fuse_monotonic (st : BootState) (healthy : Bool) :
    st.hwFuseIdx ≤ (markBootSuccessfulAttested st healthy).hwFuseIdx := by
  unfold markBootSuccessfulAttested
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · dsimp only
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _

theorem markBootSuccessfulAttested_preserves_u32 (st : BootState) (healthy : Bool)
    (hst : BootStateU32Valid st) :
    BootStateU32Valid (markBootSuccessfulAttested st healthy) := by
  unfold markBootSuccessfulAttested
  split
  · exact hst
  · simp only [hst.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmeta : ∀ s, SlotMetaU32Valid (getSlot st s) := by
      intro s
      unfold getSlot
      split
      · exact hst.2.2.1
      · exact hst.2.2.2
    split
    · have hprom : SlotMetaU32Valid
          { getSlot st st.activeSlot with successful := true, triesRemaining := maxAbBootTries } :=
        ⟨Nat.le_refl _, (hmeta _).2⟩
      have hset := setSlot_preserves_u32 st st.activeSlot _ hst hprom
      have hfuse : Nat.max st.hwFuseIdx (getSlot st st.activeSlot).rollbackIdx ≤ maxU32 :=
        Nat.max_le.mpr ⟨hst.2.1, (hmeta _).2⟩
      exact ⟨hset.1, hfuse, hset.2.2.1, hset.2.2.2⟩
    · exact hst

theorem markBootSuccessful_fuse_monotonic (st : BootState) :
    st.hwFuseIdx ≤ (markBootSuccessful st).hwFuseIdx :=
  markBootSuccessfulAttested_fuse_monotonic st true

theorem markBootSuccessful_advances_fuse (st : BootState)
    (hv : isValidSlot st.activeSlot = true)
    (helig : slotEligible (getSlot st st.activeSlot) st.hwFuseIdx = true)
    (hgt : (getSlot st st.activeSlot).rollbackIdx > st.hwFuseIdx) :
    (markBootSuccessful st).hwFuseIdx = (getSlot st st.activeSlot).rollbackIdx := by
  have hcan := slotEligible_implies_slotCanPromote _ _ helig
  unfold markBootSuccessful markBootSuccessfulAttested
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv, hcan]
  exact Nat.max_eq_right (Nat.le_of_lt hgt)

theorem markBootSuccessful_sets_successful (st : BootState)
    (hv : isValidSlot st.activeSlot = true)
    (helig : slotEligible (getSlot st st.activeSlot) st.hwFuseIdx = true) :
    (getSlot (markBootSuccessful st) st.activeSlot).successful = true := by
  have hcan := slotEligible_implies_slotCanPromote _ _ helig
  unfold markBootSuccessful markBootSuccessfulAttested
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv, hcan]
  have hsame := getSlot_setSlot_same st st.activeSlot
    { getSlot st st.activeSlot with successful := true, triesRemaining := maxAbBootTries } hv
  have hfuse : ∀ (a : BootState) (f : Nat),
      getSlot { a with hwFuseIdx := f } st.activeSlot = getSlot a st.activeSlot := by
    intro a f
    unfold getSlot
    split <;> rfl
  rw [hfuse, hsame]

theorem markBootSuccessful_noop_on_unverified (st : BootState)
    (hu : (getSlot st st.activeSlot).verified = false) :
    markBootSuccessful st = st := by
  unfold markBootSuccessful markBootSuccessfulAttested
  simp only [Bool.not_true]
  split
  · rfl
  · have hnel : slotCanPromote (getSlot st st.activeSlot) st.hwFuseIdx = false := by
      unfold slotCanPromote
      simp [hu]
    simp [hnel]

theorem markBootSuccessful_noop_on_rollback (st : BootState)
    (hlow : (getSlot st st.activeSlot).rollbackIdx < st.hwFuseIdx) :
    markBootSuccessful st = st := by
  unfold markBootSuccessful markBootSuccessfulAttested
  simp only [Bool.not_true]
  split
  · rfl
  · have hnel : slotCanPromote (getSlot st st.activeSlot) st.hwFuseIdx = false := by
      unfold slotCanPromote
      have hd : decide ((getSlot st st.activeSlot).rollbackIdx ≥ st.hwFuseIdx) = false :=
        decide_eq_false (Nat.not_le_of_gt hlow)
      simp [hd]
    simp [hnel]

theorem stageUpdate_rejects_unverified (st : BootState) (newRollbackIdx : Nat) :
    stageUpdate st newRollbackIdx false = st := by
  unfold stageUpdate
  split <;> simp

theorem stageUpdate_preserves_fuse (st : BootState) (newRollbackIdx : Nat) (verified : Bool) :
    (stageUpdate st newRollbackIdx verified).hwFuseIdx = st.hwFuseIdx := by
  unfold stageUpdate
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact setSlot_preserves_fuse _ _ _

theorem stageUpdate_preserves_current_slot (st : BootState) (newRollbackIdx : Nat) (verified : Bool)
    (hv : isValidSlot st.activeSlot = true) :
    getSlot (stageUpdate st newRollbackIdx verified) st.activeSlot = getSlot st st.activeSlot := by
  unfold stageUpdate
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · have hAltVal := alternateSlot_valid st.activeSlot hv
            have hne := alternateSlot_ne_self st.activeSlot hv
            exact getSlot_setSlot_other { st with activeSlot := alternateSlot st.activeSlot }
              (alternateSlot st.activeSlot) st.activeSlot _ hAltVal hv hne

theorem stageUpdate_rejects_rollback (st : BootState) (newRollbackIdx : Nat) (verified : Bool)
    (hlow : newRollbackIdx < st.hwFuseIdx) :
    stageUpdate st newRollbackIdx verified = st := by
  unfold stageUpdate
  split
  · rfl
  · split
    · rfl
    · simp

theorem stageUpdate_rejects_below_active_rollback (st : BootState) (newRollbackIdx : Nat) (verified : Bool)
    (hlow : newRollbackIdx < (getSlot st st.activeSlot).rollbackIdx) :
    stageUpdate st newRollbackIdx verified = st := by
  unfold stageUpdate
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp

theorem stageUpdate_rejects_below_target_rollback (st : BootState) (newRollbackIdx : Nat) (verified : Bool)
    (htgt : (getSlot st (alternateSlot st.activeSlot)).verified = true)
    (hlow : newRollbackIdx < (getSlot st (alternateSlot st.activeSlot)).rollbackIdx) :
    stageUpdate st newRollbackIdx verified = st := by
  unfold stageUpdate
  by_cases h1 : (!isValidSlot st.activeSlot) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!verified) = true
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : newRollbackIdx < st.hwFuseIdx
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : newRollbackIdx < (getSlot st st.activeSlot).rollbackIdx
        · simp [h4]
        · simp only [h4, ↓reduceIte, htgt, hlow, Bool.true_and, decide_true]

theorem stageUpdate_preserves_u32 (st : BootState) (rb : Nat) (vf : Bool)
    (hst : BootStateU32Valid st) :
    BootStateU32Valid (stageUpdate st rb vf) := by
  unfold stageUpdate
  simp only [hst.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact hst
  · split
    · exact hst
    · split
      · exact hst
      · split
        · exact hst
        · split
          · exact hst
          · rename_i _ _ _ _ hle
            have hrb : rb ≤ maxU32 := Nat.le_of_not_lt hle
            have hstAlt : BootStateU32Valid { st with activeSlot := alternateSlot st.activeSlot } :=
              ⟨alternateSlot_valid st.activeSlot hst.1, hst.2.1, hst.2.2.1, hst.2.2.2⟩
            exact setSlot_preserves_u32 _ _ _ hstAlt ⟨Nat.le_refl _, hrb⟩

theorem stepBootOp_fuse_monotonic (st : BootState) (op : BootOp) :
    st.hwFuseIdx ≤ (stepBootOp st op).hwFuseIdx := by
  cases op with
  | boot =>
    unfold stepBootOp
    rw [selectBootSlot_preserves_fuse]
    exact Nat.le_refl _
  | markOk h =>
    exact markBootSuccessfulAttested_fuse_monotonic st h
  | stage rb vf =>
    unfold stepBootOp
    rw [stageUpdate_preserves_fuse]
    exact Nat.le_refl _

theorem runBootTrace_fuse_monotonic (ops : List BootOp) :
    ∀ st : BootState, st.hwFuseIdx ≤ (runBootTrace st ops).hwFuseIdx := by
  induction ops with
  | nil =>
    intro st
    exact Nat.le_refl _
  | cons op rest ih =>
    intro st
    unfold runBootTrace at ih ⊢
    simp only [List.foldl_cons]
    exact Nat.le_trans (stepBootOp_fuse_monotonic st op) (ih (stepBootOp st op))

theorem runBootTrace_preserves_u32 (ops : List BootOp) :
    ∀ st : BootState, BootStateU32Valid st → BootStateU32Valid (runBootTrace st ops) := by
  induction ops with
  | nil =>
    intro st hst
    exact hst
  | cons op rest ih =>
    intro st hst
    unfold runBootTrace at ih ⊢
    simp only [List.foldl_cons]
    apply ih
    cases op with
    | boot => exact selectBootSlot_preserves_u32 st hst
    | markOk h => exact markBootSuccessfulAttested_preserves_u32 st h hst
    | stage rb vf => exact stageUpdate_preserves_u32 st rb vf hst

def sampleSlotAGood : SlotMeta :=
  { bootable := true, verified := true, successful := true, triesRemaining := maxAbBootTries, rollbackIdx := 5 }

def sampleSlotBBadOta : SlotMeta :=
  { bootable := true, verified := true, successful := false, triesRemaining := maxAbBootTries, rollbackIdx := 6 }

def sampleOtaState : BootState :=
  { slotAMeta := sampleSlotAGood, slotBMeta := sampleSlotBBadOta, activeSlot := slotB, hwFuseIdx := 5 }

theorem three_failed_boots_fallback_witness :
    runBoots 4 sampleOtaState =
      BootOutcome.fallbackToSlot slotB slotA
        { slotAMeta := sampleSlotAGood,
          slotBMeta := { sampleSlotBBadOta with triesRemaining := 0 },
          activeSlot := slotA,
          hwFuseIdx := 5 } := by
  decide

theorem good_ota_advances_fuse_and_blocks_old_slot_witness :
    let promoted := markBootSuccessful sampleOtaState
    promoted.hwFuseIdx = 6 ∧ slotEligible promoted.slotAMeta promoted.hwFuseIdx = false := by
  decide

theorem unverified_ota_preserves_backup_witness :
    stageUpdate sampleOtaState 7 false = sampleOtaState := by
  decide

inductive BootLockState where
  | bfu
  | afu
  deriving DecidableEq, Repr

structure AuthState where
  lockState : BootLockState
  lastPinUnlockSec : Nat
  elapsedHoursSincePin : Nat
  bioFails : Nat
  pinFails : Nat
  nowSec : Nat
  lockoutUntilSec : Nat
  wiped : Bool
  autoWipeEnabled : Bool
  deriving DecidableEq, Repr

inductive BioBlockReason where
  | deviceWiped
  | bfuRequiresPin
  | timeoutExpired
  | maxFailuresReached
  | pinThrottleActive
  deriving DecidableEq, Repr

inductive BioAuthResult where
  | unlocked (nextState : AuthState)
  | failed (nextState : AuthState)
  | blocked (reason : BioBlockReason)
  deriving DecidableEq, Repr

inductive PinAuthResult where
  | unlocked (nextState : AuthState)
  | backedOff (waitSec : Nat) (nextState : AuthState)
  | wiped (nextState : AuthState)
  | blockedThrottled (remainingSec : Nat)
  | blockedWiped
  deriving DecidableEq, Repr

def satAddU64 (a b : Nat) : Nat :=
  if a + b > maxU64 then maxU64 else a + b

def AuthTimeValid (s : AuthState) : Prop :=
  s.lastPinUnlockSec ≤ s.nowSec ∧
  s.nowSec ≤ maxU64 ∧
  s.lockoutUntilSec ≤ maxU64 ∧
  s.elapsedHoursSincePin = (s.nowSec - s.lastPinUnlockSec) / 3600

def bioHardDisabled (s : AuthState) : Bool :=
  s.wiped ||
  (s.lockState == BootLockState.bfu) ||
  decide (s.elapsedHoursSincePin ≥ authBioTimeoutHours) ||
  decide (s.bioFails ≥ authMaxBioFails)

def bioAllowed (s : AuthState) : Bool :=
  !bioHardDisabled s && decide (s.nowSec ≥ s.lockoutUntilSec)

def pinBackoffSec (fails : Nat) : Nat :=
  if fails < 5 then
    0
  else if fails < 10 then
    authPinBackoff5Sec * (2 ^ (fails - 5))
  else
    authPinBackoff10Sec

def shouldAutoWipe (s : AuthState) (newPinFails : Nat) : Bool :=
  s.autoWipeEnabled && decide (newPinFails ≥ authPinAutoWipeTries)

def advanceTime (s : AuthState) (dtSec : Nat) : AuthState :=
  let nextNow := satAddU64 s.nowSec dtSec
  let nextHours :=
    if nextNow ≥ s.lastPinUnlockSec then
      (nextNow - s.lastPinUnlockSec) / 3600
    else
      s.elapsedHoursSincePin
  { s with
    nowSec := nextNow
    elapsedHoursSincePin := nextHours }

def attemptBio (s : AuthState) (bioMatch : Bool) : BioAuthResult :=
  if !bioAllowed s then
    if s.wiped then
      BioAuthResult.blocked BioBlockReason.deviceWiped
    else if s.lockState == BootLockState.bfu then
      BioAuthResult.blocked BioBlockReason.bfuRequiresPin
    else if s.elapsedHoursSincePin ≥ authBioTimeoutHours then
      BioAuthResult.blocked BioBlockReason.timeoutExpired
    else if s.bioFails ≥ authMaxBioFails then
      BioAuthResult.blocked BioBlockReason.maxFailuresReached
    else
      BioAuthResult.blocked BioBlockReason.pinThrottleActive
  else if bioMatch then
    BioAuthResult.unlocked { s with bioFails := 0 }
  else
    BioAuthResult.failed { s with bioFails := s.bioFails + 1 }

def attemptPin (s : AuthState) (pinCorrect : Bool) : PinAuthResult :=
  if s.wiped then
    PinAuthResult.blockedWiped
  else if s.nowSec < s.lockoutUntilSec then
    PinAuthResult.blockedThrottled (s.lockoutUntilSec - s.nowSec)
  else if pinCorrect then
    PinAuthResult.unlocked {
      s with
      lockState := BootLockState.afu,
      lastPinUnlockSec := s.nowSec,
      elapsedHoursSincePin := 0,
      bioFails := 0,
      pinFails := 0,
      lockoutUntilSec := s.nowSec
    }
  else
    let newFails := s.pinFails + 1
    let wait := pinBackoffSec newFails
    let nextUntil := satAddU64 s.nowSec wait
    if shouldAutoWipe s newFails then
      PinAuthResult.wiped {
        s with
        pinFails := newFails,
        lockoutUntilSec := nextUntil,
        wiped := true
      }
    else
      PinAuthResult.backedOff wait {
        s with
        pinFails := newFails,
        lockoutUntilSec := nextUntil
      }

inductive AuthOp where
  | bio (bioMatch : Bool)
  | pin (pinCorrect : Bool)
  | tick (dtSec : Nat)
  deriving DecidableEq, Repr

def stepAuthOp (s : AuthState) (op : AuthOp) : AuthState :=
  match op with
  | .bio m =>
    match attemptBio s m with
    | .unlocked ns => ns
    | .failed ns => ns
    | .blocked _ => s
  | .pin c =>
    match attemptPin s c with
    | .unlocked ns => ns
    | .backedOff _ ns => ns
    | .wiped ns => ns
    | .blockedThrottled _ => s
    | .blockedWiped => s
  | .tick dt => advanceTime s dt

def runAuthTrace (s : AuthState) (ops : List AuthOp) : AuthState :=
  ops.foldl stepAuthOp s

theorem bioHardDisabled_iff (s : AuthState) :
    bioHardDisabled s = true ↔
      s.wiped = true ∨
      s.lockState = BootLockState.bfu ∨
      s.elapsedHoursSincePin ≥ authBioTimeoutHours ∨
      s.bioFails ≥ authMaxBioFails := by
  unfold bioHardDisabled
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

theorem bioAllowed_iff_can_unlock (s : AuthState) :
    bioAllowed s = true ↔ ∃ ns : AuthState, attemptBio s true = BioAuthResult.unlocked ns := by
  constructor
  · intro h
    refine ⟨{ s with bioFails := 0 }, ?_⟩
    unfold attemptBio
    simp [h]
  · rintro ⟨ns, h⟩
    unfold attemptBio at h
    cases ha : bioAllowed s with
    | true => rfl
    | false =>
      simp [ha] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> contradiction

theorem satAddU64_ge_left (a b : Nat) (ha : a ≤ maxU64) : a ≤ satAddU64 a b := by
  unfold satAddU64
  split <;> omega

theorem satAddU64_le_max (a b : Nat) : satAddU64 a b ≤ maxU64 := by
  unfold satAddU64
  split <;> omega

theorem advanceTime_monotonic (s : AuthState) (dt : Nat) (ht : AuthTimeValid s) :
    s.nowSec ≤ (advanceTime s dt).nowSec ∧
    s.elapsedHoursSincePin ≤ (advanceTime s dt).elapsedHoursSincePin := by
  unfold advanceTime
  have hnow : s.nowSec ≤ satAddU64 s.nowSec dt := satAddU64_ge_left s.nowSec dt ht.2.1
  have hge : satAddU64 s.nowSec dt ≥ s.lastPinUnlockSec := Nat.le_trans ht.1 hnow
  refine ⟨hnow, ?_⟩
  simp only [hge, ↓reduceIte, ht.2.2.2]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right hnow s.lastPinUnlockSec)

theorem advanceTime_preserves_time_valid (s : AuthState) (dt : Nat) (ht : AuthTimeValid s) :
    AuthTimeValid (advanceTime s dt) := by
  unfold AuthTimeValid at ht ⊢
  unfold advanceTime
  have hnow : s.nowSec ≤ satAddU64 s.nowSec dt := satAddU64_ge_left s.nowSec dt ht.2.1
  have hge : satAddU64 s.nowSec dt ≥ s.lastPinUnlockSec := Nat.le_trans ht.1 hnow
  refine ⟨hge, satAddU64_le_max s.nowSec dt, ht.2.2.1, ?_⟩
  simp [hge]

theorem advanceTime_48h_expires_bio (s : AuthState) (ht : AuthTimeValid s)
    (hcap : s.nowSec + 172800 ≤ maxU64) :
    (advanceTime s 172800).elapsedHoursSincePin ≥ authBioTimeoutHours := by
  unfold advanceTime authBioTimeoutHours
  have hadd : satAddU64 s.nowSec 172800 = s.nowSec + 172800 := by
    unfold satAddU64
    split <;> omega
  have hge : s.nowSec + 172800 ≥ s.lastPinUnlockSec := Nat.le_trans ht.1 (Nat.le_add_right _ _)
  simp only [hadd, hge, ↓reduceIte]
  have : s.nowSec + 172800 - s.lastPinUnlockSec ≥ 172800 := by
    have := ht.1
    omega
  omega

theorem bfu_blocks_bio_even_on_match (s : AuthState) (hbfu : s.lockState = BootLockState.bfu)
    (hw : s.wiped = false) :
    attemptBio s true = BioAuthResult.blocked BioBlockReason.bfuRequiresPin := by
  unfold attemptBio bioAllowed bioHardDisabled
  simp [hw, hbfu]

theorem timeout_48h_blocks_bio_even_on_match (s : AuthState)
    (hw : s.wiped = false) (hafu : s.lockState = BootLockState.afu)
    (ht : s.elapsedHoursSincePin ≥ authBioTimeoutHours) :
    attemptBio s true = BioAuthResult.blocked BioBlockReason.timeoutExpired := by
  unfold attemptBio bioAllowed bioHardDisabled
  simp [hw, hafu, ht]

theorem three_bio_fails_blocks_bio_even_on_match (s : AuthState)
    (hw : s.wiped = false) (hafu : s.lockState = BootLockState.afu)
    (ht : s.elapsedHoursSincePin < authBioTimeoutHours)
    (hf : s.bioFails ≥ authMaxBioFails) :
    attemptBio s true = BioAuthResult.blocked BioBlockReason.maxFailuresReached := by
  unfold attemptBio bioAllowed bioHardDisabled
  have hnt : ¬(s.elapsedHoursSincePin ≥ authBioTimeoutHours) := Nat.not_le_of_gt ht
  simp [hw, hafu, hnt, hf]

theorem bioHardDisabled_prevents_unlock (s : AuthState) (bioMatch : Bool) (ns : AuthState)
    (hd : bioHardDisabled s = true) :
    attemptBio s bioMatch ≠ BioAuthResult.unlocked ns := by
  unfold attemptBio bioAllowed
  simp only [hd, Bool.not_true, Bool.false_and, Bool.not_false, ↓reduceIte]
  repeat (first | split | intro h; cases h)

theorem attemptBio_match_preserves_elapsed_hours (s : AuthState) (ns : AuthState)
    (h : attemptBio s true = BioAuthResult.unlocked ns) :
    ns.elapsedHoursSincePin = s.elapsedHoursSincePin := by
  unfold attemptBio at h
  cases ha : bioAllowed s with
  | false =>
    simp [ha] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> contradiction
  | true =>
    simp [ha] at h
    cases h
    rfl

theorem attemptBio_fail_increments_bioFails (s : AuthState) (ns : AuthState)
    (h : attemptBio s false = BioAuthResult.failed ns) :
    ns.bioFails = s.bioFails + 1 := by
  unfold attemptBio at h
  cases ha : bioAllowed s with
  | false =>
    simp [ha] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> contradiction
  | true =>
    simp [ha] at h
    cases h
    rfl

theorem pinBackoffSec_at_5 : pinBackoffSec 5 = authPinBackoff5Sec := by
  decide

theorem pinBackoffSec_at_6_to_9 :
    pinBackoffSec 6 = 60 ∧
    pinBackoffSec 7 = 120 ∧
    pinBackoffSec 8 = 240 ∧
    pinBackoffSec 9 = 480 := by
  decide

theorem pinBackoffSec_at_10 : pinBackoffSec 10 = authPinBackoff10Sec := by
  decide

theorem pinBackoffSec_below_5 (n : Nat) (h : n < 5) : pinBackoffSec n = 0 := by
  unfold pinBackoffSec
  simp [h]

theorem pinBackoffSec_monotonic (n m : Nat) (h : n ≤ m) :
    pinBackoffSec n ≤ pinBackoffSec m := by
  unfold pinBackoffSec authPinBackoff5Sec authPinBackoff10Sec
  by_cases hn5 : n < 5
  · simp [hn5]
  · have hn5ge : 5 ≤ n := Nat.le_of_not_lt hn5
    have hm5 : ¬ (m < 5) := by omega
    by_cases hn10 : n < 10
    · by_cases hm10 : m < 10
      · simp only [hn5, hm5, hn10, hm10, ↓reduceIte]
        have hpow : 2 ^ (n - 5) ≤ 2 ^ (m - 5) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_le_mul_left 30 hpow
      · simp only [hn5, hm5, hn10, hm10, ↓reduceIte]
        have hle4 : n - 5 ≤ 4 := by omega
        have hpow : 2 ^ (n - 5) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hle4
        omega
    · have hm10 : ¬ (m < 10) := by omega
      simp [hn5, hm5, hn10, hm10]

theorem pin_unlock_cannot_bypass_throttle (s : AuthState)
    (hw : s.wiped = false) (ht : s.nowSec < s.lockoutUntilSec) :
    attemptPin s true = PinAuthResult.blockedThrottled (s.lockoutUntilSec - s.nowSec) := by
  unfold attemptPin
  simp [hw, ht]

theorem wiped_device_blocks_pin_and_bio (s : AuthState) (bioMatch pinCorrect : Bool)
    (hw : s.wiped = true) :
    attemptBio s bioMatch = BioAuthResult.blocked BioBlockReason.deviceWiped ∧
    attemptPin s pinCorrect = PinAuthResult.blockedWiped := by
  unfold attemptBio bioAllowed bioHardDisabled attemptPin
  simp [hw]

theorem stepAuthOp_wiped_absorbing (s : AuthState) (op : AuthOp) (hw : s.wiped = true) :
    (stepAuthOp s op).wiped = true := by
  cases op with
  | bio m =>
    have hb := (wiped_device_blocks_pin_and_bio s m false hw).1
    simp [stepAuthOp, hb, hw]
  | pin c =>
    have hp := (wiped_device_blocks_pin_and_bio s false c hw).2
    simp [stepAuthOp, hp, hw]
  | tick dt =>
    simp [stepAuthOp, advanceTime, hw]

theorem wiped_absorbing_trace (ops : List AuthOp) :
    ∀ s : AuthState, s.wiped = true → (runAuthTrace s ops).wiped = true := by
  induction ops with
  | nil =>
    intro s hw
    exact hw
  | cons op rest ih =>
    intro s hw
    unfold runAuthTrace at ih ⊢
    simp only [List.foldl_cons]
    exact ih (stepAuthOp s op) (stepAuthOp_wiped_absorbing s op hw)

theorem pin_unlock_transitions_to_afu_and_resets (s : AuthState) (ns : AuthState)
    (h : attemptPin s true = PinAuthResult.unlocked ns) :
    ns.lockState = BootLockState.afu ∧
    ns.lastPinUnlockSec = s.nowSec ∧
    ns.elapsedHoursSincePin = 0 ∧
    ns.bioFails = 0 ∧
    ns.pinFails = 0 ∧
    ns.wiped = false := by
  unfold attemptPin at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hw _
      cases h
      have hwf : s.wiped = false := by
        cases hc : s.wiped
        · rfl
        · simp [hc] at hw
      exact ⟨rfl, rfl, rfl, rfl, rfl, hwf⟩

theorem pin_5th_fail_triggers_30s_backoff (s : AuthState)
    (hw : s.wiped = false) (hnt : s.nowSec ≥ s.lockoutUntilSec)
    (hcap : s.nowSec + authPinBackoff5Sec ≤ maxU64)
    (hf : s.pinFails = 4) :
    attemptPin s false =
      PinAuthResult.backedOff authPinBackoff5Sec
        { s with pinFails := 5, lockoutUntilSec := s.nowSec + authPinBackoff5Sec } := by
  unfold attemptPin
  have hlt : ¬(s.nowSec < s.lockoutUntilSec) := Nat.not_lt_of_ge hnt
  have hnowipe : shouldAutoWipe s 5 = false := by
    unfold shouldAutoWipe authPinAutoWipeTries
    simp
  have hsat : satAddU64 s.nowSec authPinBackoff5Sec = s.nowSec + authPinBackoff5Sec := by
    unfold satAddU64
    split <;> omega
  simp [hw, hlt, hf, pinBackoffSec, hnowipe, hsat]

theorem pin_10th_fail_triggers_3600s_backoff (s : AuthState)
    (hw : s.wiped = false) (hnt : s.nowSec ≥ s.lockoutUntilSec)
    (hcap : s.nowSec + authPinBackoff10Sec ≤ maxU64)
    (hf : s.pinFails = 9) :
    attemptPin s false =
      PinAuthResult.backedOff authPinBackoff10Sec
        { s with pinFails := 10, lockoutUntilSec := s.nowSec + authPinBackoff10Sec } := by
  unfold attemptPin
  have hlt : ¬(s.nowSec < s.lockoutUntilSec) := Nat.not_lt_of_ge hnt
  have hnowipe : shouldAutoWipe s 10 = false := by
    unfold shouldAutoWipe authPinAutoWipeTries
    simp
  have hsat : satAddU64 s.nowSec authPinBackoff10Sec = s.nowSec + authPinBackoff10Sec := by
    unfold satAddU64
    split <;> omega
  simp [hw, hlt, hf, pinBackoffSec, hnowipe, hsat]

theorem pin_15th_fail_triggers_auto_wipe (s : AuthState)
    (hw : s.wiped = false) (hnt : s.nowSec ≥ s.lockoutUntilSec)
    (hcap : s.nowSec + authPinBackoff10Sec ≤ maxU64)
    (haw : s.autoWipeEnabled = true) (hf : s.pinFails = 14) :
    attemptPin s false =
      PinAuthResult.wiped
        { s with
          pinFails := authPinAutoWipeTries,
          lockoutUntilSec := s.nowSec + authPinBackoff10Sec,
          wiped := true } := by
  unfold attemptPin
  have hlt : ¬(s.nowSec < s.lockoutUntilSec) := Nat.not_lt_of_ge hnt
  have hwipe : shouldAutoWipe s 15 = true := by
    unfold shouldAutoWipe authPinAutoWipeTries
    simp [haw]
  have hsat : satAddU64 s.nowSec authPinBackoff10Sec = s.nowSec + authPinBackoff10Sec := by
    unfold satAddU64
    split <;> omega
  simp [hw, hlt, hf, pinBackoffSec, hwipe, authPinAutoWipeTries, hsat]

theorem pin_15th_fail_no_wipe_when_disabled (s : AuthState)
    (hw : s.wiped = false) (hnt : s.nowSec ≥ s.lockoutUntilSec)
    (hcap : s.nowSec + authPinBackoff10Sec ≤ maxU64)
    (haw : s.autoWipeEnabled = false) (hf : s.pinFails = 14) :
    attemptPin s false =
      PinAuthResult.backedOff authPinBackoff10Sec
        { s with
          pinFails := authPinAutoWipeTries,
          lockoutUntilSec := s.nowSec + authPinBackoff10Sec } := by
  unfold attemptPin
  have hlt : ¬(s.nowSec < s.lockoutUntilSec) := Nat.not_lt_of_ge hnt
  have hnowipe : shouldAutoWipe s 15 = false := by
    unfold shouldAutoWipe
    simp [haw]
  have hsat : satAddU64 s.nowSec authPinBackoff10Sec = s.nowSec + authPinBackoff10Sec := by
    unfold satAddU64
    split <;> omega
  simp [hw, hlt, hf, pinBackoffSec, hnowipe, authPinAutoWipeTries, hsat]

theorem bio_attack_after_48h_witness :
    let s : AuthState := {
      lockState := BootLockState.afu,
      lastPinUnlockSec := 0,
      elapsedHoursSincePin := 48,
      bioFails := 0,
      pinFails := 0,
      nowSec := 172800,
      lockoutUntilSec := 0,
      wiped := false,
      autoWipeEnabled := true
    }
    attemptBio s true = BioAuthResult.blocked BioBlockReason.timeoutExpired := by
  decide

theorem bio_attack_bfu_witness :
    let s : AuthState := {
      lockState := BootLockState.bfu,
      lastPinUnlockSec := 0,
      elapsedHoursSincePin := 0,
      bioFails := 0,
      pinFails := 0,
      nowSec := 100,
      lockoutUntilSec := 0,
      wiped := false,
      autoWipeEnabled := true
    }
    attemptBio s true = BioAuthResult.blocked BioBlockReason.bfuRequiresPin := by
  decide

theorem pin_15_fail_wipe_witness :
    let s : AuthState := {
      lockState := BootLockState.afu,
      lastPinUnlockSec := 46400,
      elapsedHoursSincePin := 1,
      bioFails := 3,
      pinFails := 14,
      nowSec := 50000,
      lockoutUntilSec := 50000,
      wiped := false,
      autoWipeEnabled := true
    }
    attemptPin s false =
      PinAuthResult.wiped {
        s with
        pinFails := 15,
        lockoutUntilSec := 53600,
        wiped := true
      } := by
  decide

theorem auth_lockout_never_wraps_u64 :
    let s : AuthState := {
      lockState := BootLockState.afu,
      lastPinUnlockSec := 0,
      elapsedHoursSincePin := 0,
      bioFails := 0,
      pinFails := 9,
      nowSec := maxU64 - 10,
      lockoutUntilSec := 0,
      wiped := false,
      autoWipeEnabled := true
    }
    match attemptPin s false with
    | .backedOff _ ns => ns.lockoutUntilSec = maxU64 ∧ ns.lockoutUntilSec ≥ s.nowSec
    | _ => False := by
  dsimp only
  simp [attemptPin, satAddU64, pinBackoffSec, shouldAutoWipe, maxU64,
    authPinBackoff10Sec, authPinAutoWipeTries]

structure LmsLeafReplayState64 where
  keyGen : BitVec 32
  usedLeafMask : BitVec 64
  deriving DecidableEq

def verifyLmsLeafFresh64 (st : LmsLeafReplayState64) (leafIdx : Nat) (sigValid : Bool) :
    Bool × LmsLeafReplayState64 :=
  if !sigValid || leafIdx ≥ 64 then
    (false, st)
  else
    let bit := (BitVec.ofNat 64 1) <<< leafIdx
    if (st.usedLeafMask &&& bit) != BitVec.ofNat 64 0 then
      (false, st)
    else
      (true, { st with usedLeafMask := st.usedLeafMask ||| bit })

theorem trackB_verified_boot_exploit_rejections :
    let freshSt : BootState := {
      slotAMeta := { bootable := true, verified := true, successful := false, triesRemaining := 3, rollbackIdx := 5 }
      slotBMeta := { bootable := true, verified := true, successful := false, triesRemaining := 3, rollbackIdx := 8 }
      activeSlot := slotA
      hwFuseIdx := 5 }
    let after3Boots := runBootsState 3 freshSt
    let promoted := markBootSuccessful after3Boots
    let rollbackTargetSt := stageUpdate freshSt 6 true
    let (okLeaf, lms1) := verifyLmsLeafFresh64 { keyGen := BitVec.ofNat 32 1, usedLeafMask := BitVec.ofNat 64 0 } 7 true
    let (replayLeaf, _) := verifyLmsLeafFresh64 lms1 7 true
    (getSlot after3Boots slotA).triesRemaining = 0 ∧
      (getSlot promoted slotA).successful = true ∧
      (getSlot promoted slotA).triesRemaining = maxAbBootTries ∧
      rollbackTargetSt = freshSt ∧
      okLeaf = true ∧
      replayLeaf = false := by
  decide

end BracePlatform
