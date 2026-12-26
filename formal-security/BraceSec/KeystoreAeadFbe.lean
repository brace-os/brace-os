set_option autoImplicit false

namespace BraceSec

def maxKeySlots : Nat := 32

def keyPurposeSign : Nat := 1
def keyPurposeSealAead : Nat := 2
def keyPurposeFbeWrap : Nat := 4
def keyPurposeAll : Nat := 7

def lockStateBfu : Nat := 0
def lockStateUnlocked : Nat := 1
def lockStateScreenLocked : Nat := 2
def lockStateEmergencyWiped : Nat := 3

def maxNonceCounter : Nat := 0xFFFFFFFE
def maxBootEpoch : Nat := 0xFFFFFFFF
def maxCapGen : Nat := 0xFFFFFFFF

def keyAlgCnsa2Aes256Gcm : Nat := 0x434E0001
def keyAlgCnsa2MlDsa87 : Nat := 0x434E0002

def keyAlgLegacyAes128Gcm : Nat := 0x4C450001
def keyAlgLegacyChacha20 : Nat := 0x4C450002
def keyAlgLegacyEd25519 : Nat := 0x4C450003
def keyAlgLegacyEcdsaP256 : Nat := 0x4C450004
def keyAlgLegacyRsa2048 : Nat := 0x4C450005

inductive KeyError where
  | classicalCryptoForbidden
  | invalidLockState
  | slotOutOfBounds
  | slotUnoccupied
  | staleCapGen
  | crossDomain
  | invalidPurpose
  | purposeMismatch
  | slotAlreadyOccupied
  | nonceExhausted
  deriving DecidableEq, Repr

def isAllowedCnsa2KeyAlg (algId : Nat) : Bool :=
  algId == keyAlgCnsa2Aes256Gcm || algId == keyAlgCnsa2MlDsa87

structure KeySlot where
  occupied : Bool
  capGen : Nat
  ownerDomain : Nat
  allowedPurpose : Nat
  isCredentialEncrypted : Bool
  algId : Nat := keyAlgCnsa2Aes256Gcm
  keyW0 : BitVec 64
  keyW1 : BitVec 64
  keyW2 : BitVec 64
  keyW3 : BitVec 64
  deriving DecidableEq, Repr

def KeySlot.isZeroed (s : KeySlot) : Prop :=
  s.keyW0 = BitVec.ofNat 64 0 ∧
  s.keyW1 = BitVec.ofNat 64 0 ∧
  s.keyW2 = BitVec.ofNat 64 0 ∧
  s.keyW3 = BitVec.ofNat 64 0

def KeySlot.metadataCleared (s : KeySlot) : Prop :=
  s.occupied = false ∧
  s.ownerDomain = 0 ∧
  s.allowedPurpose = 0 ∧
  s.isCredentialEncrypted = false ∧
  s.algId = 0

structure KeyCap where
  slotIdx : Nat
  capGen : Nat
  ownerDomain : Nat
  reqPurpose : Nat
  deriving DecidableEq, Repr

def isValidLockState (lockState : Nat) : Bool :=
  lockState == lockStateBfu ||
  lockState == lockStateUnlocked ||
  lockState == lockStateScreenLocked ||
  lockState == lockStateEmergencyWiped

def isValidPurposeMask (mask : Nat) : Bool :=
  mask != 0 && ((mask &&& keyPurposeAll) == mask)

def isValidAlgPurpose (algId purpose : Nat) : Bool :=
  if !isValidPurposeMask purpose then false
  else if algId == keyAlgCnsa2Aes256Gcm then (purpose &&& keyPurposeSign) == 0
  else if algId == keyAlgCnsa2MlDsa87 then purpose == keyPurposeSign
  else false

def authorizeKeyCap (lockState : Nat) (slot : KeySlot) (cap : KeyCap) : Bool :=
  slot.occupied &&
  isAllowedCnsa2KeyAlg slot.algId &&
  isValidLockState lockState &&
  (lockState != lockStateEmergencyWiped) &&
  (!(lockState != lockStateUnlocked && slot.isCredentialEncrypted)) &&
  (cap.slotIdx < maxKeySlots) &&
  (cap.capGen != 0) &&
  (cap.capGen == slot.capGen) &&
  (cap.ownerDomain == slot.ownerDomain) &&
  isValidPurposeMask slot.allowedPurpose &&
  isValidPurposeMask cap.reqPurpose &&
  ((cap.reqPurpose &&& slot.allowedPurpose) == cap.reqPurpose) &&
  isValidAlgPurpose slot.algId slot.allowedPurpose &&
  isValidAlgPurpose slot.algId cap.reqPurpose

def authorizeVaultCap (lockState : Nat) (vault : List KeySlot) (cap : KeyCap) : Bool :=
  if cap.slotIdx < maxKeySlots then
    match vault[cap.slotIdx]? with
    | some slot => authorizeKeyCap lockState slot cap
    | none => false
  else
    false

def mintKeyCap (lockState slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat) : Option KeyCap :=
  if slot.occupied &&
     isAllowedCnsa2KeyAlg slot.algId &&
     isValidLockState lockState &&
     (lockState != lockStateEmergencyWiped) &&
     (!(lockState != lockStateUnlocked && slot.isCredentialEncrypted)) &&
     (slotIdx < maxKeySlots) &&
     (slot.capGen != 0) &&
     isValidPurposeMask slot.allowedPurpose &&
     isValidPurposeMask reqPurpose &&
     ((reqPurpose &&& slot.allowedPurpose) == reqPurpose) &&
     isValidAlgPurpose slot.algId slot.allowedPurpose &&
     isValidAlgPurpose slot.algId reqPurpose then
    some {
      slotIdx := slotIdx
      capGen := slot.capGen
      ownerDomain := slot.ownerDomain
      reqPurpose := reqPurpose
    }
  else
    none

def createKeySlot (capGen ownerDomain allowedPurpose algId : Nat)
    (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) : Except KeyError KeySlot :=
  if !isAllowedCnsa2KeyAlg algId then
    .error .classicalCryptoForbidden
  else if ownerDomain == 0 || (w0 ||| w1 ||| w2 ||| w3) == 0#64 then
    .error .invalidPurpose
  else if !isValidPurposeMask allowedPurpose then
    .error .invalidPurpose
  else
    .ok {
      occupied := true
      capGen := capGen
      ownerDomain := ownerDomain
      allowedPurpose := allowedPurpose
      isCredentialEncrypted := isCE
      algId := algId
      keyW0 := w0
      keyW1 := w1
      keyW2 := w2
      keyW3 := w3
    }

def sealWithSlot (lockState : Nat) (slot : KeySlot) (cap : KeyCap) (algId : Nat) :
    Except KeyError Unit :=
  if !isAllowedCnsa2KeyAlg algId || !isAllowedCnsa2KeyAlg slot.algId then
    .error .classicalCryptoForbidden
  else if !slot.occupied then
    .error .slotUnoccupied
  else if !isValidLockState lockState ||
          lockState == lockStateEmergencyWiped ||
          (lockState != lockStateUnlocked && slot.isCredentialEncrypted) then
    .error .invalidLockState
  else if cap.slotIdx >= maxKeySlots then
    .error .slotOutOfBounds
  else if cap.capGen == 0 || cap.capGen != slot.capGen then
    .error .staleCapGen
  else if cap.ownerDomain != slot.ownerDomain then
    .error .crossDomain
  else if !isValidPurposeMask slot.allowedPurpose || !isValidPurposeMask cap.reqPurpose then
    .error .invalidPurpose
  else if (cap.reqPurpose &&& slot.allowedPurpose) != cap.reqPurpose then
    .error .purposeMismatch
  else if !isValidAlgPurpose slot.algId slot.allowedPurpose || !isValidAlgPurpose slot.algId cap.reqPurpose then
    .error .purposeMismatch
  else
    .ok ()

theorem isValidLockState_eq_true_iff (lockState : Nat) :
    isValidLockState lockState = true ↔
      lockState = lockStateBfu ∨
      lockState = lockStateUnlocked ∨
      lockState = lockStateScreenLocked ∨
      lockState = lockStateEmergencyWiped := by
  unfold isValidLockState
  simp [Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem isValidPurposeMask_eq_true_iff (mask : Nat) :
    isValidPurposeMask mask = true ↔
      mask ≠ 0 ∧ (mask &&& keyPurposeAll) = mask := by
  unfold isValidPurposeMask
  simp [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

theorem isValidPurposeMask_subset {subP supP : Nat}
    (hsubNz : subP ≠ 0)
    (hsub : (subP &&& supP) = subP)
    (hsup : isValidPurposeMask supP = true) :
    isValidPurposeMask subP = true := by
  rw [isValidPurposeMask_eq_true_iff] at hsup ⊢
  refine ⟨hsubNz, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  have hs := congrArg (fun x => Nat.testBit x i) hsub
  simp only [Nat.testBit_and] at hs
  have hm := congrArg (fun x => Nat.testBit x i) hsup.2
  simp only [Nat.testBit_and] at hm
  cases hbi : subP.testBit i
  · simp
  · rw [hbi] at hs
    simp only [Bool.true_and] at hs
    rw [hs] at hm
    simp only [Bool.true_and] at hm
    simp [hm]

theorem isAllowedCnsa2KeyAlg_eq_true_iff (algId : Nat) :
    isAllowedCnsa2KeyAlg algId = true ↔
      algId = keyAlgCnsa2Aes256Gcm ∨ algId = keyAlgCnsa2MlDsa87 := by
  unfold isAllowedCnsa2KeyAlg
  simp [Bool.or_eq_true, beq_iff_eq]

theorem keyAlgCnsa2_distinct :
    keyAlgCnsa2Aes256Gcm ≠ keyAlgCnsa2MlDsa87 := by
  decide

theorem isValidAlgPurpose_subset {algId subP supP : Nat}
    (hsubNz : subP ≠ 0)
    (hsub : (subP &&& supP) = subP)
    (hsup : isValidAlgPurpose algId supP = true) :
    isValidAlgPurpose algId subP = true := by
  unfold isValidAlgPurpose at hsup ⊢
  by_cases hmask : isValidPurposeMask supP = true
  · have hsubM : isValidPurposeMask subP = true := isValidPurposeMask_subset hsubNz hsub hmask
    simp only [hmask, hsubM, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
    by_cases hAes : algId = keyAlgCnsa2Aes256Gcm
    · simp only [hAes, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsup ⊢
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.zero_testBit]
      have hs := congrArg (fun x => Nat.testBit x i) hsub
      simp only [Nat.testBit_and] at hs
      have hm := congrArg (fun x => Nat.testBit x i) hsup
      simp only [Nat.testBit_and, Nat.zero_testBit] at hm
      cases hbi : subP.testBit i
      · simp
      · rw [hbi] at hs
        simp only [Bool.true_and] at hs
        rw [hs] at hm
        exact hm
    · have hAesB : (algId == keyAlgCnsa2Aes256Gcm) = false := beq_false_of_ne hAes
      simp only [hAesB, Bool.false_eq_true, ↓reduceIte] at hsup ⊢
      by_cases hDsa : algId = keyAlgCnsa2MlDsa87
      · simp only [hDsa, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsup ⊢
        subst hsup
        have hle : subP ≤ keyPurposeSign := by
          rw [← hsub]
          exact Nat.and_le_right
        unfold keyPurposeSign at hle ⊢
        omega
      · simp [beq_false_of_ne hDsa] at hsup
  · simp [hmask] at hsup

theorem authorizeKeyCap_eq_true_iff (lockState : Nat) (slot : KeySlot) (cap : KeyCap) :
    authorizeKeyCap lockState slot cap = true ↔
      slot.occupied = true ∧
      isAllowedCnsa2KeyAlg slot.algId = true ∧
      isValidLockState lockState = true ∧
      lockState ≠ lockStateEmergencyWiped ∧
      ¬(lockState ≠ lockStateUnlocked ∧ slot.isCredentialEncrypted = true) ∧
      cap.slotIdx < maxKeySlots ∧
      cap.capGen ≠ 0 ∧
      cap.capGen = slot.capGen ∧
      cap.ownerDomain = slot.ownerDomain ∧
      isValidPurposeMask slot.allowedPurpose = true ∧
      isValidPurposeMask cap.reqPurpose = true ∧
      (cap.reqPurpose &&& slot.allowedPurpose) = cap.reqPurpose ∧
      isValidAlgPurpose slot.algId slot.allowedPurpose = true ∧
      isValidAlgPurpose slot.algId cap.reqPurpose = true := by
  simp only [authorizeKeyCap, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hocc, halg, hvalid, hnw, hce, hidx, hnz, hgen, hdom, hslp, hrqp, hmask, hap1, hap2⟩
    refine ⟨hocc, halg, hvalid, hnw, ?_, hidx, hnz, hgen, hdom, hslp, hrqp, hmask, hap1, hap2⟩
    rintro ⟨hnu, hcet⟩
    simp [hnu, hcet] at hce
  · rintro ⟨hocc, halg, hvalid, hnw, hce, hidx, hnz, hgen, hdom, hslp, hrqp, hmask, hap1, hap2⟩
    refine ⟨hocc, halg, hvalid, hnw, ?_, hidx, hnz, hgen, hdom, hslp, hrqp, hmask, hap1, hap2⟩
    cases hb : (lockState != lockStateUnlocked)
    · left; rfl
    · right
      have hnu : lockState ≠ lockStateUnlocked := bne_iff_ne.mp hb
      cases hcet : slot.isCredentialEncrypted
      · rfl
      · exact False.elim (hce ⟨hnu, hcet⟩)

theorem authorizeKeyCap_rejects_zero_capGen (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hz : cap.capGen = 0) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, hz]

theorem authorizeKeyCap_rejects_alg_purpose_mismatch (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hmis : isValidAlgPurpose slot.algId cap.reqPurpose = false) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, hmis]

theorem authorizeKeyCap_rejects_non_cnsa2_alg (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (h : isAllowedCnsa2KeyAlg slot.algId = false) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, h]

theorem mintKeyCap_rejects_non_cnsa2_alg (lockState slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat)
    (h : isAllowedCnsa2KeyAlg slot.algId = false) :
    mintKeyCap lockState slotIdx slot reqPurpose = none := by
  unfold mintKeyCap
  simp [h]

theorem authorizeKeyCap_requires_occupied (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (h : slot.occupied = false) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, h]

theorem authorizeKeyCap_rejects_invalid_lockState (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hinv : isValidLockState lockState = false) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, hinv]

theorem authorizeKeyCap_rejects_emergencyWiped (slot : KeySlot) (cap : KeyCap) :
    authorizeKeyCap lockStateEmergencyWiped slot cap = false := by
  simp [authorizeKeyCap]

theorem authorizeKeyCap_bfu_blocks_ce (slot : KeySlot) (cap : KeyCap)
    (hce : slot.isCredentialEncrypted = true) :
    authorizeKeyCap lockStateBfu slot cap = false := by
  simp [authorizeKeyCap, hce, lockStateBfu, lockStateUnlocked]

theorem authorizeKeyCap_screenLocked_blocks_ce (slot : KeySlot) (cap : KeyCap)
    (hce : slot.isCredentialEncrypted = true) :
    authorizeKeyCap lockStateScreenLocked slot cap = false := by
  simp [authorizeKeyCap, hce, lockStateScreenLocked, lockStateUnlocked]

theorem authorizeKeyCap_rejects_oob_slotIdx (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hoob : cap.slotIdx ≥ maxKeySlots) :
    authorizeKeyCap lockState slot cap = false := by
  have hlt : ¬(cap.slotIdx < maxKeySlots) := Nat.not_lt_of_ge hoob
  simp [authorizeKeyCap, hlt]

theorem authorizeKeyCap_rejects_stale_capGen (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hgen : cap.capGen ≠ slot.capGen) :
    authorizeKeyCap lockState slot cap = false := by
  have hb : (cap.capGen == slot.capGen) = false := beq_false_of_ne hgen
  simp [authorizeKeyCap, hb]

theorem authorizeKeyCap_rejects_cross_domain (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hdom : cap.ownerDomain ≠ slot.ownerDomain) :
    authorizeKeyCap lockState slot cap = false := by
  have hb : (cap.ownerDomain == slot.ownerDomain) = false := beq_false_of_ne hdom
  simp [authorizeKeyCap, hb]

theorem authorizeKeyCap_rejects_zero_purpose (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hz : cap.reqPurpose = 0) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, isValidPurposeMask, hz]

theorem authorizeKeyCap_rejects_invalid_req_purpose (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hinv : isValidPurposeMask cap.reqPurpose = false) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, hinv]

theorem authorizeKeyCap_rejects_invalid_slot_purpose (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hinv : isValidPurposeMask slot.allowedPurpose = false) :
    authorizeKeyCap lockState slot cap = false := by
  simp [authorizeKeyCap, hinv]

theorem authorizeKeyCap_rejects_wrong_purpose (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (hp : (cap.reqPurpose &&& slot.allowedPurpose) ≠ cap.reqPurpose) :
    authorizeKeyCap lockState slot cap = false := by
  have hb : ((cap.reqPurpose &&& slot.allowedPurpose) == cap.reqPurpose) = false := beq_false_of_ne hp
  simp [authorizeKeyCap, hb]

theorem authorizeKeyCap_keyWords_independent
    (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    authorizeKeyCap lockState { slot with keyW0 := a0, keyW1 := a1, keyW2 := a2, keyW3 := a3 } cap =
    authorizeKeyCap lockState { slot with keyW0 := b0, keyW1 := b1, keyW2 := b2, keyW3 := b3 } cap := by
  rfl

theorem mintKeyCap_keyWords_independent
    (lockState slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    mintKeyCap lockState slotIdx { slot with keyW0 := a0, keyW1 := a1, keyW2 := a2, keyW3 := a3 } reqPurpose =
    mintKeyCap lockState slotIdx { slot with keyW0 := b0, keyW1 := b1, keyW2 := b2, keyW3 := b3 } reqPurpose := by
  rfl

theorem mintKeyCap_rejects_oob_slot (lockState slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat)
    (hoob : slotIdx ≥ maxKeySlots) :
    mintKeyCap lockState slotIdx slot reqPurpose = none := by
  unfold mintKeyCap
  have hlt : ¬(slotIdx < maxKeySlots) := Nat.not_lt_of_ge hoob
  simp [hlt]

theorem mintKeyCap_rejects_invalid_purpose (lockState slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat)
    (hinv : isValidPurposeMask reqPurpose = false) :
    mintKeyCap lockState slotIdx slot reqPurpose = none := by
  unfold mintKeyCap
  simp [hinv]

theorem mintKeyCap_rejects_bfu_ce (slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat)
    (hce : slot.isCredentialEncrypted = true) :
    mintKeyCap lockStateBfu slotIdx slot reqPurpose = none := by
  unfold mintKeyCap
  simp [hce, lockStateBfu, lockStateUnlocked]

theorem mintKeyCap_rejects_screenLocked_ce (slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat)
    (hce : slot.isCredentialEncrypted = true) :
    mintKeyCap lockStateScreenLocked slotIdx slot reqPurpose = none := by
  unfold mintKeyCap
  simp [hce, lockStateScreenLocked, lockStateUnlocked]

theorem mintKeyCap_rejects_emergencyWiped (slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat) :
    mintKeyCap lockStateEmergencyWiped slotIdx slot reqPurpose = none := by
  unfold mintKeyCap
  simp

theorem mintKeyCap_rejects_invalid_lockState (lockState slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat)
    (hinv : isValidLockState lockState = false) :
    mintKeyCap lockState slotIdx slot reqPurpose = none := by
  unfold mintKeyCap
  simp [hinv]

theorem mintKeyCap_authorized (lockState slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat) (cap : KeyCap)
    (h : mintKeyCap lockState slotIdx slot reqPurpose = some cap) :
    authorizeKeyCap lockState slot cap = true := by
  unfold mintKeyCap at h
  split at h
  · rename_i hcond
    cases h
    unfold authorizeKeyCap
    simp only [Bool.and_eq_true, beq_self_eq_true, and_true] at hcond ⊢
    exact hcond
  · cases h

theorem mintKeyCap_authorized_unlocked (slotIdx : Nat) (slot : KeySlot) (reqPurpose : Nat) (cap : KeyCap)
    (h : mintKeyCap lockStateUnlocked slotIdx slot reqPurpose = some cap) :
    authorizeKeyCap lockStateUnlocked slot cap = true :=
  mintKeyCap_authorized lockStateUnlocked slotIdx slot reqPurpose cap h

theorem authorizeKeyCap_de_bfu_eq_unlocked (slot : KeySlot) (cap : KeyCap)
    (hde : slot.isCredentialEncrypted = false) :
    authorizeKeyCap lockStateBfu slot cap = authorizeKeyCap lockStateUnlocked slot cap := by
  simp [authorizeKeyCap, hde, isValidLockState, lockStateBfu, lockStateUnlocked,
    lockStateScreenLocked, lockStateEmergencyWiped]

theorem authorizeKeyCap_de_screenLocked_eq_unlocked (slot : KeySlot) (cap : KeyCap)
    (hde : slot.isCredentialEncrypted = false) :
    authorizeKeyCap lockStateScreenLocked slot cap = authorizeKeyCap lockStateUnlocked slot cap := by
  simp [authorizeKeyCap, hde, isValidLockState, lockStateBfu, lockStateUnlocked,
    lockStateScreenLocked, lockStateEmergencyWiped]

theorem authorizeKeyCap_narrow_purpose (lockState : Nat) (slot : KeySlot) (cap : KeyCap) (subP : Nat)
    (hauth : authorizeKeyCap lockState slot cap = true)
    (hsubNz : subP ≠ 0)
    (hsub : (subP &&& cap.reqPurpose) = subP) :
    authorizeKeyCap lockState slot { cap with reqPurpose := subP } = true := by
  rw [authorizeKeyCap_eq_true_iff] at hauth ⊢
  rcases hauth with ⟨hocc, halg, hvalid, hnw, hbfu, hidx, hnz, hgen, hdom, hslp, hrqp, hmask, hap1, hap2⟩
  refine ⟨hocc, halg, hvalid, hnw, hbfu, hidx, hnz, hgen, hdom, hslp,
    isValidPurposeMask_subset hsubNz hsub hrqp, ?_, hap1, isValidAlgPurpose_subset hsubNz hsub hap2⟩
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  have hs := congrArg (fun x => Nat.testBit x i) hsub
  simp only [Nat.testBit_and] at hs
  have hm := congrArg (fun x => Nat.testBit x i) hmask
  simp only [Nat.testBit_and] at hm
  cases hbi : subP.testBit i
  · simp
  · rw [hbi] at hs
    simp only [Bool.true_and] at hs
    rw [hs] at hm
    simp only [Bool.true_and] at hm
    simp [hm]

theorem authorizeVaultCap_rejects_oob (lockState : Nat) (vault : List KeySlot) (cap : KeyCap)
    (hoob : cap.slotIdx ≥ maxKeySlots) :
    authorizeVaultCap lockState vault cap = false := by
  unfold authorizeVaultCap
  have hlt : ¬(cap.slotIdx < maxKeySlots) := Nat.not_lt_of_ge hoob
  simp [hlt]

theorem authorizeVaultCap_rejects_emergencyWiped (vault : List KeySlot) (cap : KeyCap) :
    authorizeVaultCap lockStateEmergencyWiped vault cap = false := by
  unfold authorizeVaultCap
  split
  · cases vault[cap.slotIdx]? with
    | none => rfl
    | some slot => exact authorizeKeyCap_rejects_emergencyWiped slot cap
  · rfl

theorem authorizeVaultCap_rejects_invalid_lockState (lockState : Nat) (vault : List KeySlot) (cap : KeyCap)
    (hinv : isValidLockState lockState = false) :
    authorizeVaultCap lockState vault cap = false := by
  unfold authorizeVaultCap
  split
  · cases vault[cap.slotIdx]? with
    | none => rfl
    | some slot => exact authorizeKeyCap_rejects_invalid_lockState lockState slot cap hinv
  · rfl

theorem authorizeVaultCap_keyWords_independent
    (lockState : Nat) (vault : List KeySlot) (cap : KeyCap)
    (w0 w1 w2 w3 : BitVec 64) :
    authorizeVaultCap lockState (vault.map (fun s => { s with keyW0 := w0, keyW1 := w1, keyW2 := w2, keyW3 := w3 })) cap =
    authorizeVaultCap lockState vault cap := by
  unfold authorizeVaultCap
  split
  · simp only [List.getElem?_map]
    cases vault[cap.slotIdx]? with
    | none => rfl
    | some slot => rfl
  · rfl

structure NonceGen where
  bootEpoch : Nat
  counter : Nat
  slotIdx : Nat
  deriving DecidableEq, Repr

structure AeadNonce96 where
  bootEpoch : Nat
  counter : Nat
  slotIdx : Nat
  deriving DecidableEq, Repr

def mintNonce (g : NonceGen) : Option (AeadNonce96 × NonceGen) :=
  if g.bootEpoch > maxBootEpoch || g.slotIdx >= maxKeySlots || g.counter >= maxNonceCounter then
    none
  else
    some (
      { bootEpoch := g.bootEpoch, counter := g.counter, slotIdx := g.slotIdx },
      { bootEpoch := g.bootEpoch, counter := g.counter + 1, slotIdx := g.slotIdx }
    )

def recoverBootEpochForSlot (persistedEpoch slotIdx : Nat) : Option NonceGen :=
  if persistedEpoch >= maxBootEpoch || slotIdx >= maxKeySlots then
    none
  else
    some { bootEpoch := persistedEpoch + 1, counter := 0, slotIdx := slotIdx }

def recoverBootEpochChecked (currentEpoch persistedEpoch slotIdx : Nat) : Option NonceGen :=
  if persistedEpoch < currentEpoch || persistedEpoch >= maxBootEpoch || slotIdx >= maxKeySlots then
    none
  else
    some { bootEpoch := persistedEpoch + 1, counter := 0, slotIdx := slotIdx }

def packNonce96 (n : AeadNonce96) : BitVec 96 :=
  (BitVec.ofNat 96 n.slotIdx <<< 64) |||
  (BitVec.ofNat 96 n.counter <<< 32) |||
  BitVec.ofNat 96 n.bootEpoch

inductive ReachableMints : NonceGen → AeadNonce96 → NonceGen → Prop where
  | one {g g' : NonceGen} {n : AeadNonce96} :
      mintNonce g = some (n, g') →
      ReachableMints g n g'
  | step {g g1 g2 : NonceGen} {n1 n2 : AeadNonce96} :
      mintNonce g = some (n1, g1) →
      ReachableMints g1 n2 g2 →
      ReachableMints g n2 g2

theorem mintNonce_none_iff (g : NonceGen) :
    mintNonce g = none ↔
      g.bootEpoch > maxBootEpoch ∨ g.slotIdx ≥ maxKeySlots ∨ g.counter ≥ maxNonceCounter := by
  unfold mintNonce
  by_cases h : (g.bootEpoch > maxBootEpoch || g.slotIdx >= maxKeySlots || g.counter >= maxNonceCounter) = true
  · simp only [h, ite_true, true_iff]
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq] at h
    rcases h with (he | hs) | hc
    · exact Or.inl he
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hc)
  · simp only [h, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq, not_or] at h
    omega

theorem mintNonce_some_iff (g g' : NonceGen) (n : AeadNonce96) :
    mintNonce g = some (n, g') ↔
      g.bootEpoch ≤ maxBootEpoch ∧
      g.slotIdx < maxKeySlots ∧
      g.counter < maxNonceCounter ∧
      n = { bootEpoch := g.bootEpoch, counter := g.counter, slotIdx := g.slotIdx } ∧
      g' = { bootEpoch := g.bootEpoch, counter := g.counter + 1, slotIdx := g.slotIdx } := by
  unfold mintNonce
  by_cases h : (g.bootEpoch > maxBootEpoch || g.slotIdx >= maxKeySlots || g.counter >= maxNonceCounter) = true
  · simp only [h, ite_true, reduceCtorEq, false_iff]
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq] at h
    rintro ⟨he, hs, hc, _, _⟩
    omega
  · simp only [h, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq]
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq, not_or] at h
    rcases h with ⟨⟨he, hs⟩, hc⟩
    constructor
    · rintro ⟨hn, hg'⟩
      exact ⟨by omega, by omega, by omega, hn.symm, hg'.symm⟩
    · rintro ⟨_, _, _, hn, hg'⟩
      exact ⟨hn.symm, hg'.symm⟩

theorem mintNonce_refuses_at_max (bootEpoch slotIdx : Nat) :
    mintNonce { bootEpoch := bootEpoch, counter := maxNonceCounter, slotIdx := slotIdx } = none := by
  rw [mintNonce_none_iff]
  exact Or.inr (Or.inr (Nat.le_refl maxNonceCounter))

theorem mintNonce_refuses_above_max (g : NonceGen) (h : g.counter ≥ maxNonceCounter) :
    mintNonce g = none := by
  exact (mintNonce_none_iff g).mpr (Or.inr (Or.inr h))

theorem mintNonce_refuses_epoch_oob (g : NonceGen) (h : g.bootEpoch > maxBootEpoch) :
    mintNonce g = none := by
  exact (mintNonce_none_iff g).mpr (Or.inl h)

theorem mintNonce_refuses_slot_oob (g : NonceGen) (h : g.slotIdx ≥ maxKeySlots) :
    mintNonce g = none := by
  exact (mintNonce_none_iff g).mpr (Or.inr (Or.inl h))

theorem mintNonce_bounds (g g' : NonceGen) (n : AeadNonce96)
    (h : mintNonce g = some (n, g')) :
    n.bootEpoch < 2 ^ 32 ∧ n.counter < 2 ^ 32 ∧ n.slotIdx < 2 ^ 32 := by
  rcases (mintNonce_some_iff g g' n).mp h with ⟨he, hs, hc, hn, _⟩
  rw [hn]
  simp only [maxBootEpoch, maxKeySlots, maxNonceCounter] at he hs hc ⊢
  refine ⟨by omega, by omega, by omega⟩

theorem mintNonce_preserves_bootEpoch (g g' : NonceGen) (n : AeadNonce96)
    (h : mintNonce g = some (n, g')) :
    g'.bootEpoch = g.bootEpoch ∧ n.bootEpoch = g.bootEpoch := by
  rcases (mintNonce_some_iff g g' n).mp h with ⟨_, _, _, hn, hg'⟩
  subst hn; subst hg'
  exact ⟨rfl, rfl⟩

theorem mintNonce_preserves_slotIdx (g g' : NonceGen) (n : AeadNonce96)
    (h : mintNonce g = some (n, g')) :
    g'.slotIdx = g.slotIdx ∧ n.slotIdx = g.slotIdx := by
  rcases (mintNonce_some_iff g g' n).mp h with ⟨_, _, _, hn, hg'⟩
  subst hn; subst hg'
  exact ⟨rfl, rfl⟩

theorem mintNonce_advances_counter (g g' : NonceGen) (n : AeadNonce96)
    (h : mintNonce g = some (n, g')) :
    n.counter = g.counter ∧ g'.counter = g.counter + 1 := by
  rcases (mintNonce_some_iff g g' n).mp h with ⟨_, _, _, hn, hg'⟩
  subst hn; subst hg'
  exact ⟨rfl, rfl⟩

theorem mintNonce_counter_lt_max (g g' : NonceGen) (n : AeadNonce96)
    (h : mintNonce g = some (n, g')) :
    n.counter < maxNonceCounter ∧ g'.counter ≤ maxNonceCounter := by
  rcases (mintNonce_some_iff g g' n).mp h with ⟨_, _, hc, hn, hg'⟩
  subst hn; subst hg'
  exact ⟨hc, hc⟩

theorem mintNonce_highest_emitted_counter (g g' : NonceGen) (n : AeadNonce96)
    (h : mintNonce g = some (n, g')) :
    n.counter ≤ 0xFFFFFFFD := by
  have hc := (mintNonce_counter_lt_max g g' n h).1
  change n.counter < 0xFFFFFFFE at hc
  omega

theorem mintNonce_two_step_counter_lt (g g1 g2 : NonceGen) (n1 n2 : AeadNonce96)
    (h1 : mintNonce g = some (n1, g1))
    (h2 : mintNonce g1 = some (n2, g2)) :
    n1.counter < n2.counter := by
  rcases (mintNonce_some_iff g g1 n1).mp h1 with ⟨_, _, _, hn1, hg1⟩
  rcases (mintNonce_some_iff g1 g2 n2).mp h2 with ⟨_, _, _, hn2, _⟩
  subst hn1; subst hg1; subst hn2
  exact Nat.lt_succ_self g.counter

theorem mintNonce_two_step_distinct (g g1 g2 : NonceGen) (n1 n2 : AeadNonce96)
    (h1 : mintNonce g = some (n1, g1))
    (h2 : mintNonce g1 = some (n2, g2)) :
    n1 ≠ n2 := by
  intro heq
  have hlt := mintNonce_two_step_counter_lt g g1 g2 n1 n2 h1 h2
  rw [heq] at hlt
  exact Nat.lt_irrefl n2.counter hlt

theorem reachableMints_invariants {g g' : NonceGen} {n : AeadNonce96}
    (h : ReachableMints g n g') :
    n.bootEpoch = g.bootEpoch ∧
    n.slotIdx = g.slotIdx ∧
    g.counter ≤ n.counter ∧
    n.bootEpoch ≤ maxBootEpoch ∧
    n.slotIdx < maxKeySlots ∧
    n.counter < maxNonceCounter ∧
    n.counter < g'.counter ∧
    g'.bootEpoch = g.bootEpoch ∧
    g'.slotIdx = g.slotIdx := by
  induction h with
  | one hm =>
    rcases (mintNonce_some_iff _ _ _).mp hm with ⟨he, hs, hc, hn, hg'⟩
    subst hn; subst hg'
    refine ⟨rfl, rfl, Nat.le_refl _, he, hs, hc, Nat.lt_succ_self _, rfl, rfl⟩
  | step hm _ ih =>
    rcases (mintNonce_some_iff _ _ _).mp hm with ⟨_, _, _, _, hg1⟩
    subst hg1
    rcases ih with ⟨he, hs, hle, heMax, hsMax, hltMax, hltNext, hge, hgs⟩
    refine ⟨he, hs, Nat.le_trans (Nat.le_succ _) hle, heMax, hsMax, hltMax, hltNext, hge, hgs⟩

theorem reachableMints_bounds {g g' : NonceGen} {n : AeadNonce96}
    (h : ReachableMints g n g') :
    n.bootEpoch < 2 ^ 32 ∧ n.counter < 2 ^ 32 ∧ n.slotIdx < 2 ^ 32 := by
  have inv := reachableMints_invariants h
  have he := inv.2.2.2.1
  have hs := inv.2.2.2.2.1
  have hc := inv.2.2.2.2.2.1
  simp only [maxBootEpoch, maxKeySlots, maxNonceCounter] at he hs hc
  omega

theorem mintNonce_intra_boot_chain_unique {g g1 g2 : NonceGen} {n1 n2 : AeadNonce96}
    (h1 : mintNonce g = some (n1, g1))
    (h2 : ReachableMints g1 n2 g2) :
    n1.counter < n2.counter ∧ n1 ≠ n2 := by
  rcases (mintNonce_some_iff g g1 n1).mp h1 with ⟨_, _, _, hn1, hg1⟩
  subst hn1; subst hg1
  have inv := reachableMints_invariants h2
  have hlt : g.counter < n2.counter := Nat.lt_of_lt_of_le (Nat.lt_succ_self g.counter) inv.2.2.1
  refine ⟨hlt, ?_⟩
  intro heq
  have hceq := congrArg AeadNonce96.counter heq
  simp only at hceq
  omega

theorem recoverBootEpochForSlot_none_iff (persistedEpoch slotIdx : Nat) :
    recoverBootEpochForSlot persistedEpoch slotIdx = none ↔
      persistedEpoch ≥ maxBootEpoch ∨ slotIdx ≥ maxKeySlots := by
  unfold recoverBootEpochForSlot
  by_cases h : (persistedEpoch >= maxBootEpoch || slotIdx >= maxKeySlots) = true
  · simp only [h, ite_true, true_iff]
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq] at h
    exact h
  · simp only [h, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq, not_or] at h
    omega

theorem recoverBootEpochForSlot_refuses_at_max (slotIdx : Nat) :
    recoverBootEpochForSlot maxBootEpoch slotIdx = none := by
  rw [recoverBootEpochForSlot_none_iff]
  exact Or.inl (Nat.le_refl maxBootEpoch)

theorem recoverBootEpochForSlot_refuses_oob_slot (persistedEpoch slotIdx : Nat)
    (hs : slotIdx ≥ maxKeySlots) :
    recoverBootEpochForSlot persistedEpoch slotIdx = none := by
  rw [recoverBootEpochForSlot_none_iff]
  exact Or.inr hs

theorem recoverBootEpochForSlot_advances_and_resets (persistedEpoch slotIdx : Nat) (g : NonceGen)
    (h : recoverBootEpochForSlot persistedEpoch slotIdx = some g) :
    g.bootEpoch = persistedEpoch + 1 ∧
    g.counter = 0 ∧
    g.slotIdx = slotIdx ∧
    g.bootEpoch ≤ maxBootEpoch ∧
    g.slotIdx < maxKeySlots := by
  unfold recoverBootEpochForSlot at h
  by_cases hbad : (persistedEpoch >= maxBootEpoch || slotIdx >= maxKeySlots) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq, not_or] at hbad
    subst h
    refine ⟨rfl, rfl, rfl, by simp only; omega, by simp only; omega⟩

theorem recoverBootEpochForSlot_distinct_slots
    (persistedEpoch slotA slotB : Nat) (gA gB : NonceGen)
    (hNe : slotA ≠ slotB)
    (hA : recoverBootEpochForSlot persistedEpoch slotA = some gA)
    (hB : recoverBootEpochForSlot persistedEpoch slotB = some gB) :
    gA.slotIdx ≠ gB.slotIdx := by
  have rA := (recoverBootEpochForSlot_advances_and_resets persistedEpoch slotA gA hA).2.2.1
  have rB := (recoverBootEpochForSlot_advances_and_resets persistedEpoch slotB gB hB).2.2.1
  rw [rA, rB]
  exact hNe

theorem recoverBootEpochChecked_rejects_rollback
    (currentEpoch persistedEpoch slotIdx : Nat)
    (hBack : persistedEpoch < currentEpoch) :
    recoverBootEpochChecked currentEpoch persistedEpoch slotIdx = none := by
  unfold recoverBootEpochChecked
  simp [hBack]

theorem recoverBootEpochChecked_advances_strictly
    (currentEpoch persistedEpoch slotIdx : Nat) (g : NonceGen)
    (h : recoverBootEpochChecked currentEpoch persistedEpoch slotIdx = some g) :
    currentEpoch < g.bootEpoch ∧
    g.bootEpoch = persistedEpoch + 1 ∧
    g.counter = 0 ∧
    g.slotIdx = slotIdx ∧
    g.bootEpoch ≤ maxBootEpoch ∧
    g.slotIdx < maxKeySlots := by
  unfold recoverBootEpochChecked at h
  by_cases hbad : (persistedEpoch < currentEpoch || persistedEpoch >= maxBootEpoch || slotIdx >= maxKeySlots) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    simp only [Bool.or_eq_true, ge_iff_le, decide_eq_true_eq, not_or] at hbad
    subst h
    rcases hbad with ⟨⟨hge, hlt⟩, hs⟩
    exact ⟨by simp only; omega, rfl, rfl, rfl, by simp only; omega, by simp only; omega⟩

theorem cross_reboot_forSlot_chain_unique
    (e slotA slotB : Nat) (gPre gPre' gPost gPost' : NonceGen) (nPre nPost : AeadNonce96)
    (he : gPre.bootEpoch = e)
    (hPre : ReachableMints gPre nPre gPre')
    (hRec : recoverBootEpochForSlot e slotB = some gPost)
    (hSlot : gPre.slotIdx = slotA)
    (hPost : ReachableMints gPost nPost gPost') :
    nPre.bootEpoch < nPost.bootEpoch ∧ nPre.slotIdx = slotA ∧ nPost.slotIdx = slotB ∧ nPre ≠ nPost := by
  have h1 := reachableMints_invariants hPre
  have h2 := recoverBootEpochForSlot_advances_and_resets e slotB gPost hRec
  have h3 := reachableMints_invariants hPost
  have hlt : nPre.bootEpoch < nPost.bootEpoch := by omega
  refine ⟨hlt, by rw [h1.2.1, hSlot], by rw [h3.2.1, h2.2.2.1], ?_⟩
  intro heq
  rw [heq] at hlt
  exact Nat.lt_irrefl nPost.bootEpoch hlt

theorem nonce_distinct_of_slotIdx_ne (n1 n2 : AeadNonce96) (h : n1.slotIdx ≠ n2.slotIdx) :
    n1 ≠ n2 := by
  intro heq
  exact h (congrArg AeadNonce96.slotIdx heq)

private theorem testBit_packNonce96 (n : AeadNonce96) (i : Nat)
    (he : n.bootEpoch < 2^32) (hc : n.counter < 2^32) :
    (i < 32 → (packNonce96 n).getLsbD i = n.bootEpoch.testBit i) ∧
    (32 ≤ i → i < 64 → (packNonce96 n).getLsbD i = n.counter.testBit (i - 32)) ∧
    (64 ≤ i → i < 96 → (packNonce96 n).getLsbD i = n.slotIdx.testBit (i - 64)) := by
  have hzero_ge32 : ∀ x k, x < 2^32 → 32 ≤ k → x.testBit k = false := by
    intro x k hx hk
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))
  have hbit96 : ∀ x j, j < 96 → (BitVec.ofNat 96 x).getLsbD j = x.testBit j := by
    intro x j hj
    rw [BitVec.getLsbD_ofNat]
    simp [hj]
  have hfold : ∀ (x : Nat) (s j : Nat), j < 96 →
      ((BitVec.ofNat 96 x) <<< s).getLsbD j = (decide (s ≤ j) && x.testBit (j - s)) := by
    intro x s j hj
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hsj : j < s
    · have hnot : ¬(s ≤ j) := by omega
      simp [hsj, hnot]
    · have hle : s ≤ j := by omega
      simp [hsj, hle, hj, hbit96 x (j - s) (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro hi
    unfold packNonce96
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hfold n.slotIdx 64 i (by omega),
        hfold n.counter 32 i (by omega), hbit96 n.bootEpoch i (by omega)]
    simp [show ¬(64 ≤ i) by omega, show ¬(32 ≤ i) by omega]
  · intro hi1 hi2
    unfold packNonce96
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hfold n.slotIdx 64 i (by omega),
        hfold n.counter 32 i (by omega), hbit96 n.bootEpoch i (by omega)]
    simp [show ¬(64 ≤ i) by omega, hi1, hzero_ge32 n.bootEpoch i he hi1]
  · intro hi1 hi2
    unfold packNonce96
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, hfold n.slotIdx 64 i (by omega),
        hfold n.counter 32 i (by omega), hbit96 n.bootEpoch i (by omega)]
    simp [hi1, show 32 ≤ i by omega, hzero_ge32 n.bootEpoch i he (by omega),
          hzero_ge32 n.counter (i - 32) hc (by omega)]

theorem packNonce96_injective (n1 n2 : AeadNonce96)
    (he1 : n1.bootEpoch < 2^32) (hc1 : n1.counter < 2^32) (hs1 : n1.slotIdx < 2^32)
    (he2 : n2.bootEpoch < 2^32) (hc2 : n2.counter < 2^32) (hs2 : n2.slotIdx < 2^32)
    (heq : packNonce96 n1 = packNonce96 n2) :
    n1 = n2 := by
  have hE : n1.bootEpoch = n2.bootEpoch := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 32
    · have h1 := (testBit_packNonce96 n1 i he1 hc1).1 hi
      have h2 := (testBit_packNonce96 n2 i he2 hc2).1 hi
      rw [← h1, ← h2, heq]
    · have hge : 32 ≤ i := Nat.le_of_not_lt hi
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he1 (Nat.pow_le_pow_right (by omega) hge)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he2 (Nat.pow_le_pow_right (by omega) hge))]
  have hC : n1.counter = n2.counter := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 32
    · have h1 := (testBit_packNonce96 n1 (i + 32) he1 hc1).2.1 (by omega) (by omega)
      have h2 := (testBit_packNonce96 n2 (i + 32) he2 hc2).2.1 (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [← h1, ← h2, heq]
    · have hge : 32 ≤ i := Nat.le_of_not_lt hi
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc1 (Nat.pow_le_pow_right (by omega) hge)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by omega) hge))]
  have hS : n1.slotIdx = n2.slotIdx := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 32
    · have h1 := (testBit_packNonce96 n1 (i + 64) he1 hc1).2.2 (by omega) (by omega)
      have h2 := (testBit_packNonce96 n2 (i + 64) he2 hc2).2.2 (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h1 h2
      rw [← h1, ← h2, heq]
    · have hge : 32 ≤ i := Nat.le_of_not_lt hi
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs1 (Nat.pow_le_pow_right (by omega) hge)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs2 (Nat.pow_le_pow_right (by omega) hge))]
  cases n1; cases n2
  simp only at hE hC hS
  subst hE; subst hC; subst hS
  rfl

theorem mintNonce_intra_boot_packNonce96_distinct {g g1 g2 : NonceGen} {n1 n2 : AeadNonce96}
    (h1 : mintNonce g = some (n1, g1))
    (h2 : ReachableMints g1 n2 g2) :
    packNonce96 n1 ≠ packNonce96 n2 := by
  intro heq
  have hb1 := mintNonce_bounds g g1 n1 h1
  have hb2 := reachableMints_bounds h2
  have hnEq := packNonce96_injective n1 n2 hb1.1 hb1.2.1 hb1.2.2 hb2.1 hb2.2.1 hb2.2.2 heq
  exact (mintNonce_intra_boot_chain_unique h1 h2).2 hnEq

theorem cross_reboot_forSlot_packNonce96_distinct
    (e slotA slotB : Nat) (gPre gPre' gPost gPost' : NonceGen) (nPre nPost : AeadNonce96)
    (he : gPre.bootEpoch = e)
    (hPre : ReachableMints gPre nPre gPre')
    (hRec : recoverBootEpochForSlot e slotB = some gPost)
    (hSlot : gPre.slotIdx = slotA)
    (hPost : ReachableMints gPost nPost gPost') :
    packNonce96 nPre ≠ packNonce96 nPost := by
  intro heq
  have hb1 := reachableMints_bounds hPre
  have hb2 := reachableMints_bounds hPost
  have hnEq := packNonce96_injective nPre nPost hb1.1 hb1.2.1 hb1.2.2 hb2.1 hb2.2.1 hb2.2.2 heq
  exact (cross_reboot_forSlot_chain_unique e slotA slotB gPre gPre' gPost gPost' nPre nPost he hPre hRec hSlot hPost).2.2.2 hnEq

inductive LockState where
  | bfu
  | unlocked
  | screenLocked
  | emergencyWiped
  deriving DecidableEq, Repr

def LockState.toCode : LockState → Nat
  | .bfu => lockStateBfu
  | .unlocked => lockStateUnlocked
  | .screenLocked => lockStateScreenLocked
  | .emergencyWiped => lockStateEmergencyWiped

def transitionLockState (cur next : LockState) : LockState :=
  match cur, next with
  | .emergencyWiped, _ => .emergencyWiped
  | _, .emergencyWiped => .emergencyWiped
  | .bfu, .screenLocked => .bfu
  | .unlocked, .bfu => .unlocked
  | .screenLocked, .bfu => .screenLocked
  | _, dst => dst

def transitionLockStateSeq (cur : LockState) (events : List LockState) : LockState :=
  events.foldl transitionLockState cur

def nextCapGen (gen : Nat) : Nat :=
  if gen < maxCapGen then gen + 1 else maxCapGen

def wipeSlot (slot : KeySlot) : KeySlot :=
  { occupied := false
    capGen := nextCapGen slot.capGen
    ownerDomain := 0
    allowedPurpose := 0
    isCredentialEncrypted := false
    algId := 0
    keyW0 := BitVec.ofNat 64 0
    keyW1 := BitVec.ofNat 64 0
    keyW2 := BitVec.ofNat 64 0
    keyW3 := BitVec.ofNat 64 0 }

def emergencyWipeVault (slots : List KeySlot) : List KeySlot :=
  slots.map wipeSlot

structure VaultState where
  lockState : LockState
  bootEpoch : Nat
  nonceCounter : Nat
  slots : List KeySlot
  deriving DecidableEq, Repr

def authorizeVaultStateCap (vs : VaultState) (cap : KeyCap) : Bool :=
  authorizeVaultCap vs.lockState.toCode vs.slots cap

def emergencyWipeVaultState (vs : VaultState) : VaultState :=
  { vs with
    lockState := .emergencyWiped
    nonceCounter := maxNonceCounter
    slots := emergencyWipeVault vs.slots }

def transitionVaultLock (vs : VaultState) (next : LockState) : VaultState :=
  match next with
  | .emergencyWiped => emergencyWipeVaultState vs
  | _ => { vs with lockState := transitionLockState vs.lockState next }

theorem lockState_toCode_injective (a b : LockState) (h : a.toCode = b.toCode) : a = b := by
  cases a <;> cases b <;> simp [LockState.toCode, lockStateBfu, lockStateUnlocked, lockStateScreenLocked, lockStateEmergencyWiped] at h <;> rfl

theorem lockState_toCode_valid (s : LockState) : isValidLockState s.toCode = true := by
  cases s <;> decide

theorem transitionLockState_emergencyWiped_absorbing (next : LockState) :
    transitionLockState .emergencyWiped next = .emergencyWiped := by
  cases next <;> rfl

theorem transitionLockState_emergencyWiped_never_unlocked (next : LockState) :
    transitionLockState .emergencyWiped next ≠ .unlocked := by
  cases next <;> decide

theorem transitionLockState_emergencyWiped_never_bfu (next : LockState) :
    transitionLockState .emergencyWiped next ≠ .bfu := by
  cases next <;> decide

theorem transitionLockState_emergencyWiped_never_screenLocked (next : LockState) :
    transitionLockState .emergencyWiped next ≠ .screenLocked := by
  cases next <;> decide

theorem transitionLockState_enter_wipe (cur : LockState) :
    transitionLockState cur .emergencyWiped = .emergencyWiped := by
  cases cur <;> rfl

theorem transitionLockState_never_downgrades_to_bfu (cur : LockState) (h : cur ≠ .bfu) :
    transitionLockState cur .bfu ≠ .bfu := by
  cases cur <;> simp_all [transitionLockState]

theorem transitionLockState_bfu_cannot_skip_to_screenLocked :
    transitionLockState .bfu .screenLocked = .bfu := by
  rfl

theorem transitionLockStateSeq_absorbing (events : List LockState) :
    transitionLockStateSeq .emergencyWiped events = .emergencyWiped := by
  unfold transitionLockStateSeq
  induction events with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldl_cons, transitionLockState_emergencyWiped_absorbing]
    exact ih

theorem transitionLockStateSeq_contains_wipe (cur : LockState) (events : List LockState)
    (hw : LockState.emergencyWiped ∈ events) :
    transitionLockStateSeq cur events = .emergencyWiped := by
  unfold transitionLockStateSeq
  induction events generalizing cur with
  | nil => cases hw
  | cons ev rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hw with
    | inl hhead =>
      subst hhead
      rw [transitionLockState_enter_wipe]
      exact transitionLockStateSeq_absorbing rest
    | inr htail =>
      exact ih (transitionLockState cur ev) htail

theorem wipeSlot_zeroes_keyWords (slot : KeySlot) :
    (wipeSlot slot).isZeroed := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem wipeSlot_clears_metadata (slot : KeySlot) :
    (wipeSlot slot).metadataCleared := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem wipeSlot_clears_occupied (slot : KeySlot) :
    (wipeSlot slot).occupied = false := by
  rfl

theorem wipeSlot_increments_capGen_below_max (slot : KeySlot) (h : slot.capGen < maxCapGen) :
    (wipeSlot slot).capGen = slot.capGen + 1 := by
  simp [wipeSlot, nextCapGen, h]

theorem wipeSlot_saturates_capGen_at_max (slot : KeySlot) (h : slot.capGen ≥ maxCapGen) :
    (wipeSlot slot).capGen = maxCapGen := by
  have hnot : ¬(slot.capGen < maxCapGen) := Nat.not_lt_of_ge h
  simp [wipeSlot, nextCapGen, hnot]

theorem wipeSlot_capGen_bounded (slot : KeySlot) (_h : slot.capGen ≤ maxCapGen) :
    (wipeSlot slot).capGen ≤ maxCapGen := by
  unfold wipeSlot nextCapGen
  by_cases hlt : slot.capGen < maxCapGen
  · simp [hlt]
    omega
  · simp [hlt]

theorem wipeSlot_invalidates_old_capGen (slot : KeySlot) (cap : KeyCap)
    (hmax : slot.capGen < maxCapGen)
    (hgen : cap.capGen = slot.capGen) :
    cap.capGen ≠ (wipeSlot slot).capGen := by
  rw [hgen, wipeSlot_increments_capGen_below_max slot hmax]
  omega

theorem wipeSlot_rejects_every_cap (lockState : Nat) (slot : KeySlot) (cap : KeyCap) :
    authorizeKeyCap lockState (wipeSlot slot) cap = false := by
  exact authorizeKeyCap_requires_occupied lockState (wipeSlot slot) cap rfl

theorem emergencyWipeVault_length (slots : List KeySlot) :
    (emergencyWipeVault slots).length = slots.length := by
  simp [emergencyWipeVault]

theorem emergencyWipeVault_all_zeroed (slots : List KeySlot) (s : KeySlot)
    (hs : s ∈ emergencyWipeVault slots) :
    s.isZeroed := by
  unfold emergencyWipeVault at hs
  rcases List.mem_map.mp hs with ⟨orig, _, rfl⟩
  exact wipeSlot_zeroes_keyWords orig

theorem emergencyWipeVault_all_metadata_cleared (slots : List KeySlot) (s : KeySlot)
    (hs : s ∈ emergencyWipeVault slots) :
    s.metadataCleared := by
  unfold emergencyWipeVault at hs
  rcases List.mem_map.mp hs with ⟨orig, _, rfl⟩
  exact wipeSlot_clears_metadata orig

theorem emergencyWipeVault_all_unoccupied (slots : List KeySlot) (s : KeySlot)
    (hs : s ∈ emergencyWipeVault slots) :
    s.occupied = false := by
  exact (emergencyWipeVault_all_metadata_cleared slots s hs).1

theorem emergencyWipeVault_invalidates_cap_at_idx (slots : List KeySlot) (i : Nat)
    (oldSlot : KeySlot) (cap : KeyCap)
    (hget : slots[i]? = some oldSlot)
    (hmax : oldSlot.capGen < maxCapGen)
    (hgen : cap.capGen = oldSlot.capGen) :
    ∃ wipedSlot,
      (emergencyWipeVault slots)[i]? = some wipedSlot ∧
      wipedSlot.isZeroed ∧
      wipedSlot.metadataCleared ∧
      cap.capGen ≠ wipedSlot.capGen := by
  refine ⟨wipeSlot oldSlot, ?_, wipeSlot_zeroes_keyWords oldSlot, wipeSlot_clears_metadata oldSlot,
    wipeSlot_invalidates_old_capGen oldSlot cap hmax hgen⟩
  simp [emergencyWipeVault, List.getElem?_map, hget]

theorem emergencyWipeVault_rejects_every_slot_cap (lockState : Nat) (slots : List KeySlot)
    (s : KeySlot) (cap : KeyCap) (hs : s ∈ emergencyWipeVault slots) :
    authorizeKeyCap lockState s cap = false := by
  exact authorizeKeyCap_requires_occupied lockState s cap (emergencyWipeVault_all_unoccupied slots s hs)

theorem emergencyWipeVault_rejects_vault_cap (lockState : Nat) (slots : List KeySlot) (cap : KeyCap) :
    authorizeVaultCap lockState (emergencyWipeVault slots) cap = false := by
  unfold authorizeVaultCap
  split
  · simp only [emergencyWipeVault, List.getElem?_map]
    cases slots[cap.slotIdx]? with
    | none => rfl
    | some slot => exact wipeSlot_rejects_every_cap lockState slot cap
  · rfl

theorem emergencyWipeVaultState_sets_wiped (vs : VaultState) :
    (emergencyWipeVaultState vs).lockState = .emergencyWiped := rfl

theorem emergencyWipeVaultState_exhausts_nonce (vs : VaultState) :
    (emergencyWipeVaultState vs).nonceCounter = maxNonceCounter := rfl

theorem emergencyWipeVaultState_all_zeroed (vs : VaultState) (s : KeySlot)
    (hs : s ∈ (emergencyWipeVaultState vs).slots) :
    s.isZeroed :=
  emergencyWipeVault_all_zeroed vs.slots s hs

theorem emergencyWipeVaultState_all_metadata_cleared (vs : VaultState) (s : KeySlot)
    (hs : s ∈ (emergencyWipeVaultState vs).slots) :
    s.metadataCleared :=
  emergencyWipeVault_all_metadata_cleared vs.slots s hs

theorem emergencyWipeVaultState_blocks_every_cap (vs : VaultState) (cap : KeyCap) :
    authorizeVaultStateCap (emergencyWipeVaultState vs) cap = false := by
  unfold authorizeVaultStateCap emergencyWipeVaultState
  exact authorizeVaultCap_rejects_emergencyWiped (emergencyWipeVault vs.slots) cap

theorem transitionVaultLock_after_wipe_stays_wiped (vs : VaultState) (next : LockState) :
    (transitionVaultLock (emergencyWipeVaultState vs) next).lockState = .emergencyWiped := by
  cases next <;> rfl

theorem transitionVaultLock_after_wipe_blocks_every_cap (vs : VaultState) (next : LockState) (cap : KeyCap) :
    authorizeVaultStateCap (transitionVaultLock (emergencyWipeVaultState vs) next) cap = false := by
  unfold authorizeVaultStateCap
  rw [transitionVaultLock_after_wipe_stays_wiped]
  exact authorizeVaultCap_rejects_emergencyWiped _ cap

def ctXorFold : List (BitVec 8) → List (BitVec 8) → BitVec 8
  | [], [] => BitVec.ofNat 8 0
  | a :: as, b :: bs => (a ^^^ b) ||| ctXorFold as bs
  | _, _ => BitVec.ofNat 8 0xFF

def ctTagEq (a b : List (BitVec 8)) : Bool :=
  a.length == b.length && (ctXorFold a b == BitVec.ofNat 8 0)

def ctTagEq16 (a b : List (BitVec 8)) : Bool :=
  a.length == 16 && b.length == 16 && (ctXorFold a b == BitVec.ofNat 8 0)

private theorem bv8_or_eq_zero_iff (x y : BitVec 8) :
    (x ||| y) = BitVec.ofNat 8 0 ↔ x = BitVec.ofNat 8 0 ∧ y = BitVec.ofNat 8 0 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at hbit
      simp [hbit.1]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit := congrArg (fun v => v.getLsbD i) h
      simp [BitVec.getLsbD_or] at hbit
      simp [hbit.2]
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bv8_xor_eq_zero_iff (x y : BitVec 8) :
    (x ^^^ y) = BitVec.ofNat 8 0 ↔ x = y := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun v => v.getLsbD i) h
    simp [BitVec.getLsbD_xor] at hbit
    exact hbit
  · intro h
    subst h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp

theorem ctXorFold_eq_zero_iff (a b : List (BitVec 8)) (hlen : a.length = b.length) :
    ctXorFold a b = BitVec.ofNat 8 0 ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [ctXorFold]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [ctXorFold, bv8_or_eq_zero_iff, bv8_xor_eq_zero_iff, ih ys hlen, List.cons.injEq]

theorem ctTagEq_eq_true_iff (a b : List (BitVec 8)) :
    ctTagEq a b = true ↔ a = b := by
  unfold ctTagEq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hfold⟩
    exact (ctXorFold_eq_zero_iff a b hlen).mp hfold
  · intro heq
    subst heq
    exact ⟨rfl, (ctXorFold_eq_zero_iff a a rfl).mpr rfl⟩

theorem ctTagEq16_eq_true_iff (a b : List (BitVec 8)) :
    ctTagEq16 a b = true ↔ a.length = 16 ∧ a = b := by
  unfold ctTagEq16
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hfold⟩
    exact ⟨ha, (ctXorFold_eq_zero_iff a b (by omega)).mp hfold⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨ha, ha⟩, (ctXorFold_eq_zero_iff a a rfl).mpr rfl⟩

theorem ctTagEq16_refl (a : List (BitVec 8)) (ha : a.length = 16) :
    ctTagEq16 a a = true := by
  exact (ctTagEq16_eq_true_iff a a).mpr ⟨ha, rfl⟩

theorem ctTagEq16_rejects_wrong_length (a b : List (BitVec 8)) (h : a.length ≠ 16) :
    ctTagEq16 a b = false := by
  have hb : (a.length == 16) = false := beq_false_of_ne h
  simp [ctTagEq16, hb]

theorem ctTagEq16_rejects_trailing_bytes (a : List (BitVec 8)) (extra : BitVec 8)
    (ha : a.length = 16) :
    ctTagEq16 a (a ++ [extra]) = false := by
  unfold ctTagEq16
  have hlen : (a ++ [extra]).length = 17 := by simp [ha]
  simp [ha, hlen]

private def sampleSignSlotCE : KeySlot := {
  occupied := true
  capGen := 1
  ownerDomain := 100
  allowedPurpose := keyPurposeSign
  isCredentialEncrypted := true
  algId := keyAlgCnsa2MlDsa87
  keyW0 := BitVec.ofNat 64 0xDEADBEEF12345678
  keyW1 := BitVec.ofNat 64 0x1122334455667788
  keyW2 := BitVec.ofNat 64 0x99AABBCCDDEEFF00
  keyW3 := BitVec.ofNat 64 0xCAFEBABE87654321
}

private def sampleBootSlotDE : KeySlot := {
  occupied := true
  capGen := 3
  ownerDomain := 1
  allowedPurpose := keyPurposeFbeWrap
  isCredentialEncrypted := false
  algId := keyAlgCnsa2Aes256Gcm
  keyW0 := BitVec.ofNat 64 0x0123456789ABCDEF
  keyW1 := BitVec.ofNat 64 0xFEDCBA9876543210
  keyW2 := BitVec.ofNat 64 0x0011223344556677
  keyW3 := BitVec.ofNat 64 0x8899AABBCCDDEEFF
}

private def sampleSignCap : KeyCap := {
  slotIdx := 0
  capGen := 1
  ownerDomain := 100
  reqPurpose := keyPurposeSign
}

private def sampleBootCap : KeyCap := {
  slotIdx := 1
  capGen := 3
  ownerDomain := 1
  reqPurpose := keyPurposeFbeWrap
}

theorem witness_valid_ce_key_when_unlocked :
    authorizeKeyCap lockStateUnlocked sampleSignSlotCE sampleSignCap = true := by
  decide

theorem attack_screen_locked_blocks_ce_key :
    authorizeKeyCap lockStateScreenLocked sampleSignSlotCE sampleSignCap = false := by
  decide

theorem attack_unknown_lock_state_rejected :
    authorizeKeyCap 99 sampleSignSlotCE sampleSignCap = false := by
  decide

theorem attack_oob_slot_rejected :
    authorizeKeyCap lockStateUnlocked sampleSignSlotCE { sampleSignCap with slotIdx := 99 } = false := by
  decide

theorem attack_bogus_purpose_mint_rejected :
    mintKeyCap lockStateUnlocked 0 { sampleSignSlotCE with allowedPurpose := 0x100 } 0x100 = none := by
  decide

theorem attack_confused_deputy_cross_domain :
    authorizeKeyCap lockStateUnlocked sampleSignSlotCE { sampleSignCap with ownerDomain := 200 } = false := by
  decide

theorem attack_wrong_purpose_escalation :
    authorizeKeyCap lockStateUnlocked sampleSignSlotCE { sampleSignCap with reqPurpose := keyPurposeSealAead } = false := by
  decide

theorem attack_combined_purpose_escalation :
    authorizeKeyCap lockStateUnlocked sampleSignSlotCE
      { sampleSignCap with reqPurpose := keyPurposeSign ||| keyPurposeSealAead } = false := by
  decide

theorem attack_zero_purpose_rejected :
    authorizeKeyCap lockStateUnlocked sampleSignSlotCE { sampleSignCap with reqPurpose := 0 } = false := by
  decide

theorem attack_stale_capGen_rejected :
    authorizeKeyCap lockStateUnlocked { sampleSignSlotCE with capGen := 2 } sampleSignCap = false := by
  decide

theorem attack_bfu_blocks_ce_key :
    authorizeKeyCap lockStateBfu sampleSignSlotCE sampleSignCap = false := by
  decide

theorem witness_bfu_allows_de_key :
    authorizeKeyCap lockStateBfu sampleBootSlotDE sampleBootCap = true := by
  decide

theorem witness_screen_locked_allows_de_key :
    authorizeKeyCap lockStateScreenLocked sampleBootSlotDE sampleBootCap = true := by
  decide

theorem attack_emergency_wiped_blocks_valid_de_key :
    authorizeKeyCap lockStateEmergencyWiped sampleBootSlotDE sampleBootCap = false := by
  decide

theorem attack_nonce_wrap_at_max :
    mintNonce { bootEpoch := 5, counter := maxNonceCounter, slotIdx := 2 } = none := by
  decide

theorem attack_epoch_wrap_at_max :
    recoverBootEpochForSlot maxBootEpoch 0 = none := by
  decide

theorem attack_epoch_rollback_rejected :
    recoverBootEpochChecked 10 9 0 = none := by
  decide

theorem witness_cross_reboot_nonce_strict :
    ∃ nPre gPre' gPost nPost gPost',
      mintNonce { bootEpoch := 7, counter := 41, slotIdx := 2 } = some (nPre, gPre') ∧
      recoverBootEpochForSlot 7 2 = some gPost ∧
      mintNonce gPost = some (nPost, gPost') ∧
      nPre.bootEpoch < nPost.bootEpoch ∧
      nPre.slotIdx = 2 ∧
      nPost.slotIdx = 2 ∧
      nPre ≠ nPost := by
  refine ⟨
    { bootEpoch := 7, counter := 41, slotIdx := 2 },
    { bootEpoch := 7, counter := 42, slotIdx := 2 },
    { bootEpoch := 8, counter := 0, slotIdx := 2 },
    { bootEpoch := 8, counter := 0, slotIdx := 2 },
    { bootEpoch := 8, counter := 1, slotIdx := 2 },
    by decide, by decide, by decide, by decide, rfl, rfl, by decide
  ⟩

theorem attack_wipe_revives_impossible :
    transitionLockState .emergencyWiped .unlocked = .emergencyWiped ∧
    transitionLockState .emergencyWiped .bfu = .emergencyWiped ∧
    transitionLockState .emergencyWiped .screenLocked = .emergencyWiped := by
  exact ⟨rfl, rfl, rfl⟩

theorem attack_lock_downgrade_to_bfu_impossible :
    transitionLockState .unlocked .bfu = .unlocked ∧
    transitionLockState .screenLocked .bfu = .screenLocked := by
  exact ⟨rfl, rfl⟩

theorem attack_pre_wipe_cap_after_wipe :
    let vs : VaultState := {
      lockState := .unlocked
      bootEpoch := 1
      nonceCounter := 5
      slots := [sampleSignSlotCE, sampleBootSlotDE]
    }
    authorizeVaultStateCap vs sampleSignCap = true ∧
    authorizeVaultStateCap (emergencyWipeVaultState vs) sampleSignCap = false ∧
    (∀ s ∈ (emergencyWipeVaultState vs).slots, s.isZeroed ∧ s.metadataCleared) := by
  intro vs
  refine ⟨by decide, by decide, ?_⟩
  intro s hs
  exact ⟨emergencyWipeVaultState_all_zeroed vs s hs,
         emergencyWipeVaultState_all_metadata_cleared vs s hs⟩

private def sampleTag16 : List (BitVec 8) :=
  List.replicate 16 (BitVec.ofNat 8 0xA5)

private def sampleTag16Tampered : List (BitVec 8) :=
  List.replicate 15 (BitVec.ofNat 8 0xA5) ++ [BitVec.ofNat 8 0xA4]

theorem attack_ct_tag_single_bit_flip :
    ctTagEq16 sampleTag16 sampleTag16 = true ∧
    ctTagEq16 sampleTag16 sampleTag16Tampered = false ∧
    ctTagEq16 sampleTag16 (sampleTag16 ++ [BitVec.ofNat 8 0x00]) = false := by
  exact ⟨by decide, by decide, by decide⟩

theorem createKeySlot_rejects_non_cnsa2
    (capGen ownerDomain allowedPurpose algId : Nat)
    (isCE : Bool) (w0 w1 w2 w3 : BitVec 64)
    (hbad : isAllowedCnsa2KeyAlg algId = false) :
    createKeySlot capGen ownerDomain allowedPurpose algId isCE w0 w1 w2 w3 =
      .error .classicalCryptoForbidden := by
  unfold createKeySlot
  simp [hbad]

theorem createKeySlot_ok_implies_cnsa2
    (capGen ownerDomain allowedPurpose algId : Nat)
    (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) (slot : KeySlot)
    (h : createKeySlot capGen ownerDomain allowedPurpose algId isCE w0 w1 w2 w3 = .ok slot) :
    isAllowedCnsa2KeyAlg algId = true ∧
    (algId = keyAlgCnsa2Aes256Gcm ∨ algId = keyAlgCnsa2MlDsa87) ∧
    slot.algId = algId := by
  unfold createKeySlot at h
  by_cases ha : isAllowedCnsa2KeyAlg algId = true
  · by_cases hwk : (ownerDomain == 0 || (w0 ||| w1 ||| w2 ||| w3) == 0#64) = true
    · simp [ha, hwk] at h
    · by_cases hp : isValidPurposeMask allowedPurpose = true
      · simp [ha, hwk, hp] at h
        subst h
        exact ⟨ha, (isAllowedCnsa2KeyAlg_eq_true_iff algId).mp ha, rfl⟩
      · simp [ha, hwk, hp] at h
  · simp [ha] at h

theorem sealWithSlot_rejects_non_cnsa2_req_alg
    (lockState : Nat) (slot : KeySlot) (cap : KeyCap) (algId : Nat)
    (hbad : isAllowedCnsa2KeyAlg algId = false) :
    sealWithSlot lockState slot cap algId = .error .classicalCryptoForbidden := by
  unfold sealWithSlot
  simp [hbad]

theorem sealWithSlot_rejects_non_cnsa2_slot_alg
    (lockState : Nat) (slot : KeySlot) (cap : KeyCap) (algId : Nat)
    (hbad : isAllowedCnsa2KeyAlg slot.algId = false) :
    sealWithSlot lockState slot cap algId = .error .classicalCryptoForbidden := by
  unfold sealWithSlot
  simp [hbad]

theorem sealWithSlot_ok_implies_cnsa2
    (lockState : Nat) (slot : KeySlot) (cap : KeyCap) (algId : Nat)
    (h : sealWithSlot lockState slot cap algId = .ok ()) :
    isAllowedCnsa2KeyAlg algId = true ∧
    isAllowedCnsa2KeyAlg slot.algId = true ∧
    authorizeKeyCap lockState slot cap = true := by
  unfold sealWithSlot at h
  by_cases ha : isAllowedCnsa2KeyAlg algId = true
  · by_cases hsa : isAllowedCnsa2KeyAlg slot.algId = true
    · simp only [ha, hsa, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
      cases hocc : slot.occupied
      · simp [hocc] at h
      · simp only [hocc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hls : (!isValidLockState lockState || lockState == lockStateEmergencyWiped ||
                        (lockState != lockStateUnlocked && slot.isCredentialEncrypted)) = true
        · simp [hls] at h
        · simp only [hls, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hidx : cap.slotIdx ≥ maxKeySlots
          · simp [hidx] at h
          · simp only [hidx, ↓reduceIte] at h
            by_cases hgen : (cap.capGen == 0 || cap.capGen != slot.capGen) = true
            · simp [hgen] at h
            · simp only [hgen, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hdom : (cap.ownerDomain != slot.ownerDomain) = true
              · simp [hdom] at h
              · simp only [hdom, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hpur : (!isValidPurposeMask slot.allowedPurpose ||
                                 !isValidPurposeMask cap.reqPurpose) = true
                · simp [hpur] at h
                · simp only [hpur, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hmask : ((cap.reqPurpose &&& slot.allowedPurpose) != cap.reqPurpose) = true
                  · simp [hmask] at h
                  · simp only [hmask, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hap : (!isValidAlgPurpose slot.algId slot.allowedPurpose ||
                                    !isValidAlgPurpose slot.algId cap.reqPurpose) = true
                    · simp [hap] at h
                    · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or, bne_iff_ne] at hls hgen hdom hpur hmask hap
                      have hlsV : isValidLockState lockState = true := by
                        cases hv : isValidLockState lockState <;> simp_all
                      have hspV : isValidPurposeMask slot.allowedPurpose = true := by
                        cases hv : isValidPurposeMask slot.allowedPurpose <;> simp_all
                      have hrpV : isValidPurposeMask cap.reqPurpose = true := by
                        cases hv : isValidPurposeMask cap.reqPurpose <;> simp_all
                      have hap1 : isValidAlgPurpose slot.algId slot.allowedPurpose = true := by
                        cases hv : isValidAlgPurpose slot.algId slot.allowedPurpose <;> simp_all
                      have hap2 : isValidAlgPurpose slot.algId cap.reqPurpose = true := by
                        cases hv : isValidAlgPurpose slot.algId cap.reqPurpose <;> simp_all
                      have hgenEq : cap.capGen = slot.capGen := Decidable.of_not_not hgen.2
                      have hdomEq : cap.ownerDomain = slot.ownerDomain := Decidable.of_not_not hdom
                      have hmaskEq : (cap.reqPurpose &&& slot.allowedPurpose) = cap.reqPurpose :=
                        Decidable.of_not_not hmask
                      have hlt : cap.slotIdx < maxKeySlots := Nat.lt_of_not_ge hidx
                      refine ⟨ha, hsa, ?_⟩
                      rw [authorizeKeyCap_eq_true_iff]
                      refine ⟨hocc, hsa, hlsV, hls.1.2, ?_, hlt, hgen.1, hgenEq, hdomEq, hspV, hrpV, hmaskEq, hap1, hap2⟩
                      rintro ⟨hnu, hce⟩
                      exact hls.2 (by simp [hnu, hce])
    · simp [ha, hsa] at h
  · simp [ha] at h

theorem createKeySlot_accepts_aes256Gcm :
    (createKeySlot 1 10 keyPurposeSealAead keyAlgCnsa2Aes256Gcm true
      1#64 2#64 3#64 4#64).isOk = true := by
  decide

theorem createKeySlot_accepts_mlDsa87 :
    (createKeySlot 1 10 keyPurposeSign keyAlgCnsa2MlDsa87 true
      1#64 2#64 3#64 4#64).isOk = true := by
  decide

theorem createKeySlot_rejects_all_zero_key
    (capGen ownerDomain allowedPurpose algId : Nat) (isCE : Bool)
    (ha : isAllowedCnsa2KeyAlg algId = true) :
    createKeySlot capGen ownerDomain allowedPurpose algId isCE 0#64 0#64 0#64 0#64 =
      .error .invalidPurpose := by
  unfold createKeySlot
  simp [ha]

theorem createKeySlot_rejects_zero_domain
    (capGen allowedPurpose algId : Nat) (isCE : Bool) (w0 w1 w2 w3 : BitVec 64)
    (ha : isAllowedCnsa2KeyAlg algId = true) :
    createKeySlot capGen 0 allowedPurpose algId isCE w0 w1 w2 w3 =
      .error .invalidPurpose := by
  unfold createKeySlot
  simp [ha]

theorem createKeySlot_rejects_legacy_aes128
    (capGen ownerDomain allowedPurpose : Nat) (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) :
    createKeySlot capGen ownerDomain allowedPurpose keyAlgLegacyAes128Gcm isCE w0 w1 w2 w3 =
      .error .classicalCryptoForbidden :=
  createKeySlot_rejects_non_cnsa2 _ _ _ _ _ _ _ _ _ (by decide)

theorem createKeySlot_rejects_legacy_chacha20
    (capGen ownerDomain allowedPurpose : Nat) (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) :
    createKeySlot capGen ownerDomain allowedPurpose keyAlgLegacyChacha20 isCE w0 w1 w2 w3 =
      .error .classicalCryptoForbidden :=
  createKeySlot_rejects_non_cnsa2 _ _ _ _ _ _ _ _ _ (by decide)

theorem createKeySlot_rejects_legacy_ed25519
    (capGen ownerDomain allowedPurpose : Nat) (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) :
    createKeySlot capGen ownerDomain allowedPurpose keyAlgLegacyEd25519 isCE w0 w1 w2 w3 =
      .error .classicalCryptoForbidden :=
  createKeySlot_rejects_non_cnsa2 _ _ _ _ _ _ _ _ _ (by decide)

theorem createKeySlot_rejects_legacy_ecdsaP256
    (capGen ownerDomain allowedPurpose : Nat) (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) :
    createKeySlot capGen ownerDomain allowedPurpose keyAlgLegacyEcdsaP256 isCE w0 w1 w2 w3 =
      .error .classicalCryptoForbidden :=
  createKeySlot_rejects_non_cnsa2 _ _ _ _ _ _ _ _ _ (by decide)

theorem createKeySlot_rejects_legacy_rsa2048
    (capGen ownerDomain allowedPurpose : Nat) (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) :
    createKeySlot capGen ownerDomain allowedPurpose keyAlgLegacyRsa2048 isCE w0 w1 w2 w3 =
      .error .classicalCryptoForbidden :=
  createKeySlot_rejects_non_cnsa2 _ _ _ _ _ _ _ _ _ (by decide)

theorem createKeySlot_rejects_zero_alg
    (capGen ownerDomain allowedPurpose : Nat) (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) :
    createKeySlot capGen ownerDomain allowedPurpose 0 isCE w0 w1 w2 w3 =
      .error .classicalCryptoForbidden :=
  createKeySlot_rejects_non_cnsa2 _ _ _ _ _ _ _ _ _ (by decide)

theorem sealWithSlot_rejects_legacy_aes128
    (lockState : Nat) (slot : KeySlot) (cap : KeyCap) :
    sealWithSlot lockState slot cap keyAlgLegacyAes128Gcm = .error .classicalCryptoForbidden :=
  sealWithSlot_rejects_non_cnsa2_req_alg _ _ _ _ (by decide)

theorem sealWithSlot_rejects_legacy_chacha20
    (lockState : Nat) (slot : KeySlot) (cap : KeyCap) :
    sealWithSlot lockState slot cap keyAlgLegacyChacha20 = .error .classicalCryptoForbidden :=
  sealWithSlot_rejects_non_cnsa2_req_alg _ _ _ _ (by decide)

theorem sealWithSlot_rejects_legacy_ed25519
    (lockState : Nat) (slot : KeySlot) (cap : KeyCap) :
    sealWithSlot lockState slot cap keyAlgLegacyEd25519 = .error .classicalCryptoForbidden :=
  sealWithSlot_rejects_non_cnsa2_req_alg _ _ _ _ (by decide)

def isValidAlgPurpose32 (algId purpose : BitVec 32) : Bool :=
  let maskOk := (purpose != 0#32) && ((purpose &&& BitVec.ofNat 32 keyPurposeAll) == purpose)
  if !maskOk then false
  else if algId == BitVec.ofNat 32 keyAlgCnsa2Aes256Gcm then
    (purpose &&& BitVec.ofNat 32 keyPurposeSign) == 0#32
  else if algId == BitVec.ofNat 32 keyAlgCnsa2MlDsa87 then
    purpose == BitVec.ofNat 32 keyPurposeSign
  else
    false

def createKeySlotStrict (capGen ownerDomain : Nat) (allowedPurpose algId : BitVec 32)
    (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) : Except KeyError KeySlot :=
  if !isAllowedCnsa2KeyAlg algId.toNat then
    .error .classicalCryptoForbidden
  else if ownerDomain == 0 || (w0 ||| w1 ||| w2 ||| w3) == 0#64 then
    .error .invalidPurpose
  else if !isValidPurposeMask allowedPurpose.toNat then
    .error .invalidPurpose
  else if !isValidAlgPurpose32 algId allowedPurpose then
    .error .purposeMismatch
  else
    .ok {
      occupied := true
      capGen := capGen
      ownerDomain := ownerDomain
      allowedPurpose := allowedPurpose.toNat
      isCredentialEncrypted := isCE
      algId := algId.toNat
      keyW0 := w0
      keyW1 := w1
      keyW2 := w2
      keyW3 := w3
    }

def mintAeadNonceStrict (lockState : Nat) (slot : KeySlot) (cap : KeyCap) (ctr : BitVec 32) :
    Except KeyError (BitVec 32) :=
  if !authorizeKeyCap lockState slot cap then
    .error .purposeMismatch
  else if slot.algId != keyAlgCnsa2Aes256Gcm then
    .error .purposeMismatch
  else if ctr.toNat ≥ maxNonceCounter then
    .error .nonceExhausted
  else
    .ok ctr

def aes256GcmMaxPtLen : Nat := 68719476704

inductive FbeResult where
  | ok (authOk : Bool) (out : List (BitVec 8))
  | err (code : KeyError) (zeroedOut : List (BitVec 8))
deriving DecidableEq, Repr

def sealFbeDekChecked (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (isCe : Bool) (dekPt : List (BitVec 8)) (outLen : Nat)
    (aeadSeal : KeySlot → List (BitVec 8) → List (BitVec 8) × List (BitVec 8)) :
    Except KeyError (List (BitVec 8) × List (BitVec 8)) :=
  if lockState == lockStateEmergencyWiped then .error .invalidLockState
  else if !authorizeKeyCap lockState slot cap then .error .purposeMismatch
  else if slot.algId != keyAlgCnsa2Aes256Gcm then .error .purposeMismatch
  else if isCe && (lockState == lockStateBfu || lockState == lockStateScreenLocked) then
    .error .invalidLockState
  else if isCe != slot.isCredentialEncrypted then .error .purposeMismatch
  else if dekPt.length == 0 || outLen != dekPt.length || dekPt.length > aes256GcmMaxPtLen then
    .error .invalidPurpose
  else .ok (aeadSeal slot dekPt)

def openFbeDekChecked (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (nonce : AeadNonce96) (isCe : Bool) (dekCt tag expectedTag : List (BitVec 8))
    (outInit : List (BitVec 8)) (aeadDec : KeySlot → List (BitVec 8) → List (BitVec 8)) :
    FbeResult :=
  let scrubbed := List.replicate outInit.length (0#8)
  if lockState == lockStateEmergencyWiped then .err .invalidLockState scrubbed
  else if !slot.occupied then .err .slotUnoccupied scrubbed
  else if !authorizeKeyCap lockState slot cap then .err .purposeMismatch scrubbed
  else if slot.algId != keyAlgCnsa2Aes256Gcm then .err .purposeMismatch scrubbed
  else if isCe && (lockState == lockStateBfu || lockState == lockStateScreenLocked) then
    .err .invalidLockState scrubbed
  else if isCe != slot.isCredentialEncrypted then .err .purposeMismatch scrubbed
  else if nonce.slotIdx != cap.slotIdx then .err .slotOutOfBounds scrubbed
  else if dekCt.length == 0 || outInit.length != dekCt.length ||
          dekCt.length > aes256GcmMaxPtLen || tag.length != 16 then
    .err .invalidPurpose scrubbed
  else if !ctTagEq16 expectedTag tag then .ok false scrubbed
  else .ok true (aeadDec slot dekCt)

structure VolatileScrubState where
  rawBytes : List (BitVec 8)
  dcCivacDone : Bool
  dsbIshDone : Bool
  compilerFenceDone : Bool
deriving DecidableEq, Repr

def zeroRangeBytes : List (BitVec 8) → Nat → Nat → Nat → List (BitVec 8)
  | [], _, _, _ => []
  | b :: rest, idx, off, len =>
      (if off ≤ idx && idx < off + len then 0#8 else b) :: zeroRangeBytes rest (idx + 1) off len

theorem zeroRangeBytes_length (xs : List (BitVec 8)) (idx off len : Nat) :
    (zeroRangeBytes xs idx off len).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp [zeroRangeBytes, ih]

theorem zeroRangeBytes_getElem_zero (xs : List (BitVec 8)) (idx off len i : Nat)
    (hi : i < (zeroRangeBytes xs idx off len).length)
    (hlo : off ≤ idx + i) (hhi : idx + i < off + len) :
    (zeroRangeBytes xs idx off len)[i]'hi = 0#8 := by
  induction xs generalizing idx i with
  | nil => cases hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hlo hhi
      simp [zeroRangeBytes, hlo, hhi]
    | succ j =>
      simp only [zeroRangeBytes, List.getElem_cons_succ]
      apply ih
      · omega
      · omega

def scrubRawRangeChecked (st : VolatileScrubState) (off len : Nat) : Option VolatileScrubState :=
  if off + len > st.rawBytes.length then none
  else
    some {
      rawBytes := zeroRangeBytes st.rawBytes 0 off len
      dcCivacDone := true
      dsbIshDone := true
      compilerFenceDone := true
    }

theorem keystore_rejects_mldsa87_for_fbe_wrap (capGen ownerDomain : Nat)
    (isCE : Bool) (w0 w1 w2 w3 : BitVec 64) :
    createKeySlotStrict capGen ownerDomain (BitVec.ofNat 32 keyPurposeFbeWrap)
      (BitVec.ofNat 32 keyAlgCnsa2MlDsa87) isCE w0 w1 w2 w3 = .error .purposeMismatch ∨
    createKeySlotStrict capGen ownerDomain (BitVec.ofNat 32 keyPurposeFbeWrap)
      (BitVec.ofNat 32 keyAlgCnsa2MlDsa87) isCE w0 w1 w2 w3 = .error .invalidPurpose := by
  have hAlg : isAllowedCnsa2KeyAlg (BitVec.ofNat 32 keyAlgCnsa2MlDsa87).toNat = true := by decide
  have hPurp : isValidPurposeMask (BitVec.ofNat 32 keyPurposeFbeWrap).toNat = true := by decide
  have hApF : isValidAlgPurpose32 (BitVec.ofNat 32 keyAlgCnsa2MlDsa87)
      (BitVec.ofNat 32 keyPurposeFbeWrap) = false := by decide
  change isAllowedCnsa2KeyAlg (keyAlgCnsa2MlDsa87 % 4294967296) = true at hAlg
  change isValidPurposeMask (keyPurposeFbeWrap % 4294967296) = true at hPurp
  unfold createKeySlotStrict
  by_cases hwk : (ownerDomain == 0 || (w0 ||| w1 ||| w2 ||| w3) == 0#64) = true
  · right; simp [hAlg, hwk]
  · left; simp [hAlg, hPurp, hApF, hwk]

theorem keystore_rejects_mldsa87_for_seal_aead :
    isValidAlgPurpose32 (BitVec.ofNat 32 keyAlgCnsa2MlDsa87) (BitVec.ofNat 32 keyPurposeSealAead) = false := by
  decide

theorem keystore_rejects_aes256gcm_for_sign :
    isValidAlgPurpose32 (BitVec.ofNat 32 keyAlgCnsa2Aes256Gcm) (BitVec.ofNat 32 keyPurposeSign) = false := by
  decide

theorem keystore_mint_nonce_rejects_mldsa87 (lockState : Nat) (slot : KeySlot) (cap : KeyCap) (ctr : BitVec 32)
    (halg : slot.algId = keyAlgCnsa2MlDsa87) :
    mintAeadNonceStrict lockState slot cap ctr = .error .purposeMismatch := by
  unfold mintAeadNonceStrict
  simp [halg, keyAlgCnsa2MlDsa87, keyAlgCnsa2Aes256Gcm]

theorem sealFbeDek_rejects_ce_de_class_mismatch (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (isCe : Bool) (dekPt : List (BitVec 8)) (outLen : Nat)
    (aeadSeal : KeySlot → List (BitVec 8) → List (BitVec 8) × List (BitVec 8))
    (hmis : isCe ≠ slot.isCredentialEncrypted) :
    ∃ err, sealFbeDekChecked lockState slot cap isCe dekPt outLen aeadSeal = .error err := by
  unfold sealFbeDekChecked
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · simp [hmis]

theorem sealFbeDek_rejects_bfu_ce_key (slot : KeySlot) (cap : KeyCap)
    (dekPt : List (BitVec 8)) (outLen : Nat)
    (aeadSeal : KeySlot → List (BitVec 8) → List (BitVec 8) × List (BitVec 8)) :
    ∃ err, sealFbeDekChecked lockStateBfu slot cap true dekPt outLen aeadSeal = .error err := by
  unfold sealFbeDekChecked
  simp [lockStateBfu, lockStateEmergencyWiped]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem openFbeDek_rejects_bad_tag_and_zeroizes_dek (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (nonce : AeadNonce96) (isCe : Bool) (dekCt tag expectedTag outInit : List (BitVec 8))
    (aeadDec : KeySlot → List (BitVec 8) → List (BitVec 8))
    (hne : tag ≠ expectedTag) :
    ∃ zout,
      (openFbeDekChecked lockState slot cap nonce isCe dekCt tag expectedTag outInit aeadDec =
        .ok false zout ∨
       ∃ code, openFbeDekChecked lockState slot cap nonce isCe dekCt tag expectedTag outInit aeadDec =
        .err code zout) ∧
      zout = List.replicate outInit.length 0#8 ∧
      (∀ b ∈ zout, b = 0#8) := by
  have htagF : ctTagEq16 expectedTag tag = false := by
    cases hb : ctTagEq16 expectedTag tag with
    | false => rfl
    | true =>
      have heq := ((ctTagEq16_eq_true_iff expectedTag tag).mp hb).2
      exact absurd heq.symm hne
  refine ⟨List.replicate outInit.length 0#8, ?_, rfl, fun b hb => List.eq_of_mem_replicate hb⟩
  unfold openFbeDekChecked
  dsimp only
  split
  · exact .inr ⟨_, rfl⟩
  · split
    · exact .inr ⟨_, rfl⟩
    · split
      · exact .inr ⟨_, rfl⟩
      · split
        · exact .inr ⟨_, rfl⟩
        · split
          · exact .inr ⟨_, rfl⟩
          · split
            · exact .inr ⟨_, rfl⟩
            · split
              · exact .inr ⟨_, rfl⟩
              · split
                · exact .inr ⟨_, rfl⟩
                · left; simp [htagF]

theorem openFbeDek_rejects_nonce_slot_mismatch (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (nonce : AeadNonce96) (isCe : Bool) (dekCt tag expectedTag outInit : List (BitVec 8))
    (aeadDec : KeySlot → List (BitVec 8) → List (BitVec 8))
    (hmis : nonce.slotIdx ≠ cap.slotIdx) :
    ∃ code zout,
      openFbeDekChecked lockState slot cap nonce isCe dekCt tag expectedTag outInit aeadDec =
        .err code zout ∧
      zout = List.replicate outInit.length 0#8 := by
  unfold openFbeDekChecked
  dsimp only
  split
  · exact ⟨_, _, rfl, rfl⟩
  · split
    · exact ⟨_, _, rfl, rfl⟩
    · split
      · exact ⟨_, _, rfl, rfl⟩
      · split
        · exact ⟨_, _, rfl, rfl⟩
        · split
          · exact ⟨_, _, rfl, rfl⟩
          · split
            · exact ⟨_, _, rfl, rfl⟩
            · simp [hmis]

theorem openFbeDek_rejects_revoked_slot (lockState : Nat) (slot : KeySlot) (cap : KeyCap)
    (nonce : AeadNonce96) (isCe : Bool) (dekCt tag expectedTag outInit : List (BitVec 8))
    (aeadDec : KeySlot → List (BitVec 8) → List (BitVec 8)) :
    ∃ code zout,
      openFbeDekChecked lockState (wipeSlot slot) cap nonce isCe dekCt tag expectedTag outInit aeadDec =
        .err code zout := by
  unfold openFbeDekChecked
  have hocc : (wipeSlot slot).occupied = false := (wipeSlot_clears_metadata slot).1
  dsimp only
  split
  · exact ⟨_, _, rfl⟩
  · simp [hocc]

inductive LockTransitionError where
  | emergencyWiped
  | invalidLockTransition
  | authRequired
deriving DecidableEq, Repr

def isValidLockTransition (cur next : LockState) : Bool :=
  match cur, next with
  | .emergencyWiped, _ => false
  | _, .emergencyWiped => true
  | .bfu, .unlocked => true
  | .unlocked, .unlocked => true
  | .unlocked, .screenLocked => true
  | .screenLocked, .unlocked => true
  | .screenLocked, .screenLocked => true
  | .bfu, .bfu => true
  | _, _ => false

def transitionLockStateChecked (cur next : LockState) (unlockVerified : Bool) :
    Except LockTransitionError LockState :=
  match cur, next with
  | .emergencyWiped, _ => .error .emergencyWiped
  | _, .emergencyWiped => .ok .emergencyWiped
  | _, _ =>
    if !isValidLockTransition cur next then .error .invalidLockTransition
    else if next == .unlocked && cur != .unlocked && !unlockVerified then .error .authRequired
    else .ok next

theorem transitionLockStateChecked_emergencyWiped_fails_closed (next : LockState) (uv : Bool) :
    transitionLockStateChecked .emergencyWiped next uv = .error .emergencyWiped := by
  cases next <;> rfl

theorem transitionLockStateChecked_rejects_unverified_unlock (cur : LockState)
    (hLocked : cur = .bfu ∨ cur = .screenLocked) :
    transitionLockStateChecked cur .unlocked false = .error .authRequired := by
  rcases hLocked with rfl | rfl <;> rfl

theorem transitionLockStateChecked_rejects_invalid_transition (uv : Bool) :
    transitionLockStateChecked .bfu .screenLocked uv = .error .invalidLockTransition ∧
    transitionLockStateChecked .unlocked .bfu uv = .error .invalidLockTransition ∧
    transitionLockStateChecked .screenLocked .bfu uv = .error .invalidLockTransition := by
  exact ⟨rfl, rfl, rfl⟩

theorem scrubRawRangeChecked_zeroes_target_and_issues_barriers
    (st st' : VolatileScrubState) (off len : Nat)
    (h : scrubRawRangeChecked st off len = some st') :
    st'.dcCivacDone = true ∧
    st'.dsbIshDone = true ∧
    st'.compilerFenceDone = true ∧
    st'.rawBytes.length = st.rawBytes.length ∧
    ∀ i (hi : i < st'.rawBytes.length), off ≤ i → i < off + len → st'.rawBytes[i]'hi = 0#8 := by
  unfold scrubRawRangeChecked at h
  split at h
  · contradiction
  · cases h
    refine ⟨rfl, rfl, rfl, zeroRangeBytes_length _ _ _ _, ?_⟩
    intro i hi hlo hhi
    exact zeroRangeBytes_getElem_zero st.rawBytes 0 off len i hi (by omega) (by omega)

end BraceSec
