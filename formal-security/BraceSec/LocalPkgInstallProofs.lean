import BraceSec.LocalInstallPerm

set_option autoImplicit false

namespace BraceSec

def installerConfirmDwellMs : Nat := 1500
def localDevBundleMagic : BitVec 64 := 0x31444E4244455242#64
def maxQuarantineSlots : Nat := 16
def maxElfSegFlags : Nat := 8

def aotSegR : BitVec 32 := 1#32
def aotSegW : BitVec 32 := 2#32
def aotSegX : BitVec 32 := 4#32
def aotSegRx : BitVec 32 := 5#32
def aotSegWxMask : BitVec 32 := 6#32

def elfPfX : BitVec 32 := 1#32
def elfPfW : BitVec 32 := 2#32
def elfPfR : BitVec 32 := 4#32

def isForbiddenClassicalSchemeId (schemeId : Nat) : Bool :=
  schemeId == apkSchemeV2Id ||
  schemeId == apkSchemeV3Id ||
  schemeId == apkSchemeLocalEd25519Id

theorem cnsa2MlDsa87_not_forbidden :
    isForbiddenClassicalSchemeId cnsa2PkgSchemeMlDsa87Id = false := by
  decide

theorem forbidden_classical_schemes_detected :
    isForbiddenClassicalSchemeId apkSchemeV2Id = true ∧
    isForbiddenClassicalSchemeId apkSchemeV3Id = true ∧
    isForbiddenClassicalSchemeId apkSchemeLocalEd25519Id = true := by
  decide

theorem forbidden_classical_implies_invalid_scheme (schemeId : Nat)
    (h : isForbiddenClassicalSchemeId schemeId = true) :
    isValidSigScheme schemeId = false := by
  unfold isForbiddenClassicalSchemeId at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

def pkgElfPflagsToProt (pFlags : BitVec 32) : BitVec 32 :=
  let rBit : BitVec 32 := if (pFlags &&& 4#32) != 0#32 then aotSegR else 0#32
  let wBit : BitVec 32 := if (pFlags &&& 2#32) != 0#32 then aotSegW else 0#32
  let xBit : BitVec 32 := if (pFlags &&& 1#32) != 0#32 then aotSegX else 0#32
  let highBits : BitVec 32 := pFlags &&& ~~~7#32
  highBits ||| rBit ||| wBit ||| xBit

theorem pkgElfPflagsToProt_rx :
    pkgElfPflagsToProt (elfPfR ||| elfPfX) = aotSegRx := by
  decide

theorem pkgElfPflagsToProt_r :
    pkgElfPflagsToProt elfPfR = aotSegR := by
  decide

theorem pkgElfPflagsToProt_rw :
    pkgElfPflagsToProt (elfPfR ||| elfPfW) = (aotSegR ||| aotSegW) := by
  decide

theorem pkgElfPflagsToProt_wx_detected :
    (pkgElfPflagsToProt (elfPfW ||| elfPfX) &&& aotSegWxMask) = aotSegWxMask := by
  decide

theorem pkgElfPflagsToProt_rwx_detected :
    (pkgElfPflagsToProt (elfPfR ||| elfPfW ||| elfPfX) &&& aotSegWxMask) = aotSegWxMask := by
  decide

def segFlagWxSafe (f : BitVec 32) : Bool :=
  ((f &&& ~~~7#32) == 0#32) && ((f &&& aotSegWxMask) != aotSegWxMask)

def segFlagIsRx (f : BitVec 32) : Bool :=
  (f &&& 7#32) == aotSegRx

def validateAotSegFlagsWx (elfSegFlags : List (BitVec 32)) : Bool :=
  (elfSegFlags.length != 0) &&
  (elfSegFlags.length ≤ maxElfSegFlags) &&
  elfSegFlags.all segFlagWxSafe &&
  elfSegFlags.any segFlagIsRx

def validateElfPflagsWx (elfPFlags : List (BitVec 32)) : Bool :=
  validateAotSegFlagsWx (elfPFlags.map pkgElfPflagsToProt)

private theorem bv32_wx_mask_not_both (f : BitVec 32)
    (h : (f &&& aotSegWxMask) ≠ aotSegWxMask) :
    ¬((f &&& aotSegW) ≠ 0#32 ∧ (f &&& aotSegX) ≠ 0#32) := by
  intro ⟨hw, hx⟩
  have hwb : f.getLsbD 1 = true := by
    cases hb1 : f.getLsbD 1
    · exfalso
      apply hw
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hj1 : j = 1
      · subst hj1; simp only [BitVec.getLsbD_and, hb1, Bool.false_and, BitVec.getLsbD_zero]
      · have hwj : aotSegW.getLsbD j = false := by
          revert j; decide
        simp only [BitVec.getLsbD_and, hwj, Bool.and_false, BitVec.getLsbD_zero]
    · rfl
  have hxb : f.getLsbD 2 = true := by
    cases hb2 : f.getLsbD 2
    · exfalso
      apply hx
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases hj2 : j = 2
      · subst hj2; simp only [BitVec.getLsbD_and, hb2, Bool.false_and, BitVec.getLsbD_zero]
      · have hxj : aotSegX.getLsbD j = false := by
          revert j; decide
        simp only [BitVec.getLsbD_and, hxj, Bool.and_false, BitVec.getLsbD_zero]
    · rfl
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hi1 : i = 1
  · subst hi1; simp only [BitVec.getLsbD_and, hwb, Bool.true_and]
  · by_cases hi2 : i = 2
    · subst hi2; simp only [BitVec.getLsbD_and, hxb, Bool.true_and]
    · have hm : aotSegWxMask.getLsbD i = false := by
        revert i; decide
      simp only [BitVec.getLsbD_and, hm, Bool.and_false]

theorem validateAotSegFlagsWx_implies_nonempty (flags : List (BitVec 32))
    (h : validateAotSegFlagsWx flags = true) :
    flags.length > 0 := by
  unfold validateAotSegFlagsWx at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  omega

theorem validateAotSegFlagsWx_implies_bounded (flags : List (BitVec 32))
    (h : validateAotSegFlagsWx flags = true) :
    flags.length ≤ maxElfSegFlags := by
  unfold validateAotSegFlagsWx at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

theorem validateAotSegFlagsWx_implies_strict_wx (flags : List (BitVec 32))
    (h : validateAotSegFlagsWx flags = true) :
    ∀ f ∈ flags,
      (f &&& ~~~7#32) = 0#32 ∧
      (f &&& aotSegWxMask) ≠ aotSegWxMask ∧
      ¬((f &&& aotSegW) ≠ 0#32 ∧ (f &&& aotSegX) ≠ 0#32) := by
  unfold validateAotSegFlagsWx at h
  simp only [Bool.and_eq_true] at h
  have hall : ∀ f ∈ flags, segFlagWxSafe f = true := List.all_eq_true.mp h.1.2
  intro f hf
  have hs := hall f hf
  unfold segFlagWxSafe at hs
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hs
  exact ⟨hs.1, hs.2, bv32_wx_mask_not_both f hs.2⟩

theorem validateAotSegFlagsWx_implies_has_rx (flags : List (BitVec 32))
    (h : validateAotSegFlagsWx flags = true) :
    ∃ f ∈ flags, (f &&& 7#32) = aotSegRx := by
  unfold validateAotSegFlagsWx at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨f, hf, hrx⟩ := List.any_eq_true.mp h.2
  unfold segFlagIsRx at hrx
  simp only [beq_iff_eq] at hrx
  exact ⟨f, hf, hrx⟩

theorem validateElfPflagsWx_implies_strict_wx (pFlags : List (BitVec 32))
    (h : validateElfPflagsWx pFlags = true) :
    ∀ pf ∈ pFlags,
      (pkgElfPflagsToProt pf &&& ~~~7#32) = 0#32 ∧
      (pkgElfPflagsToProt pf &&& aotSegWxMask) ≠ aotSegWxMask ∧
      ¬((pkgElfPflagsToProt pf &&& aotSegW) ≠ 0#32 ∧ (pkgElfPflagsToProt pf &&& aotSegX) ≠ 0#32) := by
  intro pf hpf
  exact validateAotSegFlagsWx_implies_strict_wx _ h (pkgElfPflagsToProt pf)
    (List.mem_map.mpr ⟨pf, hpf, rfl⟩)

theorem validateElfPflagsWx_implies_has_rx (pFlags : List (BitVec 32))
    (h : validateElfPflagsWx pFlags = true) :
    ∃ pf ∈ pFlags, (pkgElfPflagsToProt pf &&& 7#32) = aotSegRx := by
  obtain ⟨f, hf, hrx⟩ := validateAotSegFlagsWx_implies_has_rx _ h
  obtain ⟨pf, hpf, rfl⟩ := List.mem_map.mp hf
  exact ⟨pf, hpf, hrx⟩

theorem validateAotSegFlagsWx_rejects_empty :
    validateAotSegFlagsWx [] = false := by
  decide

theorem validateElfPflagsWx_rejects_wx :
    validateElfPflagsWx [elfPfW ||| elfPfX] = false := by
  decide

theorem validateElfPflagsWx_rejects_rwx :
    validateElfPflagsWx [elfPfR ||| elfPfW ||| elfPfX] = false := by
  decide

theorem validateElfPflagsWx_rejects_ro_only :
    validateElfPflagsWx [elfPfR, elfPfR ||| elfPfW] = false := by
  decide

theorem validateElfPflagsWx_accepts_standard_wx_layout :
    validateElfPflagsWx [elfPfR, elfPfR ||| elfPfX, elfPfR ||| elfPfW] = true := by
  decide

structure AotSealTag where
  deviceSealKeyDigest : Nat
  appId : Nat
  versionCode : Nat
  signerDigest : Nat
  bundleDigest : Nat
  aotDigest : Nat
  segFlags : List (BitVec 32)
  sealSigDigest : Nat
  sealEpoch : Nat
  sealSchemeId : Nat
deriving Repr, DecidableEq

structure InstallQuarantineEntry where
  occupied : Bool
  appId : Nat
  versionCode : Nat
  schemeId : Nat
  signerDigest : Nat
  bundleDigest : Nat
  aotDigest : Nat
  segFlags : List (BitVec 32)
  sealSigDigest : Nat
  sealTag : Option AotSealTag
  sealEpoch : Nat
  sealSchemeId : Nat
  startedMs : Nat
  cleanData : Bool
  aotVerified : Bool
  sealed : Bool
  committed : Bool
deriving Repr, DecidableEq

def computeAotSealTag (deviceSealKeyDigest : Nat) (e : InstallQuarantineEntry) : AotSealTag :=
  {
    deviceSealKeyDigest := deviceSealKeyDigest
    appId := e.appId
    versionCode := e.versionCode
    signerDigest := e.signerDigest
    bundleDigest := e.bundleDigest
    aotDigest := e.aotDigest
    segFlags := e.segFlags
    sealSigDigest := e.sealSigDigest
    sealEpoch := e.sealEpoch
    sealSchemeId := e.sealSchemeId
  }

structure QuarantineBundleInput where
  appId : Nat
  versionCode : Nat
  magic : BitVec 64
  schemeId : Nat
  signerPubkeyNonZero : Bool
  signerDigest : Nat
  bundleDigest : Nat
  sigVerified : Bool
  manifestNonEmpty : Bool
  payloadNonEmpty : Bool
  first4BytesLe : Nat := zipLocalHeaderLe
deriving Repr, DecidableEq

def pkgQuarantineBegin
    (hasActive : Bool)
    (existing : Option InstalledApp)
    (inp : QuarantineBundleInput)
    (cleanData : Bool)
    (startedMs : Nat) : Option InstallQuarantineEntry :=
  if inp.appId == 0 || inp.versionCode == 0 || hasActive then
    none
  else if inp.magic != localDevBundleMagic then
    none
  else if isForbiddenClassicalSchemeId inp.schemeId || !isValidSigScheme inp.schemeId then
    none
  else if !inp.manifestNonEmpty || !inp.payloadNonEmpty ||
          !inp.signerPubkeyNonZero || inp.signerDigest == 0 ||
          inp.bundleDigest == 0 || !inp.sigVerified ||
          hasDexMagicAtZero inp.first4BytesLe then
    none
  else
    let okExisting := match existing with
      | none => true
      | some old =>
        if !cleanData then
          (old.appId == inp.appId) &&
          (old.signerHash == inp.signerDigest) &&
          (inp.versionCode ≥ old.versionCode)
        else
          old.appId == inp.appId
    if !okExisting then
      none
    else
      some {
        occupied := true
        appId := inp.appId
        versionCode := inp.versionCode
        schemeId := inp.schemeId
        signerDigest := inp.signerDigest
        bundleDigest := inp.bundleDigest
        aotDigest := 0
        segFlags := []
        sealSigDigest := 0
        sealTag := none
        sealEpoch := 0
        sealSchemeId := 0
        startedMs := startedMs
        cleanData := cleanData
        aotVerified := false
        sealed := false
        committed := false
      }

def pkgRecordAotVerification
    (entry : InstallQuarantineEntry)
    (deviceSealKeyDigest deviceSealEpoch : Nat)
    (aotDigest : Nat)
    (elfSegFlags : List (BitVec 32))
    (devicePkMatchesKey deviceSigVerified : Bool)
    (sealSigDigest : Nat) : Option InstallQuarantineEntry :=
  if entry.committed || !entry.occupied then
    none
  else if aotDigest == 0 then
    none
  else if deviceSealKeyDigest == 0 || deviceSealEpoch == 0 then
    none
  else if !devicePkMatchesKey || !deviceSigVerified || sealSigDigest == 0 then
    none
  else if !validateAotSegFlagsWx elfSegFlags then
    none
  else
    let base : InstallQuarantineEntry := {
      occupied := true
      appId := entry.appId
      versionCode := entry.versionCode
      schemeId := entry.schemeId
      signerDigest := entry.signerDigest
      bundleDigest := entry.bundleDigest
      aotDigest := aotDigest
      segFlags := elfSegFlags
      sealSigDigest := sealSigDigest
      sealTag := none
      sealEpoch := deviceSealEpoch
      sealSchemeId := cnsa2PkgSchemeMlDsa87Id
      startedMs := entry.startedMs
      cleanData := entry.cleanData
      aotVerified := true
      sealed := true
      committed := false
    }
    some { base with sealTag := some (computeAotSealTag deviceSealKeyDigest base) }

def pkgRecordAotVerificationElf
    (entry : InstallQuarantineEntry)
    (deviceSealKeyDigest deviceSealEpoch : Nat)
    (aotDigest : Nat)
    (elfPFlags : List (BitVec 32))
    (devicePkMatchesKey deviceSigVerified : Bool)
    (sealSigDigest : Nat) : Option InstallQuarantineEntry :=
  pkgRecordAotVerification entry deviceSealKeyDigest deviceSealEpoch aotDigest
    (elfPFlags.map pkgElfPflagsToProt) devicePkMatchesKey deviceSigVerified sealSigDigest

def pkgQuarantineCommit
    (entry : InstallQuarantineEntry)
    (deviceSealKeyDigest : Nat)
    (existing : Option InstalledApp)
    (first4BytesLe : Nat)
    (nowMs : Nat)
    (topSurfaceUnoccluded : Bool) : Option (InstallQuarantineEntry × InstalledApp) :=
  if entry.committed || !entry.occupied then
    none
  else if nowMs < entry.startedMs || nowMs - entry.startedMs < installerConfirmDwellMs then
    none
  else if !topSurfaceUnoccluded then
    none
  else if !entry.aotVerified || !entry.sealed then
    none
  else if entry.aotDigest == 0 then
    none
  else if isForbiddenClassicalSchemeId entry.sealSchemeId || entry.sealSchemeId != cnsa2PkgSchemeMlDsa87Id then
    none
  else if deviceSealKeyDigest == 0 || entry.sealEpoch == 0 then
    none
  else if entry.sealSigDigest == 0 then
    none
  else if entry.sealTag != some (computeAotSealTag deviceSealKeyDigest entry) then
    none
  else if !validateAotSegFlagsWx entry.segFlags then
    none
  else if entry.appId == 0 || entry.versionCode == 0 || entry.signerDigest == 0 then
    none
  else if isForbiddenClassicalSchemeId entry.schemeId || !isValidSigScheme entry.schemeId then
    none
  else
    let okExisting := match existing with
      | none => true
      | some old =>
        if !entry.cleanData then
          (old.signerHash == entry.signerDigest) && (entry.versionCode ≥ old.versionCode)
        else
          true
    if !okExisting then
      none
    else
      let pkg : LocalPkg := {
        appId := entry.appId
        signerHash := entry.signerDigest
        versionCode := entry.versionCode
        sigVerified := entry.aotVerified && entry.sealed
        schemeId := entry.schemeId
        first4BytesLe := first4BytesLe
      }
      match localInstallOrReinstall existing pkg entry.cleanData with
      | none => none
      | some installed =>
        let nextEntry : InstallQuarantineEntry := {
          entry with
          occupied := false
          committed := true
        }
        some (nextEntry, installed)

private structure PkgQuarantineCommitWitness
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp) : Prop where
  notCommitted : entry.committed = false
  occupied : entry.occupied = true
  noClockReversal : nowMs ≥ entry.startedMs
  dwellElapsed : nowMs - entry.startedMs ≥ installerConfirmDwellMs
  unoccluded : topSurfaceUnoccluded = true
  aotVerified : entry.aotVerified = true
  sealed : entry.sealed = true
  aotDigestNonZero : entry.aotDigest ≠ 0
  sealSchemeMlDsa87 : entry.sealSchemeId = cnsa2PkgSchemeMlDsa87Id
  sealSchemeNotClassical : isForbiddenClassicalSchemeId entry.sealSchemeId = false
  keyDigestNonZero : keyDigest ≠ 0
  sealEpochNonZero : entry.sealEpoch ≠ 0
  sealSigNonZero : entry.sealSigDigest ≠ 0
  sealTagValid : entry.sealTag = some (computeAotSealTag keyDigest entry)
  segFlagsWx : validateAotSegFlagsWx entry.segFlags = true
  appIdNonZero : entry.appId ≠ 0
  versionCodeNonZero : entry.versionCode ≠ 0
  signerDigestNonZero : entry.signerDigest ≠ 0
  pkgSchemeMlDsa87 : entry.schemeId = cnsa2PkgSchemeMlDsa87Id
  pkgSchemeNotClassical : isForbiddenClassicalSchemeId entry.schemeId = false
  nextEntryEq : nextEntry = { entry with occupied := false, committed := true }
  keepDataSignerMatch : ∀ old, existing = some old → entry.cleanData = false →
    old.signerHash = entry.signerDigest ∧ entry.versionCode ≥ old.versionCode
  localInstallOk : localInstallOrReinstall existing
    { appId := entry.appId
      signerHash := entry.signerDigest
      versionCode := entry.versionCode
      sigVerified := entry.aotVerified && entry.sealed
      schemeId := entry.schemeId
      first4BytesLe := first4BytesLe }
    entry.cleanData = some installed

private theorem bool_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b with
  | false => exact absurd rfl h
  | true => rfl

private theorem pkgQuarantineCommit_spec
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (h : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    PkgQuarantineCommitWitness entry keyDigest existing first4BytesLe nowMs
      topSurfaceUnoccluded nextEntry installed := by
  unfold pkgQuarantineCommit at h
  by_cases h1 : (entry.committed || !entry.occupied) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (nowMs < entry.startedMs || nowMs - entry.startedMs < installerConfirmDwellMs) = true
    · simp [h2] at h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (!topSurfaceUnoccluded) = true
      · simp [h3] at h
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : (!entry.aotVerified || !entry.sealed) = true
        · simp [h4] at h
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h5 : (entry.aotDigest == 0) = true
          · simp [h5] at h
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h6 : (isForbiddenClassicalSchemeId entry.sealSchemeId ||
                entry.sealSchemeId != cnsa2PkgSchemeMlDsa87Id) = true
            · simp [h6] at h
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h7 : (keyDigest == 0 || entry.sealEpoch == 0) = true
              · simp [h7] at h
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h8 : (entry.sealSigDigest == 0) = true
                · simp [h8] at h
                · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h9 : (entry.sealTag != some (computeAotSealTag keyDigest entry)) = true
                  · simp [h9] at h
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h10 : (!validateAotSegFlagsWx entry.segFlags) = true
                    · simp [h10] at h
                    · simp only [h10, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h11 : (entry.appId == 0 || entry.versionCode == 0 ||
                          entry.signerDigest == 0) = true
                      · simp [h11] at h
                      · simp only [h11, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases h12 : (isForbiddenClassicalSchemeId entry.schemeId ||
                            !isValidSigScheme entry.schemeId) = true
                        · simp [h12] at h
                        · simp only [h12, Bool.false_eq_true, ↓reduceIte] at h
                          simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
                            beq_iff_eq, not_or, Decidable.not_not, decide_eq_true_eq]
                            at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
                          have hpkgScheme : entry.schemeId = cnsa2PkgSchemeMlDsa87Id :=
                            (isValidSigScheme_eq_true_iff entry.schemeId).mp
                              (by cases h : isValidSigScheme entry.schemeId <;> simp_all)
                          have htail :
                              (∀ old, existing = some old → entry.cleanData = false →
                                old.signerHash = entry.signerDigest ∧
                                entry.versionCode ≥ old.versionCode) ∧
                              nextEntry = { entry with occupied := false, committed := true } ∧
                              localInstallOrReinstall existing
                                { appId := entry.appId
                                  signerHash := entry.signerDigest
                                  versionCode := entry.versionCode
                                  sigVerified := entry.aotVerified && entry.sealed
                                  schemeId := entry.schemeId
                                  first4BytesLe := first4BytesLe }
                                entry.cleanData = some installed := by
                            cases hex : existing with
                            | none =>
                              rw [hex] at h
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                              cases hcall : localInstallOrReinstall none _ entry.cleanData with
                              | none => rw [hcall] at h; contradiction
                              | some ins =>
                                rw [hcall] at h
                                simp only [Option.some.injEq, Prod.mk.injEq] at h
                                refine ⟨fun _ hnone _ => (by cases hnone), h.1.symm, ?_⟩
                                rw [← h.2]
                            | some old =>
                              rw [hex] at h
                              dsimp only at h
                              by_cases hclean : entry.cleanData = true
                              · rw [hclean] at h
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                cases hcall : localInstallOrReinstall (some old) _ true with
                                | none => rw [hcall] at h; contradiction
                                | some ins =>
                                  rw [hcall] at h
                                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                                  refine ⟨fun _ _ hf => False.elim (Bool.false_ne_true (hclean.symm.trans hf).symm),
                                    ?_, ?_⟩
                                  · simpa [hclean] using h.1.symm
                                  · simpa [h.2, hclean] using hcall
                              · have hkeep : entry.cleanData = false := Bool.eq_false_iff.mpr hclean
                                rw [hkeep] at h
                                simp only [Bool.not_false, ↓reduceIte] at h
                                cases hok : ((old.signerHash == entry.signerDigest) &&
                                    decide (entry.versionCode ≥ old.versionCode)) with
                                | false =>
                                  simp only [hok, Bool.not_false, ↓reduceIte] at h
                                  contradiction
                                | true =>
                                  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
                                  cases hcall : localInstallOrReinstall (some old) _ false with
                                  | none => rw [hcall] at h; contradiction
                                  | some ins =>
                                    rw [hcall] at h
                                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                                    refine ⟨fun old' hold _ => ?_, ?_, ?_⟩
                                    · injection hold with holdEq
                                      subst holdEq
                                      exact hok
                                    · simpa [hkeep] using h.1.symm
                                    · simpa [h.2, hkeep] using hcall
                          exact {
                            notCommitted := Bool.eq_false_iff.mpr h1.1
                            occupied := bool_true_of_ne_false h1.2
                            noClockReversal := Nat.not_lt.mp h2.1
                            dwellElapsed := Nat.not_lt.mp h2.2
                            unoccluded := bool_true_of_ne_false h3
                            aotVerified := bool_true_of_ne_false h4.1
                            sealed := bool_true_of_ne_false h4.2
                            aotDigestNonZero := h5
                            sealSchemeMlDsa87 := h6.2
                            sealSchemeNotClassical := Bool.eq_false_iff.mpr h6.1
                            keyDigestNonZero := h7.1
                            sealEpochNonZero := h7.2
                            sealSigNonZero := h8
                            sealTagValid := h9
                            segFlagsWx := bool_true_of_ne_false h10
                            appIdNonZero := h11.1.1
                            versionCodeNonZero := h11.1.2
                            signerDigestNonZero := h11.2
                            pkgSchemeMlDsa87 := hpkgScheme
                            pkgSchemeNotClassical := Bool.eq_false_iff.mpr h12.1
                            nextEntryEq := htail.2.1
                            keepDataSignerMatch := htail.1
                            localInstallOk := htail.2.2
                          }

theorem pkgQuarantineCommit_implies_dwell_and_ui
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (h : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    nowMs ≥ entry.startedMs ∧
    nowMs - entry.startedMs ≥ installerConfirmDwellMs ∧
    topSurfaceUnoccluded = true := by
  have hs := pkgQuarantineCommit_spec entry keyDigest existing first4BytesLe nowMs
    topSurfaceUnoccluded nextEntry installed h
  exact ⟨hs.noClockReversal, hs.dwellElapsed, hs.unoccluded⟩

theorem pkgQuarantineCommit_implies_cnsa2_and_aot_sealed
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (h : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    entry.aotVerified = true ∧
    entry.sealed = true ∧
    entry.aotDigest ≠ 0 ∧
    entry.sealSigDigest ≠ 0 ∧
    entry.sealEpoch ≠ 0 ∧
    keyDigest ≠ 0 ∧
    entry.sealTag = some (computeAotSealTag keyDigest entry) ∧
    entry.sealSchemeId = cnsa2PkgSchemeMlDsa87Id ∧
    isForbiddenClassicalSchemeId entry.sealSchemeId = false ∧
    entry.schemeId = cnsa2PkgSchemeMlDsa87Id ∧
    isForbiddenClassicalSchemeId entry.schemeId = false := by
  have hs := pkgQuarantineCommit_spec entry keyDigest existing first4BytesLe nowMs
    topSurfaceUnoccluded nextEntry installed h
  exact ⟨hs.aotVerified, hs.sealed, hs.aotDigestNonZero, hs.sealSigNonZero, hs.sealEpochNonZero,
    hs.keyDigestNonZero, hs.sealTagValid, hs.sealSchemeMlDsa87, hs.sealSchemeNotClassical,
    hs.pkgSchemeMlDsa87, hs.pkgSchemeNotClassical⟩

theorem pkgQuarantineCommit_implies_wx_and_rx
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (h : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    validateAotSegFlagsWx entry.segFlags = true ∧
    entry.segFlags.length > 0 ∧
    entry.segFlags.length ≤ maxElfSegFlags ∧
    (∀ f ∈ entry.segFlags,
      (f &&& ~~~7#32) = 0#32 ∧
      (f &&& aotSegWxMask) ≠ aotSegWxMask ∧
      ¬((f &&& aotSegW) ≠ 0#32 ∧ (f &&& aotSegX) ≠ 0#32)) ∧
    (∃ f ∈ entry.segFlags, (f &&& 7#32) = aotSegRx) := by
  have hs := pkgQuarantineCommit_spec entry keyDigest existing first4BytesLe nowMs
    topSurfaceUnoccluded nextEntry installed h
  exact ⟨hs.segFlagsWx,
    validateAotSegFlagsWx_implies_nonempty _ hs.segFlagsWx,
    validateAotSegFlagsWx_implies_bounded _ hs.segFlagsWx,
    validateAotSegFlagsWx_implies_strict_wx _ hs.segFlagsWx,
    validateAotSegFlagsWx_implies_has_rx _ hs.segFlagsWx⟩

theorem pkgQuarantineCommit_implies_version_monotone_when_keep_data
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (old : InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (hkeep : entry.cleanData = false)
    (h : pkgQuarantineCommit entry keyDigest (some old) first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    entry.versionCode ≥ old.versionCode ∧
    installed.versionCode ≥ old.versionCode ∧
    installed.signerHash = old.signerHash ∧
    installed.dataDirGen = old.dataDirGen ∧
    installed.keySlotGen = old.keySlotGen ∧
    installed.permEpoch = old.permEpoch := by
  have hs := pkgQuarantineCommit_spec entry keyDigest (some old) first4BytesLe nowMs
    topSurfaceUnoccluded nextEntry installed h
  have hsame := (hs.keepDataSignerMatch old rfl hkeep).1
  have hinst := hs.localInstallOk
  rw [hkeep] at hinst
  have hfields := localInstall_some_implies_fields_match_pkg (some old) _ false installed hinst
  have hpres := localInstall_same_signer_upgrade_preserves_gens old installed _ hsame.symm hinst
  refine ⟨hpres.1, ?_, ?_, hpres.2.1, hpres.2.2.1, hpres.2.2.2⟩
  · simpa [hfields.2.2] using hpres.1
  · exact hfields.2.1.trans hsame.symm

theorem pkgQuarantineCommit_implies_clean_reinstall_rotates_gens
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (old : InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (hclean : entry.cleanData = true)
    (h : pkgQuarantineCommit entry keyDigest (some old) first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    strictEpochRotation old installed ∧
    inheritsIsolationEpoch old installed = false := by
  have hs := pkgQuarantineCommit_spec entry keyDigest (some old) first4BytesLe nowMs
    topSurfaceUnoccluded nextEntry installed h
  have hinst := hs.localInstallOk
  rw [hclean] at hinst
  have hrot := localInstall_clean_always_rotates old installed _ hinst
  refine ⟨hrot.1, ?_⟩
  unfold inheritsIsolationEpoch strictEpochRotation at *
  have hg1 : installed.dataDirGen ≠ old.dataDirGen := by omega
  have hg2 : installed.keySlotGen ≠ old.keySlotGen := by omega
  have hg3 : installed.permEpoch ≠ old.permEpoch := by omega
  simp [hg1, hg2, hg3]

theorem pkgQuarantineCommit_implies_committed_entry_state
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (h : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    nextEntry.occupied = false ∧
    nextEntry.committed = true ∧
    nextEntry.appId = installed.appId ∧
    nextEntry.versionCode = installed.versionCode ∧
    nextEntry.signerDigest = installed.signerHash := by
  have hs := pkgQuarantineCommit_spec entry keyDigest existing first4BytesLe nowMs
    topSurfaceUnoccluded nextEntry installed h
  have hfields := localInstall_some_implies_fields_match_pkg existing _ entry.cleanData installed
    hs.localInstallOk
  rw [hs.nextEntryEq]
  exact ⟨rfl, rfl, hfields.1.symm, hfields.2.2.symm, hfields.2.1.symm⟩

theorem pkgQuarantinePipeline_implies_all_security_invariants
    (hasActive : Bool) (existing : Option InstalledApp)
    (inp : QuarantineBundleInput) (cleanData : Bool) (startedMs : Nat)
    (deviceSealKeyDigest deviceSealEpoch aotDigest : Nat)
    (elfPFlags : List (BitVec 32))
    (devicePkMatchesKey deviceSigVerified : Bool) (sealSigDigest : Nat)
    (first4BytesLe nowMs : Nat) (topSurfaceUnoccluded : Bool)
    (e1 e2 e3 : InstallQuarantineEntry) (installed : InstalledApp)
    (hb : pkgQuarantineBegin hasActive existing inp cleanData startedMs = some e1)
    (hr : pkgRecordAotVerificationElf e1 deviceSealKeyDigest deviceSealEpoch aotDigest elfPFlags
      devicePkMatchesKey deviceSigVerified sealSigDigest = some e2)
    (hc : pkgQuarantineCommit e2 deviceSealKeyDigest existing first4BytesLe nowMs topSurfaceUnoccluded =
      some (e3, installed)) :
    nowMs ≥ startedMs ∧
    nowMs - startedMs ≥ installerConfirmDwellMs ∧
    topSurfaceUnoccluded = true ∧
    e2.schemeId = cnsa2PkgSchemeMlDsa87Id ∧
    e2.sealSchemeId = cnsa2PkgSchemeMlDsa87Id ∧
    e2.sealSigDigest ≠ 0 ∧
    e2.sealTag = some (computeAotSealTag deviceSealKeyDigest e2) ∧
    e2.aotVerified = true ∧
    e2.sealed = true ∧
    validateElfPflagsWx elfPFlags = true ∧
    (∀ pf ∈ elfPFlags,
      ¬((pkgElfPflagsToProt pf &&& aotSegW) ≠ 0#32 ∧ (pkgElfPflagsToProt pf &&& aotSegX) ≠ 0#32)) ∧
    (∃ pf ∈ elfPFlags, (pkgElfPflagsToProt pf &&& 7#32) = aotSegRx) ∧
    e3.committed = true ∧
    (∀ old, existing = some old → cleanData = false →
      installed.versionCode ≥ old.versionCode ∧ installed.signerHash = old.signerHash) := by
  have hstart : e1.startedMs = startedMs ∧ e1.cleanData = cleanData := by
    unfold pkgQuarantineBegin at hb
    by_cases b1 : (inp.appId == 0 || inp.versionCode == 0 || hasActive) = true
    · simp [b1] at hb
    · simp only [b1, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases b2 : (inp.magic != localDevBundleMagic) = true
      · simp [b2] at hb
      · simp only [b2, Bool.false_eq_true, ↓reduceIte] at hb
        by_cases b3 : (isForbiddenClassicalSchemeId inp.schemeId || !isValidSigScheme inp.schemeId) = true
        · simp [b3] at hb
        · simp only [b3, Bool.false_eq_true, ↓reduceIte] at hb
          by_cases b4 : (!inp.manifestNonEmpty || !inp.payloadNonEmpty ||
              !inp.signerPubkeyNonZero || inp.signerDigest == 0 ||
              inp.bundleDigest == 0 || !inp.sigVerified ||
              hasDexMagicAtZero inp.first4BytesLe) = true
          · simp [b4] at hb
          · simp only [b4, Bool.false_eq_true, ↓reduceIte] at hb
            cases hres : (match existing with
                | none => true
                | some old =>
                  if !cleanData then
                    (old.appId == inp.appId) &&
                    (old.signerHash == inp.signerDigest) &&
                    (inp.versionCode ≥ old.versionCode)
                  else
                    old.appId == inp.appId) with
            | false =>
              simp only [hres, Bool.not_false, ↓reduceIte] at hb
              contradiction
            | true =>
              simp only [hres, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
              rw [← hb]
              exact ⟨rfl, rfl⟩
  have hrec : e2.startedMs = e1.startedMs ∧ e2.cleanData = e1.cleanData ∧
      e2.segFlags = elfPFlags.map pkgElfPflagsToProt := by
    unfold pkgRecordAotVerificationElf pkgRecordAotVerification at hr
    by_cases r1 : (e1.committed || !e1.occupied) = true
    · simp [r1] at hr
    · simp only [r1, Bool.false_eq_true, ↓reduceIte] at hr
      by_cases r2 : (aotDigest == 0) = true
      · simp [r2] at hr
      · simp only [r2, Bool.false_eq_true, ↓reduceIte] at hr
        by_cases r3 : (deviceSealKeyDigest == 0 || deviceSealEpoch == 0) = true
        · simp [r3] at hr
        · simp only [r3, Bool.false_eq_true, ↓reduceIte] at hr
          by_cases r4 : (!devicePkMatchesKey || !deviceSigVerified || sealSigDigest == 0) = true
          · simp [r4] at hr
          · simp only [r4, Bool.false_eq_true, ↓reduceIte] at hr
            by_cases r5 : (!validateAotSegFlagsWx (elfPFlags.map pkgElfPflagsToProt)) = true
            · simp [r5] at hr
            · simp only [r5, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr
              rw [← hr]
              exact ⟨rfl, rfl, rfl⟩
  have hdw := pkgQuarantineCommit_implies_dwell_and_ui e2 deviceSealKeyDigest existing first4BytesLe
    nowMs topSurfaceUnoccluded e3 installed hc
  have hcnsa := pkgQuarantineCommit_implies_cnsa2_and_aot_sealed e2 deviceSealKeyDigest existing
    first4BytesLe nowMs topSurfaceUnoccluded e3 installed hc
  have hwx := pkgQuarantineCommit_implies_wx_and_rx e2 deviceSealKeyDigest existing first4BytesLe
    nowMs topSurfaceUnoccluded e3 installed hc
  have hst := pkgQuarantineCommit_implies_committed_entry_state e2 deviceSealKeyDigest existing
    first4BytesLe nowMs topSurfaceUnoccluded e3 installed hc
  have helfWx : validateElfPflagsWx elfPFlags = true := by
    unfold validateElfPflagsWx
    rw [← hrec.2.2]
    exact hwx.1
  refine ⟨?_, ?_, hdw.2.2, hcnsa.2.2.2.2.2.2.2.2.2.1, hcnsa.2.2.2.2.2.2.2.1,
    hcnsa.2.2.2.1, hcnsa.2.2.2.2.2.2.1, hcnsa.1, hcnsa.2.1, helfWx, ?_, ?_, hst.2.1, ?_⟩
  · simpa [hrec.1, hstart.1] using hdw.1
  · simpa [hrec.1, hstart.1] using hdw.2.1
  · intro pf hpf
    exact (validateElfPflagsWx_implies_strict_wx elfPFlags helfWx pf hpf).2.2
  · exact validateElfPflagsWx_implies_has_rx elfPFlags helfWx
  · intro old hold hnc
    have hk : e2.cleanData = false := by simpa [hrec.2.1, hstart.2] using hnc
    subst hold
    have hm := pkgQuarantineCommit_implies_version_monotone_when_keep_data e2 deviceSealKeyDigest old
      first4BytesLe nowMs topSurfaceUnoccluded e3 installed hk hc
    exact ⟨hm.2.1, hm.2.2.1⟩

theorem pkgQuarantineCommit_rejects_short_dwell
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (h : nowMs - entry.startedMs < installerConfirmDwellMs) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  unfold pkgQuarantineCommit
  by_cases hc : (entry.committed || !entry.occupied) = true
  · simp [hc]
  · have hd : (nowMs < entry.startedMs || nowMs - entry.startedMs < installerConfirmDwellMs) = true := by
      simp [h]
    simp [hc, hd]

theorem pkgQuarantineCommit_rejects_clock_reversal
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (h : nowMs < entry.startedMs) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  unfold pkgQuarantineCommit
  by_cases hc : (entry.committed || !entry.occupied) = true
  · simp [hc]
  · have hd : (nowMs < entry.startedMs || nowMs - entry.startedMs < installerConfirmDwellMs) = true := by
      simp [h]
    simp [hc, hd]

theorem pkgQuarantineCommit_rejects_occluded_ui
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs false = none := by
  unfold pkgQuarantineCommit
  by_cases hc : (entry.committed || !entry.occupied) = true
  · simp [hc]
  · by_cases hd : (nowMs < entry.startedMs || nowMs - entry.startedMs < installerConfirmDwellMs) = true
    · simp [hc, hd]
    · simp [hc, hd]

theorem pkgQuarantineCommit_rejects_unverified_aot
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (h : entry.aotVerified = false) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  cases hres : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded with
  | none => rfl
  | some p =>
    have hc := pkgQuarantineCommit_implies_cnsa2_and_aot_sealed entry keyDigest existing first4BytesLe
      nowMs topSurfaceUnoccluded p.1 p.2 hres
    rw [h] at hc
    exact absurd hc.1 Bool.false_ne_true

theorem pkgQuarantineCommit_rejects_unsealed_aot
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (h : entry.sealed = false) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  cases hres : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded with
  | none => rfl
  | some p =>
    have hc := pkgQuarantineCommit_implies_cnsa2_and_aot_sealed entry keyDigest existing first4BytesLe
      nowMs topSurfaceUnoccluded p.1 p.2 hres
    rw [h] at hc
    exact absurd hc.2.1 Bool.false_ne_true

theorem pkgQuarantineCommit_rejects_zero_seal_sig
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (h : entry.sealSigDigest = 0) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  cases hres : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded with
  | none => rfl
  | some p =>
    have hc := pkgQuarantineCommit_implies_cnsa2_and_aot_sealed entry keyDigest existing first4BytesLe
      nowMs topSurfaceUnoccluded p.1 p.2 hres
    exact absurd h hc.2.2.2.1

theorem pkgQuarantineCommit_rejects_tampered_seal_tag
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (h : entry.sealTag ≠ some (computeAotSealTag keyDigest entry)) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  cases hres : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded with
  | none => rfl
  | some p =>
    have hc := pkgQuarantineCommit_implies_cnsa2_and_aot_sealed entry keyDigest existing first4BytesLe
      nowMs topSurfaceUnoccluded p.1 p.2 hres
    exact absurd hc.2.2.2.2.2.2.1 h

theorem pkgQuarantineCommit_rejects_classical_seal_scheme
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (h : isForbiddenClassicalSchemeId entry.sealSchemeId = true) :
    pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  cases hres : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded with
  | none => rfl
  | some p =>
    have hc := pkgQuarantineCommit_implies_cnsa2_and_aot_sealed entry keyDigest existing first4BytesLe
      nowMs topSurfaceUnoccluded p.1 p.2 hres
    rw [h] at hc
    exact absurd hc.2.2.2.2.2.2.2.2.1 (fun hf => Bool.false_ne_true hf.symm)

theorem pkgQuarantineCommit_rejects_rollback_when_keep_data
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (old : InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (hkeep : entry.cleanData = false)
    (hdown : entry.versionCode < old.versionCode) :
    pkgQuarantineCommit entry keyDigest (some old) first4BytesLe nowMs topSurfaceUnoccluded = none := by
  cases hres : pkgQuarantineCommit entry keyDigest (some old) first4BytesLe nowMs topSurfaceUnoccluded with
  | none => rfl
  | some p =>
    have hm := pkgQuarantineCommit_implies_version_monotone_when_keep_data entry keyDigest old
      first4BytesLe nowMs topSurfaceUnoccluded p.1 p.2 hkeep hres
    omega

def grantScopedPermUnquarantined
    (hasActiveQuarantine : Bool) (perm requestedMode appState : Nat) : Option Nat :=
  if hasActiveQuarantine then none
  else grantScopedPerm perm requestedMode appState

def mintPickerCapUnquarantined
    (hasActiveQuarantine : Bool) (ownerAppId inodeId grantGen : Nat) : Option PickerFileCap :=
  if hasActiveQuarantine then none
  else some (mintPickerCap ownerAppId inodeId grantGen)

theorem grantScopedPermUnquarantined_rejects_active_quarantine
    (perm requestedMode appState : Nat) :
    grantScopedPermUnquarantined true perm requestedMode appState = none := by
  rfl

theorem mintPickerCapUnquarantined_rejects_active_quarantine
    (ownerAppId inodeId grantGen : Nat) :
    mintPickerCapUnquarantined true ownerAppId inodeId grantGen = none := by
  rfl

structure InstallQuarantineUiState where
  entry : InstallQuarantineEntry
  occludedDuringDwell : Bool
deriving DecidableEq, Repr

def pkgQuarantineSampleUi (st : InstallQuarantineUiState) (topSurfaceUnoccluded : Bool) :
    Option InstallQuarantineUiState :=
  if st.entry.committed || !st.entry.occupied then none
  else if !topSurfaceUnoccluded then none
  else some st

def pkgQuarantineSampleUiWithLatch (st : InstallQuarantineUiState) (topSurfaceUnoccluded : Bool) :
    Except String InstallQuarantineUiState :=
  if st.entry.committed || !st.entry.occupied then .error "inactive"
  else if !topSurfaceUnoccluded then .error "ui_occluded"
  else .ok st

def pkgQuarantineRecordOcclusion (st : InstallQuarantineUiState) (topSurfaceUnoccluded : Bool) :
    InstallQuarantineUiState :=
  if !topSurfaceUnoccluded then { st with occludedDuringDwell := true } else st

def pkgQuarantineCommitUiChecked (st : InstallQuarantineUiState) (deviceSealKeyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool) : Option (InstallQuarantineUiState × InstalledApp) :=
  if st.occludedDuringDwell then none
  else
    match pkgQuarantineCommit st.entry deviceSealKeyDigest existing first4BytesLe nowMs topSurfaceUnoccluded with
    | none => none
    | some (nextEntry, ins) => some ({ entry := nextEntry, occludedDuringDwell := st.occludedDuringDwell }, ins)

def pkgQuarantineReleaseCommitted (entry : InstallQuarantineEntry) : Option InstallQuarantineEntry :=
  if !entry.committed then none
  else some { entry with occupied := false, committed := false }

def pkgQuarantineAbort (entry : InstallQuarantineEntry) : Option InstallQuarantineEntry :=
  if entry.committed || !entry.occupied then none
  else some { entry with occupied := false, committed := false }

def checkOrConsumePermUnquarantined (hasActiveQuarantine : Bool)
    (lease : ScopedPermLease) (currentAppId currentEpoch appState : Nat) : Bool :=
  if hasActiveQuarantine then false
  else authorizeScopedPermLease lease currentAppId currentEpoch appState

theorem pkgQuarantine_transient_occlusion_latched_rejects_commit
    (st : InstallQuarantineUiState) (deviceSealKeyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool) :
    let st1 := pkgQuarantineRecordOcclusion st false
    st1.occludedDuringDwell = true ∧
    pkgQuarantineCommitUiChecked st1 deviceSealKeyDigest existing first4BytesLe nowMs topSurfaceUnoccluded = none := by
  simp [pkgQuarantineRecordOcclusion, pkgQuarantineCommitUiChecked]

theorem pkgQuarantineAbort_rejects_committed_slot (entry : InstallQuarantineEntry)
    (hComm : entry.committed = true) :
    pkgQuarantineAbort entry = none := by
  unfold pkgQuarantineAbort
  simp [hComm]

theorem pkgQuarantineReleaseCommitted_rejects_uncommitted_slot (entry : InstallQuarantineEntry)
    (hNot : entry.committed = false) :
    pkgQuarantineReleaseCommitted entry = none := by
  unfold pkgQuarantineReleaseCommitted
  simp [hNot]

theorem checkOrConsumePermUnquarantined_rejects_active_quarantine
    (lease : ScopedPermLease) (currentAppId currentEpoch appState : Nat) :
    checkOrConsumePermUnquarantined true lease currentAppId currentEpoch appState = false := by
  rfl

theorem pkgQuarantineCommit_then_abort_rejected
    (entry : InstallQuarantineEntry) (keyDigest : Nat)
    (existing : Option InstalledApp) (first4BytesLe nowMs : Nat)
    (topSurfaceUnoccluded : Bool)
    (nextEntry : InstallQuarantineEntry) (installed : InstalledApp)
    (hc : pkgQuarantineCommit entry keyDigest existing first4BytesLe nowMs topSurfaceUnoccluded =
      some (nextEntry, installed)) :
    pkgQuarantineAbort nextEntry = none := by
  have hs := pkgQuarantineCommit_implies_committed_entry_state entry keyDigest existing
    first4BytesLe nowMs topSurfaceUnoccluded nextEntry installed hc
  exact pkgQuarantineAbort_rejects_committed_slot nextEntry hs.2.1

end BraceSec
