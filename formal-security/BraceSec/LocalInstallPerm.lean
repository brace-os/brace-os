set_option autoImplicit false

namespace BraceSec

def apkSigBlockMagicLo : BitVec 64 := 0x20676953204B5041#64
def apkSigBlockMagicHi : BitVec 64 := 0x3234206B636F6C42#64
def apkSigBlockInnerMinSize : BitVec 64 := 24#64
def apkSigBlockTotalMinSize : BitVec 64 := 32#64
def apkSigBlockMinSize : BitVec 64 := 32#64
def apkSchemeV2Id : Nat := 0x7109871A
def apkSchemeV3Id : Nat := 0xF05368C0
def apkSchemeLocalEd25519Id : Nat := 0x42524544
def cnsa2PkgSchemeMlDsa87Id : Nat := 0x42525051
def dexMagicLe : Nat := 0x0A786564
def zipLocalHeaderLe : Nat := 0x04034B50
def maxGenU64 : Nat := 0xFFFFFFFFFFFFFFFF

def permCamera : Nat := 1
def permMic : Nat := 2
def permLocation : Nat := 4
def permLocalNet : Nat := 8

def grantDenied : Nat := 0
def grantOneTime : Nat := 1
def grantWhileInUse : Nat := 2

def appStateForeground : Nat := 1
def appStateBackground : Nat := 2
def appStateTerminated : Nat := 3

theorem apkSigBlockMagic_distinct : apkSigBlockMagicLo ≠ apkSigBlockMagicHi := by
  decide

theorem apkSigBlockMagicLo_ne_zero : apkSigBlockMagicLo ≠ 0#64 := by
  decide

theorem apkSigBlockMagicHi_ne_zero : apkSigBlockMagicHi ≠ 0#64 := by
  decide

theorem apkSchemeIds_pairwise_distinct :
    apkSchemeV2Id ≠ apkSchemeV3Id ∧
    apkSchemeV2Id ≠ apkSchemeLocalEd25519Id ∧
    apkSchemeV3Id ≠ apkSchemeLocalEd25519Id := by
  decide

theorem cnsa2PkgScheme_distinct_from_classical :
    cnsa2PkgSchemeMlDsa87Id ≠ apkSchemeV2Id ∧
    cnsa2PkgSchemeMlDsa87Id ≠ apkSchemeV3Id ∧
    cnsa2PkgSchemeMlDsa87Id ≠ apkSchemeLocalEd25519Id := by
  decide

theorem dexMagicLe_ne_zipHeader :
    dexMagicLe ≠ zipLocalHeaderLe := by
  decide

theorem permFlags_pairwise_distinct :
    permCamera ≠ permMic ∧ permCamera ≠ permLocation ∧ permCamera ≠ permLocalNet ∧
    permMic ≠ permLocation ∧ permMic ≠ permLocalNet ∧ permLocation ≠ permLocalNet := by
  decide

def hasDexMagicAtZero (first4BytesLe : Nat) : Bool :=
  first4BytesLe == dexMagicLe

def isValidSigScheme (schemeId : Nat) : Bool :=
  schemeId == cnsa2PkgSchemeMlDsa87Id

theorem hasDexMagicAtZero_eq_true_iff (first4BytesLe : Nat) :
    hasDexMagicAtZero first4BytesLe = true ↔ first4BytesLe = dexMagicLe := by
  unfold hasDexMagicAtZero
  simp [beq_iff_eq]

theorem isValidSigScheme_eq_true_iff (schemeId : Nat) :
    isValidSigScheme schemeId = true ↔ schemeId = cnsa2PkgSchemeMlDsa87Id := by
  unfold isValidSigScheme
  simp [beq_iff_eq]

theorem isValidSigScheme_rejects_apkV2 :
    isValidSigScheme apkSchemeV2Id = false := by
  decide

theorem isValidSigScheme_rejects_apkV3 :
    isValidSigScheme apkSchemeV3Id = false := by
  decide

theorem isValidSigScheme_rejects_ed25519 :
    isValidSigScheme apkSchemeLocalEd25519Id = false := by
  decide

def validateApkSigBlock (fileLen blockOff blockSize : BitVec 64) (magicLo magicHi : BitVec 64) : Bool :=
  magicLo == apkSigBlockMagicLo &&
  magicHi == apkSigBlockMagicHi &&
  blockSize >= apkSigBlockTotalMinSize &&
  blockOff <= fileLen &&
  blockSize <= fileLen - blockOff

def validateApkContainer
    (first4BytesLe : Nat)
    (fileLen blockOff blockSize : BitVec 64) (magicLo magicHi : BitVec 64) : Bool :=
  (first4BytesLe == zipLocalHeaderLe) &&
  validateApkSigBlock fileLen blockOff blockSize magicLo magicHi

def validateApkSigBlockFull
    (fileLen blockOff blockSize sizeHead sizeTail centralDirOff : BitVec 64)
    (magicLo magicHi : BitVec 64) : Bool :=
  validateApkSigBlock fileLen blockOff blockSize magicLo magicHi &&
  sizeHead == sizeTail &&
  sizeHead >= apkSigBlockInnerMinSize &&
  blockSize - 8#64 == sizeHead &&
  blockOff + blockSize == centralDirOff

theorem validateApkSigBlock_magic_lo
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    magicLo = apkSigBlockMagicLo := by
  unfold validateApkSigBlock at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem validateApkSigBlock_magic_hi
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    magicHi = apkSigBlockMagicHi := by
  unfold validateApkSigBlock at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem validateApkSigBlock_min_size
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    blockSize.toNat ≥ 32 := by
  unfold validateApkSigBlock apkSigBlockTotalMinSize at h
  simp only [Bool.and_eq_true, ge_iff_le, decide_eq_true_eq] at h
  exact h.1.1.2

theorem validateApkSigBlock_off_le_fileLen
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    blockOff.toNat ≤ fileLen.toNat := by
  unfold validateApkSigBlock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem validateApkSigBlock_no_overflow
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    blockOff.toNat + blockSize.toNat ≤ fileLen.toNat := by
  unfold validateApkSigBlock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hOff : blockOff.toNat ≤ fileLen.toNat := h.1.2
  have hRem : blockSize.toNat ≤ (fileLen - blockOff).toNat := h.2
  have hSub : (fileLen - blockOff).toNat = fileLen.toNat - blockOff.toNat := by
    rw [BitVec.toNat_sub_of_le hOff]
  omega

theorem validateApkSigBlock_u64_no_wrap
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    blockOff.toNat + blockSize.toNat < 2 ^ 64 := by
  have hNoOv := validateApkSigBlock_no_overflow fileLen blockOff blockSize magicLo magicHi h
  have hBound : fileLen.toNat < 2 ^ 64 := fileLen.isLt
  omega

theorem validateApkSigBlock_add_eq_nat
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    (blockOff + blockSize).toNat = blockOff.toNat + blockSize.toNat := by
  have hLt := validateApkSigBlock_u64_no_wrap fileLen blockOff blockSize magicLo magicHi h
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hLt]

theorem validateApkSigBlock_end_le_fileLen
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true) :
    blockOff + blockSize ≤ fileLen := by
  have hAdd := validateApkSigBlock_add_eq_nat fileLen blockOff blockSize magicLo magicHi h
  have hNoOv := validateApkSigBlock_no_overflow fileLen blockOff blockSize magicLo magicHi h
  change (blockOff + blockSize).toNat ≤ fileLen.toNat
  omega

theorem validateApkSigBlock_iff_nat
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64) :
    validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true ↔
      magicLo = apkSigBlockMagicLo ∧
      magicHi = apkSigBlockMagicHi ∧
      blockSize.toNat ≥ 32 ∧
      blockOff.toNat + blockSize.toNat ≤ fileLen.toNat := by
  constructor
  · intro h
    exact ⟨
      validateApkSigBlock_magic_lo fileLen blockOff blockSize magicLo magicHi h,
      validateApkSigBlock_magic_hi fileLen blockOff blockSize magicLo magicHi h,
      validateApkSigBlock_min_size fileLen blockOff blockSize magicLo magicHi h,
      validateApkSigBlock_no_overflow fileLen blockOff blockSize magicLo magicHi h
    ⟩
  · rintro ⟨hLo, hHi, hMin, hSum⟩
    have hOff : blockOff.toNat ≤ fileLen.toNat := by omega
    have hSub : (fileLen - blockOff).toNat = fileLen.toNat - blockOff.toNat := by
      rw [BitVec.toNat_sub_of_le hOff]
    have hRem : blockSize.toNat ≤ (fileLen - blockOff).toNat := by omega
    unfold validateApkSigBlock apkSigBlockTotalMinSize
    simp only [Bool.and_eq_true, beq_iff_eq, ge_iff_le, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hLo, hHi⟩, hMin⟩, hOff⟩, hRem⟩

theorem validateApkSigBlockFull_iff_nat
    (fileLen blockOff blockSize sizeHead sizeTail centralDirOff magicLo magicHi : BitVec 64) :
    validateApkSigBlockFull fileLen blockOff blockSize sizeHead sizeTail centralDirOff magicLo magicHi = true ↔
      magicLo = apkSigBlockMagicLo ∧
      magicHi = apkSigBlockMagicHi ∧
      blockSize.toNat ≥ 32 ∧
      blockOff.toNat + blockSize.toNat ≤ fileLen.toNat ∧
      sizeHead = sizeTail ∧
      sizeHead.toNat ≥ 24 ∧
      blockSize.toNat - 8 = sizeHead.toNat ∧
      blockOff.toNat + blockSize.toNat = centralDirOff.toNat := by
  unfold validateApkSigBlockFull apkSigBlockInnerMinSize
  simp only [Bool.and_eq_true, beq_iff_eq, ge_iff_le, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hv, hEqS⟩, hInner⟩, hFraming⟩, hCd⟩
    have hBase := (validateApkSigBlock_iff_nat fileLen blockOff blockSize magicLo magicHi).mp hv
    have hAdd := validateApkSigBlock_add_eq_nat fileLen blockOff blockSize magicLo magicHi hv
    have hSub : (blockSize - 8#64).toNat = blockSize.toNat - 8 := by
      have hle : (8#64 : BitVec 64).toNat ≤ blockSize.toNat := by
        have h32 := hBase.2.2.1
        change 8 ≤ blockSize.toNat
        omega
      rw [BitVec.toNat_sub_of_le hle]
      rfl
    refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2, hEqS, hInner, ?_, ?_⟩
    · rw [← hSub, hFraming]
    · rw [← hAdd, hCd]
  · rintro ⟨hLo, hHi, hMin, hSum, hEqS, hInner, hFraming, hCd⟩
    have hv := (validateApkSigBlock_iff_nat fileLen blockOff blockSize magicLo magicHi).mpr
      ⟨hLo, hHi, hMin, hSum⟩
    have hAdd := validateApkSigBlock_add_eq_nat fileLen blockOff blockSize magicLo magicHi hv
    have hSub : (blockSize - 8#64).toNat = blockSize.toNat - 8 := by
      have hle : (8#64 : BitVec 64).toNat ≤ blockSize.toNat := by
        change 8 ≤ blockSize.toNat
        omega
      rw [BitVec.toNat_sub_of_le hle]
      rfl
    refine ⟨⟨⟨⟨hv, hEqS⟩, hInner⟩, ?_⟩, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [hSub, hFraming]
    · apply BitVec.eq_of_toNat_eq
      rw [hAdd, hCd]

theorem validateApkSigBlock_wrong_magic_lo_rejected
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (hBad : magicLo ≠ apkSigBlockMagicLo) :
    validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = false := by
  unfold validateApkSigBlock
  have hEq : (magicLo == apkSigBlockMagicLo) = false := beq_eq_false_iff_ne.mpr hBad
  simp [hEq]

theorem validateApkSigBlock_wrong_magic_hi_rejected
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (hBad : magicHi ≠ apkSigBlockMagicHi) :
    validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = false := by
  unfold validateApkSigBlock
  have hEq : (magicHi == apkSigBlockMagicHi) = false := beq_eq_false_iff_ne.mpr hBad
  simp [hEq]

theorem validateApkSigBlock_undersized_rejected
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (hSmall : blockSize.toNat < 32) :
    validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = false := by
  cases h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi
  · rfl
  · have hMin := validateApkSigBlock_min_size fileLen blockOff blockSize magicLo magicHi h
    omega

theorem validateApkSigBlock_off_oob_rejected
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (hOob : fileLen.toNat < blockOff.toNat) :
    validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = false := by
  cases h : validateApkSigBlock fileLen blockOff blockSize magicLo magicHi
  · rfl
  · have hOff := validateApkSigBlock_off_le_fileLen fileLen blockOff blockSize magicLo magicHi h
    omega

theorem witness_apk_wraparound_attack_rejected :
    let fileLen : BitVec 64 := 100#64
    let blockOff : BitVec 64 := 0xFFFFFFFFFFFFFFF0#64
    let blockSize : BitVec 64 := 32#64
    blockOff + blockSize ≤ fileLen ∧
    validateApkSigBlock fileLen blockOff blockSize apkSigBlockMagicLo apkSigBlockMagicHi = false := by
  decide

theorem witness_apk_near_max_wrap_rejected :
    let fileLen : BitVec 64 := 0xFFFFFFFFFFFFFFF0#64
    let blockOff : BitVec 64 := 0xFFFFFFFFFFFFFFE0#64
    let blockSize : BitVec 64 := 0x30#64
    blockOff ≤ fileLen ∧
    blockOff + blockSize ≤ fileLen ∧
    validateApkSigBlock fileLen blockOff blockSize apkSigBlockMagicLo apkSigBlockMagicHi = false := by
  decide

theorem witness_apk_bad_magic_rejected :
    validateApkSigBlock 4096#64 128#64 256#64 0x20676953204B5040#64 apkSigBlockMagicHi = false ∧
    validateApkSigBlock 4096#64 128#64 256#64 apkSigBlockMagicLo 0x3234206B636F6C43#64 = false := by
  decide

theorem witness_apk_24byte_total_rejected :
    validateApkSigBlock 24#64 0#64 24#64 apkSigBlockMagicLo apkSigBlockMagicHi = false := by
  decide

theorem witness_apk_too_small_rejected :
    validateApkSigBlock 4096#64 128#64 31#64 apkSigBlockMagicLo apkSigBlockMagicHi = false := by
  decide

theorem witness_apk_size_mismatch_rejected :
    validateApkSigBlockFull 4096#64 128#64 256#64 248#64 240#64 384#64 apkSigBlockMagicLo apkSigBlockMagicHi = false := by
  decide

theorem witness_apk_cd_gap_rejected :
    validateApkSigBlockFull 4096#64 128#64 256#64 248#64 248#64 390#64 apkSigBlockMagicLo apkSigBlockMagicHi = false := by
  decide

theorem witness_apk_valid_block_accepted :
    validateApkSigBlock 4096#64 128#64 256#64 apkSigBlockMagicLo apkSigBlockMagicHi = true := by
  decide

theorem witness_apk_valid_full_block_accepted :
    validateApkSigBlockFull 4096#64 128#64 256#64 248#64 248#64 384#64 apkSigBlockMagicLo apkSigBlockMagicHi = true := by
  decide

structure InstalledApp where
  appId : Nat
  signerHash : Nat
  versionCode : Nat
  dataDirGen : Nat
  keySlotGen : Nat
  permEpoch : Nat
deriving Repr, DecidableEq

structure LocalPkg where
  appId : Nat
  signerHash : Nat
  versionCode : Nat
  sigVerified : Bool
  schemeId : Nat
  first4BytesLe : Nat := zipLocalHeaderLe
deriving Repr, DecidableEq

def isValidInstalledApp (app : InstalledApp) : Prop :=
  app.dataDirGen ≥ 1 ∧ app.dataDirGen ≤ maxGenU64 ∧
  app.keySlotGen ≥ 1 ∧ app.keySlotGen ≤ maxGenU64 ∧
  app.permEpoch ≥ 1 ∧ app.permEpoch ≤ maxGenU64

def inheritsIsolationEpoch (old next : InstalledApp) : Bool :=
  next.dataDirGen == old.dataDirGen ||
  next.keySlotGen == old.keySlotGen ||
  next.permEpoch == old.permEpoch

def strictEpochRotation (old next : InstalledApp) : Prop :=
  next.dataDirGen = old.dataDirGen + 1 ∧
  next.keySlotGen = old.keySlotGen + 1 ∧
  next.permEpoch = old.permEpoch + 1

def canRotateGens (old : InstalledApp) : Bool :=
  old.dataDirGen < maxGenU64 &&
  old.keySlotGen < maxGenU64 &&
  old.permEpoch < maxGenU64

def localInstallOrReinstall (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool) :
    Option InstalledApp :=
  if hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified || !isValidSigScheme pkg.schemeId ||
     pkg.signerHash == 0 || pkg.versionCode == 0 then
    none
  else
    match existing with
    | none =>
      some {
        appId := pkg.appId
        signerHash := pkg.signerHash
        versionCode := pkg.versionCode
        dataDirGen := 1
        keySlotGen := 1
        permEpoch := 1
      }
    | some old =>
      if pkg.appId != old.appId then
        none
      else if pkg.signerHash == old.signerHash then
        if cleanData then
          if canRotateGens old then
            some {
              appId := pkg.appId
              signerHash := pkg.signerHash
              versionCode := pkg.versionCode
              dataDirGen := old.dataDirGen + 1
              keySlotGen := old.keySlotGen + 1
              permEpoch := old.permEpoch + 1
            }
          else
            none
        else if pkg.versionCode ≥ old.versionCode then
          some {
            appId := pkg.appId
            signerHash := pkg.signerHash
            versionCode := pkg.versionCode
            dataDirGen := old.dataDirGen
            keySlotGen := old.keySlotGen
            permEpoch := old.permEpoch
          }
        else
          none
      else if cleanData && canRotateGens old then
        some {
          appId := pkg.appId
          signerHash := pkg.signerHash
          versionCode := pkg.versionCode
          dataDirGen := old.dataDirGen + 1
          keySlotGen := old.keySlotGen + 1
          permEpoch := old.permEpoch + 1
        }
      else
        none

def localInstallWithSigBlock
    (existing : Option InstalledApp)
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (pkg : LocalPkg) (cleanData : Bool) : Option InstalledApp :=
  if validateApkSigBlock fileLen blockOff blockSize magicLo magicHi then
    localInstallOrReinstall existing pkg cleanData
  else
    none

def localInstallContainer
    (existing : Option InstalledApp)
    (first4BytesLe : Nat)
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (pkg : LocalPkg) (cleanData : Bool) : Option InstalledApp :=
  if validateApkContainer first4BytesLe fileLen blockOff blockSize magicLo magicHi then
    localInstallOrReinstall existing pkg cleanData
  else
    none

def localInstallSeq : Option InstalledApp → List (LocalPkg × Bool) → Option InstalledApp
  | state, [] => state
  | state, (pkg, cleanData) :: rest =>
    match localInstallOrReinstall state pkg cleanData with
    | none => none
    | some next => localInstallSeq (some next) rest

theorem localInstall_unsigned_rejected
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (hUnsigned : pkg.sigVerified = false) :
    localInstallOrReinstall existing pkg cleanData = none := by
  unfold localInstallOrReinstall
  simp [hUnsigned]

theorem localInstall_invalid_scheme_rejected
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (hBadScheme : isValidSigScheme pkg.schemeId = false) :
    localInstallOrReinstall existing pkg cleanData = none := by
  unfold localInstallOrReinstall
  simp [hBadScheme]

theorem localInstall_rejects_janus
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (hJanus : hasDexMagicAtZero pkg.first4BytesLe = true) :
    localInstallOrReinstall existing pkg cleanData = none := by
  unfold localInstallOrReinstall
  simp [hJanus]

theorem localInstall_rejects_apkV2
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (h : pkg.schemeId = 0x7109871A) :
    localInstallOrReinstall existing pkg cleanData = none := by
  apply localInstall_invalid_scheme_rejected
  simp [isValidSigScheme, cnsa2PkgSchemeMlDsa87Id, h]

theorem localInstall_rejects_apkV3
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (h : pkg.schemeId = 0xF05368C0) :
    localInstallOrReinstall existing pkg cleanData = none := by
  apply localInstall_invalid_scheme_rejected
  simp [isValidSigScheme, cnsa2PkgSchemeMlDsa87Id, h]

theorem localInstall_rejects_ed25519
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (h : pkg.schemeId = 0x42524544) :
    localInstallOrReinstall existing pkg cleanData = none := by
  apply localInstall_invalid_scheme_rejected
  simp [isValidSigScheme, cnsa2PkgSchemeMlDsa87Id, h]

theorem validateApkContainer_rejects_janus
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64) :
    validateApkContainer dexMagicLe fileLen blockOff blockSize magicLo magicHi = false := by
  unfold validateApkContainer dexMagicLe zipLocalHeaderLe
  simp

theorem validateApkContainer_requires_zip_magic
    (first4BytesLe : Nat)
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (h : validateApkContainer first4BytesLe fileLen blockOff blockSize magicLo magicHi = true) :
    first4BytesLe = zipLocalHeaderLe := by
  unfold validateApkContainer at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem localInstallContainer_rejects_janus
    (existing : Option InstalledApp)
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (pkg : LocalPkg) (cleanData : Bool) :
    localInstallContainer existing dexMagicLe fileLen blockOff blockSize magicLo magicHi pkg cleanData = none := by
  unfold localInstallContainer
  simp [validateApkContainer_rejects_janus]

theorem localInstall_zero_signer_rejected
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (hZero : pkg.signerHash = 0) :
    localInstallOrReinstall existing pkg cleanData = none := by
  unfold localInstallOrReinstall
  simp [hZero]

theorem localInstall_zero_version_rejected
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (hZero : pkg.versionCode = 0) :
    localInstallOrReinstall existing pkg cleanData = none := by
  unfold localInstallOrReinstall
  simp [hZero]

theorem localInstall_saturates_at_maxGen
    (old : InstalledApp) (pkg : LocalPkg)
    (hSat : canRotateGens old = false) :
    localInstallOrReinstall (some old) pkg true = none := by
  unfold localInstallOrReinstall
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate]
  · by_cases hApp : (pkg.appId != old.appId) = true
    · simp [hGate, hApp]
    · by_cases hSame : (pkg.signerHash == old.signerHash) = true
      · simp [hGate, hApp, hSame, hSat]
      · simp [hGate, hApp, hSame, hSat]

theorem localInstallWithSigBlock_requires_valid_block
    (existing : Option InstalledApp)
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (h : localInstallWithSigBlock existing fileLen blockOff blockSize magicLo magicHi pkg cleanData = some next) :
    validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true ∧
    localInstallOrReinstall existing pkg cleanData = some next := by
  unfold localInstallWithSigBlock at h
  split at h
  · rename_i hv
    exact ⟨hv, h⟩
  · cases h

theorem localInstall_some_implies_verified
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (h : localInstallOrReinstall existing pkg cleanData = some next) :
    pkg.sigVerified = true ∧ isValidSigScheme pkg.schemeId = true ∧
    pkg.signerHash ≠ 0 ∧ pkg.versionCode ≠ 0 := by
  unfold localInstallOrReinstall at h
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate] at h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hGate
    cases hVer : pkg.sigVerified <;> cases hSch : isValidSigScheme pkg.schemeId
    · simp [hVer, hSch] at h
    · simp [hVer, hSch] at h
    · simp [hVer, hSch] at h
    · simp only [hVer, hSch, Bool.true_eq_false, not_false_eq_true] at hGate
      by_cases hSig : pkg.signerHash = 0
      · simp [hSig] at h
      · by_cases hVc : pkg.versionCode = 0
        · simp [hVc] at h
        · exact ⟨rfl, rfl, hSig, hVc⟩

theorem localInstall_some_implies_cnsa2_mldsa87
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (h : localInstallOrReinstall existing pkg cleanData = some next) :
    pkg.schemeId = cnsa2PkgSchemeMlDsa87Id := by
  exact (isValidSigScheme_eq_true_iff pkg.schemeId).mp
    (localInstall_some_implies_verified existing pkg cleanData next h).2.1

theorem localInstall_some_implies_not_janus
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (h : localInstallOrReinstall existing pkg cleanData = some next) :
    pkg.first4BytesLe ≠ dexMagicLe := by
  unfold localInstallOrReinstall at h
  cases hJ : hasDexMagicAtZero pkg.first4BytesLe
  · rw [hasDexMagicAtZero] at hJ
    exact beq_eq_false_iff_ne.mp hJ
  · simp [hJ] at h

theorem localInstallContainer_some_implies_safe
    (existing : Option InstalledApp)
    (first4BytesLe : Nat)
    (fileLen blockOff blockSize magicLo magicHi : BitVec 64)
    (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (h : localInstallContainer existing first4BytesLe fileLen blockOff blockSize magicLo magicHi pkg cleanData = some next) :
    first4BytesLe ≠ dexMagicLe ∧
    validateApkSigBlock fileLen blockOff blockSize magicLo magicHi = true ∧
    pkg.first4BytesLe ≠ dexMagicLe ∧
    pkg.sigVerified = true ∧
    pkg.schemeId = cnsa2PkgSchemeMlDsa87Id := by
  unfold localInstallContainer at h
  split at h
  · rename_i hc
    unfold validateApkContainer at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hNJ : first4BytesLe ≠ dexMagicLe := by
      rw [hc.1]
      decide
    exact ⟨hNJ, hc.2,
      localInstall_some_implies_not_janus existing pkg cleanData next h,
      (localInstall_some_implies_verified existing pkg cleanData next h).1,
      localInstall_some_implies_cnsa2_mldsa87 existing pkg cleanData next h⟩
  · cases h

theorem localInstall_fresh_sets_gens_one
    (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (h : localInstallOrReinstall none pkg cleanData = some next) :
    next.appId = pkg.appId ∧
    next.signerHash = pkg.signerHash ∧
    next.versionCode = pkg.versionCode ∧
    next.dataDirGen = 1 ∧
    next.keySlotGen = 1 ∧
    next.permEpoch = 1 := by
  unfold localInstallOrReinstall at h
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate] at h
  · simp [hGate] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem localInstall_appId_mismatch_rejected
    (old : InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (hMismatch : pkg.appId ≠ old.appId) :
    localInstallOrReinstall (some old) pkg cleanData = none := by
  unfold localInstallOrReinstall
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate]
  · simp [hGate, hMismatch]

theorem localInstall_cross_signer_silent_rejected
    (old : InstalledApp) (pkg : LocalPkg)
    (hDiff : pkg.signerHash ≠ old.signerHash) :
    localInstallOrReinstall (some old) pkg false = none := by
  unfold localInstallOrReinstall
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate]
  · by_cases hApp : (pkg.appId != old.appId) = true
    · simp [hGate, hApp]
    · simp [hGate, hApp, hDiff]

theorem localInstall_same_signer_downgrade_silent_rejected
    (old : InstalledApp) (pkg : LocalPkg)
    (hSame : pkg.signerHash = old.signerHash)
    (hDown : pkg.versionCode < old.versionCode) :
    localInstallOrReinstall (some old) pkg false = none := by
  unfold localInstallOrReinstall
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate]
  · by_cases hApp : (pkg.appId != old.appId) = true
    · simp [hGate, hApp]
    · have hNotGe : ¬(pkg.versionCode ≥ old.versionCode) := by omega
      simp [hApp, hSame, hNotGe]

theorem localInstall_some_implies_fields_match_pkg
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (h : localInstallOrReinstall existing pkg cleanData = some next) :
    next.appId = pkg.appId ∧ next.signerHash = pkg.signerHash ∧ next.versionCode = pkg.versionCode := by
  unfold localInstallOrReinstall at h
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate] at h
  · cases existing with
    | none =>
      simp [hGate] at h
      subst h
      exact ⟨rfl, rfl, rfl⟩
    | some old =>
      by_cases hApp : (pkg.appId != old.appId) = true
      · simp [hGate, hApp] at h
      · by_cases hSame : (pkg.signerHash == old.signerHash) = true
        · cases cleanData
          · by_cases hVer : pkg.versionCode ≥ old.versionCode
            · simp [hGate, hApp, hSame, hVer] at h
              subst h
              exact ⟨rfl, rfl, rfl⟩
            · simp [hGate, hApp, hSame, hVer] at h
          · by_cases hRot : canRotateGens old = true
            · simp [hGate, hApp, hSame, hRot] at h
              subst h
              exact ⟨rfl, rfl, rfl⟩
            · simp [hGate, hApp, hSame, hRot] at h
        · cases cleanData
          · simp [hGate, hApp, hSame] at h
          · by_cases hRot : canRotateGens old = true
            · simp [hGate, hApp, hSame, hRot] at h
              subst h
              exact ⟨rfl, rfl, rfl⟩
            · simp [hGate, hApp, hSame, hRot] at h

theorem localInstall_preserves_appId
    (old next : InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (h : localInstallOrReinstall (some old) pkg cleanData = some next) :
    next.appId = old.appId := by
  unfold localInstallOrReinstall at h
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate] at h
  · by_cases hApp : (pkg.appId != old.appId) = true
    · simp [hGate, hApp] at h
    · have hId : pkg.appId = old.appId := by
        simpa [bne_iff_ne] using hApp
      have hFields := localInstall_some_implies_fields_match_pkg (some old) pkg cleanData next h
      omega

theorem localInstall_same_signer_upgrade_preserves_gens
    (old next : InstalledApp) (pkg : LocalPkg)
    (hSame : pkg.signerHash = old.signerHash)
    (h : localInstallOrReinstall (some old) pkg false = some next) :
    pkg.versionCode ≥ old.versionCode ∧
    next.dataDirGen = old.dataDirGen ∧
    next.keySlotGen = old.keySlotGen ∧
    next.permEpoch = old.permEpoch := by
  unfold localInstallOrReinstall at h
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate] at h
  · by_cases hApp : (pkg.appId != old.appId) = true
    · simp [hGate, hApp] at h
    · by_cases hVer : pkg.versionCode ≥ old.versionCode
      · simp [hApp, hSame, hVer] at h
        rcases h with ⟨_, hEq⟩
        subst hEq
        exact ⟨hVer, rfl, rfl, rfl⟩
      · simp [hApp, hSame, hVer] at h

theorem localInstall_clean_always_rotates
    (old next : InstalledApp) (pkg : LocalPkg)
    (h : localInstallOrReinstall (some old) pkg true = some next) :
    strictEpochRotation old next ∧
    next.dataDirGen ≤ maxGenU64 ∧
    next.keySlotGen ≤ maxGenU64 ∧
    next.permEpoch ≤ maxGenU64 := by
  unfold localInstallOrReinstall at h
  by_cases hGate : (hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified ||
                    !isValidSigScheme pkg.schemeId || pkg.signerHash == 0 || pkg.versionCode == 0) = true
  · simp [hGate] at h
  · by_cases hApp : (pkg.appId != old.appId) = true
    · simp [hGate, hApp] at h
    · by_cases hSame : (pkg.signerHash == old.signerHash) = true
      · by_cases hRot : canRotateGens old = true
        · simp [hGate, hApp, hSame, hRot] at h
          subst h
          unfold canRotateGens at hRot
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hRot
          exact ⟨⟨rfl, rfl, rfl⟩, hRot.1.1, hRot.1.2, hRot.2⟩
        · simp [hGate, hApp, hSame, hRot] at h
      · by_cases hRot : canRotateGens old = true
        · simp [hGate, hApp, hSame, hRot] at h
          subst h
          unfold canRotateGens at hRot
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hRot
          exact ⟨⟨rfl, rfl, rfl⟩, hRot.1.1, hRot.1.2, hRot.2⟩
        · simp [hGate, hApp, hSame, hRot] at h

theorem localInstall_cross_signer_clean_rotates_gens
    (old next : InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (hDiff : pkg.signerHash ≠ old.signerHash)
    (h : localInstallOrReinstall (some old) pkg cleanData = some next) :
    cleanData = true ∧
    strictEpochRotation old next ∧
    inheritsIsolationEpoch old next = false := by
  cases cleanData
  · rw [localInstall_cross_signer_silent_rejected old pkg hDiff] at h
    contradiction
  · have hRot := (localInstall_clean_always_rotates old next pkg h).1
    refine ⟨rfl, hRot, ?_⟩
    unfold inheritsIsolationEpoch
    rcases hRot with ⟨hD, hK, hP⟩
    have hDNe : next.dataDirGen ≠ old.dataDirGen := by omega
    have hKNe : next.keySlotGen ≠ old.keySlotGen := by omega
    have hPNe : next.permEpoch ≠ old.permEpoch := by omega
    simp [hDNe, hKNe, hPNe]

theorem localInstall_same_signer_clean_rotates_gens
    (old : InstalledApp) (pkg : LocalPkg)
    (hNoJanus : hasDexMagicAtZero pkg.first4BytesLe = false)
    (hVer : pkg.sigVerified = true)
    (hSch : isValidSigScheme pkg.schemeId = true)
    (hSigNz : pkg.signerHash ≠ 0)
    (hVerNz : pkg.versionCode ≠ 0)
    (hRot : canRotateGens old = true)
    (hApp : pkg.appId = old.appId)
    (hSame : pkg.signerHash = old.signerHash) :
    localInstallOrReinstall (some old) pkg true =
      some {
        appId := pkg.appId
        signerHash := pkg.signerHash
        versionCode := pkg.versionCode
        dataDirGen := old.dataDirGen + 1
        keySlotGen := old.keySlotGen + 1
        permEpoch := old.permEpoch + 1
      } := by
  unfold localInstallOrReinstall
  have hOldSigNz : old.signerHash ≠ 0 := by rw [← hSame]; exact hSigNz
  simp [hNoJanus, hVer, hSch, hOldSigNz, hVerNz, hRot, hApp, hSame]

theorem localInstall_gens_monotone
    (old next : InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (h : localInstallOrReinstall (some old) pkg cleanData = some next) :
    old.dataDirGen ≤ next.dataDirGen ∧
    old.keySlotGen ≤ next.keySlotGen ∧
    old.permEpoch ≤ next.permEpoch := by
  cases cleanData
  · by_cases hSame : pkg.signerHash = old.signerHash
    · have hEq := localInstall_same_signer_upgrade_preserves_gens old next pkg hSame h
      omega
    · rw [localInstall_cross_signer_silent_rejected old pkg hSame] at h
      contradiction
  · have hRot := (localInstall_clean_always_rotates old next pkg h).1
    rcases hRot with ⟨hD, hK, hP⟩
    omega

theorem localInstall_version_monotone_if_not_clean
    (old next : InstalledApp) (pkg : LocalPkg)
    (h : localInstallOrReinstall (some old) pkg false = some next) :
    old.versionCode ≤ next.versionCode := by
  by_cases hSame : pkg.signerHash = old.signerHash
  · have hUp := localInstall_same_signer_upgrade_preserves_gens old next pkg hSame h
    have hFields := localInstall_some_implies_fields_match_pkg (some old) pkg false next h
    omega
  · rw [localInstall_cross_signer_silent_rejected old pkg hSame] at h
    contradiction

theorem localInstall_signer_eq_if_epoch_reused
    (old next : InstalledApp) (pkg : LocalPkg) (cleanData : Bool)
    (h : localInstallOrReinstall (some old) pkg cleanData = some next)
    (hReuse : inheritsIsolationEpoch old next = true) :
    next.signerHash = old.signerHash ∧ cleanData = false ∧ old.versionCode ≤ next.versionCode := by
  by_cases hDiff : pkg.signerHash = old.signerHash
  · cases cleanData
    · have hFields := localInstall_some_implies_fields_match_pkg (some old) pkg false next h
      have hVer := localInstall_version_monotone_if_not_clean old next pkg h
      exact ⟨by omega, rfl, hVer⟩
    · have hRot := (localInstall_clean_always_rotates old next pkg h).1
      rcases hRot with ⟨hD, hK, hP⟩
      unfold inheritsIsolationEpoch at hReuse
      have hDNe : next.dataDirGen ≠ old.dataDirGen := by omega
      have hKNe : next.keySlotGen ≠ old.keySlotGen := by omega
      have hPNe : next.permEpoch ≠ old.permEpoch := by omega
      simp [hDNe, hKNe, hPNe] at hReuse
  · have hCross := localInstall_cross_signer_clean_rotates_gens old next pkg cleanData hDiff h
    rw [hCross.2.2] at hReuse
    contradiction

theorem localInstall_preserves_valid_app
    (existing : Option InstalledApp) (pkg : LocalPkg) (cleanData : Bool) (next : InstalledApp)
    (hPrev : match existing with | none => True | some old => isValidInstalledApp old)
    (h : localInstallOrReinstall existing pkg cleanData = some next) :
    isValidInstalledApp next := by
  cases existing with
  | none =>
    have hFresh := localInstall_fresh_sets_gens_one pkg cleanData next h
    unfold isValidInstalledApp maxGenU64
    omega
  | some old =>
    cases cleanData
    · by_cases hSame : pkg.signerHash = old.signerHash
      · have hEq := localInstall_same_signer_upgrade_preserves_gens old next pkg hSame h
        unfold isValidInstalledApp at hPrev ⊢
        omega
      · rw [localInstall_cross_signer_silent_rejected old pkg hSame] at h
        contradiction
    · have hClean := localInstall_clean_always_rotates old next pkg h
      rcases hClean with ⟨⟨hD, hK, hP⟩, hDMax, hKMax, hPMax⟩
      unfold isValidInstalledApp at hPrev ⊢
      omega

theorem localInstallSeq_gens_monotone
    (steps : List (LocalPkg × Bool)) (start finish : InstalledApp)
    (h : localInstallSeq (some start) steps = some finish) :
    start.dataDirGen ≤ finish.dataDirGen ∧
    start.keySlotGen ≤ finish.keySlotGen ∧
    start.permEpoch ≤ finish.permEpoch := by
  induction steps generalizing start with
  | nil =>
    simp [localInstallSeq] at h
    subst h
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons head tail ih =>
    rcases head with ⟨pkg, cleanData⟩
    unfold localInstallSeq at h
    cases hStep : localInstallOrReinstall (some start) pkg cleanData with
    | none =>
      simp [hStep] at h
    | some mid =>
      simp [hStep] at h
      have h1 := localInstall_gens_monotone start mid pkg cleanData hStep
      have h2 := ih mid h
      omega

theorem witness_unsigned_install_rejected :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0xAAA1, versionCode := 1, sigVerified := false, schemeId := cnsa2PkgSchemeMlDsa87Id }
      false = none := by
  decide

theorem witness_unknown_scheme_rejected :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0xAAA1, versionCode := 1, sigVerified := true, schemeId := 0xDEADBEEF }
      false = none := by
  decide

theorem witness_classical_apkV2_rejected :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0xAAA1, versionCode := 1, sigVerified := true, schemeId := apkSchemeV2Id }
      false = none := by
  decide

theorem witness_classical_apkV3_rejected :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0xAAA1, versionCode := 1, sigVerified := true, schemeId := apkSchemeV3Id }
      false = none := by
  decide

theorem witness_classical_ed25519_rejected :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0xAAA1, versionCode := 1, sigVerified := true, schemeId := apkSchemeLocalEd25519Id }
      false = none := by
  decide

theorem witness_janus_polyglot_rejected :
    let janusPkg : LocalPkg := {
      appId := 101, signerHash := 0xAAA1, versionCode := 1,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id,
      first4BytesLe := 0x0A786564
    }
    localInstallOrReinstall none janusPkg false = none ∧
    localInstallContainer none 0x0A786564 4096#64 128#64 256#64
      apkSigBlockMagicLo apkSigBlockMagicHi janusPkg false = none := by
  decide

theorem witness_non_janus_zip_header_accepted :
    let goodPkg : LocalPkg := {
      appId := 101, signerHash := 0xAAA1, versionCode := 1,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id,
      first4BytesLe := zipLocalHeaderLe
    }
    localInstallContainer none zipLocalHeaderLe 4096#64 128#64 256#64
      apkSigBlockMagicLo apkSigBlockMagicHi goodPkg false =
    some {
      appId := 101, signerHash := 0xAAA1, versionCode := 1,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    } := by
  decide

theorem witness_zero_signer_rejected :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0, versionCode := 1, sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id }
      false = none := by
  decide

theorem witness_zero_version_rejected :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0xAAA1, versionCode := 0, sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id }
      false = none := by
  decide

theorem witness_gen_saturation_rejected :
    let old : InstalledApp := {
      appId := 101, signerHash := 0xAAA1, versionCode := 5,
      dataDirGen := maxGenU64, keySlotGen := maxGenU64, permEpoch := maxGenU64
    }
    let nextPkg : LocalPkg := {
      appId := 101, signerHash := 0xBBB2, versionCode := 1,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id
    }
    localInstallOrReinstall (some old) nextPkg true = none := by
  decide

theorem witness_silent_cross_signer_overwrite_rejected :
    let old : InstalledApp := {
      appId := 101, signerHash := 0xAAA1, versionCode := 5,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    }
    let rogue : LocalPkg := {
      appId := 101, signerHash := 0xBBB2, versionCode := 99,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id
    }
    localInstallOrReinstall (some old) rogue false = none := by
  decide

theorem witness_silent_downgrade_rejected :
    let old : InstalledApp := {
      appId := 101, signerHash := 0xAAA1, versionCode := 5,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    }
    let down : LocalPkg := {
      appId := 101, signerHash := 0xAAA1, versionCode := 4,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id
    }
    localInstallOrReinstall (some old) down false = none := by
  decide

theorem witness_fresh_cnsa2_mldsa87_install_accepted :
    localInstallOrReinstall none
      { appId := 101, signerHash := 0xAAA1, versionCode := 1, sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id }
      false =
    some {
      appId := 101, signerHash := 0xAAA1, versionCode := 1,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    } := by
  decide

theorem witness_same_signer_cnsa2_upgrade_preserves_data :
    let old : InstalledApp := {
      appId := 101, signerHash := 0xAAA1, versionCode := 1,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    }
    let up : LocalPkg := {
      appId := 101, signerHash := 0xAAA1, versionCode := 2,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id
    }
    localInstallOrReinstall (some old) up false =
    some {
      appId := 101, signerHash := 0xAAA1, versionCode := 2,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    } := by
  decide

theorem witness_clean_data_dev_signer_switch_isolated :
    let old : InstalledApp := {
      appId := 101, signerHash := 0xAAA1, versionCode := 5,
      dataDirGen := 2, keySlotGen := 2, permEpoch := 2
    }
    let devPkg : LocalPkg := {
      appId := 101, signerHash := 0xD3B6, versionCode := 1,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id
    }
    let expected : InstalledApp := {
      appId := 101, signerHash := 0xD3B6, versionCode := 1,
      dataDirGen := 3, keySlotGen := 3, permEpoch := 3
    }
    localInstallOrReinstall (some old) devPkg true = some expected ∧
    expected.dataDirGen > old.dataDirGen ∧
    expected.keySlotGen > old.keySlotGen ∧
    expected.permEpoch > old.permEpoch ∧
    inheritsIsolationEpoch old expected = false := by
  decide

theorem witness_clean_data_same_signer_downgrade_rotates :
    let old : InstalledApp := {
      appId := 101, signerHash := 0xAAA1, versionCode := 10,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    }
    let devDown : LocalPkg := {
      appId := 101, signerHash := 0xAAA1, versionCode := 3,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id
    }
    localInstallOrReinstall (some old) devDown true =
    some {
      appId := 101, signerHash := 0xAAA1, versionCode := 3,
      dataDirGen := 2, keySlotGen := 2, permEpoch := 2
    } := by
  decide

def isForegroundOnlyPerm (perm : Nat) : Bool :=
  perm == permCamera || perm == permMic || perm == permLocation

def isKnownPerm (perm : Nat) : Bool :=
  perm == permCamera || perm == permMic || perm == permLocation || perm == permLocalNet

def isValidGrantMode (mode : Nat) : Bool :=
  mode == grantOneTime || mode == grantWhileInUse

def isValidAppState (appState : Nat) : Bool :=
  appState == appStateForeground || appState == appStateBackground || appState == appStateTerminated

def grantScopedPerm (perm requestedMode : Nat) (appState : Nat) : Option Nat :=
  if !isKnownPerm perm || !isValidAppState appState then
    none
  else if requestedMode == grantDenied then
    some grantDenied
  else if appState == appStateTerminated then
    none
  else if !isValidGrantMode requestedMode then
    none
  else if isForegroundOnlyPerm perm && appState != appStateForeground then
    none
  else
    some requestedMode

def effectivePermActive (perm grantMode appState : Nat) (consumed : Bool) : Bool :=
  if !isKnownPerm perm || !isValidGrantMode grantMode || !isValidAppState appState then
    false
  else if isForegroundOnlyPerm perm then
    if appState != appStateForeground then
      false
    else if grantMode == grantOneTime && consumed then
      false
    else
      true
  else if grantMode == grantOneTime && consumed then
    false
  else
    appState != appStateTerminated

def stepLeaseConsumed (_perm grantMode newState : Nat) (consumed : Bool) : Bool :=
  if consumed then
    true
  else if grantMode == grantOneTime && newState != appStateForeground then
    true
  else
    false

def consumeOneTimeLease (grantMode : Nat) (consumed : Bool) : Bool :=
  if grantMode == grantOneTime then true else consumed

theorem isForegroundOnlyPerm_camera : isForegroundOnlyPerm permCamera = true := by
  decide

theorem isForegroundOnlyPerm_mic : isForegroundOnlyPerm permMic = true := by
  decide

theorem isForegroundOnlyPerm_location : isForegroundOnlyPerm permLocation = true := by
  decide

theorem grantScopedPerm_unknown_perm_rejected
    (perm requestedMode appState : Nat)
    (hUnknown : isKnownPerm perm = false) :
    grantScopedPerm perm requestedMode appState = none := by
  unfold grantScopedPerm
  simp [hUnknown]

theorem grantScopedPerm_invalid_mode_rejected
    (perm requestedMode appState : Nat)
    (hNotDenied : requestedMode ≠ grantDenied)
    (hBadMode : isValidGrantMode requestedMode = false) :
    grantScopedPerm perm requestedMode appState = none := by
  unfold grantScopedPerm
  by_cases hG : (!isKnownPerm perm || !isValidAppState appState) = true
  · simp [hG]
  · simp [hG, hNotDenied, hBadMode]

theorem grantScopedPerm_camera_background_rejected
    (requestedMode : Nat) (hNotDenied : requestedMode ≠ grantDenied) :
    grantScopedPerm permCamera requestedMode appStateBackground = none := by
  unfold grantScopedPerm
  by_cases hMode : isValidGrantMode requestedMode = true
  · simp [hNotDenied, hMode, isKnownPerm, isValidAppState, isForegroundOnlyPerm,
      permCamera, appStateBackground, appStateForeground]
  · simp [hNotDenied, hMode, isKnownPerm, isValidAppState,
      permCamera, appStateBackground, appStateForeground]

theorem grantScopedPerm_mic_background_rejected
    (requestedMode : Nat) (hNotDenied : requestedMode ≠ grantDenied) :
    grantScopedPerm permMic requestedMode appStateBackground = none := by
  unfold grantScopedPerm
  by_cases hMode : isValidGrantMode requestedMode = true
  · simp [hNotDenied, hMode, isKnownPerm, isValidAppState, isForegroundOnlyPerm,
      permMic, permCamera, appStateBackground, appStateForeground]
  · simp [hNotDenied, hMode, isKnownPerm, isValidAppState,
      permMic, permCamera, appStateBackground, appStateForeground]

theorem grantScopedPerm_location_background_rejected
    (requestedMode : Nat) (hNotDenied : requestedMode ≠ grantDenied) :
    grantScopedPerm permLocation requestedMode appStateBackground = none := by
  unfold grantScopedPerm
  by_cases hMode : isValidGrantMode requestedMode = true
  · simp [hNotDenied, hMode, isKnownPerm, isValidAppState, isForegroundOnlyPerm,
      permLocation, permMic, permCamera, appStateBackground, appStateForeground]
  · simp [hNotDenied, hMode, isKnownPerm, isValidAppState,
      permLocation, permMic, permCamera, appStateBackground, appStateForeground]

theorem grantScopedPerm_fg_only_requires_foreground
    (perm requestedMode appState granted : Nat)
    (hFg : isForegroundOnlyPerm perm = true)
    (hGrant : grantScopedPerm perm requestedMode appState = some granted)
    (hNotDenied : granted ≠ grantDenied) :
    appState = appStateForeground ∧ (granted = grantOneTime ∨ granted = grantWhileInUse) := by
  unfold grantScopedPerm at hGrant
  by_cases hG : (!isKnownPerm perm || !isValidAppState appState) = true
  · simp [hG] at hGrant
  · by_cases hDen : requestedMode = grantDenied
    · simp [hG, hDen] at hGrant
      exact False.elim (hNotDenied hGrant.symm)
    · by_cases hTerm : appState = appStateTerminated
      · simp [hDen, hTerm] at hGrant
      · by_cases hMode : isValidGrantMode requestedMode = true
        · by_cases hState : (appState != appStateForeground) = true
          · simp [hG, hDen, hTerm, hMode, hFg, hState] at hGrant
          · simp [hG, hDen, hTerm, hMode, hFg, hState] at hGrant
            subst hGrant
            have hStateEq : appState = appStateForeground := by
              simpa [bne_iff_ne] using hState
            unfold isValidGrantMode at hMode
            simp only [Bool.or_eq_true, beq_iff_eq] at hMode
            exact ⟨hStateEq, hMode⟩
        · simp [hG, hDen, hTerm, hMode] at hGrant

theorem grantScopedPerm_terminated_rejected
    (perm requestedMode : Nat) (hNotDenied : requestedMode ≠ grantDenied) :
    grantScopedPerm perm requestedMode appStateTerminated = none := by
  unfold grantScopedPerm
  by_cases hG : (!isKnownPerm perm || !isValidAppState appStateTerminated) = true
  · simp [hG]
  · simp [hG, hNotDenied]

theorem grantScopedPerm_localNet_terminated_rejected
    (requestedMode : Nat) (hNotDenied : requestedMode ≠ grantDenied) :
    grantScopedPerm permLocalNet requestedMode appStateTerminated = none :=
  grantScopedPerm_terminated_rejected permLocalNet requestedMode hNotDenied

theorem effectivePermActive_denied_always_false
    (perm appState : Nat) (consumed : Bool) :
    effectivePermActive perm grantDenied appState consumed = false := by
  unfold effectivePermActive isValidGrantMode
  simp [grantDenied, grantOneTime, grantWhileInUse]

theorem effectivePermActive_bg_or_term_disables_sensors
    (perm grantMode appState : Nat) (consumed : Bool)
    (hFg : isForegroundOnlyPerm perm = true)
    (hNotFg : appState ≠ appStateForeground) :
    effectivePermActive perm grantMode appState consumed = false := by
  unfold effectivePermActive
  by_cases hG : (!isKnownPerm perm || !isValidGrantMode grantMode || !isValidAppState appState) = true
  · simp [hG]
  · simp [hG, hFg, hNotFg]

theorem effectivePermActive_camera_bg_false (grantMode : Nat) (consumed : Bool) :
    effectivePermActive permCamera grantMode appStateBackground consumed = false :=
  effectivePermActive_bg_or_term_disables_sensors permCamera grantMode appStateBackground consumed
    isForegroundOnlyPerm_camera (by decide)

theorem effectivePermActive_mic_bg_false (grantMode : Nat) (consumed : Bool) :
    effectivePermActive permMic grantMode appStateBackground consumed = false :=
  effectivePermActive_bg_or_term_disables_sensors permMic grantMode appStateBackground consumed
    isForegroundOnlyPerm_mic (by decide)

theorem effectivePermActive_location_bg_false (grantMode : Nat) (consumed : Bool) :
    effectivePermActive permLocation grantMode appStateBackground consumed = false :=
  effectivePermActive_bg_or_term_disables_sensors permLocation grantMode appStateBackground consumed
    isForegroundOnlyPerm_location (by decide)

theorem effectivePermActive_camera_term_false (grantMode : Nat) (consumed : Bool) :
    effectivePermActive permCamera grantMode appStateTerminated consumed = false :=
  effectivePermActive_bg_or_term_disables_sensors permCamera grantMode appStateTerminated consumed
    isForegroundOnlyPerm_camera (by decide)

theorem effectivePermActive_mic_term_false (grantMode : Nat) (consumed : Bool) :
    effectivePermActive permMic grantMode appStateTerminated consumed = false :=
  effectivePermActive_bg_or_term_disables_sensors permMic grantMode appStateTerminated consumed
    isForegroundOnlyPerm_mic (by decide)

theorem effectivePermActive_fg_only_requires_fg
    (perm grantMode appState : Nat) (consumed : Bool)
    (hFg : isForegroundOnlyPerm perm = true)
    (hActive : effectivePermActive perm grantMode appState consumed = true) :
    appState = appStateForeground ∧
    (grantMode = grantOneTime ∨ grantMode = grantWhileInUse) ∧
    (grantMode = grantOneTime → consumed = false) := by
  by_cases hState : appState = appStateForeground
  · unfold effectivePermActive at hActive
    by_cases hG : (!isKnownPerm perm || !isValidGrantMode grantMode || !isValidAppState appState) = true
    · simp [hG] at hActive
    · have hMode : isValidGrantMode grantMode = true := by
        cases hm : isValidGrantMode grantMode
        · simp [hm] at hG
        · rfl
      have hNotCons : grantMode = grantOneTime → consumed = false := by
        intro hOne
        cases consumed
        · rfl
        · simp [hFg, hState, hOne] at hActive
      unfold isValidGrantMode at hMode
      simp only [Bool.or_eq_true, beq_iff_eq] at hMode
      exact ⟨hState, hMode, hNotCons⟩
  · rw [effectivePermActive_bg_or_term_disables_sensors perm grantMode appState consumed hFg hState] at hActive
    contradiction

theorem effectivePermActive_one_time_consumed_false
    (perm appState : Nat) :
    effectivePermActive perm grantOneTime appState true = false := by
  unfold effectivePermActive
  by_cases hG : (!isKnownPerm perm || !isValidGrantMode grantOneTime || !isValidAppState appState) = true
  · simp [hG]
  · by_cases hFg : isForegroundOnlyPerm perm = true
    · by_cases hState : (appState != appStateForeground) = true
      · simp [hG, hFg, hState]
      · simp [hG, hFg, hState]
    · simp [hG, hFg]

theorem effectivePermActive_terminated_always_false
    (perm grantMode : Nat) (consumed : Bool) :
    effectivePermActive perm grantMode appStateTerminated consumed = false := by
  unfold effectivePermActive
  by_cases hG : (!isKnownPerm perm || !isValidGrantMode grantMode || !isValidAppState appStateTerminated) = true
  · simp [hG]
  · by_cases hFg : isForegroundOnlyPerm perm = true
    · simp [hFg, appStateTerminated, appStateForeground]
    · by_cases hOne : (grantMode == grantOneTime && consumed) = true
      · simp [hG, hFg, hOne]
      · simp [hG, hFg, hOne]

theorem stepLeaseConsumed_monotone
    (perm grantMode newState : Nat) (consumed : Bool)
    (h : consumed = true) :
    stepLeaseConsumed perm grantMode newState consumed = true := by
  unfold stepLeaseConsumed
  simp [h]

theorem consumeOneTimeLease_prevents_reuse (perm appState : Nat) (consumed : Bool) :
    effectivePermActive perm grantOneTime appState (consumeOneTimeLease grantOneTime consumed) = false := by
  unfold consumeOneTimeLease
  simp [effectivePermActive_one_time_consumed_false]

theorem oneTime_any_perm_revoked_after_bg_roundtrip
    (perm awayState : Nat) (consumed0 : Bool)
    (hAway : awayState ≠ appStateForeground) :
    let consumed1 := stepLeaseConsumed perm grantOneTime awayState consumed0
    let consumed2 := stepLeaseConsumed perm grantOneTime appStateForeground consumed1
    consumed1 = true ∧ effectivePermActive perm grantOneTime appStateForeground consumed2 = false := by
  have hc1 : stepLeaseConsumed perm grantOneTime awayState consumed0 = true := by
    unfold stepLeaseConsumed
    cases consumed0
    · simp [hAway]
    · rfl
  have hc2 : stepLeaseConsumed perm grantOneTime appStateForeground true = true :=
    stepLeaseConsumed_monotone perm grantOneTime appStateForeground true rfl
  exact ⟨hc1, by
    change effectivePermActive perm grantOneTime appStateForeground
      (stepLeaseConsumed perm grantOneTime appStateForeground
        (stepLeaseConsumed perm grantOneTime awayState consumed0)) = false
    rw [hc1, hc2]
    exact effectivePermActive_one_time_consumed_false perm appStateForeground⟩

structure PickerFileCap where
  ownerAppId : Nat
  inodeId : Nat
  grantGen : Nat
  canWrite : Bool
deriving Repr, DecidableEq

def mintPickerCap (ownerAppId inodeId grantGen : Nat) : PickerFileCap :=
  { ownerAppId := ownerAppId, inodeId := inodeId, grantGen := grantGen, canWrite := false }

def authorizePickerAccess (cap : PickerFileCap) (currentAppId currentGen reqInode : Nat) (reqWrite : Bool) : Bool :=
  currentGen ≥ 1 &&
  cap.ownerAppId == currentAppId &&
  cap.grantGen == currentGen &&
  reqInode == cap.inodeId &&
  !reqWrite &&
  !cap.canWrite

structure ScopedPermLease where
  ownerAppId : Nat
  permEpoch : Nat
  perm : Nat
  grantMode : Nat
  consumed : Bool
deriving Repr, DecidableEq

def authorizeScopedPermLease (lease : ScopedPermLease) (currentAppId currentEpoch appState : Nat) : Bool :=
  currentEpoch ≥ 1 &&
  lease.ownerAppId == currentAppId &&
  lease.permEpoch == currentEpoch &&
  effectivePermActive lease.perm lease.grantMode appState lease.consumed

theorem mintPickerCap_readonly (ownerAppId inodeId grantGen : Nat) :
    (mintPickerCap ownerAppId inodeId grantGen).canWrite = false := rfl

theorem mintPickerCap_owner (ownerAppId inodeId grantGen : Nat) :
    (mintPickerCap ownerAppId inodeId grantGen).ownerAppId = ownerAppId := rfl

theorem mintPickerCap_inode (ownerAppId inodeId grantGen : Nat) :
    (mintPickerCap ownerAppId inodeId grantGen).inodeId = inodeId := rfl

theorem mintPickerCap_gen (ownerAppId inodeId grantGen : Nat) :
    (mintPickerCap ownerAppId inodeId grantGen).grantGen = grantGen := rfl

theorem authorizePickerAccess_sound
    (cap : PickerFileCap) (currentAppId currentGen reqInode : Nat) (reqWrite : Bool)
    (h : authorizePickerAccess cap currentAppId currentGen reqInode reqWrite = true) :
    currentGen ≥ 1 ∧
    cap.ownerAppId = currentAppId ∧
    cap.grantGen = currentGen ∧
    reqInode = cap.inodeId ∧
    reqWrite = false ∧
    cap.canWrite = false := by
  unfold authorizePickerAccess at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem authorizePickerAccess_rejects_zero_gen
    (cap : PickerFileCap) (currentAppId reqInode : Nat) (reqWrite : Bool) :
    authorizePickerAccess cap currentAppId 0 reqInode reqWrite = false := by
  unfold authorizePickerAccess
  simp

theorem authorizePickerAccess_cross_app_rejected
    (cap : PickerFileCap) (currentAppId currentGen reqInode : Nat) (reqWrite : Bool)
    (hCross : cap.ownerAppId ≠ currentAppId) :
    authorizePickerAccess cap currentAppId currentGen reqInode reqWrite = false := by
  unfold authorizePickerAccess
  have hNe : (cap.ownerAppId == currentAppId) = false := beq_eq_false_iff_ne.mpr hCross
  simp [hNe]

theorem authorizePickerAccess_stale_gen_rejected
    (cap : PickerFileCap) (currentAppId currentGen reqInode : Nat) (reqWrite : Bool)
    (hStale : cap.grantGen ≠ currentGen) :
    authorizePickerAccess cap currentAppId currentGen reqInode reqWrite = false := by
  unfold authorizePickerAccess
  have hNe : (cap.grantGen == currentGen) = false := beq_eq_false_iff_ne.mpr hStale
  simp [hNe]

theorem authorizePickerAccess_sibling_inode_rejected
    (cap : PickerFileCap) (currentAppId currentGen reqInode : Nat) (reqWrite : Bool)
    (hSibling : reqInode ≠ cap.inodeId) :
    authorizePickerAccess cap currentAppId currentGen reqInode reqWrite = false := by
  unfold authorizePickerAccess
  have hNe : (reqInode == cap.inodeId) = false := beq_eq_false_iff_ne.mpr hSibling
  simp [hNe]

theorem authorizePickerAccess_write_escalation_rejected
    (cap : PickerFileCap) (currentAppId currentGen reqInode : Nat) :
    authorizePickerAccess cap currentAppId currentGen reqInode true = false := by
  unfold authorizePickerAccess
  simp

theorem authorizePickerAccess_forged_writable_cap_rejected
    (cap : PickerFileCap) (currentAppId currentGen reqInode : Nat) (reqWrite : Bool)
    (hWrite : cap.canWrite = true) :
    authorizePickerAccess cap currentAppId currentGen reqInode reqWrite = false := by
  unfold authorizePickerAccess
  simp [hWrite]

theorem authorizePickerAccess_minted_exact_read_allowed
    (ownerAppId inodeId grantGen : Nat) (hPos : grantGen ≥ 1) :
    authorizePickerAccess (mintPickerCap ownerAppId inodeId grantGen) ownerAppId grantGen inodeId false = true := by
  unfold authorizePickerAccess mintPickerCap
  simp [hPos]

theorem clean_data_revokes_old_picker_cap
    (old next : InstalledApp) (pkg : LocalPkg) (inodeId reqInode : Nat) (reqWrite : Bool)
    (h : localInstallOrReinstall (some old) pkg true = some next) :
    authorizePickerAccess (mintPickerCap old.appId inodeId old.permEpoch) next.appId next.permEpoch reqInode reqWrite = false := by
  have hRot := (localInstall_clean_always_rotates old next pkg h).1
  rcases hRot with ⟨_, _, hP⟩
  have hStale : (mintPickerCap old.appId inodeId old.permEpoch).grantGen ≠ next.permEpoch := by
    rw [mintPickerCap_gen]
    omega
  exact authorizePickerAccess_stale_gen_rejected
    (mintPickerCap old.appId inodeId old.permEpoch) next.appId next.permEpoch reqInode reqWrite hStale

theorem authorizeScopedPermLease_rejects_zero_epoch
    (lease : ScopedPermLease) (currentAppId appState : Nat) :
    authorizeScopedPermLease lease currentAppId 0 appState = false := by
  unfold authorizeScopedPermLease
  simp

theorem authorizeScopedPermLease_cross_app_rejected
    (lease : ScopedPermLease) (currentAppId currentEpoch appState : Nat)
    (hCross : lease.ownerAppId ≠ currentAppId) :
    authorizeScopedPermLease lease currentAppId currentEpoch appState = false := by
  unfold authorizeScopedPermLease
  have hNe : (lease.ownerAppId == currentAppId) = false := beq_eq_false_iff_ne.mpr hCross
  simp [hNe]

theorem authorizeScopedPermLease_stale_epoch_rejected
    (lease : ScopedPermLease) (currentAppId currentEpoch appState : Nat)
    (hStale : lease.permEpoch ≠ currentEpoch) :
    authorizeScopedPermLease lease currentAppId currentEpoch appState = false := by
  unfold authorizeScopedPermLease
  have hNe : (lease.permEpoch == currentEpoch) = false := beq_eq_false_iff_ne.mpr hStale
  simp [hNe]

theorem clean_data_revokes_old_perm_lease
    (old next : InstalledApp) (pkg : LocalPkg) (perm grantMode appState : Nat) (consumed : Bool)
    (h : localInstallOrReinstall (some old) pkg true = some next) :
    let oldLease : ScopedPermLease := {
      ownerAppId := old.appId
      permEpoch := old.permEpoch
      perm := perm
      grantMode := grantMode
      consumed := consumed
    }
    authorizeScopedPermLease oldLease next.appId next.permEpoch appState = false := by
  have hRot := (localInstall_clean_always_rotates old next pkg h).1
  rcases hRot with ⟨_, _, hP⟩
  exact authorizeScopedPermLease_stale_epoch_rejected
    { ownerAppId := old.appId, permEpoch := old.permEpoch, perm := perm, grantMode := grantMode, consumed := consumed }
    next.appId next.permEpoch appState (by simp only; omega)

theorem witness_bg_camera_grant_rejected :
    grantScopedPerm permCamera grantWhileInUse appStateBackground = none := by
  decide

theorem witness_bg_location_grant_rejected :
    grantScopedPerm permLocation grantWhileInUse appStateBackground = none := by
  decide

theorem witness_bg_mic_active_false :
    effectivePermActive permMic grantWhileInUse appStateBackground false = false := by
  decide

theorem witness_bg_location_active_false :
    effectivePermActive permLocation grantWhileInUse appStateBackground false = false := by
  decide

theorem witness_one_time_camera_consumed_after_bg :
    let c1 := stepLeaseConsumed permCamera grantOneTime appStateBackground false
    c1 = true ∧ effectivePermActive permCamera grantOneTime appStateForeground c1 = false := by
  decide

theorem witness_one_time_localNet_consumed_after_bg :
    let c1 := stepLeaseConsumed permLocalNet grantOneTime appStateBackground false
    c1 = true ∧ effectivePermActive permLocalNet grantOneTime appStateForeground c1 = false := by
  decide

theorem witness_one_time_consumed_in_fg :
    let c1 := consumeOneTimeLease grantOneTime false
    c1 = true ∧ effectivePermActive permCamera grantOneTime appStateForeground c1 = false := by
  decide

theorem witness_picker_sibling_traversal_rejected :
    authorizePickerAccess (mintPickerCap 101 42 1) 101 1 43 false = false := by
  decide

theorem witness_picker_cross_app_rejected :
    authorizePickerAccess (mintPickerCap 101 42 1) 202 1 42 false = false := by
  decide

theorem witness_picker_zero_gen_rejected :
    authorizePickerAccess (mintPickerCap 101 42 0) 101 0 42 false = false := by
  decide

theorem witness_picker_write_escalation_rejected :
    authorizePickerAccess (mintPickerCap 101 42 1) 101 1 42 true = false := by
  decide

theorem witness_picker_forged_write_cap_rejected :
    authorizePickerAccess { ownerAppId := 101, inodeId := 42, grantGen := 1, canWrite := true } 101 1 42 false = false := by
  decide

theorem witness_picker_valid_read_allowed :
    authorizePickerAccess (mintPickerCap 101 42 1) 101 1 42 false = true := by
  decide

theorem witness_clean_data_invalidates_old_picker_cap :
    let old : InstalledApp := {
      appId := 101, signerHash := 0xAAA1, versionCode := 5,
      dataDirGen := 1, keySlotGen := 1, permEpoch := 1
    }
    let devPkg : LocalPkg := {
      appId := 101, signerHash := 0xD3B6, versionCode := 1,
      sigVerified := true, schemeId := cnsa2PkgSchemeMlDsa87Id
    }
    let next : InstalledApp := {
      appId := 101, signerHash := 0xD3B6, versionCode := 1,
      dataDirGen := 2, keySlotGen := 2, permEpoch := 2
    }
    localInstallOrReinstall (some old) devPkg true = some next ∧
    authorizePickerAccess (mintPickerCap 101 42 old.permEpoch) 101 next.permEpoch 42 false = false ∧
    authorizePickerAccess (mintPickerCap 101 42 next.permEpoch) 202 next.permEpoch 42 false = false := by
  decide

def encodeLe32 (v : BitVec 32) : List (BitVec 8) :=
  [ BitVec.setWidth 8 v
  , BitVec.setWidth 8 (v >>> 8)
  , BitVec.setWidth 8 (v >>> 16)
  , BitVec.setWidth 8 (v >>> 24) ]

def encodeLe64 (v : BitVec 64) : List (BitVec 8) :=
  [ BitVec.setWidth 8 v
  , BitVec.setWidth 8 (v >>> 8)
  , BitVec.setWidth 8 (v >>> 16)
  , BitVec.setWidth 8 (v >>> 24)
  , BitVec.setWidth 8 (v >>> 32)
  , BitVec.setWidth 8 (v >>> 40)
  , BitVec.setWidth 8 (v >>> 48)
  , BitVec.setWidth 8 (v >>> 56) ]

def brapkDomainTag : List (BitVec 8) :=
  [0x42#8, 0x52#8, 0x41#8, 0x50#8, 0x4B#8, 0x30#8, 0x30#8, 0x31#8]

structure ApkHashInput where
  appId : BitVec 32
  versionCode : BitVec 64
  signerCert : List (BitVec 8)
  prefixBytes : List (BitVec 8)
  centralDirTail : List (BitVec 8)
deriving DecidableEq, Repr

def serializeApkSectionsForSha384 (inp : ApkHashInput) : List (BitVec 8) :=
  brapkDomainTag ++
  encodeLe32 inp.appId ++
  encodeLe64 inp.versionCode ++
  encodeLe64 (BitVec.ofNat 64 inp.signerCert.length) ++
  inp.signerCert ++
  encodeLe64 (BitVec.ofNat 64 inp.prefixBytes.length) ++
  inp.prefixBytes ++
  encodeLe64 (BitVec.ofNat 64 inp.centralDirTail.length) ++
  inp.centralDirTail

theorem encodeLe32_injective (a b : BitVec 32) (h : encodeLe32 a = encodeLe32 b) : a = b := by
  unfold encodeLe32 at h
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have t0 := congrArg BitVec.toNat h0
  have t1 := congrArg BitVec.toNat h1
  have t2 := congrArg BitVec.toNat h2
  have t3 := congrArg BitVec.toNat h3
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight] at t0 t1 t2 t3
  omega

theorem encodeLe64_injective (a b : BitVec 64) (h : encodeLe64 a = encodeLe64 b) : a = b := by
  unfold encodeLe64 at h
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have t0 := congrArg BitVec.toNat h0
  have t1 := congrArg BitVec.toNat h1
  have t2 := congrArg BitVec.toNat h2
  have t3 := congrArg BitVec.toNat h3
  have t4 := congrArg BitVec.toNat h4
  have t5 := congrArg BitVec.toNat h5
  have t6 := congrArg BitVec.toNat h6
  have t7 := congrArg BitVec.toNat h7
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight] at t0 t1 t2 t3 t4 t5 t6 t7
  omega

theorem list_append_eq_of_same_len {α : Type} :
    ∀ {xs1 xs2 ys1 ys2 : List α}, xs1.length = xs2.length → xs1 ++ ys1 = xs2 ++ ys2 → xs1 = xs2 ∧ ys1 = ys2
  | [], [], _, _, _, he => ⟨rfl, he⟩
  | x :: xs, y :: ys, ys1, ys2, hlen, he => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, List.cons.injEq] at he
    have ih := list_append_eq_of_same_len hlen he.2
    rw [he.1, ih.1]
    exact ⟨rfl, ih.2⟩

theorem serializeApkSectionsForSha384_binds_app_and_version
    (i1 i2 : ApkHashInput)
    (hne : i1.appId ≠ i2.appId ∨ i1.versionCode ≠ i2.versionCode) :
    serializeApkSectionsForSha384 i1 ≠ serializeApkSectionsForSha384 i2 := by
  intro heq
  unfold serializeApkSectionsForSha384 at heq
  have h1 := list_append_eq_of_same_len (xs1 := brapkDomainTag) (xs2 := brapkDomainTag) rfl heq
  have h2 := list_append_eq_of_same_len (xs1 := encodeLe32 i1.appId) (xs2 := encodeLe32 i2.appId) rfl h1.2
  have h3 := list_append_eq_of_same_len (xs1 := encodeLe64 i1.versionCode) (xs2 := encodeLe64 i2.versionCode) rfl h2.2
  rcases hne with ha | hv
  · exact ha (encodeLe32_injective _ _ h2.1)
  · exact hv (encodeLe64_injective _ _ h3.1)

structure AppGenHwm where
  valid : Bool
  appId : BitVec 32
  dataDirGen : BitVec 64
  keySlotGen : BitVec 64
  permEpoch : BitVec 64
deriving DecidableEq, Repr

structure InstallRegistryHwm where
  installed : Option InstalledApp
  hwm : Option AppGenHwm
deriving DecidableEq, Repr

def uninstallPreservingHwm (st : InstallRegistryHwm) : Option InstallRegistryHwm :=
  match st.installed with
  | none => none
  | some old =>
    let nextHwm : AppGenHwm := match st.hwm with
      | none => {
          valid := true
          appId := BitVec.ofNat 32 old.appId
          dataDirGen := BitVec.ofNat 64 old.dataDirGen
          keySlotGen := BitVec.ofNat 64 old.keySlotGen
          permEpoch := BitVec.ofNat 64 old.permEpoch
        }
      | some cur =>
        if cur.appId != BitVec.ofNat 32 old.appId then cur
        else {
          valid := true
          appId := cur.appId
          dataDirGen := BitVec.ofNat 64 (max old.dataDirGen cur.dataDirGen.toNat)
          keySlotGen := BitVec.ofNat 64 (max old.keySlotGen cur.keySlotGen.toNat)
          permEpoch := BitVec.ofNat 64 (max old.permEpoch cur.permEpoch.toNat)
        }
    some { installed := none, hwm := some nextHwm }

def reinstallAfterUninstallWithHwm (st : InstallRegistryHwm) (pkg : LocalPkg) :
    Option (InstallRegistryHwm × InstalledApp) :=
  if hasDexMagicAtZero pkg.first4BytesLe || !pkg.sigVerified || !isValidSigScheme pkg.schemeId ||
     pkg.signerHash == 0 || pkg.versionCode == 0 || pkg.appId == 0 then
    none
  else if st.installed.isSome then
    none
  else
    let (nextD, nextK, nextP) := match st.hwm with
      | none => (some 1, some 1, some 1)
      | some hwm =>
        if !hwm.valid || hwm.appId != BitVec.ofNat 32 pkg.appId then
          (some 1, some 1, some 1)
        else if hwm.dataDirGen.toNat ≥ maxGenU64 ||
                hwm.keySlotGen.toNat ≥ maxGenU64 ||
                hwm.permEpoch.toNat ≥ maxGenU64 then
          (none, none, none)
        else
          (some (hwm.dataDirGen.toNat + 1),
           some (hwm.keySlotGen.toNat + 1),
           some (hwm.permEpoch.toNat + 1))
    match nextD, nextK, nextP with
    | some d, some k, some p =>
      let ins : InstalledApp := {
        appId := pkg.appId
        signerHash := pkg.signerHash
        versionCode := pkg.versionCode
        dataDirGen := d
        keySlotGen := k
        permEpoch := p
      }
      let hwm' : AppGenHwm := {
        valid := true
        appId := BitVec.ofNat 32 pkg.appId
        dataDirGen := BitVec.ofNat 64 d
        keySlotGen := BitVec.ofNat 64 k
        permEpoch := BitVec.ofNat 64 p
      }
      some ({ installed := some ins, hwm := some hwm' }, ins)
    | _, _, _ => none

theorem uninstall_reinstall_rotates_past_preuninstall_hwm
    (old ins : InstalledApp) (pkg : LocalPkg) (st1 st2 : InstallRegistryHwm)
    (hApp : pkg.appId = old.appId)
    (hBounded : old.appId < 2 ^ 32 ∧ old.dataDirGen < maxGenU64 ∧
      old.keySlotGen < maxGenU64 ∧ old.permEpoch < maxGenU64)
    (hun : uninstallPreservingHwm { installed := some old, hwm := none } = some st1)
    (hre : reinstallAfterUninstallWithHwm st1 pkg = some (st2, ins)) :
    ins.dataDirGen = old.dataDirGen + 1 ∧
    ins.keySlotGen = old.keySlotGen + 1 ∧
    ins.permEpoch = old.permEpoch + 1 := by
  unfold uninstallPreservingHwm at hun
  injection hun with hst1
  subst hst1
  unfold reinstallAfterUninstallWithHwm at hre
  dsimp only at hre
  split at hre
  · contradiction
  · split at hre
    · contradiction
    · have hId : BitVec.ofNat 32 old.appId = BitVec.ofNat 32 pkg.appId := by rw [hApp]
      have hD : (BitVec.ofNat 64 old.dataDirGen).toNat = old.dataDirGen := by
        simp [BitVec.toNat_ofNat]; unfold maxGenU64 at hBounded; omega
      have hK : (BitVec.ofNat 64 old.keySlotGen).toNat = old.keySlotGen := by
        simp [BitVec.toNat_ofNat]; unfold maxGenU64 at hBounded; omega
      have hP : (BitVec.ofNat 64 old.permEpoch).toNat = old.permEpoch := by
        simp [BitVec.toNat_ofNat]; unfold maxGenU64 at hBounded; omega
      have hNotSat : (decide (old.dataDirGen ≥ maxGenU64) ||
          decide (old.keySlotGen ≥ maxGenU64) ||
          decide (old.permEpoch ≥ maxGenU64)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [Bool.not_true, bne_self_eq_false, Bool.false_or, hId, hD, hK, hP,
        Bool.false_eq_true, ↓reduceIte, hNotSat] at hre
      cases hre
      exact ⟨rfl, rfl, rfl⟩

theorem uninstall_reinstall_rejects_stale_preuninstall_picker_cap
    (old ins : InstalledApp) (pkg : LocalPkg) (st1 st2 : InstallRegistryHwm)
    (inodeId reqInode : Nat) (reqWrite : Bool)
    (hApp : pkg.appId = old.appId)
    (hBounded : old.appId < 2 ^ 32 ∧ old.dataDirGen < maxGenU64 ∧
      old.keySlotGen < maxGenU64 ∧ old.permEpoch < maxGenU64)
    (hun : uninstallPreservingHwm { installed := some old, hwm := none } = some st1)
    (hre : reinstallAfterUninstallWithHwm st1 pkg = some (st2, ins)) :
    authorizePickerAccess (mintPickerCap old.appId inodeId old.permEpoch) ins.appId ins.permEpoch reqInode reqWrite = false := by
  have hrot := uninstall_reinstall_rotates_past_preuninstall_hwm old ins pkg st1 st2 hApp hBounded hun hre
  exact authorizePickerAccess_stale_gen_rejected
    (mintPickerCap old.appId inodeId old.permEpoch) ins.appId ins.permEpoch reqInode reqWrite
    (by simp [mintPickerCap_gen]; omega)

theorem uninstall_reinstall_rejects_hwm_overflow
    (hwm : AppGenHwm) (pkg : LocalPkg)
    (hValid : hwm.valid = true)
    (hId : hwm.appId = BitVec.ofNat 32 pkg.appId)
    (hSat : hwm.permEpoch.toNat ≥ maxGenU64) :
    reinstallAfterUninstallWithHwm { installed := none, hwm := some hwm } pkg = none := by
  unfold reinstallAfterUninstallWithHwm
  dsimp only
  split
  · rfl
  · split
    · contradiction
    · have hAppF : (hwm.appId != BitVec.ofNat 32 pkg.appId) = false := by simp [hId]
      simp [hValid, hAppF, hSat]

end BraceSec
