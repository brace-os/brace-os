import BraceDex.DexVerifierSsa
import BraceDex.StaveIrLowering
import BraceDex.Ir2A64Proofs
import BraceDex.ManagedHeapBinder

set_option autoImplicit false

namespace BraceDex

def cnsa2MlDsa87SchemeId : BitVec 32 := 0x42525051#32
def installerConfirmDwellMs : Nat := 1500
def maxQuarantineEntries : Nat := 16
def maxCanvasDim : Nat := 4096
def maxCanvasCmds : Nat := 32

inductive AotError where
  | zipInvalid
  | dexBounds
  | dexHeaderInvalid
  | codeItemInvalid
  | embeddedCodeMismatch
  | dexStreamInvalid
  | irLoweringInvalid
  | elfWxInvalid
  | digestZero
  | slotInvalid
  | slotUnverified
  | uiOccludedBeforeSeal
  | uiOccludedAfterSeal
  | dwellNotElapsed
  | dwellOccluded
  | pkMismatch
  | sigInvalid
  deriving DecidableEq, Repr

structure AotPipelineInput where
  zipOk : Bool
  dexDataOff : Nat
  dexDataSize : Nat
  fileSize : Nat
  dexHeaderStrict : DexHeaderStrict
  codeItemOff : Nat
  codeItem : CodeItem
  expectedCodeItem : CodeItem
  codeItemWords : List Nat
  parsedCodeItemWords : List Nat
  insnsValid : Bool
  irLoweredValid : Bool
  irAbiValid : Bool
  elfPhdrs : List ElfPhdrBv64
  elfImageSize : BitVec 64
  elfEntry : BitVec 64
  elfEntryInsn : BitVec 32
  aotDigest : BitVec 64
  deriving DecidableEq, Repr

def hasRxLoadSegment (phdrs : List ElfPhdrBv64) : Bool :=
  phdrs.any (fun p => p.pType == ptLoad && (p.pFlags &&& pfX) != 0#32 && (p.pFlags &&& pfW) == 0#32)

def aotCompileZipToElf64 (inp : AotPipelineInput) : Except AotError (BitVec 64) :=
  if !inp.zipOk then
    Except.error AotError.zipInvalid
  else if inp.dexDataOff < dexHeaderMinSize || inp.dexDataSize < 16 ||
          inp.dexDataOff + inp.dexDataSize > inp.fileSize then
    Except.error AotError.dexBounds
  else if !validateDexHeaderStrict inp.dexHeaderStrict then
    Except.error AotError.dexHeaderInvalid
  else if !validateCodeItemInFile inp.fileSize inp.codeItemOff inp.codeItem then
    Except.error AotError.codeItemInvalid
  else if inp.codeItem.registersSize != inp.expectedCodeItem.registersSize ||
          inp.codeItem.insSize != inp.expectedCodeItem.insSize ||
          inp.codeItem.insnsSize != inp.expectedCodeItem.insnsSize ||
          inp.codeItemWords != inp.parsedCodeItemWords then
    Except.error AotError.embeddedCodeMismatch
  else if !inp.insnsValid then
    Except.error AotError.dexStreamInvalid
  else if !inp.irLoweredValid || !inp.irAbiValid then
    Except.error AotError.irLoweringInvalid
  else if !validateElf64WxBv64 inp.elfImageSize inp.elfEntry inp.elfEntryInsn inp.elfPhdrs ||
          !hasRxLoadSegment inp.elfPhdrs then
    Except.error AotError.elfWxInvalid
  else if inp.aotDigest == 0#64 then
    Except.error AotError.digestZero
  else
    Except.ok inp.aotDigest

structure QuarantineSlotAot where
  occupied : Bool
  appId : Nat
  versionCode : Nat
  schemeId : BitVec 32
  signerDigest : BitVec 64
  aotDigest : BitVec 64
  sealSigDigest : BitVec 64
  sealTag : BitVec 64
  sealEpoch : Nat
  sealSchemeId : BitVec 32
  startedMs : Nat
  occludedDuringDwell : Bool
  aotVerified : Bool
  sealed : Bool
  committed : Bool
  deriving DecidableEq, Repr

def emptyQuarantineSlotAot : QuarantineSlotAot :=
  { occupied := false
  , appId := 0
  , versionCode := 0
  , schemeId := 0#32
  , signerDigest := 0#64
  , aotDigest := 0#64
  , sealSigDigest := 0#64
  , sealTag := 0#64
  , sealEpoch := 0
  , sealSchemeId := 0#32
  , startedMs := 0
  , occludedDuringDwell := false
  , aotVerified := false
  , sealed := false
  , committed := false
  }

structure InstalledAotApp where
  installed : Bool
  appId : Nat
  versionCode : Nat
  signerDigest : BitVec 64
  keystoreRevokePending : Bool
  deriving DecidableEq, Repr

structure AotInstallState where
  slots : List QuarantineSlotAot
  apps : List InstalledAotApp
  devicePkDigest : BitVec 64
  nextSealEpoch : Nat
  deriving DecidableEq, Repr

def aotQuarantineBeginAndCompile (st : AotInstallState) (slotIdx appId verCode : Nat)
    (schemeId : BitVec 32) (signerDigest : BitVec 64) (nowMs : Nat) (inp : AotPipelineInput) :
    Except AotError Unit × AotInstallState :=
  match st.slots[slotIdx]? with
  | none => (Except.error AotError.slotInvalid, st)
  | some s =>
    if s.occupied || appId == 0 || verCode == 0 || signerDigest == 0#64 then
      (Except.error AotError.slotInvalid, st)
    else
      let staged : QuarantineSlotAot :=
        { emptyQuarantineSlotAot with
          occupied := true
          appId := appId
          versionCode := verCode
          schemeId := schemeId
          signerDigest := signerDigest
          startedMs := nowMs
        }
      match aotCompileZipToElf64 inp with
      | Except.error e =>
        let rolledBackSlots := st.slots.set slotIdx emptyQuarantineSlotAot
        (Except.error e, { st with slots := rolledBackSlots })
      | Except.ok digest =>
        let verifiedSlot := { staged with aotDigest := digest, aotVerified := true }
        (Except.ok (), { st with slots := st.slots.set slotIdx verifiedSlot })

def aotSealAndCommitInstall (st : AotInstallState) (slotIdx : Nat)
    (unoccludedBeforeSeal stillUnoccludedAfterSeal : Bool)
    (sigDigest sealTag pkDigest : BitVec 64) (nowMs : Nat) :
    Except AotError AotInstallState :=
  match st.slots[slotIdx]? with
  | none => Except.error AotError.slotInvalid
  | some s =>
    if !s.occupied || !s.aotVerified || s.aotDigest == 0#64 then
      Except.error AotError.slotUnverified
    else if !unoccludedBeforeSeal then
      Except.error AotError.uiOccludedBeforeSeal
    else if s.occludedDuringDwell then
      Except.error AotError.dwellOccluded
    else if nowMs < s.startedMs + installerConfirmDwellMs then
      Except.error AotError.dwellNotElapsed
    else if pkDigest == 0#64 || pkDigest != st.devicePkDigest then
      Except.error AotError.pkMismatch
    else if sigDigest == 0#64 || sealTag == 0#64 then
      Except.error AotError.sigInvalid
    else if !stillUnoccludedAfterSeal then
      Except.error AotError.uiOccludedAfterSeal
    else
      let sealEpoch := if st.nextSealEpoch == 0 then 1 else st.nextSealEpoch
      let s' : QuarantineSlotAot :=
        { s with
          sealed := true
          committed := true
          sealSchemeId := cnsa2MlDsa87SchemeId
          sealEpoch := sealEpoch
          sealSigDigest := sigDigest
          sealTag := sealTag
        }
      let newApp : InstalledAotApp := ⟨true, s.appId, s.versionCode, s.signerDigest, false⟩
      let apps' := newApp :: st.apps.filter (fun a => a.appId != s.appId)
      Except.ok
        { st with
          slots := st.slots.set slotIdx s'
          apps := apps'
          nextSealEpoch := sealEpoch + 1
        }

def lookupInstalledAotApp (st : AotInstallState) (appId : Nat) : Option InstalledAotApp :=
  st.apps.find? (fun a => a.installed && a.appId == appId)

def aotVerifySealedElfBeforeExec (st : AotInstallState) (slotIdx appId : Nat)
    (actualElfDigest : BitVec 64) (imageSize eEntry : BitVec 64) (entryInsn : BitVec 32)
    (phdrs : List ElfPhdrBv64) : Bool :=
  match lookupInstalledAotApp st appId with
  | none => false
  | some inst =>
    if inst.keystoreRevokePending then false
    else
      match st.slots[slotIdx]? with
      | none => false
      | some s =>
        s.occupied && s.committed && s.aotVerified && s.sealed &&
        s.appId == appId && s.versionCode == inst.versionCode &&
        s.sealSchemeId == cnsa2MlDsa87SchemeId &&
        s.sealEpoch > 0 && s.sealSigDigest != 0#64 && s.sealTag != 0#64 &&
        s.signerDigest == inst.signerDigest && s.signerDigest != 0#64 &&
        actualElfDigest == s.aotDigest && s.aotDigest != 0#64 &&
        validateElf64WxBv64 imageSize eEntry entryInsn phdrs && hasRxLoadSegment phdrs

theorem aotCompileZipToElf64_implies_all_stages_valid (inp : AotPipelineInput) (dig : BitVec 64)
    (h : aotCompileZipToElf64 inp = Except.ok dig) :
    inp.zipOk = true ∧
    validateDexHeaderStrict inp.dexHeaderStrict = true ∧
    validateCodeItemInFile inp.fileSize inp.codeItemOff inp.codeItem = true ∧
    inp.codeItem.registersSize = inp.expectedCodeItem.registersSize ∧
    inp.codeItem.insSize = inp.expectedCodeItem.insSize ∧
    inp.codeItem.insnsSize = inp.expectedCodeItem.insnsSize ∧
    inp.codeItemWords = inp.parsedCodeItemWords ∧
    validateElf64WxBv64 inp.elfImageSize inp.elfEntry inp.elfEntryInsn inp.elfPhdrs = true ∧
    dig ≠ 0#64 := by
  unfold aotCompileZipToElf64 at h
  by_cases h1 : (!inp.zipOk) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
    by_cases h2 : (inp.dexDataOff < dexHeaderMinSize || inp.dexDataSize < 16 ||
        inp.dexDataOff + inp.dexDataSize > inp.fileSize) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h; cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
      by_cases h3 : (!validateDexHeaderStrict inp.dexHeaderStrict) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at h; cases h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at h
        by_cases h4 : (!validateCodeItemInFile inp.fileSize inp.codeItemOff inp.codeItem) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)] at h; cases h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)] at h
          by_cases h5 : (inp.codeItem.registersSize != inp.expectedCodeItem.registersSize ||
              inp.codeItem.insSize != inp.expectedCodeItem.insSize ||
              inp.codeItem.insnsSize != inp.expectedCodeItem.insnsSize ||
              inp.codeItemWords != inp.parsedCodeItemWords) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)] at h; cases h
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h5)] at h
            by_cases h6 : (!inp.insnsValid) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)] at h; cases h
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)] at h
              by_cases h7 : (!inp.irLoweredValid || !inp.irAbiValid) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h7)] at h; cases h
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h7)] at h
                by_cases h8 : (!validateElf64WxBv64 inp.elfImageSize inp.elfEntry inp.elfEntryInsn inp.elfPhdrs ||
                    !hasRxLoadSegment inp.elfPhdrs) = true
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)] at h; cases h
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h8)] at h
                  by_cases h9 : (inp.aotDigest == 0#64) = true
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true h9)] at h; cases h
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false h9)] at h
                    simp only [Except.ok.injEq] at h
                    subst h
                    simp at h1 h3 h4 h5 h8 h9
                    exact ⟨h1, h3, h4, h5.1.1.1, h5.1.1.2, h5.1.2, h5.2, h8.1, h9⟩

theorem aotQuarantineBeginAndCompile_failure_atomicity
    (st st' : AotInstallState) (slotIdx appId verCode : Nat)
    (schemeId : BitVec 32) (signerDigest : BitVec 64) (nowMs : Nat) (inp : AotPipelineInput)
    (err : AotError) (hs : st.slots[slotIdx]? = some emptyQuarantineSlotAot)
    (hres : aotQuarantineBeginAndCompile st slotIdx appId verCode schemeId signerDigest nowMs inp =
      (Except.error err, st')) :
    st'.apps = st.apps ∧
    st'.slots[slotIdx]? = some emptyQuarantineSlotAot := by
  unfold aotQuarantineBeginAndCompile at hres
  rw [hs] at hres
  dsimp only at hres
  by_cases hbad : (emptyQuarantineSlotAot.occupied || appId == 0 || verCode == 0 || signerDigest == 0#64) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at hres
    simp only [Prod.mk.injEq, Except.error.injEq] at hres
    obtain ⟨_, rfl⟩ := hres
    exact ⟨rfl, hs⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at hres
    cases hcomp : aotCompileZipToElf64 inp with
    | ok dig =>
      rw [hcomp] at hres
      simp only [Prod.mk.injEq] at hres
      cases hres.1
    | error e =>
      rw [hcomp] at hres
      simp only [Prod.mk.injEq] at hres
      obtain ⟨_, rfl⟩ := hres
      have hlt : slotIdx < st.slots.length := (List.getElem?_eq_some_iff.mp hs).1
      exact ⟨rfl, List.getElem?_set_self hlt⟩

theorem aotSealAndCommitInstall_requires_unoccluded_before_and_after
    (st : AotInstallState) (slotIdx : Nat) (before after : Bool)
    (sigDigest sealTag pkDigest : BitVec 64) (nowMs : Nat)
    (hocc : before = false ∨ after = false) :
    (aotSealAndCommitInstall st slotIdx before after sigDigest sealTag pkDigest nowMs).isOk = false := by
  unfold aotSealAndCommitInstall
  cases hsl : st.slots[slotIdx]? with
  | none => rfl
  | some s =>
    dsimp only
    by_cases h1 : (!s.occupied || !s.aotVerified || s.aotDigest == 0#64) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      rcases hocc with rfl | rfl
      · simp; rfl
      · by_cases h2 : (!before) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
          by_cases h3 : s.occludedDuringDwell = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; rfl
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
            by_cases h4 : nowMs < s.startedMs + installerConfirmDwellMs
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]; rfl
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
              by_cases h5 : (pkDigest == 0#64 || pkDigest != st.devicePkDigest) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)]; rfl
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h5)]
                by_cases h6 : (sigDigest == 0#64 || sealTag == 0#64) = true
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)]; rfl
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)]
                  simp; rfl

theorem aotSealAndCommitInstall_rejects_short_dwell
    (st : AotInstallState) (slotIdx : Nat) (before after : Bool)
    (sigDigest sealTag pkDigest : BitVec 64) (nowMs : Nat) (s : QuarantineSlotAot)
    (hsl : st.slots[slotIdx]? = some s)
    (hshort : nowMs < s.startedMs + installerConfirmDwellMs) :
    (aotSealAndCommitInstall st slotIdx before after sigDigest sealTag pkDigest nowMs).isOk = false := by
  unfold aotSealAndCommitInstall
  rw [hsl]; dsimp only
  by_cases h1 : (!s.occupied || !s.aotVerified || s.aotDigest == 0#64) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : (!before) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      by_cases h3 : s.occludedDuringDwell = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hshort)]; rfl

theorem aotVerifySealedElfBeforeExec_rejects_attack_zero_seal_tag
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64) (s : QuarantineSlotAot)
    (hsl : st.slots[slotIdx]? = some s) (htag : s.sealTag = 0#64) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  cases lookupInstalledAotApp st appId with
  | none => rfl
  | some inst =>
    dsimp only
    by_cases hkr : inst.keystoreRevokePending = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
      rw [hsl]; simp [htag]

theorem aotVerifySealedElfBeforeExec_rejects_attack_zero_seal_epoch
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64) (s : QuarantineSlotAot)
    (hsl : st.slots[slotIdx]? = some s) (hep : s.sealEpoch = 0) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  cases lookupInstalledAotApp st appId with
  | none => rfl
  | some inst =>
    dsimp only
    by_cases hkr : inst.keystoreRevokePending = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
      rw [hsl]; simp [hep]

theorem aotVerifySealedElfBeforeExec_rejects_attack_version_downgrade
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64)
    (inst : InstalledAotApp) (s : QuarantineSlotAot)
    (hinst : lookupInstalledAotApp st appId = some inst)
    (hsl : st.slots[slotIdx]? = some s)
    (hver : s.versionCode ≠ inst.versionCode) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  rw [hinst]; dsimp only
  by_cases hkr : inst.keystoreRevokePending = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
    rw [hsl]; simp [hver]

theorem aotVerifySealedElfBeforeExec_rejects_attack_signer_mismatch
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64)
    (inst : InstalledAotApp) (s : QuarantineSlotAot)
    (hinst : lookupInstalledAotApp st appId = some inst)
    (hsl : st.slots[slotIdx]? = some s)
    (hsig : s.signerDigest ≠ inst.signerDigest) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  rw [hinst]; dsimp only
  by_cases hkr : inst.keystoreRevokePending = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
    rw [hsl]; simp [hsig]

theorem aotVerifySealedElfBeforeExec_rejects_attack_wx_elf
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64)
    (hwx : validateElf64WxBv64 imageSize eEntry entryInsn phdrs = false) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  cases lookupInstalledAotApp st appId with
  | none => rfl
  | some inst =>
    dsimp only
    by_cases hkr : inst.keystoreRevokePending = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
      cases st.slots[slotIdx]? with
      | none => rfl
      | some s => simp [hwx]

theorem aotVerifySealedElfBeforeExec_rejects_attack_keystore_revoked
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64) (inst : InstalledAotApp)
    (hinst : lookupInstalledAotApp st appId = some inst)
    (hkr : inst.keystoreRevokePending = true) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  rw [hinst]; dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]

theorem aotCompileZipToElf64_attack_embedded_code_item_mismatch :
    let ci : CodeItem := { registersSize := 2, insSize := 1, outsSize := 0, triesSize := 0, insnsSize := 2 }
    let expCi : CodeItem := { registersSize := 4, insSize := 1, outsSize := 0, triesSize := 0, insnsSize := 2 }
    let inp : AotPipelineInput :=
      { zipOk := true, dexDataOff := 256, dexDataSize := 144, fileSize := 1024,
        dexHeaderStrict := validSampleDexHeaderStrict, codeItemOff := 256,
        codeItem := ci, expectedCodeItem := expCi,
        codeItemWords := [0x0112, 0x000F], parsedCodeItemWords := [0x0112, 0x000F],
        insnsValid := true, irLoweredValid := true, irAbiValid := true,
        elfPhdrs := validSampleElfPhdrs64, elfImageSize := 16384#64,
        elfEntry := 0x401000#64, elfEntryInsn := a64BtiC, aotDigest := 0xABCD#64 }
    aotCompileZipToElf64 inp = Except.error AotError.embeddedCodeMismatch := by
  rfl

structure ArtCanvasSurface where
  active : Bool
  domainId : Nat
  x : Nat
  y : Nat
  width : Nat
  height : Nat
  zOrder : Nat
  strideBytes : Nat
  poolWordOff : Nat
  drawCount : Nat
  deriving DecidableEq, Repr

inductive CanvasDrawOp where
  | clear
  | fillRect
  | drawLine
  | strokeRect
  | unknown
  deriving DecidableEq, Repr

structure CanvasCmd where
  op : CanvasDrawOp
  rx : Int
  ry : Int
  rw : Int
  rh : Int
  argb : BitVec 32
  deriving DecidableEq, Repr

structure ClippedRect where
  x0 : Nat
  y0 : Nat
  x1 : Nat
  y1 : Nat
  deriving DecidableEq, Repr

def canvasWordSliceLen (s : ArtCanvasSurface) : Option Nat :=
  if s.width == 0 || s.height == 0 ||
     s.strideBytes % 4 != 0 || s.strideBytes / 4 < s.width then
    none
  else
    let stridePx := s.strideBytes / 4
    if s.height > 0xFFFFFFFF / stridePx then none
    else some (s.height * stridePx)

def artCanvasCreate (domainId x y width height zOrder strideBytes poolWordOff
    screenW screenH poolArenaWords : Nat) : Option ArtCanvasSurface :=
  if domainId == 0 || zOrder ≥ zSplitDivider then none
  else if width == 0 || height == 0 || width > maxCanvasDim || height > maxCanvasDim then none
  else if x > screenW || width > screenW - x || y > screenH || height > screenH - y then none
  else if strideBytes % 4 != 0 || strideBytes / 4 < width then none
  else
    let stridePx := strideBytes / 4
    if height > 0xFFFFFFFF / stridePx then none
    else
      let sliceLen := height * stridePx
      if poolWordOff > poolArenaWords || sliceLen > poolArenaWords - poolWordOff then none
      else
        some
          { active := true
          , domainId := domainId
          , x := x
          , y := y
          , width := width
          , height := height
          , zOrder := zOrder
          , strideBytes := strideBytes
          , poolWordOff := poolWordOff
          , drawCount := 0
          }

def clipRectToSurface (w h : Nat) (rx ry rw rh : Int) : Option ClippedRect :=
  if rw ≤ 0 || rh ≤ 0 then none
  else
    let x0i := max 0 (min (w : Int) rx)
    let y0i := max 0 (min (h : Int) ry)
    let x1i := max 0 (min (w : Int) (rx + rw))
    let y1i := max 0 (min (h : Int) (ry + rh))
    if x1i ≤ x0i || y1i ≤ y0i then none
    else some ⟨x0i.toNat, y0i.toNat, x1i.toNat, y1i.toNat⟩

def canvasPixelIndex (s : ArtCanvasSurface) (px py : Nat) : Nat :=
  py * (s.strideBytes / 4) + px

def artCanvasClearPixelWord (argb : BitVec 32) : BitVec 32 :=
  if (argb >>> 24) == 0#32 then 0#32 else argb

def isValidCanvasDrawOp : CanvasDrawOp → Bool
  | CanvasDrawOp.clear => true
  | CanvasDrawOp.fillRect => true
  | CanvasDrawOp.drawLine => true
  | CanvasDrawOp.strokeRect => true
  | CanvasDrawOp.unknown => false

def execCanvasCmdStep (s : ArtCanvasSurface) (poolArenaWords : Nat) (c : CanvasCmd) :
    Option ArtCanvasSurface :=
  if !s.active then none
  else
    match canvasWordSliceLen s with
    | none => none
    | some wlen =>
      if s.poolWordOff > poolArenaWords || wlen > poolArenaWords - s.poolWordOff then none
      else if !isValidCanvasDrawOp c.op then none
      else some { s with drawCount := s.drawCount + 1 }

def execCanvasCmdList (s : ArtCanvasSurface) (poolArenaWords : Nat) :
    List CanvasCmd → Nat → Bool × ArtCanvasSurface × Nat
  | [], executed => (true, s, executed)
  | c :: rest, executed =>
    match execCanvasCmdStep s poolArenaWords c with
    | none => (false, s, executed)
    | some s' => execCanvasCmdList s' poolArenaWords rest (executed + 1)

def artCanvasExecCmdLog (s : ArtCanvasSurface) (poolArenaWords : Nat)
    (cmds : List CanvasCmd) (overflow : Bool) : Bool × ArtCanvasSurface × Nat :=
  if !s.active || overflow || cmds.length > maxCanvasCmds then
    (false, s, 0)
  else
    execCanvasCmdList s poolArenaWords cmds 0

theorem artCanvasCreate_zOrder_below_split_divider
    (domainId x y width height zOrder strideBytes poolWordOff screenW screenH poolArenaWords : Nat)
    (s : ArtCanvasSurface)
    (hc : artCanvasCreate domainId x y width height zOrder strideBytes poolWordOff
      screenW screenH poolArenaWords = some s) :
    s.zOrder < zSplitDivider ∧ s.zOrder < zSystemHud ∧ s.domainId ≠ 0 := by
  unfold artCanvasCreate at hc
  by_cases h1 : (domainId == 0 || zOrder ≥ zSplitDivider) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hc; cases hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hc
    by_cases h2 : (width == 0 || height == 0 || width > maxCanvasDim || height > maxCanvasDim) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hc; cases hc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hc
      by_cases h3 : (x > screenW || width > screenW - x || y > screenH || height > screenH - y) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hc; cases hc
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hc
        by_cases h4 : (strideBytes % 4 != 0 || strideBytes / 4 < width) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)] at hc; cases hc
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)] at hc
          dsimp only at hc
          by_cases h5 : height > 0xFFFFFFFF / (strideBytes / 4)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)] at hc; cases hc
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h5)] at hc
            by_cases h6 : (poolWordOff > poolArenaWords ||
                height * (strideBytes / 4) > poolArenaWords - poolWordOff) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)] at hc; cases hc
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              simp at h1
              have hz : zOrder < zSystemHud := by
                unfold zSplitDivider at h1; unfold zSystemHud; omega
              exact ⟨h1.2, hz, h1.1⟩

theorem artCanvasCreate_pool_slice_in_bounds
    (domainId x y width height zOrder strideBytes poolWordOff screenW screenH poolArenaWords : Nat)
    (s : ArtCanvasSurface)
    (hc : artCanvasCreate domainId x y width height zOrder strideBytes poolWordOff
      screenW screenH poolArenaWords = some s) :
    ∃ len, canvasWordSliceLen s = some len ∧ s.poolWordOff + len ≤ poolArenaWords ∧
      s.width ≤ maxCanvasDim ∧ s.height ≤ maxCanvasDim := by
  unfold artCanvasCreate at hc
  by_cases h1 : (domainId == 0 || zOrder ≥ zSplitDivider) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hc; cases hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hc
    by_cases h2 : (width == 0 || height == 0 || width > maxCanvasDim || height > maxCanvasDim) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hc; cases hc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hc
      by_cases h3 : (x > screenW || width > screenW - x || y > screenH || height > screenH - y) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hc; cases hc
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hc
        by_cases h4 : (strideBytes % 4 != 0 || strideBytes / 4 < width) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)] at hc; cases hc
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)] at hc
          dsimp only at hc
          by_cases h5 : height > 0xFFFFFFFF / (strideBytes / 4)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)] at hc; cases hc
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h5)] at hc
            by_cases h6 : (poolWordOff > poolArenaWords ||
                height * (strideBytes / 4) > poolArenaWords - poolWordOff) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)] at hc; cases hc
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)] at hc
              simp only [Option.some.injEq] at hc
              subst hc
              simp at h2 h4 h6
              refine ⟨height * (strideBytes / 4), ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
              unfold canvasWordSliceLen
              have h2' : (width == 0 || height == 0 || strideBytes % 4 != 0 ||
                  strideBytes / 4 < width) = false := by
                simp; exact ⟨⟨⟨h2.1.1.1, h2.1.1.2⟩, h4.1⟩, by omega⟩
              dsimp only
              simp [h2', h5]

theorem clipRectToSurface_always_in_bounds (w h : Nat) (rx ry rw rh : Int) (r : ClippedRect)
    (hc : clipRectToSurface w h rx ry rw rh = some r) :
    r.x0 < r.x1 ∧ r.x1 ≤ w ∧ r.y0 < r.y1 ∧ r.y1 ≤ h := by
  unfold clipRectToSurface at hc
  by_cases hbad : (rw ≤ 0 || rh ≤ 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at hc; cases hc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at hc
    by_cases hempty : (max 0 (min (w : Int) (rx + rw)) ≤ max 0 (min (w : Int) rx) ||
        max 0 (min (h : Int) (ry + rh)) ≤ max 0 (min (h : Int) ry)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hempty)] at hc; cases hc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)] at hc
      simp only [Option.some.injEq] at hc
      subst hc
      simp at hempty
      dsimp only
      omega

theorem canvasPixelIndex_in_slice_bounds (s : ArtCanvasSurface) (px py len : Nat)
    (hsl : canvasWordSliceLen s = some len)
    (hpx : px < s.width) (hpy : py < s.height) :
    canvasPixelIndex s px py < len := by
  unfold canvasWordSliceLen at hsl
  by_cases h1 : (s.width == 0 || s.height == 0 ||
      s.strideBytes % 4 != 0 || s.strideBytes / 4 < s.width) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hsl; cases hsl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hsl
    by_cases h2 : s.height > 0xFFFFFFFF / (s.strideBytes / 4)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hsl; cases hsl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hsl
      simp only [Option.some.injEq] at hsl
      subst hsl
      simp at h1
      have hpxs : px < s.strideBytes / 4 := by omega
      unfold canvasPixelIndex
      have hstep : py * (s.strideBytes / 4) + px < (py + 1) * (s.strideBytes / 4) := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left hpxs (py * (s.strideBytes / 4))
      have hmul : (py + 1) * (s.strideBytes / 4) ≤ s.height * (s.strideBytes / 4) :=
        Nat.mul_le_mul_right (s.strideBytes / 4) hpy
      omega

theorem artCanvasCreate_attack_z_occlusion_rejected :
    artCanvasCreate 1 0 0 100 100 zSplitDivider 400 0 1920 1080 4194304 = none ∧
    artCanvasCreate 1 0 0 100 100 zSystemHud 400 0 1920 1080 4194304 = none ∧
    artCanvasCreate 0 0 0 100 100 10 400 0 1920 1080 4194304 = none := by
  decide

theorem artCanvasCreate_attack_stride_and_pool_overflow_rejected :
    artCanvasCreate 1 0 0 100 100 10 396 0 1920 1080 4194304 = none ∧
    artCanvasCreate 1 0 0 100 100 10 402 0 1920 1080 4194304 = none ∧
    artCanvasCreate 1 0 0 100 100 10 400 4190000 1920 1080 4194304 = none := by
  decide

theorem artCanvasClearPixelWord_zero_alpha_clears :
    artCanvasClearPixelWord 0x00AABBCC#32 = 0#32 ∧
    artCanvasClearPixelWord 0xFF112233#32 = 0xFF112233#32 := by
  decide

theorem artCanvasExecCmdLog_rejects_overflow_or_overcap
    (s : ArtCanvasSurface) (poolArenaWords : Nat) (cmds : List CanvasCmd) (overflow : Bool)
    (hbad : overflow = true ∨ cmds.length > maxCanvasCmds) :
    artCanvasExecCmdLog s poolArenaWords cmds overflow = (false, s, 0) := by
  unfold artCanvasExecCmdLog
  have hc : (!s.active || overflow || cmds.length > maxCanvasCmds) = true := by
    rcases hbad with rfl | hlen
    · simp
    · simp [hlen]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]

theorem artCanvasExecCmdLog_strokeRect_supported :
    let s : ArtCanvasSurface :=
      { active := true, domainId := 1, x := 0, y := 0, width := 100, height := 100,
        zOrder := 10, strideBytes := 400, poolWordOff := 0, drawCount := 0 }
    let cmds : List CanvasCmd :=
      [ ⟨CanvasDrawOp.clear, 0, 0, 100, 100, 0xFF000000#32⟩
      , ⟨CanvasDrawOp.strokeRect, 10, 10, 40, 40, 0xFFFFFFFF#32⟩ ]
    let res := artCanvasExecCmdLog s 20000 cmds false
    res.1 = true ∧ res.2.1.drawCount = 2 ∧ res.2.2 = 2 := by
  decide

theorem artCanvasExecCmdLog_attack_unknown_op_fails :
    let s : ArtCanvasSurface :=
      { active := true, domainId := 1, x := 0, y := 0, width := 100, height := 100,
        zOrder := 10, strideBytes := 400, poolWordOff := 0, drawCount := 0 }
    let cmds : List CanvasCmd := [ ⟨CanvasDrawOp.unknown, 0, 0, 10, 10, 0xFFFFFFFF#32⟩ ]
    (artCanvasExecCmdLog s 20000 cmds false).1 = false := by
  decide

theorem aotVerifySealedElfBeforeExec_rejects_attack_wrong_scheme_id
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64) (s : QuarantineSlotAot)
    (hsl : st.slots[slotIdx]? = some s) (hsch : s.sealSchemeId ≠ cnsa2MlDsa87SchemeId) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  cases lookupInstalledAotApp st appId with
  | none => rfl
  | some inst =>
    dsimp only
    by_cases hkr : inst.keystoreRevokePending = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
      rw [hsl]; simp [hsch]

theorem aotVerifySealedElfBeforeExec_rejects_attack_tampered_digest
    (st : AotInstallState) (slotIdx appId : Nat) (actualElfDigest imageSize eEntry : BitVec 64)
    (entryInsn : BitVec 32) (phdrs : List ElfPhdrBv64) (s : QuarantineSlotAot)
    (hsl : st.slots[slotIdx]? = some s) (hdig : actualElfDigest ≠ s.aotDigest) :
    aotVerifySealedElfBeforeExec st slotIdx appId actualElfDigest imageSize eEntry entryInsn phdrs = false := by
  unfold aotVerifySealedElfBeforeExec
  cases lookupInstalledAotApp st appId with
  | none => rfl
  | some inst =>
    dsimp only
    by_cases hkr : inst.keystoreRevokePending = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkr)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
      rw [hsl]; simp [hdig]

theorem aotQuarantineBeginAndCompile_attack_bad_elf_atomic :
    let ci : CodeItem := { registersSize := 2, insSize := 1, outsSize := 0, triesSize := 0, insnsSize := 2 }
    let badPhdr : ElfPhdrBv64 :=
      { pType := ptLoad, pFlags := pfR ||| pfW ||| pfX, pOffset := 4096#64, pVaddr := 0x401000#64,
        pFilesz := 64#64, pMemsz := 64#64, pAlign := 4096#64 }
    let inp : AotPipelineInput :=
      { zipOk := true, dexDataOff := 256, dexDataSize := 144, fileSize := 1024,
        dexHeaderStrict := validSampleDexHeaderStrict, codeItemOff := 256,
        codeItem := ci, expectedCodeItem := ci,
        codeItemWords := [0x0112, 0x000F], parsedCodeItemWords := [0x0112, 0x000F],
        insnsValid := true, irLoweredValid := true, irAbiValid := true,
        elfPhdrs := [badPhdr], elfImageSize := 16384#64,
        elfEntry := 0x401000#64, elfEntryInsn := a64BtiC, aotDigest := 0xABCD#64 }
    let st : AotInstallState := ⟨[emptyQuarantineSlotAot], [], 0x9999#64, 1⟩
    let res := aotQuarantineBeginAndCompile st 0 100 1 cnsa2MlDsa87SchemeId 0x1111#64 100 inp
    res.1 = Except.error AotError.elfWxInvalid ∧
    res.2.apps = [] ∧
    res.2.slots[0]? = some emptyQuarantineSlotAot := by
  exact ⟨rfl, rfl, rfl⟩

end BraceDex
