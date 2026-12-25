import BraceUiTest.UiTraceHarness

set_option autoImplicit false

namespace BraceUiTest

def excArithmetic : Nat := 3
def cnsa2MlDsa87SchemeId : BitVec 32 := 0x42525051#32

def isValidSchemeId (schemeId : BitVec 32) : Bool :=
  schemeId == cnsa2MlDsa87SchemeId

theorem cnsa2MlDsa87SchemeId_toNat : cnsa2MlDsa87SchemeId.toNat = 0x42525051 := by
  decide

theorem isValidSchemeId_iff (schemeId : BitVec 32) :
    isValidSchemeId schemeId = true ↔ schemeId = cnsa2MlDsa87SchemeId := by
  unfold isValidSchemeId
  exact beq_iff_eq

theorem isValidSchemeId_rejects_classical_schemes :
    isValidSchemeId cnsa2MlDsa87SchemeId = true ∧
    isValidSchemeId 0x7109871A#32 = false ∧
    isValidSchemeId 0xF05368C0#32 = false ∧
    isValidSchemeId 0x42524544#32 = false := by
  decide
def int32MinBits : BitVec 32 := 0x80000000#32
def int32NegOneBits : BitVec 32 := 0xFFFFFFFF#32
def int64MinBits : BitVec 64 := 0x8000000000000000#64
def int64NegOneBits : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
def tlsStateConnected : Nat := 6
def lockStateEmergencyWiped : Nat := 3
def maxGen : Nat := 4294967295
def maxMteTag : Nat := 15
def tcpMod32 : Nat := 4294967296
def crashTeardownBaseUs : Nat := 1200
def crashTeardownPerDepthUs : Nat := 150

structure DomainRecord where
  appId : Nat
  signerHash : Nat
  versionCode : Nat
  dataDirGen : Nat
  permEpoch : Nat
  foreground : Bool
  cameraLeaseActive : Bool
  micLeaseActive : Bool
  heapSlotEpoch : Nat
  heapMteTag : Nat
  surfaceZ : Nat
  navDepth : Nat
  keySlotGen : Nat
  keyWordZeroed : Bool
  tlsState : Nat
  tlsAuthOk : Bool
  tcpRcvNxt : Nat
  tcpRcvWnd : Nat := 65535
  challengeAckSent : Bool := false
  deriving DecidableEq, Repr

structure Superblock where
  seq : Nat
  checksumValid : Bool
  flushed : Bool
  committedAppADataGen : Nat
  committedAppBDataGen : Nat
  deriving DecidableEq, Repr

structure FullStackState where
  domainA : DomainRecord
  domainB : DomainRecord
  superblockA : Superblock
  superblockB : Superblock
  hwOverlayActive : Bool
  hudPrivacyVisible : Bool
  hudZ : Nat
  frameTimeUs : Nat
  lockState : Nat
  deriving DecidableEq, Repr

structure InstallRequest where
  appId : Nat
  signerHash : Nat
  versionCode : Nat
  sigValid : Bool
  isLocal : Bool
  cleanData : Bool
  deriving DecidableEq, Repr

inductive DivOutcome where
  | ok (val : BitVec 32)
  | throwExc (code : Nat)
  deriving DecidableEq, Repr

inductive Div64Outcome where
  | ok (val : BitVec 64)
  | throwExc (code : Nat)
  deriving DecidableEq, Repr

structure ObjHandle where
  slot : Nat
  epoch : Nat
  mteTag : Nat
  deriving DecidableEq, Repr

structure HeapSlot where
  epoch : Nat
  mteTag : Nat
  occupied : Bool
  marked : Bool
  isOldGen : Bool
  deriving DecidableEq, Repr

structure CardGcState where
  young : HeapSlot
  oldCardDirty : Bool
  oldRefActive : Bool
  deriving DecidableEq, Repr

structure TlsHandshakeFlags where
  serverHelloDone : Bool
  encryptedExtsDone : Bool
  certValid : Bool
  certVerifyValid : Bool
  finishedValid : Bool
  deriving DecidableEq, Repr

structure TcpSegment where
  segSeq : Nat
  isRst : Bool
  deriving DecidableEq, Repr

theorem zOrder_strict : zSplitDivider < zSystemHud ∧ zSystemHud < zHardwareOverlay := by
  decide

theorem budget120HzUs_pos : 0 < budget120HzUs := by
  decide

theorem int32MinBits_signed_val : int32MinBits.toInt = -2147483648 := by
  decide

theorem int64MinBits_signed_val : int64MinBits.toInt = -9223372036854775808 := by
  decide

theorem lockStateEmergencyWiped_ne_zero : lockStateEmergencyWiped ≠ 0 := by
  decide

theorem tlsStateConnected_eq : tlsStateConnected = 6 := rfl

theorem excArithmetic_eq : excArithmetic = 3 := rfl

def nextMteTag (tag : Nat) : Nat :=
  if tag >= maxMteTag then 1 else tag + 1

theorem nextMteTag_in_bounds (tag : Nat) :
    1 ≤ nextMteTag tag ∧ nextMteTag tag ≤ maxMteTag := by
  unfold nextMteTag maxMteTag
  split <;> omega

theorem nextMteTag_ne_self (tag : Nat) (hlo : 1 ≤ tag) (hhi : tag ≤ maxMteTag) :
    nextMteTag tag ≠ tag := by
  unfold nextMteTag maxMteTag at *
  split <;> omega

def anyLease (d : DomainRecord) : Bool :=
  d.cameraLeaseActive || d.micLeaseActive

def computeHudPrivacy (a b : DomainRecord) : Bool :=
  anyLease a || anyLease b

def computeHudZ (hwOverlay : Bool) : Nat :=
  if hwOverlay then zHardwareOverlay else zSystemHud

def syncHud (s : FullStackState) : FullStackState :=
  { s with
    hudPrivacyVisible := computeHudPrivacy s.domainA s.domainB
    hudZ := computeHudZ s.hwOverlayActive }

def WellFormedDomain (d : DomainRecord) : Prop :=
  d.surfaceZ < zSplitDivider ∧
  1 ≤ d.heapMteTag ∧
  d.heapMteTag ≤ maxMteTag ∧
  d.dataDirGen ≤ maxGen ∧
  d.permEpoch ≤ maxGen ∧
  d.keySlotGen ≤ maxGen ∧
  d.heapSlotEpoch ≤ maxGen

def WellFormedFullStackState (s : FullStackState) : Prop :=
  WellFormedDomain s.domainA ∧
  WellFormedDomain s.domainB ∧
  s.hudPrivacyVisible = computeHudPrivacy s.domainA s.domainB ∧
  s.hudZ = computeHudZ s.hwOverlayActive ∧
  s.domainA.surfaceZ < s.hudZ ∧
  s.domainB.surfaceZ < s.hudZ

def canRotateDomainGens (d : DomainRecord) : Bool :=
  d.dataDirGen < maxGen && d.keySlotGen < maxGen && d.permEpoch < maxGen && d.heapSlotEpoch < maxGen

def installIntoDomain (d : DomainRecord) (req : InstallRequest) : Option DomainRecord :=
  if !req.isLocal then none
  else if !req.sigValid then none
  else if req.appId != d.appId then none
  else if req.signerHash == d.signerHash then
    if req.versionCode < d.versionCode then none
    else if req.cleanData then
      if canRotateDomainGens d then
        some { d with
          versionCode := req.versionCode
          dataDirGen := d.dataDirGen + 1
          permEpoch := d.permEpoch + 1
          keySlotGen := d.keySlotGen + 1
          heapSlotEpoch := d.heapSlotEpoch + 1
          heapMteTag := nextMteTag d.heapMteTag
          foreground := false
          cameraLeaseActive := false
          micLeaseActive := false
          surfaceZ := 0
          navDepth := 0
          keyWordZeroed := true
          tlsState := 0
          tlsAuthOk := false
          tcpRcvNxt := 0
          challengeAckSent := false }
      else none
    else
      some { d with versionCode := req.versionCode }
  else
    if req.cleanData && canRotateDomainGens d then
      some { d with
        signerHash := req.signerHash
        versionCode := req.versionCode
        dataDirGen := d.dataDirGen + 1
        permEpoch := d.permEpoch + 1
        keySlotGen := d.keySlotGen + 1
        heapSlotEpoch := d.heapSlotEpoch + 1
        heapMteTag := nextMteTag d.heapMteTag
        foreground := false
        cameraLeaseActive := false
        micLeaseActive := false
        surfaceZ := 0
        navDepth := 0
        keyWordZeroed := true
        tlsState := 0
        tlsAuthOk := false
        tcpRcvNxt := 0
        challengeAckSent := false }
    else none

def installAppInStateA (s : FullStackState) (req : InstallRequest) : Option FullStackState :=
  match installIntoDomain s.domainA req with
  | none => none
  | some d' => some (syncHud { s with domainA := d' })

def installAppInStateB (s : FullStackState) (req : InstallRequest) : Option FullStackState :=
  match installIntoDomain s.domainB req with
  | none => none
  | some d' => some (syncHud { s with domainB := d' })

theorem install_rejects_remote (d : DomainRecord) (req : InstallRequest)
    (h : req.isLocal = false) :
    installIntoDomain d req = none := by
  simp [installIntoDomain, h]

theorem install_rejects_bad_sig (d : DomainRecord) (req : InstallRequest)
    (h : req.sigValid = false) :
    installIntoDomain d req = none := by
  unfold installIntoDomain
  by_cases hloc : req.isLocal = true
  · simp [hloc, h]
  · simp [hloc]

theorem install_rejects_appId_mismatch (d : DomainRecord) (req : InstallRequest)
    (h : req.appId ≠ d.appId) :
    installIntoDomain d req = none := by
  unfold installIntoDomain
  by_cases hloc : req.isLocal = true
  · by_cases hsig : req.sigValid = true
    · simp [hloc, hsig, h]
    · simp [hloc, hsig]
  · simp [hloc]

theorem install_cross_signer_requires_clean_data (d : DomainRecord) (req : InstallRequest)
    (hsig : req.signerHash ≠ d.signerHash) (hclean : req.cleanData = false) :
    installIntoDomain d req = none := by
  unfold installIntoDomain
  by_cases h1 : req.isLocal = true
  · by_cases h2 : req.sigValid = true
    · by_cases h3 : req.appId = d.appId
      · simp [h1, h2, h3, hsig, hclean]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem install_cross_signer_rotates_and_wipes (d d' : DomainRecord) (req : InstallRequest)
    (hsig : req.signerHash ≠ d.signerHash)
    (h : installIntoDomain d req = some d') :
    req.isLocal = true ∧
    req.sigValid = true ∧
    req.appId = d.appId ∧
    req.cleanData = true ∧
    d'.signerHash = req.signerHash ∧
    d'.dataDirGen = d.dataDirGen + 1 ∧
    d'.keySlotGen = d.keySlotGen + 1 ∧
    d'.permEpoch = d.permEpoch + 1 ∧
    d'.heapSlotEpoch = d.heapSlotEpoch + 1 ∧
    d'.heapMteTag = nextMteTag d.heapMteTag ∧
    d'.foreground = false ∧
    d'.cameraLeaseActive = false ∧
    d'.micLeaseActive = false ∧
    d'.surfaceZ = 0 ∧
    d'.navDepth = 0 ∧
    d'.keyWordZeroed = true ∧
    d'.tlsState = 0 ∧
    d'.tlsAuthOk = false ∧
    d'.tcpRcvNxt = 0 := by
  unfold installIntoDomain at h
  by_cases hloc : req.isLocal = true
  · by_cases hsv : req.sigValid = true
    · by_cases hid : req.appId = d.appId
      · by_cases hcl : req.cleanData = true
        · by_cases hrot : canRotateDomainGens d = true
          · simp [hloc, hsv, hid, hsig, hcl, hrot] at h
            subst h
            exact ⟨hloc, hsv, hid, hcl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [hloc, hsv, hid, hsig, hcl, hrot] at h
        · simp [hloc, hsv, hid, hsig, hcl] at h
      · simp [hloc, hsv, hid] at h
    · simp [hloc, hsv] at h
  · simp [hloc] at h

theorem install_same_signer_clean_data_rotates_and_wipes (d d' : DomainRecord) (req : InstallRequest)
    (hsig : req.signerHash = d.signerHash) (hclean : req.cleanData = true)
    (h : installIntoDomain d req = some d') :
    d'.dataDirGen = d.dataDirGen + 1 ∧
    d'.keySlotGen = d.keySlotGen + 1 ∧
    d'.permEpoch = d.permEpoch + 1 ∧
    d'.heapSlotEpoch = d.heapSlotEpoch + 1 ∧
    d'.heapMteTag = nextMteTag d.heapMteTag ∧
    d'.foreground = false ∧
    d'.surfaceZ = 0 ∧
    d'.navDepth = 0 ∧
    d'.tcpRcvNxt = 0 := by
  unfold installIntoDomain at h
  by_cases hloc : req.isLocal = true
  · by_cases hsv : req.sigValid = true
    · by_cases hid : req.appId = d.appId
      · by_cases hdown : req.versionCode < d.versionCode
        · simp [hloc, hsv, hid, hsig, hdown] at h
        · by_cases hrot : canRotateDomainGens d = true
          · simp [hloc, hsv, hid, hsig, hdown, hclean, hrot] at h
            subst h
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [hloc, hsv, hid, hsig, hdown, hclean, hrot] at h
      · simp [hloc, hsv, hid] at h
    · simp [hloc, hsv] at h
  · simp [hloc] at h

theorem install_same_signer_upgrade_succeeds (d : DomainRecord) (req : InstallRequest)
    (hloc : req.isLocal = true) (hsv : req.sigValid = true)
    (hid : req.appId = d.appId) (hsig : req.signerHash = d.signerHash)
    (hup : d.versionCode ≤ req.versionCode) (hclean : req.cleanData = false) :
    installIntoDomain d req = some { d with versionCode := req.versionCode } := by
  unfold installIntoDomain
  have hnd : ¬ req.versionCode < d.versionCode := by omega
  simp [hloc, hsv, hid, hsig, hnd, hclean]

theorem install_cross_signer_never_inherits_gens (d d' : DomainRecord) (req : InstallRequest)
    (hsig : req.signerHash ≠ d.signerHash)
    (htagLo : 1 ≤ d.heapMteTag) (htagHi : d.heapMteTag ≤ maxMteTag)
    (h : installIntoDomain d req = some d') :
    d'.dataDirGen ≠ d.dataDirGen ∧
    d'.keySlotGen ≠ d.keySlotGen ∧
    d'.permEpoch ≠ d.permEpoch ∧
    d'.heapSlotEpoch ≠ d.heapSlotEpoch ∧
    d'.heapMteTag ≠ d.heapMteTag := by
  have hr := install_cross_signer_rotates_and_wipes d d' req hsig h
  have hneTag := nextMteTag_ne_self d.heapMteTag htagLo htagHi
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [hr.2.2.2.2.2.2.2.2.2.1]
  exact hneTag

theorem install_same_signer_rejects_downgrade (d : DomainRecord) (req : InstallRequest)
    (hsig : req.signerHash = d.signerHash) (hdown : req.versionCode < d.versionCode) :
    installIntoDomain d req = none := by
  unfold installIntoDomain
  by_cases h1 : req.isLocal = true
  · by_cases h2 : req.sigValid = true
    · by_cases h3 : req.appId = d.appId
      · simp [h1, h2, h3, hsig, hdown]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem installAppInStateA_preserves_domainB (s s' : FullStackState) (req : InstallRequest)
    (h : installAppInStateA s req = some s') :
    s'.domainB = s.domainB := by
  unfold installAppInStateA at h
  cases hi : installIntoDomain s.domainA req with
  | none => simp [hi] at h
  | some d' =>
    simp [hi] at h
    subst h
    rfl

theorem installAppInStateB_preserves_domainA (s s' : FullStackState) (req : InstallRequest)
    (h : installAppInStateB s req = some s') :
    s'.domainA = s.domainA := by
  unfold installAppInStateB at h
  cases hi : installIntoDomain s.domainB req with
  | none => simp [hi] at h
  | some d' =>
    simp [hi] at h
    subst h
    rfl

theorem installAppInStateA_hud_consistent (s s' : FullStackState) (req : InstallRequest)
    (h : installAppInStateA s req = some s') :
    s'.hudPrivacyVisible = computeHudPrivacy s'.domainA s'.domainB ∧
    s'.hudZ = computeHudZ s'.hwOverlayActive := by
  unfold installAppInStateA at h
  cases hi : installIntoDomain s.domainA req with
  | none => simp [hi] at h
  | some d' =>
    simp [hi] at h
    subst h
    exact ⟨rfl, rfl⟩

def dexDivInt (a b : BitVec 32) : DivOutcome :=
  if b == 0#32 then DivOutcome.throwExc excArithmetic
  else if a == int32MinBits && b == int32NegOneBits then DivOutcome.ok int32MinBits
  else DivOutcome.ok (BitVec.sdiv a b)

def dexRemInt (a b : BitVec 32) : DivOutcome :=
  if b == 0#32 then DivOutcome.throwExc excArithmetic
  else if a == int32MinBits && b == int32NegOneBits then DivOutcome.ok 0#32
  else DivOutcome.ok (BitVec.srem a b)

def dexDivLong (a b : BitVec 64) : Div64Outcome :=
  if b == 0#64 then Div64Outcome.throwExc excArithmetic
  else if a == int64MinBits && b == int64NegOneBits then Div64Outcome.ok int64MinBits
  else Div64Outcome.ok (BitVec.sdiv a b)

def dexRemLong (a b : BitVec 64) : Div64Outcome :=
  if b == 0#64 then Div64Outcome.throwExc excArithmetic
  else if a == int64MinBits && b == int64NegOneBits then Div64Outcome.ok 0#64
  else Div64Outcome.ok (BitVec.srem a b)

theorem dexDivInt_by_zero_throws_arith (a : BitVec 32) :
    dexDivInt a 0#32 = DivOutcome.throwExc excArithmetic := by
  simp [dexDivInt]

theorem dexDivInt_throws_iff_zero (a b : BitVec 32) :
    dexDivInt a b = DivOutcome.throwExc excArithmetic ↔ b = 0#32 := by
  unfold dexDivInt
  by_cases hb : b = 0#32
  · simp [hb]
  · by_cases hover : a = int32MinBits ∧ b = int32NegOneBits
    · simp [hover]
    · simp [hb, hover]

theorem dexRemInt_throws_iff_zero (a b : BitVec 32) :
    dexRemInt a b = DivOutcome.throwExc excArithmetic ↔ b = 0#32 := by
  unfold dexRemInt
  by_cases hb : b = 0#32
  · simp [hb]
  · by_cases hover : a = int32MinBits ∧ b = int32NegOneBits
    · simp [hover]
    · simp [hb, hover]

theorem dexDivInt_intMin_negOne :
    dexDivInt int32MinBits int32NegOneBits = DivOutcome.ok int32MinBits := by
  decide

theorem dexRemInt_by_zero_throws_arith (a : BitVec 32) :
    dexRemInt a 0#32 = DivOutcome.throwExc excArithmetic := by
  simp [dexRemInt]

theorem dexRemInt_intMin_negOne :
    dexRemInt int32MinBits int32NegOneBits = DivOutcome.ok 0#32 := by
  decide

theorem dexDivLong_by_zero_throws_arith (a : BitVec 64) :
    dexDivLong a 0#64 = Div64Outcome.throwExc excArithmetic := by
  simp [dexDivLong]

theorem dexDivLong_intMin_negOne :
    dexDivLong int64MinBits int64NegOneBits = Div64Outcome.ok int64MinBits := by
  decide

theorem dexRemLong_intMin_negOne :
    dexRemLong int64MinBits int64NegOneBits = Div64Outcome.ok 0#64 := by
  decide

def handleValid (h : ObjHandle) (slot : HeapSlot) : Bool :=
  slot.occupied && h.epoch == slot.epoch && h.mteTag == slot.mteTag && h.mteTag != 0

def minorGcStep (st : CardGcState) : CardGcState :=
  let markedByCard := st.young.marked || (st.oldRefActive && st.oldCardDirty)
  if st.young.occupied && markedByCard then
    { st with
      young := { st.young with marked := false }
      oldCardDirty := false }
  else
    let nextEpoch := if st.young.epoch < maxGen then st.young.epoch + 1 else st.young.epoch
    let nextTag := if st.young.epoch < maxGen then nextMteTag st.young.mteTag else 0
    { st with
      young :=
        { epoch := nextEpoch
          mteTag := nextTag
          occupied := false
          marked := false
          isOldGen := false }
      oldCardDirty := false }

def domainHandleValid (h : ObjHandle) (d : DomainRecord) : Bool :=
  h.epoch == d.heapSlotEpoch && h.mteTag == d.heapMteTag && h.mteTag != 0

def reclaimDomainSlot (d : DomainRecord) : Option DomainRecord :=
  if d.heapSlotEpoch < maxGen then
    some { d with
      heapSlotEpoch := d.heapSlotEpoch + 1
      heapMteTag := nextMteTag d.heapMteTag }
  else
    none

theorem minorGc_live_handle_survives_dirty_card (h : ObjHandle) (st : CardGcState)
    (href : st.oldRefActive = true) (hdirty : st.oldCardDirty = true)
    (hvalid : handleValid h st.young = true) :
    handleValid h (minorGcStep st).young = true := by
  unfold handleValid at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hvalid
  obtain ⟨⟨⟨hocc, hep⟩, htag⟩, hnz⟩ := hvalid
  simp [minorGcStep, href, hdirty, hocc, handleValid, hep, ← htag, hnz]

theorem minorGc_clears_dirty_card (st : CardGcState) :
    (minorGcStep st).oldCardDirty = false := by
  unfold minorGcStep
  dsimp only
  split <;> rfl

theorem minorGc_reclaims_unreferenced_invalidates_stale (h : ObjHandle) (st : CardGcState)
    (href : st.oldRefActive = false) (hmark : st.young.marked = false) :
    handleValid h (minorGcStep st).young = false := by
  simp [minorGcStep, href, hmark, handleValid]

theorem minorGc_missing_card_dirty_reclaims (h : ObjHandle) (st : CardGcState)
    (href : st.oldRefActive = true) (hdirty : st.oldCardDirty = false)
    (hmark : st.young.marked = false) :
    handleValid h (minorGcStep st).young = false := by
  simp [minorGcStep, href, hdirty, hmark, handleValid]

theorem reclaimDomainSlot_rejects_maxGen (d : DomainRecord) (hmax : d.heapSlotEpoch ≥ maxGen) :
    reclaimDomainSlot d = none := by
  unfold reclaimDomainSlot
  have hn : ¬ d.heapSlotEpoch < maxGen := by omega
  simp [hn]

theorem reclaimDomainSlot_rejects_stale_handle (h : ObjHandle) (d d' : DomainRecord)
    (hrec : reclaimDomainSlot d = some d')
    (hvalid : domainHandleValid h d = true)
    (htagLo : 1 ≤ d.heapMteTag) (htagHi : d.heapMteTag ≤ maxMteTag) :
    domainHandleValid h d' = false ∧ d'.heapMteTag ≠ h.mteTag ∧ d'.heapSlotEpoch ≤ maxGen := by
  unfold reclaimDomainSlot at hrec
  split at hrec
  · rename_i hlt
    simp only [Option.some.injEq] at hrec
    subst hrec
    unfold domainHandleValid at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hvalid
    obtain ⟨⟨hep, htag⟩, _⟩ := hvalid
    have hneEp : h.epoch ≠ d.heapSlotEpoch + 1 := by omega
    have hneTag : nextMteTag d.heapMteTag ≠ h.mteTag := by
      rw [htag]
      exact nextMteTag_ne_self d.heapMteTag htagLo htagHi
    refine ⟨?_, hneTag, by dsimp only; omega⟩
    unfold domainHandleValid
    simp [hneEp]
  · simp at hrec

def grantCameraLeaseA (s : FullStackState) : Option FullStackState :=
  if s.domainA.foreground && s.domainA.surfaceZ < zSplitDivider then
    some (syncHud { s with domainA := { s.domainA with cameraLeaseActive := true } })
  else none

def grantMicLeaseA (s : FullStackState) : Option FullStackState :=
  if s.domainA.foreground && s.domainA.surfaceZ < zSplitDivider then
    some (syncHud { s with domainA := { s.domainA with micLeaseActive := true } })
  else none

def grantCameraLeaseB (s : FullStackState) : Option FullStackState :=
  if s.domainB.foreground && s.domainB.surfaceZ < zSplitDivider then
    some (syncHud { s with domainB := { s.domainB with cameraLeaseActive := true } })
  else none

def grantMicLeaseB (s : FullStackState) : Option FullStackState :=
  if s.domainB.foreground && s.domainB.surfaceZ < zSplitDivider then
    some (syncHud { s with domainB := { s.domainB with micLeaseActive := true } })
  else none

def leaveForegroundA (s : FullStackState) : FullStackState :=
  syncHud { s with domainA :=
    { s.domainA with
      foreground := false
      cameraLeaseActive := false
      micLeaseActive := false } }

def leaveForegroundB (s : FullStackState) : FullStackState :=
  syncHud { s with domainB :=
    { s.domainB with
      foreground := false
      cameraLeaseActive := false
      micLeaseActive := false } }

def setHwOverlay (s : FullStackState) (active : Bool) : FullStackState :=
  syncHud { s with hwOverlayActive := active }

theorem computeHudZ_ge_zSystemHud (hw : Bool) : computeHudZ hw ≥ zSystemHud := by
  cases hw <;> decide

theorem grantCameraLeaseA_rejects_background (s : FullStackState)
    (hbg : s.domainA.foreground = false) :
    grantCameraLeaseA s = none := by
  simp [grantCameraLeaseA, hbg]

theorem grantCameraLeaseA_rejects_elevated_z (s : FullStackState)
    (hz : s.domainA.surfaceZ ≥ zSplitDivider) :
    grantCameraLeaseA s = none := by
  unfold grantCameraLeaseA
  have hn : ¬ s.domainA.surfaceZ < zSplitDivider := by omega
  simp [hn]

theorem grantMicLeaseA_rejects_background (s : FullStackState)
    (hbg : s.domainA.foreground = false) :
    grantMicLeaseA s = none := by
  simp [grantMicLeaseA, hbg]

theorem grantMicLeaseA_rejects_elevated_z (s : FullStackState)
    (hz : s.domainA.surfaceZ ≥ zSplitDivider) :
    grantMicLeaseA s = none := by
  unfold grantMicLeaseA
  have hn : ¬ s.domainA.surfaceZ < zSplitDivider := by omega
  simp [hn]

theorem grantCameraLeaseA_activates_hud_and_z (s s' : FullStackState)
    (h : grantCameraLeaseA s = some s') :
    s'.domainA.cameraLeaseActive = true ∧
    s'.domainA.surfaceZ < zSystemHud ∧
    s'.hudPrivacyVisible = true ∧
    s'.hudZ ≥ zSystemHud ∧
    (s'.hwOverlayActive = true → s'.hudZ = zHardwareOverlay) := by
  unfold grantCameraLeaseA at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.some.injEq] at h
    subst h
    have hzOrd := zOrder_strict
    refine ⟨rfl, by dsimp only [syncHud]; omega, ?_, computeHudZ_ge_zSystemHud s.hwOverlayActive, ?_⟩
    · simp [syncHud, computeHudPrivacy, anyLease]
    · intro hhw
      have hhw' : s.hwOverlayActive = true := hhw
      simp [syncHud, computeHudZ, hhw']
  · simp at h

theorem grantMicLeaseA_activates_hud_and_z (s s' : FullStackState)
    (h : grantMicLeaseA s = some s') :
    s'.domainA.micLeaseActive = true ∧
    s'.domainA.surfaceZ < zSystemHud ∧
    s'.hudPrivacyVisible = true ∧
    s'.hudZ ≥ zSystemHud ∧
    (s'.hwOverlayActive = true → s'.hudZ = zHardwareOverlay) := by
  unfold grantMicLeaseA at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.some.injEq] at h
    subst h
    have hzOrd := zOrder_strict
    refine ⟨rfl, by dsimp only [syncHud]; omega, ?_, computeHudZ_ge_zSystemHud s.hwOverlayActive, ?_⟩
    · simp [syncHud, computeHudPrivacy, anyLease]
    · intro hhw
      have hhw' : s.hwOverlayActive = true := hhw
      simp [syncHud, computeHudZ, hhw']
  · simp at h

theorem grantCameraLeaseB_preserves_domainA (s s' : FullStackState)
    (h : grantCameraLeaseB s = some s') :
    s'.domainA = s.domainA ∧ s'.hudPrivacyVisible = true := by
  unfold grantCameraLeaseB at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨rfl, ?_⟩
    simp [syncHud, computeHudPrivacy, anyLease]
  · simp at h

theorem leaveForegroundA_revokes_leases_and_syncs_hud (s : FullStackState) :
    (leaveForegroundA s).domainA.foreground = false ∧
    (leaveForegroundA s).domainA.cameraLeaseActive = false ∧
    (leaveForegroundA s).domainA.micLeaseActive = false ∧
    (leaveForegroundA s).hudPrivacyVisible = anyLease s.domainB ∧
    (leaveForegroundA s).hudZ ≥ zSystemHud := by
  refine ⟨rfl, rfl, rfl, ?_, computeHudZ_ge_zSystemHud s.hwOverlayActive⟩
  simp [leaveForegroundA, syncHud, computeHudPrivacy, anyLease]

theorem leaveForegroundA_clears_hud_when_B_idle (s : FullStackState)
    (hidle : anyLease s.domainB = false) :
    (leaveForegroundA s).hudPrivacyVisible = false := by
  have h := (leaveForegroundA_revokes_leases_and_syncs_hud s).2.2.2.1
  rw [h, hidle]

theorem setHwOverlay_true_sets_1100 (s : FullStackState) :
    (setHwOverlay s true).hudZ = zHardwareOverlay := by
  simp [setHwOverlay, syncHud, computeHudZ]

theorem appSurface_below_hud (d : DomainRecord) (hw : Bool)
    (h : d.surfaceZ < zSystemHud) :
    d.surfaceZ < computeHudZ hw := by
  have hz := computeHudZ_ge_zSystemHud hw
  omega

def superblockValid (sb : Superblock) : Bool :=
  sb.flushed && sb.checksumValid

def selectActiveSuperblock (a b : Superblock) : Option Superblock :=
  let va := superblockValid a
  let vb := superblockValid b
  if va && vb then
    if b.seq > a.seq then some b
    else if a.seq > b.seq then some a
    else if a.committedAppADataGen == b.committedAppADataGen &&
        a.committedAppBDataGen == b.committedAppBDataGen then some a
    else none
  else if va then some a
  else if vb then some b
  else none

def recoverFromCrash (s : FullStackState) : Option FullStackState :=
  match selectActiveSuperblock s.superblockA s.superblockB with
  | none => none
  | some sb =>
    some { s with
      superblockA := sb
      superblockB := sb
      domainA := { s.domainA with dataDirGen := sb.committedAppADataGen }
      domainB := { s.domainB with dataDirGen := sb.committedAppBDataGen } }

def simulateTornSuperblockB (s : FullStackState) (flushedBeforeTear : Bool) : FullStackState :=
  { s with superblockB :=
    { seq := s.superblockA.seq + 1
      flushed := flushedBeforeTear
      checksumValid := false
      committedAppADataGen := s.superblockA.committedAppADataGen + 999
      committedAppBDataGen := s.superblockA.committedAppBDataGen + 999 } }

theorem selectActiveSuperblock_torn_B_recovers_A (a b : Superblock)
    (ha : superblockValid a = true) (hb : superblockValid b = false) :
    selectActiveSuperblock a b = some a := by
  simp [selectActiveSuperblock, ha, hb]

theorem selectActiveSuperblock_torn_A_recovers_B (a b : Superblock)
    (ha : superblockValid a = false) (hb : superblockValid b = true) :
    selectActiveSuperblock a b = some b := by
  simp [selectActiveSuperblock, ha, hb]

theorem recover_after_torn_B_preserves_and_heals (s s' : FullStackState) (flushedBeforeTear : Bool)
    (ha : superblockValid s.superblockA = true)
    (h : recoverFromCrash (simulateTornSuperblockB s flushedBeforeTear) = some s') :
    s'.domainA.dataDirGen = s.superblockA.committedAppADataGen ∧
    s'.domainB.dataDirGen = s.superblockA.committedAppBDataGen ∧
    superblockValid s'.superblockA = true ∧
    superblockValid s'.superblockB = true := by
  unfold recoverFromCrash simulateTornSuperblockB at h
  have hb : superblockValid
      { seq := s.superblockA.seq + 1
        flushed := flushedBeforeTear
        checksumValid := false
        committedAppADataGen := s.superblockA.committedAppADataGen + 999
        committedAppBDataGen := s.superblockA.committedAppBDataGen + 999 } = false := by
    simp [superblockValid]
  rw [selectActiveSuperblock_torn_B_recovers_A s.superblockA _ ha hb] at h
  simp at h
  subst h
  exact ⟨rfl, rfl, ha, ha⟩

theorem selectActiveSuperblock_picks_newer_when_both_valid (a b : Superblock)
    (ha : superblockValid a = true) (hb : superblockValid b = true)
    (hseq : b.seq > a.seq) :
    selectActiveSuperblock a b = some b := by
  simp [selectActiveSuperblock, ha, hb, hseq]

theorem selectActiveSuperblock_rejects_conflicting_equal_seq (a b : Superblock)
    (ha : superblockValid a = true) (hb : superblockValid b = true)
    (heq : a.seq = b.seq)
    (hdiff : a.committedAppADataGen ≠ b.committedAppADataGen ∨
      a.committedAppBDataGen ≠ b.committedAppBDataGen) :
    selectActiveSuperblock a b = none := by
  unfold selectActiveSuperblock
  simp only [ha, hb, heq, Bool.and_self, ↓reduceIte, gt_iff_lt, Nat.lt_irrefl]
  cases hdiff with
  | inl hd => simp [hd]
  | inr hd => simp [hd]

def allTlsFlagsOk (f : TlsHandshakeFlags) : Bool :=
  f.serverHelloDone && f.encryptedExtsDone && f.certValid && f.certVerifyValid && f.finishedValid

def inTcpWindow (seq rcvNxt rcvWnd : Nat) : Bool :=
  decide ((seq + tcpMod32 - rcvNxt % tcpMod32) % tcpMod32 < rcvWnd)

def processRstOnDomain (d : DomainRecord) (seg : TcpSegment) : DomainRecord :=
  if !seg.isRst then
    d
  else if seg.segSeq % tcpMod32 == d.tcpRcvNxt % tcpMod32 then
    { d with tlsState := 0, tlsAuthOk := false, tcpRcvNxt := 0, challengeAckSent := false }
  else if inTcpWindow seg.segSeq d.tcpRcvNxt d.tcpRcvWnd then
    { d with challengeAckSent := true }
  else
    d

def advanceTlsToConnected (d : DomainRecord) (flags : TlsHandshakeFlags) : Option DomainRecord :=
  if d.tlsState < tlsStateConnected && d.tcpRcvNxt > 0 && allTlsFlagsOk flags then
    some { d with tlsState := tlsStateConnected, tlsAuthOk := true }
  else none

def canSendAppData (d : DomainRecord) : Bool :=
  d.tlsAuthOk && d.tlsState == tlsStateConnected

def sendAppData (d : DomainRecord) (payloadLen : Nat) : Option Nat :=
  if canSendAppData d then some payloadLen else none

theorem rfc5961_out_of_window_rst_silently_dropped (d : DomainRecord) (seg : TcpSegment)
    (hne : seg.segSeq % tcpMod32 ≠ d.tcpRcvNxt % tcpMod32)
    (hoow : inTcpWindow seg.segSeq d.tcpRcvNxt d.tcpRcvWnd = false) :
    processRstOnDomain d seg = d := by
  unfold processRstOnDomain
  cases seg.isRst <;> simp [hne, hoow]

theorem rfc5961_in_window_non_exact_rst_sends_challenge_ack (d : DomainRecord) (seg : TcpSegment)
    (hrst : seg.isRst = true)
    (hne : seg.segSeq % tcpMod32 ≠ d.tcpRcvNxt % tcpMod32)
    (hin : inTcpWindow seg.segSeq d.tcpRcvNxt d.tcpRcvWnd = true) :
    (processRstOnDomain d seg).challengeAckSent = true ∧
    (processRstOnDomain d seg).tlsState = d.tlsState ∧
    (processRstOnDomain d seg).tcpRcvNxt = d.tcpRcvNxt := by
  simp [processRstOnDomain, hrst, hne, hin]

theorem rfc5961_exact_rst_resets_flow (d : DomainRecord) (seg : TcpSegment)
    (hrst : seg.isRst = true) (heq : seg.segSeq % tcpMod32 = d.tcpRcvNxt % tcpMod32) :
    (processRstOnDomain d seg).tlsState = 0 ∧
    (processRstOnDomain d seg).tlsAuthOk = false ∧
    (processRstOnDomain d seg).challengeAckSent = false := by
  simp [processRstOnDomain, hrst, heq]

theorem tls_rejects_incomplete_flags (d : DomainRecord) (flags : TlsHandshakeFlags)
    (h : allTlsFlagsOk flags = false) :
    advanceTlsToConnected d flags = none := by
  simp [advanceTlsToConnected, h]

theorem tls_rejects_invalid_state (d : DomainRecord) (flags : TlsHandshakeFlags)
    (hs : d.tlsState ≥ tlsStateConnected) :
    advanceTlsToConnected d flags = none := by
  unfold advanceTlsToConnected
  have hn : ¬ d.tlsState < tlsStateConnected := by omega
  simp [hn]

theorem tls_rejects_disconnected_tcp (d : DomainRecord) (flags : TlsHandshakeFlags)
    (htcp : d.tcpRcvNxt = 0) :
    advanceTlsToConnected d flags = none := by
  simp [advanceTlsToConnected, htcp]

theorem tls_appData_iff_connected_and_flags (d : DomainRecord) :
    canSendAppData d = true ↔ d.tlsAuthOk = true ∧ d.tlsState = tlsStateConnected := by
  simp [canSendAppData, Bool.and_eq_true, beq_iff_eq]

theorem tls_blocks_appData_before_connected (d : DomainRecord) (n : Nat)
    (h : d.tlsState ≠ tlsStateConnected) :
    sendAppData d n = none := by
  simp [sendAppData, canSendAppData, h]

theorem tls_blocks_appData_without_flags (d : DomainRecord) (n : Nat)
    (h : d.tlsAuthOk = false) :
    sendAppData d n = none := by
  simp [sendAppData, canSendAppData, h]

def crashDomainACostUs (s : FullStackState) : Nat :=
  crashTeardownBaseUs + s.domainA.navDepth * crashTeardownPerDepthUs

def crashDomainA (s : FullStackState) : FullStackState :=
  let nextEpoch := if s.domainA.heapSlotEpoch < maxGen then s.domainA.heapSlotEpoch + 1 else s.domainA.heapSlotEpoch
  let nextTag := if s.domainA.heapSlotEpoch < maxGen then nextMteTag s.domainA.heapMteTag else 0
  syncHud { s with
    domainA :=
      { s.domainA with
        foreground := false
        cameraLeaseActive := false
        micLeaseActive := false
        surfaceZ := 0
        navDepth := 0
        heapSlotEpoch := nextEpoch
        heapMteTag := nextTag
        tlsState := 0
        tlsAuthOk := false
        tcpRcvNxt := 0
        challengeAckSent := false }
    frameTimeUs := crashDomainACostUs s }

def crashDomainB (s : FullStackState) : FullStackState :=
  let nextEpoch := if s.domainB.heapSlotEpoch < maxGen then s.domainB.heapSlotEpoch + 1 else s.domainB.heapSlotEpoch
  let nextTag := if s.domainB.heapSlotEpoch < maxGen then nextMteTag s.domainB.heapMteTag else 0
  syncHud { s with
    domainB :=
      { s.domainB with
        foreground := false
        cameraLeaseActive := false
        micLeaseActive := false
        surfaceZ := 0
        navDepth := 0
        heapSlotEpoch := nextEpoch
        heapMteTag := nextTag
        tlsState := 0
        tlsAuthOk := false
        tcpRcvNxt := 0
        challengeAckSent := false }
    frameTimeUs := crashTeardownBaseUs + s.domainB.navDepth * crashTeardownPerDepthUs }

def emergencyWipeDomainA (s : FullStackState) : FullStackState :=
  syncHud { s with
    lockState := lockStateEmergencyWiped
    domainA :=
      { s.domainA with
        foreground := false
        cameraLeaseActive := false
        micLeaseActive := false
        surfaceZ := 0
        navDepth := 0
        keyWordZeroed := true
        keySlotGen := if s.domainA.keySlotGen < maxGen then s.domainA.keySlotGen + 1 else s.domainA.keySlotGen
        dataDirGen := if s.domainA.dataDirGen < maxGen then s.domainA.dataDirGen + 1 else s.domainA.dataDirGen
        permEpoch := if s.domainA.permEpoch < maxGen then s.domainA.permEpoch + 1 else s.domainA.permEpoch
        heapSlotEpoch := if s.domainA.heapSlotEpoch < maxGen then s.domainA.heapSlotEpoch + 1 else s.domainA.heapSlotEpoch
        heapMteTag := if s.domainA.heapSlotEpoch < maxGen then nextMteTag s.domainA.heapMteTag else 0
        tlsState := 0
        tlsAuthOk := false
        tcpRcvNxt := 0
        challengeAckSent := false } }

theorem crashDomainA_preserves_domainB_full (s : FullStackState) :
    (crashDomainA s).domainB = s.domainB := by
  rfl

theorem crashDomainB_preserves_domainA_full (s : FullStackState) :
    (crashDomainB s).domainA = s.domainA := by
  rfl

theorem crashDomainA_preserves_domainB_fields (s : FullStackState) :
    (crashDomainA s).domainB.surfaceZ = s.domainB.surfaceZ ∧
    (crashDomainA s).domainB.navDepth = s.domainB.navDepth ∧
    (crashDomainA s).domainB.dataDirGen = s.domainB.dataDirGen ∧
    (crashDomainA s).domainB.keySlotGen = s.domainB.keySlotGen ∧
    (crashDomainA s).domainB.permEpoch = s.domainB.permEpoch ∧
    (crashDomainA s).domainB.tlsState = s.domainB.tlsState ∧
    (crashDomainA s).domainB.tcpRcvNxt = s.domainB.tcpRcvNxt := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crashDomainA_clears_domainA_surfaces_and_leases (s : FullStackState) :
    (crashDomainA s).domainA.surfaceZ = 0 ∧
    (crashDomainA s).domainA.cameraLeaseActive = false ∧
    (crashDomainA s).domainA.micLeaseActive = false ∧
    (crashDomainA s).domainA.foreground = false ∧
    (crashDomainA s).domainA.tlsState = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem crashDomainA_syncs_hud (s : FullStackState) :
    (crashDomainA s).hudPrivacyVisible = anyLease s.domainB ∧
    (crashDomainA s).hudZ ≥ zSystemHud := by
  refine ⟨?_, computeHudZ_ge_zSystemHud s.hwOverlayActive⟩
  simp [crashDomainA, syncHud, computeHudPrivacy, anyLease]

theorem crashDomainA_within_120hz_budget (s : FullStackState)
    (hd : s.domainA.navDepth ≤ maxWidgetDepth) :
    (crashDomainA s).frameTimeUs ≤ budget120HzUs := by
  unfold crashDomainA syncHud crashDomainACostUs crashTeardownBaseUs crashTeardownPerDepthUs maxWidgetDepth budget120HzUs at *
  dsimp only
  omega

theorem crashDomainA_epoch_bounded (s : FullStackState) (h : s.domainA.heapSlotEpoch ≤ maxGen) :
    (crashDomainA s).domainA.heapSlotEpoch ≤ maxGen := by
  unfold crashDomainA syncHud
  dsimp only
  split <;> omega

theorem dexTrapInDomainA_preserves_domainB (s : FullStackState) (a : BitVec 32) :
    dexDivInt a 0#32 = DivOutcome.throwExc excArithmetic ∧
    (crashDomainA s).domainB = s.domainB := by
  exact ⟨dexDivInt_by_zero_throws_arith a, rfl⟩

theorem emergencyWipeDomainA_zeros_and_preserves_B (s : FullStackState) :
    (emergencyWipeDomainA s).lockState = lockStateEmergencyWiped ∧
    (emergencyWipeDomainA s).domainA.keyWordZeroed = true ∧
    (emergencyWipeDomainA s).domainA.surfaceZ = 0 ∧
    (emergencyWipeDomainA s).domainA.navDepth = 0 ∧
    (emergencyWipeDomainA s).domainA.tcpRcvNxt = 0 ∧
    (emergencyWipeDomainA s).domainB = s.domainB := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def witnessAppA : DomainRecord :=
  { appId := 101
    signerHash := 0xAAAA
    versionCode := 1
    dataDirGen := 1
    permEpoch := 1
    foreground := true
    cameraLeaseActive := true
    micLeaseActive := false
    heapSlotEpoch := 10
    heapMteTag := 5
    surfaceZ := 200
    navDepth := 3
    keySlotGen := 1
    keyWordZeroed := false
    tlsState := tlsStateConnected
    tlsAuthOk := true
    tcpRcvNxt := 5000 }

def witnessAppB : DomainRecord :=
  { appId := 202
    signerHash := 0xBBBB
    versionCode := 4
    dataDirGen := 7
    permEpoch := 3
    foreground := false
    cameraLeaseActive := false
    micLeaseActive := false
    heapSlotEpoch := 20
    heapMteTag := 9
    surfaceZ := 150
    navDepth := 2
    keySlotGen := 5
    keyWordZeroed := false
    tlsState := tlsStateConnected
    tlsAuthOk := true
    tcpRcvNxt := 1000 }

def witnessState : FullStackState :=
  { domainA := witnessAppA
    domainB := witnessAppB
    superblockA := { seq := 12, checksumValid := true, flushed := true, committedAppADataGen := 1, committedAppBDataGen := 7 }
    superblockB := { seq := 13, checksumValid := false, flushed := false, committedAppADataGen := 1000, committedAppBDataGen := 1006 }
    hwOverlayActive := false
    hudPrivacyVisible := true
    hudZ := zSystemHud
    frameTimeUs := 3200
    lockState := 0 }

theorem witnessState_wellFormed : WellFormedFullStackState witnessState := by
  unfold WellFormedFullStackState WellFormedDomain witnessState witnessAppA witnessAppB
    computeHudPrivacy anyLease computeHudZ zSplitDivider zSystemHud maxMteTag maxGen
  decide

theorem witness_crossSignerAttack_blocked :
    installAppInStateA witnessState
      { appId := 101, signerHash := 0xCCCC, versionCode := 2, sigValid := true, isLocal := true, cleanData := false } = none := by
  decide

theorem witness_crossSignerCleanData_rotates :
    ∃ s', installAppInStateA witnessState
      { appId := 101, signerHash := 0xCCCC, versionCode := 2, sigValid := true, isLocal := true, cleanData := true } = some s' ∧
      s'.domainA.dataDirGen = 2 ∧
      s'.domainA.keySlotGen = 2 ∧
      s'.domainA.permEpoch = 2 ∧
      s'.domainA.heapSlotEpoch = 11 ∧
      s'.domainA.heapMteTag = 6 ∧
      s'.domainA.cameraLeaseActive = false ∧
      s'.hudPrivacyVisible = false ∧
      s'.domainB = witnessAppB := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem witness_dexDiv_intMin_and_zero :
    dexDivInt int32MinBits int32NegOneBits = DivOutcome.ok int32MinBits ∧
    dexDivInt 42#32 0#32 = DivOutcome.throwExc excArithmetic ∧
    dexRemInt int32MinBits int32NegOneBits = DivOutcome.ok 0#32 ∧
    dexDivLong int64MinBits int64NegOneBits = Div64Outcome.ok int64MinBits := by
  decide

theorem witness_gc_live_vs_stale :
    let h : ObjHandle := { slot := 3, epoch := 10, mteTag := 5 }
    let liveSt : CardGcState :=
      { young := { epoch := 10, mteTag := 5, occupied := true, marked := false, isOldGen := false }
        oldCardDirty := true
        oldRefActive := true }
    let staleSt : CardGcState :=
      { young := { epoch := 10, mteTag := 5, occupied := true, marked := false, isOldGen := false }
        oldCardDirty := false
        oldRefActive := false }
    handleValid h (minorGcStep liveSt).young = true ∧
    (minorGcStep liveSt).oldCardDirty = false ∧
    handleValid h (minorGcStep staleSt).young = false := by
  decide

theorem witness_cameraLease_hud_lifecycle :
    ∃ sCam,
      let sIdle : FullStackState := leaveForegroundA witnessState
      let sFg : FullStackState := { sIdle with domainA := { sIdle.domainA with foreground := true } }
      grantCameraLeaseA sFg = some sCam ∧
      sIdle.hudPrivacyVisible = false ∧
      sCam.hudPrivacyVisible = true ∧
      sCam.hudZ = zSystemHud ∧
      (setHwOverlay sCam true).hudZ = zHardwareOverlay ∧
      (leaveForegroundA sCam).hudPrivacyVisible = false := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem witness_tornSuperblockB_recovers_and_heals :
    ∃ s', recoverFromCrash (simulateTornSuperblockB witnessState true) = some s' ∧
      s'.domainA.dataDirGen = 1 ∧
      s'.domainB.dataDirGen = 7 ∧
      s'.domainB.dataDirGen ≠ 1006 ∧
      superblockValid s'.superblockB = true := by
  refine ⟨_, rfl, rfl, rfl, by decide, by decide⟩

theorem witness_rfc5961_and_tlsGate :
    let oowRst : TcpSegment := { segSeq := 999, isRst := true }
    let inWinRst : TcpSegment := { segSeq := 1010, isRst := true }
    let incompleteFlags : TlsHandshakeFlags :=
      { serverHelloDone := true, encryptedExtsDone := true, certValid := true, certVerifyValid := true, finishedValid := false }
    let completeFlags : TlsHandshakeFlags :=
      { serverHelloDone := true, encryptedExtsDone := true, certValid := true, certVerifyValid := true, finishedValid := true }
    processRstOnDomain witnessAppB oowRst = witnessAppB ∧
    (processRstOnDomain witnessAppB inWinRst).challengeAckSent = true ∧
    advanceTlsToConnected { witnessAppB with tlsState := 0, tlsAuthOk := false } incompleteFlags = none ∧
    advanceTlsToConnected { witnessAppB with tlsState := 99, tlsAuthOk := false } completeFlags = none ∧
    sendAppData { witnessAppB with tlsState := 5, tlsAuthOk := true } 64 = none := by
  decide

theorem witness_crashA_isolates_B_within_budget :
    let sAfter := crashDomainA witnessState
    sAfter.domainA.surfaceZ = 0 ∧
    sAfter.domainA.cameraLeaseActive = false ∧
    sAfter.domainA.heapMteTag = 6 ∧
    sAfter.hudPrivacyVisible = false ∧
    sAfter.domainB = witnessAppB ∧
    sAfter.frameTimeUs ≤ budget120HzUs := by
  decide

end BraceUiTest
