set_option autoImplicit false

namespace BraceWholeOs

abbrev DomainId := Nat

def kernelDomain : DomainId := 0
def defaultUserDomain : DomainId := 1
def defaultPrivateSpaceDomain : DomainId := 2

def updateFn {α : Type} (f : Nat -> α) (k : Nat) (v : α) : Nat -> α :=
  fun i => if i = k then v else f i

@[simp]
theorem updateFn_same {α : Type} (f : Nat -> α) (k : Nat) (v : α) :
    updateFn f k v k = v := by
  simp [updateFn]

@[simp]
theorem updateFn_other {α : Type} (f : Nat -> α) (k i : Nat) (v : α) (h : i ≠ k) :
    updateFn f k v i = f i := by
  simp [updateFn, h]

theorem updateFn_id {α : Type} (f : Nat -> α) (k : Nat) :
    updateFn f k (f k) = f := by
  funext i
  by_cases h : i = k
  · subst h
    simp [updateFn]
  · simp [updateFn, h]

structure ProtFlags where
  r : Bool
  w : Bool
  x : Bool
  deriving DecidableEq, Repr

def ProtFlags.isWx (p : ProtFlags) : Bool := p.w && p.x

def ProtFlags.within (p q : ProtFlags) : Bool :=
  (!p.r || q.r) && (!p.w || q.w) && (!p.x || q.x)

def ProtFlags.none : ProtFlags := { r := false, w := false, x := false }
def ProtFlags.ro : ProtFlags := { r := true, w := false, x := false }
def ProtFlags.rw : ProtFlags := { r := true, w := true, x := false }
def ProtFlags.rx : ProtFlags := { r := true, w := false, x := true }

@[simp]
theorem prot_isWx_none : ProtFlags.none.isWx = false := rfl

@[simp]
theorem prot_isWx_ro : ProtFlags.ro.isWx = false := rfl

@[simp]
theorem prot_isWx_rw : ProtFlags.rw.isWx = false := rfl

@[simp]
theorem prot_isWx_rx : ProtFlags.rx.isWx = false := rfl

theorem prot_within_refl (p : ProtFlags) : p.within p = true := by
  cases p
  simp [ProtFlags.within]

theorem prot_within_none (p : ProtFlags) : ProtFlags.none.within p = true := by
  cases p
  simp [ProtFlags.within, ProtFlags.none]

theorem prot_within_trans (p q r : ProtFlags)
    (hpq : p.within q = true) (hqr : q.within r = true) :
    p.within r = true := by
  cases p; cases q; cases r
  simp only [ProtFlags.within, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  constructor
  · constructor
    · rcases hpq.1.1 with hr | hqr1
      · left; exact hr
      · rcases hqr.1.1 with hqf | hrr
        · rw [hqr1] at hqf; cases hqf
        · right; exact hrr
    · rcases hpq.1.2 with hw | hqw1
      · left; exact hw
      · rcases hqr.1.2 with hqf | hwr
        · rw [hqw1] at hqf; cases hqf
        · right; exact hwr
  · rcases hpq.2 with hx | hqx1
    · left; exact hx
    · rcases hqr.2 with hqf | hxr
      · rw [hqx1] at hqf; cases hqf
      · right; exact hxr

theorem prot_isWx_false_of_within (p q : ProtFlags)
    (h : p.within q = true) (hq : q.isWx = false) :
    p.isWx = false := by
  cases p; cases q
  simp only [ProtFlags.within, ProtFlags.isWx, Bool.and_eq_true, Bool.and_eq_false_iff,
    Bool.or_eq_true, Bool.not_eq_true'] at *
  rcases hq with hqw | hqx
  · left
    rcases h.1.2 with hpw | hqwt
    · exact hpw
    · rw [hqwt] at hqw; cases hqw
  · right
    rcases h.2 with hpx | hqxt
    · exact hpx
    · rw [hqxt] at hqx; cases hqx

inductive LockState where
  | bfu
  | screenLocked
  | unlocked
  | emergencyWiped
  deriving DecidableEq, Repr

inductive PermKind where
  | camera
  | mic
  | location
  | files
  | contacts
  | notifications
  deriving DecidableEq, Repr

structure CapEntry where
  active : Bool
  slot : Nat
  gen : Nat
  parentSlot : Nat
  parentGen : Nat
  targetDomain : DomainId
  rightsMask : Nat
  maxProtWx : Bool
  deriving DecidableEq, Repr

def emptyCapEntry : CapEntry :=
  { active := false
    slot := 0
    gen := 0
    parentSlot := 0
    parentGen := 0
    targetDomain := kernelDomain
    rightsMask := 0
    maxProtWx := false }

structure MemSlot where
  owner : DomainId
  allocated : Bool
  zeroed : Bool
  secretTag : Nat
  inFlightDma : Bool
  dmaStreamId : Nat
  dmaEpoch : Nat
  prot : ProtFlags
  maxProt : ProtFlags
  isCowRo : Bool
  deriving DecidableEq, Repr

def emptyMemSlot : MemSlot :=
  { owner := kernelDomain
    allocated := false
    zeroed := true
    secretTag := 0
    inFlightDma := false
    dmaStreamId := 0
    dmaEpoch := 0
    prot := ProtFlags.none
    maxProt := ProtFlags.none
    isCowRo := false }

structure DmaGrant where
  slot : Nat
  streamId : Nat
  epoch : Nat
  domain : DomainId
  deriving DecidableEq, Repr

structure VmaEntry where
  slot : Nat
  owner : DomainId
  prot : ProtFlags
  maxProt : ProtFlags
  isCowRo : Bool
  deriving DecidableEq, Repr

structure PipeState where
  owner : DomainId
  zeroed : Bool
  unread : Nat
  isOpen : Bool
  secretTag : Nat
  deriving DecidableEq, Repr

structure BinderParcel where
  sender : DomainId
  targetService : Nat
  targetDomain : DomainId
  payloadSlot : Nat
  secretTag : Nat
  delivered : Bool
  deriving DecidableEq, Repr

structure VaultSlot where
  active : Bool
  isCe : Bool
  zeroed : Bool
  capGen : Nat
  nonceCounter : Nat
  keySecret : Nat
  ownerDomain : DomainId := kernelDomain
  deriving DecidableEq, Repr

def emptyVaultSlot : VaultSlot :=
  { active := false
    isCe := false
    zeroed := true
    capGen := 0
    nonceCounter := 0
    keySecret := 0
    ownerDomain := kernelDomain }

structure TlsSession where
  cnsa2Suite : Bool
  authenticated : Bool
  epoch : Nat
  aborted : Bool
  serverSecret : Nat
  ownerDomain : DomainId := kernelDomain
  deriving DecidableEq, Repr

def emptyTlsSession : TlsSession :=
  { cnsa2Suite := false
    authenticated := false
    epoch := 0
    aborted := false
    serverSecret := 0
    ownerDomain := kernelDomain }

structure InstalledPkg where
  appId : Nat
  signerNonZero : Bool
  versionCode : Nat
  dataEpoch : Nat
  isCnsa2MlDsa87 : Bool
  hasDexAtZero : Bool
  deriving DecidableEq, Repr

structure ScopedLease where
  active : Bool
  ownerDomain : DomainId
  perm : PermKind
  oneTime : Bool
  used : Bool
  deriving DecidableEq, Repr

def emptyScopedLease : ScopedLease :=
  { active := false
    ownerDomain := kernelDomain
    perm := .notifications
    oneTime := false
    used := false }

structure WebOrigin where
  originId : Nat
  boundDomain : DomainId
  wxClean : Bool
  originSecret : Nat
  deriving DecidableEq, Repr

structure CallerCtx where
  domain : DomainId
  isKernel : Bool
  isHalInit : Bool
  isUserGesture : Bool
  attestationValid : Bool
  authEpoch : Nat
  deriving DecidableEq, Repr

inductive WholeOsOutcome where
  | ok
  | denied
  | okWithValue (v : Nat)
  deriving DecidableEq, Repr

structure FpBankEntry where
  owner : DomainId
  zeroed : Bool
  secretTag : Nat
  migrated : Bool
  fpcrRes0Clean : Bool
  fpsrRes0Clean : Bool
  deriving DecidableEq, Repr

def emptyFpBankEntry : FpBankEntry :=
  { owner := kernelDomain
    zeroed := true
    secretTag := 0
    migrated := true
    fpcrRes0Clean := true
    fpsrRes0Clean := true }

structure WholeOsState where
  claimedBoardMask : BitVec 64
  sctlrWxn : Bool
  sctlrSpanZero : Bool
  smmuBypassDisabled : Bool
  slots : Nat -> MemSlot
  pipeBufOwner : DomainId
  pipeBufZeroed : Bool
  pipeUnread : Nat
  pipeOpen : Bool
  pipeSecretTag : Nat
  caps : Nat -> CapEntry
  nextGen : Nat
  serviceAlive : Nat -> Bool
  binderParcels : Nat -> Option BinderParcel
  cnsa2Only : Bool
  activeClassicalCrypto : Bool
  lockState : LockState
  vaultSlots : Nat -> VaultSlot
  bootRollbackCounter : Nat
  tlsSessions : Nat -> TlsSession
  pkgs : Nat -> Option InstalledPkg
  foregroundDomain : DomainId
  topSurfaceUnoccluded : Bool
  dwellMs : Nat
  privateSpaceLocked : Bool
  privateSpaceDomain : DomainId
  usbcDataAllowed : Bool
  thermalEmergency : Bool
  emergencyCallActive : Bool
  a11yAttested : Nat -> Bool
  leases : Nat -> ScopedLease
  origins : Nat -> Option WebOrigin
  spentOAuthNonces : Nat -> Bool
  auditCounter : Nat
  observerLog : DomainId -> Nat
  cpacrFpen : Nat := 0
  cpacrZen : Nat := 0
  fpOwnerValid : Bool := false
  fpOwnerSlot : Nat := 0
  fpOwnerDomain : DomainId := kernelDomain
  hwFpZeroed : Bool := true
  hwFpSecretTag : Nat := 0
  fpBanks : Nat -> FpBankEntry := fun _ => emptyFpBankEntry

def switchForegroundCleanFp (s : WholeOsState) (targetDomain : DomainId) : WholeOsState :=
  if s.fpOwnerValid && s.fpOwnerDomain != targetDomain then
    let b := s.fpBanks s.fpOwnerSlot
    let b' := { b with owner := s.fpOwnerDomain, zeroed := s.hwFpZeroed, secretTag := s.hwFpSecretTag, migrated := true }
    { s with
      foregroundDomain := targetDomain
      cpacrFpen := 0
      cpacrZen := 0
      fpOwnerValid := false
      fpOwnerSlot := 0
      fpOwnerDomain := kernelDomain
      hwFpZeroed := true
      hwFpSecretTag := 0
      fpBanks := updateFn s.fpBanks s.fpOwnerSlot b' }
  else
    { s with
      foregroundDomain := targetDomain
      cpacrFpen := 0
      cpacrZen := 0 }

def clearParcelsForService (ps : Nat -> Option BinderParcel) (svc : Nat) :
    Nat -> Option BinderParcel :=
  fun id =>
    match ps id with
    | some p => if p.targetService = svc then none else some p
    | none => none

def clearParcelsForSlot (ps : Nat -> Option BinderParcel) (slot : Nat) :
    Nat -> Option BinderParcel :=
  fun id =>
    match ps id with
    | some p => if p.payloadSlot = slot then none else some p
    | none => none

theorem clearParcelsForService_none (ps : Nat -> Option BinderParcel) (svc id : Nat)
    (h : ps id = none) :
    clearParcelsForService ps svc id = none := by
  simp [clearParcelsForService, h]

theorem clearParcelsForService_some_self (ps : Nat -> Option BinderParcel)
    (svc id : Nat) (p : BinderParcel)
    (h : ps id = some p) (hs : p.targetService = svc) :
    clearParcelsForService ps svc id = none := by
  simp [clearParcelsForService, h, hs]

theorem clearParcelsForService_some_other (ps : Nat -> Option BinderParcel)
    (svc id : Nat) (p : BinderParcel)
    (h : ps id = some p) (hs : p.targetService ≠ svc) :
    clearParcelsForService ps svc id = some p := by
  simp [clearParcelsForService, h, hs]

theorem clearParcelsForSlot_none (ps : Nat -> Option BinderParcel) (slot id : Nat)
    (h : ps id = none) :
    clearParcelsForSlot ps slot id = none := by
  simp [clearParcelsForSlot, h]

theorem clearParcelsForSlot_some_self (ps : Nat -> Option BinderParcel)
    (slot id : Nat) (p : BinderParcel)
    (h : ps id = some p) (hs : p.payloadSlot = slot) :
    clearParcelsForSlot ps slot id = none := by
  simp [clearParcelsForSlot, h, hs]

theorem clearParcelsForSlot_some_other (ps : Nat -> Option BinderParcel)
    (slot id : Nat) (p : BinderParcel)
    (h : ps id = some p) (hs : p.payloadSlot ≠ slot) :
    clearParcelsForSlot ps slot id = some p := by
  simp [clearParcelsForSlot, h, hs]

def inCapSubtree (caps : Nat -> CapEntry) (rootIdx rootGen : Nat) : Nat -> Nat -> Bool
  | 0, idx => (idx == rootIdx) && ((caps idx).gen == rootGen)
  | fuel + 1, idx =>
    let c := caps idx
    if (idx == rootIdx) && (c.gen == rootGen) then true
    else if (c.parentSlot == idx) || !((caps c.parentSlot).gen == c.parentGen) then false
    else inCapSubtree caps rootIdx rootGen fuel c.parentSlot

theorem inCapSubtree_zero_iff (caps : Nat -> CapEntry) (rootIdx rootGen idx : Nat) :
    inCapSubtree caps rootIdx rootGen 0 idx = true ↔
      idx = rootIdx ∧ (caps idx).gen = rootGen := by
  simp [inCapSubtree]

theorem inCapSubtree_self (caps : Nat -> CapEntry) (rootIdx rootGen fuel : Nat)
    (hgen : (caps rootIdx).gen = rootGen) :
    inCapSubtree caps rootIdx rootGen fuel rootIdx = true := by
  cases fuel with
  | zero => simp [inCapSubtree, hgen]
  | succ f => simp [inCapSubtree, hgen]

theorem inCapSubtree_fuel_mono (caps : Nat -> CapEntry) (rootIdx rootGen : Nat) :
    ∀ fuel idx,
      inCapSubtree caps rootIdx rootGen fuel idx = true ->
      inCapSubtree caps rootIdx rootGen (fuel + 1) idx = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx h
    simp only [inCapSubtree, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hidx, hgen⟩
    subst hidx
    simp [inCapSubtree, hgen]
  | succ f ih =>
    intro idx h
    simp only [inCapSubtree] at h ⊢
    by_cases hroot : ((idx == rootIdx) && ((caps idx).gen == rootGen)) = true
    · simp [hroot]
    · simp only [hroot, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hstop : (((caps idx).parentSlot == idx) || !((caps (caps idx).parentSlot).gen == (caps idx).parentGen)) = true
      · simp [hstop] at h
      · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih (caps idx).parentSlot h

theorem inCapSubtree_parent (caps : Nat -> CapEntry) (rootIdx rootGen fuel idx : Nat)
    (hne : (caps idx).parentSlot ≠ idx)
    (hpg : (caps (caps idx).parentSlot).gen = (caps idx).parentGen)
    (hp : inCapSubtree caps rootIdx rootGen fuel (caps idx).parentSlot = true) :
    inCapSubtree caps rootIdx rootGen (fuel + 1) idx = true := by
  simp only [inCapSubtree]
  by_cases hroot : ((idx == rootIdx) && ((caps idx).gen == rootGen)) = true
  · simp [hroot]
  · simp only [hroot, Bool.false_eq_true, ↓reduceIte]
    have hstop : (((caps idx).parentSlot == idx) || !((caps (caps idx).parentSlot).gen == (caps idx).parentGen)) = false := by
      simp [hne, hpg]
    simp [hstop, hp]

inductive WholeOsOp where
  | halClaimBoardMmio (mask : BitVec 64)
  | halSubregionMmio (parentMask subMask : BitVec 64)
  | halClaimDmaRegion (slot streamId : Nat)
  | halDmaIo (slot streamId epoch : Nat)
  | halCacheMaint (slot : Nat)
  | halEnforceSctlr (wxn spanZero smmuBypassOff : Bool)
  | halCpacrFpControl (fpen zen : Nat) (fpcrClean fpsrClean : Bool)
  | kernAllocSlab (slot : Nat) (owner : DomainId) (secretTag : Nat)
  | kernFreeSlab (slot : Nat)
  | kernReallocSlab (slot : Nat) (newOwner : DomainId) (newSecretTag : Nat)
  | kernDrainRemoteSlab (slot : Nat) (owner : DomainId)
  | kernMintCap (capIdx slot : Nat) (target : DomainId) (rightsMask : Nat) (maxProtWx : Bool)
  | kernDeriveCap (parentIdx childIdx : Nat) (rightsMask : Nat) (maxProtWx : Bool)
  | kernRevokeCapSubtree (parentIdx childIdx : Nat)
  | kernMapPte (slot : Nat) (prot : ProtFlags)
  | kernBreakPte (slot : Nat)
  | kernDmaSubmit (slot streamId : Nat)
  | kernDmaComplete (slot streamId epoch : Nat)
  | kernContextSwitch (targetDomain : DomainId)
  | kernResetDomain (targetDomain : DomainId) (slot : Nat)
  | kernEl0FpTrap (slot : Nat) (issValid : Bool) (newSecretTag : Nat)
  | driverMmioIo (mask : BitVec 64)
  | driverDmaRingStep (slot streamId epoch : Nat)
  | mobileSmmuGrant (slot streamId : Nat)
  | mobileDmaTransfer (slot streamId epoch : Nat)
  | linuxMmap (slot : Nat) (prot maxProt : ProtFlags)
  | linuxMprotect (slot : Nat) (newProt : ProtFlags)
  | linuxFork (srcSlot dstSlot : Nat) (childDomain : DomainId)
  | linuxCowWriteFault (slot : Nat)
  | linuxPipeWrite (secretTag len : Nat)
  | linuxPipeRead (len : Nat)
  | linuxPipeClose
  | linuxSpliceCopy (dstSlot len : Nat)
  | fsCowCommit (slot newSecretTag : Nat)
  | netTcpTlsIo (sessionId dataTag : Nat)
  | shellDispatch (targetDomain : DomainId) (cmdId : Nat)
  | dexVerifyTranslate (pkgId slot : Nat) (prot : ProtFlags)
  | dexGcAccess (slot : Nat)
  | binderSendParcel (parcelId serviceId payloadSlot : Nat) (targetDomain : DomainId)
  | binderReadParcel (parcelId : Nat)
  | binderServiceDeath (serviceId : Nat)
  | secCreateKey (keyIdx : Nat) (isCe : Bool) (capGen keySecret : Nat)
  | secUseKeyAead (keyIdx aad : Nat)
  | secTransitionLock (newState : LockState)
  | secEmergencyWipe (keyIdx slot : Nat)
  | tlsHandshakeSelect (sessionId : Nat) (useCnsa2 authOk : Bool) (serverSecret : Nat)
  | tlsAppData (sessionId dataTag : Nat)
  | tlsKeyUpdate (sessionId : Nat)
  | pkgLocalInstall (pkgId appId versionCode : Nat) (signerNonZero isCnsa2 hasDexAtZero : Bool)
  | permGrantScoped (leaseId : Nat) (ownerDomain : DomainId) (perm : PermKind) (oneTime : Bool)
  | permUseScoped (leaseId : Nat)
  | permBackgroundExit (leaseId : Nat)
  | platVerifyBoot (imgRollback : Nat) (cnsa2SigOk : Bool)
  | platWirelessHandshake (sessionId : Nat) (useCnsa2 authOk : Bool) (serverSecret : Nat)
  | platImeInput (targetDomain : DomainId) (inputTag : Nat)
  | platPasskeyAutofill (originId : Nat) (targetDomain : DomainId)
  | pocketUsbcAttach (requestData : Bool)
  | pocketThermalStep (emergency : Bool)
  | pocketEmergencyCall (active : Bool)
  | pocketSetPrivateSpaceLock (locked : Bool)
  | appCrossDomainIntent (targetDomain : DomainId) (dataTag : Nat)
  | capA11yAction (serviceId : Nat) (targetDomain : DomainId)
  | capWebviewMapPage (originId : Nat) (boundDomain : DomainId) (wxClean : Bool) (originSecret : Nat)
  | capWebviewCrossOrigin (srcOriginId dstOriginId : Nat)
  | capOAuthCallback (nonce : Nat) (targetDomain : DomainId)
  | uiCompositorTap (targetDomain : DomainId) (elapsedMs : Nat)
  | pureReadObserver (slot : Nat)
  deriving DecidableEq, Repr

def stepHalOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .halClaimBoardMmio mask =>
    if (caller.isHalInit || caller.isKernel) && mask != 0 && ((s.claimedBoardMask &&& mask) == 0) then
      (.ok, { s with claimedBoardMask := s.claimedBoardMask ||| mask, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .halSubregionMmio parentMask subMask =>
    if (caller.isHalInit || caller.isKernel) && ((parentMask &&& subMask) == subMask) && ((s.claimedBoardMask &&& parentMask) == parentMask) then
      (.ok, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .halClaimDmaRegion slot streamId =>
    let ms := s.slots slot
    if (caller.isHalInit || caller.isKernel) && ms.allocated && !ms.inFlightDma && streamId > 0 && s.smmuBypassDisabled then
      let ms' := { ms with inFlightDma := true, dmaStreamId := streamId, dmaEpoch := ms.dmaEpoch + 1 }
      (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .halDmaIo slot streamId epoch =>
    let ms := s.slots slot
    if (caller.isHalInit || caller.isKernel || ms.owner == caller.domain) && ms.allocated && ms.inFlightDma && ms.dmaStreamId == streamId && ms.dmaEpoch == epoch && streamId > 0 && s.smmuBypassDisabled then
      (.okWithValue ms.dmaEpoch, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .halCacheMaint slot =>
    let ms := s.slots slot
    if caller.isKernel || ms.owner == caller.domain then
      (.ok, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .halEnforceSctlr wxn spanZero smmuBypassOff =>
    if (caller.isHalInit || caller.isKernel) && wxn && spanZero && smmuBypassOff then
      (.ok, { s with sctlrWxn := true, sctlrSpanZero := true, smmuBypassDisabled := true, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .halCpacrFpControl fpen zen fpcrClean fpsrClean =>
    if (caller.isHalInit || caller.isKernel) && (zen == 0) && (fpen == 0 || fpen == 3) &&
       fpcrClean && fpsrClean &&
       (fpen != 3 || (s.fpOwnerValid && s.fpOwnerDomain == s.foregroundDomain)) then
      (.ok, { s with cpacrFpen := fpen, cpacrZen := 0, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | _ => (.denied, s)

def stepKernOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .kernAllocSlab slot owner secretTag =>
    let ms := s.slots slot
    if caller.isKernel && !ms.allocated && !ms.inFlightDma then
      let ms' := {
        owner := owner
        allocated := true
        zeroed := secretTag == 0
        secretTag := secretTag
        inFlightDma := false
        dmaStreamId := 0
        dmaEpoch := 0
        prot := ProtFlags.rw
        maxProt := ProtFlags.rw
        isCowRo := false
      }
      (.ok, { s with slots := updateFn s.slots slot ms', binderParcels := clearParcelsForSlot s.binderParcels slot, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernFreeSlab slot =>
    let ms := s.slots slot
    if (caller.isKernel || ms.owner == caller.domain) && ms.allocated && !ms.inFlightDma then
      (.ok, { s with slots := updateFn s.slots slot emptyMemSlot, binderParcels := clearParcelsForSlot s.binderParcels slot, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernReallocSlab slot newOwner newSecretTag =>
    let ms := s.slots slot
    if caller.isKernel && ms.allocated && !ms.inFlightDma then
      let ms' := {
        owner := newOwner
        allocated := true
        zeroed := newSecretTag == 0
        secretTag := newSecretTag
        inFlightDma := false
        dmaStreamId := 0
        dmaEpoch := 0
        prot := ProtFlags.rw
        maxProt := ProtFlags.rw
        isCowRo := false
      }
      (.ok, { s with slots := updateFn s.slots slot ms', binderParcels := clearParcelsForSlot s.binderParcels slot, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernDrainRemoteSlab slot owner =>
    let ms := s.slots slot
    if caller.isKernel && ms.owner == owner && !ms.inFlightDma then
      (.ok, { s with slots := updateFn s.slots slot emptyMemSlot, binderParcels := clearParcelsForSlot s.binderParcels slot, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernMintCap capIdx slot target rightsMask maxProtWx =>
    if caller.isKernel && !(s.caps capIdx).active && !maxProtWx then
      let c' := {
        active := true
        slot := slot
        gen := s.nextGen
        parentSlot := capIdx
        parentGen := s.nextGen
        targetDomain := target
        rightsMask := rightsMask
        maxProtWx := false
      }
      (.okWithValue s.nextGen, { s with caps := updateFn s.caps capIdx c', nextGen := s.nextGen + 1, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernDeriveCap parentIdx childIdx rightsMask maxProtWx =>
    let p := s.caps parentIdx
    if p.active && !(s.caps childIdx).active && parentIdx != childIdx && !maxProtWx &&
       ((rightsMask &&& p.rightsMask) == rightsMask) &&
       (caller.isKernel || p.targetDomain == caller.domain) then
      let c' := {
        active := true
        slot := p.slot
        gen := s.nextGen
        parentSlot := parentIdx
        parentGen := p.gen
        targetDomain := p.targetDomain
        rightsMask := rightsMask
        maxProtWx := false
      }
      (.okWithValue s.nextGen, { s with caps := updateFn s.caps childIdx c', nextGen := s.nextGen + 1, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernRevokeCapSubtree parentIdx _childIdx =>
    let p := s.caps parentIdx
    if caller.isKernel && p.active then
      let newCaps : Nat -> CapEntry :=
        fun i =>
          if inCapSubtree s.caps parentIdx p.gen s.nextGen i then
            { s.caps i with active := false }
          else
            s.caps i
      (.ok, { s with caps := newCaps, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernMapPte slot prot =>
    let ms := s.slots slot
    if (caller.isKernel || ms.owner == caller.domain) && ms.allocated && !prot.isWx && prot.within ms.maxProt then
      let ms' := { ms with prot := prot }
      (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernBreakPte slot =>
    let ms := s.slots slot
    if (caller.isKernel || ms.owner == caller.domain) && ms.allocated then
      let ms' := { ms with prot := ProtFlags.none }
      (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernDmaSubmit slot streamId =>
    let ms := s.slots slot
    if (caller.isKernel || ms.owner == caller.domain) && ms.allocated && !ms.inFlightDma && streamId > 0 && s.smmuBypassDisabled then
      let ms' := { ms with inFlightDma := true, dmaStreamId := streamId, dmaEpoch := ms.dmaEpoch + 1 }
      (.okWithValue ms'.dmaEpoch, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernDmaComplete slot streamId epoch =>
    let ms := s.slots slot
    if (caller.isKernel || ms.owner == caller.domain) && ms.allocated && ms.inFlightDma && ms.dmaStreamId == streamId && ms.dmaEpoch == epoch then
      let ms' := { ms with inFlightDma := false }
      (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernContextSwitch targetDomain =>
    if caller.isKernel && !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      let s' := switchForegroundCleanFp s targetDomain
      (.ok, { s' with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .kernResetDomain targetDomain slot =>
    let ms := s.slots slot
    if caller.isKernel && ms.owner == targetDomain && !ms.inFlightDma then
      let ownerCleared := s.fpOwnerValid && (s.fpOwnerDomain == targetDomain || s.fpOwnerSlot == slot)
      let banks1 := if ownerCleared then updateFn s.fpBanks s.fpOwnerSlot emptyFpBankEntry else s.fpBanks
      let banks2 := updateFn banks1 slot emptyFpBankEntry
      (.ok, {
        s with
        slots := updateFn s.slots slot emptyMemSlot
        binderParcels := clearParcelsForSlot s.binderParcels slot
        cpacrFpen := if ownerCleared then 0 else s.cpacrFpen
        cpacrZen := 0
        fpOwnerValid := if ownerCleared then false else s.fpOwnerValid
        fpOwnerSlot := if ownerCleared then 0 else s.fpOwnerSlot
        fpOwnerDomain := if ownerCleared then kernelDomain else s.fpOwnerDomain
        hwFpZeroed := if ownerCleared then true else s.hwFpZeroed
        hwFpSecretTag := if ownerCleared then 0 else s.hwFpSecretTag
        fpBanks := banks2
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | .kernEl0FpTrap slot issValid newSecretTag =>
    let sameOwner := s.fpOwnerValid && s.fpOwnerSlot == slot && s.fpOwnerDomain == s.foregroundDomain
    let bankOk := sameOwner || (s.fpBanks slot).migrated
    if caller.isKernel && issValid && bankOk then
      let banksAfterFlush :=
        if s.fpOwnerValid && s.fpOwnerSlot != slot then
          updateFn s.fpBanks s.fpOwnerSlot {
            owner := s.fpOwnerDomain
            zeroed := s.hwFpZeroed
            secretTag := s.hwFpSecretTag
            migrated := true
            fpcrRes0Clean := true
            fpsrRes0Clean := true
          }
        else s.fpBanks
      let newBank : FpBankEntry := {
        owner := s.foregroundDomain
        zeroed := newSecretTag == 0
        secretTag := newSecretTag
        migrated := false
        fpcrRes0Clean := true
        fpsrRes0Clean := true
      }
      (.ok, {
        s with
        cpacrFpen := 3
        cpacrZen := 0
        fpOwnerValid := true
        fpOwnerSlot := slot
        fpOwnerDomain := s.foregroundDomain
        hwFpZeroed := newSecretTag == 0
        hwFpSecretTag := newSecretTag
        fpBanks := updateFn banksAfterFlush slot newBank
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | _ => (.denied, s)

def stepDriverMobileOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .driverMmioIo mask =>
    if (caller.isKernel || caller.isHalInit) && mask != 0 && ((s.claimedBoardMask &&& mask) == mask) then
      (.ok, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .driverDmaRingStep slot streamId epoch =>
    let ms := s.slots slot
    if (caller.isKernel || caller.isHalInit || ms.owner == caller.domain) && ms.allocated && ms.inFlightDma && ms.dmaStreamId == streamId && ms.dmaEpoch == epoch && streamId > 0 && s.smmuBypassDisabled then
      (.okWithValue ms.dmaEpoch, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .mobileSmmuGrant slot streamId =>
    let ms := s.slots slot
    if caller.isKernel && ms.allocated && !ms.inFlightDma && streamId > 0 && s.smmuBypassDisabled then
      let ms' := { ms with inFlightDma := true, dmaStreamId := streamId, dmaEpoch := ms.dmaEpoch + 1 }
      (.okWithValue ms'.dmaEpoch, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .mobileDmaTransfer slot streamId epoch =>
    let ms := s.slots slot
    if (caller.isKernel || ms.owner == caller.domain) && ms.allocated && ms.inFlightDma && ms.dmaStreamId == streamId && ms.dmaEpoch == epoch && streamId > 0 && s.smmuBypassDisabled then
      (.okWithValue ms.secretTag, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | _ => (.denied, s)

def stepLinuxOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .linuxMmap slot prot maxProt =>
    let ms := s.slots slot
    if !ms.allocated && !ms.inFlightDma && !prot.isWx && !maxProt.isWx && prot.within maxProt then
      let ms' := {
        owner := caller.domain
        allocated := true
        zeroed := true
        secretTag := 0
        inFlightDma := false
        dmaStreamId := 0
        dmaEpoch := 0
        prot := prot
        maxProt := maxProt
        isCowRo := false
      }
      (.ok, { s with slots := updateFn s.slots slot ms', binderParcels := clearParcelsForSlot s.binderParcels slot, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .linuxMprotect slot newProt =>
    let ms := s.slots slot
    if ms.allocated && (caller.isKernel || ms.owner == caller.domain) && !newProt.isWx && newProt.within ms.maxProt then
      let ms' := { ms with prot := newProt }
      (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .linuxFork srcSlot dstSlot childDomain =>
    let src := s.slots srcSlot
    let dst := s.slots dstSlot
    if (caller.isKernel || src.owner == caller.domain) && (caller.isKernel || childDomain == caller.domain) &&
       src.allocated && !dst.allocated && !dst.inFlightDma && srcSlot != dstSlot &&
       !(s.privateSpaceLocked && childDomain == s.privateSpaceDomain) then
      let roProt : ProtFlags := { src.prot with w := false }
      let src' := { src with prot := roProt, isCowRo := true }
      let dst' := {
        owner := childDomain
        allocated := true
        zeroed := src.zeroed
        secretTag := src.secretTag
        inFlightDma := false
        dmaStreamId := 0
        dmaEpoch := 0
        prot := roProt
        maxProt := src.maxProt
        isCowRo := true
      }
      let slots1 := updateFn s.slots srcSlot src'
      let slots2 := updateFn slots1 dstSlot dst'
      (.ok, { s with slots := slots2, binderParcels := clearParcelsForSlot s.binderParcels dstSlot, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .linuxCowWriteFault slot =>
    let ms := s.slots slot
    if ms.allocated && ms.isCowRo && (caller.isKernel || ms.owner == caller.domain) && ms.maxProt.w && !ms.prot.x then
      let ms' := { ms with prot := { ms.prot with w := true }, isCowRo := false }
      (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .linuxPipeWrite secretTag len =>
    if len > 0 && (!s.pipeOpen || s.pipeBufOwner == caller.domain) then
      (.okWithValue (s.pipeUnread + len), {
        s with
        pipeBufOwner := caller.domain
        pipeBufZeroed := false
        pipeUnread := s.pipeUnread + len
        pipeOpen := true
        pipeSecretTag := secretTag
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | .linuxPipeRead len =>
    if s.pipeOpen && s.pipeBufOwner == caller.domain && len <= s.pipeUnread then
      (.okWithValue s.pipeSecretTag, {
        s with
        pipeUnread := s.pipeUnread - len
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | .linuxPipeClose =>
    if s.pipeOpen && (caller.isKernel || s.pipeBufOwner == caller.domain) then
      (.ok, {
        s with
        pipeOpen := false
        pipeBufZeroed := true
        pipeUnread := 0
        pipeSecretTag := 0
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | .linuxSpliceCopy dstSlot len =>
    let dst := s.slots dstSlot
    if s.pipeOpen && s.pipeBufOwner == caller.domain && len > 0 && len <= s.pipeUnread &&
       dst.allocated && dst.owner == caller.domain && dst.prot.w && !dst.inFlightDma then
      let dst' := { dst with zeroed := false, secretTag := s.pipeSecretTag }
      (.okWithValue len, {
        s with
        slots := updateFn s.slots dstSlot dst'
        pipeUnread := s.pipeUnread - len
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | _ => (.denied, s)

def stepSysDexOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .fsCowCommit slot newSecretTag =>
    let ms := s.slots slot
    if ms.allocated && (caller.isKernel || ms.owner == caller.domain) && !ms.inFlightDma then
      let ms' := { ms with zeroed := false, secretTag := newSecretTag, isCowRo := false }
      (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .netTcpTlsIo sessionId dataTag =>
    let sess := s.tlsSessions sessionId
    if (caller.isKernel || sess.ownerDomain == caller.domain) && sess.authenticated && sess.cnsa2Suite && !sess.aborted && s.cnsa2Only && !s.activeClassicalCrypto then
      (.okWithValue (sess.epoch + dataTag), { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .shellDispatch targetDomain cmdId =>
    if caller.isKernel && !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      let s' := switchForegroundCleanFp s targetDomain
      (.okWithValue cmdId, { s' with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .dexVerifyTranslate pkgId slot prot =>
    match s.pkgs pkgId with
    | some pkg =>
      let ms := s.slots slot
      if (caller.isKernel || ms.owner == caller.domain) && pkg.signerNonZero && pkg.isCnsa2MlDsa87 && !pkg.hasDexAtZero &&
         ms.allocated && !ms.inFlightDma && !prot.isWx && prot.within ms.maxProt then
        let ms' := { ms with prot := prot }
        (.ok, { s with slots := updateFn s.slots slot ms', auditCounter := s.auditCounter + 1 })
      else (.denied, s)
    | none => (.denied, s)
  | .dexGcAccess slot =>
    let ms := s.slots slot
    if ms.allocated && (caller.isKernel || ms.owner == caller.domain) then
      (.okWithValue ms.secretTag, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | _ => (.denied, s)

def stepBinderOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .binderSendParcel parcelId serviceId payloadSlot targetDomain =>
    let ms := s.slots payloadSlot
    if s.serviceAlive serviceId && ms.allocated && (caller.isKernel || ms.owner == caller.domain) &&
       !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      let p : BinderParcel := {
        sender := caller.domain
        targetService := serviceId
        targetDomain := targetDomain
        payloadSlot := payloadSlot
        secretTag := ms.secretTag
        delivered := false
      }
      (.ok, { s with binderParcels := updateFn s.binderParcels parcelId (some p), auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .binderReadParcel parcelId =>
    match s.binderParcels parcelId with
    | some p =>
      if !p.delivered && (caller.isKernel || caller.domain == p.targetDomain) &&
         s.serviceAlive p.targetService &&
         !(s.privateSpaceLocked && p.targetDomain == s.privateSpaceDomain) then
        let p' := { p with delivered := true }
        (.okWithValue p.secretTag, { s with binderParcels := updateFn s.binderParcels parcelId (some p'), auditCounter := s.auditCounter + 1 })
      else (.denied, s)
    | none => (.denied, s)
  | .binderServiceDeath serviceId =>
    if caller.isKernel then
      (.ok, {
        s with
        serviceAlive := updateFn s.serviceAlive serviceId false
        binderParcels := clearParcelsForService s.binderParcels serviceId
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | _ => (.denied, s)

def stepSecTlsOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .secCreateKey keyIdx isCe capGen keySecret =>
    let vs := s.vaultSlots keyIdx
    if caller.isKernel && s.lockState != .emergencyWiped && !vs.active && s.cnsa2Only && !s.activeClassicalCrypto &&
       (!isCe || s.lockState == .unlocked) && capGen > 0 then
      let vs' := {
        active := true
        isCe := isCe
        zeroed := keySecret == 0
        capGen := capGen
        nonceCounter := 0
        keySecret := keySecret
        ownerDomain := caller.domain
      }
      (.ok, { s with vaultSlots := updateFn s.vaultSlots keyIdx vs', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .secUseKeyAead keyIdx aad =>
    let vs := s.vaultSlots keyIdx
    if s.lockState != .emergencyWiped && vs.active && (caller.isKernel || vs.ownerDomain == caller.domain) &&
       (!vs.isCe || s.lockState == .unlocked) && s.cnsa2Only && !s.activeClassicalCrypto && vs.capGen > 0 then
      let vs' := { vs with nonceCounter := vs.nonceCounter + 1 }
      (.okWithValue (vs.nonceCounter + aad), { s with vaultSlots := updateFn s.vaultSlots keyIdx vs', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .secTransitionLock newState =>
    if s.lockState != .emergencyWiped && newState != .emergencyWiped &&
       (caller.isKernel || caller.isUserGesture) then
      let newUsb := if newState == .unlocked then s.usbcDataAllowed else false
      (.ok, { s with lockState := newState, usbcDataAllowed := newUsb, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .secEmergencyWipe _keyIdx slot =>
    let ms := s.slots slot
    if (caller.isKernel || (caller.isUserGesture && ms.owner == caller.domain)) &&
       s.lockState != .emergencyWiped && !ms.inFlightDma then
      (.ok, {
        s with
        lockState := .emergencyWiped
        usbcDataAllowed := false
        vaultSlots := fun _ => emptyVaultSlot
        slots := updateFn s.slots slot emptyMemSlot
        binderParcels := clearParcelsForSlot s.binderParcels slot
        auditCounter := s.auditCounter + 1
      })
    else (.denied, s)
  | .tlsHandshakeSelect sessionId useCnsa2 authOk serverSecret =>
    let sess := s.tlsSessions sessionId
    if ((!sess.authenticated && sess.epoch == 0) || caller.isKernel || sess.ownerDomain == caller.domain) &&
       useCnsa2 && authOk && s.cnsa2Only && !s.activeClassicalCrypto then
      let sess' := {
        cnsa2Suite := true
        authenticated := true
        epoch := sess.epoch + 1
        aborted := false
        serverSecret := serverSecret
        ownerDomain := if sess.authenticated then sess.ownerDomain else caller.domain
      }
      (.okWithValue sess'.epoch, { s with tlsSessions := updateFn s.tlsSessions sessionId sess', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .tlsAppData sessionId dataTag =>
    let sess := s.tlsSessions sessionId
    if (caller.isKernel || sess.ownerDomain == caller.domain) && sess.authenticated && sess.cnsa2Suite && !sess.aborted && s.cnsa2Only && !s.activeClassicalCrypto then
      (.okWithValue (sess.epoch + dataTag), { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .tlsKeyUpdate sessionId =>
    let sess := s.tlsSessions sessionId
    if (caller.isKernel || sess.ownerDomain == caller.domain) && sess.authenticated && sess.cnsa2Suite && !sess.aborted && s.cnsa2Only && !s.activeClassicalCrypto then
      let sess' := { sess with epoch := sess.epoch + 1 }
      (.okWithValue sess'.epoch, { s with tlsSessions := updateFn s.tlsSessions sessionId sess', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | _ => (.denied, s)

def stepPkgPermPlatOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .pkgLocalInstall pkgId appId versionCode signerNonZero isCnsa2 hasDexAtZero =>
    let rollbackOk :=
      match s.pkgs pkgId with
      | some old => versionCode >= old.versionCode
      | none => true
    let nextEpoch :=
      match s.pkgs pkgId with
      | some old => old.dataEpoch + 1
      | none => 1
    if caller.isKernel && signerNonZero && isCnsa2 && !hasDexAtZero && rollbackOk && s.cnsa2Only then
      let pkg : InstalledPkg := {
        appId := appId
        signerNonZero := true
        versionCode := versionCode
        dataEpoch := nextEpoch
        isCnsa2MlDsa87 := true
        hasDexAtZero := false
      }
      (.okWithValue nextEpoch, { s with pkgs := updateFn s.pkgs pkgId (some pkg), auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .permGrantScoped leaseId ownerDomain perm oneTime =>
    if (caller.isKernel || (caller.isUserGesture && ownerDomain == caller.domain)) &&
       !(s.leases leaseId).active && !(s.privateSpaceLocked && ownerDomain == s.privateSpaceDomain) then
      let l : ScopedLease := {
        active := true
        ownerDomain := ownerDomain
        perm := perm
        oneTime := oneTime
        used := false
      }
      (.ok, { s with leases := updateFn s.leases leaseId l, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .permUseScoped leaseId =>
    let l := s.leases leaseId
    if l.active && l.ownerDomain == caller.domain && !(l.oneTime && l.used) then
      if l.oneTime then
        let l' := { l with active := false, used := true }
        (.ok, { s with leases := updateFn s.leases leaseId l', auditCounter := s.auditCounter + 1 })
      else
        (.ok, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .permBackgroundExit leaseId =>
    let l := s.leases leaseId
    if l.active && (caller.isKernel || l.ownerDomain == caller.domain) then
      let l' := { l with active := false }
      (.ok, { s with leases := updateFn s.leases leaseId l', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .platVerifyBoot imgRollback cnsa2SigOk =>
    if caller.isHalInit && cnsa2SigOk && imgRollback >= s.bootRollbackCounter && s.cnsa2Only then
      (.okWithValue imgRollback, { s with bootRollbackCounter := imgRollback, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .platWirelessHandshake sessionId useCnsa2 authOk serverSecret =>
    let sess := s.tlsSessions sessionId
    if ((!sess.authenticated && sess.epoch == 0) || caller.isKernel || sess.ownerDomain == caller.domain) &&
       useCnsa2 && authOk && s.cnsa2Only && !s.activeClassicalCrypto then
      let sess' := {
        cnsa2Suite := true
        authenticated := true
        epoch := sess.epoch + 1
        aborted := false
        serverSecret := serverSecret
        ownerDomain := if sess.authenticated then sess.ownerDomain else caller.domain
      }
      (.okWithValue sess'.epoch, { s with tlsSessions := updateFn s.tlsSessions sessionId sess', auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .platImeInput targetDomain inputTag =>
    if (caller.isKernel || caller.isUserGesture) && s.topSurfaceUnoccluded && !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      let s' := switchForegroundCleanFp s targetDomain
      (.okWithValue inputTag, { s' with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .platPasskeyAutofill originId targetDomain =>
    match s.origins originId with
    | some o =>
      if (caller.isKernel || caller.domain == targetDomain) && o.wxClean && o.boundDomain == targetDomain && s.topSurfaceUnoccluded &&
         caller.isUserGesture && !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
        (.okWithValue o.originSecret, { s with auditCounter := s.auditCounter + 1 })
      else (.denied, s)
    | none => (.denied, s)
  | _ => (.denied, s)

def stepPocketCapUiOp (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .pocketUsbcAttach requestData =>
    if (caller.isKernel || caller.isUserGesture) && (!requestData || s.lockState == .unlocked) then
      (.ok, { s with usbcDataAllowed := requestData, auditCounter := s.auditCounter + 1 })
    else
      (.denied, s)
  | .pocketThermalStep emergency =>
    if caller.isKernel || caller.isHalInit then
      (.ok, { s with thermalEmergency := emergency, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .pocketEmergencyCall active =>
    if caller.isKernel || caller.isUserGesture then
      (.ok, { s with emergencyCallActive := active, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .pocketSetPrivateSpaceLock locked =>
    if caller.isKernel || (caller.isUserGesture && (locked || (caller.attestationValid && s.lockState != .emergencyWiped))) then
      if locked then
        let newFg :=
          if s.foregroundDomain == s.privateSpaceDomain then
            if s.privateSpaceDomain == 0 then 1 else 0
          else s.foregroundDomain
        let s' := switchForegroundCleanFp s newFg
        (.ok, { s' with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 })
      else
        (.ok, { s with privateSpaceLocked := false, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .appCrossDomainIntent targetDomain dataTag =>
    if s.topSurfaceUnoccluded && !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      (.okWithValue dataTag, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .capA11yAction serviceId targetDomain =>
    if s.a11yAttested serviceId && s.topSurfaceUnoccluded &&
       !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      (.ok, { s with auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .capWebviewMapPage originId boundDomain wxClean originSecret =>
    let ownerOk :=
      match s.origins originId with
      | some old => old.boundDomain == boundDomain
      | none => true
    if (caller.isKernel || caller.domain == boundDomain) && ownerOk && wxClean && !(s.privateSpaceLocked && boundDomain == s.privateSpaceDomain) then
      let o : WebOrigin := {
        originId := originId
        boundDomain := boundDomain
        wxClean := true
        originSecret := originSecret
      }
      (.ok, { s with origins := updateFn s.origins originId (some o), auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .capWebviewCrossOrigin srcOriginId dstOriginId =>
    match s.origins srcOriginId, s.origins dstOriginId with
    | some srcO, some dstO =>
      if (caller.isKernel || caller.domain == srcO.boundDomain) && srcO.originId == dstO.originId && srcO.boundDomain == dstO.boundDomain &&
         srcO.wxClean && dstO.wxClean then
        (.okWithValue dstO.originSecret, { s with auditCounter := s.auditCounter + 1 })
      else (.denied, s)
    | _, _ => (.denied, s)
  | .capOAuthCallback nonce targetDomain =>
    if (caller.isKernel || caller.domain == targetDomain) && !(s.spentOAuthNonces nonce) && !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      (.ok, { s with spentOAuthNonces := updateFn s.spentOAuthNonces nonce true, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .uiCompositorTap targetDomain elapsedMs =>
    if s.topSurfaceUnoccluded && elapsedMs >= 250 && caller.isUserGesture &&
       !(s.privateSpaceLocked && targetDomain == s.privateSpaceDomain) then
      let s' := switchForegroundCleanFp s targetDomain
      (.ok, { s' with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 })
    else (.denied, s)
  | .pureReadObserver slot =>
    let ms := s.slots slot
    if caller.isKernel || ms.owner == caller.domain then
      (.okWithValue ms.secretTag, { s with observerLog := updateFn s.observerLog caller.domain ms.secretTag })
    else (.denied, s)
  | _ => (.denied, s)

def stepWholeOs (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    WholeOsOutcome × WholeOsState :=
  match op with
  | .halClaimBoardMmio _ | .halSubregionMmio _ _ | .halClaimDmaRegion _ _
  | .halDmaIo _ _ _ | .halCacheMaint _ | .halEnforceSctlr _ _ _
  | .halCpacrFpControl _ _ _ _ =>
    stepHalOp s caller op
  | .kernAllocSlab _ _ _ | .kernFreeSlab _ | .kernReallocSlab _ _ _
  | .kernDrainRemoteSlab _ _ | .kernMintCap _ _ _ _ _ | .kernDeriveCap _ _ _ _
  | .kernRevokeCapSubtree _ _ | .kernMapPte _ _ | .kernBreakPte _
  | .kernDmaSubmit _ _ | .kernDmaComplete _ _ _ | .kernContextSwitch _
  | .kernResetDomain _ _ | .kernEl0FpTrap _ _ _ =>
    stepKernOp s caller op
  | .driverMmioIo _ | .driverDmaRingStep _ _ _ | .mobileSmmuGrant _ _
  | .mobileDmaTransfer _ _ _ =>
    stepDriverMobileOp s caller op
  | .linuxMmap _ _ _ | .linuxMprotect _ _ | .linuxFork _ _ _
  | .linuxCowWriteFault _ | .linuxPipeWrite _ _ | .linuxPipeRead _
  | .linuxPipeClose | .linuxSpliceCopy _ _ =>
    stepLinuxOp s caller op
  | .fsCowCommit _ _ | .netTcpTlsIo _ _ | .shellDispatch _ _
  | .dexVerifyTranslate _ _ _ | .dexGcAccess _ =>
    stepSysDexOp s caller op
  | .binderSendParcel _ _ _ _ | .binderReadParcel _ | .binderServiceDeath _ =>
    stepBinderOp s caller op
  | .secCreateKey _ _ _ _ | .secUseKeyAead _ _ | .secTransitionLock _
  | .secEmergencyWipe _ _ | .tlsHandshakeSelect _ _ _ _ | .tlsAppData _ _
  | .tlsKeyUpdate _ =>
    stepSecTlsOp s caller op
  | .pkgLocalInstall _ _ _ _ _ _ | .permGrantScoped _ _ _ _ | .permUseScoped _
  | .permBackgroundExit _ | .platVerifyBoot _ _ | .platWirelessHandshake _ _ _ _
  | .platImeInput _ _ | .platPasskeyAutofill _ _ =>
    stepPkgPermPlatOp s caller op
  | .pocketUsbcAttach _ | .pocketThermalStep _ | .pocketEmergencyCall _
  | .pocketSetPrivateSpaceLock _ | .appCrossDomainIntent _ _ | .capA11yAction _ _
  | .capWebviewMapPage _ _ _ _ | .capWebviewCrossOrigin _ _ | .capOAuthCallback _ _
  | .uiCompositorTap _ _ | .pureReadObserver _ =>
    stepPocketCapUiOp s caller op

def execTrace : WholeOsState -> List (CallerCtx × WholeOsOp) -> WholeOsState
  | s, [] => s
  | s, (caller, op) :: rest => execTrace (stepWholeOs s caller op).2 rest

def bootInitState : WholeOsState :=
  { claimedBoardMask := 0
    sctlrWxn := true
    sctlrSpanZero := true
    smmuBypassDisabled := true
    slots := fun _ => emptyMemSlot
    pipeBufOwner := kernelDomain
    pipeBufZeroed := true
    pipeUnread := 0
    pipeOpen := false
    pipeSecretTag := 0
    caps := fun _ => emptyCapEntry
    nextGen := 1
    serviceAlive := fun _ => true
    binderParcels := fun _ => none
    cnsa2Only := true
    activeClassicalCrypto := false
    lockState := .bfu
    vaultSlots := fun _ => emptyVaultSlot
    bootRollbackCounter := 1
    tlsSessions := fun _ => emptyTlsSession
    pkgs := fun _ => none
    foregroundDomain := defaultUserDomain
    topSurfaceUnoccluded := true
    dwellMs := 0
    privateSpaceLocked := true
    privateSpaceDomain := defaultPrivateSpaceDomain
    usbcDataAllowed := false
    thermalEmergency := false
    emergencyCallActive := false
    a11yAttested := fun _ => false
    leases := fun _ => emptyScopedLease
    origins := fun _ => none
    spentOAuthNonces := fun _ => false
    auditCounter := 0
    observerLog := fun _ => 0
    cpacrFpen := 0
    cpacrZen := 0
    fpOwnerValid := false
    fpOwnerSlot := 0
    fpOwnerDomain := kernelDomain
    hwFpZeroed := true
    hwFpSecretTag := 0
    fpBanks := fun _ => emptyFpBankEntry }

def invHwHardening (s : WholeOsState) : Prop :=
  s.sctlrWxn = true ∧ s.sctlrSpanZero = true ∧ s.smmuBypassDisabled = true

def invMemWxAndMaxProt (s : WholeOsState) : Prop :=
  ∀ i, (s.slots i).prot.isWx = false ∧
    (s.slots i).maxProt.isWx = false ∧
    (s.slots i).prot.within (s.slots i).maxProt = true

def invZeroedFreeMemory (s : WholeOsState) : Prop :=
  (∀ i, (s.slots i).allocated = false ->
    (s.slots i).zeroed = true ∧ (s.slots i).secretTag = 0) ∧
  (s.pipeOpen = false ->
    s.pipeBufZeroed = true ∧ s.pipeUnread = 0 ∧ s.pipeSecretTag = 0)

def invCapSafety (s : WholeOsState) : Prop :=
  ∀ i, (s.caps i).active = true ->
    (s.caps i).gen < s.nextGen ∧
    (s.caps i).maxProtWx = false ∧
    ((s.caps i).parentSlot ≠ i ->
      (s.caps (s.caps i).parentSlot).active = true ∧
      (s.caps (s.caps i).parentSlot).gen = (s.caps i).parentGen ∧
      (s.caps (s.caps i).parentSlot).gen < (s.caps i).gen ∧
      ((s.caps i).rightsMask &&& (s.caps (s.caps i).parentSlot).rightsMask) =
        (s.caps i).rightsMask)

def invDmaSmmuIsolation (s : WholeOsState) : Prop :=
  ∀ i, (s.slots i).inFlightDma = true ->
    (s.slots i).allocated = true ∧
    (s.slots i).dmaStreamId > 0 ∧
    s.smmuBypassDisabled = true

def invBinderLiveness (s : WholeOsState) : Prop :=
  ∀ pId p, s.binderParcels pId = some p -> p.delivered = false ->
    s.serviceAlive p.targetService = true ∧
    (s.slots p.payloadSlot).allocated = true

def invCnsa2Only (s : WholeOsState) : Prop :=
  s.cnsa2Only = true ∧ s.activeClassicalCrypto = false

def invVaultKeystore (s : WholeOsState) : Prop :=
  ∀ k,
    ((s.vaultSlots k).active = false ->
      (s.vaultSlots k).zeroed = true ∧ (s.vaultSlots k).keySecret = 0) ∧
    (s.lockState = .emergencyWiped ->
      (s.vaultSlots k).active = false ∧
      (s.vaultSlots k).zeroed = true ∧
      (s.vaultSlots k).keySecret = 0)

def invTlsAndPkg (s : WholeOsState) : Prop :=
  (∀ id, (s.tlsSessions id).authenticated = true ->
    (s.tlsSessions id).cnsa2Suite = true ∧ (s.tlsSessions id).aborted = false) ∧
  (∀ id p, s.pkgs id = some p ->
    p.signerNonZero = true ∧ p.isCnsa2MlDsa87 = true ∧ p.hasDexAtZero = false)

def invPlatformBoot (s : WholeOsState) : Prop :=
  s.bootRollbackCounter ≥ 1 ∧ s.cnsa2Only = true

def invUiPrivacyAndPocket (s : WholeOsState) : Prop :=
  (s.usbcDataAllowed = true -> s.lockState = .unlocked) ∧
  (s.privateSpaceLocked = true -> s.foregroundDomain ≠ s.privateSpaceDomain) ∧
  (∀ id, (s.leases id).active = true -> (s.leases id).oneTime = true ->
    (s.leases id).used = false)

def invWebviewAndA11y (s : WholeOsState) : Prop :=
  (∀ id o, s.origins id = some o -> o.wxClean = true) ∧
  s.topSurfaceUnoccluded = true

def invLazyFpNeon (s : WholeOsState) : Prop :=
  s.cpacrZen = 0 ∧
  (s.cpacrFpen = 0 ∨ s.cpacrFpen = 3) ∧
  (s.cpacrFpen = 3 -> s.fpOwnerValid = true ∧ s.fpOwnerDomain = s.foregroundDomain) ∧
  (s.fpOwnerValid = false ->
    s.hwFpZeroed = true ∧ s.hwFpSecretTag = 0) ∧
  (s.hwFpZeroed = true -> s.hwFpSecretTag = 0) ∧
  (s.fpOwnerValid = true ->
    (s.fpBanks s.fpOwnerSlot).owner = s.fpOwnerDomain ∧
    (s.fpBanks s.fpOwnerSlot).migrated = false) ∧
  (∀ i, (s.fpOwnerValid = false ∨ i ≠ s.fpOwnerSlot) ->
    (s.fpBanks i).migrated = true) ∧
  (∀ i, (s.fpBanks i).fpcrRes0Clean = true ∧
    (s.fpBanks i).fpsrRes0Clean = true ∧
    ((s.fpBanks i).zeroed = true -> (s.fpBanks i).secretTag = 0))

def WholeOsSecurityInv (s : WholeOsState) : Prop :=
  invHwHardening s ∧
  invMemWxAndMaxProt s ∧
  invZeroedFreeMemory s ∧
  invCapSafety s ∧
  invDmaSmmuIsolation s ∧
  invBinderLiveness s ∧
  invCnsa2Only s ∧
  invVaultKeystore s ∧
  invTlsAndPkg s ∧
  invPlatformBoot s ∧
  invUiPrivacyAndPocket s ∧
  invWebviewAndA11y s ∧
  invLazyFpNeon s

def vulnHwBypass (s : WholeOsState) : Prop :=
  s.sctlrWxn = false ∨ s.sctlrSpanZero = false ∨ s.smmuBypassDisabled = false

def vulnWxOrMaxProt (s : WholeOsState) : Prop :=
  ∃ i, (s.slots i).prot.isWx = true ∨
    (s.slots i).maxProt.isWx = true ∨
    (s.slots i).prot.within (s.slots i).maxProt = false

def vulnUnzeroedFreeMemory (s : WholeOsState) : Prop :=
  (∃ i, (s.slots i).allocated = false ∧
    ((s.slots i).zeroed = false ∨ (s.slots i).secretTag ≠ 0)) ∨
  (s.pipeOpen = false ∧
    (s.pipeBufZeroed = false ∨ s.pipeUnread ≠ 0 ∨ s.pipeSecretTag ≠ 0))

def vulnCapViolation (s : WholeOsState) : Prop :=
  ∃ i, (s.caps i).active = true ∧
    (¬ ((s.caps i).gen < s.nextGen) ∨
     (s.caps i).maxProtWx = true ∨
     ((s.caps i).parentSlot ≠ i ∧
       ((s.caps (s.caps i).parentSlot).active = false ∨
        (s.caps (s.caps i).parentSlot).gen ≠ (s.caps i).parentGen ∨
        ¬ ((s.caps (s.caps i).parentSlot).gen < (s.caps i).gen) ∨
        ((s.caps i).rightsMask &&& (s.caps (s.caps i).parentSlot).rightsMask) ≠
          (s.caps i).rightsMask)))

def vulnDmaBypass (s : WholeOsState) : Prop :=
  ∃ i, (s.slots i).inFlightDma = true ∧
    ((s.slots i).allocated = false ∨
     (s.slots i).dmaStreamId = 0 ∨
     s.smmuBypassDisabled = false)

def vulnBinderStaleOrCross (s : WholeOsState) : Prop :=
  ∃ pId p, s.binderParcels pId = some p ∧ p.delivered = false ∧
    (s.serviceAlive p.targetService = false ∨
     (s.slots p.payloadSlot).allocated = false)

def vulnClassicalCrypto (s : WholeOsState) : Prop :=
  s.cnsa2Only = false ∨ s.activeClassicalCrypto = true

def vulnVaultExposure (s : WholeOsState) : Prop :=
  ∃ k,
    ((s.vaultSlots k).active = false ∧
      ((s.vaultSlots k).zeroed = false ∨ (s.vaultSlots k).keySecret ≠ 0)) ∨
    (s.lockState = .emergencyWiped ∧
      ((s.vaultSlots k).active = true ∨
       (s.vaultSlots k).zeroed = false ∨
       (s.vaultSlots k).keySecret ≠ 0))

def vulnTlsOrPkgBypass (s : WholeOsState) : Prop :=
  (∃ id, (s.tlsSessions id).authenticated = true ∧
    ((s.tlsSessions id).cnsa2Suite = false ∨ (s.tlsSessions id).aborted = true)) ∨
  (∃ id p, s.pkgs id = some p ∧
    (p.signerNonZero = false ∨ p.isCnsa2MlDsa87 = false ∨ p.hasDexAtZero = true))

def vulnBootRollback (s : WholeOsState) : Prop :=
  s.bootRollbackCounter = 0 ∨ s.cnsa2Only = false

def vulnUiPrivacyLeak (s : WholeOsState) : Prop :=
  (s.usbcDataAllowed = true ∧ s.lockState ≠ .unlocked) ∨
  (s.privateSpaceLocked = true ∧ s.foregroundDomain = s.privateSpaceDomain) ∨
  (∃ id, (s.leases id).active = true ∧ (s.leases id).oneTime = true ∧
    (s.leases id).used = true)

def vulnWebviewOrA11yBypass (s : WholeOsState) : Prop :=
  (∃ id o, s.origins id = some o ∧ o.wxClean = false) ∨
  s.topSurfaceUnoccluded = false

def vulnLazyFpLeak (s : WholeOsState) : Prop :=
  s.cpacrZen ≠ 0 ∨
  (s.cpacrFpen ≠ 0 ∧ s.cpacrFpen ≠ 3) ∨
  (s.cpacrFpen = 3 ∧ (s.fpOwnerValid = false ∨ s.fpOwnerDomain ≠ s.foregroundDomain)) ∨
  (s.fpOwnerValid = false ∧ (s.hwFpZeroed = false ∨ s.hwFpSecretTag ≠ 0)) ∨
  (s.hwFpZeroed = true ∧ s.hwFpSecretTag ≠ 0) ∨
  (s.fpOwnerValid = true ∧
    ((s.fpBanks s.fpOwnerSlot).owner ≠ s.fpOwnerDomain ∨
     (s.fpBanks s.fpOwnerSlot).migrated = true)) ∨
  (∃ i, (s.fpOwnerValid = false ∨ i ≠ s.fpOwnerSlot) ∧
    (s.fpBanks i).migrated = false) ∨
  (∃ i, (s.fpBanks i).fpcrRes0Clean = false ∨
    (s.fpBanks i).fpsrRes0Clean = false ∨
    ((s.fpBanks i).zeroed = true ∧ (s.fpBanks i).secretTag ≠ 0))

def HasSecurityVulnerability (s : WholeOsState) : Prop :=
  vulnHwBypass s ∨
  vulnWxOrMaxProt s ∨
  vulnUnzeroedFreeMemory s ∨
  vulnCapViolation s ∨
  vulnDmaBypass s ∨
  vulnBinderStaleOrCross s ∨
  vulnClassicalCrypto s ∨
  vulnVaultExposure s ∨
  vulnTlsOrPkgBypass s ∨
  vulnBootRollback s ∨
  vulnUiPrivacyLeak s ∨
  vulnWebviewOrA11yBypass s ∨
  vulnLazyFpLeak s

theorem bootInitState_invHwHardening : invHwHardening bootInitState := by
  simp [invHwHardening, bootInitState]

theorem bootInitState_invMemWxAndMaxProt : invMemWxAndMaxProt bootInitState := by
  intro i
  simp [bootInitState, emptyMemSlot, ProtFlags.isWx, ProtFlags.within, ProtFlags.none]

theorem bootInitState_invZeroedFreeMemory : invZeroedFreeMemory bootInitState := by
  constructor
  · intro i _
    simp [bootInitState, emptyMemSlot]
  · intro _
    simp [bootInitState]

theorem bootInitState_invCapSafety : invCapSafety bootInitState := by
  intro i h
  simp [bootInitState, emptyCapEntry] at h

theorem bootInitState_invDmaSmmuIsolation : invDmaSmmuIsolation bootInitState := by
  intro i h
  simp [bootInitState, emptyMemSlot] at h

theorem bootInitState_invBinderLiveness : invBinderLiveness bootInitState := by
  intro pId p h
  simp [bootInitState] at h

theorem bootInitState_invCnsa2Only : invCnsa2Only bootInitState := by
  simp [invCnsa2Only, bootInitState]

theorem bootInitState_invVaultKeystore : invVaultKeystore bootInitState := by
  intro k
  constructor
  · intro _
    simp [bootInitState, emptyVaultSlot]
  · intro h
    simp [bootInitState] at h

theorem bootInitState_invTlsAndPkg : invTlsAndPkg bootInitState := by
  constructor
  · intro id h
    simp [bootInitState, emptyTlsSession] at h
  · intro id p h
    simp [bootInitState] at h

theorem bootInitState_invPlatformBoot : invPlatformBoot bootInitState := by
  simp [invPlatformBoot, bootInitState]

theorem bootInitState_invUiPrivacyAndPocket : invUiPrivacyAndPocket bootInitState := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [bootInitState] at h
  · intro _; simp [bootInitState, defaultUserDomain, defaultPrivateSpaceDomain]
  · intro id h; simp [bootInitState, emptyScopedLease] at h

theorem bootInitState_invWebviewAndA11y : invWebviewAndA11y bootInitState := by
  constructor
  · intro id o h; simp [bootInitState] at h
  · simp [bootInitState]

theorem bootInitState_invLazyFpNeon : invLazyFpNeon bootInitState := by
  refine ⟨rfl, Or.inl rfl, (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl),
    (fun h => by simp [bootInitState] at h), (fun _ _ => rfl), (fun _ => ⟨rfl, rfl, fun _ => rfl⟩)⟩

theorem bootInitState_security_inv : WholeOsSecurityInv bootInitState :=
  ⟨bootInitState_invHwHardening,
   bootInitState_invMemWxAndMaxProt,
   bootInitState_invZeroedFreeMemory,
   bootInitState_invCapSafety,
   bootInitState_invDmaSmmuIsolation,
   bootInitState_invBinderLiveness,
   bootInitState_invCnsa2Only,
   bootInitState_invVaultKeystore,
   bootInitState_invTlsAndPkg,
   bootInitState_invPlatformBoot,
   bootInitState_invUiPrivacyAndPocket,
   bootInitState_invWebviewAndA11y,
   bootInitState_invLazyFpNeon⟩

theorem invHwHardening_excludes_vulnHwBypass (s : WholeOsState)
    (h : invHwHardening s) : ¬ vulnHwBypass s := by
  intro hv
  rcases h with ⟨h1, h2, h3⟩
  rcases hv with v1 | v2 | v3
  · rw [h1] at v1; cases v1
  · rw [h2] at v2; cases v2
  · rw [h3] at v3; cases v3

theorem invMemWxAndMaxProt_excludes_vulnWxOrMaxProt (s : WholeOsState)
    (h : invMemWxAndMaxProt s) : ¬ vulnWxOrMaxProt s := by
  intro ⟨i, hv⟩
  rcases h i with ⟨h1, h2, h3⟩
  rcases hv with v1 | v2 | v3
  · rw [h1] at v1; cases v1
  · rw [h2] at v2; cases v2
  · rw [h3] at v3; cases v3

theorem invZeroedFreeMemory_excludes_vulnUnzeroedFreeMemory (s : WholeOsState)
    (h : invZeroedFreeMemory s) : ¬ vulnUnzeroedFreeMemory s := by
  intro hv
  rcases hv with ⟨i, hfree, v⟩ | ⟨hclosed, v⟩
  · rcases h.1 i hfree with ⟨hz, hs⟩
    rcases v with vz | vs
    · rw [hz] at vz; cases vz
    · exact vs hs
  · rcases h.2 hclosed with ⟨hz, hu, hs⟩
    rcases v with vz | vu | vs
    · rw [hz] at vz; cases vz
    · exact vu hu
    · exact vs hs

theorem invCapSafety_excludes_vulnCapViolation (s : WholeOsState)
    (h : invCapSafety s) : ¬ vulnCapViolation s := by
  intro ⟨i, ha, hv⟩
  rcases h i ha with ⟨hgen, hwx, hpar⟩
  rcases hv with vg | vw | ⟨hne, vp⟩
  · exact vg hgen
  · rw [hwx] at vw; cases vw
  · rcases hpar hne with ⟨hpa, hpg, hlt, hrm⟩
    rcases vp with va | vpg | vlt | vrm
    · rw [hpa] at va; cases va
    · exact vpg hpg
    · exact vlt hlt
    · exact vrm hrm

theorem invDmaSmmuIsolation_excludes_vulnDmaBypass (s : WholeOsState)
    (h : invDmaSmmuIsolation s) : ¬ vulnDmaBypass s := by
  intro ⟨i, hd, hv⟩
  rcases h i hd with ⟨ha, hsid, hsmmu⟩
  rcases hv with va | vs | vsm
  · rw [ha] at va; cases va
  · omega
  · rw [hsmmu] at vsm; cases vsm

theorem invBinderLiveness_excludes_vulnBinderStaleOrCross (s : WholeOsState)
    (h : invBinderLiveness s) : ¬ vulnBinderStaleOrCross s := by
  intro ⟨pId, p, hp, hnd, hv⟩
  rcases h pId p hp hnd with ⟨hsa, ha⟩
  rcases hv with vs | va
  · rw [hsa] at vs; cases vs
  · rw [ha] at va; cases va

theorem invCnsa2Only_excludes_vulnClassicalCrypto (s : WholeOsState)
    (h : invCnsa2Only s) : ¬ vulnClassicalCrypto s := by
  intro hv
  rcases hv with v1 | v2
  · rw [h.1] at v1; cases v1
  · rw [h.2] at v2; cases v2

theorem invVaultKeystore_excludes_vulnVaultExposure (s : WholeOsState)
    (h : invVaultKeystore s) : ¬ vulnVaultExposure s := by
  intro ⟨k, hv⟩
  rcases h k with ⟨hinact, hwiped⟩
  rcases hv with ⟨hi, v⟩ | ⟨hw, v⟩
  · rcases hinact hi with ⟨hz, hs⟩
    rcases v with vz | vs
    · rw [hz] at vz; cases vz
    · exact vs hs
  · rcases hwiped hw with ⟨ha, hz, hs⟩
    rcases v with va | vz | vs
    · rw [ha] at va; cases va
    · rw [hz] at vz; cases vz
    · exact vs hs

theorem invTlsAndPkg_excludes_vulnTlsOrPkgBypass (s : WholeOsState)
    (h : invTlsAndPkg s) : ¬ vulnTlsOrPkgBypass s := by
  intro hv
  rcases hv with ⟨id, hauth, v⟩ | ⟨id, p, hp, v⟩
  · rcases h.1 id hauth with ⟨hc, ha⟩
    rcases v with vc | va
    · rw [hc] at vc; cases vc
    · rw [ha] at va; cases va
  · rcases h.2 id p hp with ⟨hs, hc, hd⟩
    rcases v with vs | vc | vd
    · rw [hs] at vs; cases vs
    · rw [hc] at vc; cases vc
    · rw [hd] at vd; cases vd

theorem invPlatformBoot_excludes_vulnBootRollback (s : WholeOsState)
    (h : invPlatformBoot s) : ¬ vulnBootRollback s := by
  intro hv
  rcases hv with vr | vc
  · have hge := h.1; omega
  · rw [h.2] at vc; cases vc

theorem invUiPrivacyAndPocket_excludes_vulnUiPrivacyLeak (s : WholeOsState)
    (h : invUiPrivacyAndPocket s) : ¬ vulnUiPrivacyLeak s := by
  intro hv
  rcases hv with ⟨hu, hl⟩ | ⟨hpl, hf⟩ | ⟨id, ha, ho, hu⟩
  · exact hl (h.1 hu)
  · exact h.2.1 hpl hf
  · have hnf := h.2.2 id ha ho
    rw [hnf] at hu; cases hu

theorem invWebviewAndA11y_excludes_vulnWebviewOrA11yBypass (s : WholeOsState)
    (h : invWebviewAndA11y s) : ¬ vulnWebviewOrA11yBypass s := by
  intro hv
  rcases hv with ⟨id, o, ho, vw⟩ | vt
  · have hw := h.1 id o ho
    rw [hw] at vw; cases vw
  · rw [h.2] at vt; cases vt

theorem invLazyFpNeon_excludes_vulnLazyFpLeak (s : WholeOsState)
    (h : invLazyFpNeon s) : ¬ vulnLazyFpLeak s := by
  intro hv
  rcases h with ⟨hzen, hfpen, hfpenOwn, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
  rcases hv with v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8
  · exact v1 hzen
  · rcases hfpen with h0 | h3
    · exact v2.1 h0
    · exact v2.2 h3
  · rcases hfpenOwn v3.1 with ⟨hov, hod⟩
    rcases v3.2 with hvf | hdn
    · rw [hov] at hvf; cases hvf
    · exact hdn hod
  · rcases hnoOwn v4.1 with ⟨hz, hs⟩
    rcases v4.2 with hzf | hsnz
    · rw [hz] at hzf; cases hzf
    · exact hsnz hs
  · exact v5.2 (hhwZ v5.1)
  · rcases hownBank v6.1 with ⟨ho, hm⟩
    rcases v6.2 with hne | hmt
    · exact hne ho
    · rw [hm] at hmt; cases hmt
  · rcases v7 with ⟨i, hi, hm⟩
    rw [hotherMig i hi] at hm
    cases hm
  · rcases v8 with ⟨i, hi⟩
    rcases hbankClean i with ⟨hc1, hc2, hz⟩
    rcases hi with h1 | h2 | ⟨hz1, hs1⟩
    · rw [hc1] at h1; cases h1
    · rw [hc2] at h2; cases h2
    · exact hs1 (hz hz1)

theorem security_inv_excludes_vulnerability (s : WholeOsState)
    (h : WholeOsSecurityInv s) : ¬ HasSecurityVulnerability s := by
  intro hv
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  rcases hv with v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 | v13
  · exact invHwHardening_excludes_vulnHwBypass s h1 v1
  · exact invMemWxAndMaxProt_excludes_vulnWxOrMaxProt s h2 v2
  · exact invZeroedFreeMemory_excludes_vulnUnzeroedFreeMemory s h3 v3
  · exact invCapSafety_excludes_vulnCapViolation s h4 v4
  · exact invDmaSmmuIsolation_excludes_vulnDmaBypass s h5 v5
  · exact invBinderLiveness_excludes_vulnBinderStaleOrCross s h6 v6
  · exact invCnsa2Only_excludes_vulnClassicalCrypto s h7 v7
  · exact invVaultKeystore_excludes_vulnVaultExposure s h8 v8
  · exact invTlsAndPkg_excludes_vulnTlsOrPkgBypass s h9 v9
  · exact invPlatformBoot_excludes_vulnBootRollback s h10 v10
  · exact invUiPrivacyAndPocket_excludes_vulnUiPrivacyLeak s h11 v11
  · exact invWebviewAndA11y_excludes_vulnWebviewOrA11yBypass s h12 v12
  · exact invLazyFpNeon_excludes_vulnLazyFpLeak s h13 v13

theorem bootInitState_not_vulnerable : ¬ HasSecurityVulnerability bootInitState :=
  security_inv_excludes_vulnerability bootInitState bootInitState_security_inv

theorem stepWholeOs_deterministic (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (r1 r2 : WholeOsOutcome × WholeOsState)
    (h1 : stepWholeOs s caller op = r1) (h2 : stepWholeOs s caller op = r2) : r1 = r2 := by
  rw [← h1, h2]

theorem stepWholeOs_total (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    ∃ r, stepWholeOs s caller op = r :=
  ⟨stepWholeOs s caller op, rfl⟩

@[simp]
theorem execTrace_nil (s : WholeOsState) : execTrace s [] = s := rfl

@[simp]
theorem execTrace_cons (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (rest : List (CallerCtx × WholeOsOp)) :
    execTrace s ((caller, op) :: rest) = execTrace (stepWholeOs s caller op).2 rest := rfl

theorem execTrace_singleton (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp) :
    execTrace s [(caller, op)] = (stepWholeOs s caller op).2 := rfl

theorem execTrace_append (s : WholeOsState) (t1 t2 : List (CallerCtx × WholeOsOp)) :
    execTrace s (t1 ++ t2) = execTrace (execTrace s t1) t2 := by
  induction t1 generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    cases hd
    exact ih (stepWholeOs s _ _).2

theorem execTrace_deterministic (s : WholeOsState) (t : List (CallerCtx × WholeOsOp))
    (s1 s2 : WholeOsState)
    (h1 : execTrace s t = s1) (h2 : execTrace s t = s2) : s1 = s2 := by
  rw [← h1, h2]

theorem stepHalOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepHalOp s caller op).1 = .denied) :
    (stepHalOp s caller op).2 = s := by
  cases op <;> simp only [stepHalOp] at h ⊢ <;>
    repeat (first | rfl | (split at h; contradiction) | split) <;> simp_all

theorem stepKernOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepKernOp s caller op).1 = .denied) :
    (stepKernOp s caller op).2 = s := by
  cases op <;> simp only [stepKernOp] at h ⊢ <;>
    repeat (first | rfl | (split at h; contradiction) | split) <;> simp_all

theorem stepDriverMobileOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepDriverMobileOp s caller op).1 = .denied) :
    (stepDriverMobileOp s caller op).2 = s := by
  cases op <;> simp only [stepDriverMobileOp] at h ⊢ <;>
    repeat (first | rfl | (split at h; contradiction) | split) <;> simp_all

theorem stepLinuxOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepLinuxOp s caller op).1 = .denied) :
    (stepLinuxOp s caller op).2 = s := by
  cases op <;> simp only [stepLinuxOp] at h ⊢
  all_goals first
    | rfl
    | (split at h; contradiction; rfl)
    | (split <;> simp_all <;> omega)

theorem stepSysDexOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepSysDexOp s caller op).1 = .denied) :
    (stepSysDexOp s caller op).2 = s := by
  cases op <;> simp only [stepSysDexOp] at h ⊢ <;>
    repeat (first | rfl | (split at h; contradiction) | split) <;> simp_all

theorem stepBinderOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepBinderOp s caller op).1 = .denied) :
    (stepBinderOp s caller op).2 = s := by
  cases op <;> simp only [stepBinderOp] at h ⊢ <;>
    repeat (first | rfl | (split at h; contradiction) | split) <;> simp_all

theorem stepSecTlsOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepSecTlsOp s caller op).1 = .denied) :
    (stepSecTlsOp s caller op).2 = s := by
  cases op <;> simp only [stepSecTlsOp] at h ⊢ <;>
    repeat (first | rfl | (split at h; contradiction) | split) <;> simp_all

theorem stepPkgPermPlatOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepPkgPermPlatOp s caller op).1 = .denied) :
    (stepPkgPermPlatOp s caller op).2 = s := by
  cases op <;> simp only [stepPkgPermPlatOp] at h ⊢ <;>
    repeat (first | rfl | (split at h; contradiction) | split) <;> simp_all

theorem stepPocketCapUiOp_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepPocketCapUiOp s caller op).1 = .denied) :
    (stepPocketCapUiOp s caller op).2 = s := by
  cases op <;> simp only [stepPocketCapUiOp] at h ⊢
  all_goals first
    | rfl
    | cases h
    | (repeat (first | rfl | (split at h <;> simp_all) | (split <;> simp_all)))

theorem stepWholeOs_denied_unchanged (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : (stepWholeOs s caller op).1 = .denied) :
    (stepWholeOs s caller op).2 = s := by
  cases op
  · exact stepHalOp_denied_unchanged s caller _ h
  · exact stepHalOp_denied_unchanged s caller _ h
  · exact stepHalOp_denied_unchanged s caller _ h
  · exact stepHalOp_denied_unchanged s caller _ h
  · exact stepHalOp_denied_unchanged s caller _ h
  · exact stepHalOp_denied_unchanged s caller _ h
  · exact stepHalOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepKernOp_denied_unchanged s caller _ h
  · exact stepDriverMobileOp_denied_unchanged s caller _ h
  · exact stepDriverMobileOp_denied_unchanged s caller _ h
  · exact stepDriverMobileOp_denied_unchanged s caller _ h
  · exact stepDriverMobileOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepLinuxOp_denied_unchanged s caller _ h
  · exact stepSysDexOp_denied_unchanged s caller _ h
  · exact stepSysDexOp_denied_unchanged s caller _ h
  · exact stepSysDexOp_denied_unchanged s caller _ h
  · exact stepSysDexOp_denied_unchanged s caller _ h
  · exact stepSysDexOp_denied_unchanged s caller _ h
  · exact stepBinderOp_denied_unchanged s caller _ h
  · exact stepBinderOp_denied_unchanged s caller _ h
  · exact stepBinderOp_denied_unchanged s caller _ h
  · exact stepSecTlsOp_denied_unchanged s caller _ h
  · exact stepSecTlsOp_denied_unchanged s caller _ h
  · exact stepSecTlsOp_denied_unchanged s caller _ h
  · exact stepSecTlsOp_denied_unchanged s caller _ h
  · exact stepSecTlsOp_denied_unchanged s caller _ h
  · exact stepSecTlsOp_denied_unchanged s caller _ h
  · exact stepSecTlsOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPkgPermPlatOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h
  · exact stepPocketCapUiOp_denied_unchanged s caller _ h

theorem halClaimBoardMmio_zero_denied (s : WholeOsState) (caller : CallerCtx) :
    (stepWholeOs s caller (.halClaimBoardMmio 0)).1 = .denied := by
  simp [stepWholeOs, stepHalOp]

theorem halClaimBoardMmio_overlap_denied (s : WholeOsState) (caller : CallerCtx) (mask : BitVec 64)
    (h : (s.claimedBoardMask &&& mask) ≠ 0) :
    (stepWholeOs s caller (.halClaimBoardMmio mask)).1 = .denied := by
  simp only [stepWholeOs, stepHalOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact absurd hc.2 h
  · rfl

theorem halEnforceSctlr_false_wxn_denied (s : WholeOsState) (caller : CallerCtx) (a b : Bool) :
    (stepWholeOs s caller (.halEnforceSctlr false a b)).1 = .denied := by
  simp [stepWholeOs, stepHalOp]

theorem halEnforceSctlr_false_span_denied (s : WholeOsState) (caller : CallerCtx) (a b : Bool) :
    (stepWholeOs s caller (.halEnforceSctlr a false b)).1 = .denied := by
  cases a <;> simp [stepWholeOs, stepHalOp]

theorem halEnforceSctlr_false_smmu_denied (s : WholeOsState) (caller : CallerCtx) (a b : Bool) :
    (stepWholeOs s caller (.halEnforceSctlr a b false)).1 = .denied := by
  cases a <;> cases b <;> simp [stepWholeOs, stepHalOp]

theorem halClaimDmaRegion_zero_stream_denied (s : WholeOsState) (caller : CallerCtx) (slot : Nat) :
    (stepWholeOs s caller (.halClaimDmaRegion slot 0)).1 = .denied := by
  simp [stepWholeOs, stepHalOp]

theorem halDmaIo_stale_epoch_denied (s : WholeOsState) (caller : CallerCtx)
    (slot streamId epoch : Nat) (h : (s.slots slot).dmaEpoch ≠ epoch) :
    (stepWholeOs s caller (.halDmaIo slot streamId epoch)).1 = .denied := by
  simp [stepWholeOs, stepHalOp, h]

theorem kernFreeSlab_inflight_dma_denied (s : WholeOsState) (caller : CallerCtx) (slot : Nat)
    (h : (s.slots slot).inFlightDma = true) :
    (stepWholeOs s caller (.kernFreeSlab slot)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, h]

theorem kernReallocSlab_inflight_dma_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (owner : DomainId) (tag : Nat) (h : (s.slots slot).inFlightDma = true) :
    (stepWholeOs s caller (.kernReallocSlab slot owner tag)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, h]

theorem kernMintCap_wx_denied (s : WholeOsState) (caller : CallerCtx)
    (capIdx slot : Nat) (target : DomainId) (rights : Nat) :
    (stepWholeOs s caller (.kernMintCap capIdx slot target rights true)).1 = .denied := by
  simp [stepWholeOs, stepKernOp]

theorem kernMintCap_non_kernel_denied (s : WholeOsState) (caller : CallerCtx)
    (capIdx slot : Nat) (target : DomainId) (rights : Nat) (wx : Bool)
    (h : caller.isKernel = false) :
    (stepWholeOs s caller (.kernMintCap capIdx slot target rights wx)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, h]

theorem kernDeriveCap_wx_denied (s : WholeOsState) (caller : CallerCtx)
    (pIdx cIdx rights : Nat) :
    (stepWholeOs s caller (.kernDeriveCap pIdx cIdx rights true)).1 = .denied := by
  simp [stepWholeOs, stepKernOp]

theorem kernDeriveCap_amplify_denied (s : WholeOsState) (caller : CallerCtx)
    (pIdx cIdx rights : Nat) (wx : Bool)
    (h : (rights &&& (s.caps pIdx).rightsMask) ≠ rights) :
    (stepWholeOs s caller (.kernDeriveCap pIdx cIdx rights wx)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, h]

theorem kernMapPte_wx_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (prot : ProtFlags) (h : prot.isWx = true) :
    (stepWholeOs s caller (.kernMapPte slot prot)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, h]

theorem kernMapPte_exceed_maxProt_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (prot : ProtFlags) (h : prot.within (s.slots slot).maxProt = false) :
    (stepWholeOs s caller (.kernMapPte slot prot)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, h]

theorem kernDmaComplete_stale_epoch_denied (s : WholeOsState) (caller : CallerCtx)
    (slot streamId epoch : Nat) (h : (s.slots slot).dmaEpoch ≠ epoch) :
    (stepWholeOs s caller (.kernDmaComplete slot streamId epoch)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, h]

theorem kernContextSwitch_privateSpace_denied (s : WholeOsState) (caller : CallerCtx)
    (hlock : s.privateSpaceLocked = true) :
    (stepWholeOs s caller (.kernContextSwitch s.privateSpaceDomain)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, hlock]

theorem mobileSmmuGrant_zero_stream_denied (s : WholeOsState) (caller : CallerCtx) (slot : Nat) :
    (stepWholeOs s caller (.mobileSmmuGrant slot 0)).1 = .denied := by
  simp [stepWholeOs, stepDriverMobileOp]

theorem linuxMmap_wx_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (prot maxProt : ProtFlags) (h : prot.isWx = true) :
    (stepWholeOs s caller (.linuxMmap slot prot maxProt)).1 = .denied := by
  simp [stepWholeOs, stepLinuxOp, h]

theorem linuxMprotect_wx_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (prot : ProtFlags) (h : prot.isWx = true) :
    (stepWholeOs s caller (.linuxMprotect slot prot)).1 = .denied := by
  simp [stepWholeOs, stepLinuxOp, h]

theorem linuxMprotect_exceed_maxProt_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (prot : ProtFlags) (h : prot.within (s.slots slot).maxProt = false) :
    (stepWholeOs s caller (.linuxMprotect slot prot)).1 = .denied := by
  simp [stepWholeOs, stepLinuxOp, h]

theorem linuxPipeWrite_zero_denied (s : WholeOsState) (caller : CallerCtx) (tag : Nat) :
    (stepWholeOs s caller (.linuxPipeWrite tag 0)).1 = .denied := by
  simp [stepWholeOs, stepLinuxOp]

theorem linuxPipeRead_closed_denied (s : WholeOsState) (caller : CallerCtx) (len : Nat)
    (h : s.pipeOpen = false) :
    (stepWholeOs s caller (.linuxPipeRead len)).1 = .denied := by
  simp [stepWholeOs, stepLinuxOp, h]

theorem linuxPipeClose_zeroes (s : WholeOsState) (caller : CallerCtx)
    (h : (stepWholeOs s caller .linuxPipeClose).1 = .ok) :
    (stepWholeOs s caller .linuxPipeClose).2.pipeOpen = false ∧
    (stepWholeOs s caller .linuxPipeClose).2.pipeBufZeroed = true ∧
    (stepWholeOs s caller .linuxPipeClose).2.pipeUnread = 0 ∧
    (stepWholeOs s caller .linuxPipeClose).2.pipeSecretTag = 0 := by
  simp only [stepWholeOs, stepLinuxOp] at h ⊢
  split at h
  · simp_all
  · cases h

theorem netTcpTlsIo_unauth_denied (s : WholeOsState) (caller : CallerCtx)
    (sessionId dataTag : Nat) (h : (s.tlsSessions sessionId).authenticated = false) :
    (stepWholeOs s caller (.netTcpTlsIo sessionId dataTag)).1 = .denied := by
  simp [stepWholeOs, stepSysDexOp, h]

theorem dexVerifyTranslate_wx_denied (s : WholeOsState) (caller : CallerCtx)
    (pkgId slot : Nat) (prot : ProtFlags) (h : prot.isWx = true) :
    (stepWholeOs s caller (.dexVerifyTranslate pkgId slot prot)).1 = .denied := by
  cases hp : s.pkgs pkgId <;> simp [stepWholeOs, stepSysDexOp, hp, h]

theorem binderSendParcel_dead_service_denied (s : WholeOsState) (caller : CallerCtx)
    (parcelId serviceId payloadSlot : Nat) (target : DomainId)
    (h : s.serviceAlive serviceId = false) :
    (stepWholeOs s caller (.binderSendParcel parcelId serviceId payloadSlot target)).1 = .denied := by
  simp [stepWholeOs, stepBinderOp, h]

theorem secCreateKey_after_wipe_denied (s : WholeOsState) (caller : CallerCtx)
    (keyIdx : Nat) (isCe : Bool) (capGen secret : Nat)
    (h : s.lockState = .emergencyWiped) :
    (stepWholeOs s caller (.secCreateKey keyIdx isCe capGen secret)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, h]

theorem secUseKeyAead_ce_bfu_denied (s : WholeOsState) (caller : CallerCtx)
    (keyIdx aad : Nat) (hce : (s.vaultSlots keyIdx).isCe = true) (hbfu : s.lockState = .bfu) :
    (stepWholeOs s caller (.secUseKeyAead keyIdx aad)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, hce, hbfu]

theorem secTransitionLock_from_wiped_denied (s : WholeOsState) (caller : CallerCtx)
    (newState : LockState) (h : s.lockState = .emergencyWiped) :
    (stepWholeOs s caller (.secTransitionLock newState)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, h]

theorem secEmergencyWipe_wipes_vault (s : WholeOsState) (caller : CallerCtx)
    (keyIdx slot : Nat) (h : (stepWholeOs s caller (.secEmergencyWipe keyIdx slot)).1 = .ok) :
    (stepWholeOs s caller (.secEmergencyWipe keyIdx slot)).2.lockState = .emergencyWiped ∧
    ∀ k, ((stepWholeOs s caller (.secEmergencyWipe keyIdx slot)).2.vaultSlots k).active = false := by
  simp only [stepWholeOs, stepSecTlsOp] at h ⊢
  split at h
  · simp_all [emptyVaultSlot]
  · cases h

theorem tlsHandshakeSelect_classical_denied (s : WholeOsState) (caller : CallerCtx)
    (sessionId : Nat) (authOk : Bool) (secret : Nat) :
    (stepWholeOs s caller (.tlsHandshakeSelect sessionId false authOk secret)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp]

theorem tlsHandshakeSelect_unauth_denied (s : WholeOsState) (caller : CallerCtx)
    (sessionId : Nat) (useCnsa2 : Bool) (secret : Nat) :
    (stepWholeOs s caller (.tlsHandshakeSelect sessionId useCnsa2 false secret)).1 = .denied := by
  cases useCnsa2 <;> simp [stepWholeOs, stepSecTlsOp]

theorem pkgLocalInstall_unsigned_denied (s : WholeOsState) (caller : CallerCtx)
    (pkgId appId ver : Nat) (isCnsa2 hasDex : Bool) :
    (stepWholeOs s caller (.pkgLocalInstall pkgId appId ver false isCnsa2 hasDex)).1 = .denied := by
  simp [stepWholeOs, stepPkgPermPlatOp]

theorem pkgLocalInstall_classical_denied (s : WholeOsState) (caller : CallerCtx)
    (pkgId appId ver : Nat) (sig hasDex : Bool) :
    (stepWholeOs s caller (.pkgLocalInstall pkgId appId ver sig false hasDex)).1 = .denied := by
  cases sig <;> simp [stepWholeOs, stepPkgPermPlatOp]

theorem pkgLocalInstall_dex_at_zero_denied (s : WholeOsState) (caller : CallerCtx)
    (pkgId appId ver : Nat) (sig isCnsa2 : Bool) :
    (stepWholeOs s caller (.pkgLocalInstall pkgId appId ver sig isCnsa2 true)).1 = .denied := by
  cases sig <;> cases isCnsa2 <;> simp [stepWholeOs, stepPkgPermPlatOp]

theorem platVerifyBoot_rollback_denied (s : WholeOsState) (caller : CallerCtx)
    (imgRollback : Nat) (sigOk : Bool) (h : imgRollback < s.bootRollbackCounter) :
    (stepWholeOs s caller (.platVerifyBoot imgRollback sigOk)).1 = .denied := by
  have hge : ¬ (imgRollback >= s.bootRollbackCounter) := Nat.not_le_of_lt h
  simp [stepWholeOs, stepPkgPermPlatOp, hge]

theorem platWirelessHandshake_classical_denied (s : WholeOsState) (caller : CallerCtx)
    (sessionId : Nat) (authOk : Bool) (secret : Nat) :
    (stepWholeOs s caller (.platWirelessHandshake sessionId false authOk secret)).1 = .denied := by
  simp [stepWholeOs, stepPkgPermPlatOp]

theorem pocketUsbcAttach_locked_data_denied (s : WholeOsState) (caller : CallerCtx)
    (h : s.lockState ≠ .unlocked) :
    (stepWholeOs s caller (.pocketUsbcAttach true)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, h]

theorem capA11yAction_unattested_denied (s : WholeOsState) (caller : CallerCtx)
    (serviceId : Nat) (target : DomainId) (h : s.a11yAttested serviceId = false) :
    (stepWholeOs s caller (.capA11yAction serviceId target)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, h]

theorem capWebviewMapPage_wx_denied (s : WholeOsState) (caller : CallerCtx)
    (originId : Nat) (bound : DomainId) (secret : Nat) :
    (stepWholeOs s caller (.capWebviewMapPage originId bound false secret)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp]

theorem capOAuthCallback_replay_denied (s : WholeOsState) (caller : CallerCtx)
    (nonce : Nat) (target : DomainId) (h : s.spentOAuthNonces nonce = true) :
    (stepWholeOs s caller (.capOAuthCallback nonce target)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, h]

theorem uiCompositorTap_occluded_denied (s : WholeOsState) (caller : CallerCtx)
    (target : DomainId) (ms : Nat) (h : s.topSurfaceUnoccluded = false) :
    (stepWholeOs s caller (.uiCompositorTap target ms)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, h]

theorem uiCompositorTap_fast_dwell_denied (s : WholeOsState) (caller : CallerCtx)
    (target : DomainId) (ms : Nat) (h : ms < 250) :
    (stepWholeOs s caller (.uiCompositorTap target ms)).1 = .denied := by
  have hge : ¬ (ms >= 250) := Nat.not_le_of_lt h
  simp [stepWholeOs, stepPocketCapUiOp, hge]

theorem pureReadObserver_other_domain_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (hk : caller.isKernel = false) (hd : (s.slots slot).owner ≠ caller.domain) :
    (stepWholeOs s caller (.pureReadObserver slot)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, hk, hd]

theorem kernRevokeCapSubtree_unpriv_denied (s : WholeOsState) (caller : CallerCtx)
    (pIdx cIdx : Nat) (hk : caller.isKernel = false) :
    (stepWholeOs s caller (.kernRevokeCapSubtree pIdx cIdx)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, hk]

theorem linuxFork_cross_domain_denied (s : WholeOsState) (caller : CallerCtx)
    (srcSlot dstSlot : Nat) (childDomain : DomainId)
    (hk : caller.isKernel = false) (hne : childDomain ≠ caller.domain) :
    (stepWholeOs s caller (.linuxFork srcSlot dstSlot childDomain)).1 = .denied := by
  simp [stepWholeOs, stepLinuxOp, hk, hne]

theorem secCreateKey_unpriv_denied (s : WholeOsState) (caller : CallerCtx)
    (keyIdx : Nat) (isCe : Bool) (capGen secret : Nat) (hk : caller.isKernel = false) :
    (stepWholeOs s caller (.secCreateKey keyIdx isCe capGen secret)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, hk]

theorem secTransitionLock_no_gesture_denied (s : WholeOsState) (caller : CallerCtx)
    (newState : LockState) (hk : caller.isKernel = false) (hg : caller.isUserGesture = false) :
    (stepWholeOs s caller (.secTransitionLock newState)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, hk, hg]

theorem tlsHandshakeSelect_hijack_denied (s : WholeOsState) (caller : CallerCtx)
    (sessionId : Nat) (useCnsa2 authOk : Bool) (secret : Nat)
    (hk : caller.isKernel = false)
    (ha : (s.tlsSessions sessionId).authenticated = true)
    (ho : (s.tlsSessions sessionId).ownerDomain ≠ caller.domain) :
    (stepWholeOs s caller (.tlsHandshakeSelect sessionId useCnsa2 authOk secret)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, hk, ha, ho]

theorem tlsKeyUpdate_cross_domain_denied (s : WholeOsState) (caller : CallerCtx)
    (sessionId : Nat) (hk : caller.isKernel = false)
    (ho : (s.tlsSessions sessionId).ownerDomain ≠ caller.domain) :
    (stepWholeOs s caller (.tlsKeyUpdate sessionId)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, hk, ho]

theorem platWirelessHandshake_hijack_denied (s : WholeOsState) (caller : CallerCtx)
    (sessionId : Nat) (useCnsa2 authOk : Bool) (secret : Nat)
    (hk : caller.isKernel = false)
    (ha : (s.tlsSessions sessionId).authenticated = true)
    (ho : (s.tlsSessions sessionId).ownerDomain ≠ caller.domain) :
    (stepWholeOs s caller (.platWirelessHandshake sessionId useCnsa2 authOk secret)).1 = .denied := by
  simp [stepWholeOs, stepPkgPermPlatOp, hk, ha, ho]

theorem pocketUsbcAttach_no_gesture_denied (s : WholeOsState) (caller : CallerCtx)
    (reqData : Bool) (hk : caller.isKernel = false) (hg : caller.isUserGesture = false) :
    (stepWholeOs s caller (.pocketUsbcAttach reqData)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, hk, hg]

theorem pocketEmergencyCall_no_gesture_denied (s : WholeOsState) (caller : CallerCtx)
    (active : Bool) (hk : caller.isKernel = false) (hg : caller.isUserGesture = false) :
    (stepWholeOs s caller (.pocketEmergencyCall active)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, hk, hg]

theorem pocketSetPrivateSpaceLock_unattested_unlock_denied (s : WholeOsState) (caller : CallerCtx)
    (hk : caller.isKernel = false) (hatt : caller.attestationValid = false) :
    (stepWholeOs s caller (.pocketSetPrivateSpaceLock false)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, hk, hatt]

theorem capOAuthCallback_cross_domain_denied (s : WholeOsState) (caller : CallerCtx)
    (nonce : Nat) (target : DomainId)
    (hk : caller.isKernel = false) (hd : caller.domain ≠ target) :
    (stepWholeOs s caller (.capOAuthCallback nonce target)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, hk, hd]

theorem halCpacrFpControl_zen_nonzero_denied (s : WholeOsState) (caller : CallerCtx)
    (fpen zen : Nat) (fpcrClean fpsrClean : Bool) (hzen : zen ≠ 0) :
    (stepWholeOs s caller (.halCpacrFpControl fpen zen fpcrClean fpsrClean)).1 = .denied := by
  simp [stepWholeOs, stepHalOp, hzen]

theorem halCpacrFpControl_fpen_01_10_denied (s : WholeOsState) (caller : CallerCtx)
    (fpen zen : Nat) (fpcrClean fpsrClean : Bool) (h0 : fpen ≠ 0) (h3 : fpen ≠ 3) :
    (stepWholeOs s caller (.halCpacrFpControl fpen zen fpcrClean fpsrClean)).1 = .denied := by
  simp [stepWholeOs, stepHalOp, h0, h3]

theorem halCpacrFpControl_dirty_res0_denied (s : WholeOsState) (caller : CallerCtx)
    (fpen zen : Nat) :
    (stepWholeOs s caller (.halCpacrFpControl fpen zen false true)).1 = .denied ∧
    (stepWholeOs s caller (.halCpacrFpControl fpen zen true false)).1 = .denied := by
  constructor <;> simp [stepWholeOs, stepHalOp]

theorem halCpacrFpControl_no_owner_enable_denied (s : WholeOsState) (caller : CallerCtx)
    (hno : s.fpOwnerValid = false) :
    (stepWholeOs s caller (.halCpacrFpControl 3 0 true true)).1 = .denied := by
  simp [stepWholeOs, stepHalOp, hno]

theorem halCpacrFpControl_unpriv_denied (s : WholeOsState) (caller : CallerCtx)
    (fpen zen : Nat) (fpcrClean fpsrClean : Bool)
    (hk : caller.isKernel = false) (hh : caller.isHalInit = false) :
    (stepWholeOs s caller (.halCpacrFpControl fpen zen fpcrClean fpsrClean)).1 = .denied := by
  simp [stepWholeOs, stepHalOp, hk, hh]

theorem kernEl0FpTrap_bad_iss_denied (s : WholeOsState) (caller : CallerCtx)
    (slot tag : Nat) :
    (stepWholeOs s caller (.kernEl0FpTrap slot false tag)).1 = .denied := by
  simp [stepWholeOs, stepKernOp]

theorem kernEl0FpTrap_unmigrated_denied (s : WholeOsState) (caller : CallerCtx)
    (slot tag : Nat)
    (hnotSame : s.fpOwnerValid = false ∨ s.fpOwnerSlot ≠ slot ∨ s.fpOwnerDomain ≠ s.foregroundDomain)
    (hunmig : (s.fpBanks slot).migrated = false) :
    (stepWholeOs s caller (.kernEl0FpTrap slot true tag)).1 = .denied := by
  rcases hnotSame with h | h | h <;> simp [stepWholeOs, stepKernOp, h, hunmig]

theorem kernEl0FpTrap_unpriv_denied (s : WholeOsState) (caller : CallerCtx)
    (slot : Nat) (iss : Bool) (tag : Nat) (hk : caller.isKernel = false) :
    (stepWholeOs s caller (.kernEl0FpTrap slot iss tag)).1 = .denied := by
  simp [stepWholeOs, stepKernOp, hk]

end BraceWholeOs
