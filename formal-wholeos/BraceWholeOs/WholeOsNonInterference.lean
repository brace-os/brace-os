import BraceWholeOs.WholeOsStateAndOps

set_option autoImplicit false

namespace BraceWholeOs

def slotObsEquiv (obs : DomainId) (a b : MemSlot) : Prop :=
  a.owner = b.owner ∧
  a.allocated = b.allocated ∧
  a.inFlightDma = b.inFlightDma ∧
  a.dmaStreamId = b.dmaStreamId ∧
  a.dmaEpoch = b.dmaEpoch ∧
  a.prot = b.prot ∧
  a.maxProt = b.maxProt ∧
  a.isCowRo = b.isCowRo ∧
  (a.owner = obs -> a.zeroed = b.zeroed ∧ a.secretTag = b.secretTag)

theorem slotObsEquiv_refl (obs : DomainId) (a : MemSlot) : slotObsEquiv obs a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem slotObsEquiv_symm (obs : DomainId) (a b : MemSlot)
    (h : slotObsEquiv obs a b) : slotObsEquiv obs b a := by
  rcases h with ⟨ho, ha, hi, hs, he, hp, hm, hc, hsec⟩
  refine ⟨ho.symm, ha.symm, hi.symm, hs.symm, he.symm, hp.symm, hm.symm, hc.symm, ?_⟩
  intro hb
  have ha' : a.owner = obs := ho.trans hb
  exact ⟨(hsec ha').1.symm, (hsec ha').2.symm⟩

theorem slotObsEquiv_trans (obs : DomainId) (a b c : MemSlot)
    (h1 : slotObsEquiv obs a b) (h2 : slotObsEquiv obs b c) : slotObsEquiv obs a c := by
  rcases h1 with ⟨ho1, ha1, hi1, hs1, he1, hp1, hm1, hc1, hsec1⟩
  rcases h2 with ⟨ho2, ha2, hi2, hs2, he2, hp2, hm2, hc2, hsec2⟩
  refine ⟨ho1.trans ho2, ha1.trans ha2, hi1.trans hi2, hs1.trans hs2,
    he1.trans he2, hp1.trans hp2, hm1.trans hm2, hc1.trans hc2, ?_⟩
  intro ha
  have hb : b.owner = obs := ho1.symm.trans ha
  exact ⟨(hsec1 ha).1.trans (hsec2 hb).1, (hsec1 ha).2.trans (hsec2 hb).2⟩

def vaultObsEquiv (a b : VaultSlot) : Prop :=
  a.active = b.active ∧
  a.isCe = b.isCe ∧
  a.capGen = b.capGen ∧
  a.nonceCounter = b.nonceCounter ∧
  a.ownerDomain = b.ownerDomain

theorem vaultObsEquiv_refl (a : VaultSlot) : vaultObsEquiv a a :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vaultObsEquiv_symm (a b : VaultSlot) (h : vaultObsEquiv a b) : vaultObsEquiv b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem vaultObsEquiv_trans (a b c : VaultSlot)
    (h1 : vaultObsEquiv a b) (h2 : vaultObsEquiv b c) : vaultObsEquiv a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

def tlsObsEquiv (a b : TlsSession) : Prop :=
  a.cnsa2Suite = b.cnsa2Suite ∧
  a.authenticated = b.authenticated ∧
  a.epoch = b.epoch ∧
  a.aborted = b.aborted ∧
  a.ownerDomain = b.ownerDomain

theorem tlsObsEquiv_refl (a : TlsSession) : tlsObsEquiv a a :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem tlsObsEquiv_symm (a b : TlsSession) (h : tlsObsEquiv a b) : tlsObsEquiv b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem tlsObsEquiv_trans (a b c : TlsSession)
    (h1 : tlsObsEquiv a b) (h2 : tlsObsEquiv b c) : tlsObsEquiv a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

def parcelObsEquiv (obs : DomainId) (a b : Option BinderParcel) : Prop :=
  match a, b with
  | none, none => True
  | some x, some y =>
    x.sender = y.sender ∧
    x.targetService = y.targetService ∧
    x.targetDomain = y.targetDomain ∧
    x.payloadSlot = y.payloadSlot ∧
    x.delivered = y.delivered ∧
    (x.sender = obs ∨ x.targetDomain = obs -> x.secretTag = y.secretTag)
  | _, _ => False

theorem parcelObsEquiv_refl (obs : DomainId) (a : Option BinderParcel) :
    parcelObsEquiv obs a a := by
  cases a with
  | none => trivial
  | some x => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem parcelObsEquiv_symm (obs : DomainId) (a b : Option BinderParcel)
    (h : parcelObsEquiv obs a b) : parcelObsEquiv obs b a := by
  cases a <;> cases b
  · trivial
  · exact h.elim
  · exact h.elim
  · rcases h with ⟨hs, ht, hd, hp, hdel, hsec⟩
    refine ⟨hs.symm, ht.symm, hd.symm, hp.symm, hdel.symm, ?_⟩
    intro hor
    rcases hor with hy | hy
    · exact (hsec (Or.inl (hs.trans hy))).symm
    · exact (hsec (Or.inr (hd.trans hy))).symm

theorem parcelObsEquiv_trans (obs : DomainId) (a b c : Option BinderParcel)
    (h1 : parcelObsEquiv obs a b) (h2 : parcelObsEquiv obs b c) :
    parcelObsEquiv obs a c := by
  cases a <;> cases b <;> cases c
  · trivial
  · exact h2.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · rcases h1 with ⟨hs1, ht1, hd1, hp1, hdel1, hsec1⟩
    rcases h2 with ⟨hs2, ht2, hd2, hp2, hdel2, hsec2⟩
    refine ⟨hs1.trans hs2, ht1.trans ht2, hd1.trans hd2,
      hp1.trans hp2, hdel1.trans hdel2, ?_⟩
    intro hor
    rcases hor with hx | hx
    · exact (hsec1 (Or.inl hx)).trans (hsec2 (Or.inl (hs1.symm.trans hx)))
    · exact (hsec1 (Or.inr hx)).trans (hsec2 (Or.inr (hd1.symm.trans hx)))

def originObsEquiv (obs : DomainId) (a b : Option WebOrigin) : Prop :=
  match a, b with
  | none, none => True
  | some x, some y =>
    x.originId = y.originId ∧
    x.boundDomain = y.boundDomain ∧
    x.wxClean = y.wxClean ∧
    (x.boundDomain = obs -> x.originSecret = y.originSecret)
  | _, _ => False

theorem originObsEquiv_refl (obs : DomainId) (a : Option WebOrigin) :
    originObsEquiv obs a a := by
  cases a with
  | none => trivial
  | some x => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem originObsEquiv_symm (obs : DomainId) (a b : Option WebOrigin)
    (h : originObsEquiv obs a b) : originObsEquiv obs b a := by
  cases a <;> cases b
  · trivial
  · exact h.elim
  · exact h.elim
  · rcases h with ⟨hi, hb, hw, hs⟩
    exact ⟨hi.symm, hb.symm, hw.symm, fun hby => (hs (hb.trans hby)).symm⟩

theorem originObsEquiv_trans (obs : DomainId) (a b c : Option WebOrigin)
    (h1 : originObsEquiv obs a b) (h2 : originObsEquiv obs b c) :
    originObsEquiv obs a c := by
  cases a <;> cases b <;> cases c
  · trivial
  · exact h2.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · rcases h1 with ⟨hi1, hb1, hw1, hs1⟩
    rcases h2 with ⟨hi2, hb2, hw2, hs2⟩
    exact ⟨hi1.trans hi2, hb1.trans hb2, hw1.trans hw2,
      fun hx => (hs1 hx).trans (hs2 (hb1.symm.trans hx))⟩

def pipeObsEquiv (obs : DomainId) (s1 s2 : WholeOsState) : Prop :=
  s1.pipeBufOwner = s2.pipeBufOwner ∧
  s1.pipeOpen = s2.pipeOpen ∧
  s1.pipeUnread = s2.pipeUnread ∧
  (s1.pipeBufOwner = obs ->
    s1.pipeBufZeroed = s2.pipeBufZeroed ∧
    s1.pipeSecretTag = s2.pipeSecretTag)

theorem pipeObsEquiv_refl (obs : DomainId) (s : WholeOsState) :
    pipeObsEquiv obs s s :=
  ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem pipeObsEquiv_symm (obs : DomainId) (s1 s2 : WholeOsState)
    (h : pipeObsEquiv obs s1 s2) : pipeObsEquiv obs s2 s1 := by
  rcases h with ⟨ho, hop, hu, hs⟩
  refine ⟨ho.symm, hop.symm, hu.symm, ?_⟩
  intro h2
  have h1 : s1.pipeBufOwner = obs := ho.trans h2
  exact ⟨(hs h1).1.symm, (hs h1).2.symm⟩

theorem pipeObsEquiv_trans (obs : DomainId) (s1 s2 s3 : WholeOsState)
    (h1 : pipeObsEquiv obs s1 s2) (h2 : pipeObsEquiv obs s2 s3) :
    pipeObsEquiv obs s1 s3 := by
  rcases h1 with ⟨ho1, hop1, hu1, hs1⟩
  rcases h2 with ⟨ho2, hop2, hu2, hs2⟩
  refine ⟨ho1.trans ho2, hop1.trans hop2, hu1.trans hu2, ?_⟩
  intro h
  have h' : s2.pipeBufOwner = obs := ho1.symm.trans h
  exact ⟨(hs1 h).1.trans (hs2 h').1, (hs1 h).2.trans (hs2 h').2⟩

def fpBankObsEquiv (obs : DomainId) (a b : FpBankEntry) : Prop :=
  a.owner = b.owner ∧
  a.migrated = b.migrated ∧
  a.fpcrRes0Clean = b.fpcrRes0Clean ∧
  a.fpsrRes0Clean = b.fpsrRes0Clean ∧
  (a.owner = obs -> a.zeroed = b.zeroed ∧ a.secretTag = b.secretTag)

theorem fpBankObsEquiv_refl (obs : DomainId) (a : FpBankEntry) : fpBankObsEquiv obs a a :=
  ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem fpBankObsEquiv_symm (obs : DomainId) (a b : FpBankEntry)
    (h : fpBankObsEquiv obs a b) : fpBankObsEquiv obs b a := by
  rcases h with ⟨ho, hm, hfpcr, hfpsr, hsec⟩
  refine ⟨ho.symm, hm.symm, hfpcr.symm, hfpsr.symm, ?_⟩
  intro hb
  have ha : a.owner = obs := ho.trans hb
  exact ⟨(hsec ha).1.symm, (hsec ha).2.symm⟩

theorem fpBankObsEquiv_trans (obs : DomainId) (a b c : FpBankEntry)
    (h1 : fpBankObsEquiv obs a b) (h2 : fpBankObsEquiv obs b c) : fpBankObsEquiv obs a c := by
  rcases h1 with ⟨ho1, hm1, hc1, hs1, hsec1⟩
  rcases h2 with ⟨ho2, hm2, hc2, hs2, hsec2⟩
  refine ⟨ho1.trans ho2, hm1.trans hm2, hc1.trans hc2, hs1.trans hs2, ?_⟩
  intro ha
  have hb : b.owner = obs := ho1.symm.trans ha
  exact ⟨(hsec1 ha).1.trans (hsec2 hb).1, (hsec1 ha).2.trans (hsec2 hb).2⟩

structure obsEquiv (obs : DomainId) (s1 s2 : WholeOsState) : Prop where
  claimedBoardMask : s1.claimedBoardMask = s2.claimedBoardMask
  sctlrWxn : s1.sctlrWxn = s2.sctlrWxn
  sctlrSpanZero : s1.sctlrSpanZero = s2.sctlrSpanZero
  smmuBypassDisabled : s1.smmuBypassDisabled = s2.smmuBypassDisabled
  slots : ∀ i, slotObsEquiv obs (s1.slots i) (s2.slots i)
  pipe : pipeObsEquiv obs s1 s2
  caps : s1.caps = s2.caps
  nextGen : s1.nextGen = s2.nextGen
  serviceAlive : s1.serviceAlive = s2.serviceAlive
  binderParcels : ∀ i, parcelObsEquiv obs (s1.binderParcels i) (s2.binderParcels i)
  cnsa2Only : s1.cnsa2Only = s2.cnsa2Only
  activeClassicalCrypto : s1.activeClassicalCrypto = s2.activeClassicalCrypto
  lockState : s1.lockState = s2.lockState
  vaultSlots : ∀ k, vaultObsEquiv (s1.vaultSlots k) (s2.vaultSlots k)
  bootRollbackCounter : s1.bootRollbackCounter = s2.bootRollbackCounter
  tlsSessions : ∀ i, tlsObsEquiv (s1.tlsSessions i) (s2.tlsSessions i)
  pkgs : s1.pkgs = s2.pkgs
  foregroundDomain : s1.foregroundDomain = s2.foregroundDomain
  topSurfaceUnoccluded : s1.topSurfaceUnoccluded = s2.topSurfaceUnoccluded
  dwellMs : s1.dwellMs = s2.dwellMs
  privateSpaceLocked : s1.privateSpaceLocked = s2.privateSpaceLocked
  privateSpaceDomain : s1.privateSpaceDomain = s2.privateSpaceDomain
  usbcDataAllowed : s1.usbcDataAllowed = s2.usbcDataAllowed
  thermalEmergency : s1.thermalEmergency = s2.thermalEmergency
  emergencyCallActive : s1.emergencyCallActive = s2.emergencyCallActive
  a11yAttested : s1.a11yAttested = s2.a11yAttested
  leases : s1.leases = s2.leases
  origins : ∀ i, originObsEquiv obs (s1.origins i) (s2.origins i)
  spentOAuthNonces : s1.spentOAuthNonces = s2.spentOAuthNonces
  auditCounter : s1.auditCounter = s2.auditCounter
  observerLog : s1.observerLog obs = s2.observerLog obs
  cpacrFpen : s1.cpacrFpen = s2.cpacrFpen
  cpacrZen : s1.cpacrZen = s2.cpacrZen
  fpOwnerValid : s1.fpOwnerValid = s2.fpOwnerValid
  fpOwnerSlot : s1.fpOwnerSlot = s2.fpOwnerSlot
  fpOwnerDomain : s1.fpOwnerDomain = s2.fpOwnerDomain
  hwFp : (s1.fpOwnerValid = true ∧ s1.fpOwnerDomain = obs) ->
    s1.hwFpZeroed = s2.hwFpZeroed ∧ s1.hwFpSecretTag = s2.hwFpSecretTag
  fpBanks : ∀ i, fpBankObsEquiv obs (s1.fpBanks i) (s2.fpBanks i)

theorem obsEquiv_refl (obs : DomainId) (s : WholeOsState) : obsEquiv obs s s where
  claimedBoardMask := rfl
  sctlrWxn := rfl
  sctlrSpanZero := rfl
  smmuBypassDisabled := rfl
  slots := fun i => slotObsEquiv_refl obs (s.slots i)
  pipe := pipeObsEquiv_refl obs s
  caps := rfl
  nextGen := rfl
  serviceAlive := rfl
  binderParcels := fun i => parcelObsEquiv_refl obs (s.binderParcels i)
  cnsa2Only := rfl
  activeClassicalCrypto := rfl
  lockState := rfl
  vaultSlots := fun k => vaultObsEquiv_refl (s.vaultSlots k)
  bootRollbackCounter := rfl
  tlsSessions := fun i => tlsObsEquiv_refl (s.tlsSessions i)
  pkgs := rfl
  foregroundDomain := rfl
  topSurfaceUnoccluded := rfl
  dwellMs := rfl
  privateSpaceLocked := rfl
  privateSpaceDomain := rfl
  usbcDataAllowed := rfl
  thermalEmergency := rfl
  emergencyCallActive := rfl
  a11yAttested := rfl
  leases := rfl
  origins := fun i => originObsEquiv_refl obs (s.origins i)
  spentOAuthNonces := rfl
  auditCounter := rfl
  observerLog := rfl
  cpacrFpen := rfl
  cpacrZen := rfl
  fpOwnerValid := rfl
  fpOwnerSlot := rfl
  fpOwnerDomain := rfl
  hwFp := fun _ => ⟨rfl, rfl⟩
  fpBanks := fun i => fpBankObsEquiv_refl obs (s.fpBanks i)

theorem obsEquiv_symm (obs : DomainId) (s1 s2 : WholeOsState)
    (h : obsEquiv obs s1 s2) : obsEquiv obs s2 s1 where
  claimedBoardMask := h.claimedBoardMask.symm
  sctlrWxn := h.sctlrWxn.symm
  sctlrSpanZero := h.sctlrSpanZero.symm
  smmuBypassDisabled := h.smmuBypassDisabled.symm
  slots := fun i => slotObsEquiv_symm obs _ _ (h.slots i)
  pipe := pipeObsEquiv_symm obs _ _ h.pipe
  caps := h.caps.symm
  nextGen := h.nextGen.symm
  serviceAlive := h.serviceAlive.symm
  binderParcels := fun i => parcelObsEquiv_symm obs _ _ (h.binderParcels i)
  cnsa2Only := h.cnsa2Only.symm
  activeClassicalCrypto := h.activeClassicalCrypto.symm
  lockState := h.lockState.symm
  vaultSlots := fun k => vaultObsEquiv_symm _ _ (h.vaultSlots k)
  bootRollbackCounter := h.bootRollbackCounter.symm
  tlsSessions := fun i => tlsObsEquiv_symm _ _ (h.tlsSessions i)
  pkgs := h.pkgs.symm
  foregroundDomain := h.foregroundDomain.symm
  topSurfaceUnoccluded := h.topSurfaceUnoccluded.symm
  dwellMs := h.dwellMs.symm
  privateSpaceLocked := h.privateSpaceLocked.symm
  privateSpaceDomain := h.privateSpaceDomain.symm
  usbcDataAllowed := h.usbcDataAllowed.symm
  thermalEmergency := h.thermalEmergency.symm
  emergencyCallActive := h.emergencyCallActive.symm
  a11yAttested := h.a11yAttested.symm
  leases := h.leases.symm
  origins := fun i => originObsEquiv_symm obs _ _ (h.origins i)
  spentOAuthNonces := h.spentOAuthNonces.symm
  auditCounter := h.auditCounter.symm
  observerLog := h.observerLog.symm
  cpacrFpen := h.cpacrFpen.symm
  cpacrZen := h.cpacrZen.symm
  fpOwnerValid := h.fpOwnerValid.symm
  fpOwnerSlot := h.fpOwnerSlot.symm
  fpOwnerDomain := h.fpOwnerDomain.symm
  hwFp := fun ⟨hv, hd⟩ =>
    let r := h.hwFp ⟨h.fpOwnerValid.symm ▸ hv, h.fpOwnerDomain.symm ▸ hd⟩
    ⟨r.1.symm, r.2.symm⟩
  fpBanks := fun i => fpBankObsEquiv_symm obs _ _ (h.fpBanks i)

theorem obsEquiv_trans (obs : DomainId) (s1 s2 s3 : WholeOsState)
    (h1 : obsEquiv obs s1 s2) (h2 : obsEquiv obs s2 s3) : obsEquiv obs s1 s3 where
  claimedBoardMask := h1.claimedBoardMask.trans h2.claimedBoardMask
  sctlrWxn := h1.sctlrWxn.trans h2.sctlrWxn
  sctlrSpanZero := h1.sctlrSpanZero.trans h2.sctlrSpanZero
  smmuBypassDisabled := h1.smmuBypassDisabled.trans h2.smmuBypassDisabled
  slots := fun i => slotObsEquiv_trans obs _ _ _ (h1.slots i) (h2.slots i)
  pipe := pipeObsEquiv_trans obs _ _ _ h1.pipe h2.pipe
  caps := h1.caps.trans h2.caps
  nextGen := h1.nextGen.trans h2.nextGen
  serviceAlive := h1.serviceAlive.trans h2.serviceAlive
  binderParcels := fun i => parcelObsEquiv_trans obs _ _ _ (h1.binderParcels i) (h2.binderParcels i)
  cnsa2Only := h1.cnsa2Only.trans h2.cnsa2Only
  activeClassicalCrypto := h1.activeClassicalCrypto.trans h2.activeClassicalCrypto
  lockState := h1.lockState.trans h2.lockState
  vaultSlots := fun k => vaultObsEquiv_trans _ _ _ (h1.vaultSlots k) (h2.vaultSlots k)
  bootRollbackCounter := h1.bootRollbackCounter.trans h2.bootRollbackCounter
  tlsSessions := fun i => tlsObsEquiv_trans _ _ _ (h1.tlsSessions i) (h2.tlsSessions i)
  pkgs := h1.pkgs.trans h2.pkgs
  foregroundDomain := h1.foregroundDomain.trans h2.foregroundDomain
  topSurfaceUnoccluded := h1.topSurfaceUnoccluded.trans h2.topSurfaceUnoccluded
  dwellMs := h1.dwellMs.trans h2.dwellMs
  privateSpaceLocked := h1.privateSpaceLocked.trans h2.privateSpaceLocked
  privateSpaceDomain := h1.privateSpaceDomain.trans h2.privateSpaceDomain
  usbcDataAllowed := h1.usbcDataAllowed.trans h2.usbcDataAllowed
  thermalEmergency := h1.thermalEmergency.trans h2.thermalEmergency
  emergencyCallActive := h1.emergencyCallActive.trans h2.emergencyCallActive
  a11yAttested := h1.a11yAttested.trans h2.a11yAttested
  leases := h1.leases.trans h2.leases
  origins := fun i => originObsEquiv_trans obs _ _ _ (h1.origins i) (h2.origins i)
  spentOAuthNonces := h1.spentOAuthNonces.trans h2.spentOAuthNonces
  auditCounter := h1.auditCounter.trans h2.auditCounter
  observerLog := h1.observerLog.trans h2.observerLog
  cpacrFpen := h1.cpacrFpen.trans h2.cpacrFpen
  cpacrZen := h1.cpacrZen.trans h2.cpacrZen
  fpOwnerValid := h1.fpOwnerValid.trans h2.fpOwnerValid
  fpOwnerSlot := h1.fpOwnerSlot.trans h2.fpOwnerSlot
  fpOwnerDomain := h1.fpOwnerDomain.trans h2.fpOwnerDomain
  hwFp := fun ⟨hv, hd⟩ =>
    let r1 := h1.hwFp ⟨hv, hd⟩
    let r2 := h2.hwFp ⟨h1.fpOwnerValid ▸ hv, h1.fpOwnerDomain ▸ hd⟩
    ⟨r1.1.trans r2.1, r1.2.trans r2.2⟩
  fpBanks := fun i => fpBankObsEquiv_trans obs _ _ _ (h1.fpBanks i) (h2.fpBanks i)

theorem obsEquiv_switchForegroundCleanFp (obs : DomainId) (s1 s2 : WholeOsState)
    (target : DomainId) (heq : obsEquiv obs s1 s2) :
    obsEquiv obs (switchForegroundCleanFp s1 target) (switchForegroundCleanFp s2 target) := by
  unfold switchForegroundCleanFp
  have hcond : (s1.fpOwnerValid && s1.fpOwnerDomain != target) =
               (s2.fpOwnerValid && s2.fpOwnerDomain != target) := by
    rw [heq.fpOwnerValid, heq.fpOwnerDomain]
  rw [hcond]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    have h1 : s1.fpOwnerValid = true := heq.fpOwnerValid ▸ hc.1
    refine { heq with
      foregroundDomain := rfl
      cpacrFpen := rfl
      cpacrZen := rfl
      fpOwnerValid := rfl
      fpOwnerSlot := rfl
      fpOwnerDomain := rfl
      hwFp := fun _ => ⟨rfl, rfl⟩
      fpBanks := fun i => ?_ }
    rw [heq.fpOwnerSlot]
    by_cases hi : i = s2.fpOwnerSlot
    · subst hi
      simp only [updateFn, ↓reduceIte, fpBankObsEquiv]
      rcases heq.fpBanks s2.fpOwnerSlot with ⟨_, _, hfc, hfs, _⟩
      refine ⟨heq.fpOwnerDomain, trivial, hfc, hfs, ?_⟩
      intro hobs
      exact heq.hwFp ⟨h1, hobs⟩
    · simp only [updateFn, hi, ↓reduceIte]
      exact heq.fpBanks i
  · exact { heq with foregroundDomain := rfl, cpacrFpen := rfl, cpacrZen := rfl }

def slotIntegrityEquiv (vic : DomainId) (a b : MemSlot) : Prop :=
  ((a.allocated = true ∧ a.owner = vic) ∨ (b.allocated = true ∧ b.owner = vic)) -> a = b

theorem slotIntegrityEquiv_refl (vic : DomainId) (a : MemSlot) :
    slotIntegrityEquiv vic a a := fun _ => rfl

theorem slotIntegrityEquiv_symm (vic : DomainId) (a b : MemSlot)
    (h : slotIntegrityEquiv vic a b) : slotIntegrityEquiv vic b a :=
  fun hor => (h hor.symm).symm

theorem slotIntegrityEquiv_trans (vic : DomainId) (a b c : MemSlot)
    (h1 : slotIntegrityEquiv vic a b) (h2 : slotIntegrityEquiv vic b c) :
    slotIntegrityEquiv vic a c := by
  intro hor
  rcases hor with ha | hc
  · have hab := h1 (Or.inl ha)
    have hb : b.allocated = true ∧ b.owner = vic := hab ▸ ha
    exact hab.trans (h2 (Or.inl hb))
  · have hbc := h2 (Or.inr hc)
    have hb : b.allocated = true ∧ b.owner = vic := hbc.symm ▸ hc
    exact (h1 (Or.inr hb)).trans hbc

def capIntegrityEquiv (vic : DomainId) (a b : CapEntry) : Prop :=
  ((a.active = true ∧ a.targetDomain = vic) ∨ (b.active = true ∧ b.targetDomain = vic)) -> a = b

theorem capIntegrityEquiv_refl (vic : DomainId) (a : CapEntry) :
    capIntegrityEquiv vic a a := fun _ => rfl

theorem capIntegrityEquiv_symm (vic : DomainId) (a b : CapEntry)
    (h : capIntegrityEquiv vic a b) : capIntegrityEquiv vic b a :=
  fun hor => (h hor.symm).symm

theorem capIntegrityEquiv_trans (vic : DomainId) (a b c : CapEntry)
    (h1 : capIntegrityEquiv vic a b) (h2 : capIntegrityEquiv vic b c) :
    capIntegrityEquiv vic a c := by
  intro hor
  rcases hor with ha | hc
  · have hab := h1 (Or.inl ha)
    have hb : b.active = true ∧ b.targetDomain = vic := hab ▸ ha
    exact hab.trans (h2 (Or.inl hb))
  · have hbc := h2 (Or.inr hc)
    have hb : b.active = true ∧ b.targetDomain = vic := hbc.symm ▸ hc
    exact (h1 (Or.inr hb)).trans hbc

def leaseIntegrityEquiv (vic : DomainId) (a b : ScopedLease) : Prop :=
  ((a.active = true ∧ a.ownerDomain = vic) ∨ (b.active = true ∧ b.ownerDomain = vic)) -> a = b

theorem leaseIntegrityEquiv_refl (vic : DomainId) (a : ScopedLease) :
    leaseIntegrityEquiv vic a a := fun _ => rfl

theorem leaseIntegrityEquiv_symm (vic : DomainId) (a b : ScopedLease)
    (h : leaseIntegrityEquiv vic a b) : leaseIntegrityEquiv vic b a :=
  fun hor => (h hor.symm).symm

theorem leaseIntegrityEquiv_trans (vic : DomainId) (a b c : ScopedLease)
    (h1 : leaseIntegrityEquiv vic a b) (h2 : leaseIntegrityEquiv vic b c) :
    leaseIntegrityEquiv vic a c := by
  intro hor
  rcases hor with ha | hc
  · have hab := h1 (Or.inl ha)
    have hb : b.active = true ∧ b.ownerDomain = vic := hab ▸ ha
    exact hab.trans (h2 (Or.inl hb))
  · have hbc := h2 (Or.inr hc)
    have hb : b.active = true ∧ b.ownerDomain = vic := hbc.symm ▸ hc
    exact (h1 (Or.inr hb)).trans hbc

def originIntegrityEquiv (vic : DomainId) (a b : Option WebOrigin) : Prop :=
  ((∃ o, a = some o ∧ o.boundDomain = vic) ∨ (∃ o, b = some o ∧ o.boundDomain = vic)) -> a = b

theorem originIntegrityEquiv_refl (vic : DomainId) (a : Option WebOrigin) :
    originIntegrityEquiv vic a a := fun _ => rfl

theorem originIntegrityEquiv_symm (vic : DomainId) (a b : Option WebOrigin)
    (h : originIntegrityEquiv vic a b) : originIntegrityEquiv vic b a :=
  fun hor => (h hor.symm).symm

theorem originIntegrityEquiv_trans (vic : DomainId) (a b c : Option WebOrigin)
    (h1 : originIntegrityEquiv vic a b) (h2 : originIntegrityEquiv vic b c) :
    originIntegrityEquiv vic a c := by
  intro hor
  rcases hor with ha | hc
  · have hab := h1 (Or.inl ha)
    have hb : ∃ o, b = some o ∧ o.boundDomain = vic := hab ▸ ha
    exact hab.trans (h2 (Or.inl hb))
  · have hbc := h2 (Or.inr hc)
    have hb : ∃ o, b = some o ∧ o.boundDomain = vic := hbc.symm ▸ hc
    exact (h1 (Or.inr hb)).trans hbc

def pipeIntegrityEquiv (vic : DomainId) (s1 s2 : WholeOsState) : Prop :=
  ((s1.pipeOpen = true ∧ s1.pipeBufOwner = vic) ∨
   (s2.pipeOpen = true ∧ s2.pipeBufOwner = vic)) ->
  s1.pipeBufOwner = s2.pipeBufOwner ∧
  s1.pipeBufZeroed = s2.pipeBufZeroed ∧
  s1.pipeUnread = s2.pipeUnread ∧
  s1.pipeOpen = s2.pipeOpen ∧
  s1.pipeSecretTag = s2.pipeSecretTag

theorem pipeIntegrityEquiv_refl (vic : DomainId) (s : WholeOsState) :
    pipeIntegrityEquiv vic s s :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pipeIntegrityEquiv_symm (vic : DomainId) (s1 s2 : WholeOsState)
    (h : pipeIntegrityEquiv vic s1 s2) : pipeIntegrityEquiv vic s2 s1 := by
  intro hor
  rcases h hor.symm with ⟨ho, hz, hu, hop, hs⟩
  exact ⟨ho.symm, hz.symm, hu.symm, hop.symm, hs.symm⟩

theorem pipeIntegrityEquiv_trans (vic : DomainId) (s1 s2 s3 : WholeOsState)
    (h1 : pipeIntegrityEquiv vic s1 s2) (h2 : pipeIntegrityEquiv vic s2 s3) :
    pipeIntegrityEquiv vic s1 s3 := by
  intro hor
  rcases hor with hs1 | hs3
  · rcases h1 (Or.inl hs1) with ⟨ho1, hz1, hu1, hop1, hsec1⟩
    have hs2 : s2.pipeOpen = true ∧ s2.pipeBufOwner = vic :=
      ⟨hop1.symm.trans hs1.1, ho1.symm.trans hs1.2⟩
    rcases h2 (Or.inl hs2) with ⟨ho2, hz2, hu2, hop2, hsec2⟩
    exact ⟨ho1.trans ho2, hz1.trans hz2, hu1.trans hu2, hop1.trans hop2, hsec1.trans hsec2⟩
  · rcases h2 (Or.inr hs3) with ⟨ho2, hz2, hu2, hop2, hsec2⟩
    have hs2 : s2.pipeOpen = true ∧ s2.pipeBufOwner = vic :=
      ⟨hop2.trans hs3.1, ho2.trans hs3.2⟩
    rcases h1 (Or.inr hs2) with ⟨ho1, hz1, hu1, hop1, hsec1⟩
    exact ⟨ho1.trans ho2, hz1.trans hz2, hu1.trans hu2, hop1.trans hop2, hsec1.trans hsec2⟩

def vaultIntegrityEquiv (vic : DomainId) (a b : VaultSlot) : Prop :=
  ((a.active = true ∧ a.ownerDomain = vic) ∨ (b.active = true ∧ b.ownerDomain = vic)) -> a = b

theorem vaultIntegrityEquiv_refl (vic : DomainId) (a : VaultSlot) :
    vaultIntegrityEquiv vic a a := fun _ => rfl

theorem vaultIntegrityEquiv_symm (vic : DomainId) (a b : VaultSlot)
    (h : vaultIntegrityEquiv vic a b) : vaultIntegrityEquiv vic b a :=
  fun hor => (h hor.symm).symm

theorem vaultIntegrityEquiv_trans (vic : DomainId) (a b c : VaultSlot)
    (h1 : vaultIntegrityEquiv vic a b) (h2 : vaultIntegrityEquiv vic b c) :
    vaultIntegrityEquiv vic a c := by
  intro hor
  rcases hor with ha | hc
  · have hab := h1 (Or.inl ha)
    have hb : b.active = true ∧ b.ownerDomain = vic := hab ▸ ha
    exact hab.trans (h2 (Or.inl hb))
  · have hbc := h2 (Or.inr hc)
    have hb : b.active = true ∧ b.ownerDomain = vic := hbc.symm ▸ hc
    exact (h1 (Or.inr hb)).trans hbc

def tlsIntegrityEquiv (vic : DomainId) (a b : TlsSession) : Prop :=
  ((a.authenticated = true ∧ a.ownerDomain = vic) ∨ (b.authenticated = true ∧ b.ownerDomain = vic)) -> a = b

theorem tlsIntegrityEquiv_refl (vic : DomainId) (a : TlsSession) :
    tlsIntegrityEquiv vic a a := fun _ => rfl

theorem tlsIntegrityEquiv_symm (vic : DomainId) (a b : TlsSession)
    (h : tlsIntegrityEquiv vic a b) : tlsIntegrityEquiv vic b a :=
  fun hor => (h hor.symm).symm

theorem tlsIntegrityEquiv_trans (vic : DomainId) (a b c : TlsSession)
    (h1 : tlsIntegrityEquiv vic a b) (h2 : tlsIntegrityEquiv vic b c) :
    tlsIntegrityEquiv vic a c := by
  intro hor
  rcases hor with ha | hc
  · have hab := h1 (Or.inl ha)
    have hb : b.authenticated = true ∧ b.ownerDomain = vic := hab ▸ ha
    exact hab.trans (h2 (Or.inl hb))
  · have hbc := h2 (Or.inr hc)
    have hb : b.authenticated = true ∧ b.ownerDomain = vic := hbc.symm ▸ hc
    exact (h1 (Or.inr hb)).trans hbc

def fpBankIntegrityEquiv (vic : DomainId) (a b : FpBankEntry) : Prop :=
  ((a.zeroed = false ∧ a.owner = vic) ∨ (b.zeroed = false ∧ b.owner = vic)) -> a = b

theorem fpBankIntegrityEquiv_refl (vic : DomainId) (a : FpBankEntry) :
    fpBankIntegrityEquiv vic a a := fun _ => rfl

theorem fpBankIntegrityEquiv_symm (vic : DomainId) (a b : FpBankEntry)
    (h : fpBankIntegrityEquiv vic a b) : fpBankIntegrityEquiv vic b a :=
  fun hor => (h hor.symm).symm

theorem fpBankIntegrityEquiv_trans (vic : DomainId) (a b c : FpBankEntry)
    (h1 : fpBankIntegrityEquiv vic a b) (h2 : fpBankIntegrityEquiv vic b c) :
    fpBankIntegrityEquiv vic a c := by
  intro hor
  rcases hor with ha | hc
  · have hab := h1 (Or.inl ha)
    have hb : b.zeroed = false ∧ b.owner = vic := hab ▸ ha
    exact hab.trans (h2 (Or.inl hb))
  · have hbc := h2 (Or.inr hc)
    have hb : b.zeroed = false ∧ b.owner = vic := hbc.symm ▸ hc
    exact (h1 (Or.inr hb)).trans hbc

def hwFpIntegrityEquiv (vic : DomainId) (s1 s2 : WholeOsState) : Prop :=
  ((s1.fpOwnerValid = true ∧ s1.fpOwnerDomain = vic) ∨
    (s2.fpOwnerValid = true ∧ s2.fpOwnerDomain = vic)) ->
    s1.fpOwnerValid = s2.fpOwnerValid ∧ s1.fpOwnerSlot = s2.fpOwnerSlot ∧
    s1.fpOwnerDomain = s2.fpOwnerDomain ∧ s1.hwFpZeroed = s2.hwFpZeroed ∧
    s1.hwFpSecretTag = s2.hwFpSecretTag ∧
    s1.cpacrFpen = s2.cpacrFpen ∧ s1.cpacrZen = s2.cpacrZen

theorem hwFpIntegrityEquiv_refl (vic : DomainId) (s : WholeOsState) :
    hwFpIntegrityEquiv vic s s :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hwFpIntegrityEquiv_symm (vic : DomainId) (s1 s2 : WholeOsState)
    (h : hwFpIntegrityEquiv vic s1 s2) : hwFpIntegrityEquiv vic s2 s1 := by
  intro hor
  have eqs := h hor.symm
  exact ⟨eqs.1.symm, eqs.2.1.symm, eqs.2.2.1.symm, eqs.2.2.2.1.symm,
    eqs.2.2.2.2.1.symm, eqs.2.2.2.2.2.1.symm, eqs.2.2.2.2.2.2.symm⟩

theorem hwFpIntegrityEquiv_trans (vic : DomainId) (s1 s2 s3 : WholeOsState)
    (h1 : hwFpIntegrityEquiv vic s1 s2) (h2 : hwFpIntegrityEquiv vic s2 s3) :
    hwFpIntegrityEquiv vic s1 s3 := by
  intro hor
  rcases hor with ha | hc
  · have e1 := h1 (Or.inl ha)
    have hb : s2.fpOwnerValid = true ∧ s2.fpOwnerDomain = vic :=
      ⟨e1.1.symm.trans ha.1, e1.2.2.1.symm.trans ha.2⟩
    have e2 := h2 (Or.inl hb)
    exact ⟨e1.1.trans e2.1, e1.2.1.trans e2.2.1, e1.2.2.1.trans e2.2.2.1,
      e1.2.2.2.1.trans e2.2.2.2.1, e1.2.2.2.2.1.trans e2.2.2.2.2.1,
      e1.2.2.2.2.2.1.trans e2.2.2.2.2.2.1, e1.2.2.2.2.2.2.trans e2.2.2.2.2.2.2⟩
  · have e2 := h2 (Or.inr hc)
    have hb : s2.fpOwnerValid = true ∧ s2.fpOwnerDomain = vic :=
      ⟨e2.1.trans hc.1, e2.2.2.1.trans hc.2⟩
    have e1 := h1 (Or.inr hb)
    exact ⟨e1.1.trans e2.1, e1.2.1.trans e2.2.1, e1.2.2.1.trans e2.2.2.1,
      e1.2.2.2.1.trans e2.2.2.2.1, e1.2.2.2.2.1.trans e2.2.2.2.2.1,
      e1.2.2.2.2.2.1.trans e2.2.2.2.2.2.1, e1.2.2.2.2.2.2.trans e2.2.2.2.2.2.2⟩

structure integrityEquiv (vic : DomainId) (s1 s2 : WholeOsState) : Prop where
  slots : ∀ i, slotIntegrityEquiv vic (s1.slots i) (s2.slots i)
  caps : ∀ i, capIntegrityEquiv vic (s1.caps i) (s2.caps i)
  vaultSlots : ∀ k, vaultIntegrityEquiv vic (s1.vaultSlots k) (s2.vaultSlots k)
  tlsSessions : ∀ i, tlsIntegrityEquiv vic (s1.tlsSessions i) (s2.tlsSessions i)
  pkgs : s1.pkgs = s2.pkgs
  leases : ∀ i, leaseIntegrityEquiv vic (s1.leases i) (s2.leases i)
  origins : ∀ i, originIntegrityEquiv vic (s1.origins i) (s2.origins i)
  pipe : pipeIntegrityEquiv vic s1 s2
  fpBanks : ∀ i, fpBankIntegrityEquiv vic (s1.fpBanks i) (s2.fpBanks i)
  hwFp : hwFpIntegrityEquiv vic s1 s2
  observerLog : s1.observerLog vic = s2.observerLog vic

theorem integrityEquiv_refl (vic : DomainId) (s : WholeOsState) :
    integrityEquiv vic s s where
  slots := fun i => slotIntegrityEquiv_refl vic (s.slots i)
  caps := fun i => capIntegrityEquiv_refl vic (s.caps i)
  vaultSlots := fun k => vaultIntegrityEquiv_refl vic (s.vaultSlots k)
  tlsSessions := fun i => tlsIntegrityEquiv_refl vic (s.tlsSessions i)
  pkgs := rfl
  leases := fun i => leaseIntegrityEquiv_refl vic (s.leases i)
  origins := fun i => originIntegrityEquiv_refl vic (s.origins i)
  pipe := pipeIntegrityEquiv_refl vic s
  fpBanks := fun i => fpBankIntegrityEquiv_refl vic (s.fpBanks i)
  hwFp := hwFpIntegrityEquiv_refl vic s
  observerLog := rfl

theorem integrityEquiv_symm (vic : DomainId) (s1 s2 : WholeOsState)
    (h : integrityEquiv vic s1 s2) : integrityEquiv vic s2 s1 where
  slots := fun i => slotIntegrityEquiv_symm vic _ _ (h.slots i)
  caps := fun i => capIntegrityEquiv_symm vic _ _ (h.caps i)
  vaultSlots := fun k => vaultIntegrityEquiv_symm vic _ _ (h.vaultSlots k)
  tlsSessions := fun i => tlsIntegrityEquiv_symm vic _ _ (h.tlsSessions i)
  pkgs := h.pkgs.symm
  leases := fun i => leaseIntegrityEquiv_symm vic _ _ (h.leases i)
  origins := fun i => originIntegrityEquiv_symm vic _ _ (h.origins i)
  pipe := pipeIntegrityEquiv_symm vic _ _ h.pipe
  fpBanks := fun i => fpBankIntegrityEquiv_symm vic _ _ (h.fpBanks i)
  hwFp := hwFpIntegrityEquiv_symm vic _ _ h.hwFp
  observerLog := h.observerLog.symm

theorem integrityEquiv_trans (vic : DomainId) (s1 s2 s3 : WholeOsState)
    (h1 : integrityEquiv vic s1 s2) (h2 : integrityEquiv vic s2 s3) :
    integrityEquiv vic s1 s3 where
  slots := fun i => slotIntegrityEquiv_trans vic _ _ _ (h1.slots i) (h2.slots i)
  caps := fun i => capIntegrityEquiv_trans vic _ _ _ (h1.caps i) (h2.caps i)
  vaultSlots := fun k => vaultIntegrityEquiv_trans vic _ _ _ (h1.vaultSlots k) (h2.vaultSlots k)
  tlsSessions := fun i => tlsIntegrityEquiv_trans vic _ _ _ (h1.tlsSessions i) (h2.tlsSessions i)
  pkgs := h1.pkgs.trans h2.pkgs
  leases := fun i => leaseIntegrityEquiv_trans vic _ _ _ (h1.leases i) (h2.leases i)
  origins := fun i => originIntegrityEquiv_trans vic _ _ _ (h1.origins i) (h2.origins i)
  pipe := pipeIntegrityEquiv_trans vic _ _ _ h1.pipe h2.pipe
  fpBanks := fun i => fpBankIntegrityEquiv_trans vic _ _ _ (h1.fpBanks i) (h2.fpBanks i)
  hwFp := hwFpIntegrityEquiv_trans vic _ _ _ h1.hwFp h2.hwFp
  observerLog := h1.observerLog.trans h2.observerLog

theorem obsEquiv_updateSlotFn (obs : DomainId) (f1 f2 : Nat -> MemSlot) (slot : Nat)
    (v1 v2 : MemSlot)
    (hslots : ∀ i, slotObsEquiv obs (f1 i) (f2 i))
    (hv : slotObsEquiv obs v1 v2) :
    ∀ i, slotObsEquiv obs (updateFn f1 slot v1 i) (updateFn f2 slot v2 i) := by
  intro i
  by_cases h : i = slot
  · subst h; simp [updateFn, hv]
  · simp [updateFn, h, hslots i]

theorem obsEquiv_updateSlot (obs : DomainId) (s1 s2 : WholeOsState) (slot : Nat)
    (v1 v2 : MemSlot)
    (hslots : ∀ i, slotObsEquiv obs (s1.slots i) (s2.slots i))
    (hv : slotObsEquiv obs v1 v2) :
    ∀ i, slotObsEquiv obs (updateFn s1.slots slot v1 i) (updateFn s2.slots slot v2 i) :=
  obsEquiv_updateSlotFn obs s1.slots s2.slots slot v1 v2 hslots hv

theorem obsEquiv_updateVault (f1 f2 : Nat -> VaultSlot) (k : Nat) (v1 v2 : VaultSlot)
    (hf : ∀ i, vaultObsEquiv (f1 i) (f2 i))
    (hv : vaultObsEquiv v1 v2) :
    ∀ i, vaultObsEquiv (updateFn f1 k v1 i) (updateFn f2 k v2 i) := by
  intro i
  by_cases h : i = k
  · subst h; simp [updateFn, hv]
  · simp [updateFn, h, hf i]

theorem obsEquiv_updateTls (f1 f2 : Nat -> TlsSession) (id : Nat) (v1 v2 : TlsSession)
    (hf : ∀ i, tlsObsEquiv (f1 i) (f2 i))
    (hv : tlsObsEquiv v1 v2) :
    ∀ i, tlsObsEquiv (updateFn f1 id v1 i) (updateFn f2 id v2 i) := by
  intro i
  by_cases h : i = id
  · subst h; simp [updateFn, hv]
  · simp [updateFn, h, hf i]

theorem obsEquiv_updateOrigin (obs : DomainId) (f1 f2 : Nat -> Option WebOrigin) (id : Nat)
    (v1 v2 : Option WebOrigin)
    (hf : ∀ i, originObsEquiv obs (f1 i) (f2 i))
    (hv : originObsEquiv obs v1 v2) :
    ∀ i, originObsEquiv obs (updateFn f1 id v1 i) (updateFn f2 id v2 i) := by
  intro i
  by_cases h : i = id
  · subst h; simp [updateFn, hv]
  · simp [updateFn, h, hf i]

theorem obsEquiv_updateParcel (obs : DomainId) (f1 f2 : Nat -> Option BinderParcel) (id : Nat)
    (v1 v2 : Option BinderParcel)
    (hf : ∀ i, parcelObsEquiv obs (f1 i) (f2 i))
    (hv : parcelObsEquiv obs v1 v2) :
    ∀ i, parcelObsEquiv obs (updateFn f1 id v1 i) (updateFn f2 id v2 i) := by
  intro i
  by_cases h : i = id
  · subst h; simp [updateFn, hv]
  · simp [updateFn, h, hf i]

theorem obsEquiv_clearParcelsForSlot (obs : DomainId)
    (ps1 ps2 : Nat -> Option BinderParcel) (slot : Nat)
    (hps : ∀ i, parcelObsEquiv obs (ps1 i) (ps2 i)) :
    ∀ i, parcelObsEquiv obs (clearParcelsForSlot ps1 slot i) (clearParcelsForSlot ps2 slot i) := by
  intro i
  have hi := hps i
  unfold clearParcelsForSlot
  cases h1 : ps1 i with
  | none =>
    cases h2 : ps2 i with
    | none => trivial
    | some p2 => simp [h1, h2, parcelObsEquiv] at hi
  | some p1 =>
    cases h2 : ps2 i with
    | none => simp [h1, h2, parcelObsEquiv] at hi
    | some p2 =>
      simp only [h1, h2, parcelObsEquiv] at hi
      rcases hi with ⟨hs, ht, hd, hp, hdel, hsec⟩
      by_cases hpslot : p2.payloadSlot = slot
      · simp [hp, hpslot, parcelObsEquiv]
      · simp only [hp, hpslot, ↓reduceIte, parcelObsEquiv]
        exact ⟨hs, ht, hd, trivial, hdel, hsec⟩

theorem obsEquiv_clearParcelsForService (obs : DomainId)
    (ps1 ps2 : Nat -> Option BinderParcel) (svc : Nat)
    (hps : ∀ i, parcelObsEquiv obs (ps1 i) (ps2 i)) :
    ∀ i, parcelObsEquiv obs (clearParcelsForService ps1 svc i) (clearParcelsForService ps2 svc i) := by
  intro i
  have hi := hps i
  unfold clearParcelsForService
  cases h1 : ps1 i with
  | none =>
    cases h2 : ps2 i with
    | none => trivial
    | some p2 => simp [h1, h2, parcelObsEquiv] at hi
  | some p1 =>
    cases h2 : ps2 i with
    | none => simp [h1, h2, parcelObsEquiv] at hi
    | some p2 =>
      simp only [h1, h2, parcelObsEquiv] at hi
      rcases hi with ⟨hs, ht, hd, hp, hdel, hsec⟩
      by_cases hsvc : p2.targetService = svc
      · simp [ht, hsvc, parcelObsEquiv]
      · simp only [ht, hsvc, ↓reduceIte, parcelObsEquiv]
        exact ⟨hs, trivial, hd, hp, hdel, hsec⟩

theorem integrityEquiv_updateSlot_non_vic (vic : DomainId) (f : Nat -> MemSlot)
    (slot : Nat) (v : MemSlot)
    (h1 : ¬ ((f slot).allocated = true ∧ (f slot).owner = vic))
    (h2 : ¬ (v.allocated = true ∧ v.owner = vic)) :
    ∀ i, slotIntegrityEquiv vic (f i) (updateFn f slot v i) := by
  intro i hor
  by_cases h : i = slot
  · subst h
    simp only [updateFn_same] at hor ⊢
    rcases hor with ha | hb
    · exact absurd ha h1
    · exact absurd hb h2
  · simp [updateFn_other _ _ _ _ h]

theorem integrityEquiv_updateCap_non_vic (vic : DomainId) (f : Nat -> CapEntry)
    (idx : Nat) (v : CapEntry)
    (h1 : ¬ ((f idx).active = true ∧ (f idx).targetDomain = vic))
    (h2 : ¬ (v.active = true ∧ v.targetDomain = vic)) :
    ∀ i, capIntegrityEquiv vic (f i) (updateFn f idx v i) := by
  intro i hor
  by_cases h : i = idx
  · subst h
    simp only [updateFn_same] at hor ⊢
    rcases hor with ha | hb
    · exact absurd ha h1
    · exact absurd hb h2
  · simp [updateFn_other _ _ _ _ h]

theorem integrityEquiv_updateLease_non_vic (vic : DomainId) (f : Nat -> ScopedLease)
    (idx : Nat) (v : ScopedLease)
    (h1 : ¬ ((f idx).active = true ∧ (f idx).ownerDomain = vic))
    (h2 : ¬ (v.active = true ∧ v.ownerDomain = vic)) :
    ∀ i, leaseIntegrityEquiv vic (f i) (updateFn f idx v i) := by
  intro i hor
  by_cases h : i = idx
  · subst h
    simp only [updateFn_same] at hor ⊢
    rcases hor with ha | hb
    · exact absurd ha h1
    · exact absurd hb h2
  · simp [updateFn_other _ _ _ _ h]

theorem integrityEquiv_updateOrigin_non_vic (vic : DomainId) (f : Nat -> Option WebOrigin)
    (idx : Nat) (v : Option WebOrigin)
    (h1 : ¬ (∃ o, f idx = some o ∧ o.boundDomain = vic))
    (h2 : ¬ (∃ o, v = some o ∧ o.boundDomain = vic)) :
    ∀ i, originIntegrityEquiv vic (f i) (updateFn f idx v i) := by
  intro i hor
  by_cases h : i = idx
  · subst h
    simp only [updateFn_same] at hor ⊢
    rcases hor with ha | hb
    · exact absurd ha h1
    · exact absurd hb h2
  · simp [updateFn_other _ _ _ _ h]

theorem integrityEquiv_updateVault_non_vic (vic : DomainId) (f : Nat -> VaultSlot)
    (idx : Nat) (v : VaultSlot)
    (h1 : ¬ ((f idx).active = true ∧ (f idx).ownerDomain = vic))
    (h2 : ¬ (v.active = true ∧ v.ownerDomain = vic)) :
    ∀ i, vaultIntegrityEquiv vic (f i) (updateFn f idx v i) := by
  intro i hor
  by_cases h : i = idx
  · subst h
    simp only [updateFn_same] at hor ⊢
    rcases hor with ha | hb
    · exact absurd ha h1
    · exact absurd hb h2
  · simp [updateFn_other _ _ _ _ h]

theorem integrityEquiv_updateTls_non_vic (vic : DomainId) (f : Nat -> TlsSession)
    (idx : Nat) (v : TlsSession)
    (h1 : ¬ ((f idx).authenticated = true ∧ (f idx).ownerDomain = vic))
    (h2 : ¬ (v.authenticated = true ∧ v.ownerDomain = vic)) :
    ∀ i, tlsIntegrityEquiv vic (f i) (updateFn f idx v i) := by
  intro i hor
  by_cases h : i = idx
  · subst h
    simp only [updateFn_same] at hor ⊢
    rcases hor with ha | hb
    · exact absurd ha h1
    · exact absurd hb h2
  · simp [updateFn_other _ _ _ _ h]

def unprivilegedAuthorized (obs : DomainId) (ctx : CallerCtx) (op : WholeOsOp) : Prop :=
  ctx.isKernel = false ∧
  ctx.isHalInit = false ∧
  match op with
  | .binderSendParcel _ _ _ targetDomain => ctx.domain = obs ∨ targetDomain ≠ obs
  | _ => True

theorem stepHalOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepHalOp s1 ctx op).1 = (stepHalOp s2 ctx op).1) ∧
    obsEquiv obs (stepHalOp s1 ctx op).2 (stepHalOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, hhal, _⟩
  cases op with
  | halDmaIo slot streamId epoch =>
    simp only [stepHalOp, hk, hhal, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, _, _, _, _⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated &&
      (s1.slots slot).inFlightDma && ((s1.slots slot).dmaStreamId == streamId) &&
      ((s1.slots slot).dmaEpoch == epoch) && decide (streamId > 0) && s1.smmuBypassDisabled) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated &&
      (s2.slots slot).inFlightDma && ((s2.slots slot).dmaStreamId == streamId) &&
      ((s2.slots slot).dmaEpoch == epoch) && decide (streamId > 0) && s2.smmuBypassDisabled) := by
      simp only [ho, ha, hi, hs, he, heq.smmuBypassDisabled]
    rw [hc]
    split
    · exact ⟨fun _ => congrArg WholeOsOutcome.okWithValue he,
        { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | halCacheMaint slot =>
    simp only [stepHalOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, _, _, _, _, _, _, _, _⟩
    rw [ho]
    split
    · exact ⟨fun _ => rfl, { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepHalOp, hk, hhal, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepHalOp, hk, hhal, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact heq

theorem stepKernOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepKernOp s1 ctx op).1 = (stepKernOp s2 ctx op).1) ∧
    obsEquiv obs (stepKernOp s1 ctx op).2 (stepKernOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, _, _⟩
  cases op with
  | kernFreeSlab slot =>
    simp only [stepKernOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, _, _, _, _, _, _⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated &&
      !(s1.slots slot).inFlightDma) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated &&
      !(s2.slots slot).inFlightDma) := by simp only [ho, ha, hi]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot emptyMemSlot emptyMemSlot
          heq.slots (slotObsEquiv_refl obs emptyMemSlot)
        binderParcels := obsEquiv_clearParcelsForSlot obs s1.binderParcels s2.binderParcels
          slot heq.binderParcels
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | kernDeriveCap parentIdx childIdx rightsMask maxProtWx =>
    simp only [stepKernOp, hk, Bool.false_or]
    have hcaps := heq.caps
    have hng := heq.nextGen
    have hc : ((s1.caps parentIdx).active && !(s1.caps childIdx).active &&
      (parentIdx != childIdx) && !maxProtWx &&
      ((rightsMask &&& (s1.caps parentIdx).rightsMask) == rightsMask) &&
      ((s1.caps parentIdx).targetDomain == ctx.domain)) =
      ((s2.caps parentIdx).active && !(s2.caps childIdx).active &&
      (parentIdx != childIdx) && !maxProtWx &&
      ((rightsMask &&& (s2.caps parentIdx).rightsMask) == rightsMask) &&
      ((s2.caps parentIdx).targetDomain == ctx.domain)) := by simp only [hcaps]
    rw [hc]
    split
    · exact ⟨fun _ => congrArg WholeOsOutcome.okWithValue hng, { heq with
        caps := by simp [hcaps, hng]
        nextGen := congrArg (· + 1) hng
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | kernMapPte slot prot =>
    simp only [stepKernOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, _, hm, hc0, hsec⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated &&
      !prot.isWx && prot.within (s1.slots slot).maxProt) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated &&
      !prot.isWx && prot.within (s2.slots slot).maxProt) := by simp only [ho, ha, hm]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ho, ha, hi, hs, he, rfl, hm, hc0, hsec⟩
    · exact ⟨fun _ => rfl, heq⟩
  | kernBreakPte slot =>
    simp only [stepKernOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, _, hm, hc0, hsec⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated) := by simp only [ho, ha]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ho, ha, hi, hs, he, rfl, hm, hc0, hsec⟩
    · exact ⟨fun _ => rfl, heq⟩
  | kernDmaSubmit slot streamId =>
    simp only [stepKernOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, _, he, hp, hm, hc0, hsec⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated &&
      !(s1.slots slot).inFlightDma && decide (streamId > 0) && s1.smmuBypassDisabled) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated &&
      !(s2.slots slot).inFlightDma && decide (streamId > 0) && s2.smmuBypassDisabled) := by
      simp only [ho, ha, hi, heq.smmuBypassDisabled]
    rw [hc]
    split
    · refine ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + 1) he), { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ho, ha, rfl, rfl, congrArg (· + 1) he, hp, hm, hc0, hsec⟩
    · exact ⟨fun _ => rfl, heq⟩
  | kernDmaComplete slot streamId epoch =>
    simp only [stepKernOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, hp, hm, hc0, hsec⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated && (s1.slots slot).inFlightDma &&
      ((s1.slots slot).dmaStreamId == streamId) && ((s1.slots slot).dmaEpoch == epoch)) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated && (s2.slots slot).inFlightDma &&
      ((s2.slots slot).dmaStreamId == streamId) && ((s2.slots slot).dmaEpoch == epoch)) := by
      simp only [ho, ha, hi, hs, he]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ho, ha, rfl, hs, he, hp, hm, hc0, hsec⟩
    · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepKernOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepKernOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact heq

theorem stepDriverMobileOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepDriverMobileOp s1 ctx op).1 = (stepDriverMobileOp s2 ctx op).1) ∧
    obsEquiv obs (stepDriverMobileOp s1 ctx op).2 (stepDriverMobileOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, hhal, _⟩
  cases op with
  | driverDmaRingStep slot streamId epoch =>
    simp only [stepDriverMobileOp, hk, hhal, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, _, _, _, _⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated &&
      (s1.slots slot).inFlightDma && ((s1.slots slot).dmaStreamId == streamId) &&
      ((s1.slots slot).dmaEpoch == epoch) && decide (streamId > 0) && s1.smmuBypassDisabled) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated &&
      (s2.slots slot).inFlightDma && ((s2.slots slot).dmaStreamId == streamId) &&
      ((s2.slots slot).dmaEpoch == epoch) && decide (streamId > 0) && s2.smmuBypassDisabled) := by
      simp only [ho, ha, hi, hs, he, heq.smmuBypassDisabled]
    rw [hc]
    split
    · exact ⟨fun _ => congrArg WholeOsOutcome.okWithValue he,
        { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | mobileDmaTransfer slot streamId epoch =>
    simp only [stepDriverMobileOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, _, _, _, hsec⟩
    have hc : (((s1.slots slot).owner == ctx.domain) && (s1.slots slot).allocated &&
      (s1.slots slot).inFlightDma && ((s1.slots slot).dmaStreamId == streamId) &&
      ((s1.slots slot).dmaEpoch == epoch) && decide (streamId > 0) && s1.smmuBypassDisabled) =
      (((s2.slots slot).owner == ctx.domain) && (s2.slots slot).allocated &&
      (s2.slots slot).inFlightDma && ((s2.slots slot).dmaStreamId == streamId) &&
      ((s2.slots slot).dmaEpoch == epoch) && decide (streamId > 0) && s2.smmuBypassDisabled) := by
      simp only [ho, ha, hi, hs, he, heq.smmuBypassDisabled]
    rw [hc]
    split
    · rename_i hcond
      constructor
      · intro hobs
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hown1 : (s1.slots slot).owner = obs := ho.trans (hcond.1.1.1.1.1.1.trans hobs)
        exact congrArg WholeOsOutcome.okWithValue (hsec hown1).2
      · exact { heq with auditCounter := congrArg (· + 1) heq.auditCounter }
    · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepDriverMobileOp, hk, hhal, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepDriverMobileOp, hk, hhal, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact heq

theorem stepLinuxOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepLinuxOp s1 ctx op).1 = (stepLinuxOp s2 ctx op).1) ∧
    obsEquiv obs (stepLinuxOp s1 ctx op).2 (stepLinuxOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, _, _⟩
  cases op with
  | linuxMmap slot prot maxProt =>
    simp only [stepLinuxOp]
    rcases heq.slots slot with ⟨_, ha, hi, _, _, _, _, _, _⟩
    have hc : (!(s1.slots slot).allocated && !(s1.slots slot).inFlightDma &&
      !prot.isWx && !maxProt.isWx && prot.within maxProt) =
      (!(s2.slots slot).allocated && !(s2.slots slot).inFlightDma &&
      !prot.isWx && !maxProt.isWx && prot.within maxProt) := by simp only [ha, hi]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots
          (slotObsEquiv_refl obs _)
        binderParcels := obsEquiv_clearParcelsForSlot obs s1.binderParcels s2.binderParcels
          slot heq.binderParcels
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | linuxMprotect slot newProt =>
    simp only [stepLinuxOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, _, hm, hc0, hsec⟩
    have hc : ((s1.slots slot).allocated && ((s1.slots slot).owner == ctx.domain) &&
      !newProt.isWx && newProt.within (s1.slots slot).maxProt) =
      ((s2.slots slot).allocated && ((s2.slots slot).owner == ctx.domain) &&
      !newProt.isWx && newProt.within (s2.slots slot).maxProt) := by simp only [ha, ho, hm]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ho, ha, hi, hs, he, rfl, hm, hc0, hsec⟩
    · exact ⟨fun _ => rfl, heq⟩
  | linuxFork srcSlot dstSlot childDomain =>
    simp only [stepLinuxOp, hk, Bool.false_or]
    rcases heq.slots srcSlot with ⟨ho1, ha1, hi1, hs1, he1, hp1, hm1, _, hsec1⟩
    rcases heq.slots dstSlot with ⟨_, ha2, hi2, _, _, _, _, _, _⟩
    have hc : (((s1.slots srcSlot).owner == ctx.domain) && (childDomain == ctx.domain) &&
      (s1.slots srcSlot).allocated && !(s1.slots dstSlot).allocated &&
      !(s1.slots dstSlot).inFlightDma && (srcSlot != dstSlot) &&
      !(s1.privateSpaceLocked && (childDomain == s1.privateSpaceDomain))) =
      (((s2.slots srcSlot).owner == ctx.domain) && (childDomain == ctx.domain) &&
      (s2.slots srcSlot).allocated && !(s2.slots dstSlot).allocated &&
      !(s2.slots dstSlot).inFlightDma && (srcSlot != dstSlot) &&
      !(s2.privateSpaceLocked && (childDomain == s2.privateSpaceDomain))) := by
      simp only [ho1, ha1, ha2, hi2, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at hcond
      have hsrcOwn : (s1.slots srcSlot).owner = ctx.domain := ho1.trans hcond.1.1.1.1.1.1
      have hchild : childDomain = ctx.domain := hcond.1.1.1.1.1.2
      have hsrcSlotEquiv : slotObsEquiv obs { s1.slots srcSlot with prot := { (s1.slots srcSlot).prot with w := false }, isCowRo := true }
          { s2.slots srcSlot with prot := { (s2.slots srcSlot).prot with w := false }, isCowRo := true } :=
        ⟨ho1, ha1, hi1, hs1, he1, by simp [hp1], hm1, rfl, hsec1⟩
      have hdstSlotEquiv : slotObsEquiv obs
          { owner := childDomain, allocated := true, zeroed := (s1.slots srcSlot).zeroed,
            secretTag := (s1.slots srcSlot).secretTag, inFlightDma := false, dmaStreamId := 0,
            dmaEpoch := 0, prot := { (s1.slots srcSlot).prot with w := false }, maxProt := (s1.slots srcSlot).maxProt, isCowRo := true }
          { owner := childDomain, allocated := true, zeroed := (s2.slots srcSlot).zeroed,
            secretTag := (s2.slots srcSlot).secretTag, inFlightDma := false, dmaStreamId := 0,
            dmaEpoch := 0, prot := { (s2.slots srcSlot).prot with w := false }, maxProt := (s2.slots srcSlot).maxProt, isCowRo := true } := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [hp1], hm1, rfl, ?_⟩
        intro hcObs
        have hsObs : (s1.slots srcSlot).owner = obs := hsrcOwn.trans (hchild.symm.trans hcObs)
        exact hsec1 hsObs
      refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlotFn obs _ _ dstSlot _ _
          (obsEquiv_updateSlot obs s1 s2 srcSlot _ _ heq.slots hsrcSlotEquiv) hdstSlotEquiv
        binderParcels := obsEquiv_clearParcelsForSlot obs s1.binderParcels s2.binderParcels
          dstSlot heq.binderParcels
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | linuxCowWriteFault slot =>
    simp only [stepLinuxOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, hp, hm, hc0, hsec⟩
    have hc : ((s1.slots slot).allocated && (s1.slots slot).isCowRo &&
      ((s1.slots slot).owner == ctx.domain) && (s1.slots slot).maxProt.w && !(s1.slots slot).prot.x) =
      ((s2.slots slot).allocated && (s2.slots slot).isCowRo &&
      ((s2.slots slot).owner == ctx.domain) && (s2.slots slot).maxProt.w && !(s2.slots slot).prot.x) := by
      simp only [ha, hc0, ho, hm, hp]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ho, ha, hi, hs, he, by simp [hp], hm, rfl, hsec⟩
    · exact ⟨fun _ => rfl, heq⟩
  | linuxPipeWrite secretTag len =>
    simp only [stepLinuxOp]
    rcases heq.pipe with ⟨hpo, hopen, hunr, _⟩
    have hc : (decide (len > 0) && (!s1.pipeOpen || (s1.pipeBufOwner == ctx.domain))) =
      (decide (len > 0) && (!s2.pipeOpen || (s2.pipeBufOwner == ctx.domain))) := by
      simp only [hopen, hpo]
    rw [hc]
    split
    · refine ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + len) hunr), { heq with
        pipe := ⟨rfl, rfl, congrArg (· + len) hunr, fun _ => ⟨rfl, rfl⟩⟩
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | linuxPipeRead len =>
    simp only [stepLinuxOp]
    rcases heq.pipe with ⟨hpo, hopen, hunr, hpsec⟩
    have hc : (s1.pipeOpen && (s1.pipeBufOwner == ctx.domain) && decide (len ≤ s1.pipeUnread)) =
      (s2.pipeOpen && (s2.pipeBufOwner == ctx.domain) && decide (len ≤ s2.pipeUnread)) := by
      simp only [hopen, hpo, hunr]
    rw [hc]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      constructor
      · intro hobs
        have hown1 : s1.pipeBufOwner = obs := hpo.trans (hcond.1.2.trans hobs)
        exact congrArg WholeOsOutcome.okWithValue (hpsec hown1).2
      · exact { heq with
          pipe := ⟨hpo, hopen, congrArg (· - len) hunr, fun h => ⟨(hpsec h).1, (hpsec h).2⟩⟩
          auditCounter := congrArg (· + 1) heq.auditCounter }
    · exact ⟨fun _ => rfl, heq⟩
  | linuxPipeClose =>
    simp only [stepLinuxOp, hk, Bool.false_or]
    rcases heq.pipe with ⟨hpo, hopen, _, _⟩
    have hc : (s1.pipeOpen && (s1.pipeBufOwner == ctx.domain)) =
      (s2.pipeOpen && (s2.pipeBufOwner == ctx.domain)) := by simp only [hopen, hpo]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        pipe := ⟨hpo, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | linuxSpliceCopy dstSlot len =>
    simp only [stepLinuxOp]
    rcases heq.pipe with ⟨hpo, hopen, hunr, hpsec⟩
    rcases heq.slots dstSlot with ⟨ho, ha, hi, hs, he, hp, hm, hc0, _⟩
    have hc : (s1.pipeOpen && (s1.pipeBufOwner == ctx.domain) && decide (len > 0) &&
      decide (len ≤ s1.pipeUnread) && (s1.slots dstSlot).allocated &&
      ((s1.slots dstSlot).owner == ctx.domain) && (s1.slots dstSlot).prot.w &&
      !(s1.slots dstSlot).inFlightDma) =
      (s2.pipeOpen && (s2.pipeBufOwner == ctx.domain) && decide (len > 0) &&
      decide (len ≤ s2.pipeUnread) && (s2.slots dstSlot).allocated &&
      ((s2.slots dstSlot).owner == ctx.domain) && (s2.slots dstSlot).prot.w &&
      !(s2.slots dstSlot).inFlightDma) := by
      simp only [hopen, hpo, hunr, ha, ho, hp, hi]
    rw [hc]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hpown1 : s1.pipeBufOwner = ctx.domain := hpo.trans hcond.1.1.1.1.1.1.2
      have hdown1 : (s1.slots dstSlot).owner = ctx.domain := ho.trans hcond.1.1.2
      refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 dstSlot _ _ heq.slots ?_
        pipe := ⟨hpo, hopen, congrArg (· - len) hunr, fun h => ⟨(hpsec h).1, (hpsec h).2⟩⟩
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      refine ⟨ho, ha, hi, hs, he, hp, hm, hc0, ?_⟩
      intro hownObs
      have hpObs : s1.pipeBufOwner = obs := hpown1.trans (hdown1.symm.trans hownObs)
      exact ⟨rfl, (hpsec hpObs).2⟩
    · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    exact ⟨fun _ => rfl, heq⟩

theorem stepSysDexOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepSysDexOp s1 ctx op).1 = (stepSysDexOp s2 ctx op).1) ∧
    obsEquiv obs (stepSysDexOp s1 ctx op).2 (stepSysDexOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, _, _⟩
  cases op with
  | fsCowCommit slot newSecretTag =>
    simp only [stepSysDexOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, hi, hs, he, hp, hm, _, _⟩
    have hc : ((s1.slots slot).allocated && ((s1.slots slot).owner == ctx.domain) &&
      !(s1.slots slot).inFlightDma) =
      ((s2.slots slot).allocated && ((s2.slots slot).owner == ctx.domain) &&
      !(s2.slots slot).inFlightDma) := by simp only [ha, ho, hi]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ho, ha, hi, hs, he, hp, hm, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨fun _ => rfl, heq⟩
  | netTcpTlsIo sessionId dataTag =>
    simp only [stepSysDexOp, hk, Bool.false_or]
    rcases heq.tlsSessions sessionId with ⟨hc0, ha, hep, hab, how⟩
    have hc : (((s1.tlsSessions sessionId).ownerDomain == ctx.domain) &&
      (s1.tlsSessions sessionId).authenticated && (s1.tlsSessions sessionId).cnsa2Suite &&
      !(s1.tlsSessions sessionId).aborted && s1.cnsa2Only && !s1.activeClassicalCrypto) =
      (((s2.tlsSessions sessionId).ownerDomain == ctx.domain) &&
      (s2.tlsSessions sessionId).authenticated && (s2.tlsSessions sessionId).cnsa2Suite &&
      !(s2.tlsSessions sessionId).aborted && s2.cnsa2Only && !s2.activeClassicalCrypto) := by
      simp only [how, ha, hc0, hab, heq.cnsa2Only, heq.activeClassicalCrypto]
    rw [hc]
    split
    · exact ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + dataTag) hep),
        { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | dexVerifyTranslate pkgId slot prot =>
    simp only [stepSysDexOp, hk, Bool.false_or]
    cases h1 : s1.pkgs pkgId with
    | none =>
      have h2 : s2.pkgs pkgId = none := (congrFun heq.pkgs pkgId).symm.trans h1
      simp only [h2]
      refine ⟨fun _ => trivial, ?_⟩
      exact heq
    | some pkg =>
      have h2 : s2.pkgs pkgId = some pkg := (congrFun heq.pkgs pkgId).symm.trans h1
      simp only [h2]
      rcases heq.slots slot with ⟨ho, ha, hi, hs, he, _, hm, hc0, hsec⟩
      have hc : (((s1.slots slot).owner == ctx.domain) && pkg.signerNonZero && pkg.isCnsa2MlDsa87 && !pkg.hasDexAtZero &&
        (s1.slots slot).allocated && !(s1.slots slot).inFlightDma &&
        !prot.isWx && prot.within (s1.slots slot).maxProt) =
        (((s2.slots slot).owner == ctx.domain) && pkg.signerNonZero && pkg.isCnsa2MlDsa87 && !pkg.hasDexAtZero &&
        (s2.slots slot).allocated && !(s2.slots slot).inFlightDma &&
        !prot.isWx && prot.within (s2.slots slot).maxProt) := by simp only [ho, ha, hi, hm]
      rw [hc]
      split
      · refine ⟨fun _ => rfl, { heq with
          slots := obsEquiv_updateSlot obs s1 s2 slot _ _ heq.slots ?_
          auditCounter := congrArg (· + 1) heq.auditCounter }⟩
        exact ⟨ho, ha, hi, hs, he, rfl, hm, hc0, hsec⟩
      · exact ⟨fun _ => rfl, heq⟩
  | dexGcAccess slot =>
    simp only [stepSysDexOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, ha, _, _, _, _, _, _, hsec⟩
    have hc : ((s1.slots slot).allocated && ((s1.slots slot).owner == ctx.domain)) =
      ((s2.slots slot).allocated && ((s2.slots slot).owner == ctx.domain)) := by simp only [ha, ho]
    rw [hc]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      constructor
      · intro hobs
        have h1 : (s1.slots slot).owner = obs := ho.trans (hcond.2.trans hobs)
        exact congrArg WholeOsOutcome.okWithValue (hsec h1).2
      · exact { heq with auditCounter := congrArg (· + 1) heq.auditCounter }
    · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepSysDexOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepSysDexOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact heq

theorem stepBinderOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepBinderOp s1 ctx op).1 = (stepBinderOp s2 ctx op).1) ∧
    obsEquiv obs (stepBinderOp s1 ctx op).2 (stepBinderOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, _, hop⟩
  cases op with
  | binderSendParcel parcelId serviceId payloadSlot targetDomain =>
    simp only [stepBinderOp, hk, Bool.false_or]
    rcases heq.slots payloadSlot with ⟨ho, ha, _, _, _, _, _, _, hsec⟩
    have hc : (s1.serviceAlive serviceId && (s1.slots payloadSlot).allocated &&
      ((s1.slots payloadSlot).owner == ctx.domain) &&
      !(s1.privateSpaceLocked && (targetDomain == s1.privateSpaceDomain))) =
      (s2.serviceAlive serviceId && (s2.slots payloadSlot).allocated &&
      ((s2.slots payloadSlot).owner == ctx.domain) &&
      !(s2.privateSpaceLocked && (targetDomain == s2.privateSpaceDomain))) := by
      simp only [heq.serviceAlive, ha, ho, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have h1 : (s1.slots payloadSlot).owner = ctx.domain := ho.trans hcond.1.2
      refine ⟨fun _ => rfl, { heq with
        binderParcels := obsEquiv_updateParcel obs s1.binderParcels s2.binderParcels parcelId
          _ _ heq.binderParcels ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro hor
      rcases hor with hs | ht
      · exact (hsec (h1.trans hs)).2
      · rcases hop with hdom | hne
        · exact (hsec (h1.trans hdom)).2
        · exact absurd ht hne
    · exact ⟨fun _ => rfl, heq⟩
  | binderReadParcel parcelId =>
    simp only [stepBinderOp, hk, Bool.false_or]
    have hp := heq.binderParcels parcelId
    cases h1 : s1.binderParcels parcelId with
    | none =>
      cases h2 : s2.binderParcels parcelId with
      | none => exact ⟨fun _ => rfl, heq⟩
      | some p2 => simp [h1, h2, parcelObsEquiv] at hp
    | some p1 =>
      cases h2 : s2.binderParcels parcelId with
      | none => simp [h1, h2, parcelObsEquiv] at hp
      | some p2 =>
        dsimp only
        simp only [h1, h2, parcelObsEquiv] at hp
        rcases hp with ⟨hs, ht, hd, hpl, hdel, hsec⟩
        have hc : (!p1.delivered && (ctx.domain == p1.targetDomain) && s1.serviceAlive p1.targetService &&
          !(s1.privateSpaceLocked && (p1.targetDomain == s1.privateSpaceDomain))) =
          (!p2.delivered && (ctx.domain == p2.targetDomain) && s2.serviceAlive p2.targetService &&
          !(s2.privateSpaceLocked && (p2.targetDomain == s2.privateSpaceDomain))) := by
          simp only [hdel, hd, ht, heq.serviceAlive, heq.privateSpaceLocked, heq.privateSpaceDomain]
        rw [hc]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have htd1 : ctx.domain = p1.targetDomain := hcond.1.1.2.trans hd.symm
          constructor
          · intro hobs
            have ht1 : p1.targetDomain = obs := htd1.symm.trans hobs
            exact congrArg WholeOsOutcome.okWithValue (hsec (Or.inr ht1))
          · refine { heq with
              binderParcels := obsEquiv_updateParcel obs s1.binderParcels s2.binderParcels parcelId
                (some { p1 with delivered := true }) (some { p2 with delivered := true })
                heq.binderParcels ?_
              auditCounter := congrArg (· + 1) heq.auditCounter }
            refine ⟨hs, ht, hd, hpl, rfl, ?_⟩
            intro hor
            exact hsec hor
        · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepBinderOp, hk, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepBinderOp, hk, Bool.false_eq_true, ↓reduceIte]
      exact heq

theorem stepSecTlsOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepSecTlsOp s1 ctx op).1 = (stepSecTlsOp s2 ctx op).1) ∧
    obsEquiv obs (stepSecTlsOp s1 ctx op).2 (stepSecTlsOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, _, _⟩
  cases op with
  | secCreateKey keyIdx isCe capGen keySecret =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepSecTlsOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepSecTlsOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact heq
  | secUseKeyAead keyIdx aad =>
    simp only [stepSecTlsOp]
    rcases heq.vaultSlots keyIdx with ⟨ha, hce, hcg, hn, how⟩
    have hc : ((s1.lockState != .emergencyWiped) && (s1.vaultSlots keyIdx).active &&
      (ctx.isKernel || ((s1.vaultSlots keyIdx).ownerDomain == ctx.domain)) &&
      (!(s1.vaultSlots keyIdx).isCe || (s1.lockState == .unlocked)) &&
      s1.cnsa2Only && !s1.activeClassicalCrypto && ((s1.vaultSlots keyIdx).capGen > 0)) =
      ((s2.lockState != .emergencyWiped) && (s2.vaultSlots keyIdx).active &&
      (ctx.isKernel || ((s2.vaultSlots keyIdx).ownerDomain == ctx.domain)) &&
      (!(s2.vaultSlots keyIdx).isCe || (s2.lockState == .unlocked)) &&
      s2.cnsa2Only && !s2.activeClassicalCrypto && ((s2.vaultSlots keyIdx).capGen > 0)) := by
      simp only [heq.lockState, ha, hce, how, heq.cnsa2Only, heq.activeClassicalCrypto, hcg]
    rw [hc]
    split
    · refine ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + aad) hn), { heq with
        vaultSlots := obsEquiv_updateVault s1.vaultSlots s2.vaultSlots keyIdx _ _
          heq.vaultSlots ?_
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      exact ⟨ha, hce, hcg, congrArg (· + 1) hn, how⟩
    · exact ⟨fun _ => rfl, heq⟩
  | secTransitionLock newState =>
    simp only [stepSecTlsOp, hk, Bool.false_or]
    have hc : ((s1.lockState != .emergencyWiped) && (newState != .emergencyWiped) &&
      ctx.isUserGesture) =
      ((s2.lockState != .emergencyWiped) && (newState != .emergencyWiped) &&
      ctx.isUserGesture) := by simp only [heq.lockState]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { heq with
        lockState := rfl
        usbcDataAllowed := by split <;> simp [heq.usbcDataAllowed]
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | secEmergencyWipe keyIdx slot =>
    simp only [stepSecTlsOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, _, hi, _, _, _, _, _, _⟩
    have hc : ((ctx.isUserGesture && ((s1.slots slot).owner == ctx.domain)) &&
      (s1.lockState != .emergencyWiped) && !(s1.slots slot).inFlightDma) =
      ((ctx.isUserGesture && ((s2.slots slot).owner == ctx.domain)) &&
      (s2.lockState != .emergencyWiped) && !(s2.slots slot).inFlightDma) := by
      simp only [ho, heq.lockState, hi]
    rw [hc]
    split
    · refine ⟨fun _ => rfl, { heq with
        lockState := rfl
        usbcDataAllowed := rfl
        vaultSlots := fun _ => vaultObsEquiv_refl emptyVaultSlot
        slots := obsEquiv_updateSlot obs s1 s2 slot emptyMemSlot emptyMemSlot
          heq.slots (slotObsEquiv_refl obs emptyMemSlot)
        binderParcels := obsEquiv_clearParcelsForSlot obs s1.binderParcels s2.binderParcels
          slot heq.binderParcels
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | tlsHandshakeSelect sessionId useCnsa2 authOk serverSecret =>
    simp only [stepSecTlsOp, hk]
    rcases heq.tlsSessions sessionId with ⟨_, ha, hep, _, how⟩
    have hc : (((!(s1.tlsSessions sessionId).authenticated && ((s1.tlsSessions sessionId).epoch == 0)) || false ||
      ((s1.tlsSessions sessionId).ownerDomain == ctx.domain)) &&
      useCnsa2 && authOk && s1.cnsa2Only && !s1.activeClassicalCrypto) =
      (((!(s2.tlsSessions sessionId).authenticated && ((s2.tlsSessions sessionId).epoch == 0)) || false ||
      ((s2.tlsSessions sessionId).ownerDomain == ctx.domain)) &&
      useCnsa2 && authOk && s2.cnsa2Only && !s2.activeClassicalCrypto) := by
      simp only [ha, hep, how, heq.cnsa2Only, heq.activeClassicalCrypto]
    rw [hc]
    split
    · refine ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + 1) hep), { heq with
        tlsSessions := obsEquiv_updateTls s1.tlsSessions s2.tlsSessions sessionId _ _
          heq.tlsSessions ⟨rfl, rfl, congrArg (· + 1) hep, rfl, by simp [ha, how]⟩
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | tlsAppData sessionId dataTag =>
    simp only [stepSecTlsOp, hk, Bool.false_or]
    rcases heq.tlsSessions sessionId with ⟨hc0, ha, hep, hab, how⟩
    have hc : (((s1.tlsSessions sessionId).ownerDomain == ctx.domain) &&
      (s1.tlsSessions sessionId).authenticated && (s1.tlsSessions sessionId).cnsa2Suite &&
      !(s1.tlsSessions sessionId).aborted && s1.cnsa2Only && !s1.activeClassicalCrypto) =
      (((s2.tlsSessions sessionId).ownerDomain == ctx.domain) &&
      (s2.tlsSessions sessionId).authenticated && (s2.tlsSessions sessionId).cnsa2Suite &&
      !(s2.tlsSessions sessionId).aborted && s2.cnsa2Only && !s2.activeClassicalCrypto) := by
      simp only [how, ha, hc0, hab, heq.cnsa2Only, heq.activeClassicalCrypto]
    rw [hc]
    split
    · exact ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + dataTag) hep),
        { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | tlsKeyUpdate sessionId =>
    simp only [stepSecTlsOp, hk, Bool.false_or]
    rcases heq.tlsSessions sessionId with ⟨hc0, ha, hep, hab, how⟩
    have hc : (((s1.tlsSessions sessionId).ownerDomain == ctx.domain) &&
      (s1.tlsSessions sessionId).authenticated && (s1.tlsSessions sessionId).cnsa2Suite &&
      !(s1.tlsSessions sessionId).aborted && s1.cnsa2Only && !s1.activeClassicalCrypto) =
      (((s2.tlsSessions sessionId).ownerDomain == ctx.domain) &&
      (s2.tlsSessions sessionId).authenticated && (s2.tlsSessions sessionId).cnsa2Suite &&
      !(s2.tlsSessions sessionId).aborted && s2.cnsa2Only && !s2.activeClassicalCrypto) := by
      simp only [how, ha, hc0, hab, heq.cnsa2Only, heq.activeClassicalCrypto]
    rw [hc]
    split
    · refine ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + 1) hep), { heq with
        tlsSessions := obsEquiv_updateTls s1.tlsSessions s2.tlsSessions sessionId _ _
          heq.tlsSessions ⟨hc0, ha, congrArg (· + 1) hep, hab, how⟩
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    exact ⟨fun _ => rfl, heq⟩

theorem stepPkgPermPlatOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepPkgPermPlatOp s1 ctx op).1 = (stepPkgPermPlatOp s2 ctx op).1) ∧
    obsEquiv obs (stepPkgPermPlatOp s1 ctx op).2 (stepPkgPermPlatOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, hhal, _⟩
  cases op with
  | pkgLocalInstall pkgId appId versionCode signerNonZero isCnsa2 hasDexAtZero =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepPkgPermPlatOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepPkgPermPlatOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact heq
  | permGrantScoped leaseId ownerDomain perm oneTime =>
    simp only [stepPkgPermPlatOp, hk, Bool.false_or]
    have hl := heq.leases
    have hc : ((ctx.isUserGesture && (ownerDomain == ctx.domain)) && !(s1.leases leaseId).active &&
      !(s1.privateSpaceLocked && (ownerDomain == s1.privateSpaceDomain))) =
      ((ctx.isUserGesture && (ownerDomain == ctx.domain)) && !(s2.leases leaseId).active &&
      !(s2.privateSpaceLocked && (ownerDomain == s2.privateSpaceDomain))) := by
      simp only [hl, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { heq with
        leases := by simp [hl]
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | permUseScoped leaseId =>
    simp only [stepPkgPermPlatOp]
    have hl := heq.leases
    have hc : ((s1.leases leaseId).active && ((s1.leases leaseId).ownerDomain == ctx.domain) &&
      !((s1.leases leaseId).oneTime && (s1.leases leaseId).used)) =
      ((s2.leases leaseId).active && ((s2.leases leaseId).ownerDomain == ctx.domain) &&
      !((s2.leases leaseId).oneTime && (s2.leases leaseId).used)) := by simp only [hl]
    rw [hc]
    split
    · have hot : (s1.leases leaseId).oneTime = (s2.leases leaseId).oneTime := by simp only [hl]
      rw [hot]
      split
      · exact ⟨fun _ => rfl, { heq with
          leases := by simp [hl]
          auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      · exact ⟨fun _ => rfl, { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | permBackgroundExit leaseId =>
    simp only [stepPkgPermPlatOp, hk, Bool.false_or]
    have hl := heq.leases
    have hc : ((s1.leases leaseId).active && ((s1.leases leaseId).ownerDomain == ctx.domain)) =
      ((s2.leases leaseId).active && ((s2.leases leaseId).ownerDomain == ctx.domain)) := by simp only [hl]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { heq with
        leases := by simp [hl]
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | platWirelessHandshake sessionId useCnsa2 authOk serverSecret =>
    simp only [stepPkgPermPlatOp, hk]
    rcases heq.tlsSessions sessionId with ⟨_, ha, hep, _, how⟩
    have hc : (((!(s1.tlsSessions sessionId).authenticated && ((s1.tlsSessions sessionId).epoch == 0)) || false ||
      ((s1.tlsSessions sessionId).ownerDomain == ctx.domain)) &&
      useCnsa2 && authOk && s1.cnsa2Only && !s1.activeClassicalCrypto) =
      (((!(s2.tlsSessions sessionId).authenticated && ((s2.tlsSessions sessionId).epoch == 0)) || false ||
      ((s2.tlsSessions sessionId).ownerDomain == ctx.domain)) &&
      useCnsa2 && authOk && s2.cnsa2Only && !s2.activeClassicalCrypto) := by
      simp only [ha, hep, how, heq.cnsa2Only, heq.activeClassicalCrypto]
    rw [hc]
    split
    · refine ⟨fun _ => congrArg WholeOsOutcome.okWithValue (congrArg (· + 1) hep), { heq with
        tlsSessions := obsEquiv_updateTls s1.tlsSessions s2.tlsSessions sessionId _ _
          heq.tlsSessions ⟨rfl, rfl, congrArg (· + 1) hep, rfl, by simp [ha, how]⟩
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | platImeInput targetDomain inputTag =>
    simp only [stepPkgPermPlatOp, hk, Bool.false_or]
    have hc : (ctx.isUserGesture && s1.topSurfaceUnoccluded &&
      !(s1.privateSpaceLocked && (targetDomain == s1.privateSpaceDomain))) =
      (ctx.isUserGesture && s2.topSurfaceUnoccluded &&
      !(s2.privateSpaceLocked && (targetDomain == s2.privateSpaceDomain))) := by
      simp only [heq.topSurfaceUnoccluded, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { obsEquiv_switchForegroundCleanFp obs s1 s2 targetDomain heq with
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | platPasskeyAutofill originId targetDomain =>
    simp only [stepPkgPermPlatOp, hk, Bool.false_or]
    have ho := heq.origins originId
    cases h1 : s1.origins originId with
    | none =>
      cases h2 : s2.origins originId with
      | none => exact ⟨fun _ => rfl, heq⟩
      | some o2 => simp [h1, h2, originObsEquiv] at ho
    | some o1 =>
      cases h2 : s2.origins originId with
      | none => simp [h1, h2, originObsEquiv] at ho
      | some o2 =>
        dsimp only
        simp only [h1, h2, originObsEquiv] at ho
        rcases ho with ⟨_, hb, hw, hsec⟩
        have hc : ((ctx.domain == targetDomain) && o1.wxClean && (o1.boundDomain == targetDomain) &&
          s1.topSurfaceUnoccluded && ctx.isUserGesture &&
          !(s1.privateSpaceLocked && (targetDomain == s1.privateSpaceDomain))) =
          ((ctx.domain == targetDomain) && o2.wxClean && (o2.boundDomain == targetDomain) &&
          s2.topSurfaceUnoccluded && ctx.isUserGesture &&
          !(s2.privateSpaceLocked && (targetDomain == s2.privateSpaceDomain))) := by
          simp only [hw, hb, heq.topSurfaceUnoccluded, heq.privateSpaceLocked, heq.privateSpaceDomain]
        rw [hc]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          constructor
          · intro hobs
            have hdt : ctx.domain = targetDomain := hcond.1.1.1.1.1
            have hb1 : o1.boundDomain = obs := hb.trans (hcond.1.1.1.2.trans (hdt.symm.trans hobs))
            exact congrArg WholeOsOutcome.okWithValue (hsec hb1)
          · exact { heq with auditCounter := congrArg (· + 1) heq.auditCounter }
        · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepPkgPermPlatOp, hhal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepPkgPermPlatOp, hhal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact heq

theorem stepPocketCapUiOp_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepPocketCapUiOp s1 ctx op).1 = (stepPocketCapUiOp s2 ctx op).1) ∧
    obsEquiv obs (stepPocketCapUiOp s1 ctx op).2 (stepPocketCapUiOp s2 ctx op).2 := by
  rcases hauth with ⟨hk, hhal, _⟩
  cases op with
  | pocketUsbcAttach requestData =>
    simp only [stepPocketCapUiOp, hk, Bool.false_or]
    have hc : (ctx.isUserGesture && (!requestData || (s1.lockState == .unlocked))) =
      (ctx.isUserGesture && (!requestData || (s2.lockState == .unlocked))) := by
      simp only [heq.lockState]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { heq with
        usbcDataAllowed := rfl
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | pocketEmergencyCall active =>
    simp only [stepPocketCapUiOp, hk, Bool.false_or]
    split
    · exact ⟨fun _ => rfl, { heq with
        emergencyCallActive := rfl
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | pocketSetPrivateSpaceLock locked =>
    simp only [stepPocketCapUiOp, hk, Bool.false_or]
    have hc : (ctx.isUserGesture && (locked || (ctx.attestationValid && (s1.lockState != .emergencyWiped)))) =
      (ctx.isUserGesture && (locked || (ctx.attestationValid && (s2.lockState != .emergencyWiped)))) := by
      simp only [heq.lockState]
    rw [hc]
    split
    · cases locked
      · exact ⟨fun _ => rfl, { heq with
          privateSpaceLocked := rfl
          auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      · have hfg : (if s1.foregroundDomain == s1.privateSpaceDomain then
            if s1.privateSpaceDomain == 0 then 1 else 0
          else s1.foregroundDomain) =
          (if s2.foregroundDomain == s2.privateSpaceDomain then
            if s2.privateSpaceDomain == 0 then 1 else 0
          else s2.foregroundDomain) := by
          simp only [heq.foregroundDomain, heq.privateSpaceDomain]
        rw [← hfg]
        exact ⟨fun _ => rfl, { obsEquiv_switchForegroundCleanFp obs s1 s2 _ heq with
          privateSpaceLocked := rfl
          auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | appCrossDomainIntent targetDomain dataTag =>
    simp only [stepPocketCapUiOp]
    have hc : (s1.topSurfaceUnoccluded &&
      !(s1.privateSpaceLocked && (targetDomain == s1.privateSpaceDomain))) =
      (s2.topSurfaceUnoccluded &&
      !(s2.privateSpaceLocked && (targetDomain == s2.privateSpaceDomain))) := by
      simp only [heq.topSurfaceUnoccluded, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | capA11yAction serviceId targetDomain =>
    simp only [stepPocketCapUiOp]
    have hc : (s1.a11yAttested serviceId && s1.topSurfaceUnoccluded &&
      !(s1.privateSpaceLocked && (targetDomain == s1.privateSpaceDomain))) =
      (s2.a11yAttested serviceId && s2.topSurfaceUnoccluded &&
      !(s2.privateSpaceLocked && (targetDomain == s2.privateSpaceDomain))) := by
      simp only [heq.a11yAttested, heq.topSurfaceUnoccluded, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { heq with auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | capWebviewMapPage originId boundDomain wxClean originSecret =>
    simp only [stepPocketCapUiOp, hk, Bool.false_or]
    have ho := heq.origins originId
    cases h1 : s1.origins originId <;> cases h2 : s2.origins originId
    · have hc : ((ctx.domain == boundDomain) && true && wxClean &&
          !(s1.privateSpaceLocked && (boundDomain == s1.privateSpaceDomain))) =
        ((ctx.domain == boundDomain) && true && wxClean &&
          !(s2.privateSpaceLocked && (boundDomain == s2.privateSpaceDomain))) := by
        simp only [heq.privateSpaceLocked, heq.privateSpaceDomain]
      dsimp only
      rw [hc]
      split
      · exact ⟨fun _ => rfl, { heq with
          origins := obsEquiv_updateOrigin obs s1.origins s2.origins originId _ _
            heq.origins (originObsEquiv_refl obs _)
          auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      · exact ⟨fun _ => rfl, heq⟩
    · simp [h1, h2, originObsEquiv] at ho
    · simp [h1, h2, originObsEquiv] at ho
    · rename_i o1 o2
      simp only [h1, h2, originObsEquiv] at ho
      have hc : ((ctx.domain == boundDomain) && (o1.boundDomain == boundDomain) && wxClean &&
          !(s1.privateSpaceLocked && (boundDomain == s1.privateSpaceDomain))) =
        ((ctx.domain == boundDomain) && (o2.boundDomain == boundDomain) && wxClean &&
          !(s2.privateSpaceLocked && (boundDomain == s2.privateSpaceDomain))) := by
        simp only [ho.2.1, heq.privateSpaceLocked, heq.privateSpaceDomain]
      dsimp only
      rw [hc]
      split
      · exact ⟨fun _ => rfl, { heq with
          origins := obsEquiv_updateOrigin obs s1.origins s2.origins originId _ _
            heq.origins (originObsEquiv_refl obs _)
          auditCounter := congrArg (· + 1) heq.auditCounter }⟩
      · exact ⟨fun _ => rfl, heq⟩
  | capWebviewCrossOrigin srcOriginId dstOriginId =>
    simp only [stepPocketCapUiOp, hk, Bool.false_or]
    have hsrc := heq.origins srcOriginId
    have hdst := heq.origins dstOriginId
    cases hs1 : s1.origins srcOriginId <;> cases hs2 : s2.origins srcOriginId
    · exact ⟨fun _ => rfl, heq⟩
    · simp [hs1, hs2, originObsEquiv] at hsrc
    · simp [hs1, hs2, originObsEquiv] at hsrc
    · cases hd1 : s1.origins dstOriginId <;> cases hd2 : s2.origins dstOriginId
      · exact ⟨fun _ => rfl, heq⟩
      · simp [hd1, hd2, originObsEquiv] at hdst
      · simp [hd1, hd2, originObsEquiv] at hdst
      · rename_i sO1 sO2 dO1 dO2
        dsimp only
        simp only [hs1, hs2, originObsEquiv] at hsrc
        simp only [hd1, hd2, originObsEquiv] at hdst
        have hc : ((ctx.domain == sO1.boundDomain) && (sO1.originId == dO1.originId) &&
          (sO1.boundDomain == dO1.boundDomain) && sO1.wxClean && dO1.wxClean) =
          ((ctx.domain == sO2.boundDomain) && (sO2.originId == dO2.originId) &&
          (sO2.boundDomain == dO2.boundDomain) && sO2.wxClean && dO2.wxClean) := by
          simp only [hsrc.1, hsrc.2.1, hsrc.2.2.1, hdst.1, hdst.2.1, hdst.2.2.1]
        rw [hc]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          constructor
          · intro hobs
            have hbound : dO1.boundDomain = obs :=
              hdst.2.1.trans (hcond.1.1.2.symm.trans (hcond.1.1.1.1.symm.trans hobs))
            exact congrArg WholeOsOutcome.okWithValue (hdst.2.2.2 hbound)
          · exact { heq with auditCounter := congrArg (· + 1) heq.auditCounter }
        · exact ⟨fun _ => rfl, heq⟩
  | capOAuthCallback nonce targetDomain =>
    simp only [stepPocketCapUiOp, hk, Bool.false_or]
    have hsp := heq.spentOAuthNonces
    have hc : ((ctx.domain == targetDomain) && !s1.spentOAuthNonces nonce &&
      !(s1.privateSpaceLocked && (targetDomain == s1.privateSpaceDomain))) =
      ((ctx.domain == targetDomain) && !s2.spentOAuthNonces nonce &&
      !(s2.privateSpaceLocked && (targetDomain == s2.privateSpaceDomain))) := by
      simp only [hsp, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { heq with
        spentOAuthNonces := by simp [hsp]
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | uiCompositorTap targetDomain elapsedMs =>
    simp only [stepPocketCapUiOp]
    have hc : (s1.topSurfaceUnoccluded && decide (elapsedMs ≥ 250) && ctx.isUserGesture &&
      !(s1.privateSpaceLocked && (targetDomain == s1.privateSpaceDomain))) =
      (s2.topSurfaceUnoccluded && decide (elapsedMs ≥ 250) && ctx.isUserGesture &&
      !(s2.privateSpaceLocked && (targetDomain == s2.privateSpaceDomain))) := by
      simp only [heq.topSurfaceUnoccluded, heq.privateSpaceLocked, heq.privateSpaceDomain]
    rw [hc]
    split
    · exact ⟨fun _ => rfl, { obsEquiv_switchForegroundCleanFp obs s1 s2 targetDomain heq with
        dwellMs := rfl
        auditCounter := congrArg (· + 1) heq.auditCounter }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | pureReadObserver slot =>
    simp only [stepPocketCapUiOp, hk, Bool.false_or]
    rcases heq.slots slot with ⟨ho, _, _, _, _, _, _, _, hsec⟩
    have hc : ((s1.slots slot).owner == ctx.domain) = ((s2.slots slot).owner == ctx.domain) := by simp only [ho]
    rw [hc]
    split
    · rename_i hown
      have hown1 : (s1.slots slot).owner = ctx.domain := ho.trans (beq_iff_eq.mp hown)
      by_cases hobs : ctx.domain = obs
      · have hownObs : (s1.slots slot).owner = obs := hown1.trans hobs
        exact ⟨fun _ => congrArg WholeOsOutcome.okWithValue (hsec hownObs).2,
          { heq with observerLog := by simp [updateFn, hobs, (hsec hownObs).2] }⟩
      · exact ⟨fun h => absurd h hobs,
          { heq with observerLog := by simp [updateFn, Ne.symm hobs, heq.observerLog] }⟩
    · exact ⟨fun _ => rfl, heq⟩
  | _ =>
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [stepPocketCapUiOp, hk, hhal, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    · simp only [stepPocketCapUiOp, hk, hhal, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact heq

theorem stepWholeOs_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : unprivilegedAuthorized obs ctx op)
    (heq : obsEquiv obs s1 s2) :
    (ctx.domain = obs -> (stepWholeOs s1 ctx op).1 = (stepWholeOs s2 ctx op).1) ∧
    obsEquiv obs (stepWholeOs s1 ctx op).2 (stepWholeOs s2 ctx op).2 := by
  cases op
  · exact stepHalOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepHalOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepHalOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepHalOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepHalOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepHalOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepHalOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepKernOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepDriverMobileOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepDriverMobileOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepDriverMobileOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepDriverMobileOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepLinuxOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSysDexOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSysDexOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSysDexOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSysDexOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSysDexOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepBinderOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepBinderOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepBinderOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSecTlsOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSecTlsOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSecTlsOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSecTlsOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSecTlsOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSecTlsOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepSecTlsOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPkgPermPlatOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq
  · exact stepPocketCapUiOp_noninterference obs s1 s2 ctx _ hauth heq

theorem execTrace_noninterference (obs : DomainId) (s1 s2 : WholeOsState)
    (t : List (CallerCtx × WholeOsOp))
    (hauth : ∀ p ∈ t, unprivilegedAuthorized obs p.1 p.2)
    (heq : obsEquiv obs s1 s2) :
    obsEquiv obs (execTrace s1 t) (execTrace s2 t) := by
  induction t generalizing s1 s2 with
  | nil => exact heq
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      have hhd : unprivilegedAuthorized obs ctx op := hauth (ctx, op) (List.Mem.head _)
      have htl : ∀ p ∈ tl, unprivilegedAuthorized obs p.1 p.2 :=
        fun p hp => hauth p (List.Mem.tail _ hp)
      exact ih _ _ htl (stepWholeOs_noninterference obs s1 s2 ctx op hhd heq).2

theorem execTrace_noninterference_outcome (obs : DomainId) (s1 s2 : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (ctx : CallerCtx) (op : WholeOsOp)
    (ht : ∀ p ∈ t, unprivilegedAuthorized obs p.1 p.2)
    (hop : unprivilegedAuthorized obs ctx op)
    (hobs : ctx.domain = obs)
    (heq : obsEquiv obs s1 s2) :
    (stepWholeOs (execTrace s1 t) ctx op).1 =
    (stepWholeOs (execTrace s2 t) ctx op).1 :=
  (stepWholeOs_noninterference obs _ _ ctx op hop
    (execTrace_noninterference obs s1 s2 t ht heq)).1 hobs

def integrityAuthorized (att vic : DomainId) (ctx : CallerCtx) (_op : WholeOsOp) : Prop :=
  att ≠ vic ∧
  ctx.domain = att ∧
  ctx.isKernel = false ∧
  ctx.isHalInit = false ∧
  ctx.isUserGesture = false

theorem stepHalOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (_op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx _op) :
    integrityEquiv vic s (stepHalOp s ctx _op).2 := by
  rcases hauth with ⟨_, _, hk, hhal, _⟩
  cases _op with
  | halDmaIo _ _ _ =>
    simp only [stepHalOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | halCacheMaint _ =>
    simp only [stepHalOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | _ =>
    simp only [stepHalOp, hk, hhal, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s

theorem stepKernOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepKernOp s ctx op).2 := by
  rcases hauth with ⟨hne, hdom, hk, _, _⟩
  cases op with
  | kernFreeSlab slot =>
    simp only [stepKernOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hc.1.1.symm.trans h.2)
      have he : ¬ (emptyMemSlot.allocated = true ∧ emptyMemSlot.owner = vic) :=
        fun h => by simp [emptyMemSlot] at h
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot emptyMemSlot hnv he }
    · exact integrityEquiv_refl vic s
  | kernDeriveCap parentIdx childIdx rightsMask maxProtWx =>
    simp only [stepKernOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have htarget : (s.caps parentIdx).targetDomain = att := hc.2
      have hfa : (s.caps childIdx).active = false := hc.1.1.1.1.2
      have h1 : ¬ ((s.caps childIdx).active = true ∧ (s.caps childIdx).targetDomain = vic) := by
        intro h; rw [hfa] at h; cases h.1
      have h2 : ¬ (true = true ∧ (s.caps parentIdx).targetDomain = vic) :=
        fun h => hne (htarget.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        caps := integrityEquiv_updateCap_non_vic vic s.caps childIdx _ h1 h2 }
    · exact integrityEquiv_refl vic s
  | kernMapPte slot prot =>
    simp only [stepKernOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hown : (s.slots slot).owner = att := hc.1.1.1
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | kernBreakPte slot =>
    simp only [stepKernOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : (s.slots slot).owner = att := hc.1
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | kernDmaSubmit slot streamId =>
    simp only [stepKernOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hown : (s.slots slot).owner = att := hc.1.1.1.1
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | kernDmaComplete slot streamId epoch =>
    simp only [stepKernOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : (s.slots slot).owner = att := hc.1.1.1.1
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | _ =>
    simp only [stepKernOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s

theorem stepDriverMobileOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepDriverMobileOp s ctx op).2 := by
  rcases hauth with ⟨_, _, hk, hhal, _⟩
  cases op with
  | driverDmaRingStep _ _ _ =>
    simp only [stepDriverMobileOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | mobileDmaTransfer _ _ _ =>
    simp only [stepDriverMobileOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | _ =>
    simp only [stepDriverMobileOp, hk, hhal, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s

theorem stepLinuxOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepLinuxOp s ctx op).2 := by
  rcases hauth with ⟨hne, hdom, hk, _, _⟩
  cases op with
  | linuxMmap slot prot maxProt =>
    simp only [stepLinuxOp, hdom]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hfa : (s.slots slot).allocated = false := hc.1.1.1.1
      have h1 : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) := by
        intro h; rw [hfa] at h; cases h.1
      have h2 : ¬ (true = true ∧ att = vic) := fun h => hne h.2
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ h1 h2 }
    · exact integrityEquiv_refl vic s
  | linuxMprotect slot newProt =>
    simp only [stepLinuxOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hown : (s.slots slot).owner = att := hc.1.1.2
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | linuxFork srcSlot dstSlot childDomain =>
    simp only [stepLinuxOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hsrcOwn : (s.slots srcSlot).owner = att := hc.1.1.1.1.1.1
      have hchild : childDomain = att := hc.1.1.1.1.1.2
      have hdstFree : (s.slots dstSlot).allocated = false := hc.1.1.1.2
      have hsrcNv : ¬ ((s.slots srcSlot).allocated = true ∧ (s.slots srcSlot).owner = vic) :=
        fun h => hne (hsrcOwn.symm.trans h.2)
      have hdst1 : ¬ ((s.slots dstSlot).allocated = true ∧ (s.slots dstSlot).owner = vic) := by
        intro h; rw [hdstFree] at h; cases h.1
      have hdst2 : ¬ (true = true ∧ childDomain = vic) :=
        fun h => hne (hchild.symm.trans h.2)
      refine { integrityEquiv_refl vic s with slots := ?_ }
      let srcNext : MemSlot :=
        { s.slots srcSlot with prot := { (s.slots srcSlot).prot with w := false }, isCowRo := true }
      let dstNext : MemSlot :=
        { owner := childDomain, allocated := true, zeroed := (s.slots srcSlot).zeroed,
          secretTag := (s.slots srcSlot).secretTag, inFlightDma := false, dmaStreamId := 0,
          dmaEpoch := 0, prot := { (s.slots srcSlot).prot with w := false }, maxProt := (s.slots srcSlot).maxProt, isCowRo := true }
      intro i
      exact slotIntegrityEquiv_trans vic (s.slots i)
        (updateFn s.slots srcSlot srcNext i)
        (updateFn (updateFn s.slots srcSlot srcNext) dstSlot dstNext i)
        (integrityEquiv_updateSlot_non_vic vic s.slots srcSlot srcNext hsrcNv hsrcNv i)
        (integrityEquiv_updateSlot_non_vic vic (updateFn s.slots srcSlot srcNext) dstSlot dstNext (by
          intro h
          by_cases hds : dstSlot = srcSlot
          · simp only [updateFn, hds] at h
            exact hsrcNv ⟨h.1, h.2⟩
          · simp only [updateFn_other _ _ _ _ hds] at h
            exact hdst1 h) hdst2 i)
    · exact integrityEquiv_refl vic s
  | linuxCowWriteFault slot =>
    simp only [stepLinuxOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hown : (s.slots slot).owner = att := hc.1.1.2
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | linuxPipeWrite secretTag len =>
    simp only [stepLinuxOp, hdom]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      refine { integrityEquiv_refl vic s with pipe := ?_ }
      intro hor
      rcases hor with h1 | h2
      · rcases hc.2 with hclosed | hown
        · rw [hclosed] at h1; cases h1.1
        · exact absurd (hown.symm.trans h1.2) hne
      · exact absurd h2.2 hne
    · exact integrityEquiv_refl vic s
  | linuxPipeRead len =>
    simp only [stepLinuxOp, hdom]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : s.pipeBufOwner = att := hc.1.2
      refine { integrityEquiv_refl vic s with pipe := ?_ }
      intro hor
      rcases hor with h1 | h2
      · exact absurd (hown.symm.trans h1.2) hne
      · exact absurd (hown.symm.trans h2.2) hne
    · exact integrityEquiv_refl vic s
  | linuxPipeClose =>
    simp only [stepLinuxOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : s.pipeBufOwner = att := hc.2
      refine { integrityEquiv_refl vic s with pipe := ?_ }
      intro hor
      rcases hor with h1 | h2
      · exact absurd (hown.symm.trans h1.2) hne
      · cases h2.1
    · exact integrityEquiv_refl vic s
  | linuxSpliceCopy dstSlot len =>
    simp only [stepLinuxOp, hdom]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hpown : s.pipeBufOwner = att := hc.1.1.1.1.1.1.2
      have hdown : (s.slots dstSlot).owner = att := hc.1.1.2
      have hnv : ¬ ((s.slots dstSlot).allocated = true ∧ (s.slots dstSlot).owner = vic) :=
        fun h => hne (hdown.symm.trans h.2)
      refine { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots dstSlot _ hnv hnv
        pipe := ?_ }
      intro hor
      rcases hor with h1 | h2
      · exact absurd (hpown.symm.trans h1.2) hne
      · exact absurd (hpown.symm.trans h2.2) hne
    · exact integrityEquiv_refl vic s
  | _ =>
    simp only [stepLinuxOp]
    exact integrityEquiv_refl vic s

theorem stepSysDexOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepSysDexOp s ctx op).2 := by
  rcases hauth with ⟨hne, hdom, hk, _, _⟩
  cases op with
  | fsCowCommit slot newSecretTag =>
    simp only [stepSysDexOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : (s.slots slot).owner = att := hc.1.2
      have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | netTcpTlsIo _ _ =>
    simp only [stepSysDexOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | dexVerifyTranslate pkgId slot prot =>
    simp only [stepSysDexOp, hk, hdom, Bool.false_or]
    cases s.pkgs pkgId
    · exact integrityEquiv_refl vic s
    · dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        have hown : (s.slots slot).owner = att := hc.1.1.1.1.1.1.1
        have hnv : ¬ ((s.slots slot).allocated = true ∧ (s.slots slot).owner = vic) :=
          fun h => hne (hown.symm.trans h.2)
        exact { integrityEquiv_refl vic s with
          slots := integrityEquiv_updateSlot_non_vic vic s.slots slot _ hnv hnv }
      · exact integrityEquiv_refl vic s
  | dexGcAccess _ =>
    simp only [stepSysDexOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | _ =>
    simp only [stepSysDexOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s

theorem stepBinderOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepBinderOp s ctx op).2 := by
  rcases hauth with ⟨_, _, hk, _, _⟩
  cases op with
  | binderSendParcel _ _ _ _ =>
    simp only [stepBinderOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | binderReadParcel _ =>
    simp only [stepBinderOp]
    split
    · split <;> exact { integrityEquiv_refl vic s with }
    · exact integrityEquiv_refl vic s
  | _ =>
    simp only [stepBinderOp, hk, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s

theorem stepSecTlsOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepSecTlsOp s ctx op).2 := by
  rcases hauth with ⟨hne, hdom, hk, _, hug⟩
  cases op with
  | secCreateKey _ _ _ _ =>
    simp only [stepSecTlsOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | secUseKeyAead keyIdx aad =>
    simp only [stepSecTlsOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : (s.vaultSlots keyIdx).ownerDomain = att := hc.1.1.1.1.2
      have hnv : ¬ ((s.vaultSlots keyIdx).active = true ∧ (s.vaultSlots keyIdx).ownerDomain = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        vaultSlots := integrityEquiv_updateVault_non_vic vic s.vaultSlots keyIdx _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | secTransitionLock _ =>
    simp only [stepSecTlsOp, hk, hug, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | secEmergencyWipe _ _ =>
    simp only [stepSecTlsOp, hk, hug, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | tlsHandshakeSelect sessionId _ _ _ =>
    simp only [stepSecTlsOp, hk, hdom]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      have h1 : ¬ ((s.tlsSessions sessionId).authenticated = true ∧ (s.tlsSessions sessionId).ownerDomain = vic) := by
        intro h
        rcases hc.1.1.1.1 with (⟨hfa, _⟩ | hfalse) | hown
        · rw [hfa] at h; cases h.1
        · cases hfalse
        · exact hne (Eq.trans (Eq.symm hown) h.2)
      have h2 : ¬ (true = true ∧
          (if (s.tlsSessions sessionId).authenticated then (s.tlsSessions sessionId).ownerDomain else att) = vic) := by
        intro h
        rcases hc.1.1.1.1 with (⟨hfa, _⟩ | hfalse) | hown
        · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at h
          exact hne h.2
        · cases hfalse
        · split at h
          · exact hne (Eq.trans (Eq.symm hown) h.2)
          · exact hne h.2
      exact { integrityEquiv_refl vic s with
        tlsSessions := integrityEquiv_updateTls_non_vic vic s.tlsSessions sessionId _ h1 h2 }
    · exact integrityEquiv_refl vic s
  | tlsAppData _ _ =>
    simp only [stepSecTlsOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | tlsKeyUpdate sessionId =>
    simp only [stepSecTlsOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : (s.tlsSessions sessionId).ownerDomain = att := hc.1.1.1.1.1
      have hnv : ¬ ((s.tlsSessions sessionId).authenticated = true ∧ (s.tlsSessions sessionId).ownerDomain = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        tlsSessions := integrityEquiv_updateTls_non_vic vic s.tlsSessions sessionId _ hnv hnv }
    · exact integrityEquiv_refl vic s
  | _ =>
    simp only [stepSecTlsOp]
    exact integrityEquiv_refl vic s

theorem stepPkgPermPlatOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepPkgPermPlatOp s ctx op).2 := by
  rcases hauth with ⟨hne, hdom, hk, hhal, hug⟩
  cases op with
  | pkgLocalInstall _ _ _ _ _ _ =>
    simp only [stepPkgPermPlatOp, hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | permGrantScoped _ _ _ _ =>
    simp only [stepPkgPermPlatOp, hk, hug, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | permUseScoped leaseId =>
    simp only [stepPkgPermPlatOp, hdom]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      have hown : (s.leases leaseId).ownerDomain = att := hc.1.2
      have hnv : ¬ ((s.leases leaseId).active = true ∧ (s.leases leaseId).ownerDomain = vic) :=
        fun h => hne (hown.symm.trans h.2)
      split
      · exact { integrityEquiv_refl vic s with
          leases := integrityEquiv_updateLease_non_vic vic s.leases leaseId _ hnv
            (fun h => hne (hown.symm.trans h.2)) }
      · exact { integrityEquiv_refl vic s with }
    · exact integrityEquiv_refl vic s
  | permBackgroundExit leaseId =>
    simp only [stepPkgPermPlatOp, hk, hdom, Bool.false_or]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hown : (s.leases leaseId).ownerDomain = att := hc.2
      have hnv : ¬ ((s.leases leaseId).active = true ∧ (s.leases leaseId).ownerDomain = vic) :=
        fun h => hne (hown.symm.trans h.2)
      exact { integrityEquiv_refl vic s with
        leases := integrityEquiv_updateLease_non_vic vic s.leases leaseId _ hnv
          (fun h => hne (hown.symm.trans h.2)) }
    · exact integrityEquiv_refl vic s
  | platWirelessHandshake sessionId _ _ _ =>
    simp only [stepPkgPermPlatOp, hk, hdom]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      have h1 : ¬ ((s.tlsSessions sessionId).authenticated = true ∧ (s.tlsSessions sessionId).ownerDomain = vic) := by
        intro h
        rcases hc.1.1.1.1 with (⟨hfa, _⟩ | hfalse) | hown
        · rw [hfa] at h; cases h.1
        · cases hfalse
        · exact hne (Eq.trans (Eq.symm hown) h.2)
      have h2 : ¬ (true = true ∧
          (if (s.tlsSessions sessionId).authenticated then (s.tlsSessions sessionId).ownerDomain else att) = vic) := by
        intro h
        rcases hc.1.1.1.1 with (⟨hfa, _⟩ | hfalse) | hown
        · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at h
          exact hne h.2
        · cases hfalse
        · split at h
          · exact hne (Eq.trans (Eq.symm hown) h.2)
          · exact hne h.2
      exact { integrityEquiv_refl vic s with
        tlsSessions := integrityEquiv_updateTls_non_vic vic s.tlsSessions sessionId _ h1 h2 }
    · exact integrityEquiv_refl vic s
  | platImeInput _ _ =>
    simp only [stepPkgPermPlatOp, hk, hug, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | platPasskeyAutofill _ _ =>
    simp only [stepPkgPermPlatOp]
    split
    · split <;> exact { integrityEquiv_refl vic s with }
    · exact integrityEquiv_refl vic s
  | _ =>
    simp only [stepPkgPermPlatOp, hhal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s

theorem stepPocketCapUiOp_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepPocketCapUiOp s ctx op).2 := by
  rcases hauth with ⟨hne, hdom, hk, hhal, hug⟩
  cases op with
  | pocketUsbcAttach _ =>
    simp only [stepPocketCapUiOp, hk, hug, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | pocketEmergencyCall _ =>
    simp only [stepPocketCapUiOp, hk, hug, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s
  | appCrossDomainIntent _ _ =>
    simp only [stepPocketCapUiOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | capA11yAction _ _ =>
    simp only [stepPocketCapUiOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | capWebviewMapPage originId boundDomain wxClean originSecret =>
    simp only [stepPocketCapUiOp, hk, hdom, Bool.false_or]
    cases horg : s.origins originId with
    | none =>
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        have hbound : boundDomain = att := hc.1.1.1.symm
        have hold : ¬ (∃ o, s.origins originId = some o ∧ o.boundDomain = vic) := by
          intro ⟨o, ho, _⟩
          rw [horg] at ho
          cases ho
        refine { integrityEquiv_refl vic s with
          origins := integrityEquiv_updateOrigin_non_vic vic s.origins originId _ hold ?_ }
        intro ⟨o, ho, hob⟩
        cases ho
        exact hne (hbound.symm.trans hob)
      · exact integrityEquiv_refl vic s
    | some existing =>
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        have hbound : boundDomain = att := hc.1.1.1.symm
        have hold : ¬ (∃ o, s.origins originId = some o ∧ o.boundDomain = vic) := by
          intro ⟨o, ho, hob⟩
          rw [horg] at ho
          cases ho
          exact hne (hbound.symm.trans (hc.1.1.2.symm.trans hob))
        refine { integrityEquiv_refl vic s with
          origins := integrityEquiv_updateOrigin_non_vic vic s.origins originId _ hold ?_ }
        intro ⟨o, ho, hob⟩
        cases ho
        exact hne (hbound.symm.trans hob)
      · exact integrityEquiv_refl vic s
  | capWebviewCrossOrigin _ _ =>
    simp only [stepPocketCapUiOp]
    split
    · split <;> exact { integrityEquiv_refl vic s with }
    · exact integrityEquiv_refl vic s
  | capOAuthCallback _ _ =>
    simp only [stepPocketCapUiOp]
    split <;> exact { integrityEquiv_refl vic s with }
  | pureReadObserver _ =>
    simp only [stepPocketCapUiOp, hk, hdom, Bool.false_or]
    split
    · exact { integrityEquiv_refl vic s with
        observerLog := by simp [updateFn, hne.symm] }
    · exact integrityEquiv_refl vic s
  | _ =>
    simp only [stepPocketCapUiOp, hk, hhal, hug, Bool.false_or, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact integrityEquiv_refl vic s

theorem stepWholeOs_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hauth : integrityAuthorized att vic ctx op) :
    integrityEquiv vic s (stepWholeOs s ctx op).2 := by
  cases op
  · exact stepHalOp_integrity_confinement att vic s ctx _ hauth
  · exact stepHalOp_integrity_confinement att vic s ctx _ hauth
  · exact stepHalOp_integrity_confinement att vic s ctx _ hauth
  · exact stepHalOp_integrity_confinement att vic s ctx _ hauth
  · exact stepHalOp_integrity_confinement att vic s ctx _ hauth
  · exact stepHalOp_integrity_confinement att vic s ctx _ hauth
  · exact stepHalOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepKernOp_integrity_confinement att vic s ctx _ hauth
  · exact stepDriverMobileOp_integrity_confinement att vic s ctx _ hauth
  · exact stepDriverMobileOp_integrity_confinement att vic s ctx _ hauth
  · exact stepDriverMobileOp_integrity_confinement att vic s ctx _ hauth
  · exact stepDriverMobileOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepLinuxOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSysDexOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSysDexOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSysDexOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSysDexOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSysDexOp_integrity_confinement att vic s ctx _ hauth
  · exact stepBinderOp_integrity_confinement att vic s ctx _ hauth
  · exact stepBinderOp_integrity_confinement att vic s ctx _ hauth
  · exact stepBinderOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSecTlsOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSecTlsOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSecTlsOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSecTlsOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSecTlsOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSecTlsOp_integrity_confinement att vic s ctx _ hauth
  · exact stepSecTlsOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPkgPermPlatOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth
  · exact stepPocketCapUiOp_integrity_confinement att vic s ctx _ hauth

theorem execTrace_integrity_confinement (att vic : DomainId) (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp))
    (hauth : ∀ p ∈ t, integrityAuthorized att vic p.1 p.2) :
    integrityEquiv vic s (execTrace s t) := by
  induction t generalizing s with
  | nil => exact integrityEquiv_refl vic s
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      have hhd : integrityAuthorized att vic ctx op := hauth (ctx, op) (List.Mem.head _)
      have htl : ∀ p ∈ tl, integrityAuthorized att vic p.1 p.2 :=
        fun p hp => hauth p (List.Mem.tail _ hp)
      exact integrityEquiv_trans vic s _ _
        (stepWholeOs_integrity_confinement att vic s ctx op hhd)
        (ih _ htl)

private theorem switchForegroundCleanFp_observerLog (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).observerLog = s.observerLog := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_tlsSessions (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).tlsSessions = s.tlsSessions := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_pkgs (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).pkgs = s.pkgs := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_privateSpaceDomain (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).privateSpaceDomain = s.privateSpaceDomain := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_topSurfaceUnoccluded (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).topSurfaceUnoccluded = s.topSurfaceUnoccluded := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_a11yAttested (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).a11yAttested = s.a11yAttested := by
  unfold switchForegroundCleanFp; split <;> rfl

theorem stepWholeOs_observerLog_confined (vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (hne : ctx.domain ≠ vic) :
    (stepWholeOs s ctx op).2.observerLog vic = s.observerLog vic := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_observerLog]
  all_goals repeat (first | rfl | (split <;> try simp [updateFn, hne.symm]))

theorem stepWholeOs_kernRevokeCapSubtree_integrity (vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (parentIdx childIdx : Nat)
    (hiso : ∀ i, inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen i = true ->
      (s.caps i).targetDomain ≠ vic) :
    integrityEquiv vic s (stepWholeOs s ctx (.kernRevokeCapSubtree parentIdx childIdx)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · refine { integrityEquiv_refl vic s with caps := ?_ }
    intro i hor
    by_cases hsub : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen i = true
    · simp only [hsub, ↓reduceIte] at hor ⊢
      rcases hor with h1 | h2
      · exact absurd h1.2 (hiso i hsub)
      · cases h2.1
    · simp [hsub]
  · exact integrityEquiv_refl vic s

theorem stepWholeOs_capWebviewMapPage_integrity (vic : DomainId) (s : WholeOsState)
    (ctx : CallerCtx) (originId : Nat) (boundDomain : DomainId) (wxClean : Bool)
    (originSecret : Nat)
    (hbound : boundDomain ≠ vic)
    (hold : ¬ (∃ o, s.origins originId = some o ∧ o.boundDomain = vic)) :
    integrityEquiv vic s
      (stepWholeOs s ctx (.capWebviewMapPage originId boundDomain wxClean originSecret)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split <;> split
  · refine { integrityEquiv_refl vic s with
      origins := integrityEquiv_updateOrigin_non_vic vic s.origins originId _ hold ?_ }
    intro ⟨o, ho, hb⟩
    cases ho
    exact hbound hb
  · exact integrityEquiv_refl vic s
  · refine { integrityEquiv_refl vic s with
      origins := integrityEquiv_updateOrigin_non_vic vic s.origins originId _ hold ?_ }
    intro ⟨o, ho, hb⟩
    cases ho
    exact hbound hb
  · exact integrityEquiv_refl vic s

theorem stepWholeOs_secEmergencyWipe_denied_no_gesture (s : WholeOsState)
    (ctx : CallerCtx) (keyIdx slot : Nat)
    (hk : ctx.isKernel = false) (hug : ctx.isUserGesture = false) :
    (stepWholeOs s ctx (.secEmergencyWipe keyIdx slot)).1 = .denied := by
  simp [stepWholeOs, stepSecTlsOp, hk, hug]

theorem stepWholeOs_binderReadParcel_other_denied (s : WholeOsState)
    (ctx : CallerCtx) (parcelId : Nat) (p : BinderParcel)
    (hp : s.binderParcels parcelId = some p)
    (hk : ctx.isKernel = false) (hd : ctx.domain ≠ p.targetDomain) :
    (stepWholeOs s ctx (.binderReadParcel parcelId)).1 = .denied := by
  simp [stepWholeOs, stepBinderOp, hp, hk, hd]

theorem stepWholeOs_binderServiceDeath_denied_unpriv (s : WholeOsState)
    (ctx : CallerCtx) (serviceId : Nat) (hk : ctx.isKernel = false) :
    (stepWholeOs s ctx (.binderServiceDeath serviceId)).1 = .denied := by
  simp [stepWholeOs, stepBinderOp, hk]

theorem bitvec_and_or_absorb (a b : BitVec 64) : (a &&& (a ||| b)) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> simp

theorem bitvec_le_trans (a b c : BitVec 64)
    (h1 : (a &&& b) = a) (h2 : (b &&& c) = b) : (a &&& c) = a := by
  calc (a &&& c) = ((a &&& b) &&& c) := by rw [h1]
    _ = (a &&& (b &&& c)) := by rw [BitVec.and_assoc]
    _ = (a &&& b) := by rw [h2]
    _ = a := h1

private theorem switchForegroundCleanFp_bootRollbackCounter (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).bootRollbackCounter = s.bootRollbackCounter := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_lockState (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).lockState = s.lockState := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_vaultSlots (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).vaultSlots = s.vaultSlots := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_spentOAuthNonces (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).spentOAuthNonces = s.spentOAuthNonces := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_claimedBoardMask (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).claimedBoardMask = s.claimedBoardMask := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_sctlrWxn (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).sctlrWxn = s.sctlrWxn := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_sctlrSpanZero (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).sctlrSpanZero = s.sctlrSpanZero := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_smmuBypassDisabled (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).smmuBypassDisabled = s.smmuBypassDisabled := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_cnsa2Only (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).cnsa2Only = s.cnsa2Only := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_activeClassicalCrypto (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).activeClassicalCrypto = s.activeClassicalCrypto := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_nextGen (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).nextGen = s.nextGen := by
  unfold switchForegroundCleanFp; split <;> rfl

private theorem switchForegroundCleanFp_serviceAlive (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).serviceAlive = s.serviceAlive := by
  unfold switchForegroundCleanFp; split <;> rfl

theorem stepWholeOs_bootRollbackCounter_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    s.bootRollbackCounter ≤ (stepWholeOs s ctx op).2.bootRollbackCounter := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_bootRollbackCounter]
  all_goals repeat (first | exact Nat.le_refl _ | (split <;> try exact Nat.le_refl _))
  all_goals simp_all

theorem bootRollbackCounter_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) :
    s.bootRollbackCounter ≤ (execTrace s t).bootRollbackCounter := by
  induction t generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact Nat.le_trans (stepWholeOs_bootRollbackCounter_monotone s ctx op) (ih _)

theorem stepWholeOs_emergencyWiped_absorbing (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (hw : s.lockState = .emergencyWiped) :
    (stepWholeOs s ctx op).2.lockState = .emergencyWiped := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_lockState]
  all_goals repeat (first | exact hw | rfl | (split <;> try exact hw))
  all_goals simp_all

theorem emergencyWiped_absorbing_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp))
    (hw : s.lockState = .emergencyWiped) :
    (execTrace s t).lockState = .emergencyWiped := by
  induction t generalizing s with
  | nil => exact hw
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact ih _ (stepWholeOs_emergencyWiped_absorbing s ctx op hw)

theorem stepWholeOs_vaultSlots_cases (s : WholeOsState) (ctx : CallerCtx) (op : WholeOsOp) :
    (stepWholeOs s ctx op).2.vaultSlots = s.vaultSlots ∨
    ((stepWholeOs s ctx op).2.lockState = .emergencyWiped ∧
      (stepWholeOs s ctx op).2.vaultSlots = (fun _ => emptyVaultSlot)) ∨
    (∃ k isCe capGen sec ownerDom,
      s.lockState ≠ .emergencyWiped ∧
      (s.vaultSlots k).active = false ∧
      (stepWholeOs s ctx op).2.vaultSlots = updateFn s.vaultSlots k
        { active := true, isCe := isCe, zeroed := sec == 0,
          capGen := capGen, nonceCounter := 0, keySecret := sec, ownerDomain := ownerDom }) ∨
    (∃ k,
      s.lockState ≠ .emergencyWiped ∧
      (s.vaultSlots k).active = true ∧
      (stepWholeOs s ctx op).2.vaultSlots = updateFn s.vaultSlots k
        { s.vaultSlots k with nonceCounter := (s.vaultSlots k).nonceCounter + 1 }) := by
  cases op with
  | secCreateKey keyIdx isCe capGen keySecret =>
    simp only [stepWholeOs, stepSecTlsOp]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
      exact Or.inr (Or.inr (Or.inl ⟨keyIdx, isCe, capGen, keySecret, ctx.domain, hc.1.1.1.1.1.2, hc.1.1.1.1.2, rfl⟩))
    · exact Or.inl rfl
  | secUseKeyAead keyIdx aad =>
    simp only [stepWholeOs, stepSecTlsOp]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      exact Or.inr (Or.inr (Or.inr ⟨keyIdx, hc.1.1.1.1.1.1, hc.1.1.1.1.1.2, rfl⟩))
    · exact Or.inl rfl
  | secEmergencyWipe keyIdx slot =>
    simp only [stepWholeOs, stepSecTlsOp]
    split
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  | _ =>
    left
    simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
      stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
      stepPocketCapUiOp, switchForegroundCleanFp_vaultSlots]
    repeat (first | rfl | (split <;> try rfl))

theorem stepWholeOs_vaultNonce_monotone_not_wiped (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (k : Nat)
    (hclean : (s.vaultSlots k).active = true ∨ (s.vaultSlots k).nonceCounter = 0)
    (hnw : (stepWholeOs s ctx op).2.lockState ≠ .emergencyWiped) :
    (s.vaultSlots k).nonceCounter ≤ ((stepWholeOs s ctx op).2.vaultSlots k).nonceCounter := by
  rcases stepWholeOs_vaultSlots_cases s ctx op with heq | ⟨hw, _⟩ | ⟨j, _, _, _, _, _, hfa, heq⟩ | ⟨j, _, _, heq⟩
  · rw [heq]; exact Nat.le_refl _
  · exact absurd hw hnw
  · rw [heq]
    by_cases h : k = j
    · subst h
      rcases hclean with ha | hz
      · rw [hfa] at ha; cases ha
      · simp [updateFn, hz]
    · simp [updateFn, h]
  · rw [heq]
    by_cases h : k = j
    · subst h; simp [updateFn]
    · simp [updateFn, h]

theorem stepWholeOs_vault_inactive_after_wipe (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (k : Nat)
    (hw : s.lockState = .emergencyWiped)
    (hi : (s.vaultSlots k).active = false) :
    ((stepWholeOs s ctx op).2.vaultSlots k).active = false := by
  rcases stepWholeOs_vaultSlots_cases s ctx op with heq | ⟨_, heq⟩ | ⟨_, _, _, _, _, hnw, _, _⟩ | ⟨_, hnw, _, _⟩
  · rw [heq]; exact hi
  · rw [heq]; rfl
  · exact absurd hw hnw
  · exact absurd hw hnw

theorem vault_inactive_after_wipe_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (k : Nat)
    (hw : s.lockState = .emergencyWiped)
    (hi : (s.vaultSlots k).active = false) :
    ((execTrace s t).vaultSlots k).active = false := by
  induction t generalizing s with
  | nil => exact hi
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact ih _
        (stepWholeOs_emergencyWiped_absorbing s ctx op hw)
        (stepWholeOs_vault_inactive_after_wipe s ctx op k hw hi)

theorem stepWholeOs_vault_active_implies_not_wiped_step (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (k : Nat)
    (ha : (s.vaultSlots k).active = true)
    (ha' : ((stepWholeOs s ctx op).2.vaultSlots k).active = true) :
    (s.vaultSlots k).nonceCounter ≤ ((stepWholeOs s ctx op).2.vaultSlots k).nonceCounter := by
  rcases stepWholeOs_vaultSlots_cases s ctx op with heq | ⟨_, heq⟩ | ⟨j, _, _, _, _, _, hfa, heq⟩ | ⟨j, _, _, heq⟩
  · rw [heq]; exact Nat.le_refl _
  · rw [heq] at ha'; simp [emptyVaultSlot] at ha'
  · rw [heq]
    by_cases h : k = j
    · subst h; rw [hfa] at ha; cases ha
    · simp [updateFn, h]
  · rw [heq]
    by_cases h : k = j
    · subst h; simp [updateFn]
    · simp [updateFn, h]

theorem stepWholeOs_vault_active_stays_active_or_wiped (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (k : Nat)
    (ha : (s.vaultSlots k).active = true) :
    ((stepWholeOs s ctx op).2.vaultSlots k).active = true ∨
    ((stepWholeOs s ctx op).2.lockState = .emergencyWiped ∧
     ((stepWholeOs s ctx op).2.vaultSlots k).active = false) := by
  rcases stepWholeOs_vaultSlots_cases s ctx op with heq | ⟨hw, heq⟩ | ⟨j, _, _, _, _, _, _, heq⟩ | ⟨j, _, _, heq⟩
  · left; rw [heq]; exact ha
  · right; exact ⟨hw, by rw [heq]; rfl⟩
  · left; rw [heq]
    by_cases h : k = j
    · subst h; simp [updateFn]
    · simp [updateFn, h, ha]
  · left; rw [heq]
    by_cases h : k = j
    · subst h; simp [updateFn, ha]
    · simp [updateFn, h, ha]

theorem stepWholeOs_vault_clean_preserved (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (k : Nat)
    (hclean : (s.vaultSlots k).active = true ∨ (s.vaultSlots k).nonceCounter = 0) :
    ((stepWholeOs s ctx op).2.vaultSlots k).active = true ∨
    ((stepWholeOs s ctx op).2.vaultSlots k).nonceCounter = 0 := by
  rcases stepWholeOs_vaultSlots_cases s ctx op with heq | ⟨_, heq⟩ | ⟨j, _, _, _, _, _, _, heq⟩ | ⟨j, _, hj, heq⟩
  · rw [heq]; exact hclean
  · right; rw [heq]; rfl
  · rw [heq]
    by_cases h : k = j
    · subst h; left; simp [updateFn]
    · simp [updateFn, h, hclean]
  · rw [heq]
    by_cases h : k = j
    · subst h; left; simp [updateFn, hj]
    · simp [updateFn, h, hclean]

theorem vaultNonce_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (k : Nat)
    (hclean : (s.vaultSlots k).active = true ∨ (s.vaultSlots k).nonceCounter = 0)
    (hnw : (execTrace s t).lockState ≠ .emergencyWiped) :
    (s.vaultSlots k).nonceCounter ≤ ((execTrace s t).vaultSlots k).nonceCounter := by
  induction t generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      have hstep_nw : (stepWholeOs s ctx op).2.lockState ≠ .emergencyWiped := by
        intro hw
        exact hnw (emergencyWiped_absorbing_trace _ tl hw)
      exact Nat.le_trans
        (stepWholeOs_vaultNonce_monotone_not_wiped s ctx op k hclean hstep_nw)
        (ih _ (stepWholeOs_vault_clean_preserved s ctx op k hclean) hnw)

theorem vaultNonce_monotone_active_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (k : Nat)
    (ha : (s.vaultSlots k).active = true)
    (ha' : ((execTrace s t).vaultSlots k).active = true) :
    (s.vaultSlots k).nonceCounter ≤ ((execTrace s t).vaultSlots k).nonceCounter := by
  induction t generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      rcases stepWholeOs_vault_active_stays_active_or_wiped s ctx op k ha with hact | hw
      · exact Nat.le_trans
          (stepWholeOs_vault_active_implies_not_wiped_step s ctx op k ha hact)
          (ih _ hact ha')
      · exfalso
        have hfalse : ((execTrace (stepWholeOs s ctx op).2 tl).vaultSlots k).active = false :=
          vault_inactive_after_wipe_trace _ tl k hw.1 hw.2
        simp only [execTrace_cons] at ha'
        rw [hfalse] at ha'
        cases ha'

theorem stepWholeOs_spentOAuthNonce_permanent (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (n : Nat)
    (hs : s.spentOAuthNonces n = true) :
    (stepWholeOs s ctx op).2.spentOAuthNonces n = true := by
  cases op with
  | capOAuthCallback nonce targetDomain =>
    simp only [stepWholeOs, stepPocketCapUiOp]
    split
    · by_cases h : n = nonce
      · subst h; simp [updateFn]
      · simp [updateFn, h, hs]
    · exact hs
  | _ =>
    simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
      stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
      stepPocketCapUiOp, switchForegroundCleanFp_spentOAuthNonces]
    all_goals repeat (first | exact hs | (split <;> simp_all))

theorem spentOAuthNonce_permanent_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (n : Nat)
    (hs : s.spentOAuthNonces n = true) :
    (execTrace s t).spentOAuthNonces n = true := by
  induction t generalizing s with
  | nil => exact hs
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact ih _ (stepWholeOs_spentOAuthNonce_permanent s ctx op n hs)

theorem stepWholeOs_claimedBoardMask_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    (s.claimedBoardMask &&& (stepWholeOs s ctx op).2.claimedBoardMask) = s.claimedBoardMask := by
  cases op with
  | halClaimBoardMmio mask =>
    simp only [stepWholeOs, stepHalOp]
    split
    · exact bitvec_and_or_absorb s.claimedBoardMask mask
    · exact BitVec.and_self
  | _ =>
    simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
      stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
      stepPocketCapUiOp, switchForegroundCleanFp_claimedBoardMask]
    repeat (first | exact BitVec.and_self | (split <;> try exact BitVec.and_self))

theorem claimedBoardMask_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) :
    (s.claimedBoardMask &&& (execTrace s t).claimedBoardMask) = s.claimedBoardMask := by
  induction t generalizing s with
  | nil => exact BitVec.and_self
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact bitvec_le_trans s.claimedBoardMask (stepWholeOs s ctx op).2.claimedBoardMask
        (execTrace (stepWholeOs s ctx op).2 tl).claimedBoardMask
        (stepWholeOs_claimedBoardMask_monotone s ctx op)
        (ih _)

theorem stepWholeOs_sctlrWxn_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (h : s.sctlrWxn = true) :
    (stepWholeOs s ctx op).2.sctlrWxn = true := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_sctlrWxn]
  all_goals repeat (first | exact h | rfl | (split <;> simp_all))

theorem sctlrWxn_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (h : s.sctlrWxn = true) :
    (execTrace s t).sctlrWxn = true := by
  induction t generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk ctx op => exact ih _ (stepWholeOs_sctlrWxn_monotone s ctx op h)

theorem stepWholeOs_sctlrSpanZero_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (h : s.sctlrSpanZero = true) :
    (stepWholeOs s ctx op).2.sctlrSpanZero = true := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_sctlrSpanZero]
  all_goals repeat (first | exact h | rfl | (split <;> simp_all))

theorem sctlrSpanZero_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (h : s.sctlrSpanZero = true) :
    (execTrace s t).sctlrSpanZero = true := by
  induction t generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk ctx op => exact ih _ (stepWholeOs_sctlrSpanZero_monotone s ctx op h)

theorem sctlr_hardening_monotone_step (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp)
    (h : s.sctlrWxn = true ∧ s.sctlrSpanZero = true) :
    (stepWholeOs s ctx op).2.sctlrWxn = true ∧
    (stepWholeOs s ctx op).2.sctlrSpanZero = true :=
  ⟨stepWholeOs_sctlrWxn_monotone s ctx op h.1,
   stepWholeOs_sctlrSpanZero_monotone s ctx op h.2⟩

theorem sctlr_hardening_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp))
    (h : s.sctlrWxn = true ∧ s.sctlrSpanZero = true) :
    (execTrace s t).sctlrWxn = true ∧ (execTrace s t).sctlrSpanZero = true :=
  ⟨sctlrWxn_monotone_trace s t h.1, sctlrSpanZero_monotone_trace s t h.2⟩

theorem stepWholeOs_smmu_bypass_disabled_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (h : s.smmuBypassDisabled = true) :
    (stepWholeOs s ctx op).2.smmuBypassDisabled = true := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_smmuBypassDisabled]
  all_goals repeat (first | exact h | rfl | (split <;> simp_all))

theorem smmu_bypass_disabled_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (h : s.smmuBypassDisabled = true) :
    (execTrace s t).smmuBypassDisabled = true := by
  induction t generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk ctx op => exact ih _ (stepWholeOs_smmu_bypass_disabled_monotone s ctx op h)

theorem stepWholeOs_cnsa2Only_preserved (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    (stepWholeOs s ctx op).2.cnsa2Only = s.cnsa2Only := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_cnsa2Only]
  all_goals repeat (first | rfl | (split <;> simp_all))

theorem cnsa2_only_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (h : s.cnsa2Only = true) :
    (execTrace s t).cnsa2Only = true := by
  induction t generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      have h' : (stepWholeOs s ctx op).2.cnsa2Only = true :=
        (stepWholeOs_cnsa2Only_preserved s ctx op).trans h
      exact ih _ h'

theorem stepWholeOs_activeClassicalCrypto_preserved (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    (stepWholeOs s ctx op).2.activeClassicalCrypto = s.activeClassicalCrypto := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_activeClassicalCrypto]
  all_goals repeat (first | rfl | (split <;> simp_all))

theorem activeClassicalCrypto_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (h : s.activeClassicalCrypto = false) :
    (execTrace s t).activeClassicalCrypto = false := by
  induction t generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      have h' : (stepWholeOs s ctx op).2.activeClassicalCrypto = false :=
        (stepWholeOs_activeClassicalCrypto_preserved s ctx op).trans h
      exact ih _ h'

theorem stepWholeOs_nextGen_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    s.nextGen ≤ (stepWholeOs s ctx op).2.nextGen := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_nextGen]
  all_goals repeat (first | exact Nat.le_refl _ | exact Nat.le_succ _ | (split <;> try exact Nat.le_refl _))

theorem nextGen_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) :
    s.nextGen ≤ (execTrace s t).nextGen := by
  induction t generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact Nat.le_trans (stepWholeOs_nextGen_monotone s ctx op) (ih _)

theorem stepWholeOs_auditCounter_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    s.auditCounter ≤ (stepWholeOs s ctx op).2.auditCounter := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp]
  all_goals repeat (first | exact Nat.le_refl _ | exact Nat.le_succ _ | (split <;> try exact Nat.le_refl _))

theorem auditCounter_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) :
    s.auditCounter ≤ (execTrace s t).auditCounter := by
  induction t generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact Nat.le_trans (stepWholeOs_auditCounter_monotone s ctx op) (ih _)

theorem stepWholeOs_serviceAlive_dead_permanent (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (svc : Nat)
    (h : s.serviceAlive svc = false) :
    (stepWholeOs s ctx op).2.serviceAlive svc = false := by
  cases op with
  | binderServiceDeath serviceId =>
    simp only [stepWholeOs, stepBinderOp]
    split
    · by_cases heq : svc = serviceId
      · subst heq; simp [updateFn]
      · simp [updateFn, heq, h]
    · exact h
  | _ =>
    simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
      stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
      stepPocketCapUiOp, switchForegroundCleanFp_serviceAlive]
    all_goals repeat (first | exact h | (split <;> simp_all))

theorem serviceAlive_dead_permanent_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (svc : Nat)
    (h : s.serviceAlive svc = false) :
    (execTrace s t).serviceAlive svc = false := by
  induction t generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact ih _ (stepWholeOs_serviceAlive_dead_permanent s ctx op svc h)

theorem stepWholeOs_tlsEpoch_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (id : Nat) :
    (s.tlsSessions id).epoch ≤ ((stepWholeOs s ctx op).2.tlsSessions id).epoch := by
  cases op with
  | tlsHandshakeSelect sessionId useCnsa2 authOk serverSecret =>
    simp only [stepWholeOs, stepSecTlsOp]
    split
    · by_cases h : id = sessionId
      · subst h; simp [updateFn]
      · simp [updateFn, h]
    · exact Nat.le_refl _
  | tlsKeyUpdate sessionId =>
    simp only [stepWholeOs, stepSecTlsOp]
    split
    · by_cases h : id = sessionId
      · subst h; simp [updateFn]
      · simp [updateFn, h]
    · exact Nat.le_refl _
  | platWirelessHandshake sessionId useCnsa2 authOk serverSecret =>
    simp only [stepWholeOs, stepPkgPermPlatOp]
    split
    · by_cases h : id = sessionId
      · subst h; simp [updateFn]
      · simp [updateFn, h]
    · exact Nat.le_refl _
  | _ =>
    simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
      stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
      stepPocketCapUiOp, switchForegroundCleanFp_tlsSessions]
    repeat (first | exact Nat.le_refl _ | (split <;> try exact Nat.le_refl _))

theorem tlsEpoch_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (id : Nat) :
    (s.tlsSessions id).epoch ≤ ((execTrace s t).tlsSessions id).epoch := by
  induction t generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact Nat.le_trans (stepWholeOs_tlsEpoch_monotone s ctx op id) (ih _)

theorem stepWholeOs_pkgVersion_monotone (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) (id : Nat) (old : InstalledPkg)
    (h : s.pkgs id = some old) :
    ∃ p', (stepWholeOs s ctx op).2.pkgs id = some p' ∧
      old.versionCode ≤ p'.versionCode ∧
      old.dataEpoch ≤ p'.dataEpoch := by
  cases op with
  | pkgLocalInstall pkgId appId versionCode signerNonZero isCnsa2 hasDexAtZero =>
    simp only [stepWholeOs, stepPkgPermPlatOp]
    by_cases heq : id = pkgId
    · subst heq
      rw [h]
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨{ appId := appId, signerNonZero := true, versionCode := versionCode,
                 dataEpoch := old.dataEpoch + 1, isCnsa2MlDsa87 := true, hasDexAtZero := false },
               by simp [updateFn], hc.1.2, Nat.le_succ _⟩
      · exact ⟨old, h, Nat.le_refl _, Nat.le_refl _⟩
    · cases hp : s.pkgs pkgId with
      | none =>
        dsimp only
        split
        · exact ⟨old, by simp [updateFn, heq, h], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨old, h, Nat.le_refl _, Nat.le_refl _⟩
      | some _ =>
        dsimp only
        split
        · exact ⟨old, by simp [updateFn, heq, h], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨old, h, Nat.le_refl _, Nat.le_refl _⟩
  | _ =>
    simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
      stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
      stepPocketCapUiOp, switchForegroundCleanFp_pkgs]
    repeat (first
      | exact ⟨old, h, Nat.le_refl _, Nat.le_refl _⟩
      | (split <;> try exact ⟨old, h, Nat.le_refl _, Nat.le_refl _⟩))

theorem pkgVersion_monotone_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) (id : Nat) (old : InstalledPkg)
    (h : s.pkgs id = some old) :
    ∃ p', (execTrace s t).pkgs id = some p' ∧
      old.versionCode ≤ p'.versionCode ∧
      old.dataEpoch ≤ p'.dataEpoch := by
  induction t generalizing s old with
  | nil => exact ⟨old, h, Nat.le_refl _, Nat.le_refl _⟩
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      rcases stepWholeOs_pkgVersion_monotone s ctx op id old h with ⟨p1, hp1, hv1, hd1⟩
      rcases ih (stepWholeOs s ctx op).2 p1 hp1 with ⟨p2, hp2, hv2, hd2⟩
      exact ⟨p2, hp2, Nat.le_trans hv1 hv2, Nat.le_trans hd1 hd2⟩

theorem stepWholeOs_privateSpaceDomain_preserved (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    (stepWholeOs s ctx op).2.privateSpaceDomain = s.privateSpaceDomain := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_privateSpaceDomain]
  all_goals repeat (first | rfl | (split <;> simp_all))

theorem privateSpaceDomain_preserved_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) :
    (execTrace s t).privateSpaceDomain = s.privateSpaceDomain := by
  induction t generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact (ih _).trans (stepWholeOs_privateSpaceDomain_preserved s ctx op)

theorem stepWholeOs_topSurfaceUnoccluded_preserved (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    (stepWholeOs s ctx op).2.topSurfaceUnoccluded = s.topSurfaceUnoccluded := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_topSurfaceUnoccluded]
  all_goals repeat (first | rfl | (split <;> simp_all))

theorem topSurfaceUnoccluded_preserved_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) :
    (execTrace s t).topSurfaceUnoccluded = s.topSurfaceUnoccluded := by
  induction t generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact (ih _).trans (stepWholeOs_topSurfaceUnoccluded_preserved s ctx op)

theorem stepWholeOs_a11yAttested_preserved (s : WholeOsState)
    (ctx : CallerCtx) (op : WholeOsOp) :
    (stepWholeOs s ctx op).2.a11yAttested = s.a11yAttested := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp,
    stepLinuxOp, stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp,
    stepPocketCapUiOp, switchForegroundCleanFp_a11yAttested]
  all_goals repeat (first | rfl | (split <;> simp_all))

theorem a11yAttested_preserved_trace (s : WholeOsState)
    (t : List (CallerCtx × WholeOsOp)) :
    (execTrace s t).a11yAttested = s.a11yAttested := by
  induction t generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact (ih _).trans (stepWholeOs_a11yAttested_preserved s ctx op)

theorem bootInitState_trace_cnsa2_only (t : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState t).cnsa2Only = true :=
  cnsa2_only_monotone_trace bootInitState t rfl

theorem bootInitState_trace_no_classical (t : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState t).activeClassicalCrypto = false :=
  activeClassicalCrypto_monotone_trace bootInitState t rfl

theorem bootInitState_trace_sctlr_hardened (t : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState t).sctlrWxn = true ∧
    (execTrace bootInitState t).sctlrSpanZero = true :=
  sctlr_hardening_monotone_trace bootInitState t ⟨rfl, rfl⟩

theorem bootInitState_trace_smmu_bypass_disabled (t : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState t).smmuBypassDisabled = true :=
  smmu_bypass_disabled_monotone_trace bootInitState t rfl

theorem bootInitState_trace_rollback_ge_one (t : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState t).bootRollbackCounter ≥ 1 :=
  bootRollbackCounter_monotone_trace bootInitState t

theorem bootInitState_trace_nextGen_ge_one (t : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState t).nextGen ≥ 1 :=
  nextGen_monotone_trace bootInitState t

def unprivCtx (d : DomainId) : CallerCtx :=
  { domain := d
    isKernel := false
    isHalInit := false
    isUserGesture := false
    attestationValid := true
    authEpoch := 1 }

theorem victim_keySecret_obsEquiv (obs : DomainId) (s : WholeOsState)
    (k newSecret : Nat) :
    obsEquiv obs s
      { s with vaultSlots := updateFn s.vaultSlots k { s.vaultSlots k with keySecret := newSecret } } := by
  refine { obsEquiv_refl obs s with vaultSlots := ?_ }
  intro i
  by_cases h : i = k
  · subst h; simp [updateFn, vaultObsEquiv]
  · simp [updateFn, h, vaultObsEquiv_refl]

theorem victim_keySecret_isolated_aead (obs : DomainId) (s : WholeOsState)
    (k newSecret aad : Nat) :
    let s' := { s with vaultSlots := updateFn s.vaultSlots k { s.vaultSlots k with keySecret := newSecret } }
    (stepWholeOs s (unprivCtx obs) (.secUseKeyAead k aad)).1 =
    (stepWholeOs s' (unprivCtx obs) (.secUseKeyAead k aad)).1 ∧
    obsEquiv obs
      (stepWholeOs s (unprivCtx obs) (.secUseKeyAead k aad)).2
      (stepWholeOs s' (unprivCtx obs) (.secUseKeyAead k aad)).2 :=
  let h := stepWholeOs_noninterference obs s _ (unprivCtx obs) (.secUseKeyAead k aad)
    ⟨rfl, rfl, trivial⟩ (victim_keySecret_obsEquiv obs s k newSecret)
  ⟨h.1 rfl, h.2⟩

theorem victim_keySecret_isolated_trace (obs : DomainId) (s : WholeOsState)
    (k newSecret : Nat) (t : List (CallerCtx × WholeOsOp))
    (hauth : ∀ p ∈ t, unprivilegedAuthorized obs p.1 p.2) :
    let s' := { s with vaultSlots := updateFn s.vaultSlots k { s.vaultSlots k with keySecret := newSecret } }
    obsEquiv obs (execTrace s t) (execTrace s' t) :=
  execTrace_noninterference obs s _ t hauth (victim_keySecret_obsEquiv obs s k newSecret)

theorem victim_serverSecret_obsEquiv (obs : DomainId) (s : WholeOsState)
    (id newSecret : Nat) :
    obsEquiv obs s
      { s with tlsSessions := updateFn s.tlsSessions id { s.tlsSessions id with serverSecret := newSecret } } := by
  refine { obsEquiv_refl obs s with tlsSessions := ?_ }
  intro i
  by_cases h : i = id
  · subst h; simp [updateFn, tlsObsEquiv]
  · simp [updateFn, h, tlsObsEquiv_refl]

theorem victim_serverSecret_isolated_tlsAppData (obs : DomainId) (s : WholeOsState)
    (id newSecret dataTag : Nat) :
    let s' := { s with tlsSessions := updateFn s.tlsSessions id { s.tlsSessions id with serverSecret := newSecret } }
    (stepWholeOs s (unprivCtx obs) (.tlsAppData id dataTag)).1 =
    (stepWholeOs s' (unprivCtx obs) (.tlsAppData id dataTag)).1 :=
  (stepWholeOs_noninterference obs s _ (unprivCtx obs) (.tlsAppData id dataTag)
    ⟨rfl, rfl, trivial⟩ (victim_serverSecret_obsEquiv obs s id newSecret)).1 rfl

theorem victim_originSecret_obsEquiv (obs : DomainId) (s : WholeOsState)
    (oId newSecret : Nat) (o : WebOrigin)
    (ho : s.origins oId = some o) (hne : o.boundDomain ≠ obs) :
    obsEquiv obs s
      { s with origins := updateFn s.origins oId (some { o with originSecret := newSecret }) } := by
  refine { obsEquiv_refl obs s with origins := ?_ }
  intro i
  by_cases h : i = oId
  · subst h
    simp [updateFn, ho, originObsEquiv, hne]
  · simp [updateFn, h, originObsEquiv_refl]

theorem victim_originSecret_isolated_step (obs : DomainId) (s : WholeOsState)
    (oId newSecret : Nat) (o : WebOrigin) (op : WholeOsOp)
    (ho : s.origins oId = some o) (hne : o.boundDomain ≠ obs)
    (hauth : unprivilegedAuthorized obs (unprivCtx obs) op) :
    let s' := { s with origins := updateFn s.origins oId (some { o with originSecret := newSecret }) }
    (stepWholeOs s (unprivCtx obs) op).1 = (stepWholeOs s' (unprivCtx obs) op).1 ∧
    obsEquiv obs (stepWholeOs s (unprivCtx obs) op).2 (stepWholeOs s' (unprivCtx obs) op).2 :=
  let h := stepWholeOs_noninterference obs s _ (unprivCtx obs) op hauth
    (victim_originSecret_obsEquiv obs s oId newSecret o ho hne)
  ⟨h.1 rfl, h.2⟩

theorem victim_secretTag_obsEquiv (obs : DomainId) (s : WholeOsState)
    (slot newTag : Nat) (hne : (s.slots slot).owner ≠ obs) :
    obsEquiv obs s
      { s with slots := updateFn s.slots slot { s.slots slot with secretTag := newTag } } := by
  refine { obsEquiv_refl obs s with slots := ?_ }
  intro i
  by_cases h : i = slot
  · subst h
    simp [updateFn, slotObsEquiv, hne]
  · simp [updateFn, h, slotObsEquiv_refl]

theorem victim_secretTag_isolated_read (obs : DomainId) (s : WholeOsState)
    (slot newTag : Nat) (hne : (s.slots slot).owner ≠ obs) :
    let s' := { s with slots := updateFn s.slots slot { s.slots slot with secretTag := newTag } }
    (stepWholeOs s (unprivCtx obs) (.pureReadObserver slot)).1 =
    (stepWholeOs s' (unprivCtx obs) (.pureReadObserver slot)).1 ∧
    obsEquiv obs
      (stepWholeOs s (unprivCtx obs) (.pureReadObserver slot)).2
      (stepWholeOs s' (unprivCtx obs) (.pureReadObserver slot)).2 :=
  let h := stepWholeOs_noninterference obs s _ (unprivCtx obs) (.pureReadObserver slot)
    ⟨rfl, rfl, trivial⟩ (victim_secretTag_obsEquiv obs s slot newTag hne)
  ⟨h.1 rfl, h.2⟩

theorem victim_secretTag_isolated_trace (obs : DomainId) (s : WholeOsState)
    (slot newTag : Nat) (hne : (s.slots slot).owner ≠ obs)
    (t : List (CallerCtx × WholeOsOp))
    (hauth : ∀ p ∈ t, unprivilegedAuthorized obs p.1 p.2) :
    let s' := { s with slots := updateFn s.slots slot { s.slots slot with secretTag := newTag } }
    obsEquiv obs (execTrace s t) (execTrace s' t) :=
  execTrace_noninterference obs s _ t hauth (victim_secretTag_obsEquiv obs s slot newTag hne)

theorem victim_pipeSecret_obsEquiv (obs : DomainId) (s : WholeOsState)
    (newTag : Nat) (newZeroed : Bool) (hne : s.pipeBufOwner ≠ obs) :
    obsEquiv obs s
      { s with pipeSecretTag := newTag, pipeBufZeroed := newZeroed } :=
  { obsEquiv_refl obs s with
    pipe := ⟨rfl, rfl, rfl, fun h => absurd h hne⟩ }

theorem victim_pipeSecret_isolated_read (obs : DomainId) (s : WholeOsState)
    (newTag len : Nat) (newZeroed : Bool) (hne : s.pipeBufOwner ≠ obs) :
    let s' := { s with pipeSecretTag := newTag, pipeBufZeroed := newZeroed }
    (stepWholeOs s (unprivCtx obs) (.linuxPipeRead len)).1 =
    (stepWholeOs s' (unprivCtx obs) (.linuxPipeRead len)).1 :=
  (stepWholeOs_noninterference obs s _ (unprivCtx obs) (.linuxPipeRead len)
    ⟨rfl, rfl, trivial⟩ (victim_pipeSecret_obsEquiv obs s newTag newZeroed hne)).1 rfl

theorem victim_parcelSecret_obsEquiv (obs : DomainId) (s : WholeOsState)
    (pId newTag : Nat) (p : BinderParcel)
    (hp : s.binderParcels pId = some p)
    (hsne : p.sender ≠ obs) (htne : p.targetDomain ≠ obs) :
    obsEquiv obs s
      { s with binderParcels := updateFn s.binderParcels pId (some { p with secretTag := newTag }) } := by
  refine { obsEquiv_refl obs s with binderParcels := ?_ }
  intro i
  by_cases h : i = pId
  · subst h
    simp [updateFn, hp, parcelObsEquiv, hsne, htne]
  · simp [updateFn, h, parcelObsEquiv_refl]

theorem locked_privateSpace_secret_obsEquiv (obs : DomainId) (s : WholeOsState)
    (psSlot psOrigin psKey psParcel newMemTag newOrigSec newKeySec newParcelTag newLog : Nat)
    (psO : WebOrigin) (psP : BinderParcel)
    (hne : s.privateSpaceDomain ≠ obs)
    (hslotOwn : (s.slots psSlot).owner = s.privateSpaceDomain)
    (horig : s.origins psOrigin = some psO)
    (horigBound : psO.boundDomain = s.privateSpaceDomain)
    (hparcel : s.binderParcels psParcel = some psP)
    (hparcelS : psP.sender = s.privateSpaceDomain)
    (hparcelT : psP.targetDomain = s.privateSpaceDomain) :
    obsEquiv obs s {
      s with
      slots := updateFn s.slots psSlot { s.slots psSlot with secretTag := newMemTag }
      origins := updateFn s.origins psOrigin (some { psO with originSecret := newOrigSec })
      vaultSlots := updateFn s.vaultSlots psKey { s.vaultSlots psKey with keySecret := newKeySec }
      binderParcels := updateFn s.binderParcels psParcel (some { psP with secretTag := newParcelTag })
      observerLog := updateFn s.observerLog s.privateSpaceDomain newLog
    } :=
  { obsEquiv_refl obs s with
    slots := fun i => by
      by_cases h : i = psSlot
      · subst h; simp [updateFn, slotObsEquiv, hslotOwn, hne]
      · simp [updateFn, h, slotObsEquiv_refl]
    origins := fun i => by
      by_cases h : i = psOrigin
      · subst h; simp [updateFn, horig, originObsEquiv, horigBound, hne]
      · simp [updateFn, h, originObsEquiv_refl]
    vaultSlots := fun i => by
      by_cases h : i = psKey
      · subst h; simp [updateFn, vaultObsEquiv]
      · simp [updateFn, h, vaultObsEquiv_refl]
    binderParcels := fun i => by
      by_cases h : i = psParcel
      · subst h; simp [updateFn, hparcel, parcelObsEquiv, hparcelS, hparcelT, hne]
      · simp [updateFn, h, parcelObsEquiv_refl]
    observerLog := by simp [updateFn, hne.symm] }

theorem locked_privateSpace_secret_isolated_trace (obs : DomainId) (s : WholeOsState)
    (psSlot psOrigin psKey psParcel newMemTag newOrigSec newKeySec newParcelTag newLog : Nat)
    (psO : WebOrigin) (psP : BinderParcel)
    (t : List (CallerCtx × WholeOsOp)) (ctx : CallerCtx) (op : WholeOsOp)
    (hne : s.privateSpaceDomain ≠ obs)
    (hslotOwn : (s.slots psSlot).owner = s.privateSpaceDomain)
    (horig : s.origins psOrigin = some psO)
    (horigBound : psO.boundDomain = s.privateSpaceDomain)
    (hparcel : s.binderParcels psParcel = some psP)
    (hparcelS : psP.sender = s.privateSpaceDomain)
    (hparcelT : psP.targetDomain = s.privateSpaceDomain)
    (hobs : ctx.domain = obs)
    (ht : ∀ p ∈ t, unprivilegedAuthorized obs p.1 p.2)
    (hop : unprivilegedAuthorized obs ctx op) :
    let s' := {
      s with
      slots := updateFn s.slots psSlot { s.slots psSlot with secretTag := newMemTag }
      origins := updateFn s.origins psOrigin (some { psO with originSecret := newOrigSec })
      vaultSlots := updateFn s.vaultSlots psKey { s.vaultSlots psKey with keySecret := newKeySec }
      binderParcels := updateFn s.binderParcels psParcel (some { psP with secretTag := newParcelTag })
      observerLog := updateFn s.observerLog s.privateSpaceDomain newLog
    }
    (stepWholeOs (execTrace s t) ctx op).1 = (stepWholeOs (execTrace s' t) ctx op).1 ∧
    obsEquiv obs (execTrace s t) (execTrace s' t) := by
  have heq := locked_privateSpace_secret_obsEquiv obs s psSlot psOrigin psKey psParcel
    newMemTag newOrigSec newKeySec newParcelTag newLog psO psP
    hne hslotOwn horig horigBound hparcel hparcelS hparcelT
  exact ⟨execTrace_noninterference_outcome obs s _ t ctx op ht hop hobs heq,
         execTrace_noninterference obs s _ t ht heq⟩

theorem interleaved_victim_observer_noninterference (obs vic : DomainId)
    (s1 s2 : WholeOsState) (vicOp obsOp : WholeOsOp)
    (_hne : vic ≠ obs)
    (hvic : unprivilegedAuthorized obs (unprivCtx vic) vicOp)
    (hobs : unprivilegedAuthorized obs (unprivCtx obs) obsOp)
    (heq : obsEquiv obs s1 s2) :
    (stepWholeOs (stepWholeOs s1 (unprivCtx vic) vicOp).2 (unprivCtx obs) obsOp).1 =
    (stepWholeOs (stepWholeOs s2 (unprivCtx vic) vicOp).2 (unprivCtx obs) obsOp).1 ∧
    obsEquiv obs
      (stepWholeOs (stepWholeOs s1 (unprivCtx vic) vicOp).2 (unprivCtx obs) obsOp).2
      (stepWholeOs (stepWholeOs s2 (unprivCtx vic) vicOp).2 (unprivCtx obs) obsOp).2 := by
  have hstep1 := (stepWholeOs_noninterference obs s1 s2 (unprivCtx vic) vicOp hvic heq).2
  have hstep2 := stepWholeOs_noninterference obs
    (stepWholeOs s1 (unprivCtx vic) vicOp).2
    (stepWholeOs s2 (unprivCtx vic) vicOp).2
    (unprivCtx obs) obsOp hobs hstep1
  exact ⟨hstep2.1 rfl, hstep2.2⟩

theorem obsEquiv_nontrivial_witness :
    ∃ s1 s2 : WholeOsState,
      obsEquiv defaultUserDomain s1 s2 ∧
      (s1.vaultSlots 0).keySecret ≠ (s2.vaultSlots 0).keySecret := by
  let s1 := bootInitState
  let s2 := { s1 with vaultSlots := updateFn s1.vaultSlots 0 { s1.vaultSlots 0 with keySecret := 42 } }
  refine ⟨s1, s2, victim_keySecret_obsEquiv defaultUserDomain s1 0 42, ?_⟩
  simp [s1, s2, bootInitState, emptyVaultSlot, updateFn]

theorem unprivilegedAuthorized_inhabited (obs : DomainId) :
    ∃ ctx op, unprivilegedAuthorized obs ctx op :=
  ⟨unprivCtx obs, .pureReadObserver 0, rfl, rfl, trivial⟩

theorem victim_fpBank_obsEquiv (obs : DomainId) (s : WholeOsState)
    (bankIdx : Nat) (newZeroed : Bool) (newTag : Nat)
    (hown : (s.fpBanks bankIdx).owner ≠ obs) :
    obsEquiv obs s
      { s with fpBanks := updateFn s.fpBanks bankIdx { s.fpBanks bankIdx with zeroed := newZeroed, secretTag := newTag } } := by
  refine { obsEquiv_refl obs s with fpBanks := ?_ }
  intro i
  by_cases h : i = bankIdx
  · subst h
    simp [updateFn, fpBankObsEquiv, hown]
  · simp [updateFn, h, fpBankObsEquiv_refl]

theorem victim_fpBank_isolated_trace (obs : DomainId) (s : WholeOsState)
    (bankIdx : Nat) (newZeroed : Bool) (newTag : Nat)
    (t : List (CallerCtx × WholeOsOp)) (ctx : CallerCtx) (op : WholeOsOp)
    (hown : (s.fpBanks bankIdx).owner ≠ obs)
    (hobs : ctx.domain = obs)
    (ht : ∀ p ∈ t, unprivilegedAuthorized obs p.1 p.2)
    (hop : unprivilegedAuthorized obs ctx op) :
    let s' := { s with fpBanks := updateFn s.fpBanks bankIdx { s.fpBanks bankIdx with zeroed := newZeroed, secretTag := newTag } }
    (stepWholeOs (execTrace s t) ctx op).1 = (stepWholeOs (execTrace s' t) ctx op).1 ∧
    obsEquiv obs (execTrace s t) (execTrace s' t) := by
  have heq := victim_fpBank_obsEquiv obs s bankIdx newZeroed newTag hown
  exact ⟨execTrace_noninterference_outcome obs s _ t ctx op ht hop hobs heq,
         execTrace_noninterference obs s _ t ht heq⟩

theorem victim_hwFp_obsEquiv (obs : DomainId) (s : WholeOsState)
    (newZeroed : Bool) (newHwTag : Nat)
    (hown : s.fpOwnerValid = true ∧ s.fpOwnerDomain ≠ obs) :
    obsEquiv obs s
      { s with hwFpZeroed := newZeroed, hwFpSecretTag := newHwTag } :=
  { obsEquiv_refl obs s with
    hwFp := fun ⟨_, hd⟩ => absurd hd hown.2 }

theorem victim_hwFp_isolated_trace (obs : DomainId) (s : WholeOsState)
    (newZeroed : Bool) (newHwTag : Nat)
    (t : List (CallerCtx × WholeOsOp)) (ctx : CallerCtx) (op : WholeOsOp)
    (hown : s.fpOwnerValid = true ∧ s.fpOwnerDomain ≠ obs)
    (hobs : ctx.domain = obs)
    (ht : ∀ p ∈ t, unprivilegedAuthorized obs p.1 p.2)
    (hop : unprivilegedAuthorized obs ctx op) :
    let s' := { s with hwFpZeroed := newZeroed, hwFpSecretTag := newHwTag }
    (stepWholeOs (execTrace s t) ctx op).1 = (stepWholeOs (execTrace s' t) ctx op).1 ∧
    obsEquiv obs (execTrace s t) (execTrace s' t) := by
  have heq := victim_hwFp_obsEquiv obs s newZeroed newHwTag hown
  exact ⟨execTrace_noninterference_outcome obs s _ t ctx op ht hop hobs heq,
         execTrace_noninterference obs s _ t ht heq⟩

end BraceWholeOs
