import BraceWholeOs.WholeOsStateAndOps
set_option autoImplicit false

namespace BraceWholeOs

def ctxKernel : CallerCtx :=
  { domain := kernelDomain
    isKernel := true
    isHalInit := false
    isUserGesture := false
    attestationValid := true
    authEpoch := 1 }

def ctxHalInit : CallerCtx :=
  { domain := kernelDomain
    isKernel := true
    isHalInit := true
    isUserGesture := false
    attestationValid := true
    authEpoch := 1 }

def ctxUser : CallerCtx :=
  { domain := defaultUserDomain
    isKernel := false
    isHalInit := false
    isUserGesture := false
    attestationValid := true
    authEpoch := 1 }

def ctxUserGesture : CallerCtx :=
  { domain := defaultUserDomain
    isKernel := false
    isHalInit := false
    isUserGesture := true
    attestationValid := true
    authEpoch := 1 }

def ctxOtherUser : CallerCtx :=
  { domain := 3
    isKernel := false
    isHalInit := false
    isUserGesture := false
    attestationValid := true
    authEpoch := 1 }

def ctxPrivateSpace : CallerCtx :=
  { domain := defaultPrivateSpaceDomain
    isKernel := false
    isHalInit := false
    isUserGesture := true
    attestationValid := true
    authEpoch := 1 }

private theorem stepWholeOs_unfold (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (P : WholeOsState -> Prop)
    (h1 : P (stepHalOp s caller op).2)
    (h2 : P (stepKernOp s caller op).2)
    (h3 : P (stepDriverMobileOp s caller op).2)
    (h4 : P (stepLinuxOp s caller op).2)
    (h5 : P (stepSysDexOp s caller op).2)
    (h6 : P (stepBinderOp s caller op).2)
    (h7 : P (stepSecTlsOp s caller op).2)
    (h8 : P (stepPkgPermPlatOp s caller op).2)
    (h9 : P (stepPocketCapUiOp s caller op).2) :
    P (stepWholeOs s caller op).2 := by
  cases op <;> simp only [stepWholeOs] <;> assumption

private def keepHw (a b : WholeOsState) : Prop :=
  b.sctlrWxn = a.sctlrWxn ∧ b.sctlrSpanZero = a.sctlrSpanZero ∧ b.smmuBypassDisabled = a.smmuBypassDisabled

private def keepPipe (a b : WholeOsState) : Prop :=
  b.pipeOpen = a.pipeOpen ∧ b.pipeBufZeroed = a.pipeBufZeroed ∧
  b.pipeUnread = a.pipeUnread ∧ b.pipeSecretTag = a.pipeSecretTag

private def keepCaps (a b : WholeOsState) : Prop :=
  b.caps = a.caps ∧ b.nextGen = a.nextGen

private def keepBinder (a b : WholeOsState) : Prop :=
  b.serviceAlive = a.serviceAlive ∧ b.binderParcels = a.binderParcels

private def keepCnsa (a b : WholeOsState) : Prop :=
  b.cnsa2Only = a.cnsa2Only ∧ b.activeClassicalCrypto = a.activeClassicalCrypto

private def keepVault (a b : WholeOsState) : Prop :=
  b.lockState = a.lockState ∧ b.vaultSlots = a.vaultSlots

private def keepTlsPkg (a b : WholeOsState) : Prop :=
  b.tlsSessions = a.tlsSessions ∧ b.pkgs = a.pkgs

private def keepUiPocket (a b : WholeOsState) : Prop :=
  b.lockState = a.lockState ∧ b.usbcDataAllowed = a.usbcDataAllowed ∧
  b.privateSpaceLocked = a.privateSpaceLocked ∧ b.privateSpaceDomain = a.privateSpaceDomain ∧
  b.foregroundDomain = a.foregroundDomain ∧ b.leases = a.leases

private def keepWeb (a b : WholeOsState) : Prop :=
  b.origins = a.origins ∧ b.topSurfaceUnoccluded = a.topSurfaceUnoccluded

private def keepCore (a b : WholeOsState) : Prop :=
  keepHw a b ∧ keepPipe a b ∧ keepCaps a b ∧ keepBinder a b ∧ keepCnsa a b ∧
  keepVault a b ∧ keepTlsPkg a b ∧ keepUiPocket a b ∧ keepWeb a b ∧
  b.bootRollbackCounter = a.bootRollbackCounter ∧ b.slots = a.slots

private theorem keepHw_refl (s : WholeOsState) : keepHw s s := ⟨rfl, rfl, rfl⟩
private theorem keepPipe_refl (s : WholeOsState) : keepPipe s s := ⟨rfl, rfl, rfl, rfl⟩
private theorem keepCaps_refl (s : WholeOsState) : keepCaps s s := ⟨rfl, rfl⟩
private theorem keepBinder_refl (s : WholeOsState) : keepBinder s s := ⟨rfl, rfl⟩
private theorem keepCnsa_refl (s : WholeOsState) : keepCnsa s s := ⟨rfl, rfl⟩
private theorem keepVault_refl (s : WholeOsState) : keepVault s s := ⟨rfl, rfl⟩
private theorem keepTlsPkg_refl (s : WholeOsState) : keepTlsPkg s s := ⟨rfl, rfl⟩
private theorem keepUiPocket_refl (s : WholeOsState) : keepUiPocket s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem keepWeb_refl (s : WholeOsState) : keepWeb s s := ⟨rfl, rfl⟩

private theorem stepHalOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepHalOp s c op).2
    keepPipe s s' ∧ keepCaps s s' ∧ keepBinder s s' ∧ keepCnsa s s' ∧
    keepVault s s' ∧ keepTlsPkg s s' ∧ keepUiPocket s s' ∧ keepWeb s s' ∧
    s'.bootRollbackCounter = s.bootRollbackCounter := by
  dsimp only [stepHalOp]
  cases op <;> dsimp only <;>
    repeat (first | split | exact ⟨keepPipe_refl s, keepCaps_refl s, keepBinder_refl s,
      keepCnsa_refl s, keepVault_refl s, keepTlsPkg_refl s, keepUiPocket_refl s,
      keepWeb_refl s, rfl⟩)

private theorem stepKernOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepKernOp s c op).2
    keepHw s s' ∧ keepPipe s s' ∧ keepCnsa s s' ∧ keepVault s s' ∧
    keepTlsPkg s s' ∧ keepWeb s s' ∧ s'.bootRollbackCounter = s.bootRollbackCounter ∧
    s'.serviceAlive = s.serviceAlive ∧ s'.lockState = s.lockState ∧
    s'.usbcDataAllowed = s.usbcDataAllowed ∧ s'.privateSpaceLocked = s.privateSpaceLocked ∧
    s'.privateSpaceDomain = s.privateSpaceDomain ∧ s'.leases = s.leases := by
  dsimp only [stepKernOp, switchForegroundCleanFp]
  cases op <;> dsimp only <;>
    repeat (first | split | exact ⟨keepHw_refl s, keepPipe_refl s, keepCnsa_refl s,
      keepVault_refl s, keepTlsPkg_refl s, keepWeb_refl s, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem stepDriverMobileOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepDriverMobileOp s c op).2
    keepHw s s' ∧ keepPipe s s' ∧ keepCaps s s' ∧ keepBinder s s' ∧ keepCnsa s s' ∧
    keepVault s s' ∧ keepTlsPkg s s' ∧ keepUiPocket s s' ∧ keepWeb s s' ∧
    s'.bootRollbackCounter = s.bootRollbackCounter := by
  dsimp only [stepDriverMobileOp]
  cases op <;> dsimp only <;>
    repeat (first | split | exact ⟨keepHw_refl s, keepPipe_refl s, keepCaps_refl s,
      keepBinder_refl s, keepCnsa_refl s, keepVault_refl s, keepTlsPkg_refl s,
      keepUiPocket_refl s, keepWeb_refl s, rfl⟩)

private theorem stepLinuxOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepLinuxOp s c op).2
    keepHw s s' ∧ keepCaps s s' ∧ keepCnsa s s' ∧ keepVault s s' ∧
    keepTlsPkg s s' ∧ keepUiPocket s s' ∧ keepWeb s s' ∧
    s'.bootRollbackCounter = s.bootRollbackCounter ∧ s'.serviceAlive = s.serviceAlive := by
  dsimp only [stepLinuxOp]
  cases op <;> dsimp only <;>
    repeat (first | split | exact ⟨keepHw_refl s, keepCaps_refl s, keepCnsa_refl s,
      keepVault_refl s, keepTlsPkg_refl s, keepUiPocket_refl s, keepWeb_refl s, rfl, rfl⟩)

private theorem stepSysDexOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepSysDexOp s c op).2
    keepHw s s' ∧ keepPipe s s' ∧ keepCaps s s' ∧ keepBinder s s' ∧ keepCnsa s s' ∧
    keepVault s s' ∧ keepTlsPkg s s' ∧ keepWeb s s' ∧
    s'.bootRollbackCounter = s.bootRollbackCounter ∧ s'.lockState = s.lockState ∧
    s'.usbcDataAllowed = s.usbcDataAllowed ∧ s'.privateSpaceLocked = s.privateSpaceLocked ∧
    s'.privateSpaceDomain = s.privateSpaceDomain ∧ s'.leases = s.leases := by
  have hr := And.intro (keepHw_refl s) (And.intro (keepPipe_refl s) (And.intro (keepCaps_refl s)
    (And.intro (keepBinder_refl s) (And.intro (keepCnsa_refl s) (And.intro (keepVault_refl s)
    (And.intro (keepTlsPkg_refl s) (And.intro (keepWeb_refl s)
    (And.intro (rfl : s.bootRollbackCounter = s.bootRollbackCounter)
    (And.intro (rfl : s.lockState = s.lockState)
    (And.intro (rfl : s.usbcDataAllowed = s.usbcDataAllowed)
    (And.intro (rfl : s.privateSpaceLocked = s.privateSpaceLocked)
    (And.intro (rfl : s.privateSpaceDomain = s.privateSpaceDomain)
    (rfl : s.leases = s.leases)))))))))))))
  cases op <;> dsimp only [stepSysDexOp, switchForegroundCleanFp]
  case dexVerifyTranslate pkgId _ _ =>
    cases s.pkgs pkgId <;> dsimp only
    · exact hr
    · split <;> exact hr
  all_goals repeat (first | exact hr | split)

private theorem stepBinderOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepBinderOp s c op).2
    keepHw s s' ∧ keepPipe s s' ∧ keepCaps s s' ∧ keepCnsa s s' ∧ keepVault s s' ∧
    keepTlsPkg s s' ∧ keepUiPocket s s' ∧ keepWeb s s' ∧
    s'.bootRollbackCounter = s.bootRollbackCounter ∧ s'.slots = s.slots := by
  have hr := And.intro (keepHw_refl s) (And.intro (keepPipe_refl s) (And.intro (keepCaps_refl s)
    (And.intro (keepCnsa_refl s) (And.intro (keepVault_refl s) (And.intro (keepTlsPkg_refl s)
    (And.intro (keepUiPocket_refl s) (And.intro (keepWeb_refl s)
    (And.intro (rfl : s.bootRollbackCounter = s.bootRollbackCounter) (rfl : s.slots = s.slots)))))))))
  cases op <;> dsimp only [stepBinderOp]
  case binderReadParcel parcelId =>
    cases s.binderParcels parcelId <;> dsimp only
    · exact hr
    · split <;> exact hr
  all_goals first | exact hr | (split <;> exact hr)

private theorem stepSecTlsOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepSecTlsOp s c op).2
    keepHw s s' ∧ keepPipe s s' ∧ keepCaps s s' ∧ keepCnsa s s' ∧ keepWeb s s' ∧
    s'.bootRollbackCounter = s.bootRollbackCounter ∧ s'.serviceAlive = s.serviceAlive ∧
    s'.pkgs = s.pkgs ∧ s'.privateSpaceLocked = s.privateSpaceLocked ∧
    s'.privateSpaceDomain = s.privateSpaceDomain ∧ s'.foregroundDomain = s.foregroundDomain ∧
    s'.leases = s.leases := by
  dsimp only [stepSecTlsOp]
  cases op <;> dsimp only <;>
    repeat (first | split | exact ⟨keepHw_refl s, keepPipe_refl s, keepCaps_refl s,
      keepCnsa_refl s, keepWeb_refl s, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem stepPkgPermPlatOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepPkgPermPlatOp s c op).2
    keepHw s s' ∧ keepPipe s s' ∧ keepCaps s s' ∧ keepBinder s s' ∧ keepCnsa s s' ∧
    keepVault s s' ∧ keepWeb s s' ∧ s'.slots = s.slots ∧
    s'.usbcDataAllowed = s.usbcDataAllowed ∧ s'.privateSpaceLocked = s.privateSpaceLocked ∧
    s'.privateSpaceDomain = s.privateSpaceDomain := by
  have hr := And.intro (keepHw_refl s) (And.intro (keepPipe_refl s) (And.intro (keepCaps_refl s)
    (And.intro (keepBinder_refl s) (And.intro (keepCnsa_refl s) (And.intro (keepVault_refl s)
    (And.intro (keepWeb_refl s) (And.intro (rfl : s.slots = s.slots)
    (And.intro (rfl : s.usbcDataAllowed = s.usbcDataAllowed)
    (And.intro (rfl : s.privateSpaceLocked = s.privateSpaceLocked)
    (rfl : s.privateSpaceDomain = s.privateSpaceDomain))))))))))
  cases op <;> dsimp only [stepPkgPermPlatOp, switchForegroundCleanFp]
  case pkgLocalInstall pkgId _ _ _ _ _ =>
    cases s.pkgs pkgId <;> dsimp only <;> split <;> exact hr
  case permUseScoped _ =>
    split <;> first | exact hr | (split <;> exact hr)
  case platPasskeyAutofill originId _ =>
    cases s.origins originId <;> dsimp only
    · exact hr
    · split <;> exact hr
  all_goals repeat (first | exact hr | split)

private theorem stepPocketCapUiOp_keep (s : WholeOsState) (c : CallerCtx) (op : WholeOsOp) :
    let s' := (stepPocketCapUiOp s c op).2
    keepHw s s' ∧ keepPipe s s' ∧ keepCaps s s' ∧ keepBinder s s' ∧ keepCnsa s s' ∧
    keepVault s s' ∧ keepTlsPkg s s' ∧ s'.bootRollbackCounter = s.bootRollbackCounter ∧
    s'.slots = s.slots ∧ s'.privateSpaceDomain = s.privateSpaceDomain ∧ s'.leases = s.leases ∧
    s'.topSurfaceUnoccluded = s.topSurfaceUnoccluded := by
  have hr := And.intro (keepHw_refl s) (And.intro (keepPipe_refl s) (And.intro (keepCaps_refl s)
    (And.intro (keepBinder_refl s) (And.intro (keepCnsa_refl s) (And.intro (keepVault_refl s)
    (And.intro (keepTlsPkg_refl s)
    (And.intro (rfl : s.bootRollbackCounter = s.bootRollbackCounter)
    (And.intro (rfl : s.slots = s.slots)
    (And.intro (rfl : s.privateSpaceDomain = s.privateSpaceDomain)
    (And.intro (rfl : s.leases = s.leases) (rfl : s.topSurfaceUnoccluded = s.topSurfaceUnoccluded)))))))))))
  cases op <;> dsimp only [stepPocketCapUiOp, switchForegroundCleanFp]
  case pocketSetPrivateSpaceLock locked =>
    split
    · cases locked <;> repeat (first | exact hr | split)
    · exact hr
  case capWebviewMapPage originId _ _ _ =>
    split <;> split <;> exact hr
  case capWebviewCrossOrigin srcId dstId =>
    cases s.origins srcId <;> cases s.origins dstId <;> dsimp only
    · exact hr
    · exact hr
    · exact hr
    · split <;> exact hr
  all_goals repeat (first | exact hr | split)

private theorem invHw_of_keep {a b : WholeOsState} (hk : keepHw a b) (h : invHwHardening a) : invHwHardening b := by
  rcases hk with ⟨h1, h2, h3⟩; rcases h with ⟨a1, a2, a3⟩; exact ⟨h1.trans a1, h2.trans a2, h3.trans a3⟩

private theorem invCnsa_of_keep {a b : WholeOsState} (hk : keepCnsa a b) (h : invCnsa2Only a) : invCnsa2Only b := by
  exact ⟨hk.1.trans h.1, hk.2.trans h.2⟩

private theorem invBoot_of_keep {a b : WholeOsState} (hr : b.bootRollbackCounter = a.bootRollbackCounter)
    (hc : b.cnsa2Only = a.cnsa2Only) (h : invPlatformBoot a) : invPlatformBoot b := by
  exact ⟨hr.symm ▸ h.1, hc.trans h.2⟩

private theorem invMemWx_of_eq {a b : WholeOsState} (hs : b.slots = a.slots) (h : invMemWxAndMaxProt a) :
    invMemWxAndMaxProt b := by
  intro i; rw [hs]; exact h i

private theorem invZeroed_of_keep {a b : WholeOsState} (hs : b.slots = a.slots) (hp : keepPipe a b)
    (h : invZeroedFreeMemory a) : invZeroedFreeMemory b := by
  constructor
  · intro i hi; rw [hs] at hi ⊢; exact h.1 i hi
  · intro ho; rw [hp.1] at ho; rw [hp.2.1, hp.2.2.1, hp.2.2.2]; exact h.2 ho

private theorem invCap_of_keep {a b : WholeOsState} (hk : keepCaps a b) (h : invCapSafety a) : invCapSafety b := by
  intro i hi; rw [hk.1] at hi ⊢; rw [hk.2]; exact h i hi

private theorem invDma_of_keep {a b : WholeOsState} (hs : b.slots = a.slots) (hsmmu : b.smmuBypassDisabled = a.smmuBypassDisabled)
    (h : invDmaSmmuIsolation a) : invDmaSmmuIsolation b := by
  intro i hi
  rw [hs] at hi ⊢
  have r := h i hi
  exact ⟨r.1, r.2.1, hsmmu.trans r.2.2⟩

private theorem invBinder_of_keep {a b : WholeOsState} (hs : b.slots = a.slots) (hb : keepBinder a b)
    (h : invBinderLiveness a) : invBinderLiveness b := by
  intro pId p hp hnd; rw [hb.2] at hp; rw [hb.1, hs]; exact h pId p hp hnd

private theorem invVault_of_keep {a b : WholeOsState} (hk : keepVault a b) (h : invVaultKeystore a) : invVaultKeystore b := by
  intro k; rw [hk.1, hk.2]; exact h k

private theorem invTlsPkg_of_keep {a b : WholeOsState} (hk : keepTlsPkg a b) (h : invTlsAndPkg a) : invTlsAndPkg b := by
  exact ⟨fun id ha => by rw [hk.1] at ha ⊢; exact h.1 id ha,
         fun id p hp => by rw [hk.2] at hp; exact h.2 id p hp⟩

private theorem invUi_of_keep {a b : WholeOsState} (hk : keepUiPocket a b) (h : invUiPrivacyAndPocket a) :
    invUiPrivacyAndPocket b := by
  rw [invUiPrivacyAndPocket, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2]; exact h

private theorem invWeb_of_keep {a b : WholeOsState} (hk : keepWeb a b) (h : invWebviewAndA11y a) : invWebviewAndA11y b := by
  rw [invWebviewAndA11y, hk.1, hk.2]; exact h

theorem stepWholeOs_preserves_invHwHardening (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invHwHardening s) : invHwHardening (stepWholeOs s caller op).2 := by
  have hhal : invHwHardening (stepHalOp s caller op).2 := by
    cases op <;> dsimp only [stepHalOp]
    case halEnforceSctlr _ _ _ => split <;> first | exact ⟨rfl, rfl, rfl⟩ | exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  cases op <;> simp only [stepWholeOs]
  all_goals first
    | exact hhal
    | exact invHw_of_keep (stepKernOp_keep s caller _).1 h
    | exact invHw_of_keep (stepDriverMobileOp_keep s caller _).1 h
    | exact invHw_of_keep (stepLinuxOp_keep s caller _).1 h
    | exact invHw_of_keep (stepSysDexOp_keep s caller _).1 h
    | exact invHw_of_keep (stepBinderOp_keep s caller _).1 h
    | exact invHw_of_keep (stepSecTlsOp_keep s caller _).1 h
    | exact invHw_of_keep (stepPkgPermPlatOp_keep s caller _).1 h
    | exact invHw_of_keep (stepPocketCapUiOp_keep s caller _).1 h

theorem stepWholeOs_preserves_invCnsa2Only (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invCnsa2Only s) : invCnsa2Only (stepWholeOs s caller op).2 := by
  apply stepWholeOs_unfold s caller op invCnsa2Only
  · exact invCnsa_of_keep (stepHalOp_keep s caller op).2.2.2.1 h
  · exact invCnsa_of_keep (stepKernOp_keep s caller op).2.2.1 h
  · exact invCnsa_of_keep (stepDriverMobileOp_keep s caller op).2.2.2.2.1 h
  · exact invCnsa_of_keep (stepLinuxOp_keep s caller op).2.2.1 h
  · exact invCnsa_of_keep (stepSysDexOp_keep s caller op).2.2.2.2.1 h
  · exact invCnsa_of_keep (stepBinderOp_keep s caller op).2.2.2.1 h
  · exact invCnsa_of_keep (stepSecTlsOp_keep s caller op).2.2.2.1 h
  · exact invCnsa_of_keep (stepPkgPermPlatOp_keep s caller op).2.2.2.2.1 h
  · exact invCnsa_of_keep (stepPocketCapUiOp_keep s caller op).2.2.2.2.1 h

theorem stepWholeOs_preserves_invPlatformBoot (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invPlatformBoot s) : invPlatformBoot (stepWholeOs s caller op).2 := by
  have hpkg : invPlatformBoot (stepPkgPermPlatOp s caller op).2 := by
    cases op <;> dsimp only [stepPkgPermPlatOp]
    case pkgLocalInstall pkgId _ _ _ _ _ =>
      cases s.pkgs pkgId <;> dsimp only <;> split <;> exact h
    case platVerifyBoot _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨Nat.le_trans h.1 hc.1.2, h.2⟩
      · exact h
    case permUseScoped _ => split <;> first | exact h | (split <;> exact h)
    case platPasskeyAutofill oId _ =>
      cases s.origins oId <;> dsimp only
      · exact h
      · split <;> exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hhal : invPlatformBoot (stepHalOp s caller op).2 := by
    have k := stepHalOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.2.2.2 k.2.2.2.1.1 h
  have hkern : invPlatformBoot (stepKernOp s caller op).2 := by
    have k := stepKernOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.2.1 k.2.2.1.1 h
  have hdrv : invPlatformBoot (stepDriverMobileOp s caller op).2 := by
    have k := stepDriverMobileOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.2.2.2.2 k.2.2.2.2.1.1 h
  have hlin : invPlatformBoot (stepLinuxOp s caller op).2 := by
    have k := stepLinuxOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.2.2.1 k.2.2.1.1 h
  have hsys : invPlatformBoot (stepSysDexOp s caller op).2 := by
    have k := stepSysDexOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.2.2.2.1 k.2.2.2.2.1.1 h
  have hbind : invPlatformBoot (stepBinderOp s caller op).2 := by
    have k := stepBinderOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.2.2.2.1 k.2.2.2.1.1 h
  have hsec : invPlatformBoot (stepSecTlsOp s caller op).2 := by
    have k := stepSecTlsOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.1 k.2.2.2.1.1 h
  have hpock : invPlatformBoot (stepPocketCapUiOp s caller op).2 := by
    have k := stepPocketCapUiOp_keep s caller op; exact invBoot_of_keep k.2.2.2.2.2.2.2.1 k.2.2.2.2.1.1 h
  cases op <;> simp only [stepWholeOs] <;>
    first | exact hpkg | exact hhal | exact hkern | exact hdrv | exact hlin | exact hsys | exact hbind | exact hsec | exact hpock

private theorem updateFn_slots_invMemWx (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invMemWxAndMaxProt s)
    (hm : ms.prot.isWx = false ∧ ms.maxProt.isWx = false ∧ ms.prot.within ms.maxProt = true) :
    ∀ i, (updateFn s.slots slot ms i).prot.isWx = false ∧
         (updateFn s.slots slot ms i).maxProt.isWx = false ∧
         (updateFn s.slots slot ms i).prot.within (updateFn s.slots slot ms i).maxProt = true := by
  intro i
  by_cases hi : i = slot
  · subst hi; simp [hm]
  · simp [hi, h i]

theorem stepWholeOs_preserves_invMemWxAndMaxProt (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invMemWxAndMaxProt s) : invMemWxAndMaxProt (stepWholeOs s caller op).2 := by
  have hhal : invMemWxAndMaxProt (stepHalOp s caller op).2 := by
    cases op <;> dsimp only [stepHalOp]
    case halClaimDmaRegion slot _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h (h slot)
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hkern : invMemWxAndMaxProt (stepKernOp s caller op).2 := by
    cases op <;> dsimp only [stepKernOp]
    case kernAllocSlab slot _ _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h ⟨rfl, rfl, prot_within_refl ProtFlags.rw⟩
      · exact h
    case kernFreeSlab slot =>
      split
      · exact updateFn_slots_invMemWx s slot _ h ⟨rfl, rfl, prot_within_none ProtFlags.none⟩
      · exact h
    case kernReallocSlab slot _ _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h ⟨rfl, rfl, prot_within_refl ProtFlags.rw⟩
      · exact h
    case kernDrainRemoteSlab slot _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h ⟨rfl, rfl, prot_within_none ProtFlags.none⟩
      · exact h
    case kernMapPte slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact updateFn_slots_invMemWx s slot _ h ⟨hc.1.2, (h slot).2.1, hc.2⟩
      · exact h
    case kernBreakPte slot =>
      split
      · exact updateFn_slots_invMemWx s slot _ h ⟨rfl, (h slot).2.1, prot_within_none _⟩
      · exact h
    case kernDmaSubmit slot _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h (h slot)
      · exact h
    case kernDmaComplete slot _ _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h (h slot)
      · exact h
    case kernResetDomain _ slot =>
      split
      · exact updateFn_slots_invMemWx s slot _ h ⟨rfl, rfl, prot_within_none ProtFlags.none⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hdrv : invMemWxAndMaxProt (stepDriverMobileOp s caller op).2 := by
    cases op <;> dsimp only [stepDriverMobileOp]
    case mobileSmmuGrant slot _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h (h slot)
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hlin : invMemWxAndMaxProt (stepLinuxOp s caller op).2 := by
    cases op <;> dsimp only [stepLinuxOp]
    case linuxMmap slot _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact updateFn_slots_invMemWx s slot _ h ⟨hc.1.1.2, hc.1.2, hc.2⟩
      · exact h
    case linuxMprotect slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact updateFn_slots_invMemWx s slot _ h ⟨hc.1.2, (h slot).2.1, hc.2⟩
      · exact h
    case linuxFork srcSlot dstSlot _ =>
      split
      · intro i
        have hsrc := h srcSlot
        have hro_wx : ({ (s.slots srcSlot).prot with w := false } : ProtFlags).isWx = false := by
          simp [ProtFlags.isWx]
        have hro_within : ({ (s.slots srcSlot).prot with w := false } : ProtFlags).within (s.slots srcSlot).maxProt = true := by
          have hw := hsrc.2.2
          cases hp : (s.slots srcSlot).prot
          cases hm : (s.slots srcSlot).maxProt
          rw [hp, hm] at hw
          simp only [ProtFlags.within, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw ⊢
          exact ⟨⟨hw.1.1, Or.inl trivial⟩, hw.2⟩
        by_cases hd : i = dstSlot
        · subst hd; simp [hro_wx, hsrc.2.1, hro_within]
        · by_cases hs : i = srcSlot
          · subst hs; simp only [updateFn_other _ _ _ _ hd, updateFn_same]; exact ⟨hro_wx, hsrc.2.1, hro_within⟩
          · simp only [updateFn_other _ _ _ _ hd, updateFn_other _ _ _ _ hs]; exact h i
      · exact h
    case linuxCowWriteFault slot =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hsrc := h slot
        have hwx : ({ (s.slots slot).prot with w := true } : ProtFlags).isWx = false := by
          simp [ProtFlags.isWx, hc.2]
        have hw : ({ (s.slots slot).prot with w := true } : ProtFlags).within (s.slots slot).maxProt = true := by
          have hw0 := hsrc.2.2
          have hmw : (s.slots slot).maxProt.w = true := hc.1.2
          cases hp : (s.slots slot).prot
          cases hm : (s.slots slot).maxProt
          rw [hm] at hmw
          simp only [hp, hm, ProtFlags.within, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw0 ⊢
          exact ⟨⟨hw0.1.1, Or.inr hmw⟩, hw0.2⟩
        exact updateFn_slots_invMemWx s slot _ h ⟨hwx, hsrc.2.1, hw⟩
      · exact h
    case linuxSpliceCopy dstSlot _ =>
      split
      · exact updateFn_slots_invMemWx s dstSlot _ h (h dstSlot)
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsys : invMemWxAndMaxProt (stepSysDexOp s caller op).2 := by
    cases op <;> dsimp only [stepSysDexOp]
    case fsCowCommit slot _ =>
      split
      · exact updateFn_slots_invMemWx s slot _ h (h slot)
      · exact h
    case dexVerifyTranslate pkgId slot _ =>
      cases s.pkgs pkgId <;> dsimp only
      · exact h
      · split
        · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact updateFn_slots_invMemWx s slot _ h ⟨hc.1.2, (h slot).2.1, hc.2⟩
        · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsec : invMemWxAndMaxProt (stepSecTlsOp s caller op).2 := by
    cases op <;> dsimp only [stepSecTlsOp]
    case secEmergencyWipe _ slot =>
      split
      · exact updateFn_slots_invMemWx s slot _ h ⟨rfl, rfl, prot_within_none ProtFlags.none⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  cases op <;> simp only [stepWholeOs]
  all_goals first
    | exact hhal | exact hkern | exact hdrv | exact hlin | exact hsys | exact hsec
    | exact invMemWx_of_eq (stepBinderOp_keep s caller _).2.2.2.2.2.2.2.2.2 h
    | exact invMemWx_of_eq (stepPkgPermPlatOp_keep s caller _).2.2.2.2.2.2.2.1 h
    | exact invMemWx_of_eq (stepPocketCapUiOp_keep s caller _).2.2.2.2.2.2.2.2.1 h

private theorem updateFn_slots_invZeroed (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : ∀ i, (s.slots i).allocated = false -> (s.slots i).zeroed = true ∧ (s.slots i).secretTag = 0)
    (hm : ms.allocated = false -> ms.zeroed = true ∧ ms.secretTag = 0) :
    ∀ i, (updateFn s.slots slot ms i).allocated = false ->
         (updateFn s.slots slot ms i).zeroed = true ∧ (updateFn s.slots slot ms i).secretTag = 0 := by
  intro i hi
  by_cases heq : i = slot
  · subst heq; simp only [updateFn_same] at hi ⊢; exact hm hi
  · simp only [updateFn_other _ _ _ _ heq] at hi ⊢; exact h i hi

theorem stepWholeOs_preserves_invZeroedFreeMemory (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invZeroedFreeMemory s) : invZeroedFreeMemory (stepWholeOs s caller op).2 := by
  have hhal : invZeroedFreeMemory (stepHalOp s caller op).2 := by
    cases op <;> dsimp only [stepHalOp]
    case halClaimDmaRegion slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hkern : invZeroedFreeMemory (stepKernOp s caller op).2 := by
    cases op <;> dsimp only [stepKernOp]
    case kernAllocSlab slot _ _ =>
      split
      · exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by cases hf), h.2⟩
      · exact h
    case kernFreeSlab slot =>
      split
      · exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun _ => ⟨rfl, rfl⟩), h.2⟩
      · exact h
    case kernReallocSlab slot _ _ =>
      split
      · exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by cases hf), h.2⟩
      · exact h
    case kernDrainRemoteSlab slot _ =>
      split
      · exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun _ => ⟨rfl, rfl⟩), h.2⟩
      · exact h
    case kernMapPte slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    case kernBreakPte slot =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    case kernDmaSubmit slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    case kernDmaComplete slot _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    case kernResetDomain _ slot =>
      split
      · exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun _ => ⟨rfl, rfl⟩), h.2⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hdrv : invZeroedFreeMemory (stepDriverMobileOp s caller op).2 := by
    cases op <;> dsimp only [stepDriverMobileOp]
    case mobileSmmuGrant slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hlin : invZeroedFreeMemory (stepLinuxOp s caller op).2 := by
    cases op <;> dsimp only [stepLinuxOp]
    case linuxMmap slot _ _ =>
      split
      · exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by cases hf), h.2⟩
      · exact h
    case linuxMprotect slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    case linuxFork srcSlot dstSlot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        refine ⟨?_, h.2⟩
        intro i hi
        by_cases hd : i = dstSlot
        · subst hd; simp at hi
        · by_cases hs : i = srcSlot
          · subst hs; simp_all
          · simp only [updateFn_other _ _ _ _ hd, updateFn_other _ _ _ _ hs] at hi ⊢; exact h.1 i hi
      · exact h
    case linuxCowWriteFault slot =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    case linuxPipeWrite _ _ =>
      split
      · exact ⟨h.1, fun hf => by cases hf⟩
      · exact h
    case linuxPipeRead _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨h.1, fun hf => by simp_all⟩
      · exact h
    case linuxPipeClose =>
      split
      · exact ⟨h.1, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · exact h
    case linuxSpliceCopy dstSlot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s dstSlot _ h.1 (fun hf => by simp_all), fun hf => by simp_all⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsys : invZeroedFreeMemory (stepSysDexOp s caller op).2 := by
    cases op <;> dsimp only [stepSysDexOp]
    case fsCowCommit slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
      · exact h
    case dexVerifyTranslate pkgId slot _ =>
      cases s.pkgs pkgId <;> dsimp only
      · exact h
      · split
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun hf => by simp_all), h.2⟩
        · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsec : invZeroedFreeMemory (stepSecTlsOp s caller op).2 := by
    cases op <;> dsimp only [stepSecTlsOp]
    case secEmergencyWipe _ slot =>
      split
      · exact ⟨updateFn_slots_invZeroed s slot _ h.1 (fun _ => ⟨rfl, rfl⟩), h.2⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hbind : invZeroedFreeMemory (stepBinderOp s caller op).2 := by
    have k := stepBinderOp_keep s caller op; exact invZeroed_of_keep k.2.2.2.2.2.2.2.2.2 k.2.1 h
  have hpkg : invZeroedFreeMemory (stepPkgPermPlatOp s caller op).2 := by
    have k := stepPkgPermPlatOp_keep s caller op; exact invZeroed_of_keep k.2.2.2.2.2.2.2.1 k.2.1 h
  have hpock : invZeroedFreeMemory (stepPocketCapUiOp s caller op).2 := by
    have k := stepPocketCapUiOp_keep s caller op; exact invZeroed_of_keep k.2.2.2.2.2.2.2.2.1 k.2.1 h
  cases op <;> simp only [stepWholeOs] <;>
    first | exact hhal | exact hkern | exact hdrv | exact hlin | exact hsys | exact hsec | exact hbind | exact hpkg | exact hpock

private theorem updateFn_slots_invDma (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invDmaSmmuIsolation s)
    (hm : ms.inFlightDma = true -> ms.allocated = true ∧ ms.dmaStreamId > 0 ∧ s.smmuBypassDisabled = true) :
    ∀ i, (updateFn s.slots slot ms i).inFlightDma = true ->
         (updateFn s.slots slot ms i).allocated = true ∧
         (updateFn s.slots slot ms i).dmaStreamId > 0 ∧
         s.smmuBypassDisabled = true := by
  intro i hi
  by_cases heq : i = slot
  · subst heq; simp only [updateFn_same] at hi ⊢; exact hm hi
  · simp only [updateFn_other _ _ _ _ heq] at hi ⊢; exact h i hi

theorem stepWholeOs_preserves_invDmaSmmuIsolation (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invDmaSmmuIsolation s) : invDmaSmmuIsolation (stepWholeOs s caller op).2 := by
  have hhal : invDmaSmmuIsolation (stepHalOp s caller op).2 := by
    cases op <;> dsimp only [stepHalOp]
    case halClaimDmaRegion slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact updateFn_slots_invDma s slot _ h (fun _ => ⟨hc.1.1.1.2, hc.1.2, hc.2⟩)
      · exact h
    case halEnforceSctlr _ _ _ =>
      split
      · intro i hi; exact ⟨(h i hi).1, (h i hi).2.1, rfl⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hkern : invDmaSmmuIsolation (stepKernOp s caller op).2 := by
    cases op <;> dsimp only [stepKernOp]
    case kernAllocSlab slot _ _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    case kernFreeSlab slot =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    case kernReallocSlab slot _ _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    case kernDrainRemoteSlab slot _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    case kernMapPte slot _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (h slot)
      · exact h
    case kernBreakPte slot =>
      split
      · exact updateFn_slots_invDma s slot _ h (h slot)
      · exact h
    case kernDmaSubmit slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact updateFn_slots_invDma s slot _ h (fun _ => ⟨hc.1.1.1.2, hc.1.2, hc.2⟩)
      · exact h
    case kernDmaComplete slot _ _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    case kernResetDomain _ slot =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hdrv : invDmaSmmuIsolation (stepDriverMobileOp s caller op).2 := by
    cases op <;> dsimp only [stepDriverMobileOp]
    case mobileSmmuGrant slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact updateFn_slots_invDma s slot _ h (fun _ => ⟨hc.1.1.1.2, hc.1.2, hc.2⟩)
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hlin : invDmaSmmuIsolation (stepLinuxOp s caller op).2 := by
    cases op <;> dsimp only [stepLinuxOp]
    case linuxMmap slot _ _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    case linuxMprotect slot _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (h slot)
      · exact h
    case linuxFork srcSlot dstSlot _ =>
      split
      · intro i hi
        by_cases hd : i = dstSlot
        · subst hd; simp at hi
        · by_cases hs : i = srcSlot
          · subst hs; simp only [updateFn_other _ _ _ _ hd, updateFn_same] at hi ⊢; exact h i hi
          · simp only [updateFn_other _ _ _ _ hd, updateFn_other _ _ _ _ hs] at hi ⊢; exact h i hi
      · exact h
    case linuxCowWriteFault slot =>
      split
      · exact updateFn_slots_invDma s slot _ h (h slot)
      · exact h
    case linuxSpliceCopy dstSlot _ =>
      split
      · exact updateFn_slots_invDma s dstSlot _ h (h dstSlot)
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsys : invDmaSmmuIsolation (stepSysDexOp s caller op).2 := by
    cases op <;> dsimp only [stepSysDexOp]
    case fsCowCommit slot _ =>
      split
      · exact updateFn_slots_invDma s slot _ h (h slot)
      · exact h
    case dexVerifyTranslate pkgId slot _ =>
      cases s.pkgs pkgId <;> dsimp only
      · exact h
      · split
        · exact updateFn_slots_invDma s slot _ h (h slot)
        · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsec : invDmaSmmuIsolation (stepSecTlsOp s caller op).2 := by
    cases op <;> dsimp only [stepSecTlsOp]
    case secEmergencyWipe _ slot =>
      split
      · exact updateFn_slots_invDma s slot _ h (fun hf => by cases hf)
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hbind : invDmaSmmuIsolation (stepBinderOp s caller op).2 := by
    have k := stepBinderOp_keep s caller op; exact invDma_of_keep k.2.2.2.2.2.2.2.2.2 k.1.2.2 h
  have hpkg : invDmaSmmuIsolation (stepPkgPermPlatOp s caller op).2 := by
    have k := stepPkgPermPlatOp_keep s caller op; exact invDma_of_keep k.2.2.2.2.2.2.2.1 k.1.2.2 h
  have hpock : invDmaSmmuIsolation (stepPocketCapUiOp s caller op).2 := by
    have k := stepPocketCapUiOp_keep s caller op; exact invDma_of_keep k.2.2.2.2.2.2.2.2.1 k.1.2.2 h
  cases op <;> simp only [stepWholeOs] <;>
    first | exact hhal | exact hkern | exact hdrv | exact hlin | exact hsys | exact hsec | exact hbind | exact hpkg | exact hpock

private theorem invBinder_after_clearSlot (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invBinderLiveness s) :
    ∀ pId p, clearParcelsForSlot s.binderParcels slot pId = some p -> p.delivered = false ->
      s.serviceAlive p.targetService = true ∧ (updateFn s.slots slot ms p.payloadSlot).allocated = true := by
  intro pId p hp hnd
  cases h0 : s.binderParcels pId with
  | none => simp [clearParcelsForSlot, h0] at hp
  | some p0 =>
    simp only [clearParcelsForSlot, h0] at hp
    by_cases heq : p0.payloadSlot = slot
    · simp [heq] at hp
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have orig := h pId p0 h0 hnd
      exact ⟨orig.1, by simp [heq, orig.2]⟩

private theorem invBinder_after_alloc_same (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invBinderLiveness s) (ha : ms.allocated = true) :
    ∀ pId p, s.binderParcels pId = some p -> p.delivered = false ->
      s.serviceAlive p.targetService = true ∧ (updateFn s.slots slot ms p.payloadSlot).allocated = true := by
  intro pId p hp hnd
  have orig := h pId p hp hnd
  by_cases heq : p.payloadSlot = slot
  · exact ⟨orig.1, by simp [heq, ha]⟩
  · exact ⟨orig.1, by simp [heq, orig.2]⟩

theorem stepWholeOs_preserves_invBinderLiveness (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invBinderLiveness s) : invBinderLiveness (stepWholeOs s caller op).2 := by
  have hhal : invBinderLiveness (stepHalOp s caller op).2 := by
    cases op <;> dsimp only [stepHalOp]
    case halClaimDmaRegion slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1.1.2
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hkern : invBinderLiveness (stepKernOp s caller op).2 := by
    cases op <;> dsimp only [stepKernOp]
    case kernAllocSlab slot _ _ => split <;> first | exact invBinder_after_clearSlot s slot _ h | exact h
    case kernFreeSlab slot => split <;> first | exact invBinder_after_clearSlot s slot _ h | exact h
    case kernReallocSlab slot _ _ => split <;> first | exact invBinder_after_clearSlot s slot _ h | exact h
    case kernDrainRemoteSlab slot _ => split <;> first | exact invBinder_after_clearSlot s slot _ h | exact h
    case kernResetDomain _ slot => split <;> first | exact invBinder_after_clearSlot s slot _ h | exact h
    case kernMapPte slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1.2
      · exact h
    case kernBreakPte slot =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.2
      · exact h
    case kernDmaSubmit slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1.1.2
      · exact h
    case kernDmaComplete slot _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1.1.2
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hdrv : invBinderLiveness (stepDriverMobileOp s caller op).2 := by
    cases op <;> dsimp only [stepDriverMobileOp]
    case mobileSmmuGrant slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1.1.2
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hlin : invBinderLiveness (stepLinuxOp s caller op).2 := by
    cases op <;> dsimp only [stepLinuxOp]
    case linuxMmap slot _ _ => split <;> first | exact invBinder_after_clearSlot s slot _ h | exact h
    case linuxMprotect slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1.1
      · exact h
    case linuxFork srcSlot dstSlot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        intro pId p hp hnd
        cases h0 : s.binderParcels pId with
        | none => simp [clearParcelsForSlot, h0] at hp
        | some p0 =>
          simp only [clearParcelsForSlot, h0] at hp
          by_cases hd : p0.payloadSlot = dstSlot
          · simp [hd] at hp
          · simp only [hd, ↓reduceIte, Option.some.injEq] at hp
            subst hp
            have orig := h pId p0 h0 hnd
            refine ⟨orig.1, ?_⟩
            by_cases hs : p0.payloadSlot = srcSlot
            · simp only [updateFn, hs, ↓reduceIte]
              split <;> first | rfl | exact hc.1.1.1.1.2
            · simp only [updateFn_other _ _ _ _ hd, updateFn_other _ _ _ _ hs]
              exact orig.2
      · exact h
    case linuxCowWriteFault slot =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1.1.1
      · exact h
    case linuxSpliceCopy dstSlot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s dstSlot _ h hc.1.1.1.2
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsys : invBinderLiveness (stepSysDexOp s caller op).2 := by
    cases op <;> dsimp only [stepSysDexOp]
    case fsCowCommit slot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact invBinder_after_alloc_same s slot _ h hc.1.1
      · exact h
    case dexVerifyTranslate pkgId slot _ =>
      cases s.pkgs pkgId <;> dsimp only
      · exact h
      · split
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          exact invBinder_after_alloc_same s slot _ h hc.1.1.1.2
        · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hbind : invBinderLiveness (stepBinderOp s caller op).2 := by
    cases op <;> dsimp only [stepBinderOp]
    case binderSendParcel parcelId serviceId payloadSlot _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        intro pId p hp hnd
        by_cases heq : pId = parcelId
        · subst heq; simp only [updateFn_same, Option.some.injEq] at hp; subst hp
          exact ⟨hc.1.1.1, hc.1.1.2⟩
        · simp only [updateFn_other _ _ _ _ heq] at hp; exact h pId p hp hnd
      · exact h
    case binderReadParcel parcelId =>
      cases h0 : s.binderParcels parcelId with
      | none => exact h
      | some p0 =>
        dsimp only; split
        · intro pId p hp hnd
          by_cases heq : pId = parcelId
          · subst heq; simp only [updateFn_same, Option.some.injEq] at hp; subst hp; cases hnd
          · simp only [updateFn_other _ _ _ _ heq] at hp; exact h pId p hp hnd
        · exact h
    case binderServiceDeath serviceId =>
      split
      · intro pId p hp hnd
        cases h0 : s.binderParcels pId with
        | none => simp [clearParcelsForService, h0] at hp
        | some p0 =>
          simp only [clearParcelsForService, h0] at hp
          by_cases heq : p0.targetService = serviceId
          · simp [heq] at hp
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hp
            subst hp
            have orig := h pId p0 h0 hnd
            exact ⟨by simp [heq, orig.1], orig.2⟩
      · exact h
    all_goals exact h
  have hsec : invBinderLiveness (stepSecTlsOp s caller op).2 := by
    cases op <;> dsimp only [stepSecTlsOp]
    case secEmergencyWipe _ slot => split <;> first | exact invBinder_after_clearSlot s slot _ h | exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hpkg : invBinderLiveness (stepPkgPermPlatOp s caller op).2 := by
    have k := stepPkgPermPlatOp_keep s caller op; exact invBinder_of_keep k.2.2.2.2.2.2.2.1 k.2.2.2.1 h
  have hpock : invBinderLiveness (stepPocketCapUiOp s caller op).2 := by
    have k := stepPocketCapUiOp_keep s caller op; exact invBinder_of_keep k.2.2.2.2.2.2.2.2.1 k.2.2.2.1 h
  cases op <;> simp only [stepWholeOs] <;>
    first | exact hhal | exact hkern | exact hdrv | exact hlin | exact hsys | exact hbind | exact hsec | exact hpkg | exact hpock

theorem stepWholeOs_preserves_invVaultKeystore (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invVaultKeystore s) : invVaultKeystore (stepWholeOs s caller op).2 := by
  have hsec : invVaultKeystore (stepSecTlsOp s caller op).2 := by
    cases op <;> dsimp only [stepSecTlsOp]
    case secCreateKey keyIdx _ _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc
        intro k
        by_cases heq : k = keyIdx
        · subst heq; exact ⟨fun hf => by simp at hf, fun hw => absurd hw hc.1.1.1.1.1.2⟩
        · simp only [updateFn_other _ _ _ _ heq]; exact h k
      · exact h
    case secUseKeyAead keyIdx _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc
        intro k
        by_cases heq : k = keyIdx
        · subst heq; exact ⟨fun hf => by simp [hc.1.1.1.1.1.2] at hf, fun hw => absurd hw hc.1.1.1.1.1.1⟩
        · simp only [updateFn_other _ _ _ _ heq]; exact h k
      · exact h
    case secTransitionLock _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc
        intro k; exact ⟨(h k).1, fun hw => absurd hw hc.1.2⟩
      · exact h
    case secEmergencyWipe _ _ =>
      split
      · intro k; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  cases op <;> simp only [stepWholeOs]
  all_goals first
    | exact hsec
    | exact invVault_of_keep (stepHalOp_keep s caller _).2.2.2.2.1 h
    | exact invVault_of_keep (stepKernOp_keep s caller _).2.2.2.1 h
    | exact invVault_of_keep (stepDriverMobileOp_keep s caller _).2.2.2.2.2.1 h
    | exact invVault_of_keep (stepLinuxOp_keep s caller _).2.2.2.1 h
    | exact invVault_of_keep (stepSysDexOp_keep s caller _).2.2.2.2.2.1 h
    | exact invVault_of_keep (stepBinderOp_keep s caller _).2.2.2.2.1 h
    | exact invVault_of_keep (stepPkgPermPlatOp_keep s caller _).2.2.2.2.2.1 h
    | exact invVault_of_keep (stepPocketCapUiOp_keep s caller _).2.2.2.2.2.1 h

theorem stepWholeOs_preserves_invTlsAndPkg (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invTlsAndPkg s) : invTlsAndPkg (stepWholeOs s caller op).2 := by
  have hsec : invTlsAndPkg (stepSecTlsOp s caller op).2 := by
    cases op <;> dsimp only [stepSecTlsOp]
    case tlsHandshakeSelect sessionId _ _ _ =>
      split
      · refine ⟨?_, h.2⟩
        intro id ha
        by_cases heq : id = sessionId
        · rw [heq]; simp only [updateFn_same]; exact ⟨trivial, trivial⟩
        · simp only [updateFn_other _ _ _ _ heq] at ha ⊢; exact h.1 id ha
      · exact h
    case tlsKeyUpdate sessionId =>
      split
      · refine ⟨?_, h.2⟩
        intro id ha
        by_cases heq : id = sessionId
        · subst heq; simp only [updateFn_same] at ha ⊢; exact h.1 id ha
        · simp only [updateFn_other _ _ _ _ heq] at ha ⊢; exact h.1 id ha
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hpkg : invTlsAndPkg (stepPkgPermPlatOp s caller op).2 := by
    cases op <;> dsimp only [stepPkgPermPlatOp]
    case pkgLocalInstall pkgId _ _ _ _ _ =>
      cases s.pkgs pkgId <;> dsimp only <;>
        (split
         · refine ⟨h.1, ?_⟩
           intro id p hp
           by_cases heq : id = pkgId
           · subst heq; simp only [updateFn_same, Option.some.injEq] at hp; subst hp; exact ⟨rfl, rfl, rfl⟩
           · simp only [updateFn_other _ _ _ _ heq] at hp; exact h.2 id p hp
         · exact h)
    case platWirelessHandshake sessionId _ _ _ =>
      split
      · refine ⟨?_, h.2⟩
        intro id ha
        by_cases heq : id = sessionId
        · rw [heq]; simp only [updateFn_same]; exact ⟨trivial, trivial⟩
        · simp only [updateFn_other _ _ _ _ heq] at ha ⊢; exact h.1 id ha
      · exact h
    case permUseScoped _ => split <;> first | exact h | (split <;> exact h)
    case platPasskeyAutofill oId _ =>
      cases s.origins oId <;> dsimp only
      · exact h
      · split <;> exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  cases op <;> simp only [stepWholeOs]
  all_goals first
    | exact hsec | exact hpkg
    | exact invTlsPkg_of_keep (stepHalOp_keep s caller _).2.2.2.2.2.1 h
    | exact invTlsPkg_of_keep (stepKernOp_keep s caller _).2.2.2.2.1 h
    | exact invTlsPkg_of_keep (stepDriverMobileOp_keep s caller _).2.2.2.2.2.2.1 h
    | exact invTlsPkg_of_keep (stepLinuxOp_keep s caller _).2.2.2.2.1 h
    | exact invTlsPkg_of_keep (stepSysDexOp_keep s caller _).2.2.2.2.2.2.1 h
    | exact invTlsPkg_of_keep (stepBinderOp_keep s caller _).2.2.2.2.2.1 h
    | exact invTlsPkg_of_keep (stepPocketCapUiOp_keep s caller _).2.2.2.2.2.2.1 h

private theorem not_locked_target_ne {locked : Bool} {target ps : DomainId}
    (hc : (!(locked && (target == ps))) = true) :
    locked = true -> target ≠ ps := by
  intro hl
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hc
  rcases hc with hpf | hne
  · rw [hl] at hpf; cases hpf
  · exact hne

private theorem switchForegroundCleanFp_fields (s : WholeOsState) (d : DomainId) :
    (switchForegroundCleanFp s d).foregroundDomain = d ∧
    (switchForegroundCleanFp s d).usbcDataAllowed = s.usbcDataAllowed ∧
    (switchForegroundCleanFp s d).privateSpaceDomain = s.privateSpaceDomain ∧
    (switchForegroundCleanFp s d).leases = s.leases ∧
    (switchForegroundCleanFp s d).origins = s.origins ∧
    (switchForegroundCleanFp s d).topSurfaceUnoccluded = s.topSurfaceUnoccluded ∧
    (switchForegroundCleanFp s d).lockState = s.lockState := by
  unfold switchForegroundCleanFp; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stepWholeOs_preserves_invUiPrivacyAndPocket (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invUiPrivacyAndPocket s) : invUiPrivacyAndPocket (stepWholeOs s caller op).2 := by
  have hkern : invUiPrivacyAndPocket (stepKernOp s caller op).2 := by
    cases op <;> dsimp only [stepKernOp]
    case kernContextSwitch _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        dsimp only [switchForegroundCleanFp]
        split <;> exact ⟨h.1, not_locked_target_ne hc.2, h.2.2⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsys : invUiPrivacyAndPocket (stepSysDexOp s caller op).2 := by
    cases op <;> dsimp only [stepSysDexOp]
    case shellDispatch _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        dsimp only [switchForegroundCleanFp]
        split <;> exact ⟨h.1, not_locked_target_ne hc.2, h.2.2⟩
      · exact h
    case dexVerifyTranslate pId _ _ =>
      cases s.pkgs pId <;> dsimp only
      · exact h
      · split <;> exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hsec : invUiPrivacyAndPocket (stepSecTlsOp s caller op).2 := by
    cases op <;> dsimp only [stepSecTlsOp]
    case secTransitionLock newState =>
      split
      · refine ⟨?_, h.2.1, h.2.2⟩
        intro hu; by_cases hn : newState = .unlocked
        · exact hn
        · simp [hn] at hu
      · exact h
    case secEmergencyWipe _ _ =>
      split
      · exact ⟨(fun hu => by cases hu), h.2.1, h.2.2⟩
      · exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hpkg : invUiPrivacyAndPocket (stepPkgPermPlatOp s caller op).2 := by
    cases op <;> dsimp only [stepPkgPermPlatOp]
    case permGrantScoped leaseId _ _ _ =>
      split
      · refine ⟨h.1, h.2.1, ?_⟩
        intro id ha ho
        by_cases heq : id = leaseId
        · rw [heq] at ha ho ⊢; simp only [updateFn_same]
        · simp only [updateFn_other _ _ _ _ heq] at ha ho ⊢; exact h.2.2 id ha ho
      · exact h
    case permUseScoped leaseId =>
      split
      · split
        · refine ⟨h.1, h.2.1, ?_⟩
          intro id ha ho
          by_cases heq : id = leaseId
          · subst heq; simp at ha
          · simp only [updateFn_other _ _ _ _ heq] at ha ho ⊢; exact h.2.2 id ha ho
        · exact h
      · exact h
    case permBackgroundExit leaseId =>
      split
      · refine ⟨h.1, h.2.1, ?_⟩
        intro id ha ho
        by_cases heq : id = leaseId
        · subst heq; simp at ha
        · simp only [updateFn_other _ _ _ _ heq] at ha ho ⊢; exact h.2.2 id ha ho
      · exact h
    case pkgLocalInstall pkgId _ _ _ _ _ =>
      cases s.pkgs pkgId <;> dsimp only <;> split <;> exact h
    case platImeInput _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        dsimp only [switchForegroundCleanFp]
        split <;> exact ⟨h.1, not_locked_target_ne hc.2, h.2.2⟩
      · exact h
    case platPasskeyAutofill oId _ =>
      cases s.origins oId <;> dsimp only
      · exact h
      · split <;> exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  have hpock : invUiPrivacyAndPocket (stepPocketCapUiOp s caller op).2 := by
    cases op <;> dsimp only [stepPocketCapUiOp]
    case pocketUsbcAttach requestData =>
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        refine ⟨?_, h.2.1, h.2.2⟩
        intro hu
        cases requestData
        · cases hu
        · rcases hc.2 with hbot | hl
          · cases hbot
          · exact hl
      · exact h
    case pocketSetPrivateSpaceLock _ =>
      split
      · split
        · have hf := switchForegroundCleanFp_fields s
            (if s.foregroundDomain == s.privateSpaceDomain then
               if s.privateSpaceDomain == 0 then 1 else 0
             else s.foregroundDomain)
          refine ⟨fun hu => by simp only [hf.2.1, hf.2.2.2.2.2.2] at hu ⊢; exact h.1 hu, ?_,
            fun id ha ho => by simp only [hf.2.2.2.1] at ha ho ⊢; exact h.2.2 id ha ho⟩
          intro _
          dsimp only
          rw [hf.1, hf.2.2.1]
          by_cases hfg : s.foregroundDomain = s.privateSpaceDomain
          · simp only [hfg, beq_self_eq_true, ↓reduceIte]
            by_cases hz : s.privateSpaceDomain = 0
            · simp only [hz, beq_self_eq_true, ↓reduceIte]; exact Nat.one_ne_zero
            · simp only [beq_iff_eq, hz, ↓reduceIte]; exact fun heq => hz heq.symm
          · simp only [beq_iff_eq, hfg, ↓reduceIte]
            exact hfg
        · exact ⟨h.1, (fun hf => by cases hf), h.2.2⟩
      · exact h
    case uiCompositorTap _ _ =>
      split
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        dsimp only [switchForegroundCleanFp]
        split <;> exact ⟨h.1, not_locked_target_ne hc.2, h.2.2⟩
      · exact h
    case capWebviewMapPage _ _ _ _ =>
      split <;> split <;> exact h
    case capWebviewCrossOrigin srcId dstId =>
      cases s.origins srcId <;> cases s.origins dstId <;> dsimp only
      · exact h
      · exact h
      · exact h
      · split <;> exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  cases op <;> simp only [stepWholeOs]
  all_goals first
    | exact hkern | exact hsys | exact hsec | exact hpkg | exact hpock
    | exact invUi_of_keep (stepHalOp_keep s caller _).2.2.2.2.2.2.1 h
    | exact invUi_of_keep (stepDriverMobileOp_keep s caller _).2.2.2.2.2.2.2.1 h
    | exact invUi_of_keep (stepLinuxOp_keep s caller _).2.2.2.2.2.1 h
    | exact invUi_of_keep (stepBinderOp_keep s caller _).2.2.2.2.2.2.1 h

theorem stepWholeOs_preserves_invWebviewAndA11y (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invWebviewAndA11y s) : invWebviewAndA11y (stepWholeOs s caller op).2 := by
  have hpock : invWebviewAndA11y (stepPocketCapUiOp s caller op).2 := by
    cases op <;> dsimp only [stepPocketCapUiOp]
    case capWebviewMapPage originId _ _ _ =>
      split <;> split
      · refine ⟨?_, h.2⟩
        intro id o ho
        by_cases heq : id = originId
        · subst heq; simp only [updateFn_same, Option.some.injEq] at ho; subst ho; rfl
        · simp only [updateFn_other _ _ _ _ heq] at ho; exact h.1 id o ho
      · exact h
      · refine ⟨?_, h.2⟩
        intro id o ho
        by_cases heq : id = originId
        · subst heq; simp only [updateFn_same, Option.some.injEq] at ho; subst ho; rfl
        · simp only [updateFn_other _ _ _ _ heq] at ho; exact h.1 id o ho
      · exact h
    case pocketSetPrivateSpaceLock _ =>
      split
      · split
        · have hf := switchForegroundCleanFp_fields s
            (if s.foregroundDomain == s.privateSpaceDomain then
               if s.privateSpaceDomain == 0 then 1 else 0
             else s.foregroundDomain)
          exact ⟨fun id o ho => h.1 id o (hf.2.2.2.2.1 ▸ ho), hf.2.2.2.2.2.1.trans h.2⟩
        · exact h
      · exact h
    case capWebviewCrossOrigin srcId dstId =>
      cases s.origins srcId <;> cases s.origins dstId <;> dsimp only
      · exact h
      · exact h
      · exact h
      · split <;> exact h
    all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))
  cases op <;> simp only [stepWholeOs]
  all_goals first
    | exact hpock
    | exact invWeb_of_keep (stepHalOp_keep s caller _).2.2.2.2.2.2.2.1 h
    | exact invWeb_of_keep (stepKernOp_keep s caller _).2.2.2.2.2.1 h
    | exact invWeb_of_keep (stepDriverMobileOp_keep s caller _).2.2.2.2.2.2.2.2.1 h
    | exact invWeb_of_keep (stepLinuxOp_keep s caller _).2.2.2.2.2.2.1 h
    | exact invWeb_of_keep (stepSysDexOp_keep s caller _).2.2.2.2.2.2.2.1 h
    | exact invWeb_of_keep (stepBinderOp_keep s caller _).2.2.2.2.2.2.2.1 h
    | exact invWeb_of_keep (stepSecTlsOp_keep s caller _).2.2.2.2.1 h
    | exact invWeb_of_keep (stepPkgPermPlatOp_keep s caller _).2.2.2.2.2.2.1 h

private theorem inCapSubtree_gen_bound (caps : Nat -> CapEntry) (rootIdx rootGen : Nat) :
    ∀ fuel i,
      inCapSubtree caps rootIdx rootGen fuel i = true ->
      ∀ f, f ≥ fuel -> inCapSubtree caps rootIdx rootGen f i = true := by
  intro fuel i hi f hf
  induction f with
  | zero =>
    have h0 : fuel = 0 := by omega
    subst h0; exact hi
  | succ f ih =>
    by_cases hle : fuel ≤ f
    · exact inCapSubtree_fuel_mono caps rootIdx rootGen f i (ih hle)
    · have heq : fuel = f + 1 := by omega
      subst heq; exact hi

private theorem inCapSubtree_tight_fuel (caps : Nat -> CapEntry) (rootIdx rootGen : Nat)
    (hgen_lt : ∀ i, (caps i).active = true -> (caps i).parentSlot ≠ i ->
      (caps (caps i).parentSlot).active = true ∧
      (caps (caps i).parentSlot).gen = (caps i).parentGen ∧
      (caps (caps i).parentSlot).gen < (caps i).gen) :
    ∀ g f idx,
      (caps idx).active = true ->
      (caps idx).gen ≤ g ->
      inCapSubtree caps rootIdx rootGen f idx = true ->
      inCapSubtree caps rootIdx rootGen g idx = true := by
  intro g
  induction g with
  | zero =>
    intro f idx ha hle hin
    cases f with
    | zero => exact hin
    | succ f' =>
      simp only [inCapSubtree] at hin ⊢
      by_cases hroot : ((idx == rootIdx) && ((caps idx).gen == rootGen)) = true
      · exact hroot
      · simp only [hroot, Bool.false_eq_true, ↓reduceIte] at hin
        by_cases hne : (caps idx).parentSlot = idx
        · simp [hne] at hin
        · have hlt := (hgen_lt idx ha hne).2.2
          omega
  | succ g ih =>
    intro f idx ha hle hin
    cases f with
    | zero =>
      simp only [inCapSubtree, Bool.and_eq_true, beq_iff_eq] at hin
      rcases hin with ⟨h1, h2⟩
      rw [h1] at h2 ⊢
      exact inCapSubtree_self caps rootIdx rootGen (g + 1) h2
    | succ f' =>
      simp only [inCapSubtree] at hin ⊢
      by_cases hroot : ((idx == rootIdx) && ((caps idx).gen == rootGen)) = true
      · simp [hroot]
      · simp only [hroot, Bool.false_eq_true, ↓reduceIte] at hin ⊢
        by_cases hstop : (((caps idx).parentSlot == idx) || !((caps (caps idx).parentSlot).gen == (caps idx).parentGen)) = true
        · simp [hstop] at hin
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hin ⊢
          have hne : (caps idx).parentSlot ≠ idx := by
            intro heq; simp [heq] at hstop
          have hp := hgen_lt idx ha hne
          have hple : (caps (caps idx).parentSlot).gen ≤ g := by omega
          exact ih f' (caps idx).parentSlot hp.1 hple hin

theorem stepKernOp_preserves_invCapSafety (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invCapSafety s) : invCapSafety (stepKernOp s caller op).2 := by
  cases op <;> dsimp only [stepKernOp]
  case kernMintCap capIdx _ _ _ _ =>
    split
    · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      intro i hi
      by_cases heq : i = capIdx
      · rw [heq]; simp only [updateFn_same]; exact ⟨Nat.lt_succ_self s.nextGen, trivial, fun hne => absurd rfl hne⟩
      · simp only [updateFn_other _ _ _ _ heq] at hi ⊢
        have orig := h i hi
        refine ⟨Nat.lt_trans orig.1 (Nat.lt_succ_self s.nextGen), orig.2.1, ?_⟩
        intro hne
        have hp := orig.2.2 hne
        by_cases hpi : (s.caps i).parentSlot = capIdx
        · rw [hpi] at hp; rw [hc.1.2] at hp; cases hp.1
        · simp only [updateFn_other _ _ _ _ hpi]; exact hp
    · exact h
  case kernDeriveCap parentIdx childIdx _ _ =>
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hc
      have hpa : (s.caps parentIdx).active = true := hc.1.1.1.1.1
      have hca : (s.caps childIdx).active = false := hc.1.1.1.1.2
      have hne_pc : parentIdx ≠ childIdx := hc.1.1.1.2
      have hrm : ( _ &&& (s.caps parentIdx).rightsMask) = _ := hc.1.2
      have hp_orig := h parentIdx hpa
      intro i hi
      by_cases heq : i = childIdx
      · rw [heq]; simp only [updateFn_same]
        refine ⟨Nat.lt_succ_self s.nextGen, trivial, ?_⟩
        intro _
        simp only [updateFn_other _ _ _ _ hne_pc]
        exact ⟨hpa, trivial, hp_orig.1, hrm⟩
      · simp only [updateFn_other _ _ _ _ heq] at hi ⊢
        have orig := h i hi
        refine ⟨Nat.lt_trans orig.1 (Nat.lt_succ_self s.nextGen), orig.2.1, ?_⟩
        intro hne
        have hp := orig.2.2 hne
        by_cases hpi : (s.caps i).parentSlot = childIdx
        · rw [hpi] at hp; rw [hca] at hp; cases hp.1
        · simp only [updateFn_other _ _ _ _ hpi]; exact hp
    · exact h
  case kernRevokeCapSubtree parentIdx _ =>
    split
    · intro i hi
      have hnot : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen i = false := by
        cases hs : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen i
        · rfl
        · simp [hs] at hi
      simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      have orig := h i hi
      refine ⟨orig.1, orig.2.1, ?_⟩
      intro hne
      have hp := orig.2.2 hne
      have hgen_lt : ∀ j, (s.caps j).active = true -> (s.caps j).parentSlot ≠ j ->
          (s.caps (s.caps j).parentSlot).active = true ∧
          (s.caps (s.caps j).parentSlot).gen = (s.caps j).parentGen ∧
          (s.caps (s.caps j).parentSlot).gen < (s.caps j).gen := by
        intro j hj hnj
        have r := (h j hj).2.2 hnj
        exact ⟨r.1, r.2.1, r.2.2.1⟩
      have hpnot : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen (s.caps i).parentSlot = false := by
        cases hps : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen (s.caps i).parentSlot
        · rfl
        · have htight := inCapSubtree_tight_fuel s.caps parentIdx (s.caps parentIdx).gen hgen_lt
            (s.caps (s.caps i).parentSlot).gen s.nextGen (s.caps i).parentSlot hp.1 (Nat.le_refl _) hps
          have hmono := inCapSubtree_gen_bound s.caps parentIdx (s.caps parentIdx).gen
            ((s.caps (s.caps i).parentSlot).gen + 1)
            i
            (inCapSubtree_parent s.caps parentIdx (s.caps parentIdx).gen _ i hne hp.2.1 htight)
            s.nextGen
            (by have := orig.1; have := hp.2.2.1; omega)
          rw [hmono] at hnot
          cases hnot
      simp only [hpnot, Bool.false_eq_true, ↓reduceIte]
      exact hp
    · exact h
  all_goals ((try dsimp only [switchForegroundCleanFp]); repeat (first | exact h | split))

theorem stepWholeOs_preserves_invCapSafety (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invCapSafety s) : invCapSafety (stepWholeOs s caller op).2 := by
  cases op <;> simp only [stepWholeOs]
  all_goals first
    | exact stepKernOp_preserves_invCapSafety s caller _ h
    | exact invCap_of_keep (stepHalOp_keep s caller _).2.1 h
    | exact invCap_of_keep (stepDriverMobileOp_keep s caller _).2.2.1 h
    | exact invCap_of_keep (stepLinuxOp_keep s caller _).2.1 h
    | exact invCap_of_keep (stepSysDexOp_keep s caller _).2.2.1 h
    | exact invCap_of_keep (stepBinderOp_keep s caller _).2.2.1 h
    | exact invCap_of_keep (stepSecTlsOp_keep s caller _).2.2.1 h
    | exact invCap_of_keep (stepPkgPermPlatOp_keep s caller _).2.2.1 h
    | exact invCap_of_keep (stepPocketCapUiOp_keep s caller _).2.2.1 h

private def keepFp (a b : WholeOsState) : Prop :=
  b.cpacrFpen = a.cpacrFpen ∧ b.cpacrZen = a.cpacrZen ∧ b.fpOwnerValid = a.fpOwnerValid ∧
  b.fpOwnerSlot = a.fpOwnerSlot ∧ b.fpOwnerDomain = a.fpOwnerDomain ∧ b.hwFpZeroed = a.hwFpZeroed ∧
  b.hwFpSecretTag = a.hwFpSecretTag ∧ b.fpBanks = a.fpBanks ∧ b.foregroundDomain = a.foregroundDomain

private theorem keepFp_refl (s : WholeOsState) : keepFp s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem invLazyFpNeon_of_keepFp {a b : WholeOsState} (hk : keepFp a b)
    (h : invLazyFpNeon a) : invLazyFpNeon b := by
  rcases hk with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases h with ⟨hz, hf, hown, hno, hwz, hob, hom, hbc⟩
  refine ⟨h2 ▸ hz, h1 ▸ hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc; rw [h3, h5, h9]; exact hown (h1 ▸ hc)
  · intro hnv; rw [h6, h7]; exact hno (h3 ▸ hnv)
  · intro hzw; rw [h7]; exact hwz (h6 ▸ hzw)
  · intro hv; rw [h8, h4, h5]; exact hob (h3 ▸ hv)
  · intro i hor; rw [h8]; exact hom i (by rcases hor with hf | hne; exact Or.inl (h3 ▸ hf); exact Or.inr (h4 ▸ hne))
  · intro i; rw [h8]; exact hbc i

private theorem invLazyFpNeon_switchForegroundCleanFp_local (s : WholeOsState) (targetDomain : DomainId)
    (h : invLazyFpNeon s) :
    invLazyFpNeon (switchForegroundCleanFp s targetDomain) := by
  rcases h with ⟨_, _, _, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
  unfold switchForegroundCleanFp
  by_cases hcross : (s.fpOwnerValid && s.fpOwnerDomain != targetDomain) = true
  · simp only [hcross, ↓reduceIte]
    refine ⟨rfl, Or.inl rfl, (fun hc => by cases hc), (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl),
      (fun hv => by cases hv), ?_, ?_⟩
    · intro i _
      by_cases hi : i = s.fpOwnerSlot
      · subst hi; simp [updateFn]
      · simp only [updateFn, hi, ↓reduceIte]
        exact hotherMig i (Or.inr hi)
    · intro i
      by_cases hi : i = s.fpOwnerSlot
      · subst hi
        simp only [updateFn, ↓reduceIte]
        rcases hbankClean s.fpOwnerSlot with ⟨hc1, hc2, _⟩
        exact ⟨hc1, hc2, fun hz => hhwZ hz⟩
      · simp only [updateFn, hi, ↓reduceIte]
        exact hbankClean i
  · simp only [hcross, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, Or.inl rfl, (fun hc => by cases hc), hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩

private theorem stepHalOp_preserves_invLazyFpNeon (s : WholeOsState) (caller : CallerCtx)
    (op : WholeOsOp) (h : invLazyFpNeon s) :
    invLazyFpNeon (stepHalOp s caller op).2 := by
  cases op
  case halCpacrFpControl fpen zen fpcrClean fpsrClean =>
    dsimp only [stepHalOp]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases h with ⟨_, _, _, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
      refine ⟨rfl, hc.1.1.1.2, ?_, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
      intro hf3
      rcases hc.2 with hne | ⟨hv, hd⟩
      · exact absurd hf3 hne
      · exact ⟨hv, hd⟩
    · exact h
  all_goals (dsimp only [stepHalOp]; repeat (first | exact h | (split <;> exact h)))

private theorem stepKernOp_preserves_invLazyFpNeon (s : WholeOsState) (caller : CallerCtx)
    (op : WholeOsOp) (h : invLazyFpNeon s) :
    invLazyFpNeon (stepKernOp s caller op).2 := by
  cases op
  case kernContextSwitch targetDomain =>
    dsimp only [stepKernOp]
    split
    · exact invLazyFpNeon_switchForegroundCleanFp_local s targetDomain h
    · exact h
  case kernResetDomain targetDomain slot =>
    dsimp only [stepKernOp]
    split
    · rcases h with ⟨_, hfpen, hfpenOwn, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
      by_cases hclr : (s.fpOwnerValid && (s.fpOwnerDomain == targetDomain || s.fpOwnerSlot == slot)) = true
      · simp only [hclr, ↓reduceIte]
        refine ⟨rfl, Or.inl rfl, (fun hc => by cases hc), (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl),
          (fun hv => by cases hv), ?_, ?_⟩
        · intro i _
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]
            by_cases hio : i = s.fpOwnerSlot
            · subst hio; simp [emptyFpBankEntry]
            · simp only [hio, ↓reduceIte]
              exact hotherMig i (Or.inr hio)
        · intro i
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]
            by_cases hio : i = s.fpOwnerSlot
            · subst hio; simp [emptyFpBankEntry]
            · simp only [hio, ↓reduceIte]
              exact hbankClean i
      · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
        have hne_slot : s.fpOwnerValid = true -> s.fpOwnerSlot ≠ slot := by
          intro hv heq; simp [hv, heq] at hclr
        refine ⟨rfl, hfpen, hfpenOwn, hnoOwn, hhwZ, ?_, ?_, ?_⟩
        · intro hv; simp only [updateFn, hne_slot hv, ↓reduceIte]; exact hownBank hv
        · intro i hi
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]; exact hotherMig i hi
        · intro i
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]; exact hbankClean i
    · exact h
  case kernEl0FpTrap slot issValid newSecretTag =>
    dsimp only [stepKernOp]
    split
    · rename_i hc
      dsimp only
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      rcases h with ⟨_, _, _, _, hhwZ, _, hotherMig, hbankClean⟩
      refine ⟨rfl, Or.inr rfl, (fun _ => ⟨rfl, rfl⟩), (fun hf => by cases hf), ?_, ?_, ?_, ?_⟩
      · intro hz; simp only [beq_iff_eq] at hz; exact hz
      · intro _; simp [updateFn]
      · intro i hi
        rcases hi with hf | hne
        · cases hf
        · dsimp only at hne
          simp only [updateFn, hne, ↓reduceIte]
          by_cases hflush : (s.fpOwnerValid && s.fpOwnerSlot != slot) = true
          · simp only [hflush, ↓reduceIte]
            by_cases hio : i = s.fpOwnerSlot
            · subst hio; simp [updateFn]
            · simp only [updateFn, hio, ↓reduceIte]; exact hotherMig i (Or.inr hio)
          · simp only [hflush, Bool.false_eq_true, ↓reduceIte]
            have hnot_old : s.fpOwnerValid = false ∨ i ≠ s.fpOwnerSlot := by
              cases hv : s.fpOwnerValid
              · exact Or.inl rfl
              · right; intro heq; subst heq; simp [hv] at hflush; exact hne hflush
            exact hotherMig i hnot_old
      · intro i
        by_cases his : i = slot
        · subst his; simp only [updateFn, ↓reduceIte, beq_iff_eq]; exact ⟨trivial, trivial, fun hz => hz⟩
        · simp only [updateFn, his, ↓reduceIte]
          by_cases hflush : (s.fpOwnerValid && s.fpOwnerSlot != slot) = true
          · simp only [hflush, ↓reduceIte]
            by_cases hio : i = s.fpOwnerSlot
            · subst hio; simp only [updateFn, ↓reduceIte]; exact ⟨trivial, trivial, fun hz => hhwZ hz⟩
            · simp only [updateFn, hio, ↓reduceIte]; exact hbankClean i
          · simp only [hflush, Bool.false_eq_true, ↓reduceIte]; exact hbankClean i
    · exact h
  all_goals (dsimp only [stepKernOp]; repeat (first | exact h | (split <;> exact h)))

private theorem stepOtherOp_preserves_invLazyFpNeon (s : WholeOsState) (caller : CallerCtx)
    (op : WholeOsOp) (h : invLazyFpNeon s) :
    invLazyFpNeon (stepWholeOs s caller op).2 := by
  cases op <;> simp only [stepWholeOs]
  · exact stepHalOp_preserves_invLazyFpNeon s caller _ h
  · exact stepHalOp_preserves_invLazyFpNeon s caller _ h
  · exact stepHalOp_preserves_invLazyFpNeon s caller _ h
  · exact stepHalOp_preserves_invLazyFpNeon s caller _ h
  · exact stepHalOp_preserves_invLazyFpNeon s caller _ h
  · exact stepHalOp_preserves_invLazyFpNeon s caller _ h
  · exact stepHalOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  · exact stepKernOp_preserves_invLazyFpNeon s caller _ h
  case shellDispatch targetDomain _ =>
    dsimp only [stepSysDexOp]
    split
    · exact invLazyFpNeon_switchForegroundCleanFp_local s targetDomain h
    · exact h
  case dexVerifyTranslate pkgId _ _ =>
    dsimp only [stepSysDexOp]
    cases s.pkgs pkgId <;> dsimp only
    · exact h
    · split <;> exact h
  case binderReadParcel parcelId =>
    dsimp only [stepBinderOp]
    cases s.binderParcels parcelId <;> dsimp only
    · exact h
    · split <;> exact h
  case pkgLocalInstall pkgId _ _ _ _ _ =>
    dsimp only [stepPkgPermPlatOp]
    cases s.pkgs pkgId <;> dsimp only <;> split <;> exact h
  case platImeInput targetDomain _ =>
    dsimp only [stepPkgPermPlatOp]
    split
    · exact invLazyFpNeon_switchForegroundCleanFp_local s targetDomain h
    · exact h
  case platPasskeyAutofill oId _ =>
    dsimp only [stepPkgPermPlatOp]
    cases s.origins oId <;> dsimp only
    · exact h
    · split <;> exact h
  case pocketSetPrivateSpaceLock _ =>
    dsimp only [stepPocketCapUiOp]
    split
    · split
      · exact invLazyFpNeon_switchForegroundCleanFp_local s _ h
      · exact h
    · exact h
  case uiCompositorTap targetDomain _ =>
    dsimp only [stepPocketCapUiOp]
    split
    · exact invLazyFpNeon_switchForegroundCleanFp_local s targetDomain h
    · exact h
  case capWebviewMapPage _ _ _ _ =>
    dsimp only [stepPocketCapUiOp]
    split <;> split <;> exact h
  case capWebviewCrossOrigin srcId dstId =>
    dsimp only [stepPocketCapUiOp]
    cases s.origins srcId <;> cases s.origins dstId <;> dsimp only
    · exact h
    · exact h
    · exact h
    · split <;> exact h
  all_goals first
    | (dsimp only [stepDriverMobileOp]; repeat (first | exact h | split))
    | (dsimp only [stepLinuxOp]; repeat (first | exact h | split))
    | (dsimp only [stepSysDexOp]; repeat (first | exact h | split))
    | (dsimp only [stepBinderOp]; repeat (first | exact h | split))
    | (dsimp only [stepSecTlsOp]; repeat (first | exact h | split))
    | (dsimp only [stepPkgPermPlatOp]; repeat (first | exact h | split))
    | (dsimp only [stepPocketCapUiOp]; repeat (first | exact h | split))

theorem stepWholeOs_preserves_invLazyFpNeon (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : invLazyFpNeon s) : invLazyFpNeon (stepWholeOs s caller op).2 :=
  stepOtherOp_preserves_invLazyFpNeon s caller op h

theorem stepWholeOs_preserves_security_inv (s : WholeOsState) (caller : CallerCtx) (op : WholeOsOp)
    (h : WholeOsSecurityInv s) : WholeOsSecurityInv (stepWholeOs s caller op).2 :=
  ⟨stepWholeOs_preserves_invHwHardening s caller op h.1,
   stepWholeOs_preserves_invMemWxAndMaxProt s caller op h.2.1,
   stepWholeOs_preserves_invZeroedFreeMemory s caller op h.2.2.1,
   stepWholeOs_preserves_invCapSafety s caller op h.2.2.2.1,
   stepWholeOs_preserves_invDmaSmmuIsolation s caller op h.2.2.2.2.1,
   stepWholeOs_preserves_invBinderLiveness s caller op h.2.2.2.2.2.1,
   stepWholeOs_preserves_invCnsa2Only s caller op h.2.2.2.2.2.2.1,
   stepWholeOs_preserves_invVaultKeystore s caller op h.2.2.2.2.2.2.2.1,
   stepWholeOs_preserves_invTlsAndPkg s caller op h.2.2.2.2.2.2.2.2.1,
   stepWholeOs_preserves_invPlatformBoot s caller op h.2.2.2.2.2.2.2.2.2.1,
   stepWholeOs_preserves_invUiPrivacyAndPocket s caller op h.2.2.2.2.2.2.2.2.2.2.1,
   stepWholeOs_preserves_invWebviewAndA11y s caller op h.2.2.2.2.2.2.2.2.2.2.2.1,
   stepWholeOs_preserves_invLazyFpNeon s caller op h.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem execTrace_preserves_security_inv (s : WholeOsState) (t : List (CallerCtx × WholeOsOp))
    (h : WholeOsSecurityInv s) : WholeOsSecurityInv (execTrace s t) := by
  induction t generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk caller op =>
      exact ih (stepWholeOs s caller op).2 (stepWholeOs_preserves_security_inv s caller op h)

theorem execTrace_from_boot_not_vulnerable (t : List (CallerCtx × WholeOsOp)) :
    ¬ HasSecurityVulnerability (execTrace bootInitState t) :=
  security_inv_excludes_vulnerability _ (execTrace_preserves_security_inv bootInitState t bootInitState_security_inv)

def chain1Trace : List (CallerCtx × WholeOsOp) :=
  [ (ctxUser, .linuxMmap 10 ProtFlags.rw ProtFlags.rw),
    (ctxKernel, .linuxFork 10 11 3),
    (ctxOtherUser, .linuxMprotect 11 ProtFlags.ro),
    (ctxUser, .linuxCowWriteFault 10),
    (ctxUser, .linuxPipeWrite 777 64),
    (ctxUser, .linuxSpliceCopy 10 32),
    (ctxUser, .linuxPipeRead 32),
    (ctxUser, .linuxPipeClose),
    (ctxKernel, .kernFreeSlab 10),
    (ctxKernel, .kernReallocSlab 11 4 999),
    (ctxKernel, .kernAllocSlab 10 5 111) ]

theorem chain1_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s chain1Trace) :=
  execTrace_preserves_security_inv s chain1Trace h

theorem chain1_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState chain1Trace) :=
  execTrace_from_boot_not_vulnerable chain1Trace

theorem chain1_no_wx_after_fork_mprotect_cow :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxMmap 10 ProtFlags.rw ProtFlags.rw),
        (ctxKernel, .linuxFork 10 11 3),
        (ctxOtherUser, .linuxMprotect 11 ProtFlags.ro),
        (ctxUser, .linuxCowWriteFault 10) ]
    (s.slots 10).prot.isWx = false ∧
    (s.slots 11).prot.isWx = false ∧
    (s.slots 10).prot.within (s.slots 10).maxProt = true ∧
    (s.slots 11).prot.within (s.slots 11).maxProt = true := by
  simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState,
    ctxUser, ctxOtherUser, ctxKernel, emptyMemSlot, ProtFlags.rw, ProtFlags.ro, ProtFlags.isWx, ProtFlags.within,
    defaultPrivateSpaceDomain]

theorem chain1_mprotect_cannot_escalate_maxProt :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxMmap 10 ProtFlags.ro ProtFlags.ro),
        (ctxKernel, .linuxFork 10 11 3) ]
    (stepWholeOs s ctxOtherUser (.linuxMprotect 11 ProtFlags.rw)).1 = .denied ∧
    (stepWholeOs s ctxOtherUser (.linuxMprotect 11 ProtFlags.rx)).1 = .denied := by
  constructor <;>
    simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState,
      ctxUser, ctxOtherUser, ctxKernel, emptyMemSlot, ProtFlags.rw, ProtFlags.ro, ProtFlags.rx, ProtFlags.isWx,
      ProtFlags.within, defaultPrivateSpaceDomain]

theorem chain1_cow_write_on_rx_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxMmap 10 ProtFlags.rx ProtFlags.rx),
        (ctxKernel, .linuxFork 10 11 3) ]
    (stepWholeOs s ctxUser (.linuxCowWriteFault 10)).1 = .denied ∧
    (stepWholeOs s ctxOtherUser (.linuxCowWriteFault 11)).1 = .denied := by
  constructor <;>
    simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState,
      ctxUser, ctxOtherUser, ctxKernel, emptyMemSlot, ProtFlags.rx, ProtFlags.isWx, ProtFlags.within,
      defaultPrivateSpaceDomain]

theorem chain1_dirty_pipe_cross_domain_write_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxPipeWrite 777 64) ]
    (stepWholeOs s ctxOtherUser (.linuxPipeWrite 888 16)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState, ctxUser, ctxOtherUser, defaultUserDomain]

theorem chain1_dirty_pipe_cross_domain_read_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxPipeWrite 777 64) ]
    (stepWholeOs s ctxOtherUser (.linuxPipeRead 16)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState, ctxUser, ctxOtherUser, defaultUserDomain]

theorem chain1_dirty_pipe_cross_domain_splice_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxMmap 10 ProtFlags.rw ProtFlags.rw),
        (ctxOtherUser, .linuxMmap 11 ProtFlags.rw ProtFlags.rw),
        (ctxUser, .linuxPipeWrite 777 64) ]
    (stepWholeOs s ctxOtherUser (.linuxSpliceCopy 11 16)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState, ctxUser, ctxOtherUser,
    emptyMemSlot, ProtFlags.rw, ProtFlags.isWx, ProtFlags.within, defaultUserDomain]

theorem chain1_splice_to_readonly_slot_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxMmap 10 ProtFlags.rw ProtFlags.rw),
        (ctxKernel, .linuxFork 10 11 3),
        (ctxUser, .linuxPipeWrite 777 64) ]
    (stepWholeOs s ctxUser (.linuxSpliceCopy 10 16)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState, ctxUser, ctxKernel,
    emptyMemSlot, ProtFlags.rw, ProtFlags.isWx, ProtFlags.within, defaultPrivateSpaceDomain]

theorem chain1_pipe_close_clears_secret_and_blocks_read :
    let s := execTrace bootInitState
      [ (ctxUser, .linuxPipeWrite 777 64),
        (ctxUser, .linuxPipeClose) ]
    s.pipeOpen = false ∧
    s.pipeBufZeroed = true ∧
    s.pipeUnread = 0 ∧
    s.pipeSecretTag = 0 ∧
    (stepWholeOs s ctxUser (.linuxPipeRead 1)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepLinuxOp, bootInitState, ctxUser]

theorem chain1_slab_free_zeroes_and_blocks_reuse_leak :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 10 defaultUserDomain 555),
        (ctxKernel, .kernFreeSlab 10) ]
    (s.slots 10).allocated = false ∧
    (s.slots 10).zeroed = true ∧
    (s.slots 10).secretTag = 0 := by
  simp [execTrace, stepWholeOs, stepKernOp, bootInitState, ctxKernel, emptyMemSlot]

theorem chain1_slab_realloc_rotates_owner_and_clears_old_parcels :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 10 defaultUserDomain 555),
        (ctxUser, .binderSendParcel 1 7 10 3),
        (ctxKernel, .kernReallocSlab 10 4 999) ]
    (s.slots 10).owner = 4 ∧
    (s.slots 10).secretTag = 999 ∧
    s.binderParcels 1 = none := by
  simp [execTrace, stepWholeOs, stepKernOp, stepBinderOp, bootInitState, ctxKernel, ctxUser,
    emptyMemSlot, clearParcelsForSlot, defaultPrivateSpaceDomain]

theorem chain1_observer_cross_domain_leak_denied :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 10 defaultUserDomain 555) ]
    (stepWholeOs s ctxOtherUser (.pureReadObserver 10)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepPocketCapUiOp, bootInitState, ctxKernel, ctxOtherUser,
    emptyMemSlot, defaultUserDomain]

def unguardedChain1Mprotect (s : WholeOsState) (slot : Nat) (newProt : ProtFlags) : WholeOsState :=
  let ms := s.slots slot
  { s with slots := updateFn s.slots slot { ms with prot := newProt } }

def unguardedChain1CowWrite (s : WholeOsState) (slot : Nat) : WholeOsState :=
  let ms := s.slots slot
  { s with slots := updateFn s.slots slot { ms with prot := { ms.prot with w := true }, isCowRo := false } }

def unguardedChain1PipeClose (s : WholeOsState) : WholeOsState :=
  { s with pipeOpen := false }

theorem chain1_unguarded_mprotect_wx_exploit :
    let sPre := execTrace bootInitState
      [ (ctxUser, .linuxMmap 10 ProtFlags.rw ProtFlags.rw),
        (ctxKernel, .linuxFork 10 11 3) ]
    let sBad := unguardedChain1Mprotect sPre 11 { r := true, w := true, x := true }
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; left
    refine ⟨11, Or.inl ?_⟩
    simp [unguardedChain1Mprotect, execTrace, stepWholeOs, stepLinuxOp, bootInitState,
      ctxUser, ctxKernel, emptyMemSlot, ProtFlags.rw, ProtFlags.isWx, defaultPrivateSpaceDomain]

theorem chain1_unguarded_cow_wx_exploit :
    let sPre := execTrace bootInitState
      [ (ctxUser, .linuxMmap 10 ProtFlags.rx ProtFlags.rx),
        (ctxKernel, .linuxFork 10 11 3) ]
    let sBad := unguardedChain1CowWrite sPre 10
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; left
    refine ⟨10, Or.inl ?_⟩
    simp [unguardedChain1CowWrite, execTrace, stepWholeOs, stepLinuxOp, bootInitState,
      ctxUser, ctxKernel, emptyMemSlot, ProtFlags.rx, ProtFlags.isWx, ProtFlags.within, defaultPrivateSpaceDomain]

theorem chain1_unguarded_pipe_close_exploit :
    let sPre := execTrace bootInitState
      [ (ctxUser, .linuxPipeWrite 777 64) ]
    let sBad := unguardedChain1PipeClose sPre
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; left
    right
    refine ⟨rfl, Or.inl ?_⟩
    simp [unguardedChain1PipeClose, execTrace, stepWholeOs, stepLinuxOp, bootInitState, ctxUser]

def chain2Trace : List (CallerCtx × WholeOsOp) :=
  [ (ctxKernel, .pkgLocalInstall 1 100 1 true true false),
    (ctxKernel, .pkgLocalInstall 1 100 2 true true false),
    (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
    (ctxUser, .binderSendParcel 5 9 20 3),
    (ctxKernel, .permGrantScoped 4 3 .camera true),
    (ctxOtherUser, .permUseScoped 4),
    (ctxKernel, .binderServiceDeath 9),
    (ctxOtherUser, .binderReadParcel 5),
    (ctxKernel, .permGrantScoped 6 3 .mic false),
    (ctxOtherUser, .permBackgroundExit 6) ]

theorem chain2_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s chain2Trace) :=
  execTrace_preserves_security_inv s chain2Trace h

theorem chain2_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState chain2Trace) :=
  execTrace_from_boot_not_vulnerable chain2Trace

theorem chain2_clean_data_epoch_strictly_rotates :
    let s1 := execTrace bootInitState [ (ctxKernel, .pkgLocalInstall 1 100 1 true true false) ]
    let s2 := execTrace s1 [ (ctxKernel, .pkgLocalInstall 1 100 2 true true false) ]
    ∃ p1 p2, s1.pkgs 1 = some p1 ∧ s2.pkgs 1 = some p2 ∧ p2.dataEpoch > p1.dataEpoch := by
  refine ⟨{ appId := 100, signerNonZero := true, versionCode := 1, dataEpoch := 1,
            isCnsa2MlDsa87 := true, hasDexAtZero := false },
          { appId := 100, signerNonZero := true, versionCode := 2, dataEpoch := 2,
            isCnsa2MlDsa87 := true, hasDexAtZero := false }, ?_, ?_, by decide⟩ <;>
    simp [execTrace, stepWholeOs, stepPkgPermPlatOp, bootInitState, ctxKernel]

theorem chain2_pkg_rollback_denied :
    let s := execTrace bootInitState [ (ctxKernel, .pkgLocalInstall 1 100 5 true true false) ]
    (stepWholeOs s ctxKernel (.pkgLocalInstall 1 100 4 true true false)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPkgPermPlatOp, bootInitState, ctxKernel]

theorem chain2_pkg_unsigned_and_classical_denied :
    (stepWholeOs bootInitState ctxKernel (.pkgLocalInstall 1 100 1 false true false)).1 = .denied ∧
    (stepWholeOs bootInitState ctxKernel (.pkgLocalInstall 1 100 1 true false false)).1 = .denied ∧
    (stepWholeOs bootInitState ctxKernel (.pkgLocalInstall 1 100 1 true true true)).1 = .denied :=
  ⟨pkgLocalInstall_unsigned_denied bootInitState ctxKernel 1 100 1 true false,
   pkgLocalInstall_classical_denied bootInitState ctxKernel 1 100 1 true false,
   pkgLocalInstall_dex_at_zero_denied bootInitState ctxKernel 1 100 1 true true⟩

theorem chain2_binder_parcel_purged_on_service_death :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
        (ctxUser, .binderSendParcel 5 9 20 3),
        (ctxKernel, .binderServiceDeath 9) ]
    s.serviceAlive 9 = false ∧ s.binderParcels 5 = none := by
  simp [execTrace, stepWholeOs, stepKernOp, stepBinderOp, bootInitState, ctxKernel, ctxUser,
    emptyMemSlot, clearParcelsForService, defaultPrivateSpaceDomain]

theorem chain2_binder_read_after_service_death_denied :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
        (ctxUser, .binderSendParcel 5 9 20 3),
        (ctxKernel, .binderServiceDeath 9) ]
    (stepWholeOs s ctxOtherUser (.binderReadParcel 5)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepBinderOp, bootInitState, ctxKernel, ctxUser,
    emptyMemSlot, clearParcelsForService, defaultPrivateSpaceDomain]

theorem chain2_binder_parcel_purged_on_slot_free :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
        (ctxUser, .binderSendParcel 5 9 20 3),
        (ctxKernel, .kernFreeSlab 20) ]
    s.binderParcels 5 = none ∧ (stepWholeOs s ctxOtherUser (.binderReadParcel 5)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepBinderOp, bootInitState, ctxKernel, ctxUser,
    emptyMemSlot, clearParcelsForSlot, defaultPrivateSpaceDomain]

theorem chain2_binder_cross_domain_read_denied :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
        (ctxUser, .binderSendParcel 5 9 20 3) ]
    (stepWholeOs s ctxUser (.binderReadParcel 5)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepBinderOp, bootInitState, ctxKernel, ctxUser,
    emptyMemSlot, defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain2_onetime_lease_consumed_blocks_reuse :
    let s := execTrace bootInitState
      [ (ctxKernel, .permGrantScoped 4 3 .camera true),
        (ctxOtherUser, .permUseScoped 4) ]
    (s.leases 4).active = false ∧
    (s.leases 4).used = true ∧
    (stepWholeOs s ctxOtherUser (.permUseScoped 4)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPkgPermPlatOp, bootInitState, ctxKernel, ctxOtherUser,
    emptyScopedLease, defaultPrivateSpaceDomain]

theorem chain2_lease_background_exit_revokes_access :
    let s := execTrace bootInitState
      [ (ctxKernel, .permGrantScoped 6 3 .mic false),
        (ctxOtherUser, .permBackgroundExit 6) ]
    (s.leases 6).active = false ∧
    (stepWholeOs s ctxOtherUser (.permUseScoped 6)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPkgPermPlatOp, bootInitState, ctxKernel, ctxOtherUser,
    emptyScopedLease, defaultPrivateSpaceDomain]

theorem chain2_lease_cross_domain_use_denied :
    let s := execTrace bootInitState
      [ (ctxKernel, .permGrantScoped 4 3 .camera true) ]
    (stepWholeOs s ctxUser (.permUseScoped 4)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPkgPermPlatOp, bootInitState, ctxKernel, ctxUser,
    emptyScopedLease, defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain2_binder_read_once_blocks_replay :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
        (ctxUser, .binderSendParcel 5 9 20 3),
        (ctxOtherUser, .binderReadParcel 5) ]
    (stepWholeOs s ctxOtherUser (.binderReadParcel 5)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepBinderOp, bootInitState, ctxKernel, ctxUser,
    ctxOtherUser, emptyMemSlot, defaultPrivateSpaceDomain]

def unguardedChain2ServiceDeath (s : WholeOsState) (serviceId : Nat) : WholeOsState :=
  { s with serviceAlive := updateFn s.serviceAlive serviceId false }

def unguardedChain2PermUse (s : WholeOsState) (leaseId : Nat) : WholeOsState :=
  let l := s.leases leaseId
  { s with leases := updateFn s.leases leaseId { l with used := true } }

def unguardedChain2PkgInstall (s : WholeOsState) (pkgId appId ver : Nat) : WholeOsState :=
  let pkg : InstalledPkg :=
    { appId := appId
      signerNonZero := false
      versionCode := ver
      dataEpoch := 1
      isCnsa2MlDsa87 := false
      hasDexAtZero := true }
  { s with pkgs := updateFn s.pkgs pkgId (some pkg) }

theorem chain2_unguarded_service_death_stale_parcel_exploit :
    let sPre := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
        (ctxUser, .binderSendParcel 5 9 20 3) ]
    let sBad := unguardedChain2ServiceDeath sPre 9
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; left
    refine ⟨5, ({ sender := defaultUserDomain, targetService := 9, targetDomain := 3,
                  payloadSlot := 20, secretTag := 321, delivered := false } : BinderParcel),
            ?_, rfl, Or.inl ?_⟩
    · simp [unguardedChain2ServiceDeath, execTrace, stepWholeOs, stepKernOp, stepBinderOp,
        bootInitState, ctxKernel, ctxUser, emptyMemSlot, defaultPrivateSpaceDomain]
    · simp [unguardedChain2ServiceDeath]

theorem chain2_unguarded_onetime_lease_exploit :
    let sPre := execTrace bootInitState
      [ (ctxKernel, .permGrantScoped 4 3 .camera true) ]
    let sBad := unguardedChain2PermUse sPre 4
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; right; right; left
    right; right
    refine ⟨4, ?_, ?_, ?_⟩ <;>
      simp [unguardedChain2PermUse, execTrace, stepWholeOs, stepPkgPermPlatOp,
        bootInitState, ctxKernel, emptyScopedLease, defaultPrivateSpaceDomain]

theorem chain2_unguarded_pkg_install_exploit :
    let sBad := unguardedChain2PkgInstall bootInitState 1 100 1
    WholeOsSecurityInv bootInitState ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact bootInitState_security_inv
  · right; right; right; right; right; right; right; right; left
    right
    refine ⟨1, { appId := 100, signerNonZero := false, versionCode := 1,
                 dataEpoch := 1, isCnsa2MlDsa87 := false, hasDexAtZero := true }, ?_, Or.inl rfl⟩
    simp [unguardedChain2PkgInstall]

def chain3Trace : List (CallerCtx × WholeOsOp) :=
  [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242),
    (ctxOtherUser, .capWebviewMapPage 200 3 true 9191),
    (ctxUser, .capWebviewCrossOrigin 100 200),
    (ctxUser, .capOAuthCallback 7777 defaultUserDomain),
    (ctxUser, .capOAuthCallback 7777 defaultUserDomain),
    (ctxUserGesture, .platPasskeyAutofill 100 defaultUserDomain),
    (ctxUserGesture, .uiCompositorTap defaultUserDomain 300),
    (ctxUser, .capA11yAction 1 defaultUserDomain),
    (ctxUserGesture, .platImeInput defaultUserDomain 55) ]

theorem chain3_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s chain3Trace) :=
  execTrace_preserves_security_inv s chain3Trace h

theorem chain3_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState chain3Trace) :=
  execTrace_from_boot_not_vulnerable chain3Trace

theorem chain3_webview_cross_origin_id_mismatch_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242),
        (ctxUser, .capWebviewMapPage 200 defaultUserDomain true 9191) ]
    (stepWholeOs s ctxUser (.capWebviewCrossOrigin 100 200)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPocketCapUiOp, bootInitState,
    ctxUser, defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain3_webview_cross_origin_domain_mismatch_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242),
        (ctxOtherUser, .capWebviewMapPage 200 3 true 9191) ]
    (stepWholeOs s ctxUser (.capWebviewCrossOrigin 100 200)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPocketCapUiOp, bootInitState,
    ctxUser, ctxOtherUser, defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain3_webview_same_origin_bound_succeeds :
    let s := execTrace bootInitState
      [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242) ]
    (stepWholeOs s ctxUser (.capWebviewCrossOrigin 100 100)).1 = .okWithValue 4242 := by
  simp [execTrace, stepWholeOs, stepPocketCapUiOp, bootInitState,
    ctxUser, defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain3_oauth_nonce_spent_and_replay_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .capOAuthCallback 7777 defaultUserDomain) ]
    s.spentOAuthNonces 7777 = true ∧
    (stepWholeOs s ctxUser (.capOAuthCallback 7777 defaultUserDomain)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPocketCapUiOp, bootInitState,
    ctxUser, defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain3_passkey_cross_domain_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242) ]
    (stepWholeOs s ctxUserGesture (.platPasskeyAutofill 100 3)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPocketCapUiOp, stepPkgPermPlatOp, bootInitState,
    ctxUser, ctxUserGesture, defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain3_passkey_no_user_gesture_denied :
    let s := execTrace bootInitState
      [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242) ]
    (stepWholeOs s ctxUser (.platPasskeyAutofill 100 defaultUserDomain)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepPocketCapUiOp, stepPkgPermPlatOp, bootInitState, ctxUser,
    defaultUserDomain, defaultPrivateSpaceDomain]

theorem chain3_passkey_occluded_denied (s : WholeOsState) (originId : Nat) (target : DomainId)
    (hocc : s.topSurfaceUnoccluded = false) :
    (stepWholeOs s ctxUserGesture (.platPasskeyAutofill originId target)).1 = .denied := by
  cases ho : s.origins originId <;> simp [stepWholeOs, stepPkgPermPlatOp, ho, hocc]

theorem chain3_tapjacking_fast_dwell_denied :
    (stepWholeOs bootInitState ctxUserGesture (.uiCompositorTap defaultUserDomain 249)).1 = .denied :=
  uiCompositorTap_fast_dwell_denied bootInitState ctxUserGesture defaultUserDomain 249 (by omega)

theorem chain3_tapjacking_no_gesture_denied :
    (stepWholeOs bootInitState ctxUser (.uiCompositorTap defaultUserDomain 500)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, bootInitState, ctxUser, defaultUserDomain]

theorem chain3_a11y_unattested_and_occluded_denied (s : WholeOsState) (serviceId : Nat) (target : DomainId) :
    (s.a11yAttested serviceId = false -> (stepWholeOs s ctxUser (.capA11yAction serviceId target)).1 = .denied) ∧
    (s.topSurfaceUnoccluded = false -> (stepWholeOs s ctxUser (.capA11yAction serviceId target)).1 = .denied) := by
  constructor
  · exact capA11yAction_unattested_denied s ctxUser serviceId target
  · intro hocc; simp [stepWholeOs, stepPocketCapUiOp, hocc]

theorem chain3_ime_occluded_and_private_space_denied (s : WholeOsState) (tag : Nat) :
    (s.topSurfaceUnoccluded = false -> (stepWholeOs s ctxUserGesture (.platImeInput defaultUserDomain tag)).1 = .denied) ∧
    (s.privateSpaceLocked = true -> (stepWholeOs s ctxUserGesture (.platImeInput s.privateSpaceDomain tag)).1 = .denied) := by
  constructor
  · intro hocc; simp [stepWholeOs, stepPkgPermPlatOp, hocc]
  · intro hps; simp [stepWholeOs, stepPkgPermPlatOp, hps]

def unguardedChain3WebviewMap (s : WholeOsState) (originId : Nat) (dom : DomainId) (secret : Nat) :
    WholeOsState :=
  let o : WebOrigin := { originId := originId, boundDomain := dom, wxClean := false, originSecret := secret }
  { s with origins := updateFn s.origins originId (some o) }

def unguardedChain3OccludedTap (s : WholeOsState) (target : DomainId) (ms : Nat) : WholeOsState :=
  { s with topSurfaceUnoccluded := false, foregroundDomain := target, dwellMs := ms }

theorem chain3_unguarded_webview_wx_exploit :
    let sPre := execTrace bootInitState
      [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242) ]
    let sBad := unguardedChain3WebviewMap sPre 101 defaultUserDomain 1337
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; right; right; right; left
    left
    refine ⟨101, { originId := 101, boundDomain := defaultUserDomain, wxClean := false, originSecret := 1337 }, ?_, rfl⟩
    simp [unguardedChain3WebviewMap]

theorem chain3_unguarded_occluded_tap_exploit :
    let sPre := execTrace bootInitState
      [ (ctxUserGesture, .uiCompositorTap defaultUserDomain 300) ]
    let sBad := unguardedChain3OccludedTap sPre 3 10
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; right; right; right; left
    right
    rfl

def chain4Trace : List (CallerCtx × WholeOsOp) :=
  [ (ctxKernel, .pocketSetPrivateSpaceLock false),
    (ctxKernel, .kernContextSwitch defaultPrivateSpaceDomain),
    (ctxKernel, .pocketSetPrivateSpaceLock true),
    (ctxUser, .appCrossDomainIntent defaultPrivateSpaceDomain 9001),
    (ctxUserGesture, .pocketUsbcAttach true),
    (ctxUserGesture, .pocketUsbcAttach false),
    (ctxUserGesture, .pocketEmergencyCall true),
    (ctxKernel, .pocketThermalStep true),
    (ctxUserGesture, .pocketEmergencyCall false) ]

theorem chain4_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s chain4Trace) :=
  execTrace_preserves_security_inv s chain4Trace h

theorem chain4_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState chain4Trace) :=
  execTrace_from_boot_not_vulnerable chain4Trace

theorem chain4_lock_private_space_evicts_foreground :
    let s := execTrace bootInitState
      [ (ctxKernel, .pocketSetPrivateSpaceLock false),
        (ctxKernel, .kernContextSwitch defaultPrivateSpaceDomain),
        (ctxKernel, .pocketSetPrivateSpaceLock true) ]
    s.privateSpaceLocked = true ∧ s.foregroundDomain ≠ s.privateSpaceDomain := by
  simp [execTrace, stepWholeOs, stepPocketCapUiOp, stepKernOp, switchForegroundCleanFp,
    bootInitState, ctxKernel, defaultPrivateSpaceDomain]

theorem chain4_locked_ps_blocks_context_switch (s : WholeOsState) (h : s.privateSpaceLocked = true) :
    (stepWholeOs s ctxKernel (.kernContextSwitch s.privateSpaceDomain)).1 = .denied :=
  kernContextSwitch_privateSpace_denied s ctxKernel h

theorem chain4_locked_ps_blocks_shell_dispatch (s : WholeOsState) (cmdId : Nat)
    (h : s.privateSpaceLocked = true) :
    (stepWholeOs s ctxKernel (.shellDispatch s.privateSpaceDomain cmdId)).1 = .denied := by
  simp [stepWholeOs, stepSysDexOp, h]

theorem chain4_locked_ps_blocks_cross_domain_intent (s : WholeOsState) (tag : Nat)
    (h : s.privateSpaceLocked = true) :
    (stepWholeOs s ctxUser (.appCrossDomainIntent s.privateSpaceDomain tag)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, h]

theorem chain4_locked_ps_blocks_binder_send (s : WholeOsState) (pId svcId slot : Nat)
    (h : s.privateSpaceLocked = true) :
    (stepWholeOs s ctxUser (.binderSendParcel pId svcId slot s.privateSpaceDomain)).1 = .denied := by
  simp [stepWholeOs, stepBinderOp, h]

theorem chain4_locked_ps_blocks_oauth_and_webview (s : WholeOsState) (nonce originId secret : Nat)
    (h : s.privateSpaceLocked = true) :
    (stepWholeOs s ctxUser (.capOAuthCallback nonce s.privateSpaceDomain)).1 = .denied ∧
    (stepWholeOs s ctxUser (.capWebviewMapPage originId s.privateSpaceDomain true secret)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, h]

theorem chain4_usbc_data_blocked_bfu_and_screenLocked (s : WholeOsState) :
    (s.lockState = .bfu -> (stepWholeOs s ctxUser (.pocketUsbcAttach true)).1 = .denied) ∧
    (s.lockState = .screenLocked -> (stepWholeOs s ctxUser (.pocketUsbcAttach true)).1 = .denied) := by
  constructor
  · intro hb; exact pocketUsbcAttach_locked_data_denied s ctxUser (by simp [hb])
  · intro hs; exact pocketUsbcAttach_locked_data_denied s ctxUser (by simp [hs])

theorem chain4_usbc_charge_only_allowed_when_locked (s : WholeOsState) :
    (stepWholeOs s ctxUserGesture (.pocketUsbcAttach false)).1 = .ok ∧
    (stepWholeOs s ctxUserGesture (.pocketUsbcAttach false)).2.usbcDataAllowed = false := by
  simp [stepWholeOs, stepPocketCapUiOp, ctxUserGesture]

theorem chain4_emergency_call_never_blocked (s : WholeOsState) (caller : CallerCtx)
    (hauth : caller.isKernel = true ∨ caller.isUserGesture = true) :
    (stepWholeOs s caller (.pocketEmergencyCall true)).1 = .ok ∧
    (stepWholeOs s caller (.pocketEmergencyCall true)).2.emergencyCallActive = true := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  rcases hauth with h | h <;> simp [h]

theorem chain4_emergency_call_does_not_unlock_or_leak_secrets (s : WholeOsState) (caller : CallerCtx)
    (active : Bool) :
    let s' := (stepWholeOs s caller (.pocketEmergencyCall active)).2
    s'.lockState = s.lockState ∧
    s'.privateSpaceLocked = s.privateSpaceLocked ∧
    s'.usbcDataAllowed = s.usbcDataAllowed ∧
    s'.slots = s.slots ∧
    s'.vaultSlots = s.vaultSlots ∧
    s'.observerLog = s.observerLog := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split <;> simp

theorem chain4_thermal_step_non_kernel_denied (s : WholeOsState) (emergency : Bool) :
    (stepWholeOs s ctxUser (.pocketThermalStep emergency)).1 = .denied := by
  simp [stepWholeOs, stepPocketCapUiOp, ctxUser]

def unguardedChain4UsbcAttach (s : WholeOsState) : WholeOsState :=
  { s with usbcDataAllowed := true }

def unguardedChain4PrivateSpaceSwitch (s : WholeOsState) : WholeOsState :=
  { s with foregroundDomain := s.privateSpaceDomain }

theorem chain4_unguarded_usbc_bfu_exploit :
    let sPre := execTrace bootInitState [ (ctxKernel, .pocketThermalStep true) ]
    let sBad := unguardedChain4UsbcAttach sPre
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; right; right; left
    left
    simp [unguardedChain4UsbcAttach, execTrace, stepWholeOs, stepPocketCapUiOp, bootInitState, ctxKernel]

theorem chain4_unguarded_private_space_switch_exploit :
    let sPre := execTrace bootInitState [ (ctxKernel, .pocketSetPrivateSpaceLock true) ]
    let sBad := unguardedChain4PrivateSpaceSwitch sPre
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; right; right; left
    right; left
    simp [unguardedChain4PrivateSpaceSwitch, execTrace, stepWholeOs, stepPocketCapUiOp, bootInitState, ctxKernel]

def chain5Trace : List (CallerCtx × WholeOsOp) :=
  [ (ctxHalInit, .halClaimBoardMmio 0x00FF),
    (ctxHalInit, .halSubregionMmio 0x00FF 0x000F),
    (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
    (ctxKernel, .kernDmaSubmit 30 7),
    (ctxKernel, .kernFreeSlab 30),
    (ctxKernel, .kernResetDomain defaultUserDomain 30),
    (ctxHalInit, .halDmaIo 30 7 1),
    (ctxKernel, .kernDmaComplete 30 7 1),
    (ctxKernel, .kernResetDomain defaultUserDomain 30),
    (ctxKernel, .kernAllocSlab 30 3 909),
    (ctxKernel, .mobileSmmuGrant 30 8),
    (ctxHalInit, .halDmaIo 30 7 1),
    (ctxKernel, .driverMmioIo 0x000F) ]

theorem chain5_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s chain5Trace) :=
  execTrace_preserves_security_inv s chain5Trace h

theorem chain5_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState chain5Trace) :=
  execTrace_from_boot_not_vulnerable chain5Trace

theorem chain5_mmio_double_claim_denied :
    let s := execTrace bootInitState [ (ctxHalInit, .halClaimBoardMmio 0x00FF) ]
    (stepWholeOs s ctxHalInit (.halClaimBoardMmio 0x000F)).1 = .denied := by
  apply halClaimBoardMmio_overlap_denied
  simp [execTrace, stepWholeOs, stepHalOp, bootInitState, ctxHalInit]

theorem chain5_mmio_subregion_outside_parent_denied :
    let s := execTrace bootInitState [ (ctxHalInit, .halClaimBoardMmio 0x00FF) ]
    (stepWholeOs s ctxHalInit (.halSubregionMmio 0x00FF 0x0100)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepHalOp, bootInitState, ctxHalInit]

theorem chain5_dma_submit_bumps_epoch :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808) ]
    (stepWholeOs s ctxKernel (.kernDmaSubmit 30 7)).1 = .okWithValue 1 ∧
    ((stepWholeOs s ctxKernel (.kernDmaSubmit 30 7)).2.slots 30).dmaEpoch = 1 := by
  simp [execTrace, stepWholeOs, stepKernOp, bootInitState, ctxKernel, emptyMemSlot]

theorem chain5_inflight_dma_blocks_free_realloc_drain_reset :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
        (ctxKernel, .kernDmaSubmit 30 7) ]
    (stepWholeOs s ctxKernel (.kernFreeSlab 30)).1 = .denied ∧
    (stepWholeOs s ctxKernel (.kernReallocSlab 30 3 111)).1 = .denied ∧
    (stepWholeOs s ctxKernel (.kernDrainRemoteSlab 30 defaultUserDomain)).1 = .denied ∧
    (stepWholeOs s ctxKernel (.kernResetDomain defaultUserDomain 30)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, bootInitState, ctxKernel, emptyMemSlot]

theorem chain5_inflight_dma_blocks_emergency_wipe :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
        (ctxKernel, .kernDmaSubmit 30 7) ]
    (stepWholeOs s ctxKernel (.secEmergencyWipe 0 30)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepSecTlsOp, bootInitState, ctxKernel, emptyMemSlot]

theorem chain5_inflight_dma_blocks_double_submit_and_smmu_grant :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
        (ctxKernel, .kernDmaSubmit 30 7) ]
    (stepWholeOs s ctxKernel (.kernDmaSubmit 30 8)).1 = .denied ∧
    (stepWholeOs s ctxKernel (.mobileSmmuGrant 30 8)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepDriverMobileOp, bootInitState, ctxKernel, emptyMemSlot]

theorem chain5_stale_epoch_blocks_hal_driver_mobile_and_complete :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
        (ctxKernel, .kernDmaSubmit 30 7),
        (ctxKernel, .kernDmaComplete 30 7 1),
        (ctxKernel, .mobileSmmuGrant 30 7) ]
    (stepWholeOs s ctxHalInit (.halDmaIo 30 7 1)).1 = .denied ∧
    (stepWholeOs s ctxKernel (.driverDmaRingStep 30 7 1)).1 = .denied ∧
    (stepWholeOs s ctxKernel (.mobileDmaTransfer 30 7 1)).1 = .denied ∧
    (stepWholeOs s ctxKernel (.kernDmaComplete 30 7 1)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, stepHalOp, stepDriverMobileOp, bootInitState,
    ctxKernel, emptyMemSlot]

theorem chain5_dma_complete_enables_reset_and_zeroes_slot :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
        (ctxKernel, .kernDmaSubmit 30 7),
        (ctxKernel, .kernDmaComplete 30 7 1),
        (ctxKernel, .kernResetDomain defaultUserDomain 30) ]
    (s.slots 30).allocated = false ∧
    (s.slots 30).zeroed = true ∧
    (s.slots 30).secretTag = 0 ∧
    (s.slots 30).inFlightDma = false := by
  simp [execTrace, stepWholeOs, stepKernOp, bootInitState, ctxKernel, emptyMemSlot]

theorem chain5_reset_domain_clears_binder_parcels :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
        (ctxUser, .binderSendParcel 12 4 30 3),
        (ctxKernel, .kernResetDomain defaultUserDomain 30) ]
    s.binderParcels 12 = none := by
  simp [execTrace, stepWholeOs, stepKernOp, stepBinderOp, bootInitState, ctxKernel, ctxUser,
    emptyMemSlot, clearParcelsForSlot, defaultPrivateSpaceDomain]

theorem chain5_reset_domain_wrong_domain_denied :
    let s := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808) ]
    (stepWholeOs s ctxKernel (.kernResetDomain 3 30)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepKernOp, bootInitState, ctxKernel, emptyMemSlot, defaultUserDomain]

theorem chain5_smmu_grant_requires_disabled_bypass (s : WholeOsState) (slot streamId : Nat)
    (hb : s.smmuBypassDisabled = false) :
    (stepWholeOs s ctxKernel (.mobileSmmuGrant slot streamId)).1 = .denied := by
  simp [stepWholeOs, stepDriverMobileOp, hb]

def unguardedChain5FreeInFlightDma (s : WholeOsState) (slot : Nat) : WholeOsState :=
  let ms := s.slots slot
  { s with slots := updateFn s.slots slot { ms with allocated := false, zeroed := true, secretTag := 0 } }

def unguardedChain5DmaZeroStream (s : WholeOsState) (slot : Nat) : WholeOsState :=
  let ms := s.slots slot
  { s with slots := updateFn s.slots slot { ms with inFlightDma := true, dmaStreamId := 0, dmaEpoch := ms.dmaEpoch + 1 } }

theorem chain5_unguarded_free_inflight_dma_exploit :
    let sPre := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
        (ctxKernel, .kernDmaSubmit 30 7) ]
    let sBad := unguardedChain5FreeInFlightDma sPre 30
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; left
    refine ⟨30, ?_, Or.inl ?_⟩ <;>
      simp [unguardedChain5FreeInFlightDma, execTrace, stepWholeOs, stepKernOp,
        bootInitState, ctxKernel, emptyMemSlot]

theorem chain5_unguarded_dma_zero_stream_exploit :
    let sPre := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808) ]
    let sBad := unguardedChain5DmaZeroStream sPre 30
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; left
    refine ⟨30, ?_, Or.inr (Or.inl ?_)⟩ <;>
      simp [unguardedChain5DmaZeroStream, execTrace, stepWholeOs, stepKernOp,
        bootInitState, ctxKernel, emptyMemSlot]

def ctxKernelForUser : CallerCtx :=
  { ctxKernel with domain := defaultUserDomain }

def chain6Trace : List (CallerCtx × WholeOsOp) :=
  [ (ctxUserGesture, .secTransitionLock .unlocked),
    (ctxKernel, .kernMintCap 0 40 defaultUserDomain 7 false),
    (ctxKernelForUser, .secCreateKey 0 true 1 5555),
    (ctxKernelForUser, .secCreateKey 1 false 1 6666),
    (ctxUser, .secUseKeyAead 0 11),
    (ctxUser, .tlsHandshakeSelect 2 true true 7777),
    (ctxUser, .tlsKeyUpdate 2),
    (ctxUser, .tlsAppData 2 99),
    (ctxUserGesture, .secTransitionLock .screenLocked),
    (ctxUser, .secUseKeyAead 0 12),
    (ctxKernel, .secEmergencyWipe 0 40),
    (ctxKernelForUser, .secCreateKey 2 false 2 8888),
    (ctxUser, .secUseKeyAead 1 13),
    (ctxUserGesture, .secTransitionLock .unlocked),
    (ctxUserGesture, .pocketUsbcAttach true) ]

theorem chain6_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s chain6Trace) :=
  execTrace_preserves_security_inv s chain6Trace h

theorem chain6_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState chain6Trace) :=
  execTrace_from_boot_not_vulnerable chain6Trace

theorem chain6_classical_tls_and_wireless_denied (s : WholeOsState) (sessionId secret : Nat) :
    (stepWholeOs s ctxUser (.tlsHandshakeSelect sessionId false true secret)).1 = .denied ∧
    (stepWholeOs s ctxUser (.platWirelessHandshake sessionId false true secret)).1 = .denied :=
  ⟨tlsHandshakeSelect_classical_denied s ctxUser sessionId true secret,
   platWirelessHandshake_classical_denied s ctxUser sessionId true secret⟩

theorem chain6_tls_key_update_strictly_advances_epoch :
    let s1 := execTrace bootInitState
      [ (ctxUser, .tlsHandshakeSelect 2 true true 7777) ]
    let s2 := execTrace s1 [ (ctxUser, .tlsKeyUpdate 2) ]
    (s2.tlsSessions 2).epoch > (s1.tlsSessions 2).epoch ∧
    (s2.tlsSessions 2).cnsa2Suite = true ∧
    (s2.tlsSessions 2).authenticated = true := by
  simp [execTrace, stepWholeOs, stepSecTlsOp, bootInitState, ctxUser, emptyTlsSession]

theorem chain6_screen_lock_revokes_usbc_and_blocks_ce_key :
    let s := execTrace bootInitState
      [ (ctxUserGesture, .secTransitionLock .unlocked),
        (ctxUserGesture, .pocketUsbcAttach true),
        (ctxKernelForUser, .secCreateKey 0 true 1 5555),
        (ctxUserGesture, .secTransitionLock .screenLocked) ]
    s.usbcDataAllowed = false ∧
    s.lockState = .screenLocked ∧
    (stepWholeOs s ctxUser (.secUseKeyAead 0 12)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepSecTlsOp, stepPocketCapUiOp, bootInitState,
    ctxUser, ctxUserGesture, ctxKernelForUser, ctxKernel, emptyVaultSlot]

theorem chain6_screen_lock_allows_de_key_until_wipe :
    let s := execTrace bootInitState
      [ (ctxUserGesture, .secTransitionLock .unlocked),
        (ctxKernelForUser, .secCreateKey 1 false 1 6666),
        (ctxUserGesture, .secTransitionLock .screenLocked) ]
    (stepWholeOs s ctxUser (.secUseKeyAead 1 12)).1 = .okWithValue 12 := by
  simp [execTrace, stepWholeOs, stepSecTlsOp, bootInitState,
    ctxUser, ctxUserGesture, ctxKernelForUser, ctxKernel, emptyVaultSlot]

theorem chain6_emergency_wipe_zeroes_all_vault_slots :
    let s := execTrace bootInitState
      [ (ctxUserGesture, .secTransitionLock .unlocked),
        (ctxKernelForUser, .secCreateKey 0 true 1 5555),
        (ctxKernelForUser, .secCreateKey 1 false 1 6666),
        (ctxKernel, .secEmergencyWipe 0 40) ]
    s.lockState = .emergencyWiped ∧
    ∀ k, (s.vaultSlots k).active = false ∧
         (s.vaultSlots k).zeroed = true ∧
         (s.vaultSlots k).keySecret = 0 ∧
         (s.vaultSlots k).capGen = 0 := by
  refine ⟨?_, ?_⟩
  · simp [execTrace, stepWholeOs, stepSecTlsOp, bootInitState, ctxUserGesture, ctxKernelForUser, ctxKernel,
      emptyVaultSlot, emptyMemSlot]
  · intro k
    simp [execTrace, stepWholeOs, stepSecTlsOp, bootInitState, ctxUserGesture, ctxKernelForUser, ctxKernel,
      emptyVaultSlot, emptyMemSlot]

theorem chain6_emergency_wipe_clears_prior_capGen :
    let sPre := execTrace bootInitState
      [ (ctxUserGesture, .secTransitionLock .unlocked),
        (ctxKernel, .kernMintCap 0 40 defaultUserDomain 7 false),
        (ctxKernelForUser, .secCreateKey 0 true 1 5555) ]
    let sWiped := (stepWholeOs sPre ctxKernel (.secEmergencyWipe 0 40)).2
    (sPre.vaultSlots 0).capGen = 1 ∧
    (sWiped.vaultSlots 0).capGen = 0 ∧
    (sWiped.vaultSlots 0).capGen ≠ (sPre.vaultSlots 0).capGen := by
  simp [execTrace, stepWholeOs, stepSecTlsOp, stepKernOp, bootInitState, ctxUserGesture,
    ctxKernelForUser, ctxKernel, emptyVaultSlot, emptyCapEntry, emptyMemSlot]

theorem chain6_mint_cap_bumps_nextGen :
    let s1 := (stepWholeOs bootInitState ctxKernel (.kernMintCap 0 40 defaultUserDomain 7 false)).2
    s1.nextGen > bootInitState.nextGen ∧ (s1.caps 0).gen = bootInitState.nextGen := by
  simp [stepWholeOs, stepKernOp, bootInitState, ctxKernel, emptyCapEntry]

theorem chain6_post_wipe_blocks_create_key :
    let s := execTrace bootInitState chain6Trace
    (stepWholeOs s ctxKernelForUser (.secCreateKey 2 false 2 8888)).1 = .denied := by
  apply secCreateKey_after_wipe_denied
  simp [chain6Trace, execTrace, stepWholeOs, stepSecTlsOp, stepKernOp, stepPocketCapUiOp,
    bootInitState, ctxUser, ctxUserGesture, ctxKernelForUser, ctxKernel,
    emptyVaultSlot, emptyCapEntry, emptyMemSlot, emptyTlsSession, defaultUserDomain]

theorem chain6_post_wipe_blocks_aead_use :
    let s := execTrace bootInitState chain6Trace
    (stepWholeOs s ctxUser (.secUseKeyAead 1 13)).1 = .denied := by
  simp [chain6Trace, execTrace, stepWholeOs, stepSecTlsOp, stepKernOp, stepPocketCapUiOp,
    bootInitState, ctxUser, ctxUserGesture, ctxKernelForUser, ctxKernel,
    emptyVaultSlot, emptyCapEntry, emptyMemSlot, emptyTlsSession, defaultUserDomain]

theorem chain6_post_wipe_blocks_lock_transition :
    let s := execTrace bootInitState chain6Trace
    (stepWholeOs s ctxUserGesture (.secTransitionLock .unlocked)).1 = .denied := by
  apply secTransitionLock_from_wiped_denied
  simp [chain6Trace, execTrace, stepWholeOs, stepSecTlsOp, stepKernOp, stepPocketCapUiOp,
    bootInitState, ctxUser, ctxUserGesture, ctxKernelForUser, ctxKernel,
    emptyVaultSlot, emptyCapEntry, emptyMemSlot, emptyTlsSession, defaultUserDomain]

theorem chain6_post_wipe_blocks_usbc_data :
    let s := execTrace bootInitState chain6Trace
    (stepWholeOs s ctxUserGesture (.pocketUsbcAttach true)).1 = .denied := by
  apply pocketUsbcAttach_locked_data_denied
  simp [chain6Trace, execTrace, stepWholeOs, stepSecTlsOp, stepKernOp, stepPocketCapUiOp,
    bootInitState, ctxUser, ctxUserGesture, ctxKernelForUser, ctxKernel,
    emptyVaultSlot, emptyCapEntry, emptyMemSlot, emptyTlsSession, defaultUserDomain]

def unguardedChain6WipeNoZero (s : WholeOsState) : WholeOsState :=
  { s with lockState := .emergencyWiped, usbcDataAllowed := false }

def unguardedChain6ClassicalTls (s : WholeOsState) (sessionId secret : Nat) : WholeOsState :=
  let sess : TlsSession :=
    { cnsa2Suite := false
      authenticated := true
      epoch := (s.tlsSessions sessionId).epoch + 1
      aborted := false
      serverSecret := secret }
  { s with tlsSessions := updateFn s.tlsSessions sessionId sess }

def unguardedChain6DisableCnsa2 (s : WholeOsState) : WholeOsState :=
  { s with cnsa2Only := false, activeClassicalCrypto := true }

theorem chain6_unguarded_wipe_no_zero_exploit :
    let sPre := execTrace bootInitState
      [ (ctxUserGesture, .secTransitionLock .unlocked),
        (ctxKernelForUser, .secCreateKey 0 true 1 5555) ]
    let sBad := unguardedChain6WipeNoZero sPre
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; left
    refine ⟨0, Or.inr ⟨rfl, Or.inl ?_⟩⟩
    simp [unguardedChain6WipeNoZero, execTrace, stepWholeOs, stepSecTlsOp,
      bootInitState, ctxUserGesture, ctxKernelForUser, ctxKernel, emptyVaultSlot]

theorem chain6_unguarded_classical_tls_exploit :
    let sPre := execTrace bootInitState [ (ctxUserGesture, .secTransitionLock .unlocked) ]
    let sBad := unguardedChain6ClassicalTls sPre 2 7777
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; left
    left
    refine ⟨2, ?_, Or.inl ?_⟩ <;> simp [unguardedChain6ClassicalTls]

theorem chain6_unguarded_disable_cnsa2_exploit :
    let sPre := execTrace bootInitState [ (ctxUser, .tlsHandshakeSelect 2 true true 7777) ]
    let sBad := unguardedChain6DisableCnsa2 sPre
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; left
    exact Or.inl rfl

def allSixChainsTrace : List (CallerCtx × WholeOsOp) :=
  chain1Trace ++ chain2Trace ++ chain3Trace ++ chain4Trace ++ chain5Trace ++ chain6Trace

theorem all_six_chains_trace_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s allSixChainsTrace) :=
  execTrace_preserves_security_inv s allSixChainsTrace h

theorem all_six_chains_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState allSixChainsTrace) :=
  execTrace_from_boot_not_vulnerable allSixChainsTrace

theorem all_six_unguarded_contrasts_reach_vulnerability :
    HasSecurityVulnerability
      (unguardedChain1Mprotect
        (execTrace bootInitState
          [ (ctxUser, .linuxMmap 10 ProtFlags.rw ProtFlags.rw),
            (ctxKernel, .linuxFork 10 11 3) ])
        11 { r := true, w := true, x := true }) ∧
    HasSecurityVulnerability
      (unguardedChain2ServiceDeath
        (execTrace bootInitState
          [ (ctxKernel, .kernAllocSlab 20 defaultUserDomain 321),
            (ctxUser, .binderSendParcel 5 9 20 3) ])
        9) ∧
    HasSecurityVulnerability
      (unguardedChain3WebviewMap
        (execTrace bootInitState
          [ (ctxUser, .capWebviewMapPage 100 defaultUserDomain true 4242) ])
        101 defaultUserDomain 1337) ∧
    HasSecurityVulnerability
      (unguardedChain4UsbcAttach
        (execTrace bootInitState [ (ctxKernel, .pocketThermalStep true) ])) ∧
    HasSecurityVulnerability
      (unguardedChain5FreeInFlightDma
        (execTrace bootInitState
          [ (ctxKernel, .kernAllocSlab 30 defaultUserDomain 808),
            (ctxKernel, .kernDmaSubmit 30 7) ])
        30) ∧
    HasSecurityVulnerability
      (unguardedChain6WipeNoZero
        (execTrace bootInitState
          [ (ctxUserGesture, .secTransitionLock .unlocked),
            (ctxKernelForUser, .secCreateKey 0 true 1 5555) ])) :=
  ⟨chain1_unguarded_mprotect_wx_exploit.2,
   chain2_unguarded_service_death_stale_parcel_exploit.2,
   chain3_unguarded_webview_wx_exploit.2,
   chain4_unguarded_usbc_bfu_exploit.2,
   chain5_unguarded_free_inflight_dma_exploit.2,
   chain6_unguarded_wipe_no_zero_exploit.2⟩

def chain7Trace : List (CallerCtx × WholeOsOp) :=
  [ (ctxKernel, .kernAllocSlab 40 defaultUserDomain 111),
    (ctxKernel, .kernContextSwitch defaultUserDomain),
    (ctxKernel, .kernEl0FpTrap 40 true 9090),
    (ctxHalInit, .halCpacrFpControl 3 0 true true),
    (ctxKernel, .kernContextSwitch 3),
    (ctxKernel, .kernResetDomain defaultUserDomain 40) ]

theorem chain7_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s chain7Trace) :=
  execTrace_preserves_security_inv s chain7Trace h

theorem chain7_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState chain7Trace) :=
  execTrace_from_boot_not_vulnerable chain7Trace

theorem chain7_cross_domain_switch_clears_fp_and_zeros_hw :
    let sSwitched := execTrace bootInitState
      [ (ctxKernel, .kernAllocSlab 40 defaultUserDomain 111),
        (ctxKernel, .kernContextSwitch defaultUserDomain),
        (ctxKernel, .kernEl0FpTrap 40 true 9090),
        (ctxKernel, .kernContextSwitch 3) ]
    sSwitched.cpacrFpen = 0 ∧
    sSwitched.cpacrZen = 0 ∧
    sSwitched.fpOwnerValid = false ∧
    sSwitched.hwFpZeroed = true ∧
    sSwitched.hwFpSecretTag = 0 ∧
    (sSwitched.fpBanks 40).migrated = true ∧
    (sSwitched.fpBanks 40).secretTag = 9090 := by
  simp [execTrace, stepWholeOs, stepKernOp, switchForegroundCleanFp,
    bootInitState, ctxKernel, defaultUserDomain, defaultPrivateSpaceDomain,
    emptyFpBankEntry, emptyMemSlot, updateFn]

def unguardedChain7StaleFpOwner (s : WholeOsState) : WholeOsState :=
  { s with foregroundDomain := 3, cpacrFpen := 3 }

def unguardedChain7EnableSve (s : WholeOsState) : WholeOsState :=
  { s with cpacrZen := 3 }

theorem chain7_unguarded_stale_fp_exploit :
    let sPre := execTrace bootInitState
      [ (ctxKernel, .kernContextSwitch defaultUserDomain),
        (ctxKernel, .kernEl0FpTrap 40 true 9090) ]
    let sBad := unguardedChain7StaleFpOwner sPre
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; right; right; right; right
    right; right; left
    refine ⟨rfl, Or.inr ?_⟩
    simp [unguardedChain7StaleFpOwner, execTrace, stepWholeOs, stepKernOp, switchForegroundCleanFp,
      bootInitState, ctxKernel, defaultUserDomain, defaultPrivateSpaceDomain, emptyFpBankEntry]

theorem chain7_unguarded_sve_enable_exploit :
    let sPre := execTrace bootInitState [ (ctxHalInit, .halCpacrFpControl 0 0 true true) ]
    let sBad := unguardedChain7EnableSve sPre
    WholeOsSecurityInv sPre ∧ HasSecurityVulnerability sBad := by
  constructor
  · exact execTrace_preserves_security_inv bootInitState _ bootInitState_security_inv
  · right; right; right; right; right; right; right; right; right; right; right; right
    left
    simp [unguardedChain7EnableSve]

def allSevenChainsTrace : List (CallerCtx × WholeOsOp) :=
  allSixChainsTrace ++ chain7Trace

theorem all_seven_chains_trace_preserves_security_inv (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s allSevenChainsTrace) :=
  execTrace_preserves_security_inv s allSevenChainsTrace h

theorem all_seven_chains_boot_not_vulnerable :
    ¬ HasSecurityVulnerability (execTrace bootInitState allSevenChainsTrace) :=
  execTrace_from_boot_not_vulnerable allSevenChainsTrace

theorem newly_guarded_ops_exploit_rejections :
    (stepWholeOs (execTrace bootInitState [ (ctxUser, .linuxMmap 10 ProtFlags.rw ProtFlags.rw) ])
      ctxUser (.linuxFork 10 11 3)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.secCreateKey 0 false 1 5555)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.secTransitionLock .screenLocked)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.pocketUsbcAttach false)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.pocketEmergencyCall true)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.pocketSetPrivateSpaceLock false)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.platImeInput defaultUserDomain 55)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.halCpacrFpControl 0 0 true true)).1 = .denied ∧
    (stepWholeOs bootInitState ctxHalInit (.halCpacrFpControl 0 3 true true)).1 = .denied ∧
    (stepWholeOs bootInitState ctxHalInit (.halCpacrFpControl 1 0 true true)).1 = .denied ∧
    (stepWholeOs bootInitState ctxUser (.kernEl0FpTrap 40 true 9090)).1 = .denied ∧
    (stepWholeOs bootInitState ctxKernel (.kernEl0FpTrap 40 false 9090)).1 = .denied := by
  simp [execTrace, stepWholeOs, stepHalOp, stepKernOp, stepLinuxOp, stepSecTlsOp, stepPkgPermPlatOp, stepPocketCapUiOp,
    bootInitState, ctxUser, ctxHalInit, ctxKernel, emptyMemSlot, emptyVaultSlot, emptyFpBankEntry,
    ProtFlags.rw, ProtFlags.isWx, ProtFlags.within, defaultUserDomain, defaultPrivateSpaceDomain]

def scaledLinuxdWaylandSlirpTrace : List (CallerCtx × WholeOsOp) :=
  [ (ctxUser, .linuxMmap 60 ProtFlags.rw ProtFlags.rw),
    (ctxUser, .linuxMprotect 60 ProtFlags.ro),
    (ctxUser, .fsCowCommit 60 123),
    (ctxUser, .linuxFork 60 61 defaultUserDomain),
    (ctxUser, .linuxPipeWrite 77 16),
    (ctxUser, .linuxSpliceCopy 61 8),
    (ctxUser, .linuxPipeRead 8),
    (ctxUser, .linuxPipeClose),
    (ctxUser, .tlsHandshakeSelect 4 true true 901),
    (ctxUser, .netTcpTlsIo 4 42),
    (ctxKernel, .shellDispatch defaultUserDomain 1),
    (ctxUser, .uiCompositorTap defaultUserDomain 16) ]

theorem scaled_linuxd_wayland_slirp_composition_safe :
    WholeOsSecurityInv (execTrace bootInitState scaledLinuxdWaylandSlirpTrace) ∧
    ¬ HasSecurityVulnerability (execTrace bootInitState scaledLinuxdWaylandSlirpTrace) ∧
    (stepWholeOs (execTrace bootInitState scaledLinuxdWaylandSlirpTrace) ctxUser
      (.linuxMprotect 60 { r := true, w := true, x := true })).1 = .denied ∧
    (stepWholeOs (execTrace bootInitState scaledLinuxdWaylandSlirpTrace) ctxUser
      (.uiCompositorTap defaultPrivateSpaceDomain 16)).1 = .denied := by
  refine ⟨execTrace_preserves_security_inv bootInitState scaledLinuxdWaylandSlirpTrace bootInitState_security_inv,
    execTrace_from_boot_not_vulnerable scaledLinuxdWaylandSlirpTrace, ?_, ?_⟩
  · simp [scaledLinuxdWaylandSlirpTrace, execTrace, stepWholeOs, stepLinuxOp, stepSecTlsOp,
      stepPocketCapUiOp, bootInitState, ctxUser, ctxKernel, emptyMemSlot, emptyTlsSession,
      ProtFlags.rw, ProtFlags.ro, ProtFlags.isWx, ProtFlags.within, defaultUserDomain]
  · simp [scaledLinuxdWaylandSlirpTrace, execTrace, stepWholeOs, stepLinuxOp, stepSecTlsOp,
      stepPocketCapUiOp, bootInitState, ctxUser, ctxKernel, emptyMemSlot, emptyTlsSession,
      ProtFlags.rw, ProtFlags.ro, ProtFlags.isWx, ProtFlags.within, defaultUserDomain,
      defaultPrivateSpaceDomain]

end BraceWholeOs
