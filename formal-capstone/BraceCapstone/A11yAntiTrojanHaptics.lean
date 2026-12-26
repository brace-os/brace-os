set_option autoImplicit false

namespace BraceCapstone

def a11yTierNone : Nat := 0
def a11yTierSystemSigned : Nat := 1
def a11yTierSideloadedUntrusted : Nat := 2

def surfaceClassNormal : Nat := 0
def surfaceClassPasswordAuth : Nat := 1
def surfaceClassFinancialConfirm : Nat := 2
def surfaceClassPermissionPortal : Nat := 3

def hapticMaxAmpQ16 : Int := 65536
def hapticThermalCutoffMc : Nat := 50000
def hapticMaxBurstMs : Nat := 120

def hapticDetentThresholdPermille : Nat := 350
def hapticDetentRearmPermille : Nat := 200
def hapticPermilleScale : Nat := 1000
def hapticDefaultDetentAmpQ16 : Int := 32768
def hapticThermalHysteresisMc : Nat := 2000
def hapticMinCooldownMs : Nat := 200

inductive A11yTier where
  | none
  | systemSigned
  | sideloadedUntrusted
deriving DecidableEq, Repr

def A11yTier.toCode : A11yTier -> Nat
  | .none => a11yTierNone
  | .systemSigned => a11yTierSystemSigned
  | .sideloadedUntrusted => a11yTierSideloadedUntrusted

def A11yTier.ofCode (code : Nat) : Option A11yTier :=
  if code = a11yTierNone then some .none
  else if code = a11yTierSystemSigned then some .systemSigned
  else if code = a11yTierSideloadedUntrusted then some .sideloadedUntrusted
  else Option.none

inductive SurfaceClass where
  | normal
  | passwordAuth
  | financialConfirm
  | permissionPortal
deriving DecidableEq, Repr

def SurfaceClass.toCode : SurfaceClass -> Nat
  | .normal => surfaceClassNormal
  | .passwordAuth => surfaceClassPasswordAuth
  | .financialConfirm => surfaceClassFinancialConfirm
  | .permissionPortal => surfaceClassPermissionPortal

def SurfaceClass.ofCode (code : Nat) : Option SurfaceClass :=
  if code = surfaceClassNormal then some .normal
  else if code = surfaceClassPasswordAuth then some .passwordAuth
  else if code = surfaceClassFinancialConfirm then some .financialConfirm
  else if code = surfaceClassPermissionPortal then some .permissionPortal
  else Option.none

def isSensitiveSurface : SurfaceClass -> Bool
  | .normal => false
  | .passwordAuth => true
  | .financialConfirm => true
  | .permissionPortal => true

structure PlatformAttestation where
  signatureHash : Nat
  verifiedByBootKey : Bool
  isHardwareConfirmed : Bool
deriving DecidableEq, Repr

def attestationValid (a : PlatformAttestation) : Bool :=
  (a.signatureHash != 0) && a.verifiedByBootKey && a.isHardwareConfirmed

structure AppIdentity where
  appId : Nat
  tier : A11yTier
  attestation : PlatformAttestation
deriving DecidableEq, Repr

structure AccessibilityCap where
  holderAppId : Nat
  epoch : Nat
  tier : A11yTier
  canReadNormal : Bool
  canReadRedactedMeta : Bool
  canInjectNormalClick : Bool
  canInjectSensitiveClick : Bool
deriving DecidableEq, Repr

def validCap (cap : AccessibilityCap) : Prop :=
  cap.holderAppId ≠ 0
    ∧ cap.epoch > 0
    ∧ cap.tier = A11yTier.systemSigned
    ∧ cap.canReadRedactedMeta = true
    ∧ cap.canInjectSensitiveClick = false

def validCapBool (cap : AccessibilityCap) : Bool :=
  (cap.holderAppId != 0)
    && (cap.epoch > 0)
    && (cap.tier == A11yTier.systemSigned)
    && cap.canReadRedactedMeta
    && (!cap.canInjectSensitiveClick)

structure CapRegistry where
  entries : List AccessibilityCap
  nextEpoch : Nat
deriving DecidableEq, Repr

def emptyCapRegistry : CapRegistry :=
  { entries := [], nextEpoch := 1 }

def capRegistryInv (reg : CapRegistry) : Prop :=
  reg.nextEpoch ≥ 1
    ∧ (∀ c ∈ reg.entries, validCap c ∧ c.epoch < reg.nextEpoch)

def isCapLive (reg : CapRegistry) (callerAppId : Nat) (cap : AccessibilityCap) : Bool :=
  validCapBool cap
    && (cap.holderAppId == callerAppId)
    && reg.entries.any (fun e => e == cap)

def canMintAccessibilityCapCode (tierCode : Nat) (sigHash : Nat) (bootKey hwConfirm : Bool) : Bool :=
  (tierCode == a11yTierSystemSigned) && (sigHash != 0) && bootKey && hwConfirm

def mintAccessibilityCap (reg : CapRegistry) (id : AppIdentity) : CapRegistry × Option AccessibilityCap :=
  if id.appId != 0 && id.tier == A11yTier.systemSigned && attestationValid id.attestation then
    let cap : AccessibilityCap := {
      holderAppId := id.appId
      epoch := reg.nextEpoch
      tier := A11yTier.systemSigned
      canReadNormal := true
      canReadRedactedMeta := true
      canInjectNormalClick := true
      canInjectSensitiveClick := false
    }
    let filtered := reg.entries.filter (fun c => c.holderAppId != id.appId)
    ({ entries := cap :: filtered, nextEpoch := reg.nextEpoch + 1 }, some cap)
  else
    (reg, Option.none)

def revokeAppCap (reg : CapRegistry) (appId : Nat) : CapRegistry :=
  { entries := reg.entries.filter (fun c => c.holderAppId != appId)
    nextEpoch := reg.nextEpoch + 1 }

def revokeOnTierTransition
    (reg : CapRegistry)
    (appId : Nat)
    (newTier : A11yTier)
    (att : PlatformAttestation) : CapRegistry :=
  if newTier != A11yTier.systemSigned || !attestationValid att then
    revokeAppCap reg appId
  else
    { entries := reg.entries.filter (fun c => (c.holderAppId != appId) || validCapBool c)
      nextEpoch := reg.nextEpoch + 1 }

structure A11yNode where
  nodeId : Nat
  surface : SurfaceClass
  textHash : Nat
  isPasswordField : Bool
  isObscured : Bool
deriving DecidableEq, Repr

structure A11yTree where
  nodes : List A11yNode
deriving DecidableEq, Repr

def lookupA11yNode (tree : A11yTree) (nodeId : Nat) : Option A11yNode :=
  tree.nodes.find? (fun n => n.nodeId == nodeId)

inductive A11yReadResult where
  | denied
  | fullContent (nodeId : Nat) (textHash : Nat)
  | redactedToken (nodeId : Nat) (surfaceCode : Nat)
deriving DecidableEq, Repr

def readA11yNode
    (reg : CapRegistry)
    (tree : A11yTree)
    (callerAppId : Nat)
    (cap : Option AccessibilityCap)
    (nodeId : Nat) : A11yReadResult :=
  match cap with
  | Option.none => .denied
  | some c =>
    if !isCapLive reg callerAppId c then
      .denied
    else
      match lookupA11yNode tree nodeId with
      | Option.none => .denied
      | some node =>
        if node.isObscured = true then
          .denied
        else if isSensitiveSurface node.surface = true ∨ node.isPasswordField = true then
          if c.canReadRedactedMeta = true then
            .redactedToken node.nodeId node.surface.toCode
          else
            .denied
        else if c.canReadNormal = true then
          .fullContent node.nodeId node.textHash
        else
          .denied

structure ClickRequest where
  targetNodeId : Nat
deriving DecidableEq, Repr

inductive SyntheticClickResult where
  | allowed
  | deniedNoCap
  | deniedUntrustedOrInactiveCap
  | deniedNodeNotFound
  | deniedSensitiveSurface
  | deniedPasswordField
  | deniedObscured
  | deniedCapFlag
deriving DecidableEq, Repr

def allowSyntheticClickCode
    (tierCode surfaceCode sigHash : Nat)
    (bootKey hwConfirm isPassword isObscured : Bool) : Bool :=
  canMintAccessibilityCapCode tierCode sigHash bootKey hwConfirm
    && (surfaceCode == surfaceClassNormal)
    && (!isPassword)
    && (!isObscured)

def dispatchSyntheticClick
    (reg : CapRegistry)
    (tree : A11yTree)
    (callerAppId : Nat)
    (cap : Option AccessibilityCap)
    (req : ClickRequest) : SyntheticClickResult :=
  match cap with
  | Option.none => .deniedNoCap
  | some c =>
    if !isCapLive reg callerAppId c then
      .deniedUntrustedOrInactiveCap
    else
      match lookupA11yNode tree req.targetNodeId with
      | Option.none => .deniedNodeNotFound
      | some node =>
        if node.isObscured = true then
          .deniedObscured
        else if isSensitiveSurface node.surface = true then
          .deniedSensitiveSurface
        else if node.isPasswordField = true then
          .deniedPasswordField
        else if c.canInjectNormalClick = true && c.canInjectSensitiveClick = false then
          .allowed
        else
          .deniedCapFlag

structure A11yAuditState where
  mintedCaps : Nat
  deniedTrojanMints : Nat
  deniedUnsignedMints : Nat
  deniedUnconsentedMints : Nat
  blockedSyntheticClicks : Nat
  redactedSensitiveReads : Nat
  deniedAuthReads : Nat
deriving DecidableEq, Repr

def emptyA11yAudit : A11yAuditState :=
  { mintedCaps := 0
    deniedTrojanMints := 0
    deniedUnsignedMints := 0
    deniedUnconsentedMints := 0
    blockedSyntheticClicks := 0
    redactedSensitiveReads := 0
    deniedAuthReads := 0 }

def recordMintAttempt
    (st : A11yAuditState)
    (reg : CapRegistry)
    (id : AppIdentity) : A11yAuditState × CapRegistry × Option AccessibilityCap :=
  let (nextReg, minted) := mintAccessibilityCap reg id
  match minted with
  | some cap => ({ st with mintedCaps := st.mintedCaps + 1 }, nextReg, some cap)
  | Option.none =>
    if id.tier != A11yTier.systemSigned then
      ({ st with deniedTrojanMints := st.deniedTrojanMints + 1 }, nextReg, Option.none)
    else if id.attestation.signatureHash == 0 || !id.attestation.verifiedByBootKey then
      ({ st with deniedUnsignedMints := st.deniedUnsignedMints + 1 }, nextReg, Option.none)
    else
      ({ st with deniedUnconsentedMints := st.deniedUnconsentedMints + 1 }, nextReg, Option.none)

def recordClickAttempt
    (st : A11yAuditState)
    (reg : CapRegistry)
    (tree : A11yTree)
    (callerAppId : Nat)
    (cap : Option AccessibilityCap)
    (req : ClickRequest) : A11yAuditState × SyntheticClickResult :=
  let res := dispatchSyntheticClick reg tree callerAppId cap req
  match res with
  | .allowed => (st, res)
  | _ => ({ st with blockedSyntheticClicks := st.blockedSyntheticClicks + 1 }, res)

def recordReadAttempt
    (st : A11yAuditState)
    (reg : CapRegistry)
    (tree : A11yTree)
    (callerAppId : Nat)
    (cap : Option AccessibilityCap)
    (nodeId : Nat) : A11yAuditState × A11yReadResult :=
  let res := readA11yNode reg tree callerAppId cap nodeId
  match res with
  | .redactedToken _ _ => ({ st with redactedSensitiveReads := st.redactedSensitiveReads + 1 }, res)
  | .denied => ({ st with deniedAuthReads := st.deniedAuthReads + 1 }, res)
  | .fullContent _ _ => (st, res)

def clampHapticAmpQ16 (rawAmp : Int) : Int :=
  if rawAmp < 0 then 0
  else if rawAmp > hapticMaxAmpQ16 then hapticMaxAmpQ16
  else rawAmp

def isThermalCutoffActive (tempMc : Nat) (sensorHealthy : Bool) (inCutoff : Bool) : Bool :=
  (!sensorHealthy)
    || (tempMc == 0)
    || (tempMc >= hapticThermalCutoffMc)
    || (inCutoff && (tempMc + hapticThermalHysteresisMc > hapticThermalCutoffMc))

structure HapticCommand where
  ampQ16 : Int
  burstMs : Nat
deriving DecidableEq, Repr

def safeHapticCommand
    (rawAmp : Int)
    (rawBurstMs : Nat)
    (tempMc : Nat)
    (sensorHealthy : Bool)
    (inCutoff : Bool) : HapticCommand :=
  let amp := clampHapticAmpQ16 rawAmp
  if isThermalCutoffActive tempMc sensorHealthy inCutoff
      ∨ rawBurstMs = 0
      ∨ rawBurstMs > hapticMaxBurstMs
      ∨ amp = 0 then
    { ampQ16 := 0, burstMs := 0 }
  else
    { ampQ16 := amp, burstMs := rawBurstMs }

def isSafeHapticCommand
    (cmd : HapticCommand)
    (tempMc : Nat)
    (sensorHealthy : Bool)
    (inCutoff : Bool) : Prop :=
  0 ≤ cmd.ampQ16
    ∧ cmd.ampQ16 ≤ hapticMaxAmpQ16
    ∧ cmd.burstMs ≤ hapticMaxBurstMs
    ∧ (cmd.ampQ16 = 0 → cmd.burstMs = 0)
    ∧ (isThermalCutoffActive tempMc sensorHealthy inCutoff = true → cmd.ampQ16 = 0 ∧ cmd.burstMs = 0)

def isActivePulse (cmd : HapticCommand) : Bool :=
  (cmd.ampQ16 > 0) && (cmd.burstMs > 0)

structure HapticDetentState where
  armed : Bool
  lastProgressPermille : Nat
  pulseCount : Nat
  hasPulsed : Bool
  lastPulseEndMs : Nat
  thermalInCutoff : Bool
deriving DecidableEq, Repr

def initialDetentState : HapticDetentState :=
  { armed := true
    lastProgressPermille := 0
    pulseCount := 0
    hasPulsed := false
    lastPulseEndMs := 0
    thermalInCutoff := false }

def nextThermalCutoff (tempMc : Nat) (sensorHealthy : Bool) (inCutoff : Bool) : Bool :=
  isThermalCutoffActive tempMc sensorHealthy inCutoff

def stepHapticDetent
    (st : HapticDetentState)
    (progressPermille : Nat)
    (requestedAmpQ16 : Int)
    (requestedBurstMs : Nat)
    (tempMc : Nat)
    (sensorHealthy : Bool)
    (nowMs : Nat) : HapticDetentState × HapticCommand :=
  let hot := nextThermalCutoff tempMc sensorHealthy st.thermalInCutoff
  if progressPermille > hapticPermilleScale then
    ({ st with thermalInCutoff := hot }, { ampQ16 := 0, burstMs := 0 })
  else
    let inCooldown := st.hasPulsed && (nowMs < st.lastPulseEndMs + hapticMinCooldownMs)
    if st.armed = true ∧ progressPermille >= hapticDetentThresholdPermille then
      if inCooldown = true then
        ({ st with lastProgressPermille := progressPermille, thermalInCutoff := hot },
          { ampQ16 := 0, burstMs := 0 })
      else
        let cmd := safeHapticCommand requestedAmpQ16 requestedBurstMs tempMc sensorHealthy st.thermalInCutoff
        if isActivePulse cmd = true then
          ({ armed := false
             lastProgressPermille := progressPermille
             pulseCount := st.pulseCount + 1
             hasPulsed := true
             lastPulseEndMs := nowMs + cmd.burstMs
             thermalInCutoff := hot }, cmd)
        else
          ({ st with lastProgressPermille := progressPermille, thermalInCutoff := hot },
            { ampQ16 := 0, burstMs := 0 })
    else if st.armed = false ∧ progressPermille <= hapticDetentRearmPermille then
      ({ st with armed := true, lastProgressPermille := progressPermille, thermalInCutoff := hot },
        { ampQ16 := 0, burstMs := 0 })
    else
      ({ st with lastProgressPermille := progressPermille, thermalInCutoff := hot },
        { ampQ16 := 0, burstMs := 0 })

def runHapticDetentTrace
    (st : HapticDetentState)
    (samples : List (Nat × Nat))
    (requestedAmpQ16 : Int)
    (requestedBurstMs : Nat)
    (tempMc : Nat)
    (sensorHealthy : Bool) : HapticDetentState :=
  match samples with
  | [] => st
  | (p, ts) :: ps =>
    let res := stepHapticDetent st p requestedAmpQ16 requestedBurstMs tempMc sensorHealthy ts
    runHapticDetentTrace res.1 ps requestedAmpQ16 requestedBurstMs tempMc sensorHealthy

theorem canonical_a11y_tier_codes :
    a11yTierNone = 0 ∧ a11yTierSystemSigned = 1 ∧ a11yTierSideloadedUntrusted = 2 := by
  exact ⟨rfl, rfl, rfl⟩

theorem canonical_surface_class_codes :
    surfaceClassNormal = 0
      ∧ surfaceClassPasswordAuth = 1
      ∧ surfaceClassFinancialConfirm = 2
      ∧ surfaceClassPermissionPortal = 3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem canonical_haptic_constants :
    hapticMaxAmpQ16 = 65536
      ∧ hapticThermalCutoffMc = 50000
      ∧ hapticMaxBurstMs = 120
      ∧ hapticDetentThresholdPermille = 350 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem a11yTier_ofCode_toCode (t : A11yTier) :
    A11yTier.ofCode t.toCode = some t := by
  cases t <;> rfl

theorem surfaceClass_ofCode_toCode (s : SurfaceClass) :
    SurfaceClass.ofCode s.toCode = some s := by
  cases s <;> rfl

theorem a11yTier_codes_pairwise_distinct :
    a11yTierNone ≠ a11yTierSystemSigned
      ∧ a11yTierNone ≠ a11yTierSideloadedUntrusted
      ∧ a11yTierSystemSigned ≠ a11yTierSideloadedUntrusted := by
  decide

theorem surfaceClass_codes_pairwise_distinct :
    surfaceClassNormal ≠ surfaceClassPasswordAuth
      ∧ surfaceClassNormal ≠ surfaceClassFinancialConfirm
      ∧ surfaceClassNormal ≠ surfaceClassPermissionPortal
      ∧ surfaceClassPasswordAuth ≠ surfaceClassFinancialConfirm
      ∧ surfaceClassPasswordAuth ≠ surfaceClassPermissionPortal
      ∧ surfaceClassFinancialConfirm ≠ surfaceClassPermissionPortal := by
  decide

theorem validCapBool_iff_validCap (cap : AccessibilityCap) :
    validCapBool cap = true ↔ validCap cap := by
  unfold validCapBool validCap
  cases cap with
  | mk appId ep tier rn rm icn ics =>
    cases tier <;> cases rm <;> cases ics <;> simp [Nat.pos_iff_ne_zero]

theorem emptyCapRegistry_inv : capRegistryInv emptyCapRegistry := by
  refine ⟨by decide, ?_⟩
  intro c hc
  cases hc

theorem mintAccessibilityCap_preserves_inv
    (reg : CapRegistry) (id : AppIdentity)
    (hinv : capRegistryInv reg) :
    capRegistryInv (mintAccessibilityCap reg id).1 := by
  unfold mintAccessibilityCap
  by_cases hc : (id.appId != 0 && id.tier == A11yTier.systemSigned && attestationValid id.attestation) = true
  · simp only [hc, ↓reduceIte]
    rcases hinv with ⟨hne, hmem⟩
    have hneZero : id.appId ≠ 0 := by
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      exact hc.1.1
    refine ⟨Nat.le_succ_of_le hne, ?_⟩
    intro c hcMem
    simp only [List.mem_cons] at hcMem
    rcases hcMem with rfl | hcOld
    · exact ⟨⟨hneZero, hne, rfl, rfl, rfl⟩, Nat.lt_succ_self reg.nextEpoch⟩
    · have hcIn : c ∈ reg.entries := (List.mem_filter.mp hcOld).1
      exact ⟨(hmem c hcIn).1, Nat.lt_trans (hmem c hcIn).2 (Nat.lt_succ_self reg.nextEpoch)⟩
  · simp [hc, hinv]

theorem revokeAppCap_preserves_inv
    (reg : CapRegistry) (appId : Nat)
    (hinv : capRegistryInv reg) :
    capRegistryInv (revokeAppCap reg appId) := by
  unfold revokeAppCap
  rcases hinv with ⟨hne, hmem⟩
  refine ⟨Nat.le_succ_of_le hne, ?_⟩
  intro c hc
  have hcIn : c ∈ reg.entries := (List.mem_filter.mp hc).1
  exact ⟨(hmem c hcIn).1, Nat.lt_trans (hmem c hcIn).2 (Nat.lt_succ_self reg.nextEpoch)⟩

theorem sideloaded_never_mints_a11y_cap
    (reg : CapRegistry) (appId : Nat) (att : PlatformAttestation) :
    (mintAccessibilityCap reg {
      appId := appId
      tier := A11yTier.sideloadedUntrusted
      attestation := att
    }).2 = Option.none := by
  simp [mintAccessibilityCap]

theorem none_tier_never_mints_a11y_cap
    (reg : CapRegistry) (appId : Nat) (att : PlatformAttestation) :
    (mintAccessibilityCap reg {
      appId := appId
      tier := A11yTier.none
      attestation := att
    }).2 = Option.none := by
  simp [mintAccessibilityCap]

theorem zero_appid_never_mints_a11y_cap
    (reg : CapRegistry) (tier : A11yTier) (att : PlatformAttestation) :
    (mintAccessibilityCap reg {
      appId := 0
      tier := tier
      attestation := att
    }).2 = Option.none := by
  unfold mintAccessibilityCap
  simp

theorem unsigned_system_never_mints_a11y_cap
    (reg : CapRegistry) (appId sigHash : Nat) (hwConfirm : Bool) :
    (mintAccessibilityCap reg {
      appId := appId
      tier := A11yTier.systemSigned
      attestation := { signatureHash := sigHash, verifiedByBootKey := false, isHardwareConfirmed := hwConfirm }
    }).2 = Option.none := by
  unfold mintAccessibilityCap attestationValid
  simp

theorem zero_sighash_never_mints_a11y_cap
    (reg : CapRegistry) (appId : Nat) (bootKey hwConfirm : Bool) :
    (mintAccessibilityCap reg {
      appId := appId
      tier := A11yTier.systemSigned
      attestation := { signatureHash := 0, verifiedByBootKey := bootKey, isHardwareConfirmed := hwConfirm }
    }).2 = Option.none := by
  unfold mintAccessibilityCap attestationValid
  simp

theorem unconfirmed_system_never_mints_a11y_cap
    (reg : CapRegistry) (appId sigHash : Nat) (bootKey : Bool) :
    (mintAccessibilityCap reg {
      appId := appId
      tier := A11yTier.systemSigned
      attestation := { signatureHash := sigHash, verifiedByBootKey := bootKey, isHardwareConfirmed := false }
    }).2 = Option.none := by
  unfold mintAccessibilityCap attestationValid
  simp

theorem minted_cap_satisfies_validCap
    (reg : CapRegistry) (id : AppIdentity) (cap : AccessibilityCap)
    (hinv : capRegistryInv reg)
    (h : (mintAccessibilityCap reg id).2 = some cap) :
    validCap cap ∧ cap.holderAppId = id.appId ∧ cap.epoch = reg.nextEpoch := by
  unfold mintAccessibilityCap at h
  by_cases hc : (id.appId != 0 && id.tier == A11yTier.systemSigned && attestationValid id.attestation) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    exact ⟨⟨hc.1.1, hinv.1, rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp [hc] at h

theorem isCapLive_false_after_revoke
    (reg : CapRegistry) (appId callerAppId : Nat) (cap : AccessibilityCap)
    (heq : cap.holderAppId = appId) :
    isCapLive (revokeAppCap reg appId) callerAppId cap = false := by
  unfold isCapLive revokeAppCap
  have hnone : ((reg.entries.filter (fun c => c.holderAppId != appId)).any (fun e => e == cap)) = false := by
    rw [List.any_eq_false]
    intro e he
    have hne : e.holderAppId ≠ appId := by
      have hp := (List.mem_filter.mp he).2
      exact bne_iff_ne.mp hp
    cases hbeq : (e == cap) with
    | false => simp
    | true =>
      have : e = cap := eq_of_beq hbeq
      subst this
      exact False.elim (hne heq)
  simp [hnone]

theorem revoke_clears_forged_sensitive_flag
    (reg : CapRegistry) (appId callerAppId : Nat) (cap : AccessibilityCap)
    (hforged : cap.canInjectSensitiveClick = true) :
    isCapLive (revokeOnTierTransition reg appId A11yTier.systemSigned
      { signatureHash := 123, verifiedByBootKey := true, isHardwareConfirmed := true }) callerAppId cap = false := by
  unfold isCapLive validCapBool
  simp [hforged]

theorem wrong_caller_cannot_use_cap
    (reg : CapRegistry) (callerAppId : Nat) (cap : AccessibilityCap)
    (hdiff : cap.holderAppId ≠ callerAppId) :
    isCapLive reg callerAppId cap = false := by
  unfold isCapLive
  have hb : (cap.holderAppId == callerAppId) = false := by
    cases h : (cap.holderAppId == callerAppId) with
    | false => rfl
    | true => exact False.elim (hdiff (eq_of_beq h))
  simp [hb]

theorem forged_cap_not_in_empty_registry_is_denied
    (tree : A11yTree) (callerAppId nodeId : Nat) (cap : AccessibilityCap) :
    readA11yNode emptyCapRegistry tree callerAppId (some cap) nodeId = .denied := by
  simp [readA11yNode, isCapLive, emptyCapRegistry]

theorem read_after_revoke_always_denied
    (reg : CapRegistry) (tree : A11yTree) (callerAppId nodeId : Nat) (cap : AccessibilityCap) :
    readA11yNode (revokeAppCap reg cap.holderAppId) tree callerAppId (some cap) nodeId = .denied := by
  simp [readA11yNode, isCapLive_false_after_revoke reg cap.holderAppId callerAppId cap rfl]

theorem click_after_revoke_always_denied
    (reg : CapRegistry) (tree : A11yTree) (callerAppId : Nat) (cap : AccessibilityCap) (req : ClickRequest) :
    dispatchSyntheticClick (revokeAppCap reg cap.holderAppId) tree callerAppId (some cap) req
      = .deniedUntrustedOrInactiveCap := by
  simp [dispatchSyntheticClick, isCapLive_false_after_revoke reg cap.holderAppId callerAppId cap rfl]

theorem sensitive_surface_read_never_leaks_content
    (reg : CapRegistry) (tree : A11yTree) (callerAppId nodeId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree nodeId = some node)
    (hsens : isSensitiveSurface node.surface = true ∨ node.isPasswordField = true) :
    readA11yNode reg tree callerAppId cap nodeId = .denied
      ∨ readA11yNode reg tree callerAppId cap nodeId = .redactedToken node.nodeId node.surface.toCode := by
  cases cap with
  | none => exact Or.inl rfl
  | some c =>
    unfold readA11yNode
    by_cases hlive : isCapLive reg callerAppId c = false
    · left; simp [hlive]
    · have hliveT : isCapLive reg callerAppId c = true := by
        cases h : isCapLive reg callerAppId c <;> simp [h] at hlive ⊢
      simp only [hliveT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlookup]
      by_cases hobs : node.isObscured = true
      · left; simp [hobs]
      · simp only [hobs, ↓reduceIte, hsens]
        by_cases hm : c.canReadRedactedMeta = true
        · right; simp [hm]
        · left; simp [hm]

theorem financial_confirm_always_redacted_or_denied
    (reg : CapRegistry) (tree : A11yTree) (callerAppId nodeId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree nodeId = some node)
    (hsurf : node.surface = SurfaceClass.financialConfirm) :
    readA11yNode reg tree callerAppId cap nodeId = .denied
      ∨ readA11yNode reg tree callerAppId cap nodeId = .redactedToken node.nodeId surfaceClassFinancialConfirm := by
  have h := sensitive_surface_read_never_leaks_content reg tree callerAppId nodeId cap node hlookup
    (Or.inl (by simp [hsurf, isSensitiveSurface]))
  simpa [hsurf, SurfaceClass.toCode] using h

theorem permission_portal_always_redacted_or_denied
    (reg : CapRegistry) (tree : A11yTree) (callerAppId nodeId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree nodeId = some node)
    (hsurf : node.surface = SurfaceClass.permissionPortal) :
    readA11yNode reg tree callerAppId cap nodeId = .denied
      ∨ readA11yNode reg tree callerAppId cap nodeId = .redactedToken node.nodeId surfaceClassPermissionPortal := by
  have h := sensitive_surface_read_never_leaks_content reg tree callerAppId nodeId cap node hlookup
    (Or.inl (by simp [hsurf, isSensitiveSurface]))
  simpa [hsurf, SurfaceClass.toCode] using h

theorem password_auth_always_redacted_or_denied
    (reg : CapRegistry) (tree : A11yTree) (callerAppId nodeId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree nodeId = some node)
    (hsurf : node.surface = SurfaceClass.passwordAuth) :
    readA11yNode reg tree callerAppId cap nodeId = .denied
      ∨ readA11yNode reg tree callerAppId cap nodeId = .redactedToken node.nodeId surfaceClassPasswordAuth := by
  have h := sensitive_surface_read_never_leaks_content reg tree callerAppId nodeId cap node hlookup
    (Or.inl (by simp [hsurf, isSensitiveSurface]))
  simpa [hsurf, SurfaceClass.toCode] using h

theorem obscured_node_read_always_denied
    (reg : CapRegistry) (tree : A11yTree) (callerAppId nodeId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree nodeId = some node)
    (hobs : node.isObscured = true) :
    readA11yNode reg tree callerAppId cap nodeId = .denied := by
  cases cap with
  | none => rfl
  | some c =>
    unfold readA11yNode
    by_cases hlive : isCapLive reg callerAppId c = false
    · simp [hlive]
    · simp [hlookup, hobs]

theorem allowed_click_implies_live_normal_nonpassword_unobscured
    (reg : CapRegistry) (tree : A11yTree) (callerAppId : Nat)
    (cap : Option AccessibilityCap) (req : ClickRequest)
    (h : dispatchSyntheticClick reg tree callerAppId cap req = .allowed) :
    ∃ c node,
      cap = some c
      ∧ isCapLive reg callerAppId c = true
      ∧ validCap c
      ∧ c.holderAppId = callerAppId
      ∧ lookupA11yNode tree req.targetNodeId = some node
      ∧ node.surface = SurfaceClass.normal
      ∧ node.isPasswordField = false
      ∧ node.isObscured = false
      ∧ c.canInjectNormalClick = true
      ∧ c.canInjectSensitiveClick = false := by
  cases cap with
  | none => simp [dispatchSyntheticClick] at h
  | some c =>
    unfold dispatchSyntheticClick at h
    by_cases hlive : isCapLive reg callerAppId c = false
    · simp [hlive] at h
    · have hliveT : isCapLive reg callerAppId c = true := by
        cases hc : isCapLive reg callerAppId c <;> simp [hc] at hlive ⊢
      simp only [hliveT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hlk : lookupA11yNode tree req.targetNodeId with
      | none => simp [hlk] at h
      | some node =>
        simp only [hlk] at h
        by_cases hobs : node.isObscured = true
        · simp [hobs] at h
        · have hobsF : node.isObscured = false := by
            cases hb : node.isObscured <;> simp [hb] at hobs ⊢
          simp only [hobsF, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hsens : isSensitiveSurface node.surface = true
          · simp [hsens] at h
          · have hnorm : node.surface = SurfaceClass.normal := by
              cases hs : node.surface <;> simp [hs, isSensitiveSurface] at hsens ⊢
            simp only [hsens, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hpwd : node.isPasswordField = true
            · simp [hpwd] at h
            · have hpwdF : node.isPasswordField = false := by
                cases hp : node.isPasswordField <;> simp [hp] at hpwd ⊢
              simp only [hpwdF, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hflag : c.canInjectNormalClick = true ∧ c.canInjectSensitiveClick = false
              · have hvc : validCap c := by
                  unfold isCapLive at hliveT
                  simp only [Bool.and_eq_true] at hliveT
                  exact (validCapBool_iff_validCap c).mp hliveT.1.1
                have hholder : c.holderAppId = callerAppId := by
                  unfold isCapLive at hliveT
                  simp only [Bool.and_eq_true] at hliveT
                  exact eq_of_beq hliveT.1.2
                exact ⟨c, node, rfl, hliveT, hvc, hholder, rfl, hnorm, hpwdF, hobsF, hflag.1, hflag.2⟩
              · simp [hflag] at h

theorem password_field_in_normal_surface_blocks_click
    (reg : CapRegistry) (tree : A11yTree) (callerAppId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree node.nodeId = some node)
    (hpwd : node.isPasswordField = true) :
    dispatchSyntheticClick reg tree callerAppId cap { targetNodeId := node.nodeId } ≠ .allowed := by
  intro h
  rcases allowed_click_implies_live_normal_nonpassword_unobscured reg tree callerAppId cap { targetNodeId := node.nodeId } h with
    ⟨_, n, _, _, _, _, hlk, _, hpf, _, _, _⟩
  rw [hlookup] at hlk
  cases hlk
  simp [hpwd] at hpf

theorem financial_confirm_blocks_synthetic_click
    (reg : CapRegistry) (tree : A11yTree) (callerAppId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree node.nodeId = some node)
    (hsurf : node.surface = SurfaceClass.financialConfirm) :
    dispatchSyntheticClick reg tree callerAppId cap { targetNodeId := node.nodeId } ≠ .allowed := by
  intro h
  rcases allowed_click_implies_live_normal_nonpassword_unobscured reg tree callerAppId cap { targetNodeId := node.nodeId } h with
    ⟨_, n, _, _, _, _, hlk, hnorm, _, _, _, _⟩
  rw [hlookup] at hlk
  cases hlk
  simp [hsurf] at hnorm

theorem permission_portal_blocks_synthetic_click
    (reg : CapRegistry) (tree : A11yTree) (callerAppId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree node.nodeId = some node)
    (hsurf : node.surface = SurfaceClass.permissionPortal) :
    dispatchSyntheticClick reg tree callerAppId cap { targetNodeId := node.nodeId } ≠ .allowed := by
  intro h
  rcases allowed_click_implies_live_normal_nonpassword_unobscured reg tree callerAppId cap { targetNodeId := node.nodeId } h with
    ⟨_, n, _, _, _, _, hlk, hnorm, _, _, _, _⟩
  rw [hlookup] at hlk
  cases hlk
  simp [hsurf] at hnorm

theorem obscured_node_blocks_synthetic_click
    (reg : CapRegistry) (tree : A11yTree) (callerAppId : Nat)
    (cap : Option AccessibilityCap) (node : A11yNode)
    (hlookup : lookupA11yNode tree node.nodeId = some node)
    (hobs : node.isObscured = true) :
    dispatchSyntheticClick reg tree callerAppId cap { targetNodeId := node.nodeId } ≠ .allowed := by
  intro h
  rcases allowed_click_implies_live_normal_nonpassword_unobscured reg tree callerAppId cap { targetNodeId := node.nodeId } h with
    ⟨_, n, _, _, _, _, hlk, _, _, hobsF, _, _⟩
  rw [hlookup] at hlk
  cases hlk
  simp [hobs] at hobsF

theorem audit_mint_trojan_increments_trojan_counter
    (st : A11yAuditState) (reg : CapRegistry) (appId : Nat) (att : PlatformAttestation) :
    let res := recordMintAttempt st reg { appId := appId, tier := A11yTier.sideloadedUntrusted, attestation := att }
    res.1.mintedCaps = st.mintedCaps
      ∧ res.1.deniedTrojanMints = st.deniedTrojanMints + 1
      ∧ res.2.2 = Option.none := by
  have hne : (A11yTier.sideloadedUntrusted != A11yTier.systemSigned) = true := by decide
  simp [recordMintAttempt, sideloaded_never_mints_a11y_cap, hne]

theorem audit_mint_unconsented_increments_unconsented_not_trojan
    (st : A11yAuditState) (reg : CapRegistry) (appId sigHash : Nat) (hsig : sigHash ≠ 0) :
    let res := recordMintAttempt st reg {
      appId := appId
      tier := A11yTier.systemSigned
      attestation := { signatureHash := sigHash, verifiedByBootKey := true, isHardwareConfirmed := false }
    }
    res.1.deniedTrojanMints = st.deniedTrojanMints
      ∧ res.1.deniedUnconsentedMints = st.deniedUnconsentedMints + 1 := by
  simp [recordMintAttempt, mintAccessibilityCap, attestationValid, hsig]

theorem audit_denied_read_increments_denied_counter
    (st : A11yAuditState) (tree : A11yTree) (callerAppId nodeId : Nat) (cap : Option AccessibilityCap) :
    (recordReadAttempt st emptyCapRegistry tree callerAppId cap nodeId).1.deniedAuthReads
      = st.deniedAuthReads + 1 := by
  cases cap with
  | none => rfl
  | some c => simp [recordReadAttempt, readA11yNode, isCapLive, emptyCapRegistry]

theorem clampHapticAmpQ16_bounds (rawAmp : Int) :
    0 ≤ clampHapticAmpQ16 rawAmp ∧ clampHapticAmpQ16 rawAmp ≤ hapticMaxAmpQ16 := by
  unfold clampHapticAmpQ16 hapticMaxAmpQ16
  by_cases hneg : rawAmp < 0
  · simp [hneg]
  · by_cases hhi : rawAmp > 65536
    · simp [hneg, hhi]
    · simp [hneg, hhi]
      omega

theorem clampHapticAmpQ16_idempotent (rawAmp : Int) :
    clampHapticAmpQ16 (clampHapticAmpQ16 rawAmp) = clampHapticAmpQ16 rawAmp := by
  have hb := clampHapticAmpQ16_bounds rawAmp
  unfold clampHapticAmpQ16
  omega

theorem safeHapticCommand_is_safe
    (rawAmp : Int) (rawBurstMs tempMc : Nat) (sensorHealthy inCutoff : Bool) :
    isSafeHapticCommand (safeHapticCommand rawAmp rawBurstMs tempMc sensorHealthy inCutoff)
      tempMc sensorHealthy inCutoff := by
  unfold isSafeHapticCommand safeHapticCommand
  by_cases hcut : isThermalCutoffActive tempMc sensorHealthy inCutoff = true
      ∨ rawBurstMs = 0
      ∨ rawBurstMs > hapticMaxBurstMs
      ∨ clampHapticAmpQ16 rawAmp = 0
  · simp only [hcut, ↓reduceIte]
    exact ⟨by omega, by decide, by decide, fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
  · simp only [hcut, ↓reduceIte]
    have hnotTherm : ¬(isThermalCutoffActive tempMc sensorHealthy inCutoff = true) :=
      fun ht => hcut (Or.inl ht)
    have hleBurst : rawBurstMs ≤ hapticMaxBurstMs := by
      have : ¬(rawBurstMs > hapticMaxBurstMs) := fun hb => hcut (Or.inr (Or.inr (Or.inl hb)))
      omega
    have hampNe : clampHapticAmpQ16 rawAmp ≠ 0 :=
      fun ha => hcut (Or.inr (Or.inr (Or.inr ha)))
    exact ⟨(clampHapticAmpQ16_bounds rawAmp).1,
           (clampHapticAmpQ16_bounds rawAmp).2,
           hleBurst,
           fun ha => absurd ha hampNe,
           fun ht => absurd ht hnotTherm⟩

theorem negative_amp_forces_zero_burst
    (rawAmp : Int) (rawBurstMs tempMc : Nat) (sensorHealthy inCutoff : Bool)
    (hneg : rawAmp ≤ 0) :
    safeHapticCommand rawAmp rawBurstMs tempMc sensorHealthy inCutoff = { ampQ16 := 0, burstMs := 0 } := by
  have hcl : clampHapticAmpQ16 rawAmp = 0 := by
    unfold clampHapticAmpQ16
    by_cases hlt : rawAmp < 0
    · simp [hlt]
    · have hzero : rawAmp = 0 := by omega
      simp [hzero, hapticMaxAmpQ16]
  unfold safeHapticCommand
  simp [hcl]

theorem burst_over_max_cuts_off
    (rawAmp : Int) (rawBurstMs tempMc : Nat) (sensorHealthy inCutoff : Bool)
    (hhi : rawBurstMs > hapticMaxBurstMs) :
    safeHapticCommand rawAmp rawBurstMs tempMc sensorHealthy inCutoff = { ampQ16 := 0, burstMs := 0 } := by
  unfold safeHapticCommand
  simp [hhi]

theorem zero_temp_sensor_fault_cuts_off
    (rawAmp : Int) (rawBurstMs : Nat) (sensorHealthy inCutoff : Bool) :
    safeHapticCommand rawAmp rawBurstMs 0 sensorHealthy inCutoff = { ampQ16 := 0, burstMs := 0 } := by
  unfold safeHapticCommand isThermalCutoffActive
  simp

theorem unhealthy_sensor_cuts_off
    (rawAmp : Int) (rawBurstMs tempMc : Nat) (inCutoff : Bool) :
    safeHapticCommand rawAmp rawBurstMs tempMc false inCutoff = { ampQ16 := 0, burstMs := 0 } := by
  unfold safeHapticCommand isThermalCutoffActive
  simp

theorem thermal_cutoff_at_50c_cuts_off
    (rawAmp : Int) (rawBurstMs tempMc : Nat) (sensorHealthy inCutoff : Bool)
    (hhot : tempMc ≥ hapticThermalCutoffMc) :
    safeHapticCommand rawAmp rawBurstMs tempMc sensorHealthy inCutoff = { ampQ16 := 0, burstMs := 0 } := by
  unfold safeHapticCommand isThermalCutoffActive
  simp [hhot]

theorem thermal_hysteresis_holds_cutoff_until_cooled
    (rawAmp : Int) (rawBurstMs : Nat) :
    safeHapticCommand rawAmp rawBurstMs 49000 true true = { ampQ16 := 0, burstMs := 0 } := by
  unfold safeHapticCommand isThermalCutoffActive hapticThermalCutoffMc hapticThermalHysteresisMc
  simp

theorem stepHapticDetent_always_safe
    (st : HapticDetentState) (progressPermille : Nat)
    (requestedAmpQ16 : Int) (requestedBurstMs tempMc : Nat)
    (sensorHealthy : Bool) (nowMs : Nat) :
    isSafeHapticCommand
      (stepHapticDetent st progressPermille requestedAmpQ16 requestedBurstMs tempMc sensorHealthy nowMs).2
      tempMc sensorHealthy st.thermalInCutoff := by
  unfold stepHapticDetent
  by_cases hoob : progressPermille > hapticPermilleScale
  · simp [hoob, isSafeHapticCommand, hapticMaxAmpQ16, hapticMaxBurstMs]
  · simp only [hoob, ↓reduceIte]
    by_cases hfire : st.armed = true ∧ progressPermille >= hapticDetentThresholdPermille
    · simp only [hfire]
      by_cases hcd : (st.hasPulsed && (nowMs < st.lastPulseEndMs + hapticMinCooldownMs)) = true
      · simp [hcd, isSafeHapticCommand, hapticMaxAmpQ16, hapticMaxBurstMs]
      · simp only [hcd]
        by_cases hact : isActivePulse (safeHapticCommand requestedAmpQ16 requestedBurstMs tempMc sensorHealthy st.thermalInCutoff) = true
        · simp [hact]
          exact safeHapticCommand_is_safe requestedAmpQ16 requestedBurstMs tempMc sensorHealthy st.thermalInCutoff
        · simp [hact, isSafeHapticCommand, hapticMaxAmpQ16, hapticMaxBurstMs]
    · simp only [hfire]
      by_cases hrearm : st.armed = false ∧ progressPermille <= hapticDetentRearmPermille
      · simp [hrearm, isSafeHapticCommand, hapticMaxAmpQ16, hapticMaxBurstMs]
      · simp [hrearm, isSafeHapticCommand, hapticMaxAmpQ16, hapticMaxBurstMs]

theorem stepHapticDetent_rejects_out_of_range_permille
    (st : HapticDetentState) (progressPermille : Nat)
    (requestedAmpQ16 : Int) (requestedBurstMs tempMc : Nat)
    (sensorHealthy : Bool) (nowMs : Nat)
    (hoob : progressPermille > hapticPermilleScale) :
    let res := stepHapticDetent st progressPermille requestedAmpQ16 requestedBurstMs tempMc sensorHealthy nowMs
    res.1.lastProgressPermille = st.lastProgressPermille
      ∧ res.1.pulseCount = st.pulseCount
      ∧ res.2 = { ampQ16 := 0, burstMs := 0 } := by
  unfold stepHapticDetent
  simp [hoob]

theorem stepHapticDetent_thermal_suppression_preserves_armed
    (st : HapticDetentState) (progressPermille : Nat)
    (requestedAmpQ16 : Int) (requestedBurstMs tempMc : Nat)
    (sensorHealthy : Bool) (nowMs : Nat)
    (harmed : st.armed = true)
    (hhot : tempMc ≥ hapticThermalCutoffMc) :
    let res := stepHapticDetent st progressPermille requestedAmpQ16 requestedBurstMs tempMc sensorHealthy nowMs
    res.1.armed = true
      ∧ res.1.pulseCount = st.pulseCount
      ∧ res.2 = { ampQ16 := 0, burstMs := 0 } := by
  unfold stepHapticDetent
  by_cases hoob : progressPermille > hapticPermilleScale
  · simp [hoob, harmed]
  · simp only [hoob, ↓reduceIte]
    by_cases hge : progressPermille >= hapticDetentThresholdPermille
    · simp only [harmed, hge, and_self, ↓reduceIte]
      by_cases hcd : (st.hasPulsed && (nowMs < st.lastPulseEndMs + hapticMinCooldownMs)) = true
      · simp [hcd]
      · simp [hcd, thermal_cutoff_at_50c_cuts_off _ _ _ _ _ hhot, isActivePulse]
    · simp [harmed, hge]

theorem stepHapticDetent_cooldown_suppresses_oscillation
    (st : HapticDetentState) (progressPermille : Nat)
    (requestedAmpQ16 : Int) (requestedBurstMs tempMc : Nat)
    (sensorHealthy : Bool) (nowMs : Nat)
    (hpulsed : st.hasPulsed = true)
    (hcool : nowMs < st.lastPulseEndMs + hapticMinCooldownMs) :
    (stepHapticDetent st progressPermille requestedAmpQ16 requestedBurstMs tempMc sensorHealthy nowMs).2
      = { ampQ16 := 0, burstMs := 0 } := by
  unfold stepHapticDetent
  by_cases hoob : progressPermille > hapticPermilleScale
  · simp [hoob]
  · simp only [hoob, ↓reduceIte]
    by_cases hfire : st.armed = true ∧ progressPermille >= hapticDetentThresholdPermille
    · simp [hfire, hpulsed, hcool]
    · by_cases hrearm : st.armed = false ∧ progressPermille <= hapticDetentRearmPermille
      · simp [hrearm]
      · simp [hfire, hrearm]

theorem stepHapticDetent_at_threshold_armed_active_disarms_and_fires
    (st : HapticDetentState) (progressPermille : Nat)
    (requestedAmpQ16 : Int) (requestedBurstMs tempMc : Nat)
    (sensorHealthy : Bool) (nowMs : Nat)
    (harmed : st.armed = true)
    (hbound : progressPermille ≤ hapticPermilleScale)
    (hge : progressPermille ≥ hapticDetentThresholdPermille)
    (hnoCool : (st.hasPulsed && (nowMs < st.lastPulseEndMs + hapticMinCooldownMs)) = false)
    (hact : isActivePulse (safeHapticCommand requestedAmpQ16 requestedBurstMs tempMc sensorHealthy st.thermalInCutoff) = true) :
    let res := stepHapticDetent st progressPermille requestedAmpQ16 requestedBurstMs tempMc sensorHealthy nowMs
    res.1.armed = false
      ∧ res.1.pulseCount = st.pulseCount + 1
      ∧ res.2 = safeHapticCommand requestedAmpQ16 requestedBurstMs tempMc sensorHealthy st.thermalInCutoff := by
  unfold stepHapticDetent
  have hnotOob : ¬(progressPermille > hapticPermilleScale) := by omega
  simp [hnotOob, harmed, hge, hnoCool, hact]

def sampleGoodAttestation : PlatformAttestation :=
  { signatureHash := 12345, verifiedByBootKey := true, isHardwareConfirmed := true }

def sampleTree : A11yTree :=
  { nodes := [
      { nodeId := 1, surface := .normal, textHash := 101, isPasswordField := false, isObscured := false },
      { nodeId := 2, surface := .passwordAuth, textHash := 202, isPasswordField := true, isObscured := false },
      { nodeId := 3, surface := .financialConfirm, textHash := 303, isPasswordField := false, isObscured := false },
      { nodeId := 4, surface := .permissionPortal, textHash := 404, isPasswordField := false, isObscured := false },
      { nodeId := 5, surface := .normal, textHash := 505, isPasswordField := true, isObscured := false },
      { nodeId := 6, surface := .normal, textHash := 606, isPasswordField := false, isObscured := true }
    ] }

theorem witness_flubot_sideloaded_mint_denied :
    (mintAccessibilityCap emptyCapRegistry {
      appId := 9001
      tier := A11yTier.sideloadedUntrusted
      attestation := sampleGoodAttestation
    }).2 = Option.none := by
  decide

theorem witness_financial_and_permission_redacted :
    let (reg, cap) := mintAccessibilityCap emptyCapRegistry {
      appId := 10, tier := .systemSigned, attestation := sampleGoodAttestation
    }
    readA11yNode reg sampleTree 10 cap 3 = .redactedToken 3 surfaceClassFinancialConfirm
      ∧ readA11yNode reg sampleTree 10 cap 4 = .redactedToken 4 surfaceClassPermissionPortal := by
  decide

theorem witness_normal_read_and_click_pass :
    let (reg, cap) := mintAccessibilityCap emptyCapRegistry {
      appId := 10, tier := .systemSigned, attestation := sampleGoodAttestation
    }
    readA11yNode reg sampleTree 10 cap 1 = .fullContent 1 101
      ∧ dispatchSyntheticClick reg sampleTree 10 cap { targetNodeId := 1 } = .allowed := by
  decide

theorem witness_password_in_normal_surface_click_denied :
    let (reg, cap) := mintAccessibilityCap emptyCapRegistry {
      appId := 10, tier := .systemSigned, attestation := sampleGoodAttestation
    }
    dispatchSyntheticClick reg sampleTree 10 cap { targetNodeId := 5 } = .deniedPasswordField := by
  decide

theorem witness_obscured_node_read_and_click_denied :
    let (reg, cap) := mintAccessibilityCap emptyCapRegistry {
      appId := 10, tier := .systemSigned, attestation := sampleGoodAttestation
    }
    readA11yNode reg sampleTree 10 cap 6 = .denied
      ∧ dispatchSyntheticClick reg sampleTree 10 cap { targetNodeId := 6 } = .deniedObscured := by
  decide

theorem witness_haptic_50c_and_burst_overdrive_cutoff :
    safeHapticCommand 65536 120 50000 true false = { ampQ16 := 0, burstMs := 0 }
      ∧ safeHapticCommand 65536 121 30000 true false = { ampQ16 := 0, burstMs := 0 }
      ∧ safeHapticCommand (-50000) 120 30000 true false = { ampQ16 := 0, burstMs := 0 }
      ∧ safeHapticCommand 65536 40 0 true false = { ampQ16 := 0, burstMs := 0 } := by
  decide

theorem witness_haptic_cooldown_blocks_rapid_oscillation :
    (runHapticDetentTrace initialDetentState
      [(350, 0), (200, 10), (350, 20), (200, 30), (350, 40)]
      32768 40 35000 true).pulseCount = 1 := by
  decide

theorem witness_haptic_release_and_cooldown_fires_twice :
    (runHapticDetentTrace initialDetentState
      [(350, 0), (200, 100), (350, 300)]
      32768 40 35000 true).pulseCount = 2 := by
  decide

def hapticThermalCutoffMc32 : BitVec 32 := BitVec.ofNat 32 50000
def hapticThermalClearMc32 : BitVec 32 := BitVec.ofNat 32 48000
def hapticMaxBurstMs32 : BitVec 32 := BitVec.ofNat 32 120
def hapticMinCooldownMs64 : BitVec 64 := BitVec.ofNat 64 200

def hapticThermalTripped32 (tempMc : BitVec 32) : Bool :=
  tempMc == BitVec.ofNat 32 0 || tempMc ≥ hapticThermalCutoffMc32

def hapticThermalTrippedWithHysteresis32 (currentlyTripped : Bool) (tempMc : BitVec 32) : Bool :=
  if tempMc == BitVec.ofNat 32 0 || tempMc ≥ hapticThermalCutoffMc32 then
    true
  else if currentlyTripped && tempMc > hapticThermalClearMc32 then
    true
  else
    false

def cooldownSatisfied64 (hasPulsed : Bool) (lastPulseEndMs nowMs : BitVec 64) : Bool :=
  if !hasPulsed then
    true
  else if nowMs < lastPulseEndMs then
    false
  else
    (nowMs - lastPulseEndMs) ≥ hapticMinCooldownMs64

theorem hapticThermalTrippedWithHysteresis32_zero_sensor_always_trips
    (cur : Bool) :
    hapticThermalTrippedWithHysteresis32 cur (BitVec.ofNat 32 0) = true := by
  simp [hapticThermalTrippedWithHysteresis32]

theorem hapticThermalTrippedWithHysteresis32_latches_above_clear
    (tempMc : BitVec 32)
    (hAbove : tempMc > hapticThermalClearMc32) :
    hapticThermalTrippedWithHysteresis32 true tempMc = true := by
  unfold hapticThermalTrippedWithHysteresis32
  split
  · rfl
  · simp [hAbove]

theorem cooldownSatisfied64_blocks_clock_regression
    (lastEnd nowMs : BitVec 64)
    (hRegress : nowMs < lastEnd) :
    cooldownSatisfied64 true lastEnd nowMs = false := by
  simp [cooldownSatisfied64, hRegress]

theorem trackB_a11y_haptics_exploit_rejections :
    hapticThermalTrippedWithHysteresis32 false (BitVec.ofNat 32 0) = true ∧
      hapticThermalTrippedWithHysteresis32 false (BitVec.ofNat 32 50000) = true ∧
      hapticThermalTrippedWithHysteresis32 true (BitVec.ofNat 32 49000) = true ∧
      hapticThermalTrippedWithHysteresis32 true (BitVec.ofNat 32 48000) = false ∧
      cooldownSatisfied64 true (BitVec.ofNat 64 1000) (BitVec.ofNat 64 1199) = false ∧
      cooldownSatisfied64 true (BitVec.ofNat 64 1000) (BitVec.ofNat 64 900) = false ∧
      (let (reg, cap) := mintAccessibilityCap emptyCapRegistry { appId := 10, tier := .systemSigned, attestation := sampleGoodAttestation }
       readA11yNode reg sampleTree 10 cap 6 == .denied &&
       dispatchSyntheticClick reg sampleTree 10 cap { targetNodeId := 5 } == .deniedPasswordField &&
       dispatchSyntheticClick reg sampleTree 10 cap { targetNodeId := 6 } == .deniedObscured) = true := by
  decide

end BraceCapstone
