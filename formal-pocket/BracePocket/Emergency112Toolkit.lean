import BracePocket.Common

set_option autoImplicit false

namespace BracePocket

def dialNormalCall : Nat := 0
def dialEmergency112911 : Nat := 1
def emergencyExposedUserCaps : Nat := 0
def utf8ReplacementCp : Nat := 0xFFFD
def unicodeMaxCp : Nat := 0x10FFFF
def surrogateMinCp : Nat := 0xD800
def surrogateMaxCp : Nat := 0xDFFF
def glyphAtlasWidth : Nat := 512
def glyphAtlasHeight : Nat := 512
def maxDeclarativeNodes : Nat := 64
def minTouchTargetDp : Nat := 48

inductive DialClass where
  | normal
  | emergency
  deriving DecidableEq, Repr

def DialClass.toCode (d : DialClass) : Nat :=
  match d with
  | .normal => dialNormalCall
  | .emergency => dialEmergency112911

def isEmergencyNumber (digits : List Nat) : Bool :=
  digits == [1, 1, 2] || digits == [9, 1, 1] || digits == [9, 9, 9]

def classifyDial (digits : List Nat) : DialClass :=
  if isEmergencyNumber digits then .emergency else .normal

structure UserDataAccess where
  contactsCap : Bool
  filesCap : Bool
  keysCap : Bool
  clipboardCap : Bool
  extraCaps : Nat
  deriving DecidableEq, Repr

def UserDataAccess.exposedUserCaps (u : UserDataAccess) : Nat :=
  (if u.contactsCap then 1 else 0) +
  (if u.filesCap then 1 else 0) +
  (if u.keysCap then 1 else 0) +
  (if u.clipboardCap then 1 else 0) +
  u.extraCaps

def UserDataAccess.isSubsetOf (req allowed : UserDataAccess) : Bool :=
  (!req.contactsCap || allowed.contactsCap) &&
  (!req.filesCap || allowed.filesCap) &&
  (!req.keysCap || allowed.keysCap) &&
  (!req.clipboardCap || allowed.clipboardCap) &&
  decide (req.extraCaps ≤ allowed.extraCaps)

def zeroUserAccess : UserDataAccess :=
  { contactsCap := false
    filesCap := false
    keysCap := false
    clipboardCap := false
    extraCaps := 0 }

structure CallEntry where
  digits : List Nat
  dialClass : DialClass
  priority : Nat
  userAccess : UserDataAccess
  deriving DecidableEq, Repr

structure ModemState where
  lockState : LockState
  activeCall : Option CallEntry
  queuedNormalCalls : List CallEntry
  emergencyActive : Bool
  radioPowered : Bool
  deriving DecidableEq, Repr

def initialModemState (lockState : LockState) : ModemState :=
  { lockState := lockState
    activeCall := none
    queuedNormalCalls := []
    emergencyActive := false
    radioPowered := false }

structure DialDecision where
  allowed : Bool
  dialClass : DialClass
  preemptedNormal : Bool
  exposedUserCaps : Nat
  grantedAccess : UserDataAccess
  nextState : ModemState
  deriving DecidableEq, Repr

def hasNormalPreemptTarget (st : ModemState) : Bool :=
  match st.activeCall with
  | some c => c.dialClass == .normal || !st.queuedNormalCalls.isEmpty
  | none => !st.queuedNormalCalls.isEmpty

def hasActiveEmergencyCall (st : ModemState) : Bool :=
  match st.activeCall with
  | some c => st.emergencyActive && c.dialClass == .emergency
  | none => false

def processDial (st : ModemState) (digits : List Nat) (requestedAccess : UserDataAccess) : DialDecision :=
  if isEmergencyNumber digits then
    if hasActiveEmergencyCall st then
      let nextSt : ModemState :=
        { lockState := st.lockState
          activeCall := st.activeCall
          queuedNormalCalls := []
          emergencyActive := true
          radioPowered := true }
      { allowed := true
        dialClass := .emergency
        preemptedNormal := !st.queuedNormalCalls.isEmpty
        exposedUserCaps := emergencyExposedUserCaps
        grantedAccess := zeroUserAccess
        nextState := nextSt }
    else
      let emCall : CallEntry :=
        { digits := digits
          dialClass := .emergency
          priority := 100
          userAccess := zeroUserAccess }
      let nextSt : ModemState :=
        { lockState := st.lockState
          activeCall := some emCall
          queuedNormalCalls := []
          emergencyActive := true
          radioPowered := true }
      { allowed := true
        dialClass := .emergency
        preemptedNormal := hasNormalPreemptTarget st
        exposedUserCaps := emergencyExposedUserCaps
        grantedAccess := zeroUserAccess
        nextState := nextSt }
  else if st.lockState == .unlocked && !st.emergencyActive then
    let normalCall : CallEntry :=
      { digits := digits
        dialClass := .normal
        priority := 0
        userAccess := requestedAccess }
    let nextSt : ModemState :=
      match st.activeCall with
      | none =>
        { lockState := st.lockState
          activeCall := some normalCall
          queuedNormalCalls := st.queuedNormalCalls
          emergencyActive := false
          radioPowered := true }
      | some _ =>
        { lockState := st.lockState
          activeCall := st.activeCall
          queuedNormalCalls := st.queuedNormalCalls ++ [normalCall]
          emergencyActive := false
          radioPowered := true }
    { allowed := true
      dialClass := .normal
      preemptedNormal := false
      exposedUserCaps := requestedAccess.exposedUserCaps
      grantedAccess := requestedAccess
      nextState := nextSt }
  else
    { allowed := false
      dialClass := .normal
      preemptedNormal := false
      exposedUserCaps := 0
      grantedAccess := zeroUserAccess
      nextState := st }

def endEmergencyCall (st : ModemState) : ModemState :=
  if st.emergencyActive then
    { lockState := st.lockState
      activeCall := none
      queuedNormalCalls := []
      emergencyActive := false
      radioPowered := st.radioPowered }
  else
    st

def attemptUserCapEscalation
    (st : ModemState)
    (requested : UserDataAccess)
    (allowlist : UserDataAccess)
    (userApproved : Bool) : Bool :=
  if st.emergencyActive || st.lockState != .unlocked then
    false
  else if requested.exposedUserCaps == 0 then
    true
  else
    userApproved && requested.isSubsetOf allowlist

def modemInvariant (st : ModemState) : Prop :=
  (st.emergencyActive = true →
    ∃ c, st.activeCall = some c ∧
      c.dialClass = .emergency ∧
      c.userAccess = zeroUserAccess ∧
      c.userAccess.exposedUserCaps = emergencyExposedUserCaps ∧
      st.queuedNormalCalls = []) ∧
  (st.emergencyActive = false →
    (∀ c, st.activeCall = some c → c.dialClass = .normal) ∧
    (∀ c ∈ st.queuedNormalCalls, c.dialClass = .normal)) ∧
  (st.lockState ≠ .unlocked →
    (∀ c, st.activeCall = some c → c.dialClass = .emergency ∧ c.userAccess = zeroUserAccess) ∧
    st.queuedNormalCalls = [])

theorem dial_codes_distinct : dialNormalCall ≠ dialEmergency112911 := by
  decide

theorem emergency_numbers_recognized :
    isEmergencyNumber [1, 1, 2] = true ∧
    isEmergencyNumber [9, 1, 1] = true ∧
    isEmergencyNumber [9, 9, 9] = true := by
  decide

theorem classifyDial_emergency_code (digits : List Nat) (h : isEmergencyNumber digits = true) :
    (classifyDial digits).toCode = dialEmergency112911 := by
  simp [classifyDial, h, DialClass.toCode]

theorem classifyDial_normal_code (digits : List Nat) (h : isEmergencyNumber digits = false) :
    (classifyDial digits).toCode = dialNormalCall := by
  simp [classifyDial, h, DialClass.toCode]

theorem initialModemState_satisfies_invariant (lockState : LockState) :
    modemInvariant (initialModemState lockState) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [initialModemState] at h
  · intro _
    exact ⟨fun _ hc => by simp [initialModemState] at hc,
           fun _ hc => by simp [initialModemState] at hc⟩
  · intro _
    exact ⟨fun _ hc => by simp [initialModemState] at hc, rfl⟩

theorem emergency_dial_allowed_in_all_lock_states
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (h : isEmergencyNumber digits = true) :
    (processDial st digits req).allowed = true ∧
    (processDial st digits req).dialClass = .emergency ∧
    (processDial st digits req).nextState.emergencyActive = true ∧
    (processDial st digits req).nextState.radioPowered = true := by
  unfold processDial
  simp only [h, ↓reduceIte]
  split <;> simp

theorem emergency_dial_works_in_bfu
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (hlock : st.lockState = .bfu) (h : isEmergencyNumber digits = true) :
    (processDial st digits req).allowed = true ∧
    (processDial st digits req).exposedUserCaps = emergencyExposedUserCaps ∧
    (processDial st digits req).nextState.lockState = .bfu ∧
    (processDial st digits req).nextState.emergencyActive = true := by
  unfold processDial
  simp only [h, ↓reduceIte]
  split <;> simp [hlock]

theorem emergency_dial_works_in_screen_locked
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (hlock : st.lockState = .screenLocked) (h : isEmergencyNumber digits = true) :
    (processDial st digits req).allowed = true ∧
    (processDial st digits req).exposedUserCaps = emergencyExposedUserCaps ∧
    (processDial st digits req).nextState.lockState = .screenLocked ∧
    (processDial st digits req).nextState.emergencyActive = true := by
  unfold processDial
  simp only [h, ↓reduceIte]
  split <;> simp [hlock]

theorem emergency_dial_works_in_emergency_wiped
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (hlock : st.lockState = .emergencyWiped) (h : isEmergencyNumber digits = true) :
    (processDial st digits req).allowed = true ∧
    (processDial st digits req).exposedUserCaps = emergencyExposedUserCaps ∧
    (processDial st digits req).nextState.lockState = .emergencyWiped ∧
    (processDial st digits req).nextState.emergencyActive = true := by
  unfold processDial
  simp only [h, ↓reduceIte]
  split <;> simp [hlock]

theorem emergency_dial_preserves_existing_emergency_call
    (st : ModemState) (em : CallEntry) (digits : List Nat) (req : UserDataAccess)
    (hact : st.activeCall = some em) (hem : st.emergencyActive = true)
    (hcls : em.dialClass = .emergency) (h : isEmergencyNumber digits = true) :
    (processDial st digits req).nextState.activeCall = some em ∧
    (processDial st digits req).nextState.queuedNormalCalls = [] ∧
    (processDial st digits req).exposedUserCaps = emergencyExposedUserCaps := by
  have hhas : hasActiveEmergencyCall st = true := by
    simp [hasActiveEmergencyCall, hact, hem, hcls]
  simp [processDial, h, hhas, hact]

theorem emergency_dial_preempts_normal_active_call
    (st : ModemState) (c : CallEntry) (digits : List Nat) (req : UserDataAccess)
    (hact : st.activeCall = some c) (hnorm : c.dialClass = .normal)
    (h : isEmergencyNumber digits = true) :
    (processDial st digits req).preemptedNormal = true ∧
    (processDial st digits req).nextState.queuedNormalCalls = [] ∧
    ∃ em, (processDial st digits req).nextState.activeCall = some em ∧
      em.dialClass = .emergency ∧
      em.userAccess = zeroUserAccess := by
  have hnoem : hasActiveEmergencyCall st = false := by
    simp [hasActiveEmergencyCall, hact, hnorm]
  refine ⟨?_, ?_, ?_⟩
  · simp [processDial, h, hnoem, hasNormalPreemptTarget, hact, hnorm]
  · simp [processDial, h, hnoem]
  · refine ⟨{ digits := digits, dialClass := .emergency, priority := 100, userAccess := zeroUserAccess }, ?_⟩
    simp [processDial, h, hnoem]

theorem emergency_dial_clears_normal_queue
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (h : isEmergencyNumber digits = true) :
    (processDial st digits req).nextState.queuedNormalCalls = [] := by
  unfold processDial
  simp only [h, ↓reduceIte]
  split <;> simp

theorem emergency_dial_exposes_zero_user_caps
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (h : isEmergencyNumber digits = true) :
    (processDial st digits req).exposedUserCaps = emergencyExposedUserCaps ∧
    (processDial st digits req).grantedAccess = zeroUserAccess ∧
    (processDial st digits req).grantedAccess.exposedUserCaps = emergencyExposedUserCaps := by
  unfold processDial
  simp only [h, ↓reduceIte]
  split <;> simp [zeroUserAccess, UserDataAccess.exposedUserCaps, emergencyExposedUserCaps]

theorem emergency_dial_never_unlocks_device
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (h : isEmergencyNumber digits = true) :
    (processDial st digits req).nextState.lockState = st.lockState := by
  unfold processDial
  simp only [h, ↓reduceIte]
  split <;> simp

theorem normal_call_blocked_when_bfu
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (hlock : st.lockState = .bfu) (h : isEmergencyNumber digits = false) :
    (processDial st digits req).allowed = false ∧
    (processDial st digits req).exposedUserCaps = 0 ∧
    (processDial st digits req).nextState = st := by
  simp [processDial, h, hlock]

theorem normal_call_blocked_when_screen_locked
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (hlock : st.lockState = .screenLocked) (h : isEmergencyNumber digits = false) :
    (processDial st digits req).allowed = false ∧
    (processDial st digits req).exposedUserCaps = 0 ∧
    (processDial st digits req).nextState = st := by
  simp [processDial, h, hlock]

theorem normal_call_blocked_when_emergency_active
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (hem : st.emergencyActive = true) (h : isEmergencyNumber digits = false) :
    (processDial st digits req).allowed = false ∧
    (processDial st digits req).nextState = st := by
  simp [processDial, h, hem]

theorem processDial_preserves_modem_invariant
    (st : ModemState) (digits : List Nat) (req : UserDataAccess)
    (hinv : modemInvariant st) :
    modemInvariant (processDial st digits req).nextState := by
  unfold processDial
  by_cases hem : isEmergencyNumber digits = true
  · simp only [hem, ↓reduceIte]
    by_cases hhas : hasActiveEmergencyCall st = true
    · simp only [hhas, ↓reduceIte]
      have hactEm : st.emergencyActive = true := by
        unfold hasActiveEmergencyCall at hhas
        cases ha : st.activeCall with
        | none => simp [ha] at hhas
        | some c =>
          simp only [ha, Bool.and_eq_true] at hhas
          exact hhas.1
      rcases hinv.1 hactEm with ⟨c, hc, hcls, hacc, hexp, _⟩
      refine ⟨?_, ?_, ?_⟩
      · intro _
        exact ⟨c, hc, hcls, hacc, hexp, rfl⟩
      · intro hf; cases hf
      · intro _
        refine ⟨?_, rfl⟩
        intro c' hc'
        rw [hc] at hc'
        injection hc' with hEq
        subst hEq
        exact ⟨hcls, hacc⟩
    · simp only [hhas, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro _
        refine ⟨{ digits := digits, dialClass := .emergency, priority := 100, userAccess := zeroUserAccess }, ?_⟩
        simp [zeroUserAccess, UserDataAccess.exposedUserCaps, emergencyExposedUserCaps]
      · intro hf; cases hf
      · intro _
        refine ⟨?_, rfl⟩
        intro c' hc'
        simp only [Option.some.injEq] at hc'
        subst hc'
        exact ⟨rfl, rfl⟩
  · simp only [hem, Bool.false_eq_true, ↓reduceIte]
    by_cases hnorm : (st.lockState == .unlocked && !st.emergencyActive) = true
    · simp only [hnorm, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnorm
      rcases hnorm with ⟨hlockU, hnoEm⟩
      rcases hinv.2.1 hnoEm with ⟨hactN, hqN⟩
      cases ha : st.activeCall with
      | none =>
        simp only
        refine ⟨?_, ?_, ?_⟩
        · intro hc; cases hc
        · intro _
          refine ⟨?_, hqN⟩
          intro c hc
          simp only [Option.some.injEq] at hc
          subst hc
          rfl
        · intro hnu; exact False.elim (hnu hlockU)
      | some existing =>
        simp only
        refine ⟨?_, ?_, ?_⟩
        · intro hc; cases hc
        · intro _
          refine ⟨?_, ?_⟩
          · intro c hc
            simp only [Option.some.injEq] at hc
            subst hc
            exact hactN existing ha
          · intro c hc
            rcases List.mem_append.mp hc with hcOld | hcNew
            · exact hqN c hcOld
            · rcases List.mem_singleton.mp hcNew with rfl
              rfl
        · intro hnu; exact False.elim (hnu hlockU)
    · simp only [hnorm, Bool.false_eq_true, ↓reduceIte]
      exact hinv

theorem endEmergencyCall_preserves_lock_state (st : ModemState) :
    (endEmergencyCall st).lockState = st.lockState ∧
    (endEmergencyCall st).emergencyActive = false := by
  cases h : st.emergencyActive <;> simp [endEmergencyCall, h]

theorem endEmergencyCall_preserves_modem_invariant
    (st : ModemState) (hinv : modemInvariant st) :
    modemInvariant (endEmergencyCall st) := by
  cases h : st.emergencyActive with
  | false =>
    simp [endEmergencyCall, h, hinv]
  | true =>
    simp only [endEmergencyCall, h, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · intro hf; cases hf
    · intro _
      constructor
      · intro _ hc; cases hc
      · intro _ hc; cases hc
    · intro _
      constructor
      · intro _ hc; cases hc
      · rfl

theorem attemptUserCapEscalation_denied_when_emergency
    (st : ModemState) (req allow : UserDataAccess) (approved : Bool)
    (hem : st.emergencyActive = true) :
    attemptUserCapEscalation st req allow approved = false := by
  simp [attemptUserCapEscalation, hem]

theorem attemptUserCapEscalation_denied_when_locked
    (st : ModemState) (req allow : UserDataAccess) (approved : Bool)
    (hlock : st.lockState ≠ .unlocked) :
    attemptUserCapEscalation st req allow approved = false := by
  have hb : (st.lockState != .unlocked) = true := by
    cases h : st.lockState <;> simp_all
  simp [attemptUserCapEscalation, hb]

theorem attemptUserCapEscalation_nonzero_requires_consent_and_allowlist
    (st : ModemState) (req allow : UserDataAccess) (approved : Bool)
    (hnz : req.exposedUserCaps ≠ 0)
    (h : attemptUserCapEscalation st req allow approved = true) :
    st.emergencyActive = false ∧
    st.lockState = .unlocked ∧
    approved = true ∧
    req.isSubsetOf allow = true := by
  unfold attemptUserCapEscalation at h
  split at h
  · cases h
  · rename_i hnotbad
    have hnzb : (req.exposedUserCaps == 0) = false := beq_false_of_ne hnz
    simp only [hnzb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hem : st.emergencyActive = false := by
      cases hc : st.emergencyActive <;> simp_all
    have hlck : st.lockState = .unlocked := by
      cases hl : st.lockState <;> simp_all
    exact ⟨hem, hlck, h.1, h.2⟩

theorem attemptUserCapEscalation_no_escalation_beyond_allowlist
    (st : ModemState) (req allow : UserDataAccess) (approved : Bool)
    (hsub : req.isSubsetOf allow = false) (hnz : req.exposedUserCaps ≠ 0) :
    attemptUserCapEscalation st req allow approved = false := by
  unfold attemptUserCapEscalation
  split
  · rfl
  · have hnzb : (req.exposedUserCaps == 0) = false := beq_false_of_ne hnz
    simp [hnzb, hsub]

theorem witness_attack_unlocked_greedy_escalation_denied :
    let st := initialModemState .unlocked
    let greedy : UserDataAccess :=
      { contactsCap := true, filesCap := true, keysCap := true, clipboardCap := true, extraCaps := 9999 }
    attemptUserCapEscalation st greedy zeroUserAccess true = false ∧
    attemptUserCapEscalation st greedy greedy false = false := by
  decide

theorem witness_attack_bfu_normal_call_blocked :
    let st := initialModemState .bfu
    let req : UserDataAccess :=
      { contactsCap := true, filesCap := true, keysCap := true, clipboardCap := false, extraCaps := 0 }
    (processDial st [5, 5, 5, 1, 2, 3, 4] req).allowed = false ∧
    (processDial st [5, 5, 5, 1, 2, 3, 4] req).exposedUserCaps = 0 ∧
    (processDial st [5, 5, 5, 1, 2, 3, 4] req).nextState = st := by
  decide

theorem witness_attack_emergency_cap_exfiltration_blocked :
    let st := initialModemState .bfu
    let req : UserDataAccess :=
      { contactsCap := true, filesCap := true, keysCap := true, clipboardCap := true, extraCaps := 99 }
    let d := processDial st [1, 1, 2] req
    d.allowed = true ∧
    d.dialClass = .emergency ∧
    d.exposedUserCaps = 0 ∧
    d.grantedAccess = zeroUserAccess ∧
    d.nextState.lockState = .bfu := by
  decide

theorem witness_attack_normal_call_during_emergency_rejected :
    let emCall : CallEntry :=
      { digits := [9, 1, 1], dialClass := .emergency, priority := 100, userAccess := zeroUserAccess }
    let st : ModemState :=
      { lockState := .unlocked
        activeCall := some emCall
        queuedNormalCalls := []
        emergencyActive := true
        radioPowered := true }
    let d := processDial st [1, 8, 0, 0, 5, 5, 5] zeroUserAccess
    d.allowed = false ∧ d.nextState.activeCall = some emCall := by
  decide

theorem witness_emergency_112_preempts_queued_normal_in_bfu :
    let normCall : CallEntry :=
      { digits := [5, 5, 5, 0, 1, 0, 0], dialClass := .normal, priority := 0, userAccess := zeroUserAccess }
    let st : ModemState :=
      { lockState := .bfu
        activeCall := none
        queuedNormalCalls := [normCall]
        emergencyActive := false
        radioPowered := true }
    let d := processDial st [1, 1, 2] zeroUserAccess
    d.allowed = true ∧
    d.preemptedNormal = true ∧
    d.nextState.queuedNormalCalls = [] ∧
    d.nextState.lockState = .bfu := by
  decide

theorem witness_attack_escalation_during_emergency_denied :
    let st : ModemState :=
      { lockState := .unlocked
        activeCall := none
        queuedNormalCalls := []
        emergencyActive := true
        radioPowered := true }
    let req : UserDataAccess :=
      { contactsCap := true, filesCap := true, keysCap := true, clipboardCap := true, extraCaps := 1 }
    attemptUserCapEscalation st req req true = false := by
  decide

def isCont (b : Nat) : Bool :=
  0x80 ≤ b && b ≤ 0xBF

def isValidScalar (cp : Nat) : Bool :=
  cp ≤ unicodeMaxCp && !(surrogateMinCp ≤ cp && cp ≤ surrogateMaxCp)

def allBytesValid (bytes : List Nat) : Bool :=
  bytes.all (fun b => decide (b < 256))

structure Utf8StepResult where
  codepoint : Nat
  consumed : Nat
  valid : Bool
  deriving DecidableEq, Repr

def replacementStep : Utf8StepResult :=
  { codepoint := utf8ReplacementCp, consumed := 1, valid := false }

def decodeUtf8StepRaw (bytes : List Nat) : Option Utf8StepResult :=
  match bytes with
  | [] => none
  | [b0] =>
    if b0 ≤ 0x7F then
      some { codepoint := b0, consumed := 1, valid := true }
    else
      some replacementStep
  | [b0, b1] =>
    if b0 ≤ 0x7F then
      some { codepoint := b0, consumed := 1, valid := true }
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF && isCont b1 then
      let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
      some { codepoint := cp, consumed := 2, valid := true }
    else
      some replacementStep
  | [b0, b1, b2] =>
    if b0 ≤ 0x7F then
      some { codepoint := b0, consumed := 1, valid := true }
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF && isCont b1 then
      let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
      some { codepoint := cp, consumed := 2, valid := true }
    else if ((b0 == 0xE0 && 0xA0 ≤ b1 && b1 ≤ 0xBF) ||
             (0xE1 ≤ b0 && b0 ≤ 0xEC && isCont b1) ||
             (b0 == 0xED && 0x80 ≤ b1 && b1 ≤ 0x9F) ||
             (0xEE ≤ b0 && b0 ≤ 0xEF && isCont b1)) && isCont b2 then
      let cp := (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
      some { codepoint := cp, consumed := 3, valid := true }
    else
      some replacementStep
  | b0 :: b1 :: b2 :: b3 :: _ =>
    if b0 ≤ 0x7F then
      some { codepoint := b0, consumed := 1, valid := true }
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF && isCont b1 then
      let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
      some { codepoint := cp, consumed := 2, valid := true }
    else if ((b0 == 0xE0 && 0xA0 ≤ b1 && b1 ≤ 0xBF) ||
             (0xE1 ≤ b0 && b0 ≤ 0xEC && isCont b1) ||
             (b0 == 0xED && 0x80 ≤ b1 && b1 ≤ 0x9F) ||
             (0xEE ≤ b0 && b0 ≤ 0xEF && isCont b1)) && isCont b2 then
      let cp := (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
      some { codepoint := cp, consumed := 3, valid := true }
    else if ((b0 == 0xF0 && 0x90 ≤ b1 && b1 ≤ 0xBF) ||
             (0xF1 ≤ b0 && b0 ≤ 0xF3 && isCont b1) ||
             (b0 == 0xF4 && 0x80 ≤ b1 && b1 ≤ 0x8F)) && isCont b2 && isCont b3 then
      let cp := (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
      some { codepoint := cp, consumed := 4, valid := true }
    else
      some replacementStep

def decodeUtf8Step (bytes : List Nat) : Option Utf8StepResult :=
  match bytes with
  | [] => none
  | _ :: _ =>
    if allBytesValid bytes then
      decodeUtf8StepRaw bytes
    else
      some replacementStep

def decodeUtf8StepBytes (bytes : List UInt8) : Option Utf8StepResult :=
  decodeUtf8Step (bytes.map UInt8.toNat)

def decodeUtf8Fuel (fuel : Nat) (bytes : List Nat) : List Nat :=
  match fuel with
  | 0 => []
  | f + 1 =>
    match decodeUtf8Step bytes with
    | none => []
    | some r => r.codepoint :: decodeUtf8Fuel f (bytes.drop r.consumed)

def decodeUtf8 (bytes : List Nat) : List Nat :=
  decodeUtf8Fuel bytes.length bytes

def decodeUtf8Bytes (bytes : List UInt8) : List Nat :=
  decodeUtf8 (bytes.map UInt8.toNat)

def encodeUtf8 (cp : Nat) : Option (List Nat) :=
  if !isValidScalar cp then
    none
  else if cp ≤ 0x7F then
    some [cp]
  else if cp ≤ 0x7FF then
    some [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp ≤ 0xFFFF then
    some [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else
    some [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]

def encodeUtf8Stream : List Nat → Option (List Nat)
  | [] => some []
  | cp :: rest =>
    match encodeUtf8 cp, encodeUtf8Stream rest with
    | some bs, some rbs => some (bs ++ rbs)
    | _, _ => none

theorem replacement_cp_valid_scalar : isValidScalar utf8ReplacementCp = true := by
  decide

theorem surrogate_bounds_not_scalar (cp : Nat)
    (hlo : surrogateMinCp ≤ cp) (hhi : cp ≤ surrogateMaxCp) :
    isValidScalar cp = false := by
  simp [isValidScalar, hlo, hhi]

theorem above_unicode_max_not_scalar (cp : Nat) (h : unicodeMaxCp < cp) :
    isValidScalar cp = false := by
  have hle : ¬ cp ≤ unicodeMaxCp := Nat.not_le.mpr h
  simp [isValidScalar, hle]

private theorem isValidScalar_of_bounds (cp : Nat)
    (hmax : cp ≤ unicodeMaxCp) (hsur : cp < surrogateMinCp ∨ surrogateMaxCp < cp) :
    isValidScalar cp = true := by
  unfold isValidScalar
  have h1 : decide (cp ≤ unicodeMaxCp) = true := decide_eq_true hmax
  have h2 : (decide (surrogateMinCp ≤ cp) && decide (cp ≤ surrogateMaxCp)) = false := by
    cases hsur with
    | inl hlt =>
      have : ¬ surrogateMinCp ≤ cp := Nat.not_le.mpr hlt
      simp [this]
    | inr hgt =>
      have : ¬ cp ≤ surrogateMaxCp := Nat.not_le.mpr hgt
      simp [this]
  rw [h1, h2]
  rfl

private theorem isValidScalar_bounds (cp : Nat) (h : isValidScalar cp = true) :
    cp ≤ unicodeMaxCp ∧ (cp < surrogateMinCp ∨ surrogateMaxCp < cp) := by
  unfold isValidScalar at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  refine ⟨h.1, ?_⟩
  cases h.2 with
  | inl h1 => left; omega
  | inr h2 => right; omega

theorem encodeUtf8_rejects_surrogate (cp : Nat)
    (hlo : surrogateMinCp ≤ cp) (hhi : cp ≤ surrogateMaxCp) :
    encodeUtf8 cp = none := by
  simp [encodeUtf8, surrogate_bounds_not_scalar cp hlo hhi]

theorem encodeUtf8_rejects_above_max (cp : Nat) (h : unicodeMaxCp < cp) :
    encodeUtf8 cp = none := by
  simp [encodeUtf8, above_unicode_max_not_scalar cp h]

theorem encodeUtf8_bytes_lt_256 (cp : Nat) (bs : List Nat)
    (h : encodeUtf8 cp = some bs) :
    allBytesValid bs = true := by
  unfold encodeUtf8 at h
  split at h
  · contradiction
  · rename_i hval
    have hv : isValidScalar cp = true := by
      cases hc : isValidScalar cp <;> simp_all
    have hb := isValidScalar_bounds cp hv
    simp only [unicodeMaxCp] at hb
    split at h
    · cases h; simp [allBytesValid]; omega
    · split at h
      · cases h; simp [allBytesValid]; omega
      · split at h
        · cases h; simp [allBytesValid]; omega
        · cases h; simp [allBytesValid]; omega

theorem decodeUtf8Step_rejects_oob_byte (bytes : List Nat)
    (hne : bytes ≠ []) (hbad : allBytesValid bytes = false) :
    decodeUtf8Step bytes = some replacementStep := by
  cases bytes with
  | nil => contradiction
  | cons b bs => simp [decodeUtf8Step, hbad]

theorem allBytesValid_map_uint8 (bytes : List UInt8) :
    allBytesValid (bytes.map UInt8.toNat) = true := by
  unfold allBytesValid
  rw [List.all_eq_true]
  intro b hb
  rcases List.mem_map.mp hb with ⟨u, _, rfl⟩
  simp only [decide_eq_true_eq]
  exact u.toNat_lt

private theorem decodeUtf8StepRaw_always_valid_scalar
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8StepRaw bytes = some r) :
    isValidScalar r.codepoint = true := by
  cases bytes with
  | nil => simp [decodeUtf8StepRaw] at h
  | cons b0 rest =>
    cases rest with
    | nil =>
      simp only [decodeUtf8StepRaw] at h
      split at h
      · have hr := Option.some.inj h; rw [← hr]; dsimp only
        apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
      · have hr := Option.some.inj h; rw [← hr]; exact replacement_cp_valid_scalar
    | cons b1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [decodeUtf8StepRaw] at h
        split at h
        · have hr := Option.some.inj h; rw [← hr]; dsimp only
          apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
        · split at h
          · rename_i _ hc
            have hr := Option.some.inj h; rw [← hr]; dsimp only
            simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at hc
            apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
          · have hr := Option.some.inj h; rw [← hr]; exact replacement_cp_valid_scalar
      | cons b2 rest2 =>
        cases rest2 with
        | nil =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · have hr := Option.some.inj h; rw [← hr]; dsimp only
            apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
          · split at h
            · rename_i _ hc
              have hr := Option.some.inj h; rw [← hr]; dsimp only
              simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at hc
              apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
            · split at h
              · rename_i _ _ hc
                have hr := Option.some.inj h; rw [← hr]; dsimp only
                simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                apply isValidScalar_of_bounds
                · simp only [unicodeMaxCp]; omega
                · simp only [surrogateMinCp, surrogateMaxCp]; omega
              · have hr := Option.some.inj h; rw [← hr]; exact replacement_cp_valid_scalar
        | cons b3 rest3 =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · have hr := Option.some.inj h; rw [← hr]; dsimp only
            apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
          · split at h
            · rename_i _ hc
              have hr := Option.some.inj h; rw [← hr]; dsimp only
              simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at hc
              apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
            · split at h
              · rename_i _ _ hc
                have hr := Option.some.inj h; rw [← hr]; dsimp only
                simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                apply isValidScalar_of_bounds
                · simp only [unicodeMaxCp]; omega
                · simp only [surrogateMinCp, surrogateMaxCp]; omega
              · split at h
                · rename_i _ _ _ hc
                  have hr := Option.some.inj h; rw [← hr]; dsimp only
                  simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                  apply isValidScalar_of_bounds
                  · simp only [unicodeMaxCp]; omega
                  · simp only [surrogateMinCp, surrogateMaxCp]; omega
                · have hr := Option.some.inj h; rw [← hr]; exact replacement_cp_valid_scalar

theorem decodeUtf8Step_always_valid_scalar
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8Step bytes = some r) :
    isValidScalar r.codepoint = true := by
  cases bytes with
  | nil => simp [decodeUtf8Step] at h
  | cons b bs =>
    simp only [decodeUtf8Step] at h
    split at h
    · exact decodeUtf8StepRaw_always_valid_scalar (b :: bs) r h
    · have hr := Option.some.inj h; rw [← hr]; exact replacement_cp_valid_scalar

private theorem decodeUtf8StepRaw_invalid_emits_replacement
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8StepRaw bytes = some r) (hv : r.valid = false) :
    r.codepoint = utf8ReplacementCp ∧ r.consumed = 1 := by
  cases bytes with
  | nil => simp [decodeUtf8StepRaw] at h
  | cons b0 rest =>
    cases rest with
    | nil =>
      simp only [decodeUtf8StepRaw] at h
      split at h
      · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
      · have hr := Option.some.inj h; rw [← hr]; exact ⟨rfl, rfl⟩
    | cons b1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [decodeUtf8StepRaw] at h
        split at h
        · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
        · split at h
          · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
          · have hr := Option.some.inj h; rw [← hr]; exact ⟨rfl, rfl⟩
      | cons b2 rest2 =>
        cases rest2 with
        | nil =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
          · split at h
            · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
            · split at h
              · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
              · have hr := Option.some.inj h; rw [← hr]; exact ⟨rfl, rfl⟩
        | cons b3 rest3 =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
          · split at h
            · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
            · split at h
              · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
              · split at h
                · have hr := Option.some.inj h; rw [← hr] at hv; simp at hv
                · have hr := Option.some.inj h; rw [← hr]; exact ⟨rfl, rfl⟩

theorem decodeUtf8Step_invalid_emits_replacement
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8Step bytes = some r) (hv : r.valid = false) :
    r.codepoint = utf8ReplacementCp ∧ r.consumed = 1 := by
  cases bytes with
  | nil => simp [decodeUtf8Step] at h
  | cons b bs =>
    simp only [decodeUtf8Step] at h
    split at h
    · exact decodeUtf8StepRaw_invalid_emits_replacement (b :: bs) r h hv
    · have hr := Option.some.inj h; rw [← hr]; exact ⟨rfl, rfl⟩

private theorem decodeUtf8StepRaw_consumed_bounds
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8StepRaw bytes = some r) :
    1 ≤ r.consumed ∧ r.consumed ≤ 4 ∧ r.consumed ≤ bytes.length := by
  cases bytes with
  | nil => simp [decodeUtf8StepRaw] at h
  | cons b0 rest =>
    cases rest with
    | nil =>
      simp only [decodeUtf8StepRaw] at h
      split at h
      · have hr := Option.some.inj h; rw [← hr]; simp
      · have hr := Option.some.inj h; rw [← hr]; simp [replacementStep]
    | cons b1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [decodeUtf8StepRaw] at h
        split at h
        · have hr := Option.some.inj h; rw [← hr]; simp
        · split at h
          · have hr := Option.some.inj h; rw [← hr]; simp
          · have hr := Option.some.inj h; rw [← hr]; simp [replacementStep]
      | cons b2 rest2 =>
        cases rest2 with
        | nil =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · have hr := Option.some.inj h; rw [← hr]; simp
          · split at h
            · have hr := Option.some.inj h; rw [← hr]; simp
            · split at h
              · have hr := Option.some.inj h; rw [← hr]; simp
              · have hr := Option.some.inj h; rw [← hr]; simp [replacementStep]
        | cons b3 rest3 =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · have hr := Option.some.inj h; rw [← hr]; simp
          · split at h
            · have hr := Option.some.inj h; rw [← hr]; simp
            · split at h
              · have hr := Option.some.inj h; rw [← hr]; simp
              · split at h
                · have hr := Option.some.inj h; rw [← hr]; simp
                · have hr := Option.some.inj h; rw [← hr]; simp [replacementStep]

theorem decodeUtf8Step_consumed_bounds
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8Step bytes = some r) :
    1 ≤ r.consumed ∧ r.consumed ≤ 4 ∧ r.consumed ≤ bytes.length := by
  cases bytes with
  | nil => simp [decodeUtf8Step] at h
  | cons b bs =>
    simp only [decodeUtf8Step] at h
    split at h
    · exact decodeUtf8StepRaw_consumed_bounds (b :: bs) r h
    · have hr := Option.some.inj h; rw [← hr]; simp [replacementStep]

private theorem decodeUtf8StepRaw_valid_canonical
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8StepRaw bytes = some r) (hv : r.valid = true) :
    encodeUtf8 r.codepoint = some (bytes.take r.consumed) := by
  cases bytes with
  | nil => simp [decodeUtf8StepRaw] at h
  | cons b0 rest =>
    cases rest with
    | nil =>
      simp only [decodeUtf8StepRaw] at h
      split at h
      · rename_i h1
        have hr := Option.some.inj h; subst hr
        have hsc : isValidScalar b0 = true := by
          apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
        simp [encodeUtf8, hsc, h1]
      · have hr := Option.some.inj h; subst hr; simp [replacementStep] at hv
    | cons b1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [decodeUtf8StepRaw] at h
        split at h
        · rename_i h1
          have hr := Option.some.inj h; subst hr
          have hsc : isValidScalar b0 = true := by
            apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
          simp [encodeUtf8, hsc, h1]
        · split at h
          · rename_i _ h2
            have hr := Option.some.inj h; subst hr
            simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at h2
            have hsc : isValidScalar ((b0 - 0xC0) * 64 + (b1 - 0x80)) = true := by
              apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
            have hgt1 : ¬ (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7F := by omega
            have hle2 : (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7FF := by omega
            simp only [encodeUtf8, hsc, Bool.not_true, Bool.false_eq_true, hgt1, hle2, ↓reduceIte,
              List.take_succ_cons, List.take_zero, Option.some.injEq, List.cons.injEq, and_true]
            omega
          · have hr := Option.some.inj h; subst hr; simp [replacementStep] at hv
      | cons b2 rest2 =>
        cases rest2 with
        | nil =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · rename_i h1
            have hr := Option.some.inj h; subst hr
            have hsc : isValidScalar b0 = true := by
              apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
            simp [encodeUtf8, hsc, h1]
          · split at h
            · rename_i _ h2
              have hr := Option.some.inj h; subst hr
              simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at h2
              have hsc : isValidScalar ((b0 - 0xC0) * 64 + (b1 - 0x80)) = true := by
                apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
              have hgt1 : ¬ (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7F := by omega
              have hle2 : (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7FF := by omega
              simp only [encodeUtf8, hsc, Bool.not_true, Bool.false_eq_true, hgt1, hle2, ↓reduceIte,
                List.take_succ_cons, List.take_zero, Option.some.injEq, List.cons.injEq, and_true]
              omega
            · split at h
              · rename_i _ _ h3
                have hr := Option.some.inj h; subst hr
                simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
                have hsc : isValidScalar ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) = true := by
                  apply isValidScalar_of_bounds
                  · simp only [unicodeMaxCp]; omega
                  · simp only [surrogateMinCp, surrogateMaxCp]; omega
                have hgt1 : ¬ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0x7F := by omega
                have hgt2 : ¬ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0x7FF := by omega
                have hle3 : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xFFFF := by omega
                simp only [encodeUtf8, hsc, Bool.not_true, Bool.false_eq_true, hgt1, hgt2, hle3, ↓reduceIte,
                  List.take_succ_cons, List.take_zero, Option.some.injEq, List.cons.injEq, and_true]
                omega
              · have hr := Option.some.inj h; subst hr; simp [replacementStep] at hv
        | cons b3 rest3 =>
          simp only [decodeUtf8StepRaw] at h
          split at h
          · rename_i h1
            have hr := Option.some.inj h; subst hr
            have hsc : isValidScalar b0 = true := by
              apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
            simp [encodeUtf8, hsc, h1]
          · split at h
            · rename_i _ h2
              have hr := Option.some.inj h; subst hr
              simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at h2
              have hsc : isValidScalar ((b0 - 0xC0) * 64 + (b1 - 0x80)) = true := by
                apply isValidScalar_of_bounds <;> (simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp]; omega)
              have hgt1 : ¬ (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7F := by omega
              have hle2 : (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7FF := by omega
              simp only [encodeUtf8, hsc, Bool.not_true, Bool.false_eq_true, hgt1, hle2, ↓reduceIte,
                List.take_succ_cons, List.take_zero, Option.some.injEq, List.cons.injEq, and_true]
              omega
            · split at h
              · rename_i _ _ h3
                have hr := Option.some.inj h; subst hr
                simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
                have hsc : isValidScalar ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) = true := by
                  apply isValidScalar_of_bounds
                  · simp only [unicodeMaxCp]; omega
                  · simp only [surrogateMinCp, surrogateMaxCp]; omega
                have hgt1 : ¬ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0x7F := by omega
                have hgt2 : ¬ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0x7FF := by omega
                have hle3 : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xFFFF := by omega
                simp only [encodeUtf8, hsc, Bool.not_true, Bool.false_eq_true, hgt1, hgt2, hle3, ↓reduceIte,
                  List.take_succ_cons, List.take_zero, Option.some.injEq, List.cons.injEq, and_true]
                omega
              · split at h
                · rename_i _ _ _ h4
                  have hr := Option.some.inj h; subst hr
                  simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
                  have hsc : isValidScalar ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) = true := by
                    apply isValidScalar_of_bounds
                    · simp only [unicodeMaxCp]; omega
                    · simp only [surrogateMinCp, surrogateMaxCp]; omega
                  have hgt1 : ¬ (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0x7F := by omega
                  have hgt2 : ¬ (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0x7FF := by omega
                  have hgt3 : ¬ (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0xFFFF := by omega
                  simp only [encodeUtf8, hsc, Bool.not_true, Bool.false_eq_true, hgt1, hgt2, hgt3, ↓reduceIte,
                    List.take_succ_cons, List.take_zero, Option.some.injEq, List.cons.injEq, and_true]
                  omega
                · have hr := Option.some.inj h; subst hr; simp [replacementStep] at hv

theorem decodeUtf8Step_valid_canonical
    (bytes : List Nat) (r : Utf8StepResult)
    (h : decodeUtf8Step bytes = some r) (hv : r.valid = true) :
    encodeUtf8 r.codepoint = some (bytes.take r.consumed) := by
  cases bytes with
  | nil => simp [decodeUtf8Step] at h
  | cons b bs =>
    simp only [decodeUtf8Step] at h
    split at h
    · exact decodeUtf8StepRaw_valid_canonical (b :: bs) r h hv
    · have hr := Option.some.inj h; subst hr; simp [replacementStep] at hv

theorem decodeUtf8Step_encodeUtf8_roundtrip (cp : Nat) (bs : List Nat)
    (h : encodeUtf8 cp = some bs) :
    decodeUtf8Step bs = some { codepoint := cp, consumed := bs.length, valid := true } := by
  have hall : allBytesValid bs = true := encodeUtf8_bytes_lt_256 cp bs h
  unfold encodeUtf8 at h
  split at h
  · contradiction
  · rename_i hnot
    have hv : isValidScalar cp = true := by
      cases hc : isValidScalar cp <;> simp_all
    have hb := isValidScalar_bounds cp hv
    simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp] at hb
    by_cases h1 : cp ≤ 0x7F
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [decodeUtf8Step, hall, decodeUtf8StepRaw, h1]
    · by_cases h2 : cp ≤ 0x7FF
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [decodeUtf8Step, hall, ↓reduceIte, decodeUtf8StepRaw, List.length_cons, List.length_nil]
        have hnot1 : ¬ 0xC0 + cp / 64 ≤ 0x7F := by omega
        have hcond2 : (0xC2 ≤ 0xC0 + cp / 64 && 0xC0 + cp / 64 ≤ 0xDF && isCont (0x80 + cp % 64)) = true := by
          simp only [isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hnot1, ↓reduceIte, hcond2]
        have hcp : (0xC0 + cp / 64 - 0xC0) * 64 + (0x80 + cp % 64 - 0x80) = cp := by omega
        rw [hcp]
      · by_cases h3 : cp ≤ 0xFFFF
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [decodeUtf8Step, hall, ↓reduceIte, decodeUtf8StepRaw, List.length_cons, List.length_nil]
          have hnot1 : ¬ 0xE0 + cp / 4096 ≤ 0x7F := by omega
          have hnot2 : ¬ (0xC2 ≤ 0xE0 + cp / 4096 && 0xE0 + cp / 4096 ≤ 0xDF && isCont (0x80 + cp / 64 % 64)) = true := by
            simp only [isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
          have hcond3 :
              (((0xE0 + cp / 4096 == 0xE0 && 0xA0 ≤ 0x80 + cp / 64 % 64 && 0x80 + cp / 64 % 64 ≤ 0xBF) ||
                (0xE1 ≤ 0xE0 + cp / 4096 && 0xE0 + cp / 4096 ≤ 0xEC && isCont (0x80 + cp / 64 % 64)) ||
                (0xE0 + cp / 4096 == 0xED && 0x80 ≤ 0x80 + cp / 64 % 64 && 0x80 + cp / 64 % 64 ≤ 0x9F) ||
                (0xEE ≤ 0xE0 + cp / 4096 && 0xE0 + cp / 4096 ≤ 0xEF && isCont (0x80 + cp / 64 % 64))) &&
               isCont (0x80 + cp % 64)) = true := by
            simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          simp only [hnot1, hnot2, hcond3, Bool.false_eq_true, ↓reduceIte]
          have hcp : (0xE0 + cp / 4096 - 0xE0) * 4096 + (0x80 + cp / 64 % 64 - 0x80) * 64 + (0x80 + cp % 64 - 0x80) = cp := by omega
          rw [hcp]
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [decodeUtf8Step, hall, ↓reduceIte, decodeUtf8StepRaw, List.length_cons, List.length_nil]
          have hnot1 : ¬ 0xF0 + cp / 262144 ≤ 0x7F := by omega
          have hnot2 : ¬ (0xC2 ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xDF && isCont (0x80 + cp / 4096 % 64)) = true := by
            simp only [isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
          have hnot3 :
              ¬ (((0xF0 + cp / 262144 == 0xE0 && 0xA0 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0xBF) ||
                  (0xE1 ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xEC && isCont (0x80 + cp / 4096 % 64)) ||
                  (0xF0 + cp / 262144 == 0xED && 0x80 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0x9F) ||
                  (0xEE ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xEF && isCont (0x80 + cp / 4096 % 64))) &&
                 isCont (0x80 + cp / 64 % 64)) = true := by
            simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          have hcond4 :
              (((0xF0 + cp / 262144 == 0xF0 && 0x90 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0xBF) ||
                (0xF1 ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xF3 && isCont (0x80 + cp / 4096 % 64)) ||
                (0xF0 + cp / 262144 == 0xF4 && 0x80 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0x8F)) &&
               isCont (0x80 + cp / 64 % 64) && isCont (0x80 + cp % 64)) = true := by
            simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          simp only [hnot1, hnot2, hnot3, hcond4, Bool.false_eq_true, ↓reduceIte]
          have hcp : (0xF0 + cp / 262144 - 0xF0) * 262144 + (0x80 + cp / 4096 % 64 - 0x80) * 4096 + (0x80 + cp / 64 % 64 - 0x80) * 64 + (0x80 + cp % 64 - 0x80) = cp := by omega
          rw [hcp]

private theorem allBytesValid_append (a b : List Nat)
    (ha : allBytesValid a = true) (hb : allBytesValid b = true) :
    allBytesValid (a ++ b) = true := by
  simp only [allBytesValid, List.all_append, Bool.and_eq_true]
  exact ⟨ha, hb⟩

private theorem decodeUtf8Step_encodeUtf8_prefix
    (cp : Nat) (bs rest : List Nat)
    (h : encodeUtf8 cp = some bs)
    (hrest : allBytesValid rest = true) :
    decodeUtf8Step (bs ++ rest) = some { codepoint := cp, consumed := bs.length, valid := true } := by
  have hbsValid : allBytesValid bs = true := encodeUtf8_bytes_lt_256 cp bs h
  have hcombValid : allBytesValid (bs ++ rest) = true := allBytesValid_append bs rest hbsValid hrest
  unfold encodeUtf8 at h
  split at h
  · contradiction
  · rename_i hnot
    have hv : isValidScalar cp = true := by
      cases hc : isValidScalar cp <;> simp_all
    have hb := isValidScalar_bounds cp hv
    simp only [unicodeMaxCp, surrogateMinCp, surrogateMaxCp] at hb
    by_cases h1 : cp ≤ 0x7F
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [List.cons_append, List.nil_append] at hcombValid ⊢
      simp only [decodeUtf8Step, hcombValid, ↓reduceIte]
      cases rest with
      | nil => simp [decodeUtf8StepRaw, h1]
      | cons r1 rs1 =>
        cases rs1 with
        | nil => simp [decodeUtf8StepRaw, h1]
        | cons r2 rs2 =>
          cases rs2 with
          | nil => simp [decodeUtf8StepRaw, h1]
          | cons r3 rs3 => simp [decodeUtf8StepRaw, h1]
    · by_cases h2 : cp ≤ 0x7FF
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hnot1 : ¬ 0xC0 + cp / 64 ≤ 0x7F := by omega
        have hcond2 : (0xC2 ≤ 0xC0 + cp / 64 && 0xC0 + cp / 64 ≤ 0xDF && isCont (0x80 + cp % 64)) = true := by
          simp only [isCont, Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [List.cons_append, List.nil_append] at hcombValid ⊢
        simp only [decodeUtf8Step, hcombValid, ↓reduceIte]
        cases rest with
        | nil => simp [decodeUtf8StepRaw, hnot1, hcond2]; omega
        | cons r1 rs1 =>
          cases rs1 with
          | nil => simp [decodeUtf8StepRaw, hnot1, hcond2]; omega
          | cons r2 rs2 => simp [decodeUtf8StepRaw, hnot1, hcond2]; omega
      · by_cases h3 : cp ≤ 0xFFFF
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hnot1 : ¬ 0xE0 + cp / 4096 ≤ 0x7F := by omega
          have hnot2 : (0xC2 ≤ 0xE0 + cp / 4096 && 0xE0 + cp / 4096 ≤ 0xDF && isCont (0x80 + cp / 64 % 64)) = false := by
            simp only [isCont, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          have hcond3 :
              (((0xE0 + cp / 4096 == 0xE0 && 0xA0 ≤ 0x80 + cp / 64 % 64 && 0x80 + cp / 64 % 64 ≤ 0xBF) ||
                (0xE1 ≤ 0xE0 + cp / 4096 && 0xE0 + cp / 4096 ≤ 0xEC && isCont (0x80 + cp / 64 % 64)) ||
                (0xE0 + cp / 4096 == 0xED && 0x80 ≤ 0x80 + cp / 64 % 64 && 0x80 + cp / 64 % 64 ≤ 0x9F) ||
                (0xEE ≤ 0xE0 + cp / 4096 && 0xE0 + cp / 4096 ≤ 0xEF && isCont (0x80 + cp / 64 % 64))) &&
               isCont (0x80 + cp % 64)) = true := by
            simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          simp only [List.cons_append, List.nil_append] at hcombValid ⊢
          simp only [decodeUtf8Step, hcombValid, ↓reduceIte]
          cases rest with
          | nil =>
            simp only [decodeUtf8StepRaw, List.length_cons, List.length_nil]
            rw [ite_eq_right (fun hc => absurd hc hnot1),
                ite_eq_right (by rw [hnot2]; decide),
                ite_eq_left hcond3]
            simp only [Option.some.injEq, Utf8StepResult.mk.injEq, and_true]; omega
          | cons r1 rs1 =>
            simp only [decodeUtf8StepRaw, List.length_cons, List.length_nil]
            rw [ite_eq_right (fun hc => absurd hc hnot1),
                ite_eq_right (by rw [hnot2]; decide),
                ite_eq_left hcond3]
            simp only [Option.some.injEq, Utf8StepResult.mk.injEq, and_true]; omega
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hnot1 : ¬ 0xF0 + cp / 262144 ≤ 0x7F := by omega
          have hnot2 : (0xC2 ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xDF && isCont (0x80 + cp / 4096 % 64)) = false := by
            simp only [isCont, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          have hnot3 :
              (((0xF0 + cp / 262144 == 0xE0 && 0xA0 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0xBF) ||
                (0xE1 ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xEC && isCont (0x80 + cp / 4096 % 64)) ||
                (0xF0 + cp / 262144 == 0xED && 0x80 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0x9F) ||
                (0xEE ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xEF && isCont (0x80 + cp / 4096 % 64))) &&
               isCont (0x80 + cp / 64 % 64)) = false := by
            simp only [isCont, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
          have hcond4 :
              (((0xF0 + cp / 262144 == 0xF0 && 0x90 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0xBF) ||
                (0xF1 ≤ 0xF0 + cp / 262144 && 0xF0 + cp / 262144 ≤ 0xF3 && isCont (0x80 + cp / 4096 % 64)) ||
                (0xF0 + cp / 262144 == 0xF4 && 0x80 ≤ 0x80 + cp / 4096 % 64 && 0x80 + cp / 4096 % 64 ≤ 0x8F)) &&
               isCont (0x80 + cp / 64 % 64) && isCont (0x80 + cp % 64)) = true := by
            simp only [isCont, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          simp only [List.cons_append, List.nil_append] at hcombValid ⊢
          simp only [decodeUtf8Step, hcombValid, ↓reduceIte,
            decodeUtf8StepRaw, List.length_cons, List.length_nil]
          rw [ite_eq_right (fun hc => absurd hc hnot1),
              ite_eq_right (by rw [hnot2]; decide),
              ite_eq_right (by rw [hnot3]; decide),
              ite_eq_left hcond4]
          simp only [Option.some.injEq, Utf8StepResult.mk.injEq, and_true]; omega

private theorem encodeUtf8Stream_bytes_valid (cps : List Nat) (bytes : List Nat)
    (h : encodeUtf8Stream cps = some bytes) :
    allBytesValid bytes = true := by
  induction cps generalizing bytes with
  | nil => simp [encodeUtf8Stream] at h; subst h; simp [allBytesValid]
  | cons cp rest ih =>
    simp only [encodeUtf8Stream] at h
    cases h1 : encodeUtf8 cp with
    | none => simp [h1] at h
    | some bs =>
      cases h2 : encodeUtf8Stream rest with
      | none => simp [h1, h2] at h
      | some rbs =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        exact allBytesValid_append bs rbs (encodeUtf8_bytes_lt_256 cp bs h1) (ih rbs h2)

private theorem encodeUtf8_len_pos (cp : Nat) (bs : List Nat) (h : encodeUtf8 cp = some bs) :
    1 ≤ bs.length := by
  unfold encodeUtf8 at h
  split at h
  · contradiction
  · split at h
    · cases h; simp
    · split at h
      · cases h; simp
      · split at h
        · cases h; simp
        · cases h; simp

private theorem decodeUtf8Fuel_encodeUtf8Stream
    (cps : List Nat) (bytes : List Nat) (fuel : Nat)
    (h : encodeUtf8Stream cps = some bytes)
    (hf : bytes.length ≤ fuel) :
    decodeUtf8Fuel fuel bytes = cps := by
  induction cps generalizing bytes fuel with
  | nil =>
    simp [encodeUtf8Stream] at h
    subst h
    cases fuel <;> simp [decodeUtf8Fuel, decodeUtf8Step]
  | cons cp rest ih =>
    simp only [encodeUtf8Stream] at h
    cases h1 : encodeUtf8 cp with
    | none => simp [h1] at h
    | some bs =>
      cases h2 : encodeUtf8Stream rest with
      | none => simp [h1, h2] at h
      | some rbs =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hlenPos : 1 ≤ bs.length := encodeUtf8_len_pos cp bs h1
        cases fuel with
        | zero =>
          simp only [List.length_append] at hf
          omega
        | succ f =>
          have hstep := decodeUtf8Step_encodeUtf8_prefix cp bs rbs h1 (encodeUtf8Stream_bytes_valid rest rbs h2)
          simp only [decodeUtf8Fuel, hstep, List.drop_left]
          congr 1
          apply ih rbs f h2
          have hlen : bs.length + rbs.length ≤ f + 1 := by
            simpa [List.length_append] using hf
          omega

theorem decodeUtf8_encodeUtf8Stream_roundtrip
    (cps : List Nat) (bytes : List Nat)
    (h : encodeUtf8Stream cps = some bytes) :
    decodeUtf8 bytes = cps :=
  decodeUtf8Fuel_encodeUtf8Stream cps bytes bytes.length h (Nat.le_refl _)

theorem decodeUtf8Fuel_all_valid_scalars (fuel : Nat) (bytes : List Nat) :
    ∀ cp ∈ decodeUtf8Fuel fuel bytes, isValidScalar cp = true := by
  induction fuel generalizing bytes with
  | zero =>
    intro cp hcp
    simp [decodeUtf8Fuel] at hcp
  | succ f ih =>
    intro cp hcp
    simp only [decodeUtf8Fuel] at hcp
    cases hstep : decodeUtf8Step bytes with
    | none => simp [hstep] at hcp
    | some r =>
      simp only [hstep, List.mem_cons] at hcp
      cases hcp with
      | inl heq =>
        subst heq
        exact decodeUtf8Step_always_valid_scalar bytes r hstep
      | inr htail =>
        exact ih (bytes.drop r.consumed) cp htail

theorem decodeUtf8_all_valid_scalars (bytes : List Nat) :
    ∀ cp ∈ decodeUtf8 bytes, isValidScalar cp = true :=
  decodeUtf8Fuel_all_valid_scalars bytes.length bytes

theorem witness_utf8_overlong_2byte_rejected :
    decodeUtf8Step [0xC0, 0xAF] = some replacementStep := by
  decide

theorem witness_utf8_overlong_3byte_rejected :
    decodeUtf8Step [0xE0, 0x80, 0xAF] = some replacementStep := by
  decide

theorem witness_utf8_overlong_4byte_rejected :
    decodeUtf8Step [0xF0, 0x80, 0x80, 0xAF] = some replacementStep := by
  decide

theorem witness_utf8_surrogate_min_rejected :
    decodeUtf8Step [0xED, 0xA0, 0x80] = some replacementStep := by
  decide

theorem witness_utf8_surrogate_max_rejected :
    decodeUtf8Step [0xED, 0xBF, 0xBF] = some replacementStep := by
  decide

theorem witness_utf8_above_max_rejected :
    decodeUtf8Step [0xF4, 0x90, 0x80, 0x80] = some replacementStep := by
  decide

theorem witness_utf8_oob_non_byte_rejected :
    decodeUtf8Step [0xC2, 0x80, 0x1FF] = some replacementStep := by
  decide

theorem witness_utf8_valid_max_accepted :
    decodeUtf8Step [0xF4, 0x8F, 0xBF, 0xBF] =
      some { codepoint := unicodeMaxCp, consumed := 4, valid := true } := by
  decide

theorem witness_utf8_truncated_3byte_rejected :
    decodeUtf8Step [0xE2, 0x82] = some replacementStep := by
  decide

theorem witness_utf8_lone_continuation_rejected :
    decodeUtf8Step [0x80] = some replacementStep := by
  decide

structure AtlasRect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  deriving DecidableEq, Repr

def rectInBounds (r : AtlasRect) : Prop :=
  0 < r.w ∧
  0 < r.h ∧
  r.x ≤ glyphAtlasWidth ∧
  r.w ≤ glyphAtlasWidth - r.x ∧
  r.y ≤ glyphAtlasHeight ∧
  r.h ≤ glyphAtlasHeight - r.y

def rectDisjoint (a b : AtlasRect) : Prop :=
  (a.x ≤ b.x ∧ a.w ≤ b.x - a.x) ∨
  (b.x ≤ a.x ∧ b.w ≤ a.x - b.x) ∨
  (a.y ≤ b.y ∧ a.h ≤ b.y - a.y) ∨
  (b.y ≤ a.y ∧ b.h ≤ a.y - b.y)

structure GlyphAtlas where
  cursorX : Nat
  cursorY : Nat
  shelfH : Nat
  rects : List AtlasRect
  deriving DecidableEq, Repr

def GlyphAtlas.empty : GlyphAtlas :=
  { cursorX := 0, cursorY := 0, shelfH := 0, rects := [] }

def GlyphAtlas.reset : GlyphAtlas :=
  GlyphAtlas.empty

def atlasInv (a : GlyphAtlas) : Prop :=
  a.cursorX ≤ glyphAtlasWidth ∧
  a.cursorY ≤ glyphAtlasHeight ∧
  a.shelfH ≤ glyphAtlasHeight - a.cursorY ∧
  (∀ r ∈ a.rects, rectInBounds r) ∧
  (∀ r ∈ a.rects,
    r.y + r.h ≤ a.cursorY ∨
    (a.cursorY ≤ r.y ∧ r.y + r.h ≤ a.cursorY + a.shelfH ∧ r.x + r.w ≤ a.cursorX)) ∧
  a.rects.Pairwise rectDisjoint

def allocGlyph (a : GlyphAtlas) (w h : Nat) : Option (AtlasRect × GlyphAtlas) :=
  if w == 0 || h == 0 || glyphAtlasWidth < w || glyphAtlasHeight < h then
    none
  else if a.cursorX ≤ glyphAtlasWidth && w ≤ glyphAtlasWidth - a.cursorX &&
          a.cursorY ≤ glyphAtlasHeight && h ≤ glyphAtlasHeight - a.cursorY then
    let r : AtlasRect := { x := a.cursorX, y := a.cursorY, w := w, h := h }
    let nextShelfH := if a.shelfH < h then h else a.shelfH
    let nextA : GlyphAtlas :=
      { cursorX := a.cursorX + w
        cursorY := a.cursorY
        shelfH := nextShelfH
        rects := r :: a.rects }
    some (r, nextA)
  else if a.cursorY ≤ glyphAtlasHeight && a.shelfH ≤ glyphAtlasHeight - a.cursorY then
    let newY := a.cursorY + a.shelfH
    if newY ≤ glyphAtlasHeight && h ≤ glyphAtlasHeight - newY then
      let r : AtlasRect := { x := 0, y := newY, w := w, h := h }
      let nextA : GlyphAtlas :=
        { cursorX := w
          cursorY := newY
          shelfH := h
          rects := r :: a.rects }
      some (r, nextA)
    else
      none
  else
    none

theorem atlasInv_empty : atlasInv GlyphAtlas.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [GlyphAtlas.empty, glyphAtlasWidth]
  · simp [GlyphAtlas.empty, glyphAtlasHeight]
  · simp [GlyphAtlas.empty, glyphAtlasHeight]
  · intro r hr; simp [GlyphAtlas.empty] at hr
  · intro r hr; simp [GlyphAtlas.empty] at hr
  · simp [GlyphAtlas.empty]

theorem atlasInv_reset : atlasInv GlyphAtlas.reset :=
  atlasInv_empty

theorem rectInBounds_no_overflow (r : AtlasRect) (h : rectInBounds r) :
    0 < r.w ∧ 0 < r.h ∧ r.x + r.w ≤ glyphAtlasWidth ∧ r.y + r.h ≤ glyphAtlasHeight := by
  rcases h with ⟨hwp, hhp, hx, hw, hy, hh⟩
  omega

theorem atlas_zero_rect_rejected_by_inv :
    ¬ atlasInv { cursorX := 0, cursorY := 0, shelfH := 0, rects := [{ x := 0, y := 0, w := 0, h := 0 }] } := by
  intro hinv
  have hb := hinv.2.2.2.1 { x := 0, y := 0, w := 0, h := 0 } (by simp)
  exact Nat.lt_irrefl 0 hb.1

theorem rectDisjoint_symm (a b : AtlasRect) (h : rectDisjoint a b) : rectDisjoint b a := by
  unfold rectDisjoint at *
  omega

theorem allocGlyph_rejects_zero_dim (a : GlyphAtlas) (w h : Nat) (hz : w = 0 ∨ h = 0) :
    allocGlyph a w h = none := by
  cases hz with
  | inl hw => simp [allocGlyph, hw]
  | inr hh => simp [allocGlyph, hh]

theorem allocGlyph_rejects_oversized (a : GlyphAtlas) (w h : Nat)
    (ho : glyphAtlasWidth < w ∨ glyphAtlasHeight < h) :
    allocGlyph a w h = none := by
  cases ho with
  | inl hw => simp [allocGlyph, hw]
  | inr hh => simp [allocGlyph, hh]

theorem allocGlyph_preserves_inv (a : GlyphAtlas) (w h : Nat)
    (r : AtlasRect) (a' : GlyphAtlas)
    (hinv : atlasInv a) (halloc : allocGlyph a w h = some (r, a')) :
    atlasInv a' := by
  rcases hinv with ⟨hcx, hcy, hsh, hbounds, hpos, hpair⟩
  simp only [allocGlyph] at halloc
  split at halloc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
    rcases hok with ⟨⟨⟨hw0, hh0⟩, hwmax⟩, _⟩
    have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
    have hhpos : 0 < h := Nat.pos_of_ne_zero hh0
    split at halloc
    · rename_i hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      rcases hfit with ⟨⟨⟨_, hwx⟩, _⟩, hhy⟩
      cases halloc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · exact hcy
      · dsimp only; split <;> omega
      · intro q hq
        simp only [List.mem_cons] at hq
        cases hq with
        | inl heq => subst heq; exact ⟨hwpos, hhpos, hcx, hwx, hcy, hhy⟩
        | inr hmem => exact hbounds q hmem
      · intro q hq
        simp only [List.mem_cons] at hq
        cases hq with
        | inl heq =>
          subst heq
          right
          dsimp only
          refine ⟨Nat.le_refl _, ?_, ?_⟩
          · split <;> omega
          · omega
        | inr hmem =>
          cases hpos q hmem with
          | inl hprev => left; exact hprev
          | inr hcur =>
            right
            dsimp only
            rcases hcur with ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, ?_⟩
            · split <;> omega
            · omega
      · refine List.Pairwise.cons ?_ hpair
        intro q hq
        cases hpos q hq with
        | inl hprev => right; right; right; dsimp only; omega
        | inr hcur => right; left; dsimp only; omega
    · split at halloc
      · split at halloc
        · rename_i hnew
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnew
          rcases hnew with ⟨hny, hhny⟩
          cases halloc
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only; omega
          · exact hny
          · exact hhny
          · intro q hq
            simp only [List.mem_cons] at hq
            cases hq with
            | inl heq =>
              subst heq
              exact ⟨hwpos, hhpos, Nat.zero_le _, by dsimp only; omega, hny, hhny⟩
            | inr hmem => exact hbounds q hmem
          · intro q hq
            simp only [List.mem_cons] at hq
            cases hq with
            | inl heq =>
              subst heq
              right
              dsimp only
              refine ⟨Nat.le_refl _, Nat.le_refl _, by omega⟩
            | inr hmem =>
              left
              dsimp only
              cases hpos q hmem with
              | inl hprev => omega
              | inr hcur => exact hcur.2.1
          · refine List.Pairwise.cons ?_ hpair
            intro q hq
            right; right; right
            dsimp only
            cases hpos q hq with
            | inl hprev => omega
            | inr hcur => omega
        · contradiction
      · contradiction

theorem allocGlyph_rect_in_bounds (a : GlyphAtlas) (w h : Nat)
    (r : AtlasRect) (a' : GlyphAtlas)
    (hinv : atlasInv a) (halloc : allocGlyph a w h = some (r, a')) :
    rectInBounds r := by
  have hinv' := allocGlyph_preserves_inv a w h r a' hinv halloc
  have hmem : r ∈ a'.rects := by
    simp only [allocGlyph] at halloc
    split at halloc
    · contradiction
    · split at halloc
      · cases halloc; simp
      · split at halloc
        · split at halloc
          · cases halloc; simp
          · contradiction
        · contradiction
  exact hinv'.2.2.2.1 r hmem

theorem allocGlyph_disjoint_from_existing (a : GlyphAtlas) (w h : Nat)
    (r : AtlasRect) (a' : GlyphAtlas)
    (hinv : atlasInv a) (halloc : allocGlyph a w h = some (r, a')) :
    ∀ q ∈ a.rects, rectDisjoint r q := by
  have hinv' := allocGlyph_preserves_inv a w h r a' hinv halloc
  have hpair := hinv'.2.2.2.2.2
  simp only [allocGlyph] at halloc
  split at halloc
  · contradiction
  · split at halloc
    · cases halloc
      exact (List.pairwise_cons.mp hpair).1
    · split at halloc
      · split at halloc
        · cases halloc
          exact (List.pairwise_cons.mp hpair).1
        · contradiction
      · contradiction

theorem allocGlyph_records_rect (a : GlyphAtlas) (w h : Nat)
    (r : AtlasRect) (a' : GlyphAtlas)
    (halloc : allocGlyph a w h = some (r, a')) :
    r ∈ a'.rects := by
  simp only [allocGlyph] at halloc
  split at halloc
  · contradiction
  · split at halloc
    · cases halloc; simp
    · split at halloc
      · split at halloc
        · cases halloc; simp
        · contradiction
      · contradiction

theorem allocGlyph_grows_count (a : GlyphAtlas) (w h : Nat)
    (r : AtlasRect) (a' : GlyphAtlas)
    (halloc : allocGlyph a w h = some (r, a')) :
    a'.rects.length = a.rects.length + 1 := by
  simp only [allocGlyph] at halloc
  split at halloc
  · contradiction
  · split at halloc
    · cases halloc; simp
    · split at halloc
      · split at halloc
        · cases halloc; simp
        · contradiction
      · contradiction

theorem witness_atlas_shelf_wrap_sequence :
    ∃ r1 a1 r2 a2,
      allocGlyph GlyphAtlas.empty 300 32 = some (r1, a1) ∧
      allocGlyph a1 300 40 = some (r2, a2) ∧
      r1 = { x := 0, y := 0, w := 300, h := 32 } ∧
      r2 = { x := 0, y := 32, w := 300, h := 40 } ∧
      rectDisjoint r1 r2 := by
  refine ⟨{ x := 0, y := 0, w := 300, h := 32 },
          { cursorX := 300, cursorY := 0, shelfH := 32, rects := [{ x := 0, y := 0, w := 300, h := 32 }] },
          { x := 0, y := 32, w := 300, h := 40 },
          { cursorX := 300, cursorY := 32, shelfH := 40, rects := [{ x := 0, y := 32, w := 300, h := 40 }, { x := 0, y := 0, w := 300, h := 32 }] },
          ?_, ?_, rfl, rfl, ?_⟩
  · decide
  · decide
  · right; right; left; decide

theorem witness_atlas_overflow_rejected :
    ∃ r1 a1,
      allocGlyph GlyphAtlas.empty 512 512 = some (r1, a1) ∧
      allocGlyph a1 1 1 = none := by
  refine ⟨{ x := 0, y := 0, w := 512, h := 512 },
          { cursorX := 512, cursorY := 0, shelfH := 512, rects := [{ x := 0, y := 0, w := 512, h := 512 }] },
          ?_, ?_⟩ <;> decide

theorem witness_atlas_zero_glyph_rejected :
    allocGlyph GlyphAtlas.empty 0 16 = none := by
  decide

structure ViewNode where
  id : Nat
  interactive : Bool
  widthDp : Nat
  heightDp : Nat
  labelHash : Nat
  enabled : Bool
  deriving DecidableEq, Repr

def validTouchTarget (n : ViewNode) : Bool :=
  if n.interactive then
    minTouchTargetDp ≤ n.widthDp && minTouchTargetDp ≤ n.heightDp
  else
    true

def hasUniqueIds (ids : List Nat) : Bool :=
  match ids with
  | [] => true
  | x :: xs => !(xs.contains x) && hasUniqueIds xs

def validViewTree (nodes : List ViewNode) : Bool :=
  (nodes.length ≤ maxDeclarativeNodes) &&
  nodes.all validTouchTarget &&
  hasUniqueIds (nodes.map ViewNode.id)

inductive DiffOp where
  | insert (node : ViewNode)
  | update (node : ViewNode)
  | remove (id : Nat)
  deriving DecidableEq, Repr

def findNodeById (nodes : List ViewNode) (id : Nat) : Option ViewNode :=
  nodes.find? (fun n => n.id == id)

def diffNewNodes (oldTree newTree : List ViewNode) : List DiffOp :=
  newTree.filterMap (fun n =>
    match findNodeById oldTree n.id with
    | none => some (.insert n)
    | some o => if o == n then none else some (.update n))

def diffRemovedNodes (oldTree newTree : List ViewNode) : List DiffOp :=
  oldTree.filterMap (fun o =>
    match findNodeById newTree o.id with
    | none => some (.remove o.id)
    | some _ => none)

def computeTreeDiff (oldTree newTree : List ViewNode) : List DiffOp :=
  diffNewNodes oldTree newTree ++ diffRemovedNodes oldTree newTree

def applyDiffOp (tree : List ViewNode) (op : DiffOp) : List ViewNode :=
  match op with
  | .insert n => tree ++ [n]
  | .update n => tree.map (fun m => if m.id == n.id then n else m)
  | .remove id => tree.filter (fun m => m.id != id)

def applyDiff (tree : List ViewNode) (ops : List DiffOp) : List ViewNode :=
  ops.foldl applyDiffOp tree

def commitViewTree (oldTree newTree : List ViewNode) : Option (List ViewNode × List DiffOp) :=
  if validViewTree oldTree && validViewTree newTree then
    some (newTree, computeTreeDiff oldTree newTree)
  else
    none

def hitTestNode (n : ViewNode) (px py : Nat) : Bool :=
  n.interactive && n.enabled && px < n.widthDp && py < n.heightDp

theorem validTouchTarget_interactive_min_dims (n : ViewNode)
    (hi : n.interactive = true) (hv : validTouchTarget n = true) :
    minTouchTargetDp ≤ n.widthDp ∧ minTouchTargetDp ≤ n.heightDp := by
  simp [validTouchTarget, hi] at hv
  exact hv

theorem validTouchTarget_noninteractive_exempt (n : ViewNode)
    (hi : n.interactive = false) :
    validTouchTarget n = true := by
  simp [validTouchTarget, hi]

theorem commitViewTree_rejects_invalid_old_tree (oldTree newTree : List ViewNode)
    (h : validViewTree oldTree = false) :
    commitViewTree oldTree newTree = none := by
  simp [commitViewTree, h]

theorem commitViewTree_rejects_too_many_nodes (oldTree newTree : List ViewNode)
    (h : maxDeclarativeNodes < newTree.length) :
    commitViewTree oldTree newTree = none := by
  have hle : ¬ newTree.length ≤ maxDeclarativeNodes := Nat.not_le.mpr h
  simp [commitViewTree, validViewTree, hle]

theorem commitViewTree_rejects_small_width (oldTree newTree : List ViewNode)
    (n : ViewNode) (hmem : n ∈ newTree) (hi : n.interactive = true)
    (hw : n.widthDp < minTouchTargetDp) :
    commitViewTree oldTree newTree = none := by
  have hbad : validTouchTarget n = false := by
    have hle : ¬ minTouchTargetDp ≤ n.widthDp := Nat.not_le.mpr hw
    simp [validTouchTarget, hi, hle]
  have hall : newTree.all validTouchTarget = false := by
    rw [Bool.eq_false_iff]
    intro ht
    have := List.all_eq_true.mp ht n hmem
    rw [hbad] at this
    exact Bool.false_ne_true this
  simp [commitViewTree, validViewTree, hall]

theorem commitViewTree_rejects_small_height (oldTree newTree : List ViewNode)
    (n : ViewNode) (hmem : n ∈ newTree) (hi : n.interactive = true)
    (hh : n.heightDp < minTouchTargetDp) :
    commitViewTree oldTree newTree = none := by
  have hbad : validTouchTarget n = false := by
    have hle : ¬ minTouchTargetDp ≤ n.heightDp := Nat.not_le.mpr hh
    simp [validTouchTarget, hi, hle]
  have hall : newTree.all validTouchTarget = false := by
    rw [Bool.eq_false_iff]
    intro ht
    have := List.all_eq_true.mp ht n hmem
    rw [hbad] at this
    exact Bool.false_ne_true this
  simp [commitViewTree, validViewTree, hall]

theorem commitViewTree_rejects_duplicate_ids (oldTree newTree : List ViewNode)
    (hdup : hasUniqueIds (newTree.map ViewNode.id) = false) :
    commitViewTree oldTree newTree = none := by
  simp [commitViewTree, validViewTree, hdup]

theorem commitViewTree_success_bounds_and_fitts (oldTree newTree committed : List ViewNode)
    (ops : List DiffOp) (h : commitViewTree oldTree newTree = some (committed, ops)) :
    committed = newTree ∧
    newTree.length ≤ maxDeclarativeNodes ∧
    ∀ n ∈ newTree, n.interactive = true →
      minTouchTargetDp ≤ n.widthDp ∧ minTouchTargetDp ≤ n.heightDp := by
  simp only [commitViewTree] at h
  split at h
  · rename_i hv
    cases h
    simp only [validViewTree, Bool.and_eq_true, decide_eq_true_eq] at hv
    refine ⟨rfl, hv.2.1.1, ?_⟩
    intro n hmem hi
    exact validTouchTarget_interactive_min_dims n hi (List.all_eq_true.mp hv.2.1.2 n hmem)
  · contradiction

private theorem findNodeById_self_of_unique (prefixList suffixList : List ViewNode) (n : ViewNode)
    (huniq : hasUniqueIds ((prefixList ++ n :: suffixList).map ViewNode.id) = true) :
    findNodeById (prefixList ++ n :: suffixList) n.id = some n := by
  induction prefixList with
  | nil =>
    simp [findNodeById]
  | cons p ps ih =>
    simp only [List.cons_append, List.map_cons, hasUniqueIds, Bool.and_eq_true, Bool.not_eq_true'] at huniq
    have hneq : (p.id == n.id) = false := by
      cases heq : (p.id == n.id) with
      | false => rfl
      | true =>
        have hpeq : p.id = n.id := beq_iff_eq.mp heq
        have hmem : p.id ∈ (ps ++ n :: suffixList).map ViewNode.id := by
          rw [hpeq]
          exact List.mem_map_of_mem (by simp)
        have hcontains : ((ps ++ n :: suffixList).map ViewNode.id).contains p.id = true :=
          List.contains_iff_mem.mpr hmem
        rw [huniq.1] at hcontains
        exact absurd hcontains (by simp)
    simp only [findNodeById, List.cons_append, List.find?_cons, hneq]
    exact ih (by simpa [List.cons_append] using huniq.2)

private theorem findNodeById_of_mem_unique (tree : List ViewNode) (n : ViewNode)
    (huniq : hasUniqueIds (tree.map ViewNode.id) = true) (hmem : n ∈ tree) :
    findNodeById tree n.id = some n := by
  obtain ⟨pre, suf, heq⟩ := List.append_of_mem hmem
  rw [heq] at huniq ⊢
  exact findNodeById_self_of_unique pre suf n huniq

private theorem findNodeById_some_id (tree : List ViewNode) (id : Nat) (n : ViewNode)
    (h : findNodeById tree id = some n) :
    n ∈ tree ∧ n.id = id := by
  unfold findNodeById at h
  induction tree with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    split at h
    · rename_i hpred
      cases h
      exact ⟨List.mem_cons_self, beq_iff_eq.mp hpred⟩
    · have ⟨hm, hid⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hm, hid⟩

private theorem findNodeById_append_some (l1 l2 : List ViewNode) (id : Nat) (n : ViewNode)
    (h : findNodeById l1 id = some n) :
    findNodeById (l1 ++ l2) id = some n := by
  unfold findNodeById at *
  simp [List.find?_append, h]

private theorem findNodeById_append_none (l1 l2 : List ViewNode) (id : Nat)
    (h : findNodeById l1 id = none) :
    findNodeById (l1 ++ l2) id = findNodeById l2 id := by
  unfold findNodeById at *
  simp [List.find?_append, h]

private theorem findNodeById_map_update_eq (tree : List ViewNode) (n : ViewNode) :
    ∀ k, findNodeById (applyDiffOp tree (.update n)) k =
      if k == n.id then
        match findNodeById tree n.id with
        | some _ => some n
        | none => none
      else findNodeById tree k := by
  intro k
  induction tree with
  | nil =>
    simp [applyDiffOp, findNodeById]
  | cons x xs ih =>
    simp only [applyDiffOp, List.map_cons, findNodeById, List.find?_cons]
    by_cases hxn : (x.id == n.id) = true
    · have hxeq : x.id = n.id := beq_iff_eq.mp hxn
      simp only [hxn, ↓reduceIte]
      by_cases hkn : (k == n.id) = true
      · have hkeq : k = n.id := beq_iff_eq.mp hkn
        simp [hkeq]
      · have hne : k ≠ n.id := fun heq => hkn (beq_iff_eq.mpr heq)
        have hnx : (n.id == k) = false := beq_false_of_ne (Ne.symm hne)
        have hxk : (x.id == k) = false := beq_false_of_ne (fun heq => hne (heq.symm.trans hxeq))
        simp only [hkn, hnx, hxk, Bool.false_eq_true, ↓reduceIte]
        have hih := ih
        simpa [applyDiffOp, findNodeById, hkn] using hih
    · have hxn_ne : x.id ≠ n.id := fun heq => hxn (beq_iff_eq.mpr heq)
      simp only [hxn, Bool.false_eq_true, ↓reduceIte]
      by_cases hxk : (x.id == k) = true
      · have hkn : (k == n.id) = false := beq_false_of_ne (fun heq => hxn_ne ((beq_iff_eq.mp hxk).trans heq))
        simp [hxk, hkn]
      · simp only [hxk]
        simpa [applyDiffOp, findNodeById] using ih

private theorem findNodeById_filter_ne (tree : List ViewNode) (remId k : Nat) :
    findNodeById (applyDiffOp tree (.remove remId)) k =
      if k == remId then none else findNodeById tree k := by
  induction tree with
  | nil =>
    simp [applyDiffOp, findNodeById]
  | cons x xs ih =>
    by_cases hxr : (x.id == remId) = true
    · have hxeq : x.id = remId := beq_iff_eq.mp hxr
      have hbne : (x.id != remId) = false := by simp [bne, hxr]
      simp only [applyDiffOp, List.filter_cons, hbne, Bool.false_eq_true, ↓reduceIte]
      by_cases hkr : (k == remId) = true
      · simpa [applyDiffOp, findNodeById, hkr] using ih
      · have hxk : (x.id == k) = false := beq_false_of_ne (fun heq => hkr (beq_iff_eq.mpr (heq.symm.trans hxeq)))
        simp only [findNodeById, List.find?_cons, hxk, hkr, Bool.false_eq_true, ↓reduceIte]
        simpa [applyDiffOp, findNodeById, hkr] using ih
    · have hbne : (x.id != remId) = true := by simp [bne, hxr]
      simp only [applyDiffOp, List.filter_cons, hbne, ↓reduceIte, findNodeById, List.find?_cons]
      by_cases hxk : (x.id == k) = true
      · have hkr : (k == remId) = false := beq_false_of_ne (fun heq => hxr (beq_iff_eq.mpr ((beq_iff_eq.mp hxk).trans heq)))
        simp [hxk, hkr]
      · simp only [hxk]
        simpa [applyDiffOp, findNodeById] using ih

private theorem applyDiff_foldl_remove_mem
    (ops : List DiffOp) (tree : List ViewNode) (k : Nat)
    (honlyRemove : ∀ op ∈ ops, ∃ rid, op = .remove rid) :
    findNodeById (applyDiff tree ops) k =
      if DiffOp.remove k ∈ ops then none else findNodeById tree k := by
  induction ops generalizing tree with
  | nil => simp [applyDiff]
  | cons op rest ih =>
    rcases honlyRemove op (by simp) with ⟨rid, rfl⟩
    change findNodeById (applyDiff (applyDiffOp tree (.remove rid)) rest) k = _
    rw [ih (applyDiffOp tree (.remove rid)) (fun o ho => honlyRemove o (List.mem_cons_of_mem _ ho))]
    rw [findNodeById_filter_ne tree rid k]
    by_cases hmem : DiffOp.remove k ∈ rest
    · simp [hmem]
    · by_cases hk : k = rid
      · subst hk; simp [hmem]
      · have hbf : (k == rid) = false := beq_false_of_ne hk
        simp [hmem, hbf, hk]

private theorem applyDiff_preserves_id_if_disjoint
    (ops : List DiffOp) (t : List ViewNode) (target : ViewNode)
    (ht : findNodeById t target.id = some target)
    (hdisj : ∀ op ∈ ops, match op with | .insert m => m.id ≠ target.id | .update m => m.id ≠ target.id | .remove rid => rid ≠ target.id) :
    findNodeById (applyDiff t ops) target.id = some target := by
  induction ops generalizing t with
  | nil => exact ht
  | cons op rest ih =>
    apply ih
    · have hop := hdisj op (by simp)
      cases op with
      | insert m => exact findNodeById_append_some t [m] target.id target ht
      | update m =>
        rw [findNodeById_map_update_eq t m target.id]
        have hne : (target.id == m.id) = false := beq_false_of_ne (Ne.symm hop)
        simp [hne, ht]
      | remove rid =>
        rw [findNodeById_filter_ne t rid target.id]
        have hne : (target.id == rid) = false := beq_false_of_ne (Ne.symm hop)
        simp [hne, ht]
    · intro op' hop'
      exact hdisj op' (List.mem_cons_of_mem op hop')

private theorem findNodeById_applyDiff_diffNewNodes
    (oldTree slice : List ViewNode) :
    ∀ (cur : List ViewNode),
      hasUniqueIds (slice.map ViewNode.id) = true →
      (∀ k n, findNodeById slice k = some n → findNodeById cur k = findNodeById oldTree k) →
      ∀ k,
        findNodeById (applyDiff cur (diffNewNodes oldTree slice)) k =
          match findNodeById slice k with
          | some n => some n
          | none => findNodeById cur k := by
  induction slice with
  | nil =>
    intro cur _ _ k
    simp [diffNewNodes, applyDiff, findNodeById]
  | cons x xs ih =>
    intro cur huniq hagree k
    simp only [List.map_cons, hasUniqueIds, Bool.and_eq_true, Bool.not_eq_true'] at huniq
    have hxNotInXs : findNodeById xs x.id = none := by
      cases hf : findNodeById xs x.id with
      | none => rfl
      | some m =>
        have ⟨hmem, hid⟩ := findNodeById_some_id xs x.id m hf
        have hcontains : (xs.map ViewNode.id).contains x.id = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨m, hmem, hid⟩)
        rw [huniq.1] at hcontains
        cases hcontains
    have hdisjXs : ∀ op ∈ diffNewNodes oldTree xs,
        match op with | .insert m => m.id ≠ x.id | .update m => m.id ≠ x.id | .remove rid => rid ≠ x.id := by
      intro op hop
      unfold diffNewNodes at hop
      rw [List.mem_filterMap] at hop
      rcases hop with ⟨m, hm, hmo⟩
      have hne : m.id ≠ x.id := by
        intro heq
        have hcontains : (xs.map ViewNode.id).contains x.id = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨m, hm, heq⟩)
        rw [huniq.1] at hcontains
        cases hcontains
      cases hmo' : findNodeById oldTree m.id with
      | none =>
        rw [hmo'] at hmo
        simp only [Option.some.injEq] at hmo
        subst hmo; exact hne
      | some o =>
        rw [hmo'] at hmo
        by_cases hbeq : (o == m) = true
        · simp [hbeq] at hmo
        · simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmo
          subst hmo; exact hne
    have finishStep : ∀ cur',
        findNodeById cur' x.id = some x →
        (∀ j, j ≠ x.id → findNodeById cur' j = findNodeById cur j) →
        findNodeById (applyDiff cur' (diffNewNodes oldTree xs)) k =
          match findNodeById (x :: xs) k with
          | some n => some n
          | none => findNodeById cur k := by
      intro cur' hxCur' hother
      by_cases hkx : k = x.id
      · subst hkx
        have hhead : findNodeById (x :: xs) x.id = some x := by simp [findNodeById]
        rw [hhead]
        exact applyDiff_preserves_id_if_disjoint (diffNewNodes oldTree xs) cur' x hxCur' hdisjXs
      · have hxk : (x.id == k) = false := beq_false_of_ne (Ne.symm hkx)
        have hslice : findNodeById (x :: xs) k = findNodeById xs k := by
          simp [findNodeById, hxk]
        rw [hslice]
        rw [ih cur' huniq.2 (fun j n hj => by
          have hjx : j ≠ x.id := by intro heq; subst heq; rw [hxNotInXs] at hj; cases hj
          rw [hother j hjx]
          exact hagree j n (by
            have hxj : (x.id == j) = false := beq_false_of_ne (Ne.symm hjx)
            simpa [findNodeById, List.find?_cons, hxj] using hj)) k]
        cases findNodeById xs k with
        | some n => rfl
        | none => exact hother k hkx
    have hxAgree : findNodeById cur x.id = findNodeById oldTree x.id :=
      hagree x.id x (by simp [findNodeById])
    simp only [diffNewNodes, List.filterMap_cons]
    cases hold : findNodeById oldTree x.id with
    | none =>
      change findNodeById (applyDiff (applyDiffOp cur (.insert x)) (diffNewNodes oldTree xs)) k = _
      have hxNoneCur : findNodeById cur x.id = none := hxAgree.trans hold
      apply finishStep (applyDiffOp cur (.insert x))
      · rw [applyDiffOp, findNodeById_append_none cur [x] x.id hxNoneCur]
        simp [findNodeById]
      · intro j hjx
        cases hc : findNodeById cur j with
        | some v => exact findNodeById_append_some cur [x] j v hc
        | none =>
          rw [applyDiffOp, findNodeById_append_none cur [x] j hc]
          simp [findNodeById, beq_false_of_ne (Ne.symm hjx)]
    | some o =>
      by_cases heq : (o == x) = true
      · have hox : o = x := beq_iff_eq.mp heq
        subst hox
        simp only [heq, ↓reduceIte]
        exact finishStep cur (hxAgree.trans hold) (fun _ _ => rfl)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        change findNodeById (applyDiff (applyDiffOp cur (.update x)) (diffNewNodes oldTree xs)) k = _
        have hxCur : findNodeById cur x.id = some o := hxAgree.trans hold
        apply finishStep (applyDiffOp cur (.update x))
        · rw [findNodeById_map_update_eq cur x x.id]
          simp [hxCur]
        · intro j hjx
          rw [findNodeById_map_update_eq cur x j]
          simp [beq_false_of_ne hjx]

private theorem diffNewNodes_preserves_old_unchanged
    (oldTree newTree : List ViewNode)
    (huniqNew : hasUniqueIds (newTree.map ViewNode.id) = true) :
    ∀ k, findNodeById (applyDiff oldTree (diffNewNodes oldTree newTree)) k =
      match findNodeById newTree k with
      | some n => some n
      | none => findNodeById oldTree k :=
  findNodeById_applyDiff_diffNewNodes oldTree newTree oldTree huniqNew (fun _ _ _ => rfl)

theorem applyDiff_computeTreeDiff_sound (oldTree newTree : List ViewNode)
    (_huniqOld : hasUniqueIds (oldTree.map ViewNode.id) = true)
    (huniqNew : hasUniqueIds (newTree.map ViewNode.id) = true) :
    ∀ k, findNodeById (applyDiff oldTree (computeTreeDiff oldTree newTree)) k =
      findNodeById newTree k := by
  intro k
  unfold computeTreeDiff applyDiff
  rw [List.foldl_append]
  have hmid : ∀ j, findNodeById (applyDiff oldTree (diffNewNodes oldTree newTree)) j =
      match findNodeById newTree j with
      | some n => some n
      | none => findNodeById oldTree j :=
    diffNewNodes_preserves_old_unchanged oldTree newTree huniqNew
  have honly : ∀ op ∈ diffRemovedNodes oldTree newTree, ∃ rid, op = .remove rid := by
    intro op hop
    unfold diffRemovedNodes at hop
    rw [List.mem_filterMap] at hop
    rcases hop with ⟨o, _, ho⟩
    cases hf : findNodeById newTree o.id with
    | none => simp only [hf, Option.some.injEq] at ho; exact ⟨o.id, ho.symm⟩
    | some _ => simp [hf] at ho
  change findNodeById (applyDiff (applyDiff oldTree (diffNewNodes oldTree newTree)) (diffRemovedNodes oldTree newTree)) k = _
  rw [applyDiff_foldl_remove_mem _ _ k honly, hmid k]
  cases hn : findNodeById newTree k with
  | some n =>
    have hnotmem : DiffOp.remove k ∉ diffRemovedNodes oldTree newTree := by
      intro hmem
      unfold diffRemovedNodes at hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨o, _, ho⟩
      cases hf : findNodeById newTree o.id with
      | none =>
        simp only [hf, Option.some.injEq] at ho
        cases ho
        rw [hn] at hf
        cases hf
      | some _ => simp [hf] at ho
    simp [hnotmem]
  | none =>
    cases ho : findNodeById oldTree k with
    | none => simp
    | some o =>
      have ⟨homem, hoid⟩ := findNodeById_some_id oldTree k o ho
      have hmem : DiffOp.remove k ∈ diffRemovedNodes oldTree newTree := by
        unfold diffRemovedNodes
        rw [List.mem_filterMap]
        exact ⟨o, homem, by simp [hoid, hn]⟩
      simp [hmem]

private theorem diffNewNodes_self_eq_nil (full rem : List ViewNode)
    (hmem : ∀ n ∈ rem, findNodeById full n.id = some n) :
    rem.filterMap (fun n =>
      match findNodeById full n.id with
      | none => some (DiffOp.insert n)
      | some o => if o == n then none else some (DiffOp.update n)) = [] := by
  induction rem with
  | nil => rfl
  | cons x xs ih =>
    have hx : findNodeById full x.id = some x := hmem x (by simp)
    simp only [List.filterMap_cons, hx, beq_self_eq_true, ↓reduceIte]
    exact ih (fun n hn => hmem n (by simp [hn]))

private theorem diffRemovedNodes_self_eq_nil (full rem : List ViewNode)
    (hmem : ∀ o ∈ rem, findNodeById full o.id = some o) :
    rem.filterMap (fun o =>
      match findNodeById full o.id with
      | none => some (DiffOp.remove o.id)
      | some _ => none) = [] := by
  induction rem with
  | nil => rfl
  | cons x xs ih =>
    have hx : findNodeById full x.id = some x := hmem x (by simp)
    simp only [List.filterMap_cons, hx]
    exact ih (fun o ho => hmem o (by simp [ho]))

theorem computeTreeDiff_self_empty (tree : List ViewNode)
    (huniq : hasUniqueIds (tree.map ViewNode.id) = true) :
    computeTreeDiff tree tree = [] := by
  have hall : ∀ n ∈ tree, findNodeById tree n.id = some n :=
    fun n hn => findNodeById_of_mem_unique tree n huniq hn
  unfold computeTreeDiff diffNewNodes diffRemovedNodes
  rw [diffNewNodes_self_eq_nil tree tree hall, diffRemovedNodes_self_eq_nil tree tree hall]
  rfl

theorem computeTreeDiff_length_bounded (oldTree newTree : List ViewNode) :
    (computeTreeDiff oldTree newTree).length ≤ newTree.length + oldTree.length := by
  unfold computeTreeDiff diffNewNodes diffRemovedNodes
  rw [List.length_append]
  have h1 := List.length_filterMap_le (fun n =>
    match findNodeById oldTree n.id with
    | none => some (DiffOp.insert n)
    | some o => if o == n then none else some (DiffOp.update n)) newTree
  have h2 := List.length_filterMap_le (fun o =>
    match findNodeById newTree o.id with
    | none => some (DiffOp.remove o.id)
    | some _ => none) oldTree
  omega

theorem commitViewTree_diff_length_bounded (oldTree newTree committed : List ViewNode)
    (ops : List DiffOp)
    (h : commitViewTree oldTree newTree = some (committed, ops)) :
    ops.length ≤ 2 * maxDeclarativeNodes := by
  simp only [commitViewTree] at h
  split at h
  · rename_i hv
    cases h
    simp only [validViewTree, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hb := computeTreeDiff_length_bounded oldTree newTree
    omega
  · contradiction

theorem computeTreeDiff_emits_insert_for_new_id (oldTree newTree : List ViewNode)
    (n : ViewNode) (hmem : n ∈ newTree) (hnone : findNodeById oldTree n.id = none) :
    DiffOp.insert n ∈ computeTreeDiff oldTree newTree := by
  unfold computeTreeDiff diffNewNodes
  apply List.mem_append_left
  rw [List.mem_filterMap]
  exact ⟨n, hmem, by simp [hnone]⟩

theorem computeTreeDiff_emits_remove_for_deleted_id (oldTree newTree : List ViewNode)
    (o : ViewNode) (hmem : o ∈ oldTree) (hnone : findNodeById newTree o.id = none) :
    DiffOp.remove o.id ∈ computeTreeDiff oldTree newTree := by
  unfold computeTreeDiff diffRemovedNodes
  apply List.mem_append_right
  rw [List.mem_filterMap]
  exact ⟨o, hmem, by simp [hnone]⟩

theorem computeTreeDiff_emits_update_for_changed_node (oldTree newTree : List ViewNode)
    (n o : ViewNode) (hmem : n ∈ newTree)
    (hfind : findNodeById oldTree n.id = some o) (hne : o ≠ n) :
    DiffOp.update n ∈ computeTreeDiff oldTree newTree := by
  have hbeq : (o == n) = false := beq_false_of_ne hne
  unfold computeTreeDiff diffNewNodes
  apply List.mem_append_left
  rw [List.mem_filterMap]
  exact ⟨n, hmem, by simp [hfind, hbeq]⟩

theorem computeTreeDiff_omits_unchanged_node (oldTree newTree : List ViewNode)
    (n : ViewNode)
    (hfindOld : findNodeById oldTree n.id = some n)
    (hfindNew : findNodeById newTree n.id = some n) :
    DiffOp.update n ∉ computeTreeDiff oldTree newTree ∧
    DiffOp.insert n ∉ computeTreeDiff oldTree newTree ∧
    DiffOp.remove n.id ∉ computeTreeDiff oldTree newTree := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    unfold computeTreeDiff at hmem
    cases List.mem_append.mp hmem with
    | inl hnew =>
      unfold diffNewNodes at hnew
      rw [List.mem_filterMap] at hnew
      rcases hnew with ⟨m, _, hm⟩
      cases hf : findNodeById oldTree m.id with
      | none => simp [hf] at hm
      | some o =>
        simp only [hf] at hm
        split at hm
        · contradiction
        · rename_i hne
          cases hm
          rw [hfindOld] at hf
          cases hf
          simp at hne
    | inr hrem =>
      unfold diffRemovedNodes at hrem
      rw [List.mem_filterMap] at hrem
      rcases hrem with ⟨o, _, ho⟩
      cases hf : findNodeById newTree o.id <;> simp [hf] at ho
  · intro hmem
    unfold computeTreeDiff at hmem
    cases List.mem_append.mp hmem with
    | inl hnew =>
      unfold diffNewNodes at hnew
      rw [List.mem_filterMap] at hnew
      rcases hnew with ⟨m, _, hm⟩
      cases hf : findNodeById oldTree m.id with
      | none =>
        simp only [hf] at hm
        cases hm
        rw [hfindOld] at hf
        contradiction
      | some o =>
        simp only [hf] at hm
        split at hm <;> simp at hm
    | inr hrem =>
      unfold diffRemovedNodes at hrem
      rw [List.mem_filterMap] at hrem
      rcases hrem with ⟨o, _, ho⟩
      cases hf : findNodeById newTree o.id <;> simp [hf] at ho
  · intro hmem
    unfold computeTreeDiff at hmem
    cases List.mem_append.mp hmem with
    | inl hnew =>
      unfold diffNewNodes at hnew
      rw [List.mem_filterMap] at hnew
      rcases hnew with ⟨m, _, hm⟩
      cases hf : findNodeById oldTree m.id with
      | none => simp [hf] at hm
      | some o =>
        simp only [hf] at hm
        split at hm <;> simp at hm
    | inr hrem =>
      unfold diffRemovedNodes at hrem
      rw [List.mem_filterMap] at hrem
      rcases hrem with ⟨o, _, ho⟩
      cases hf : findNodeById newTree o.id with
      | none =>
        simp only [hf, Option.some.injEq] at ho
        injection ho with hEq
        rw [hEq, hfindNew] at hf
        cases hf
      | some _ => simp [hf] at ho

theorem hitTestNode_full_48x48_guaranteed_for_valid_target (n : ViewNode)
    (hi : n.interactive = true) (he : n.enabled = true) (hv : validTouchTarget n = true)
    (px py : Nat) (hpx : px < minTouchTargetDp) (hpy : py < minTouchTargetDp) :
    hitTestNode n px py = true := by
  have hd := validTouchTarget_interactive_min_dims n hi hv
  simp only [hitTestNode, hi, he, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem witness_attack_sub_48dp_button_rejected :
    let smallBtn : ViewNode :=
      { id := 1, interactive := true, widthDp := 47, heightDp := 48, labelHash := 10, enabled := true }
    commitViewTree [] [smallBtn] = none := by
  decide

theorem witness_attack_node_budget_overflow_rejected :
    let nodes := (List.range 65).map (fun i =>
      { id := i, interactive := false, widthDp := 10, heightDp := 10, labelHash := 0, enabled := true })
    commitViewTree [] nodes = none := by
  decide

theorem witness_attack_duplicate_id_rejected :
    let n1 : ViewNode :=
      { id := 1, interactive := true, widthDp := 48, heightDp := 48, labelHash := 1, enabled := true }
    let n2 : ViewNode :=
      { id := 1, interactive := true, widthDp := 56, heightDp := 56, labelHash := 2, enabled := true }
    commitViewTree [] [n1, n2] = none := by
  decide

theorem witness_minimal_diff_single_update :
    let n1 : ViewNode :=
      { id := 1, interactive := true, widthDp := 48, heightDp := 48, labelHash := 100, enabled := true }
    let n2 : ViewNode :=
      { id := 2, interactive := false, widthDp := 200, heightDp := 24, labelHash := 200, enabled := true }
    let n2' : ViewNode :=
      { id := 2, interactive := false, widthDp := 200, heightDp := 24, labelHash := 201, enabled := true }
    let n3 : ViewNode :=
      { id := 3, interactive := true, widthDp := 64, heightDp := 48, labelHash := 300, enabled := true }
    commitViewTree [n1, n2, n3] [n1, n2', n3] = some ([n1, n2', n3], [DiffOp.update n2']) := by
  decide

structure EmergencyDialerState64 where
  lockState : LockState
  activeCall : Bool
  activeIsEmergency : Bool
  activeNumberCode : BitVec 32
  queuedNormalCount : Nat
  deriving DecidableEq

def isEmergencyNumberCode32 (code : BitVec 32) : Bool :=
  code == BitVec.ofNat 32 112 || code == BitVec.ofNat 32 911 || code == BitVec.ofNat 32 999

def emergencySetLockStateVerified64
    (st : EmergencyDialerState64) (nextLock : LockState) (unlockVerified : Bool) :
    Option EmergencyDialerState64 :=
  if st.lockState == .emergencyWiped then
    none
  else if nextLock == .unlocked && !unlockVerified then
    none
  else if nextLock != .unlocked then
    let clearedNormal := if st.activeCall && !st.activeIsEmergency then false else st.activeCall
    some { st with lockState := nextLock, activeCall := clearedNormal, queuedNormalCount := 0 }
  else
    some { st with lockState := .unlocked }

def emergencyPlaceCall64
    (st : EmergencyDialerState64) (isEmergencyReq : Bool) (numberCode : BitVec 32) :
    Option EmergencyDialerState64 :=
  let emerg := isEmergencyReq || isEmergencyNumberCode32 numberCode
  if emerg then
    if !isEmergencyNumberCode32 numberCode then
      none
    else if st.activeCall && st.activeIsEmergency then
      some { st with queuedNormalCount := 0 }
    else
      some { st with activeCall := true, activeIsEmergency := true, activeNumberCode := numberCode, queuedNormalCount := 0 }
  else
    if st.lockState != .unlocked then
      none
    else if st.activeCall && st.activeIsEmergency then
      none
    else if st.activeCall then
      some { st with queuedNormalCount := st.queuedNormalCount + 1 }
    else
      some { st with activeCall := true, activeIsEmergency := false, activeNumberCode := numberCode }

def endEmergencyCallChecked64
    (st : EmergencyDialerState64) (callerAuthorized : Bool) : Option EmergencyDialerState64 :=
  if !callerAuthorized then
    none
  else if st.activeCall && st.activeIsEmergency then
    some { st with activeCall := false, activeIsEmergency := false, activeNumberCode := BitVec.ofNat 32 0, queuedNormalCount := 0 }
  else
    some st

theorem emergencySetLockStateVerified64_wiped_latch_irreversible
    (st : EmergencyDialerState64) (nextLock : LockState) (auth : Bool)
    (hWiped : st.lockState = .emergencyWiped) :
    emergencySetLockStateVerified64 st nextLock auth = none := by
  simp [emergencySetLockStateVerified64, hWiped]

theorem endEmergencyCallChecked64_rejects_unauthorized
    (st : EmergencyDialerState64) :
    endEmergencyCallChecked64 st false = none := by
  rfl

theorem trackB_emergency_toolkit_exploit_rejections :
    let wipedSt : EmergencyDialerState64 :=
      { lockState := .emergencyWiped, activeCall := true, activeIsEmergency := true,
        activeNumberCode := BitVec.ofNat 32 112, queuedNormalCount := 0 }
    emergencySetLockStateVerified64 wipedSt .unlocked true = none ∧
      emergencyPlaceCall64 wipedSt false (BitVec.ofNat 32 5551234) = none ∧
      emergencyPlaceCall64 { wipedSt with lockState := .unlocked, queuedNormalCount := 2 } true (BitVec.ofNat 32 911) =
        some { lockState := .unlocked, activeCall := true, activeIsEmergency := true,
               activeNumberCode := BitVec.ofNat 32 112, queuedNormalCount := 0 } ∧
      endEmergencyCallChecked64 wipedSt false = none := by
  decide

end BracePocket
