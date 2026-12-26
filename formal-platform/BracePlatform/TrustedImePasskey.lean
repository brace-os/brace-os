set_option autoImplicit false

namespace BracePlatform

def imeFieldNormal : Nat := 0
def imeFieldPasswordPin : Nat := 1
def imeFieldPrivateIncognito : Nat := 2
def maxImeBufferChars : Nat := 128
def imeAllowedNetCaps : Nat := 0
def autofillMinDwellMs : Nat := 250
def passkeyCoseAlgMlDsa87 : Int := -50

def maxImeDictEntries : Nat := 64

inductive PasskeyCoseDecision where
  | ok
  | errClassicalCryptoForbidden
  deriving DecidableEq, Repr

def verifyPasskeyCoseAlgCnsa2 (algId : Int) : PasskeyCoseDecision :=
  if algId == passkeyCoseAlgMlDsa87 then
    PasskeyCoseDecision.ok
  else
    PasskeyCoseDecision.errClassicalCryptoForbidden

theorem passkeyCoseAlgMlDsa87_eq : passkeyCoseAlgMlDsa87 = -50 := rfl

theorem verifyPasskeyCoseAlgCnsa2_accept_iff (algId : Int) :
    verifyPasskeyCoseAlgCnsa2 algId = PasskeyCoseDecision.ok ↔
      algId = passkeyCoseAlgMlDsa87 := by
  unfold verifyPasskeyCoseAlgCnsa2
  by_cases h : algId = passkeyCoseAlgMlDsa87
  · simp [h]
  · simp [h]

theorem verifyPasskeyCoseAlgCnsa2_rejects_classical (algId : Int)
    (hne : algId ≠ passkeyCoseAlgMlDsa87) :
    verifyPasskeyCoseAlgCnsa2 algId = PasskeyCoseDecision.errClassicalCryptoForbidden := by
  unfold verifyPasskeyCoseAlgCnsa2
  simp [hne]

theorem witness_passkey_rejects_es256_eddsa_rs256 :
    verifyPasskeyCoseAlgCnsa2 passkeyCoseAlgMlDsa87 = PasskeyCoseDecision.ok ∧
    verifyPasskeyCoseAlgCnsa2 (-7) = PasskeyCoseDecision.errClassicalCryptoForbidden ∧
    verifyPasskeyCoseAlgCnsa2 (-8) = PasskeyCoseDecision.errClassicalCryptoForbidden ∧
    verifyPasskeyCoseAlgCnsa2 (-257) = PasskeyCoseDecision.errClassicalCryptoForbidden := by
  decide

inductive FieldKind where
  | normal
  | passwordPin
  | privateIncognito
  deriving DecidableEq, Repr

def FieldKind.toCode (k : FieldKind) : Nat :=
  match k with
  | .normal => imeFieldNormal
  | .passwordPin => imeFieldPasswordPin
  | .privateIncognito => imeFieldPrivateIncognito

def decodeFieldKind (code : Nat) : Option FieldKind :=
  if code == imeFieldNormal then some .normal
  else if code == imeFieldPasswordPin then some .passwordPin
  else if code == imeFieldPrivateIncognito then some .privateIncognito
  else none

def FieldKind.isSensitive (k : FieldKind) : Bool :=
  match k with
  | .normal => false
  | .passwordPin => true
  | .privateIncognito => true

structure ImeSandboxProfile where
  netCaps : Nat
  crossAppIpcAllowed : Bool
  clipboardReadAllowed : Bool
  clipboardWriteAllowed : Bool
  accessibilityLeakAllowed : Bool
  storageWriteAllowed : Bool
  logExportAllowed : Bool
  sharedMemEgressAllowed : Bool
  isolatedUid : Bool
  deriving DecidableEq, Repr

def imeCoreSandboxOk (netCaps : Nat) (crossAppIpcAllowed : Bool) : Bool :=
  netCaps == imeAllowedNetCaps && !crossAppIpcAllowed

def imeSandboxValid (p : ImeSandboxProfile) : Bool :=
  p.netCaps == imeAllowedNetCaps &&
  !p.crossAppIpcAllowed &&
  !p.clipboardReadAllowed &&
  !p.clipboardWriteAllowed &&
  !p.accessibilityLeakAllowed &&
  !p.storageWriteAllowed &&
  !p.logExportAllowed &&
  !p.sharedMemEgressAllowed &&
  p.isolatedUid

def authorizeImeProcess (p : ImeSandboxProfile) : Bool :=
  imeSandboxValid p && imeCoreSandboxOk p.netCaps p.crossAppIpcAllowed

def stripImeNetwork (p : ImeSandboxProfile) : ImeSandboxProfile :=
  { p with
    netCaps := imeAllowedNetCaps
    crossAppIpcAllowed := false
    clipboardReadAllowed := false
    clipboardWriteAllowed := false
    accessibilityLeakAllowed := false
    storageWriteAllowed := false
    logExportAllowed := false
    sharedMemEgressAllowed := false
    isolatedUid := true }

def allZero (buf : List Nat) : Prop :=
  ∀ c, c ∈ buf → c = 0

def allZeroBool (buf : List Nat) : Bool :=
  buf.all (fun c => c == 0)

def zeroizeBuffer (_buf : List Nat) : List Nat :=
  List.replicate maxImeBufferChars 0

def imeCanLearn (field : FieldKind) (userOptIn : Bool) (sandbox : ImeSandboxProfile) : Bool :=
  match field with
  | .normal => userOptIn && authorizeImeProcess sandbox
  | .passwordPin => false
  | .privateIncognito => false

def imeCanLearnCode (fieldCode : Nat) (userOptIn : Bool)
    (netCaps : Nat)
    (crossAppIpcAllowed : Bool)
    (clipboardReadAllowed : Bool)
    (clipboardWriteAllowed : Bool)
    (accessibilityLeakAllowed : Bool)
    (storageWriteAllowed : Bool)
    (logExportAllowed : Bool)
    (sharedMemEgressAllowed : Bool)
    (isolatedUid : Bool) : Bool :=
  let p : ImeSandboxProfile := {
    netCaps := netCaps
    crossAppIpcAllowed := crossAppIpcAllowed
    clipboardReadAllowed := clipboardReadAllowed
    clipboardWriteAllowed := clipboardWriteAllowed
    accessibilityLeakAllowed := accessibilityLeakAllowed
    storageWriteAllowed := storageWriteAllowed
    logExportAllowed := logExportAllowed
    sharedMemEgressAllowed := sharedMemEgressAllowed
    isolatedUid := isolatedUid
  }
  match decodeFieldKind fieldCode with
  | some k => imeCanLearn k userOptIn p
  | none => false

structure ImeSessionState where
  focused : Bool
  activeField : FieldKind
  sandbox : ImeSandboxProfile
  buffer : List Nat
  bufferLen : Nat
  dictionary : List (List Nat)
  learningEnabled : Bool
  compilerFenceIssued : Bool
  fenceCount : Nat
  deriving DecidableEq, Repr

def imeStateWellFormed (s : ImeSessionState) : Prop :=
  s.buffer.length = maxImeBufferChars ∧
  s.bufferLen ≤ maxImeBufferChars ∧
  (∀ i : Nat, (hi : i < s.buffer.length) → s.bufferLen ≤ i → s.buffer[i]'hi = 0) ∧
  (s.focused = false → allZero s.buffer ∧ s.bufferLen = 0 ∧ s.learningEnabled = false ∧ s.compilerFenceIssued = true) ∧
  (s.bufferLen = 0 → s.compilerFenceIssued = true) ∧
  (s.activeField.isSensitive = true → s.learningEnabled = false) ∧
  s.dictionary.length ≤ maxImeDictEntries

def failClosedZeroize (s : ImeSessionState) : ImeSessionState :=
  { s with
    focused := false
    buffer := zeroizeBuffer s.buffer
    bufferLen := 0
    learningEnabled := false
    compilerFenceIssued := true
    fenceCount := s.fenceCount + 1 }

def initialImeState (sandbox : ImeSandboxProfile) : ImeSessionState :=
  { focused := false
    activeField := .normal
    sandbox := sandbox
    buffer := List.replicate maxImeBufferChars 0
    bufferLen := 0
    dictionary := []
    learningEnabled := false
    compilerFenceIssued := true
    fenceCount := 0 }

def focusField (s : ImeSessionState) (field : FieldKind) (userOptIn : Bool) : ImeSessionState :=
  { s with
    focused := true
    activeField := field
    buffer := zeroizeBuffer s.buffer
    bufferLen := 0
    learningEnabled := imeCanLearn field userOptIn s.sandbox
    compilerFenceIssued := true
    fenceCount := s.fenceCount + 1 }

def imePushChar (s : ImeSessionState) (ch : Nat) : ImeSessionState :=
  if !s.focused then
    failClosedZeroize s
  else if !authorizeImeProcess s.sandbox then
    failClosedZeroize s
  else if s.bufferLen ≥ maxImeBufferChars then
    s
  else
    { s with
      buffer := s.buffer.set s.bufferLen ch
      bufferLen := s.bufferLen + 1
      compilerFenceIssued := false }

def imeCommitWord (s : ImeSessionState) (userOptIn : Bool) : ImeSessionState :=
  if !s.focused then
    failClosedZeroize s
  else if !authorizeImeProcess s.sandbox then
    failClosedZeroize s
  else
    let word := s.buffer.take s.bufferLen
    let newDict :=
      if imeCanLearn s.activeField userOptIn s.sandbox &&
         decide (s.bufferLen > 0) &&
         decide (s.dictionary.length < maxImeDictEntries) then
        word :: s.dictionary
      else
        s.dictionary
    { s with
      buffer := zeroizeBuffer s.buffer
      bufferLen := 0
      dictionary := newDict
      compilerFenceIssued := true
      fenceCount := s.fenceCount + 1 }

def onFocusLoss (s : ImeSessionState) : ImeSessionState :=
  failClosedZeroize s

inductive ImeOp where
  | focus (f : FieldKind) (userOptIn : Bool)
  | push (ch : Nat)
  | commit (userOptIn : Bool)
  | blur
  deriving DecidableEq, Repr

def stepImeOp (s : ImeSessionState) (op : ImeOp) : ImeSessionState :=
  match op with
  | .focus f opt => focusField s f opt
  | .push ch => imePushChar s ch
  | .commit opt => imeCommitWord s opt
  | .blur => onFocusLoss s

structure CredentialRecord where
  rpIdHash : BitVec 384
  appSignerHash : BitVec 384
  credentialId : BitVec 384
  requiresUserPresence : Bool
  requiresUserVerification : Bool
  signCount : Nat
  revoked : Bool
  deriving DecidableEq, Repr

structure AutofillRequest where
  reqRpIdHash : BitVec 384
  reqAppSignerHash : BitVec 384
  reqCredentialId : BitVec 384
  originIsHttps : Bool
  challenge : BitVec 384
  usedChallenges : List (BitVec 384)
  nowMs : Nat
  lastUnobscuredFocusMs : Nat
  userPresent : Bool
  userVerified : Bool
  overlayObscured : Bool
  windowFocused : Bool
  sandbox : ImeSandboxProfile
  imeState : ImeSessionState
  reqSignCount : Nat
  deriving DecidableEq, Repr

inductive AutofillDecision where
  | allow
  | denySandboxViolation
  | denyImeNotFocused
  | denyCredentialRevoked
  | denyInsecureOrigin
  | denyRpIdMismatch
  | denySignerMismatch
  | denyCredentialIdMismatch
  | denyChallengeReplayed
  | denySignCountRegression
  | denyWindowUnfocused
  | denyOverlayObscured
  | denyTapjackDwell
  | denyUserNotPresent
  | denyUserNotVerified
  deriving DecidableEq, Repr

def derivedDwellMs (req : AutofillRequest) : Nat :=
  if req.nowMs ≥ req.lastUnobscuredFocusMs then
    req.nowMs - req.lastUnobscuredFocusMs
  else
    0

def verifyPasskeyOrigin (cred : CredentialRecord) (reqRpIdHash reqAppSignerHash reqCredId : BitVec 384) : Bool :=
  cred.rpIdHash != 0#384 &&
  cred.rpIdHash == reqRpIdHash &&
  cred.appSignerHash != 0#384 &&
  cred.appSignerHash == reqAppSignerHash &&
  cred.credentialId != 0#384 &&
  cred.credentialId == reqCredId

def verifyAntiTapjack (dwellMs : Nat) (overlayObscured : Bool) (windowFocused : Bool) : Bool :=
  decide (dwellMs ≥ autofillMinDwellMs) && !overlayObscured && windowFocused

def decideAutofill (cred : CredentialRecord) (req : AutofillRequest) : AutofillDecision :=
  if !authorizeImeProcess req.sandbox || !authorizeImeProcess req.imeState.sandbox then
    .denySandboxViolation
  else if !req.imeState.focused then
    .denyImeNotFocused
  else if cred.revoked then
    .denyCredentialRevoked
  else if !req.originIsHttps then
    .denyInsecureOrigin
  else if cred.rpIdHash == 0#384 || cred.rpIdHash != req.reqRpIdHash then
    .denyRpIdMismatch
  else if cred.appSignerHash == 0#384 || cred.appSignerHash != req.reqAppSignerHash then
    .denySignerMismatch
  else if cred.credentialId == 0#384 || cred.credentialId != req.reqCredentialId then
    .denyCredentialIdMismatch
  else if req.challenge == 0#384 || req.usedChallenges.contains req.challenge then
    .denyChallengeReplayed
  else if req.reqSignCount ≤ cred.signCount then
    .denySignCountRegression
  else if !req.windowFocused then
    .denyWindowUnfocused
  else if req.overlayObscured then
    .denyOverlayObscured
  else if derivedDwellMs req < autofillMinDwellMs then
    .denyTapjackDwell
  else if !req.userPresent then
    .denyUserNotPresent
  else if cred.requiresUserVerification && !req.userVerified then
    .denyUserNotVerified
  else
    .allow

def authorizeAutofill (cred : CredentialRecord) (req : AutofillRequest) : Bool :=
  match decideAutofill cred req with
  | .allow => true
  | _ => false

def autofillStrictGate (cred : CredentialRecord) (req : AutofillRequest) : Bool :=
  authorizeImeProcess req.sandbox &&
  authorizeImeProcess req.imeState.sandbox &&
  req.imeState.focused &&
  !cred.revoked &&
  req.originIsHttps &&
  verifyPasskeyOrigin cred req.reqRpIdHash req.reqAppSignerHash req.reqCredentialId &&
  (req.challenge != 0#384 && !req.usedChallenges.contains req.challenge) &&
  decide (req.reqSignCount > cred.signCount) &&
  verifyAntiTapjack (derivedDwellMs req) req.overlayObscured req.windowFocused &&
  req.userPresent &&
  (!cred.requiresUserVerification || req.userVerified)

def consumeAutofill (cred : CredentialRecord) (req : AutofillRequest) :
    AutofillDecision × CredentialRecord × List (BitVec 384) :=
  match decideAutofill cred req with
  | .allow => (.allow, { cred with signCount := req.reqSignCount }, req.challenge :: req.usedChallenges)
  | other => (other, cred, req.usedChallenges)

def validImeSandbox : ImeSandboxProfile :=
  { netCaps := 0
    crossAppIpcAllowed := false
    clipboardReadAllowed := false
    clipboardWriteAllowed := false
    accessibilityLeakAllowed := false
    storageWriteAllowed := false
    logExportAllowed := false
    sharedMemEgressAllowed := false
    isolatedUid := true }

def sampleFocusedIme : ImeSessionState :=
  focusField (initialImeState validImeSandbox) .normal false

def sampleCred : CredentialRecord :=
  { rpIdHash := 0xCAFEBABE#384
    appSignerHash := 0xDEADBEEF#384
    credentialId := 42#384
    requiresUserPresence := true
    requiresUserVerification := true
    signCount := 10
    revoked := false }

def sampleValidReq : AutofillRequest :=
  { reqRpIdHash := 0xCAFEBABE#384
    reqAppSignerHash := 0xDEADBEEF#384
    reqCredentialId := 42#384
    originIsHttps := true
    challenge := 0x11223344#384
    usedChallenges := []
    nowMs := 1250
    lastUnobscuredFocusMs := 1000
    userPresent := true
    userVerified := true
    overlayObscured := false
    windowFocused := true
    sandbox := validImeSandbox
    imeState := sampleFocusedIme
    reqSignCount := 11 }

theorem imeFieldNormal_eq : imeFieldNormal = 0 := rfl
theorem imeFieldPasswordPin_eq : imeFieldPasswordPin = 1 := rfl
theorem imeFieldPrivateIncognito_eq : imeFieldPrivateIncognito = 2 := rfl
theorem maxImeBufferChars_eq : maxImeBufferChars = 128 := rfl
theorem imeAllowedNetCaps_eq : imeAllowedNetCaps = 0 := rfl
theorem autofillMinDwellMs_eq : autofillMinDwellMs = 250 := rfl

theorem fieldCodes_pairwise_distinct :
    imeFieldNormal ≠ imeFieldPasswordPin ∧
    imeFieldNormal ≠ imeFieldPrivateIncognito ∧
    imeFieldPasswordPin ≠ imeFieldPrivateIncognito := by
  decide

theorem decodeFieldKind_roundtrip (k : FieldKind) :
    decodeFieldKind k.toCode = some k := by
  cases k <;> rfl

theorem decodeFieldKind_unknown_none (code : Nat)
    (h0 : code ≠ imeFieldNormal)
    (h1 : code ≠ imeFieldPasswordPin)
    (h2 : code ≠ imeFieldPrivateIncognito) :
    decodeFieldKind code = none := by
  unfold decodeFieldKind
  simp [h0, h1, h2]

theorem authorizeImeProcess_iff (p : ImeSandboxProfile) :
    authorizeImeProcess p = true ↔
      p.netCaps = imeAllowedNetCaps ∧
      p.crossAppIpcAllowed = false ∧
      p.clipboardReadAllowed = false ∧
      p.clipboardWriteAllowed = false ∧
      p.accessibilityLeakAllowed = false ∧
      p.storageWriteAllowed = false ∧
      p.logExportAllowed = false ∧
      p.sharedMemEgressAllowed = false ∧
      p.isolatedUid = true := by
  unfold authorizeImeProcess imeSandboxValid imeCoreSandboxOk
  cases p
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
           h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, ⟨h1, h2⟩⟩

theorem stripImeNetwork_valid (p : ImeSandboxProfile) :
    authorizeImeProcess (stripImeNetwork p) = true := by
  unfold authorizeImeProcess imeSandboxValid imeCoreSandboxOk stripImeNetwork imeAllowedNetCaps
  rfl

theorem attack_egress_vectors_all_rejected :
    authorizeImeProcess { validImeSandbox with netCaps := 1 } = false ∧
    authorizeImeProcess { validImeSandbox with crossAppIpcAllowed := true } = false ∧
    authorizeImeProcess { validImeSandbox with clipboardReadAllowed := true } = false ∧
    authorizeImeProcess { validImeSandbox with clipboardWriteAllowed := true } = false ∧
    authorizeImeProcess { validImeSandbox with accessibilityLeakAllowed := true } = false ∧
    authorizeImeProcess { validImeSandbox with storageWriteAllowed := true } = false ∧
    authorizeImeProcess { validImeSandbox with logExportAllowed := true } = false ∧
    authorizeImeProcess { validImeSandbox with sharedMemEgressAllowed := true } = false ∧
    authorizeImeProcess { validImeSandbox with isolatedUid := false } = false := by
  decide

theorem sensitive_field_never_learns (field : FieldKind) (userOptIn : Bool)
    (sandbox : ImeSandboxProfile) (h : field.isSensitive = true) :
    imeCanLearn field userOptIn sandbox = false := by
  cases field <;> simp [FieldKind.isSensitive, imeCanLearn] at h ⊢

theorem imeCanLearnCode_eq_imeCanLearn (k : FieldKind) (userOptIn : Bool) (p : ImeSandboxProfile) :
    imeCanLearnCode k.toCode userOptIn
      p.netCaps p.crossAppIpcAllowed p.clipboardReadAllowed p.clipboardWriteAllowed
      p.accessibilityLeakAllowed p.storageWriteAllowed p.logExportAllowed
      p.sharedMemEgressAllowed p.isolatedUid = imeCanLearn k userOptIn p := by
  unfold imeCanLearnCode
  rw [decodeFieldKind_roundtrip k]

theorem imeCanLearnCode_rejects_clipboard_a11y_uid :
    let badSandbox : ImeSandboxProfile := {
      validImeSandbox with
      clipboardReadAllowed := true
      clipboardWriteAllowed := true
      accessibilityLeakAllowed := true
      isolatedUid := false
    }
    imeCanLearnCode imeFieldNormal true
      badSandbox.netCaps badSandbox.crossAppIpcAllowed
      badSandbox.clipboardReadAllowed badSandbox.clipboardWriteAllowed
      badSandbox.accessibilityLeakAllowed badSandbox.storageWriteAllowed
      badSandbox.logExportAllowed badSandbox.sharedMemEgressAllowed
      badSandbox.isolatedUid = false := by
  decide

theorem allZeroBool_iff_allZero (buf : List Nat) :
    allZeroBool buf = true ↔ allZero buf := by
  unfold allZeroBool allZero
  simp [List.all_eq_true]

theorem zeroizeBuffer_length (buf : List Nat) :
    (zeroizeBuffer buf).length = maxImeBufferChars := by
  unfold zeroizeBuffer
  simp

theorem zeroizeBuffer_allZero (buf : List Nat) :
    allZero (zeroizeBuffer buf) := by
  unfold allZero zeroizeBuffer
  intro c hc
  exact List.eq_of_mem_replicate hc

theorem failClosedZeroize_wellFormed (s : ImeSessionState)
    (hdict : s.dictionary.length ≤ maxImeDictEntries) :
    imeStateWellFormed (failClosedZeroize s) := by
  refine ⟨zeroizeBuffer_length s.buffer, by simp [failClosedZeroize], ?_, ?_, ?_, ?_, hdict⟩
  · intro i hi _
    exact List.eq_of_mem_replicate (List.getElem_mem hi)
  · intro _
    exact ⟨zeroizeBuffer_allZero s.buffer, rfl, rfl, rfl⟩
  · intro _
    rfl
  · intro _
    rfl

theorem initialImeState_wellFormed (sandbox : ImeSandboxProfile) :
    imeStateWellFormed (initialImeState sandbox) := by
  refine ⟨by simp [initialImeState], by simp [initialImeState], ?_, ?_, ?_, ?_, by simp [initialImeState]⟩
  · intro i hi _
    exact List.eq_of_mem_replicate (List.getElem_mem hi)
  · intro _
    exact ⟨by intro c hc; exact List.eq_of_mem_replicate hc, rfl, rfl, rfl⟩
  · intro _
    rfl
  · intro _
    rfl

theorem focusField_preserves_wellFormed (s : ImeSessionState)
    (field : FieldKind) (userOptIn : Bool)
    (hwf : imeStateWellFormed s) :
    imeStateWellFormed (focusField s field userOptIn) := by
  refine ⟨zeroizeBuffer_length s.buffer, by simp [focusField], ?_, ?_, ?_, ?_, hwf.2.2.2.2.2.2⟩
  · intro i hi _
    exact List.eq_of_mem_replicate (List.getElem_mem hi)
  · intro hf
    simp [focusField] at hf
  · intro _
    rfl
  · intro hs
    exact sensitive_field_never_learns field userOptIn s.sandbox hs

theorem imePushChar_invalid_sandbox_zeroizes (s : ImeSessionState) (ch : Nat)
    (hs : authorizeImeProcess s.sandbox = false) :
    allZero (imePushChar s ch).buffer ∧
    (imePushChar s ch).bufferLen = 0 ∧
    (imePushChar s ch).focused = false ∧
    (imePushChar s ch).learningEnabled = false ∧
    (imePushChar s ch).dictionary = s.dictionary ∧
    (imePushChar s ch).compilerFenceIssued = true ∧
    (imePushChar s ch).fenceCount = s.fenceCount + 1 := by
  unfold imePushChar
  cases s.focused <;> simp [hs, failClosedZeroize, zeroizeBuffer_allZero]

theorem imeCommitWord_invalid_sandbox_zeroizes (s : ImeSessionState) (userOptIn : Bool)
    (hs : authorizeImeProcess s.sandbox = false) :
    allZero (imeCommitWord s userOptIn).buffer ∧
    (imeCommitWord s userOptIn).bufferLen = 0 ∧
    (imeCommitWord s userOptIn).focused = false ∧
    (imeCommitWord s userOptIn).learningEnabled = false ∧
    (imeCommitWord s userOptIn).dictionary = s.dictionary ∧
    (imeCommitWord s userOptIn).compilerFenceIssued = true ∧
    (imeCommitWord s userOptIn).fenceCount = s.fenceCount + 1 := by
  unfold imeCommitWord
  cases s.focused <;> simp [hs, failClosedZeroize, zeroizeBuffer_allZero]

theorem imePushChar_preserves_wellFormed (s : ImeSessionState) (ch : Nat)
    (hwf : imeStateWellFormed s) :
    imeStateWellFormed (imePushChar s ch) := by
  unfold imePushChar
  cases hf : s.focused with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact failClosedZeroize_wellFormed s hwf.2.2.2.2.2.2
  | true =>
    cases hs : authorizeImeProcess s.sandbox with
    | false =>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact failClosedZeroize_wellFormed s hwf.2.2.2.2.2.2
    | true =>
      by_cases hfull : s.bufferLen ≥ maxImeBufferChars
      · simp [hfull, hwf]
      · have hlt : s.bufferLen < maxImeBufferChars := Nat.lt_of_not_ge hfull
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfull]
        refine ⟨by simpa using hwf.1, Nat.succ_le_of_lt hlt, ?_, ?_, ?_, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        · intro i hi hle
          dsimp only at hi hle ⊢
          have hne : s.bufferLen ≠ i := by omega
          have hi' : i < s.buffer.length := by simpa [List.length_set] using hi
          rw [List.getElem_set_ne hne]
          exact hwf.2.2.1 i hi' (Nat.le_of_succ_le hle)
        · intro hcon
          simp at hcon
        · intro hlen0
          simp at hlen0

theorem imeCommitWord_preserves_wellFormed (s : ImeSessionState) (userOptIn : Bool)
    (hwf : imeStateWellFormed s) :
    imeStateWellFormed (imeCommitWord s userOptIn) := by
  unfold imeCommitWord
  cases hf : s.focused with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact failClosedZeroize_wellFormed s hwf.2.2.2.2.2.2
  | true =>
    cases hs : authorizeImeProcess s.sandbox with
    | false =>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact failClosedZeroize_wellFormed s hwf.2.2.2.2.2.2
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨zeroizeBuffer_length s.buffer, by simp, ?_, ?_, ?_, hwf.2.2.2.2.2.1, ?_⟩
      · intro i hi _
        exact List.eq_of_mem_replicate (List.getElem_mem hi)
      · intro hcon
        simp at hcon
      · intro _
        rfl
      · by_cases hadd : (imeCanLearn s.activeField userOptIn s.sandbox &&
                          decide (s.bufferLen > 0) &&
                          decide (s.dictionary.length < maxImeDictEntries)) = true
        · simp only [hadd, ↓reduceIte, List.length_cons]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hadd
          omega
        · simp only [hadd, Bool.false_eq_true, ↓reduceIte]
          exact hwf.2.2.2.2.2.2

theorem onFocusLoss_preserves_wellFormed (s : ImeSessionState)
    (hwf : imeStateWellFormed s) :
    imeStateWellFormed (onFocusLoss s) :=
  failClosedZeroize_wellFormed s hwf.2.2.2.2.2.2

theorem imeCommitWord_sensitive_preserves_dict (s : ImeSessionState) (userOptIn : Bool)
    (h : s.activeField.isSensitive = true) :
    (imeCommitWord s userOptIn).dictionary = s.dictionary := by
  unfold imeCommitWord
  cases hf : s.focused with
  | false => simp [failClosedZeroize]
  | true =>
    cases hs : authorizeImeProcess s.sandbox with
    | false => simp [failClosedZeroize]
    | true =>
      simp [sensitive_field_never_learns s.activeField userOptIn s.sandbox h]

theorem sensitive_session_never_grows_dict (ops : List ImeOp)
    (honly : ∀ op ∈ ops, match op with | .push _ => True | .commit _ => True | .blur => True | .focus _ _ => False) :
    ∀ s : ImeSessionState, s.activeField.isSensitive = true →
      (ops.foldl stepImeOp s).dictionary = s.dictionary ∧
      (ops.foldl stepImeOp s).activeField.isSensitive = true := by
  induction ops with
  | nil =>
    intro s hs
    exact ⟨rfl, hs⟩
  | cons op rest ih =>
    intro s hs
    have hop := honly op (by simp)
    have hrest : ∀ o ∈ rest, match o with | .push _ => True | .commit _ => True | .blur => True | .focus _ _ => False :=
      fun o ho => honly o (by simp [ho])
    cases op with
    | focus f opt => exact False.elim hop
    | push ch =>
      have hact : (imePushChar s ch).activeField = s.activeField := by
        unfold imePushChar
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
      have hdict : (imePushChar s ch).dictionary = s.dictionary := by
        unfold imePushChar
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
      have hr := ih hrest (imePushChar s ch) (by rw [hact]; exact hs)
      exact ⟨by simpa [stepImeOp, hdict] using hr.1, by simpa [stepImeOp] using hr.2⟩
    | commit opt =>
      have hact : (imeCommitWord s opt).activeField = s.activeField := by
        unfold imeCommitWord
        split
        · rfl
        · split <;> rfl
      have hdict := imeCommitWord_sensitive_preserves_dict s opt hs
      have hr := ih hrest (imeCommitWord s opt) (by rw [hact]; exact hs)
      exact ⟨by simpa [stepImeOp, hdict] using hr.1, by simpa [stepImeOp] using hr.2⟩
    | blur =>
      have hr := ih hrest (onFocusLoss s) hs
      exact ⟨by simpa [stepImeOp, onFocusLoss, failClosedZeroize] using hr.1, by simpa [stepImeOp] using hr.2⟩

theorem witness_compromised_sandbox_commit_zeroizes :
    let s0 := initialImeState validImeSandbox
    let s1 := focusField s0 .passwordPin true
    let s2 := imePushChar s1 65
    let compromised : ImeSessionState := { s2 with sandbox := { validImeSandbox with netCaps := 1 } }
    let s3 := imeCommitWord compromised true
    s3.bufferLen = 0 ∧ allZeroBool s3.buffer = true ∧ s3.focused = false ∧ s3.compilerFenceIssued = true := by
  unfold initialImeState focusField imePushChar imeCommitWord failClosedZeroize
  simp [validImeSandbox, authorizeImeProcess, imeSandboxValid, imeCoreSandboxOk,
    imeAllowedNetCaps, imeCanLearn, allZeroBool, zeroizeBuffer, maxImeBufferChars]

theorem authorizeAutofill_iff_strictGate (cred : CredentialRecord) (req : AutofillRequest) :
    authorizeAutofill cred req = autofillStrictGate cred req := by
  unfold authorizeAutofill decideAutofill autofillStrictGate verifyPasskeyOrigin verifyAntiTapjack
  by_cases h1 : authorizeImeProcess req.sandbox = true
  · simp only [h1, Bool.not_true, Bool.false_or, Bool.true_and]
    by_cases h2 : authorizeImeProcess req.imeState.sandbox = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      by_cases h3 : req.imeState.focused = true
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        by_cases h4 : cred.revoked = true
        · simp [h4]
        · have h4f : cred.revoked = false := Bool.eq_false_iff.mpr h4
          simp only [h4f, Bool.false_eq_true, Bool.not_false, ↓reduceIte, Bool.true_and]
          by_cases h5 : req.originIsHttps = true
          · simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
            by_cases h6 : cred.rpIdHash = 0#384
            · simp [h6]
            · have h6b : (cred.rpIdHash == 0#384) = false := beq_false_of_ne h6
              have h6n : (cred.rpIdHash != 0#384) = true := bne_iff_ne.mpr h6
              simp only [h6b, h6n, Bool.false_or, Bool.true_and]
              by_cases h7 : cred.rpIdHash = req.reqRpIdHash
              · have h7b : (cred.rpIdHash == req.reqRpIdHash) = true := beq_iff_eq.mpr h7
                have h7n : (cred.rpIdHash != req.reqRpIdHash) = false := by simp [h7]
                simp only [h7b, h7n, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
                by_cases h8 : cred.appSignerHash = 0#384
                · simp [h8]
                · have h8b : (cred.appSignerHash == 0#384) = false := beq_false_of_ne h8
                  have h8n : (cred.appSignerHash != 0#384) = true := bne_iff_ne.mpr h8
                  simp only [h8b, h8n, Bool.false_or, Bool.true_and]
                  by_cases h9 : cred.appSignerHash = req.reqAppSignerHash
                  · have h9b : (cred.appSignerHash == req.reqAppSignerHash) = true := beq_iff_eq.mpr h9
                    have h9n : (cred.appSignerHash != req.reqAppSignerHash) = false := by simp [h9]
                    simp only [h9b, h9n, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
                    by_cases h10 : cred.credentialId = 0#384
                    · simp [h10]
                    · have h10b : (cred.credentialId == 0#384) = false := beq_false_of_ne h10
                      have h10n : (cred.credentialId != 0#384) = true := bne_iff_ne.mpr h10
                      simp only [h10b, h10n, Bool.false_or, Bool.true_and]
                      by_cases h11 : cred.credentialId = req.reqCredentialId
                      · have h11b : (cred.credentialId == req.reqCredentialId) = true := beq_iff_eq.mpr h11
                        have h11n : (cred.credentialId != req.reqCredentialId) = false := by simp [h11]
                        simp only [h11b, h11n, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
                        by_cases h12 : req.challenge = 0#384
                        · simp [h12]
                        · have h12b : (req.challenge == 0#384) = false := beq_false_of_ne h12
                          have h12n : (req.challenge != 0#384) = true := bne_iff_ne.mpr h12
                          simp only [h12b, h12n, Bool.false_or, Bool.true_and]
                          by_cases h13 : req.challenge ∈ req.usedChallenges
                          · simp [h13]
                          · have h13f : req.usedChallenges.contains req.challenge = false := by
                              simpa [List.contains_eq_mem] using h13
                            simp only [h13f, Bool.not_false, Bool.true_and]
                            by_cases h14 : req.reqSignCount ≤ cred.signCount
                            · have h14g : ¬(req.reqSignCount > cred.signCount) := Nat.not_lt_of_ge h14
                              simp [h14, h14g]
                            · have h14g : req.reqSignCount > cred.signCount := Nat.lt_of_not_ge h14
                              simp only [h14, h14g, decide_true, ↓reduceIte, Bool.true_and]
                              cases req.windowFocused <;> simp only [Bool.not_true, Bool.not_false,
                                Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true]
                              · rfl
                              · cases req.overlayObscured <;> simp only [Bool.not_true, Bool.not_false,
                                  Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true]
                                · by_cases h17 : derivedDwellMs req < autofillMinDwellMs
                                  · have h17n : ¬(derivedDwellMs req ≥ autofillMinDwellMs) := Nat.not_le_of_gt h17
                                    simp [h17, h17n]
                                  · have h17g : derivedDwellMs req ≥ autofillMinDwellMs := Nat.le_of_not_lt h17
                                    simp only [h17, h17g, decide_true, ↓reduceIte, Bool.true_and]
                                    cases req.userPresent <;> simp only [Bool.not_true, Bool.not_false,
                                      Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and]
                                    · cases cred.requiresUserVerification <;> cases req.userVerified <;> simp
                                · rfl
                      · have h11b : (cred.credentialId == req.reqCredentialId) = false := beq_false_of_ne h11
                        have h11n : (cred.credentialId != req.reqCredentialId) = true := bne_iff_ne.mpr h11
                        simp [h11b, h11n]
                  · have h9b : (cred.appSignerHash == req.reqAppSignerHash) = false := beq_false_of_ne h9
                    have h9n : (cred.appSignerHash != req.reqAppSignerHash) = true := bne_iff_ne.mpr h9
                    simp [h9b, h9n]
              · have h7b : (cred.rpIdHash == req.reqRpIdHash) = false := beq_false_of_ne h7
                have h7n : (cred.rpIdHash != req.reqRpIdHash) = true := bne_iff_ne.mpr h7
                simp [h7b, h7n]
          · have h5f : req.originIsHttps = false := Bool.eq_false_iff.mpr h5
            simp [h5f]
      · have h3f : req.imeState.focused = false := Bool.eq_false_iff.mpr h3
        simp [h3f]
    · have h2f : authorizeImeProcess req.imeState.sandbox = false := Bool.eq_false_iff.mpr h2
      simp [h2f]
  · have h1f : authorizeImeProcess req.sandbox = false := Bool.eq_false_iff.mpr h1
    simp [h1f]

theorem consumeAutofill_prevents_replay (cred : CredentialRecord) (req : AutofillRequest) :
    let (_, cred1, used1) := consumeAutofill cred req
    let reqReplay := { req with usedChallenges := used1 }
    decideAutofill cred1 reqReplay ≠ .allow := by
  unfold consumeAutofill
  cases hd : decideAutofill cred req with
  | allow =>
    simp only
    unfold decideAutofill at hd ⊢
    by_cases h1 : (!authorizeImeProcess req.sandbox || !authorizeImeProcess req.imeState.sandbox) = true
    · simp [h1] at hd
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      cases h2 : req.imeState.focused
      · simp [h2] at hd
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        cases h3 : cred.revoked
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hd ⊢
          cases h4 : req.originIsHttps
          · simp [h4] at hd
          · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd ⊢
            by_cases h5 : (cred.rpIdHash == 0#384 || cred.rpIdHash != req.reqRpIdHash) = true
            · simp [h5] at hd
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hd ⊢
              by_cases h6 : (cred.appSignerHash == 0#384 || cred.appSignerHash != req.reqAppSignerHash) = true
              · simp [h6] at hd
              · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hd ⊢
                by_cases h7 : (cred.credentialId == 0#384 || cred.credentialId != req.reqCredentialId) = true
                · simp [h7] at hd
                · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hd ⊢
                  simp
        · simp [h3] at hd
  | _ =>
    simp [hd]

theorem witness_passkey_hardened_checks :
    decideAutofill sampleCred sampleValidReq = .allow ∧
    authorizeAutofill sampleCred sampleValidReq = true ∧
    decideAutofill { sampleCred with revoked := true } sampleValidReq = .denyCredentialRevoked ∧
    decideAutofill sampleCred { sampleValidReq with originIsHttps := false } = .denyInsecureOrigin ∧
    decideAutofill sampleCred { sampleValidReq with imeState := initialImeState validImeSandbox } = .denyImeNotFocused ∧
    decideAutofill sampleCred { sampleValidReq with nowMs := 1249 } = .denyTapjackDwell ∧
    decideAutofill sampleCred { sampleValidReq with nowMs := 500, lastUnobscuredFocusMs := 1000 } = .denyTapjackDwell ∧
    decideAutofill sampleCred { sampleValidReq with userPresent := false } = .denyUserNotPresent ∧
    decideAutofill sampleCred { sampleValidReq with userVerified := false } = .denyUserNotVerified ∧
    decideAutofill sampleCred { sampleValidReq with reqSignCount := 10 } = .denySignCountRegression ∧
    decideAutofill sampleCred { sampleValidReq with challenge := 0x11223344#384, usedChallenges := [0x11223344#384] } = .denyChallengeReplayed ∧
    decideAutofill sampleCred { sampleValidReq with reqRpIdHash := 0xBAD00001#384 } = .denyRpIdMismatch ∧
    decideAutofill sampleCred { sampleValidReq with reqAppSignerHash := 0xBAD00002#384 } = .denySignerMismatch ∧
    decideAutofill sampleCred { sampleValidReq with overlayObscured := true } = .denyOverlayObscured ∧
    decideAutofill sampleCred { sampleValidReq with windowFocused := false } = .denyWindowUnfocused := by
  decide

def maxUsedChallenges256 : Nat := 256

structure PasskeyStore64 where
  registeredSignCount : BitVec 32
  usedChallenges : List (BitVec 64)
  challengeFull : Bool
  deriving DecidableEq

structure ImeBufferState where
  focused : Bool
  fieldKind : Nat
  bufferWords : List (BitVec 32)
  lastCommitLen : Nat
  deriving DecidableEq

def imeZeroizeBuffer (st : ImeBufferState) : ImeBufferState :=
  { st with bufferWords := [] }

def imeAttachFocusChecked (st : ImeBufferState) (fieldKind : Nat) (sandboxOk : Bool) :
    Bool × ImeBufferState :=
  let wiped := imeZeroizeBuffer st
  if !sandboxOk || fieldKind > imeFieldPrivateIncognito then
    (false, { wiped with focused := false, fieldKind := imeFieldNormal })
  else
    (true, { wiped with focused := true, fieldKind := fieldKind })

def imeCommitAndClearChecked (st : ImeBufferState) (sandboxOk targetFocused : Bool) :
    Option (List (BitVec 32)) × ImeBufferState :=
  let cleared := { st with bufferWords := [], lastCommitLen := 0 }
  if !sandboxOk || !targetFocused || !st.focused then
    (none, cleared)
  else
    (some st.bufferWords, { cleared with lastCommitLen := st.bufferWords.length })

def dwellSatisfied64 (nowMs lastFocusMs : BitVec 64) : Bool :=
  if nowMs < lastFocusMs then
    false
  else
    (nowMs - lastFocusMs).toNat ≥ autofillMinDwellMs

def passkeyRegister64 (st : PasskeyStore64) (userVerified : Bool) (challenge : BitVec 64) :
    Bool × PasskeyStore64 :=
  if !userVerified then
    (false, st)
  else if st.usedChallenges.any (fun c => c == challenge) then
    (false, st)
  else
    let nextUsed := (challenge :: st.usedChallenges).take maxUsedChallenges256
    (true, { st with usedChallenges := nextUsed })

def passkeyRemove64 (st : PasskeyStore64) (userVerified : Bool) : Bool × PasskeyStore64 :=
  if !userVerified then
    (false, st)
  else
    (true, { st with registeredSignCount := BitVec.ofNat 32 0 })

def passkeyAssert64
    (st : PasskeyStore64) (userVerified : Bool) (nowMs lastFocusMs : BitVec 64)
    (newSignCount : BitVec 32) (challenge : BitVec 64) : Bool × PasskeyStore64 :=
  if !userVerified || !dwellSatisfied64 nowMs lastFocusMs then
    (false, st)
  else if newSignCount ≤ st.registeredSignCount then
    (false, st)
  else if st.usedChallenges.any (fun c => c == challenge) then
    (false, st)
  else
    let nextUsed := (challenge :: st.usedChallenges).take maxUsedChallenges256
    (true, { st with registeredSignCount := newSignCount, usedChallenges := nextUsed })

theorem imeCommitAndClearChecked_always_zeroizes
    (st : ImeBufferState) (sandboxOk targetFocused : Bool) :
    (imeCommitAndClearChecked st sandboxOk targetFocused).2.bufferWords = [] := by
  unfold imeCommitAndClearChecked
  split <;> rfl

theorem imeAttachFocusChecked_always_wipes_first
    (st : ImeBufferState) (fieldKind : Nat) (sandboxOk : Bool) :
    (imeAttachFocusChecked st fieldKind sandboxOk).2.bufferWords = [] := by
  unfold imeAttachFocusChecked imeZeroizeBuffer
  split <;> rfl

theorem trackB_trusted_ime_passkey_exploit_rejections :
    let dirtyIme : ImeBufferState :=
      { focused := true, fieldKind := imeFieldPasswordPin, bufferWords := [BitVec.ofNat 32 0x31323334], lastCommitLen := 0 }
    let pk0 : PasskeyStore64 :=
      { registeredSignCount := BitVec.ofNat 32 10, usedChallenges := [BitVec.ofNat 64 0x99], challengeFull := false }
    (imeAttachFocusChecked dirtyIme imeFieldNormal true).2.bufferWords = [] ∧
      (imeCommitAndClearChecked dirtyIme false true).1 = none ∧
      (imeCommitAndClearChecked dirtyIme false true).2.bufferWords = [] ∧
      dwellSatisfied64 (BitVec.ofNat 64 100) (BitVec.ofNat 64 200) = false ∧
      (passkeyRegister64 pk0 false (BitVec.ofNat 64 0xAA)).1 = false ∧
      (passkeyRemove64 pk0 false).1 = false ∧
      (passkeyAssert64 pk0 true (BitVec.ofNat 64 500) (BitVec.ofNat 64 100) (BitVec.ofNat 32 10) (BitVec.ofNat 64 0xBB)).1 = false ∧
      (passkeyAssert64 pk0 true (BitVec.ofNat 64 500) (BitVec.ofNat 64 100) (BitVec.ofNat 32 11) (BitVec.ofNat 64 0x99)).1 = false := by
  decide

end BracePlatform
