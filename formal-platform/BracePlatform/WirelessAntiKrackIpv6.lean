set_option autoImplicit false

namespace BracePlatform

def eapolKeyVersion : Nat := 2
def wifiSuiteCnsa2Gcmp256Mlkem1024 : BitVec 32 := 0x434E5332#32
def ptkStateNone : Nat := 0
def ptkStateNegotiating : Nat := 1
def ptkStateInstalledLocked : Nat := 2

def btMinEncKeyBytes : Nat := 32
def btL2capHdrLen : Nat := 4
def btMaxMtuBytes : Nat := 1024

def ipv6Version : Nat := 6
def ipv6FixedHdrLen : Nat := 40
def ndpRequiredHopLimit : Nat := 255
def dnsHdrLen : Nat := 12
def dnsMaxUdpBytes : Nat := 1232

def eapolNegotiationTimeoutTicks : Nat := 8
def maxCcmpPacketNum : Nat := 281474976710655
def ipv6NextHeaderIcmpv6 : Nat := 58
def ipv6MaxPayloadLen : Nat := 65535
def ndpMinPayloadLen : Nat := 8
def dnsMinEphemeralPort : Nat := 1024

theorem eapol_constants_canonical :
    eapolKeyVersion = 2 ∧
    ptkStateNone = 0 ∧
    ptkStateNegotiating = 1 ∧
    ptkStateInstalledLocked = 2 := by
  decide

theorem bt_constants_canonical :
    btMinEncKeyBytes = 32 ∧
    btL2capHdrLen = 4 ∧
    btMaxMtuBytes = 1024 ∧
    btL2capHdrLen + btMaxMtuBytes = 1028 := by
  decide

theorem wifiSuiteCnsa2_toNat : wifiSuiteCnsa2Gcmp256Mlkem1024.toNat = 0x434E5332 := by
  decide

inductive WifiSuiteDecision where
  | ok
  | errClassicalCryptoForbidden
  deriving DecidableEq, Repr

def verifyWifiSuiteCnsa2 (suiteId : BitVec 32) : WifiSuiteDecision :=
  if suiteId == wifiSuiteCnsa2Gcmp256Mlkem1024 then
    WifiSuiteDecision.ok
  else
    WifiSuiteDecision.errClassicalCryptoForbidden

theorem verifyWifiSuiteCnsa2_accept_iff (suiteId : BitVec 32) :
    verifyWifiSuiteCnsa2 suiteId = WifiSuiteDecision.ok ↔
      suiteId = wifiSuiteCnsa2Gcmp256Mlkem1024 := by
  unfold verifyWifiSuiteCnsa2
  by_cases h : suiteId = wifiSuiteCnsa2Gcmp256Mlkem1024
  · simp [h]
  · simp [h]

theorem verifyWifiSuiteCnsa2_rejects_classical (suiteId : BitVec 32)
    (hne : suiteId ≠ wifiSuiteCnsa2Gcmp256Mlkem1024) :
    verifyWifiSuiteCnsa2 suiteId = WifiSuiteDecision.errClassicalCryptoForbidden := by
  unfold verifyWifiSuiteCnsa2
  simp [hne]

theorem witness_wifi_rejects_ccmp128_and_sae_classical :
    verifyWifiSuiteCnsa2 wifiSuiteCnsa2Gcmp256Mlkem1024 = WifiSuiteDecision.ok ∧
    verifyWifiSuiteCnsa2 0x000FAC04#32 = WifiSuiteDecision.errClassicalCryptoForbidden ∧
    verifyWifiSuiteCnsa2 0x000FAC08#32 = WifiSuiteDecision.errClassicalCryptoForbidden := by
  decide

theorem ipv6_dns_constants_canonical :
    ipv6Version = 6 ∧
    ipv6FixedHdrLen = 40 ∧
    ndpRequiredHopLimit = 255 ∧
    dnsHdrLen = 12 ∧
    dnsMaxUdpBytes = 1232 := by
  decide

theorem ptk_states_pairwise_distinct :
    ptkStateNone ≠ ptkStateNegotiating ∧
    ptkStateNone ≠ ptkStateInstalledLocked ∧
    ptkStateNegotiating ≠ ptkStateInstalledLocked := by
  decide

inductive EapolMsgKind where
  | msg1
  | msg2
  | msg3
  | msg4
  deriving DecidableEq, Repr

structure EapolFrame where
  version : Nat
  kind : EapolMsgKind
  replayCounter : Nat
  anonce : Nat
  snonce : Nat
  micValid : Bool
  pmkDigest : Nat
  ptkDigest : Nat
  deriving DecidableEq, Repr

structure Wpa3Session where
  ptkState : Nat
  msg2Sent : Bool
  pmkDigest : Nat
  ptkDigest : Nat
  txPacketNum : Nat
  lastReplayCounter : Nat
  preNegotiationReplayCounter : Nat
  anonce : Nat
  snonce : Nat
  negotiationTicks : Nat
  keyInstalledCount : Nat
  gtkEpoch : Nat
  gtkInstalledCount : Nat
  replayedDrops : Nat
  malformedDrops : Nat
  deriving DecidableEq, Repr

inductive EapolAction where
  | acceptedNegotiating
  | acceptedMsg2
  | installedPtk
  | installedGtk
  | droppedKrackReplay
  | droppedRekeyRejected
  | droppedInvalidVersion
  | droppedBadMic
  | droppedBadPmk
  | droppedStaleReplay
  | droppedOutOfOrder
  deriving DecidableEq, Repr

structure EapolStepResult where
  session : Wpa3Session
  action : EapolAction
  deriving DecidableEq, Repr

def initWpa3Session (pmk : Nat) : Wpa3Session :=
  { ptkState := ptkStateNone
    msg2Sent := false
    pmkDigest := pmk
    ptkDigest := 0
    txPacketNum := 0
    lastReplayCounter := 0
    preNegotiationReplayCounter := 0
    anonce := 0
    snonce := 0
    negotiationTicks := 0
    keyInstalledCount := 0
    gtkEpoch := 0
    gtkInstalledCount := 0
    replayedDrops := 0
    malformedDrops := 0 }

def validPtkState (st : Nat) : Prop :=
  st = ptkStateNone ∨ st = ptkStateNegotiating ∨ st = ptkStateInstalledLocked

def wpa3KeyInstallInvariant (s : Wpa3Session) : Prop :=
  ((s.ptkState = ptkStateNone ∧ s.keyInstalledCount = 0) ∨
   (s.ptkState = ptkStateNegotiating ∧ s.keyInstalledCount = 0) ∨
   (s.ptkState = ptkStateInstalledLocked ∧ s.keyInstalledCount = 1)) ∧
  s.txPacketNum ≤ maxCcmpPacketNum

def stepEapol (s : Wpa3Session) (f : EapolFrame) : EapolStepResult :=
  if f.version != eapolKeyVersion then
    { session := { s with malformedDrops := s.malformedDrops + 1 }
      action := .droppedInvalidVersion }
  else if s.ptkState == ptkStateInstalledLocked then
    match f.kind with
    | .msg1 =>
      { session := { s with replayedDrops := s.replayedDrops + 1 }
        action := .droppedRekeyRejected }
    | .msg2 =>
      { session := { s with replayedDrops := s.replayedDrops + 1 }
        action := .droppedKrackReplay }
    | .msg3 =>
      { session := { s with replayedDrops := s.replayedDrops + 1 }
        action := .droppedKrackReplay }
    | .msg4 =>
      { session := { s with replayedDrops := s.replayedDrops + 1 }
        action := .droppedKrackReplay }
  else if s.ptkState == ptkStateNone then
    match f.kind with
    | .msg1 =>
      if f.pmkDigest == 0 || f.pmkDigest != s.pmkDigest then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedBadPmk }
      else if f.anonce == 0 || f.ptkDigest == 0 then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedOutOfOrder }
      else if f.replayCounter > s.lastReplayCounter then
        { session :=
            { s with
              ptkState := ptkStateNegotiating
              msg2Sent := false
              ptkDigest := f.ptkDigest
              preNegotiationReplayCounter := s.lastReplayCounter
              lastReplayCounter := f.replayCounter
              anonce := f.anonce
              snonce := 0
              negotiationTicks := 0 }
          action := .acceptedNegotiating }
      else
        { session := { s with replayedDrops := s.replayedDrops + 1 }
          action := .droppedStaleReplay }
    | _ =>
      { session := { s with malformedDrops := s.malformedDrops + 1 }
        action := .droppedOutOfOrder }
  else if s.ptkState == ptkStateNegotiating then
    match f.kind with
    | .msg2 =>
      if s.msg2Sent then
        { session := { s with replayedDrops := s.replayedDrops + 1 }
          action := .droppedKrackReplay }
      else if !f.micValid then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedBadMic }
      else if f.pmkDigest != s.pmkDigest then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedBadPmk }
      else if f.replayCounter != s.lastReplayCounter then
        { session := { s with replayedDrops := s.replayedDrops + 1 }
          action := .droppedStaleReplay }
      else if f.anonce != s.anonce || f.snonce == 0 || f.ptkDigest != s.ptkDigest then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedOutOfOrder }
      else
        { session :=
            { s with
              msg2Sent := true
              snonce := f.snonce }
          action := .acceptedMsg2 }
    | .msg3 =>
      if !s.msg2Sent then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedOutOfOrder }
      else if !f.micValid then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedBadMic }
      else if f.pmkDigest != s.pmkDigest then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedBadPmk }
      else if f.replayCounter ≤ s.lastReplayCounter then
        { session := { s with replayedDrops := s.replayedDrops + 1 }
          action := .droppedStaleReplay }
      else if f.anonce != s.anonce || f.snonce != s.snonce || f.ptkDigest != s.ptkDigest then
        { session := { s with malformedDrops := s.malformedDrops + 1 }
          action := .droppedOutOfOrder }
      else
        { session :=
            { s with
              ptkState := ptkStateInstalledLocked
              ptkDigest := f.ptkDigest
              txPacketNum := 1
              lastReplayCounter := f.replayCounter
              keyInstalledCount := s.keyInstalledCount + 1 }
          action := .installedPtk }
    | _ =>
      { session := { s with malformedDrops := s.malformedDrops + 1 }
        action := .droppedOutOfOrder }
  else
    { session := { s with malformedDrops := s.malformedDrops + 1 }
      action := .droppedOutOfOrder }

def timeoutNegotiation (s : Wpa3Session) (elapsedTicks : Nat) : Wpa3Session :=
  if s.ptkState == ptkStateNegotiating then
    if s.negotiationTicks + elapsedTicks ≥ eapolNegotiationTimeoutTicks then
      { s with
        ptkState := ptkStateNone
        msg2Sent := false
        ptkDigest := 0
        lastReplayCounter := s.preNegotiationReplayCounter
        anonce := 0
        snonce := 0
        negotiationTicks := 0 }
    else
      { s with negotiationTicks := s.negotiationTicks + elapsedTicks }
  else
    s

def stepGtkRekey (s : Wpa3Session) (epoch : Nat) (micValid : Bool) : EapolStepResult :=
  if s.ptkState != ptkStateInstalledLocked then
    { session := { s with malformedDrops := s.malformedDrops + 1 }
      action := .droppedOutOfOrder }
  else if !micValid then
    { session := { s with malformedDrops := s.malformedDrops + 1 }
      action := .droppedBadMic }
  else if epoch ≤ s.gtkEpoch then
    { session := { s with replayedDrops := s.replayedDrops + 1 }
      action := .droppedKrackReplay }
  else
    { session :=
        { s with
          gtkEpoch := epoch
          gtkInstalledCount := s.gtkInstalledCount + 1 }
      action := .installedGtk }

def advanceTxPacketNum (s : Wpa3Session) : Wpa3Session :=
  if s.ptkState == ptkStateInstalledLocked && s.txPacketNum < maxCcmpPacketNum then
    { s with txPacketNum := s.txPacketNum + 1 }
  else
    s

inductive Wpa3Op where
  | eapol (f : EapolFrame)
  | tx
  | tick (dt : Nat)
  | gtk (epoch : Nat) (micValid : Bool)
  deriving DecidableEq, Repr

def stepWpa3Op (s : Wpa3Session) (op : Wpa3Op) : Wpa3Session :=
  match op with
  | .eapol f => (stepEapol s f).session
  | .tx => advanceTxPacketNum s
  | .tick dt => timeoutNegotiation s dt
  | .gtk ep mic => (stepGtkRekey s ep mic).session

def runEapolTrace (s : Wpa3Session) (frames : List EapolFrame) : Wpa3Session :=
  frames.foldl (fun acc f => (stepEapol acc f).session) s

def runWpa3OpTrace (s : Wpa3Session) (ops : List Wpa3Op) : Wpa3Session :=
  ops.foldl stepWpa3Op s

theorem initWpa3Session_valid_state (pmk : Nat) :
    validPtkState (initWpa3Session pmk).ptkState := by
  simp [validPtkState, initWpa3Session, ptkStateNone]

theorem initWpa3Session_key_invariant (pmk : Nat) :
    wpa3KeyInstallInvariant (initWpa3Session pmk) := by
  simp [wpa3KeyInstallInvariant, initWpa3Session, ptkStateNone]

theorem stepEapol_invalid_version_rejected (s : Wpa3Session) (f : EapolFrame)
    (hver : f.version ≠ eapolKeyVersion) :
    (stepEapol s f).action = .droppedInvalidVersion ∧
    (stepEapol s f).session.malformedDrops = s.malformedDrops + 1 := by
  unfold stepEapol
  have hb : (f.version != eapolKeyVersion) = true := by simp [hver]
  simp [hb]

theorem stepEapol_locked_drops_any_frame (s : Wpa3Session) (f : EapolFrame)
    (hlock : s.ptkState = ptkStateInstalledLocked) :
    (stepEapol s f).session.ptkState = ptkStateInstalledLocked ∧
    (stepEapol s f).session.ptkDigest = s.ptkDigest ∧
    (stepEapol s f).session.txPacketNum = s.txPacketNum ∧
    (stepEapol s f).session.lastReplayCounter = s.lastReplayCounter ∧
    (stepEapol s f).session.anonce = s.anonce ∧
    (stepEapol s f).session.snonce = s.snonce ∧
    (stepEapol s f).session.keyInstalledCount = s.keyInstalledCount := by
  unfold stepEapol
  by_cases hv : f.version = eapolKeyVersion
  · cases f.kind <;> simp [hv, hlock]
  · simp [hv, hlock]

theorem stepEapol_locked_msg1_rejected_as_rekey (s : Wpa3Session) (f : EapolFrame)
    (hlock : s.ptkState = ptkStateInstalledLocked)
    (hver : f.version = eapolKeyVersion)
    (hkind : f.kind = .msg1) :
    (stepEapol s f).action = .droppedRekeyRejected ∧
    (stepEapol s f).session.ptkState = ptkStateInstalledLocked ∧
    (stepEapol s f).session.txPacketNum = s.txPacketNum := by
  unfold stepEapol
  simp [hver, hlock, hkind]

theorem stepEapol_locked_msg3_never_reinstalls (s : Wpa3Session) (f : EapolFrame)
    (hlock : s.ptkState = ptkStateInstalledLocked)
    (hver : f.version = eapolKeyVersion)
    (hkind : f.kind = .msg3) :
    (stepEapol s f).action = .droppedKrackReplay ∧
    (stepEapol s f).session.ptkState = ptkStateInstalledLocked ∧
    (stepEapol s f).session.ptkDigest = s.ptkDigest ∧
    (stepEapol s f).session.txPacketNum = s.txPacketNum ∧
    (stepEapol s f).session.keyInstalledCount = s.keyInstalledCount ∧
    (stepEapol s f).session.replayedDrops = s.replayedDrops + 1 := by
  unfold stepEapol
  simp [hver, hlock, hkind]

theorem stepEapol_locked_msg4_never_reinstalls (s : Wpa3Session) (f : EapolFrame)
    (hlock : s.ptkState = ptkStateInstalledLocked)
    (hver : f.version = eapolKeyVersion)
    (hkind : f.kind = .msg4) :
    (stepEapol s f).action = .droppedKrackReplay ∧
    (stepEapol s f).session.ptkState = ptkStateInstalledLocked ∧
    (stepEapol s f).session.ptkDigest = s.ptkDigest ∧
    (stepEapol s f).session.txPacketNum = s.txPacketNum ∧
    (stepEapol s f).session.keyInstalledCount = s.keyInstalledCount ∧
    (stepEapol s f).session.replayedDrops = s.replayedDrops + 1 := by
  unfold stepEapol
  simp [hver, hlock, hkind]

theorem stepEapol_msg3_requires_msg2_sent (s : Wpa3Session) (f : EapolFrame)
    (hneg : s.ptkState = ptkStateNegotiating)
    (hver : f.version = eapolKeyVersion)
    (hkind : f.kind = .msg3)
    (hno2 : s.msg2Sent = false) :
    (stepEapol s f).action = .droppedOutOfOrder ∧
    (stepEapol s f).session.ptkState = ptkStateNegotiating ∧
    (stepEapol s f).session.keyInstalledCount = s.keyInstalledCount := by
  unfold stepEapol
  simp [hver, hneg, hkind, hno2, ptkStateNone, ptkStateNegotiating, ptkStateInstalledLocked]

theorem stepEapol_msg3_requires_valid_mic (s : Wpa3Session) (f : EapolFrame)
    (hneg : s.ptkState = ptkStateNegotiating)
    (hver : f.version = eapolKeyVersion)
    (hkind : f.kind = .msg3)
    (hm2 : s.msg2Sent = true)
    (hmic : f.micValid = false) :
    (stepEapol s f).action = .droppedBadMic ∧
    (stepEapol s f).session.ptkState = ptkStateNegotiating ∧
    (stepEapol s f).session.keyInstalledCount = s.keyInstalledCount := by
  unfold stepEapol
  simp [hver, hneg, hkind, hm2, hmic, ptkStateNone, ptkStateNegotiating, ptkStateInstalledLocked]

theorem timeoutNegotiation_cannot_reset_locked (s : Wpa3Session) (dt : Nat)
    (hlock : s.ptkState = ptkStateInstalledLocked) :
    timeoutNegotiation s dt = s := by
  unfold timeoutNegotiation
  simp [hlock, ptkStateNegotiating, ptkStateInstalledLocked]

theorem timeoutNegotiation_recovers_wedge (s : Wpa3Session)
    (hneg : s.ptkState = ptkStateNegotiating) :
    let res := timeoutNegotiation s eapolNegotiationTimeoutTicks
    res.ptkState = ptkStateNone ∧
    res.msg2Sent = false ∧
    res.ptkDigest = 0 ∧
    res.anonce = 0 ∧
    res.snonce = 0 ∧
    res.lastReplayCounter = s.preNegotiationReplayCounter := by
  unfold timeoutNegotiation
  have hge : s.negotiationTicks + eapolNegotiationTimeoutTicks ≥ eapolNegotiationTimeoutTicks := by
    omega
  simp [hneg, hge]

theorem stepGtkRekey_rejects_stale_epoch (s : Wpa3Session) (epoch : Nat) (mic : Bool)
    (hlock : s.ptkState = ptkStateInstalledLocked)
    (hmic : mic = true)
    (hstale : epoch ≤ s.gtkEpoch) :
    (stepGtkRekey s epoch mic).action = .droppedKrackReplay ∧
    (stepGtkRekey s epoch mic).session.gtkEpoch = s.gtkEpoch ∧
    (stepGtkRekey s epoch mic).session.gtkInstalledCount = s.gtkInstalledCount ∧
    (stepGtkRekey s epoch mic).session.txPacketNum = s.txPacketNum := by
  unfold stepGtkRekey
  simp [hlock, hmic, hstale]

theorem stepGtkRekey_preserves_txPacketNum (s : Wpa3Session) (epoch : Nat) (mic : Bool) :
    (stepGtkRekey s epoch mic).session.txPacketNum = s.txPacketNum ∧
    (stepGtkRekey s epoch mic).session.ptkState = s.ptkState ∧
    (stepGtkRekey s epoch mic).session.ptkDigest = s.ptkDigest ∧
    (stepGtkRekey s epoch mic).session.keyInstalledCount = s.keyInstalledCount := by
  unfold stepGtkRekey
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem stepEapol_preserves_key_invariant (s : Wpa3Session) (f : EapolFrame)
    (hinv : wpa3KeyInstallInvariant s) :
    wpa3KeyInstallInvariant (stepEapol s f).session := by
  unfold stepEapol
  by_cases hver : f.version = eapolKeyVersion
  · rcases hinv with ⟨hcore, hpn⟩
    rcases hcore with ⟨h0, hc0⟩ | ⟨h1, hc0⟩ | ⟨h2, hc1⟩
    · simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0,
        ptkStateNone, ptkStateInstalledLocked, beq_self_eq_true]
      cases f.kind <;> dsimp only
      · repeat (first
          | split
          | exact ⟨Or.inl ⟨rfl, hc0⟩, hpn⟩
          | exact ⟨Or.inr (Or.inl ⟨rfl, hc0⟩), hpn⟩)
      · exact ⟨Or.inl ⟨rfl, hc0⟩, hpn⟩
      · exact ⟨Or.inl ⟨rfl, hc0⟩, hpn⟩
      · exact ⟨Or.inl ⟨rfl, hc0⟩, hpn⟩
    · simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1,
        ptkStateNone, ptkStateNegotiating, ptkStateInstalledLocked, beq_self_eq_true]
      cases f.kind <;> dsimp only
      · exact ⟨Or.inr (Or.inl ⟨rfl, hc0⟩), hpn⟩
      · repeat (first
          | split
          | exact ⟨Or.inr (Or.inl ⟨rfl, hc0⟩), hpn⟩)
      · repeat (first
          | split
          | exact ⟨Or.inr (Or.inl ⟨rfl, hc0⟩), hpn⟩
          | exact ⟨Or.inr (Or.inr ⟨rfl, by rw [hc0]⟩), by simp [maxCcmpPacketNum]⟩)
      · exact ⟨Or.inr (Or.inl ⟨rfl, hc0⟩), hpn⟩
    · simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h2,
        ptkStateInstalledLocked, beq_self_eq_true]
      cases f.kind <;> exact ⟨Or.inr (Or.inr ⟨rfl, hc1⟩), hpn⟩
  · simpa [hver, wpa3KeyInstallInvariant] using hinv

theorem advanceTxPacketNum_preserves_locked_and_bounded (s : Wpa3Session)
    (hlock : s.ptkState = ptkStateInstalledLocked)
    (hbound : s.txPacketNum ≤ maxCcmpPacketNum) :
    (advanceTxPacketNum s).ptkState = ptkStateInstalledLocked ∧
    (advanceTxPacketNum s).ptkDigest = s.ptkDigest ∧
    (advanceTxPacketNum s).keyInstalledCount = s.keyInstalledCount ∧
    s.txPacketNum ≤ (advanceTxPacketNum s).txPacketNum ∧
    (advanceTxPacketNum s).txPacketNum ≤ maxCcmpPacketNum := by
  unfold advanceTxPacketNum
  by_cases hlt : s.txPacketNum < maxCcmpPacketNum
  · simp [hlock, hlt]
    omega
  · simp [hlock, hlt]
    omega

theorem stepWpa3Op_locked_invariant (s : Wpa3Session) (op : Wpa3Op)
    (hlock : s.ptkState = ptkStateInstalledLocked)
    (hbound : s.txPacketNum ≤ maxCcmpPacketNum) :
    (stepWpa3Op s op).ptkState = ptkStateInstalledLocked ∧
    (stepWpa3Op s op).ptkDigest = s.ptkDigest ∧
    (stepWpa3Op s op).keyInstalledCount = s.keyInstalledCount ∧
    s.txPacketNum ≤ (stepWpa3Op s op).txPacketNum ∧
    (stepWpa3Op s op).txPacketNum ≤ maxCcmpPacketNum := by
  cases op with
  | eapol f =>
    dsimp only [stepWpa3Op]
    have h := stepEapol_locked_drops_any_frame s f hlock
    exact ⟨h.1, h.2.1, h.2.2.2.2.2.2, by rw [h.2.2.1]; exact Nat.le_refl _, by rw [h.2.2.1]; exact hbound⟩
  | tx =>
    exact advanceTxPacketNum_preserves_locked_and_bounded s hlock hbound
  | tick dt =>
    have h := timeoutNegotiation_cannot_reset_locked s dt hlock
    simp [stepWpa3Op, h, hlock, hbound]
  | gtk ep mic =>
    have h := stepGtkRekey_preserves_txPacketNum s ep mic
    simp [stepWpa3Op, h.1, h.2.1, h.2.2.1, h.2.2.2, hlock, hbound]

theorem runWpa3OpTrace_locked_txPacketNum_monotonic (ops : List Wpa3Op) :
    ∀ s : Wpa3Session,
      s.ptkState = ptkStateInstalledLocked →
      s.txPacketNum ≤ maxCcmpPacketNum →
      (runWpa3OpTrace s ops).ptkState = ptkStateInstalledLocked ∧
      (runWpa3OpTrace s ops).ptkDigest = s.ptkDigest ∧
      (runWpa3OpTrace s ops).keyInstalledCount = s.keyInstalledCount ∧
      s.txPacketNum ≤ (runWpa3OpTrace s ops).txPacketNum ∧
      (runWpa3OpTrace s ops).txPacketNum ≤ maxCcmpPacketNum := by
  induction ops with
  | nil =>
    intro s hlock hbound
    exact ⟨hlock, rfl, rfl, Nat.le_refl _, hbound⟩
  | cons op rest ih =>
    intro s hlock hbound
    have h1 := stepWpa3Op_locked_invariant s op hlock hbound
    have h2 := ih (stepWpa3Op s op) h1.1 h1.2.2.2.2
    unfold runWpa3OpTrace at h2 ⊢
    simp only [List.foldl_cons]
    exact ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
      Nat.le_trans h1.2.2.2.1 h2.2.2.2.1, h2.2.2.2.2⟩

theorem runEapolTrace_from_init_at_most_one_install (pmk : Nat) (frames : List EapolFrame) :
    (runEapolTrace (initWpa3Session pmk) frames).keyInstalledCount ≤ 1 := by
  have haux : ∀ (fs : List EapolFrame) (s : Wpa3Session),
      wpa3KeyInstallInvariant s → wpa3KeyInstallInvariant (runEapolTrace s fs) := by
    intro fs
    induction fs with
    | nil =>
      intro s hinv
      exact hinv
    | cons f rest ih =>
      intro s hinv
      exact ih (stepEapol s f).session (stepEapol_preserves_key_invariant s f hinv)
  have hinv := haux frames (initWpa3Session pmk) (initWpa3Session_key_invariant pmk)
  rcases hinv.1 with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ <;> omega

def samplePmk : Nat := 77777

def sampleMsg1 : EapolFrame :=
  { version := eapolKeyVersion
    kind := .msg1
    replayCounter := 1
    anonce := 111
    snonce := 0
    micValid := false
    pmkDigest := samplePmk
    ptkDigest := 5555 }

def sampleMsg2 : EapolFrame :=
  { version := eapolKeyVersion
    kind := .msg2
    replayCounter := 1
    anonce := 111
    snonce := 222
    micValid := true
    pmkDigest := samplePmk
    ptkDigest := 5555 }

def sampleMsg3 : EapolFrame :=
  { version := eapolKeyVersion
    kind := .msg3
    replayCounter := 2
    anonce := 111
    snonce := 222
    micValid := true
    pmkDigest := samplePmk
    ptkDigest := 5555 }

def sampleLockedSession : Wpa3Session :=
  let s1 := (stepEapol (initWpa3Session samplePmk) sampleMsg1).session
  let s2 := (stepEapol s1 sampleMsg2).session
  let s3 := (stepEapol s2 sampleMsg3).session
  { s3 with txPacketNum := 42 }

theorem witness_krack_msg3_replay_attack_blocked :
    let attackerMsg3 : EapolFrame := { sampleMsg3 with replayCounter := 99, ptkDigest := 9999 }
    let res := stepEapol sampleLockedSession attackerMsg3
    sampleLockedSession.ptkState = ptkStateInstalledLocked ∧
    sampleLockedSession.txPacketNum = 42 ∧
    res.action = .droppedKrackReplay ∧
    res.session.ptkState = ptkStateInstalledLocked ∧
    res.session.ptkDigest = 5555 ∧
    res.session.txPacketNum = 42 ∧
    res.session.keyInstalledCount = 1 := by
  decide

theorem witness_skip_msg2_attack_blocked :
    let s1 := (stepEapol (initWpa3Session samplePmk) sampleMsg1).session
    let res := stepEapol s1 sampleMsg3
    res.action = .droppedOutOfOrder ∧
    res.session.ptkState = ptkStateNegotiating ∧
    res.session.keyInstalledCount = 0 := by
  decide

theorem witness_spoofed_msg1_recovers_via_timeout :
    let s1 := (stepEapol (initWpa3Session samplePmk) sampleMsg1).session
    let sReset := timeoutNegotiation s1 eapolNegotiationTimeoutTicks
    sReset.ptkState = ptkStateNone ∧ sReset.anonce = 0 ∧ sReset.ptkDigest = 0 := by
  decide

theorem witness_gtk_replay_blocked :
    let r1 := stepGtkRekey sampleLockedSession 2 true
    let r2 := stepGtkRekey r1.session 2 true
    r1.action = .installedGtk ∧
    r2.action = .droppedKrackReplay ∧
    r2.session.gtkEpoch = 2 ∧
    r2.session.txPacketNum = 42 := by
  decide

theorem witness_ccmp_pn_cap_prevents_wrap :
    let sCap : Wpa3Session := { sampleLockedSession with txPacketNum := maxCcmpPacketNum }
    (advanceTxPacketNum sCap).txPacketNum = maxCcmpPacketNum := by
  decide

structure BtKeyOffer where
  keyBytes : Nat
  encryptionEnabled : Bool
  secureConnections : Bool
  mitmAuthenticated : Bool
  deriving DecidableEq, Repr

inductive BtKeyDecision where
  | accept
  | rejectUnencrypted
  | rejectKnobWeakKey
  | rejectOversizedKey
  | rejectNoSecureConnections
  | rejectUnauthenticatedPairing
  deriving DecidableEq, Repr

structure BtL2capFrame where
  totalLen : BitVec 16
  declaredPayloadLen : BitVec 16
  cid : BitVec 16
  deriving DecidableEq, Repr

inductive BtL2capDecision where
  | accept (payloadLen : Nat)
  | rejectInvalidCid
  | rejectShortHeader
  | rejectLengthMismatch
  | rejectMtuExceeded
  deriving DecidableEq, Repr

def btValidCid (cid : BitVec 16) : Bool :=
  let c := cid.toNat
  c == 0x0001 || c == 0x0004 || c == 0x0005 || c == 0x0006 ||
  (decide (0x0040 ≤ c) && decide (c ≤ 0x007F))

def validateBtEncKey (offer : BtKeyOffer) : BtKeyDecision :=
  if !offer.encryptionEnabled then
    .rejectUnencrypted
  else if offer.keyBytes < btMinEncKeyBytes then
    .rejectKnobWeakKey
  else if offer.keyBytes > btMinEncKeyBytes then
    .rejectOversizedKey
  else if !offer.secureConnections then
    .rejectNoSecureConnections
  else if !offer.mitmAuthenticated then
    .rejectUnauthenticatedPairing
  else
    .accept

def parseBtL2capFrame (frame : BtL2capFrame) : BtL2capDecision :=
  let total := frame.totalLen.toNat
  let decl := frame.declaredPayloadLen.toNat
  if !btValidCid frame.cid then
    .rejectInvalidCid
  else if total < btL2capHdrLen then
    .rejectShortHeader
  else
    let avail := total - btL2capHdrLen
    if decl != avail then
      .rejectLengthMismatch
    else if avail > btMaxMtuBytes then
      .rejectMtuExceeded
    else
      .accept avail

def admitBtL2cap (offer : BtKeyOffer) (frame : BtL2capFrame) : Bool :=
  match validateBtEncKey offer, parseBtL2capFrame frame with
  | .accept, .accept _ => true
  | _, _ => false

structure GattRequest where
  opcode : BitVec 8
  handle : BitVec 16
  payloadLen : Nat
  negotiatedMtu : Nat
  handleRequiresAuth : Bool
  keyOffer : BtKeyOffer
  deriving DecidableEq, Repr

inductive GattDecision where
  | accept
  | rejectInvalidOpcode
  | rejectNullHandle
  | rejectBadMtu
  | rejectLengthExceeded
  | rejectUnauthorized
  deriving DecidableEq, Repr

def gattValidOpcode (op : BitVec 8) : Bool :=
  let v := op.toNat
  v == 0x02 || v == 0x0A || v == 0x12 || v == 0x1B

def validateGattRequest (req : GattRequest) : GattDecision :=
  if !gattValidOpcode req.opcode then
    .rejectInvalidOpcode
  else if req.handle == 0#16 then
    .rejectNullHandle
  else if req.negotiatedMtu < 23 || req.negotiatedMtu > btMaxMtuBytes then
    .rejectBadMtu
  else if req.payloadLen > req.negotiatedMtu then
    .rejectLengthExceeded
  else if req.handleRequiresAuth && (validateBtEncKey req.keyOffer != .accept) then
    .rejectUnauthorized
  else
    .accept

theorem validateBtEncKey_accept_iff (offer : BtKeyOffer) :
    validateBtEncKey offer = .accept ↔
    offer.encryptionEnabled = true ∧
    offer.keyBytes = btMinEncKeyBytes ∧
    offer.secureConnections = true ∧
    offer.mitmAuthenticated = true := by
  unfold validateBtEncKey
  cases offer.encryptionEnabled <;>
    cases offer.secureConnections <;>
    cases offer.mitmAuthenticated <;>
    by_cases hlt : offer.keyBytes < btMinEncKeyBytes <;>
    by_cases hgt : offer.keyBytes > btMinEncKeyBytes <;>
    simp [hlt, hgt] <;> omega

theorem parseBtL2capFrame_accept_iff (frame : BtL2capFrame) (p : Nat) :
    parseBtL2capFrame frame = .accept p ↔
    btValidCid frame.cid = true ∧
    btL2capHdrLen ≤ frame.totalLen.toNat ∧
    p = frame.totalLen.toNat - btL2capHdrLen ∧
    frame.declaredPayloadLen.toNat = p ∧
    p ≤ btMaxMtuBytes := by
  unfold parseBtL2capFrame
  dsimp only
  cases hc : btValidCid frame.cid
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : frame.totalLen.toNat < btL2capHdrLen
    · simp [hlt]; omega
    · simp only [hlt, ↓reduceIte]
      by_cases hne : frame.declaredPayloadLen.toNat ≠ frame.totalLen.toNat - btL2capHdrLen
      · have hb : (frame.declaredPayloadLen.toNat != frame.totalLen.toNat - btL2capHdrLen) = true :=
          bne_iff_ne.mpr hne
        simp [hb]
        omega
      · have heq : frame.declaredPayloadLen.toNat = frame.totalLen.toNat - btL2capHdrLen :=
          Classical.not_not.mp hne
        simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hov : frame.totalLen.toNat - btL2capHdrLen > btMaxMtuBytes
        · simp [hov]; omega
        · simp [hov]; omega

theorem admitBtL2cap_sound (offer : BtKeyOffer) (frame : BtL2capFrame)
    (hacc : admitBtL2cap offer frame = true) :
    offer.encryptionEnabled = true ∧
    offer.keyBytes = btMinEncKeyBytes ∧
    offer.secureConnections = true ∧
    offer.mitmAuthenticated = true ∧
    btValidCid frame.cid = true ∧
    ∃ p : Nat,
      parseBtL2capFrame frame = .accept p ∧
      p ≤ btMaxMtuBytes ∧
      frame.totalLen.toNat = btL2capHdrLen + p := by
  unfold admitBtL2cap at hacc
  cases hk : validateBtEncKey offer with
  | accept =>
    cases hf : parseBtL2capFrame frame with
    | accept p =>
      have hk' := (validateBtEncKey_accept_iff offer).mp hk
      have hf' := (parseBtL2capFrame_accept_iff frame p).mp hf
      exact ⟨hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2, hf'.1, p, rfl, hf'.2.2.2.2, by omega⟩
    | _ => simp [hk, hf] at hacc
  | _ => simp [hk] at hacc

theorem validateGattRequest_accept_iff (req : GattRequest) :
    validateGattRequest req = .accept ↔
    gattValidOpcode req.opcode = true ∧
    req.handle ≠ 0#16 ∧
    23 ≤ req.negotiatedMtu ∧
    req.negotiatedMtu ≤ btMaxMtuBytes ∧
    req.payloadLen ≤ req.negotiatedMtu ∧
    (req.handleRequiresAuth = true → validateBtEncKey req.keyOffer = .accept) := by
  unfold validateGattRequest
  cases hop : gattValidOpcode req.opcode
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hhh : req.handle = 0#16
    · simp [hhh]
    · simp only [hhh, beq_iff_eq, ↓reduceIte]
      by_cases hmtu : req.negotiatedMtu < 23 ∨ req.negotiatedMtu > btMaxMtuBytes
      · simp [hmtu]; omega
      · have hlo : 23 ≤ req.negotiatedMtu := by omega
        have hhi : req.negotiatedMtu ≤ btMaxMtuBytes := by omega
        simp only [show ¬(req.negotiatedMtu < 23) by omega, show ¬(req.negotiatedMtu > btMaxMtuBytes) by omega]
        by_cases hpl : req.payloadLen > req.negotiatedMtu
        · simp [hpl]; omega
        · have hplle : req.payloadLen ≤ req.negotiatedMtu := by omega
          simp only [hpl, ↓reduceIte]
          cases ha : req.handleRequiresAuth
          · simp [hhh, hlo, hhi, hplle]
          · cases hk : validateBtEncKey req.keyOffer <;> simp [hhh, hlo, hhi, hplle]

theorem witness_bt_rejects_cid0_and_oversized_key :
    let weakKey : BtKeyOffer := {
      keyBytes := 7, encryptionEnabled := true, secureConnections := true, mitmAuthenticated := true
    }
    let key128 : BtKeyOffer := {
      keyBytes := 16, encryptionEnabled := true, secureConnections := true, mitmAuthenticated := true
    }
    let bigKey : BtKeyOffer := {
      keyBytes := 64, encryptionEnabled := true, secureConnections := true, mitmAuthenticated := true
    }
    let goodKey : BtKeyOffer := {
      keyBytes := 32, encryptionEnabled := true, secureConnections := true, mitmAuthenticated := true
    }
    validateBtEncKey weakKey = .rejectKnobWeakKey ∧
    validateBtEncKey key128 = .rejectKnobWeakKey ∧
    validateBtEncKey bigKey = .rejectOversizedKey ∧
    parseBtL2capFrame { totalLen := 4#16, declaredPayloadLen := 0#16, cid := 0#16 } = .rejectInvalidCid ∧
    admitBtL2cap goodKey { totalLen := 1028#16, declaredPayloadLen := 1024#16, cid := 4#16 } = true := by
  decide

theorem witness_gatt_rejects_unauthenticated_write :
    let unauthKey : BtKeyOffer := {
      keyBytes := 32, encryptionEnabled := false, secureConnections := true, mitmAuthenticated := false
    }
    let req : GattRequest := {
      opcode := 0x12#8, handle := 0x0010#16, payloadLen := 20, negotiatedMtu := 23,
      handleRequiresAuth := true, keyOffer := unauthKey
    }
    validateGattRequest req = .rejectUnauthorized := by
  decide

structure Ipv6Header where
  version : Nat
  payloadLen : Nat
  hopLimit : Nat
  nextHeader : Nat
  totalFrameBytes : Nat
  srcIsLinkLocalOrUnspec : Bool
  icmpv6Type : Nat
  icmpv6Code : Nat
  hasForbiddenExtHdr : Bool
  deriving DecidableEq, Repr

inductive Ipv6Decision where
  | accept (payloadLen : Nat)
  | rejectBadVersion
  | rejectShortHeader
  | rejectPayloadTooLarge
  | rejectPayloadLengthMismatch
  deriving DecidableEq, Repr

inductive NdpDecision where
  | accept
  | rejectIpv6Header (reason : Ipv6Decision)
  | rejectNonIcmpv6
  | rejectForbiddenExtHdr
  | rejectBadHopLimit
  | rejectBadSourceAddr
  | rejectBadIcmpv6Type
  | rejectBadIcmpv6Code
  | rejectShortNdpPayload
  deriving DecidableEq, Repr

def parseIpv6Header (hdr : Ipv6Header) : Ipv6Decision :=
  if hdr.version != ipv6Version then
    .rejectBadVersion
  else if hdr.totalFrameBytes < ipv6FixedHdrLen then
    .rejectShortHeader
  else if hdr.payloadLen > ipv6MaxPayloadLen then
    .rejectPayloadTooLarge
  else if hdr.payloadLen != hdr.totalFrameBytes - ipv6FixedHdrLen then
    .rejectPayloadLengthMismatch
  else
    .accept hdr.payloadLen

def isNdpIcmpv6Type (t : Nat) : Bool :=
  decide (133 ≤ t) && decide (t ≤ 137)

def validateNdpPacket (hdr : Ipv6Header) : NdpDecision :=
  match parseIpv6Header hdr with
  | .accept p =>
    if hdr.nextHeader != ipv6NextHeaderIcmpv6 then
      .rejectNonIcmpv6
    else if hdr.hasForbiddenExtHdr then
      .rejectForbiddenExtHdr
    else if hdr.hopLimit != ndpRequiredHopLimit then
      .rejectBadHopLimit
    else if !hdr.srcIsLinkLocalOrUnspec then
      .rejectBadSourceAddr
    else if !isNdpIcmpv6Type hdr.icmpv6Type then
      .rejectBadIcmpv6Type
    else if hdr.icmpv6Code != 0 then
      .rejectBadIcmpv6Code
    else if p < ndpMinPayloadLen then
      .rejectShortNdpPayload
    else
      .accept
  | other => .rejectIpv6Header other

theorem parseIpv6Header_accept_sound (hdr : Ipv6Header) (p : Nat)
    (hacc : parseIpv6Header hdr = .accept p) :
    hdr.version = ipv6Version ∧
    ipv6FixedHdrLen ≤ hdr.totalFrameBytes ∧
    hdr.payloadLen ≤ ipv6MaxPayloadLen ∧
    p = hdr.totalFrameBytes - ipv6FixedHdrLen ∧
    hdr.totalFrameBytes = ipv6FixedHdrLen + p ∧
    p = hdr.payloadLen := by
  unfold parseIpv6Header at hacc
  by_cases hv : hdr.version ≠ ipv6Version
  · simp [hv] at hacc
  · have hveq : hdr.version = ipv6Version := Classical.not_not.mp hv
    simp [hveq] at hacc
    by_cases hshort : hdr.totalFrameBytes < ipv6FixedHdrLen
    · simp [hshort] at hacc
    · simp [hshort] at hacc
      by_cases hbig : hdr.payloadLen > ipv6MaxPayloadLen
      · simp [hbig] at hacc
      · simp [hbig] at hacc
        by_cases hmis : hdr.payloadLen ≠ hdr.totalFrameBytes - ipv6FixedHdrLen
        · simp [hmis] at hacc
        · have hpeq : hdr.payloadLen = hdr.totalFrameBytes - ipv6FixedHdrLen :=
            Classical.not_not.mp hmis
          simp [hpeq] at hacc
          omega

theorem validateNdpPacket_accept_iff (hdr : Ipv6Header) :
    validateNdpPacket hdr = .accept ↔
    hdr.version = ipv6Version ∧
    ipv6FixedHdrLen ≤ hdr.totalFrameBytes ∧
    hdr.payloadLen ≤ ipv6MaxPayloadLen ∧
    hdr.payloadLen = hdr.totalFrameBytes - ipv6FixedHdrLen ∧
    hdr.nextHeader = ipv6NextHeaderIcmpv6 ∧
    hdr.hasForbiddenExtHdr = false ∧
    hdr.hopLimit = ndpRequiredHopLimit ∧
    hdr.srcIsLinkLocalOrUnspec = true ∧
    isNdpIcmpv6Type hdr.icmpv6Type = true ∧
    hdr.icmpv6Code = 0 ∧
    ndpMinPayloadLen ≤ hdr.payloadLen := by
  constructor
  · intro hacc
    unfold validateNdpPacket at hacc
    cases hp : parseIpv6Header hdr with
    | accept p =>
      have hs := parseIpv6Header_accept_sound hdr p hp
      simp only [hp] at hacc
      by_cases hnh : hdr.nextHeader ≠ ipv6NextHeaderIcmpv6
      · simp [hnh] at hacc
      · have hnhe : hdr.nextHeader = ipv6NextHeaderIcmpv6 := Classical.not_not.mp hnh
        simp [hnhe] at hacc
        cases hext : hdr.hasForbiddenExtHdr
        · simp [hext] at hacc
          by_cases hhop : hdr.hopLimit ≠ ndpRequiredHopLimit
          · simp [hhop] at hacc
          · have hhope : hdr.hopLimit = ndpRequiredHopLimit := Classical.not_not.mp hhop
            simp [hhope] at hacc
            cases hsrc : hdr.srcIsLinkLocalOrUnspec
            · simp [hsrc] at hacc
            · simp [hsrc] at hacc
              cases hty : isNdpIcmpv6Type hdr.icmpv6Type
              · simp [hty] at hacc
              · simp only [hty] at hacc
                by_cases hcode : hdr.icmpv6Code ≠ 0
                · simp [hcode] at hacc
                · have hcodee : hdr.icmpv6Code = 0 := Classical.not_not.mp hcode
                  simp [hcodee] at hacc
                  exact ⟨hs.1, hs.2.1, hs.2.2.1, by omega, hnhe, rfl, hhope, rfl, rfl, hcodee, by omega⟩
        · simp [hext] at hacc
    | _ => simp [hp] at hacc
  · rintro ⟨hv, hge, hmax, hlen, hnh, hext, hhop, hsrc, hty, hcode, hmin⟩
    unfold validateNdpPacket parseIpv6Header
    have hnotlt : ¬ (hdr.totalFrameBytes < ipv6FixedHdrLen) := by omega
    simp only [hv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnotlt, hlen]
    have hnotbig' : ¬ (ipv6MaxPayloadLen < hdr.totalFrameBytes - ipv6FixedHdrLen) := by omega
    have hnotmin' : ¬ (hdr.totalFrameBytes - ipv6FixedHdrLen < ndpMinPayloadLen) := by omega
    simp [hnotbig', hnotmin', hnh, hext, hhop, hsrc, hty, hcode]

abbrev DnsName := List Nat

def inBailiwick (name zone : DnsName) : Bool :=
  !zone.isEmpty && decide (zone.length ≤ name.length) && name.drop (name.length - zone.length) == zone

theorem inBailiwick_label_boundary_safe :
    inBailiwick [99, 1] [2, 1] = false ∧
    inBailiwick [3, 2, 1] [2, 1] = true ∧
    inBailiwick [2, 1] [2, 1] = true ∧
    inBailiwick [1] [2, 1] = false ∧
    inBailiwick [2, 1] [] = false := by
  decide

structure DnsQuery where
  txId : BitVec 16
  srcPort : BitVec 16
  srcIp : Nat
  qname : DnsName
  zone : DnsName
  deriving DecidableEq, Repr

structure DnsResponse where
  udpLen : Nat
  txId : BitVec 16
  srcPort : BitVec 16
  srcIp : Nat
  isResponse : Bool
  qdCount : Nat
  qname : DnsName
  answers : List DnsName
  authorities : List DnsName
  glueRecords : List DnsName
  isAuthoritative : Bool
  requireAuthoritative : Bool
  deriving DecidableEq, Repr

structure DnsPendingState where
  pending : List DnsQuery
  deriving DecidableEq, Repr

inductive DnsDecision where
  | accept
  | rejectNotPending
  | rejectShortHeader
  | rejectUdpTooLarge
  | rejectNotResponse
  | rejectBadQdCount
  | rejectPrivilegedPort
  | rejectTxIdMismatch
  | rejectSrcPortMismatch
  | rejectSrcIpMismatch
  | rejectQnameMismatch
  | rejectNotAuthoritative
  | rejectOutOfBailiwickAnswer
  | rejectOutOfBailiwickAuthority
  | rejectOutOfBailiwickGlue
  deriving DecidableEq, Repr

def dnsPayloadLen (udpLen : Nat) : Option Nat :=
  if dnsHdrLen ≤ udpLen && udpLen ≤ dnsMaxUdpBytes then
    some (udpLen - dnsHdrLen)
  else
    none

def validateDnsResponse (q : DnsQuery) (r : DnsResponse) : DnsDecision :=
  match dnsPayloadLen r.udpLen with
  | none =>
    if r.udpLen < dnsHdrLen then .rejectShortHeader else .rejectUdpTooLarge
  | some _ =>
    if !r.isResponse then
      .rejectNotResponse
    else if r.qdCount != 1 then
      .rejectBadQdCount
    else if q.srcPort.toNat < dnsMinEphemeralPort then
      .rejectPrivilegedPort
    else if r.txId != q.txId then
      .rejectTxIdMismatch
    else if r.srcPort != q.srcPort then
      .rejectSrcPortMismatch
    else if r.srcIp != q.srcIp then
      .rejectSrcIpMismatch
    else if r.qname != q.qname then
      .rejectQnameMismatch
    else if r.requireAuthoritative && !r.isAuthoritative then
      .rejectNotAuthoritative
    else if !r.answers.all (fun a => inBailiwick a q.zone) then
      .rejectOutOfBailiwickAnswer
    else if !r.authorities.all (fun a => inBailiwick a q.zone) then
      .rejectOutOfBailiwickAuthority
    else if !r.glueRecords.all (fun g => inBailiwick g q.zone) then
      .rejectOutOfBailiwickGlue
    else
      .accept

def consumeDnsResponse (st : DnsPendingState) (q : DnsQuery) (r : DnsResponse) :
    DnsDecision × DnsPendingState :=
  if !st.pending.contains q then
    (.rejectNotPending, st)
  else
    let d := validateDnsResponse q r
    match d with
    | .accept => (.accept, { pending := st.pending.filter (fun p => p != q) })
    | other => (other, st)

theorem dnsPayloadLen_sound (udpLen p : Nat) (h : dnsPayloadLen udpLen = some p) :
    dnsHdrLen ≤ udpLen ∧ udpLen ≤ dnsMaxUdpBytes ∧ p = udpLen - dnsHdrLen ∧ udpLen = dnsHdrLen + p := by
  unfold dnsPayloadLen at h
  by_cases hrange : dnsHdrLen ≤ udpLen ∧ udpLen ≤ dnsMaxUdpBytes
  · simp [hrange] at h
    omega
  · simp [hrange] at h

theorem validateDnsResponse_accept_iff (q : DnsQuery) (r : DnsResponse) :
    validateDnsResponse q r = .accept ↔
    (∃ p, dnsPayloadLen r.udpLen = some p) ∧
    r.isResponse = true ∧
    r.qdCount = 1 ∧
    dnsMinEphemeralPort ≤ q.srcPort.toNat ∧
    r.txId = q.txId ∧
    r.srcPort = q.srcPort ∧
    r.srcIp = q.srcIp ∧
    r.qname = q.qname ∧
    (r.requireAuthoritative = true → r.isAuthoritative = true) ∧
    r.answers.all (fun a => inBailiwick a q.zone) = true ∧
    r.authorities.all (fun a => inBailiwick a q.zone) = true ∧
    r.glueRecords.all (fun g => inBailiwick g q.zone) = true := by
  unfold validateDnsResponse
  cases hp : dnsPayloadLen r.udpLen with
  | none =>
    simp only
    split <;> simp
  | some p =>
    simp only [Option.some.injEq, exists_eq']
    cases hqr : r.isResponse <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      false_and, true_and, and_false, reduceCtorEq]
    by_cases hqd : r.qdCount = 1
    · simp only [hqd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases hport : q.srcPort.toNat < dnsMinEphemeralPort
      · simp [hport]; omega
      · have hge : dnsMinEphemeralPort ≤ q.srcPort.toNat := Nat.le_of_not_lt hport
        simp only [hport, hge, ↓reduceIte, true_and]
        by_cases htx : r.txId = q.txId
        · simp only [htx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
          by_cases hsp : r.srcPort = q.srcPort
          · simp only [hsp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases hip : r.srcIp = q.srcIp
            · simp only [hip, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
              by_cases hqn : r.qname = q.qname
              · simp only [hqn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
                cases hreq : r.requireAuthoritative <;> cases hauth : r.isAuthoritative <;>
                  simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
                    Bool.false_eq_true, ↓reduceIte, true_imp_iff, false_imp_iff, true_and, false_and, reduceCtorEq] <;>
                  cases hans : r.answers.all (fun a => inBailiwick a q.zone) <;>
                  cases haut : r.authorities.all (fun a => inBailiwick a q.zone) <;>
                  cases hglu : r.glueRecords.all (fun g => inBailiwick g q.zone) <;>
                  simp
              · have hne : (r.qname != q.qname) = true := bne_iff_ne.mpr hqn
                simp [hne, hqn]
            · have hne : (r.srcIp != q.srcIp) = true := bne_iff_ne.mpr hip
              simp [hne, hip]
          · have hne : (r.srcPort != q.srcPort) = true := bne_iff_ne.mpr hsp
            simp [hne, hsp]
        · have hne : (r.txId != q.txId) = true := bne_iff_ne.mpr htx
          simp [hne, htx]
    · have hne : (r.qdCount != 1) = true := bne_iff_ne.mpr hqd
      simp [hne, hqd]

theorem validateDnsResponse_links_dnsPayloadLen (q : DnsQuery) (r : DnsResponse)
    (hacc : validateDnsResponse q r = .accept) :
    dnsHdrLen ≤ r.udpLen ∧ r.udpLen ≤ dnsMaxUdpBytes := by
  have ⟨⟨p, hp⟩, _⟩ := (validateDnsResponse_accept_iff q r).mp hacc
  have hs := dnsPayloadLen_sound r.udpLen p hp
  exact ⟨hs.1, hs.2.1⟩

theorem validateDnsResponse_ephemeral_srcPort (q : DnsQuery) (r : DnsResponse)
    (hacc : validateDnsResponse q r = .accept) :
    dnsMinEphemeralPort ≤ q.srcPort.toNat :=
  ((validateDnsResponse_accept_iff q r).mp hacc).2.2.2.1

theorem validateDnsResponse_authoritative_enforced (q : DnsQuery) (r : DnsResponse)
    (hacc : validateDnsResponse q r = .accept)
    (hreq : r.requireAuthoritative = true) :
    r.isAuthoritative = true :=
  ((validateDnsResponse_accept_iff q r).mp hacc).2.2.2.2.2.2.2.2.1 hreq

theorem consumeDnsResponse_prevents_replay (st : DnsPendingState) (q : DnsQuery) (r : DnsResponse) :
    let (_, st1) := consumeDnsResponse st q r
    (consumeDnsResponse st1 q r).1 = .rejectNotPending ∨
    (consumeDnsResponse st q r).1 ≠ .accept := by
  unfold consumeDnsResponse
  by_cases hc : q ∈ st.pending
  · simp only [List.contains_eq_mem, hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hd : validateDnsResponse q r with
    | accept =>
      left
      simp
    | _ =>
      right
      simp
  · simp [List.contains_eq_mem, hc]

def sampleIpv6Ndp : Ipv6Header :=
  { version := ipv6Version
    payloadLen := 32
    hopLimit := ndpRequiredHopLimit
    nextHeader := ipv6NextHeaderIcmpv6
    totalFrameBytes := 72
    srcIsLinkLocalOrUnspec := true
    icmpv6Type := 135
    icmpv6Code := 0
    hasForbiddenExtHdr := false }

theorem witness_ndp_rejects_non_icmpv6_and_fragment :
    validateNdpPacket { sampleIpv6Ndp with nextHeader := 17 } = .rejectNonIcmpv6 ∧
    validateNdpPacket { sampleIpv6Ndp with hasForbiddenExtHdr := true } = .rejectForbiddenExtHdr ∧
    validateNdpPacket { sampleIpv6Ndp with hopLimit := 254 } = .rejectBadHopLimit ∧
    validateNdpPacket { sampleIpv6Ndp with totalFrameBytes := 40, payloadLen := 0 } = .rejectShortNdpPayload ∧
    validateNdpPacket { sampleIpv6Ndp with icmpv6Code := 1 } = .rejectBadIcmpv6Code ∧
    validateNdpPacket sampleIpv6Ndp = .accept := by
  decide

def sampleDnsQuery : DnsQuery :=
  { txId := 0x1A2B#16
    srcPort := 49152#16
    srcIp := 0x08080808
    qname := [3, 2, 1]
    zone := [2, 1] }

def sampleDnsResponse : DnsResponse :=
  { udpLen := 1232
    txId := 0x1A2B#16
    srcPort := 49152#16
    srcIp := 0x08080808
    isResponse := true
    qdCount := 1
    qname := [3, 2, 1]
    answers := [[3, 2, 1]]
    authorities := [[4, 2, 1]]
    glueRecords := [[5, 2, 1]]
    isAuthoritative := true
    requireAuthoritative := true }

theorem witness_dns_hardened_checks :
    validateDnsResponse sampleDnsQuery sampleDnsResponse = .accept ∧
    validateDnsResponse sampleDnsQuery { sampleDnsResponse with isAuthoritative := false } = .rejectNotAuthoritative ∧
    validateDnsResponse sampleDnsQuery { sampleDnsResponse with udpLen := 1233 } = .rejectUdpTooLarge ∧
    validateDnsResponse { sampleDnsQuery with srcPort := 0#16 } { sampleDnsResponse with srcPort := 0#16 } = .rejectPrivilegedPort ∧
    validateDnsResponse sampleDnsQuery { sampleDnsResponse with answers := [[99, 1]] } = .rejectOutOfBailiwickAnswer ∧
    validateDnsResponse sampleDnsQuery { sampleDnsResponse with glueRecords := [[88, 77]] } = .rejectOutOfBailiwickGlue ∧
    (let (d1, st1) := consumeDnsResponse { pending := [sampleDnsQuery] } sampleDnsQuery sampleDnsResponse
     let (d2, _) := consumeDnsResponse st1 sampleDnsQuery sampleDnsResponse
     d1 = .accept ∧ d2 = .rejectNotPending) := by
  decide

def maxU64Nat : Nat := 18446744073709551615

def advanceReplayCounterChecked64 (cur nxt : BitVec 64) : Option (BitVec 64) :=
  if cur == BitVec.ofNat 64 maxU64Nat || nxt ≤ cur then
    none
  else
    some nxt

def parseBtL2capNonEmpty (frame : BtL2capFrame) : BtL2capDecision :=
  match parseBtL2capFrame frame with
  | .accept p =>
    if p == 0 then .rejectShortHeader else .accept p
  | err => err

def validateNdpHardened
    (hdr : Ipv6Header) (srcIsMulticast : Bool) (optLengths : List Nat) : Bool :=
  validateNdpPacket hdr == .accept &&
    !srcIsMulticast &&
    optLengths.all (fun len => len > 0)

def dnsRrTypeA : BitVec 16 := BitVec.ofNat 16 1
def dnsRrTypeAaaa : BitVec 16 := BitVec.ofNat 16 28
def dnsRrTypeSvcb : BitVec 16 := BitVec.ofNat 16 64
def dnsRrTypeHttps : BitVec 16 := BitVec.ofNat 16 65
def dnsRrTypeAxfr : BitVec 16 := BitVec.ofNat 16 252
def dnsRrTypeIxfr : BitVec 16 := BitVec.ofNat 16 251
def dnsRrTypeAny : BitVec 16 := BitVec.ofNat 16 255
def dnsClassIn : BitVec 16 := BitVec.ofNat 16 1

def isSafeDnsQtype (qtype : BitVec 16) : Bool :=
  qtype != dnsRrTypeAny && qtype != dnsRrTypeAxfr && qtype != dnsRrTypeIxfr

def isKnownSafeRrType (rtype : BitVec 16) : Bool :=
  rtype == dnsRrTypeA || rtype == dnsRrTypeAaaa ||
    rtype == dnsRrTypeSvcb || rtype == dnsRrTypeHttps

def validateDnsResponseHardened
    (q : DnsQuery) (r : DnsResponse)
    (rcode : BitVec 8) (qclass : BitVec 16) (qtype : BitVec 16)
    (rrTypes : List (BitVec 16)) (svcbTargetInBailiwick : Bool) : Bool :=
  validateDnsResponse q r == .accept &&
    rcode == BitVec.ofNat 8 0 &&
    qclass == dnsClassIn &&
    isSafeDnsQtype qtype &&
    rrTypes.all isKnownSafeRrType &&
    svcbTargetInBailiwick

theorem trackB_wireless_krack_ipv6_exploit_rejections :
    let s1 := (stepEapol (initWpa3Session samplePmk) { sampleMsg1 with replayCounter := 99 }).session
    let sTimeout := timeoutNegotiation s1 eapolNegotiationTimeoutTicks
    let msg2Ok := { sampleMsg2 with replayCounter := 99 }
    let msg2Replay := stepEapol (stepEapol s1 msg2Ok).session msg2Ok
    let zeroL2cap : BtL2capFrame :=
      { cid := BitVec.ofNat 16 4, totalLen := BitVec.ofNat 16 4, declaredPayloadLen := BitVec.ofNat 16 0 }
    sTimeout.ptkState = ptkStateNone ∧
      sTimeout.lastReplayCounter = 0 ∧
      msg2Replay.action = .droppedKrackReplay ∧
      advanceReplayCounterChecked64 (BitVec.ofNat 64 maxU64Nat) (BitVec.ofNat 64 maxU64Nat) = none ∧
      parseBtL2capNonEmpty zeroL2cap = .rejectShortHeader ∧
      validateNdpHardened sampleIpv6Ndp true [1] = false ∧
      validateNdpHardened sampleIpv6Ndp false [1, 0] = false ∧
      validateDnsResponseHardened sampleDnsQuery sampleDnsResponse (BitVec.ofNat 8 3) dnsClassIn dnsRrTypeA [dnsRrTypeA] true = false ∧
      validateDnsResponseHardened sampleDnsQuery sampleDnsResponse (BitVec.ofNat 8 0) (BitVec.ofNat 16 3) dnsRrTypeA [dnsRrTypeA] true = false ∧
      validateDnsResponseHardened sampleDnsQuery sampleDnsResponse (BitVec.ofNat 8 0) dnsClassIn dnsRrTypeAny [dnsRrTypeA] true = false ∧
      validateDnsResponseHardened sampleDnsQuery sampleDnsResponse (BitVec.ofNat 8 0) dnsClassIn dnsRrTypeA [BitVec.ofNat 16 999] true = false ∧
      validateDnsResponseHardened sampleDnsQuery sampleDnsResponse (BitVec.ofNat 8 0) dnsClassIn dnsRrTypeHttps [dnsRrTypeHttps] false = false := by
  decide

end BracePlatform
