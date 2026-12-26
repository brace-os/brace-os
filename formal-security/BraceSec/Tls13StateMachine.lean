set_option autoImplicit false

namespace BraceSec

def tls13Version : Nat := 0x0304
def tls12LegacyVersion : Nat := 0x0303

def tlsCipherAes256GcmSha384 : Nat := 0x1302
def tlsGroupMlKem1024 : Nat := 0x0202
def tlsSigMlDsa87 : Nat := 0x0906

def tlsCipherAes128GcmSha256 : Nat := 0x1301
def tlsCipherChacha20Poly1305Sha256 : Nat := 0x1303
def tlsGroupX25519 : Nat := 0x001D
def tlsGroupSecp256r1 : Nat := 0x0017
def tlsSigEd25519 : Nat := 0x0807
def tlsSigRsaPssRsaeSha256 : Nat := 0x0804

inductive TlsError where
  | classicalCryptoForbidden
  | invalidState
  | antiDowngradeFailed
  | badParams
  | badCertChain
  | hostnameMismatch
  | badCertVerifySig
  | badFinishedMac
  | recordBoundsError
  | seqExhausted
  | epochExhausted
deriving DecidableEq, Repr

def isAllowedTlsCipher (cipher : Nat) : Bool :=
  cipher == tlsCipherAes256GcmSha384

def isAllowedTlsGroup (group : Nat) : Bool :=
  group == tlsGroupMlKem1024

def isAllowedTlsSigScheme (sigScheme : Nat) : Bool :=
  sigScheme == tlsSigMlDsa87

def checkCnsa2ServerHelloParams (cipher group : Nat) : Bool :=
  isAllowedTlsCipher cipher && isAllowedTlsGroup group

def checkCnsa2CertVerifySig (sigScheme : Nat) : Bool :=
  isAllowedTlsSigScheme sigScheme
def tlsMaxPlaintext : Nat := 16384
def tlsAeadTagLen : Nat := 16
def tlsProtectedRecordMinLen : Nat := tlsAeadTagLen + 1
def tlsMaxCiphertext : Nat := 16640
def tlsRecordHeaderLen : Nat := 5
def tlsDowngradeSentinel12 : BitVec 64 := 0x444F574E47524401#64
def tlsDowngradeSentinel11 : BitVec 64 := 0x444F574E47524400#64
def tlsMaxRecordSeq : Nat := 16777216
def tlsMaxTrafficEpoch : Nat := 0xFFFFFFFF

def tlsContentTypeChangeCipherSpec : Nat := 20
def tlsContentTypeAlert : Nat := 21
def tlsContentTypeHandshake : Nat := 22
def tlsContentTypeAppData : Nat := 23

def tlsStateStart : Nat := 0
def tlsStateWaitServerHello : Nat := 1
def tlsStateWaitEncExt : Nat := 2
def tlsStateWaitCert : Nat := 3
def tlsStateWaitCertVerify : Nat := 4
def tlsStateWaitFinished : Nat := 5
def tlsStateConnected : Nat := 6
def tlsStateClosed : Nat := 7
def tlsStateAborted : Nat := 8
def tlsStateWaitClientFinished : Nat := 9

inductive TlsState where
  | start
  | waitServerHello
  | waitEncExt
  | waitCert
  | waitCertVerify
  | waitFinished
  | waitClientFinished
  | connected
  | closed
  | aborted
deriving DecidableEq, Repr

def TlsState.toCode : TlsState -> Nat
  | .start => tlsStateStart
  | .waitServerHello => tlsStateWaitServerHello
  | .waitEncExt => tlsStateWaitEncExt
  | .waitCert => tlsStateWaitCert
  | .waitCertVerify => tlsStateWaitCertVerify
  | .waitFinished => tlsStateWaitFinished
  | .waitClientFinished => tlsStateWaitClientFinished
  | .connected => tlsStateConnected
  | .closed => tlsStateClosed
  | .aborted => tlsStateAborted

structure TlsConn where
  state : TlsState
  negotiatedVersion : Nat
  negotiatedCipher : Nat
  negotiatedGroup : Nat
  negotiatedSigScheme : Nat
  serverHelloOk : Bool
  antiDowngradeOk : Bool
  certChainValid : Bool
  certHostnameOk : Bool
  certVerifySigOk : Bool
  serverFinishedMacOk : Bool
  txSeq : Nat
  rxSeq : Nat
  txEpoch : Nat
  rxEpoch : Nat
  lastError : Option TlsError
deriving DecidableEq, Repr

def initialConn : TlsConn := {
  state := .start
  negotiatedVersion := 0
  negotiatedCipher := 0
  negotiatedGroup := 0
  negotiatedSigScheme := 0
  serverHelloOk := false
  antiDowngradeOk := false
  certChainValid := false
  certHostnameOk := false
  certVerifySigOk := false
  serverFinishedMacOk := false
  txSeq := 0
  rxSeq := 0
  txEpoch := 0
  rxEpoch := 0
  lastError := none
}

def abortedConnWith (err : TlsError) (_c : TlsConn) : TlsConn := {
  state := .aborted
  negotiatedVersion := 0
  negotiatedCipher := 0
  negotiatedGroup := 0
  negotiatedSigScheme := 0
  serverHelloOk := false
  antiDowngradeOk := false
  certChainValid := false
  certHostnameOk := false
  certVerifySigOk := false
  serverFinishedMacOk := false
  txSeq := 0
  rxSeq := 0
  txEpoch := 0
  rxEpoch := 0
  lastError := some err
}

def abortedConn (c : TlsConn) : TlsConn :=
  abortedConnWith .invalidState c

def authComplete (c : TlsConn) : Prop :=
  c.negotiatedVersion = tls13Version ∧
  c.negotiatedCipher = tlsCipherAes256GcmSha384 ∧
  c.negotiatedGroup = tlsGroupMlKem1024 ∧
  c.negotiatedSigScheme = tlsSigMlDsa87 ∧
  c.serverHelloOk = true ∧
  c.antiDowngradeOk = true ∧
  c.certChainValid = true ∧
  c.certHostnameOk = true ∧
  c.certVerifySigOk = true ∧
  c.serverFinishedMacOk = true

def connInv (c : TlsConn) : Prop :=
  match c.state with
  | .start =>
      c.negotiatedVersion = 0 ∧
      c.negotiatedCipher = 0 ∧
      c.negotiatedGroup = 0 ∧
      c.negotiatedSigScheme = 0 ∧
      c.serverHelloOk = false ∧
      c.antiDowngradeOk = false ∧
      c.certChainValid = false ∧
      c.certHostnameOk = false ∧
      c.certVerifySigOk = false ∧
      c.serverFinishedMacOk = false ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0
  | .waitServerHello =>
      c.negotiatedVersion = 0 ∧
      c.negotiatedCipher = 0 ∧
      c.negotiatedGroup = 0 ∧
      c.negotiatedSigScheme = 0 ∧
      c.serverHelloOk = false ∧
      c.antiDowngradeOk = false ∧
      c.certChainValid = false ∧
      c.certHostnameOk = false ∧
      c.certVerifySigOk = false ∧
      c.serverFinishedMacOk = false ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0
  | .waitEncExt =>
      c.negotiatedVersion = tls13Version ∧
      c.negotiatedCipher = tlsCipherAes256GcmSha384 ∧
      c.negotiatedGroup = tlsGroupMlKem1024 ∧
      c.negotiatedSigScheme = 0 ∧
      c.serverHelloOk = true ∧
      c.antiDowngradeOk = true ∧
      c.certChainValid = false ∧
      c.certHostnameOk = false ∧
      c.certVerifySigOk = false ∧
      c.serverFinishedMacOk = false ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0
  | .waitCert =>
      c.negotiatedVersion = tls13Version ∧
      c.negotiatedCipher = tlsCipherAes256GcmSha384 ∧
      c.negotiatedGroup = tlsGroupMlKem1024 ∧
      c.negotiatedSigScheme = 0 ∧
      c.serverHelloOk = true ∧
      c.antiDowngradeOk = true ∧
      c.certChainValid = false ∧
      c.certHostnameOk = false ∧
      c.certVerifySigOk = false ∧
      c.serverFinishedMacOk = false ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0
  | .waitCertVerify =>
      c.negotiatedVersion = tls13Version ∧
      c.negotiatedCipher = tlsCipherAes256GcmSha384 ∧
      c.negotiatedGroup = tlsGroupMlKem1024 ∧
      c.negotiatedSigScheme = 0 ∧
      c.serverHelloOk = true ∧
      c.antiDowngradeOk = true ∧
      c.certChainValid = true ∧
      c.certHostnameOk = true ∧
      c.certVerifySigOk = false ∧
      c.serverFinishedMacOk = false ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0
  | .waitFinished =>
      c.negotiatedVersion = tls13Version ∧
      c.negotiatedCipher = tlsCipherAes256GcmSha384 ∧
      c.negotiatedGroup = tlsGroupMlKem1024 ∧
      c.negotiatedSigScheme = tlsSigMlDsa87 ∧
      c.serverHelloOk = true ∧
      c.antiDowngradeOk = true ∧
      c.certChainValid = true ∧
      c.certHostnameOk = true ∧
      c.certVerifySigOk = true ∧
      c.serverFinishedMacOk = false ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0
  | .waitClientFinished =>
      authComplete c ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0
  | .connected =>
      authComplete c ∧
      c.txSeq ≤ tlsMaxRecordSeq ∧
      c.rxSeq ≤ tlsMaxRecordSeq ∧
      c.txEpoch ≤ tlsMaxTrafficEpoch ∧
      c.rxEpoch ≤ tlsMaxTrafficEpoch
  | .closed =>
      authComplete c ∧
      c.txEpoch ≤ tlsMaxTrafficEpoch ∧
      c.rxEpoch ≤ tlsMaxTrafficEpoch
  | .aborted =>
      c.negotiatedVersion = 0 ∧
      c.negotiatedCipher = 0 ∧
      c.negotiatedGroup = 0 ∧
      c.negotiatedSigScheme = 0 ∧
      c.serverHelloOk = false ∧
      c.antiDowngradeOk = false ∧
      c.certChainValid = false ∧
      c.certHostnameOk = false ∧
      c.certVerifySigOk = false ∧
      c.serverFinishedMacOk = false ∧
      c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0

def isValidRecordContentType (ct : Nat) : Bool :=
  ct == tlsContentTypeChangeCipherSpec ||
  ct == tlsContentTypeAlert ||
  ct == tlsContentTypeHandshake ||
  ct == tlsContentTypeAppData

def checkAntiDowngrade (selectedVer : Nat) (randomTail : BitVec 64) : Bool :=
  (selectedVer == tls13Version) &&
  (randomTail != tlsDowngradeSentinel12) &&
  (randomTail != tlsDowngradeSentinel11)

def sendClientHello (c : TlsConn) : TlsConn :=
  if c.state == .start then
    { c with state := .waitServerHello }
  else
    abortedConn c

def onServerHello (c : TlsConn) (selectedVer : Nat) (randomTail : BitVec 64)
    (cipher group : Nat) (paramsOk : Bool) : TlsConn :=
  if !checkCnsa2ServerHelloParams cipher group then
    abortedConnWith .classicalCryptoForbidden c
  else if c.state == .waitServerHello && checkAntiDowngrade selectedVer randomTail && paramsOk then
    { c with
      state := .waitEncExt
      negotiatedVersion := tls13Version
      negotiatedCipher := tlsCipherAes256GcmSha384
      negotiatedGroup := tlsGroupMlKem1024
      serverHelloOk := true
      antiDowngradeOk := true }
  else
    abortedConn c

def onServerHelloCnsa2 (c : TlsConn) (selectedVer : Nat) (randomTail : BitVec 64)
    (cipher group : Nat) (paramsOk : Bool) : Except TlsError TlsConn :=
  if !checkCnsa2ServerHelloParams cipher group then
    .error .classicalCryptoForbidden
  else if c.state != .waitServerHello then
    .error .invalidState
  else if !checkAntiDowngrade selectedVer randomTail then
    .error .antiDowngradeFailed
  else if !paramsOk then
    .error .badParams
  else
    .ok { c with
      state := .waitEncExt
      negotiatedVersion := tls13Version
      negotiatedCipher := tlsCipherAes256GcmSha384
      negotiatedGroup := tlsGroupMlKem1024
      serverHelloOk := true
      antiDowngradeOk := true }

def onEncExt (c : TlsConn) (encExtOk : Bool) : TlsConn :=
  if c.state == .waitEncExt && encExtOk then
    { c with state := .waitCert }
  else
    abortedConn c

def onCertificate (c : TlsConn) (chainValid hostnameMatch : Bool) : TlsConn :=
  if c.state == .waitCert && chainValid && hostnameMatch then
    { c with
      state := .waitCertVerify
      certChainValid := true
      certHostnameOk := true }
  else
    abortedConn c

def onCertVerify (c : TlsConn) (sigScheme : Nat) (sigValid : Bool) : TlsConn :=
  if !checkCnsa2CertVerifySig sigScheme then
    abortedConnWith .classicalCryptoForbidden c
  else if c.state == .waitCertVerify && sigValid then
    { c with
      state := .waitFinished
      negotiatedSigScheme := tlsSigMlDsa87
      certVerifySigOk := true }
  else
    abortedConn c

def onCertVerifyCnsa2 (c : TlsConn) (sigScheme : Nat) (sigValid : Bool) :
    Except TlsError TlsConn :=
  if !checkCnsa2CertVerifySig sigScheme then
    .error .classicalCryptoForbidden
  else if c.state != .waitCertVerify then
    .error .invalidState
  else if !sigValid then
    .error .badCertVerifySig
  else
    .ok { c with
      state := .waitFinished
      negotiatedSigScheme := tlsSigMlDsa87
      certVerifySigOk := true }

def onServerFinished (c : TlsConn) (macValid : Bool) : TlsConn :=
  if c.state == .waitFinished && macValid then
    { c with
      state := .waitClientFinished
      serverFinishedMacOk := true
      txSeq := 0
      rxSeq := 0 }
  else
    abortedConn c

def sendClientFinished (c : TlsConn) : TlsConn :=
  if c.state == .waitClientFinished && c.serverFinishedMacOk then
    { c with
      state := .connected
      txSeq := 0
      rxSeq := 0 }
  else
    abortedConn c

def onCloseNotify (c : TlsConn) : TlsConn :=
  if c.state == .connected then
    { c with state := .closed }
  else
    abortedConn c

def onFatalAlert (c : TlsConn) : TlsConn :=
  abortedConn c

def validateRecordBounds (bufLen payloadLen : Nat) : Bool :=
  (tlsProtectedRecordMinLen <= payloadLen) &&
  (payloadLen <= tlsMaxCiphertext) &&
  (tlsRecordHeaderLen <= bufLen) &&
  (payloadLen <= bufLen - tlsRecordHeaderLen)

def validatePlaintextRecordBounds (bufLen payloadLen : Nat) : Bool :=
  (1 <= payloadLen) &&
  (payloadLen <= tlsMaxPlaintext) &&
  (tlsRecordHeaderLen <= bufLen) &&
  (payloadLen <= bufLen - tlsRecordHeaderLen)

def validateRecordHeader (contentType legacyVersion bufLen payloadLen : Nat) : Bool :=
  isValidRecordContentType contentType &&
  (legacyVersion == tls12LegacyVersion) &&
  (if contentType == tlsContentTypeAppData then
    validateRecordBounds bufLen payloadLen
   else
    validatePlaintextRecordBounds bufLen payloadLen)

def prepareAppWrite (c : TlsConn) (plaintextLen : Nat) : Option TlsConn :=
  if c.state == .connected && plaintextLen <= tlsMaxPlaintext && c.txSeq < tlsMaxRecordSeq then
    some { c with txSeq := c.txSeq + 1 }
  else
    none

def acceptAppRead (c : TlsConn) (cipherLen : Nat) : Option TlsConn :=
  if c.state == .connected &&
     tlsProtectedRecordMinLen <= cipherLen &&
     cipherLen <= tlsMaxCiphertext &&
     c.rxSeq < tlsMaxRecordSeq then
    some { c with rxSeq := c.rxSeq + 1 }
  else
    none

def acceptAppReadFramed (c : TlsConn) (bufLen payloadLen : Nat) : Option TlsConn :=
  if validateRecordBounds bufLen payloadLen then
    acceptAppRead c payloadLen
  else
    none

def onTxKeyUpdate (c : TlsConn) : Option TlsConn :=
  if c.state == .connected && c.txEpoch < tlsMaxTrafficEpoch then
    some { c with
      txEpoch := c.txEpoch + 1
      txSeq := 0 }
  else
    none

def onRxKeyUpdate (c : TlsConn) : Option TlsConn :=
  if c.state == .connected && c.rxEpoch < tlsMaxTrafficEpoch then
    some { c with
      rxEpoch := c.rxEpoch + 1
      rxSeq := 0 }
  else
    none

inductive TlsEvent where
  | clientHello
  | serverHello (selectedVer : Nat) (randomTail : BitVec 64) (cipher group : Nat) (paramsOk : Bool)
  | encExt (encExtOk : Bool)
  | certificate (chainValid hostnameMatch : Bool)
  | certVerify (sigScheme : Nat) (sigValid : Bool)
  | serverFinished (macValid : Bool)
  | clientFinished
  | closeNotify
  | fatalAlert
  | appWrite (plaintextLen : Nat)
  | appRead (cipherLen : Nat)
  | appReadFramed (bufLen payloadLen : Nat)
  | txKeyUpdate
  | rxKeyUpdate
deriving DecidableEq, Repr

def applyEvent (c : TlsConn) (ev : TlsEvent) : TlsConn :=
  match ev with
  | .clientHello => sendClientHello c
  | .serverHello v r ci gr p => onServerHello c v r ci gr p
  | .encExt ok => onEncExt c ok
  | .certificate chainOk hostOk => onCertificate c chainOk hostOk
  | .certVerify ss ok => onCertVerify c ss ok
  | .serverFinished ok => onServerFinished c ok
  | .clientFinished => sendClientFinished c
  | .closeNotify => onCloseNotify c
  | .fatalAlert => onFatalAlert c
  | .appWrite n =>
      match prepareAppWrite c n with
      | some c' => c'
      | none => abortedConn c
  | .appRead n =>
      match acceptAppRead c n with
      | some c' => c'
      | none => abortedConn c
  | .appReadFramed bufLen payloadLen =>
      match acceptAppReadFramed c bufLen payloadLen with
      | some c' => c'
      | none => abortedConn c
  | .txKeyUpdate =>
      match onTxKeyUpdate c with
      | some c' => c'
      | none => abortedConn c
  | .rxKeyUpdate =>
      match onRxKeyUpdate c with
      | some c' => c'
      | none => abortedConn c

def runEvents : TlsConn -> List TlsEvent -> TlsConn
  | c, [] => c
  | c, ev :: rest => runEvents (applyEvent c ev) rest

inductive TlsStep : TlsConn -> TlsConn -> Prop where
  | clientHello (c : TlsConn) : TlsStep c (sendClientHello c)
  | serverHello (c : TlsConn) (v : Nat) (r : BitVec 64) (ci gr : Nat) (p : Bool) :
      TlsStep c (onServerHello c v r ci gr p)
  | encExt (c : TlsConn) (ok : Bool) : TlsStep c (onEncExt c ok)
  | certificate (c : TlsConn) (chainOk hostOk : Bool) :
      TlsStep c (onCertificate c chainOk hostOk)
  | certVerify (c : TlsConn) (ss : Nat) (ok : Bool) : TlsStep c (onCertVerify c ss ok)
  | serverFinished (c : TlsConn) (ok : Bool) : TlsStep c (onServerFinished c ok)
  | clientFinished (c : TlsConn) : TlsStep c (sendClientFinished c)
  | closeNotify (c : TlsConn) : TlsStep c (onCloseNotify c)
  | fatalAlert (c : TlsConn) : TlsStep c (onFatalAlert c)
  | appWrite (c c' : TlsConn) (n : Nat) (h : prepareAppWrite c n = some c') :
      TlsStep c c'
  | appRead (c c' : TlsConn) (n : Nat) (h : acceptAppRead c n = some c') :
      TlsStep c c'
  | appReadFramed (c c' : TlsConn) (bufLen payloadLen : Nat)
      (h : acceptAppReadFramed c bufLen payloadLen = some c') :
      TlsStep c c'
  | txKeyUpdate (c c' : TlsConn) (h : onTxKeyUpdate c = some c') :
      TlsStep c c'
  | rxKeyUpdate (c c' : TlsConn) (h : onRxKeyUpdate c = some c') :
      TlsStep c c'

inductive Reachable : TlsConn -> Prop where
  | init : Reachable initialConn
  | step {c c' : TlsConn} : Reachable c -> TlsStep c c' -> Reachable c'

def sampleFreshRandom : BitVec 64 := 0x0102030405060708#64

def sampleValidHandshake : List TlsEvent :=
  [ .clientHello
  , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
  , .encExt true
  , .certificate true true
  , .certVerify tlsSigMlDsa87 true
  , .serverFinished true
  , .clientFinished ]

def sampleConnectedConn : TlsConn :=
  runEvents initialConn sampleValidHandshake

theorem tls_state_codes_match :
    TlsState.start.toCode = 0 ∧
    TlsState.connected.toCode = 6 ∧
    TlsState.aborted.toCode = 8 := by
  exact ⟨rfl, rfl, rfl⟩

theorem tls_state_toCode_injective (s1 s2 : TlsState)
    (h : s1.toCode = s2.toCode) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [TlsState.toCode, tlsStateStart, tlsStateWaitServerHello,
    tlsStateWaitEncExt, tlsStateWaitCert, tlsStateWaitCertVerify, tlsStateWaitFinished,
    tlsStateWaitClientFinished, tlsStateConnected, tlsStateClosed, tlsStateAborted] at h ⊢

theorem tls_ciphertext_exceeds_plaintext_plus_tag :
    tlsMaxPlaintext + tlsAeadTagLen ≤ tlsMaxCiphertext := by
  decide

theorem tls_ciphertext_exceeds_plaintext_inner_type_plus_tag :
    tlsMaxPlaintext + 1 + tlsAeadTagLen ≤ tlsMaxCiphertext := by
  decide

theorem tls_version_distinct_from_legacy :
    tls13Version ≠ tls12LegacyVersion := by
  decide

theorem tls_downgrade_sentinels_distinct :
    tlsDowngradeSentinel12 ≠ tlsDowngradeSentinel11 := by
  decide

theorem tls_max_record_seq_lt_u64_max :
    tlsMaxRecordSeq < 0xFFFFFFFFFFFFFFFF := by
  decide

theorem tls_max_record_seq_lt_two_pow_64 :
    tlsMaxRecordSeq < 2 ^ 64 := by
  decide

theorem tls_max_traffic_epoch_lt_two_pow_32 :
    tlsMaxTrafficEpoch < 2 ^ 32 := by
  decide

theorem checkAntiDowngrade_eq_true_iff (selectedVer : Nat) (randomTail : BitVec 64) :
    checkAntiDowngrade selectedVer randomTail = true ↔
      selectedVer = tls13Version ∧
      randomTail ≠ tlsDowngradeSentinel12 ∧
      randomTail ≠ tlsDowngradeSentinel11 := by
  unfold checkAntiDowngrade
  simp [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]

theorem checkAntiDowngrade_implies_tls13 (selectedVer : Nat) (randomTail : BitVec 64)
    (h : checkAntiDowngrade selectedVer randomTail = true) :
    selectedVer = tls13Version := by
  exact ((checkAntiDowngrade_eq_true_iff selectedVer randomTail).mp h).1

theorem checkAntiDowngrade_rejects_sentinel12 (selectedVer : Nat) :
    checkAntiDowngrade selectedVer tlsDowngradeSentinel12 = false := by
  unfold checkAntiDowngrade
  simp

theorem checkAntiDowngrade_rejects_sentinel11 (selectedVer : Nat) :
    checkAntiDowngrade selectedVer tlsDowngradeSentinel11 = false := by
  unfold checkAntiDowngrade
  simp

theorem checkAntiDowngrade_rejects_non_tls13 (selectedVer : Nat) (randomTail : BitVec 64)
    (h : selectedVer ≠ tls13Version) :
    checkAntiDowngrade selectedVer randomTail = false := by
  unfold checkAntiDowngrade
  simp [h]

theorem checkAntiDowngrade_accepts_tls13_fresh_random :
    checkAntiDowngrade tls13Version sampleFreshRandom = true := by
  decide

theorem abortedConnWith_clears_all_auth_flags (err : TlsError) (c : TlsConn) :
    (abortedConnWith err c).state = .aborted ∧
    (abortedConnWith err c).negotiatedVersion = 0 ∧
    (abortedConnWith err c).negotiatedCipher = 0 ∧
    (abortedConnWith err c).negotiatedGroup = 0 ∧
    (abortedConnWith err c).negotiatedSigScheme = 0 ∧
    (abortedConnWith err c).serverHelloOk = false ∧
    (abortedConnWith err c).antiDowngradeOk = false ∧
    (abortedConnWith err c).certChainValid = false ∧
    (abortedConnWith err c).certHostnameOk = false ∧
    (abortedConnWith err c).certVerifySigOk = false ∧
    (abortedConnWith err c).serverFinishedMacOk = false ∧
    (abortedConnWith err c).txSeq = 0 ∧
    (abortedConnWith err c).rxSeq = 0 ∧
    (abortedConnWith err c).txEpoch = 0 ∧
    (abortedConnWith err c).rxEpoch = 0 ∧
    (abortedConnWith err c).lastError = some err := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abortedConn_clears_all_auth_flags (c : TlsConn) :
    (abortedConn c).state = .aborted ∧
    (abortedConn c).negotiatedVersion = 0 ∧
    (abortedConn c).serverHelloOk = false ∧
    (abortedConn c).antiDowngradeOk = false ∧
    (abortedConn c).certChainValid = false ∧
    (abortedConn c).certHostnameOk = false ∧
    (abortedConn c).certVerifySigOk = false ∧
    (abortedConn c).serverFinishedMacOk = false ∧
    (abortedConn c).txSeq = 0 ∧
    (abortedConn c).rxSeq = 0 ∧
    (abortedConn c).txEpoch = 0 ∧
    (abortedConn c).rxEpoch = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem attack_mitm_downgrade_sentinel12_aborts :
    (onServerHello (sendClientHello initialConn) tls13Version tlsDowngradeSentinel12
      tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true).state = .aborted := by
  decide

theorem attack_mitm_downgrade_sentinel11_aborts :
    (onServerHello (sendClientHello initialConn) tls13Version tlsDowngradeSentinel11
      tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true).state = .aborted := by
  decide

theorem attack_mitm_downgrade_tls12_aborts :
    (onServerHello (sendClientHello initialConn) tls12LegacyVersion sampleFreshRandom
      tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true).state = .aborted := by
  decide

theorem attack_mitm_downgrade_sentinel12_blocks_app_write :
    prepareAppWrite
      (onServerHello (sendClientHello initialConn) tls13Version tlsDowngradeSentinel12
        tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true)
      32 = none := by
  decide

theorem attack_mitm_downgrade_sentinel12_blocks_app_read :
    acceptAppRead
      (onServerHello (sendClientHello initialConn) tls13Version tlsDowngradeSentinel12
        tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true)
      64 = none := by
  decide

theorem sendClientHello_from_start (c : TlsConn) (h : c.state = .start) :
    sendClientHello c = { c with state := .waitServerHello } := by
  unfold sendClientHello
  simp [h]

theorem sendClientHello_wrong_state_aborts (c : TlsConn) (h : c.state ≠ .start) :
    sendClientHello c = abortedConn c := by
  unfold sendClientHello
  simp [h]

theorem onServerHello_wrong_state_aborts (c : TlsConn) (v : Nat) (r : BitVec 64)
    (ci gr : Nat) (p : Bool) (h : c.state ≠ .waitServerHello) :
    (onServerHello c v r ci gr p).state = .aborted := by
  unfold onServerHello
  by_cases hc : (!checkCnsa2ServerHelloParams ci gr) = true
  · simp [hc, abortedConnWith]
  · simp [hc, h, abortedConn, abortedConnWith]

theorem onServerHello_bad_params_aborts (c : TlsConn) (v : Nat) (r : BitVec 64) (ci gr : Nat) :
    (onServerHello c v r ci gr false).state = .aborted := by
  unfold onServerHello
  by_cases hc : (!checkCnsa2ServerHelloParams ci gr) = true
  · simp [hc, abortedConnWith]
  · simp [hc, abortedConn, abortedConnWith]

theorem onEncExt_wrong_state_aborts (c : TlsConn) (ok : Bool)
    (h : c.state ≠ .waitEncExt) :
    onEncExt c ok = abortedConn c := by
  unfold onEncExt
  simp [h]

theorem onEncExt_false_aborts (c : TlsConn) :
    onEncExt c false = abortedConn c := by
  unfold onEncExt
  simp

theorem onCertificate_wrong_state_aborts (c : TlsConn) (chainOk hostOk : Bool)
    (h : c.state ≠ .waitCert) :
    onCertificate c chainOk hostOk = abortedConn c := by
  unfold onCertificate
  simp [h]

theorem onCertificate_false_chain_aborts (c : TlsConn) (hostOk : Bool) :
    onCertificate c false hostOk = abortedConn c := by
  unfold onCertificate
  simp

theorem onCertificate_hostname_mismatch_aborts (c : TlsConn) (chainOk : Bool) :
    onCertificate c chainOk false = abortedConn c := by
  unfold onCertificate
  simp

theorem onCertVerify_wrong_state_aborts (c : TlsConn) (ss : Nat) (ok : Bool)
    (h : c.state ≠ .waitCertVerify) :
    (onCertVerify c ss ok).state = .aborted := by
  unfold onCertVerify
  by_cases hc : (!checkCnsa2CertVerifySig ss) = true
  · simp [hc, abortedConnWith]
  · simp [hc, h, abortedConn, abortedConnWith]

theorem onCertVerify_false_aborts (c : TlsConn) (ss : Nat) :
    (onCertVerify c ss false).state = .aborted := by
  unfold onCertVerify
  by_cases hc : (!checkCnsa2CertVerifySig ss) = true
  · simp [hc, abortedConnWith]
  · simp [hc, abortedConn, abortedConnWith]

theorem onServerFinished_wrong_state_aborts (c : TlsConn) (ok : Bool)
    (h : c.state ≠ .waitFinished) :
    onServerFinished c ok = abortedConn c := by
  unfold onServerFinished
  simp [h]

theorem onServerFinished_false_aborts (c : TlsConn) :
    onServerFinished c false = abortedConn c := by
  unfold onServerFinished
  simp

theorem sendClientFinished_wrong_state_aborts (c : TlsConn) (h : c.state ≠ .waitClientFinished) :
    sendClientFinished c = abortedConn c := by
  unfold sendClientFinished
  simp [h]

theorem onCloseNotify_from_connected (c : TlsConn) (h : c.state = .connected) :
    onCloseNotify c = { c with state := .closed } := by
  unfold onCloseNotify
  simp [h]

theorem onCloseNotify_wrong_state_aborts (c : TlsConn) (h : c.state ≠ .connected) :
    onCloseNotify c = abortedConn c := by
  unfold onCloseNotify
  simp [h]

theorem attack_goto_fail_skip_cert_verify_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .encExt true
      , .certificate true true
      , .certVerify tlsSigMlDsa87 false ]
    c.state = .aborted ∧ prepareAppWrite c 16 = none ∧ acceptAppRead c 32 = none := by
  decide

theorem attack_goto_fail_skip_cert_chain_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .encExt true
      , .certificate false true ]
    c.state = .aborted ∧ prepareAppWrite c 16 = none ∧ acceptAppRead c 32 = none := by
  decide

theorem attack_hostname_mismatch_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .encExt true
      , .certificate true false ]
    c.state = .aborted ∧ prepareAppWrite c 16 = none ∧ acceptAppRead c 32 = none := by
  decide

theorem attack_skip_cert_verify_direct_finished_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .encExt true
      , .certificate true true
      , .serverFinished true ]
    c.state = .aborted ∧ prepareAppWrite c 16 = none ∧ acceptAppRead c 32 = none := by
  decide

theorem attack_skip_enc_ext_direct_cert_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .certificate true true ]
    c.state = .aborted ∧ prepareAppWrite c 16 = none ∧ acceptAppRead c 32 = none := by
  decide

theorem attack_forged_finished_mac_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .encExt true
      , .certificate true true
      , .certVerify tlsSigMlDsa87 true
      , .serverFinished false ]
    c.state = .aborted ∧ prepareAppWrite c 16 = none ∧ acceptAppRead c 32 = none := by
  decide

theorem attack_fatal_alert_clears_auth_flags :
    let c := runEvents sampleConnectedConn [.fatalAlert]
    c.state = .aborted ∧
    c.certVerifySigOk = false ∧
    c.serverFinishedMacOk = false ∧
    c.antiDowngradeOk = false ∧
    c.certHostnameOk = false := by
  decide

theorem full_valid_handshake_connects :
    sampleConnectedConn.state = .connected ∧
    sampleConnectedConn.negotiatedVersion = tls13Version ∧
    sampleConnectedConn.negotiatedCipher = tlsCipherAes256GcmSha384 ∧
    sampleConnectedConn.negotiatedGroup = tlsGroupMlKem1024 ∧
    sampleConnectedConn.negotiatedSigScheme = tlsSigMlDsa87 ∧
    sampleConnectedConn.serverHelloOk = true ∧
    sampleConnectedConn.antiDowngradeOk = true ∧
    sampleConnectedConn.certChainValid = true ∧
    sampleConnectedConn.certHostnameOk = true ∧
    sampleConnectedConn.certVerifySigOk = true ∧
    sampleConnectedConn.serverFinishedMacOk = true ∧
    sampleConnectedConn.txSeq = 0 ∧
    sampleConnectedConn.rxSeq = 0 ∧
    sampleConnectedConn.txEpoch = 0 ∧
    sampleConnectedConn.rxEpoch = 0 := by
  decide

theorem connInv_initial : connInv initialConn := by
  simp [connInv, initialConn]

theorem connInv_abortedConnWith (err : TlsError) (c : TlsConn) : connInv (abortedConnWith err c) := by
  simp [connInv, abortedConnWith]

theorem connInv_abortedConn (c : TlsConn) : connInv (abortedConn c) :=
  connInv_abortedConnWith .invalidState c

theorem connInv_sendClientHello (c : TlsConn) (hinv : connInv c) :
    connInv (sendClientHello c) := by
  unfold sendClientHello
  split
  case isTrue hs =>
    have hst : c.state = .start := eq_of_beq hs
    simpa [connInv, hst] using hinv
  case isFalse _ =>
    exact connInv_abortedConn c

theorem connInv_onServerHello (c : TlsConn) (v : Nat) (r : BitVec 64)
    (ci gr : Nat) (p : Bool) (hinv : connInv c) :
    connInv (onServerHello c v r ci gr p) := by
  unfold onServerHello
  split
  case isTrue _ =>
    exact connInv_abortedConnWith .classicalCryptoForbidden c
  case isFalse _ =>
    split
    case isTrue hs =>
      have h1 : c.state = .waitServerHello := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        exact hs.1.1
      rw [connInv, h1] at hinv
      rcases hinv with ⟨_, _, _, hss, _, _, hcc, hhn, hcv, hsf, htx, hrx, hte, hre⟩
      simp [connInv, hss, hcc, hhn, hcv, hsf, htx, hrx, hte, hre]
    case isFalse _ =>
      exact connInv_abortedConn c

theorem connInv_onEncExt (c : TlsConn) (ok : Bool) (hinv : connInv c) :
    connInv (onEncExt c ok) := by
  unfold onEncExt
  split
  case isTrue hs =>
    have h1 : c.state = .waitEncExt := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs.1
    rw [connInv, h1] at hinv
    simpa [connInv] using hinv
  case isFalse _ =>
    exact connInv_abortedConn c

theorem connInv_onCertificate (c : TlsConn) (chainOk hostOk : Bool) (hinv : connInv c) :
    connInv (onCertificate c chainOk hostOk) := by
  unfold onCertificate
  split
  case isTrue hs =>
    have h1 : c.state = .waitCert := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs.1.1
    rw [connInv, h1] at hinv
    rcases hinv with ⟨hv, hci, hgr, hss, hsh, had, _, _, hcv, hsf, htx, hrx, hte, hre⟩
    simp [connInv, hv, hci, hgr, hss, hsh, had, hcv, hsf, htx, hrx, hte, hre]
  case isFalse _ =>
    exact connInv_abortedConn c

theorem connInv_onCertVerify (c : TlsConn) (ss : Nat) (ok : Bool) (hinv : connInv c) :
    connInv (onCertVerify c ss ok) := by
  unfold onCertVerify
  split
  case isTrue _ =>
    exact connInv_abortedConnWith .classicalCryptoForbidden c
  case isFalse _ =>
    split
    case isTrue hs =>
      have h1 : c.state = .waitCertVerify := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        exact hs.1
      rw [connInv, h1] at hinv
      rcases hinv with ⟨hv, hci, hgr, _, hsh, had, hcc, hhn, _, hsf, htx, hrx, hte, hre⟩
      simp [connInv, hv, hci, hgr, hsh, had, hcc, hhn, hsf, htx, hrx, hte, hre]
    case isFalse _ =>
      exact connInv_abortedConn c

theorem connInv_onServerFinished (c : TlsConn) (ok : Bool) (hinv : connInv c) :
    connInv (onServerFinished c ok) := by
  unfold onServerFinished
  split
  case isTrue hs =>
    have h1 : c.state = .waitFinished := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs.1
    rw [connInv, h1] at hinv
    rcases hinv with ⟨hv, hci, hgr, hss, hsh, had, hcc, hhn, hcv, _, _, _, hte, hre⟩
    simp [connInv, authComplete, hv, hci, hgr, hss, hsh, had, hcc, hhn, hcv, hte, hre]
  case isFalse _ =>
    exact connInv_abortedConn c

theorem connInv_sendClientFinished (c : TlsConn) (hinv : connInv c) :
    connInv (sendClientFinished c) := by
  unfold sendClientFinished
  split
  case isTrue hs =>
    have h1 : c.state = .waitClientFinished := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs.1
    rw [connInv, h1] at hinv
    rcases hinv with ⟨hauth, htx, hrx, hte, hre⟩
    simp only [connInv]
    refine ⟨hauth, ?_, ?_, ?_, ?_⟩ <;> omega
  case isFalse _ =>
    exact connInv_abortedConn c

theorem connInv_onCloseNotify (c : TlsConn) (hinv : connInv c) :
    connInv (onCloseNotify c) := by
  unfold onCloseNotify
  split
  case isTrue hs =>
    have h1 : c.state = .connected := eq_of_beq hs
    rw [connInv, h1] at hinv
    exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
  case isFalse _ =>
    exact connInv_abortedConn c

theorem connInv_onFatalAlert (c : TlsConn) :
    connInv (onFatalAlert c) :=
  connInv_abortedConn c

theorem connInv_prepareAppWrite (c c' : TlsConn) (n : Nat)
    (hinv : connInv c) (h : prepareAppWrite c n = some c') :
    connInv c' := by
  unfold prepareAppWrite at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    have hst : c.state = .connected := hs.1.1
    have hlt : c.txSeq < tlsMaxRecordSeq := hs.2
    rw [connInv, hst] at hinv
    rcases hinv with ⟨hauth, _, hrx, hte, hre⟩
    simp only [connInv, hst]
    refine ⟨?_, Nat.succ_le_of_lt hlt, hrx, hte, hre⟩
    simpa [authComplete] using hauth
  case isFalse _ =>
    cases h

theorem connInv_acceptAppRead (c c' : TlsConn) (n : Nat)
    (hinv : connInv c) (h : acceptAppRead c n = some c') :
    connInv c' := by
  unfold acceptAppRead at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    have hst : c.state = .connected := hs.1.1.1
    have hlt : c.rxSeq < tlsMaxRecordSeq := hs.2
    rw [connInv, hst] at hinv
    rcases hinv with ⟨hauth, htx, _, hte, hre⟩
    simp only [connInv, hst]
    refine ⟨?_, htx, Nat.succ_le_of_lt hlt, hte, hre⟩
    simpa [authComplete] using hauth
  case isFalse _ =>
    cases h

theorem connInv_acceptAppReadFramed (c c' : TlsConn) (bufLen payloadLen : Nat)
    (hinv : connInv c) (h : acceptAppReadFramed c bufLen payloadLen = some c') :
    connInv c' := by
  unfold acceptAppReadFramed at h
  split at h
  case isTrue _ => exact connInv_acceptAppRead c c' payloadLen hinv h
  case isFalse _ => cases h

theorem connInv_onTxKeyUpdate (c c' : TlsConn)
    (hinv : connInv c) (h : onTxKeyUpdate c = some c') :
    connInv c' := by
  unfold onTxKeyUpdate at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    have hst : c.state = .connected := hs.1
    have hlt : c.txEpoch < tlsMaxTrafficEpoch := hs.2
    rw [connInv, hst] at hinv
    rcases hinv with ⟨hauth, _, hrx, _, hre⟩
    simp only [connInv, hst]
    refine ⟨?_, Nat.zero_le _, hrx, Nat.succ_le_of_lt hlt, hre⟩
    simpa [authComplete] using hauth
  case isFalse _ =>
    cases h

theorem connInv_onRxKeyUpdate (c c' : TlsConn)
    (hinv : connInv c) (h : onRxKeyUpdate c = some c') :
    connInv c' := by
  unfold onRxKeyUpdate at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    have hst : c.state = .connected := hs.1
    have hlt : c.rxEpoch < tlsMaxTrafficEpoch := hs.2
    rw [connInv, hst] at hinv
    rcases hinv with ⟨hauth, htx, _, hte, _⟩
    simp only [connInv, hst]
    refine ⟨?_, htx, Nat.zero_le _, hte, Nat.succ_le_of_lt hlt⟩
    simpa [authComplete] using hauth
  case isFalse _ =>
    cases h

theorem connInv_applyEvent (c : TlsConn) (ev : TlsEvent) (hinv : connInv c) :
    connInv (applyEvent c ev) := by
  cases ev with
  | clientHello => exact connInv_sendClientHello c hinv
  | serverHello v r ci gr p => exact connInv_onServerHello c v r ci gr p hinv
  | encExt ok => exact connInv_onEncExt c ok hinv
  | certificate chainOk hostOk => exact connInv_onCertificate c chainOk hostOk hinv
  | certVerify ss ok => exact connInv_onCertVerify c ss ok hinv
  | serverFinished ok => exact connInv_onServerFinished c ok hinv
  | clientFinished => exact connInv_sendClientFinished c hinv
  | closeNotify => exact connInv_onCloseNotify c hinv
  | fatalAlert => exact connInv_onFatalAlert c
  | appWrite n =>
      cases hw : prepareAppWrite c n with
      | none =>
          simp only [applyEvent, hw]
          exact connInv_abortedConn c
      | some c' =>
          simp only [applyEvent, hw]
          exact connInv_prepareAppWrite c c' n hinv hw
  | appRead n =>
      cases hr : acceptAppRead c n with
      | none =>
          simp only [applyEvent, hr]
          exact connInv_abortedConn c
      | some c' =>
          simp only [applyEvent, hr]
          exact connInv_acceptAppRead c c' n hinv hr
  | appReadFramed b p =>
      cases hr : acceptAppReadFramed c b p with
      | none =>
          simp only [applyEvent, hr]
          exact connInv_abortedConn c
      | some c' =>
          simp only [applyEvent, hr]
          exact connInv_acceptAppReadFramed c c' b p hinv hr
  | txKeyUpdate =>
      cases hk : onTxKeyUpdate c with
      | none =>
          simp only [applyEvent, hk]
          exact connInv_abortedConn c
      | some c' =>
          simp only [applyEvent, hk]
          exact connInv_onTxKeyUpdate c c' hinv hk
  | rxKeyUpdate =>
      cases hk : onRxKeyUpdate c with
      | none =>
          simp only [applyEvent, hk]
          exact connInv_abortedConn c
      | some c' =>
          simp only [applyEvent, hk]
          exact connInv_onRxKeyUpdate c c' hinv hk

theorem connInv_runEvents (c : TlsConn) (evs : List TlsEvent) (hinv : connInv c) :
    connInv (runEvents c evs) := by
  induction evs generalizing c with
  | nil => exact hinv
  | cons ev rest ih => exact ih (applyEvent c ev) (connInv_applyEvent c ev hinv)

theorem connInv_step {c c' : TlsConn} (hinv : connInv c) (hs : TlsStep c c') :
    connInv c' := by
  cases hs with
  | clientHello => exact connInv_sendClientHello c hinv
  | serverHello v r ci gr p => exact connInv_onServerHello c v r ci gr p hinv
  | encExt ok => exact connInv_onEncExt c ok hinv
  | certificate chainOk hostOk => exact connInv_onCertificate c chainOk hostOk hinv
  | certVerify ss ok => exact connInv_onCertVerify c ss ok hinv
  | serverFinished ok => exact connInv_onServerFinished c ok hinv
  | clientFinished => exact connInv_sendClientFinished c hinv
  | closeNotify => exact connInv_onCloseNotify c hinv
  | fatalAlert => exact connInv_onFatalAlert c
  | appWrite _ n h => exact connInv_prepareAppWrite c _ n hinv h
  | appRead _ n h => exact connInv_acceptAppRead c _ n hinv h
  | appReadFramed _ b p h => exact connInv_acceptAppReadFramed c _ b p hinv h
  | txKeyUpdate _ h => exact connInv_onTxKeyUpdate c _ hinv h
  | rxKeyUpdate _ h => exact connInv_onRxKeyUpdate c _ hinv h

theorem connInv_reachable {c : TlsConn} (hr : Reachable c) : connInv c := by
  induction hr with
  | init => exact connInv_initial
  | step _ hs ih => exact connInv_step ih hs

theorem reachable_connected_implies_all_auth_flags {c : TlsConn}
    (hr : Reachable c) (hconn : c.state = .connected) :
    c.negotiatedVersion = tls13Version ∧
    c.serverHelloOk = true ∧
    c.antiDowngradeOk = true ∧
    c.certChainValid = true ∧
    c.certHostnameOk = true ∧
    c.certVerifySigOk = true ∧
    c.serverFinishedMacOk = true := by
  have hinv := connInv_reachable hr
  rw [connInv, hconn] at hinv
  rcases hinv.1 with ⟨hv, _, _, _, hsh, had, hcc, hhn, hcv, hsf⟩
  exact ⟨hv, hsh, had, hcc, hhn, hcv, hsf⟩

theorem reachable_connected_implies_cnsa2_suite {c : TlsConn}
    (hr : Reachable c) (hconn : c.state = .connected) :
    c.negotiatedCipher = tlsCipherAes256GcmSha384 ∧
    c.negotiatedGroup = tlsGroupMlKem1024 ∧
    c.negotiatedSigScheme = tlsSigMlDsa87 := by
  have hinv := connInv_reachable hr
  rw [connInv, hconn] at hinv
  rcases hinv.1 with ⟨_, hci, hgr, hss, _, _, _, _, _, _⟩
  exact ⟨hci, hgr, hss⟩

theorem reachable_connected_seq_and_epoch_bounded {c : TlsConn}
    (hr : Reachable c) (hconn : c.state = .connected) :
    c.txSeq ≤ tlsMaxRecordSeq ∧
    c.rxSeq ≤ tlsMaxRecordSeq ∧
    c.txEpoch ≤ tlsMaxTrafficEpoch ∧
    c.rxEpoch ≤ tlsMaxTrafficEpoch := by
  have hinv := connInv_reachable hr
  rw [connInv, hconn] at hinv
  exact hinv.2

theorem reachable_closed_implies_all_auth_flags {c : TlsConn}
    (hr : Reachable c) (hcl : c.state = .closed) :
    authComplete c := by
  have hinv := connInv_reachable hr
  rw [connInv, hcl] at hinv
  exact hinv.1

theorem reachable_aborted_has_no_auth_flags {c : TlsConn}
    (hr : Reachable c) (hab : c.state = .aborted) :
    c.negotiatedVersion = 0 ∧
    c.serverHelloOk = false ∧
    c.antiDowngradeOk = false ∧
    c.certChainValid = false ∧
    c.certHostnameOk = false ∧
    c.certVerifySigOk = false ∧
    c.serverFinishedMacOk = false ∧
    c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0 := by
  have hinv := connInv_reachable hr
  rw [connInv, hab] at hinv
  rcases hinv with ⟨hv, _, _, _, hsh, had, hcc, hhn, hcv, hsf, hrest⟩
  exact ⟨hv, hsh, had, hcc, hhn, hcv, hsf, hrest⟩

theorem reachable_preauth_zero_seq_and_epoch {c : TlsConn}
    (hr : Reachable c)
    (hpre : c.state = .start ∨ c.state = .waitServerHello ∨ c.state = .waitEncExt ∨
            c.state = .waitCert ∨ c.state = .waitCertVerify ∨ c.state = .waitFinished ∨
            c.state = .waitClientFinished) :
    c.txSeq = 0 ∧ c.rxSeq = 0 ∧ c.txEpoch = 0 ∧ c.rxEpoch = 0 := by
  have hinv := connInv_reachable hr
  rcases hpre with h | h | h | h | h | h | h
  · rw [connInv, h] at hinv; exact hinv.2.2.2.2.2.2.2.2.2.2
  · rw [connInv, h] at hinv; exact hinv.2.2.2.2.2.2.2.2.2.2
  · rw [connInv, h] at hinv; exact hinv.2.2.2.2.2.2.2.2.2.2
  · rw [connInv, h] at hinv; exact hinv.2.2.2.2.2.2.2.2.2.2
  · rw [connInv, h] at hinv; exact hinv.2.2.2.2.2.2.2.2.2.2
  · rw [connInv, h] at hinv; exact hinv.2.2.2.2.2.2.2.2.2.2
  · rw [connInv, h] at hinv; exact hinv.2

theorem reachable_trace_connected_auth (evs : List TlsEvent)
    (hconn : (runEvents initialConn evs).state = .connected) :
    authComplete (runEvents initialConn evs) := by
  have hinv := connInv_runEvents initialConn evs connInv_initial
  rw [connInv, hconn] at hinv
  exact hinv.1

theorem validateRecordBounds_eq_true_iff (bufLen payloadLen : Nat) :
    validateRecordBounds bufLen payloadLen = true ↔
      tlsProtectedRecordMinLen ≤ payloadLen ∧
      payloadLen ≤ tlsMaxCiphertext ∧
      tlsRecordHeaderLen ≤ bufLen ∧
      payloadLen ≤ bufLen - tlsRecordHeaderLen := by
  unfold validateRecordBounds
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem validateRecordBounds_implies_safe (bufLen payloadLen : Nat)
    (h : validateRecordBounds bufLen payloadLen = true) :
    5 + payloadLen ≤ bufLen ∧ 17 ≤ payloadLen ∧ payloadLen ≤ 16640 := by
  rcases (validateRecordBounds_eq_true_iff bufLen payloadLen).mp h with ⟨hmin, hmax, hhdr, hsub⟩
  refine ⟨?_, hmin, hmax⟩
  change 5 ≤ bufLen at hhdr
  change payloadLen ≤ bufLen - 5 at hsub
  omega

theorem validateRecordBounds_rejects_short_header (bufLen payloadLen : Nat)
    (h : bufLen < 5) :
    validateRecordBounds bufLen payloadLen = false := by
  unfold validateRecordBounds
  simp only [tlsRecordHeaderLen]
  have hnot : ¬ (5 ≤ bufLen) := by omega
  simp [hnot]

theorem validateRecordBounds_rejects_short_payload (bufLen payloadLen : Nat)
    (h : payloadLen < 17) :
    validateRecordBounds bufLen payloadLen = false := by
  unfold validateRecordBounds
  simp only [tlsProtectedRecordMinLen, tlsAeadTagLen]
  have hnot : ¬ (17 ≤ payloadLen) := by omega
  simp [hnot]

theorem validateRecordBounds_rejects_oversize_payload (bufLen payloadLen : Nat)
    (h : payloadLen > 16640) :
    validateRecordBounds bufLen payloadLen = false := by
  unfold validateRecordBounds
  simp only [tlsMaxCiphertext]
  have hnot : ¬ (payloadLen ≤ 16640) := by omega
  simp [hnot]

theorem validateRecordBounds_rejects_truncated_buf (bufLen payloadLen : Nat)
    (h : bufLen < 5 + payloadLen) :
    validateRecordBounds bufLen payloadLen = false := by
  cases hb : validateRecordBounds bufLen payloadLen with
  | false => rfl
  | true =>
      have hs := (validateRecordBounds_implies_safe bufLen payloadLen hb).1
      omega

theorem validateRecordBounds_accepts_min_valid :
    validateRecordBounds 22 17 = true := by
  decide

theorem validateRecordBounds_accepts_max_valid :
    validateRecordBounds 16645 16640 = true := by
  decide

theorem validateRecordHeader_requires_legacy_version
    (contentType legacyVersion bufLen payloadLen : Nat)
    (h : validateRecordHeader contentType legacyVersion bufLen payloadLen = true) :
    isValidRecordContentType contentType = true ∧
    legacyVersion = tls12LegacyVersion ∧
    5 + payloadLen ≤ bufLen ∧
    (if contentType = tlsContentTypeAppData then 17 ≤ payloadLen ∧ payloadLen ≤ 16640
     else 1 ≤ payloadLen ∧ payloadLen ≤ 16384) := by
  unfold validateRecordHeader at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  by_cases hApp : contentType = tlsContentTypeAppData
  · subst hApp
    simp only [↓reduceIte] at h ⊢
    have hb := validateRecordBounds_implies_safe bufLen payloadLen h.2
    exact ⟨h.1.1, h.1.2, hb.1, hb.2.1, hb.2.2⟩
  · split at h
    · contradiction
    · unfold validatePlaintextRecordBounds at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h.2 with ⟨⟨⟨h1, hmax⟩, hhdr⟩, hsub⟩
      change 5 ≤ bufLen at hhdr
      change payloadLen ≤ bufLen - 5 at hsub
      change payloadLen ≤ 16384 at hmax
      split
      · contradiction
      · exact ⟨h.1.1, h.1.2, by omega, h1, hmax⟩

theorem validateRecordHeader_rejects_bad_version
    (contentType legacyVersion bufLen payloadLen : Nat)
    (h : legacyVersion ≠ tls12LegacyVersion) :
    validateRecordHeader contentType legacyVersion bufLen payloadLen = false := by
  unfold validateRecordHeader
  simp [h]

theorem validateRecordHeader_rejects_bad_contentType
    (contentType legacyVersion bufLen payloadLen : Nat)
    (h : isValidRecordContentType contentType = false) :
    validateRecordHeader contentType legacyVersion bufLen payloadLen = false := by
  unfold validateRecordHeader
  simp [h]

theorem acceptAppReadFramed_implies_bounds_safe (c c' : TlsConn) (bufLen payloadLen : Nat)
    (h : acceptAppReadFramed c bufLen payloadLen = some c') :
    5 + payloadLen ≤ bufLen ∧ 17 ≤ payloadLen ∧ payloadLen ≤ 16640 ∧ c.state = .connected := by
  unfold acceptAppReadFramed at h
  split at h
  case isTrue hb =>
    have hs := validateRecordBounds_implies_safe bufLen payloadLen hb
    unfold acceptAppRead at h
    split at h
    case isTrue hr =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      exact ⟨hs.1, hs.2.1, hs.2.2, hr.1.1.1⟩
    case isFalse _ =>
      cases h
  case isFalse _ =>
    cases h

theorem prepareAppWrite_requires_connected (c : TlsConn) (n : Nat)
    (h : c.state ≠ .connected) :
    prepareAppWrite c n = none := by
  unfold prepareAppWrite
  simp [h]

theorem acceptAppRead_requires_connected (c : TlsConn) (n : Nat)
    (h : c.state ≠ .connected) :
    acceptAppRead c n = none := by
  unfold acceptAppRead
  simp [h]

theorem onTxKeyUpdate_requires_connected (c : TlsConn)
    (h : c.state ≠ .connected) :
    onTxKeyUpdate c = none := by
  unfold onTxKeyUpdate
  simp [h]

theorem onRxKeyUpdate_requires_connected (c : TlsConn)
    (h : c.state ≠ .connected) :
    onRxKeyUpdate c = none := by
  unfold onRxKeyUpdate
  simp [h]

theorem onTxKeyUpdate_refuses_at_max_epoch (c : TlsConn)
    (h : c.txEpoch ≥ tlsMaxTrafficEpoch) :
    onTxKeyUpdate c = none := by
  unfold onTxKeyUpdate
  have hnot : ¬ (c.txEpoch < tlsMaxTrafficEpoch) := Nat.not_lt_of_ge h
  simp [hnot]

theorem onRxKeyUpdate_refuses_at_max_epoch (c : TlsConn)
    (h : c.rxEpoch ≥ tlsMaxTrafficEpoch) :
    onRxKeyUpdate c = none := by
  unfold onRxKeyUpdate
  have hnot : ¬ (c.rxEpoch < tlsMaxTrafficEpoch) := Nat.not_lt_of_ge h
  simp [hnot]

theorem prepareAppWrite_success_spec (c c' : TlsConn) (n : Nat)
    (h : prepareAppWrite c n = some c') :
    c.state = .connected ∧
    n ≤ tlsMaxPlaintext ∧
    c.txSeq < tlsMaxRecordSeq ∧
    c' = { c with txSeq := c.txSeq + 1 } ∧
    c'.txSeq ≤ tlsMaxRecordSeq := by
  unfold prepareAppWrite at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2, rfl, Nat.succ_le_of_lt hs.2⟩
  case isFalse _ =>
    cases h

theorem acceptAppRead_success_spec (c c' : TlsConn) (n : Nat)
    (h : acceptAppRead c n = some c') :
    c.state = .connected ∧
    tlsProtectedRecordMinLen ≤ n ∧
    n ≤ tlsMaxCiphertext ∧
    c.rxSeq < tlsMaxRecordSeq ∧
    c' = { c with rxSeq := c.rxSeq + 1 } ∧
    c'.rxSeq ≤ tlsMaxRecordSeq := by
  unfold acceptAppRead at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    exact ⟨hs.1.1.1, hs.1.1.2, hs.1.2, hs.2, rfl, Nat.succ_le_of_lt hs.2⟩
  case isFalse _ =>
    cases h

theorem prepareAppWrite_rejects_oversize_plaintext (c : TlsConn) (n : Nat)
    (h : n > tlsMaxPlaintext) :
    prepareAppWrite c n = none := by
  unfold prepareAppWrite
  have hnot : ¬ (n ≤ tlsMaxPlaintext) := by omega
  simp [hnot]

theorem acceptAppRead_rejects_bad_cipher_len (c : TlsConn) (n : Nat)
    (h : n < tlsProtectedRecordMinLen ∨ n > tlsMaxCiphertext) :
    acceptAppRead c n = none := by
  unfold acceptAppRead
  rcases h with hlt | hgt
  · have hnot : ¬ (tlsProtectedRecordMinLen ≤ n) := by omega
    simp [hnot]
  · have hnot : ¬ (n ≤ tlsMaxCiphertext) := by omega
    simp [hnot]

theorem prepareAppWrite_refuses_seq_overflow (c : TlsConn) (n : Nat)
    (h : c.txSeq = tlsMaxRecordSeq) :
    prepareAppWrite c n = none := by
  unfold prepareAppWrite
  simp [h]

theorem acceptAppRead_refuses_seq_overflow (c : TlsConn) (n : Nat)
    (h : c.rxSeq = tlsMaxRecordSeq) :
    acceptAppRead c n = none := by
  unfold acceptAppRead
  simp [h]

theorem prepareAppWrite_strict_seq_monotonic (c c' : TlsConn) (n : Nat)
    (h : prepareAppWrite c n = some c') :
    c.txSeq < c'.txSeq := by
  have hs := prepareAppWrite_success_spec c c' n h
  rw [hs.2.2.2.1]
  exact Nat.lt_succ_self c.txSeq

theorem acceptAppRead_strict_seq_monotonic (c c' : TlsConn) (n : Nat)
    (h : acceptAppRead c n = some c') :
    c.rxSeq < c'.rxSeq := by
  have hs := acceptAppRead_success_spec c c' n h
  rw [hs.2.2.2.2.1]
  exact Nat.lt_succ_self c.rxSeq

theorem onTxKeyUpdate_success_spec (c c' : TlsConn)
    (h : onTxKeyUpdate c = some c') :
    c.state = .connected ∧
    c.txEpoch < tlsMaxTrafficEpoch ∧
    c' = { c with txEpoch := c.txEpoch + 1, txSeq := 0 } := by
  unfold onTxKeyUpdate at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    exact ⟨hs.1, hs.2, rfl⟩
  case isFalse _ =>
    cases h

theorem onRxKeyUpdate_success_spec (c c' : TlsConn)
    (h : onRxKeyUpdate c = some c') :
    c.state = .connected ∧
    c.rxEpoch < tlsMaxTrafficEpoch ∧
    c' = { c with rxEpoch := c.rxEpoch + 1, rxSeq := 0 } := by
  unfold onRxKeyUpdate at h
  split at h
  case isTrue hs =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    exact ⟨hs.1, hs.2, rfl⟩
  case isFalse _ =>
    cases h

theorem onTxKeyUpdate_preserves_rx (c c' : TlsConn)
    (h : onTxKeyUpdate c = some c') :
    c'.rxEpoch = c.rxEpoch ∧ c'.rxSeq = c.rxSeq := by
  have hs := (onTxKeyUpdate_success_spec c c' h).2.2
  rw [hs]
  exact ⟨rfl, rfl⟩

theorem onRxKeyUpdate_preserves_tx (c c' : TlsConn)
    (h : onRxKeyUpdate c = some c') :
    c'.txEpoch = c.txEpoch ∧ c'.txSeq = c.txSeq := by
  have hs := (onRxKeyUpdate_success_spec c c' h).2.2
  rw [hs]
  exact ⟨rfl, rfl⟩

theorem keyUpdate_restores_sendability_after_max_seq (c : TlsConn) (n : Nat)
    (hconn : c.state = .connected)
    (hepoch : c.txEpoch < tlsMaxTrafficEpoch)
    (hmax : c.txSeq = tlsMaxRecordSeq)
    (hlen : n ≤ tlsMaxPlaintext) :
    prepareAppWrite c n = none ∧
    ∃ c1 c2,
      onTxKeyUpdate c = some c1 ∧
      prepareAppWrite c1 n = some c2 ∧
      c1.txEpoch = c.txEpoch + 1 ∧
      c1.rxEpoch = c.rxEpoch ∧
      c1.rxSeq = c.rxSeq ∧
      c1.txSeq = 0 ∧
      c2.txSeq = 1 := by
  refine ⟨prepareAppWrite_refuses_seq_overflow c n hmax, ?_⟩
  let c1 : TlsConn := { c with txEpoch := c.txEpoch + 1, txSeq := 0 }
  let c2 : TlsConn := { c1 with txSeq := 1 }
  refine ⟨c1, c2, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold onTxKeyUpdate
    simp [hconn, hepoch, c1]
  · unfold prepareAppWrite
    have hpos : 0 < tlsMaxRecordSeq := by decide
    simp [c1, c2, hconn, hlen, hpos]

theorem keyUpdate_restores_receivability_after_max_seq (c : TlsConn) (n : Nat)
    (hconn : c.state = .connected)
    (hepoch : c.rxEpoch < tlsMaxTrafficEpoch)
    (hmax : c.rxSeq = tlsMaxRecordSeq)
    (hlo : tlsProtectedRecordMinLen ≤ n)
    (hhi : n ≤ tlsMaxCiphertext) :
    acceptAppRead c n = none ∧
    ∃ c1 c2,
      onRxKeyUpdate c = some c1 ∧
      acceptAppRead c1 n = some c2 ∧
      c1.rxEpoch = c.rxEpoch + 1 ∧
      c1.txEpoch = c.txEpoch ∧
      c1.txSeq = c.txSeq ∧
      c1.rxSeq = 0 ∧
      c2.rxSeq = 1 := by
  refine ⟨acceptAppRead_refuses_seq_overflow c n hmax, ?_⟩
  let c1 : TlsConn := { c with rxEpoch := c.rxEpoch + 1, rxSeq := 0 }
  let c2 : TlsConn := { c1 with rxSeq := 1 }
  refine ⟨c1, c2, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold onRxKeyUpdate
    simp [hconn, hepoch, c1]
  · unfold acceptAppRead
    have hpos : 0 < tlsMaxRecordSeq := by decide
    simp [c1, c2, hconn, hlo, hhi, hpos]

theorem keyUpdate_tx_nonce_epoch_separation (c c' : TlsConn)
    (h : onTxKeyUpdate c = some c') :
    c'.txEpoch ≠ c.txEpoch := by
  have hs := (onTxKeyUpdate_success_spec c c' h).2.2
  rw [hs]
  exact Nat.succ_ne_self c.txEpoch

theorem keyUpdate_rx_nonce_epoch_separation (c c' : TlsConn)
    (h : onRxKeyUpdate c = some c') :
    c'.rxEpoch ≠ c.rxEpoch := by
  have hs := (onRxKeyUpdate_success_spec c c' h).2.2
  rw [hs]
  exact Nat.succ_ne_self c.rxEpoch

theorem aborted_absorbs_all_events_state (c : TlsConn) (ev : TlsEvent)
    (h : c.state = .aborted) :
    (applyEvent c ev).state = .aborted := by
  cases ev with
  | clientHello => simp [applyEvent, sendClientHello, h, abortedConn, abortedConnWith]
  | serverHello v r ci gr p =>
      unfold applyEvent onServerHello
      by_cases hc : (!checkCnsa2ServerHelloParams ci gr) = true
      · simp [hc, abortedConnWith]
      · simp [hc, h, abortedConn, abortedConnWith]
  | encExt ok => simp [applyEvent, onEncExt, h, abortedConn, abortedConnWith]
  | certificate chainOk hostOk => simp [applyEvent, onCertificate, h, abortedConn, abortedConnWith]
  | certVerify ss ok =>
      unfold applyEvent onCertVerify
      by_cases hc : (!checkCnsa2CertVerifySig ss) = true
      · simp [hc, abortedConnWith]
      · simp [hc, h, abortedConn, abortedConnWith]
  | serverFinished ok => simp [applyEvent, onServerFinished, h, abortedConn, abortedConnWith]
  | clientFinished => simp [applyEvent, sendClientFinished, h, abortedConn, abortedConnWith]
  | closeNotify => simp [applyEvent, onCloseNotify, h, abortedConn, abortedConnWith]
  | fatalAlert => simp [applyEvent, onFatalAlert, abortedConn, abortedConnWith]
  | appWrite n => simp [applyEvent, prepareAppWrite, h, abortedConn, abortedConnWith]
  | appRead n => simp [applyEvent, acceptAppRead, h, abortedConn, abortedConnWith]
  | appReadFramed b p => simp [applyEvent, acceptAppReadFramed, acceptAppRead, h, abortedConn, abortedConnWith]
  | txKeyUpdate => simp [applyEvent, onTxKeyUpdate, h, abortedConn, abortedConnWith]
  | rxKeyUpdate => simp [applyEvent, onRxKeyUpdate, h, abortedConn, abortedConnWith]

theorem aborted_runEvents_stays_aborted (c : TlsConn) (evs : List TlsEvent)
    (h : c.state = .aborted) :
    (runEvents c evs).state = .aborted := by
  induction evs generalizing c with
  | nil => exact h
  | cons ev rest ih =>
      simp only [runEvents]
      exact ih (applyEvent c ev) (aborted_absorbs_all_events_state c ev h)

theorem TlsStep_aborted_absorbing {c c' : TlsConn}
    (h : c.state = .aborted) (hs : TlsStep c c') :
    c'.state = .aborted := by
  cases hs with
  | clientHello => simp [sendClientHello, h, abortedConn, abortedConnWith]
  | serverHello v r ci gr p =>
      unfold onServerHello
      by_cases hc : (!checkCnsa2ServerHelloParams ci gr) = true
      · simp [hc, abortedConnWith]
      · simp [hc, h, abortedConn, abortedConnWith]
  | encExt ok => simp [onEncExt, h, abortedConn, abortedConnWith]
  | certificate chainOk hostOk => simp [onCertificate, h, abortedConn, abortedConnWith]
  | certVerify ss ok =>
      unfold onCertVerify
      by_cases hc : (!checkCnsa2CertVerifySig ss) = true
      · simp [hc, abortedConnWith]
      · simp [hc, h, abortedConn, abortedConnWith]
  | serverFinished ok => simp [onServerFinished, h, abortedConn, abortedConnWith]
  | clientFinished => simp [sendClientFinished, h, abortedConn, abortedConnWith]
  | closeNotify => simp [onCloseNotify, h, abortedConn, abortedConnWith]
  | fatalAlert => simp [onFatalAlert, abortedConn, abortedConnWith]
  | appWrite _ n hw =>
      rw [prepareAppWrite_requires_connected c n (by simp [h])] at hw
      cases hw
  | appRead _ n hr =>
      rw [acceptAppRead_requires_connected c n (by simp [h])] at hr
      cases hr
  | appReadFramed _ b p hf =>
      unfold acceptAppReadFramed at hf
      split at hf
      · rw [acceptAppRead_requires_connected c p (by simp [h])] at hf
        cases hf
      · cases hf
  | txKeyUpdate _ hk =>
      rw [onTxKeyUpdate_requires_connected c (by simp [h])] at hk
      cases hk
  | rxKeyUpdate _ hk =>
      rw [onRxKeyUpdate_requires_connected c (by simp [h])] at hk
      cases hk

theorem aborted_blocks_app_write (c : TlsConn) (n : Nat) (h : c.state = .aborted) :
    prepareAppWrite c n = none := by
  apply prepareAppWrite_requires_connected
  simp [h]

theorem aborted_blocks_app_read (c : TlsConn) (n : Nat) (h : c.state = .aborted) :
    acceptAppRead c n = none := by
  apply acceptAppRead_requires_connected
  simp [h]

theorem aborted_blocks_tx_key_update (c : TlsConn) (h : c.state = .aborted) :
    onTxKeyUpdate c = none := by
  apply onTxKeyUpdate_requires_connected
  simp [h]

theorem aborted_blocks_rx_key_update (c : TlsConn) (h : c.state = .aborted) :
    onRxKeyUpdate c = none := by
  apply onRxKeyUpdate_requires_connected
  simp [h]

theorem closed_blocks_app_write (c : TlsConn) (n : Nat) (h : c.state = .closed) :
    prepareAppWrite c n = none := by
  apply prepareAppWrite_requires_connected
  simp [h]

theorem closed_blocks_app_read (c : TlsConn) (n : Nat) (h : c.state = .closed) :
    acceptAppRead c n = none := by
  apply acceptAppRead_requires_connected
  simp [h]

theorem closed_blocks_tx_key_update (c : TlsConn) (h : c.state = .closed) :
    onTxKeyUpdate c = none := by
  apply onTxKeyUpdate_requires_connected
  simp [h]

theorem closed_blocks_rx_key_update (c : TlsConn) (h : c.state = .closed) :
    onRxKeyUpdate c = none := by
  apply onRxKeyUpdate_requires_connected
  simp [h]

theorem closed_cannot_reconnect (c : TlsConn) (ev : TlsEvent) (h : c.state = .closed) :
    (applyEvent c ev).state = .aborted := by
  cases ev with
  | clientHello => simp [applyEvent, sendClientHello, h, abortedConn, abortedConnWith]
  | serverHello v r ci gr p =>
      unfold applyEvent onServerHello
      by_cases hc : (!checkCnsa2ServerHelloParams ci gr) = true
      · simp [hc, abortedConnWith]
      · simp [hc, h, abortedConn, abortedConnWith]
  | encExt ok => simp [applyEvent, onEncExt, h, abortedConn, abortedConnWith]
  | certificate chainOk hostOk => simp [applyEvent, onCertificate, h, abortedConn, abortedConnWith]
  | certVerify ss ok =>
      unfold applyEvent onCertVerify
      by_cases hc : (!checkCnsa2CertVerifySig ss) = true
      · simp [hc, abortedConnWith]
      · simp [hc, h, abortedConn, abortedConnWith]
  | serverFinished ok => simp [applyEvent, onServerFinished, h, abortedConn, abortedConnWith]
  | clientFinished => simp [applyEvent, sendClientFinished, h, abortedConn, abortedConnWith]
  | closeNotify => simp [applyEvent, onCloseNotify, h, abortedConn, abortedConnWith]
  | fatalAlert => simp [applyEvent, onFatalAlert, abortedConn, abortedConnWith]
  | appWrite n => simp [applyEvent, prepareAppWrite, h, abortedConn, abortedConnWith]
  | appRead n => simp [applyEvent, acceptAppRead, h, abortedConn, abortedConnWith]
  | appReadFramed b p => simp [applyEvent, acceptAppReadFramed, acceptAppRead, h, abortedConn, abortedConnWith]
  | txKeyUpdate => simp [applyEvent, onTxKeyUpdate, h, abortedConn, abortedConnWith]
  | rxKeyUpdate => simp [applyEvent, onRxKeyUpdate, h, abortedConn, abortedConnWith]

theorem prepareAppWrite_accepts_max_plaintext_when_connected :
    (prepareAppWrite sampleConnectedConn tlsMaxPlaintext).isSome = true := by
  decide

theorem acceptAppRead_accepts_max_ciphertext_when_connected :
    (acceptAppRead sampleConnectedConn tlsMaxCiphertext).isSome = true := by
  decide

theorem attack_tx_key_update_does_not_reset_rx :
    let c0 := { sampleConnectedConn with txSeq := 10, rxSeq := 25 }
    onTxKeyUpdate c0 = some { c0 with txEpoch := 1, txSeq := 0 } := by
  decide

theorem attack_tx_key_update_saturated_rejected :
    let c0 := { sampleConnectedConn with txEpoch := tlsMaxTrafficEpoch }
    onTxKeyUpdate c0 = none := by
  decide

theorem isAllowedTlsCipher_eq_true_iff (cipher : Nat) :
    isAllowedTlsCipher cipher = true ↔ cipher = tlsCipherAes256GcmSha384 := by
  unfold isAllowedTlsCipher
  simp [beq_iff_eq]

theorem isAllowedTlsGroup_eq_true_iff (group : Nat) :
    isAllowedTlsGroup group = true ↔ group = tlsGroupMlKem1024 := by
  unfold isAllowedTlsGroup
  simp [beq_iff_eq]

theorem isAllowedTlsSigScheme_eq_true_iff (sigScheme : Nat) :
    isAllowedTlsSigScheme sigScheme = true ↔ sigScheme = tlsSigMlDsa87 := by
  unfold isAllowedTlsSigScheme
  simp [beq_iff_eq]

theorem checkCnsa2ServerHelloParams_eq_true_iff (cipher group : Nat) :
    checkCnsa2ServerHelloParams cipher group = true ↔
      cipher = tlsCipherAes256GcmSha384 ∧ group = tlsGroupMlKem1024 := by
  unfold checkCnsa2ServerHelloParams
  simp [Bool.and_eq_true, isAllowedTlsCipher_eq_true_iff, isAllowedTlsGroup_eq_true_iff]

theorem onServerHello_non_cnsa2_aborts_classicalForbidden
    (c : TlsConn) (v : Nat) (r : BitVec 64) (ci gr : Nat) (p : Bool)
    (hbad : checkCnsa2ServerHelloParams ci gr = false) :
    (onServerHello c v r ci gr p).state = .aborted ∧
    (onServerHello c v r ci gr p).lastError = some .classicalCryptoForbidden := by
  unfold onServerHello
  simp [hbad, abortedConnWith]

theorem onServerHelloCnsa2_non_cnsa2_aborts_classicalForbidden
    (c : TlsConn) (v : Nat) (r : BitVec 64) (ci gr : Nat) (p : Bool)
    (hbad : checkCnsa2ServerHelloParams ci gr = false) :
    onServerHelloCnsa2 c v r ci gr p = .error .classicalCryptoForbidden := by
  unfold onServerHelloCnsa2
  simp [hbad]

theorem onCertVerify_non_cnsa2_aborts_classicalForbidden
    (c : TlsConn) (ss : Nat) (ok : Bool)
    (hbad : checkCnsa2CertVerifySig ss = false) :
    (onCertVerify c ss ok).state = .aborted ∧
    (onCertVerify c ss ok).lastError = some .classicalCryptoForbidden := by
  unfold onCertVerify
  simp [hbad, abortedConnWith]

theorem onCertVerifyCnsa2_non_cnsa2_aborts_classicalForbidden
    (c : TlsConn) (ss : Nat) (ok : Bool)
    (hbad : checkCnsa2CertVerifySig ss = false) :
    onCertVerifyCnsa2 c ss ok = .error .classicalCryptoForbidden := by
  unfold onCertVerifyCnsa2
  simp [hbad]

theorem tls_rejects_aes128_gcm_sha256_0x1301
    (c : TlsConn) (v : Nat) (r : BitVec 64) (gr : Nat) (p : Bool) :
    (onServerHello c v r 0x1301 gr p).state = .aborted ∧
    (onServerHello c v r 0x1301 gr p).lastError = some .classicalCryptoForbidden ∧
    onServerHelloCnsa2 c v r 0x1301 gr p = .error .classicalCryptoForbidden := by
  have hb : checkCnsa2ServerHelloParams 0x1301 gr = false := by
    simp [checkCnsa2ServerHelloParams, isAllowedTlsCipher, tlsCipherAes256GcmSha384]
  exact ⟨(onServerHello_non_cnsa2_aborts_classicalForbidden c v r 0x1301 gr p hb).1,
         (onServerHello_non_cnsa2_aborts_classicalForbidden c v r 0x1301 gr p hb).2,
         onServerHelloCnsa2_non_cnsa2_aborts_classicalForbidden c v r 0x1301 gr p hb⟩

theorem tls_rejects_chacha20_poly1305_0x1303
    (c : TlsConn) (v : Nat) (r : BitVec 64) (gr : Nat) (p : Bool) :
    (onServerHello c v r 0x1303 gr p).state = .aborted ∧
    (onServerHello c v r 0x1303 gr p).lastError = some .classicalCryptoForbidden ∧
    onServerHelloCnsa2 c v r 0x1303 gr p = .error .classicalCryptoForbidden := by
  have hb : checkCnsa2ServerHelloParams 0x1303 gr = false := by
    simp [checkCnsa2ServerHelloParams, isAllowedTlsCipher, tlsCipherAes256GcmSha384]
  exact ⟨(onServerHello_non_cnsa2_aborts_classicalForbidden c v r 0x1303 gr p hb).1,
         (onServerHello_non_cnsa2_aborts_classicalForbidden c v r 0x1303 gr p hb).2,
         onServerHelloCnsa2_non_cnsa2_aborts_classicalForbidden c v r 0x1303 gr p hb⟩

theorem tls_rejects_x25519_0x001D
    (c : TlsConn) (v : Nat) (r : BitVec 64) (ci : Nat) (p : Bool) :
    (onServerHello c v r ci 0x001D p).state = .aborted ∧
    (onServerHello c v r ci 0x001D p).lastError = some .classicalCryptoForbidden ∧
    onServerHelloCnsa2 c v r ci 0x001D p = .error .classicalCryptoForbidden := by
  have hb : checkCnsa2ServerHelloParams ci 0x001D = false := by
    simp [checkCnsa2ServerHelloParams, isAllowedTlsGroup, tlsGroupMlKem1024]
  exact ⟨(onServerHello_non_cnsa2_aborts_classicalForbidden c v r ci 0x001D p hb).1,
         (onServerHello_non_cnsa2_aborts_classicalForbidden c v r ci 0x001D p hb).2,
         onServerHelloCnsa2_non_cnsa2_aborts_classicalForbidden c v r ci 0x001D p hb⟩

theorem tls_rejects_secp256r1_0x0017
    (c : TlsConn) (v : Nat) (r : BitVec 64) (ci : Nat) (p : Bool) :
    (onServerHello c v r ci 0x0017 p).state = .aborted ∧
    (onServerHello c v r ci 0x0017 p).lastError = some .classicalCryptoForbidden ∧
    onServerHelloCnsa2 c v r ci 0x0017 p = .error .classicalCryptoForbidden := by
  have hb : checkCnsa2ServerHelloParams ci 0x0017 = false := by
    simp [checkCnsa2ServerHelloParams, isAllowedTlsGroup, tlsGroupMlKem1024]
  exact ⟨(onServerHello_non_cnsa2_aborts_classicalForbidden c v r ci 0x0017 p hb).1,
         (onServerHello_non_cnsa2_aborts_classicalForbidden c v r ci 0x0017 p hb).2,
         onServerHelloCnsa2_non_cnsa2_aborts_classicalForbidden c v r ci 0x0017 p hb⟩

theorem tls_rejects_ed25519_0x0807
    (c : TlsConn) (ok : Bool) :
    (onCertVerify c 0x0807 ok).state = .aborted ∧
    (onCertVerify c 0x0807 ok).lastError = some .classicalCryptoForbidden ∧
    onCertVerifyCnsa2 c 0x0807 ok = .error .classicalCryptoForbidden := by
  have hb : checkCnsa2CertVerifySig 0x0807 = false := by
    simp [checkCnsa2CertVerifySig, isAllowedTlsSigScheme, tlsSigMlDsa87]
  exact ⟨(onCertVerify_non_cnsa2_aborts_classicalForbidden c 0x0807 ok hb).1,
         (onCertVerify_non_cnsa2_aborts_classicalForbidden c 0x0807 ok hb).2,
         onCertVerifyCnsa2_non_cnsa2_aborts_classicalForbidden c 0x0807 ok hb⟩

theorem tls_rejects_rsa_pss_0x0804
    (c : TlsConn) (ok : Bool) :
    (onCertVerify c 0x0804 ok).state = .aborted ∧
    (onCertVerify c 0x0804 ok).lastError = some .classicalCryptoForbidden ∧
    onCertVerifyCnsa2 c 0x0804 ok = .error .classicalCryptoForbidden := by
  have hb : checkCnsa2CertVerifySig 0x0804 = false := by
    simp [checkCnsa2CertVerifySig, isAllowedTlsSigScheme, tlsSigMlDsa87]
  exact ⟨(onCertVerify_non_cnsa2_aborts_classicalForbidden c 0x0804 ok hb).1,
         (onCertVerify_non_cnsa2_aborts_classicalForbidden c 0x0804 ok hb).2,
         onCertVerifyCnsa2_non_cnsa2_aborts_classicalForbidden c 0x0804 ok hb⟩

theorem attack_trace_classical_cipher_0x1301_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes128GcmSha256 tlsGroupMlKem1024 true ]
    c.state = .aborted ∧ c.lastError = some .classicalCryptoForbidden := by
  decide

theorem attack_trace_classical_group_0x001D_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupX25519 true ]
    c.state = .aborted ∧ c.lastError = some .classicalCryptoForbidden := by
  decide

theorem attack_trace_classical_sig_0x0807_aborts :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .encExt true
      , .certificate true true
      , .certVerify tlsSigEd25519 true ]
    c.state = .aborted ∧ c.lastError = some .classicalCryptoForbidden := by
  decide

structure TlsKeyScheduleSecrets where
  handshakeSecretZeroed : Bool
  serverHsTrafficZeroed : Bool
  clientHsTrafficZeroed : Bool
  masterSecretZeroed : Bool
  serverAppTrafficZeroed : Bool
  clientAppTrafficZeroed : Bool
  txKeyZeroed : Bool
  rxKeyZeroed : Bool
  txIvZeroed : Bool
  rxIvZeroed : Bool
  transcriptZeroed : Bool
deriving DecidableEq, Repr

def allTlsSecretsZeroed (s : TlsKeyScheduleSecrets) : Prop :=
  s.handshakeSecretZeroed = true ∧
  s.serverHsTrafficZeroed = true ∧
  s.clientHsTrafficZeroed = true ∧
  s.masterSecretZeroed = true ∧
  s.serverAppTrafficZeroed = true ∧
  s.clientAppTrafficZeroed = true ∧
  s.txKeyZeroed = true ∧
  s.rxKeyZeroed = true ∧
  s.txIvZeroed = true ∧
  s.rxIvZeroed = true ∧
  s.transcriptZeroed = true

structure TlsCryptoSession where
  conn : TlsConn
  transcript : List (BitVec 8)
  handshakeDerived : Bool
  masterDerived : Bool
  kemSharedOk : Bool
  secrets : TlsKeyScheduleSecrets
deriving DecidableEq, Repr

def zeroedSecrets : TlsKeyScheduleSecrets := {
  handshakeSecretZeroed := true
  serverHsTrafficZeroed := true
  clientHsTrafficZeroed := true
  masterSecretZeroed := true
  serverAppTrafficZeroed := true
  clientAppTrafficZeroed := true
  txKeyZeroed := true
  rxKeyZeroed := true
  txIvZeroed := true
  rxIvZeroed := true
  transcriptZeroed := true
}

def liveSecrets : TlsKeyScheduleSecrets := {
  handshakeSecretZeroed := false
  serverHsTrafficZeroed := false
  clientHsTrafficZeroed := false
  masterSecretZeroed := false
  serverAppTrafficZeroed := false
  clientAppTrafficZeroed := false
  txKeyZeroed := false
  rxKeyZeroed := false
  txIvZeroed := false
  rxIvZeroed := false
  transcriptZeroed := false
}

def tls13TranscriptAbsorb (s : TlsCryptoSession) (msg : List (BitVec 8)) : TlsCryptoSession :=
  { s with transcript := s.transcript ++ msg }

def tls13DeriveHandshakeKeysKemDecaps (s : TlsCryptoSession) (kemOk : Bool) : TlsCryptoSession :=
  if s.conn.state != .waitEncExt || !kemOk then
    { s with
      conn := abortedConn s.conn
      handshakeDerived := false
      kemSharedOk := false
      secrets := zeroedSecrets }
  else
    { s with
      handshakeDerived := true
      kemSharedOk := true }

def tls13CloseAndZeroize (s : TlsCryptoSession) : TlsCryptoSession :=
  { conn := onCloseNotify s.conn
    transcript := []
    handshakeDerived := false
    masterDerived := false
    kemSharedOk := false
    secrets := zeroedSecrets }

def tls13DeriveAppKeysAndSendClientFinished (s : TlsCryptoSession) : TlsCryptoSession :=
  if s.conn.state != .waitClientFinished || !s.handshakeDerived || !s.conn.serverFinishedMacOk then
    { s with
      conn := abortedConn s.conn
      secrets := zeroedSecrets }
  else
    { s with
      conn := sendClientFinished s.conn
      masterDerived := true
      secrets := { liveSecrets with
        handshakeSecretZeroed := true
        serverHsTrafficZeroed := true
        clientHsTrafficZeroed := true } }

theorem attack_app_write_before_client_finished_rejected :
    let c := runEvents initialConn
      [ .clientHello
      , .serverHello tls13Version sampleFreshRandom tlsCipherAes256GcmSha384 tlsGroupMlKem1024 true
      , .encExt true
      , .certificate true true
      , .certVerify tlsSigMlDsa87 true
      , .serverFinished true ]
    c.state = .waitClientFinished ∧
    prepareAppWrite c 32 = none ∧
    acceptAppRead c 48 = none ∧
    onTxKeyUpdate c = none ∧
    onRxKeyUpdate c = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem attack_record_seq_2_pow_24_overflow_rejected (c : TlsConn) (n : Nat) :
    prepareAppWrite { c with txSeq := 16777216 } n = none ∧
    acceptAppRead { c with rxSeq := 16777216 } n = none := by
  exact ⟨prepareAppWrite_refuses_seq_overflow { c with txSeq := 16777216 } n rfl,
         acceptAppRead_refuses_seq_overflow { c with rxSeq := 16777216 } n rfl⟩

theorem attack_oversize_plaintext_16385_rejected (c : TlsConn) :
    prepareAppWrite c 16385 = none := by
  exact prepareAppWrite_rejects_oversize_plaintext c 16385 (by decide)

theorem attack_protected_record_len_16_rejected (c : TlsConn) :
    validateRecordBounds 21 16 = false ∧
    validateRecordHeader tlsContentTypeAppData tls12LegacyVersion 21 16 = false ∧
    acceptAppRead c 16 = none := by
  refine ⟨by decide, by decide, acceptAppRead_rejects_bad_cipher_len c 16 (by decide)⟩

theorem attack_non_appData_oversize_16385_rejected :
    validateRecordHeader tlsContentTypeHandshake tls12LegacyVersion 16390 16385 = false ∧
    validateRecordHeader tlsContentTypeAlert tls12LegacyVersion 6 0 = false ∧
    validateRecordHeader tlsContentTypeHandshake tls12LegacyVersion 16389 16384 = true := by
  decide

theorem tls13_kem_decaps_failure_aborts_and_zeroizes (s : TlsCryptoSession) :
    let s' := tls13DeriveHandshakeKeysKemDecaps s false
    s'.conn.state = .aborted ∧
    s'.kemSharedOk = false ∧
    allTlsSecretsZeroed s'.secrets := by
  simp [tls13DeriveHandshakeKeysKemDecaps, abortedConn, abortedConnWith,
    allTlsSecretsZeroed, zeroedSecrets]

theorem tls13_closeNotify_zeroizes_all_secrets (s : TlsCryptoSession) :
    let s' := tls13CloseAndZeroize s
    s'.transcript = [] ∧
    s'.handshakeDerived = false ∧
    s'.masterDerived = false ∧
    allTlsSecretsZeroed s'.secrets := by
  simp [tls13CloseAndZeroize, allTlsSecretsZeroed, zeroedSecrets]

theorem tls13_clientFinished_clears_handshake_secrets (s : TlsCryptoSession)
    (hState : s.conn.state = .waitClientFinished)
    (hHs : s.handshakeDerived = true)
    (hMac : s.conn.serverFinishedMacOk = true) :
    let s' := tls13DeriveAppKeysAndSendClientFinished s
    s'.conn.state = .connected ∧
    s'.masterDerived = true ∧
    s'.secrets.handshakeSecretZeroed = true ∧
    s'.secrets.serverHsTrafficZeroed = true ∧
    s'.secrets.clientHsTrafficZeroed = true := by
  simp [tls13DeriveAppKeysAndSendClientFinished, sendClientFinished, hState, hHs, hMac, liveSecrets]

end BraceSec
