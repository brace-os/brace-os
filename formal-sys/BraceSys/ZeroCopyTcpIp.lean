set_option autoImplicit false

namespace BraceSys

def ethHdrLen : Nat := 14
def ethTypeIpv4 : Nat := 0x0800
def ipv4Version : Nat := 4
def ipv4ProtoTcp : Nat := 6
def ipv4ProtoUdp : Nat := 17
def ipv4MaxTotalLen : Nat := 65535
def ipv4FragMask : Nat := 0x3FFF
def minIpv4HdrLen : Nat := 20
def maxIpv4HdrLen : Nat := 60
def udpHdrLen : Nat := 8
def minTcpHdrLen : Nat := 20
def maxTcpHdrLen : Nat := 60
def maxRcvWnd : Nat := 0x3FFFFFFF
def maxChallengeAcksPerWindow : Nat := 10

def minEthIpv4UdpFrameLen : Nat := ethHdrLen + minIpv4HdrLen + udpHdrLen
def minEthIpv4TcpFrameLen : Nat := ethHdrLen + minIpv4HdrLen + minTcpHdrLen

def ipv4HdrLenOf (ihl : Nat) : Nat := ihl * 4
def tcpHdrLenOf (dataOff : Nat) : Nat := dataOff * 4

structure PayloadSlice where
  payloadOff : Nat
  payloadLen : Nat
  deriving DecidableEq, Repr

def sliceInFrame (frameLen : Nat) (s : PayloadSlice) : Bool :=
  s.payloadOff + s.payloadLen <= frameLen

def validateEthIpv4Udp (frameLen ihl totalLen udpLen : Nat) : Option PayloadSlice :=
  let ipHdrLen := ihl * 4
  if frameLen >= 14 &&
     ihl >= 5 && ihl <= 15 &&
     totalLen <= ipv4MaxTotalLen &&
     totalLen >= ipHdrLen + 8 &&
     udpLen >= 8 &&
     udpLen <= totalLen - ipHdrLen &&
     14 + totalLen <= frameLen then
    some { payloadOff := 14 + ipHdrLen + 8, payloadLen := udpLen - 8 }
  else
    none

def validateEthIpv4Tcp (frameLen ihl totalLen dataOff : Nat) : Option PayloadSlice :=
  let ipHdrLen := ihl * 4
  let tcpHdrLen := dataOff * 4
  if frameLen >= 14 &&
     ihl >= 5 && ihl <= 15 &&
     dataOff >= 5 && dataOff <= 15 &&
     totalLen <= ipv4MaxTotalLen &&
     totalLen >= ipHdrLen + tcpHdrLen &&
     14 + totalLen <= frameLen then
    some { payloadOff := 14 + ipHdrLen + tcpHdrLen, payloadLen := totalLen - ipHdrLen - tcpHdrLen }
  else
    none

def validateEthIpv4UdpHdr (frameLen ethType version ihl protocol flagsFrag totalLen udpLen : Nat) :
    Option PayloadSlice :=
  if ethType == ethTypeIpv4 &&
     version == ipv4Version &&
     protocol == ipv4ProtoUdp &&
     (flagsFrag &&& ipv4FragMask) == 0 then
    validateEthIpv4Udp frameLen ihl totalLen udpLen
  else
    none

def validateEthIpv4TcpHdr (frameLen ethType version ihl protocol flagsFrag totalLen dataOff : Nat) :
    Option PayloadSlice :=
  if ethType == ethTypeIpv4 &&
     version == ipv4Version &&
     protocol == ipv4ProtoTcp &&
     (flagsFrag &&& ipv4FragMask) == 0 then
    validateEthIpv4Tcp frameLen ihl totalLen dataOff
  else
    none

def fold32 (sum : Nat) : BitVec 16 :=
  let step1 := (sum &&& 0xFFFF) + (sum >>> 16)
  let step2 := (step1 &&& 0xFFFF) + (step1 >>> 16)
  let step3 := (step2 &&& 0xFFFF) + (step2 >>> 16)
  BitVec.ofNat 16 step3

def onesComplementChecksum (sum : Nat) : BitVec 16 :=
  ~~~(fold32 sum)

def udpFinalizeChecksum (sum : Nat) : BitVec 16 :=
  let c := onesComplementChecksum sum
  if c == 0x0000#16 then 0xFFFF#16 else c

def sumWordsBE : List (BitVec 8) → Nat
  | [] => 0
  | [b] => b.toNat * 256
  | hi :: lo :: rest => hi.toNat * 256 + lo.toNat + sumWordsBE rest

def rfc1071Checksum (bytes : List (BitVec 8)) : BitVec 16 :=
  onesComplementChecksum (sumWordsBE bytes)

theorem validateEthIpv4Udp_some_iff
    (frameLen ihl totalLen udpLen : Nat) (s : PayloadSlice) :
    validateEthIpv4Udp frameLen ihl totalLen udpLen = some s ↔
      frameLen >= 14 ∧
      ihl >= 5 ∧
      ihl <= 15 ∧
      totalLen <= ipv4MaxTotalLen ∧
      totalLen >= ipv4HdrLenOf ihl + udpHdrLen ∧
      udpLen >= udpHdrLen ∧
      udpLen <= totalLen - ipv4HdrLenOf ihl ∧
      ethHdrLen + totalLen <= frameLen ∧
      s = { payloadOff := ethHdrLen + ipv4HdrLenOf ihl + udpHdrLen
            payloadLen := udpLen - udpHdrLen } := by
  unfold validateEthIpv4Udp ipv4HdrLenOf ethHdrLen udpHdrLen ipv4MaxTotalLen
  by_cases h :
      frameLen >= 14 ∧ ihl >= 5 ∧ ihl <= 15 ∧ totalLen <= 65535 ∧
      totalLen >= ihl * 4 + 8 ∧ udpLen >= 8 ∧ udpLen <= totalLen - ihl * 4 ∧
      14 + totalLen <= frameLen
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hb : (decide (frameLen >= 14) && decide (ihl >= 5) && decide (ihl <= 15) &&
        decide (totalLen <= 65535) && decide (totalLen >= ihl * 4 + 8) &&
        decide (udpLen >= 8) && decide (udpLen <= totalLen - ihl * 4) &&
        decide (14 + totalLen <= frameLen)) = true := by
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [hb, ↓reduceIte, Option.some.injEq]
    constructor
    · intro hs; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs.symm⟩
    · intro ⟨_, _, _, _, _, _, _, _, hs⟩; exact hs.symm
  · have hb : (decide (frameLen >= 14) && decide (ihl >= 5) && decide (ihl <= 15) &&
        decide (totalLen <= 65535) && decide (totalLen >= ihl * 4 + 8) &&
        decide (udpLen >= 8) && decide (udpLen <= totalLen - ihl * 4) &&
        decide (14 + totalLen <= frameLen)) = false := by
      cases hq : (decide (frameLen >= 14) && decide (ihl >= 5) && decide (ihl <= 15) &&
          decide (totalLen <= 65535) && decide (totalLen >= ihl * 4 + 8) &&
          decide (udpLen >= 8) && decide (udpLen <= totalLen - ihl * 4) &&
          decide (14 + totalLen <= frameLen))
      · rfl
      · exfalso
        apply h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        exact ⟨hq.1.1.1.1.1.1.1, hq.1.1.1.1.1.1.2, hq.1.1.1.1.1.2, hq.1.1.1.1.2,
               hq.1.1.1.2, hq.1.1.2, hq.1.2, hq.2⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
    exact h ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem validateEthIpv4Tcp_some_iff
    (frameLen ihl totalLen dataOff : Nat) (s : PayloadSlice) :
    validateEthIpv4Tcp frameLen ihl totalLen dataOff = some s ↔
      frameLen >= 14 ∧
      ihl >= 5 ∧
      ihl <= 15 ∧
      dataOff >= 5 ∧
      dataOff <= 15 ∧
      totalLen <= ipv4MaxTotalLen ∧
      totalLen >= ipv4HdrLenOf ihl + tcpHdrLenOf dataOff ∧
      ethHdrLen + totalLen <= frameLen ∧
      s = { payloadOff := ethHdrLen + ipv4HdrLenOf ihl + tcpHdrLenOf dataOff
            payloadLen := totalLen - ipv4HdrLenOf ihl - tcpHdrLenOf dataOff } := by
  unfold validateEthIpv4Tcp ipv4HdrLenOf tcpHdrLenOf ethHdrLen ipv4MaxTotalLen
  by_cases h :
      frameLen >= 14 ∧ ihl >= 5 ∧ ihl <= 15 ∧ dataOff >= 5 ∧ dataOff <= 15 ∧
      totalLen <= 65535 ∧ totalLen >= ihl * 4 + dataOff * 4 ∧ 14 + totalLen <= frameLen
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hb : (decide (frameLen >= 14) && decide (ihl >= 5) && decide (ihl <= 15) &&
        decide (dataOff >= 5) && decide (dataOff <= 15) && decide (totalLen <= 65535) &&
        decide (totalLen >= ihl * 4 + dataOff * 4) && decide (14 + totalLen <= frameLen)) = true := by
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [hb, ↓reduceIte, Option.some.injEq]
    constructor
    · intro hs; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs.symm⟩
    · intro ⟨_, _, _, _, _, _, _, _, hs⟩; exact hs.symm
  · have hb : (decide (frameLen >= 14) && decide (ihl >= 5) && decide (ihl <= 15) &&
        decide (dataOff >= 5) && decide (dataOff <= 15) && decide (totalLen <= 65535) &&
        decide (totalLen >= ihl * 4 + dataOff * 4) && decide (14 + totalLen <= frameLen)) = false := by
      cases hq : (decide (frameLen >= 14) && decide (ihl >= 5) && decide (ihl <= 15) &&
          decide (dataOff >= 5) && decide (dataOff <= 15) && decide (totalLen <= 65535) &&
          decide (totalLen >= ihl * 4 + dataOff * 4) && decide (14 + totalLen <= frameLen))
      · rfl
      · exfalso
        apply h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        exact ⟨hq.1.1.1.1.1.1.1, hq.1.1.1.1.1.1.2, hq.1.1.1.1.1.2, hq.1.1.1.1.2,
               hq.1.1.1.2, hq.1.1.2, hq.1.2, hq.2⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
    exact h ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem udp_slice_end_le_total
    (frameLen ihl totalLen udpLen : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Udp frameLen ihl totalLen udpLen = some s) :
    s.payloadOff + s.payloadLen <= ethHdrLen + totalLen := by
  have ⟨_, _, _, _, hTot, hUmin, hUmax, _, hs⟩ :=
    (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp h
  subst hs
  simp only [ipv4HdrLenOf, ethHdrLen, udpHdrLen] at hTot hUmin hUmax ⊢
  omega

theorem udp_slice_contained
    (frameLen ihl totalLen udpLen : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Udp frameLen ihl totalLen udpLen = some s) :
    s.payloadOff + s.payloadLen <= frameLen := by
  have ⟨_, _, _, _, _, _, _, hFrame, _⟩ :=
    (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp h
  have hEnd := udp_slice_end_le_total frameLen ihl totalLen udpLen s h
  omega

theorem udp_slice_in_frame_bool
    (frameLen ihl totalLen udpLen : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Udp frameLen ihl totalLen udpLen = some s) :
    sliceInFrame frameLen s = true := by
  unfold sliceInFrame
  exact decide_eq_true (udp_slice_contained frameLen ihl totalLen udpLen s h)

theorem udp_slice_min_offset
    (frameLen ihl totalLen udpLen : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Udp frameLen ihl totalLen udpLen = some s) :
    s.payloadOff >= ethHdrLen + minIpv4HdrLen + udpHdrLen := by
  have ⟨_, hIhl, _, _, _, _, _, _, hs⟩ :=
    (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp h
  subst hs
  simp only [ipv4HdrLenOf, ethHdrLen, minIpv4HdrLen, udpHdrLen]
  omega

theorem udp_slice_frame_ge_min
    (frameLen ihl totalLen udpLen : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Udp frameLen ihl totalLen udpLen = some s) :
    frameLen >= minEthIpv4UdpFrameLen := by
  have hCont := udp_slice_contained frameLen ihl totalLen udpLen s h
  have hMin := udp_slice_min_offset frameLen ihl totalLen udpLen s h
  simp only [minEthIpv4UdpFrameLen]
  omega

theorem tcp_slice_exact_end
    (frameLen ihl totalLen dataOff : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Tcp frameLen ihl totalLen dataOff = some s) :
    s.payloadOff + s.payloadLen = ethHdrLen + totalLen := by
  have ⟨_, _, _, _, _, _, hTot, _, hs⟩ :=
    (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp h
  subst hs
  simp only [ipv4HdrLenOf, tcpHdrLenOf, ethHdrLen] at hTot ⊢
  omega

theorem tcp_slice_contained
    (frameLen ihl totalLen dataOff : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Tcp frameLen ihl totalLen dataOff = some s) :
    s.payloadOff + s.payloadLen <= frameLen := by
  have ⟨_, _, _, _, _, _, _, hFrame, _⟩ :=
    (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp h
  have hEnd := tcp_slice_exact_end frameLen ihl totalLen dataOff s h
  omega

theorem tcp_slice_in_frame_bool
    (frameLen ihl totalLen dataOff : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Tcp frameLen ihl totalLen dataOff = some s) :
    sliceInFrame frameLen s = true := by
  unfold sliceInFrame
  exact decide_eq_true (tcp_slice_contained frameLen ihl totalLen dataOff s h)

theorem tcp_slice_min_offset
    (frameLen ihl totalLen dataOff : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Tcp frameLen ihl totalLen dataOff = some s) :
    s.payloadOff >= ethHdrLen + minIpv4HdrLen + minTcpHdrLen := by
  have ⟨_, hIhl, _, hDo, _, _, _, _, hs⟩ :=
    (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp h
  subst hs
  simp only [ipv4HdrLenOf, tcpHdrLenOf, ethHdrLen, minIpv4HdrLen, minTcpHdrLen]
  omega

theorem tcp_slice_frame_ge_min
    (frameLen ihl totalLen dataOff : Nat) (s : PayloadSlice)
    (h : validateEthIpv4Tcp frameLen ihl totalLen dataOff = some s) :
    frameLen >= minEthIpv4TcpFrameLen := by
  have hCont := tcp_slice_contained frameLen ihl totalLen dataOff s h
  have hMin := tcp_slice_min_offset frameLen ihl totalLen dataOff s h
  simp only [minEthIpv4TcpFrameLen]
  omega

theorem udp_reject_ihl_lt_5 (frameLen ihl totalLen udpLen : Nat) (h : ihl < 5) :
    validateEthIpv4Udp frameLen ihl totalLen udpLen = none := by
  cases hres : validateEthIpv4Udp frameLen ihl totalLen udpLen with
  | none => rfl
  | some s =>
    have ⟨_, hi, _, _, _, _, _, _, _⟩ :=
      (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp hres
    omega

theorem udp_reject_ihl_gt_15 (frameLen ihl totalLen udpLen : Nat) (h : ihl > 15) :
    validateEthIpv4Udp frameLen ihl totalLen udpLen = none := by
  cases hres : validateEthIpv4Udp frameLen ihl totalLen udpLen with
  | none => rfl
  | some s =>
    have ⟨_, _, hi, _, _, _, _, _, _⟩ :=
      (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp hres
    omega

theorem udp_reject_totalLen_gt_65535 (frameLen ihl totalLen udpLen : Nat) (h : totalLen > 65535) :
    validateEthIpv4Udp frameLen ihl totalLen udpLen = none := by
  cases hres : validateEthIpv4Udp frameLen ihl totalLen udpLen with
  | none => rfl
  | some s =>
    have ⟨_, _, _, ht, _, _, _, _, _⟩ :=
      (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp hres
    unfold ipv4MaxTotalLen at ht
    omega

theorem udp_reject_udpLen_lt_8 (frameLen ihl totalLen udpLen : Nat) (h : udpLen < 8) :
    validateEthIpv4Udp frameLen ihl totalLen udpLen = none := by
  cases hres : validateEthIpv4Udp frameLen ihl totalLen udpLen with
  | none => rfl
  | some s =>
    have ⟨_, _, _, _, _, hu, _, _, _⟩ :=
      (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp hres
    unfold udpHdrLen at hu
    omega

theorem udp_reject_udpLen_gt_ip_payload (frameLen ihl totalLen udpLen : Nat)
    (h : udpLen > totalLen - ipv4HdrLenOf ihl) :
    validateEthIpv4Udp frameLen ihl totalLen udpLen = none := by
  cases hres : validateEthIpv4Udp frameLen ihl totalLen udpLen with
  | none => rfl
  | some s =>
    have ⟨_, _, _, _, _, _, hu, _, _⟩ :=
      (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp hres
    omega

theorem udp_reject_truncated_frame (frameLen ihl totalLen udpLen : Nat)
    (h : frameLen < ethHdrLen + totalLen) :
    validateEthIpv4Udp frameLen ihl totalLen udpLen = none := by
  cases hres : validateEthIpv4Udp frameLen ihl totalLen udpLen with
  | none => rfl
  | some s =>
    have ⟨_, _, _, _, _, _, _, hFrame, _⟩ :=
      (validateEthIpv4Udp_some_iff frameLen ihl totalLen udpLen s).mp hres
    omega

theorem udp_reject_fragmented (frameLen ethType version ihl protocol flagsFrag totalLen udpLen : Nat)
    (h : (flagsFrag &&& ipv4FragMask) ≠ 0) :
    validateEthIpv4UdpHdr frameLen ethType version ihl protocol flagsFrag totalLen udpLen = none := by
  unfold validateEthIpv4UdpHdr
  have hb : ((flagsFrag &&& ipv4FragMask) == 0) = false := beq_false_of_ne h
  simp [hb]

theorem udp_reject_bad_ethType (frameLen ethType version ihl protocol flagsFrag totalLen udpLen : Nat)
    (h : ethType ≠ ethTypeIpv4) :
    validateEthIpv4UdpHdr frameLen ethType version ihl protocol flagsFrag totalLen udpLen = none := by
  unfold validateEthIpv4UdpHdr
  have hb : (ethType == ethTypeIpv4) = false := beq_false_of_ne h
  simp [hb]

theorem udp_reject_bad_version (frameLen ethType version ihl protocol flagsFrag totalLen udpLen : Nat)
    (h : version ≠ ipv4Version) :
    validateEthIpv4UdpHdr frameLen ethType version ihl protocol flagsFrag totalLen udpLen = none := by
  unfold validateEthIpv4UdpHdr
  have hb : (version == ipv4Version) = false := beq_false_of_ne h
  simp [hb]

theorem udp_reject_bad_protocol (frameLen ethType version ihl protocol flagsFrag totalLen udpLen : Nat)
    (h : protocol ≠ ipv4ProtoUdp) :
    validateEthIpv4UdpHdr frameLen ethType version ihl protocol flagsFrag totalLen udpLen = none := by
  unfold validateEthIpv4UdpHdr
  have hb : (protocol == ipv4ProtoUdp) = false := beq_false_of_ne h
  simp [hb]

theorem tcp_reject_ihl_lt_5 (frameLen ihl totalLen dataOff : Nat) (h : ihl < 5) :
    validateEthIpv4Tcp frameLen ihl totalLen dataOff = none := by
  cases hres : validateEthIpv4Tcp frameLen ihl totalLen dataOff with
  | none => rfl
  | some s =>
    have ⟨_, hi, _, _, _, _, _, _, _⟩ :=
      (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp hres
    omega

theorem tcp_reject_ihl_gt_15 (frameLen ihl totalLen dataOff : Nat) (h : ihl > 15) :
    validateEthIpv4Tcp frameLen ihl totalLen dataOff = none := by
  cases hres : validateEthIpv4Tcp frameLen ihl totalLen dataOff with
  | none => rfl
  | some s =>
    have ⟨_, _, hi, _, _, _, _, _, _⟩ :=
      (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp hres
    omega

theorem tcp_reject_dataOff_lt_5 (frameLen ihl totalLen dataOff : Nat) (h : dataOff < 5) :
    validateEthIpv4Tcp frameLen ihl totalLen dataOff = none := by
  cases hres : validateEthIpv4Tcp frameLen ihl totalLen dataOff with
  | none => rfl
  | some s =>
    have ⟨_, _, _, hDo, _, _, _, _, _⟩ :=
      (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp hres
    omega

theorem tcp_reject_dataOff_gt_15 (frameLen ihl totalLen dataOff : Nat) (h : dataOff > 15) :
    validateEthIpv4Tcp frameLen ihl totalLen dataOff = none := by
  cases hres : validateEthIpv4Tcp frameLen ihl totalLen dataOff with
  | none => rfl
  | some s =>
    have ⟨_, _, _, _, hDo, _, _, _, _⟩ :=
      (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp hres
    omega

theorem tcp_reject_totalLen_gt_65535 (frameLen ihl totalLen dataOff : Nat) (h : totalLen > 65535) :
    validateEthIpv4Tcp frameLen ihl totalLen dataOff = none := by
  cases hres : validateEthIpv4Tcp frameLen ihl totalLen dataOff with
  | none => rfl
  | some s =>
    have ⟨_, _, _, _, _, ht, _, _, _⟩ :=
      (validateEthIpv4Tcp_some_iff frameLen ihl totalLen dataOff s).mp hres
    unfold ipv4MaxTotalLen at ht
    omega

theorem tcp_reject_fragmented (frameLen ethType version ihl protocol flagsFrag totalLen dataOff : Nat)
    (h : (flagsFrag &&& ipv4FragMask) ≠ 0) :
    validateEthIpv4TcpHdr frameLen ethType version ihl protocol flagsFrag totalLen dataOff = none := by
  unfold validateEthIpv4TcpHdr
  have hb : ((flagsFrag &&& ipv4FragMask) == 0) = false := beq_false_of_ne h
  simp [hb]

theorem witness_udp_reject_totalLen_exceeds_u16 :
    validateEthIpv4Udp 70000 5 65560 8 = none := rfl

theorem witness_udp_reject_bad_udpLen_short :
    validateEthIpv4Udp 60 5 40 7 = none := rfl

theorem witness_udp_reject_bad_udpLen_overflow :
    validateEthIpv4Udp 60 5 40 24 = none := rfl

theorem witness_udp_accept_minimal :
    validateEthIpv4Udp 42 5 28 8 = some { payloadOff := 42, payloadLen := 0 } := rfl

theorem witness_udp_accept_options :
    validateEthIpv4Udp 100 6 40 16 = some { payloadOff := 46, payloadLen := 8 } := rfl

theorem witness_tcp_accept_minimal :
    validateEthIpv4Tcp 54 5 40 5 = some { payloadOff := 54, payloadLen := 0 } := rfl

theorem witness_tcp_accept_payload :
    validateEthIpv4Tcp 1500 5 100 5 = some { payloadOff := 54, payloadLen := 60 } := rfl

theorem witness_tcp_reject_fragmented_mf :
    validateEthIpv4TcpHdr 100 0x0800 4 5 6 0x2000 40 5 = none := rfl

theorem witness_udp_reject_fragmented_offset :
    validateEthIpv4UdpHdr 100 0x0800 4 5 17 0x0001 28 8 = none := rfl

theorem fold32_zero : fold32 0 = 0x0000#16 := rfl

theorem witness_fold32_third_carry :
    fold32 0x1FFFF0000 = 0x0001#16 := rfl

theorem witness_fold32_double_carry :
    fold32 (0xFFFF + 0xFFFF) = 0xFFFF#16 := rfl

theorem witness_fold32_max_u32 :
    fold32 0xFFFFFFFF = 0xFFFF#16 := rfl

theorem fold32_step3_fits (sum : Nat) (h : sum < 2 ^ 48) :
    let step1 := (sum &&& 0xFFFF) + (sum >>> 16)
    let step2 := (step1 &&& 0xFFFF) + (step1 >>> 16)
    (step2 &&& 0xFFFF) + (step2 >>> 16) < 65536 := by
  dsimp only
  have hm1 : sum &&& 0xFFFF = sum % 65536 := Nat.and_two_pow_sub_one_eq_mod sum 16
  have hd1 : sum >>> 16 = sum / 65536 := Nat.shiftRight_eq_div_pow sum 16
  rw [hm1, hd1]
  have hm2 : (sum % 65536 + sum / 65536) &&& 0xFFFF = (sum % 65536 + sum / 65536) % 65536 :=
    Nat.and_two_pow_sub_one_eq_mod _ 16
  have hd2 : (sum % 65536 + sum / 65536) >>> 16 = (sum % 65536 + sum / 65536) / 65536 :=
    Nat.shiftRight_eq_div_pow _ 16
  rw [hm2, hd2]
  have hm3 : ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) &&& 0xFFFF =
      ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) % 65536 :=
    Nat.and_two_pow_sub_one_eq_mod _ 16
  have hd3 : ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) >>> 16 =
      ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) / 65536 :=
    Nat.shiftRight_eq_div_pow _ 16
  rw [hm3, hd3]
  omega

theorem fold32_mod_65535 (sum : Nat) (h : sum < 2 ^ 48) :
    (fold32 sum).toNat % 65535 = sum % 65535 := by
  have hfit := fold32_step3_fits sum h
  unfold fold32
  dsimp only at hfit ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hm1 : sum &&& 0xFFFF = sum % 65536 := Nat.and_two_pow_sub_one_eq_mod sum 16
  have hd1 : sum >>> 16 = sum / 65536 := Nat.shiftRight_eq_div_pow sum 16
  rw [hm1, hd1]
  have hm2 : (sum % 65536 + sum / 65536) &&& 0xFFFF = (sum % 65536 + sum / 65536) % 65536 :=
    Nat.and_two_pow_sub_one_eq_mod _ 16
  have hd2 : (sum % 65536 + sum / 65536) >>> 16 = (sum % 65536 + sum / 65536) / 65536 :=
    Nat.shiftRight_eq_div_pow _ 16
  rw [hm2, hd2]
  have hm3 : ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) &&& 0xFFFF =
      ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) % 65536 :=
    Nat.and_two_pow_sub_one_eq_mod _ 16
  have hd3 : ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) >>> 16 =
      ((sum % 65536 + sum / 65536) % 65536 + (sum % 65536 + sum / 65536) / 65536) / 65536 :=
    Nat.shiftRight_eq_div_pow _ 16
  rw [hm3, hd3]
  omega

theorem sumWordsBE_append_even (a b : List (BitVec 8)) (heven : a.length % 2 = 0) :
    sumWordsBE (a ++ b) = sumWordsBE a + sumWordsBE b := by
  match a with
  | [] => simp [sumWordsBE]
  | [_] => simp at heven
  | hi :: lo :: rest =>
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    simp only [List.cons_append, sumWordsBE, sumWordsBE_append_even rest b hrest]
    omega

theorem sumWordsBE_bound (bytes : List (BitVec 8)) :
    sumWordsBE bytes ≤ bytes.length * 65535 := by
  match bytes with
  | [] => simp [sumWordsBE]
  | [b] =>
    simp only [sumWordsBE, List.length_singleton]
    have hb : b.toNat < 256 := b.isLt
    omega
  | hi :: lo :: rest =>
    simp only [sumWordsBE, List.length_cons]
    have h1 : hi.toNat < 256 := hi.isLt
    have h2 : lo.toNat < 256 := lo.isLt
    have hrest := sumWordsBE_bound rest
    omega

theorem checksum_verify_self (sum : Nat) :
    fold32 ((fold32 sum).toNat + (onesComplementChecksum sum).toNat) = 0xFFFF#16 := by
  unfold onesComplementChecksum
  have hComp : (fold32 sum).toNat + (~~~(fold32 sum)).toNat = 65535 := by
    have hXor : (~~~(fold32 sum)).toNat = 65535 - (fold32 sum).toNat :=
      @BitVec.toNat_not 16 (fold32 sum)
    have hLt := (fold32 sum).isLt
    omega
  rw [hComp]
  rfl

theorem fold32_eq_65535_of_pos_mod (x : Nat) (hlt : x < 2 ^ 48) (hpos : x > 0)
    (hmod : x % 65535 = 0) : fold32 x = 0xFFFF#16 := by
  have hfit := fold32_step3_fits x hlt
  have hfm := fold32_mod_65535 x hlt
  have hzero : (fold32 x).toNat % 65535 = 0 := by rw [hfm, hmod]
  have hne0 : (fold32 x).toNat ≠ 0 := by
    intro h0
    unfold fold32 at h0
    dsimp only at hfit h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit] at h0
    have hm1 : x &&& 0xFFFF = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
    have hd1 : x >>> 16 = x / 65536 := Nat.shiftRight_eq_div_pow x 16
    rw [hm1, hd1] at h0
    have hm2 : (x % 65536 + x / 65536) &&& 0xFFFF = (x % 65536 + x / 65536) % 65536 :=
      Nat.and_two_pow_sub_one_eq_mod _ 16
    have hd2 : (x % 65536 + x / 65536) >>> 16 = (x % 65536 + x / 65536) / 65536 :=
      Nat.shiftRight_eq_div_pow _ 16
    rw [hm2, hd2] at h0
    have hm3 : ((x % 65536 + x / 65536) % 65536 + (x % 65536 + x / 65536) / 65536) &&& 0xFFFF =
        ((x % 65536 + x / 65536) % 65536 + (x % 65536 + x / 65536) / 65536) % 65536 :=
      Nat.and_two_pow_sub_one_eq_mod _ 16
    have hd3 : ((x % 65536 + x / 65536) % 65536 + (x % 65536 + x / 65536) / 65536) >>> 16 =
        ((x % 65536 + x / 65536) % 65536 + (x % 65536 + x / 65536) / 65536) / 65536 :=
      Nat.shiftRight_eq_div_pow _ 16
    rw [hm3, hd3] at h0
    omega
  have hlt16 : (fold32 x).toNat < 65536 := (fold32 x).isLt
  apply BitVec.eq_of_toNat_eq
  change (fold32 x).toNat = 65535
  omega

theorem rfc1071_checksum_verify_buffer (bytes : List (BitVec 8))
    (heven : bytes.length % 2 = 0) (hbound : bytes.length ≤ 65535) :
    let c := rfc1071Checksum bytes
    let hi : BitVec 8 := BitVec.ofNat 8 (c.toNat >>> 8)
    let lo : BitVec 8 := BitVec.ofNat 8 (c.toNat &&& 0xFF)
    fold32 (sumWordsBE (bytes ++ [hi, lo])) = 0xFFFF#16 := by
  dsimp only
  rw [sumWordsBE_append_even bytes _ heven]
  simp only [sumWordsBE, Nat.add_zero]
  generalize hs : sumWordsBE bytes = s
  have hsBound : s < 2 ^ 48 := by
    have hb := sumWordsBE_bound bytes
    rw [hs] at hb
    omega
  have hcEq : rfc1071Checksum bytes = ~~~(fold32 s) := by
    unfold rfc1071Checksum onesComplementChecksum
    rw [hs]
  rw [hcEq]
  have hcBytes : (BitVec.ofNat 8 ((~~~(fold32 s)).toNat >>> 8)).toNat * 256 +
                 (BitVec.ofNat 8 ((~~~(fold32 s)).toNat &&& 0xFF)).toNat = (~~~(fold32 s)).toNat := by
    have hlt : (~~~(fold32 s)).toNat < 65536 := (~~~(fold32 s)).isLt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hd : (~~~(fold32 s)).toNat >>> 8 = (~~~(fold32 s)).toNat / 256 :=
      Nat.shiftRight_eq_div_pow _ 8
    have hm : (~~~(fold32 s)).toNat &&& 0xFF = (~~~(fold32 s)).toNat % 256 :=
      Nat.and_two_pow_sub_one_eq_mod _ 8
    rw [hd, hm]
    omega
  rw [hcBytes]
  have hcomp : (fold32 s).toNat + (~~~(fold32 s)).toNat = 65535 := by
    have hXor : (~~~(fold32 s)).toNat = 65535 - (fold32 s).toNat :=
      @BitVec.toNat_not 16 (fold32 s)
    have hLt := (fold32 s).isLt
    omega
  have htotBound : s + (~~~(fold32 s)).toNat < 2 ^ 48 := by
    have hcLt : (~~~(fold32 s)).toNat < 65536 := (~~~(fold32 s)).isLt
    have hb := sumWordsBE_bound bytes
    rw [hs] at hb
    omega
  have hfmod := fold32_mod_65535 s hsBound
  have hsumMod : (s + (~~~(fold32 s)).toNat) % 65535 = 0 := by omega
  have hpos : s + (~~~(fold32 s)).toNat > 0 := by
    cases Nat.eq_zero_or_pos (s + (~~~(fold32 s)).toNat) with
    | inl hz =>
      have hsz : s = 0 := by omega
      have hcz : (~~~(fold32 s)).toNat = 0 := by omega
      rw [hsz, fold32_zero] at hcomp
      have hnot0 : (~~~(0x0000#16)).toNat = 65535 := by decide
      rw [hnot0] at hcomp
      rw [hsz, fold32_zero, hnot0] at hcz
      omega
    | inr hp => exact hp
  exact fold32_eq_65535_of_pos_mod (s + (~~~(fold32 s)).toNat) htotBound hpos hsumMod

theorem udpFinalizeChecksum_never_zero (sum : Nat) :
    udpFinalizeChecksum sum ≠ 0x0000#16 := by
  unfold udpFinalizeChecksum
  by_cases h : onesComplementChecksum sum == 0x0000#16
  · simp [h]
  · simp [h]
    intro hz
    exact h (by simp [hz])

inductive TcpState where
  | closed
  | listen
  | synSent
  | synReceived
  | established
  | finWait1
  | finWait2
  | closeWait
  | closing
  | lastAck
  | timeWait
  deriving DecidableEq, Repr

inductive TcpAction where
  | none
  | sendSyn
  | sendSynAck
  | sendAck
  | sendChallengeAck
  | sendRst
  | acceptData (len : Nat)
  | acceptDataAndSendAck (len : Nat)
  | closeConn
  deriving DecidableEq, Repr

def seqInWindow (segSeq rcvNxt : BitVec 32) (rcvWnd : Nat) : Bool :=
  if rcvWnd > maxRcvWnd then false
  else if rcvWnd == 0 then segSeq == rcvNxt
  else (segSeq - rcvNxt).toNat < rcvWnd

def segInWindow (segSeq : BitVec 32) (segLen : Nat) (rcvNxt : BitVec 32) (rcvWnd : Nat) : Bool :=
  if rcvWnd > maxRcvWnd || segLen > maxRcvWnd then false
  else if segLen == 0 then
    if rcvWnd == 0 then segSeq == rcvNxt
    else (segSeq - rcvNxt).toNat < rcvWnd
  else
    if rcvWnd == 0 then false
    else
      let segEnd := segSeq + BitVec.ofNat 32 (segLen - 1)
      (segSeq - rcvNxt).toNat < rcvWnd || (segEnd - rcvNxt).toNat < rcvWnd

def validSendWindow (sndUna sndNxt : BitVec 32) : Bool :=
  (sndNxt - sndUna).toNat < 2 ^ 31

def ackValid (segAck sndUna sndNxt : BitVec 32) : Bool :=
  validSendWindow sndUna sndNxt && (segAck - sndUna).toNat <= (sndNxt - sndUna).toNat

structure TcpConn where
  state : TcpState
  iss : BitVec 32
  irs : BitVec 32
  sndUna : BitVec 32
  sndNxt : BitVec 32
  rcvNxt : BitVec 32
  rcvWnd : Nat
  challengeAcksSent : Nat := 0
  timeWaitTicksLeft : Nat := 0
  deriving DecidableEq, Repr

structure TcpSeg where
  seq : BitVec 32
  ack : BitVec 32
  syn : Bool
  ackFlag : Bool
  fin : Bool
  rst : Bool
  payloadLen : Nat
  deriving DecidableEq, Repr

def TcpSeg.segLen (seg : TcpSeg) : Nat :=
  seg.payloadLen + (if seg.syn then 1 else 0) + (if seg.fin then 1 else 0)

structure TcpStep where
  conn : TcpConn
  action : TcpAction
  deriving DecidableEq, Repr

def validTcpConn (c : TcpConn) : Prop :=
  validSendWindow c.sndUna c.sndNxt = true ∧ c.rcvWnd ≤ maxRcvWnd

def emitChallengeAck (c : TcpConn) : TcpStep :=
  if c.challengeAcksSent < maxChallengeAcksPerWindow then
    { conn := { c with challengeAcksSent := c.challengeAcksSent + 1 }
      action := .sendChallengeAck }
  else
    { conn := c, action := .none }

def tcpResetChallengeAckBudget (c : TcpConn) : TcpConn :=
  { c with challengeAcksSent := 0 }

def tcpTimeWaitTick (c : TcpConn) : TcpStep :=
  match c.state with
  | .timeWait =>
    if c.timeWaitTicksLeft == 0 then
      { conn := { c with state := .closed, timeWaitTicksLeft := 0 }, action := .closeConn }
    else
      { conn := { c with timeWaitTicksLeft := c.timeWaitTicksLeft - 1 }, action := .none }
  | _ => { conn := c, action := .none }

def tcpActiveOpen (c : TcpConn) (clientIss : BitVec 32) : TcpStep :=
  match c.state with
  | .closed =>
    { conn := { c with
        state := .synSent
        iss := clientIss
        sndUna := clientIss
        sndNxt := clientIss + 1#32 }
      action := .sendSyn }
  | _ => { conn := c, action := .none }

def tcpPassiveOpen (c : TcpConn) : TcpStep :=
  match c.state with
  | .closed => { conn := { c with state := .listen }, action := .none }
  | _ => { conn := c, action := .none }

def tcpAppClose (c : TcpConn) : TcpStep :=
  match c.state with
  | .established =>
    { conn := { c with state := .finWait1, sndNxt := c.sndNxt + 1#32 }
      action := .closeConn }
  | .closeWait =>
    { conn := { c with state := .lastAck, sndNxt := c.sndNxt + 1#32 }
      action := .closeConn }
  | .listen | .synSent =>
    { conn := { c with state := .closed }, action := .closeConn }
  | .synReceived =>
    { conn := { c with state := .finWait1, sndNxt := c.sndNxt + 1#32 }
      action := .closeConn }
  | _ => { conn := c, action := .none }

def payloadFitsWindow (seg : TcpSeg) (rcvWnd : Nat) : Bool :=
  seg.payloadLen <= rcvWnd &&
  seg.payloadLen <= maxRcvWnd &&
  (!seg.fin || seg.payloadLen == 0 || seg.payloadLen < rcvWnd)

def tcpStepSynced (c : TcpConn) (seg : TcpSeg) : TcpStep :=
  if !(segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd) then
    if seg.rst then { conn := c, action := .none }
    else { conn := c, action := .sendAck }
  else if seg.rst then
    if seg.seq == c.rcvNxt then { conn := { c with state := .closed }, action := .closeConn }
    else emitChallengeAck c
  else if seg.syn then
    emitChallengeAck c
  else if !seg.ackFlag then
    { conn := c, action := .none }
  else
    match c.state with
    | .synReceived =>
      if seg.ack == c.iss + 1#32 && ackValid seg.ack c.sndUna c.sndNxt then
        let c1 := { c with state := .established, sndUna := seg.ack }
        if seg.seq != c.rcvNxt || !payloadFitsWindow seg c.rcvWnd then
          if seg.payloadLen == 0 && !seg.fin then { conn := c1, action := .none }
          else { conn := c1, action := .sendAck }
        else if seg.fin then
          { conn := { c1 with state := .closeWait, rcvNxt := c.rcvNxt + BitVec.ofNat 32 (seg.payloadLen + 1) }
            action := if seg.payloadLen > 0 then .acceptDataAndSendAck seg.payloadLen else .sendAck }
        else if seg.payloadLen > 0 then
          { conn := { c1 with rcvNxt := c.rcvNxt + BitVec.ofNat 32 seg.payloadLen }
            action := .acceptData seg.payloadLen }
        else
          { conn := c1, action := .none }
      else
        { conn := c, action := .sendRst }
    | .established =>
      if !ackValid seg.ack c.sndUna c.sndNxt then
        { conn := c, action := .sendAck }
      else
        let c1 := { c with sndUna := seg.ack }
        if seg.seq != c.rcvNxt || !payloadFitsWindow seg c.rcvWnd then
          if seg.payloadLen == 0 && !seg.fin then { conn := c1, action := .none }
          else { conn := c1, action := .sendAck }
        else if seg.fin then
          { conn := { c1 with state := .closeWait, rcvNxt := c.rcvNxt + BitVec.ofNat 32 (seg.payloadLen + 1) }
            action := if seg.payloadLen > 0 then .acceptDataAndSendAck seg.payloadLen else .sendAck }
        else if seg.payloadLen > 0 then
          { conn := { c1 with rcvNxt := c.rcvNxt + BitVec.ofNat 32 seg.payloadLen }
            action := .acceptData seg.payloadLen }
        else
          { conn := c1, action := .none }
    | .finWait1 =>
      if !ackValid seg.ack c.sndUna c.sndNxt then
        { conn := c, action := .sendAck }
      else if seg.seq != c.rcvNxt || !payloadFitsWindow seg c.rcvWnd then
        if seg.ack == c.sndNxt then
          { conn := { c with state := .finWait2, sndUna := seg.ack }, action := .sendAck }
        else
          { conn := { c with sndUna := seg.ack }, action := .sendAck }
      else if seg.ack == c.sndNxt && seg.fin then
        { conn := { c with
            state := .timeWait
            sndUna := seg.ack
            rcvNxt := c.rcvNxt + BitVec.ofNat 32 (seg.payloadLen + 1)
            timeWaitTicksLeft := 2 }
          action := if seg.payloadLen > 0 then .acceptDataAndSendAck seg.payloadLen else .sendAck }
      else if seg.ack == c.sndNxt then
        if seg.payloadLen > 0 then
          { conn := { c with
              state := .finWait2
              sndUna := seg.ack
              rcvNxt := c.rcvNxt + BitVec.ofNat 32 seg.payloadLen }
            action := .acceptData seg.payloadLen }
        else
          { conn := { c with state := .finWait2, sndUna := seg.ack }
            action := .none }
      else if seg.fin then
        { conn := { c with
            state := .closing
            sndUna := seg.ack
            rcvNxt := c.rcvNxt + BitVec.ofNat 32 (seg.payloadLen + 1) }
          action := if seg.payloadLen > 0 then .acceptDataAndSendAck seg.payloadLen else .sendAck }
      else if seg.payloadLen > 0 then
        { conn := { c with
            sndUna := seg.ack
            rcvNxt := c.rcvNxt + BitVec.ofNat 32 seg.payloadLen }
          action := .acceptData seg.payloadLen }
      else
        { conn := { c with sndUna := seg.ack }, action := .none }
    | .finWait2 =>
      if !ackValid seg.ack c.sndUna c.sndNxt then
        { conn := c, action := .sendAck }
      else if seg.seq != c.rcvNxt || !payloadFitsWindow seg c.rcvWnd then
        { conn := { c with sndUna := seg.ack }, action := .sendAck }
      else if seg.fin then
        { conn := { c with
            state := .timeWait
            sndUna := seg.ack
            rcvNxt := c.rcvNxt + BitVec.ofNat 32 (seg.payloadLen + 1)
            timeWaitTicksLeft := 2 }
          action := if seg.payloadLen > 0 then .acceptDataAndSendAck seg.payloadLen else .sendAck }
      else if seg.payloadLen > 0 then
        { conn := { c with
            sndUna := seg.ack
            rcvNxt := c.rcvNxt + BitVec.ofNat 32 seg.payloadLen }
          action := .acceptData seg.payloadLen }
      else
        { conn := { c with sndUna := seg.ack }, action := .none }
    | .closeWait =>
      if ackValid seg.ack c.sndUna c.sndNxt then
        { conn := { c with sndUna := seg.ack }, action := .none }
      else
        { conn := c, action := .sendAck }
    | .closing =>
      if !ackValid seg.ack c.sndUna c.sndNxt then
        { conn := c, action := .sendAck }
      else if seg.ack == c.sndNxt then
        { conn := { c with state := .timeWait, sndUna := seg.ack, timeWaitTicksLeft := 2 }
          action := .none }
      else
        { conn := c, action := .none }
    | .lastAck =>
      if !ackValid seg.ack c.sndUna c.sndNxt then
        { conn := c, action := .sendAck }
      else if seg.ack == c.sndNxt then
        { conn := { c with state := .closed, sndUna := seg.ack }, action := .closeConn }
      else
        { conn := c, action := .none }
    | .timeWait =>
      if seg.fin then { conn := c, action := .sendAck }
      else { conn := c, action := .none }
    | _ => { conn := c, action := .none }

def tcpStep (c : TcpConn) (seg : TcpSeg) : TcpStep :=
  match c.state with
  | .closed =>
    if seg.rst then { conn := c, action := .none }
    else { conn := c, action := .sendRst }
  | .listen =>
    if seg.rst then { conn := c, action := .none }
    else if seg.ackFlag then { conn := c, action := .sendRst }
    else if seg.syn then
      { conn := { c with
          state := .synReceived
          irs := seg.seq
          rcvNxt := seg.seq + 1#32
          sndUna := c.iss
          sndNxt := c.iss + 1#32 }
        action := .sendSynAck }
    else
      { conn := c, action := .none }
  | .synSent =>
    if seg.ackFlag && seg.rst then
      if seg.ack == c.sndNxt then
        { conn := { c with state := .closed }, action := .closeConn }
      else
        { conn := c, action := .none }
    else if seg.rst then
      { conn := c, action := .none }
    else if seg.syn && seg.ackFlag then
      if seg.ack == c.iss + 1#32 && seg.ack == c.sndNxt then
        { conn := { c with
            state := .established
            irs := seg.seq
            rcvNxt := seg.seq + 1#32
            sndUna := seg.ack }
          action := .sendAck }
      else
        { conn := c, action := .sendRst }
    else if seg.syn then
      { conn := { c with
          state := .synReceived
          irs := seg.seq
          rcvNxt := seg.seq + 1#32 }
        action := .sendSynAck }
    else if seg.ackFlag then
      { conn := c, action := .sendRst }
    else
      { conn := c, action := .none }
  | _ => tcpStepSynced c seg

theorem seqInWindow_rejects_oversized_wnd (segSeq rcvNxt : BitVec 32) (rcvWnd : Nat)
    (h : rcvWnd > maxRcvWnd) :
    seqInWindow segSeq rcvNxt rcvWnd = false := by
  unfold seqInWindow
  simp [h]

theorem segInWindow_rejects_oversized_wnd (segSeq : BitVec 32) (segLen : Nat)
    (rcvNxt : BitVec 32) (rcvWnd : Nat) (h : rcvWnd > maxRcvWnd) :
    segInWindow segSeq segLen rcvNxt rcvWnd = false := by
  unfold segInWindow
  simp [h]

theorem segInWindow_rcvNxt_zero_len (rcvNxt : BitVec 32) (rcvWnd : Nat)
    (hWnd : rcvWnd ≤ maxRcvWnd) :
    segInWindow rcvNxt 0 rcvNxt rcvWnd = true := by
  unfold segInWindow
  have hnot : ¬ (rcvWnd > maxRcvWnd) := Nat.not_lt_of_ge hWnd
  have h0 : ¬ (0 > maxRcvWnd) := by unfold maxRcvWnd; omega
  simp only [hnot, h0, Bool.or_self, ↓reduceIte, beq_self_eq_true]
  by_cases hz : rcvWnd = 0
  · subst hz; simp
  · have hpos : 0 < rcvWnd := Nat.pos_of_ne_zero hz
    simp [hz, hpos]

theorem ackValid_rejects_inverted_window (segAck sndUna sndNxt : BitVec 32)
    (h : (sndNxt - sndUna).toNat ≥ 2 ^ 31) :
    ackValid segAck sndUna sndNxt = false := by
  unfold ackValid validSendWindow
  have hlt : decide ((sndNxt - sndUna).toNat < 2 ^ 31) = false :=
    decide_eq_false (Nat.not_lt_of_ge h)
  rw [hlt]
  rfl

theorem ackValid_refl_left (sndUna sndNxt : BitVec 32)
    (h : validSendWindow sndUna sndNxt = true) :
    ackValid sndUna sndUna sndNxt = true := by
  unfold ackValid
  simp [h]

theorem ackValid_refl_right (sndUna sndNxt : BitVec 32)
    (h : validSendWindow sndUna sndNxt = true) :
    ackValid sndNxt sndUna sndNxt = true := by
  unfold ackValid
  simp [h]

theorem witness_seqInWindow_huge_wnd_rejected (x : BitVec 32) :
    seqInWindow x 0#32 (2 ^ 32) = false :=
  seqInWindow_rejects_oversized_wnd x 0#32 (2 ^ 32) (by unfold maxRcvWnd; omega)

theorem witness_ackValid_inverted_rejected (x : BitVec 32) :
    ackValid x 100#32 99#32 = false :=
  ackValid_rejects_inverted_window x 100#32 99#32 (by decide)

theorem witness_segInWindow_end_byte_overlap :
    segInWindow 998#32 5 1000#32 64 = true ∧
    segInWindow 998#32 2 1000#32 64 = false :=
  ⟨rfl, rfl⟩

theorem tcp_ooo_fin_never_closes_established (c : TcpConn) (seg : TcpSeg)
    (hs : c.state = .established)
    (hNoRst : seg.rst = false)
    (hNoSyn : seg.syn = false)
    (hAckFlag : seg.ackFlag = true)
    (hAckOk : ackValid seg.ack c.sndUna c.sndNxt = true)
    (hOoo : seg.seq ≠ c.rcvNxt) :
    (tcpStep c seg).conn.state = .established ∧
    (tcpStep c seg).conn.rcvNxt = c.rcvNxt := by
  unfold tcpStep tcpStepSynced
  rw [hs]
  by_cases hWin : segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd = true
  · have hne : (seg.seq != c.rcvNxt) = true := by
      simp [hOoo]
    simp [hWin, hNoRst, hNoSyn, hAckFlag, hAckOk, hne]
    split <;> exact ⟨rfl, rfl⟩
  · simp [hWin, hNoRst, hs]

theorem tcp_ooo_data_never_advances_rcvNxt (c : TcpConn) (seg : TcpSeg)
    (hs : c.state = .established)
    (hNoRst : seg.rst = false)
    (hNoSyn : seg.syn = false)
    (hOoo : seg.seq ≠ c.rcvNxt) :
    (tcpStep c seg).conn.rcvNxt = c.rcvNxt := by
  unfold tcpStep tcpStepSynced
  rw [hs]
  by_cases hWin : segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd = true
  · by_cases hAf : seg.ackFlag = true
    · by_cases hAk : ackValid seg.ack c.sndUna c.sndNxt = true
      · have hne : (seg.seq != c.rcvNxt) = true := by simp [hOoo]
        simp only [hWin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNoRst, hNoSyn,
          hAf, hAk, hne, Bool.true_or]
        split <;> rfl
      · simp [hWin, hNoRst, hNoSyn, hAf, hAk]
    · simp [hWin, hNoRst, hNoSyn, hAf]
  · simp [hWin, hNoRst]

theorem established_oversized_payload_rejected (c : TcpConn) (seg : TcpSeg)
    (hs : c.state = .established)
    (hNoRst : seg.rst = false)
    (hNoSyn : seg.syn = false)
    (hAckFlag : seg.ackFlag = true)
    (hAckOk : ackValid seg.ack c.sndUna c.sndNxt = true)
    (hOver : seg.payloadLen > c.rcvWnd) :
    (tcpStep c seg).conn.rcvNxt = c.rcvNxt ∧
    (tcpStep c seg).conn.state = .established := by
  unfold tcpStep tcpStepSynced
  rw [hs]
  by_cases hWin : segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd = true
  · have hnoFit : payloadFitsWindow seg c.rcvWnd = false := by
      unfold payloadFitsWindow
      have hle : ¬ (seg.payloadLen ≤ c.rcvWnd) := Nat.not_le_of_gt hOver
      simp [hle]
    have hnz : (seg.payloadLen == 0) = false := beq_false_of_ne (by omega)
    simp [hWin, hNoRst, hNoSyn, hAckFlag, hAckOk, hnoFit, hnz]
  · simp [hWin, hNoRst, hs]

theorem synSent_bad_bare_ack_sends_rst (c : TcpConn) (seg : TcpSeg)
    (hs : c.state = .synSent)
    (hNoRst : seg.rst = false)
    (hNoSyn : seg.syn = false)
    (hAckFlag : seg.ackFlag = true) :
    tcpStep c seg = { conn := c, action := .sendRst } := by
  unfold tcpStep
  rw [hs]
  simp [hNoRst, hNoSyn, hAckFlag]

theorem witness_ooo_fin_blocked :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 999#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 1000#32, rcvWnd := 65535 }
    let oooFin : TcpSeg := { seq := 1500#32, ack := 101#32, syn := false, ackFlag := true, fin := true, rst := false, payloadLen := 0 }
    (tcpStep c oooFin).conn.state = .established ∧
    (tcpStep c oooFin).conn.rcvNxt = 1000#32 ∧
    (tcpStep c oooFin).action = .sendAck := by
  decide

theorem witness_ooo_data_blocked :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 999#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 1000#32, rcvWnd := 65535 }
    let oooData : TcpSeg := { seq := 1050#32, ack := 101#32, syn := false, ackFlag := true, fin := false, rst := false, payloadLen := 10 }
    (tcpStep c oooData).conn.rcvNxt = 1000#32 ∧
    (tcpStep c oooData).action = .sendAck := by
  decide

theorem witness_payload_u32_wrap_blocked :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 999#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 1000#32, rcvWnd := 64 }
    let huge : TcpSeg := { seq := 1000#32, ack := 101#32, syn := false, ackFlag := true, fin := false, rst := false, payloadLen := 2 ^ 32 }
    (tcpStep c huge).conn.rcvNxt = 1000#32 ∧
    (tcpStep c huge).action = .sendAck := by
  decide

theorem witness_synSent_bare_ack_sends_rst :
    let c : TcpConn := { state := .synSent, iss := 100#32, irs := 0#32, sndUna := 100#32, sndNxt := 101#32, rcvNxt := 0#32, rcvWnd := 64 }
    let badAck : TcpSeg := { seq := 500#32, ack := 9999#32, syn := false, ackFlag := true, fin := false, rst := false, payloadLen := 0 }
    tcpStep c badAck = { conn := c, action := .sendRst } := rfl

theorem witness_data_plus_fin_emits_acceptDataAndSendAck :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 999#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 1000#32, rcvWnd := 64 }
    let seg : TcpSeg := { seq := 1000#32, ack := 101#32, syn := false, ackFlag := true, fin := true, rst := false, payloadLen := 10 }
    (tcpStep c seg).conn.state = .closeWait ∧
    (tcpStep c seg).conn.rcvNxt = 1011#32 ∧
    (tcpStep c seg).action = .acceptDataAndSendAck 10 := by
  decide

theorem witness_challenge_ack_rate_limited :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 999#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 1000#32, rcvWnd := 64, challengeAcksSent := 10 }
    let blindRst : TcpSeg := { seq := 1010#32, ack := 101#32, syn := false, ackFlag := false, fin := false, rst := true, payloadLen := 0 }
    tcpStep c blindRst = { conn := c, action := .none } := by
  decide

theorem witness_timeWait_2msl_expiry :
    let c : TcpConn := { state := .timeWait, iss := 100#32, irs := 999#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 1000#32, rcvWnd := 64, timeWaitTicksLeft := 1 }
    let t1 := tcpTimeWaitTick c
    let t2 := tcpTimeWaitTick t1.conn
    t1.conn.state = .timeWait ∧ t1.conn.timeWaitTicksLeft = 0 ∧
    t2.conn.state = .closed ∧ t2.action = .closeConn := by
  decide

theorem rfc5961_all_synced_bad_rst_never_closes (c : TcpConn) (seg : TcpSeg)
    (hNotClosed : c.state ≠ .closed)
    (hNotListen : c.state ≠ .listen)
    (hNotSynSent : c.state ≠ .synSent)
    (hRst : seg.rst = true)
    (hNe : seg.seq ≠ c.rcvNxt) :
    (tcpStep c seg).conn.state ≠ .closed := by
  have hSynced : tcpStep c seg = tcpStepSynced c seg := by
    unfold tcpStep
    cases hst : c.state <;> simp_all
  rw [hSynced]
  unfold tcpStepSynced
  by_cases hWin : segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd = true
  · simp only [hWin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRst]
    have hbeq : (seg.seq == c.rcvNxt) = false := beq_false_of_ne hNe
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold emitChallengeAck
    split <;> simp [hNotClosed]
  · simp [hWin, hRst, hNotClosed]

theorem rfc5961_established_syn_never_resets (c : TcpConn) (seg : TcpSeg)
    (hs : c.state = .established)
    (hNoRst : seg.rst = false)
    (hSyn : seg.syn = true) :
    (tcpStep c seg).conn.state = .established ∧
    (tcpStep c seg).conn.rcvNxt = c.rcvNxt ∧
    (tcpStep c seg).conn.irs = c.irs := by
  unfold tcpStep tcpStepSynced
  rw [hs]
  by_cases hWin : segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd = true
  · simp only [hWin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNoRst, hSyn]
    unfold emitChallengeAck
    split <;> simp [hs]
  · simp [hWin, hNoRst, hs]

theorem server_three_way_handshake (c : TcpConn) (clientSeq : BitVec 32)
    (hs : c.state = .listen) (hWnd : c.rcvWnd ≤ maxRcvWnd) :
    let step1 := tcpStep c { seq := clientSeq, ack := 0#32, syn := true, ackFlag := false, fin := false, rst := false, payloadLen := 0 }
    let step2 := tcpStep step1.conn { seq := clientSeq + 1#32, ack := c.iss + 1#32, syn := false, ackFlag := true, fin := false, rst := false, payloadLen := 0 }
    step1.action = .sendSynAck ∧
    step1.conn.state = .synReceived ∧
    step2.conn.state = .established ∧
    step2.conn.rcvNxt = clientSeq + 1#32 ∧
    step2.conn.sndUna = c.iss + 1#32 ∧
    step2.action = .none := by
  dsimp only
  unfold tcpStep tcpStepSynced
  rw [hs]
  simp only [↓reduceIte, Bool.false_eq_true, TcpSeg.segLen, Nat.add_zero]
  have hWin := segInWindow_rcvNxt_zero_len (clientSeq + 1#32) c.rcvWnd hWnd
  have hAck : ackValid (c.iss + 1#32) c.iss (c.iss + 1#32) = true :=
    ackValid_refl_right c.iss (c.iss + 1#32) (by
      unfold validSendWindow
      have hsub : c.iss + 1#32 - c.iss = 1#32 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub]
      decide)
  have hFit : payloadFitsWindow { seq := clientSeq + 1#32, ack := c.iss + 1#32, syn := false, ackFlag := true, fin := false, rst := false, payloadLen := 0 } c.rcvWnd = true := by
    unfold payloadFitsWindow maxRcvWnd; simp
  simp [hWin, hAck, hFit]

theorem client_three_way_handshake (c : TcpConn) (clientIss serverSeq : BitVec 32)
    (hs : c.state = .closed) :
    let step1 := tcpActiveOpen c clientIss
    let step2 := tcpStep step1.conn { seq := serverSeq, ack := clientIss + 1#32, syn := true, ackFlag := true, fin := false, rst := false, payloadLen := 0 }
    step1.action = .sendSyn ∧
    step1.conn.state = .synSent ∧
    step2.conn.state = .established ∧
    step2.conn.irs = serverSeq ∧
    step2.conn.rcvNxt = serverSeq + 1#32 ∧
    step2.conn.sndUna = clientIss + 1#32 ∧
    step2.action = .sendAck := by
  dsimp only
  unfold tcpActiveOpen tcpStep
  rw [hs]
  simp

theorem closing_invalid_ack_rejected (c : TcpConn) (seg : TcpSeg)
    (hs : c.state = .closing)
    (hWin : segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd = true)
    (hNoRst : seg.rst = false)
    (hNoSyn : seg.syn = false)
    (hAckFlag : seg.ackFlag = true)
    (hBad : ackValid seg.ack c.sndUna c.sndNxt = false) :
    tcpStep c seg = { conn := c, action := .sendAck } := by
  unfold tcpStep tcpStepSynced
  rw [hs]
  simp [hWin, hNoRst, hNoSyn, hAckFlag, hBad]

theorem lastAck_invalid_ack_rejected (c : TcpConn) (seg : TcpSeg)
    (hs : c.state = .lastAck)
    (hWin : segInWindow seg.seq seg.segLen c.rcvNxt c.rcvWnd = true)
    (hNoRst : seg.rst = false)
    (hNoSyn : seg.syn = false)
    (hAckFlag : seg.ackFlag = true)
    (hBad : ackValid seg.ack c.sndUna c.sndNxt = false) :
    tcpStep c seg = { conn := c, action := .sendAck } := by
  unfold tcpStep tcpStepSynced
  rw [hs]
  simp [hWin, hNoRst, hNoSyn, hAckFlag, hBad]

theorem witness_handshake_wraparound :
    let server0 : TcpConn := { state := .listen, iss := 0xFFFFFFFF#32, irs := 0#32, sndUna := 0#32, sndNxt := 0#32, rcvNxt := 0#32, rcvWnd := 64 }
    let s1 := tcpStep server0 { seq := 0xFFFFFFFF#32, ack := 0#32, syn := true, ackFlag := false, fin := false, rst := false, payloadLen := 0 }
    let s2 := tcpStep s1.conn { seq := 0x00000000#32, ack := 0x00000000#32, syn := false, ackFlag := true, fin := false, rst := false, payloadLen := 0 }
    s1.action = .sendSynAck ∧
    s1.conn.state = .synReceived ∧
    s2.conn.state = .established ∧
    s2.conn.rcvNxt = 0x00000000#32 ∧
    s2.conn.sndUna = 0x00000000#32 := by
  decide

theorem witness_rfc5961_blind_rst_wrap_challenge :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 0xFFFFFFEF#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 0xFFFFFFF0#32, rcvWnd := 64 }
    let attack : TcpSeg := { seq := 0x00000010#32, ack := 101#32, syn := false, ackFlag := false, fin := false, rst := true, payloadLen := 0 }
    (tcpStep c attack).action = .sendChallengeAck ∧
    (tcpStep c attack).conn.state = .established := by
  decide

theorem witness_rfc5961_blind_rst_wrap_drop :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 0xFFFFFFEF#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 0xFFFFFFF0#32, rcvWnd := 64 }
    let attack : TcpSeg := { seq := 0x00000100#32, ack := 101#32, syn := false, ackFlag := false, fin := false, rst := true, payloadLen := 0 }
    tcpStep c attack = { conn := c, action := .none } := rfl

theorem witness_rfc5961_blind_rst_wrap_exact :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 0xFFFFFFEF#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 0xFFFFFFF0#32, rcvWnd := 64 }
    let legit : TcpSeg := { seq := 0xFFFFFFF0#32, ack := 101#32, syn := false, ackFlag := false, fin := false, rst := true, payloadLen := 0 }
    tcpStep c legit = { conn := { c with state := .closed }, action := .closeConn } := rfl

theorem witness_four_way_teardown_active :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 500#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 501#32, rcvWnd := 64 }
    let s1 := tcpAppClose c
    let s2 := tcpStep s1.conn { seq := 501#32, ack := s1.conn.sndNxt, syn := false, ackFlag := true, fin := true, rst := false, payloadLen := 0 }
    s1.conn.state = .finWait1 ∧
    s1.action = .closeConn ∧
    s2.conn.state = .timeWait ∧
    s2.conn.rcvNxt = 502#32 ∧
    s2.action = .sendAck := by
  decide

theorem witness_four_way_teardown_passive :
    let c : TcpConn := { state := .established, iss := 100#32, irs := 500#32, sndUna := 101#32, sndNxt := 101#32, rcvNxt := 501#32, rcvWnd := 64 }
    let s1 := tcpStep c { seq := 501#32, ack := 101#32, syn := false, ackFlag := true, fin := true, rst := false, payloadLen := 0 }
    let s2 := tcpAppClose s1.conn
    let s3 := tcpStep s2.conn { seq := s1.conn.rcvNxt, ack := s2.conn.sndNxt, syn := false, ackFlag := true, fin := false, rst := false, payloadLen := 0 }
    s1.conn.state = .closeWait ∧
    s1.action = .sendAck ∧
    s2.conn.state = .lastAck ∧
    s2.action = .closeConn ∧
    s3.conn.state = .closed ∧
    s3.action = .closeConn := by
  decide

def slirpGuestIp : BitVec 32 := 0x0A00020F#32
def slirpNetmask : BitVec 32 := 0xFFFFFF00#32
def slirpGatewayIp : BitVec 32 := 0x0A000202#32
def slirpDnsIp : BitVec 32 := 0x0A000203#32
def slirpBcastIp : BitVec 32 := 0xFFFFFFFF#32
def slirpMaxArpEntries : Nat := 16
def ethTypeArp : Nat := 0x0806
def arpOperRequest : Nat := 1
def arpOperReply : Nat := 2

structure SlirpArpEntry where
  ip : BitVec 32
  macTag : Nat
  age : Nat
  deriving DecidableEq, Repr

structure SlirpNetState where
  localIp : BitVec 32
  netmask : BitVec 32
  gatewayIp : BitVec 32
  dnsIp : BitVec 32
  localMacTag : Nat
  gwMacTag : Nat
  arpCache : List SlirpArpEntry
  deriving DecidableEq, Repr

def slirpInitState : SlirpNetState :=
  { localIp := slirpGuestIp
    netmask := slirpNetmask
    gatewayIp := slirpGatewayIp
    dnsIp := slirpDnsIp
    localMacTag := 1
    gwMacTag := 2
    arpCache :=
      [ { ip := slirpGatewayIp, macTag := 2, age := 1 }
      , { ip := slirpDnsIp, macTag := 2, age := 1 } ] }

def slirpNextHopIp (st : SlirpNetState) (dstIp : BitVec 32) : BitVec 32 :=
  if dstIp == st.localIp then dstIp
  else if (dstIp &&& st.netmask) == (st.localIp &&& st.netmask) then dstIp
  else st.gatewayIp

def slirpArpLookup (cache : List SlirpArpEntry) (ip : BitVec 32) : Option Nat :=
  match cache.find? (fun e => e.ip == ip) with
  | some e => some e.macTag
  | none => none

def slirpArpInsert (cache : List SlirpArpEntry) (ip : BitVec 32) (macTag age : Nat) :
    List SlirpArpEntry :=
  if ip == 0#32 then cache
  else
    let filtered := cache.filter (fun e => e.ip != ip)
    ({ ip := ip, macTag := macTag, age := age } :: filtered).take slirpMaxArpEntries

def slirpHandleRxArp (st : SlirpNetState) (oper : Nat) (spa tpa : BitVec 32)
    (shaMacTag age : Nat) (shaIsInvalid shaMatchesPeer : Bool) : Option (SlirpNetState × Bool) :=
  if spa == 0#32 || spa == st.localIp || shaIsInvalid then none
  else if (spa == st.gatewayIp || spa == st.dnsIp) && !shaMatchesPeer then none
  else if oper == arpOperReply then
    let st' := { st with arpCache := slirpArpInsert st.arpCache spa shaMacTag age }
    some (st', false)
  else if oper == arpOperRequest then
    if tpa != st.localIp then none
    else
      let st' := { st with arpCache := slirpArpInsert st.arpCache spa shaMacTag age }
      some (st', true)
  else none

def slirpValidateRxIp (st : SlirpNetState) (frameLen ethType version ihl protocol flagsFrag totalLen l4Arg : Nat)
    (dstIp : BitVec 32) (isTcp : Bool) : Option PayloadSlice :=
  if dstIp != st.localIp && dstIp != slirpBcastIp then none
  else if isTcp then validateEthIpv4TcpHdr frameLen ethType version ihl protocol flagsFrag totalLen l4Arg
  else validateEthIpv4UdpHdr frameLen ethType version ihl protocol flagsFrag totalLen l4Arg

theorem slirpInitState_arp_bounded :
    slirpInitState.arpCache.length ≤ slirpMaxArpEntries ∧
    slirpArpLookup slirpInitState.arpCache slirpGatewayIp = some 2 ∧
    slirpArpLookup slirpInitState.arpCache slirpDnsIp = some 2 := by
  decide

theorem slirpNextHopIp_routes_external_to_gateway (dstIp : BitVec 32)
    (hne : dstIp ≠ slirpGuestIp)
    (hoffnet : (dstIp &&& slirpNetmask) ≠ (slirpGuestIp &&& slirpNetmask)) :
    slirpNextHopIp slirpInitState dstIp = slirpGatewayIp := by
  unfold slirpNextHopIp slirpInitState
  have h1 : (dstIp == slirpGuestIp) = false := beq_false_of_ne hne
  have h2 : ((dstIp &&& slirpNetmask) == (slirpGuestIp &&& slirpNetmask)) = false := beq_false_of_ne hoffnet
  simp [h1, h2]

theorem slirpNextHopIp_routes_dns_and_gw_on_subnet :
    slirpNextHopIp slirpInitState slirpGatewayIp = slirpGatewayIp ∧
    slirpNextHopIp slirpInitState slirpDnsIp = slirpDnsIp ∧
    slirpNextHopIp slirpInitState 0x01010101#32 = slirpGatewayIp := by
  decide

theorem slirpArpInsert_bounded (cache : List SlirpArpEntry) (ip : BitVec 32) (macTag age : Nat)
    (hcur : cache.length ≤ slirpMaxArpEntries) :
    (slirpArpInsert cache ip macTag age).length ≤ slirpMaxArpEntries := by
  unfold slirpArpInsert
  by_cases hz : ip = 0#32
  · simp [hz, hcur]
  · have hne : (ip == 0#32) = false := beq_false_of_ne hz
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_take]
    exact Nat.min_le_left _ _

theorem slirpHandleRxArp_rejects_zero_spa (st : SlirpNetState) (oper : Nat) (tpa : BitVec 32)
    (shaMacTag age : Nat) (shaInv shaPeer : Bool) :
    slirpHandleRxArp st oper 0#32 tpa shaMacTag age shaInv shaPeer = none := rfl

theorem slirpHandleRxArp_rejects_local_ip_spoof (st : SlirpNetState) (oper : Nat) (tpa : BitVec 32)
    (shaMacTag age : Nat) (shaInv shaPeer : Bool) :
    slirpHandleRxArp st oper st.localIp tpa shaMacTag age shaInv shaPeer = none := by
  unfold slirpHandleRxArp
  simp

theorem slirpHandleRxArp_rejects_invalid_sha (st : SlirpNetState) (oper : Nat) (spa tpa : BitVec 32)
    (shaMacTag age : Nat) (shaPeer : Bool) :
    slirpHandleRxArp st oper spa tpa shaMacTag age true shaPeer = none := by
  unfold slirpHandleRxArp
  simp

theorem slirpHandleRxArp_rejects_spoofed_gateway_or_dns_mac
    (st : SlirpNetState) (oper : Nat) (spa tpa : BitVec 32) (shaMacTag age : Nat) (shaInv : Bool)
    (hgw : spa = st.gatewayIp ∨ spa = st.dnsIp) :
    slirpHandleRxArp st oper spa tpa shaMacTag age shaInv false = none := by
  unfold slirpHandleRxArp
  rcases hgw with rfl | rfl <;> simp

theorem slirpHandleRxArp_rejects_foreign_request_tpa
    (st : SlirpNetState) (spa tpa : BitVec 32) (shaMacTag age : Nat) (shaInv shaPeer : Bool)
    (hne : tpa ≠ st.localIp) :
    slirpHandleRxArp st arpOperRequest spa tpa shaMacTag age shaInv shaPeer = none := by
  unfold slirpHandleRxArp
  have ht : (tpa != st.localIp) = true := bne_iff_ne.mpr hne
  have hneOp : (arpOperRequest == arpOperReply) = false := by decide
  split
  · rfl
  · split
    · rfl
    · simp [hneOp]

theorem slirpValidateRxIp_rejects_fragmented
    (st : SlirpNetState) (frameLen ethType version ihl protocol flagsFrag totalLen l4Arg : Nat)
    (dstIp : BitVec 32) (isTcp : Bool)
    (hfrag : (flagsFrag &&& ipv4FragMask) ≠ 0) :
    slirpValidateRxIp st frameLen ethType version ihl protocol flagsFrag totalLen l4Arg dstIp isTcp = none := by
  unfold slirpValidateRxIp
  cases isTcp with
  | false =>
    simp [udp_reject_fragmented frameLen ethType version ihl protocol flagsFrag totalLen l4Arg hfrag]
  | true =>
    simp [tcp_reject_fragmented frameLen ethType version ihl protocol flagsFrag totalLen l4Arg hfrag]

theorem slirpValidateRxIp_rejects_foreign_dst_ip
    (st : SlirpNetState) (frameLen ethType version ihl protocol flagsFrag totalLen l4Arg : Nat)
    (dstIp : BitVec 32) (isTcp : Bool)
    (h1 : dstIp ≠ st.localIp) (h2 : dstIp ≠ slirpBcastIp) :
    slirpValidateRxIp st frameLen ethType version ihl protocol flagsFrag totalLen l4Arg dstIp isTcp = none := by
  unfold slirpValidateRxIp
  have hb1 : (dstIp != st.localIp) = true := bne_iff_ne.mpr h1
  have hb2 : (dstIp != slirpBcastIp) = true := bne_iff_ne.mpr h2
  simp [hb1, hb2]

theorem slirp_tcp_udp_client_and_malformed_witnesses :
    let c0 : TcpConn := { state := .closed, iss := 0#32, irs := 0#32, sndUna := 0#32, sndNxt := 0#32, rcvNxt := 0#32, rcvWnd := 65535 }
    let s1 := tcpActiveOpen c0 5000#32
    let s2 := tcpStep s1.conn { seq := 9000#32, ack := 5001#32, syn := true, ackFlag := true, fin := false, rst := false, payloadLen := 0 }
    s1.action = .sendSyn ∧
    s1.conn.state = .synSent ∧
    s2.conn.state = .established ∧
    s2.action = .sendAck ∧
    slirpValidateRxIp slirpInitState 42 0x0800 4 5 17 0 28 8 slirpGuestIp false =
      some { payloadOff := 42, payloadLen := 0 } ∧
    slirpValidateRxIp slirpInitState 42 0x0800 4 5 17 0x2000 28 8 slirpGuestIp false = none ∧
    slirpValidateRxIp slirpInitState 54 0x0800 4 5 6 0 40 5 0x0A000299#32 true = none ∧
    slirpValidateRxIp slirpInitState 40 0x0800 4 5 6 0 40 5 slirpGuestIp true = none := by
  decide

end BraceSys
