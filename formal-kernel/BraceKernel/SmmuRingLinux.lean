set_option autoImplicit false

namespace BraceKernel

abbrev DomainId := Nat
abbrev StreamId := BitVec 32
abbrev BufId := Nat
abbrev Epoch := Nat
abbrev Gen := Nat

inductive BufState where
  | free
  | owned (dom : DomainId)
  | inFlight (sid : StreamId) (epoch : Epoch) (gen : Gen)
  | quarantined (sid : StreamId) (epoch : Epoch) (gen : Gen)
deriving DecidableEq, Repr

inductive SmmuCmd where
  | cfgiSte (epoch : Epoch)
  | tlbiNhAll (epoch : Epoch)
  | atcInv (epoch : Epoch)
  | cmdSync (epoch : Epoch)
deriving DecidableEq, Repr

structure SmmuState where
  bypassDisabled : Bool
  gerror : BitVec 32
  cfgiEpoch : Epoch
  tlbiEpoch : Epoch
  atcInvEpoch : Epoch
  syncEpoch : Epoch
  pendingCfgiEpoch : Epoch := 0
  pendingTlbiEpoch : Epoch := 0
  pendingAtcEpoch : Epoch := 0
  cmdSeq : Nat := 0
  cfgiSeq : Nat := 0
  tlbiSeq : Nat := 0
  atcInvSeq : Nat := 0
  syncSeq : Nat := 0
  hasAts : Bool
  mapped : StreamId → Bool
  streamDom : StreamId → DomainId
  cmdq : List SmmuCmd := []
  cmdqCap : Nat := 16
  cmdqProd : BitVec 32
  cmdqCons : BitVec 32

structure DmaWorld where
  smmu : SmmuState
  bufs : BufId → BufState
  gen : StreamId → Gen
  quiesced : StreamId → Gen → Bool

def smmuOperational (s : SmmuState) : Bool :=
  s.bypassDisabled && s.gerror == 0

def dmaInvSynced (s : SmmuState) (grantEpoch : Epoch) : Bool :=
  decide (s.cfgiEpoch ≥ grantEpoch) &&
  decide (s.tlbiEpoch ≥ grantEpoch) &&
  (!s.hasAts || decide (s.atcInvEpoch ≥ grantEpoch)) &&
  decide (s.syncEpoch ≥ grantEpoch) &&
  decide (s.syncSeq > max s.cfgiSeq (max s.tlbiSeq s.atcInvSeq))

def dmaAllowed (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) : Bool :=
  w.smmu.bypassDisabled &&
  w.smmu.gerror == 0 &&
  w.smmu.mapped sid &&
  w.smmu.streamDom sid == dom &&
  w.quiesced sid (w.gen sid) &&
  match w.bufs buf with
  | .owned d => d == dom
  | _ => false

def dmaInFlightAllowed (w : DmaWorld) (buf : BufId) (sid : StreamId) : Bool :=
  w.smmu.bypassDisabled &&
  w.smmu.gerror == 0 &&
  w.smmu.mapped sid &&
  match w.bufs buf with
  | .inFlight s _ g => s == sid && g == w.gen sid
  | _ => false

def updateBuf (f : BufId → BufState) (target : BufId) (st : BufState) : BufId → BufState :=
  fun b => if b == target then st else f b

def updateGen (f : StreamId → Gen) (target : StreamId) (g : Gen) : StreamId → Gen :=
  fun s => if s == target then g else f s

def updateQuiesced (f : StreamId → Gen → Bool) (target : StreamId) (g : Gen) (q : Bool) :
    StreamId → Gen → Bool :=
  fun s g' => if s == target && g' == g then q else f s g'

def submitDma (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch) :
    Option DmaWorld :=
  if dmaAllowed w buf dom sid then
    some {
      smmu := w.smmu
      bufs := updateBuf w.bufs buf (.inFlight sid epoch (w.gen sid))
      gen := w.gen
      quiesced := w.quiesced
    }
  else
    none

def doorbellFault (w : DmaWorld) (buf : BufId) (sid : StreamId) : Option DmaWorld :=
  match w.bufs buf with
  | .inFlight s ep g =>
      if s == sid then
        let g' := g + 1
        some {
          smmu := w.smmu
          bufs := updateBuf w.bufs buf (.quarantined sid ep g')
          gen := updateGen w.gen sid g'
          quiesced := updateQuiesced w.quiesced sid g' false
        }
      else
        none
  | _ => none

def reuseQuarantined (w : DmaWorld) (buf : BufId) (dom : DomainId) : Option DmaWorld :=
  match w.bufs buf with
  | .quarantined _ _ _ => none
  | .free =>
      some {
        smmu := w.smmu
        bufs := updateBuf w.bufs buf (.owned dom)
        gen := w.gen
        quiesced := w.quiesced
      }
  | _ => none

def dmaReclaimSafe
    (s : SmmuState) (sid : StreamId) (gen : Gen) (grantEpoch : Epoch)
    (quiesced : StreamId → Gen → Bool) : Bool :=
  s.bypassDisabled &&
  s.gerror == 0 &&
  quiesced sid gen &&
  dmaInvSynced s grantEpoch

def reclaimBuf (w : DmaWorld) (buf : BufId) (sid : StreamId) :
    Option DmaWorld :=
  match w.bufs buf with
  | .inFlight s ep g =>
      if s == sid && dmaReclaimSafe w.smmu s g ep w.quiesced then
        some {
          smmu := w.smmu
          bufs := updateBuf w.bufs buf .free
          gen := w.gen
          quiesced := w.quiesced
        }
      else
        none
  | _ => none

def releaseQuarantined (w : DmaWorld) (buf : BufId) (sid : StreamId) :
    Option DmaWorld :=
  match w.bufs buf with
  | .quarantined s ep g =>
      if s == sid && dmaReclaimSafe w.smmu s g ep w.quiesced then
        some {
          smmu := w.smmu
          bufs := updateBuf w.bufs buf .free
          gen := w.gen
          quiesced := w.quiesced
        }
      else
        none
  | _ => none

def cmdqPending (s : SmmuState) : BitVec 32 :=
  s.cmdqProd - s.cmdqCons

def issueCmd (s : SmmuState) (cmd : SmmuCmd) : Option SmmuState :=
  if s.cmdq.length < s.cmdqCap then
    some { s with cmdq := s.cmdq ++ [cmd], cmdqProd := s.cmdqProd + 1 }
  else
    none

def consumeCmd (s : SmmuState) : Option SmmuState :=
  if cmdqPending s == 0 then
    none
  else
    match s.cmdq with
    | [] => none
    | cmd :: rest =>
        let seq' := s.cmdSeq + 1
        let base := { s with cmdq := rest, cmdqCons := s.cmdqCons + 1, cmdSeq := seq' }
        match cmd with
        | .cfgiSte e =>
            some { base with pendingCfgiEpoch := max s.pendingCfgiEpoch e, cfgiSeq := seq' }
        | .tlbiNhAll e =>
            some { base with pendingTlbiEpoch := max s.pendingTlbiEpoch e, tlbiSeq := seq' }
        | .atcInv e =>
            some { base with pendingAtcEpoch := max s.pendingAtcEpoch e, atcInvSeq := seq' }
        | .cmdSync e =>
            some {
              base with
              cfgiEpoch := if e ≥ s.pendingCfgiEpoch then max s.cfgiEpoch s.pendingCfgiEpoch else s.cfgiEpoch
              tlbiEpoch := if e ≥ s.pendingTlbiEpoch then max s.tlbiEpoch s.pendingTlbiEpoch else s.tlbiEpoch
              atcInvEpoch := if e ≥ s.pendingAtcEpoch then max s.atcInvEpoch s.pendingAtcEpoch else s.atcInvEpoch
              syncEpoch := max s.syncEpoch e
              syncSeq := seq'
            }

def atcBeforeSyncInLogGo (seenCfgi seenTlbi seenAtc synced : Bool) : List SmmuCmd → Epoch → Bool
  | [], _ => synced && seenCfgi && seenTlbi && seenAtc
  | .cfgiSte e :: rest, grantEpoch =>
      if e ≥ grantEpoch then
        atcBeforeSyncInLogGo true seenTlbi seenAtc false rest grantEpoch
      else
        atcBeforeSyncInLogGo seenCfgi seenTlbi seenAtc synced rest grantEpoch
  | .tlbiNhAll e :: rest, grantEpoch =>
      if e ≥ grantEpoch then
        atcBeforeSyncInLogGo seenCfgi true seenAtc false rest grantEpoch
      else
        atcBeforeSyncInLogGo seenCfgi seenTlbi seenAtc synced rest grantEpoch
  | .atcInv e :: rest, grantEpoch =>
      if e ≥ grantEpoch then
        atcBeforeSyncInLogGo seenCfgi seenTlbi true false rest grantEpoch
      else
        atcBeforeSyncInLogGo seenCfgi seenTlbi seenAtc synced rest grantEpoch
  | .cmdSync e :: rest, grantEpoch =>
      let ok := seenCfgi && seenTlbi && seenAtc && decide (e ≥ grantEpoch)
      atcBeforeSyncInLogGo seenCfgi seenTlbi seenAtc (synced || ok) rest grantEpoch

def atcBeforeSyncInLog (log : List SmmuCmd) (grantEpoch : Epoch) : Bool :=
  atcBeforeSyncInLogGo false false false false log grantEpoch

theorem no_dma_after_free
    (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (hfree : w.bufs buf = .free) :
    dmaAllowed w buf dom sid = false ∧ submitDma w buf dom sid epoch = none := by
  have hall : dmaAllowed w buf dom sid = false := by
    simp [dmaAllowed, hfree]
  exact ⟨hall, by simp [submitDma, hall]⟩

theorem no_inflight_dma_after_free
    (w : DmaWorld) (buf : BufId) (sid : StreamId)
    (hfree : w.bufs buf = .free) :
    dmaInFlightAllowed w buf sid = false := by
  simp [dmaInFlightAllowed, hfree]

theorem submitDma_rejects_unquiesced_stream
    (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (huq : w.quiesced sid (w.gen sid) = false) :
    dmaAllowed w buf dom sid = false ∧ submitDma w buf dom sid epoch = none := by
  have hall : dmaAllowed w buf dom sid = false := by
    simp [dmaAllowed, huq]
  exact ⟨hall, by simp [submitDma, hall]⟩

theorem dmaReclaimSafe_rejects_bypass_enabled
    (s : SmmuState) (sid : StreamId) (gen : Gen) (grantEpoch : Epoch)
    (quiesced : StreamId → Gen → Bool)
    (hbyp : s.bypassDisabled = false) :
    dmaReclaimSafe s sid gen grantEpoch quiesced = false := by
  simp [dmaReclaimSafe, hbyp]

theorem cross_domain_dma_rejected
    (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (hne : w.smmu.streamDom sid ≠ dom) :
    dmaAllowed w buf dom sid = false ∧ submitDma w buf dom sid epoch = none := by
  have hall : dmaAllowed w buf dom sid = false := by
    simp [dmaAllowed, hne]
  exact ⟨hall, by simp [submitDma, hall]⟩

theorem gerror_halts_dma
    (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (gen : Gen) (grantEpoch : Epoch)
    (herr : w.smmu.gerror ≠ 0) :
    dmaAllowed w buf dom sid = false ∧
    dmaInFlightAllowed w buf sid = false ∧
    submitDma w buf dom sid epoch = none ∧
    dmaReclaimSafe w.smmu sid gen grantEpoch w.quiesced = false := by
  have hbeq : (w.smmu.gerror == 0) = false := beq_eq_false_iff_ne.mpr herr
  have hall : dmaAllowed w buf dom sid = false := by
    unfold dmaAllowed; rw [hbeq]; simp
  have hinf : dmaInFlightAllowed w buf sid = false := by
    unfold dmaInFlightAllowed; rw [hbeq]; simp
  have hsub : submitDma w buf dom sid epoch = none := by
    simp [submitDma, hall]
  have hrec : dmaReclaimSafe w.smmu sid gen grantEpoch w.quiesced = false := by
    unfold dmaReclaimSafe; rw [hbeq]; simp
  exact ⟨hall, hinf, hsub, hrec⟩

theorem bypass_disabled_blocks_unmapped
    (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (hbyp : w.smmu.bypassDisabled = true)
    (hunmap : w.smmu.mapped sid = false) :
    dmaAllowed w buf dom sid = false ∧
    submitDma w buf dom sid epoch = none ∧
    dmaInFlightAllowed w buf sid = false := by
  have hall : dmaAllowed w buf dom sid = false := by
    simp [dmaAllowed, hbyp, hunmap]
  exact ⟨hall, by simp [submitDma, hall], by simp [dmaInFlightAllowed, hbyp, hunmap]⟩

theorem reclaim_requires_atc_before_sync
    (s : SmmuState) (sid : StreamId) (gen : Gen) (grantEpoch : Epoch)
    (quiesced : StreamId → Gen → Bool)
    (hats : s.hasAts = true)
    (hsafe : dmaReclaimSafe s sid gen grantEpoch quiesced = true) :
    s.atcInvEpoch ≥ grantEpoch ∧ s.syncEpoch ≥ grantEpoch ∧ s.atcInvSeq < s.syncSeq := by
  simp only [dmaReclaimSafe, dmaInvSynced, hats, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hsafe
  obtain ⟨⟨⟨_, _⟩, _⟩, ⟨⟨⟨⟨_, _⟩, hatc⟩, hsync⟩, hseq⟩⟩ := hsafe
  exact ⟨hatc, hsync, Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_max_right s.tlbiSeq s.atcInvSeq) (Nat.le_max_right s.cfgiSeq _)) hseq⟩

theorem reclaim_rejected_without_atc_inv
    (s : SmmuState) (sid : StreamId) (gen : Gen) (grantEpoch : Epoch)
    (quiesced : StreamId → Gen → Bool)
    (hats : s.hasAts = true)
    (hmiss : s.atcInvEpoch < grantEpoch) :
    dmaReclaimSafe s sid gen grantEpoch quiesced = false := by
  simp only [dmaReclaimSafe, dmaInvSynced, hats, Bool.not_true, Bool.false_or]
  have hf : decide (s.atcInvEpoch ≥ grantEpoch) = false := by
    simp [Nat.not_le_of_lt hmiss]
  simp [hf]

theorem reclaim_rejected_sync_seq_not_after_atc
    (s : SmmuState) (sid : StreamId) (gen : Gen) (grantEpoch : Epoch)
    (quiesced : StreamId → Gen → Bool)
    (horder : s.syncSeq ≤ s.atcInvSeq) :
    dmaReclaimSafe s sid gen grantEpoch quiesced = false := by
  have hf : decide (s.syncSeq > max s.cfgiSeq (max s.tlbiSeq s.atcInvSeq)) = false := by
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    exact Nat.le_trans horder
      (Nat.le_trans (Nat.le_max_right s.tlbiSeq s.atcInvSeq) (Nat.le_max_right s.cfgiSeq _))
  simp [dmaReclaimSafe, dmaInvSynced, hf]

theorem atc_log_rejects_sync_only
    (e1 e2 grantEpoch : Epoch) :
    atcBeforeSyncInLog [.cfgiSte e1, .cmdSync e2] grantEpoch = false := by
  unfold atcBeforeSyncInLog atcBeforeSyncInLogGo
  by_cases h1 : e1 ≥ grantEpoch <;> simp [atcBeforeSyncInLogGo, h1]

theorem atc_log_rejects_sync_before_atc
    (e1 e2 grantEpoch : Epoch) :
    atcBeforeSyncInLog [.cmdSync e1, .atcInv e2] grantEpoch = false := by
  unfold atcBeforeSyncInLog atcBeforeSyncInLogGo
  by_cases h2 : e2 ≥ grantEpoch <;> simp [atcBeforeSyncInLogGo, h2]

theorem atc_log_rejects_cfgi_after_sync
    (e1 e2 e3 e4 grantEpoch : Epoch) (h4 : e4 ≥ grantEpoch) :
    atcBeforeSyncInLog [.cfgiSte e1, .tlbiNhAll e2, .atcInv e3, .cmdSync e4, .cfgiSte e4] grantEpoch = false := by
  unfold atcBeforeSyncInLog
  by_cases h1 : e1 ≥ grantEpoch <;> by_cases h2 : e2 ≥ grantEpoch <;> by_cases h3 : e3 ≥ grantEpoch <;>
    simp [atcBeforeSyncInLogGo, h1, h2, h3, h4]

theorem atc_log_accepts_all_invs_then_sync
    (e1 e2 e3 e4 grantEpoch : Epoch)
    (h1 : e1 ≥ grantEpoch) (h2 : e2 ≥ grantEpoch) (h3 : e3 ≥ grantEpoch) (h4 : e4 ≥ grantEpoch) :
    atcBeforeSyncInLog [.cfgiSte e1, .tlbiNhAll e2, .atcInv e3, .cmdSync e4] grantEpoch = true := by
  simp [atcBeforeSyncInLog, atcBeforeSyncInLogGo, h1, h2, h3, h4]

theorem posted_doorbell_fault_quarantines_never_reuses
    (w : DmaWorld) (buf : BufId) (dom : DomainId) (sid otherSid : StreamId) (ep : Epoch) (g : Gen)
    (hinf : w.bufs buf = .inFlight sid ep g) :
    ∃ w',
      doorbellFault w buf sid = some w' ∧
      w'.bufs buf = .quarantined sid ep (g + 1) ∧
      w'.gen sid = g + 1 ∧
      dmaAllowed w' buf dom sid = false ∧
      submitDma w' buf dom sid ep = none ∧
      reuseQuarantined w' buf dom = none ∧
      releaseQuarantined w' buf otherSid = none := by
  let w' : DmaWorld := {
    smmu := w.smmu
    bufs := updateBuf w.bufs buf (.quarantined sid ep (g + 1))
    gen := updateGen w.gen sid (g + 1)
    quiesced := updateQuiesced w.quiesced sid (g + 1) false
  }
  refine ⟨w', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w', doorbellFault, hinf]
  · simp [w', updateBuf]
  · simp [w', updateGen]
  · simp [w', dmaAllowed, updateBuf]
  · simp [w', submitDma, dmaAllowed, updateBuf]
  · simp [w', reuseQuarantined, updateBuf]
  · simp [w', releaseQuarantined, dmaReclaimSafe, updateBuf, updateQuiesced]

theorem quarantine_escape_wrong_sid_rejected
    (w : DmaWorld) (buf : BufId) (faultSid wrongSid : StreamId) (ep : Epoch) (g : Gen)
    (hq : w.bufs buf = .quarantined faultSid ep g)
    (hne : faultSid ≠ wrongSid) :
    releaseQuarantined w buf wrongSid = none := by
  have hf : (faultSid == wrongSid) = false := beq_eq_false_iff_ne.mpr hne
  simp [releaseQuarantined, hq, hf]

theorem reclaimBuf_uses_stored_epoch_rejects_early
    (w : DmaWorld) (buf : BufId) (sid : StreamId) (ep : Epoch) (g : Gen)
    (hinf : w.bufs buf = .inFlight sid ep g)
    (hlow : w.smmu.cfgiEpoch < ep) :
    reclaimBuf w buf sid = none := by
  have hf : decide (w.smmu.cfgiEpoch ≥ ep) = false := by simp [Nat.not_le_of_lt hlow]
  simp [reclaimBuf, hinf, dmaReclaimSafe, dmaInvSynced, hf]

theorem issueCmd_rejects_full_queue (s : SmmuState) (cmd : SmmuCmd)
    (hfull : s.cmdq.length ≥ s.cmdqCap) :
    issueCmd s cmd = none := by
  have hnot : ¬(s.cmdq.length < s.cmdqCap) := Nat.not_lt_of_ge hfull
  simp [issueCmd, hnot]

theorem consumeCmd_rejects_empty_queue (s : SmmuState) (hemp : s.cmdq = []) :
    consumeCmd s = none := by
  unfold consumeCmd
  split
  · rfl
  · rw [hemp]

theorem consumeCmd_rejects_zero_pending (s : SmmuState) (hp : cmdqPending s = 0) :
    consumeCmd s = none := by
  simp [consumeCmd, hp]

theorem cmdq_pending_after_push (s s' : SmmuState) (cmd : SmmuCmd)
    (h : issueCmd s cmd = some s') :
    cmdqPending s' = cmdqPending s + 1 := by
  unfold issueCmd at h
  split at h
  · cases h
    simp only [cmdqPending]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
    ac_rfl
  · cases h

theorem cmdq_empty_when_equal (s : SmmuState) (heq : s.cmdqProd = s.cmdqCons) :
    cmdqPending s = 0 := by
  simp [cmdqPending, heq]

theorem issueCmd_does_not_advance_effective_epochs (s s' : SmmuState) (cmd : SmmuCmd)
    (h : issueCmd s cmd = some s') :
    s'.cfgiEpoch = s.cfgiEpoch ∧ s'.tlbiEpoch = s.tlbiEpoch ∧
    s'.atcInvEpoch = s.atcInvEpoch ∧ s'.syncEpoch = s.syncEpoch := by
  unfold issueCmd at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

theorem submitDma_transitions_to_inFlight
    (w w' : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (hsub : submitDma w buf dom sid epoch = some w') :
    w'.bufs buf = .inFlight sid epoch (w.gen sid) := by
  unfold submitDma at hsub
  split at hsub
  · cases hsub; simp [updateBuf]
  · contradiction

theorem submitDma_preserves_other_bufs
    (w w' : DmaWorld) (buf other : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (hne : other ≠ buf)
    (hsub : submitDma w buf dom sid epoch = some w') :
    w'.bufs other = w.bufs other := by
  unfold submitDma at hsub
  split at hsub
  · cases hsub; simp [updateBuf, hne]
  · contradiction

theorem submitDma_preserves_smmu
    (w w' : DmaWorld) (buf : BufId) (dom : DomainId) (sid : StreamId) (epoch : Epoch)
    (hsub : submitDma w buf dom sid epoch = some w') :
    w'.smmu = w.smmu := by
  unfold submitDma at hsub
  split at hsub
  · cases hsub; rfl
  · contradiction

theorem doorbellFault_clears_quiesced
    (w w' : DmaWorld) (buf : BufId) (sid : StreamId) (ep : Epoch) (g : Gen)
    (hinf : w.bufs buf = .inFlight sid ep g)
    (hfault : doorbellFault w buf sid = some w') :
    w'.quiesced sid (g + 1) = false := by
  simp [doorbellFault, hinf] at hfault
  cases hfault
  simp [updateQuiesced]

theorem doorbellFault_rejects_free
    (w : DmaWorld) (buf : BufId) (sid : StreamId)
    (hfree : w.bufs buf = .free) :
    doorbellFault w buf sid = none := by
  simp [doorbellFault, hfree]

theorem reclaimBuf_requires_safe
    (w w' : DmaWorld) (buf : BufId) (sid : StreamId) (ep : Epoch) (g : Gen)
    (hinf : w.bufs buf = .inFlight sid ep g)
    (hrec : reclaimBuf w buf sid = some w') :
    dmaReclaimSafe w.smmu sid g ep w.quiesced = true ∧ w'.bufs buf = .free := by
  simp [reclaimBuf, hinf] at hrec
  obtain ⟨hsafe, heq⟩ := hrec
  subst heq
  exact ⟨hsafe, by simp [updateBuf]⟩

theorem releaseQuarantined_requires_safe
    (w w' : DmaWorld) (buf : BufId) (sid : StreamId) (ep : Epoch) (g : Gen)
    (hq : w.bufs buf = .quarantined sid ep g)
    (hrel : releaseQuarantined w buf sid = some w') :
    dmaReclaimSafe w.smmu sid g ep w.quiesced = true ∧ w'.bufs buf = .free := by
  simp [releaseQuarantined, hq] at hrel
  obtain ⟨hsafe, heq⟩ := hrel
  subst heq
  exact ⟨hsafe, by simp [updateBuf]⟩

def witnessSmmu : SmmuState :=
  {
    bypassDisabled := true
    gerror := 0
    cfgiEpoch := 5
    tlbiEpoch := 5
    atcInvEpoch := 5
    syncEpoch := 6
    pendingCfgiEpoch := 5
    pendingTlbiEpoch := 5
    pendingAtcEpoch := 5
    cmdSeq := 4
    cfgiSeq := 1
    tlbiSeq := 2
    atcInvSeq := 3
    syncSeq := 4
    hasAts := true
    mapped := fun s => s == 7
    streamDom := fun s => if s == 7 then 1 else 2
    cmdq := []
    cmdqCap := 16
    cmdqProd := 0xFFFFFFFF
    cmdqCons := 0xFFFFFFFF
  }

def witnessEmptySmmu : SmmuState :=
  {
    bypassDisabled := true
    gerror := 0
    cfgiEpoch := 0
    tlbiEpoch := 0
    atcInvEpoch := 0
    syncEpoch := 0
    pendingCfgiEpoch := 0
    pendingTlbiEpoch := 0
    pendingAtcEpoch := 0
    cmdSeq := 0
    cfgiSeq := 0
    tlbiSeq := 0
    atcInvSeq := 0
    syncSeq := 0
    hasAts := true
    mapped := fun s => s == 7
    streamDom := fun s => if s == 7 then 1 else 2
    cmdq := []
    cmdqCap := 16
    cmdqProd := 0
    cmdqCons := 0
  }

def witnessWorld : DmaWorld :=
  {
    smmu := witnessSmmu
    bufs := fun b => if b == 0 then .owned 1 else .free
    gen := fun _ => 3
    quiesced := fun s g => s == 7 && g == 3
  }

theorem witness_smmu_submit_and_fault_quarantine :
    ∃ w1 w2,
      submitDma witnessWorld 0 1 7 4 = some w1 ∧
      doorbellFault w1 0 7 = some w2 ∧
      w2.bufs 0 = .quarantined 7 4 4 ∧
      reuseQuarantined w2 0 1 = none ∧
      releaseQuarantined w2 0 99 = none ∧
      releaseQuarantined w2 0 7 = none := by
  let w1 : DmaWorld := {
    smmu := witnessSmmu
    bufs := updateBuf witnessWorld.bufs 0 (.inFlight 7 4 3)
    gen := witnessWorld.gen
    quiesced := witnessWorld.quiesced
  }
  let w2 : DmaWorld := {
    smmu := witnessSmmu
    bufs := updateBuf w1.bufs 0 (.quarantined 7 4 4)
    gen := updateGen w1.gen 7 4
    quiesced := updateQuiesced w1.quiesced 7 4 false
  }
  refine ⟨w1, w2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w1, submitDma, dmaAllowed, witnessWorld, witnessSmmu]
  · simp [w1, w2, doorbellFault, updateBuf]
  · simp [w2, updateBuf]
  · simp [w2, reuseQuarantined, updateBuf]
  · simp [w2, releaseQuarantined, updateBuf]
  · simp [w2, releaseQuarantined, dmaReclaimSafe, updateBuf, updateQuiesced]

theorem witness_ats_reclaim_succeeds_and_rejects_missing_sync :
    dmaReclaimSafe witnessSmmu 7 3 5 witnessWorld.quiesced = true ∧
    dmaReclaimSafe { witnessSmmu with syncSeq := 2 } 7 3 5 witnessWorld.quiesced = false ∧
    consumeCmd witnessEmptySmmu = none := by
  decide

theorem witness_cmdq_fifo_commit_order :
    ∃ s1 s2 s3 s4 s5 s6 s7 s8,
      issueCmd witnessEmptySmmu (.cfgiSte 5) = some s1 ∧
      issueCmd s1 (.tlbiNhAll 5) = some s2 ∧
      issueCmd s2 (.atcInv 5) = some s3 ∧
      issueCmd s3 (.cmdSync 5) = some s4 ∧
      consumeCmd s4 = some s5 ∧
      consumeCmd s5 = some s6 ∧
      consumeCmd s6 = some s7 ∧
      consumeCmd s7 = some s8 ∧
      dmaReclaimSafe s4 7 3 5 witnessWorld.quiesced = false ∧
      dmaReclaimSafe s7 7 3 5 witnessWorld.quiesced = false ∧
      dmaReclaimSafe s8 7 3 5 witnessWorld.quiesced = true := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive ResetState where
  | running
  | irqMaskingRwp
  | irqQuiescedRwpZero
  | resetFlrOrFencedSbr
  | smmuDetached
  | scrubbedGenBumped
  | fencedK3
deriving DecidableEq, Repr

inductive ResetMethod where
  | flr
  | sbr
  | none
deriving DecidableEq, Repr

structure BridgeTopology where
  faultDomain : DomainId
  siblings : List (StreamId × DomainId × Bool)
deriving DecidableEq, Repr

def sbrSafe (topo : BridgeTopology) : Bool :=
  topo.siblings.all (fun entry => entry.2.2)

def selectResetMethod (flrSupported : Bool) (topo : BridgeTopology) : ResetMethod :=
  if flrSupported then
    .flr
  else if sbrSafe topo then
    .sbr
  else
    .none

structure SupervisorCtx where
  state : ResetState
  gen : Gen
  rwpPending : Bool
  rwpPollRemaining : Nat
  rwpTimeout : Bool
  intid : Nat
  faultCount10s : Nat
  flrSupported : Bool
  bridge : BridgeTopology
  smmuDetachedFlag : Bool
  scrubDone : Bool
  invSynced : Bool := true

def k3Limit : Nat := 3

def isSpuriousIntid (id : Nat) : Bool :=
  id == 1020 || id == 1021 || id == 1022 || id == 1023 || decide (id ≥ 1024)

def eoiAllowed (ctx : SupervisorCtx) : Bool :=
  !isSpuriousIntid ctx.intid &&
  !ctx.rwpPending &&
  (ctx.state == .running || ctx.state == .irqQuiescedRwpZero)

def issueEoi (ctx : SupervisorCtx) : Option SupervisorCtx :=
  if eoiAllowed ctx then some ctx else none

def ticketValid (ctx : SupervisorCtx) (ticketGen : Gen) : Bool :=
  ctx.state != .fencedK3 && ticketGen == ctx.gen

def recordFault (ctx : SupervisorCtx) : SupervisorCtx :=
  if ctx.state == .fencedK3 then
    ctx
  else
    let nextCount := ctx.faultCount10s + 1
    if nextCount ≥ k3Limit then
      { ctx with state := .fencedK3, faultCount10s := nextCount }
    else
      { ctx with state := .irqMaskingRwp, faultCount10s := nextCount, rwpPending := true }

def scrubAndBumpGen (ctx : SupervisorCtx) : Option SupervisorCtx :=
  if ctx.state == .smmuDetached && ctx.smmuDetachedFlag && !ctx.rwpPending && ctx.invSynced then
    some { ctx with state := .scrubbedGenBumped, gen := ctx.gen + 1, scrubDone := true }
  else
    none

def stepSupervisor (hwRwp : Bool) (ctx : SupervisorCtx) : SupervisorCtx :=
  match ctx.state with
  | .running =>
      if ctx.faultCount10s ≥ k3Limit then
        { ctx with state := .fencedK3 }
      else
        ctx
  | .irqMaskingRwp =>
      if ctx.faultCount10s ≥ k3Limit || ctx.rwpTimeout then
        { ctx with state := .fencedK3 }
      else if !hwRwp then
        { ctx with rwpPending := false, state := .irqQuiescedRwpZero }
      else
        match ctx.rwpPollRemaining with
        | 0 => { ctx with state := .fencedK3, rwpTimeout := true }
        | k + 1 => { ctx with rwpPollRemaining := k }
  | .irqQuiescedRwpZero =>
      if ctx.rwpPending || (selectResetMethod ctx.flrSupported ctx.bridge == .none) then
        { ctx with state := .fencedK3 }
      else
        { ctx with state := .resetFlrOrFencedSbr }
  | .resetFlrOrFencedSbr =>
      { ctx with state := .smmuDetached, smmuDetachedFlag := true }
  | .smmuDetached =>
      match scrubAndBumpGen ctx with
      | some ctx' => ctx'
      | none => { ctx with state := .fencedK3 }
  | .scrubbedGenBumped =>
      if ctx.scrubDone && !ctx.rwpPending && ctx.invSynced then
        { ctx with state := .running, scrubDone := false, smmuDetachedFlag := false }
      else
        { ctx with state := .fencedK3 }
  | .fencedK3 =>
      ctx

def runReset (hwRwp : Bool) : Nat → SupervisorCtx → SupervisorCtx
  | 0, ctx => ctx
  | n + 1, ctx => runReset hwRwp n (stepSupervisor hwRwp ctx)

def isTerminalResetState (s : ResetState) : Bool :=
  s == .running || s == .fencedK3

theorem eoi_rejected_while_rwp_pending (ctx : SupervisorCtx) (hrwp : ctx.rwpPending = true) :
    eoiAllowed ctx = false ∧ issueEoi ctx = none := by
  have hall : eoiAllowed ctx = false := by simp [eoiAllowed, hrwp]
  exact ⟨hall, by simp [issueEoi, hall]⟩

theorem rwp_zero_enables_eoi
    (ctx : SupervisorCtx)
    (hns : isSpuriousIntid ctx.intid = false)
    (hrwp : ctx.rwpPending = false)
    (hst : ctx.state = .irqQuiescedRwpZero) :
    eoiAllowed ctx = true ∧ issueEoi ctx = some ctx := by
  have hall : eoiAllowed ctx = true := by simp [eoiAllowed, hns, hrwp, hst]
  exact ⟨hall, by simp [issueEoi, hall]⟩

theorem spurious_intid_1023_blocks_eoi (ctx : SupervisorCtx) (hid : ctx.intid = 1023) :
    eoiAllowed ctx = false ∧ issueEoi ctx = none := by
  have hall : eoiAllowed ctx = false := by simp [eoiAllowed, isSpuriousIntid, hid]
  exact ⟨hall, by simp [issueEoi, hall]⟩

theorem spurious_intid_1022_blocks_eoi (ctx : SupervisorCtx) (hid : ctx.intid = 1022) :
    eoiAllowed ctx = false ∧ issueEoi ctx = none := by
  have hall : eoiAllowed ctx = false := by simp [eoiAllowed, isSpuriousIntid, hid]
  exact ⟨hall, by simp [issueEoi, hall]⟩

theorem spurious_intid_1020_1021_oob_blocks_eoi (ctx : SupervisorCtx)
    (hid : ctx.intid = 1020 ∨ ctx.intid = 1021 ∨ ctx.intid ≥ 1024) :
    eoiAllowed ctx = false ∧ issueEoi ctx = none := by
  have hall : eoiAllowed ctx = false := by
    rcases hid with h | h | h <;> simp [eoiAllowed, isSpuriousIntid, h]
  exact ⟨hall, by simp [issueEoi, hall]⟩

theorem shared_bridge_sbr_blocked_without_quiesce
    (topo : BridgeTopology) (sid : StreamId) (dom : DomainId)
    (hmem : (sid, dom, false) ∈ topo.siblings) :
    sbrSafe topo = false ∧ selectResetMethod false topo = .none := by
  have hsbr : sbrSafe topo = false := by
    unfold sbrSafe
    rw [List.all_eq_false]
    exact ⟨(sid, dom, false), hmem, by simp⟩
  exact ⟨hsbr, by simp [selectResetMethod, hsbr]⟩

theorem flr_allowed_even_with_shared_bridge (topo : BridgeTopology) :
    selectResetMethod true topo = .flr := by
  simp [selectResetMethod]

theorem sbr_allowed_when_all_siblings_quiesced
    (topo : BridgeTopology)
    (hq : ∀ entry ∈ topo.siblings, entry.2.2 = true) :
    sbrSafe topo = true := by
  unfold sbrSafe
  rw [List.all_eq_true]
  intro entry hmem
  exact hq entry hmem

theorem scrubAndBumpGen_rejects_fenced_k3 (ctx : SupervisorCtx) (hf : ctx.state = .fencedK3) :
    scrubAndBumpGen ctx = none := by
  simp [scrubAndBumpGen, hf]

theorem scrubAndBumpGen_rejects_missing_detach_rwp_or_inv (ctx : SupervisorCtx)
    (hbad : ctx.smmuDetachedFlag = false ∨ ctx.rwpPending = true ∨ ctx.invSynced = false) :
    scrubAndBumpGen ctx = none := by
  rcases hbad with h | h | h <;> simp [scrubAndBumpGen, h]

theorem recordFault_fenced_k3_absorbing (ctx : SupervisorCtx) (hf : ctx.state = .fencedK3) :
    recordFault ctx = ctx := by
  simp [recordFault, hf]

theorem gen_bump_invalidates_stale_tickets
    (ctx ctx' : SupervisorCtx) (ticketGen : Gen)
    (hscrub : scrubAndBumpGen ctx = some ctx')
    (hstale : ticketGen ≤ ctx.gen) :
    ticketValid ctx' ticketGen = false := by
  unfold scrubAndBumpGen at hscrub
  split at hscrub
  · cases hscrub
    have hne : ticketGen ≠ ctx.gen + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hstale)
    simp [ticketValid, hne]
  · cases hscrub

theorem scrub_bumps_gen_strictly (ctx ctx' : SupervisorCtx)
    (hscrub : scrubAndBumpGen ctx = some ctx') :
    ctx'.gen = ctx.gen + 1 := by
  unfold scrubAndBumpGen at hscrub
  split at hscrub
  · cases hscrub; rfl
  · cases hscrub

theorem fenced_k3_absorbing (hwRwp : Bool) (ctx : SupervisorCtx) (hf : ctx.state = .fencedK3) :
    stepSupervisor hwRwp ctx = ctx := by
  cases ctx; simp at hf; subst hf; rfl

theorem runReset_fenced_k3_absorbing (hwRwp : Bool) (fuel : Nat) (ctx : SupervisorCtx)
    (hf : ctx.state = .fencedK3) :
    runReset hwRwp fuel ctx = ctx := by
  induction fuel with
  | zero => rfl
  | succ n ih => simp [runReset, fenced_k3_absorbing hwRwp ctx hf, ih]

theorem fenced_k3_rejects_all_tickets (ctx : SupervisorCtx) (ticketGen : Gen)
    (hf : ctx.state = .fencedK3) :
    ticketValid ctx ticketGen = false := by
  simp [ticketValid, hf]

theorem k3_faults_in_10s_fences_permanently
    (hwRwp : Bool) (ctx : SupervisorCtx) (fuel : Nat)
    (hlim : ctx.faultCount10s + 1 ≥ k3Limit) :
    (recordFault ctx).state = .fencedK3 ∧
    runReset hwRwp fuel (recordFault ctx) = recordFault ctx := by
  have hf : (recordFault ctx).state = .fencedK3 := by
    unfold recordFault
    split
    · rename_i hfc; exact eq_of_beq hfc
    · simp [hlim]
  exact ⟨hf, runReset_fenced_k3_absorbing hwRwp fuel (recordFault ctx) hf⟩

theorem rwp_timeout_fences_permanently
    (hwRwp : Bool) (ctx : SupervisorCtx) (hst : ctx.state = .irqMaskingRwp) (hto : ctx.rwpTimeout = true) :
    (stepSupervisor hwRwp ctx).state = .fencedK3 := by
  simp [stepSupervisor, hst, hto]

theorem stepSupervisor_irqQuiesced_rejects_rwp_pending
    (hwRwp : Bool) (ctx : SupervisorCtx)
    (hst : ctx.state = .irqQuiescedRwpZero) (hrwp : ctx.rwpPending = true) :
    (stepSupervisor hwRwp ctx).state = .fencedK3 := by
  simp [stepSupervisor, hst, hrwp]

theorem stepSupervisor_detached_requires_detach_and_inv_sync
    (hwRwp : Bool) (ctx : SupervisorCtx)
    (hst : ctx.state = .smmuDetached)
    (hbad : ctx.smmuDetachedFlag = false ∨ ctx.rwpPending = true ∨ ctx.invSynced = false) :
    (stepSupervisor hwRwp ctx).state = .fencedK3 := by
  have hnone := scrubAndBumpGen_rejects_missing_detach_rwp_or_inv ctx hbad
  simp [stepSupervisor, hst, hnone]

theorem reset_tail_terminates_cleanly
    (hwRwp : Bool) (ctx : SupervisorCtx)
    (hst : ctx.state = .irqQuiescedRwpZero)
    (hrwp : ctx.rwpPending = false)
    (hinv : ctx.invSynced = true)
    (hsel : selectResetMethod ctx.flrSupported ctx.bridge ≠ .none) :
    (runReset hwRwp 4 ctx).state = .running ∧
    (runReset hwRwp 4 ctx).gen = ctx.gen + 1 := by
  have hbeq : (selectResetMethod ctx.flrSupported ctx.bridge == .none) = false := by simp [hsel]
  simp [runReset, stepSupervisor, scrubAndBumpGen, hst, hrwp, hinv, hbeq]

theorem reset_terminates_cleanly_rwp_zero
    (ctx : SupervisorCtx)
    (hst : ctx.state = .irqMaskingRwp)
    (hfc : ctx.faultCount10s < k3Limit)
    (hto : ctx.rwpTimeout = false)
    (hinv : ctx.invSynced = true)
    (hsel : selectResetMethod ctx.flrSupported ctx.bridge ≠ .none) :
    (runReset false 5 ctx).state = .running ∧
    (runReset false 5 ctx).gen = ctx.gen + 1 := by
  have hge : ¬(ctx.faultCount10s ≥ k3Limit) := by omega
  have hbeq : (selectResetMethod ctx.flrSupported ctx.bridge == .none) = false := by simp [hsel]
  simp [runReset, stepSupervisor, scrubAndBumpGen, hst, hge, hto, hinv, hbeq]

theorem reset_fences_if_hwRwp_stuck
    (p : Nat) :
    ∀ ctx : SupervisorCtx,
      ctx.state = .irqMaskingRwp →
      ctx.rwpPollRemaining = p →
      (runReset true (p + 1) ctx).state = .fencedK3 := by
  induction p with
  | zero =>
      intro ctx hst hp
      by_cases hfc : ctx.faultCount10s ≥ k3Limit
      · simp [runReset, stepSupervisor, hst, hfc]
      · by_cases hto : ctx.rwpTimeout = true
        · simp [runReset, stepSupervisor, hst, hto]
        · simp [runReset, stepSupervisor, hst, hp, hfc, hto]
  | succ k ih =>
      intro ctx hst hp
      by_cases hfc : ctx.faultCount10s ≥ k3Limit
      · have hs : (stepSupervisor true ctx).state = .fencedK3 := by simp [stepSupervisor, hst, hfc]
        have habs := runReset_fenced_k3_absorbing true (k + 1) (stepSupervisor true ctx) hs
        have hrew : k + 1 + 1 = (k + 1) + 1 := rfl
        rw [hrew, runReset, habs, hs]
      · by_cases hto : ctx.rwpTimeout = true
        · have hs : (stepSupervisor true ctx).state = .fencedK3 := by simp [stepSupervisor, hst, hto]
          have habs := runReset_fenced_k3_absorbing true (k + 1) (stepSupervisor true ctx) hs
          have hrew : k + 1 + 1 = (k + 1) + 1 := rfl
          rw [hrew, runReset, habs, hs]
        · have hstep : stepSupervisor true ctx = { ctx with rwpPollRemaining := k } := by
            simp [stepSupervisor, hst, hp, hfc, hto]
          have hrew : k + 1 + 1 = (k + 1) + 1 := rfl
          rw [hrew, runReset, hstep]
          exact ih { ctx with rwpPollRemaining := k } hst rfl

def witnessResetCtx : SupervisorCtx :=
  {
    state := .irqMaskingRwp
    gen := 10
    rwpPending := true
    rwpPollRemaining := 2
    rwpTimeout := false
    intid := 48
    faultCount10s := 1
    flrSupported := false
    bridge := { faultDomain := 1, siblings := [(7, 1, true), (9, 2, true)] }
    smmuDetachedFlag := false
    scrubDone := false
    invSynced := true
  }

theorem witness_reset_happy_path_reaches_running :
    (runReset false 5 witnessResetCtx).state = .running ∧
    (runReset false 5 witnessResetCtx).gen = 11 := by
  decide

theorem witness_shared_bridge_fences_supervisor :
    let bad := { witnessResetCtx with bridge := { faultDomain := 1, siblings := [(9, 2, false)] } }
    (runReset false 2 bad).state = .fencedK3 := by
  decide

theorem witness_k3_permanent_fence_and_cannot_unfence :
    let ctx := { witnessResetCtx with faultCount10s := 2 }
    let fenced := recordFault ctx
    fenced.state = .fencedK3 ∧
    recordFault fenced = fenced ∧
    scrubAndBumpGen fenced = none ∧
    (runReset false 10 fenced).state = .fencedK3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def ringPageBytes : Nat := 4096

structure ProdPage where
  headProd : BitVec 32
  padWords : Nat
deriving DecidableEq, Repr

structure ConsPage where
  tailCons : BitVec 32
  consArmed : Bool
  padWords : Nat
deriving DecidableEq, Repr

def prodPageByteSize (p : ProdPage) : Nat := 8 + p.padWords * 8
def consPageByteSize (c : ConsPage) : Nat := 8 + 8 + c.padWords * 8

def mkProdPage (head : BitVec 32) : ProdPage := { headProd := head, padWords := 511 }
def mkConsPage (tail : BitVec 32) (armed : Bool) : ConsPage :=
  { tailCons := tail, consArmed := armed, padWords := 510 }

inductive RingRole where
  | producer
  | consumer
deriving DecidableEq, Repr

inductive PagePerm where
  | rw
  | ro
deriving DecidableEq, Repr

def prodPagePerm : RingRole → PagePerm
  | .producer => .rw
  | .consumer => .ro

def consPagePerm : RingRole → PagePerm
  | .producer => .ro
  | .consumer => .rw

def writeProdHead (role : RingRole) (p : ProdPage) (next : BitVec 32) : Option ProdPage :=
  match prodPagePerm role with
  | .rw => some { p with headProd := next }
  | .ro => none

def writeConsTail (role : RingRole) (c : ConsPage) (next : BitVec 32) : Option ConsPage :=
  match consPagePerm role with
  | .rw => some { c with tailCons := next }
  | .ro => none

def writeConsArmed (role : RingRole) (c : ConsPage) (armed : Bool) : Option ConsPage :=
  match consPagePerm role with
  | .rw => some { c with consArmed := armed }
  | .ro => none

def isPow2Cap (cap : BitVec 32) : Bool :=
  decide (cap ≥ 2) && (cap &&& (cap - 1)) == 0

def slotIndex (head i cap : BitVec 32) : Option (BitVec 32) :=
  if isPow2Cap cap then some ((head + i) &&& (cap - 1)) else none

def slotIndexPow2 (head i cap : BitVec 32) (_hpow : isPow2Cap cap = true) : BitVec 32 :=
  (head + i) &&& (cap - 1)

theorem slotIndex_rejects_zero (head i : BitVec 32) :
    slotIndex head i 0 = none := by
  simp [slotIndex, isPow2Cap]

theorem slotIndex_rejects_non_pow2_6 (head i : BitVec 32) :
    slotIndex head i 6 = none := by
  simp [slotIndex, isPow2Cap]

theorem nat_land_pred_zero_imp_pow2 :
    ∀ n : Nat, n ≥ 1 → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k := by
  intro n
  refine Nat.strongRecOn n (fun m ih hge hand => ?_)
  match m with
  | 0 => omega
  | 1 => exact ⟨0, rfl⟩
  | m' + 2 =>
      have hmod : (m' + 2) % 2 = 0 ∨ (m' + 2) % 2 = 1 := by omega
      cases hmod with
      | inl heven =>
          let q := (m' + 2) / 2
          have hm_eq : m' + 2 = 2 * q := by omega
          have hpred : m' + 2 - 1 = 2 * (q - 1) + 1 := by omega
          have hq_ge : q ≥ 1 := by omega
          have hq_lt : q < m' + 2 := by omega
          have hq_and : q &&& (q - 1) = 0 := by
            apply Nat.eq_of_testBit_eq
            intro b
            have hbit := congrArg (fun x => Nat.testBit x (b + 1)) hand
            simp only [Nat.testBit_and, Nat.zero_testBit] at hbit ⊢
            have h1 : Nat.testBit (m' + 2) (b + 1) = Nat.testBit q b := by
              rw [hm_eq, Nat.testBit_succ]
              have hd : (2 * q) / 2 = q := by omega
              rw [hd]
            have h2 : Nat.testBit (m' + 2 - 1) (b + 1) = Nat.testBit (q - 1) b := by
              rw [hpred, Nat.testBit_succ]
              have hd : (2 * (q - 1) + 1) / 2 = q - 1 := by omega
              rw [hd]
            rw [h1, h2] at hbit
            exact hbit
          obtain ⟨k, hk⟩ := ih q hq_lt hq_ge hq_and
          exact ⟨k + 1, by rw [hm_eq, hk, Nat.pow_succ]; omega⟩
      | inr hodd =>
          let q := (m' + 2) / 2
          have hm_eq : m' + 2 = 2 * q + 1 := by omega
          have hq_pos : q ≥ 1 := by omega
          have hpred' : m' + 2 - 1 = 2 * q := by omega
          rw [hpred', hm_eq] at hand
          have htest : (2 * q + 1) &&& (2 * q) = 2 * q := by
            apply Nat.eq_of_testBit_eq
            intro b
            simp only [Nat.testBit_and]
            cases b with
            | zero =>
                have : Nat.testBit (2 * q) 0 = false := by
                  simp [Nat.testBit_eq_decide_div_mod_eq]
                simp [this]
            | succ b' =>
                have h1 : Nat.testBit (2 * q + 1) (b' + 1) = Nat.testBit q b' := by
                  rw [Nat.testBit_succ]
                  have hd : (2 * q + 1) / 2 = q := by omega
                  rw [hd]
                have h2 : Nat.testBit (2 * q) (b' + 1) = Nat.testBit q b' := by
                  rw [Nat.testBit_succ]
                  have hd : (2 * q) / 2 = q := by omega
                  rw [hd]
                rw [h1, h2, Bool.and_self]
          rw [htest] at hand
          omega

theorem pow2_cap_exists_exp (cap : BitVec 32) (hpow : isPow2Cap cap = true) :
    ∃ k : Nat, 1 ≤ k ∧ k < 32 ∧ cap.toNat = 2 ^ k := by
  simp only [isPow2Cap, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpow
  obtain ⟨hge, hand⟩ := hpow
  have hge_nat : cap.toNat ≥ 2 := hge
  have hsub : (cap - 1).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (Nat.le_trans (by decide : 1 ≤ 2) hge_nat)]
    rfl
  have hand_nat : cap.toNat &&& (cap.toNat - 1) = 0 := by
    have := congrArg BitVec.toNat hand
    rw [BitVec.toNat_and, hsub] at this
    exact this
  obtain ⟨k, hk⟩ := nat_land_pred_zero_imp_pow2 cap.toNat (by omega) hand_nat
  have hlt32 : k < 32 := by
    cases Nat.lt_or_ge k 32 with
    | inl hlt => exact hlt
    | inr hge32 =>
        have hpow_ge : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge32
        have hcap_lt : cap.toNat < 2 ^ 32 := cap.isLt
        omega
  have hk_ge1 : 1 ≤ k := by
    cases Nat.eq_zero_or_pos k with
    | inl hk0 => subst hk0; simp at hk; omega
    | inr hpos => exact hpos
  exact ⟨k, hk_ge1, hlt32, hk⟩

theorem pow2_mask_in_bounds (head i cap : BitVec 32) (hpow : isPow2Cap cap = true) :
    slotIndexPow2 head i cap hpow < cap := by
  obtain ⟨k, hk1, _, hcap⟩ := pow2_cap_exists_exp cap hpow
  have hsub : (cap - 1).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · change 1 ≤ cap.toNat; rw [hcap]; exact Nat.one_le_two_pow
  change ((head + i) &&& (cap - 1)).toNat < cap.toNat
  rw [BitVec.toNat_and, hsub]
  have hle : (head + i).toNat &&& (cap.toNat - 1) ≤ cap.toNat - 1 := Nat.and_le_right
  have hpos : cap.toNat ≥ 2 := by
    rw [hcap]
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    exact h1
  omega

theorem slotIndex_wrap_in_bounds (i cap : BitVec 32) (hpow : isPow2Cap cap = true) :
    slotIndexPow2 0xFFFFFFFF i cap hpow < cap :=
  pow2_mask_in_bounds 0xFFFFFFFF i cap hpow

theorem prod_page_size_eq_4096 (head : BitVec 32) :
    prodPageByteSize (mkProdPage head) = ringPageBytes := by
  simp [prodPageByteSize, mkProdPage, ringPageBytes]

theorem cons_page_size_eq_4096 (tail : BitVec 32) (armed : Bool) :
    consPageByteSize (mkConsPage tail armed) = ringPageBytes := by
  simp [consPageByteSize, mkConsPage, ringPageBytes]

theorem prod_head_ro_to_consumer (p : ProdPage) (next : BitVec 32) :
    prodPagePerm .consumer = .ro ∧ writeProdHead .consumer p next = none :=
  ⟨rfl, rfl⟩

theorem cons_tail_ro_to_producer (c : ConsPage) (next : BitVec 32) (armed : Bool) :
    consPagePerm .producer = .ro ∧
    writeConsTail .producer c next = none ∧
    writeConsArmed .producer c armed = none :=
  ⟨rfl, rfl, rfl⟩

theorem prod_write_head_updates (p : ProdPage) (next : BitVec 32) :
    writeProdHead .producer p next = some { p with headProd := next } := rfl

theorem cons_write_armed_updates (c : ConsPage) (armed : Bool) :
    writeConsArmed .consumer c armed = some { c with consArmed := armed } := rfl

structure Desc where
  offset : BitVec 32
  lenBytes : BitVec 32
deriving DecidableEq, Repr

def validateDesc (bufBytes : BitVec 32) (d : Desc) : Bool :=
  decide (d.offset ≤ bufBytes) && decide (d.lenBytes ≤ bufBytes - d.offset)

def readOnceSnapshot (memBefore memAfter : Nat → Desc) (slot : Nat) (torn : Bool) : Option Desc :=
  if torn then
    none
  else if memBefore slot == memAfter slot then
    some (memBefore slot)
  else
    some (memAfter slot)

theorem validateDesc_no_overflow (bufBytes : BitVec 32) (d : Desc)
    (hvalid : validateDesc bufBytes d = true) :
    d.offset.toNat + d.lenBytes.toNat ≤ bufBytes.toNat := by
  simp only [validateDesc, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hoff, hlen⟩ := hvalid
  have hoff_nat : d.offset.toNat ≤ bufBytes.toNat := hoff
  have hsub_nat : (bufBytes - d.offset).toNat = bufBytes.toNat - d.offset.toNat :=
    BitVec.toNat_sub_of_le hoff_nat
  have hlen_nat : d.lenBytes.toNat ≤ (bufBytes - d.offset).toNat := hlen
  rw [hsub_nat] at hlen_nat
  omega

theorem readOnce_snapshot_atomic_valid
    (bufBytes : BitVec 32) (memBefore memAfter : Nat → Desc) (slot : Nat) (d : Desc)
    (hsnap : readOnceSnapshot memBefore memAfter slot false = some d)
    (hvalid : validateDesc bufBytes d = true) :
    (d = memBefore slot ∨ d = memAfter slot) ∧
    d.offset.toNat + d.lenBytes.toNat ≤ bufBytes.toNat := by
  unfold readOnceSnapshot at hsnap
  simp only [Bool.false_eq_true, ite_false] at hsnap
  split at hsnap
  · cases hsnap; exact ⟨Or.inl rfl, validateDesc_no_overflow bufBytes _ hvalid⟩
  · cases hsnap; exact ⟨Or.inr rfl, validateDesc_no_overflow bufBytes _ hvalid⟩

theorem readOnce_snapshot_rejects_torn
    (memBefore memAfter : Nat → Desc) (slot : Nat) :
    readOnceSnapshot memBefore memAfter slot true = none := rfl

structure SbSyncState where
  memHead : Bool
  memArmed : Bool
  sbProdHead : Option Bool
  sbConsArmed : Option Bool
  prodWroteHead : Bool
  prodFenced : Bool
  prodReadArmed : Bool
  prodSawArmed : Bool
  notified : Bool
  consWroteArmed : Bool
  consFenced : Bool
  consRechecked : Bool
  consSawHead : Bool
  sleeping : Bool
  useProdFence : Bool
  useConsFence : Bool
deriving DecidableEq, Repr

def initSbSync (useProdFence useConsFence : Bool) : SbSyncState :=
  {
    memHead := false
    memArmed := false
    sbProdHead := none
    sbConsArmed := none
    prodWroteHead := false
    prodFenced := false
    prodReadArmed := false
    prodSawArmed := false
    notified := false
    consWroteArmed := false
    consFenced := false
    consRechecked := false
    consSawHead := false
    sleeping := false
    useProdFence := useProdFence
    useConsFence := useConsFence
  }

inductive SbAction where
  | prodWriteHead
  | prodDrainSb
  | prodDmbIsh
  | prodReadArmed
  | consArm
  | consDrainSb
  | consDmbIsh
  | consRecheck
  | consSleep
  | cycleReset
deriving DecidableEq, Repr

def stepSb (s : SbSyncState) : SbAction → SbSyncState
  | .prodWriteHead =>
      if !s.prodWroteHead then
        { s with sbProdHead := some true, prodWroteHead := true }
      else s
  | .prodDrainSb =>
      match s.sbProdHead with
      | some v => { s with memHead := v, sbProdHead := none }
      | none => s
  | .prodDmbIsh =>
      if s.useProdFence && s.prodWroteHead then
        match s.sbProdHead with
        | some v => { s with memHead := v, sbProdHead := none, prodFenced := true }
        | none => { s with prodFenced := true }
      else s
  | .prodReadArmed =>
      if s.prodWroteHead && !s.prodReadArmed && (!s.useProdFence || s.prodFenced) then
        { s with
          prodReadArmed := true
          prodSawArmed := s.memArmed
          notified := s.notified || s.memArmed }
      else s
  | .consArm =>
      if !s.consWroteArmed then
        { s with sbConsArmed := some true, consWroteArmed := true }
      else s
  | .consDrainSb =>
      match s.sbConsArmed with
      | some v => { s with memArmed := v, sbConsArmed := none }
      | none => s
  | .consDmbIsh =>
      if s.useConsFence && s.consWroteArmed then
        match s.sbConsArmed with
        | some v => { s with memArmed := v, sbConsArmed := none, consFenced := true }
        | none => { s with consFenced := true }
      else s
  | .consRecheck =>
      if s.consWroteArmed && !s.consRechecked && (!s.useConsFence || s.consFenced) then
        { s with consRechecked := true, consSawHead := s.memHead }
      else s
  | .consSleep =>
      if s.consWroteArmed && s.consRechecked && !s.consSawHead then
        { s with sleeping := true }
      else s
  | .cycleReset =>
      if !s.sleeping || s.notified then
        initSbSync s.useProdFence s.useConsFence
      else s

def runSb : List SbAction → SbSyncState → SbSyncState
  | [], s => s
  | a :: rest, s => runSb rest (stepSb s a)

theorem witness_sb_without_fences_allows_lost_wakeup :
    let tr : List SbAction := [.prodWriteHead, .consArm, .prodReadArmed, .consRecheck, .consSleep]
    let sf := runSb tr (initSbSync false false)
    sf.prodWroteHead = true ∧
    sf.prodReadArmed = true ∧
    sf.prodSawArmed = false ∧
    sf.consRechecked = true ∧
    sf.consSawHead = false ∧
    sf.notified = false ∧
    sf.sleeping = true := by
  decide

theorem witness_sb_one_sided_fence_allows_lost_wakeup :
    let tr : List SbAction := [.consArm, .consRecheck, .prodWriteHead, .prodDmbIsh, .prodReadArmed, .consSleep]
    let sf := runSb tr (initSbSync true false)
    sf.prodWroteHead = true ∧ sf.notified = false ∧ sf.sleeping = true := by
  decide

theorem witness_sb_multi_cycle_disarm_rearm_safe :
    let tr : List SbAction := [
      .prodWriteHead, .prodDmbIsh, .consArm, .consDmbIsh, .consRecheck, .prodReadArmed, .consSleep,
      .cycleReset,
      .consArm, .consDmbIsh, .prodWriteHead, .prodDmbIsh, .consRecheck, .prodReadArmed, .consSleep
    ]
    let sf := runSb tr (initSbSync true true)
    ¬(sf.prodReadArmed = true ∧ sf.notified = false ∧ sf.sleeping = true) := by
  decide

def sbFencedInv (s : SbSyncState) : Prop :=
  s.useProdFence = true ∧
  s.useConsFence = true ∧
  (s.prodFenced = true → s.prodWroteHead = true ∧ s.sbProdHead = none ∧ s.memHead = true) ∧
  (s.consFenced = true → s.consWroteArmed = true ∧ s.sbConsArmed = none ∧ s.memArmed = true) ∧
  (s.prodWroteHead = true → s.sbProdHead = some true ∨ s.memHead = true) ∧
  (s.consWroteArmed = true → s.sbConsArmed = some true ∨ s.memArmed = true) ∧
  (s.prodReadArmed = true → s.prodFenced = true) ∧
  (s.consRechecked = true → s.consFenced = true) ∧
  (s.prodReadArmed = true → s.consRechecked = true → s.consSawHead = true ∨ s.notified = true) ∧
  (s.sleeping = true → s.consWroteArmed = true ∧ s.consRechecked = true ∧ s.consSawHead = false) ∧
  (s.sbProdHead = some false → False) ∧
  (s.sbConsArmed = some false → False)

theorem initSbSync_fencedInv : sbFencedInv (initSbSync true true) := by
  simp [sbFencedInv, initSbSync]

theorem stepSb_preserves_fencedInv (s : SbSyncState) (a : SbAction)
    (h : sbFencedInv s) : sbFencedInv (stepSb s a) := by
  obtain ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩ := h
  cases a with
  | prodWriteHead =>
      simp only [stepSb]
      split
      · rename_i hc
        simp only [Bool.not_eq_true'] at hc
        refine ⟨hup, huc, ?_, hcf, fun _ => Or.inl rfl, hcw, ?_, hcr, hno, hsl, (fun hb => nomatch hb), hscf⟩
        · intro hf; exact absurd (hpf hf).1 (by simp [hc])
        · intro hpr'; exact absurd (hpf (hpr hpr')).1 (by simp [hc])
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
  | prodDrainSb =>
      simp only [stepSb]
      cases hs : s.sbProdHead with
      | none => exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
      | some v =>
          cases v with
          | false => exact False.elim (hspf hs)
          | true =>
              refine ⟨hup, huc, ?_, hcf, fun _ => Or.inr rfl, hcw, hpr, hcr, hno, hsl,
                (fun hb => nomatch hb), hscf⟩
              intro hf; exact ⟨(hpf hf).1, rfl, rfl⟩
  | prodDmbIsh =>
      simp only [stepSb, hup, Bool.true_and]
      split
      · rename_i hw
        cases hs : s.sbProdHead with
        | none =>
            have hm : s.memHead = true := by
              rcases hpw hw with hsb | hmem
              · rw [hs] at hsb; cases hsb
              · exact hmem
            refine ⟨rfl, huc, fun _ => ⟨hw, rfl, hm⟩, hcf, (fun _ => Or.inr hm), hcw, fun _ => rfl, hcr, hno, hsl,
              (fun hb => nomatch hb), hscf⟩
        | some v =>
            cases v with
            | false => exact False.elim (hspf hs)
            | true =>
                exact ⟨rfl, huc, fun _ => ⟨hw, rfl, rfl⟩, hcf, fun _ => Or.inr rfl, hcw,
                  fun _ => rfl, hcr, hno, hsl, (fun hb => nomatch hb), hscf⟩
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
  | prodReadArmed =>
      simp only [stepSb, hup, Bool.not_true, Bool.false_or]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨hw, _⟩, hf⟩ := hc
        refine ⟨rfl, huc, hpf, hcf, hpw, hcw, fun _ => hf, hcr, ?_, hsl, hspf, hscf⟩
        intro _ hcr'
        right
        simp [(hcf (hcr hcr')).2.2]
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
  | consArm =>
      simp only [stepSb]
      split
      · rename_i hc
        simp only [Bool.not_eq_true'] at hc
        refine ⟨hup, huc, hpf, ?_, hpw, fun _ => Or.inl rfl, hpr, ?_, hno, ?_, hspf, (fun hb => nomatch hb)⟩
        · intro hf; exact absurd (hcf hf).1 (by simp [hc])
        · intro hcr'; exact absurd (hcf (hcr hcr')).1 (by simp [hc])
        · intro hsl'; exact absurd (hsl hsl').1 (by simp [hc])
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
  | consDrainSb =>
      simp only [stepSb]
      cases hs : s.sbConsArmed with
      | none => exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
      | some v =>
          cases v with
          | false => exact False.elim (hscf hs)
          | true =>
              refine ⟨hup, huc, hpf, ?_, hpw, fun _ => Or.inr rfl, hpr, hcr, hno, hsl,
                hspf, (fun hb => nomatch hb)⟩
              intro hf; exact ⟨(hcf hf).1, rfl, rfl⟩
  | consDmbIsh =>
      simp only [stepSb, huc, Bool.true_and]
      split
      · rename_i hw
        cases hs : s.sbConsArmed with
        | none =>
            have hm : s.memArmed = true := by
              rcases hcw hw with hsb | hmem
              · rw [hs] at hsb; cases hsb
              · exact hmem
            refine ⟨hup, rfl, hpf, fun _ => ⟨hw, rfl, hm⟩, hpw, (fun _ => Or.inr hm), hpr, fun _ => rfl, hno, hsl,
              hspf, (fun hb => nomatch hb)⟩
        | some v =>
            cases v with
            | false => exact False.elim (hscf hs)
            | true =>
                exact ⟨hup, rfl, hpf, fun _ => ⟨hw, rfl, rfl⟩, hpw, fun _ => Or.inr rfl,
                  hpr, fun _ => rfl, hno, hsl, hspf, (fun hb => nomatch hb)⟩
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
  | consRecheck =>
      simp only [stepSb, huc, Bool.not_true, Bool.false_or]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨hw, hnr⟩, hf⟩ := hc
        refine ⟨hup, rfl, hpf, hcf, hpw, hcw, hpr, fun _ => hf, ?_, ?_, hspf, hscf⟩
        · intro hpr' _
          left
          exact (hpf (hpr hpr')).2.2
        · intro hsl'
          exact absurd (hsl hsl').2.1 (by simp [hnr])
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
  | consSleep =>
      simp only [stepSb]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨hw, hcr'⟩, hcs⟩ := hc
        exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, fun _ => ⟨hw, hcr', hcs⟩, hspf, hscf⟩
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩
  | cycleReset =>
      simp only [stepSb]
      split
      · simp [sbFencedInv, initSbSync, hup, huc]
      · exact ⟨hup, huc, hpf, hcf, hpw, hcw, hpr, hcr, hno, hsl, hspf, hscf⟩

theorem runSb_preserves_fencedInv (tr : List SbAction) (s : SbSyncState)
    (h : sbFencedInv s) : sbFencedInv (runSb tr s) := by
  induction tr generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (stepSb s a) (stepSb_preserves_fencedInv s a h)

theorem sb_with_both_dmb_ish_no_lost_wakeup (tr : List SbAction) :
    let sf := runSb tr (initSbSync true true)
    ¬(sf.prodReadArmed = true ∧ sf.notified = false ∧ sf.sleeping = true) := by
  dsimp only
  intro ⟨hpr, hnn, hsl⟩
  have hinv := runSb_preserves_fencedInv tr (initSbSync true true) initSbSync_fencedInv
  obtain ⟨_, _, _, _, _, _, _, _, hno, hslInv, _, _⟩ := hinv
  have hcr := (hslInv hsl).2.1
  have hcs := (hslInv hsl).2.2
  rcases hno hpr hcr with htrue | hnotif
  · rw [hcs] at htrue; cases htrue
  · rw [hnn] at hnotif; cases hnotif

structure FutexKey where
  backingObjId : Nat
  objGen : Nat
  byteOffset : BitVec 64
deriving DecidableEq, Repr

structure FutexMapping where
  objId : Nat
  objGen : Nat
  baseOffset : BitVec 64
deriving DecidableEq, Repr

def resolveFutexKey (vspace : Nat → Option FutexMapping) (va : Nat) (relOff : BitVec 64) :
    Option FutexKey :=
  match vspace va with
  | none => none
  | some m =>
      let off := m.baseOffset + relOff
      if (off &&& 3) == 0 then
        some { backingObjId := m.objId, objGen := m.objGen, byteOffset := off }
      else
        none

theorem resolveFutexKey_rejects_unaligned
    (vspace : Nat → Option FutexMapping) (va : Nat) (m : FutexMapping) (relOff : BitVec 64)
    (hm : vspace va = some m)
    (hunalign : ((m.baseOffset + relOff) &&& 3) ≠ 0) :
    resolveFutexKey vspace va relOff = none := by
  unfold resolveFutexKey
  rw [hm]
  dsimp only
  have hf : (((m.baseOffset + relOff) &&& 3) == 0) = false := beq_eq_false_iff_ne.mpr hunalign
  rw [hf]
  rfl

theorem futex_shared_mapping_matches_distinct_vas
    (vspace : Nat → Option FutexMapping) (va1 va2 : Nat) (m : FutexMapping) (relOff : BitVec 64)
    (h1 : vspace va1 = some m) (h2 : vspace va2 = some m) :
    resolveFutexKey vspace va1 relOff = resolveFutexKey vspace va2 relOff := by
  simp [resolveFutexKey, h1, h2]

theorem futex_reused_obj_different_gen_no_collide
    (o g1 g2 : Nat) (off : BitVec 64) (hne : g1 ≠ g2) :
    (⟨o, g1, off⟩ : FutexKey) ≠ ⟨o, g2, off⟩ := by
  intro heq
  exact hne (congrArg FutexKey.objGen heq)

def userSpsrSafeMask : BitVec 64 := 0xF0000000
def userSpsrHardeningMask : BitVec 64 := 0xF1001000

def sanitizeUserSpsr (spsr : BitVec 64) : BitVec 64 :=
  spsr &&& userSpsrSafeMask

def sanitizeUserSpsrPreserveHardening (spsr : BitVec 64) : BitVec 64 :=
  spsr &&& userSpsrHardeningMask

def spsrModeField (spsr : BitVec 64) : BitVec 64 := spsr &&& 0x1F
def spsrAarch32Bit (spsr : BitVec 64) : Bool := (spsr &&& (1 <<< 4)) != 0
def spsrElField (spsr : BitVec 64) : BitVec 64 := spsr &&& 0xC
def spsrSpSelBit (spsr : BitVec 64) : Bool := (spsr &&& 1) != 0
def spsrDaifField (spsr : BitVec 64) : BitVec 64 := spsr &&& 0x3C0
def spsrBtypeField (spsr : BitVec 64) : BitVec 64 := spsr &&& 0xC00
def spsrIlBit (spsr : BitVec 64) : Bool := (spsr &&& (1 <<< 20)) != 0
def spsrSsBit (spsr : BitVec 64) : Bool := (spsr &&& (1 <<< 21)) != 0
def spsrPanBit (spsr : BitVec 64) : Bool := (spsr &&& (1 <<< 22)) != 0
def spsrUaoBit (spsr : BitVec 64) : Bool := (spsr &&& (1 <<< 23)) != 0
def spsrTcoBit (spsr : BitVec 64) : Bool := (spsr &&& (1 <<< 25)) != 0
def spsrUpper32Field (spsr : BitVec 64) : BitVec 64 := spsr &&& 0xFFFFFFFF00000000
def spsrNzcvField (spsr : BitVec 64) : BitVec 64 := spsr &&& 0xF0000000

def spsrHasPrivilegedTamper (spsr : BitVec 64) : Bool :=
  (spsr &&& (~~~userSpsrHardeningMask)) != 0

theorem sanitize_spsr_yields_el0t (spsr : BitVec 64) :
    spsrModeField (sanitizeUserSpsr spsr) = 0 := by
  simp only [spsrModeField, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& 0x1F = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_aarch32_m4 (spsr : BitVec 64) :
    spsrAarch32Bit (sanitizeUserSpsr spsr) = false := by
  simp only [spsrAarch32Bit, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& (1 <<< 4) = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_el (spsr : BitVec 64) :
    spsrElField (sanitizeUserSpsr spsr) = 0 := by
  simp only [spsrElField, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& 0xC = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_sp_sel (spsr : BitVec 64) :
    spsrSpSelBit (sanitizeUserSpsr spsr) = false := by
  simp only [spsrSpSelBit, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& 1 = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_il (spsr : BitVec 64) :
    spsrIlBit (sanitizeUserSpsr spsr) = false := by
  simp only [spsrIlBit, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& (1 <<< 20) = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_ss (spsr : BitVec 64) :
    spsrSsBit (sanitizeUserSpsr spsr) = false := by
  simp only [spsrSsBit, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& (1 <<< 21) = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_unmasks_daif (spsr : BitVec 64) :
    spsrDaifField (sanitizeUserSpsr spsr) = 0 := by
  simp only [spsrDaifField, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& 0x3C0 = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_btype (spsr : BitVec 64) :
    spsrBtypeField (sanitizeUserSpsr spsr) = 0 := by
  simp only [spsrBtypeField, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& 0xC00 = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_pan (spsr : BitVec 64) :
    spsrPanBit (sanitizeUserSpsr spsr) = false := by
  simp only [spsrPanBit, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& (1 <<< 22) = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_uao (spsr : BitVec 64) :
    spsrUaoBit (sanitizeUserSpsr spsr) = false := by
  simp only [spsrUaoBit, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& (1 <<< 23) = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_tco (spsr : BitVec 64) :
    spsrTcoBit (sanitizeUserSpsr spsr) = false := by
  simp only [spsrTcoBit, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& (1 <<< 25) = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_clears_upper32 (spsr : BitVec 64) :
    spsrUpper32Field (sanitizeUserSpsr spsr) = 0 := by
  simp only [spsrUpper32Field, sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& 0xFFFFFFFF00000000 = 0 := by decide
  rw [hm]; simp

theorem sanitize_spsr_preserves_nzcv (spsr : BitVec 64) :
    spsrNzcvField (sanitizeUserSpsr spsr) = spsrNzcvField spsr := by
  simp only [spsrNzcvField, sanitizeUserSpsr, userSpsrSafeMask, BitVec.and_assoc]
  have hm : (0xF0000000 : BitVec 64) &&& 0xF0000000 = 0xF0000000 := by decide
  rw [hm]

theorem sanitize_spsr_idempotent (spsr : BitVec 64) :
    sanitizeUserSpsr (sanitizeUserSpsr spsr) = sanitizeUserSpsr spsr := by
  simp only [sanitizeUserSpsr, BitVec.and_assoc]
  have hm : userSpsrSafeMask &&& userSpsrSafeMask = userSpsrSafeMask := by decide
  rw [hm]

theorem sanitize_hardening_still_el0t_and_clean (spsr : BitVec 64) :
    spsrModeField (sanitizeUserSpsrPreserveHardening spsr) = 0 ∧
    spsrDaifField (sanitizeUserSpsrPreserveHardening spsr) = 0 ∧
    spsrIlBit (sanitizeUserSpsrPreserveHardening spsr) = false ∧
    spsrPanBit (sanitizeUserSpsrPreserveHardening spsr) = false ∧
    spsrUpper32Field (sanitizeUserSpsrPreserveHardening spsr) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [spsrModeField, sanitizeUserSpsrPreserveHardening, BitVec.and_assoc]
    have hm : userSpsrHardeningMask &&& 0x1F = 0 := by decide
    rw [hm]; simp
  · simp only [spsrDaifField, sanitizeUserSpsrPreserveHardening, BitVec.and_assoc]
    have hm : userSpsrHardeningMask &&& 0x3C0 = 0 := by decide
    rw [hm]; simp
  · simp only [spsrIlBit, sanitizeUserSpsrPreserveHardening, BitVec.and_assoc]
    have hm : userSpsrHardeningMask &&& (1 <<< 20) = 0 := by decide
    rw [hm]; simp
  · simp only [spsrPanBit, sanitizeUserSpsrPreserveHardening, BitVec.and_assoc]
    have hm : userSpsrHardeningMask &&& (1 <<< 22) = 0 := by decide
    rw [hm]; simp
  · simp only [spsrUpper32Field, sanitizeUserSpsrPreserveHardening, BitVec.and_assoc]
    have hm : userSpsrHardeningMask &&& 0xFFFFFFFF00000000 = 0 := by decide
    rw [hm]; simp

structure ElfLayout where
  textStart : BitVec 64
  textEnd : BitVec 64
  stateAddr : BitVec 64
  stateEnd : BitVec 64
  vdsoBase : BitVec 64
  vdsoEnd : BitVec 64
deriving DecidableEq, Repr

def validElfLayout (l : ElfLayout) : Bool :=
  decide (l.textStart < l.textEnd) &&
  decide (l.textEnd < l.stateAddr) &&
  decide (l.stateAddr < l.stateEnd) &&
  decide (l.stateEnd < l.vdsoBase) &&
  decide (l.vdsoBase < l.vdsoEnd)

def codeSiteLookup (l : ElfLayout) (pc : BitVec 64) : Option (BitVec 64) :=
  if pc ≥ l.stateAddr then
    none
  else if l.textStart ≤ pc && pc < l.textEnd then
    some pc
  else
    none

theorem code_site_state_addr_returns_none (l : ElfLayout) (pc : BitVec 64)
    (hge : pc ≥ l.stateAddr) :
    codeSiteLookup l pc = none := by
  simp [codeSiteLookup, hge]

theorem code_site_vdso_never_maps_text (l : ElfLayout) (pc : BitVec 64)
    (hlayout : validElfLayout l = true)
    (hvdso : l.vdsoBase ≤ pc) :
    codeSiteLookup l pc = none := by
  simp only [validElfLayout, Bool.and_eq_true, decide_eq_true_eq] at hlayout
  obtain ⟨⟨⟨⟨_, _⟩, hst_end⟩, hend_vdso⟩, _⟩ := hlayout
  have hge : pc ≥ l.stateAddr := by
    change l.stateAddr.toNat ≤ pc.toNat
    have h1 : l.stateAddr.toNat < l.stateEnd.toNat := hst_end
    have h2 : l.stateEnd.toNat < l.vdsoBase.toNat := hend_vdso
    have h3 : l.vdsoBase.toNat ≤ pc.toNat := hvdso
    omega
  exact code_site_state_addr_returns_none l pc hge

theorem code_site_text_maps_self (l : ElfLayout) (pc : BitVec 64)
    (hlayout : validElfLayout l = true)
    (hlo : l.textStart ≤ pc)
    (hhi : pc < l.textEnd) :
    codeSiteLookup l pc = some pc := by
  simp only [validElfLayout, Bool.and_eq_true, decide_eq_true_eq] at hlayout
  obtain ⟨⟨⟨⟨_, htext_st⟩, _⟩, _⟩, _⟩ := hlayout
  have hnotge : ¬(pc ≥ l.stateAddr) := by
    change ¬(l.stateAddr.toNat ≤ pc.toNat)
    have h1 : pc.toNat < l.textEnd.toNat := hhi
    have h2 : l.textEnd.toNat < l.stateAddr.toNat := htext_st
    omega
  have hlo' : decide (l.textStart ≤ pc) = true := by simp [hlo]
  have hhi' : decide (pc < l.textEnd) = true := by simp [hhi]
  simp [codeSiteLookup, hnotge, hlo', hhi']

theorem code_site_text_disjoint_vdso (l : ElfLayout) (pcText pcVdso : BitVec 64)
    (hlayout : validElfLayout l = true)
    (hhi : pcText < l.textEnd)
    (hvdso : l.vdsoBase ≤ pcVdso) :
    pcText ≠ pcVdso := by
  simp only [validElfLayout, Bool.and_eq_true, decide_eq_true_eq] at hlayout
  obtain ⟨⟨⟨⟨_, htext_st⟩, hst_end⟩, hend_vdso⟩, _⟩ := hlayout
  intro heq
  subst heq
  have h1 : pcText.toNat < l.textEnd.toNat := hhi
  have h2 : l.textEnd.toNat < l.stateAddr.toNat := htext_st
  have h3 : l.stateAddr.toNat < l.stateEnd.toNat := hst_end
  have h4 : l.stateEnd.toNat < l.vdsoBase.toNat := hend_vdso
  have h5 : l.vdsoBase.toNat ≤ pcText.toNat := hvdso
  omega

inductive PageKind where
  | dmaPoolRegistered
  | anonODirect
  | ordinaryAnon
deriving DecidableEq, Repr

inductive ForkAction where
  | madvDontFork
  | bounceOrEagerCopy
  | standardCow
deriving DecidableEq, Repr

def forkDmaPolicy : PageKind → ForkAction
  | .dmaPoolRegistered => .madvDontFork
  | .anonODirect => .bounceOrEagerCopy
  | .ordinaryAnon => .standardCow

structure ForkPageResult where
  childPa : Option Nat
  childData : Option Nat
  childCowRo : Bool
deriving DecidableEq, Repr

def forkPage (k : PageKind) (parentPa freshPa parentData : Nat) : ForkPageResult :=
  match forkDmaPolicy k with
  | .madvDontFork => { childPa := none, childData := none, childCowRo := false }
  | .bounceOrEagerCopy => { childPa := some freshPa, childData := some parentData, childCowRo := false }
  | .standardCow => { childPa := some parentPa, childData := some parentData, childCowRo := true }

theorem fork_dma_pool_unmaps_child (parentPa freshPa parentData : Nat) :
    forkPage .dmaPoolRegistered parentPa freshPa parentData =
      { childPa := none, childData := none, childCowRo := false } := rfl

theorem fork_anon_odirect_isolates_frame_and_preserves_data
    (parentPa freshPa parentData : Nat) (hfresh : freshPa ≠ parentPa) :
    let res := forkPage .anonODirect parentPa freshPa parentData
    res.childPa = some freshPa ∧
    res.childPa ≠ some parentPa ∧
    res.childData = some parentData := by
  simp [forkPage, forkDmaPolicy, hfresh]

theorem fork_ordinary_anon_uses_cow (parentPa freshPa parentData : Nat) :
    let res := forkPage .ordinaryAnon parentPa freshPa parentData
    res.childPa = some parentPa ∧ res.childCowRo = true ∧ res.childData = some parentData := by
  simp [forkPage, forkDmaPolicy]

theorem fork_only_dma_pools_use_dontfork (k : PageKind)
    (h : forkDmaPolicy k = .madvDontFork) :
    k = .dmaPoolRegistered := by
  cases k <;> simp [forkDmaPolicy] at h ⊢

inductive LinuxSyscall where
  | memfdCreate
  | other
deriving DecidableEq, Repr

def syscallNrDispatch (nr : Nat) : LinuxSyscall :=
  match nr with
  | 279 => .memfdCreate
  | _ => .other

theorem tier0_memfd_create_dispatch :
    syscallNrDispatch 279 = .memfdCreate ∧ syscallNrDispatch 280 = .other := by
  decide

theorem witness_futex_no_collision :
    let vs : Nat → Option FutexMapping := fun v =>
      if v == 0x1000 || v == 0x2000 then some { objId := 10, objGen := 1, baseOffset := 0x40 }
      else none
    resolveFutexKey vs 0x1000 0 = resolveFutexKey vs 0x2000 0 ∧
    resolveFutexKey vs 0x1000 1 = none ∧
    (⟨10, 1, 0x40⟩ : FutexKey) ≠ ⟨10, 2, 0x40⟩ := by
  decide

theorem witness_sanitize_spsr_strips_aarch32_el2_ss_upper32 :
    let raw : BitVec 64 := 0xDEADBEEF_A1701FD9
    let clean := sanitizeUserSpsr raw
    spsrModeField clean = 0 ∧
    spsrAarch32Bit clean = false ∧
    spsrElField clean = 0 ∧
    spsrSpSelBit clean = false ∧
    spsrIlBit clean = false ∧
    spsrSsBit clean = false ∧
    spsrDaifField clean = 0 ∧
    spsrBtypeField clean = 0 ∧
    spsrPanBit clean = false ∧
    spsrUaoBit clean = false ∧
    spsrTcoBit clean = false ∧
    spsrUpper32Field clean = 0 ∧
    spsrNzcvField clean = 0xA0000000 ∧
    spsrHasPrivilegedTamper raw = true := by
  decide

theorem witness_code_site_disjoint :
    let l : ElfLayout := {
      textStart := 0x00400000
      textEnd := 0x00480000
      stateAddr := 0x00500000
      stateEnd := 0x00501000
      vdsoBase := 0xFFFF800000000000
      vdsoEnd := 0xFFFF800000002000
    }
    validElfLayout l = true ∧
    codeSiteLookup l 0x00401000 = some 0x00401000 ∧
    codeSiteLookup l 0x00500000 = none ∧
    codeSiteLookup l 0xFFFF800000000080 = none := by
  decide

theorem witness_fork_isolation_concrete :
    (forkPage .dmaPoolRegistered 10 20 42).childPa = none ∧
    (forkPage .anonODirect 10 20 42).childPa = some 20 ∧
    (forkPage .anonODirect 10 20 42).childData = some 42 ∧
    (forkPage .ordinaryAnon 10 20 42).childPa = some 10 ∧
    (forkPage .ordinaryAnon 10 20 42).childCowRo = true := by
  decide

inductive SmmuCfgErr where
  | ackTimeout
  | atcOrderViolation
  | reclaimUnsafe
deriving DecidableEq, Repr

structure SmmuV3QueueState where
  strtabPa : BitVec 64
  strtabLog2Size : BitVec 32
  cmdqPa : BitVec 64
  eventqPa : BitVec 64
  cmdqLog2Size : BitVec 64
  strtabBaseReg : BitVec 64
  cmdqBaseReg : BitVec 64
  nextEpoch : BitVec 64
  cfgiEpoch : BitVec 64
  tlbiEpoch : BitVec 64
  atcInvEpoch : BitVec 64
  syncEpoch : BitVec 64
  gerrorPending : Bool
  streamCfgi : BitVec 32 → BitVec 64
  vmidTlbi : BitVec 16 → BitVec 64
  streamAtc : BitVec 32 → BitVec 64

def smmuConfigureTablesPhys (st : SmmuV3QueueState) (strtabPa : BitVec 64)
    (strtabLog2 : BitVec 32) (cmdqPa eventqPa : BitVec 64) :
    Except SmmuCfgErr SmmuV3QueueState :=
  if strtabPa == 0#64 || (strtabPa &&& 63#64) != 0#64 || strtabLog2 > 32#32 then
    .error .ackTimeout
  else if cmdqPa == 0#64 || (cmdqPa &&& 31#64) != 0#64 ||
          eventqPa == 0#64 || (eventqPa &&& 31#64) != 0#64 then
    .error .ackTimeout
  else
    .ok {
      st with
      strtabPa := strtabPa
      strtabLog2Size := strtabLog2
      cmdqPa := cmdqPa
      eventqPa := eventqPa
      strtabBaseReg := strtabPa &&& 0x000f_ffff_ffff_ffc0#64
      cmdqBaseReg := (cmdqPa &&& 0x000f_ffff_ffff_ffe0#64) ||| st.cmdqLog2Size
    }

def smmuIssueCfgiSte (st : SmmuV3QueueState) (sid : BitVec 32) : SmmuV3QueueState :=
  let ep := st.nextEpoch
  { st with
    nextEpoch := st.nextEpoch + 1#64
    cfgiEpoch := ep
    streamCfgi := fun s => if s == sid then ep else st.streamCfgi s }

def smmuIssueTlbiVmid (st : SmmuV3QueueState) (vmid : BitVec 16) : SmmuV3QueueState :=
  let ep := st.nextEpoch
  { st with
    nextEpoch := st.nextEpoch + 1#64
    tlbiEpoch := ep
    vmidTlbi := fun v => if v == vmid then ep else st.vmidTlbi v }

def smmuIssueAtcInv (st : SmmuV3QueueState) (sid : BitVec 32) (sizeLog2 : BitVec 8) :
    Except SmmuCfgErr SmmuV3QueueState :=
  if sizeLog2 > 52#8 then .error .atcOrderViolation
  else
    let sCfgi := st.streamCfgi sid
    if sCfgi == 0#64 || st.syncEpoch ≤ sCfgi then .error .atcOrderViolation
    else
      let ep := st.nextEpoch
      .ok {
        st with
        nextEpoch := st.nextEpoch + 1#64
        atcInvEpoch := ep
        streamAtc := fun s => if s == sid then ep else st.streamAtc s
      }

def smmuIssueCmdSync (st : SmmuV3QueueState) (requireAts : Bool) :
    Except SmmuCfgErr SmmuV3QueueState :=
  if requireAts && st.atcInvEpoch ≤ st.cfgiEpoch then .error .atcOrderViolation
  else
    let ep := st.nextEpoch
    .ok { st with nextEpoch := st.nextEpoch + 1#64, syncEpoch := ep }

def smmuDmaReclaimSafeForStream (st : SmmuV3QueueState) (sid : BitVec 32)
    (vmid : BitVec 16) (grantEpoch : BitVec 64) (hasAts : Bool) : Bool :=
  if grantEpoch == 0#64 || st.gerrorPending then false
  else
    let sCfgi := st.streamCfgi sid
    let vTlbi := st.vmidTlbi vmid
    let sAtc := st.streamAtc sid
    if sCfgi < grantEpoch || vTlbi < grantEpoch then false
    else if hasAts && (sAtc ≤ sCfgi || sAtc < grantEpoch) then false
    else
      let reqMax := if sCfgi > vTlbi then sCfgi else vTlbi
      let finalMax := if hasAts && sAtc > reqMax then sAtc else reqMax
      st.syncEpoch > finalMax

inductive NvmeTierCErr where
  | adminRegMappingForbidden
  | invalidDoorbellStride
  | doorbellOutOfBounds
  | bufferUnaligned
  | bufferOverlap
  | reclaimUnsafe
  | invalidQueueDepth
deriving DecidableEq, Repr

def nvmeStdDbStride : Nat := 4
def nvmePageSize : Nat := 4096

def checkedDbQidOffset (qid : BitVec 16) (strideBytes windowSpan : Nat) :
    Except NvmeTierCErr Nat :=
  if qid == 0#16 then .error .adminRegMappingForbidden
  else if strideBytes < nvmeStdDbStride || strideBytes ≥ nvmePageSize ||
          (strideBytes &&& (strideBytes - 1)) ≠ 0 then
    .error .invalidDoorbellStride
  else
    let idx := qid.toNat * 2
    let relOff := idx * strideBytes
    if relOff > windowSpan || windowSpan - relOff < strideBytes + 4 then
      .error .doorbellOutOfBounds
    else
      .ok relOff

def setupUserSqCqChecked (qid : BitVec 16) (strideBytes windowSpan : Nat)
    (sqSlot cqSlot : Nat) (sqEpoch cqEpoch : BitVec 64)
    (sqIova cqIova sqLen cqLen : BitVec 64) : Except NvmeTierCErr Unit :=
  match checkedDbQidOffset qid strideBytes windowSpan with
  | .error e => .error e
  | .ok _ =>
    if sqEpoch == 0#64 || cqEpoch == 0#64 then .error .reclaimUnsafe
    else if (sqIova &&& 0xFFF#64) != 0#64 || (cqIova &&& 0xFFF#64) != 0#64 then .error .bufferUnaligned
    else if sqSlot == cqSlot then .error .bufferOverlap
    else if sqLen > 0#64 && cqLen > 0#64 &&
            sqIova ≤ cqIova + (cqLen - 1#64) &&
            cqIova ≤ sqIova + (sqLen - 1#64) then
      .error .bufferOverlap
    else .ok ()

structure NvmeCqPollState where
  qdepth : Nat
  cqHead : Nat
  sqHead : Nat
  cqPhase : BitVec 16
deriving DecidableEq, Repr

def nvmePollCqAdvance (st : NvmeCqPollState) (statusPhase : BitVec 16) (newSqHead : Nat) :
    Except NvmeTierCErr (Option NvmeCqPollState) :=
  if (statusPhase &&& 1#16) != st.cqPhase then .ok none
  else if newSqHead ≥ st.qdepth then .error .invalidQueueDepth
  else
    let nextCqHead := st.cqHead + 1
    if nextCqHead ≥ st.qdepth then
      .ok (some { st with sqHead := newSqHead, cqHead := 0, cqPhase := st.cqPhase ^^^ 1#16 })
    else
      .ok (some { st with sqHead := newSqHead, cqHead := nextCqHead })

theorem smmuConfigureTablesPhys_rejects_unaligned_or_zero_bases
    (st : SmmuV3QueueState) (strtabPa : BitVec 64) (log2 : BitVec 32) (cmdqPa eventqPa : BitVec 64)
    (hBad : strtabPa = 0#64 ∨ (strtabPa &&& 63#64) ≠ 0#64 ∨
      cmdqPa = 0#64 ∨ (cmdqPa &&& 31#64) ≠ 0#64 ∨
      eventqPa = 0#64 ∨ (eventqPa &&& 31#64) ≠ 0#64) :
    smmuConfigureTablesPhys st strtabPa log2 cmdqPa eventqPa = .error .ackTimeout := by
  unfold smmuConfigureTablesPhys
  rcases hBad with h | h | h | h | h | h
  · simp [h]
  · simp [h]
  · split
    · rfl
    · simp [h]
  · split
    · rfl
    · simp [h]
  · split
    · rfl
    · simp [h]
  · split
    · rfl
    · simp [h]

theorem smmuIssueAtcInv_rejects_missing_cmd_sync_after_cfgi
    (st : SmmuV3QueueState) (sid : BitVec 32) (sizeLog2 : BitVec 8)
    (hNoSync : st.syncEpoch ≤ st.streamCfgi sid) :
    smmuIssueAtcInv st sid sizeLog2 = .error .atcOrderViolation := by
  unfold smmuIssueAtcInv
  dsimp only
  split
  · rfl
  · simp [hNoSync]

theorem smmuDmaReclaimSafeForStream_rejects_zero_epoch
    (st : SmmuV3QueueState) (sid : BitVec 32) (vmid : BitVec 16) (hasAts : Bool) :
    smmuDmaReclaimSafeForStream st sid vmid 0#64 hasAts = false := by
  unfold smmuDmaReclaimSafeForStream
  simp

theorem smmuDmaReclaimSafeForStream_rejects_stale_sync_or_other_stream
    (st : SmmuV3QueueState) (sid : BitVec 32) (vmid : BitVec 16)
    (grantEpoch : BitVec 64) (hasAts : Bool)
    (hNotSynced : st.syncEpoch ≤ st.streamCfgi sid ∨ st.syncEpoch ≤ st.vmidTlbi vmid) :
    smmuDmaReclaimSafeForStream st sid vmid grantEpoch hasAts = false := by
  unfold smmuDmaReclaimSafeForStream
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i hge hAts
        simp only [decide_eq_false_iff_not]
        change st.syncEpoch.toNat ≤ (st.streamCfgi sid).toNat ∨
          st.syncEpoch.toNat ≤ (st.vmidTlbi vmid).toNat at hNotSynced
        change ¬ ((if hasAts && decide ((if st.streamCfgi sid > st.vmidTlbi vmid then st.streamCfgi sid else st.vmidTlbi vmid) < st.streamAtc sid)
          then st.streamAtc sid
          else if st.streamCfgi sid > st.vmidTlbi vmid then st.streamCfgi sid else st.vmidTlbi vmid).toNat < st.syncEpoch.toNat)
        by_cases hgt : (st.streamCfgi sid).toNat > (st.vmidTlbi vmid).toNat <;>
          by_cases hA : (hasAts && decide ((if st.streamCfgi sid > st.vmidTlbi vmid then st.streamCfgi sid else st.vmidTlbi vmid) < st.streamAtc sid)) = true
        · simp only [hA, ↓reduceIte]
          have hlt : (st.streamCfgi sid).toNat < (st.streamAtc sid).toNat := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
            have hlt' := hA.2
            change (if (st.vmidTlbi vmid).toNat < (st.streamCfgi sid).toNat then st.streamCfgi sid else st.vmidTlbi vmid).toNat < (st.streamAtc sid).toNat at hlt'
            split at hlt' <;> omega
          omega
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          have hc : st.streamCfgi sid > st.vmidTlbi vmid := hgt
          simp only [hc, ↓reduceIte]
          omega
        · simp only [hA, ↓reduceIte]
          have hlt : (st.vmidTlbi vmid).toNat < (st.streamAtc sid).toNat := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
            have hlt' := hA.2
            change (if (st.vmidTlbi vmid).toNat < (st.streamCfgi sid).toNat then st.streamCfgi sid else st.vmidTlbi vmid).toNat < (st.streamAtc sid).toNat at hlt'
            split at hlt' <;> omega
          omega
        · simp only [hA, Bool.false_eq_true, ↓reduceIte]
          have hc : ¬ (st.streamCfgi sid > st.vmidTlbi vmid) := by
            change ¬ ((st.vmidTlbi vmid).toNat < (st.streamCfgi sid).toNat); omega
          simp only [hc, ↓reduceIte]
          omega

theorem nvme_rejects_admin_qid0 (stride span : Nat)
    (sqSlot cqSlot : Nat) (sqEp cqEp sqIova cqIova sqLen cqLen : BitVec 64) :
    checkedDbQidOffset 0#16 stride span = .error .adminRegMappingForbidden ∧
    setupUserSqCqChecked 0#16 stride span sqSlot cqSlot sqEp cqEp sqIova cqIova sqLen cqLen =
      .error .adminRegMappingForbidden := by
  exact ⟨rfl, rfl⟩

theorem nvme_rejects_bad_doorbell_stride (qid : BitVec 16) (stride span : Nat)
    (hq : qid ≠ 0#16)
    (hBadStride : stride < nvmeStdDbStride ∨ stride ≥ nvmePageSize ∨ (stride &&& (stride - 1)) ≠ 0) :
    checkedDbQidOffset qid stride span = .error .invalidDoorbellStride := by
  unfold checkedDbQidOffset
  have hnq : (qid == 0#16) = false := beq_eq_false_iff_ne.mpr hq
  simp only [hnq, Bool.false_eq_true, ↓reduceIte]
  rcases hBadStride with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

theorem nvme_rejects_iova_overlap (qid : BitVec 16) (stride span : Nat)
    (sqSlot cqSlot : Nat) (sqEp cqEp sqIova cqIova sqLen cqLen : BitVec 64)
    (hOkDb : ∃ off, checkedDbQidOffset qid stride span = .ok off)
    (hEp : sqEp ≠ 0#64 ∧ cqEp ≠ 0#64)
    (hAl : (sqIova &&& 0xFFF#64) = 0#64 ∧ (cqIova &&& 0xFFF#64) = 0#64)
    (hDiffSlot : sqSlot ≠ cqSlot)
    (hOvl : sqLen > 0#64 ∧ cqLen > 0#64 ∧
      sqIova ≤ cqIova + (cqLen - 1#64) ∧ cqIova ≤ sqIova + (sqLen - 1#64)) :
    setupUserSqCqChecked qid stride span sqSlot cqSlot sqEp cqEp sqIova cqIova sqLen cqLen =
      .error .bufferOverlap := by
  rcases hOkDb with ⟨off, hoff⟩
  unfold setupUserSqCqChecked
  have he1 : (sqEp == 0#64) = false := beq_eq_false_iff_ne.mpr hEp.1
  have he2 : (cqEp == 0#64) = false := beq_eq_false_iff_ne.mpr hEp.2
  simp [hoff, he1, he2, hAl.1, hAl.2, hDiffSlot, hOvl.1, hOvl.2.1, hOvl.2.2.1, hOvl.2.2.2]

theorem nvmePollCqAdvance_toggles_phase_on_wrap (st st' : NvmeCqPollState)
    (statusPhase : BitVec 16) (newSqHead : Nat)
    (hWrap : st.cqHead + 1 ≥ st.qdepth)
    (hOk : nvmePollCqAdvance st statusPhase newSqHead = .ok (some st')) :
    st'.cqHead = 0 ∧ st'.cqPhase = st.cqPhase ^^^ 1#16 := by
  unfold nvmePollCqAdvance at hOk
  dsimp only at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · cases hOk
    · simp only [Except.ok.injEq, Option.some.injEq] at hOk
      cases hOk
      exact ⟨rfl, rfl⟩

end BraceKernel