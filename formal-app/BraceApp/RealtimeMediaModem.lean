set_option autoImplicit false

namespace BraceApp

def audioSampleMinI32 : Int := -2147483648
def audioSampleMaxI32 : Int := 2147483647
def audioPeriodBudgetUs : Nat := 2666
def maxAudioStreams : Nat := 8

def fenceProducerIspDec : Nat := 0
def fenceGpuConsume : Nat := 1
def fenceDisplayScanout : Nat := 2
def gpuTdrTimeoutMs : Nat := 50

def qmiMuxMagic : Nat := 0x80
def qmiHdrLen : Nat := 7
def qmiMaxPacketBytes : Nat := 2048
def qmiSvcWds : Nat := 1
def qmiSvcNas : Nat := 3
def qmiSvcUim : Nat := 11
def qmiSvcDiagForbidden : Nat := 224

def maxQmiTlvs : Nat := 254
def maxGpuResets : Nat := 3
def i64MinBound : Int := -9223372036854775808
def i64MaxBound : Int := 9223372036854775807

theorem realtime_constants_match_blueprint :
    audioSampleMinI32 = -2147483648 ∧
    audioSampleMaxI32 = 2147483647 ∧
    audioPeriodBudgetUs = 2666 ∧
    maxAudioStreams = 8 ∧
    fenceProducerIspDec = 0 ∧
    fenceGpuConsume = 1 ∧
    fenceDisplayScanout = 2 ∧
    gpuTdrTimeoutMs = 50 ∧
    qmiMuxMagic = 0x80 ∧
    qmiHdrLen = 7 ∧
    qmiMaxPacketBytes = 2048 ∧
    qmiSvcWds = 1 ∧
    qmiSvcNas = 3 ∧
    qmiSvcUim = 11 ∧
    qmiSvcDiagForbidden = 224 := by
  decide

theorem audio_sample_bounds_ordered : audioSampleMinI32 < audioSampleMaxI32 := by
  decide

theorem audio_period_budget_lt_5ms : audioPeriodBudgetUs < 5000 := by
  decide

theorem max_audio_streams_pos : 0 < maxAudioStreams := by
  decide

theorem fence_stages_distinct :
    fenceProducerIspDec ≠ fenceGpuConsume ∧
    fenceGpuConsume ≠ fenceDisplayScanout ∧
    fenceProducerIspDec ≠ fenceDisplayScanout := by
  decide

theorem gpu_tdr_timeout_le_50ms : gpuTdrTimeoutMs ≤ 50 := by
  decide

theorem qmi_allowed_services_distinct_from_diag :
    qmiSvcWds ≠ qmiSvcDiagForbidden ∧
    qmiSvcNas ≠ qmiSvcDiagForbidden ∧
    qmiSvcUim ≠ qmiSvcDiagForbidden := by
  decide

def inI32Range (x : Int) : Prop :=
  audioSampleMinI32 ≤ x ∧ x ≤ audioSampleMaxI32

def validAudioSample (x : Int) : Bool :=
  decide (audioSampleMinI32 ≤ x) && decide (x ≤ audioSampleMaxI32)

def inI64Range (x : Int) : Prop :=
  i64MinBound ≤ x ∧ x ≤ i64MaxBound

def satI32 (x : Int) : Int :=
  if x < audioSampleMinI32 then audioSampleMinI32
  else if x > audioSampleMaxI32 then audioSampleMaxI32
  else x

def mixTwoSamples (a b : Int) : Int :=
  satI32 (a + b)

def mixStreamList (xs : List Int) : Int :=
  satI32 (xs.foldl (· + ·) 0)

def mixBoundedStreams (xs : List Int) : Int :=
  mixStreamList (xs.take maxAudioStreams)

def mixBoundedStreamsWithDrops (xs : List Int) : Int × Nat :=
  (mixBoundedStreams xs, xs.length - maxAudioStreams)

def canMixWithinPeriod (streamCount costPerStreamUs : Nat) : Bool :=
  decide (1 ≤ streamCount) &&
  decide (1 ≤ costPerStreamUs) &&
  decide (streamCount ≤ maxAudioStreams) &&
  decide (streamCount * costPerStreamUs ≤ audioPeriodBudgetUs)

def mixStreamsChecked (xs : List Int) (costPerStreamUs : Nat) : Option Int :=
  if canMixWithinPeriod xs.length costPerStreamUs && xs.all validAudioSample then
    some (mixStreamList xs)
  else
    none

structure MicLatchState where
  latched : Bool
  deriving DecidableEq, Repr

def updateMicLatch (s : MicLatchState) (killPressed : Bool) : MicLatchState :=
  { latched := s.latched || killPressed }

def captureMicSample (raw : Int) (latch : MicLatchState) (appForeground : Bool) : Int :=
  if latch.latched || !appForeground then 0 else satI32 raw

theorem satI32_lower_bound (x : Int) : audioSampleMinI32 ≤ satI32 x := by
  unfold satI32
  split
  · exact Int.le_refl _
  · split
    · decide
    · omega

theorem satI32_upper_bound (x : Int) : satI32 x ≤ audioSampleMaxI32 := by
  unfold satI32
  split
  · decide
  · split
    · exact Int.le_refl _
    · omega

theorem satI32_in_range (x : Int) : inI32Range (satI32 x) :=
  ⟨satI32_lower_bound x, satI32_upper_bound x⟩

theorem satI32_idempotent_on_range (x : Int) (h : inI32Range x) : satI32 x = x := by
  unfold satI32
  unfold inI32Range at h
  split
  · omega
  · split
    · omega
    · rfl

theorem satI32_idempotent (x : Int) : satI32 (satI32 x) = satI32 x :=
  satI32_idempotent_on_range (satI32 x) (satI32_in_range x)

theorem foldl_sum_bounds (xs : List Int) (acc : Int)
    (hAll : xs.all validAudioSample = true) :
    acc + (xs.length : Int) * audioSampleMinI32 ≤ xs.foldl (· + ·) acc ∧
    xs.foldl (· + ·) acc ≤ acc + (xs.length : Int) * audioSampleMaxI32 := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, List.foldl_nil]
    change acc + 0 * audioSampleMinI32 ≤ acc ∧ acc ≤ acc + 0 * audioSampleMaxI32
    rw [Int.zero_mul, Int.zero_mul, Int.add_zero]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, validAudioSample, decide_eq_true_eq] at hAll
    have hxMin : audioSampleMinI32 ≤ x := hAll.1.1
    have hxMax : x ≤ audioSampleMaxI32 := hAll.1.2
    have hRec := ih (acc + x) hAll.2
    simp only [List.foldl_cons, List.length_cons]
    have hMulMin : ((rest.length + 1 : Nat) : Int) * audioSampleMinI32 =
        (rest.length : Int) * audioSampleMinI32 + audioSampleMinI32 := by
      rw [Int.natCast_add]
      change ((rest.length : Int) + 1) * audioSampleMinI32 = _
      rw [Int.add_mul, Int.one_mul]
    have hMulMax : ((rest.length + 1 : Nat) : Int) * audioSampleMaxI32 =
        (rest.length : Int) * audioSampleMaxI32 + audioSampleMaxI32 := by
      rw [Int.natCast_add]
      change ((rest.length : Int) + 1) * audioSampleMaxI32 = _
      rw [Int.add_mul, Int.one_mul]
    rw [hMulMin, hMulMax]
    omega

theorem bounded_valid_i32_sum_fits_i64 (xs : List Int)
    (hLen : xs.length ≤ maxAudioStreams)
    (hAll : xs.all validAudioSample = true) :
    inI64Range (xs.foldl (· + ·) 0) := by
  have ⟨hLo, hHi⟩ := foldl_sum_bounds xs 0 hAll
  unfold inI64Range
  have hL : (xs.length : Int) ≤ 8 := by
    unfold maxAudioStreams at hLen
    exact Int.ofNat_le.mpr hLen
  have hMinBound : i64MinBound ≤ (xs.length : Int) * audioSampleMinI32 := by
    have h1 : (8 : Int) * audioSampleMinI32 ≤ (xs.length : Int) * audioSampleMinI32 :=
      Int.mul_le_mul_of_nonpos_right hL (by decide : audioSampleMinI32 ≤ 0)
    exact Int.le_trans (by decide : i64MinBound ≤ 8 * audioSampleMinI32) h1
  have hMaxBound : (xs.length : Int) * audioSampleMaxI32 ≤ i64MaxBound := by
    have h1 : (xs.length : Int) * audioSampleMaxI32 ≤ (8 : Int) * audioSampleMaxI32 :=
      Int.mul_le_mul_of_nonneg_right hL (by decide : 0 ≤ audioSampleMaxI32)
    exact Int.le_trans h1 (by decide : 8 * audioSampleMaxI32 ≤ i64MaxBound)
  omega

theorem mixBoundedStreamsWithDrops_reports_drops (xs : List Int)
    (hOver : xs.length > maxAudioStreams) :
    (mixBoundedStreamsWithDrops xs).2 > 0 := by
  simp only [mixBoundedStreamsWithDrops]
  omega

theorem canMixWithinPeriod_rejects_zero_cost (n : Nat) :
    canMixWithinPeriod n 0 = false := by
  simp [canMixWithinPeriod]

theorem canMixWithinPeriod_rejects_zero_streams (c : Nat) :
    canMixWithinPeriod 0 c = false := by
  simp [canMixWithinPeriod]

theorem canMixWithinPeriod_implies_lt_5ms (n c : Nat)
    (h : canMixWithinPeriod n c = true) :
    n * c < 5000 := by
  unfold canMixWithinPeriod at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hBudget : audioPeriodBudgetUs = 2666 := rfl
  omega

theorem canMixWithinPeriod_exceeding_max_streams_rejected (cost : Nat) :
    canMixWithinPeriod (maxAudioStreams + 1) cost = false := by
  unfold canMixWithinPeriod
  have h : ¬ (maxAudioStreams + 1 ≤ maxAudioStreams) := by omega
  simp [h]

theorem mixStreamsChecked_sound (xs : List Int) (cost : Nat) (out : Int)
    (h : mixStreamsChecked xs cost = some out) :
    canMixWithinPeriod xs.length cost = true ∧
    xs.length * cost < 5000 ∧
    xs.length ≤ maxAudioStreams ∧
    xs.all validAudioSample = true ∧
    inI64Range (xs.foldl (· + ·) 0) ∧
    inI32Range out := by
  unfold mixStreamsChecked at h
  split at h
  · rename_i hCond
    simp at h
    subst h
    simp only [Bool.and_eq_true] at hCond
    have hBudget := canMixWithinPeriod_implies_lt_5ms xs.length cost hCond.1
    have hLen : xs.length ≤ maxAudioStreams := by
      unfold canMixWithinPeriod at hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      exact hCond.1.1.2
    exact ⟨hCond.1, hBudget, hLen, hCond.2,
      bounded_valid_i32_sum_fits_i64 xs hLen hCond.2,
      satI32_in_range (xs.foldl (· + ·) 0)⟩
  · cases h

theorem updateMicLatch_monotonic (s : MicLatchState) (killPressed : Bool)
    (hLatched : s.latched = true) :
    (updateMicLatch s killPressed).latched = true := by
  simp [updateMicLatch, hLatched]

theorem captureMicSample_kill_switch_silence (raw : Int) (s : MicLatchState) (fg : Bool)
    (hLatched : s.latched = true) :
    captureMicSample raw s fg = 0 := by
  simp [captureMicSample, hLatched]

theorem captureMicSample_background_silence (raw : Int) (s : MicLatchState) :
    captureMicSample raw s false = 0 := by
  simp [captureMicSample]

theorem captureMicSample_nonzero_implies_authorized
    (raw : Int) (s : MicLatchState) (fg : Bool)
    (h : captureMicSample raw s fg ≠ 0) :
    s.latched = false ∧ fg = true := by
  cases hl : s.latched <;> cases fg
  · simp [captureMicSample, hl] at h
  · exact ⟨rfl, rfl⟩
  · simp [captureMicSample, hl] at h
  · simp [captureMicSample, hl] at h

inductive FenceActor where
  | ispDecProducer
  | gpuConsumer
  | displayController
  deriving DecidableEq, Repr

structure DmaBuf where
  bufId : Nat
  stage : Nat
  fenceSeq : Nat
  producerDone : Bool
  gpuDone : Bool
  scanoutDone : Bool
  deriving DecidableEq, Repr

def isValidFenceStage (stage : Nat) : Bool :=
  stage == fenceProducerIspDec || stage == fenceGpuConsume || stage == fenceDisplayScanout

def canProducerWrite (stage : Nat) : Bool :=
  stage == fenceProducerIspDec

def canGpuConsume (stage : Nat) : Bool :=
  stage == fenceGpuConsume

def canDisplayScanout (stage : Nat) : Bool :=
  stage == fenceDisplayScanout

def advanceFenceStage (cur : Nat) (actor : FenceActor) (completed : Bool) : Option Nat :=
  if !completed then none
  else if cur == fenceProducerIspDec && actor == FenceActor.ispDecProducer then some fenceGpuConsume
  else if cur == fenceGpuConsume && actor == FenceActor.gpuConsumer then some fenceDisplayScanout
  else if cur == fenceDisplayScanout && actor == FenceActor.displayController then some fenceProducerIspDec
  else none

def advanceDmaBufStage (buf : DmaBuf) (actor : FenceActor) : Option DmaBuf :=
  if buf.stage == fenceProducerIspDec && actor == FenceActor.ispDecProducer && buf.producerDone then
    some { buf with
      stage := fenceGpuConsume
      fenceSeq := buf.fenceSeq + 1
      producerDone := false
      gpuDone := false
      scanoutDone := false }
  else if buf.stage == fenceGpuConsume && actor == FenceActor.gpuConsumer && buf.gpuDone then
    some { buf with
      stage := fenceDisplayScanout
      fenceSeq := buf.fenceSeq + 1
      producerDone := false
      gpuDone := false
      scanoutDone := false }
  else if buf.stage == fenceDisplayScanout && actor == FenceActor.displayController && buf.scanoutDone then
    some { buf with
      stage := fenceProducerIspDec
      fenceSeq := buf.fenceSeq + 1
      producerDone := false
      gpuDone := false
      scanoutDone := false }
  else
    none

def dmaBufProducerWrite (buf : DmaBuf) : Option DmaBuf :=
  if canProducerWrite buf.stage then
    some { buf with producerDone := true }
  else
    none

def dmaBufGpuConsume (buf : DmaBuf) : Option DmaBuf :=
  if canGpuConsume buf.stage then
    some { buf with gpuDone := true }
  else
    none

def dmaBufDisplayScanout (buf : DmaBuf) : Option DmaBuf :=
  if canDisplayScanout buf.stage then
    some { buf with scanoutDone := true }
  else
    none

theorem producer_write_false_during_gpu_consume :
    canProducerWrite fenceGpuConsume = false := by
  decide

theorem producer_write_false_during_display_scanout :
    canProducerWrite fenceDisplayScanout = false := by
  decide

theorem fence_stage_ownership_exclusive_producer (s : Nat) (h : canProducerWrite s = true) :
    canGpuConsume s = false ∧ canDisplayScanout s = false := by
  unfold canProducerWrite at h
  have hs : s = fenceProducerIspDec := by simpa using h
  subst hs
  decide

theorem fence_stage_ownership_exclusive_gpu (s : Nat) (h : canGpuConsume s = true) :
    canProducerWrite s = false ∧ canDisplayScanout s = false := by
  unfold canGpuConsume at h
  have hs : s = fenceGpuConsume := by simpa using h
  subst hs
  decide

theorem fence_stage_ownership_exclusive_display (s : Nat) (h : canDisplayScanout s = true) :
    canProducerWrite s = false ∧ canGpuConsume s = false := by
  unfold canDisplayScanout at h
  have hs : s = fenceDisplayScanout := by simpa using h
  subst hs
  decide

theorem advanceFenceStage_rejects_incomplete (cur : Nat) (actor : FenceActor) :
    advanceFenceStage cur actor false = none := by
  simp [advanceFenceStage]

theorem advanceFenceStage_rejects_wrong_actor :
    advanceFenceStage fenceProducerIspDec FenceActor.gpuConsumer true = none ∧
    advanceFenceStage fenceGpuConsume FenceActor.displayController true = none ∧
    advanceFenceStage fenceDisplayScanout FenceActor.ispDecProducer true = none := by
  decide

theorem advanceDmaBufStage_increments_seq_and_clears_flags (buf buf' : DmaBuf) (actor : FenceActor)
    (h : advanceDmaBufStage buf actor = some buf') :
    buf'.fenceSeq = buf.fenceSeq + 1 ∧
    buf'.producerDone = false ∧
    buf'.gpuDone = false ∧
    buf'.scanoutDone = false ∧
    buf'.stage ≠ buf.stage ∧
    isValidFenceStage buf'.stage = true := by
  unfold advanceDmaBufStage at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, ?_, by simp [isValidFenceStage, fenceGpuConsume]⟩
    rw [hc.1.1]
    simp [fenceGpuConsume, fenceProducerIspDec]
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp at h
      subst h
      refine ⟨rfl, rfl, rfl, rfl, ?_, by simp [isValidFenceStage, fenceDisplayScanout]⟩
      rw [hc.1.1]
      simp [fenceDisplayScanout, fenceGpuConsume]
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp at h
        subst h
        refine ⟨rfl, rfl, rfl, rfl, ?_, by simp [isValidFenceStage, fenceProducerIspDec]⟩
        rw [hc.1.1]
        simp [fenceProducerIspDec, fenceDisplayScanout]
      · cases h

theorem dmaBufProducerWrite_blocked_outside_stage0 (buf : DmaBuf)
    (h : buf.stage ≠ fenceProducerIspDec) :
    dmaBufProducerWrite buf = none := by
  simp [dmaBufProducerWrite, canProducerWrite, h]

structure GpuContext where
  ctxId : Nat
  elapsedHangMs : Nat
  hung : Bool
  resetCount : Nat
  deriving DecidableEq, Repr

def isGpuContextQuarantined (ctx : GpuContext) : Bool :=
  ctx.resetCount >= maxGpuResets

def tickGpuContext (ctx : GpuContext) (deltaMs : Nat) : GpuContext :=
  if ctx.hung then
    { ctx with elapsedHangMs := ctx.elapsedHangMs + deltaMs }
  else
    ctx

def tdrResetOne (ctx : GpuContext) : GpuContext :=
  if ctx.hung && ctx.elapsedHangMs ≥ gpuTdrTimeoutMs then
    { ctx with elapsedHangMs := 0, hung := false, resetCount := ctx.resetCount + 1 }
  else ctx

def stepGpuTdr (contexts : List GpuContext) : List GpuContext :=
  contexts.map tdrResetOne

theorem tdrResetOne_preserves_ctxId (c : GpuContext) :
    (tdrResetOne c).ctxId = c.ctxId := by
  unfold tdrResetOne
  split <;> rfl

theorem tdrResetOne_healthy_unchanged (c : GpuContext)
    (hHealthy : c.hung = false ∨ c.elapsedHangMs < gpuTdrTimeoutMs) :
    tdrResetOne c = c := by
  unfold tdrResetOne
  rcases hHealthy with hNotHung | hLt
  · simp [hNotHung]
  · have hNotGe : ¬ (c.elapsedHangMs ≥ gpuTdrTimeoutMs) := by omega
    simp [hNotGe]

theorem tdrResetOne_hung_resets_at_timeout (c : GpuContext)
    (hHung : c.hung = true)
    (hGe : c.elapsedHangMs ≥ gpuTdrTimeoutMs) :
    (tdrResetOne c).elapsedHangMs = 0 ∧
    (tdrResetOne c).hung = false ∧
    (tdrResetOne c).resetCount = c.resetCount + 1 := by
  unfold tdrResetOne
  simp [hHung, hGe]

theorem tickGpuContext_reaches_tdr_timeout (c : GpuContext)
    (hHung : c.hung = true) :
    (tdrResetOne (tickGpuContext c gpuTdrTimeoutMs)).hung = false ∧
    (tdrResetOne (tickGpuContext c gpuTdrTimeoutMs)).elapsedHangMs = 0 ∧
    (tdrResetOne (tickGpuContext c gpuTdrTimeoutMs)).resetCount = c.resetCount + 1 := by
  have hTick : tickGpuContext c gpuTdrTimeoutMs = { c with elapsedHangMs := c.elapsedHangMs + gpuTdrTimeoutMs } := by
    simp [tickGpuContext, hHung]
  rw [hTick]
  have hRes := tdrResetOne_hung_resets_at_timeout { c with elapsedHangMs := c.elapsedHangMs + gpuTdrTimeoutMs } hHung (Nat.le_add_left gpuTdrTimeoutMs c.elapsedHangMs)
  exact ⟨hRes.2.1, hRes.1, hRes.2.2⟩

theorem stepGpuTdr_preserves_ids (cs : List GpuContext) :
    (stepGpuTdr cs).map GpuContext.ctxId = cs.map GpuContext.ctxId := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [stepGpuTdr, tdrResetOne_preserves_ctxId] at ih ⊢

theorem stepGpuTdr_preserves_nodup_ctxIds (cs : List GpuContext)
    (hNd : (cs.map GpuContext.ctxId).Nodup) :
    ((stepGpuTdr cs).map GpuContext.ctxId).Nodup := by
  rw [stepGpuTdr_preserves_ids]
  exact hNd

theorem stepGpuTdr_getElem? (cs : List GpuContext) (i : Nat) :
    (stepGpuTdr cs)[i]? = (cs[i]?).map tdrResetOne := by
  simp [stepGpuTdr]

theorem stepGpuTdr_isolates_healthy_siblings
    (cs : List GpuContext) (i : Nat) (c : GpuContext)
    (hGet : cs[i]? = some c)
    (hHealthy : c.hung = false ∨ c.elapsedHangMs < gpuTdrTimeoutMs) :
    (stepGpuTdr cs)[i]? = some c := by
  rw [stepGpuTdr_getElem?, hGet, Option.map_some, tdrResetOne_healthy_unchanged c hHealthy]

theorem stepGpuTdr_healthy_high_elapsed_not_reset :
    let healthy : GpuContext := { ctxId := 10, elapsedHangMs := 50, hung := false, resetCount := 0 }
    tdrResetOne healthy = healthy := by
  decide

theorem stepGpuTdr_sibling_isolation_witness :
    stepGpuTdr
      [ { ctxId := 1, elapsedHangMs := 12, hung := false, resetCount := 0 },
        { ctxId := 2, elapsedHangMs := 50, hung := true, resetCount := 0 },
        { ctxId := 3, elapsedHangMs := 99, hung := false, resetCount := 0 } ] =
      [ { ctxId := 1, elapsedHangMs := 12, hung := false, resetCount := 0 },
        { ctxId := 2, elapsedHangMs := 0, hung := false, resetCount := 1 },
        { ctxId := 3, elapsedHangMs := 99, hung := false, resetCount := 0 } ] := by
  decide

structure QmiTlv where
  typeTag : Nat
  length : Nat
  deriving DecidableEq, Repr

def isAllowedQmiService (svc : Nat) : Bool :=
  svc == qmiSvcWds || svc == qmiSvcNas || svc == qmiSvcUim

def validateQmiHeader (muxMagic pktLen bufLen svc msgId : Nat) : Bool :=
  muxMagic == qmiMuxMagic &&
  decide (muxMagic ≤ 0xFF) &&
  decide (svc ≤ 0xFF) &&
  decide (msgId ≤ 0xFFFF) &&
  decide (qmiHdrLen ≤ pktLen) &&
  decide (pktLen ≤ bufLen) &&
  decide (pktLen ≤ qmiMaxPacketBytes) &&
  isAllowedQmiService svc &&
  svc != qmiSvcDiagForbidden

def validateQmiTlv (pktLen off : Nat) (tlv : QmiTlv) : Bool :=
  decide (tlv.typeTag ≤ 0xFF) &&
  decide (tlv.length ≤ 0xFFFF) &&
  decide (off ≤ pktLen) &&
  decide (3 ≤ pktLen - off) &&
  decide (tlv.length ≤ pktLen - off - 3)

def validateQmiTlvSequence (pktLen off : Nat) : List QmiTlv → Bool
  | [] => off == pktLen
  | tlv :: rest =>
    validateQmiTlv pktLen off tlv &&
    validateQmiTlvSequence pktLen (off + 3 + tlv.length) rest

def validateQmiPacket (muxMagic pktLen bufLen svc msgId : Nat) (tlvs : List QmiTlv) : Bool :=
  validateQmiHeader muxMagic pktLen bufLen svc msgId &&
  decide (tlvs.length ≤ maxQmiTlvs) &&
  validateQmiTlvSequence pktLen qmiHdrLen tlvs

theorem allowed_services_sound (svc : Nat) (h : isAllowedQmiService svc = true) :
    svc = qmiSvcWds ∨ svc = qmiSvcNas ∨ svc = qmiSvcUim := by
  unfold isAllowedQmiService at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

theorem validateQmiHeader_sound (mux pktLen bufLen svc msgId : Nat)
    (h : validateQmiHeader mux pktLen bufLen svc msgId = true) :
    mux = qmiMuxMagic ∧
    svc ≤ 0xFF ∧
    msgId ≤ 0xFFFF ∧
    qmiHdrLen ≤ pktLen ∧
    pktLen ≤ bufLen ∧
    pktLen ≤ qmiMaxPacketBytes ∧
    isAllowedQmiService svc = true ∧
    svc ≠ qmiSvcDiagForbidden := by
  unfold validateQmiHeader at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem validateQmiHeader_rejects_diag_attack (mux pktLen bufLen msgId : Nat) :
    validateQmiHeader mux pktLen bufLen qmiSvcDiagForbidden msgId = false := by
  unfold validateQmiHeader
  simp

theorem validateQmiTlv_no_overflow_bounds (pktLen off : Nat) (tlv : QmiTlv)
    (h : validateQmiTlv pktLen off tlv = true) :
    tlv.typeTag ≤ 0xFF ∧ tlv.length ≤ 0xFFFF ∧ off + 3 + tlv.length ≤ pktLen := by
  unfold validateQmiTlv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, by omega⟩

theorem foldl_tlv_shift (tlvs : List QmiTlv) (acc : Nat) :
    tlvs.foldl (fun a t => a + 3 + t.length) acc =
      acc + tlvs.foldl (fun a t => a + 3 + t.length) 0 := by
  induction tlvs generalizing acc with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + 3 + t.length), ih (0 + 3 + t.length)]
    omega

theorem validateQmiTlvSequence_exact_length (tlvs : List QmiTlv) (pktLen off : Nat)
    (h : validateQmiTlvSequence pktLen off tlvs = true) :
    off + tlvs.foldl (fun a t => a + 3 + t.length) 0 = pktLen := by
  induction tlvs generalizing off with
  | nil =>
    unfold validateQmiTlvSequence at h
    simp only [beq_iff_eq] at h
    simp [h]
  | cons t rest ih =>
    unfold validateQmiTlvSequence at h
    simp only [Bool.and_eq_true] at h
    have hrest := ih (off + 3 + t.length) h.2
    simp only [List.foldl_cons]
    rw [foldl_tlv_shift rest (0 + 3 + t.length)]
    omega

theorem validateQmiPacket_sound (mux pktLen bufLen svc msgId : Nat) (tlvs : List QmiTlv)
    (h : validateQmiPacket mux pktLen bufLen svc msgId tlvs = true) :
    mux = qmiMuxMagic ∧
    msgId ≤ 0xFFFF ∧
    qmiHdrLen ≤ pktLen ∧
    pktLen ≤ bufLen ∧
    pktLen ≤ qmiMaxPacketBytes ∧
    isAllowedQmiService svc = true ∧
    svc ≠ qmiSvcDiagForbidden ∧
    tlvs.length ≤ maxQmiTlvs ∧
    qmiHdrLen + tlvs.foldl (fun a t => a + 3 + t.length) 0 = pktLen := by
  unfold validateQmiPacket at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := validateQmiHeader_sound mux pktLen bufLen svc msgId h.1.1
  have ht := validateQmiTlvSequence_exact_length tlvs pktLen qmiHdrLen h.2
  exact ⟨hh.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2, h.1.2, ht⟩

theorem validateQmiPacket_rejects_trailing_bytes_witness :
    validateQmiPacket 0x80 2048 2048 qmiSvcWds 1 [] = false ∧
    validateQmiPacket 0x80 2048 2048 qmiSvcWds 1 [{ typeTag := 1, length := 2 }] = false ∧
    validateQmiPacket 0x80 16 16 qmiSvcWds 1 [{ typeTag := 1, length := 2 }, { typeTag := 2, length := 1 }] = true := by
  decide

theorem validateQmiPacket_rejects_oversized_tlv_count_witness :
    let tlvs := List.replicate 255 { typeTag := 1, length := 0 }
    validateQmiPacket 0x80 772 772 qmiSvcWds 1 tlvs = false := by
  dsimp only
  unfold validateQmiPacket
  have h : ¬ ((List.replicate 255 ({ typeTag := 1, length := 0 } : QmiTlv)).length ≤ maxQmiTlvs) := by
    rw [List.length_replicate]
    decide
  simp only [decide_eq_false h, Bool.and_false, Bool.false_and]

theorem validateQmiPacket_rejects_bad_widths_and_diag_witness :
    validateQmiPacket 0x80 16 16 qmiSvcWds 0x10000 [{ typeTag := 1, length := 6 }] = false ∧
    validateQmiPacket 0x80 16 16 qmiSvcWds 1 [{ typeTag := 256, length := 6 }] = false ∧
    validateQmiPacket 0x80 16 12 qmiSvcWds 1 [{ typeTag := 1, length := 6 }] = false ∧
    validateQmiPacket 0x80 16 16 224 1 [{ typeTag := 1, length := 6 }] = false := by
  decide

structure GpuHistoryEntry where
  contextId : BitVec 32
  resetCount : Nat
  quarantined : Bool
  deriving DecidableEq

structure GpuSchedulerTable64 where
  activeContexts : List GpuHistoryEntry
  history : List GpuHistoryEntry
  deriving DecidableEq

def findGpuHistory (hist : List GpuHistoryEntry) (cid : BitVec 32) : Option GpuHistoryEntry :=
  hist.find? (fun e => e.contextId == cid)

def upsertGpuHistory (hist : List GpuHistoryEntry) (entry : GpuHistoryEntry) : List GpuHistoryEntry :=
  let merged :=
    match findGpuHistory hist entry.contextId with
    | none => entry
    | some prev =>
      let resets := Nat.max prev.resetCount entry.resetCount
      let q := prev.quarantined || entry.quarantined || resets ≥ maxGpuResets
      { contextId := entry.contextId, resetCount := resets, quarantined := q }
  merged :: hist.filter (fun e => e.contextId != entry.contextId)

def recordGpuTdrAndDeactivate (tbl : GpuSchedulerTable64) (cid : BitVec 32) : GpuSchedulerTable64 :=
  let curResets :=
    match findGpuHistory tbl.activeContexts cid, findGpuHistory tbl.history cid with
    | some a, _ => a.resetCount + 1
    | none, some h => h.resetCount + 1
    | none, none => 1
  let entry : GpuHistoryEntry :=
    { contextId := cid, resetCount := curResets, quarantined := curResets ≥ maxGpuResets }
  { activeContexts := tbl.activeContexts.filter (fun e => e.contextId != cid)
    history := upsertGpuHistory tbl.history entry }

def reactivateGpuContext (tbl : GpuSchedulerTable64) (cid : BitVec 32) : Option GpuSchedulerTable64 :=
  match findGpuHistory tbl.history cid with
  | some h =>
    if h.quarantined || h.resetCount ≥ maxGpuResets then
      none
    else
      some { tbl with activeContexts := h :: tbl.activeContexts.filter (fun e => e.contextId != cid) }
  | none =>
    let fresh : GpuHistoryEntry := { contextId := cid, resetCount := 0, quarantined := false }
    some { tbl with activeContexts := fresh :: tbl.activeContexts }

inductive ModemLockState where
  | bfu
  | unlocked
  | screenLocked
  | emergencyWiped
  deriving DecidableEq

def qmiNasEmergencyMsgMax : Nat := 31

def isQmiAllowedForLockState
    (svcId : Nat) (msgId : Nat) (lockState : ModemLockState) (emergencyCallActive : Bool) : Bool :=
  if !isAllowedQmiService svcId then
    false
  else if lockState == .unlocked then
    true
  else if svcId == qmiSvcWds || svcId == qmiSvcUim then
    false
  else if svcId == qmiSvcNas then
    emergencyCallActive && msgId ≤ qmiNasEmergencyMsgMax
  else
    false

theorem isQmiAllowedForLockState_blocks_wds_uim_when_locked
    (svcId msgId : Nat) (lockState : ModemLockState) (emerg : Bool)
    (hLocked : lockState ≠ .unlocked)
    (hSvc : svcId = qmiSvcWds ∨ svcId = qmiSvcUim) :
    isQmiAllowedForLockState svcId msgId lockState emerg = false := by
  unfold isQmiAllowedForLockState
  rcases hSvc with hWds | hUim
  · simp [hLocked, hWds]
  · simp [hLocked, hUim]

theorem trackB_media_modem_exploit_rejections :
    let t0 : GpuSchedulerTable64 := { activeContexts := [], history := [] }
    let t1 := recordGpuTdrAndDeactivate t0 (BitVec.ofNat 32 77)
    let t2 := recordGpuTdrAndDeactivate t1 (BitVec.ofNat 32 77)
    let t3 := recordGpuTdrAndDeactivate t2 (BitVec.ofNat 32 77)
    reactivateGpuContext t3 (BitVec.ofNat 32 77) = none ∧
      isQmiAllowedForLockState qmiSvcWds 1 .screenLocked false = false ∧
      isQmiAllowedForLockState qmiSvcUim 1 .bfu true = false ∧
      isQmiAllowedForLockState qmiSvcNas 10 .screenLocked false = false ∧
      isQmiAllowedForLockState qmiSvcNas 32 .screenLocked true = false ∧
      isQmiAllowedForLockState qmiSvcNas 10 .screenLocked true = true := by
  decide

end BraceApp
