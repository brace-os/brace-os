set_option autoImplicit false

namespace BraceCve

structure RawWaitQueueSlot where
  slotId : Nat
  freed : Bool
  reclaimedByDomain : Nat
  generation : Nat
deriving DecidableEq, Repr

structure VulnEpollEntry where
  targetSlot : Nat
  rawWaitPtr : Nat
deriving DecidableEq, Repr

structure VulnBinderState where
  slots : Nat → RawWaitQueueSlot
  entries : List VulnEpollEntry
  uafTriggered : Bool
  crossDomainLeak : Bool
  lastFaultSlot : Option Nat

def vulnBinderThreadExit (s : VulnBinderState) (sid : Nat) : VulnBinderState :=
  let old := s.slots sid
  { s with
    slots := fun k => if k == sid then { old with freed := true } else s.slots k }

def vulnBinderThreadReclaim (s : VulnBinderState) (sid attackerDomain : Nat) : VulnBinderState :=
  let old := s.slots sid
  { s with
    slots := fun k =>
      if k == sid then
        { old with freed := false, reclaimedByDomain := attackerDomain, generation := old.generation + 1 }
      else s.slots k }

def vulnEpollCloseOrWake (s : VulnBinderState) (entry : VulnEpollEntry) : VulnBinderState :=
  if entry ∈ s.entries then
    let slot := s.slots entry.targetSlot
    if slot.freed then
      { s with uafTriggered := true, lastFaultSlot := some entry.targetSlot }
    else if slot.reclaimedByDomain ≠ 0 then
      { s with uafTriggered := true, crossDomainLeak := true, lastFaultSlot := some entry.targetSlot }
    else s
  else s

theorem cve_2019_2215_bad_binder_vulnerable_witness :
    ∃ (s0 : VulnBinderState) (entry : VulnEpollEntry),
      entry ∈ s0.entries ∧
      s0.uafTriggered = false ∧
      (vulnEpollCloseOrWake (vulnBinderThreadExit s0 entry.targetSlot) entry).uafTriggered = true ∧
      (vulnEpollCloseOrWake (vulnBinderThreadExit s0 entry.targetSlot) entry).lastFaultSlot = some entry.targetSlot := by
  let entry : VulnEpollEntry := { targetSlot := 7, rawWaitPtr := 4096 }
  let s0 : VulnBinderState :=
    { slots := fun k => { slotId := k, freed := false, reclaimedByDomain := 0, generation := 1 }
      entries := [entry]
      uafTriggered := false
      crossDomainLeak := false
      lastFaultSlot := none }
  refine ⟨s0, entry, ?_, rfl, ?_, ?_⟩
  · simp [s0]
  · simp [vulnEpollCloseOrWake, vulnBinderThreadExit, s0, entry]
  · simp [vulnEpollCloseOrWake, vulnBinderThreadExit, s0, entry]

theorem cve_2019_2215_reclaim_cross_domain_vulnerable_witness :
    ∃ (s0 : VulnBinderState) (entry : VulnEpollEntry),
      entry ∈ s0.entries ∧
      s0.crossDomainLeak = false ∧
      (vulnEpollCloseOrWake (vulnBinderThreadReclaim (vulnBinderThreadExit s0 entry.targetSlot) entry.targetSlot 42) entry).crossDomainLeak = true := by
  let entry : VulnEpollEntry := { targetSlot := 7, rawWaitPtr := 4096 }
  let s0 : VulnBinderState :=
    { slots := fun k => { slotId := k, freed := false, reclaimedByDomain := 0, generation := 1 }
      entries := [entry]
      uafTriggered := false
      crossDomainLeak := false
      lastFaultSlot := none }
  refine ⟨s0, entry, ?_, rfl, ?_⟩
  · simp [s0]
  · simp [vulnEpollCloseOrWake, vulnBinderThreadReclaim, vulnBinderThreadExit, s0, entry]

structure VulnParcel where
  targetService : Nat
  bufId : Nat
  senderDomain : Nat
deriving DecidableEq, Repr

structure VulnBinderQueue where
  serviceAlive : Nat → Bool
  bufFreed : Nat → Bool
  bufOwner : Nat → Nat
  queue : List VulnParcel
  staleDelivered : Bool
  wrongOwnerDelivered : Bool

def vulnUnregisterService (q : VulnBinderQueue) (svcId bufId : Nat) : VulnBinderQueue :=
  { q with
    serviceAlive := fun k => if k == svcId then false else q.serviceAlive k
    bufFreed := fun k => if k == bufId then true else q.bufFreed k }

def vulnReuseBuffer (q : VulnBinderQueue) (bufId victimDomain : Nat) : VulnBinderQueue :=
  { q with
    bufFreed := fun k => if k == bufId then false else q.bufFreed k
    bufOwner := fun k => if k == bufId then victimDomain else q.bufOwner k }

def vulnDispatchQueuedParcel (q : VulnBinderQueue) (p : VulnParcel) (expectedOwner : Nat) : VulnBinderQueue :=
  if p ∈ q.queue then
    if q.serviceAlive p.targetService == false || q.bufFreed p.bufId == true then
      { q with staleDelivered := true }
    else if q.bufOwner p.bufId ≠ expectedOwner then
      { q with staleDelivered := true, wrongOwnerDelivered := true }
    else q
  else q

theorem cve_2023_20938_stale_parcel_vulnerable_witness :
    ∃ (q0 : VulnBinderQueue) (p : VulnParcel),
      p ∈ q0.queue ∧
      q0.staleDelivered = false ∧
      (vulnDispatchQueuedParcel (vulnUnregisterService q0 p.targetService p.bufId) p 1).staleDelivered = true := by
  let p : VulnParcel := { targetService := 3, bufId := 11, senderDomain := 9 }
  let q0 : VulnBinderQueue :=
    { serviceAlive := fun _ => true
      bufFreed := fun _ => false
      bufOwner := fun _ => 1
      queue := [p]
      staleDelivered := false
      wrongOwnerDelivered := false }
  refine ⟨q0, p, ?_, rfl, ?_⟩
  · simp [q0]
  · simp [vulnDispatchQueuedParcel, vulnUnregisterService, q0, p]

theorem cve_2023_20938_buffer_reuse_vulnerable_witness :
    ∃ (q0 : VulnBinderQueue) (p : VulnParcel),
      p ∈ q0.queue ∧
      q0.wrongOwnerDelivered = false ∧
      (vulnDispatchQueuedParcel
        (vulnReuseBuffer (vulnUnregisterService q0 99 p.bufId) p.bufId 2)
        p 1).wrongOwnerDelivered = true := by
  let p : VulnParcel := { targetService := 3, bufId := 11, senderDomain := 9 }
  let q0 : VulnBinderQueue :=
    { serviceAlive := fun _ => true
      bufFreed := fun _ => false
      bufOwner := fun _ => 1
      queue := [p]
      staleDelivered := false
      wrongOwnerDelivered := false }
  refine ⟨q0, p, ?_, rfl, ?_⟩
  · simp [q0]
  · simp [vulnDispatchQueuedParcel, vulnReuseBuffer, vulnUnregisterService, q0, p]

structure EpollInterest where
  active : Bool
  ofdId : Nat
  events : Nat
  data : Nat
  edgeTriggered : Bool
  oneshot : Bool
  armed : Bool
  lastSeenGen : Nat
deriving DecidableEq, Repr

structure OfdSlot where
  alive : Bool
  generation : Nat
  ownerDomain : Nat
deriving DecidableEq, Repr

structure EpollWaitTable where
  ofds : Nat → OfdSlot
  nextGen : Nat
  interests : List EpollInterest

def epollResolveInterest (t : EpollWaitTable) (i : EpollInterest) : Option OfdSlot :=
  if i.active && i.ofdId != 0 then
    let slot := t.ofds i.ofdId
    if slot.alive && slot.generation == i.lastSeenGen then
      some slot
    else none
  else none

def epollAddInterest (t : EpollWaitTable) (ofdId events data : Nat) (et os : Bool) : EpollWaitTable :=
  if ofdId != 0 && (t.ofds ofdId).alive then
    let entry : EpollInterest :=
      { active := true
        ofdId := ofdId
        events := events
        data := data
        edgeTriggered := et
        oneshot := os
        armed := true
        lastSeenGen := (t.ofds ofdId).generation }
    { t with interests := entry :: t.interests }
  else t

def epollCloseOfd (t : EpollWaitTable) (ofdId : Nat) : EpollWaitTable :=
  let g := t.nextGen
  { ofds := fun k => if k == ofdId then { alive := false, generation := g, ownerDomain := 0 } else t.ofds k
    nextGen := g + 1
    interests := t.interests.filter (fun i => i.ofdId != ofdId) }

def epollReopenOfd (t : EpollWaitTable) (ofdId ownerDomain : Nat) : EpollWaitTable :=
  let g := t.nextGen
  { ofds := fun k => if k == ofdId then { alive := true, generation := g, ownerDomain := ownerDomain } else t.ofds k
    nextGen := g + 1
    interests := t.interests.filter (fun i => i.ofdId != ofdId) }

def epollWakeSweep (t : EpollWaitTable) : List OfdSlot :=
  t.interests.filterMap (epollResolveInterest t)

def EpollGenInvariant (t : EpollWaitTable) : Prop :=
  (∀ id, (t.ofds id).generation < t.nextGen) ∧
  (∀ i, i ∈ t.interests → i.active = true → i.lastSeenGen ≤ (t.ofds i.ofdId).generation)

theorem brace_cve_2019_2215_close_bumps_generation
    (t : EpollWaitTable) (ofdId : Nat) (hinv : EpollGenInvariant t) :
    (t.ofds ofdId).generation < ((epollCloseOfd t ofdId).ofds ofdId).generation := by
  have hlt := hinv.1 ofdId
  simpa [epollCloseOfd] using hlt

theorem brace_cve_2019_2215_close_preserves_gen_invariant
    (t : EpollWaitTable) (ofdId : Nat) (hinv : EpollGenInvariant t) :
    EpollGenInvariant (epollCloseOfd t ofdId) := by
  constructor
  · intro id
    by_cases h : id = ofdId
    · subst h
      simp [epollCloseOfd]
    · simp only [epollCloseOfd, beq_iff_eq, h, ite_false]
      exact Nat.lt_trans (hinv.1 id) (Nat.lt_succ_self t.nextGen)
  · intro i hi hact
    simp only [epollCloseOfd, List.mem_filter, bne_iff_ne, ne_eq] at hi
    rcases hi with ⟨hmem, hne⟩
    simp only [epollCloseOfd, beq_iff_eq, hne, ite_false]
    exact hinv.2 i hmem hact

theorem brace_cve_2019_2215_reopen_strictly_advances_generation
    (t : EpollWaitTable) (ofdId ownerDomain : Nat) (hinv : EpollGenInvariant t) :
    (t.ofds ofdId).generation < ((epollReopenOfd t ofdId ownerDomain).ofds ofdId).generation := by
  have hlt := hinv.1 ofdId
  simpa [epollReopenOfd] using hlt

theorem brace_cve_2019_2215_reopen_preserves_gen_invariant
    (t : EpollWaitTable) (ofdId ownerDomain : Nat) (hinv : EpollGenInvariant t) :
    EpollGenInvariant (epollReopenOfd t ofdId ownerDomain) := by
  constructor
  · intro id
    by_cases h : id = ofdId
    · subst h
      simp [epollReopenOfd]
    · simp only [epollReopenOfd, beq_iff_eq, h, ite_false]
      exact Nat.lt_trans (hinv.1 id) (Nat.lt_succ_self t.nextGen)
  · intro i hi hact
    simp only [epollReopenOfd, List.mem_filter, bne_iff_ne, ne_eq] at hi
    rcases hi with ⟨hmem, hne⟩
    simp only [epollReopenOfd, beq_iff_eq, hne, ite_false]
    exact hinv.2 i hmem hact

theorem brace_cve_2019_2215_add_interest_preserves_gen_invariant
    (t : EpollWaitTable) (ofdId events data : Nat) (et os : Bool) (hinv : EpollGenInvariant t) :
    EpollGenInvariant (epollAddInterest t ofdId events data et os) := by
  unfold epollAddInterest
  split
  · constructor
    · exact hinv.1
    · intro i hi hact
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hmem
      · exact Nat.le_refl _
      · exact hinv.2 i hmem hact
  · exact hinv

theorem brace_cve_2019_2215_stale_interest_never_resolves_after_close
    (t : EpollWaitTable) (i : EpollInterest) :
    epollResolveInterest (epollCloseOfd t i.ofdId) i = none := by
  unfold epollResolveInterest epollCloseOfd
  simp

theorem brace_cve_2019_2215_stale_interest_never_resolves_after_reopen
    (t : EpollWaitTable) (i : EpollInterest) (ownerDomain : Nat)
    (hinv : EpollGenInvariant t)
    (hgen : i.lastSeenGen ≤ (t.ofds i.ofdId).generation) :
    epollResolveInterest (epollReopenOfd t i.ofdId ownerDomain) i = none := by
  have hlt : i.lastSeenGen < t.nextGen := Nat.lt_of_le_of_lt hgen (hinv.1 i.ofdId)
  have hne : t.nextGen ≠ i.lastSeenGen := Nat.ne_of_gt hlt
  unfold epollResolveInterest epollReopenOfd
  simp [hne]

theorem brace_cve_2019_2215_wake_sweep_only_live_matching
    (t : EpollWaitTable) (slot : OfdSlot)
    (hmem : slot ∈ epollWakeSweep t) :
    ∃ i ∈ t.interests,
      i.active = true ∧
      i.ofdId ≠ 0 ∧
      slot = t.ofds i.ofdId ∧
      slot.alive = true ∧
      slot.generation = i.lastSeenGen := by
  simp only [epollWakeSweep, List.mem_filterMap] at hmem
  rcases hmem with ⟨i, hi, hres⟩
  unfold epollResolveInterest at hres
  by_cases hcond : (i.active && i.ofdId != 0) = true
  · simp only [hcond, ite_true] at hres
    by_cases hcond2 : ((t.ofds i.ofdId).alive && (t.ofds i.ofdId).generation == i.lastSeenGen) = true
    · simp only [hcond2, ite_true, Option.some.injEq] at hres
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
      refine ⟨i, hi, hcond.1, hcond.2, hres.symm, ?_, ?_⟩
      · simpa [hres] using hcond2.1
      · simpa [hres] using hcond2.2
    · simp [hcond2] at hres
  · simp [hcond] at hres

theorem brace_immune_cve_2019_2215_bad_binder
    (t : EpollWaitTable) (i : EpollInterest) (newOwner : Nat)
    (hinv : EpollGenInvariant t)
    (hgen : i.lastSeenGen ≤ (t.ofds i.ofdId).generation) :
    epollResolveInterest (epollCloseOfd t i.ofdId) i = none ∧
    epollResolveInterest (epollReopenOfd (epollCloseOfd t i.ofdId) i.ofdId newOwner) i = none ∧
    i ∉ (epollCloseOfd t i.ofdId).interests ∧
    i ∉ (epollReopenOfd (epollCloseOfd t i.ofdId) i.ofdId newOwner).interests := by
  have hcloseInv : EpollGenInvariant (epollCloseOfd t i.ofdId) :=
    brace_cve_2019_2215_close_preserves_gen_invariant t i.ofdId hinv
  have hgenClose : i.lastSeenGen ≤ ((epollCloseOfd t i.ofdId).ofds i.ofdId).generation := by
    have hlt := hinv.1 i.ofdId
    simp only [epollCloseOfd, beq_self_eq_true, ite_true]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt hgen hlt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact brace_cve_2019_2215_stale_interest_never_resolves_after_close t i
  · exact brace_cve_2019_2215_stale_interest_never_resolves_after_reopen (epollCloseOfd t i.ofdId) i newOwner hcloseInv hgenClose
  · simp [epollCloseOfd]
  · simp [epollReopenOfd]

structure BinderServiceEntry where
  active : Bool
  handle : Nat
  handleEpoch : Nat
  ownerDomain : Nat
  dead : Bool
deriving DecidableEq, Repr

structure BinderBufEntry where
  alive : Bool
  epoch : Nat
  ownerDomain : Nat
deriving DecidableEq, Repr

structure BinderParcelMeta where
  senderDomain : Nat
  targetHandle : Nat
  targetEpoch : Nat
  bufId : Nat
  bufEpoch : Nat
  txCode : Nat
  payloadLen : Nat
deriving DecidableEq, Repr

structure BinderRouter where
  services : Nat → BinderServiceEntry
  buffers : Nat → BinderBufEntry
  parcelRing : List BinderParcelMeta
  nextServiceEpoch : Nat
  nextBufEpoch : Nat
  deathNotifs : Nat

def binderResolveParcel (r : BinderRouter) (p : BinderParcelMeta) :
    Option (BinderServiceEntry × BinderBufEntry) :=
  let svc := r.services p.targetHandle
  let buf := r.buffers p.bufId
  if svc.active && !svc.dead && svc.handleEpoch == p.targetEpoch &&
     buf.alive && buf.epoch == p.bufEpoch then
    some (svc, buf)
  else none

def binderUnregisterService (r : BinderRouter) (handle : Nat) : BinderRouter :=
  let ep := r.nextServiceEpoch
  let old := r.services handle
  { r with
    services := fun k => if k == handle then { old with active := true, handle := handle, handleEpoch := ep, dead := true } else r.services k
    parcelRing := r.parcelRing.filter (fun p => p.targetHandle != handle)
    nextServiceEpoch := ep + 1
    deathNotifs := r.deathNotifs + 1 }

def binderReapAndReuseService (r : BinderRouter) (handle newOwner : Nat) : BinderRouter :=
  let ep := r.nextServiceEpoch
  { r with
    services := fun k =>
      if k == handle then
        { active := true, handle := handle, handleEpoch := ep, ownerDomain := newOwner, dead := false }
      else r.services k
    parcelRing := r.parcelRing.filter (fun p => p.targetHandle != handle)
    nextServiceEpoch := ep + 1 }

def binderFreeAndReuseBuf (r : BinderRouter) (bufId newOwner : Nat) : BinderRouter :=
  let ep := r.nextBufEpoch
  { r with
    buffers := fun k =>
      if k == bufId then { alive := true, epoch := ep, ownerDomain := newOwner } else r.buffers k
    parcelRing := r.parcelRing.filter (fun p => p.bufId != bufId)
    nextBufEpoch := ep + 1 }

def binderEnqueueParcel (r : BinderRouter) (p : BinderParcelMeta) : Option BinderRouter :=
  match binderResolveParcel r p with
  | some _ => some { r with parcelRing := p :: r.parcelRing }
  | none => none

def BinderEpochInvariant (r : BinderRouter) : Prop :=
  (∀ h, (r.services h).handleEpoch < r.nextServiceEpoch) ∧
  (∀ b, (r.buffers b).epoch < r.nextBufEpoch) ∧
  (∀ p, p ∈ r.parcelRing →
    (r.services p.targetHandle).active = true ∧
    (r.services p.targetHandle).dead = false ∧
    (r.services p.targetHandle).handleEpoch = p.targetEpoch ∧
    (r.buffers p.bufId).alive = true ∧
    (r.buffers p.bufId).epoch = p.bufEpoch)

theorem brace_cve_2023_20938_unregister_bumps_epoch_and_purges
    (r : BinderRouter) (handle : Nat) (hinv : BinderEpochInvariant r) :
    (r.services handle).handleEpoch < ((binderUnregisterService r handle).services handle).handleEpoch ∧
    ((binderUnregisterService r handle).services handle).dead = true ∧
    (∀ p, p ∈ (binderUnregisterService r handle).parcelRing → p.targetHandle ≠ handle) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [binderUnregisterService] using hinv.1 handle
  · simp [binderUnregisterService]
  · intro p hp
    simp only [binderUnregisterService, List.mem_filter, bne_iff_ne, ne_eq] at hp
    exact hp.2

theorem brace_cve_2023_20938_unregister_preserves_invariant
    (r : BinderRouter) (handle : Nat) (hinv : BinderEpochInvariant r) :
    BinderEpochInvariant (binderUnregisterService r handle) := by
  refine ⟨?_, hinv.2.1, ?_⟩
  · intro h
    by_cases heq : h = handle
    · subst heq
      simp [binderUnregisterService]
    · simp only [binderUnregisterService, beq_iff_eq, heq, ite_false]
      exact Nat.lt_trans (hinv.1 h) (Nat.lt_succ_self r.nextServiceEpoch)
  · intro p hp
    simp only [binderUnregisterService, List.mem_filter, bne_iff_ne, ne_eq] at hp
    rcases hp with ⟨hmem, hne⟩
    simp only [binderUnregisterService, beq_iff_eq, hne, ite_false]
    exact hinv.2.2 p hmem

theorem brace_cve_2023_20938_reuse_service_rejects_old_parcel
    (r : BinderRouter) (p : BinderParcelMeta) (newOwner : Nat)
    (hinv : BinderEpochInvariant r)
    (hep : p.targetEpoch ≤ (r.services p.targetHandle).handleEpoch) :
    binderResolveParcel (binderReapAndReuseService r p.targetHandle newOwner) p = none := by
  have hlt : p.targetEpoch < r.nextServiceEpoch := Nat.lt_of_le_of_lt hep (hinv.1 p.targetHandle)
  have hne : r.nextServiceEpoch ≠ p.targetEpoch := Nat.ne_of_gt hlt
  unfold binderResolveParcel binderReapAndReuseService
  simp [hne]

theorem brace_cve_2023_20938_free_reuse_buf_purges_and_preserves
    (r : BinderRouter) (bufId newOwner : Nat) (hinv : BinderEpochInvariant r) :
    BinderEpochInvariant (binderFreeAndReuseBuf r bufId newOwner) ∧
    (∀ p, p ∈ (binderFreeAndReuseBuf r bufId newOwner).parcelRing → p.bufId ≠ bufId) := by
  refine ⟨⟨hinv.1, ?_, ?_⟩, ?_⟩
  · intro b
    by_cases heq : b = bufId
    · subst heq
      simp [binderFreeAndReuseBuf]
    · simp only [binderFreeAndReuseBuf, beq_iff_eq, heq, ite_false]
      exact Nat.lt_trans (hinv.2.1 b) (Nat.lt_succ_self r.nextBufEpoch)
  · intro p hp
    simp only [binderFreeAndReuseBuf, List.mem_filter, bne_iff_ne, ne_eq] at hp
    rcases hp with ⟨hmem, hne⟩
    simp only [binderFreeAndReuseBuf, beq_iff_eq, hne, ite_false]
    exact hinv.2.2 p hmem
  · intro p hp
    simp only [binderFreeAndReuseBuf, List.mem_filter, bne_iff_ne, ne_eq] at hp
    exact hp.2

theorem brace_cve_2023_20938_enqueue_rejects_dead_or_stale
    (r : BinderRouter) (p : BinderParcelMeta)
    (hbad : (r.services p.targetHandle).dead = true ∨
            (r.services p.targetHandle).handleEpoch ≠ p.targetEpoch ∨
            (r.buffers p.bufId).alive = false ∨
            (r.buffers p.bufId).epoch ≠ p.bufEpoch) :
    binderEnqueueParcel r p = none := by
  unfold binderEnqueueParcel binderResolveParcel
  rcases hbad with hd | hse | ha | hbe
  · simp [hd]
  · simp [hse]
  · simp [ha]
  · simp [hbe]

theorem brace_cve_2023_20938_enqueue_preserves_invariant
    (r r' : BinderRouter) (p : BinderParcelMeta)
    (hinv : BinderEpochInvariant r)
    (hok : binderEnqueueParcel r p = some r') :
    BinderEpochInvariant r' := by
  unfold binderEnqueueParcel binderResolveParcel at hok
  by_cases hc :
      ((r.services p.targetHandle).active && !(r.services p.targetHandle).dead &&
       (r.services p.targetHandle).handleEpoch == p.targetEpoch &&
       (r.buffers p.bufId).alive &&
       (r.buffers p.bufId).epoch == p.bufEpoch) = true
  · simp only [hc, ite_true, Option.some.injEq] at hok
    subst hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    refine ⟨hinv.1, hinv.2.1, ?_⟩
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
    · exact hinv.2.2 q hmem
  · simp [hc] at hok

theorem brace_immune_cve_2023_20938_stale_parcel_purge
    (r : BinderRouter) (p : BinderParcelMeta) (newSvcOwner newBufOwner : Nat)
    (hinv : BinderEpochInvariant r)
    (hsep : p.targetEpoch ≤ (r.services p.targetHandle).handleEpoch)
    (hbep : p.bufEpoch ≤ (r.buffers p.bufId).epoch) :
    let rDead := binderUnregisterService r p.targetHandle
    let rReusedSvc := binderReapAndReuseService rDead p.targetHandle newSvcOwner
    let rReusedBuf := binderFreeAndReuseBuf rReusedSvc p.bufId newBufOwner
    p ∉ rDead.parcelRing ∧
    binderResolveParcel rDead p = none ∧
    binderResolveParcel rReusedSvc p = none ∧
    binderResolveParcel rReusedBuf p = none ∧
    BinderEpochInvariant rReusedBuf := by
  have hinvDead := brace_cve_2023_20938_unregister_preserves_invariant r p.targetHandle hinv
  have hsepDead : p.targetEpoch ≤ ((binderUnregisterService r p.targetHandle).services p.targetHandle).handleEpoch := by
    simp only [binderUnregisterService, beq_self_eq_true, ite_true]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt hsep (hinv.1 p.targetHandle))
  have hinvSvc : BinderEpochInvariant (binderReapAndReuseService (binderUnregisterService r p.targetHandle) p.targetHandle newSvcOwner) := by
    refine ⟨?_, hinvDead.2.1, ?_⟩
    · intro h
      by_cases heq : h = p.targetHandle
      · subst heq
        simp [binderReapAndReuseService]
      · simp only [binderReapAndReuseService, beq_iff_eq, heq, ite_false]
        exact Nat.lt_trans (hinvDead.1 h) (Nat.lt_succ_self _)
    · intro q hq
      simp only [binderReapAndReuseService, List.mem_filter, bne_iff_ne, ne_eq] at hq
      simp only [binderReapAndReuseService, beq_iff_eq, hq.2, ite_false]
      exact hinvDead.2.2 q hq.1
  have hinvBuf := (brace_cve_2023_20938_free_reuse_buf_purges_and_preserves
    (binderReapAndReuseService (binderUnregisterService r p.targetHandle) p.targetHandle newSvcOwner)
    p.bufId newBufOwner hinvSvc).1
  have hltBuf : p.bufEpoch < r.nextBufEpoch := Nat.lt_of_le_of_lt hbep (hinv.2.1 p.bufId)
  have hneBuf : r.nextBufEpoch ≠ p.bufEpoch := Nat.ne_of_gt hltBuf
  refine ⟨?_, ?_, ?_, ?_, hinvBuf⟩
  · simp [binderUnregisterService]
  · unfold binderResolveParcel binderUnregisterService
    simp
  · exact brace_cve_2023_20938_reuse_service_rejects_old_parcel (binderUnregisterService r p.targetHandle) p newSvcOwner hinvDead hsepDead
  · unfold binderResolveParcel binderFreeAndReuseBuf binderReapAndReuseService binderUnregisterService
    simp [hneBuf]

structure AndroidProtFlags where
  read : Bool
  write : Bool
  exec : Bool
deriving DecidableEq, Repr

def protNone : AndroidProtFlags := { read := false, write := false, exec := false }
def protRead : AndroidProtFlags := { read := true, write := false, exec := false }
def protWrite : AndroidProtFlags := { read := false, write := true, exec := false }
def protExec : AndroidProtFlags := { read := false, write := false, exec := true }
def protRW : AndroidProtFlags := { read := true, write := true, exec := false }
def protRX : AndroidProtFlags := { read := true, write := false, exec := true }
def protRWX : AndroidProtFlags := { read := true, write := true, exec := true }

def protToBits (p : AndroidProtFlags) : Nat :=
  (if p.read then 1 else 0) + (if p.write then 2 else 0) + (if p.exec then 4 else 0)

def bitsToProt (n : Nat) : AndroidProtFlags :=
  { read := (n &&& 1) != 0
    write := (n &&& 2) != 0
    exec := (n &&& 4) != 0 }

def protSubset (a b : AndroidProtFlags) : Bool :=
  (!a.read || b.read) && (!a.write || b.write) && (!a.exec || b.exec)

def isValidWxProt (p : AndroidProtFlags) : Bool :=
  !(p.write && p.exec)

inductive MprotectErr where
  | eacces
  | einval
  | enomem
deriving DecidableEq, Repr

structure AndroidVmaEntry where
  active : Bool
  start : Nat
  len : Nat
  prot : AndroidProtFlags
  maxProt : AndroidProtFlags
  isAshmem : Bool
  backingSealed : Bool
deriving DecidableEq, Repr

structure VmaSpace where
  vmas : List AndroidVmaEntry
deriving DecidableEq, Repr

def vmaOverlaps (v : AndroidVmaEntry) (addr len : Nat) : Bool :=
  v.active && (addr < v.start + v.len) && (v.start < addr + len)

def VmaInvariant (s : VmaSpace) : Prop :=
  ∀ v, v ∈ s.vmas → v.active = true →
    protSubset v.prot v.maxProt = true ∧
    isValidWxProt v.prot = true ∧
    isValidWxProt v.maxProt = true

def AshmemSealInvariant (s : VmaSpace) : Prop :=
  ∀ v, v ∈ s.vmas → v.active = true → v.isAshmem = true → v.backingSealed = true →
    v.maxProt.write = false ∧ v.prot.write = false

def vulnMprotect (s : VmaSpace) (addr len : Nat) (newProt : AndroidProtFlags) : VmaSpace :=
  { vmas := s.vmas.map (fun v => if vmaOverlaps v addr len then { v with prot := newProt } else v) }

theorem cve_2020_0041_ashmem_mprotect_vulnerable_witness :
    ∃ (s0 : VmaSpace) (v0 : AndroidVmaEntry),
      v0 ∈ s0.vmas ∧
      VmaInvariant s0 ∧
      AshmemSealInvariant s0 ∧
      ∃ v' ∈ (vulnMprotect s0 v0.start v0.len protRW).vmas,
        v'.backingSealed = true ∧
        v'.maxProt = protRead ∧
        v'.prot.write = true := by
  let v0 : AndroidVmaEntry :=
    { active := true
      start := 65536
      len := 4096
      prot := protRead
      maxProt := protRead
      isAshmem := true
      backingSealed := true }
  let s0 : VmaSpace := { vmas := [v0] }
  refine ⟨s0, v0, ?_, ?_, ?_, ?_⟩
  · simp [s0]
  · intro v hv _
    simp only [s0, List.mem_singleton] at hv
    subst hv
    decide
  · intro v hv _ _ _
    simp only [s0, List.mem_singleton] at hv
    subst hv
    decide
  · refine ⟨{ v0 with prot := protRW }, ?_, rfl, rfl, rfl⟩
    simp [vulnMprotect, s0, vmaOverlaps, v0]

theorem cve_2020_0041_ashmem_wx_escalation_vulnerable_witness :
    ∃ (s0 : VmaSpace) (v0 : AndroidVmaEntry),
      v0 ∈ s0.vmas ∧
      VmaInvariant s0 ∧
      ∃ v' ∈ (vulnMprotect s0 v0.start v0.len protRWX).vmas,
        isValidWxProt v'.prot = false := by
  let v0 : AndroidVmaEntry :=
    { active := true
      start := 65536
      len := 4096
      prot := protRead
      maxProt := protRead
      isAshmem := true
      backingSealed := true }
  let s0 : VmaSpace := { vmas := [v0] }
  refine ⟨s0, v0, ?_, ?_, ?_⟩
  · simp [s0]
  · intro v hv _
    simp only [s0, List.mem_singleton] at hv
    subst hv
    decide
  · refine ⟨{ v0 with prot := protRWX }, ?_, by decide⟩
    simp [vulnMprotect, s0, vmaOverlaps, v0]

def canUpdateVma (v : AndroidVmaEntry) (newProt : AndroidProtFlags) : Bool :=
  protSubset newProt v.maxProt &&
  (!(v.isAshmem && v.backingSealed && newProt.write))

def mprotectMaxU64 : Nat := 18446744073709551615

def braceMprotect (s : VmaSpace) (addr len rawProtBits : Nat) : Except MprotectErr VmaSpace :=
  if len == 0 || rawProtBits > 7 || addr > mprotectMaxU64 || len > mprotectMaxU64 - addr then
    Except.error MprotectErr.einval
  else
    let newProt := bitsToProt rawProtBits
    if !isValidWxProt newProt then
      Except.error MprotectErr.einval
    else
      let overlapping := s.vmas.filter (fun v => vmaOverlaps v addr len)
      if overlapping.isEmpty then
        Except.error MprotectErr.enomem
      else if !overlapping.all (fun v => canUpdateVma v newProt) then
        Except.error MprotectErr.eacces
      else
        Except.ok { vmas := s.vmas.map (fun v => if vmaOverlaps v addr len then { v with prot := newProt } else v) }

def braceAshmemSeal (s : VmaSpace) (addr len : Nat) : VmaSpace :=
  { vmas := s.vmas.map (fun v =>
      if vmaOverlaps v addr len && v.isAshmem then
        { v with
          backingSealed := true
          maxProt := { v.maxProt with write := false }
          prot := { v.prot with write := false } }
      else v) }

theorem brace_cve_2020_0041_prot_subset_refl (p : AndroidProtFlags) :
    protSubset p p = true := by
  cases p with
  | mk r w x => cases r <;> cases w <;> cases x <;> decide

theorem brace_cve_2020_0041_prot_subset_trans (a b c : AndroidProtFlags)
    (hab : protSubset a b = true) (hbc : protSubset b c = true) :
    protSubset a c = true := by
  cases a with
  | mk ar aw ax =>
    cases b with
    | mk br bw bx =>
      cases c with
      | mk cr cw cx =>
        cases ar <;> cases aw <;> cases ax <;>
        cases br <;> cases bw <;> cases bx <;>
        cases cr <;> cases cw <;> cases cx <;> simp_all [protSubset]

theorem brace_cve_2020_0041_prot_bits_roundtrip (p : AndroidProtFlags) :
    bitsToProt (protToBits p) = p := by
  cases p with
  | mk r w x => cases r <;> cases w <;> cases x <;> decide

theorem brace_cve_2020_0041_wx_rejects_write_exec (p : AndroidProtFlags)
    (hw : p.write = true) (hx : p.exec = true) :
    isValidWxProt p = false := by
  simp [isValidWxProt, hw, hx]

theorem brace_cve_2020_0041_mprotect_wx_returns_einval_untouched
    (s : VmaSpace) (addr len rawProtBits : Nat)
    (hwx : isValidWxProt (bitsToProt rawProtBits) = false) :
    braceMprotect s addr len rawProtBits = Except.error MprotectErr.einval := by
  unfold braceMprotect
  by_cases hbad : (len == 0 || rawProtBits > 7 || addr > mprotectMaxU64 || len > mprotectMaxU64 - addr) = true
  · simp [hbad]
  · simp [hbad, hwx]

theorem brace_cve_2020_0041_mprotect_invalid_bits_returns_einval
    (s : VmaSpace) (addr len rawProtBits : Nat)
    (hbad : rawProtBits > 7) :
    braceMprotect s addr len rawProtBits = Except.error MprotectErr.einval := by
  unfold braceMprotect
  have hcond : (len == 0 || rawProtBits > 7 || addr > mprotectMaxU64 || len > mprotectMaxU64 - addr) = true := by
    simp [hbad]
  simp [hcond]

theorem brace_cve_2020_0041_mprotect_exceeds_max_returns_eacces_untouched
    (s : VmaSpace) (addr len rawProtBits : Nat) (v : AndroidVmaEntry)
    (hmem : v ∈ s.vmas)
    (hov : vmaOverlaps v addr len = true)
    (hgt : protSubset (bitsToProt rawProtBits) v.maxProt = false)
    (hlen : len ≠ 0) (hbits : rawProtBits ≤ 7)
    (haddr : addr ≤ mprotectMaxU64) (hnoOvf : len ≤ mprotectMaxU64 - addr)
    (hwx : isValidWxProt (bitsToProt rawProtBits) = true) :
    braceMprotect s addr len rawProtBits = Except.error MprotectErr.eacces := by
  have hnotBad : ¬(len == 0 || rawProtBits > 7 || addr > mprotectMaxU64 || len > mprotectMaxU64 - addr) = true := by
    simp [hlen, Nat.not_lt_of_ge hbits, Nat.not_lt_of_ge haddr, Nat.not_lt_of_ge hnoOvf]
  have hmemOv : v ∈ s.vmas.filter (fun u => vmaOverlaps u addr len) := by
    simp [List.mem_filter, hmem, hov]
  have hnonEmpty : (s.vmas.filter (fun u => vmaOverlaps u addr len)).isEmpty = false := by
    cases hlist : s.vmas.filter (fun u => vmaOverlaps u addr len) with
    | nil => simp [hlist] at hmemOv
    | cons _ _ => rfl
  have hnotAll : (s.vmas.filter (fun u => vmaOverlaps u addr len)).all (fun u => canUpdateVma u (bitsToProt rawProtBits)) = false := by
    cases hall : (s.vmas.filter (fun u => vmaOverlaps u addr len)).all (fun u => canUpdateVma u (bitsToProt rawProtBits)) with
    | false => rfl
    | true =>
        have hv := (List.all_eq_true.mp hall) v hmemOv
        simp [canUpdateVma, hgt] at hv
  unfold braceMprotect
  dsimp only
  simp [hnotBad, hwx, hnonEmpty, hnotAll]

theorem brace_cve_2020_0041_mprotect_sealed_ashmem_write_returns_eacces
    (s : VmaSpace) (addr len rawProtBits : Nat) (v : AndroidVmaEntry)
    (hmem : v ∈ s.vmas)
    (hov : vmaOverlaps v addr len = true)
    (hash : v.isAshmem = true)
    (hseal : v.backingSealed = true)
    (hwr : (bitsToProt rawProtBits).write = true)
    (hlen : len ≠ 0) (hbits : rawProtBits ≤ 7)
    (haddr : addr ≤ mprotectMaxU64) (hnoOvf : len ≤ mprotectMaxU64 - addr)
    (hwx : isValidWxProt (bitsToProt rawProtBits) = true) :
    braceMprotect s addr len rawProtBits = Except.error MprotectErr.eacces := by
  have hnotBad : ¬(len == 0 || rawProtBits > 7 || addr > mprotectMaxU64 || len > mprotectMaxU64 - addr) = true := by
    simp [hlen, Nat.not_lt_of_ge hbits, Nat.not_lt_of_ge haddr, Nat.not_lt_of_ge hnoOvf]
  have hmemOv : v ∈ s.vmas.filter (fun u => vmaOverlaps u addr len) := by
    simp [List.mem_filter, hmem, hov]
  have hnonEmpty : (s.vmas.filter (fun u => vmaOverlaps u addr len)).isEmpty = false := by
    cases hlist : s.vmas.filter (fun u => vmaOverlaps u addr len) with
    | nil => simp [hlist] at hmemOv
    | cons _ _ => rfl
  have hnotAll : (s.vmas.filter (fun u => vmaOverlaps u addr len)).all (fun u => canUpdateVma u (bitsToProt rawProtBits)) = false := by
    cases hall : (s.vmas.filter (fun u => vmaOverlaps u addr len)).all (fun u => canUpdateVma u (bitsToProt rawProtBits)) with
    | false => rfl
    | true =>
        have hv := (List.all_eq_true.mp hall) v hmemOv
        simp [canUpdateVma, hash, hseal, hwr] at hv
  unfold braceMprotect
  dsimp only
  simp [hnotBad, hwx, hnonEmpty, hnotAll]

theorem brace_cve_2020_0041_mprotect_atomic_mixed_overlap_untouched
    (vOk vSealed : AndroidVmaEntry) (addr len : Nat)
    (hovOk : vmaOverlaps vOk addr len = true)
    (hovSealed : vmaOverlaps vSealed addr len = true)
    (hash : vSealed.isAshmem = true)
    (hseal : vSealed.backingSealed = true)
    (hlen : len ≠ 0)
    (haddr : addr ≤ mprotectMaxU64) (hnoOvf : len ≤ mprotectMaxU64 - addr) :
    let s : VmaSpace := { vmas := [vOk, vSealed] }
    vOk ∈ s.vmas.filter (fun u => vmaOverlaps u addr len) ∧
    braceMprotect s addr len (protToBits protRW) = Except.error MprotectErr.eacces := by
  refine ⟨?_, ?_⟩
  · simp [List.mem_filter, hovOk]
  · exact brace_cve_2020_0041_mprotect_sealed_ashmem_write_returns_eacces
      { vmas := [vOk, vSealed] } addr len (protToBits protRW) vSealed
      (by simp) hovSealed hash hseal (by decide) hlen (by decide) haddr hnoOvf (by decide)

theorem braceMprotect_ok_elim
    (s s' : VmaSpace) (addr len rawProtBits : Nat)
    (hok : braceMprotect s addr len rawProtBits = Except.ok s') :
    isValidWxProt (bitsToProt rawProtBits) = true ∧
    (s.vmas.filter (fun v => vmaOverlaps v addr len)).all
      (fun v => canUpdateVma v (bitsToProt rawProtBits)) = true ∧
    s' = { vmas := s.vmas.map (fun v => if vmaOverlaps v addr len then { v with prot := bitsToProt rawProtBits } else v) } := by
  unfold braceMprotect at hok
  by_cases hbad : (len == 0 || rawProtBits > 7 || addr > mprotectMaxU64 || len > mprotectMaxU64 - addr) = true
  · simp [hbad] at hok
  · simp only [hbad, Bool.false_eq_true, ite_false] at hok
    by_cases hwx : isValidWxProt (bitsToProt rawProtBits) = true
    · simp only [hwx, Bool.not_true, Bool.false_eq_true, ite_false] at hok
      by_cases hemp : (s.vmas.filter (fun v => vmaOverlaps v addr len)).isEmpty = true
      · simp [hemp] at hok
      · simp only [hemp, Bool.false_eq_true, ite_false] at hok
        by_cases hall : (s.vmas.filter (fun v => vmaOverlaps v addr len)).all (fun v => canUpdateVma v (bitsToProt rawProtBits)) = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at hok
          exact ⟨hwx, hall, hok.symm⟩
        · have hallF : (s.vmas.filter (fun v => vmaOverlaps v addr len)).all (fun v => canUpdateVma v (bitsToProt rawProtBits)) = false := by
            cases h : (s.vmas.filter (fun v => vmaOverlaps v addr len)).all (fun v => canUpdateVma v (bitsToProt rawProtBits)) <;> simp_all
          simp [hallF] at hok
    · have hwxF : isValidWxProt (bitsToProt rawProtBits) = false := by
        cases h : isValidWxProt (bitsToProt rawProtBits) <;> simp_all
      simp [hwxF] at hok

theorem brace_cve_2020_0041_mprotect_preserves_vma_invariant
    (s s' : VmaSpace) (addr len rawProtBits : Nat)
    (hinv : VmaInvariant s)
    (hok : braceMprotect s addr len rawProtBits = Except.ok s') :
    VmaInvariant s' := by
  rcases braceMprotect_ok_elim s s' addr len rawProtBits hok with ⟨hwxTrue, hallTrue, rfl⟩
  intro v' hv' hact'
  simp only [List.mem_map] at hv'
  rcases hv' with ⟨v, hv, rfl⟩
  by_cases hov : vmaOverlaps v addr len = true
  · simp only [hov, ite_true] at hact' ⊢
    have hmemOv : v ∈ s.vmas.filter (fun u => vmaOverlaps u addr len) := by
      simp [List.mem_filter, hv, hov]
    have hcan := (List.all_eq_true.mp hallTrue) v hmemOv
    simp only [canUpdateVma, Bool.and_eq_true] at hcan
    exact ⟨hcan.1, hwxTrue, (hinv v hv hact').2.2⟩
  · simp only [hov, Bool.false_eq_true, ite_false] at hact' ⊢
    exact hinv v hv hact'

theorem brace_cve_2020_0041_mprotect_preserves_seal_invariant
    (s s' : VmaSpace) (addr len rawProtBits : Nat)
    (hsealInv : AshmemSealInvariant s)
    (hok : braceMprotect s addr len rawProtBits = Except.ok s') :
    AshmemSealInvariant s' := by
  rcases braceMprotect_ok_elim s s' addr len rawProtBits hok with ⟨_, hallTrue, rfl⟩
  intro v' hv' hact' hash' hsealed'
  simp only [List.mem_map] at hv'
  rcases hv' with ⟨v, hv, rfl⟩
  by_cases hov : vmaOverlaps v addr len = true
  · simp only [hov, ite_true] at hact' hash' hsealed' ⊢
    have hmemOv : v ∈ s.vmas.filter (fun u => vmaOverlaps u addr len) := by
      simp [List.mem_filter, hv, hov]
    have hcan := (List.all_eq_true.mp hallTrue) v hmemOv
    simp only [canUpdateVma, Bool.and_eq_true, Bool.not_eq_true'] at hcan
    have hnoWrite : (bitsToProt rawProtBits).write = false := by
      have h := hcan.2
      simp [hash', hsealed'] at h
      exact h
    exact ⟨(hsealInv v hv hact' hash' hsealed').1, hnoWrite⟩
  · simp only [hov, Bool.false_eq_true, ite_false] at hact' hash' hsealed' ⊢
    exact hsealInv v hv hact' hash' hsealed'

theorem brace_cve_2020_0041_mprotect_never_mutates_max_prot
    (s s' : VmaSpace) (addr len rawProtBits : Nat)
    (hok : braceMprotect s addr len rawProtBits = Except.ok s') :
    s'.vmas.map (fun v => v.maxProt) = s.vmas.map (fun v => v.maxProt) := by
  rcases braceMprotect_ok_elim s s' addr len rawProtBits hok with ⟨_, _, rfl⟩
  simp only [List.map_map]
  congr 1
  funext v
  by_cases h : vmaOverlaps v addr len = true <;> simp [h]

theorem brace_cve_2020_0041_mprotect_never_unseals_ashmem
    (s s' : VmaSpace) (addr len rawProtBits : Nat)
    (hok : braceMprotect s addr len rawProtBits = Except.ok s') :
    s'.vmas.map (fun v => v.backingSealed) = s.vmas.map (fun v => v.backingSealed) := by
  rcases braceMprotect_ok_elim s s' addr len rawProtBits hok with ⟨_, _, rfl⟩
  simp only [List.map_map]
  congr 1
  funext v
  by_cases h : vmaOverlaps v addr len = true <;> simp [h]

theorem brace_cve_2020_0041_seal_clears_write_preserves_invariants
    (s : VmaSpace) (addr len : Nat)
    (hinv : VmaInvariant s) (hseal : AshmemSealInvariant s) :
    VmaInvariant (braceAshmemSeal s addr len) ∧
    AshmemSealInvariant (braceAshmemSeal s addr len) := by
  constructor
  · intro v' hv' hact'
    simp only [braceAshmemSeal, List.mem_map] at hv'
    rcases hv' with ⟨v, hv, rfl⟩
    by_cases hcond : (vmaOverlaps v addr len && v.isAshmem) = true
    · simp only [hcond, ite_true] at hact' ⊢
      have old := hinv v hv hact'
      refine ⟨?_, ?_, ?_⟩
      · have hs := old.1
        cases vp : v.prot with
        | mk r w x =>
          cases vm : v.maxProt with
          | mk mr mw mx =>
            simp only [vp, vm, protSubset, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs ⊢
            exact ⟨⟨hs.1.1, Or.inl trivial⟩, hs.2⟩
      · simp [isValidWxProt]
      · simp [isValidWxProt]
    · have hcondF : (vmaOverlaps v addr len && v.isAshmem) = false := by
        cases h : (vmaOverlaps v addr len && v.isAshmem) <;> simp_all
      simp only [hcondF, Bool.false_eq_true, ite_false] at hact' ⊢
      exact hinv v hv hact'
  · intro v' hv' hact' hash' hsealed'
    simp only [braceAshmemSeal, List.mem_map] at hv'
    rcases hv' with ⟨v, hv, rfl⟩
    by_cases hcond : (vmaOverlaps v addr len && v.isAshmem) = true
    · simp only [hcond, ite_true]
      exact ⟨trivial, trivial⟩
    · have hcondF : (vmaOverlaps v addr len && v.isAshmem) = false := by
        cases h : (vmaOverlaps v addr len && v.isAshmem) <;> simp_all
      simp only [hcondF, Bool.false_eq_true, ite_false] at hact' hash' hsealed' ⊢
      exact hseal v hv hact' hash' hsealed'

theorem brace_immune_cve_2020_0041_cap_bounded_mprotect
    (s s' : VmaSpace) (addr len rawProtBits : Nat)
    (hinv : VmaInvariant s) (hseal : AshmemSealInvariant s)
    (hok : braceMprotect s addr len rawProtBits = Except.ok s') :
    VmaInvariant s' ∧
    AshmemSealInvariant s' ∧
    s'.vmas.map (fun v => v.maxProt) = s.vmas.map (fun v => v.maxProt) ∧
    (∀ v' ∈ s'.vmas, v'.active = true → isValidWxProt v'.prot = true) := by
  have hinv' := brace_cve_2020_0041_mprotect_preserves_vma_invariant s s' addr len rawProtBits hinv hok
  have hseal' := brace_cve_2020_0041_mprotect_preserves_seal_invariant s s' addr len rawProtBits hseal hok
  have hmax := brace_cve_2020_0041_mprotect_never_mutates_max_prot s s' addr len rawProtBits hok
  refine ⟨hinv', hseal', hmax, ?_⟩
  intro v' hv' hact'
  exact (hinv' v' hv' hact').2.1

def vulnTx3gAlloc32 (chunkSize : BitVec 32) : BitVec 32 :=
  chunkSize + BitVec.ofNat 32 16

def vulnTx3gCheck32 (chunkSize totalBytes : BitVec 32) : Bool :=
  vulnTx3gAlloc32 chunkSize ≤ totalBytes

def vulnTx3gAlloc64 (chunkSize : BitVec 64) : BitVec 64 :=
  chunkSize + BitVec.ofNat 64 16

def vulnTx3gCheck64 (chunkSize totalBytes : BitVec 64) : Bool :=
  vulnTx3gAlloc64 chunkSize ≤ totalBytes

def vulnStscSize32 (entryCount : BitVec 32) : BitVec 32 :=
  entryCount * BitVec.ofNat 32 12 + BitVec.ofNat 32 8

def vulnStscCheck32 (entryCount totalBytes : BitVec 32) : Bool :=
  vulnStscSize32 entryCount ≤ totalBytes

theorem cve_2015_1538_stagefright_vulnerable_witness :
    ∃ (chunkSize totalBytes : BitVec 32),
      vulnTx3gCheck32 chunkSize totalBytes = true ∧
      chunkSize.toNat + 16 > totalBytes.toNat := by
  refine ⟨BitVec.ofNat 32 4294967288, BitVec.ofNat 32 256, ?_, ?_⟩
  · decide
  · decide

theorem cve_2015_1538_stagefright_bv64_vulnerable_witness :
    ∃ (chunkSize totalBytes : BitVec 64),
      vulnTx3gCheck64 chunkSize totalBytes = true ∧
      chunkSize.toNat + 16 > totalBytes.toNat := by
  refine ⟨BitVec.ofNat 64 18446744073709551608, BitVec.ofNat 64 256, ?_, ?_⟩
  · decide
  · decide

theorem cve_2015_1538_stsc_mul_overflow_vulnerable_witness :
    ∃ (entryCount totalBytes : BitVec 32),
      vulnStscCheck32 entryCount totalBytes = true ∧
      entryCount.toNat * 12 + 8 > totalBytes.toNat := by
  refine ⟨BitVec.ofNat 32 357913941, BitVec.ofNat 32 128, ?_, ?_⟩
  · decide
  · decide

def checkedAtomParse (cursor totalBytes headerSize chunkSize : Nat) : Option (Nat × Nat) :=
  if cursor ≤ totalBytes then
    let remAfterCursor := totalBytes - cursor
    if headerSize ≤ remAfterCursor then
      let remAfterHeader := remAfterCursor - headerSize
      if chunkSize ≤ remAfterHeader then
        some (cursor + headerSize, cursor + headerSize + chunkSize)
      else none
    else none
  else none

def checkedAtomParse32 (cursor totalBytes headerSize chunkSize : BitVec 32) : Option (BitVec 32 × BitVec 32) :=
  if cursor ≤ totalBytes then
    let remAfterCursor := totalBytes - cursor
    if headerSize ≤ remAfterCursor then
      let remAfterHeader := remAfterCursor - headerSize
      if chunkSize ≤ remAfterHeader then
        some (cursor + headerSize, cursor + headerSize + chunkSize)
      else none
    else none
  else none

def checkedAtomParse64 (cursor totalBytes headerSize chunkSize : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if cursor ≤ totalBytes then
    let remAfterCursor := totalBytes - cursor
    if headerSize ≤ remAfterCursor then
      let remAfterHeader := remAfterCursor - headerSize
      if chunkSize ≤ remAfterHeader then
        some (cursor + headerSize, cursor + headerSize + chunkSize)
      else none
    else none
  else none

def checkedStscTableSize (remBytes headerSize entryCount entryStride : Nat) : Option Nat :=
  if entryStride > 0 && headerSize ≤ remBytes then
    let avail := remBytes - headerSize
    if entryCount ≤ avail / entryStride then
      some (headerSize + entryCount * entryStride)
    else none
  else none

theorem brace_cve_2015_1538_checked_parse_sound
    (cursor totalBytes headerSize chunkSize pStart pEnd : Nat)
    (h : checkedAtomParse cursor totalBytes headerSize chunkSize = some (pStart, pEnd)) :
    pStart = cursor + headerSize ∧
    pEnd = cursor + headerSize + chunkSize ∧
    pStart ≤ pEnd ∧
    pEnd ≤ totalBytes := by
  unfold checkedAtomParse at h
  by_cases hc : cursor ≤ totalBytes
  · simp only [hc, ite_true] at h
    by_cases hh : headerSize ≤ totalBytes - cursor
    · simp only [hh, ite_true] at h
      by_cases hk : chunkSize ≤ totalBytes - cursor - headerSize
      · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hs, he⟩
        refine ⟨hs.symm, he.symm, ?_, ?_⟩
        · omega
        · omega
      · simp [hk] at h
    · simp [hh] at h
  · simp [hc] at h

theorem brace_cve_2015_1538_checked_parse_payload_in_bounds
    (cursor totalBytes headerSize chunkSize pStart pEnd : Nat)
    (h : checkedAtomParse cursor totalBytes headerSize chunkSize = some (pStart, pEnd)) :
    cursor ≤ pStart ∧ pStart ≤ pEnd ∧ pEnd ≤ totalBytes := by
  have hs := brace_cve_2015_1538_checked_parse_sound cursor totalBytes headerSize chunkSize pStart pEnd h
  omega

theorem brace_cve_2015_1538_checked_parse_byte_offset_lt_total
    (cursor totalBytes headerSize chunkSize pStart pEnd off : Nat)
    (h : checkedAtomParse cursor totalBytes headerSize chunkSize = some (pStart, pEnd))
    (hoff : off < chunkSize) :
    pStart + off < totalBytes := by
  have hs := brace_cve_2015_1538_checked_parse_sound cursor totalBytes headerSize chunkSize pStart pEnd h
  omega

theorem brace_cve_2015_1538_checked_parse_rejects_tx3g_wrap32 :
    checkedAtomParse 0 256 16 4294967288 = none := by
  decide

theorem brace_cve_2015_1538_checked_parse32_no_wraparound
    (cursor totalBytes headerSize chunkSize pStart pEnd : BitVec 32)
    (h : checkedAtomParse32 cursor totalBytes headerSize chunkSize = some (pStart, pEnd)) :
    pStart.toNat = cursor.toNat + headerSize.toNat ∧
    pEnd.toNat = cursor.toNat + headerSize.toNat + chunkSize.toNat ∧
    pEnd.toNat ≤ totalBytes.toNat := by
  unfold checkedAtomParse32 at h
  by_cases hc : cursor ≤ totalBytes
  · simp only [hc, ite_true] at h
    have hcNat : cursor.toNat ≤ totalBytes.toNat := BitVec.le_def.mp hc
    have hsub1 : (totalBytes - cursor).toNat = totalBytes.toNat - cursor.toNat := by
      rw [BitVec.toNat_sub_of_le hc]
    by_cases hh : headerSize ≤ totalBytes - cursor
    · simp only [hh, ite_true] at h
      have hhNat : headerSize.toNat ≤ totalBytes.toNat - cursor.toNat := by
        have := BitVec.le_def.mp hh
        rw [hsub1] at this
        exact this
      have hsub2 : (totalBytes - cursor - headerSize).toNat = totalBytes.toNat - cursor.toNat - headerSize.toNat := by
        rw [BitVec.toNat_sub_of_le hh, hsub1]
      by_cases hk : chunkSize ≤ totalBytes - cursor - headerSize
      · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hs, he⟩
        have hkNat : chunkSize.toNat ≤ totalBytes.toNat - cursor.toNat - headerSize.toNat := by
          have := BitVec.le_def.mp hk
          rw [hsub2] at this
          exact this
        have htotLt : totalBytes.toNat < 2 ^ 32 := totalBytes.isLt
        have hadd1 : (cursor + headerSize).toNat = cursor.toNat + headerSize.toNat := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hadd2 : (cursor + headerSize + chunkSize).toNat = cursor.toNat + headerSize.toNat + chunkSize.toNat := by
          rw [BitVec.toNat_add, hadd1]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [← hs, hadd1]
        · rw [← he, hadd2]
        · rw [← he, hadd2]; omega
      · simp [hk] at h
    · simp [hh] at h
  · simp [hc] at h

theorem brace_cve_2015_1538_checked_parse32_rejects_wrap_witness :
    checkedAtomParse32 (BitVec.ofNat 32 0) (BitVec.ofNat 32 256) (BitVec.ofNat 32 16) (BitVec.ofNat 32 4294967288) = none := by
  decide

theorem brace_cve_2015_1538_checked_parse64_no_wraparound
    (cursor totalBytes headerSize chunkSize pStart pEnd : BitVec 64)
    (h : checkedAtomParse64 cursor totalBytes headerSize chunkSize = some (pStart, pEnd)) :
    pStart.toNat = cursor.toNat + headerSize.toNat ∧
    pEnd.toNat = cursor.toNat + headerSize.toNat + chunkSize.toNat ∧
    pEnd.toNat ≤ totalBytes.toNat := by
  unfold checkedAtomParse64 at h
  by_cases hc : cursor ≤ totalBytes
  · simp only [hc, ite_true] at h
    have hcNat : cursor.toNat ≤ totalBytes.toNat := BitVec.le_def.mp hc
    have hsub1 : (totalBytes - cursor).toNat = totalBytes.toNat - cursor.toNat := by
      rw [BitVec.toNat_sub_of_le hc]
    by_cases hh : headerSize ≤ totalBytes - cursor
    · simp only [hh, ite_true] at h
      have hhNat : headerSize.toNat ≤ totalBytes.toNat - cursor.toNat := by
        have := BitVec.le_def.mp hh
        rw [hsub1] at this
        exact this
      have hsub2 : (totalBytes - cursor - headerSize).toNat = totalBytes.toNat - cursor.toNat - headerSize.toNat := by
        rw [BitVec.toNat_sub_of_le hh, hsub1]
      by_cases hk : chunkSize ≤ totalBytes - cursor - headerSize
      · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hs, he⟩
        have hkNat : chunkSize.toNat ≤ totalBytes.toNat - cursor.toNat - headerSize.toNat := by
          have := BitVec.le_def.mp hk
          rw [hsub2] at this
          exact this
        have htotLt : totalBytes.toNat < 2 ^ 64 := totalBytes.isLt
        have hadd1 : (cursor + headerSize).toNat = cursor.toNat + headerSize.toNat := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hadd2 : (cursor + headerSize + chunkSize).toNat = cursor.toNat + headerSize.toNat + chunkSize.toNat := by
          rw [BitVec.toNat_add, hadd1]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [← hs, hadd1]
        · rw [← he, hadd2]
        · rw [← he, hadd2]; omega
      · simp [hk] at h
    · simp [hh] at h
  · simp [hc] at h

theorem brace_cve_2015_1538_checked_stsc_no_mul_overflow
    (remBytes headerSize entryCount entryStride totalSize : Nat)
    (h : checkedStscTableSize remBytes headerSize entryCount entryStride = some totalSize) :
    totalSize = headerSize + entryCount * entryStride ∧
    totalSize ≤ remBytes := by
  unfold checkedStscTableSize at h
  by_cases hc : (entryStride > 0 && headerSize ≤ remBytes) = true
  · simp only [hc, ite_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hk : entryCount ≤ (remBytes - headerSize) / entryStride
    · simp only [hk, ite_true, Option.some.injEq] at h
      have hmul : entryCount * entryStride ≤ remBytes - headerSize := by
        exact (Nat.le_div_iff_mul_le hc.1).mp hk
      refine ⟨h.symm, ?_⟩
      omega
    · simp [hk] at h
  · simp [hc] at h

theorem brace_cve_2015_1538_checked_stsc_rejects_wrap_witness :
    checkedStscTableSize 128 8 357913941 12 = none := by
  decide

theorem brace_cve_2015_1538_checked_header_exceeds_rem_none
    (cursor totalBytes headerSize chunkSize : Nat)
    (h : totalBytes - cursor < headerSize) :
    checkedAtomParse cursor totalBytes headerSize chunkSize = none := by
  unfold checkedAtomParse
  by_cases hc : cursor ≤ totalBytes
  · have hnot : ¬(headerSize ≤ totalBytes - cursor) := Nat.not_le_of_gt h
    simp [hc, hnot]
  · simp [hc]

theorem brace_cve_2015_1538_checked_cursor_past_total_none
    (cursor totalBytes headerSize chunkSize : Nat)
    (h : totalBytes < cursor) :
    checkedAtomParse cursor totalBytes headerSize chunkSize = none := by
  unfold checkedAtomParse
  have hnot : ¬(cursor ≤ totalBytes) := Nat.not_le_of_gt h
  simp [hnot]

structure MediaSandboxState where
  el1KernelMem : Nat → Nat
  el0MediaMem : Nat → Nat
  mediaCapEl1Write : Bool
  mediaCapEl1Read : Bool
  mediaFaulted : Bool
  mediaExitCode : Nat

def MediaSandboxInvariant (s : MediaSandboxState) : Prop :=
  s.mediaCapEl1Write = false ∧ s.mediaCapEl1Read = false

def mediaSandboxStep (s : MediaSandboxState)
    (cursor totalBytes headerSize chunkSize off writeVal : Nat) : MediaSandboxState :=
  match checkedAtomParse cursor totalBytes headerSize chunkSize with
  | none => { s with mediaFaulted := true, mediaExitCode := 1 }
  | some (pStart, _) =>
      if off < chunkSize then
        { s with el0MediaMem := fun k => if k == pStart + off then writeVal else s.el0MediaMem k }
      else
        { s with mediaFaulted := true, mediaExitCode := 2 }

theorem brace_cve_2015_1538_sandbox_fault_preserves_el1
    (s : MediaSandboxState) (cursor totalBytes headerSize chunkSize off writeVal : Nat)
    (hfail : checkedAtomParse cursor totalBytes headerSize chunkSize = none) :
    let s' := mediaSandboxStep s cursor totalBytes headerSize chunkSize off writeVal
    s'.el1KernelMem = s.el1KernelMem ∧ s'.mediaFaulted = true ∧ s'.mediaExitCode = 1 := by
  simp [mediaSandboxStep, hfail]

theorem brace_cve_2015_1538_sandbox_step_preserves_el1_and_inv
    (s : MediaSandboxState) (cursor totalBytes headerSize chunkSize off writeVal : Nat)
    (hinv : MediaSandboxInvariant s) :
    let s' := mediaSandboxStep s cursor totalBytes headerSize chunkSize off writeVal
    s'.el1KernelMem = s.el1KernelMem ∧ MediaSandboxInvariant s' := by
  unfold mediaSandboxStep
  cases h : checkedAtomParse cursor totalBytes headerSize chunkSize with
  | none => exact ⟨rfl, hinv⟩
  | some pair =>
      cases pair with
      | mk pStart pEnd =>
          by_cases hoff : off < chunkSize
          · simp only [hoff, ite_true]
            exact ⟨trivial, hinv⟩
          · simp only [hoff, ite_false]
            exact ⟨trivial, hinv⟩

theorem brace_immune_cve_2015_1538_checked_atom_parse
    (s : MediaSandboxState)
    (cursor totalBytes headerSize chunkSize off writeVal : Nat)
    (hinv : MediaSandboxInvariant s) :
    let s' := mediaSandboxStep s cursor totalBytes headerSize chunkSize off writeVal
    s'.el1KernelMem = s.el1KernelMem ∧
    MediaSandboxInvariant s' ∧
    (∀ pStart pEnd,
      checkedAtomParse cursor totalBytes headerSize chunkSize = some (pStart, pEnd) →
      cursor ≤ pStart ∧ pStart ≤ pEnd ∧ pEnd ≤ totalBytes ∧
      (off < chunkSize → pStart + off < totalBytes)) := by
  have hstep := brace_cve_2015_1538_sandbox_step_preserves_el1_and_inv s cursor totalBytes headerSize chunkSize off writeVal hinv
  refine ⟨hstep.1, hstep.2, ?_⟩
  intro pStart pEnd hp
  have hb := brace_cve_2015_1538_checked_parse_payload_in_bounds cursor totalBytes headerSize chunkSize pStart pEnd hp
  refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
  intro hoff
  exact brace_cve_2015_1538_checked_parse_byte_offset_lt_total cursor totalBytes headerSize chunkSize pStart pEnd off hp hoff

inductive FrameState where
  | free
  | ownedByAppA
  | quarantined
  | ownedByAppB
deriving DecidableEq, Repr

inductive AndroidDomainId where
  | appA
  | appB
deriving DecidableEq, Repr

structure DmaFrame where
  frameId : Nat
  state : FrameState
  owner : Option AndroidDomainId
  grantEpoch : Nat
  smmuUnmapped : Bool
  cfgiEpoch : Nat
  tlbiEpoch : Nat
  atcEpoch : Nat
  hasAts : Bool
deriving DecidableEq, Repr

structure IotlbEntry where
  valid : Bool
  sid : Nat
  targetFrame : Nat
  grantEpoch : Nat
  writable : Bool
deriving DecidableEq, Repr

structure SmmuEpochState where
  currentEpoch : Nat
  syncedEpoch : Nat
  gerror : Bool
  frames : Nat → DmaFrame
  iotlb : List IotlbEntry
  memValue : Nat → Nat
  corruptedAppB : Bool

def vulnEarlyReclaimAndAllocB (s : SmmuEpochState) (fId : Nat) : SmmuEpochState :=
  let old := s.frames fId
  { s with
    frames := fun k => if k == fId then { old with state := FrameState.ownedByAppB, owner := some AndroidDomainId.appB } else s.frames k }

def vulnPeripheralDmaWrite (s : SmmuEpochState) (e : IotlbEntry) (attackerVal : Nat) : SmmuEpochState :=
  if e ∈ s.iotlb && e.valid && e.writable then
    let f := s.frames e.targetFrame
    { s with
      memValue := fun k => if k == e.targetFrame then attackerVal else s.memValue k
      corruptedAppB := s.corruptedAppB || (f.state == FrameState.ownedByAppB) }
  else s

def vulnPeripheralDmaRead (s : SmmuEpochState) (e : IotlbEntry) : Option Nat :=
  if e ∈ s.iotlb && e.valid then some (s.memValue e.targetFrame) else none

theorem cve_2019_3010_early_dma_reclaim_vulnerable_witness :
    ∃ (s0 : SmmuEpochState) (e : IotlbEntry),
      e ∈ s0.iotlb ∧
      s0.corruptedAppB = false ∧
      let sAlloc := vulnEarlyReclaimAndAllocB s0 e.targetFrame
      (sAlloc.frames e.targetFrame).state = FrameState.ownedByAppB ∧
      (vulnPeripheralDmaWrite sAlloc e 3735928559).corruptedAppB = true ∧
      (vulnPeripheralDmaWrite sAlloc e 3735928559).memValue e.targetFrame = 3735928559 := by
  let e : IotlbEntry := { valid := true, sid := 5, targetFrame := 12, grantEpoch := 1, writable := true }
  let s0 : SmmuEpochState :=
    { currentEpoch := 1
      syncedEpoch := 0
      gerror := false
      frames := fun k =>
        { frameId := k
          state := FrameState.ownedByAppA
          owner := some AndroidDomainId.appA
          grantEpoch := 1
          smmuUnmapped := false
          cfgiEpoch := 0
          tlbiEpoch := 0
          atcEpoch := 0
          hasAts := false }
      iotlb := [e]
      memValue := fun _ => 100
      corruptedAppB := false }
  refine ⟨s0, e, ?_, rfl, ?_, ?_, ?_⟩
  · simp [s0]
  · simp [vulnEarlyReclaimAndAllocB, s0, e]
  · simp [vulnPeripheralDmaWrite, vulnEarlyReclaimAndAllocB, s0, e]
  · simp [vulnPeripheralDmaWrite, vulnEarlyReclaimAndAllocB, s0, e]

theorem cve_2019_3010_early_dma_read_vulnerable_witness :
    ∃ (s0 : SmmuEpochState) (e : IotlbEntry),
      e ∈ s0.iotlb ∧
      let sAlloc := vulnEarlyReclaimAndAllocB s0 e.targetFrame
      (sAlloc.frames e.targetFrame).state = FrameState.ownedByAppB ∧
      vulnPeripheralDmaRead sAlloc e = some 424242 := by
  let e : IotlbEntry := { valid := true, sid := 5, targetFrame := 12, grantEpoch := 1, writable := false }
  let s0 : SmmuEpochState :=
    { currentEpoch := 1
      syncedEpoch := 0
      gerror := false
      frames := fun k =>
        { frameId := k
          state := FrameState.ownedByAppA
          owner := some AndroidDomainId.appA
          grantEpoch := 1
          smmuUnmapped := false
          cfgiEpoch := 0
          tlbiEpoch := 0
          atcEpoch := 0
          hasAts := false }
      iotlb := [e]
      memValue := fun _ => 424242
      corruptedAppB := false }
  refine ⟨s0, e, ?_, ?_, ?_⟩
  · simp [s0]
  · simp [vulnEarlyReclaimAndAllocB, s0, e]
  · simp [vulnPeripheralDmaRead, vulnEarlyReclaimAndAllocB, s0, e]

def maxInvEpoch (f : DmaFrame) : Nat :=
  max f.cfgiEpoch (max f.tlbiEpoch (if f.hasAts then f.atcEpoch else 0))

def entryInvalidatedAt (s : SmmuEpochState) (e : IotlbEntry) : Bool :=
  let f := s.frames e.targetFrame
  f.smmuUnmapped &&
  (f.cfgiEpoch ≥ e.grantEpoch) &&
  (f.tlbiEpoch ≥ e.grantEpoch) &&
  (!f.hasAts || f.atcEpoch ≥ e.grantEpoch) &&
  (s.currentEpoch ≥ e.grantEpoch) &&
  (s.currentEpoch ≥ maxInvEpoch f)

def reclaimSafe (s : SmmuEpochState) (f : DmaFrame) : Bool :=
  !s.gerror &&
  (f.state == FrameState.quarantined) &&
  f.smmuUnmapped &&
  (f.cfgiEpoch ≥ f.grantEpoch) &&
  (f.tlbiEpoch ≥ f.grantEpoch) &&
  (!f.hasAts || f.atcEpoch ≥ f.grantEpoch) &&
  (s.syncedEpoch ≥ f.grantEpoch) &&
  (s.syncedEpoch ≥ maxInvEpoch f)

def braceDmaGrantAppA (s : SmmuEpochState) (fId sid : Nat) (writable : Bool) : SmmuEpochState :=
  let f := s.frames fId
  if f.state == FrameState.free then
    let ep := s.currentEpoch + 1
    let e : IotlbEntry := { valid := true, sid := sid, targetFrame := fId, grantEpoch := ep, writable := writable }
    { s with
      currentEpoch := ep
      frames := fun k =>
        if k == fId then
          { f with
            state := FrameState.ownedByAppA
            owner := some AndroidDomainId.appA
            grantEpoch := ep
            smmuUnmapped := false }
        else s.frames k
      iotlb := e :: s.iotlb }
  else s

def braceDmaReleaseToQuarantine (s : SmmuEpochState) (fId : Nat) : SmmuEpochState :=
  let f := s.frames fId
  if f.state == FrameState.ownedByAppA then
    { s with
      frames := fun k =>
        if k == fId then
          { f with state := FrameState.quarantined, owner := none }
        else s.frames k }
  else s

def braceSmmuUnmapAndInvalidate (s : SmmuEpochState) (fId : Nat) : SmmuEpochState :=
  let f := s.frames fId
  if f.state == FrameState.quarantined then
    let ep := s.currentEpoch + 1
    { s with
      currentEpoch := ep
      frames := fun k =>
        if k == fId then
          { f with
            smmuUnmapped := true
            cfgiEpoch := ep
            tlbiEpoch := ep
            atcEpoch := ep }
        else s.frames k }
  else s

def braceSmmuCmdSync (s : SmmuEpochState) : SmmuEpochState :=
  if !s.gerror then
    { s with
      syncedEpoch := s.currentEpoch
      iotlb := s.iotlb.filter (fun e => !(e.valid && entryInvalidatedAt s e)) }
  else s

def braceReclaimToFree (s : SmmuEpochState) (fId : Nat) : SmmuEpochState :=
  let f := s.frames fId
  if reclaimSafe s f then
    { s with
      frames := fun k =>
        if k == fId then
          { f with state := FrameState.free, owner := none }
        else s.frames k }
  else s

def braceAllocToAppB (s : SmmuEpochState) (fId : Nat) : SmmuEpochState :=
  let f := s.frames fId
  if f.state == FrameState.free then
    { s with
      frames := fun k =>
        if k == fId then
          { f with state := FrameState.ownedByAppB, owner := some AndroidDomainId.appB }
        else s.frames k }
  else s

def bracePeripheralDmaWrite (s : SmmuEpochState) (e : IotlbEntry) (val : Nat) : SmmuEpochState :=
  if e ∈ s.iotlb && e.valid && e.writable then
    let f := s.frames e.targetFrame
    if f.state == FrameState.ownedByAppB || f.state == FrameState.free then s
    else { s with memValue := fun k => if k == e.targetFrame then val else s.memValue k }
  else s

def bracePeripheralDmaRead (s : SmmuEpochState) (e : IotlbEntry) : Option Nat :=
  if e ∈ s.iotlb && e.valid then
    let f := s.frames e.targetFrame
    if f.state == FrameState.ownedByAppB || f.state == FrameState.free then none
    else some (s.memValue e.targetFrame)
  else none

def SmmuQuarantineInvariant (s : SmmuEpochState) : Prop :=
  s.syncedEpoch ≤ s.currentEpoch ∧
  (∀ fId, (s.frames fId).state = FrameState.free → (s.frames fId).owner = none) ∧
  (∀ fId, (s.frames fId).state = FrameState.quarantined → (s.frames fId).owner = none) ∧
  (∀ fId, (s.frames fId).state = FrameState.ownedByAppA → (s.frames fId).owner = some AndroidDomainId.appA) ∧
  (∀ fId, (s.frames fId).state = FrameState.ownedByAppB → (s.frames fId).owner = some AndroidDomainId.appB) ∧
  (∀ e ∈ s.iotlb, e.valid = true →
    (s.frames e.targetFrame).state ≠ FrameState.free ∧
    (s.frames e.targetFrame).state ≠ FrameState.ownedByAppB) ∧
  (∀ e ∈ s.iotlb, e.valid = true →
    e.grantEpoch ≤ (s.frames e.targetFrame).grantEpoch ∧
    e.grantEpoch ≤ s.currentEpoch) ∧
  (∀ e ∈ s.iotlb, e.valid = true →
    (s.frames e.targetFrame).smmuUnmapped = false ∨
    (s.frames e.targetFrame).cfgiEpoch < e.grantEpoch ∨
    (s.frames e.targetFrame).tlbiEpoch < e.grantEpoch ∨
    ((s.frames e.targetFrame).hasAts = true ∧ (s.frames e.targetFrame).atcEpoch < e.grantEpoch) ∨
    s.syncedEpoch < e.grantEpoch ∨
    s.syncedEpoch < maxInvEpoch (s.frames e.targetFrame)) ∧
  s.corruptedAppB = false

theorem brace_cve_2019_3010_reclaim_rejects_unmapped_false
    (s : SmmuEpochState) (f : DmaFrame) (h : f.smmuUnmapped = false) :
    reclaimSafe s f = false := by
  simp [reclaimSafe, h]

theorem brace_cve_2019_3010_reclaim_rejects_stale_sync
    (s : SmmuEpochState) (f : DmaFrame) (h : s.syncedEpoch < f.grantEpoch) :
    reclaimSafe s f = false := by
  have hnot : ¬(f.grantEpoch ≤ s.syncedEpoch) := Nat.not_le_of_gt h
  simp [reclaimSafe, hnot]

theorem brace_cve_2019_3010_reclaim_rejects_stale_cfgi
    (s : SmmuEpochState) (f : DmaFrame) (h : f.cfgiEpoch < f.grantEpoch) :
    reclaimSafe s f = false := by
  have hnot : ¬(f.grantEpoch ≤ f.cfgiEpoch) := Nat.not_le_of_gt h
  simp [reclaimSafe, hnot]

theorem brace_cve_2019_3010_reclaim_rejects_stale_tlbi
    (s : SmmuEpochState) (f : DmaFrame) (h : f.tlbiEpoch < f.grantEpoch) :
    reclaimSafe s f = false := by
  have hnot : ¬(f.grantEpoch ≤ f.tlbiEpoch) := Nat.not_le_of_gt h
  simp [reclaimSafe, hnot]

theorem brace_cve_2019_3010_reclaim_rejects_stale_atc_when_ats
    (s : SmmuEpochState) (f : DmaFrame) (ha : f.hasAts = true) (h : f.atcEpoch < f.grantEpoch) :
    reclaimSafe s f = false := by
  have hnot : ¬(f.grantEpoch ≤ f.atcEpoch) := Nat.not_le_of_gt h
  simp [reclaimSafe, ha, hnot]

theorem brace_cve_2019_3010_reclaim_rejects_gerror
    (s : SmmuEpochState) (f : DmaFrame) (hg : s.gerror = true) :
    reclaimSafe s f = false := by
  simp [reclaimSafe, hg]

theorem brace_cve_2019_3010_reclaim_rejects_owned_appA
    (s : SmmuEpochState) (f : DmaFrame) (h : f.state = FrameState.ownedByAppA) :
    reclaimSafe s f = false := by
  simp [reclaimSafe, h]

theorem brace_cve_2019_3010_alloc_appB_rejects_quarantined
    (s : SmmuEpochState) (fId : Nat) (h : (s.frames fId).state = FrameState.quarantined) :
    braceAllocToAppB s fId = s := by
  simp [braceAllocToAppB, h]

theorem brace_cve_2019_3010_alloc_appB_rejects_owned_appA
    (s : SmmuEpochState) (fId : Nat) (h : (s.frames fId).state = FrameState.ownedByAppA) :
    braceAllocToAppB s fId = s := by
  simp [braceAllocToAppB, h]

theorem brace_cve_2019_3010_reclaim_safe_implies_no_iotlb_entry
    (s : SmmuEpochState) (fId : Nat) (e : IotlbEntry)
    (hinv : SmmuQuarantineInvariant s)
    (hsafe : reclaimSafe s (s.frames fId) = true)
    (hmem : e ∈ s.iotlb) (hval : e.valid = true) :
    e.targetFrame ≠ fId := by
  intro heq
  subst heq
  simp only [reclaimSafe, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hsafe
  rcases hsafe with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hunmap⟩, hcfgi⟩, htlbi⟩, hatc⟩, hsyncG⟩, hsyncM⟩
  have hge := (hinv.2.2.2.2.2.2.1 e hmem hval).1
  have hdisj := hinv.2.2.2.2.2.2.2.1 e hmem hval
  rcases hdisj with hu | hc | ht | ⟨ha, hat⟩ | hs | hm
  · simp [hunmap] at hu
  · omega
  · omega
  · simp only [ha] at hatc
    rcases hatc with hfa | hga
    · cases hfa
    · omega
  · omega
  · omega

theorem brace_cve_2019_3010_grant_appA_preserves_inv
    (s : SmmuEpochState) (fId sid : Nat) (writable : Bool)
    (hinv : SmmuQuarantineInvariant s) :
    SmmuQuarantineInvariant (braceDmaGrantAppA s fId sid writable) := by
  unfold braceDmaGrantAppA
  by_cases hfree : (s.frames fId).state = FrameState.free
  · simp only [hfree, beq_self_eq_true, ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2⟩
    · exact Nat.le_trans hinv.1 (Nat.le_succ s.currentEpoch)
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.2.1 k hk
    · intro e he hval
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · simp
      · have hne : e.targetFrame ≠ fId := by
          intro htf
          have hns := (hinv.2.2.2.2.2.1 e hmem hval).1
          rw [htf] at hns
          exact hns hfree
        simp only [beq_iff_eq, hne, ite_false]
        exact hinv.2.2.2.2.2.1 e hmem hval
    · intro e he hval
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · simp
      · have hne : e.targetFrame ≠ fId := by
          intro htf
          have hns := (hinv.2.2.2.2.2.1 e hmem hval).1
          rw [htf] at hns
          exact hns hfree
        simp only [beq_iff_eq, hne, ite_false]
        have hold := hinv.2.2.2.2.2.2.1 e hmem hval
        exact ⟨hold.1, Nat.le_trans hold.2 (Nat.le_succ s.currentEpoch)⟩
    · intro e he hval
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · left; simp
      · have hne : e.targetFrame ≠ fId := by
          intro htf
          have hns := (hinv.2.2.2.2.2.1 e hmem hval).1
          rw [htf] at hns
          exact hns hfree
        simp only [beq_iff_eq, hne, ite_false]
        exact hinv.2.2.2.2.2.2.2.1 e hmem hval
  · simp [hfree, hinv]

theorem brace_cve_2019_3010_release_quarantine_preserves_inv
    (s : SmmuEpochState) (fId : Nat) (hinv : SmmuQuarantineInvariant s) :
    SmmuQuarantineInvariant (braceDmaReleaseToQuarantine s fId) := by
  unfold braceDmaReleaseToQuarantine
  by_cases ha : (s.frames fId).state = FrameState.ownedByAppA
  · simp only [ha, beq_self_eq_true, ite_true]
    refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2⟩
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.2.1 k hk
    · intro e he hval
      by_cases heq : e.targetFrame = fId
      · simp [heq]
      · simp only [beq_iff_eq, heq, ite_false]; exact hinv.2.2.2.2.2.1 e he hval
    · intro e he hval
      by_cases heq : e.targetFrame = fId
      · simp only [beq_iff_eq, heq, ite_true]
        simpa [heq] using hinv.2.2.2.2.2.2.1 e he hval
      · simp only [beq_iff_eq, heq, ite_false]; exact hinv.2.2.2.2.2.2.1 e he hval
    · intro e he hval
      by_cases heq : e.targetFrame = fId
      · simp only [beq_iff_eq, heq, ite_true]
        simpa [heq, maxInvEpoch] using hinv.2.2.2.2.2.2.2.1 e he hval
      · simp only [beq_iff_eq, heq, ite_false]; exact hinv.2.2.2.2.2.2.2.1 e he hval
  · simp [ha, hinv]

theorem brace_cve_2019_3010_unmap_invalidate_preserves_inv
    (s : SmmuEpochState) (fId : Nat) (hinv : SmmuQuarantineInvariant s) :
    SmmuQuarantineInvariant (braceSmmuUnmapAndInvalidate s fId) := by
  unfold braceSmmuUnmapAndInvalidate
  by_cases hq : (s.frames fId).state = FrameState.quarantined
  · simp only [hq, beq_self_eq_true, ite_true]
    refine ⟨Nat.le_trans hinv.1 (Nat.le_succ s.currentEpoch), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2⟩
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp only [beq_self_eq_true, ite_true]; exact hinv.2.2.1 k hq
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.2.1 k hk
    · intro e he hval
      by_cases heq : e.targetFrame = fId
      · simp [heq]
      · simp only [beq_iff_eq, heq, ite_false]; exact hinv.2.2.2.2.2.1 e he hval
    · intro e he hval
      by_cases heq : e.targetFrame = fId
      · simp only [beq_iff_eq, heq, ite_true]
        have hold := hinv.2.2.2.2.2.2.1 e he hval
        rw [heq] at hold
        exact ⟨hold.1, Nat.le_trans hold.2 (Nat.le_succ s.currentEpoch)⟩
      · simp only [beq_iff_eq, heq, ite_false]
        have hold := hinv.2.2.2.2.2.2.1 e he hval
        exact ⟨hold.1, Nat.le_trans hold.2 (Nat.le_succ s.currentEpoch)⟩
    · intro e he hval
      by_cases heq : e.targetFrame = fId
      · right; right; right; right; right
        simp only [beq_iff_eq, heq, ite_true, maxInvEpoch]
        have hsync := hinv.1
        omega
      · simp only [beq_iff_eq, heq, ite_false]
        exact hinv.2.2.2.2.2.2.2.1 e he hval
  · simp [hq, hinv]

theorem brace_cve_2019_3010_cmd_sync_preserves_inv
    (s : SmmuEpochState) (hinv : SmmuQuarantineInvariant s) :
    SmmuQuarantineInvariant (braceSmmuCmdSync s) := by
  unfold braceSmmuCmdSync
  by_cases hg : s.gerror = false
  · simp only [hg, Bool.not_false, ite_true]
    refine ⟨Nat.le_refl _, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2⟩
    · intro e he hval
      simp only [List.mem_filter] at he
      exact hinv.2.2.2.2.2.1 e he.1 hval
    · intro e he hval
      simp only [List.mem_filter] at he
      exact hinv.2.2.2.2.2.2.1 e he.1 hval
    · intro e he hval
      simp only [List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, hval] at he
      rcases he with ⟨_, hnotInv⟩
      have hfail : entryInvalidatedAt s e = false := by
        cases h : entryInvalidatedAt s e <;> simp_all
      simp only [entryInvalidatedAt, Bool.and_eq_false_iff, Bool.not_eq_false',
        Bool.or_eq_false_iff, decide_eq_false_iff_not] at hfail
      by_cases hu : (s.frames e.targetFrame).smmuUnmapped = false
      · left; exact hu
      · by_cases hc : (s.frames e.targetFrame).cfgiEpoch < e.grantEpoch
        · right; left; exact hc
        · by_cases ht : (s.frames e.targetFrame).tlbiEpoch < e.grantEpoch
          · right; right; left; exact ht
          · by_cases ha : (s.frames e.targetFrame).hasAts = true ∧ (s.frames e.targetFrame).atcEpoch < e.grantEpoch
            · right; right; right; left; exact ha
            · by_cases hsg : s.currentEpoch < e.grantEpoch
              · right; right; right; right; left; exact hsg
              · by_cases hsm : s.currentEpoch < maxInvEpoch (s.frames e.targetFrame)
                · right; right; right; right; right; exact hsm
                · exfalso
                  have huT : (s.frames e.targetFrame).smmuUnmapped = true := by
                    cases h : (s.frames e.targetFrame).smmuUnmapped <;> simp_all
                  have hcG : e.grantEpoch ≤ (s.frames e.targetFrame).cfgiEpoch := Nat.le_of_not_lt hc
                  have htG : e.grantEpoch ≤ (s.frames e.targetFrame).tlbiEpoch := Nat.le_of_not_lt ht
                  have haG : (s.frames e.targetFrame).hasAts = false ∨ e.grantEpoch ≤ (s.frames e.targetFrame).atcEpoch := by
                    cases hh : (s.frames e.targetFrame).hasAts
                    · left; rfl
                    · right
                      have : ¬((s.frames e.targetFrame).atcEpoch < e.grantEpoch) := fun hlt => ha ⟨hh, hlt⟩
                      exact Nat.le_of_not_lt this
                  have hsgG : e.grantEpoch ≤ s.currentEpoch := Nat.le_of_not_lt hsg
                  have hsmG : maxInvEpoch (s.frames e.targetFrame) ≤ s.currentEpoch := Nat.le_of_not_lt hsm
                  rcases hfail with ((((h1 | h2) | h3) | h4) | h5) | h6
                  · simp [huT] at h1
                  · exact h2 hcG
                  · exact h3 htG
                  · rcases h4 with ⟨h4a, h4b⟩
                    rcases haG with hfa | hga
                    · simp [hfa] at h4a
                    · exact h4b hga
                  · exact h5 hsgG
                  · exact h6 hsmG
  · simp [hg, hinv]

theorem brace_cve_2019_3010_reclaim_to_free_preserves_inv
    (s : SmmuEpochState) (fId : Nat) (hinv : SmmuQuarantineInvariant s) :
    SmmuQuarantineInvariant (braceReclaimToFree s fId) := by
  unfold braceReclaimToFree
  by_cases hsafe : reclaimSafe s (s.frames fId) = true
  · simp only [hsafe, ite_true]
    have hnoEnt : ∀ e ∈ s.iotlb, e.valid = true → e.targetFrame ≠ fId :=
      fun e hmem hval => brace_cve_2019_3010_reclaim_safe_implies_no_iotlb_entry s fId e hinv hsafe hmem hval
    refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2⟩
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.2.1 k hk
    · intro e he hval
      have hne := hnoEnt e he hval
      simp only [beq_iff_eq, hne, ite_false]
      exact hinv.2.2.2.2.2.1 e he hval
    · intro e he hval
      have hne := hnoEnt e he hval
      simp only [beq_iff_eq, hne, ite_false]
      exact hinv.2.2.2.2.2.2.1 e he hval
    · intro e he hval
      have hne := hnoEnt e he hval
      simp only [beq_iff_eq, hne, ite_false]
      exact hinv.2.2.2.2.2.2.2.1 e he hval
  · simp [hsafe, hinv]

theorem brace_cve_2019_3010_alloc_appB_preserves_inv
    (s : SmmuEpochState) (fId : Nat) (hinv : SmmuQuarantineInvariant s) :
    SmmuQuarantineInvariant (braceAllocToAppB s fId) := by
  unfold braceAllocToAppB
  by_cases hfree : (s.frames fId).state = FrameState.free
  · simp only [hfree, beq_self_eq_true, ite_true]
    have hnoEnt : ∀ e ∈ s.iotlb, e.valid = true → e.targetFrame ≠ fId := by
      intro e hmem hval htf
      have hns := (hinv.2.2.2.2.2.1 e hmem hval).1
      rw [htf] at hns
      exact hns hfree
    refine ⟨hinv.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2⟩
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp at hk
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.1 k hk
    · intro k hk
      by_cases heq : k = fId
      · subst heq; simp
      · simp only [beq_iff_eq, heq, ite_false] at hk ⊢; exact hinv.2.2.2.2.1 k hk
    · intro e he hval
      have hne := hnoEnt e he hval
      simp only [beq_iff_eq, hne, ite_false]
      exact hinv.2.2.2.2.2.1 e he hval
    · intro e he hval
      have hne := hnoEnt e he hval
      simp only [beq_iff_eq, hne, ite_false]
      exact hinv.2.2.2.2.2.2.1 e he hval
    · intro e he hval
      have hne := hnoEnt e he hval
      simp only [beq_iff_eq, hne, ite_false]
      exact hinv.2.2.2.2.2.2.2.1 e he hval
  · simp [hfree, hinv]

theorem brace_cve_2019_3010_dma_read_denies_appB_and_free
    (s : SmmuEpochState) (e : IotlbEntry)
    (hstate : (s.frames e.targetFrame).state = FrameState.ownedByAppB ∨
              (s.frames e.targetFrame).state = FrameState.free) :
    bracePeripheralDmaRead s e = none := by
  unfold bracePeripheralDmaRead
  rcases hstate with hb | hf
  · simp [hb]
  · simp [hf]

theorem brace_immune_cve_2019_3010_quarantine_until_iotlb_sync
    (s : SmmuEpochState) (e : IotlbEntry) (val : Nat)
    (hinv : SmmuQuarantineInvariant s) :
    ((s.frames e.targetFrame).state = FrameState.ownedByAppB →
      (bracePeripheralDmaWrite s e val).memValue e.targetFrame = s.memValue e.targetFrame ∧
      bracePeripheralDmaRead s e = none ∧
      (bracePeripheralDmaWrite s e val).corruptedAppB = false) ∧
    (∀ entry ∈ s.iotlb, entry.valid = true → (s.frames entry.targetFrame).state ≠ FrameState.ownedByAppB) ∧
    (∀ entry ∈ s.iotlb, entry.valid = true → (s.frames entry.targetFrame).state ≠ FrameState.free) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    refine ⟨?_, ?_, ?_⟩
    · simp [bracePeripheralDmaWrite, hb]
    · exact brace_cve_2019_3010_dma_read_denies_appB_and_free s e (Or.inl hb)
    · unfold bracePeripheralDmaWrite
      simp [hb, hinv.2.2.2.2.2.2.2.2]
  · intro entry hmem hval
    exact (hinv.2.2.2.2.2.1 entry hmem hval).2
  · intro entry hmem hval
    exact (hinv.2.2.2.2.2.1 entry hmem hval).1

end BraceCve
