set_option autoImplicit false

namespace BraceApp

def lifeCreated : Nat := 0
def lifeForegroundActive : Nat := 1
def lifeVisiblePaused : Nat := 2
def lifeFgServiceLease : Nat := 3
def lifeCachedFrozen : Nat := 4
def lifeCheckpointedSwapped : Nat := 5
def lifeEvicted : Nat := 6

def graceFreezeTicks : Nat := 3
def maxWakelockHoldMs : Nat := 5000
def dozeCoalesceWindowMs : Nat := 60000
def fgCpuQuotaUs : Nat := 6500
def frozenCpuQuotaUs : Nat := 0

def visiblePausedCpuQuotaUs : Nat := 1000
def serviceLeaseCpuQuotaUs : Nat := 2500
def u32MaxMs : Nat := 4294967295

structure HudLeaseCap where
  ownerAppId : Nat
  compositorAttested : Bool
  expiryMs : Nat
  deriving Repr, DecidableEq

structure AppSlot where
  appId : Nat
  state : Nat
  bgTicks : Nat
  cpuQuotaUs : Nat
  hasLiveActivityHud : Bool
  hudCompositorAttested : Bool
  hudLeaseExpiryMs : Nat
  sensorsActive : Bool
  wakelockHeldMs : Nat
  checkpointRoute : Nat
  checkpointScroll : Nat
  hasCheckpoint : Bool
  memFootprintKb : Nat
  lastActiveTick : Nat
  deriving Repr, DecidableEq

def isValidLifeState (st : Nat) : Bool :=
  st <= lifeEvicted

def hasValidHudLease (s : AppSlot) (nowMs : Nat) : Bool :=
  s.hasLiveActivityHud && s.hudCompositorAttested && nowMs < s.hudLeaseExpiryMs

def isForegroundAttested (s : AppSlot) (fgFocusAppId : Option Nat) : Bool :=
  match fgFocusAppId with
  | some id => s.appId != 0 && id == s.appId
  | none => false

def isSensorPermitted (s : AppSlot) (nowMs : Nat) : Bool :=
  s.state == lifeForegroundActive ||
  (s.state == lifeFgServiceLease && hasValidHudLease s nowMs)

def enforceWakelockTimeout (heldMs : Nat) (isForeground : Bool) : Nat :=
  if isForeground then heldMs
  else if heldMs >= maxWakelockHoldMs then 0
  else heldMs

def grantHudLease (s : AppSlot) (cap : HudLeaseCap) (nowMs : Nat) : Option AppSlot :=
  if s.state != lifeEvicted &&
     s.state != lifeCheckpointedSwapped &&
     cap.compositorAttested &&
     cap.ownerAppId == s.appId &&
     s.appId != 0 &&
     nowMs < cap.expiryMs then
    some { s with
      hasLiveActivityHud := true
      hudCompositorAttested := true
      hudLeaseExpiryMs := cap.expiryMs }
  else
    none

def stepLifecycleTick (s : AppSlot) (fgFocusAppId : Option Nat) (nowMs : Nat) : AppSlot :=
  if s.state == lifeEvicted then
    s
  else if s.state == lifeCheckpointedSwapped then
    s
  else if isForegroundAttested s fgFocusAppId then
    { s with
      state := lifeForegroundActive
      bgTicks := 0
      cpuQuotaUs := fgCpuQuotaUs
      lastActiveTick := nowMs }
  else if hasValidHudLease s nowMs then
    { s with
      state := lifeFgServiceLease
      cpuQuotaUs := serviceLeaseCpuQuotaUs
      wakelockHeldMs := enforceWakelockTimeout s.wakelockHeldMs false }
  else if s.bgTicks + 1 >= graceFreezeTicks then
    { s with
      state := lifeCachedFrozen
      bgTicks := s.bgTicks + 1
      cpuQuotaUs := frozenCpuQuotaUs
      sensorsActive := false
      wakelockHeldMs := 0 }
  else
    { s with
      state := lifeVisiblePaused
      bgTicks := s.bgTicks + 1
      cpuQuotaUs := Nat.min s.cpuQuotaUs visiblePausedCpuQuotaUs
      sensorsActive := false
      wakelockHeldMs := enforceWakelockTimeout s.wakelockHeldMs false }

def stepLifecycleTicks (s : AppSlot) (n : Nat) (fgFocusAppId : Option Nat) (nowMs : Nat) : AppSlot :=
  match n with
  | 0 => s
  | k + 1 => stepLifecycleTicks (stepLifecycleTick s fgFocusAppId nowMs) k fgFocusAppId nowMs

def coalesceDozeWakeup (reqMs : Nat) : Nat :=
  if reqMs == 0 then dozeCoalesceWindowMs
  else
    let rem := reqMs % dozeCoalesceWindowMs
    if rem == 0 then reqMs
    else reqMs + (dozeCoalesceWindowMs - rem)

def coalesceDozeWakeupU32 (reqMs : Nat) : Option Nat :=
  let c := coalesceDozeWakeup reqMs
  if c <= u32MaxMs then some c else none

def checkpointFrozenApp (s : AppSlot) (route scroll : Nat) : Option AppSlot :=
  if s.state == lifeCachedFrozen && !s.sensorsActive && s.wakelockHeldMs == 0 then
    some { s with
      state := lifeCheckpointedSwapped
      cpuQuotaUs := frozenCpuQuotaUs
      sensorsActive := false
      wakelockHeldMs := 0
      checkpointRoute := route
      checkpointScroll := scroll
      hasCheckpoint := true }
  else
    none

def resumeCheckpointedApp (s : AppSlot) (nowMs : Nat) : Option (AppSlot × Nat × Nat) :=
  if s.state == lifeCheckpointedSwapped && s.hasCheckpoint then
    some ({ s with
      state := lifeForegroundActive
      bgTicks := 0
      cpuQuotaUs := fgCpuQuotaUs
      checkpointRoute := 0
      checkpointScroll := 0
      hasCheckpoint := false
      lastActiveTick := nowMs }, s.checkpointRoute, s.checkpointScroll)
  else
    none

def isJetsamEvictable (s : AppSlot) (nowMs : Nat) : Bool :=
  if !isValidLifeState s.state then false
  else if s.state == lifeForegroundActive then false
  else if s.state == lifeFgServiceLease && hasValidHudLease s nowMs then false
  else if s.state == lifeEvicted then false
  else true

def evictAppSlot (s : AppSlot) (nowMs : Nat) : Option AppSlot :=
  if isJetsamEvictable s nowMs then
    some { s with
      state := lifeEvicted
      cpuQuotaUs := frozenCpuQuotaUs
      sensorsActive := false
      wakelockHeldMs := 0
      hasLiveActivityHud := false
      hudCompositorAttested := false
      hudLeaseExpiryMs := 0 }
  else
    none

def jetsamPriorityRank (s : AppSlot) (nowMs : Nat) : Nat :=
  if !isJetsamEvictable s nowMs then 0
  else if s.state == lifeCheckpointedSwapped then 5
  else if s.state == lifeCachedFrozen then 4
  else if s.state == lifeVisiblePaused then 3
  else if s.state == lifeCreated then 2
  else 1

def prefersJetsamCandidate (cand best : AppSlot) (nowMs : Nat) : Bool :=
  let rc := jetsamPriorityRank cand nowMs
  let rb := jetsamPriorityRank best nowMs
  if rc > rb then true
  else if rc < rb then false
  else if cand.memFootprintKb > best.memFootprintKb then true
  else if cand.memFootprintKb < best.memFootprintKb then false
  else cand.lastActiveTick <= best.lastActiveTick

def selectBestJetsamSlot (slots : List AppSlot) (nowMs : Nat) : Option AppSlot :=
  match slots with
  | [] => none
  | s :: rest =>
    match selectBestJetsamSlot rest nowMs with
    | none =>
      if isJetsamEvictable s nowMs then some s else none
    | some best =>
      if isJetsamEvictable s nowMs then
        if prefersJetsamCandidate s best nowMs then some s else some best
      else
        some best

def selectJetsamVictim (slots : List AppSlot) (nowMs : Nat) : Option Nat :=
  match selectBestJetsamSlot slots nowMs with
  | none => none
  | some s => some s.appId

theorem lifecycle_states_distinct :
    lifeCreated < lifeForegroundActive ∧
    lifeForegroundActive < lifeVisiblePaused ∧
    lifeVisiblePaused < lifeFgServiceLease ∧
    lifeFgServiceLease < lifeCachedFrozen ∧
    lifeCachedFrozen < lifeCheckpointedSwapped ∧
    lifeCheckpointedSwapped < lifeEvicted := by
  decide

theorem lifecycle_constants_match_blueprint :
    lifeCreated = 0 ∧
    lifeForegroundActive = 1 ∧
    lifeVisiblePaused = 2 ∧
    lifeFgServiceLease = 3 ∧
    lifeCachedFrozen = 4 ∧
    lifeCheckpointedSwapped = 5 ∧
    lifeEvicted = 6 ∧
    graceFreezeTicks = 3 ∧
    maxWakelockHoldMs = 5000 ∧
    dozeCoalesceWindowMs = 60000 ∧
    fgCpuQuotaUs = 6500 ∧
    frozenCpuQuotaUs = 0 := by
  decide

theorem fg_quota_gt_service_gt_paused_gt_frozen :
    fgCpuQuotaUs > serviceLeaseCpuQuotaUs ∧
    serviceLeaseCpuQuotaUs > visiblePausedCpuQuotaUs ∧
    visiblePausedCpuQuotaUs > frozenCpuQuotaUs := by
  decide

theorem grace_freeze_ticks_positive :
    graceFreezeTicks > 0 := by
  decide

theorem doze_window_positive :
    dozeCoalesceWindowMs > 0 := by
  decide

theorem max_wakelock_hold_positive :
    maxWakelockHoldMs > 0 := by
  decide

theorem hasValidHudLease_requires_attestation (s : AppSlot) (nowMs : Nat)
    (hUnatt : s.hudCompositorAttested = false) :
    hasValidHudLease s nowMs = false := by
  simp [hasValidHudLease, hUnatt]

theorem hasValidHudLease_requires_unexpired (s : AppSlot) (nowMs : Nat)
    (hExp : s.hudLeaseExpiryMs <= nowMs) :
    hasValidHudLease s nowMs = false := by
  unfold hasValidHudLease
  have hNot : ¬ (nowMs < s.hudLeaseExpiryMs) := by omega
  simp [hNot]

theorem grantHudLease_rejects_unattested (s : AppSlot) (cap : HudLeaseCap) (nowMs : Nat)
    (hUnatt : cap.compositorAttested = false) :
    grantHudLease s cap nowMs = none := by
  simp [grantHudLease, hUnatt]

theorem grantHudLease_rejects_wrong_owner (s : AppSlot) (cap : HudLeaseCap) (nowMs : Nat)
    (hNe : cap.ownerAppId ≠ s.appId) :
    grantHudLease s cap nowMs = none := by
  simp [grantHudLease, hNe]

theorem grantHudLease_rejects_expired (s : AppSlot) (cap : HudLeaseCap) (nowMs : Nat)
    (hExp : cap.expiryMs <= nowMs) :
    grantHudLease s cap nowMs = none := by
  unfold grantHudLease
  have hNot : ¬ (nowMs < cap.expiryMs) := by omega
  simp [hNot]

theorem grantHudLease_sound (s s' : AppSlot) (cap : HudLeaseCap) (nowMs : Nat)
    (h : grantHudLease s cap nowMs = some s') :
    hasValidHudLease s' nowMs = true ∧
    s'.appId = s.appId ∧
    s'.state ≠ lifeEvicted ∧
    s'.state ≠ lifeCheckpointedSwapped := by
  unfold grantHudLease at h
  split at h
  · rename_i hCond
    simp at h
    subst h
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hCond
    refine ⟨?_, rfl, hCond.1.1.1.1.1, hCond.1.1.1.1.2⟩
    simp [hasValidHudLease, hCond.2]
  · cases h

theorem stepLifecycleTick_evicted_absorbing (s : AppSlot) (fgFocus : Option Nat) (nowMs : Nat)
    (hEv : s.state = lifeEvicted) :
    stepLifecycleTick s fgFocus nowMs = s := by
  simp [stepLifecycleTick, hEv]

theorem stepLifecycleTicks_evicted_absorbing (s : AppSlot) (n : Nat) (fgFocus : Option Nat) (nowMs : Nat)
    (hEv : s.state = lifeEvicted) :
    stepLifecycleTicks s n fgFocus nowMs = s := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [stepLifecycleTicks, stepLifecycleTick_evicted_absorbing s fgFocus nowMs hEv, ih]

theorem stepLifecycleTick_swapped_absorbing (s : AppSlot) (fgFocus : Option Nat) (nowMs : Nat)
    (hSw : s.state = lifeCheckpointedSwapped) :
    stepLifecycleTick s fgFocus nowMs = s := by
  simp [stepLifecycleTick, hSw, lifeCheckpointedSwapped, lifeEvicted]

theorem stepLifecycleTicks_swapped_absorbing (s : AppSlot) (n : Nat) (fgFocus : Option Nat) (nowMs : Nat)
    (hSw : s.state = lifeCheckpointedSwapped) :
    stepLifecycleTicks s n fgFocus nowMs = s := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [stepLifecycleTicks, stepLifecycleTick_swapped_absorbing s fgFocus nowMs hSw, ih]

theorem stepLifecycleTick_foreground_active (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hId : s.appId ≠ 0) :
    (stepLifecycleTick s (some s.appId) nowMs).state = lifeForegroundActive ∧
    (stepLifecycleTick s (some s.appId) nowMs).bgTicks = 0 ∧
    (stepLifecycleTick s (some s.appId) nowMs).cpuQuotaUs = fgCpuQuotaUs := by
  simp [stepLifecycleTick, hNotEv, hNotSw, isForegroundAttested, hId]

theorem stepLifecycleTick_unfocused_cannot_enter_fg (s : AppSlot) (otherId nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNe : otherId ≠ s.appId) :
    (stepLifecycleTick s (some otherId) nowMs).state ≠ lifeForegroundActive := by
  have hFg : isForegroundAttested s (some otherId) = false := by
    simp [isForegroundAttested, hNe]
  unfold stepLifecycleTick
  simp only [hNotEv, hNotSw, hFg, beq_iff_eq, ↓reduceIte, Bool.false_eq_true]
  by_cases hHud : hasValidHudLease s nowMs = true
  · simp [hHud, lifeFgServiceLease, lifeForegroundActive]
  · simp [hHud]
    by_cases hGrace : s.bgTicks + 1 >= graceFreezeTicks
    · simp [hGrace, lifeCachedFrozen, lifeForegroundActive]
    · simp [hGrace, lifeVisiblePaused, lifeForegroundActive]

theorem stepLifecycleTick_hud_lease (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hHud : hasValidHudLease s nowMs = true) :
    (stepLifecycleTick s none nowMs).state = lifeFgServiceLease ∧
    (stepLifecycleTick s none nowMs).cpuQuotaUs = serviceLeaseCpuQuotaUs ∧
    (stepLifecycleTick s none nowMs).wakelockHeldMs < maxWakelockHoldMs := by
  unfold stepLifecycleTick
  simp [hNotEv, hNotSw, isForegroundAttested, hHud]
  by_cases hGe : s.wakelockHeldMs >= maxWakelockHoldMs
  · simp [enforceWakelockTimeout, hGe, max_wakelock_hold_positive]
  · simp [enforceWakelockTimeout, hGe]
    omega

theorem stepLifecycleTick_no_valid_hud_never_lease (s : AppSlot) (fgFocus : Option Nat) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false) :
    (stepLifecycleTick s fgFocus nowMs).state ≠ lifeFgServiceLease := by
  unfold stepLifecycleTick
  by_cases hFg : isForegroundAttested s fgFocus = true
  · simp [hNotEv, hNotSw, hFg, lifeForegroundActive, lifeFgServiceLease]
  · simp [hNotEv, hNotSw, hFg, hNoHud]
    by_cases hGrace : s.bgTicks + 1 >= graceFreezeTicks
    · simp [hGrace, lifeCachedFrozen, lifeFgServiceLease]
    · simp [hGrace, lifeVisiblePaused, lifeFgServiceLease]

theorem stepLifecycleTick_preserves_hud_fields (s : AppSlot) (fgFocus : Option Nat) (nowMs : Nat) :
    (stepLifecycleTick s fgFocus nowMs).hasLiveActivityHud = s.hasLiveActivityHud ∧
    (stepLifecycleTick s fgFocus nowMs).hudCompositorAttested = s.hudCompositorAttested ∧
    (stepLifecycleTick s fgFocus nowMs).hudLeaseExpiryMs = s.hudLeaseExpiryMs := by
  unfold stepLifecycleTick
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩

theorem stepLifecycleTick_preserves_hasValidHudLease (s : AppSlot) (fgFocus : Option Nat) (nowMs : Nat) :
    hasValidHudLease (stepLifecycleTick s fgFocus nowMs) nowMs = hasValidHudLease s nowMs := by
  have ⟨h1, h2, h3⟩ := stepLifecycleTick_preserves_hud_fields s fgFocus nowMs
  simp [hasValidHudLease, h1, h2, h3]

theorem stepLifecycleTick_preserves_appId (s : AppSlot) (fgFocus : Option Nat) (nowMs : Nat) :
    (stepLifecycleTick s fgFocus nowMs).appId = s.appId := by
  unfold stepLifecycleTick
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl

theorem stepLifecycleTick_preserves_valid_state (s : AppSlot) (fgFocus : Option Nat) (nowMs : Nat)
    (hValid : isValidLifeState s.state = true) :
    isValidLifeState (stepLifecycleTick s fgFocus nowMs).state = true := by
  unfold stepLifecycleTick
  split
  · exact hValid
  · split
    · exact hValid
    · split
      · simp [isValidLifeState, lifeForegroundActive, lifeEvicted]
      · split
        · simp [isValidLifeState, lifeFgServiceLease, lifeEvicted]
        · split <;> simp [isValidLifeState, lifeCachedFrozen, lifeVisiblePaused, lifeEvicted]

theorem stepLifecycleTick_bg_wakelock_bounded (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped) :
    (stepLifecycleTick s none nowMs).wakelockHeldMs < maxWakelockHoldMs := by
  unfold stepLifecycleTick
  simp only [hNotEv, hNotSw, isForegroundAttested, beq_iff_eq, ↓reduceIte]
  by_cases hHud : hasValidHudLease s nowMs = true
  · simp only [hHud, ↓reduceIte]
    by_cases hGe : s.wakelockHeldMs >= maxWakelockHoldMs
    · simp [enforceWakelockTimeout, hGe, max_wakelock_hold_positive]
    · simp [enforceWakelockTimeout, hGe]
      omega
  · simp only [hHud, Bool.false_eq_true, ↓reduceIte]
    by_cases hGrace : s.bgTicks + 1 >= graceFreezeTicks
    · simp [hGrace, max_wakelock_hold_positive]
    · simp only [hGrace, ↓reduceIte]
      by_cases hGe : s.wakelockHeldMs >= maxWakelockHoldMs
      · simp [enforceWakelockTimeout, hGe, max_wakelock_hold_positive]
      · simp [enforceWakelockTimeout, hGe]
        omega

theorem stepLifecycleTick_bg_no_hud_revokes_sensors (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false) :
    (stepLifecycleTick s none nowMs).sensorsActive = false := by
  unfold stepLifecycleTick
  simp only [hNotEv, hNotSw, isForegroundAttested, hNoHud, beq_iff_eq, ↓reduceIte, Bool.false_eq_true]
  split <;> rfl

theorem stepLifecycleTick_bg_no_hud_sensor_invariant (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped) :
    (stepLifecycleTick s none nowMs).sensorsActive = true →
      isSensorPermitted (stepLifecycleTick s none nowMs) nowMs = true := by
  intro hSens
  by_cases hHud : hasValidHudLease s nowMs = true
  · have ⟨hSt, _, _⟩ := stepLifecycleTick_hud_lease s nowMs hNotEv hNotSw hHud
    have hHud' := stepLifecycleTick_preserves_hasValidHudLease s none nowMs
    rw [hHud] at hHud'
    simp [isSensorPermitted, hSt, hHud']
  · have hHudF : hasValidHudLease s nowMs = false := by
      cases h : hasValidHudLease s nowMs with
      | false => rfl
      | true => exact absurd h hHud
    have hRev := stepLifecycleTick_bg_no_hud_revokes_sensors s nowMs hNotEv hNotSw hHudF
    rw [hRev] at hSens
    cases hSens

theorem stepLifecycleTick_bg_no_hud_increments_bgTicks (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false) :
    (stepLifecycleTick s none nowMs).bgTicks = s.bgTicks + 1 := by
  unfold stepLifecycleTick
  simp only [hNotEv, hNotSw, isForegroundAttested, hNoHud, beq_iff_eq, ↓reduceIte, Bool.false_eq_true]
  split <;> rfl

theorem stepLifecycleTick_bg_no_hud_pauses_before_grace (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false)
    (hLt : s.bgTicks + 1 < graceFreezeTicks) :
    (stepLifecycleTick s none nowMs).state = lifeVisiblePaused ∧
    (stepLifecycleTick s none nowMs).cpuQuotaUs <= visiblePausedCpuQuotaUs ∧
    (stepLifecycleTick s none nowMs).sensorsActive = false ∧
    (stepLifecycleTick s none nowMs).wakelockHeldMs < maxWakelockHoldMs := by
  have hNotGe : ¬(s.bgTicks + 1 >= graceFreezeTicks) := by omega
  have hWl := stepLifecycleTick_bg_wakelock_bounded s nowMs hNotEv hNotSw
  unfold stepLifecycleTick at hWl ⊢
  simp only [hNotEv, hNotSw, isForegroundAttested, hNoHud, hNotGe, beq_iff_eq, ↓reduceIte, Bool.false_eq_true] at hWl ⊢
  exact ⟨trivial, Nat.min_le_right _ _, trivial, hWl⟩

theorem stepLifecycleTick_bg_no_hud_freezes_at_grace (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false)
    (hGe : s.bgTicks + 1 >= graceFreezeTicks) :
    (stepLifecycleTick s none nowMs).state = lifeCachedFrozen ∧
    (stepLifecycleTick s none nowMs).cpuQuotaUs = frozenCpuQuotaUs ∧
    (stepLifecycleTick s none nowMs).sensorsActive = false ∧
    (stepLifecycleTick s none nowMs).wakelockHeldMs = 0 := by
  simp [stepLifecycleTick, hNotEv, hNotSw, isForegroundAttested, hNoHud, hGe]

theorem stepLifecycleTicks_preserves_hasValidHudLease (s : AppSlot) (n : Nat) (fgFocus : Option Nat) (nowMs : Nat) :
    hasValidHudLease (stepLifecycleTicks s n fgFocus nowMs) nowMs = hasValidHudLease s nowMs := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp [stepLifecycleTicks, ih, stepLifecycleTick_preserves_hasValidHudLease]

theorem stepLifecycleTicks_preserves_appId (s : AppSlot) (n : Nat) (fgFocus : Option Nat) (nowMs : Nat) :
    (stepLifecycleTicks s n fgFocus nowMs).appId = s.appId := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp [stepLifecycleTicks, ih, stepLifecycleTick_preserves_appId]

theorem stepLifecycleTicks_bg_no_hud_frozen_after_n (s : AppSlot) (n nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false)
    (hGe : s.bgTicks + n >= graceFreezeTicks)
    (hPos : n >= 1) :
    (stepLifecycleTicks s n none nowMs).state = lifeCachedFrozen ∧
    (stepLifecycleTicks s n none nowMs).cpuQuotaUs = frozenCpuQuotaUs ∧
    (stepLifecycleTicks s n none nowMs).sensorsActive = false ∧
    (stepLifecycleTicks s n none nowMs).wakelockHeldMs = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    induction k generalizing s with
    | zero =>
      simp [stepLifecycleTicks]
      exact stepLifecycleTick_bg_no_hud_freezes_at_grace s nowMs hNotEv hNotSw hNoHud (by omega)
    | succ m ih =>
      have hHud1 : hasValidHudLease (stepLifecycleTick s none nowMs) nowMs = false := by
        rw [stepLifecycleTick_preserves_hasValidHudLease]
        exact hNoHud
      have hTicks1 : (stepLifecycleTick s none nowMs).bgTicks = s.bgTicks + 1 :=
        stepLifecycleTick_bg_no_hud_increments_bgTicks s nowMs hNotEv hNotSw hNoHud
      have hActive1 : (stepLifecycleTick s none nowMs).state = lifeCachedFrozen ∨
          (stepLifecycleTick s none nowMs).state = lifeVisiblePaused := by
        by_cases hG : s.bgTicks + 1 >= graceFreezeTicks
        · exact Or.inl (stepLifecycleTick_bg_no_hud_freezes_at_grace s nowMs hNotEv hNotSw hNoHud hG).1
        · exact Or.inr (stepLifecycleTick_bg_no_hud_pauses_before_grace s nowMs hNotEv hNotSw hNoHud (by omega)).1
      have hNotEv1 : (stepLifecycleTick s none nowMs).state ≠ lifeEvicted := by
        rcases hActive1 with h | h <;> (rw [h]; decide)
      have hNotSw1 : (stepLifecycleTick s none nowMs).state ≠ lifeCheckpointedSwapped := by
        rcases hActive1 with h | h <;> (rw [h]; decide)
      simp only [stepLifecycleTicks]
      exact ih (stepLifecycleTick s none nowMs) hNotEv1 hNotSw1 hHud1 (by omega) (by omega)

theorem bg_no_hud_frozen_is_absorbing (s : AppSlot) (n nowMs : Nat)
    (hFrz : s.state = lifeCachedFrozen)
    (hNoHud : hasValidHudLease s nowMs = false)
    (hGe : s.bgTicks >= graceFreezeTicks) :
    (stepLifecycleTicks s (n + 1) none nowMs).state = lifeCachedFrozen ∧
    (stepLifecycleTicks s (n + 1) none nowMs).cpuQuotaUs = frozenCpuQuotaUs ∧
    (stepLifecycleTicks s (n + 1) none nowMs).sensorsActive = false ∧
    (stepLifecycleTicks s (n + 1) none nowMs).wakelockHeldMs = 0 :=
  stepLifecycleTicks_bg_no_hud_frozen_after_n s (n + 1) nowMs
    (by rw [hFrz]; decide) (by rw [hFrz]; decide) hNoHud (by omega) (by omega)

theorem bg_no_hud_freezes_within_grace_ticks (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false) :
    (stepLifecycleTicks s graceFreezeTicks none nowMs).state = lifeCachedFrozen ∧
    (stepLifecycleTicks s graceFreezeTicks none nowMs).cpuQuotaUs = frozenCpuQuotaUs ∧
    (stepLifecycleTicks s graceFreezeTicks none nowMs).sensorsActive = false ∧
    (stepLifecycleTicks s graceFreezeTicks none nowMs).wakelockHeldMs = 0 :=
  stepLifecycleTicks_bg_no_hud_frozen_after_n s graceFreezeTicks nowMs hNotEv hNotSw hNoHud (by omega) (by decide)

theorem bg_no_hud_freezes_in_remaining_ticks (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false) :
    let k := if s.bgTicks < graceFreezeTicks then graceFreezeTicks - s.bgTicks else 1
    (stepLifecycleTicks s k none nowMs).state = lifeCachedFrozen ∧
    (stepLifecycleTicks s k none nowMs).cpuQuotaUs = frozenCpuQuotaUs ∧
    (stepLifecycleTicks s k none nowMs).sensorsActive = false ∧
    (stepLifecycleTicks s k none nowMs).wakelockHeldMs = 0 := by
  dsimp only
  split
  · exact stepLifecycleTicks_bg_no_hud_frozen_after_n s (graceFreezeTicks - s.bgTicks) nowMs hNotEv hNotSw hNoHud (by omega) (by omega)
  · exact stepLifecycleTicks_bg_no_hud_frozen_after_n s 1 nowMs hNotEv hNotSw hNoHud (by omega) (by omega)

theorem stepLifecycleTicks_preserves_valid_state (s : AppSlot) (n : Nat) (fgFocus : Option Nat) (nowMs : Nat)
    (hValid : isValidLifeState s.state = true) :
    isValidLifeState (stepLifecycleTicks s n fgFocus nowMs).state = true := by
  induction n generalizing s with
  | zero => exact hValid
  | succ k ih =>
    simp only [stepLifecycleTicks]
    exact ih (stepLifecycleTick s fgFocus nowMs) (stepLifecycleTick_preserves_valid_state s fgFocus nowMs hValid)

theorem bg_no_hud_freezes_sensor_permission_revoked (s : AppSlot) (nowMs : Nat)
    (hNotEv : s.state ≠ lifeEvicted)
    (hNotSw : s.state ≠ lifeCheckpointedSwapped)
    (hNoHud : hasValidHudLease s nowMs = false) :
    isSensorPermitted (stepLifecycleTicks s graceFreezeTicks none nowMs) nowMs = false := by
  have hFrz := (bg_no_hud_freezes_within_grace_ticks s nowMs hNotEv hNotSw hNoHud).1
  have hHud := stepLifecycleTicks_preserves_hasValidHudLease s graceFreezeTicks none nowMs
  rw [hNoHud] at hHud
  simp [isSensorPermitted, hFrz, hHud, lifeCachedFrozen, lifeForegroundActive, lifeFgServiceLease]

theorem enforceWakelockTimeout_foreground_preserves (heldMs : Nat) :
    enforceWakelockTimeout heldMs true = heldMs := by
  simp [enforceWakelockTimeout]

theorem enforceWakelockTimeout_bg_kills_at_limit (heldMs : Nat)
    (hGe : heldMs >= maxWakelockHoldMs) :
    enforceWakelockTimeout heldMs false = 0 := by
  simp [enforceWakelockTimeout, hGe]

theorem enforceWakelockTimeout_bg_preserves_below_limit (heldMs : Nat)
    (hLt : heldMs < maxWakelockHoldMs) :
    enforceWakelockTimeout heldMs false = heldMs := by
  have hNotGe : ¬(heldMs >= maxWakelockHoldMs) := by omega
  simp [enforceWakelockTimeout, hNotGe]

theorem enforceWakelockTimeout_bg_bounded (heldMs : Nat) :
    enforceWakelockTimeout heldMs false < maxWakelockHoldMs := by
  by_cases hGe : heldMs >= maxWakelockHoldMs
  · rw [enforceWakelockTimeout_bg_kills_at_limit heldMs hGe]
    exact max_wakelock_hold_positive
  · rw [enforceWakelockTimeout_bg_preserves_below_limit heldMs (by omega)]
    omega

theorem enforceWakelockTimeout_bg_idempotent (heldMs : Nat) :
    enforceWakelockTimeout (enforceWakelockTimeout heldMs false) false =
      enforceWakelockTimeout heldMs false :=
  enforceWakelockTimeout_bg_preserves_below_limit _ (enforceWakelockTimeout_bg_bounded heldMs)

theorem coalesceDozeWakeup_zero :
    coalesceDozeWakeup 0 = dozeCoalesceWindowMs := by
  decide

theorem coalesceDozeWakeup_positive (reqMs : Nat) :
    coalesceDozeWakeup reqMs >= dozeCoalesceWindowMs := by
  by_cases hZero : reqMs = 0
  · subst hZero
    decide
  · have hNe : (reqMs == 0) = false := by simp [hZero]
    simp only [coalesceDozeWakeup, hNe, Bool.false_eq_true, ↓reduceIte]
    have hMod := Nat.div_add_mod reqMs dozeCoalesceWindowMs
    have hWin : dozeCoalesceWindowMs = 60000 := rfl
    rw [hWin] at hMod ⊢
    by_cases hRem : reqMs % 60000 == 0
    · simp only [hRem, ↓reduceIte]
      have hMod0 : reqMs % 60000 = 0 := by simpa using hRem
      omega
    · simp only [hRem, Bool.false_eq_true, ↓reduceIte]
      have hLt := Nat.mod_lt reqMs (by decide : 0 < 60000)
      omega

theorem coalesceDozeWakeup_aligned (reqMs : Nat) :
    coalesceDozeWakeup reqMs % dozeCoalesceWindowMs = 0 := by
  by_cases hZero : reqMs = 0
  · subst hZero
    decide
  · have hNe : (reqMs == 0) = false := by simp [hZero]
    simp only [coalesceDozeWakeup, hNe, Bool.false_eq_true, ↓reduceIte]
    have hMod := Nat.div_add_mod reqMs dozeCoalesceWindowMs
    have hWin : dozeCoalesceWindowMs = 60000 := rfl
    rw [hWin] at hMod ⊢
    by_cases hRem : reqMs % 60000 == 0
    · simp only [hRem, ↓reduceIte]
      exact beq_iff_eq.mp hRem
    · simp only [hRem, Bool.false_eq_true, ↓reduceIte]
      have hLt := Nat.mod_lt reqMs (by decide : 0 < 60000)
      omega

theorem coalesceDozeWakeup_never_early (reqMs : Nat) :
    coalesceDozeWakeup reqMs >= reqMs := by
  by_cases hZero : reqMs = 0
  · subst hZero
    decide
  · have hNe : (reqMs == 0) = false := by simp [hZero]
    simp only [coalesceDozeWakeup, hNe, Bool.false_eq_true, ↓reduceIte]
    split <;> omega

theorem coalesceDozeWakeup_tight_upper_bound (reqMs : Nat) (hPos : reqMs > 0) :
    coalesceDozeWakeup reqMs < reqMs + dozeCoalesceWindowMs := by
  have hNe : (reqMs == 0) = false := by simp [Nat.ne_of_gt hPos]
  simp only [coalesceDozeWakeup, hNe, Bool.false_eq_true, ↓reduceIte]
  have hLt := Nat.mod_lt reqMs doze_window_positive
  have hWin : dozeCoalesceWindowMs = 60000 := rfl
  rw [hWin] at hLt ⊢
  by_cases hRem : reqMs % 60000 == 0
  · simp [hRem]
  · simp only [hRem, Bool.false_eq_true, ↓reduceIte]
    have hNot0 : reqMs % 60000 ≠ 0 := by simpa using hRem
    omega

theorem coalesceDozeWakeup_idempotent (reqMs : Nat) :
    coalesceDozeWakeup (coalesceDozeWakeup reqMs) = coalesceDozeWakeup reqMs := by
  have hPos := coalesceDozeWakeup_positive reqMs
  have hAln := coalesceDozeWakeup_aligned reqMs
  have hNe : (coalesceDozeWakeup reqMs == 0) = false := by
    have : coalesceDozeWakeup reqMs ≠ 0 := by
      have : dozeCoalesceWindowMs = 60000 := rfl
      omega
    simp [this]
  have hStep : ∀ x : Nat, (x == 0) = false → x % dozeCoalesceWindowMs = 0 →
      coalesceDozeWakeup x = x := by
    intro x hx hmod
    unfold coalesceDozeWakeup
    simp [hx, hmod]
  exact hStep (coalesceDozeWakeup reqMs) hNe hAln

theorem coalesceDozeWakeupU32_rejects_overflow (reqMs : Nat)
    (hBig : reqMs > u32MaxMs) :
    coalesceDozeWakeupU32 reqMs = none := by
  have hGe := coalesceDozeWakeup_never_early reqMs
  unfold coalesceDozeWakeupU32
  have hNot : ¬ (coalesceDozeWakeup reqMs <= u32MaxMs) := by omega
  simp [hNot]

theorem coalesceDozeWakeupU32_sound (reqMs outMs : Nat)
    (h : coalesceDozeWakeupU32 reqMs = some outMs) :
    outMs <= u32MaxMs ∧
    outMs >= reqMs ∧
    outMs >= dozeCoalesceWindowMs ∧
    outMs % dozeCoalesceWindowMs = 0 := by
  unfold coalesceDozeWakeupU32 at h
  dsimp only at h
  split at h
  · rename_i hLe
    simp at h
    subst h
    exact ⟨hLe, coalesceDozeWakeup_never_early reqMs,
      coalesceDozeWakeup_positive reqMs, coalesceDozeWakeup_aligned reqMs⟩
  · cases h

theorem checkpointFrozenApp_requires_clean_frozen (s : AppSlot) (route scroll : Nat)
    (hBad : s.state ≠ lifeCachedFrozen ∨ s.sensorsActive = true ∨ s.wakelockHeldMs ≠ 0) :
    checkpointFrozenApp s route scroll = none := by
  unfold checkpointFrozenApp
  rcases hBad with hNe | hSens | hWl
  · simp [hNe]
  · simp [hSens]
  · simp [hWl]

theorem resumeCheckpointedApp_requires_checkpoint (s : AppSlot) (nowMs : Nat)
    (hBad : s.state ≠ lifeCheckpointedSwapped ∨ s.hasCheckpoint = false) :
    resumeCheckpointedApp s nowMs = none := by
  cases hBad with
  | inl hNe => simp [resumeCheckpointedApp, hNe]
  | inr hNoCp => simp [resumeCheckpointedApp, hNoCp]

theorem resumeCheckpointedApp_clears_checkpoint (s s' : AppSlot) (nowMs route scroll : Nat)
    (h : resumeCheckpointedApp s nowMs = some (s', route, scroll)) :
    s'.hasCheckpoint = false ∧
    s'.checkpointRoute = 0 ∧
    s'.checkpointScroll = 0 ∧
    s'.state = lifeForegroundActive := by
  unfold resumeCheckpointedApp at h
  split at h
  · simp at h
    rcases h with ⟨rfl, _, _⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

theorem checkpoint_resume_roundtrip (s : AppSlot) (route scroll nowMs : Nat)
    (hFrz : s.state = lifeCachedFrozen)
    (hSens : s.sensorsActive = false)
    (hWl : s.wakelockHeldMs = 0) :
    ∃ s' s'', checkpointFrozenApp s route scroll = some s' ∧
      resumeCheckpointedApp s' nowMs = some (s'', route, scroll) ∧
      s''.state = lifeForegroundActive ∧
      s''.bgTicks = 0 ∧
      s''.cpuQuotaUs = fgCpuQuotaUs ∧
      s''.hasCheckpoint = false ∧
      s''.checkpointRoute = 0 ∧
      s''.checkpointScroll = 0 ∧
      s''.appId = s.appId := by
  simp [checkpointFrozenApp, resumeCheckpointedApp, hFrz, hSens, hWl, lifeCheckpointedSwapped]

theorem isJetsamEvictable_invalid_false (s : AppSlot) (nowMs : Nat)
    (hInv : isValidLifeState s.state = false) :
    isJetsamEvictable s nowMs = false := by
  simp [isJetsamEvictable, hInv]

theorem isJetsamEvictable_foreground_false (s : AppSlot) (nowMs : Nat)
    (hFg : s.state = lifeForegroundActive) :
    isJetsamEvictable s nowMs = false := by
  simp [isJetsamEvictable, hFg, isValidLifeState, lifeForegroundActive, lifeEvicted]

theorem isJetsamEvictable_hud_lease_false (s : AppSlot) (nowMs : Nat)
    (hLease : s.state = lifeFgServiceLease)
    (hHud : hasValidHudLease s nowMs = true) :
    isJetsamEvictable s nowMs = false := by
  simp [isJetsamEvictable, hLease, hHud, isValidLifeState, lifeFgServiceLease, lifeForegroundActive, lifeEvicted]

theorem isJetsamEvictable_evicted_false (s : AppSlot) (nowMs : Nat)
    (hEv : s.state = lifeEvicted) :
    isJetsamEvictable s nowMs = false := by
  simp [isJetsamEvictable, hEv, isValidLifeState, lifeEvicted, lifeForegroundActive, lifeFgServiceLease]

theorem isJetsamEvictable_swapped_true (s : AppSlot) (nowMs : Nat)
    (hSw : s.state = lifeCheckpointedSwapped) :
    isJetsamEvictable s nowMs = true := by
  simp [isJetsamEvictable, hSw, isValidLifeState, lifeCheckpointedSwapped, lifeForegroundActive, lifeFgServiceLease, lifeEvicted]

theorem isJetsamEvictable_frozen_true (s : AppSlot) (nowMs : Nat)
    (hFrz : s.state = lifeCachedFrozen) :
    isJetsamEvictable s nowMs = true := by
  simp [isJetsamEvictable, hFrz, isValidLifeState, lifeCachedFrozen, lifeForegroundActive, lifeFgServiceLease, lifeEvicted]

theorem isJetsamEvictable_paused_true (s : AppSlot) (nowMs : Nat)
    (hP : s.state = lifeVisiblePaused) :
    isJetsamEvictable s nowMs = true := by
  simp [isJetsamEvictable, hP, isValidLifeState, lifeVisiblePaused, lifeForegroundActive, lifeFgServiceLease, lifeEvicted]

theorem isJetsamEvictable_created_true (s : AppSlot) (nowMs : Nat)
    (hC : s.state = lifeCreated) :
    isJetsamEvictable s nowMs = true := by
  simp [isJetsamEvictable, hC, isValidLifeState, lifeCreated, lifeForegroundActive, lifeFgServiceLease, lifeEvicted]

theorem jetsamPriorityRank_invalid_zero (s : AppSlot) (nowMs : Nat)
    (hInv : isValidLifeState s.state = false) :
    jetsamPriorityRank s nowMs = 0 := by
  simp [jetsamPriorityRank, isJetsamEvictable_invalid_false s nowMs hInv]

theorem jetsamPriorityRank_swapped (s : AppSlot) (nowMs : Nat)
    (hSw : s.state = lifeCheckpointedSwapped) :
    jetsamPriorityRank s nowMs = 5 := by
  simp [jetsamPriorityRank, isJetsamEvictable_swapped_true s nowMs hSw, hSw]

theorem jetsamPriorityRank_frozen (s : AppSlot) (nowMs : Nat)
    (hFrz : s.state = lifeCachedFrozen) :
    jetsamPriorityRank s nowMs = 4 := by
  simp [jetsamPriorityRank, isJetsamEvictable_frozen_true s nowMs hFrz, hFrz, lifeCachedFrozen, lifeCheckpointedSwapped]

theorem jetsamPriorityRank_paused (s : AppSlot) (nowMs : Nat)
    (hP : s.state = lifeVisiblePaused) :
    jetsamPriorityRank s nowMs = 3 := by
  simp [jetsamPriorityRank, isJetsamEvictable_paused_true s nowMs hP, hP, lifeVisiblePaused, lifeCachedFrozen, lifeCheckpointedSwapped]

theorem jetsamPriorityRank_created (s : AppSlot) (nowMs : Nat)
    (hC : s.state = lifeCreated) :
    jetsamPriorityRank s nowMs = 2 := by
  simp [jetsamPriorityRank, isJetsamEvictable_created_true s nowMs hC, hC, lifeCreated, lifeVisiblePaused, lifeCachedFrozen, lifeCheckpointedSwapped]

theorem jetsamPriorityRank_non_evictable (s : AppSlot) (nowMs : Nat)
    (hNo : isJetsamEvictable s nowMs = false) :
    jetsamPriorityRank s nowMs = 0 := by
  simp [jetsamPriorityRank, hNo]

theorem jetsamPriorityRank_strict_order (sSw sFrz sP sCr sUnatt sProt : AppSlot) (nowMs : Nat)
    (hSw : sSw.state = lifeCheckpointedSwapped)
    (hFrz : sFrz.state = lifeCachedFrozen)
    (hP : sP.state = lifeVisiblePaused)
    (hCr : sCr.state = lifeCreated)
    (hUnattSt : sUnatt.state = lifeFgServiceLease)
    (hUnattHud : hasValidHudLease sUnatt nowMs = false)
    (hProt : isJetsamEvictable sProt nowMs = false) :
    jetsamPriorityRank sSw nowMs > jetsamPriorityRank sFrz nowMs ∧
    jetsamPriorityRank sFrz nowMs > jetsamPriorityRank sP nowMs ∧
    jetsamPriorityRank sP nowMs > jetsamPriorityRank sCr nowMs ∧
    jetsamPriorityRank sCr nowMs > jetsamPriorityRank sUnatt nowMs ∧
    jetsamPriorityRank sUnatt nowMs > jetsamPriorityRank sProt nowMs := by
  have hUnattRank : jetsamPriorityRank sUnatt nowMs = 1 := by
    simp [jetsamPriorityRank, isJetsamEvictable, isValidLifeState, hUnattSt, hUnattHud,
      lifeFgServiceLease, lifeForegroundActive, lifeEvicted, lifeCheckpointedSwapped,
      lifeCachedFrozen, lifeVisiblePaused, lifeCreated]
  rw [jetsamPriorityRank_swapped sSw nowMs hSw,
      jetsamPriorityRank_frozen sFrz nowMs hFrz,
      jetsamPriorityRank_paused sP nowMs hP,
      jetsamPriorityRank_created sCr nowMs hCr,
      hUnattRank,
      jetsamPriorityRank_non_evictable sProt nowMs hProt]
  decide

theorem prefersJetsamCandidate_rank_ge (cand best : AppSlot) (nowMs : Nat)
    (h : prefersJetsamCandidate cand best nowMs = true) :
    jetsamPriorityRank cand nowMs >= jetsamPriorityRank best nowMs := by
  unfold prefersJetsamCandidate at h
  dsimp only at h
  by_cases hGt : jetsamPriorityRank cand nowMs > jetsamPriorityRank best nowMs
  · omega
  · by_cases hLt : jetsamPriorityRank cand nowMs < jetsamPriorityRank best nowMs
    · simp [hGt, hLt] at h
    · omega

theorem prefersJetsamCandidate_false_rank_le (cand best : AppSlot) (nowMs : Nat)
    (h : prefersJetsamCandidate cand best nowMs = false) :
    jetsamPriorityRank best nowMs >= jetsamPriorityRank cand nowMs := by
  unfold prefersJetsamCandidate at h
  dsimp only at h
  by_cases hGt : jetsamPriorityRank cand nowMs > jetsamPriorityRank best nowMs
  · simp [hGt] at h
  · omega

theorem selectBestJetsamSlot_mem (slots : List AppSlot) (nowMs : Nat) (v : AppSlot)
    (h : selectBestJetsamSlot slots nowMs = some v) :
    v ∈ slots := by
  induction slots with
  | nil => simp [selectBestJetsamSlot] at h
  | cons s rest ih =>
    simp only [selectBestJetsamSlot] at h
    cases hRest : selectBestJetsamSlot rest nowMs with
    | none =>
      simp only [hRest] at h
      split at h
      · injection h with hv
        subst hv
        exact List.mem_cons_self
      · cases h
    | some best =>
      simp only [hRest] at h
      split at h
      · split at h
        · injection h with hv
          subst hv
          exact List.mem_cons_self
        · injection h with hv
          subst hv
          exact List.mem_cons_of_mem s (ih hRest)
      · injection h with hv
        subst hv
        exact List.mem_cons_of_mem s (ih hRest)

theorem selectBestJetsamSlot_evictable (slots : List AppSlot) (nowMs : Nat) (v : AppSlot)
    (h : selectBestJetsamSlot slots nowMs = some v) :
    isJetsamEvictable v nowMs = true := by
  induction slots with
  | nil => simp [selectBestJetsamSlot] at h
  | cons s rest ih =>
    simp only [selectBestJetsamSlot] at h
    cases hRest : selectBestJetsamSlot rest nowMs with
    | none =>
      simp only [hRest] at h
      cases hEv : isJetsamEvictable s nowMs with
      | true =>
        simp [hEv] at h
        subst h
        exact hEv
      | false =>
        simp [hEv] at h
    | some best =>
      simp only [hRest] at h
      cases hEv : isJetsamEvictable s nowMs with
      | true =>
        simp only [hEv, ↓reduceIte] at h
        split at h
        · injection h with hv
          subst hv
          exact hEv
        · injection h with hv
          subst hv
          exact ih hRest
      | false =>
        simp only [hEv, Bool.false_eq_true, ↓reduceIte] at h
        injection h with hv
        subst hv
        exact ih hRest

theorem selectBestJetsamSlot_some_of_evictable_mem (slots : List AppSlot) (nowMs : Nat) (u : AppSlot)
    (hMem : u ∈ slots)
    (hEv : isJetsamEvictable u nowMs = true) :
    ∃ v, selectBestJetsamSlot slots nowMs = some v := by
  induction slots with
  | nil => cases hMem
  | cons s rest ih =>
    simp only [selectBestJetsamSlot]
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      cases hRest : selectBestJetsamSlot rest nowMs with
      | none => exact ⟨u, by simp [hEv]⟩
      | some best =>
        cases hCmp : prefersJetsamCandidate u best nowMs with
        | true => exact ⟨u, by simp [hEv, hCmp]⟩
        | false => exact ⟨best, by simp [hEv, hCmp]⟩
    | inr hInRest =>
      obtain ⟨best, hBest⟩ := ih hInRest
      simp only [hBest]
      cases hEvS : isJetsamEvictable s nowMs with
      | false => exact ⟨best, by simp⟩
      | true =>
        cases hCmp : prefersJetsamCandidate s best nowMs with
        | true => exact ⟨s, by simp⟩
        | false => exact ⟨best, by simp⟩

theorem selectBestJetsamSlot_maximizes_rank (slots : List AppSlot) (nowMs : Nat) (v u : AppSlot)
    (h : selectBestJetsamSlot slots nowMs = some v)
    (hMem : u ∈ slots)
    (hEvU : isJetsamEvictable u nowMs = true) :
    jetsamPriorityRank u nowMs <= jetsamPriorityRank v nowMs := by
  induction slots generalizing v with
  | nil => cases hMem
  | cons s rest ih =>
    simp only [selectBestJetsamSlot] at h
    cases hRest : selectBestJetsamSlot rest nowMs with
    | none =>
      simp only [hRest] at h
      cases List.mem_cons.mp hMem with
      | inl hEq =>
        subst hEq
        simp [hEvU] at h
        subst h
        omega
      | inr hInRest =>
        obtain ⟨best, hBest⟩ := selectBestJetsamSlot_some_of_evictable_mem rest nowMs u hInRest hEvU
        rw [hRest] at hBest
        cases hBest
    | some best =>
      simp only [hRest] at h
      cases List.mem_cons.mp hMem with
      | inl hEq =>
        subst hEq
        simp only [hEvU, ↓reduceIte] at h
        cases hCmp : prefersJetsamCandidate u best nowMs with
        | true =>
          simp only [hCmp, ↓reduceIte] at h
          injection h with hv
          subst hv
          omega
        | false =>
          simp only [hCmp, Bool.false_eq_true, ↓reduceIte] at h
          injection h with hv
          subst hv
          exact prefersJetsamCandidate_false_rank_le u best nowMs hCmp
      | inr hInRest =>
        have hLeBest := ih best hRest hInRest
        cases hEvS : isJetsamEvictable s nowMs with
        | false =>
          simp only [hEvS, Bool.false_eq_true, ↓reduceIte] at h
          injection h with hv
          subst hv
          exact hLeBest
        | true =>
          simp only [hEvS, ↓reduceIte] at h
          cases hCmp : prefersJetsamCandidate s best nowMs with
          | true =>
            simp only [hCmp, ↓reduceIte] at h
            injection h with hv
            subst hv
            have hGe := prefersJetsamCandidate_rank_ge s best nowMs hCmp
            omega
          | false =>
            simp only [hCmp, Bool.false_eq_true, ↓reduceIte] at h
            injection h with hv
            subst hv
            exact hLeBest

theorem selectJetsamVictim_sound (slots : List AppSlot) (nowMs vid : Nat)
    (h : selectJetsamVictim slots nowMs = some vid) :
    ∃ s, s ∈ slots ∧ s.appId = vid ∧
      isValidLifeState s.state = true ∧
      isJetsamEvictable s nowMs = true ∧
      s.state ≠ lifeForegroundActive ∧
      ¬(s.state = lifeFgServiceLease ∧ hasValidHudLease s nowMs = true) ∧
      s.state ≠ lifeEvicted := by
  simp only [selectJetsamVictim] at h
  cases hBest : selectBestJetsamSlot slots nowMs with
  | none => simp [hBest] at h
  | some s =>
    simp [hBest] at h
    have hMem := selectBestJetsamSlot_mem slots nowMs s hBest
    have hEv := selectBestJetsamSlot_evictable slots nowMs s hBest
    have hVal : isValidLifeState s.state = true := by
      cases hv : isValidLifeState s.state with
      | true => rfl
      | false =>
        rw [isJetsamEvictable_invalid_false s nowMs hv] at hEv
        cases hEv
    have hNotFg : s.state ≠ lifeForegroundActive := by
      intro hFg
      rw [isJetsamEvictable_foreground_false s nowMs hFg] at hEv
      cases hEv
    have hNotLeaseHud : ¬(s.state = lifeFgServiceLease ∧ hasValidHudLease s nowMs = true) := by
      intro hLH
      rw [isJetsamEvictable_hud_lease_false s nowMs hLH.1 hLH.2] at hEv
      cases hEv
    have hNotEv : s.state ≠ lifeEvicted := by
      intro hEvSt
      rw [isJetsamEvictable_evicted_false s nowMs hEvSt] at hEv
      cases hEv
    exact ⟨s, hMem, h, hVal, hEv, hNotFg, hNotLeaseHud, hNotEv⟩

theorem selectJetsamVictim_none_when_all_protected (slots : List AppSlot) (nowMs : Nat)
    (hAll : ∀ s ∈ slots, isJetsamEvictable s nowMs = false) :
    selectJetsamVictim slots nowMs = none := by
  have hNone : selectBestJetsamSlot slots nowMs = none := by
    induction slots with
    | nil => rfl
    | cons s rest ih =>
      have hS := hAll s List.mem_cons_self
      have hRest := ih (fun x hx => hAll x (List.mem_cons_of_mem s hx))
      simp [selectBestJetsamSlot, hRest, hS]
  simp [selectJetsamVictim, hNone]

theorem evictAppSlot_never_evicts_foreground (s : AppSlot) (nowMs : Nat)
    (hFg : s.state = lifeForegroundActive) :
    evictAppSlot s nowMs = none := by
  simp [evictAppSlot, isJetsamEvictable_foreground_false s nowMs hFg]

theorem evictAppSlot_never_evicts_hud_lease (s : AppSlot) (nowMs : Nat)
    (hLease : s.state = lifeFgServiceLease)
    (hHud : hasValidHudLease s nowMs = true) :
    evictAppSlot s nowMs = none := by
  simp [evictAppSlot, isJetsamEvictable_hud_lease_false s nowMs hLease hHud]

theorem evictAppSlot_sets_evicted_and_zeroes (s s' : AppSlot) (nowMs : Nat)
    (h : evictAppSlot s nowMs = some s') :
    s'.state = lifeEvicted ∧
    s'.cpuQuotaUs = frozenCpuQuotaUs ∧
    s'.sensorsActive = false ∧
    s'.wakelockHeldMs = 0 ∧
    s'.hasLiveActivityHud = false ∧
    s'.hudCompositorAttested = false := by
  unfold evictAppSlot at h
  split at h
  · injection h with hs
    subst hs
    simp
  · cases h

def rogueBgApp : AppSlot :=
  { appId := 901
    state := lifeVisiblePaused
    bgTicks := 0
    cpuQuotaUs := fgCpuQuotaUs
    hasLiveActivityHud := false
    hudCompositorAttested := false
    hudLeaseExpiryMs := 0
    sensorsActive := true
    wakelockHeldMs := 4500
    checkpointRoute := 0
    checkpointScroll := 0
    hasCheckpoint := false
    memFootprintKb := 4096
    lastActiveTick := 10 }

def spoofedHudApp : AppSlot :=
  { appId := 902
    state := lifeFgServiceLease
    bgTicks := 0
    cpuQuotaUs := fgCpuQuotaUs
    hasLiveActivityHud := true
    hudCompositorAttested := false
    hudLeaseExpiryMs := 99999
    sensorsActive := true
    wakelockHeldMs := 999999
    checkpointRoute := 0
    checkpointScroll := 0
    hasCheckpoint := false
    memFootprintKb := 8192
    lastActiveTick := 5 }

def evictedApp : AppSlot :=
  { appId := 666
    state := lifeEvicted
    bgTicks := 3
    cpuQuotaUs := 0
    hasLiveActivityHud := false
    hudCompositorAttested := false
    hudLeaseExpiryMs := 0
    sensorsActive := false
    wakelockHeldMs := 0
    checkpointRoute := 0
    checkpointScroll := 0
    hasCheckpoint := false
    memFootprintKb := 0
    lastActiveTick := 0 }

def jetsamPressureTable : List AppSlot :=
  [ { appId := 101, state := lifeForegroundActive, bgTicks := 0, cpuQuotaUs := fgCpuQuotaUs,
      hasLiveActivityHud := false, hudCompositorAttested := false, hudLeaseExpiryMs := 0,
      sensorsActive := true, wakelockHeldMs := 2000,
      checkpointRoute := 1, checkpointScroll := 0, hasCheckpoint := false,
      memFootprintKb := 10000, lastActiveTick := 100 },
    { appId := 102, state := lifeFgServiceLease, bgTicks := 0, cpuQuotaUs := serviceLeaseCpuQuotaUs,
      hasLiveActivityHud := true, hudCompositorAttested := true, hudLeaseExpiryMs := 5000,
      sensorsActive := true, wakelockHeldMs := 1000,
      checkpointRoute := 2, checkpointScroll := 0, hasCheckpoint := false,
      memFootprintKb := 10000, lastActiveTick := 90 },
    { appId := 103, state := lifeVisiblePaused, bgTicks := 1, cpuQuotaUs := visiblePausedCpuQuotaUs,
      hasLiveActivityHud := false, hudCompositorAttested := false, hudLeaseExpiryMs := 0,
      sensorsActive := false, wakelockHeldMs := 0,
      checkpointRoute := 3, checkpointScroll := 0, hasCheckpoint := false,
      memFootprintKb := 4096, lastActiveTick := 50 },
    { appId := 104, state := lifeCachedFrozen, bgTicks := 3, cpuQuotaUs := frozenCpuQuotaUs,
      hasLiveActivityHud := false, hudCompositorAttested := false, hudLeaseExpiryMs := 0,
      sensorsActive := false, wakelockHeldMs := 0,
      checkpointRoute := 4, checkpointScroll := 0, hasCheckpoint := false,
      memFootprintKb := 4096, lastActiveTick := 40 },
    { appId := 105, state := lifeCheckpointedSwapped, bgTicks := 5, cpuQuotaUs := frozenCpuQuotaUs,
      hasLiveActivityHud := false, hudCompositorAttested := false, hudLeaseExpiryMs := 0,
      sensorsActive := false, wakelockHeldMs := 0,
      checkpointRoute := 5, checkpointScroll := 250, hasCheckpoint := true,
      memFootprintKb := 4096, lastActiveTick := 30 } ]

theorem attack_evicted_cannot_resurrect :
    stepLifecycleTick evictedApp (some 666) 100 = evictedApp ∧
    stepLifecycleTick evictedApp none 100 = evictedApp ∧
    stepLifecycleTicks evictedApp 5 none 100 = evictedApp := by
  decide

theorem attack_unattested_hud_cannot_evade_freeze_or_wakelock :
    (stepLifecycleTick spoofedHudApp none 100).state = lifeVisiblePaused ∧
    (stepLifecycleTick spoofedHudApp none 100).wakelockHeldMs = 0 ∧
    (stepLifecycleTick spoofedHudApp none 100).cpuQuotaUs = visiblePausedCpuQuotaUs ∧
    (stepLifecycleTicks spoofedHudApp 3 none 100).state = lifeCachedFrozen ∧
    (stepLifecycleTicks spoofedHudApp 3 none 100).cpuQuotaUs = 0 := by
  decide

theorem attack_rogue_bg_wakelock_killed_at_5000ms :
    enforceWakelockTimeout 5000 false = 0 ∧
    enforceWakelockTimeout 99999 false = 0 ∧
    enforceWakelockTimeout 4999 false = 4999 ∧
    enforceWakelockTimeout 5000 true = 5000 := by
  decide

theorem attack_doze_timer_storm_coalesced :
    coalesceDozeWakeup 0 = 60000 ∧
    coalesceDozeWakeup 1 = 60000 ∧
    coalesceDozeWakeup 1234 = 60000 ∧
    coalesceDozeWakeup 59999 = 60000 ∧
    coalesceDozeWakeup 60000 = 60000 ∧
    coalesceDozeWakeup 60001 = 120000 ∧
    coalesceDozeWakeupU32 4294967295 = none := by
  decide

theorem attack_jetsam_skips_foreground_and_attested_hud_lease :
    selectJetsamVictim jetsamPressureTable 1000 = some 105 ∧
    selectJetsamVictim (jetsamPressureTable.filter (fun s => s.appId != 105)) 1000 = some 104 ∧
    selectJetsamVictim (jetsamPressureTable.filter (fun s => s.appId != 105 && s.appId != 104)) 1000 = some 103 ∧
    selectJetsamVictim (jetsamPressureTable.filter (fun s => s.appId == 101 || s.appId == 102)) 1000 = none := by
  decide

theorem attack_invalid_state_not_jetsam_evictable :
    isJetsamEvictable { rogueBgApp with state := 999 } 100 = false ∧
    jetsamPriorityRank { rogueBgApp with state := 999 } 100 = 0 := by
  decide

theorem attack_checkpoint_roundtrip_clears_flag :
    (match checkpointFrozenApp (stepLifecycleTicks rogueBgApp 3 none 100) 42 1337 with
     | none => false
     | some cp =>
       (stepLifecycleTick cp (some 901) 101).state == lifeCheckpointedSwapped &&
       match resumeCheckpointedApp cp 102 with
       | none => false
       | some (resumed, route, scroll) =>
         resumed.appId == 901 &&
         resumed.state == lifeForegroundActive &&
         resumed.cpuQuotaUs == fgCpuQuotaUs &&
         resumed.hasCheckpoint == false &&
         resumed.checkpointRoute == 0 &&
         resumed.checkpointScroll == 0 &&
         route == 42 &&
         scroll == 1337) = true := by
  decide

theorem coalesceDozeWakeup_zero_eq_window :
    coalesceDozeWakeup 0 = 60000 := by
  decide

structure AppSlot64 where
  appId : BitVec 32
  state : Nat
  isCritical : Bool
  hasHudLease : Bool
  hudLeaseExpiryMs : BitVec 64
  hasCheckpoint : Bool
  deriving DecidableEq

structure LifecycleGov64 where
  attestedFgAppId : BitVec 32
  currentMs : BitVec 64
  evictedTombstones : List (BitVec 32)
  deriving DecidableEq

def isJetsamEvictable64 (gov : LifecycleGov64) (s : AppSlot64) : Bool :=
  if s.isCritical then false
  else if s.state == lifeForegroundActive then false
  else if s.state == lifeEvicted then false
  else if s.hasHudLease && gov.currentMs < s.hudLeaseExpiryMs then false
  else true

def registerApp64 (gov : LifecycleGov64) (appId : BitVec 32) : Option AppSlot64 :=
  if appId == BitVec.ofNat 32 0 || gov.evictedTombstones.any (fun tid => tid == appId) then
    none
  else
    some
      { appId := appId
        state := lifeCreated
        isCritical := false
        hasHudLease := false
        hudLeaseExpiryMs := BitVec.ofNat 64 0
        hasCheckpoint := false }

def evictApp64 (gov : LifecycleGov64) (s : AppSlot64) : Option (LifecycleGov64 × AppSlot64) :=
  if !isJetsamEvictable64 gov s then
    none
  else
    let nextFg := if gov.attestedFgAppId == s.appId then BitVec.ofNat 32 0 else gov.attestedFgAppId
    let nextGov :=
      { gov with
        attestedFgAppId := nextFg
        evictedTombstones := s.appId :: gov.evictedTombstones }
    some (nextGov, { s with state := lifeEvicted, hasCheckpoint := false })

def resumeCheckpointedApp64 (gov : LifecycleGov64) (s : AppSlot64) : Option AppSlot64 :=
  if gov.attestedFgAppId != s.appId || s.appId == BitVec.ofNat 32 0 then
    none
  else if s.state != lifeCheckpointedSwapped || !s.hasCheckpoint then
    none
  else
    some { s with state := lifeForegroundActive, hasCheckpoint := false }

theorem isJetsamEvictable64_protects_critical (gov : LifecycleGov64) (s : AppSlot64)
    (hCrit : s.isCritical = true) :
    isJetsamEvictable64 gov s = false := by
  simp [isJetsamEvictable64, hCrit]

theorem trackB_lifecycle_doze_exploit_rejections :
    let gov0 : LifecycleGov64 :=
      { attestedFgAppId := BitVec.ofNat 32 101, currentMs := BitVec.ofNat 64 1000, evictedTombstones := [] }
    let criticalSlot : AppSlot64 :=
      { appId := BitVec.ofNat 32 100, state := lifeCachedFrozen, isCritical := true,
        hasHudLease := false, hudLeaseExpiryMs := BitVec.ofNat 64 0, hasCheckpoint := false }
    let bgCheckpointed : AppSlot64 :=
      { appId := BitVec.ofNat 32 901, state := lifeCheckpointedSwapped, isCritical := false,
        hasHudLease := false, hudLeaseExpiryMs := BitVec.ofNat 64 0, hasCheckpoint := true }
    let bgNormal : AppSlot64 :=
      { appId := BitVec.ofNat 32 202, state := lifeCachedFrozen, isCritical := false,
        hasHudLease := false, hudLeaseExpiryMs := BitVec.ofNat 64 0, hasCheckpoint := false }
    coalesceDozeWakeup 0 = 60000 ∧
      evictApp64 gov0 criticalSlot = none ∧
      resumeCheckpointedApp64 gov0 bgCheckpointed = none ∧
      (match evictApp64 gov0 bgNormal with
       | none => false
       | some (gov1, _) => (registerApp64 gov1 (BitVec.ofNat 32 202)).isNone) = true := by
  decide

end BraceApp
