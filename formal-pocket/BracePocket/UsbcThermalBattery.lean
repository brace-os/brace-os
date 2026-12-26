import BracePocket.Common

set_option autoImplicit false

namespace BracePocket

def usbModeChargeOnly : Nat := 0
def usbModeDataEnabled : Nat := 1

def tempNormalMaxMc : Nat := 42000
def tempThrottleMc : Nat := 46000
def tempCriticalShutdownMc : Nat := 85000
def tempHysteresisMc : Nat := 3000
def tempThrottleClearMc : Nat := tempThrottleMc - tempHysteresisMc

def batteryLongevityCapPct : Nat := 80
def batteryFullPct : Nat := 100
def batteryChargeMaxTempMc : Nat := 45000

def coreClassLittleA520 : Nat := 0
def coreClassBigA720 : Nat := 1
def compositorMinQuotaUs : Nat := 8333

def littleCoreCount : Nat := 4
def bigCoreCount : Nat := 4

inductive UsbMode where
  | chargeOnly
  | dataEnabled
  deriving DecidableEq, Repr

def UsbMode.toCode : UsbMode → Nat
  | .chargeOnly => usbModeChargeOnly
  | .dataEnabled => usbModeDataEnabled

inductive UsbRequest where
  | negotiateCharge
  | requestDataMtp
  | requestDataAdb
  | requestHidGadget
  | requestBadUsbDescriptor
  | requestAltMode
  | requestDebugAccessory
  | requestPowerDeliveryData
  | requestDmaGadget
  deriving DecidableEq, Repr

def UsbRequest.wantsData : UsbRequest → Bool
  | .negotiateCharge => false
  | .requestDataMtp => true
  | .requestDataAdb => true
  | .requestHidGadget => true
  | .requestBadUsbDescriptor => true
  | .requestAltMode => true
  | .requestDebugAccessory => true
  | .requestPowerDeliveryData => true
  | .requestDmaGadget => true

structure UsbPortState where
  lock : LockState
  mode : UsbMode
  phyDataLinesConnected : Bool
  deriving DecidableEq, Repr

def UsbPortState.invariant (s : UsbPortState) : Prop :=
  s.lock ≠ .unlocked → s.mode = .chargeOnly ∧ s.phyDataLinesConnected = false

def enforceUsbFirewall (lock : LockState) (req : UsbRequest) (userAuthorized : Bool) : UsbPortState :=
  match lock with
  | .unlocked =>
    if req.wantsData && userAuthorized then
      { lock := .unlocked, mode := .dataEnabled, phyDataLinesConnected := true }
    else
      { lock := .unlocked, mode := .chargeOnly, phyDataLinesConnected := false }
  | st =>
    { lock := st, mode := .chargeOnly, phyDataLinesConnected := false }

def usbModeCode (lock : LockState) (req : UsbRequest) (userAuthorized : Bool) : Nat :=
  (enforceUsbFirewall lock req userAuthorized).mode.toCode

def transitionUsbLock (s : UsbPortState) (newLock : LockState) : UsbPortState :=
  match s.lock with
  | .emergencyWiped =>
    { lock := .emergencyWiped, mode := .chargeOnly, phyDataLinesConnected := false }
  | _ =>
    { lock := newLock, mode := .chargeOnly, phyDataLinesConnected := false }

def usbFirewallStep (s : UsbPortState) (req : UsbRequest) (userAuthorized : Bool) : UsbPortState :=
  enforceUsbFirewall s.lock req userAuthorized

inductive CoreClass where
  | littleA520
  | bigA720
  deriving DecidableEq, Repr

def CoreClass.toCode : CoreClass → Nat
  | .littleA520 => coreClassLittleA520
  | .bigA720 => coreClassBigA720

inductive ThermalRegime where
  | normal
  | throttled
  | criticalShutdown
  deriving DecidableEq, Repr

structure ClusterPolicy where
  littleOnline : Nat
  bigOnline : Nat
  littleCapPct : Nat
  bigCapPct : Nat
  compositorQuotaUs : Nat
  shutdownRequested : Bool
  deriving DecidableEq, Repr

structure ThermalState where
  regime : ThermalRegime
  tempMc : Nat
  policy : ClusterPolicy
  deriving DecidableEq, Repr

def policyForRegime : ThermalRegime → ClusterPolicy
  | .normal =>
    { littleOnline := littleCoreCount
      bigOnline := bigCoreCount
      littleCapPct := 100
      bigCapPct := 100
      compositorQuotaUs := compositorMinQuotaUs
      shutdownRequested := false }
  | .throttled =>
    { littleOnline := littleCoreCount
      bigOnline := 2
      littleCapPct := 80
      bigCapPct := 50
      compositorQuotaUs := compositorMinQuotaUs
      shutdownRequested := false }
  | .criticalShutdown =>
    { littleOnline := 0
      bigOnline := 0
      littleCapPct := 0
      bigCapPct := 0
      compositorQuotaUs := 0
      shutdownRequested := true }

def isWithinNormalTempEnvelope (tempMc : Nat) : Bool :=
  tempMc ≤ tempNormalMaxMc

def nextThermalRegime (prev : ThermalRegime) (tempMc : Nat) : ThermalRegime :=
  if tempMc ≥ tempCriticalShutdownMc then
    .criticalShutdown
  else
    match prev with
    | .criticalShutdown => .criticalShutdown
    | .normal =>
      if tempMc ≥ tempThrottleMc then .throttled else .normal
    | .throttled =>
      if tempMc < tempThrottleClearMc then .normal else .throttled

def stepThermal (s : ThermalState) (newTempMc : Nat) : ThermalState :=
  let r := nextThermalRegime s.regime newTempMc
  { regime := r, tempMc := newTempMc, policy := policyForRegime r }

def clampCompositorQuota (requestedUs : Nat) : Nat :=
  if requestedUs < compositorMinQuotaUs then compositorMinQuotaUs else requestedUs

def allocateWorkerQuota (totalBudgetUs workerReqUs : Nat) : Option (Nat × Nat) :=
  if totalBudgetUs < compositorMinQuotaUs then
    none
  else
    let remaining := totalBudgetUs - compositorMinQuotaUs
    let worker := if workerReqUs ≤ remaining then workerReqUs else remaining
    some (compositorMinQuotaUs, worker)

inductive ChargeDecision where
  | charging
  | stoppedTempCutoff
  | stoppedLongevityCap
  | stoppedFull
  | stoppedCriticalShutdown
  deriving DecidableEq, Repr

def ChargeDecision.allowsCurrent : ChargeDecision → Bool
  | .charging => true
  | _ => false

structure BatteryInput where
  socPct : Nat
  tempMc : Nat
  longevityCapEnabled : Bool
  thermalRegime : ThermalRegime
  deriving DecidableEq, Repr

def evaluateCharge (inp : BatteryInput) : ChargeDecision :=
  if inp.thermalRegime = .criticalShutdown || inp.tempMc ≥ tempCriticalShutdownMc then
    .stoppedCriticalShutdown
  else if inp.tempMc ≥ batteryChargeMaxTempMc then
    .stoppedTempCutoff
  else if inp.socPct ≥ batteryFullPct then
    .stoppedFull
  else if inp.longevityCapEnabled && inp.socPct ≥ batteryLongevityCapPct then
    .stoppedLongevityCap
  else
    .charging

structure SystemPowerState where
  usb : UsbPortState
  thermal : ThermalState
  battery : BatteryInput
  charge : ChargeDecision
  deriving DecidableEq, Repr

def SystemPowerState.invariant (s : SystemPowerState) : Prop :=
  s.usb.invariant ∧
  s.thermal.policy = policyForRegime s.thermal.regime ∧
  (s.thermal.regime ≠ .criticalShutdown → s.thermal.policy.compositorQuotaUs ≥ compositorMinQuotaUs) ∧
  s.thermal.policy.littleOnline ≤ littleCoreCount ∧
  s.thermal.policy.bigOnline ≤ bigCoreCount ∧
  (s.thermal.tempMc ≥ tempCriticalShutdownMc → s.thermal.regime = .criticalShutdown) ∧
  s.battery.thermalRegime = s.thermal.regime ∧
  s.battery.socPct ≤ batteryFullPct ∧
  s.charge = evaluateCharge s.battery ∧
  (s.charge.allowsCurrent = true →
    s.battery.tempMc < batteryChargeMaxTempMc ∧
    s.battery.tempMc < tempCriticalShutdownMc ∧
    s.battery.thermalRegime ≠ .criticalShutdown ∧
    s.battery.socPct < batteryFullPct ∧
    (s.battery.longevityCapEnabled = true → s.battery.socPct < batteryLongevityCapPct))

def initialSystemPower : SystemPowerState :=
  let initUsb : UsbPortState := { lock := .bfu, mode := .chargeOnly, phyDataLinesConnected := false }
  let initTh : ThermalState := { regime := .normal, tempMc := 30000, policy := policyForRegime .normal }
  let initBat : BatteryInput := { socPct := 50, tempMc := 30000, longevityCapEnabled := true, thermalRegime := .normal }
  { usb := initUsb, thermal := initTh, battery := initBat, charge := evaluateCharge initBat }

def stepSystemPower
    (s : SystemPowerState)
    (newLock : LockState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc : Nat)
    (newBatteryTempMc : Nat)
    (newSocPct : Nat)
    (longevityCapEnabled : Bool) : SystemPowerState :=
  let usb1 := transitionUsbLock s.usb newLock
  let usb2 :=
    if s.usb.lock == .unlocked && usb1.lock == .unlocked then
      usbFirewallStep usb1 usbReq userAuth
    else
      usb1
  let th := stepThermal s.thermal newSocTempMc
  let clampedSoc := if newSocPct ≤ batteryFullPct then newSocPct else batteryFullPct
  let bat : BatteryInput :=
    { socPct := clampedSoc
      tempMc := newBatteryTempMc
      longevityCapEnabled := longevityCapEnabled
      thermalRegime := th.regime }
  let ch := evaluateCharge bat
  { usb := usb2, thermal := th, battery := bat, charge := ch }

theorem canonical_usb_modes_exact :
    usbModeChargeOnly = 0 ∧ usbModeDataEnabled = 1 ∧ usbModeChargeOnly ≠ usbModeDataEnabled := by
  decide

theorem canonical_temp_thresholds_order :
    tempNormalMaxMc < tempThrottleClearMc ∧
    tempThrottleClearMc < batteryChargeMaxTempMc ∧
    batteryChargeMaxTempMc < tempThrottleMc ∧
    tempThrottleMc < tempCriticalShutdownMc := by
  decide

theorem canonical_throttle_clear_eq :
    tempThrottleClearMc = 43000 := by
  decide

theorem canonical_battery_constants_exact :
    batteryLongevityCapPct = 80 ∧
    batteryFullPct = 100 ∧
    batteryLongevityCapPct < batteryFullPct ∧
    batteryChargeMaxTempMc = 45000 := by
  decide

theorem canonical_core_classes_distinct :
    coreClassLittleA520 = 0 ∧
    coreClassBigA720 = 1 ∧
    CoreClass.littleA520.toCode ≠ CoreClass.bigA720.toCode := by
  decide

theorem canonical_compositor_quota_exact :
    compositorMinQuotaUs = 8333 ∧ compositorMinQuotaUs > 0 := by
  decide

theorem fairphone6_core_topology_eq_eight :
    littleCoreCount = 4 ∧ bigCoreCount = 4 ∧ littleCoreCount + bigCoreCount = 8 := by
  decide

theorem charge_cutoff_below_throttle :
    batteryChargeMaxTempMc < tempThrottleMc ∧
    tempThrottleMc - batteryChargeMaxTempMc = 1000 := by
  decide

theorem enforceUsbFirewall_non_unlocked_chargeOnly
    (lock : LockState) (req : UsbRequest) (auth : Bool) (h : lock ≠ .unlocked) :
    (enforceUsbFirewall lock req auth).mode = .chargeOnly := by
  cases lock <;> simp_all [enforceUsbFirewall]

theorem enforceUsbFirewall_non_unlocked_phy_disconnected
    (lock : LockState) (req : UsbRequest) (auth : Bool) (h : lock ≠ .unlocked) :
    (enforceUsbFirewall lock req auth).phyDataLinesConnected = false := by
  cases lock <;> simp_all [enforceUsbFirewall]

theorem enforceUsbFirewall_non_unlocked_code_zero
    (lock : LockState) (req : UsbRequest) (auth : Bool) (h : lock ≠ .unlocked) :
    usbModeCode lock req auth = usbModeChargeOnly := by
  simp [usbModeCode, enforceUsbFirewall_non_unlocked_chargeOnly lock req auth h, UsbMode.toCode]

theorem enforceUsbFirewall_non_unlocked_rejects_data
    (lock : LockState) (req : UsbRequest) (auth : Bool) (h : lock ≠ .unlocked) :
    (enforceUsbFirewall lock req auth).mode ≠ .dataEnabled ∧
    usbModeCode lock req auth ≠ usbModeDataEnabled := by
  have hm := enforceUsbFirewall_non_unlocked_chargeOnly lock req auth h
  constructor
  · rw [hm]; decide
  · simp [usbModeCode, hm, UsbMode.toCode, usbModeChargeOnly, usbModeDataEnabled]

theorem enforceUsbFirewall_unlocked_requires_auth
    (req : UsbRequest) :
    (enforceUsbFirewall .unlocked req false).mode = .chargeOnly ∧
    (enforceUsbFirewall .unlocked req false).phyDataLinesConnected = false := by
  simp [enforceUsbFirewall]

theorem enforceUsbFirewall_data_enabled_iff
    (lock : LockState) (req : UsbRequest) (auth : Bool) :
    (enforceUsbFirewall lock req auth).mode = .dataEnabled ↔
      lock = .unlocked ∧ req.wantsData = true ∧ auth = true := by
  cases lock <;> cases req <;> cases auth <;> simp [enforceUsbFirewall, UsbRequest.wantsData]

theorem enforceUsbFirewall_preserves_invariant
    (lock : LockState) (req : UsbRequest) (auth : Bool) :
    (enforceUsbFirewall lock req auth).invariant := by
  cases lock
  · simp [UsbPortState.invariant, enforceUsbFirewall]
  · simp [UsbPortState.invariant, enforceUsbFirewall]
  · intro h
    unfold enforceUsbFirewall at h
    split at h <;> simp_all
  · simp [UsbPortState.invariant, enforceUsbFirewall]

theorem transitionUsbLock_always_resets_chargeOnly
    (s : UsbPortState) (newLock : LockState) :
    (transitionUsbLock s newLock).mode = .chargeOnly ∧
    (transitionUsbLock s newLock).phyDataLinesConnected = false := by
  cases h : s.lock <;> simp [transitionUsbLock, h]

theorem transitionUsbLock_emergencyWiped_latched
    (s : UsbPortState) (newLock : LockState) (h : s.lock = .emergencyWiped) :
    transitionUsbLock s newLock =
      { lock := .emergencyWiped, mode := .chargeOnly, phyDataLinesConnected := false } := by
  simp [transitionUsbLock, h]

theorem transitionUsbLock_preserves_invariant
    (s : UsbPortState) (newLock : LockState) :
    (transitionUsbLock s newLock).invariant := by
  intro _
  exact transitionUsbLock_always_resets_chargeOnly s newLock

theorem transitionUsbLock_locking_disconnects_phy
    (s : UsbPortState) (newLock : LockState) (_h : newLock ≠ .unlocked) :
    (transitionUsbLock s newLock).mode = .chargeOnly ∧
    (transitionUsbLock s newLock).phyDataLinesConnected = false :=
  transitionUsbLock_always_resets_chargeOnly s newLock

theorem transitionUsbLock_unlock_from_corrupted_state_resets_chargeOnly
    (s : UsbPortState) :
    (transitionUsbLock s .unlocked).mode = .chargeOnly ∧
    (transitionUsbLock s .unlocked).phyDataLinesConnected = false :=
  transitionUsbLock_always_resets_chargeOnly s .unlocked

theorem usbFirewallStep_preserves_invariant
    (s : UsbPortState) (req : UsbRequest) (auth : Bool) :
    (usbFirewallStep s req auth).invariant :=
  enforceUsbFirewall_preserves_invariant s.lock req auth

theorem attack_badusb_bfu_rejected :
    enforceUsbFirewall .bfu .requestBadUsbDescriptor true =
      { lock := .bfu, mode := .chargeOnly, phyDataLinesConnected := false } := by
  decide

theorem attack_cellebrite_adb_bfu_rejected :
    enforceUsbFirewall .bfu .requestDataAdb true =
      { lock := .bfu, mode := .chargeOnly, phyDataLinesConnected := false } := by
  decide

theorem attack_juice_jacking_screenLocked_rejected :
    enforceUsbFirewall .screenLocked .requestDataMtp true =
      { lock := .screenLocked, mode := .chargeOnly, phyDataLinesConnected := false } := by
  decide

theorem attack_hid_emergencyWiped_rejected :
    enforceUsbFirewall .emergencyWiped .requestHidGadget true =
      { lock := .emergencyWiped, mode := .chargeOnly, phyDataLinesConnected := false } := by
  decide

theorem attack_altmode_and_dma_bfu_rejected :
    enforceUsbFirewall .bfu .requestAltMode true =
      { lock := .bfu, mode := .chargeOnly, phyDataLinesConnected := false } ∧
    enforceUsbFirewall .bfu .requestDebugAccessory true =
      { lock := .bfu, mode := .chargeOnly, phyDataLinesConnected := false } ∧
    enforceUsbFirewall .bfu .requestPowerDeliveryData true =
      { lock := .bfu, mode := .chargeOnly, phyDataLinesConnected := false } ∧
    enforceUsbFirewall .bfu .requestDmaGadget true =
      { lock := .bfu, mode := .chargeOnly, phyDataLinesConnected := false } := by
  decide

theorem attack_unlocked_unauth_badusb_rejected :
    enforceUsbFirewall .unlocked .requestBadUsbDescriptor false =
      { lock := .unlocked, mode := .chargeOnly, phyDataLinesConnected := false } := by
  decide

theorem valid_unlocked_authorized_mtp_allowed :
    enforceUsbFirewall .unlocked .requestDataMtp true =
      { lock := .unlocked, mode := .dataEnabled, phyDataLinesConnected := true } := by
  decide

theorem normal_temp_envelope_stays_normal (tempMc : Nat)
    (h : isWithinNormalTempEnvelope tempMc = true) :
    nextThermalRegime .normal tempMc = .normal := by
  simp only [isWithinNormalTempEnvelope, decide_eq_true_eq] at h
  have hCrit : ¬ (tempMc ≥ tempCriticalShutdownMc) := by
    unfold tempNormalMaxMc tempCriticalShutdownMc at *
    omega
  have hThr : ¬ (tempMc ≥ tempThrottleMc) := by
    unfold tempNormalMaxMc tempThrottleMc at *
    omega
  simp [nextThermalRegime, hCrit, hThr]

theorem nextThermalRegime_critical_at_or_above_85c
    (prev : ThermalRegime) (tempMc : Nat) (h : tempMc ≥ tempCriticalShutdownMc) :
    nextThermalRegime prev tempMc = .criticalShutdown := by
  simp [nextThermalRegime, h]

theorem nextThermalRegime_critical_latched
    (tempMc : Nat) :
    nextThermalRegime .criticalShutdown tempMc = .criticalShutdown := by
  unfold nextThermalRegime
  split <;> rfl

theorem nextThermalRegime_normal_to_throttled
    (tempMc : Nat) (hGe : tempMc ≥ tempThrottleMc) (hLt : tempMc < tempCriticalShutdownMc) :
    nextThermalRegime .normal tempMc = .throttled := by
  have hNotCrit : ¬ (tempMc ≥ tempCriticalShutdownMc) := Nat.not_le_of_gt hLt
  simp [nextThermalRegime, hNotCrit, hGe]

theorem nextThermalRegime_normal_stays_below_throttle
    (tempMc : Nat) (hLt : tempMc < tempThrottleMc) :
    nextThermalRegime .normal tempMc = .normal := by
  have hCrit : ¬ (tempMc ≥ tempCriticalShutdownMc) := by
    unfold tempThrottleMc tempCriticalShutdownMc at *
    omega
  have hNotThr : ¬ (tempMc ≥ tempThrottleMc) := Nat.not_le_of_gt hLt
  simp [nextThermalRegime, hCrit, hNotThr]

theorem nextThermalRegime_throttled_clears_below_43c
    (tempMc : Nat) (hLt : tempMc < tempThrottleClearMc) :
    nextThermalRegime .throttled tempMc = .normal := by
  have hNotCrit : ¬ (tempMc ≥ tempCriticalShutdownMc) := by
    unfold tempThrottleClearMc tempThrottleMc tempHysteresisMc tempCriticalShutdownMc at *
    omega
  simp [nextThermalRegime, hNotCrit, hLt]

theorem nextThermalRegime_throttled_stays_in_hysteresis_band
    (tempMc : Nat) (hLo : tempMc ≥ tempThrottleClearMc) (hHi : tempMc < tempCriticalShutdownMc) :
    nextThermalRegime .throttled tempMc = .throttled := by
  have hNotCrit : ¬ (tempMc ≥ tempCriticalShutdownMc) := Nat.not_le_of_gt hHi
  have hNotClr : ¬ (tempMc < tempThrottleClearMc) := Nat.not_lt_of_ge hLo
  simp [nextThermalRegime, hNotCrit, hNotClr]

theorem nextThermalRegime_hysteresis_no_oscillation
    (tempMc : Nat) (hLo : tempThrottleClearMc ≤ tempMc) (hHi : tempMc < tempThrottleMc) :
    nextThermalRegime .normal tempMc = .normal ∧
    nextThermalRegime .throttled tempMc = .throttled := by
  constructor
  · exact nextThermalRegime_normal_stays_below_throttle tempMc hHi
  · apply nextThermalRegime_throttled_stays_in_hysteresis_band tempMc hLo
    unfold tempThrottleMc tempCriticalShutdownMc at *
    omega

theorem policyForRegime_active_compositor_quota_preserved
    (r : ThermalRegime) (h : r ≠ .criticalShutdown) :
    (policyForRegime r).compositorQuotaUs ≥ compositorMinQuotaUs := by
  cases r with
  | normal => simp [policyForRegime]
  | throttled => simp [policyForRegime]
  | criticalShutdown => exact False.elim (h rfl)

theorem policyForRegime_core_bounds
    (r : ThermalRegime) :
    (policyForRegime r).littleOnline ≤ littleCoreCount ∧
    (policyForRegime r).bigOnline ≤ bigCoreCount ∧
    (policyForRegime r).littleOnline + (policyForRegime r).bigOnline ≤ 8 := by
  cases r <;> decide

theorem policyForRegime_throttled_sheds_big_cores :
    (policyForRegime .throttled).bigOnline < (policyForRegime .normal).bigOnline ∧
    (policyForRegime .throttled).bigCapPct < (policyForRegime .normal).bigCapPct ∧
    (policyForRegime .throttled).littleCapPct ≤ (policyForRegime .normal).littleCapPct ∧
    (policyForRegime .throttled).shutdownRequested = false := by
  decide

theorem policyForRegime_critical_powers_down_cores_requests_shutdown :
    (policyForRegime .criticalShutdown).littleOnline = 0 ∧
    (policyForRegime .criticalShutdown).bigOnline = 0 ∧
    (policyForRegime .criticalShutdown).compositorQuotaUs = 0 ∧
    (policyForRegime .criticalShutdown).shutdownRequested = true := by
  decide

theorem stepThermal_active_compositor_quota_preserved
    (s : ThermalState) (newTempMc : Nat)
    (h : (stepThermal s newTempMc).regime ≠ .criticalShutdown) :
    (stepThermal s newTempMc).policy.compositorQuotaUs ≥ compositorMinQuotaUs :=
  policyForRegime_active_compositor_quota_preserved (nextThermalRegime s.regime newTempMc) h

theorem stepThermal_critical_forces_shutdown
    (s : ThermalState) (newTempMc : Nat) (h : newTempMc ≥ tempCriticalShutdownMc) :
    (stepThermal s newTempMc).regime = .criticalShutdown ∧
    (stepThermal s newTempMc).policy.shutdownRequested = true ∧
    (stepThermal s newTempMc).policy.littleOnline = 0 ∧
    (stepThermal s newTempMc).policy.bigOnline = 0 ∧
    (stepThermal s newTempMc).policy.compositorQuotaUs = 0 := by
  have hr : nextThermalRegime s.regime newTempMc = .criticalShutdown :=
    nextThermalRegime_critical_at_or_above_85c s.regime newTempMc h
  simp [stepThermal, hr, policyForRegime]

theorem clampCompositorQuota_preserves_min
    (requestedUs : Nat) :
    clampCompositorQuota requestedUs ≥ compositorMinQuotaUs := by
  unfold clampCompositorQuota
  split <;> omega

theorem allocateWorkerQuota_rejects_under_budget
    (totalBudgetUs workerReqUs : Nat) (h : totalBudgetUs < compositorMinQuotaUs) :
    allocateWorkerQuota totalBudgetUs workerReqUs = none := by
  simp [allocateWorkerQuota, h]

theorem allocateWorkerQuota_preserves_compositor_and_budget
    (totalBudgetUs workerReqUs comp worker : Nat)
    (h : allocateWorkerQuota totalBudgetUs workerReqUs = some (comp, worker)) :
    comp ≥ compositorMinQuotaUs ∧
    comp + worker ≤ totalBudgetUs ∧
    worker ≤ workerReqUs := by
  unfold allocateWorkerQuota at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · cases h; omega
    · cases h; omega

theorem witness_allocateWorkerQuota_normal :
    allocateWorkerQuota 16666 5000 = some (8333, 5000) ∧
    allocateWorkerQuota 4000 1000 = none := by
  decide

theorem witness_thermal_hysteresis_roundtrip :
    let s0 : ThermalState := { regime := .normal, tempMc := 40000, policy := policyForRegime .normal }
    let s1 := stepThermal s0 46000
    let s2 := stepThermal s1 43000
    let s3 := stepThermal s2 42999
    let s4 := stepThermal s3 85000
    let s5 := stepThermal s4 25000
    s1.regime = .throttled ∧
    s2.regime = .throttled ∧
    s3.regime = .normal ∧
    s4.regime = .criticalShutdown ∧
    s5.regime = .criticalShutdown := by
  decide

theorem evaluateCharge_critical_stops
    (inp : BatteryInput)
    (h : inp.thermalRegime = .criticalShutdown ∨ inp.tempMc ≥ tempCriticalShutdownMc) :
    evaluateCharge inp = .stoppedCriticalShutdown ∧
    (evaluateCharge inp).allowsCurrent = false := by
  have hEq : evaluateCharge inp = .stoppedCriticalShutdown := by
    unfold evaluateCharge
    cases h1 : inp.thermalRegime <;> cases h with
    | inl hr => simp_all
    | inr ht => simp_all
  exact ⟨hEq, by rw [hEq]; rfl⟩

theorem evaluateCharge_overtemp_unconditional_stop
    (inp : BatteryInput) (hTemp : inp.tempMc ≥ batteryChargeMaxTempMc) :
    (evaluateCharge inp).allowsCurrent = false := by
  unfold evaluateCharge
  split
  · rfl
  · simp [ChargeDecision.allowsCurrent]

theorem evaluateCharge_full_stops_with_stoppedFull
    (inp : BatteryInput)
    (hReg : inp.thermalRegime ≠ .criticalShutdown)
    (hTemp : inp.tempMc < batteryChargeMaxTempMc)
    (hSoc : inp.socPct ≥ batteryFullPct) :
    evaluateCharge inp = .stoppedFull ∧
    (evaluateCharge inp).allowsCurrent = false := by
  have hNotCritTemp : ¬ (inp.tempMc ≥ tempCriticalShutdownMc) := by
    unfold batteryChargeMaxTempMc tempCriticalShutdownMc at *
    omega
  have hNotOver : ¬ (inp.tempMc ≥ batteryChargeMaxTempMc) := Nat.not_le_of_gt hTemp
  have hEq : evaluateCharge inp = .stoppedFull := by
    unfold evaluateCharge
    simp [hReg, hNotCritTemp, hNotOver, hSoc]
  exact ⟨hEq, by rw [hEq]; rfl⟩

theorem evaluateCharge_longevity_cap_stops
    (inp : BatteryInput)
    (hCap : inp.longevityCapEnabled = true)
    (hSoc : inp.socPct ≥ batteryLongevityCapPct) :
    (evaluateCharge inp).allowsCurrent = false := by
  unfold evaluateCharge
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp [hCap, hSoc, ChargeDecision.allowsCurrent]

theorem evaluateCharge_full_stops
    (inp : BatteryInput) (hSoc : inp.socPct ≥ batteryFullPct) :
    (evaluateCharge inp).allowsCurrent = false := by
  unfold evaluateCharge
  split
  · rfl
  · split
    · rfl
    · simp [ChargeDecision.allowsCurrent]

theorem evaluateCharge_allows_current_implies_safe
    (inp : BatteryInput) (h : (evaluateCharge inp).allowsCurrent = true) :
    inp.tempMc < batteryChargeMaxTempMc ∧
    inp.tempMc < tempCriticalShutdownMc ∧
    inp.thermalRegime ≠ .criticalShutdown ∧
    inp.socPct < batteryFullPct ∧
    (inp.longevityCapEnabled = true → inp.socPct < batteryLongevityCapPct) := by
  unfold evaluateCharge at h
  split at h
  · simp [ChargeDecision.allowsCurrent] at h
  · rename_i hNotCrit
    split at h
    · simp [ChargeDecision.allowsCurrent] at h
    · rename_i hNotOver
      split at h
      · simp [ChargeDecision.allowsCurrent] at h
      · rename_i hNotFull
        split at h
        · simp [ChargeDecision.allowsCurrent] at h
        · rename_i hNotCap
          have hTempLt : inp.tempMc < batteryChargeMaxTempMc := Nat.lt_of_not_ge hNotOver
          have hCritTempLt : inp.tempMc < tempCriticalShutdownMc := by
            unfold batteryChargeMaxTempMc tempCriticalShutdownMc at *
            omega
          have hRegNe : inp.thermalRegime ≠ .criticalShutdown := by
            intro hr
            exact hNotCrit (by simp [hr])
          have hSocLt : inp.socPct < batteryFullPct := Nat.lt_of_not_ge hNotFull
          refine ⟨hTempLt, hCritTempLt, hRegNe, hSocLt, ?_⟩
          intro hCapEn
          cases hCmp : decide (inp.socPct < batteryLongevityCapPct) with
          | true => exact of_decide_eq_true hCmp
          | false =>
            have hNotLt : ¬ (inp.socPct < batteryLongevityCapPct) := of_decide_eq_false hCmp
            have hSocGe : inp.socPct ≥ batteryLongevityCapPct := Nat.le_of_not_lt hNotLt
            exact False.elim (hNotCap (by simp [hCapEn, hSocGe]))

theorem evaluateCharge_safe_nominal_charges
    (inp : BatteryInput)
    (hReg : inp.thermalRegime ≠ .criticalShutdown)
    (hTemp : inp.tempMc < batteryChargeMaxTempMc)
    (hSoc : inp.socPct < batteryLongevityCapPct) :
    evaluateCharge inp = .charging := by
  have hNotCritTemp : ¬ (inp.tempMc ≥ tempCriticalShutdownMc) := by
    unfold batteryChargeMaxTempMc tempCriticalShutdownMc at *
    omega
  have hNotOver : ¬ (inp.tempMc ≥ batteryChargeMaxTempMc) := Nat.not_le_of_gt hTemp
  have hNotCapSoc : ¬ (inp.socPct ≥ batteryLongevityCapPct) := Nat.not_le_of_gt hSoc
  have hNotFull : ¬ (inp.socPct ≥ batteryFullPct) := by
    unfold batteryLongevityCapPct batteryFullPct at *
    omega
  unfold evaluateCharge
  simp [hReg, hNotCritTemp, hNotOver, hNotCapSoc, hNotFull]

theorem attack_charge_overtemp_45c_no_cap_rejected :
    evaluateCharge { socPct := 20, tempMc := 45000, longevityCapEnabled := false, thermalRegime := .normal } =
      .stoppedTempCutoff := by
  decide

theorem attack_charge_longevity_80pct_30c_rejected :
    evaluateCharge { socPct := 80, tempMc := 30000, longevityCapEnabled := true, thermalRegime := .normal } =
      .stoppedLongevityCap := by
  decide

theorem attack_charge_100pct_with_cap_reports_full :
    evaluateCharge { socPct := 100, tempMc := 30000, longevityCapEnabled := true, thermalRegime := .normal } =
      .stoppedFull := by
  decide

theorem attack_charge_100pct_no_cap_rejected :
    evaluateCharge { socPct := 100, tempMc := 30000, longevityCapEnabled := false, thermalRegime := .normal } =
      .stoppedFull := by
  decide

theorem attack_charge_critical_regime_cool_temp_rejected :
    evaluateCharge { socPct := 10, tempMc := 25000, longevityCapEnabled := false, thermalRegime := .criticalShutdown } =
      .stoppedCriticalShutdown := by
  decide

theorem valid_charge_79pct_44999mc_longevity_allowed :
    evaluateCharge { socPct := 79, tempMc := 44999, longevityCapEnabled := true, thermalRegime := .normal } =
      .charging := by
  decide

theorem initialSystemPower_invariant :
    initialSystemPower.invariant := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · intro _; decide
  · intro _; decide
  · decide
  · decide
  · decide
  · decide
  · intro _; decide

theorem stepSystemPower_preserves_invariant
    (s : SystemPowerState)
    (newLock : LockState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc : Nat)
    (newBatteryTempMc : Nat)
    (newSocPct : Nat)
    (longevityCapEnabled : Bool) :
    (stepSystemPower s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled).invariant := by
  dsimp [stepSystemPower, SystemPowerState.invariant]
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · split
    · exact usbFirewallStep_preserves_invariant (transitionUsbLock s.usb newLock) usbReq userAuth
    · exact transitionUsbLock_preserves_invariant s.usb newLock
  · intro hAct
    exact stepThermal_active_compositor_quota_preserved s.thermal newSocTempMc hAct
  · exact (policyForRegime_core_bounds (nextThermalRegime s.thermal.regime newSocTempMc)).1
  · exact (policyForRegime_core_bounds (nextThermalRegime s.thermal.regime newSocTempMc)).2.1
  · intro hCrit
    exact nextThermalRegime_critical_at_or_above_85c s.thermal.regime newSocTempMc hCrit
  · split
    · assumption
    · exact Nat.le_refl batteryFullPct
  · intro hCh
    exact evaluateCharge_allows_current_implies_safe
      { socPct := if newSocPct ≤ batteryFullPct then newSocPct else batteryFullPct
        tempMc := newBatteryTempMc
        longevityCapEnabled := longevityCapEnabled
        thermalRegime := (stepThermal s.thermal newSocTempMc).regime }
      hCh

theorem stepSystemPower_unlock_transition_stays_chargeOnly
    (s : SystemPowerState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc newBatteryTempMc newSocPct : Nat)
    (longevityCapEnabled : Bool)
    (hLocked : s.usb.lock ≠ .unlocked) :
    let next := stepSystemPower s .unlocked usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled
    next.usb.mode = .chargeOnly ∧ next.usb.phyDataLinesConnected = false := by
  have hneq : (s.usb.lock == .unlocked) = false := beq_false_of_ne hLocked
  dsimp [stepSystemPower]
  simp only [hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact transitionUsbLock_always_resets_chargeOnly s.usb .unlocked

theorem stepSystemPower_emergencyWiped_latched
    (s : SystemPowerState)
    (newLock : LockState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc newBatteryTempMc newSocPct : Nat)
    (longevityCapEnabled : Bool)
    (hWiped : s.usb.lock = .emergencyWiped) :
    let next := stepSystemPower s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled
    next.usb = { lock := .emergencyWiped, mode := .chargeOnly, phyDataLinesConnected := false } := by
  dsimp [stepSystemPower]
  simp [hWiped, transitionUsbLock]

theorem stepSystemPower_hot_battery_cool_soc_stops_charge
    (s : SystemPowerState)
    (newLock : LockState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc newBatteryTempMc newSocPct : Nat)
    (longevityCapEnabled : Bool)
    (hBatHot : newBatteryTempMc ≥ batteryChargeMaxTempMc) :
    (stepSystemPower s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled).charge.allowsCurrent = false := by
  dsimp [stepSystemPower]
  exact evaluateCharge_overtemp_unconditional_stop _ hBatHot

theorem stepSystemPower_longevity_cap_stops_charge
    (s : SystemPowerState)
    (newLock : LockState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc newBatteryTempMc newSocPct : Nat)
    (hSoc : newSocPct ≥ batteryLongevityCapPct) :
    (stepSystemPower s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct true).charge.allowsCurrent = false := by
  dsimp [stepSystemPower]
  apply evaluateCharge_longevity_cap_stops _ rfl
  dsimp only
  split
  · exact hSoc
  · unfold batteryLongevityCapPct batteryFullPct; omega

theorem stepSystemPower_soc_clamped_le_full
    (s : SystemPowerState)
    (newLock : LockState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc newBatteryTempMc newSocPct : Nat)
    (longevityCapEnabled : Bool) :
    (stepSystemPower s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled).battery.socPct ≤ batteryFullPct := by
  dsimp [stepSystemPower]
  split
  · assumption
  · exact Nat.le_refl batteryFullPct

theorem stepSystemPower_locked_thermal_battery_combined_safety
    (s : SystemPowerState)
    (newLock : LockState)
    (usbReq : UsbRequest)
    (userAuth : Bool)
    (newSocTempMc newBatteryTempMc newSocPct : Nat)
    (longevityCapEnabled : Bool)
    (hLocked : newLock ≠ .unlocked)
    (hHot : newSocTempMc ≥ tempCriticalShutdownMc) :
    let next := stepSystemPower s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled
    next.usb.mode = .chargeOnly ∧
    next.usb.phyDataLinesConnected = false ∧
    next.thermal.regime = .criticalShutdown ∧
    next.thermal.policy.shutdownRequested = true ∧
    next.thermal.policy.compositorQuotaUs = 0 ∧
    next.charge.allowsCurrent = false := by
  have hInv := stepSystemPower_preserves_invariant s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled
  have hUsbLock : (stepSystemPower s newLock usbReq userAuth newSocTempMc newBatteryTempMc newSocPct longevityCapEnabled).usb.lock ≠ .unlocked := by
    dsimp [stepSystemPower]
    cases hs : s.usb.lock <;> cases hnl : newLock <;> simp_all [transitionUsbLock]
  have hUsb := hInv.1 hUsbLock
  have hTh := stepThermal_critical_forces_shutdown s.thermal newSocTempMc hHot
  have hCh := evaluateCharge_critical_stops
    { socPct := if newSocPct ≤ batteryFullPct then newSocPct else batteryFullPct
      tempMc := newBatteryTempMc
      longevityCapEnabled := longevityCapEnabled
      thermalRegime := (stepThermal s.thermal newSocTempMc).regime }
    (Or.inl hTh.1)
  exact ⟨hUsb.1, hUsb.2, hTh.1, hTh.2.1, hTh.2.2.2.2, hCh.2⟩

theorem witness_system_power_badusb_overheat_overcharge :
    let next := stepSystemPower initialSystemPower .bfu .requestBadUsbDescriptor true 46500 45500 85 true
    next.usb.mode = .chargeOnly ∧
    next.usb.phyDataLinesConnected = false ∧
    next.thermal.regime = .throttled ∧
    next.thermal.policy.compositorQuotaUs = compositorMinQuotaUs ∧
    next.charge = .stoppedTempCutoff := by
  decide

def usbFirewallAllowXhciPacket
    (lock : LockState) (cableAttached phyDataMode dataLinesEnabled userDataAuthorized hasDataPayload : Bool) : Bool :=
  if lock != .unlocked || !cableAttached then
    false
  else
    let dataAllowed := phyDataMode && dataLinesEnabled && userDataAuthorized
    if !hasDataPayload then dataAllowed else dataAllowed

theorem usbFirewallAllowXhciPacket_blocks_when_locked_or_unauth
    (lock : LockState) (cableAttached phyDataMode dataLinesEnabled userDataAuthorized hasDataPayload : Bool)
    (hDeny : lock ≠ .unlocked ∨ cableAttached = false ∨ userDataAuthorized = false) :
    usbFirewallAllowXhciPacket lock cableAttached phyDataMode dataLinesEnabled userDataAuthorized hasDataPayload = false := by
  unfold usbFirewallAllowXhciPacket
  rcases hDeny with hLock | hCable | hAuth
  · simp [hLock]
  · simp [hCable]
  · cases hasDataPayload <;> simp [hAuth]

theorem trackB_usbc_thermal_exploit_rejections :
    usbFirewallAllowXhciPacket .screenLocked true true true true false = false ∧
      usbFirewallAllowXhciPacket .bfu true true true true false = false ∧
      usbFirewallAllowXhciPacket .unlocked true false false false false = false ∧
      usbFirewallAllowXhciPacket .unlocked true true true false false = false ∧
      (stepSystemPower initialSystemPower .unlocked .requestDataMtp true 85000 35000 50 true).thermal.policy.compositorQuotaUs = 0 := by
  decide

end BracePocket
