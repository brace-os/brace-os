set_option autoImplicit false

namespace BraceUx

def zWallpaper : Nat := 0
def zAppSurface : Nat := 100
def zAppPopover : Nat := 200
def zSplitDivider : Nat := 300
def zImeKeyboard : Nat := 400
def zQuickSettings : Nat := 500
def zSystemPermission : Nat := 600
def zSystemHud : Nat := 1000
def zHardwareOverlay : Nat := 1100

def minPromptDwellMs : Nat := 250
def permArmDelayDefaultMs : Nat := 500
def notifRingTotalCap : Nat := 64
def notifMaxPerUid : Nat := 4
def notifRefillPeriodMs : Nat := 2000

theorem z_tier_strict_order :
    zWallpaper < zAppSurface ∧
      zAppSurface < zAppPopover ∧
      zAppPopover < zSplitDivider ∧
      zSplitDivider < zImeKeyboard ∧
      zImeKeyboard < zQuickSettings ∧
      zQuickSettings < zSystemPermission ∧
      zSystemPermission < zSystemHud ∧
      zSystemHud < zHardwareOverlay := by
  decide

inductive CallerRole where
  | systemCompositor
  | nativeApp
  | waylandClient
  deriving DecidableEq

def registerSurfaceZ (role : CallerRole) (requestedZ : Nat) : Option Nat :=
  match role with
  | .systemCompositor => if requestedZ ≤ zHardwareOverlay then some requestedZ else none
  | .nativeApp => if requestedZ < zSplitDivider then some requestedZ else none
  | .waylandClient => if requestedZ < zSplitDivider then some requestedZ else none

structure SensorPrivacyFlags where
  cameraActive : Bool
  micActive : Bool
  locationActive : Bool
  rawNetSandboxActive : Bool
  deriving DecidableEq

def anyPrivacyActive (f : SensorPrivacyFlags) : Bool :=
  f.cameraActive || f.micActive || f.locationActive || f.rawNetSandboxActive

def privacyIndicatorRequired (sensors : SensorPrivacyFlags) : Bool :=
  anyPrivacyActive sensors

inductive DynamicCapsuleState where
  | dormant
  | compact
  | minimal
  | expanded
  deriving DecidableEq

def resolveDynamicCapsule
    (sensors : SensorPrivacyFlags) (alertActive expanded : Bool) : DynamicCapsuleState :=
  if anyPrivacyActive sensors then
    if expanded then .expanded else .compact
  else if alertActive then
    if expanded then .expanded else .minimal
  else
    .dormant

theorem resolveDynamicCapsule_never_hides_privacy
    (sensors : SensorPrivacyFlags) (alertActive expanded : Bool)
    (hActive : anyPrivacyActive sensors = true) :
    resolveDynamicCapsule sensors alertActive expanded ≠ .dormant ∧
      resolveDynamicCapsule sensors alertActive expanded ≠ .minimal := by
  cases expanded <;> simp [resolveDynamicCapsule, hActive]

inductive ScanoutMode where
  | directZeroCopy
  | composited
  | hwOverlay
  deriving DecidableEq

structure ScreenRect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  deriving DecidableEq

def isNonEmptyRect (r : ScreenRect) : Bool :=
  r.w > 0 && r.h > 0

def rectsOverlap (a b : ScreenRect) : Bool :=
  a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h

structure SurfaceLayer where
  owner : CallerRole
  zOrder : Nat
  opaqueLayer : Bool
  rect : ScreenRect
  deriving DecidableEq

def validLayerRegistration (layer : SurfaceLayer) : Bool :=
  match registerSurfaceZ layer.owner layer.zOrder with
  | some _ => true
  | none => false

def hasVerifiedPrivacyOverlay (dotRect : ScreenRect) (hwOverlayPlane : List SurfaceLayer) : Bool :=
  isNonEmptyRect dotRect &&
    hwOverlayPlane.any (fun l =>
      l.owner == .systemCompositor && l.opaqueLayer && l.zOrder ≥ zSystemHud && l.rect == dotRect)

def allowAppDirectZeroCopy (sensors : SensorPrivacyFlags) (hwOverlayActive : Bool) : Bool :=
  !(anyPrivacyActive sensors) || hwOverlayActive

def allowAppDirectZeroCopyVerified
    (sensors : SensorPrivacyFlags) (dotRect : ScreenRect) (hwOverlayPlane : List SurfaceLayer) : Bool :=
  allowAppDirectZeroCopy sensors (hasVerifiedPrivacyOverlay dotRect hwOverlayPlane)

def decideScanoutMode (sensors : SensorPrivacyFlags) (hwOverlayActive : Bool) : ScanoutMode :=
  if anyPrivacyActive sensors then
    if hwOverlayActive then .hwOverlay else .composited
  else
    .directZeroCopy

def decideScanoutModeVerified
    (sensors : SensorPrivacyFlags) (dotRect : ScreenRect) (hwOverlayPlane : List SurfaceLayer) : ScanoutMode :=
  decideScanoutMode sensors (hasVerifiedPrivacyOverlay dotRect hwOverlayPlane)

def pickTopmost (acc : SurfaceLayer) : List SurfaceLayer → SurfaceLayer
  | [] => acc
  | l :: ls =>
      if l.zOrder > acc.zOrder then
        pickTopmost l ls
      else
        pickTopmost acc ls

def privacyDotIndicator (dotRect : ScreenRect) : SurfaceLayer :=
  { owner := .systemCompositor
    zOrder := zSystemHud
    opaqueLayer := true
    rect := dotRect }

def privacyDotTopmostOwner
    (sensors : SensorPrivacyFlags)
    (dotRect : ScreenRect)
    (appLayers : List SurfaceLayer) : Option SurfaceLayer :=
  if anyPrivacyActive sensors && isNonEmptyRect dotRect then
    let indicator := privacyDotIndicator dotRect
    let admissible := appLayers.filter (fun l =>
      l.owner != .systemCompositor && validLayerRegistration l && rectsOverlap l.rect dotRect)
    some (pickTopmost indicator admissible)
  else
    none

theorem registerSurfaceZ_rejects_nonSystem_ge_divider
    (role : CallerRole) (requestedZ : Nat)
    (hNonSys : role ≠ .systemCompositor)
    (hGe : requestedZ ≥ zSplitDivider) :
    registerSurfaceZ role requestedZ = none := by
  cases role with
  | systemCompositor => exact False.elim (hNonSys rfl)
  | nativeApp => simp [registerSurfaceZ]; unfold zSplitDivider at *; omega
  | waylandClient => simp [registerSurfaceZ]; unfold zSplitDivider at *; omega

theorem registerSurfaceZ_rejects_nonSystem_ge_hud
    (role : CallerRole) (requestedZ : Nat)
    (hNonSys : role ≠ .systemCompositor)
    (hGe : requestedZ ≥ zSystemHud) :
    registerSurfaceZ role requestedZ = none := by
  apply registerSurfaceZ_rejects_nonSystem_ge_divider role requestedZ hNonSys
  unfold zSplitDivider zSystemHud at *
  omega

theorem registerSurfaceZ_nativeApp_rejects_ge_hud
    (requestedZ : Nat) (hGe : requestedZ ≥ zSystemHud) :
    registerSurfaceZ .nativeApp requestedZ = none :=
  registerSurfaceZ_rejects_nonSystem_ge_hud .nativeApp requestedZ (by decide) hGe

theorem registerSurfaceZ_waylandClient_rejects_ge_hud
    (requestedZ : Nat) (hGe : requestedZ ≥ zSystemHud) :
    registerSurfaceZ .waylandClient requestedZ = none :=
  registerSurfaceZ_rejects_nonSystem_ge_hud .waylandClient requestedZ (by decide) hGe

theorem registerSurfaceZ_accepts_below_divider
    (role : CallerRole) (requestedZ : Nat) (hLt : requestedZ < zSplitDivider) :
    registerSurfaceZ role requestedZ = some requestedZ := by
  cases role with
  | systemCompositor =>
    have hLe : requestedZ ≤ zHardwareOverlay := by
      unfold zSplitDivider zHardwareOverlay at *
      omega
    simp [registerSurfaceZ, hLe]
  | nativeApp => simp [registerSurfaceZ, hLt]
  | waylandClient => simp [registerSurfaceZ, hLt]

theorem registerSurfaceZ_systemCompositor_accepts_le_hwOverlay
    (requestedZ : Nat) (hLe : requestedZ ≤ zHardwareOverlay) :
    registerSurfaceZ .systemCompositor requestedZ = some requestedZ := by
  simp [registerSurfaceZ, hLe]

theorem registerSurfaceZ_some_implies_lt_divider_of_nonSystem
    (role : CallerRole) (requestedZ grantedZ : Nat)
    (hNonSys : role ≠ .systemCompositor)
    (hReg : registerSurfaceZ role requestedZ = some grantedZ) :
    grantedZ < zSplitDivider := by
  cases role with
  | systemCompositor => exact False.elim (hNonSys rfl)
  | nativeApp =>
    simp [registerSurfaceZ] at hReg
    omega
  | waylandClient =>
    simp [registerSurfaceZ] at hReg
    omega

theorem registerSurfaceZ_some_implies_lt_hud_of_nonSystem
    (role : CallerRole) (requestedZ grantedZ : Nat)
    (hNonSys : role ≠ .systemCompositor)
    (hReg : registerSurfaceZ role requestedZ = some grantedZ) :
    grantedZ < zSystemHud := by
  have hDiv := registerSurfaceZ_some_implies_lt_divider_of_nonSystem role requestedZ grantedZ hNonSys hReg
  unfold zSplitDivider zSystemHud at *
  omega

theorem anyPrivacyActive_true_of_any_sensor
    (f : SensorPrivacyFlags)
    (h : f.cameraActive = true ∨ f.micActive = true ∨ f.locationActive = true ∨ f.rawNetSandboxActive = true) :
    anyPrivacyActive f = true := by
  unfold anyPrivacyActive
  rcases h with h1 | h2 | h3 | h4 <;> simp [*]

theorem privacyIndicatorRequired_eq_true_of_anyPrivacyActive
    (sensors : SensorPrivacyFlags) (hActive : anyPrivacyActive sensors = true) :
    privacyIndicatorRequired sensors = true :=
  hActive

theorem directZeroCopy_vetoed_when_privacy_active_without_overlay
    (sensors : SensorPrivacyFlags) (hActive : anyPrivacyActive sensors = true) :
    allowAppDirectZeroCopy sensors false = false := by
  simp [allowAppDirectZeroCopy, hActive]

theorem directZeroCopyVerified_vetoed_empty_plane
    (sensors : SensorPrivacyFlags) (dotRect : ScreenRect)
    (hActive : anyPrivacyActive sensors = true) :
    allowAppDirectZeroCopyVerified sensors dotRect [] = false := by
  simp [allowAppDirectZeroCopyVerified, hasVerifiedPrivacyOverlay, allowAppDirectZeroCopy, hActive]

theorem directZeroCopy_allowed_with_privacy_implies_hwOverlay
    (sensors : SensorPrivacyFlags) (hwOverlayActive : Bool)
    (hActive : anyPrivacyActive sensors = true)
    (hAllowed : allowAppDirectZeroCopy sensors hwOverlayActive = true) :
    hwOverlayActive = true := by
  simp [allowAppDirectZeroCopy, hActive] at hAllowed
  exact hAllowed

theorem decideScanoutMode_composited_when_privacy_active_no_overlay
    (sensors : SensorPrivacyFlags) (hActive : anyPrivacyActive sensors = true) :
    decideScanoutMode sensors false = .composited := by
  simp [decideScanoutMode, hActive]

theorem decideScanoutMode_hwOverlay_when_privacy_active_with_overlay
    (sensors : SensorPrivacyFlags) (hActive : anyPrivacyActive sensors = true) :
    decideScanoutMode sensors true = .hwOverlay := by
  simp [decideScanoutMode, hActive]

theorem decideScanoutMode_never_directZeroCopy_when_privacy_active
    (sensors : SensorPrivacyFlags) (hwOverlayActive : Bool)
    (hActive : anyPrivacyActive sensors = true) :
    decideScanoutMode sensors hwOverlayActive ≠ .directZeroCopy := by
  cases hwOverlayActive <;> simp [decideScanoutMode, hActive]

theorem decideScanoutModeVerified_composited_for_empty_dot
    (sensors : SensorPrivacyFlags) (dotRect : ScreenRect) (plane : List SurfaceLayer)
    (hActive : anyPrivacyActive sensors = true)
    (hEmpty : isNonEmptyRect dotRect = false) :
    decideScanoutModeVerified sensors dotRect plane = .composited := by
  simp [decideScanoutModeVerified, hasVerifiedPrivacyOverlay, decideScanoutMode, hActive, hEmpty]

theorem pickTopmost_eq_acc_of_all_lt
    (acc : SurfaceLayer) (ls : List SurfaceLayer)
    (hAll : ∀ l ∈ ls, l.zOrder < acc.zOrder) :
    pickTopmost acc ls = acc := by
  induction ls with
  | nil => rfl
  | cons l tail ih =>
    have hHead := hAll l (by simp)
    have hNotGt : ¬ (l.zOrder > acc.zOrder) := by omega
    simp [pickTopmost, hNotGt]
    apply ih
    intro x hx
    exact hAll x (by simp [hx])

theorem validLayerRegistration_nonSystem_lt_divider
    (l : SurfaceLayer)
    (hNonSys : l.owner ≠ .systemCompositor)
    (hValid : validLayerRegistration l = true) :
    l.zOrder < zSplitDivider := by
  unfold validLayerRegistration at hValid
  cases hReg : registerSurfaceZ l.owner l.zOrder with
  | none => simp [hReg] at hValid
  | some _ =>
    cases hRole : l.owner with
    | systemCompositor => exact False.elim (hNonSys hRole)
    | nativeApp => simp [hRole, registerSurfaceZ] at hReg; exact hReg.1
    | waylandClient => simp [hRole, registerSurfaceZ] at hReg; exact hReg.1

theorem validLayerRegistration_nonSystem_lt_hud
    (l : SurfaceLayer)
    (hNonSys : l.owner ≠ .systemCompositor)
    (hValid : validLayerRegistration l = true) :
    l.zOrder < zSystemHud := by
  have hDiv := validLayerRegistration_nonSystem_lt_divider l hNonSys hValid
  unfold zSplitDivider zSystemHud at *
  omega

theorem privacyDotOwner_none_for_zero_area_dot
    (sensors : SensorPrivacyFlags) (dotRect : ScreenRect) (appLayers : List SurfaceLayer)
    (hEmpty : isNonEmptyRect dotRect = false) :
    privacyDotTopmostOwner sensors dotRect appLayers = none := by
  simp [privacyDotTopmostOwner, hEmpty]

theorem privacyDotOwner_is_systemCompositor_opaque
    (sensors : SensorPrivacyFlags) (dotRect : ScreenRect) (appLayers : List SurfaceLayer)
    (hActive : anyPrivacyActive sensors = true)
    (hNonEmpty : isNonEmptyRect dotRect = true) :
    ∃ top,
      privacyDotTopmostOwner sensors dotRect appLayers = some top ∧
      top.owner = .systemCompositor ∧
      top.opaqueLayer = true ∧
      top.zOrder = zSystemHud ∧
      0 < top.rect.w ∧
      0 < top.rect.h := by
  have hdim : 0 < dotRect.w ∧ 0 < dotRect.h := by
    simp [isNonEmptyRect, Bool.and_eq_true] at hNonEmpty
    exact hNonEmpty
  refine ⟨privacyDotIndicator dotRect, ?_, rfl, rfl, rfl, hdim.1, hdim.2⟩
  unfold privacyDotTopmostOwner
  simp [hActive, hNonEmpty]
  apply pickTopmost_eq_acc_of_all_lt
  intro l hl
  have hCond := (List.mem_filter.mp hl).2
  simp only [Bool.and_eq_true, bne_iff_ne] at hCond
  exact validLayerRegistration_nonSystem_lt_hud l hCond.1.1 hCond.1.2

def cameraActiveSensors : SensorPrivacyFlags :=
  { cameraActive := true
    micActive := false
    locationActive := false
    rawNetSandboxActive := false }

def sampleDotRect : ScreenRect :=
  { x := 1880, y := 16, w := 12, h := 12 }

def fullscreenRect : ScreenRect :=
  { x := 0, y := 0, w := 1920, h := 1080 }

def spoofingGameLayer : SurfaceLayer :=
  { owner := .nativeApp
    zOrder := zSystemHud + 500
    opaqueLayer := true
    rect := fullscreenRect }

def registeredMaxGameLayer : SurfaceLayer :=
  { owner := .nativeApp
    zOrder := zSystemHud - 1
    opaqueLayer := true
    rect := fullscreenRect }

def rogueSystemLayer : SurfaceLayer :=
  { owner := .systemCompositor
    zOrder := zSystemHud + 10
    opaqueLayer := true
    rect := fullscreenRect }

theorem fullscreenGame_spoof_z_rejected :
    registerSurfaceZ .nativeApp zSystemHud = none ∧
      registerSurfaceZ .nativeApp (zSystemHud + 500) = none ∧
      registerSurfaceZ .waylandClient zSystemHud = none := by
  decide

theorem fullscreenGame_occlusion_attack_defeated :
    privacyIndicatorRequired cameraActiveSensors = true ∧
      allowAppDirectZeroCopyVerified cameraActiveSensors sampleDotRect [] = false ∧
      decideScanoutModeVerified cameraActiveSensors sampleDotRect [] = .composited ∧
      privacyDotTopmostOwner cameraActiveSensors sampleDotRect [spoofingGameLayer, registeredMaxGameLayer, rogueSystemLayer] =
        some (privacyDotIndicator sampleDotRect) := by
  decide

def remainingTransmittancePermille (prevTransmittance layerAlphaPermille : Nat) : Nat :=
  (min prevTransmittance 1000 * (1000 - min layerAlphaPermille 1000)) / 1000

theorem remainingTransmittance_monotone_le (prev alpha : Nat) :
    remainingTransmittancePermille prev alpha ≤ min prev 1000 := by
  unfold remainingTransmittancePermille
  have h1 : 1000 - min alpha 1000 ≤ 1000 := Nat.sub_le _ _
  have h2 := Nat.mul_le_mul_left (min prev 1000) h1
  have h3 := Nat.div_le_div_right (c := 1000) h2
  omega

theorem remainingTransmittance_opaque_zero (prev : Nat) :
    remainingTransmittancePermille prev 1000 = 0 := by
  simp [remainingTransmittancePermille]

structure PromptTapCheck where
  occludingOverlayCount : Nat
  unoccludedDwellMs : Nat
  isSynthetic : Bool
  tapInAcceptBtn : Bool
  deriving DecidableEq

def validatePermissionTap (c : PromptTapCheck) : Bool :=
  !c.isSynthetic &&
    c.occludingOverlayCount == 0 &&
    c.unoccludedDwellMs ≥ minPromptDwellMs &&
    c.tapInAcceptBtn

structure PromptLifecycleState where
  occludingOverlayCount : Nat
  unoccludedDwellMs : Nat
  promptGeneration : Nat
  promptTextHash : Nat
  deriving DecidableEq

def onOverlayAppear (s : PromptLifecycleState) : PromptLifecycleState :=
  { s with
    occludingOverlayCount := s.occludingOverlayCount + 1
    unoccludedDwellMs := 0 }

def onOverlayClear (s : PromptLifecycleState) : PromptLifecycleState :=
  { s with
    occludingOverlayCount := s.occludingOverlayCount - 1
    unoccludedDwellMs := 0 }

def onPromptTextChange (s : PromptLifecycleState) (newHash : Nat) : PromptLifecycleState :=
  { s with
    unoccludedDwellMs := 0
    promptGeneration := s.promptGeneration + 1
    promptTextHash := newHash }

def onPromptTick (s : PromptLifecycleState) (deltaMs : Nat) : PromptLifecycleState :=
  if s.occludingOverlayCount = 0 then
    { s with unoccludedDwellMs := s.unoccludedDwellMs + deltaMs }
  else
    { s with unoccludedDwellMs := 0 }

def onPromptTap (s : PromptLifecycleState) (tapGeneration : Nat)
    (isSynthetic tapInAcceptBtn : Bool) : Bool :=
  (tapGeneration == s.promptGeneration) &&
    validatePermissionTap
      { occludingOverlayCount := s.occludingOverlayCount
        unoccludedDwellMs := s.unoccludedDwellMs
        isSynthetic := isSynthetic
        tapInAcceptBtn := tapInAcceptBtn }

theorem onOverlayAppear_resets_dwell (s : PromptLifecycleState) :
    (onOverlayAppear s).unoccludedDwellMs = 0 ∧
      (onOverlayAppear s).occludingOverlayCount > 0 := by
  simp [onOverlayAppear]

theorem onOverlayClear_resets_dwell (s : PromptLifecycleState) :
    (onOverlayClear s).unoccludedDwellMs = 0 := by
  rfl

theorem onPromptTextChange_resets_dwell_and_bumps_gen (s : PromptLifecycleState) (newHash : Nat) :
    (onPromptTextChange s newHash).unoccludedDwellMs = 0 ∧
      (onPromptTextChange s newHash).promptGeneration = s.promptGeneration + 1 := by
  exact ⟨rfl, rfl⟩

theorem onPromptTap_rejects_stale_generation (s : PromptLifecycleState) (newHash : Nat)
    (isSynthetic tapInAcceptBtn : Bool) :
    onPromptTap (onPromptTextChange s newHash) s.promptGeneration isSynthetic tapInAcceptBtn = false := by
  have hne : (s.promptGeneration == s.promptGeneration + 1) = false := by
    simp
  simp [onPromptTap, onPromptTextChange, hne]

theorem onPromptTick_zero_when_occluded (s : PromptLifecycleState) (deltaMs : Nat)
    (hOcc : s.occludingOverlayCount > 0) :
    (onPromptTick s deltaMs).unoccludedDwellMs = 0 := by
  have hne : s.occludingOverlayCount ≠ 0 := by omega
  simp [onPromptTick, hne]

theorem validatePermissionTap_sound (c : PromptTapCheck) (hOk : validatePermissionTap c = true) :
    c.isSynthetic = false ∧
      c.occludingOverlayCount = 0 ∧
      c.unoccludedDwellMs ≥ minPromptDwellMs ∧
      c.tapInAcceptBtn = true := by
  unfold validatePermissionTap at hOk
  simp [Bool.and_eq_true, decide_eq_true_eq] at hOk
  exact ⟨hOk.1.1.1, hOk.1.1.2, hOk.1.2, hOk.2⟩

theorem validatePermissionTap_complete (c : PromptTapCheck)
    (hSyn : c.isSynthetic = false)
    (hOcc : c.occludingOverlayCount = 0)
    (hDwell : c.unoccludedDwellMs ≥ minPromptDwellMs)
    (hInBtn : c.tapInAcceptBtn = true) :
    validatePermissionTap c = true := by
  simp [validatePermissionTap, hSyn, hOcc, hDwell, hInBtn]

theorem validatePermissionTap_rejects_synthetic (c : PromptTapCheck) (hSyn : c.isSynthetic = true) :
    validatePermissionTap c = false := by
  simp [validatePermissionTap, hSyn]

theorem validatePermissionTap_rejects_occluded (c : PromptTapCheck) (hOcc : c.occludingOverlayCount > 0) :
    validatePermissionTap c = false := by
  have hNe : c.occludingOverlayCount ≠ 0 := by omega
  simp [validatePermissionTap, hNe]

theorem validatePermissionTap_rejects_insufficient_dwell (c : PromptTapCheck)
    (hDwell : c.unoccludedDwellMs < minPromptDwellMs) :
    validatePermissionTap c = false := by
  have hNotGe : ¬ (c.unoccludedDwellMs ≥ minPromptDwellMs) := by omega
  simp [validatePermissionTap, hNotGe]

theorem validatePermissionTap_rejects_outside_btn (c : PromptTapCheck) (hOut : c.tapInAcceptBtn = false) :
    validatePermissionTap c = false := by
  simp [validatePermissionTap, hOut]

theorem validatePermissionTap_dwell_monotone (c : PromptTapCheck) (extraDwell : Nat)
    (hOk : validatePermissionTap c = true) :
    validatePermissionTap { c with unoccludedDwellMs := c.unoccludedDwellMs + extraDwell } = true := by
  obtain ⟨hSyn, hOcc, hDwell, hInBtn⟩ := validatePermissionTap_sound c hOk
  apply validatePermissionTap_complete
  · exact hSyn
  · exact hOcc
  · change c.unoccludedDwellMs + extraDwell ≥ minPromptDwellMs; omega
  · exact hInBtn

theorem validatePermissionTap_boundary_249_rejected :
    validatePermissionTap { occludingOverlayCount := 0, unoccludedDwellMs := 249, isSynthetic := false, tapInAcceptBtn := true } = false := by
  decide

theorem validatePermissionTap_legitimate_250_accepted :
    validatePermissionTap { occludingOverlayCount := 0, unoccludedDwellMs := 250, isSynthetic := false, tapInAcceptBtn := true } = true := by
  decide

theorem tapjack_flash_prompt_120ms_rejected :
    validatePermissionTap { occludingOverlayCount := 0, unoccludedDwellMs := 120, isSynthetic := false, tapInAcceptBtn := true } = false := by
  decide

theorem tapjack_toast_overlay_rejected :
    validatePermissionTap { occludingOverlayCount := 1, unoccludedDwellMs := 400, isSynthetic := false, tapInAcceptBtn := true } = false := by
  decide

theorem tapjack_synthetic_injection_rejected :
    validatePermissionTap { occludingOverlayCount := 0, unoccludedDwellMs := 500, isSynthetic := true, tapInAcceptBtn := true } = false := by
  decide

theorem tapjack_outside_button_rejected :
    validatePermissionTap { occludingOverlayCount := 0, unoccludedDwellMs := 500, isSynthetic := false, tapInAcceptBtn := false } = false := by
  decide

inductive QuickTileKind where
  | wifi
  | bluetooth
  | cellular
  | airplane
  | radioSandboxKillSwitch
  | animSpeed
  deriving DecidableEq

structure QuickTileHardwareState where
  enabled : Bool
  radioPowered : Bool
  dmaDetached : Bool
  deriving DecidableEq

structure QuickTileState where
  kind : QuickTileKind
  uiEnabled : Bool
  hw : QuickTileHardwareState
  deriving DecidableEq

def isStandardRadioTile : QuickTileKind → Bool
  | .wifi => true
  | .bluetooth => true
  | .cellular => true
  | _ => false

def isStandardTile : QuickTileKind → Bool
  | .wifi => true
  | .bluetooth => true
  | .cellular => true
  | .airplane => true
  | .animSpeed => true
  | .radioSandboxKillSwitch => false

def applyTileHardware
    (kind : QuickTileKind) (nextEnabled : Bool) (prev : QuickTileHardwareState) : QuickTileHardwareState :=
  match kind with
  | .wifi => { enabled := nextEnabled, radioPowered := nextEnabled, dmaDetached := !nextEnabled }
  | .bluetooth => { enabled := nextEnabled, radioPowered := nextEnabled, dmaDetached := !nextEnabled }
  | .cellular => { enabled := nextEnabled, radioPowered := nextEnabled, dmaDetached := !nextEnabled }
  | .airplane => { enabled := nextEnabled, radioPowered := !nextEnabled, dmaDetached := nextEnabled }
  | .radioSandboxKillSwitch =>
      if prev.dmaDetached && !prev.radioPowered && !prev.enabled then
        { enabled := true, radioPowered := false, dmaDetached := true }
      else if nextEnabled then
        { enabled := true, radioPowered := false, dmaDetached := true }
      else
        { enabled := true, radioPowered := false, dmaDetached := true }
  | .animSpeed => { enabled := nextEnabled, radioPowered := prev.radioPowered, dmaDetached := prev.dmaDetached }

def toggleQuickTile (s : QuickTileState) : QuickTileState :=
  let nextEnabled := if s.kind == .radioSandboxKillSwitch then true else !s.uiEnabled
  { kind := s.kind
    uiEnabled := nextEnabled
    hw := applyTileHardware s.kind nextEnabled s.hw }

def reconcileQuickTileFromHardware (s : QuickTileState) : QuickTileState :=
  { s with uiEnabled := s.hw.enabled }

def honestUiInvariant (s : QuickTileState) : Bool :=
  s.hw.enabled == s.uiEnabled

def honestRadioInvariant (s : QuickTileState) : Bool :=
  match s.kind with
  | .wifi => s.hw.enabled == s.uiEnabled && s.hw.radioPowered == s.uiEnabled && s.hw.dmaDetached == !s.uiEnabled
  | .bluetooth => s.hw.enabled == s.uiEnabled && s.hw.radioPowered == s.uiEnabled && s.hw.dmaDetached == !s.uiEnabled
  | .cellular => s.hw.enabled == s.uiEnabled && s.hw.radioPowered == s.uiEnabled && s.hw.dmaDetached == !s.uiEnabled
  | .airplane => s.hw.enabled == s.uiEnabled && s.hw.radioPowered == !s.uiEnabled && s.hw.dmaDetached == s.uiEnabled
  | .radioSandboxKillSwitch => s.hw.enabled == s.uiEnabled && s.hw.radioPowered == !s.uiEnabled && s.hw.dmaDetached == s.uiEnabled
  | .animSpeed => s.hw.enabled == s.uiEnabled

structure RadioControllerState where
  wifiDesired : Bool
  btDesired : Bool
  cellDesired : Bool
  airplaneEnabled : Bool
  killSwitchLatched : Bool
  radioPowered : Bool
  dmaDetached : Bool
  deriving DecidableEq

def applyControllerKillSwitch (rc : RadioControllerState) : RadioControllerState :=
  { rc with
    killSwitchLatched := true
    wifiDesired := false
    btDesired := false
    cellDesired := false
    radioPowered := false
    dmaDetached := true }

def rearmControllerAfterAuth (rc : RadioControllerState) (role : CallerRole) : RadioControllerState :=
  if role == .systemCompositor then
    { rc with killSwitchLatched := false }
  else
    rc

def setWifiDesired (rc : RadioControllerState) (want : Bool) : RadioControllerState :=
  if rc.killSwitchLatched || rc.airplaneEnabled then
    { rc with wifiDesired := false, radioPowered := false, dmaDetached := true }
  else
    let anyOn := want || rc.btDesired || rc.cellDesired
    { rc with wifiDesired := want, radioPowered := anyOn, dmaDetached := !anyOn }

theorem killSwitch_dominates_wifi_toggle (rc : RadioControllerState) (want : Bool) :
    let rc' := setWifiDesired (applyControllerKillSwitch rc) want
    rc'.killSwitchLatched = true ∧ rc'.radioPowered = false ∧ rc'.dmaDetached = true := by
  simp [applyControllerKillSwitch, setWifiDesired]

theorem nonSystem_cannot_rearm_killSwitch (rc : RadioControllerState) (role : CallerRole)
    (hNonSys : role ≠ .systemCompositor)
    (hLatched : rc.killSwitchLatched = true) :
    (rearmControllerAfterAuth rc role).killSwitchLatched = true := by
  cases role with
  | systemCompositor => exact False.elim (hNonSys rfl)
  | nativeApp => simp [rearmControllerAfterAuth, hLatched]
  | waylandClient => simp [rearmControllerAfterAuth, hLatched]

theorem toggleQuickTile_killSwitch_is_fail_closed_latch (s : QuickTileState)
    (hKind : s.kind = .radioSandboxKillSwitch) :
    let s1 := toggleQuickTile s
    let s2 := toggleQuickTile s1
    s1.uiEnabled = true ∧ s1.hw.radioPowered = false ∧ s1.hw.dmaDetached = true ∧
      s2.uiEnabled = true ∧ s2.hw.radioPowered = false ∧ s2.hw.dmaDetached = true := by
  cases s with
  | mk kind ui hw =>
    cases hw
    subst hKind
    cases ui <;> simp [toggleQuickTile, applyTileHardware]

theorem toggleQuickTile_standard_involution
    (s : QuickTileState)
    (hStd : isStandardTile s.kind = true)
    (hHonest : honestRadioInvariant s = true) :
    toggleQuickTile (toggleQuickTile s) = s := by
  cases s with
  | mk kind uiEnabled hw =>
    cases hw with
    | mk hwEnabled radioPowered dmaDetached =>
      cases kind <;> cases uiEnabled <;> cases hwEnabled <;> cases radioPowered <;> cases dmaDetached <;>
        simp [isStandardTile, honestRadioInvariant, toggleQuickTile, applyTileHardware] at hStd hHonest ⊢

theorem toggleQuickTile_never_leaves_ui_hw_mismatch (s : QuickTileState) :
    (toggleQuickTile s).hw.enabled = (toggleQuickTile s).uiEnabled := by
  cases h : s.kind <;> simp [toggleQuickTile, applyTileHardware, h]

theorem toggleQuickTile_honestUiInvariant (s : QuickTileState) :
    honestUiInvariant (toggleQuickTile s) = true := by
  simp [honestUiInvariant, toggleQuickTile_never_leaves_ui_hw_mismatch]

theorem reconcileQuickTileFromHardware_restores_honestUi (s : QuickTileState) :
    honestUiInvariant (reconcileQuickTileFromHardware s) = true := by
  simp [honestUiInvariant, reconcileQuickTileFromHardware]

theorem toggleQuickTile_preserves_honestRadioInvariant (s : QuickTileState) :
    honestRadioInvariant (toggleQuickTile s) = true := by
  cases h : s.kind <;> cases s.uiEnabled <;> simp [honestRadioInvariant, toggleQuickTile, applyTileHardware, h]

theorem disabling_radio_forces_power_off_and_dma_detached
    (s : QuickTileState) (hRadio : isStandardRadioTile s.kind = true) (hOn : s.uiEnabled = true) :
    (toggleQuickTile s).hw.radioPowered = false ∧ (toggleQuickTile s).hw.dmaDetached = true := by
  cases h : s.kind <;> simp [isStandardRadioTile, h] at hRadio <;>
    simp [toggleQuickTile, applyTileHardware, h, hOn]

theorem enabling_airplane_forces_power_off_and_dma_detached
    (s : QuickTileState) (hKind : s.kind = .airplane) (hOff : s.uiEnabled = false) :
    (toggleQuickTile s).hw.radioPowered = false ∧ (toggleQuickTile s).hw.dmaDetached = true := by
  simp [toggleQuickTile, applyTileHardware, hKind, hOff]

theorem witness_wifi_true_disable_no_pseudo_off :
    let wifiOn : QuickTileState :=
      { kind := .wifi, uiEnabled := true, hw := { enabled := true, radioPowered := true, dmaDetached := false } }
    let wifiOff := toggleQuickTile wifiOn
    wifiOff.uiEnabled = false ∧ wifiOff.hw.enabled = false ∧
      wifiOff.hw.radioPowered = false ∧ wifiOff.hw.dmaDetached = true := by
  decide

theorem witness_killSwitch_activation_detaches_smmu :
    let killOff : QuickTileState :=
      { kind := .radioSandboxKillSwitch, uiEnabled := false, hw := { enabled := false, radioPowered := true, dmaDetached := false } }
    let killOn := toggleQuickTile killOff
    killOn.uiEnabled = true ∧ killOn.hw.enabled = true ∧
      killOn.hw.radioPowered = false ∧ killOn.hw.dmaDetached = true := by
  decide

inductive NotifPriority where
  | background
  | standard
  | interactive
  | criticalSystem
  deriving DecidableEq

def isNonCritical : NotifPriority → Bool
  | .background => true
  | .standard => true
  | .interactive => true
  | .criticalSystem => false

structure NotifRateBucket where
  bgTokens : Nat
  bgMaxTokens : Nat
  stdTokens : Nat
  stdMaxTokens : Nat
  interTokens : Nat
  interMaxTokens : Nat
  deriving DecidableEq

def clampBucket (b : NotifRateBucket) : NotifRateBucket :=
  { b with
    bgTokens := min b.bgTokens b.bgMaxTokens
    stdTokens := min b.stdTokens b.stdMaxTokens
    interTokens := min b.interTokens b.interMaxTokens }

def refillBucket (b : NotifRateBucket) (elapsedMs : Nat) : NotifRateBucket :=
  let add := elapsedMs / notifRefillPeriodMs
  clampBucket
    { b with
      bgTokens := b.bgTokens + add
      stdTokens := b.stdTokens + add
      interTokens := b.interTokens + add }

inductive NotifDecision where
  | admitted
  | coalesced
  deriving DecidableEq

def effectiveNotifPriority (role : CallerRole) (priority : NotifPriority) : NotifPriority :=
  match priority with
  | .criticalSystem => if role == .systemCompositor then .criticalSystem else .standard
  | p => p

def admitNotifAuth (role : CallerRole) (bucket : NotifRateBucket) (priority : NotifPriority) :
    NotifDecision × NotifRateBucket :=
  let b := clampBucket bucket
  match effectiveNotifPriority role priority with
  | .criticalSystem => (.admitted, b)
  | .background =>
      if b.bgTokens > 0 then (.admitted, { b with bgTokens := b.bgTokens - 1 }) else (.coalesced, b)
  | .standard =>
      if b.stdTokens > 0 then (.admitted, { b with stdTokens := b.stdTokens - 1 }) else (.coalesced, b)
  | .interactive =>
      if b.interTokens > 0 then (.admitted, { b with interTokens := b.interTokens - 1 }) else (.coalesced, b)

def admitBatchAuth (role : CallerRole) (bucket : NotifRateBucket) : List NotifPriority → Nat × NotifRateBucket
  | [] => (0, clampBucket bucket)
  | p :: ps =>
      let (decision, b') := admitNotifAuth role bucket p
      let (restAdmitted, finalB) := admitBatchAuth role b' ps
      match decision with
      | .admitted => (restAdmitted + 1, finalB)
      | .coalesced => (restAdmitted, finalB)

theorem clampBucket_bounded (b : NotifRateBucket) :
    (clampBucket b).bgTokens ≤ b.bgMaxTokens ∧
      (clampBucket b).stdTokens ≤ b.stdMaxTokens ∧
      (clampBucket b).interTokens ≤ b.interMaxTokens := by
  exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem refillBucket_bounded (b : NotifRateBucket) (elapsedMs : Nat) :
    (refillBucket b elapsedMs).bgTokens ≤ b.bgMaxTokens ∧
      (refillBucket b elapsedMs).stdTokens ≤ b.stdMaxTokens ∧
      (refillBucket b elapsedMs).interTokens ≤ b.interMaxTokens := by
  exact clampBucket_bounded _

theorem admitNotifAuth_critical_system_always_admitted (b : NotifRateBucket) :
    admitNotifAuth .systemCompositor b .criticalSystem = (.admitted, clampBucket b) :=
  rfl

theorem admitNotifAuth_downgrades_spoofed_critical (role : CallerRole) (b : NotifRateBucket)
    (hNonSys : role ≠ .systemCompositor) :
    admitNotifAuth role b .criticalSystem = admitNotifAuth role b .standard := by
  cases role with
  | systemCompositor => exact False.elim (hNonSys rfl)
  | nativeApp => rfl
  | waylandClient => rfl

theorem background_flood_never_starves_standard (role : CallerRole) (b : NotifRateBucket) :
    (admitNotifAuth role b .background).2.stdTokens = (clampBucket b).stdTokens ∧
      (admitNotifAuth role b .background).2.interTokens = (clampBucket b).interTokens := by
  unfold admitNotifAuth effectiveNotifPriority
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem admitNotifAuth_preserves_bounds (role : CallerRole) (b : NotifRateBucket) (p : NotifPriority) :
    let b' := (admitNotifAuth role b p).2
    b'.bgTokens ≤ b.bgMaxTokens ∧ b'.stdTokens ≤ b.stdMaxTokens ∧ b'.interTokens ≤ b.interMaxTokens := by
  have hc := clampBucket_bounded b
  have hbg := hc.1
  have hstd := hc.2.1
  have hinter := hc.2.2
  unfold admitNotifAuth
  dsimp only
  cases effectiveNotifPriority role p with
  | criticalSystem => exact hc
  | background =>
    by_cases h : (clampBucket b).bgTokens > 0
    · rw [ite_eq_left h]; exact ⟨by dsimp only; omega, hstd, hinter⟩
    · rw [ite_eq_right h]; exact hc
  | standard =>
    by_cases h : (clampBucket b).stdTokens > 0
    · rw [ite_eq_left h]; exact ⟨hbg, by dsimp only; omega, hinter⟩
    · rw [ite_eq_right h]; exact hc
  | interactive =>
    by_cases h : (clampBucket b).interTokens > 0
    · rw [ite_eq_left h]; exact ⟨hbg, hstd, by dsimp only; omega⟩
    · rw [ite_eq_right h]; exact hc

structure UidQuotaState where
  uidUsed : Nat
  totalUsed : Nat
  deriving DecidableEq

def tryEnqueueNotif (q : UidQuotaState) : Option UidQuotaState :=
  if q.uidUsed < notifMaxPerUid && q.totalUsed < notifRingTotalCap then
    some { uidUsed := q.uidUsed + 1, totalUsed := q.totalUsed + 1 }
  else
    none

theorem tryEnqueueNotif_preserves_quotas (q q' : UidQuotaState)
    (h : tryEnqueueNotif q = some q') :
    q'.uidUsed ≤ notifMaxPerUid ∧ q'.totalUsed ≤ notifRingTotalCap := by
  unfold tryEnqueueNotif at h
  split at h
  · rename_i hc
    injection h with heq
    subst heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨Nat.succ_le_of_lt hc.1, Nat.succ_le_of_lt hc.2⟩
  · cases h

inductive LockScreenState where
  | locked
  | biometricPending
  | unlocked
  deriving DecidableEq

inductive NotifSensitivity where
  | publicInfo
  | privateInfo
  | secretInfo
  deriving DecidableEq

structure NotifItem where
  appLabel : String
  genericSummary : String
  privateBody : String
  senderDetail : String
  priority : NotifPriority
  sensitivity : NotifSensitivity
  isAppSensitive : Bool
  deriving DecidableEq

structure VisibleNotif where
  visibleAppLabel : String
  visibleSummary : String
  visiblePrivateBody : String
  visibleSenderDetail : String
  deriving DecidableEq

def redactForLockScreen (lock : LockScreenState) (item : NotifItem) : VisibleNotif :=
  match lock with
  | .unlocked =>
      { visibleAppLabel := item.appLabel
        visibleSummary := item.genericSummary
        visiblePrivateBody := item.privateBody
        visibleSenderDetail := item.senderDetail }
  | .locked =>
      if item.isAppSensitive || item.sensitivity == .secretInfo then
        { visibleAppLabel := "System Notification"
          visibleSummary := "Protected notification"
          visiblePrivateBody := ""
          visibleSenderDetail := "" }
      else
        { visibleAppLabel := item.appLabel
          visibleSummary := item.genericSummary
          visiblePrivateBody := ""
          visibleSenderDetail := "" }
  | .biometricPending =>
      if item.isAppSensitive || item.sensitivity == .secretInfo then
        { visibleAppLabel := "System Notification"
          visibleSummary := "Protected notification"
          visiblePrivateBody := ""
          visibleSenderDetail := "" }
      else
        { visibleAppLabel := item.appLabel
          visibleSummary := item.genericSummary
          visiblePrivateBody := ""
          visibleSenderDetail := "" }

theorem redactForLockScreen_no_leak_when_not_unlocked
    (lock : LockScreenState) (item : NotifItem) (hNotUnlocked : lock ≠ .unlocked) :
    (redactForLockScreen lock item).visiblePrivateBody = "" ∧
      (redactForLockScreen lock item).visibleSenderDetail = "" := by
  cases lock with
  | unlocked => exact False.elim (hNotUnlocked rfl)
  | locked => simp only [redactForLockScreen]; split <;> exact ⟨rfl, rfl⟩
  | biometricPending => simp only [redactForLockScreen]; split <;> exact ⟨rfl, rfl⟩

theorem redactForLockScreen_secret_hides_metadata
    (lock : LockScreenState) (item : NotifItem)
    (hNotUnlocked : lock ≠ .unlocked)
    (hSec : item.sensitivity = .secretInfo) :
    (redactForLockScreen lock item).visibleAppLabel = "System Notification" ∧
      (redactForLockScreen lock item).visibleSummary = "Protected notification" ∧
      (redactForLockScreen lock item).visiblePrivateBody = "" ∧
      (redactForLockScreen lock item).visibleSenderDetail = "" := by
  cases lock with
  | unlocked => exact False.elim (hNotUnlocked rfl)
  | locked => simp [redactForLockScreen, hSec]
  | biometricPending => simp [redactForLockScreen, hSec]

theorem redactForLockScreen_sensitive_app_hides_label
    (lock : LockScreenState) (item : NotifItem)
    (hNotUnlocked : lock ≠ .unlocked)
    (hApp : item.isAppSensitive = true) :
    (redactForLockScreen lock item).visibleAppLabel = "System Notification" ∧
      (redactForLockScreen lock item).visibleSummary = "Protected notification" := by
  cases lock with
  | unlocked => exact False.elim (hNotUnlocked rfl)
  | locked => simp [redactForLockScreen, hApp]
  | biometricPending => simp [redactForLockScreen, hApp]

theorem redactForLockScreen_unlocked_preserves (item : NotifItem) :
    (redactForLockScreen .unlocked item).visiblePrivateBody = item.privateBody ∧
      (redactForLockScreen .unlocked item).visibleSenderDetail = item.senderDetail := by
  exact ⟨rfl, rfl⟩

theorem redactForLockScreen_noninterference
    (lock : LockScreenState) (a b : NotifItem)
    (hNotUnlocked : lock ≠ .unlocked)
    (hApp : a.appLabel = b.appLabel)
    (hSummary : a.genericSummary = b.genericSummary)
    (hSens : a.sensitivity = b.sensitivity)
    (hAppSens : a.isAppSensitive = b.isAppSensitive) :
    redactForLockScreen lock a = redactForLockScreen lock b := by
  cases lock with
  | unlocked => exact False.elim (hNotUnlocked rfl)
  | locked => simp [redactForLockScreen, hApp, hSummary, hSens, hAppSens]
  | biometricPending => simp [redactForLockScreen, hApp, hSummary, hSens, hAppSens]

theorem witness_notif_flood_isolated_and_critical_bypass :
    let bucket : NotifRateBucket :=
      { bgTokens := 2, bgMaxTokens := 2, stdTokens := 3, stdMaxTokens := 3, interTokens := 2, interMaxTokens := 2 }
    let bgFlood : List NotifPriority := [.background, .background, .background, .background]
    let res := admitBatchAuth .nativeApp bucket bgFlood
    res.1 = 2 ∧
      res.2.bgTokens = 0 ∧
      res.2.stdTokens = 3 ∧
      (admitNotifAuth .nativeApp res.2 .standard).1 = .admitted ∧
      (admitNotifAuth .nativeApp res.2 .criticalSystem).2.stdTokens = 2 ∧
      (admitNotifAuth .systemCompositor res.2 .criticalSystem).1 = .admitted ∧
      (admitNotifAuth .systemCompositor res.2 .criticalSystem).2.stdTokens = 3 := by
  decide

theorem witness_bank_otp_lockscreen_redaction :
    let otp : NotifItem :=
      { appLabel := "TherapyClinic"
        genericSummary := "OTP 482910"
        privateBody := "OTP code 482910"
        senderDetail := "security@bank.example"
        priority := .interactive
        sensitivity := .secretInfo
        isAppSensitive := true }
    (redactForLockScreen .locked otp).visibleAppLabel = "System Notification" ∧
      (redactForLockScreen .locked otp).visibleSummary = "Protected notification" ∧
      (redactForLockScreen .biometricPending otp).visibleAppLabel = "System Notification" ∧
      (redactForLockScreen .biometricPending otp).visibleSummary = "Protected notification" ∧
      (redactForLockScreen .unlocked otp).visiblePrivateBody = "OTP code 482910" := by
  decide

structure PromptLifecycleStateB where
  visible : Bool
  promptGeneration : BitVec 64
  promptTextHash : BitVec 64
  unoccludedDwellMs : BitVec 32
  occludingOverlayCount : BitVec 32
  deriving DecidableEq

def promptLifecycleShowB (gen hash : BitVec 64) : PromptLifecycleStateB :=
  { visible := true
    promptGeneration := gen
    promptTextHash := hash
    unoccludedDwellMs := BitVec.ofNat 32 0
    occludingOverlayCount := BitVec.ofNat 32 0 }

def promptLifecycleTickB (st : PromptLifecycleStateB) (dtMs : BitVec 32) : PromptLifecycleStateB :=
  if !st.visible || st.occludingOverlayCount != BitVec.ofNat 32 0 then
    { st with unoccludedDwellMs := BitVec.ofNat 32 0 }
  else
    let nextDwell :=
      if st.unoccludedDwellMs.toNat + dtMs.toNat ≥ 4294967296 then BitVec.ofNat 32 4294967295
      else st.unoccludedDwellMs + dtMs
    { st with unoccludedDwellMs := nextDwell }

def promptLifecycleOnOverlayAppearB (st : PromptLifecycleStateB) : PromptLifecycleStateB :=
  let nextOcc :=
    if st.occludingOverlayCount.toNat ≥ 4294967295 then st.occludingOverlayCount
    else st.occludingOverlayCount + BitVec.ofNat 32 1
  { st with unoccludedDwellMs := BitVec.ofNat 32 0, occludingOverlayCount := nextOcc }

def promptLifecycleOnOverlayClearB (st : PromptLifecycleStateB) : PromptLifecycleStateB :=
  let nextOcc :=
    if st.occludingOverlayCount.toNat > 0 then st.occludingOverlayCount - BitVec.ofNat 32 1
    else BitVec.ofNat 32 0
  { st with unoccludedDwellMs := BitVec.ofNat 32 0, occludingOverlayCount := nextOcc }

def promptLifecycleOnTextChangeB (st : PromptLifecycleStateB) (newHash : BitVec 64) : PromptLifecycleStateB :=
  { st with
    promptGeneration := st.promptGeneration + BitVec.ofNat 64 1
    promptTextHash := newHash
    unoccludedDwellMs := BitVec.ofNat 32 0 }

def validatePermissionTapBoundB
    (st : PromptLifecycleStateB) (expectedGen expectedHash : BitVec 64)
    (check : PromptTapCheck) (minDwellMs : Nat) : Bool :=
  let effDwell := if minDwellMs < minPromptDwellMs then minPromptDwellMs else minDwellMs
  st.visible &&
    st.occludingOverlayCount == BitVec.ofNat 32 0 &&
    st.promptGeneration == expectedGen &&
    st.promptTextHash == expectedHash &&
    st.unoccludedDwellMs.toNat ≥ effDwell &&
    validatePermissionTap check &&
    check.unoccludedDwellMs ≥ effDwell

theorem promptLifecycle_exploit_overlay_or_hash_swap_rejected :
    let s0 := promptLifecycleShowB (BitVec.ofNat 64 1) (BitVec.ofNat 64 0xABCD)
    let sDwell := promptLifecycleTickB s0 (BitVec.ofNat 32 500)
    let sOcc := promptLifecycleOnOverlayClearB (promptLifecycleOnOverlayAppearB sDwell)
    let sSwap := promptLifecycleOnTextChangeB sDwell (BitVec.ofNat 64 0xDEAD)
    let fakeCheck : PromptTapCheck :=
      { occludingOverlayCount := 0
        unoccludedDwellMs := 500
        isSynthetic := false
        tapInAcceptBtn := true }
    sOcc.unoccludedDwellMs = BitVec.ofNat 32 0 ∧
      validatePermissionTapBoundB sOcc (BitVec.ofNat 64 1) (BitVec.ofNat 64 0xABCD) fakeCheck 250 = false ∧
      sSwap.unoccludedDwellMs = BitVec.ofNat 32 0 ∧
      validatePermissionTapBoundB sSwap (BitVec.ofNat 64 1) (BitVec.ofNat 64 0xABCD) fakeCheck 250 = false := by
  decide

def toggleQuickTileHw1Tap (kind : QuickTileKind) (state : QuickTileHardwareState) : QuickTileHardwareState :=
  let nextEnabled := if kind == .radioSandboxKillSwitch then true else !state.enabled
  match kind with
  | .radioSandboxKillSwitch => { enabled := true, radioPowered := false, dmaDetached := true }
  | .airplane => { enabled := nextEnabled, radioPowered := !nextEnabled, dmaDetached := nextEnabled }
  | .wifi => { enabled := nextEnabled, radioPowered := nextEnabled, dmaDetached := !nextEnabled }
  | .bluetooth => { enabled := nextEnabled, radioPowered := nextEnabled, dmaDetached := !nextEnabled }
  | .cellular => { enabled := nextEnabled, radioPowered := nextEnabled, dmaDetached := !nextEnabled }
  | .animSpeed => { enabled := nextEnabled, radioPowered := state.radioPowered, dmaDetached := state.dmaDetached }

def toggleQuickTileHwInterlocked (kind : QuickTileKind) (state : QuickTileHardwareState) (killSwitchEngaged : Bool) : QuickTileHardwareState :=
  if killSwitchEngaged then
    match kind with
    | .wifi | .bluetooth | .cellular => { enabled := false, radioPowered := false, dmaDetached := true }
    | .airplane => { enabled := !state.enabled, radioPowered := false, dmaDetached := true }
    | _ => toggleQuickTileHw1Tap kind state
  else
    toggleQuickTileHw1Tap kind state

def rearmControllerAfterAuthenticatedUser
    (rc : RadioControllerState) (role : CallerRole) (authenticated : Bool) (dwellMs : Nat) : RadioControllerState :=
  if role == .systemCompositor && authenticated && dwellMs ≥ minPromptDwellMs then
    { rc with killSwitchLatched := false }
  else
    rc

def setBtDesired (rc : RadioControllerState) (want : Bool) : RadioControllerState :=
  if rc.killSwitchLatched || rc.airplaneEnabled then
    { rc with btDesired := false, radioPowered := false, dmaDetached := true }
  else
    let anyOn := rc.wifiDesired || want || rc.cellDesired
    { rc with btDesired := want, radioPowered := anyOn, dmaDetached := !anyOn }

def setCellDesired (rc : RadioControllerState) (want : Bool) : RadioControllerState :=
  if rc.killSwitchLatched || rc.airplaneEnabled then
    { rc with cellDesired := false, radioPowered := false, dmaDetached := true }
  else
    let anyOn := rc.wifiDesired || rc.btDesired || want
    { rc with cellDesired := want, radioPowered := anyOn, dmaDetached := !anyOn }

def setAirplaneEnabled (rc : RadioControllerState) (enabled : Bool) : RadioControllerState :=
  if rc.killSwitchLatched then
    { rc with wifiDesired := false, btDesired := false, cellDesired := false, airplaneEnabled := enabled, radioPowered := false, dmaDetached := true }
  else if enabled then
    { rc with wifiDesired := false, btDesired := false, cellDesired := false, airplaneEnabled := true, radioPowered := false, dmaDetached := true }
  else
    let anyOn := rc.wifiDesired || rc.btDesired || rc.cellDesired
    { rc with airplaneEnabled := false, radioPowered := anyOn, dmaDetached := !anyOn }

theorem trackB_secure_hud_exploit_rejections :
    registerSurfaceZ .nativeApp zSplitDivider = none ∧
      registerSurfaceZ .waylandClient zImeKeyboard = none ∧
      (toggleQuickTileHwInterlocked .airplane { enabled := true, radioPowered := false, dmaDetached := true } true).radioPowered = false ∧
      (toggleQuickTileHwInterlocked .airplane { enabled := true, radioPowered := false, dmaDetached := true } true).dmaDetached = true ∧
      (rearmControllerAfterAuthenticatedUser (applyControllerKillSwitch { wifiDesired := true, btDesired := false, cellDesired := false, airplaneEnabled := false, killSwitchLatched := false, radioPowered := true, dmaDetached := false }) .systemCompositor false 500).killSwitchLatched = true ∧
      (rearmControllerAfterAuthenticatedUser (applyControllerKillSwitch { wifiDesired := true, btDesired := false, cellDesired := false, airplaneEnabled := false, killSwitchLatched := false, radioPowered := true, dmaDetached := false }) .systemCompositor true 100).killSwitchLatched = true := by
  decide

end BraceUx
