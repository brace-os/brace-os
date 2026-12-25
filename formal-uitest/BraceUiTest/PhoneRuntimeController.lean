set_option autoImplicit false

namespace BraceUiTest.PhoneRuntimeController

def zSystemHud : Nat := 1000
def minPromptDwellMs : Nat := 250
def budget120HzUs : Nat := 8333
def maxPosQ16 : Int := 268435456
def maxVelQ16 : Int := 536870912
def oneQ16 : Int := 65536

inductive LockState where
  | locked
  | biometricPending
  | unlocked
  deriving DecidableEq, Repr

inductive ActiveScreen where
  | lockScreen
  | homeLauncher
  | systemSettings
  | dialerEmergency
  | cameraViewfinder
  | clefPdfViewer
  | localApkInstaller
  | splitClefAndDialer
  deriving DecidableEq, Repr

inductive CallerRole where
  | systemCompositor
  | nativeApp
  | waylandClient
  deriving DecidableEq, Repr

inductive RadioKind where
  | wifi
  | bluetooth
  | cellular
  deriving DecidableEq, Repr

structure RuntimeState where
  lockState : LockState
  activeScreen : ActiveScreen
  privateSpaceUnlocked : Bool
  killSwitchLatched : Bool
  radioPowered : Bool
  dmaDetached : Bool
  wifiOn : Bool
  btOn : Bool
  cellOn : Bool
  cameraActive : Bool
  micActive : Bool
  hudVisible : Bool
  hudZ : Nat
  permDwellMs : Nat
  permUnoccluded : Bool
  springPos : Int
  springVel : Int
  springTarget : Int
  frameBudgetUs : Nat
  deriving DecidableEq, Repr

structure Notification where
  id : Nat
  isPrivate : Bool
  bodyLen : Nat
  senderId : Nat
  deriving DecidableEq, Repr

structure VisibleNotification where
  id : Nat
  redacted : Bool
  bodyLen : Nat
  senderId : Nat
  deriving DecidableEq, Repr

structure AppEntry where
  appId : Nat
  isPrivate : Bool
  deriving DecidableEq, Repr

structure FrameSlices where
  inputUs : Nat
  physicsUs : Nat
  layoutUs : Nat
  rasterUs : Nat
  compositeUs : Nat
  presentUs : Nat
  deriving DecidableEq, Repr

def isUnlocked (ls : LockState) : Bool :=
  match ls with
  | .unlocked => true
  | .locked => false
  | .biometricPending => false

def redactNotification (s : RuntimeState) (n : Notification) : VisibleNotification :=
  if isUnlocked s.lockState then
    { id := n.id, redacted := false, bodyLen := n.bodyLen, senderId := n.senderId }
  else
    { id := if n.isPrivate then 0 else n.id, redacted := true, bodyLen := 0, senderId := 0 }

def isEmergencyCode (code : List Nat) : Bool :=
  match code with
  | [1, 1, 2] => true
  | [9, 1, 1] => true
  | [9, 9, 9] => true
  | _ => false

def dialPermitted (s : RuntimeState) (code : List Nat) : Bool :=
  if isUnlocked s.lockState then true else isEmergencyCode code

def handleDial (s : RuntimeState) (code : List Nat) : Option ActiveScreen :=
  if dialPermitted s code then some .dialerEmergency else none

def isAppIconVisible (s : RuntimeState) (app : AppEntry) : Bool :=
  if app.isPrivate then s.privateSpaceUnlocked else true

def launchApp (s : RuntimeState) (app : AppEntry) : Option Nat :=
  if app.isPrivate && !s.privateSpaceUnlocked then none else some app.appId

def filterVisibleApps (s : RuntimeState) (apps : List AppEntry) : List AppEntry :=
  apps.filter (fun a => isAppIconVisible s a)

def KillSwitchSafe (s : RuntimeState) : Prop :=
  s.killSwitchLatched = true ∧
  s.radioPowered = false ∧
  s.dmaDetached = true ∧
  s.wifiOn = false ∧
  s.btOn = false ∧
  s.cellOn = false

def latchKillSwitch (s : RuntimeState) : RuntimeState :=
  { s with
    killSwitchLatched := true
    radioPowered := false
    dmaDetached := true
    wifiOn := false
    btOn := false
    cellOn := false }

def toggleRadio (s : RuntimeState) (kind : RadioKind) (want : Bool) : RuntimeState :=
  if s.killSwitchLatched then
    { s with
      radioPowered := false
      dmaDetached := true
      wifiOn := false
      btOn := false
      cellOn := false }
  else
    let nextWifi := match kind with | .wifi => want | _ => s.wifiOn
    let nextBt := match kind with | .bluetooth => want | _ => s.btOn
    let nextCell := match kind with | .cellular => want | _ => s.cellOn
    let anyOn := nextWifi || nextBt || nextCell
    { s with
      wifiOn := nextWifi
      btOn := nextBt
      cellOn := nextCell
      radioPowered := anyOn
      dmaDetached := !anyOn }

def applyRadioOps (s : RuntimeState) (ops : List (RadioKind × Bool)) : RuntimeState :=
  ops.foldl (fun st op => toggleRadio st op.1 op.2) s

def rearmKillSwitch (s : RuntimeState) (role : CallerRole) (authenticated : Bool) : RuntimeState :=
  match role, authenticated with
  | .systemCompositor, true => { s with killSwitchLatched := false }
  | _, _ => s

def switchScreen (s : RuntimeState) (next : ActiveScreen) : RuntimeState :=
  match next with
  | .cameraViewfinder =>
    { s with
      activeScreen := .cameraViewfinder
      cameraActive := true
      hudVisible := true
      hudZ := zSystemHud }
  | other =>
    { s with
      activeScreen := other
      cameraActive := false
      micActive := false
      hudVisible := false }

def enableMicInCamera (s : RuntimeState) : RuntimeState :=
  match s.activeScreen with
  | .cameraViewfinder =>
    { s with
      micActive := true
      hudVisible := true
      hudZ := zSystemHud }
  | _ => s

def permGateOpen (s : RuntimeState) (isSynthetic : Bool) : Bool :=
  s.permUnoccluded && decide (s.permDwellMs ≥ minPromptDwellMs) && !isSynthetic

def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

def clampPosQ16 (x : Int) : Int :=
  clampInt x (-maxPosQ16) maxPosQ16

def retargetSpring (s : RuntimeState) (newTarget : Int) : RuntimeState :=
  { s with springTarget := clampPosQ16 newTarget }

def FrameSlices.totalUs (f : FrameSlices) : Nat :=
  f.inputUs + f.physicsUs + f.layoutUs + f.rasterUs + f.compositeUs + f.presentUs

def nominalFrameSlices : FrameSlices :=
  { inputUs := 400
    physicsUs := 500
    layoutUs := 900
    rasterUs := 4200
    compositeUs := 1600
    presentUs := 733 }

def recordFrameBudget (s : RuntimeState) (f : FrameSlices) : RuntimeState :=
  { s with frameBudgetUs := f.totalUs }

def within120HzBudget (s : RuntimeState) : Bool :=
  decide (s.frameBudgetUs ≤ budget120HzUs)

theorem lock_redacts_private_notification (s : RuntimeState) (n : Notification)
    (hLock : s.lockState = .locked) (hPriv : n.isPrivate = true) :
    (redactNotification s n).redacted = true ∧
    (redactNotification s n).bodyLen = 0 ∧
    (redactNotification s n).senderId = 0 ∧
    (redactNotification s n).id = 0 := by
  simp [redactNotification, isUnlocked, hLock, hPriv]

theorem biometricPending_redacts_private_notification (s : RuntimeState) (n : Notification)
    (hLock : s.lockState = .biometricPending) (hPriv : n.isPrivate = true) :
    (redactNotification s n).redacted = true ∧
    (redactNotification s n).bodyLen = 0 ∧
    (redactNotification s n).senderId = 0 ∧
    (redactNotification s n).id = 0 := by
  simp [redactNotification, isUnlocked, hLock, hPriv]

theorem locked_redacts_all_notifications (s : RuntimeState) (n : Notification)
    (hNotUnlocked : s.lockState ≠ .unlocked) :
    (redactNotification s n).redacted = true ∧
    (redactNotification s n).bodyLen = 0 ∧
    (redactNotification s n).senderId = 0 := by
  cases h : s.lockState with
  | locked => simp [redactNotification, isUnlocked, h]
  | biometricPending => simp [redactNotification, isUnlocked, h]
  | unlocked => exact absurd h hNotUnlocked

theorem unlocked_preserves_notification_body (s : RuntimeState) (n : Notification)
    (hLock : s.lockState = .unlocked) :
    (redactNotification s n).redacted = false ∧
    (redactNotification s n).bodyLen = n.bodyLen ∧
    (redactNotification s n).senderId = n.senderId ∧
    (redactNotification s n).id = n.id := by
  simp [redactNotification, isUnlocked, hLock]

theorem locked_rejects_non_emergency_dial (s : RuntimeState) (code : List Nat)
    (hNotUnlocked : s.lockState ≠ .unlocked)
    (hNonEm : isEmergencyCode code = false) :
    dialPermitted s code = false ∧ handleDial s code = none := by
  cases h : s.lockState with
  | locked => simp [dialPermitted, handleDial, isUnlocked, h, hNonEm]
  | biometricPending => simp [dialPermitted, handleDial, isUnlocked, h, hNonEm]
  | unlocked => exact absurd h hNotUnlocked

theorem emergency_112_always_permitted (s : RuntimeState) :
    dialPermitted s [1, 1, 2] = true ∧ handleDial s [1, 1, 2] = some .dialerEmergency := by
  cases h : s.lockState <;> simp [dialPermitted, handleDial, isUnlocked, isEmergencyCode, h]

theorem emergency_911_always_permitted (s : RuntimeState) :
    dialPermitted s [9, 1, 1] = true ∧ handleDial s [9, 1, 1] = some .dialerEmergency := by
  cases h : s.lockState <;> simp [dialPermitted, handleDial, isUnlocked, isEmergencyCode, h]

theorem emergency_999_always_permitted (s : RuntimeState) :
    dialPermitted s [9, 9, 9] = true ∧ handleDial s [9, 9, 9] = some .dialerEmergency := by
  cases h : s.lockState <;> simp [dialPermitted, handleDial, isUnlocked, isEmergencyCode, h]

theorem private_icon_hidden_when_locked (s : RuntimeState) (app : AppEntry)
    (hLocked : s.privateSpaceUnlocked = false) (hPriv : app.isPrivate = true) :
    isAppIconVisible s app = false := by
  simp [isAppIconVisible, hLocked, hPriv]

theorem private_launch_rejected_when_locked (s : RuntimeState) (app : AppEntry)
    (hLocked : s.privateSpaceUnlocked = false) (hPriv : app.isPrivate = true) :
    launchApp s app = none := by
  simp [launchApp, hLocked, hPriv]

theorem filterVisibleApps_excludes_private_when_locked (s : RuntimeState)
    (apps : List AppEntry) (app : AppEntry)
    (hLocked : s.privateSpaceUnlocked = false)
    (hMem : app ∈ filterVisibleApps s apps) :
    app.isPrivate = false := by
  unfold filterVisibleApps at hMem
  have hVis := (List.mem_filter.mp hMem).2
  cases hp : app.isPrivate with
  | false => rfl
  | true =>
    simp [isAppIconVisible, hLocked, hp] at hVis

theorem public_app_visible_and_launchable (s : RuntimeState) (app : AppEntry)
    (hPub : app.isPrivate = false) :
    isAppIconVisible s app = true ∧ launchApp s app = some app.appId := by
  simp [isAppIconVisible, launchApp, hPub]

theorem private_app_launchable_when_unlocked (s : RuntimeState) (app : AppEntry)
    (hUnl : s.privateSpaceUnlocked = true) :
    isAppIconVisible s app = true ∧ launchApp s app = some app.appId := by
  cases hp : app.isPrivate <;> simp [isAppIconVisible, launchApp, hUnl, hp]

theorem latchKillSwitch_establishes_safe (s : RuntimeState) :
    KillSwitchSafe (latchKillSwitch s) := by
  simp [KillSwitchSafe, latchKillSwitch]

theorem toggleRadio_preserves_killSwitchSafe (s : RuntimeState)
    (kind : RadioKind) (want : Bool) (hSafe : KillSwitchSafe s) :
    KillSwitchSafe (toggleRadio s kind want) := by
  rcases hSafe with ⟨hLatched, _, _, _, _, _⟩
  simp [KillSwitchSafe, toggleRadio, hLatched]

theorem applyRadioOps_preserves_killSwitchSafe (ops : List (RadioKind × Bool))
    (s : RuntimeState) (hSafe : KillSwitchSafe s) :
    KillSwitchSafe (applyRadioOps s ops) := by
  induction ops generalizing s with
  | nil => exact hSafe
  | cons op rest ih =>
    unfold applyRadioOps
    simp only [List.foldl_cons]
    exact ih (toggleRadio s op.1 op.2) (toggleRadio_preserves_killSwitchSafe s op.1 op.2 hSafe)

theorem rearm_non_compositor_preserves_latch (s : RuntimeState)
    (role : CallerRole) (auth : Bool) (hRole : role ≠ .systemCompositor) :
    rearmKillSwitch s role auth = s := by
  cases role with
  | systemCompositor => exact absurd rfl hRole
  | nativeApp => rfl
  | waylandClient => rfl

theorem rearm_unauthenticated_preserves_latch (s : RuntimeState) (role : CallerRole) :
    rearmKillSwitch s role false = s := by
  cases role <;> rfl

theorem rearm_compositor_auth_clears_latch_keeps_radios_off (s : RuntimeState)
    (hSafe : KillSwitchSafe s) :
    let s' := rearmKillSwitch s .systemCompositor true
    s'.killSwitchLatched = false ∧
    s'.radioPowered = false ∧
    s'.dmaDetached = true ∧
    s'.wifiOn = false ∧
    s'.btOn = false ∧
    s'.cellOn = false := by
  rcases hSafe with ⟨_, hPwr, hDma, hWifi, hBt, hCell⟩
  simp [rearmKillSwitch, hPwr, hDma, hWifi, hBt, hCell]

theorem latch_then_unauth_rearm_and_toggles_safe (s : RuntimeState)
    (role : CallerRole) (auth : Bool) (ops : List (RadioKind × Bool))
    (hUnauth : role ≠ .systemCompositor ∨ auth = false) :
    KillSwitchSafe (applyRadioOps (rearmKillSwitch (latchKillSwitch s) role auth) ops) := by
  have hRearm : rearmKillSwitch (latchKillSwitch s) role auth = latchKillSwitch s := by
    cases hUnauth with
    | inl hRole => exact rearm_non_compositor_preserves_latch (latchKillSwitch s) role auth hRole
    | inr hFalse => rw [hFalse]; exact rearm_unauthenticated_preserves_latch (latchKillSwitch s) role
  rw [hRearm]
  exact applyRadioOps_preserves_killSwitchSafe ops (latchKillSwitch s)
    (latchKillSwitch_establishes_safe s)

theorem enter_camera_activates_hud_and_z (s : RuntimeState) :
    let s' := switchScreen s .cameraViewfinder
    s'.activeScreen = .cameraViewfinder ∧
    s'.cameraActive = true ∧
    s'.hudVisible = true ∧
    s'.hudZ = 1000 := by
  simp [switchScreen, zSystemHud]

theorem leave_camera_clears_camera_and_mic (s : RuntimeState) (next : ActiveScreen)
    (hNotCam : next ≠ .cameraViewfinder) :
    let s' := switchScreen s next
    s'.cameraActive = false ∧ s'.micActive = false := by
  cases next with
  | cameraViewfinder => exact absurd rfl hNotCam
  | lockScreen => simp [switchScreen]
  | homeLauncher => simp [switchScreen]
  | systemSettings => simp [switchScreen]
  | dialerEmergency => simp [switchScreen]
  | clefPdfViewer => simp [switchScreen]
  | localApkInstaller => simp [switchScreen]
  | splitClefAndDialer => simp [switchScreen]

theorem leave_camera_to_home_clears_sensors (s : RuntimeState) :
    let s' := switchScreen (switchScreen s .cameraViewfinder) .homeLauncher
    s'.activeScreen = .homeLauncher ∧
    s'.cameraActive = false ∧
    s'.micActive = false ∧
    s'.hudVisible = false := by
  simp [switchScreen]

theorem leave_camera_to_lock_clears_sensors (s : RuntimeState) :
    let s' := switchScreen (switchScreen s .cameraViewfinder) .lockScreen
    s'.activeScreen = .lockScreen ∧
    s'.cameraActive = false ∧
    s'.micActive = false ∧
    s'.hudVisible = false := by
  simp [switchScreen]

theorem enableMicInCamera_requires_cameraViewfinder (s : RuntimeState) :
    (s.activeScreen ≠ .cameraViewfinder → enableMicInCamera s = s) ∧
    (s.activeScreen = .cameraViewfinder →
      (enableMicInCamera s).micActive = true ∧
      (enableMicInCamera s).hudVisible = true ∧
      (enableMicInCamera s).hudZ = 1000) := by
  constructor
  · intro hNot
    cases h : s.activeScreen with
    | cameraViewfinder => exact absurd h hNot
    | lockScreen => simp [enableMicInCamera, h]
    | homeLauncher => simp [enableMicInCamera, h]
    | systemSettings => simp [enableMicInCamera, h]
    | dialerEmergency => simp [enableMicInCamera, h]
    | clefPdfViewer => simp [enableMicInCamera, h]
    | localApkInstaller => simp [enableMicInCamera, h]
    | splitClefAndDialer => simp [enableMicInCamera, h]
  · intro hCam
    simp [enableMicInCamera, hCam, zSystemHud]

theorem permGateOpen_iff (s : RuntimeState) (isSynthetic : Bool) :
    permGateOpen s isSynthetic = true ↔
    s.permUnoccluded = true ∧ s.permDwellMs ≥ 250 ∧ isSynthetic = false := by
  simp [permGateOpen, minPromptDwellMs, Bool.and_eq_true, and_assoc]

theorem permGateOpen_rejects_occluded (s : RuntimeState) (isSynthetic : Bool)
    (hOcc : s.permUnoccluded = false) :
    permGateOpen s isSynthetic = false := by
  simp [permGateOpen, hOcc]

theorem permGateOpen_rejects_short_dwell (s : RuntimeState) (isSynthetic : Bool)
    (hShort : s.permDwellMs < 250) :
    permGateOpen s isSynthetic = false := by
  have hNot : ¬ (s.permDwellMs ≥ minPromptDwellMs) := by
    unfold minPromptDwellMs
    omega
  simp [permGateOpen, hNot]

theorem permGateOpen_rejects_synthetic (s : RuntimeState) :
    permGateOpen s true = false := by
  simp [permGateOpen]

theorem permGateOpen_accepts_valid (s : RuntimeState)
    (hUnocc : s.permUnoccluded = true) (hDwell : s.permDwellMs ≥ 250) :
    permGateOpen s false = true := by
  simp [permGateOpen, minPromptDwellMs, hUnocc, hDwell]

theorem retargetSpring_preserves_pos (s : RuntimeState) (newTarget : Int) :
    (retargetSpring s newTarget).springPos = s.springPos := rfl

theorem retargetSpring_preserves_vel (s : RuntimeState) (newTarget : Int) :
    (retargetSpring s newTarget).springVel = s.springVel := rfl

theorem retargetSpring_target_bounded (s : RuntimeState) (newTarget : Int) :
    -maxPosQ16 ≤ (retargetSpring s newTarget).springTarget ∧
    (retargetSpring s newTarget).springTarget ≤ maxPosQ16 := by
  unfold retargetSpring clampPosQ16 clampInt
  simp only
  split
  · constructor <;> unfold maxPosQ16 <;> omega
  · split
    · constructor <;> unfold maxPosQ16 <;> omega
    · constructor <;> omega

theorem retargetSpring_twice_preserves_pos_vel (s : RuntimeState) (t1 t2 : Int) :
    let s2 := retargetSpring (retargetSpring s t1) t2
    s2 = retargetSpring s t2 ∧ s2.springPos = s.springPos ∧ s2.springVel = s.springVel := by
  simp [retargetSpring]

theorem nominalFrameSlices_total_eq_8333 :
    nominalFrameSlices.totalUs = 8333 := by
  decide

theorem nominalFrameSlices_within_budget :
    nominalFrameSlices.totalUs ≤ budget120HzUs := by
  decide

theorem recordFrameBudget_nominal_ok (s : RuntimeState) :
    within120HzBudget (recordFrameBudget s nominalFrameSlices) = true := by
  simp [within120HzBudget, recordFrameBudget, nominalFrameSlices, FrameSlices.totalUs, budget120HzUs]

theorem recordFrameBudget_preserves_security_state (s : RuntimeState) (f : FrameSlices) :
    let s' := recordFrameBudget s f
    s'.lockState = s.lockState ∧
    s'.killSwitchLatched = s.killSwitchLatched ∧
    s'.cameraActive = s.cameraActive ∧
    s'.micActive = s.micActive ∧
    s'.hudZ = s.hudZ := by
  simp [recordFrameBudget]

def initRuntimeState : RuntimeState :=
  { lockState := .locked
    activeScreen := .lockScreen
    privateSpaceUnlocked := false
    killSwitchLatched := false
    radioPowered := true
    dmaDetached := false
    wifiOn := true
    btOn := false
    cellOn := true
    cameraActive := false
    micActive := false
    hudVisible := false
    hudZ := zSystemHud
    permDwellMs := 0
    permUnoccluded := true
    springPos := 0
    springVel := 0
    springTarget := 0
    frameBudgetUs := nominalFrameSlices.totalUs }

theorem initRuntimeState_budget_ok :
    within120HzBudget initRuntimeState = true := by
  decide

theorem witness_lock_emergency_and_redaction :
    let priv : Notification := { id := 7, isPrivate := true, bodyLen := 42, senderId := 101 }
    (redactNotification initRuntimeState priv).redacted = true ∧
    dialPermitted initRuntimeState [1, 1, 2] = true ∧
    dialPermitted initRuntimeState [9, 1, 1] = true ∧
    dialPermitted initRuntimeState [9, 9, 9] = true ∧
    dialPermitted initRuntimeState [5, 5, 5] = false := by
  decide

theorem witness_killSwitch_and_camera_lifecycle :
    let s1 := latchKillSwitch initRuntimeState
    let s2 := toggleRadio s1 .wifi true
    let s3 := switchScreen s2 .cameraViewfinder
    let s4 := switchScreen s3 .homeLauncher
    s2.killSwitchLatched = true ∧
    s2.radioPowered = false ∧
    s2.dmaDetached = true ∧
    s2.wifiOn = false ∧
    s3.cameraActive = true ∧
    s3.hudVisible = true ∧
    s3.hudZ = 1000 ∧
    s4.cameraActive = false ∧
    s4.micActive = false := by
  decide

inductive BottomNavButton where
  | back
  | home
  | split
  deriving DecidableEq, Repr

def isAppSubscreen (sc : ActiveScreen) : Bool :=
  match sc with
  | .lockScreen => false
  | .homeLauncher => false
  | .systemSettings => true
  | .dialerEmergency => true
  | .cameraViewfinder => true
  | .clefPdfViewer => true
  | .localApkInstaller => true
  | .splitClefAndDialer => true

def bottomBackButtonVisible (s : RuntimeState) : Bool :=
  isUnlocked s.lockState && isAppSubscreen s.activeScreen

def pressBottomNav (s : RuntimeState) (btn : BottomNavButton) (prev : ActiveScreen) : RuntimeState :=
  if !isUnlocked s.lockState || s.activeScreen == .lockScreen then
    s
  else
    match btn with
    | .back =>
      if isAppSubscreen s.activeScreen then
        let dest := match prev with | .lockScreen => .homeLauncher | other => other
        switchScreen s dest
      else
        s
    | .home =>
      switchScreen s .homeLauncher
    | .split =>
      if s.activeScreen == .splitClefAndDialer then
        switchScreen s .homeLauncher
      else
        switchScreen s .splitClefAndDialer

theorem every_unlocked_subscreen_shows_bottom_back (s : RuntimeState)
    (hUnl : s.lockState = .unlocked)
    (hNotLock : s.activeScreen ≠ .lockScreen)
    (hNotHome : s.activeScreen ≠ .homeLauncher) :
    bottomBackButtonVisible s = true := by
  cases h : s.activeScreen with
  | lockScreen => exact absurd h hNotLock
  | homeLauncher => exact absurd h hNotHome
  | systemSettings => simp [bottomBackButtonVisible, isUnlocked, isAppSubscreen, hUnl, h]
  | dialerEmergency => simp [bottomBackButtonVisible, isUnlocked, isAppSubscreen, hUnl, h]
  | cameraViewfinder => simp [bottomBackButtonVisible, isUnlocked, isAppSubscreen, hUnl, h]
  | clefPdfViewer => simp [bottomBackButtonVisible, isUnlocked, isAppSubscreen, hUnl, h]
  | localApkInstaller => simp [bottomBackButtonVisible, isUnlocked, isAppSubscreen, hUnl, h]
  | splitClefAndDialer => simp [bottomBackButtonVisible, isUnlocked, isAppSubscreen, hUnl, h]

theorem home_launch_any_app_then_bottom_back_returns_home (s : RuntimeState)
    (dest : ActiveScreen) (hUnl : s.lockState = .unlocked) (hDest : isAppSubscreen dest = true) :
    (pressBottomNav (switchScreen s dest) .back .homeLauncher).activeScreen = .homeLauncher := by
  cases dest with
  | lockScreen => simp [isAppSubscreen] at hDest
  | homeLauncher => simp [isAppSubscreen] at hDest
  | systemSettings => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl]
  | dialerEmergency => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl]
  | cameraViewfinder => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl]
  | clefPdfViewer => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl]
  | localApkInstaller => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl]
  | splitClefAndDialer => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl]

theorem bottom_home_always_reaches_home (s : RuntimeState) (prev : ActiveScreen)
    (hUnl : s.lockState = .unlocked) (hNotLock : s.activeScreen ≠ .lockScreen) :
    (pressBottomNav s .home prev).activeScreen = .homeLauncher := by
  cases h : s.activeScreen with
  | lockScreen => exact absurd h hNotLock
  | homeLauncher => simp [pressBottomNav, switchScreen, isUnlocked, hUnl, h]
  | systemSettings => simp [pressBottomNav, switchScreen, isUnlocked, hUnl, h]
  | dialerEmergency => simp [pressBottomNav, switchScreen, isUnlocked, hUnl, h]
  | cameraViewfinder => simp [pressBottomNav, switchScreen, isUnlocked, hUnl, h]
  | clefPdfViewer => simp [pressBottomNav, switchScreen, isUnlocked, hUnl, h]
  | localApkInstaller => simp [pressBottomNav, switchScreen, isUnlocked, hUnl, h]
  | splitClefAndDialer => simp [pressBottomNav, switchScreen, isUnlocked, hUnl, h]

theorem two_step_escape_from_any_unlocked_screen (s : RuntimeState)
    (hUnl : s.lockState = .unlocked) (hNotLock : s.activeScreen ≠ .lockScreen) :
    (pressBottomNav s .back .homeLauncher).activeScreen = .homeLauncher := by
  cases h : s.activeScreen with
  | lockScreen => exact absurd h hNotLock
  | homeLauncher => simp [pressBottomNav, isUnlocked, isAppSubscreen, hUnl, h]
  | systemSettings => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, h]
  | dialerEmergency => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, h]
  | cameraViewfinder => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, h]
  | clefPdfViewer => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, h]
  | localApkInstaller => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, h]
  | splitClefAndDialer => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, h]

theorem bottom_back_from_camera_clears_sensors (s : RuntimeState) (prev : ActiveScreen)
    (hUnl : s.lockState = .unlocked)
    (hCam : s.activeScreen = .cameraViewfinder)
    (hPrevNotCam : prev ≠ .cameraViewfinder) :
    let s' := pressBottomNav s .back prev
    s'.cameraActive = false ∧ s'.micActive = false ∧ s'.hudVisible = false := by
  cases prev with
  | cameraViewfinder => exact absurd rfl hPrevNotCam
  | lockScreen => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, hCam]
  | homeLauncher => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, hCam]
  | systemSettings => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, hCam]
  | dialerEmergency => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, hCam]
  | clefPdfViewer => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, hCam]
  | localApkInstaller => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, hCam]
  | splitClefAndDialer => simp [pressBottomNav, switchScreen, isUnlocked, isAppSubscreen, hUnl, hCam]

theorem pressBottomNav_preserves_killSwitchSafe (s : RuntimeState) (btn : BottomNavButton)
    (prev : ActiveScreen) (hSafe : KillSwitchSafe s) :
    KillSwitchSafe (pressBottomNav s btn prev) := by
  rcases hSafe with ⟨hL, hP, hD, hW, hB, hC⟩
  unfold pressBottomNav
  by_cases hBlock : (!isUnlocked s.lockState || s.activeScreen == .lockScreen) = true
  · simp [hBlock, KillSwitchSafe, hL, hP, hD, hW, hB, hC]
  · simp only [hBlock, Bool.false_eq_true, ↓reduceIte]
    cases btn with
    | back =>
      by_cases hSub : isAppSubscreen s.activeScreen = true
      · simp only [hSub, ↓reduceIte]
        cases prev <;> simp [KillSwitchSafe, switchScreen, hL, hP, hD, hW, hB, hC]
      · simp [hSub, KillSwitchSafe, hL, hP, hD, hW, hB, hC]
    | home =>
      simp [KillSwitchSafe, switchScreen, hL, hP, hD, hW, hB, hC]
    | split =>
      by_cases hSp : (s.activeScreen == .splitClefAndDialer) = true
      · simp [hSp, KillSwitchSafe, switchScreen, hL, hP, hD, hW, hB, hC]
      · simp [hSp, KillSwitchSafe, switchScreen, hL, hP, hD, hW, hB, hC]

theorem pressBottomNav_blocked_when_locked (s : RuntimeState) (btn : BottomNavButton)
    (prev : ActiveScreen) (hLocked : s.lockState ≠ .unlocked) :
    pressBottomNav s btn prev = s := by
  cases h : s.lockState with
  | unlocked => exact absurd h hLocked
  | locked => simp [pressBottomNav, isUnlocked, h]
  | biometricPending => simp [pressBottomNav, isUnlocked, h]

end BraceUiTest.PhoneRuntimeController
