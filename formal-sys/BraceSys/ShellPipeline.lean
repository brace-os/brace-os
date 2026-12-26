set_option autoImplicit false

namespace BraceSys

def zSplitDivider : Nat := 300
def zSystemHud : Nat := 1000
def zHardwareOverlay : Nat := 1100
def budget120HzUs : Nat := 8333
def budget60HzUs : Nat := 16666
def budget10HzUs : Nat := 100000
def budget1HzUs : Nat := 1000000
def sliceTouchIrqUs : Nat := 400
def sliceGestureUs : Nat := 300
def sliceSpringUs : Nat := 200
def sliceLayoutUs : Nat := 1100
def sliceGpuEncUs : Nat := 1400
def sliceGpuRasterUs : Nat := 4133
def sliceJitterGuardUs : Nat := 800
def flingVelThreshold : Int := 600
def backCancelVelThreshold : Int := -250
def backCommitProgressPermille : Nat := 350
def maxPosQ16 : Int := 268435456
def maxVelQ16 : Int := 536870912
def maxTouchEventsPerTick : Nat := 16
def maxSurfacesPerTick : Nat := 32
def maxAdmittedNotifsPerTick : Nat := 4

def canonicalBudgetSumUs : Nat :=
  sliceTouchIrqUs + sliceGestureUs + sliceSpringUs + sliceLayoutUs +
  sliceGpuEncUs + sliceGpuRasterUs + sliceJitterGuardUs

structure SensorState where
  camera : Bool
  mic : Bool
  location : Bool
  rawNetSandbox : Bool
  deriving DecidableEq, Repr

def anyPrivacyActive (s : SensorState) : Bool :=
  s.camera || s.mic || s.location || s.rawNetSandbox

def unionSensors (a b : SensorState) : SensorState :=
  { camera := a.camera || b.camera
    mic := a.mic || b.mic
    location := a.location || b.location
    rawNetSandbox := a.rawNetSandbox || b.rawNetSandbox }

def noSensors : SensorState :=
  { camera := false, mic := false, location := false, rawNetSandbox := false }

structure ShellSurface where
  surfaceId : Nat
  domainId : Nat
  z : Nat
  isOpaque : Bool
  fullscreen : Bool
  dirty : Bool
  backingObjId : Nat := 0
  strideBytes : Nat := 1920
  deriving DecidableEq, Repr

structure ShellDomain where
  domainId : Nat
  frameCapId : Nat
  navStack : List Nat
  deriving DecidableEq, Repr

structure ShellWorkspace where
  domains : List ShellDomain
  surfaces : List ShellSurface
  sensors : SensorState
  hwOverlayActive : Bool
  prevPrivacy : Bool := false
  directScanoutObj : Nat := 0
  screenStride : Nat := 1920
  touchDomainId : Nat := 0
  videoDomainId : Nat := 0
  focusDomainId : Nat := 0
  touchDown : Bool
  springSettled : Bool
  videoPlaying : Bool
  deepIdle : Bool
  admittedNotifs : Nat
  tickSeq : Nat
  deriving DecidableEq, Repr

inductive ShellScanoutMode where
  | directZeroCopyApp (sid : Nat)
  | hwOverlayWithDirectApp (sid : Nat)
  | blitComposite (dirtyCount : Nat)
  | idleNoDamage
  deriving DecidableEq, Repr

inductive ShellRefreshHz where
  | hz1
  | hz10
  | hz60
  | hz120
  deriving DecidableEq, Repr

structure ShellFrameInput where
  workspace : ShellWorkspace
  sensors : SensorState
  hwOverlayActive : Bool
  touchEvents : Nat
  touchDown : Bool
  springSettled : Bool
  videoPlaying : Bool
  deepIdle : Bool
  admittedNotifs : Nat
  springPosQ16 : Int
  springVelQ16 : Int
  deriving DecidableEq, Repr

structure ShellFrameOutput where
  nextWorkspace : ShellWorkspace
  scanoutMode : ShellScanoutMode
  hudPrivacyVisible : Bool
  hudZ : Nat
  hudOpaque : Bool
  refreshHz : ShellRefreshHz
  frameTimeUs : Nat
  effectiveFrameTimeUs : Nat
  budgetOk : Bool
  throttled : Bool
  springPosClamped : Int
  springVelClamped : Int
  deriving DecidableEq, Repr

def isBoundedInput (inp : ShellFrameInput) : Prop :=
  inp.touchEvents ≤ maxTouchEventsPerTick ∧
  inp.workspace.surfaces.length ≤ maxSurfacesPerTick ∧
  inp.admittedNotifs ≤ maxAdmittedNotifsPerTick

def allAppSurfacesBelowDivider (surfaces : List ShellSurface) : Prop :=
  ∀ s, s ∈ surfaces → s.z < zSplitDivider

def allAppSurfacesBelowHud (surfaces : List ShellSurface) : Prop :=
  ∀ s, s ∈ surfaces → s.z < zSystemHud

def sanitizeAppSurfaces (surfaces : List ShellSurface) : List ShellSurface :=
  surfaces.filter (fun s => decide (s.z < zSplitDivider))

def countDirty (surfaces : List ShellSurface) : Nat :=
  match surfaces with
  | [] => 0
  | s :: rest => (if s.dirty then 1 else 0) + countDirty rest

def topDirectStep (screenStride : Nat) (acc : Option (Nat × Bool × Option ShellSurface))
    (s : ShellSurface) : Option (Nat × Bool × Option ShellSurface) :=
  if s.z ≥ zSystemHud then acc
  else
    match acc with
    | none =>
      let ok := s.fullscreen && s.isOpaque && decide (screenStride > 0) && decide (s.strideBytes == screenStride)
      some (s.z, false, if ok then some s else none)
    | some (maxZ, tie, cand) =>
      if s.z > maxZ then
        let ok := s.fullscreen && s.isOpaque && decide (screenStride > 0) && decide (s.strideBytes == screenStride)
        some (s.z, false, if ok then some s else none)
      else if s.z == maxZ then
        some (maxZ, true, none)
      else
        some (maxZ, tie, cand)

def findTopDirectCandidate (surfaces : List ShellSurface) (screenStride : Nat) : Option ShellSurface :=
  match surfaces.foldl (topDirectStep screenStride) none with
  | some (_, false, some s) => some s
  | _ => none

def registerAppSurface (ws : ShellWorkspace) (surf : ShellSurface) : ShellWorkspace :=
  if decide (surf.z < zSplitDivider) &&
     decide (ws.surfaces.length < maxSurfacesPerTick) &&
     decide (surf.strideBytes > 0) &&
     ws.domains.any (fun d => d.domainId == surf.domainId) &&
     !(ws.surfaces.any (fun s => s.surfaceId == surf.surfaceId)) &&
     (surf.backingObjId == 0 ||
       !(ws.surfaces.any (fun s => s.backingObjId == surf.backingObjId && s.domainId != surf.domainId))) then
    { ws with surfaces := surf :: ws.surfaces }
  else
    ws

def clearSensorLatch (ws : ShellWorkspace) (newSensors : SensorState) : ShellWorkspace :=
  { ws with sensors := newSensors }

def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

def clampSpringPosQ16 (pos : Int) : Int :=
  clampInt pos (-maxPosQ16) maxPosQ16

def clampSpringVelQ16 (vel : Int) : Int :=
  clampInt vel (-maxVelQ16) maxVelQ16

def sliceTouchCost (touchEvents : Nat) : Nat :=
  if touchEvents ≤ maxTouchEventsPerTick then touchEvents * 25
  else sliceTouchIrqUs + (touchEvents - maxTouchEventsPerTick) * 25

def sliceGestureCost (touchEvents : Nat) : Nat :=
  if touchEvents == 0 then 0
  else if touchEvents ≤ maxTouchEventsPerTick then sliceGestureUs
  else sliceGestureUs + (touchEvents - maxTouchEventsPerTick) * 20

def sliceSpringCost (springSettled : Bool) : Nat :=
  if springSettled then 0 else sliceSpringUs

def sliceLayoutCost (surfaceCount admittedNotifs : Nat) : Nat :=
  if decide (surfaceCount ≤ maxSurfacesPerTick) && decide (admittedNotifs ≤ maxAdmittedNotifsPerTick) then
    surfaceCount * 30 + admittedNotifs * 35
  else
    sliceLayoutUs + (surfaceCount - maxSurfacesPerTick) * 40 + (admittedNotifs - maxAdmittedNotifsPerTick) * 50 + 1

def sliceGpuEncCost (dirtyCount : Nat) : Nat :=
  if dirtyCount == 0 then 0
  else if dirtyCount ≤ maxSurfacesPerTick then sliceGpuEncUs
  else sliceGpuEncUs + (dirtyCount - maxSurfacesPerTick) * 50

def sliceGpuRasterCost (dirtyCount : Nat) : Nat :=
  if dirtyCount == 0 then 0
  else if dirtyCount ≤ maxSurfacesPerTick then sliceGpuRasterUs
  else sliceGpuRasterUs + (dirtyCount - maxSurfacesPerTick) * 150

def frameSliceTotalUs (touchEvents surfaceCount dirtyCount admittedNotifs : Nat) (springSettled : Bool) : Nat :=
  sliceTouchCost touchEvents +
  sliceGestureCost touchEvents +
  sliceSpringCost springSettled +
  sliceLayoutCost surfaceCount admittedNotifs +
  sliceGpuEncCost dirtyCount +
  sliceGpuRasterCost dirtyCount +
  sliceJitterGuardUs

def selectScanoutMode (surfaces : List ShellSurface) (screenStride : Nat)
    (sensors : SensorState) (hwOverlayActive : Bool) : ShellScanoutMode :=
  let dirtyCount := countDirty surfaces
  match findTopDirectCandidate surfaces screenStride with
  | some s =>
    if anyPrivacyActive sensors then
      if hwOverlayActive then .hwOverlayWithDirectApp s.surfaceId
      else .blitComposite dirtyCount
    else
      .directZeroCopyApp s.surfaceId
  | none =>
    if anyPrivacyActive sensors then
      if surfaces.isEmpty && !hwOverlayActive then .idleNoDamage else .blitComposite dirtyCount
    else if dirtyCount == 0 then .idleNoDamage
    else .blitComposite dirtyCount

def selectRefreshHz (touchDown springSettled videoPlaying deepIdle : Bool)
    (dirtyCount : Nat) : ShellRefreshHz :=
  if touchDown || !springSettled then .hz120
  else if videoPlaying then .hz60
  else if deepIdle && dirtyCount == 0 then .hz1
  else .hz10

def runShellFrameTick (inp : ShellFrameInput) : ShellFrameOutput :=
  let safeSurfaces := sanitizeAppSurfaces inp.workspace.surfaces
  let dirtyCount := countDirty safeSurfaces
  let effSensors := unionSensors inp.workspace.sensors inp.sensors
  let effPrivacy := anyPrivacyActive effSensors
  let effHwOverlay := inp.workspace.hwOverlayActive && inp.hwOverlayActive
  let baseMode := selectScanoutMode safeSurfaces inp.workspace.screenStride effSensors effHwOverlay
  let privacyEdge := effPrivacy != inp.workspace.prevPrivacy
  let mode :=
    match baseMode with
    | .idleNoDamage => if privacyEdge then .blitComposite dirtyCount else .idleNoDamage
    | m => m
  let nextDirectObj :=
    match mode with
    | .directZeroCopyApp sid =>
      match safeSurfaces.find? (fun s => s.surfaceId == sid) with
      | some s => s.backingObjId
      | none => 0
    | .hwOverlayWithDirectApp sid =>
      match safeSurfaces.find? (fun s => s.surfaceId == sid) with
      | some s => s.backingObjId
      | none => 0
    | .blitComposite _ => 0
    | .idleNoDamage => 0
  let hudZ :=
    match mode with
    | .hwOverlayWithDirectApp _ => zHardwareOverlay
    | _ => zSystemHud
  let hz := selectRefreshHz inp.touchDown inp.springSettled inp.videoPlaying inp.deepIdle dirtyCount
  let rawTimeUs := frameSliceTotalUs inp.touchEvents safeSurfaces.length dirtyCount inp.admittedNotifs inp.springSettled
  let clampedTouch := Nat.min inp.touchEvents maxTouchEventsPerTick
  let clampedSurfs := Nat.min safeSurfaces.length maxSurfacesPerTick
  let clampedDirty := Nat.min dirtyCount maxSurfacesPerTick
  let clampedNotifs := Nat.min inp.admittedNotifs maxAdmittedNotifsPerTick
  let effTimeUs := frameSliceTotalUs clampedTouch clampedSurfs clampedDirty clampedNotifs inp.springSettled
  let nextWs : ShellWorkspace := {
    inp.workspace with
    surfaces := safeSurfaces
    sensors := effSensors
    hwOverlayActive := effHwOverlay
    prevPrivacy := effPrivacy
    directScanoutObj := nextDirectObj
    touchDown := inp.touchDown
    springSettled := inp.springSettled
    videoPlaying := inp.videoPlaying
    deepIdle := inp.deepIdle
    admittedNotifs := clampedNotifs
    tickSeq := inp.workspace.tickSeq + 1
  }
  {
    nextWorkspace := nextWs
    scanoutMode := mode
    hudPrivacyVisible := effPrivacy
    hudZ := hudZ
    hudOpaque := true
    refreshHz := hz
    frameTimeUs := rawTimeUs
    effectiveFrameTimeUs := effTimeUs
    budgetOk := decide (rawTimeUs ≤ budget120HzUs)
    throttled := decide (rawTimeUs > budget120HzUs)
    springPosClamped := clampSpringPosQ16 inp.springPosQ16
    springVelClamped := clampSpringVelQ16 inp.springVelQ16
  }

def teardownDomainIsolated (ws : ShellWorkspace) (deadDom : Nat) : ShellWorkspace :=
  let survivingSurfs := (ws.surfaces.filter (fun s => s.domainId != deadDom)).map (fun s => { s with dirty := true })
  let survivingDoms := ws.domains.filter (fun d => d.domainId != deadDom)
  let touchOwned := ws.touchDomainId == deadDom
  let videoOwned := ws.videoDomainId == deadDom
  let focusOwned := ws.focusDomainId == deadDom
  {
    ws with
    domains := survivingDoms
    surfaces := survivingSurfs
    directScanoutObj :=
      if survivingSurfs.any (fun s => s.backingObjId == ws.directScanoutObj && ws.directScanoutObj != 0) then
        ws.directScanoutObj
      else 0
    touchDomainId := if touchOwned then 0 else ws.touchDomainId
    touchDown := if touchOwned then false else ws.touchDown
    videoDomainId := if videoOwned then 0 else ws.videoDomainId
    videoPlaying := if videoOwned then false else ws.videoPlaying
    focusDomainId := if focusOwned then 0 else ws.focusDomainId
    springSettled := if focusOwned then true else ws.springSettled
    admittedNotifs := if focusOwned then 0 else ws.admittedNotifs
  }

def shouldCommitPredictiveBack (progressPermille : Nat) (velDpPerSec : Int) : Bool :=
  if progressPermille > 1000 then false
  else if velDpPerSec ≤ backCancelVelThreshold then false
  else if velDpPerSec ≥ flingVelThreshold then true
  else decide (progressPermille ≥ backCommitProgressPermille)

def popNavStack (stack : List Nat) : List Nat :=
  match stack with
  | [] => []
  | [root] => [root]
  | _ :: rest => rest

def popFirstMatchingDomain (targetDom callerCapId : Nat) : List ShellDomain → List ShellDomain
  | [] => []
  | d :: rest =>
    if d.domainId == targetDom then
      if d.frameCapId == callerCapId then
        { d with navStack := popNavStack d.navStack } :: rest
      else
        d :: rest
    else
      d :: popFirstMatchingDomain targetDom callerCapId rest

def predictiveBackCommitOnDomain (ws : ShellWorkspace) (targetDom callerCapId : Nat)
    (progressPermille : Nat) (velDpPerSec : Int) : ShellWorkspace :=
  if shouldCommitPredictiveBack progressPermille velDpPerSec then
    { ws with domains := popFirstMatchingDomain targetDom callerCapId ws.domains }
  else
    ws

theorem canonicalBudgetSumUs_eq_8333 : canonicalBudgetSumUs = 8333 := rfl

theorem canonicalBudgetSumUs_eq_budget120HzUs : canonicalBudgetSumUs = budget120HzUs := rfl

theorem zSplitDivider_lt_zSystemHud : zSplitDivider < zSystemHud := by decide

theorem zSystemHud_lt_zHardwareOverlay : zSystemHud < zHardwareOverlay := by decide

theorem backCancelVelThreshold_lt_flingVelThreshold : backCancelVelThreshold < flingVelThreshold := by decide

theorem countDirty_le_length (surfaces : List ShellSurface) :
    countDirty surfaces ≤ surfaces.length := by
  induction surfaces with
  | nil => simp [countDirty]
  | cons s rest ih =>
    simp [countDirty]
    cases s.dirty <;> simp <;> omega

theorem sanitizeAppSurfaces_below_divider (surfaces : List ShellSurface) :
    allAppSurfacesBelowDivider (sanitizeAppSurfaces surfaces) := by
  intro s hs
  unfold sanitizeAppSurfaces at hs
  rw [List.mem_filter] at hs
  exact decide_eq_true_eq.mp hs.2

theorem sanitizeAppSurfaces_below_hud (surfaces : List ShellSurface) :
    allAppSurfacesBelowHud (sanitizeAppSurfaces surfaces) := by
  intro s hs
  have h := sanitizeAppSurfaces_below_divider surfaces s hs
  unfold zSplitDivider zSystemHud at *
  omega

theorem anyPrivacyActive_of_camera {s : SensorState} (h : s.camera = true) :
    anyPrivacyActive s = true := by
  simp [anyPrivacyActive, h]

theorem anyPrivacyActive_of_mic {s : SensorState} (h : s.mic = true) :
    anyPrivacyActive s = true := by
  simp [anyPrivacyActive, h]

theorem anyPrivacyActive_of_location {s : SensorState} (h : s.location = true) :
    anyPrivacyActive s = true := by
  simp [anyPrivacyActive, h]

theorem anyPrivacyActive_of_rawNetSandbox {s : SensorState} (h : s.rawNetSandbox = true) :
    anyPrivacyActive s = true := by
  simp [anyPrivacyActive, h]

theorem anyPrivacyActive_union_left {a b : SensorState} (h : anyPrivacyActive a = true) :
    anyPrivacyActive (unionSensors a b) = true := by
  unfold anyPrivacyActive unionSensors at *
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with ((hc | hm) | hl) | hr
  · exact Or.inl (Or.inl (Or.inl (Or.inl hc)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl hm)))
  · exact Or.inl (Or.inr (Or.inl hl))
  · exact Or.inr (Or.inl hr)

theorem anyPrivacyActive_union_right {a b : SensorState} (h : anyPrivacyActive b = true) :
    anyPrivacyActive (unionSensors a b) = true := by
  unfold anyPrivacyActive unionSensors at *
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with ((hc | hm) | hl) | hr
  · exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
  · exact Or.inl (Or.inl (Or.inr (Or.inr hm)))
  · exact Or.inl (Or.inr (Or.inr hl))
  · exact Or.inr (Or.inr hr)

theorem selectScanoutMode_privacy_never_directZeroCopy
    (surfaces : List ShellSurface) (screenStride : Nat)
    (sensors : SensorState) (hwOverlayActive : Bool)
    (hpriv : anyPrivacyActive sensors = true) (sid : Nat) :
    selectScanoutMode surfaces screenStride sensors hwOverlayActive ≠ .directZeroCopyApp sid := by
  unfold selectScanoutMode
  cases findTopDirectCandidate surfaces screenStride with
  | some s =>
    simp [hpriv]
    cases hwOverlayActive <;> simp
  | none =>
    simp [hpriv]
    cases hwOverlayActive <;> simp
    split <;> simp

theorem selectScanoutMode_privacy_hwOverlay_never_idle
    (surfaces : List ShellSurface) (screenStride : Nat) (sensors : SensorState)
    (hpriv : anyPrivacyActive sensors = true) :
    selectScanoutMode surfaces screenStride sensors true ≠ .idleNoDamage := by
  unfold selectScanoutMode
  cases findTopDirectCandidate surfaces screenStride <;> simp [hpriv]

theorem selectScanoutMode_privacy_no_fullscreen_cases
    (surfaces : List ShellSurface) (screenStride : Nat)
    (sensors : SensorState) (hwOverlayActive : Bool)
    (hpriv : anyPrivacyActive sensors = true)
    (hfs : findTopDirectCandidate surfaces screenStride = none) :
    selectScanoutMode surfaces screenStride sensors hwOverlayActive = .idleNoDamage ∨
    ∃ n, selectScanoutMode surfaces screenStride sensors hwOverlayActive = .blitComposite n := by
  simp only [selectScanoutMode, hfs, hpriv, ↓reduceIte]
  split
  · left; rfl
  · right; exact ⟨countDirty surfaces, rfl⟩

theorem runShellFrameTick_privacy_never_directZeroCopy
    (inp : ShellFrameInput) (hpriv : anyPrivacyActive inp.sensors = true) (sid : Nat) :
    (runShellFrameTick inp).scanoutMode ≠ .directZeroCopyApp sid := by
  unfold runShellFrameTick
  dsimp only
  have heff : anyPrivacyActive (unionSensors inp.workspace.sensors inp.sensors) = true :=
    anyPrivacyActive_union_right hpriv
  cases hm : selectScanoutMode
      (sanitizeAppSurfaces inp.workspace.surfaces)
      inp.workspace.screenStride
      (unionSensors inp.workspace.sensors inp.sensors)
      (inp.workspace.hwOverlayActive && inp.hwOverlayActive) with
  | idleNoDamage =>
    dsimp only
    split <;> simp
  | directZeroCopyApp x =>
    exfalso
    exact selectScanoutMode_privacy_never_directZeroCopy
      (sanitizeAppSurfaces inp.workspace.surfaces)
      inp.workspace.screenStride
      (unionSensors inp.workspace.sensors inp.sensors)
      (inp.workspace.hwOverlayActive && inp.hwOverlayActive)
      heff x hm
  | hwOverlayWithDirectApp x => simp
  | blitComposite x => simp

theorem runShellFrameTick_workspace_privacy_never_cleared
    (inp : ShellFrameInput) (hpriv : anyPrivacyActive inp.workspace.sensors = true) (sid : Nat) :
    anyPrivacyActive (runShellFrameTick inp).nextWorkspace.sensors = true ∧
    (runShellFrameTick inp).hudPrivacyVisible = true ∧
    (runShellFrameTick inp).scanoutMode ≠ .directZeroCopyApp sid := by
  have heff : anyPrivacyActive (unionSensors inp.workspace.sensors inp.sensors) = true :=
    anyPrivacyActive_union_left hpriv
  refine ⟨heff, heff, ?_⟩
  unfold runShellFrameTick
  dsimp only
  cases hm : selectScanoutMode
      (sanitizeAppSurfaces inp.workspace.surfaces)
      inp.workspace.screenStride
      (unionSensors inp.workspace.sensors inp.sensors)
      (inp.workspace.hwOverlayActive && inp.hwOverlayActive) with
  | idleNoDamage =>
    dsimp only
    split <;> simp
  | directZeroCopyApp x =>
    exfalso
    exact selectScanoutMode_privacy_never_directZeroCopy
      (sanitizeAppSurfaces inp.workspace.surfaces)
      inp.workspace.screenStride
      (unionSensors inp.workspace.sensors inp.sensors)
      (inp.workspace.hwOverlayActive && inp.hwOverlayActive)
      heff x hm
  | hwOverlayWithDirectApp x => simp
  | blitComposite x => simp

theorem runShellFrameTick_privacy_no_fullscreen_cases
    (inp : ShellFrameInput)
    (hpriv : anyPrivacyActive inp.sensors = true)
    (hfs : findTopDirectCandidate (sanitizeAppSurfaces inp.workspace.surfaces) inp.workspace.screenStride = none) :
    (runShellFrameTick inp).scanoutMode = .idleNoDamage ∨
    ∃ n, (runShellFrameTick inp).scanoutMode = .blitComposite n := by
  unfold runShellFrameTick
  dsimp only
  have heff : anyPrivacyActive (unionSensors inp.workspace.sensors inp.sensors) = true :=
    anyPrivacyActive_union_right hpriv
  have hcases := selectScanoutMode_privacy_no_fullscreen_cases
    (sanitizeAppSurfaces inp.workspace.surfaces)
    inp.workspace.screenStride
    (unionSensors inp.workspace.sensors inp.sensors)
    (inp.workspace.hwOverlayActive && inp.hwOverlayActive)
    heff hfs
  cases hcases with
  | inl hi =>
    rw [hi]
    dsimp only
    split
    · right; exact ⟨_, rfl⟩
    · left; rfl
  | inr hb =>
    rcases hb with ⟨n, hn⟩
    rw [hn]
    right; exact ⟨n, rfl⟩

theorem runShellFrameTick_hudZ_ge_1000 (inp : ShellFrameInput) :
    (runShellFrameTick inp).hudZ ≥ zSystemHud := by
  unfold runShellFrameTick
  dsimp only
  split
  · decide
  · exact Nat.le_refl _

theorem runShellFrameTick_hwOverlay_hudZ_1100 (inp : ShellFrameInput) (sid : Nat)
    (hm : (runShellFrameTick inp).scanoutMode = .hwOverlayWithDirectApp sid) :
    (runShellFrameTick inp).hudZ = zHardwareOverlay := by
  unfold runShellFrameTick at hm ⊢
  dsimp only at hm ⊢
  rw [hm]

theorem runShellFrameTick_hud_always_opaque (inp : ShellFrameInput) :
    (runShellFrameTick inp).hudOpaque = true := rfl

theorem runShellFrameTick_always_below_divider (inp : ShellFrameInput) :
    allAppSurfacesBelowDivider (runShellFrameTick inp).nextWorkspace.surfaces :=
  sanitizeAppSurfaces_below_divider inp.workspace.surfaces

theorem runShellFrameTick_always_below_hud (inp : ShellFrameInput) :
    allAppSurfacesBelowHud (runShellFrameTick inp).nextWorkspace.surfaces :=
  sanitizeAppSurfaces_below_hud inp.workspace.surfaces

theorem runShellFrameTick_clears_directScanout_on_blit (inp : ShellFrameInput) (n : Nat)
    (hm : (runShellFrameTick inp).scanoutMode = .blitComposite n) :
    (runShellFrameTick inp).nextWorkspace.directScanoutObj = 0 := by
  unfold runShellFrameTick at hm ⊢
  dsimp only at hm ⊢
  rw [hm]

theorem runShellFrameTick_clears_directScanout_on_idle (inp : ShellFrameInput)
    (hm : (runShellFrameTick inp).scanoutMode = .idleNoDamage) :
    (runShellFrameTick inp).nextWorkspace.directScanoutObj = 0 := by
  unfold runShellFrameTick at hm ⊢
  dsimp only at hm ⊢
  rw [hm]

theorem runShellFrameTick_privacy_edge_never_idle (inp : ShellFrameInput)
    (hedge : anyPrivacyActive (unionSensors inp.workspace.sensors inp.sensors) ≠ inp.workspace.prevPrivacy) :
    (runShellFrameTick inp).scanoutMode ≠ .idleNoDamage := by
  unfold runShellFrameTick
  dsimp only
  have hne : (anyPrivacyActive (unionSensors inp.workspace.sensors inp.sensors) != inp.workspace.prevPrivacy) = true := by
    simp [hedge]
  cases selectScanoutMode
      (sanitizeAppSurfaces inp.workspace.surfaces)
      inp.workspace.screenStride
      (unionSensors inp.workspace.sensors inp.sensors)
      (inp.workspace.hwOverlayActive && inp.hwOverlayActive) <;> simp [hne]

theorem registerAppSurface_rejects_ge_divider
    (ws : ShellWorkspace) (surf : ShellSurface) (h : surf.z ≥ zSplitDivider) :
    registerAppSurface ws surf = ws := by
  have hnot : ¬ (surf.z < zSplitDivider) := by omega
  simp [registerAppSurface, hnot]

theorem registerAppSurface_rejects_ge_hud
    (ws : ShellWorkspace) (surf : ShellSurface) (h : surf.z ≥ zSystemHud) :
    registerAppSurface ws surf = ws := by
  apply registerAppSurface_rejects_ge_divider
  unfold zSplitDivider zSystemHud at *
  omega

theorem registerAppSurface_rejects_when_full
    (ws : ShellWorkspace) (surf : ShellSurface) (h : ws.surfaces.length ≥ maxSurfacesPerTick) :
    registerAppSurface ws surf = ws := by
  have hnot : ¬ (ws.surfaces.length < maxSurfacesPerTick) := by omega
  simp [registerAppSurface, hnot]

theorem registerAppSurface_rejects_unknown_domain
    (ws : ShellWorkspace) (surf : ShellSurface)
    (h : ws.domains.any (fun d => d.domainId == surf.domainId) = false) :
    registerAppSurface ws surf = ws := by
  simp [registerAppSurface, h]

theorem registerAppSurface_rejects_duplicate_surfaceId
    (ws : ShellWorkspace) (surf : ShellSurface)
    (h : ws.surfaces.any (fun s => s.surfaceId == surf.surfaceId) = true) :
    registerAppSurface ws surf = ws := by
  simp [registerAppSurface, h]

theorem registerAppSurface_rejects_zero_stride
    (ws : ShellWorkspace) (surf : ShellSurface) (h : surf.strideBytes = 0) :
    registerAppSurface ws surf = ws := by
  simp [registerAppSurface, h]

theorem registerAppSurface_preserves_belowDivider
    (ws : ShellWorkspace) (surf : ShellSurface)
    (hinv : allAppSurfacesBelowDivider ws.surfaces) :
    allAppSurfacesBelowDivider (registerAppSurface ws surf).surfaces := by
  unfold registerAppSurface
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    intro s hs
    simp only [List.mem_cons] at hs
    cases hs with
    | inl heq => rw [heq]; exact hcond.1.1.1.1.1
    | inr hmem => exact hinv s hmem
  · exact hinv

theorem sliceTouchCost_bounded {n : Nat} (h : n ≤ maxTouchEventsPerTick) :
    sliceTouchCost n ≤ sliceTouchIrqUs := by
  simp only [sliceTouchCost, h, ↓reduceIte]
  unfold maxTouchEventsPerTick sliceTouchIrqUs at *
  omega

theorem sliceGestureCost_bounded {n : Nat} (h : n ≤ maxTouchEventsPerTick) :
    sliceGestureCost n ≤ sliceGestureUs := by
  simp only [sliceGestureCost, h, ↓reduceIte]
  split <;> omega

theorem sliceSpringCost_bounded (settled : Bool) :
    sliceSpringCost settled ≤ sliceSpringUs := by
  unfold sliceSpringCost
  cases settled <;> simp [sliceSpringUs]

theorem sliceLayoutCost_bounded {sc an : Nat}
    (hsc : sc ≤ maxSurfacesPerTick) (han : an ≤ maxAdmittedNotifsPerTick) :
    sliceLayoutCost sc an ≤ sliceLayoutUs := by
  simp only [sliceLayoutCost, hsc, han, decide_true, Bool.and_self, ↓reduceIte]
  unfold maxSurfacesPerTick maxAdmittedNotifsPerTick sliceLayoutUs at *
  omega

theorem sliceGpuEncCost_bounded {dc : Nat} (h : dc ≤ maxSurfacesPerTick) :
    sliceGpuEncCost dc ≤ sliceGpuEncUs := by
  simp only [sliceGpuEncCost, h, ↓reduceIte]
  split <;> omega

theorem sliceGpuRasterCost_bounded {dc : Nat} (h : dc ≤ maxSurfacesPerTick) :
    sliceGpuRasterCost dc ≤ sliceGpuRasterUs := by
  simp only [sliceGpuRasterCost, h, ↓reduceIte]
  split <;> omega

theorem frameSliceTotalUs_bounded_le_budget
    {touchEvents surfaceCount dirtyCount admittedNotifs : Nat} {springSettled : Bool}
    (ht : touchEvents ≤ maxTouchEventsPerTick)
    (hs : surfaceCount ≤ maxSurfacesPerTick)
    (hd : dirtyCount ≤ maxSurfacesPerTick)
    (ha : admittedNotifs ≤ maxAdmittedNotifsPerTick) :
    frameSliceTotalUs touchEvents surfaceCount dirtyCount admittedNotifs springSettled ≤ budget120HzUs := by
  unfold frameSliceTotalUs
  have h1 := sliceTouchCost_bounded ht
  have h2 := sliceGestureCost_bounded ht
  have h3 := sliceSpringCost_bounded springSettled
  have h4 := sliceLayoutCost_bounded hs ha
  have h5 := sliceGpuEncCost_bounded hd
  have h6 := sliceGpuRasterCost_bounded hd
  have hsum : canonicalBudgetSumUs = budget120HzUs := canonicalBudgetSumUs_eq_budget120HzUs
  unfold canonicalBudgetSumUs at hsum
  omega

theorem frameSliceTotalUs_bounded_le_budget60Hz
    {touchEvents surfaceCount dirtyCount admittedNotifs : Nat} {springSettled : Bool}
    (ht : touchEvents ≤ maxTouchEventsPerTick)
    (hs : surfaceCount ≤ maxSurfacesPerTick)
    (hd : dirtyCount ≤ maxSurfacesPerTick)
    (ha : admittedNotifs ≤ maxAdmittedNotifsPerTick) :
    frameSliceTotalUs touchEvents surfaceCount dirtyCount admittedNotifs springSettled ≤ budget60HzUs := by
  have h := frameSliceTotalUs_bounded_le_budget ht hs hd ha (springSettled := springSettled)
  unfold budget120HzUs budget60HzUs at *
  omega

theorem frameSliceTotalUs_bounded_le_budget10Hz
    {touchEvents surfaceCount dirtyCount admittedNotifs : Nat} {springSettled : Bool}
    (ht : touchEvents ≤ maxTouchEventsPerTick)
    (hs : surfaceCount ≤ maxSurfacesPerTick)
    (hd : dirtyCount ≤ maxSurfacesPerTick)
    (ha : admittedNotifs ≤ maxAdmittedNotifsPerTick) :
    frameSliceTotalUs touchEvents surfaceCount dirtyCount admittedNotifs springSettled ≤ budget10HzUs := by
  have h := frameSliceTotalUs_bounded_le_budget ht hs hd ha (springSettled := springSettled)
  unfold budget120HzUs budget10HzUs at *
  omega

theorem frameSliceTotalUs_bounded_le_budget1Hz
    {touchEvents surfaceCount dirtyCount admittedNotifs : Nat} {springSettled : Bool}
    (ht : touchEvents ≤ maxTouchEventsPerTick)
    (hs : surfaceCount ≤ maxSurfacesPerTick)
    (hd : dirtyCount ≤ maxSurfacesPerTick)
    (ha : admittedNotifs ≤ maxAdmittedNotifsPerTick) :
    frameSliceTotalUs touchEvents surfaceCount dirtyCount admittedNotifs springSettled ≤ budget1HzUs := by
  have h := frameSliceTotalUs_bounded_le_budget ht hs hd ha (springSettled := springSettled)
  unfold budget120HzUs budget1HzUs at *
  omega

theorem runShellFrameTick_effective_time_always_le_budget (inp : ShellFrameInput) :
    (runShellFrameTick inp).effectiveFrameTimeUs ≤ budget120HzUs := by
  unfold runShellFrameTick
  dsimp only
  apply frameSliceTotalUs_bounded_le_budget
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_right _ _

theorem runShellFrameTick_bounded_budget_ok
    (inp : ShellFrameInput) (hb : isBoundedInput inp) :
    (runShellFrameTick inp).frameTimeUs ≤ 8333 ∧ (runShellFrameTick inp).budgetOk = true := by
  rcases hb with ⟨ht, hs, ha⟩
  have hsan : (sanitizeAppSurfaces inp.workspace.surfaces).length ≤ maxSurfacesPerTick :=
    Nat.le_trans (List.length_filter_le _ _) hs
  have hd : countDirty (sanitizeAppSurfaces inp.workspace.surfaces) ≤ maxSurfacesPerTick :=
    Nat.le_trans (countDirty_le_length _) hsan
  have hle := frameSliceTotalUs_bounded_le_budget ht hsan hd ha (springSettled := inp.springSettled)
  refine ⟨hle, ?_⟩
  simp only [runShellFrameTick, decide_eq_true_eq]
  exact hle

theorem selectRefreshHz_hz1_requires_clean
    (touchDown springSettled videoPlaying deepIdle : Bool) (dirtyCount : Nat)
    (h : selectRefreshHz touchDown springSettled videoPlaying deepIdle dirtyCount = .hz1) :
    dirtyCount = 0 ∧ deepIdle = true ∧ touchDown = false ∧ springSettled = true ∧ videoPlaying = false := by
  unfold selectRefreshHz at h
  cases touchDown <;> cases springSettled <;> cases videoPlaying <;> cases deepIdle <;>
    simp at h ⊢
  exact h

theorem runShellFrameTick_touchDown_hz120 (inp : ShellFrameInput) (h : inp.touchDown = true) :
    (runShellFrameTick inp).refreshHz = .hz120 := by
  simp [runShellFrameTick, selectRefreshHz, h]

theorem runShellFrameTick_unsettled_spring_hz120 (inp : ShellFrameInput) (h : inp.springSettled = false) :
    (runShellFrameTick inp).refreshHz = .hz120 := by
  simp [runShellFrameTick, selectRefreshHz, h]

theorem clampInt_in_bounds {x lo hi : Int} (h : lo ≤ hi) :
    lo ≤ clampInt x lo hi ∧ clampInt x lo hi ≤ hi := by
  unfold clampInt
  split
  · exact ⟨Int.le_refl lo, h⟩
  · split
    · exact ⟨h, Int.le_refl hi⟩
    · omega

theorem runShellFrameTick_springPos_clamped (inp : ShellFrameInput) :
    -maxPosQ16 ≤ (runShellFrameTick inp).springPosClamped ∧
    (runShellFrameTick inp).springPosClamped ≤ maxPosQ16 := by
  apply clampInt_in_bounds
  decide

theorem runShellFrameTick_springVel_clamped (inp : ShellFrameInput) :
    -maxVelQ16 ≤ (runShellFrameTick inp).springVelClamped ∧
    (runShellFrameTick inp).springVelClamped ≤ maxVelQ16 := by
  apply clampInt_in_bounds
  decide

theorem teardownDomainIsolated_removes_dead_surfaces
    (ws : ShellWorkspace) (deadDom : Nat) (s : ShellSurface)
    (hmem : s ∈ (teardownDomainIsolated ws deadDom).surfaces) :
    s.domainId ≠ deadDom := by
  simp only [teardownDomainIsolated, List.mem_map, List.mem_filter, bne_iff_ne] at hmem
  rcases hmem with ⟨orig, ⟨_, hne⟩, heq⟩
  subst heq
  exact hne

theorem teardownDomainIsolated_marks_surviving_dirty
    (ws : ShellWorkspace) (deadDom : Nat) (s : ShellSurface)
    (hmem : s ∈ (teardownDomainIsolated ws deadDom).surfaces) :
    s.dirty = true := by
  simp only [teardownDomainIsolated, List.mem_map] at hmem
  rcases hmem with ⟨orig, _, heq⟩
  subst heq
  rfl

theorem teardownDomainIsolated_removes_dead_domains
    (ws : ShellWorkspace) (deadDom : Nat) (d : ShellDomain)
    (hmem : d ∈ (teardownDomainIsolated ws deadDom).domains) :
    d.domainId ≠ deadDom := by
  simp only [teardownDomainIsolated, List.mem_filter, bne_iff_ne] at hmem
  exact hmem.2

theorem teardownDomainIsolated_clears_dead_owner_flags
    (ws : ShellWorkspace) (deadDom : Nat)
    (ht : ws.touchDomainId = deadDom)
    (hv : ws.videoDomainId = deadDom)
    (hf : ws.focusDomainId = deadDom) :
    let ws' := teardownDomainIsolated ws deadDom
    ws'.touchDown = false ∧
    ws'.videoPlaying = false ∧
    ws'.springSettled = true ∧
    ws'.admittedNotifs = 0 := by
  simp [teardownDomainIsolated, ht, hv, hf]

theorem teardownDomainIsolated_preserves_sensors (ws : ShellWorkspace) (deadDom : Nat) :
    (teardownDomainIsolated ws deadDom).sensors = ws.sensors := rfl

theorem popNavStack_preserves_root (stack : List Nat) (h : stack ≠ []) :
    popNavStack stack ≠ [] := by
  cases stack with
  | nil => exact absurd rfl h
  | cons a rest =>
    cases rest with
    | nil => simp [popNavStack]
    | cons b bs => simp [popNavStack]

theorem shouldCommitPredictiveBack_rejects_bad_progress
    (progressPermille : Nat) (velDpPerSec : Int) (h : progressPermille > 1000) :
    shouldCommitPredictiveBack progressPermille velDpPerSec = false := by
  simp [shouldCommitPredictiveBack, h]

theorem shouldCommitPredictiveBack_cancel_veto
    (progressPermille : Nat) (velDpPerSec : Int)
    (hvel : velDpPerSec ≤ backCancelVelThreshold) :
    shouldCommitPredictiveBack progressPermille velDpPerSec = false := by
  unfold shouldCommitPredictiveBack
  split <;> simp_all

theorem shouldCommitPredictiveBack_fling_override
    (progressPermille : Nat) (velDpPerSec : Int)
    (hp : progressPermille ≤ 1000)
    (hvel : velDpPerSec ≥ flingVelThreshold) :
    shouldCommitPredictiveBack progressPermille velDpPerSec = true := by
  have hnot1 : ¬ (progressPermille > 1000) := Nat.not_lt_of_ge hp
  have hnot2 : ¬ (velDpPerSec ≤ backCancelVelThreshold) := by
    unfold backCancelVelThreshold flingVelThreshold at *
    omega
  simp [shouldCommitPredictiveBack, hnot1, hnot2, hvel]

theorem predictiveBack_rejects_bad_progress
    (ws : ShellWorkspace) (targetDom callerCapId progressPermille : Nat) (velDpPerSec : Int)
    (h : progressPermille > 1000) :
    predictiveBackCommitOnDomain ws targetDom callerCapId progressPermille velDpPerSec = ws := by
  simp [predictiveBackCommitOnDomain, shouldCommitPredictiveBack_rejects_bad_progress _ _ h]

theorem predictiveBack_preserves_surfaces
    (ws : ShellWorkspace) (targetDom callerCapId progressPermille : Nat) (velDpPerSec : Int) :
    (predictiveBackCommitOnDomain ws targetDom callerCapId progressPermille velDpPerSec).surfaces =
    ws.surfaces := by
  unfold predictiveBackCommitOnDomain
  split <;> rfl

theorem predictiveBack_preserves_sensors
    (ws : ShellWorkspace) (targetDom callerCapId progressPermille : Nat) (velDpPerSec : Int) :
    (predictiveBackCommitOnDomain ws targetDom callerCapId progressPermille velDpPerSec).sensors =
    ws.sensors := by
  unfold predictiveBackCommitOnDomain
  split <;> rfl

def witnessDomA : ShellDomain := { domainId := 1, frameCapId := 101, navStack := [10, 11, 12] }
def witnessDomB : ShellDomain := { domainId := 2, frameCapId := 202, navStack := [20, 21] }
def witnessSurfA : ShellSurface := { surfaceId := 10, domainId := 1, z := 100, isOpaque := true, fullscreen := false, dirty := true, backingObjId := 1001, strideBytes := 1920 }
def witnessSurfB : ShellSurface := { surfaceId := 20, domainId := 2, z := 200, isOpaque := true, fullscreen := true, dirty := true, backingObjId := 2002, strideBytes := 1920 }
def witnessSurfBClean : ShellSurface := { witnessSurfB with dirty := false }
def witnessCameraSensors : SensorState := { camera := true, mic := false, location := false, rawNetSandbox := false }

def witnessWorkspace : ShellWorkspace := {
  domains := [witnessDomA, witnessDomB]
  surfaces := [witnessSurfA, witnessSurfB]
  sensors := witnessCameraSensors
  hwOverlayActive := true
  prevPrivacy := true
  directScanoutObj := 2002
  screenStride := 1920
  touchDomainId := 1
  videoDomainId := 1
  focusDomainId := 1
  touchDown := true
  springSettled := false
  videoPlaying := false
  deepIdle := false
  admittedNotifs := 2
  tickSeq := 7
}

theorem witness_twoDomain_crash_isolation_and_privacy :
    let crashed := teardownDomainIsolated witnessWorkspace 1
    let inp : ShellFrameInput := {
      workspace := crashed
      sensors := crashed.sensors
      hwOverlayActive := crashed.hwOverlayActive
      touchEvents := 8
      touchDown := crashed.touchDown
      springSettled := crashed.springSettled
      videoPlaying := crashed.videoPlaying
      deepIdle := crashed.deepIdle
      admittedNotifs := crashed.admittedNotifs
      springPosQ16 := 0
      springVelQ16 := 0
    }
    let out := runShellFrameTick inp
    crashed.domains = [witnessDomB] ∧
    crashed.surfaces = [witnessSurfB] ∧
    crashed.touchDown = false ∧
    crashed.springSettled = true ∧
    out.scanoutMode = .hwOverlayWithDirectApp 20 ∧
    out.hudPrivacyVisible = true ∧
    out.hudZ = 1100 ∧
    out.hudOpaque = true ∧
    out.budgetOk = true := by
  decide

theorem witness_no_privacy_directZeroCopy_reachable :
    let ws := { witnessWorkspace with sensors := noSensors, prevPrivacy := false, surfaces := [witnessSurfBClean] }
    let inp : ShellFrameInput := {
      workspace := ws
      sensors := noSensors
      hwOverlayActive := false
      touchEvents := 0
      touchDown := false
      springSettled := true
      videoPlaying := false
      deepIdle := true
      admittedNotifs := 0
      springPosQ16 := 0
      springVelQ16 := 0
    }
    let out := runShellFrameTick inp
    out.scanoutMode = .directZeroCopyApp 20 ∧
    out.hudPrivacyVisible = false ∧
    out.hudZ = 1000 ∧
    out.refreshHz = .hz1 ∧
    out.budgetOk = true := by
  decide

theorem witness_dirty_deepIdle_stays_hz10 :
    selectRefreshHz false true false true 1 = .hz10 := rfl

theorem witness_sensor_spoof_cannot_clear_camera :
    let inp : ShellFrameInput := {
      workspace := { witnessWorkspace with sensors := witnessCameraSensors, surfaces := [witnessSurfB] }
      sensors := noSensors
      hwOverlayActive := true
      touchEvents := 0
      touchDown := false
      springSettled := true
      videoPlaying := false
      deepIdle := false
      admittedNotifs := 0
      springPosQ16 := 0
      springVelQ16 := 0
    }
    (runShellFrameTick inp).nextWorkspace.sensors.camera = true ∧
    (runShellFrameTick inp).hudPrivacyVisible = true ∧
    (runShellFrameTick inp).scanoutMode = .hwOverlayWithDirectApp 20 := by
  decide

theorem witness_preexisting_rogue_z1200_stripped :
    let rogue : ShellSurface := { surfaceId := 99, domainId := 1, z := 1200, isOpaque := true, fullscreen := true, dirty := true, backingObjId := 9999, strideBytes := 1920 }
    let ws := { witnessWorkspace with sensors := noSensors, prevPrivacy := false, surfaces := [rogue] }
    let inp : ShellFrameInput := {
      workspace := ws
      sensors := noSensors
      hwOverlayActive := false
      touchEvents := 0
      touchDown := false
      springSettled := true
      videoPlaying := false
      deepIdle := false
      admittedNotifs := 0
      springPosQ16 := 0
      springVelQ16 := 0
    }
    rogue ∉ (runShellFrameTick inp).nextWorkspace.surfaces ∧
    (runShellFrameTick inp).nextWorkspace.directScanoutObj = 0 := by
  decide

theorem witness_equal_z_tie_rejects_directZeroCopy :
    let s1 : ShellSurface := { witnessSurfB with surfaceId := 20, z := 200 }
    let s2 : ShellSurface := { witnessSurfB with surfaceId := 21, z := 200 }
    findTopDirectCandidate [s1, s2] 1920 = none ∧
    selectScanoutMode [s1, s2] 1920 noSensors false = .blitComposite 2 := by
  decide

theorem witness_higher_z_overlay_rejects_directZeroCopy :
    let bg : ShellSurface := { witnessSurfB with surfaceId := 20, z := 100, fullscreen := true, isOpaque := true }
    let ov : ShellSurface := { witnessSurfA with surfaceId := 21, z := 250, fullscreen := false, isOpaque := false }
    findTopDirectCandidate [bg, ov] 1920 = none ∧
    selectScanoutMode [bg, ov] 1920 noSensors false = .blitComposite 2 := by
  decide

theorem witness_stride_mismatch_rejects_directZeroCopy :
    let bad : ShellSurface := { witnessSurfB with strideBytes := 1024 }
    findTopDirectCandidate [bad] 1920 = none := rfl

theorem witness_hz120_worst_case_exact_budget :
    frameSliceTotalUs 16 32 32 4 false = 8333 ∧
    decide (frameSliceTotalUs 16 32 32 4 false ≤ budget120HzUs) = true := by
  decide

theorem witness_overloaded_tick_throttled :
    let inp : ShellFrameInput := {
      workspace := witnessWorkspace
      sensors := witnessCameraSensors
      hwOverlayActive := true
      touchEvents := 40
      touchDown := true
      springSettled := false
      videoPlaying := false
      deepIdle := false
      admittedNotifs := 4
      springPosQ16 := 0
      springVelQ16 := 0
    }
    (runShellFrameTick inp).budgetOk = false ∧
    (runShellFrameTick inp).throttled = true ∧
    (runShellFrameTick inp).effectiveFrameTimeUs ≤ budget120HzUs := by
  decide

theorem witness_register_system_band_rejected :
    let spoofDiv : ShellSurface := { surfaceId := 98, domainId := 1, z := 300, isOpaque := true, fullscreen := true, dirty := true }
    let spoofHud : ShellSurface := { surfaceId := 99, domainId := 1, z := 1000, isOpaque := true, fullscreen := true, dirty := true }
    registerAppSurface witnessWorkspace spoofDiv = witnessWorkspace ∧
    registerAppSurface witnessWorkspace spoofHud = witnessWorkspace := by
  decide

theorem witness_register_cross_domain_backing_alias_rejected :
    let alias : ShellSurface := { surfaceId := 97, domainId := 1, z := 150, isOpaque := true, fullscreen := false, dirty := true, backingObjId := 2002, strideBytes := 1920 }
    registerAppSurface witnessWorkspace alias = witnessWorkspace := by
  decide

theorem witness_predictiveBack_twoDomain_and_root_floor :
    let committed := predictiveBackCommitOnDomain witnessWorkspace 1 101 400 0
    let wrongCap := predictiveBackCommitOnDomain witnessWorkspace 1 999 400 0
    let vetoed := predictiveBackCommitOnDomain witnessWorkspace 1 101 950 (-250)
    let badProg := predictiveBackCommitOnDomain witnessWorkspace 1 101 1200 0
    let rootWs := { witnessWorkspace with domains := [{ domainId := 1, frameCapId := 101, navStack := [10] }] }
    committed.domains = [{ witnessDomA with navStack := [11, 12] }, witnessDomB] ∧
    wrongCap = witnessWorkspace ∧
    vetoed = witnessWorkspace ∧
    badProg = witnessWorkspace ∧
    (predictiveBackCommitOnDomain rootWs 1 101 500 0).domains = [{ domainId := 1, frameCapId := 101, navStack := [10] }] := by
  decide

theorem witness_predictiveBack_dup_domain_pops_only_first :
    let ws := { witnessWorkspace with domains := [witnessDomA, witnessDomA] }
    (predictiveBackCommitOnDomain ws 1 101 400 0).domains =
      [{ witnessDomA with navStack := [11, 12] }, witnessDomA] := by
  decide

theorem witness_spring_clamp_saturates :
    clampSpringPosQ16 999999999 = maxPosQ16 ∧
    clampSpringPosQ16 (-999999999) = -maxPosQ16 ∧
    clampSpringVelQ16 999999999 = maxVelQ16 ∧
    clampSpringVelQ16 (-999999999) = -maxVelQ16 := by
  decide

def registerCompositorSurface32 (domainId zOrder : BitVec 32) : Bool :=
  if domainId.toNat != 0 && zOrder.toNat >= zSplitDivider then false
  else if domainId.toNat == 0 && zOrder.toNat > zHardwareOverlay then false
  else true

def selectScanoutWithSystemOverlay
    (surfaces : List ShellSurface) (screenStride : Nat)
    (sensors : SensorState) (hwOverlayActive : Bool) : ShellScanoutMode :=
  let hasSystemOverlay := surfaces.any (fun s => s.z ≥ zSplitDivider)
  if hasSystemOverlay then
    .blitComposite (countDirty surfaces)
  else
    selectScanoutMode (sanitizeAppSurfaces surfaces) screenStride sensors hwOverlayActive

def routeTouchHitTestNoCrossDomainTie (surfaces : List ShellSurface) : Option Nat :=
  let rec go (bestId bestZ bestDom : Nat) (found tie : Bool) : List ShellSurface → Option Nat
    | [] => if found && !tie then some bestId else none
    | s :: rest =>
      if !found || s.z > bestZ then
        go s.surfaceId s.z s.domainId true false rest
      else if s.z == bestZ then
        if s.domainId != bestDom then
          go bestId bestZ bestDom true true rest
        else if s.surfaceId ≥ bestId then
          go s.surfaceId bestZ bestDom true tie rest
        else
          go bestId bestZ bestDom true tie rest
      else
        go bestId bestZ bestDom found tie rest
  go 0 0 0 false false surfaces

theorem registerCompositorSurface32_rejects_client_z_ge_300 (dom z : BitVec 32)
    (hclient : dom.toNat ≠ 0) (hz : z.toNat ≥ zSplitDivider) :
    registerCompositorSurface32 dom z = false := by
  unfold registerCompositorSurface32
  simp [hclient, hz]

theorem selectScanoutWithSystemOverlay_blocks_directZeroCopy_on_z_ge_300
    (surfaces : List ShellSurface) (s : ShellSurface) (stride : Nat)
    (sensors : SensorState) (hw : Bool)
    (hmem : s ∈ surfaces) (hz : s.z ≥ zSplitDivider) (sid : Nat) :
    selectScanoutWithSystemOverlay surfaces stride sensors hw ≠ .directZeroCopyApp sid := by
  unfold selectScanoutWithSystemOverlay
  have hany : surfaces.any (fun x => decide (x.z ≥ zSplitDivider)) = true :=
    List.any_eq_true.mpr ⟨s, hmem, decide_eq_true hz⟩
  simp [hany]

theorem witness_shell_trackb_z300_and_cross_domain_tie_rejected :
    registerCompositorSurface32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 300) = false ∧
    registerCompositorSurface32 (BitVec.ofNat 32 1) (BitVec.ofNat 32 1000) = false ∧
    selectScanoutWithSystemOverlay
      [witnessSurfB, { witnessSurfA with z := 300 }] 1920 noSensors false = .blitComposite 2 ∧
    routeTouchHitTestNoCrossDomainTie
      [{ witnessSurfA with z := 200 }, { witnessSurfB with z := 200 }] = none := by
  decide

end BraceSys
