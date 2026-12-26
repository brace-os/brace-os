set_option autoImplicit false

namespace BraceCapstone

def appIdHomeLauncher : Nat := 1
def appIdSystemSettings : Nat := 2
def appIdDialerSms : Nat := 3
def appIdCameraViewer : Nat := 4
def appIdFilesClefViewer : Nat := 5
def appIdLocalApkInstaller : Nat := 6
def maxLauncherSlots : Nat := 32
def viewerAllowedNetCaps : Nat := 0
def installerConfirmDwellMs : Nat := 250
def zSystemHud : Nat := 1000

def magicPdfHeader : Nat := 0x25504446
def magicPngHeader : Nat := 0x89504E47
def magicJpegHeader : Nat := 0xFFD8FF

inductive CoreAppId where
  | homeLauncher
  | systemSettings
  | dialerSms
  | cameraViewer
  | filesClefViewer
  | localApkInstaller
  deriving DecidableEq, Repr

def CoreAppId.toId (a : CoreAppId) : Nat :=
  match a with
  | .homeLauncher => appIdHomeLauncher
  | .systemSettings => appIdSystemSettings
  | .dialerSms => appIdDialerSms
  | .cameraViewer => appIdCameraViewer
  | .filesClefViewer => appIdFilesClefViewer
  | .localApkInstaller => appIdLocalApkInstaller

def decodeCoreAppId (id : Nat) : Option CoreAppId :=
  if id == appIdHomeLauncher then some .homeLauncher
  else if id == appIdSystemSettings then some .systemSettings
  else if id == appIdDialerSms then some .dialerSms
  else if id == appIdCameraViewer then some .cameraViewer
  else if id == appIdFilesClefViewer then some .filesClefViewer
  else if id == appIdLocalApkInstaller then some .localApkInstaller
  else none

def isBuiltInCoreAppId (id : Nat) : Bool :=
  (decodeCoreAppId id).isSome

def defaultCoreAppIds : List Nat :=
  [appIdHomeLauncher, appIdSystemSettings, appIdDialerSms, appIdCameraViewer, appIdFilesClefViewer, appIdLocalApkInstaller]

theorem coreAppIds_pairwise_distinct : defaultCoreAppIds.Nodup := by
  decide

theorem coreAppIds_in_bounds (a : CoreAppId) :
    1 ≤ a.toId ∧ a.toId ≤ 6 := by
  cases a <;> decide

theorem decodeCoreAppId_roundtrip (a : CoreAppId) :
    decodeCoreAppId a.toId = some a := by
  cases a <;> rfl

theorem isBuiltInCoreAppId_iff (id : Nat) :
    isBuiltInCoreAppId id = true ↔
      id = appIdHomeLauncher ∨ id = appIdSystemSettings ∨ id = appIdDialerSms ∨
      id = appIdCameraViewer ∨ id = appIdFilesClefViewer ∨ id = appIdLocalApkInstaller := by
  unfold isBuiltInCoreAppId decodeCoreAppId appIdHomeLauncher appIdSystemSettings
    appIdDialerSms appIdCameraViewer appIdFilesClefViewer appIdLocalApkInstaller
  constructor
  · intro h
    by_cases h1 : id = 1
    · exact Or.inl h1
    by_cases h2 : id = 2
    · exact Or.inr (Or.inl h2)
    by_cases h3 : id = 3
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : id = 4
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h5 : id = 5
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    by_cases h6 : id = 6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
    simp [h1, h2, h3, h4, h5, h6] at h
  · intro h
    rcases h with h1 | h2 | h3 | h4 | h5 | h6
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]
    · simp [h5]
    · simp [h6]

theorem coreAppId_toId_injective (a b : CoreAppId) (h : a.toId = b.toId) : a = b := by
  cases a <;> cases b <;> simp [CoreAppId.toId, appIdHomeLauncher, appIdSystemSettings,
    appIdDialerSms, appIdCameraViewer, appIdFilesClefViewer, appIdLocalApkInstaller] at h ⊢

structure LauncherSlot where
  slotIndex : Nat
  appId : Nat
  isPrivateSpace : Bool
  iconVisible : Bool
  badgeCount : Nat
  labelHash : Nat
  deriving DecidableEq, Repr

inductive LaunchDecision where
  | allow
  | denyPrivateProfileLocked
  | denyIconHidden
  | denySlotOutOfBounds
  | denyUnregisteredApp
  | denyInvalidLabel
  deriving DecidableEq, Repr

def slotVisible (profileLocked : Bool) (s : LauncherSlot) : Bool :=
  s.iconVisible && !(profileLocked && s.isPrivateSpace)

def projectSlot (profileLocked : Bool) (s : LauncherSlot) : Option LauncherSlot :=
  if slotVisible profileLocked s then some s else none

def densifySlotIndices (start : Nat) (slots : List LauncherSlot) : List LauncherSlot :=
  match slots with
  | [] => []
  | s :: rest => { s with slotIndex := start } :: densifySlotIndices (start + 1) rest

def projectLauncher (profileLocked : Bool) (slots : List LauncherSlot) : List LauncherSlot :=
  let vis := slots.filterMap (projectSlot profileLocked)
  if profileLocked then densifySlotIndices 0 vis else vis

def visibleBadgeCount (profileLocked : Bool) (s : LauncherSlot) : Nat :=
  if slotVisible profileLocked s then s.badgeCount else 0

def visibleBadgeTotal (profileLocked : Bool) (slots : List LauncherSlot) : Nat :=
  match slots with
  | [] => 0
  | s :: rest => visibleBadgeCount profileLocked s + visibleBadgeTotal profileLocked rest

def addLauncherSlot
    (registeredAppIds : List Nat)
    (slots : List LauncherSlot)
    (slot : LauncherSlot) : Option (List LauncherSlot) :=
  if slots.length < maxLauncherSlots
      && slot.slotIndex < maxLauncherSlots
      && slot.appId != 0
      && registeredAppIds.contains slot.appId
      && slot.labelHash != 0 then
    if slots.any (fun s => s.slotIndex == slot.slotIndex) then none
    else some (slots ++ [slot])
  else none

def launchFromSlot
    (registeredAppIds : List Nat)
    (profileLocked : Bool)
    (s : LauncherSlot) : LaunchDecision :=
  if s.slotIndex >= maxLauncherSlots then .denySlotOutOfBounds
  else if s.appId == 0 || !registeredAppIds.contains s.appId then .denyUnregisteredApp
  else if s.labelHash == 0 then .denyInvalidLabel
  else if profileLocked && s.isPrivateSpace then .denyPrivateProfileLocked
  else if !s.iconVisible then .denyIconHidden
  else .allow

private theorem densifySlotIndices_preserves_private
    (start : Nat) (slots : List LauncherSlot) (t : LauncherSlot)
    (hm : t ∈ densifySlotIndices start slots) :
    ∃ s ∈ slots, t = { s with slotIndex := t.slotIndex } := by
  induction slots generalizing start with
  | nil => cases hm
  | cons s rest ih =>
    simp only [densifySlotIndices, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · exact ⟨s, List.mem_cons_self, rfl⟩
    · rcases ih (start + 1) hrest with ⟨u, hu, heq⟩
      exact ⟨u, List.mem_cons_of_mem s hu, heq⟩

private theorem densifySlotIndices_indices_eq
    (start : Nat) (slots : List LauncherSlot) :
    (densifySlotIndices start slots).map (fun s => s.slotIndex)
      = List.range' start slots.length := by
  induction slots generalizing start with
  | nil => rfl
  | cons s rest ih =>
    simp [densifySlotIndices, List.range', ih (start + 1)]

theorem projectLauncher_hides_private_when_locked (slots : List LauncherSlot)
    (s : LauncherSlot) (hm : s ∈ projectLauncher true slots) :
    s.isPrivateSpace = false ∧ s.iconVisible = true := by
  unfold projectLauncher at hm
  simp only [↓reduceIte] at hm
  rcases densifySlotIndices_preserves_private 0 _ s hm with ⟨t, ht, heq⟩
  rw [List.mem_filterMap] at ht
  rcases ht with ⟨u, _, hu⟩
  unfold projectSlot slotVisible at hu
  by_cases hv : (u.iconVisible && !(true && u.isPrivateSpace)) = true
  · simp only [hv, ↓reduceIte, Option.some.injEq] at hu
    subst hu
    simp only [Bool.and_eq_true, Bool.true_and, Bool.not_eq_true'] at hv
    rw [heq]
    exact ⟨hv.2, hv.1⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hu
    cases hu

theorem projectLauncher_locked_indices_dense_no_gaps (slots : List LauncherSlot) :
    (projectLauncher true slots).map (fun s => s.slotIndex)
      = List.range (projectLauncher true slots).length := by
  unfold projectLauncher
  simp only [↓reduceIte, densifySlotIndices_indices_eq]
  have hlen : (densifySlotIndices 0 (slots.filterMap (projectSlot true))).length
      = (slots.filterMap (projectSlot true)).length := by
    have hm := densifySlotIndices_indices_eq 0 (slots.filterMap (projectSlot true))
    have := congrArg List.length hm
    simpa using this
  rw [hlen, List.range_eq_range']

theorem visibleBadgeCount_private_locked_zero (s : LauncherSlot) (hp : s.isPrivateSpace = true) :
    visibleBadgeCount true s = 0 := by
  simp [visibleBadgeCount, slotVisible, hp]

theorem addLauncherSlot_rejects_unregistered_app
    (reg : List Nat) (slots : List LauncherSlot) (slot : LauncherSlot)
    (hunreg : reg.contains slot.appId = false) :
    addLauncherSlot reg slots slot = none := by
  unfold addLauncherSlot
  rw [hunreg]
  simp

theorem addLauncherSlot_rejects_zero_label
    (reg : List Nat) (slots : List LauncherSlot) (slot : LauncherSlot)
    (hl : slot.labelHash = 0) :
    addLauncherSlot reg slots slot = none := by
  simp [addLauncherSlot, hl]

theorem launchFromSlot_iff_strict (reg : List Nat) (profileLocked : Bool) (s : LauncherSlot) :
    launchFromSlot reg profileLocked s = .allow ↔
      s.slotIndex < maxLauncherSlots ∧
      s.appId ≠ 0 ∧
      reg.contains s.appId = true ∧
      s.labelHash ≠ 0 ∧
      ¬(profileLocked = true ∧ s.isPrivateSpace = true) ∧
      s.iconVisible = true := by
  unfold launchFromSlot
  constructor
  · intro h
    by_cases hidx : s.slotIndex ≥ maxLauncherSlots
    · simp [hidx] at h
    have hlt : s.slotIndex < maxLauncherSlots := Nat.lt_of_not_ge hidx
    simp only [hidx, ↓reduceIte] at h
    by_cases hzero : s.appId = 0
    · simp [hzero] at h
    by_cases hmem : s.appId ∈ reg
    · have hreg : reg.contains s.appId = true := by simpa using hmem
      simp [hzero, hmem] at h
      by_cases hl : s.labelHash = 0
      · simp [hl] at h
      simp [hl] at h
      by_cases hp : profileLocked = true ∧ s.isPrivateSpace = true
      · simp [hp] at h
      simp [hp] at h
      exact ⟨hlt, hzero, hreg, hl, hp, h⟩
    · simp [hmem] at h
  · rintro ⟨hlt, hne, hreg, hl, hnp, hv⟩
    have hidx : ¬(s.slotIndex ≥ maxLauncherSlots) := Nat.not_le_of_gt hlt
    have hmem : s.appId ∈ reg := by simpa using hreg
    have hp : (profileLocked && s.isPrivateSpace) = false := by
      cases hpl : profileLocked <;> cases hps : s.isPrivateSpace <;> simp_all
    simp [hidx, hne, hmem, hl, hp, hv]

def isSupportedMagic (magic : Nat) : Bool :=
  (magic == magicPdfHeader) || (magic == magicPngHeader) || (magic == magicJpegHeader)

structure PickerFileCap where
  fileId : Nat
  holderAppId : Nat
  readOnly : Bool
  fileCount : Nat
  userGranted : Bool
  revoked : Bool
  deriving DecidableEq, Repr

structure PickerCapRegistry where
  caps : List PickerFileCap
  deriving DecidableEq, Repr

def revokePickerCapInRegistry (reg : PickerCapRegistry) (fileId : Nat) : PickerCapRegistry :=
  { caps := reg.caps.filter (fun c => c.fileId != fileId) }

structure ViewerRequest where
  callerAppId : Nat
  netCaps : Nat
  cap : PickerFileCap
  requestedWrite : Bool
  requestedFileId : Nat
  requestedNetwork : Bool
  magicHeader : Nat
  deriving DecidableEq, Repr

inductive ViewerDecision where
  | allow
  | denyWrongApp
  | denyNetCapNonZero
  | denyNetworkRequested
  | denyZeroFileId
  | denyCapRevokedOrMissing
  | denyWrongHolder
  | denyCapNotGranted
  | denyCapNotReadOnly
  | denyMultiFileCap
  | denyWriteRequested
  | denyFileMismatch
  | denyUnsupportedFormat
  deriving DecidableEq, Repr

def initialViewerNetCaps : Nat := viewerAllowedNetCaps

def authorizeFilesClefViewer (reg : PickerCapRegistry) (req : ViewerRequest) : ViewerDecision :=
  if req.callerAppId != appIdFilesClefViewer then .denyWrongApp
  else if req.netCaps != viewerAllowedNetCaps then .denyNetCapNonZero
  else if req.requestedNetwork then .denyNetworkRequested
  else if req.cap.fileId == 0 || req.requestedFileId == 0 then .denyZeroFileId
  else if req.cap.revoked || !reg.caps.any (fun c => c == req.cap) then .denyCapRevokedOrMissing
  else if req.cap.holderAppId != req.callerAppId then .denyWrongHolder
  else if !req.cap.userGranted then .denyCapNotGranted
  else if !req.cap.readOnly then .denyCapNotReadOnly
  else if req.cap.fileCount != 1 then .denyMultiFileCap
  else if req.requestedWrite then .denyWriteRequested
  else if req.requestedFileId != req.cap.fileId then .denyFileMismatch
  else if !isSupportedMagic req.magicHeader then .denyUnsupportedFormat
  else .allow

theorem authorizeFilesClefViewer_iff_strict (reg : PickerCapRegistry) (req : ViewerRequest) :
    authorizeFilesClefViewer reg req = .allow ↔
      req.callerAppId = appIdFilesClefViewer ∧
      req.netCaps = viewerAllowedNetCaps ∧
      req.requestedNetwork = false ∧
      req.cap.fileId ≠ 0 ∧
      req.requestedFileId ≠ 0 ∧
      req.cap.revoked = false ∧
      reg.caps.any (fun c => c == req.cap) = true ∧
      req.cap.holderAppId = req.callerAppId ∧
      req.cap.userGranted = true ∧
      req.cap.readOnly = true ∧
      req.cap.fileCount = 1 ∧
      req.requestedWrite = false ∧
      req.requestedFileId = req.cap.fileId ∧
      isSupportedMagic req.magicHeader = true := by
  unfold authorizeFilesClefViewer
  constructor
  · intro h
    by_cases hca : req.callerAppId = appIdFilesClefViewer
    · simp only [hca, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hn : req.netCaps = viewerAllowedNetCaps
      · simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        cases hrn : req.requestedNetwork
        · simp only [hrn, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hf0 : (req.cap.fileId == 0 || req.requestedFileId == 0) = true
          · simp [hf0] at h
          · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at h
            have hcf0 : req.cap.fileId ≠ 0 := by intro hz; apply hf0; simp [hz]
            have hrf0 : req.requestedFileId ≠ 0 := by intro hz; apply hf0; simp [hz]
            by_cases hrev : (req.cap.revoked || !reg.caps.any (fun c => c == req.cap)) = true
            · simp [hrev] at h
            · simp only [hrev, Bool.false_eq_true, ↓reduceIte] at h
              have hrevF : req.cap.revoked = false := by
                cases hr : req.cap.revoked <;> simp_all
              have hin : reg.caps.any (fun c => c == req.cap) = true := by
                cases hi : reg.caps.any (fun c => c == req.cap) <;> simp_all
              by_cases hhd : req.cap.holderAppId = appIdFilesClefViewer
              · simp only [hhd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                cases hug : req.cap.userGranted
                · simp [hug] at h
                · simp only [hug, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hro : req.cap.readOnly
                  · simp [hro] at h
                  · simp only [hro, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hfc : req.cap.fileCount = 1
                    · simp only [hfc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                      cases hrw : req.requestedWrite
                      · simp only [hrw, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases hfm : req.requestedFileId = req.cap.fileId
                        · simp only [hfm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                          cases hmg : isSupportedMagic req.magicHeader
                          · simp [hmg] at h
                          · exact ⟨hca, hn, rfl, hcf0, hrf0, hrevF, hin, hhd.trans hca.symm, rfl, rfl, hfc, rfl, hfm, rfl⟩
                        · simp [hfm] at h
                      · simp [hrw] at h
                    · simp [hfc] at h
              · simp [hhd] at h
        · simp [hrn] at h
      · simp [hn] at h
    · simp [hca] at h
  · rintro ⟨hca, hn, hrn, hcf0, _, hrevF, hin, hhd, hug, hro, hfc, hrw, hfm, hmg⟩
    simp [hca, hn, hrn, hcf0, hrevF, hin, hhd, hug, hro, hfc, hrw, hfm, hmg]

theorem viewer_revoked_in_registry_always_denied (reg : PickerCapRegistry) (req : ViewerRequest) :
    authorizeFilesClefViewer (revokePickerCapInRegistry reg req.cap.fileId) req ≠ .allow := by
  intro h
  have hin := (authorizeFilesClefViewer_iff_strict _ req).mp h |>.2.2.2.2.2.2.1
  unfold revokePickerCapInRegistry at hin
  rw [List.any_eq_true] at hin
  rcases hin with ⟨c, hcMem, hcEq⟩
  have hne : c.fileId ≠ req.cap.fileId := bne_iff_ne.mp (List.mem_filter.mp hcMem).2
  have heq : c = req.cap := eq_of_beq hcEq
  subst heq
  exact hne rfl

theorem viewer_wrong_caller_denied (reg : PickerCapRegistry) (req : ViewerRequest)
    (hw : req.callerAppId ≠ appIdFilesClefViewer) :
    authorizeFilesClefViewer reg req = .denyWrongApp := by
  simp [authorizeFilesClefViewer, hw]

theorem viewer_zero_fileid_denied (reg : PickerCapRegistry) (req : ViewerRequest)
    (hz : req.cap.fileId = 0 ∨ req.requestedFileId = 0) :
    authorizeFilesClefViewer reg req ≠ .allow := by
  intro h
  have hs := (authorizeFilesClefViewer_iff_strict reg req).mp h
  cases hz with
  | inl hc => exact hs.2.2.2.1 hc
  | inr hr => exact hs.2.2.2.2.1 hr

structure CameraState where
  foreground : Bool
  cameraLeaseActive : Bool
  hudPrivacyVisible : Bool
  hudZ : Nat
  maxOverlayZ : Nat
  overlayOccludesHud : Bool
  sensorId : Nat
  deriving DecidableEq, Repr

inductive CameraDecision where
  | allow
  | denyNotForeground
  | denyLeaseInactive
  | denyHudHidden
  | denyHudZTooLow
  | denyOverlayOcclusion
  | denyInvalidSensor
  | denyWrongApp
  deriving DecidableEq, Repr

private def authorizeCameraFrame (st : CameraState) : CameraDecision :=
  if !st.foreground then .denyNotForeground
  else if !st.cameraLeaseActive then .denyLeaseInactive
  else if !st.hudPrivacyVisible then .denyHudHidden
  else if st.hudZ < zSystemHud then .denyHudZTooLow
  else if st.maxOverlayZ >= st.hudZ || st.overlayOccludesHud then .denyOverlayOcclusion
  else if st.sensorId == 0 then .denyInvalidSensor
  else .allow

def authorizeCameraAppFrame (appId : Nat) (st : CameraState) : CameraDecision :=
  if appId != appIdCameraViewer then .denyWrongApp
  else authorizeCameraFrame st

def hidePrivacyHud (st : CameraState) : CameraState :=
  { st with hudPrivacyVisible := false, cameraLeaseActive := false }

theorem authorizeCameraAppFrame_iff_strict (appId : Nat) (st : CameraState) :
    authorizeCameraAppFrame appId st = .allow ↔
      appId = appIdCameraViewer ∧
      st.foreground = true ∧
      st.cameraLeaseActive = true ∧
      st.hudPrivacyVisible = true ∧
      st.hudZ ≥ zSystemHud ∧
      st.maxOverlayZ < st.hudZ ∧
      st.overlayOccludesHud = false ∧
      st.sensorId ≠ 0 := by
  unfold authorizeCameraAppFrame authorizeCameraFrame
  constructor
  · intro h
    by_cases ha : appId = appIdCameraViewer
    · simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hf : st.foreground
      · simp [hf] at h
      · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hl : st.cameraLeaseActive
        · simp [hl] at h
        · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hh : st.hudPrivacyVisible
          · simp [hh] at h
          · simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hz : st.hudZ < zSystemHud
            · simp [hz] at h
            · simp only [hz, ↓reduceIte] at h
              by_cases hov : (st.maxOverlayZ >= st.hudZ || st.overlayOccludesHud) = true
              · simp [hov] at h
              · simp only [hov, Bool.false_eq_true, ↓reduceIte] at h
                have hlt : st.maxOverlayZ < st.hudZ := by
                  have : ¬(st.maxOverlayZ ≥ st.hudZ) := by intro hg; apply hov; simp [hg]
                  omega
                have hnoOcc : st.overlayOccludesHud = false := by
                  cases ho : st.overlayOccludesHud <;> simp_all
                by_cases hs : st.sensorId = 0
                · simp [hs] at h
                · exact ⟨ha, rfl, rfl, rfl, Nat.le_of_not_lt hz, hlt, hnoOcc, hs⟩
    · simp [ha] at h
  · rintro ⟨ha, hf, hl, hh, hz, hlt, hnoOcc, hs⟩
    have hnl : ¬(st.hudZ < zSystemHud) := Nat.not_lt_of_ge hz
    have hnOv : ¬(st.maxOverlayZ ≥ st.hudZ) := Nat.not_le_of_gt hlt
    simp [ha, hf, hl, hh, hnl, hnOv, hnoOcc, hs]

theorem hidePrivacyHud_revokes_lease_and_denies (appId : Nat) (st : CameraState) :
    (hidePrivacyHud st).cameraLeaseActive = false
      ∧ authorizeCameraAppFrame appId (hidePrivacyHud st) ≠ .allow := by
  refine ⟨rfl, ?_⟩
  intro h
  have := (authorizeCameraAppFrame_iff_strict appId (hidePrivacyHud st)).mp h |>.2.2.1
  simp [hidePrivacyHud] at this

theorem camera_overlay_above_hud_denied (appId : Nat) (st : CameraState)
    (hov : st.maxOverlayZ ≥ st.hudZ) :
    authorizeCameraAppFrame appId st ≠ .allow := by
  intro h
  have := (authorizeCameraAppFrame_iff_strict appId st).mp h |>.2.2.2.2.2.1
  omega

inductive InstallSource where
  | localStorage
  | usbAdb
  | marketplaceRemote
  | httpRemoteStore
  | unknownRemote
  deriving DecidableEq, Repr

def InstallSource.isLocalOnly (src : InstallSource) : Bool :=
  match src with
  | .localStorage => true
  | .usbAdb => true
  | .marketplaceRemote => false
  | .httpRemoteStore => false
  | .unknownRemote => false

structure InstallRequest where
  callerAppId : Nat
  source : InstallSource
  marketplaceEndpoints : Nat
  dwellMs : Nat
  existingAppInstalled : Bool
  hadData : Bool
  prevSignerHash : Nat
  newSignerHash : Nat
  prevVersionCode : Nat
  newVersionCode : Nat
  cleanDataConsent : Bool
  packageId : Nat
  isPlatformSigned : Bool
  userConfirmed : Bool
  physicalInputVerified : Bool
  deriving DecidableEq, Repr

structure InstalledAppState where
  packageId : Nat
  signerHash : Nat
  versionCode : Nat
  hasData : Bool
  deriving DecidableEq, Repr

inductive InstallDecision where
  | allow
  | denyWrongApp
  | denyRemoteSource
  | denyMarketplaceEndpoint
  | denyInvalidPackageId
  | denyCoreAppOverwrite
  | denyZeroSignerHash
  | denyVersionRollback
  | denyNotConfirmed
  | denyInsufficientDwell
  | denySignerChangeWithoutCleanData
  deriving DecidableEq, Repr

def signerChanged (req : InstallRequest) : Bool :=
  (req.existingAppInstalled || req.hadData) && (req.prevSignerHash != req.newSignerHash)

def authorizeLocalApkInstall (req : InstallRequest) : InstallDecision :=
  if req.callerAppId != appIdLocalApkInstaller then .denyWrongApp
  else if !req.source.isLocalOnly then .denyRemoteSource
  else if req.marketplaceEndpoints != 0 then .denyMarketplaceEndpoint
  else if req.packageId == 0 then .denyInvalidPackageId
  else if isBuiltInCoreAppId req.packageId && !req.isPlatformSigned then .denyCoreAppOverwrite
  else if req.newSignerHash == 0 then .denyZeroSignerHash
  else if (req.existingAppInstalled || req.hadData) && req.newVersionCode < req.prevVersionCode then .denyVersionRollback
  else if !(req.userConfirmed && req.physicalInputVerified) then .denyNotConfirmed
  else if req.dwellMs < installerConfirmDwellMs then .denyInsufficientDwell
  else if signerChanged req && !req.cleanDataConsent then .denySignerChangeWithoutCleanData
  else .allow

def executeLocalApkInstall (req : InstallRequest) : InstallDecision × Option InstalledAppState :=
  let dec := authorizeLocalApkInstall req
  match dec with
  | .allow =>
    let nextData := if signerChanged req then false else req.hadData
    (.allow, some {
      packageId := req.packageId
      signerHash := req.newSignerHash
      versionCode := req.newVersionCode
      hasData := nextData
    })
  | other => (other, none)

theorem authorizeLocalApkInstall_iff_strict (req : InstallRequest) :
    authorizeLocalApkInstall req = .allow ↔
      req.callerAppId = appIdLocalApkInstaller ∧
      req.source.isLocalOnly = true ∧
      req.marketplaceEndpoints = 0 ∧
      req.packageId ≠ 0 ∧
      (isBuiltInCoreAppId req.packageId = true → req.isPlatformSigned = true) ∧
      req.newSignerHash ≠ 0 ∧
      ((req.existingAppInstalled = true ∨ req.hadData = true) → req.newVersionCode ≥ req.prevVersionCode) ∧
      req.userConfirmed = true ∧
      req.physicalInputVerified = true ∧
      req.dwellMs ≥ installerConfirmDwellMs ∧
      (signerChanged req = true → req.cleanDataConsent = true) := by
  unfold authorizeLocalApkInstall
  constructor
  · intro h
    by_cases hca : req.callerAppId = appIdLocalApkInstaller
    · simp only [hca, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      cases hsrc : req.source.isLocalOnly
      · simp [hsrc] at h
      · simp only [hsrc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hmkt : req.marketplaceEndpoints = 0
        · simp only [hmkt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hpid : req.packageId = 0
          · simp [hpid] at h
          · simp only [hpid, beq_iff_eq, ↓reduceIte] at h
            by_cases hcore : (isBuiltInCoreAppId req.packageId && !req.isPlatformSigned) = true
            · simp [hcore] at h
            · simp only [hcore, Bool.false_eq_true, ↓reduceIte] at h
              have hcoreImp : isBuiltInCoreAppId req.packageId = true → req.isPlatformSigned = true := by
                intro hc
                cases hps : req.isPlatformSigned with
                | true => rfl
                | false => exact False.elim (hcore (by simp [hc, hps]))
              by_cases hsig : req.newSignerHash = 0
              · simp [hsig] at h
              · simp only [hsig, ↓reduceIte] at h
                by_cases hrb : ((req.existingAppInstalled || req.hadData) && decide (req.newVersionCode < req.prevVersionCode)) = true
                · simp [hrb] at h
                · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at h
                  have hverImp : (req.existingAppInstalled = true ∨ req.hadData = true) → req.newVersionCode ≥ req.prevVersionCode := by
                    intro hex
                    by_cases hlt : req.newVersionCode < req.prevVersionCode
                    · have htrue : ((req.existingAppInstalled || req.hadData) && decide (req.newVersionCode < req.prevVersionCode)) = true := by
                        cases hex with
                        | inl e => simp [e, hlt]
                        | inr d => simp [d, hlt]
                      exact False.elim (hrb htrue)
                    · omega
                  by_cases huc : (req.userConfirmed && req.physicalInputVerified) = false
                  · simp [huc] at h
                  · have hucT : req.userConfirmed = true ∧ req.physicalInputVerified = true := by
                      cases h1 : req.userConfirmed <;> cases h2 : req.physicalInputVerified <;> simp_all
                    simp only [hucT.1, hucT.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases hdw : req.dwellMs < installerConfirmDwellMs
                    · simp [hdw] at h
                    · simp only [hdw, ↓reduceIte] at h
                      refine ⟨hca, rfl, hmkt, hpid, hcoreImp, hsig, hverImp, hucT.1, hucT.2, Nat.le_of_not_lt hdw, ?_⟩
                      intro hsc
                      cases hcd : req.cleanDataConsent
                      · simp [hsc, hcd] at h
                      · rfl
        · simp [hmkt] at h
    · simp [hca] at h
  · rintro ⟨hca, hsrc, hmkt, hpid, hcore, hsig, hver, huc, hpv, hdw, hcd⟩
    have hcoreF : (isBuiltInCoreAppId req.packageId && !req.isPlatformSigned) = false := by
      cases hc : isBuiltInCoreAppId req.packageId with
      | false => simp
      | true => simp [hcore hc]
    have hrbF : ((req.existingAppInstalled || req.hadData) && decide (req.newVersionCode < req.prevVersionCode)) = false := by
      cases he : req.existingAppInstalled <;> cases hd : req.hadData
      · simp
      · have := hver (Or.inr hd); simp [show ¬(req.newVersionCode < req.prevVersionCode) by omega]
      · have := hver (Or.inl he); simp [show ¬(req.newVersionCode < req.prevVersionCode) by omega]
      · have := hver (Or.inl he); simp [show ¬(req.newVersionCode < req.prevVersionCode) by omega]
    have hnl : ¬(req.dwellMs < installerConfirmDwellMs) := Nat.not_lt_of_ge hdw
    cases hsc : signerChanged req
    · simp [hca, hsrc, hmkt, hpid, hcoreF, hsig, hrbF, huc, hpv, hnl]
    · simp [hca, hsrc, hmkt, hsig, hpid, hcoreF, hrbF, huc, hpv, hnl, hcd hsc]

theorem executeLocalApkInstall_wipes_data_on_signer_change_even_if_existing_false
    (req : InstallRequest) (installed : InstalledAppState)
    (hres : executeLocalApkInstall req = (.allow, some installed))
    (hdata : req.hadData = true)
    (hdiff : req.prevSignerHash ≠ req.newSignerHash) :
    installed.hasData = false := by
  unfold executeLocalApkInstall at hres
  have hsc : signerChanged req = true := by
    simp [signerChanged, hdata, hdiff]
  simp only [hsc, ↓reduceIte] at hres
  cases hdec : authorizeLocalApkInstall req with
  | allow =>
    simp [hdec] at hres
    subst hres
    rfl
  | denyWrongApp => simp [hdec] at hres
  | denyRemoteSource => simp [hdec] at hres
  | denyMarketplaceEndpoint => simp [hdec] at hres
  | denyInvalidPackageId => simp [hdec] at hres
  | denyCoreAppOverwrite => simp [hdec] at hres
  | denyZeroSignerHash => simp [hdec] at hres
  | denyVersionRollback => simp [hdec] at hres
  | denyNotConfirmed => simp [hdec] at hres
  | denyInsufficientDwell => simp [hdec] at hres
  | denySignerChangeWithoutCleanData => simp [hdec] at hres

theorem installer_blocks_unsigned_core_app_overwrite (req : InstallRequest)
    (hcore : isBuiltInCoreAppId req.packageId = true)
    (huns : req.isPlatformSigned = false) :
    authorizeLocalApkInstall req ≠ .allow := by
  intro h
  have := (authorizeLocalApkInstall_iff_strict req).mp h |>.2.2.2.2.1 hcore
  simp [huns] at this

inductive PolicyDecision where
  | allow
  | denyWrongApp
  | denyPrivateLocked
  | denyUnconfirmed
  | denyRemoteStoreForbidden
  | denyInvalidRecipient
  deriving DecidableEq, Repr

inductive SettingTarget where
  | general
  | a11yGrant
  | webviewJitPolicy
  | remoteStoreToggle
  deriving DecidableEq, Repr

def isSensitiveSettingTarget : SettingTarget → Bool
  | .general => false
  | .a11yGrant => true
  | .webviewJitPolicy => true
  | .remoteStoreToggle => true

def authorizeDialerSmsRead
    (callerAppId : Nat)
    (profileLocked : Bool)
    (targetIsPrivate : Bool) : PolicyDecision :=
  if callerAppId != appIdDialerSms then .denyWrongApp
  else if profileLocked && targetIsPrivate then .denyPrivateLocked
  else .allow

def authorizeDialerSmsSend
    (callerAppId : Nat)
    (profileLocked : Bool)
    (targetIsPrivate : Bool)
    (recipientId : Nat)
    (userConfirmed : Bool)
    (physicalInputVerified : Bool)
    (dwellMs : Nat) : PolicyDecision :=
  if callerAppId != appIdDialerSms then .denyWrongApp
  else if profileLocked && targetIsPrivate then .denyPrivateLocked
  else if recipientId == 0 then .denyInvalidRecipient
  else if !(userConfirmed && physicalInputVerified && dwellMs >= installerConfirmDwellMs) then .denyUnconfirmed
  else .allow

def authorizeSystemSettingsToggle
    (callerAppId : Nat)
    (profileLocked : Bool)
    (targetIsPrivate : Bool)
    (target : SettingTarget)
    (securitySensitive : Bool)
    (userConfirmed : Bool)
    (physicalInputVerified : Bool)
    (dwellMs : Nat) : PolicyDecision :=
  if callerAppId != appIdSystemSettings then .denyWrongApp
  else if target == .remoteStoreToggle then .denyRemoteStoreForbidden
  else if profileLocked && targetIsPrivate then .denyPrivateLocked
  else if (securitySensitive || isSensitiveSettingTarget target)
      && !(userConfirmed && physicalInputVerified && dwellMs >= installerConfirmDwellMs) then
    .denyUnconfirmed
  else .allow

theorem authorizeDialerSmsRead_iff_strict
    (callerAppId : Nat) (profileLocked targetIsPrivate : Bool) :
    authorizeDialerSmsRead callerAppId profileLocked targetIsPrivate = .allow ↔
      callerAppId = appIdDialerSms ∧ ¬(profileLocked = true ∧ targetIsPrivate = true) := by
  unfold authorizeDialerSmsRead
  by_cases ha : callerAppId = appIdDialerSms
  · cases profileLocked <;> cases targetIsPrivate <;> simp [ha]
  · simp [ha]

theorem authorizeDialerSmsSend_iff_strict
    (callerAppId : Nat) (profileLocked targetIsPrivate : Bool)
    (recipientId : Nat) (userConfirmed physicalInputVerified : Bool) (dwellMs : Nat) :
    authorizeDialerSmsSend callerAppId profileLocked targetIsPrivate recipientId
        userConfirmed physicalInputVerified dwellMs = .allow ↔
      callerAppId = appIdDialerSms ∧
      ¬(profileLocked = true ∧ targetIsPrivate = true) ∧
      recipientId ≠ 0 ∧
      userConfirmed = true ∧
      physicalInputVerified = true ∧
      dwellMs ≥ installerConfirmDwellMs := by
  unfold authorizeDialerSmsSend
  by_cases ha : callerAppId = appIdDialerSms
  · cases profileLocked <;> cases targetIsPrivate <;>
    by_cases hr : recipientId = 0 <;>
    cases userConfirmed <;> cases physicalInputVerified <;>
    by_cases hd : dwellMs ≥ installerConfirmDwellMs <;>
    simp [ha, hr, hd]
  · simp [ha]

theorem authorizeSystemSettingsToggle_never_allows_remote_store
    (callerAppId : Nat) (profileLocked targetIsPrivate securitySensitive : Bool)
    (userConfirmed physicalInputVerified : Bool) (dwellMs : Nat) :
    authorizeSystemSettingsToggle callerAppId profileLocked targetIsPrivate
      .remoteStoreToggle securitySensitive userConfirmed physicalInputVerified dwellMs ≠ .allow := by
  unfold authorizeSystemSettingsToggle
  by_cases ha : callerAppId = appIdSystemSettings <;> simp [ha]

theorem authorizeSystemSettingsToggle_iff_strict
    (callerAppId : Nat) (profileLocked targetIsPrivate : Bool)
    (target : SettingTarget) (securitySensitive userConfirmed physicalInputVerified : Bool)
    (dwellMs : Nat) :
    authorizeSystemSettingsToggle callerAppId profileLocked targetIsPrivate target
        securitySensitive userConfirmed physicalInputVerified dwellMs = .allow ↔
      callerAppId = appIdSystemSettings ∧
      target ≠ .remoteStoreToggle ∧
      ¬(profileLocked = true ∧ targetIsPrivate = true) ∧
      ((securitySensitive = true ∨ isSensitiveSettingTarget target = true) →
        userConfirmed = true ∧ physicalInputVerified = true ∧ dwellMs ≥ installerConfirmDwellMs) := by
  unfold authorizeSystemSettingsToggle
  by_cases ha : callerAppId = appIdSystemSettings
  · cases target <;> cases profileLocked <;> cases targetIsPrivate <;>
    cases securitySensitive <;> cases userConfirmed <;> cases physicalInputVerified <;>
    by_cases hd : dwellMs ≥ installerConfirmDwellMs <;>
    simp [ha, hd, isSensitiveSettingTarget]
  · simp [ha]

def samplePrivateSlot : LauncherSlot :=
  { slotIndex := 3, appId := 101, isPrivateSpace := true, iconVisible := true, badgeCount := 7, labelHash := 9001 }

def samplePersonalSlot : LauncherSlot :=
  { slotIndex := 0, appId := appIdDialerSms, isPrivateSpace := false, iconVisible := true, badgeCount := 2, labelHash := 1001 }

def sampleHiddenSlot : LauncherSlot :=
  { slotIndex := 1, appId := appIdSystemSettings, isPrivateSpace := false, iconVisible := false, badgeCount := 4, labelHash := 1002 }

def sampleLauncher : List LauncherSlot :=
  [samplePrivateSlot, samplePersonalSlot, sampleHiddenSlot]

def validPickerCap : PickerFileCap :=
  { fileId := 42, holderAppId := appIdFilesClefViewer, readOnly := true,
    fileCount := 1, userGranted := true, revoked := false }

def validPickerReg : PickerCapRegistry := { caps := [validPickerCap] }

def validViewerReq : ViewerRequest :=
  { callerAppId := appIdFilesClefViewer, netCaps := viewerAllowedNetCaps, cap := validPickerCap,
    requestedWrite := false, requestedFileId := 42, requestedNetwork := false, magicHeader := magicPdfHeader }

def validCameraState : CameraState :=
  { foreground := true, cameraLeaseActive := true, hudPrivacyVisible := true,
    hudZ := zSystemHud, maxOverlayZ := 500, overlayOccludesHud := false, sensorId := 1 }

def validLocalInstallReq : InstallRequest :=
  { callerAppId := appIdLocalApkInstaller, source := .localStorage, marketplaceEndpoints := 0,
    dwellMs := installerConfirmDwellMs, existingAppInstalled := true, hadData := true,
    prevSignerHash := 777, newSignerHash := 777, prevVersionCode := 10, newVersionCode := 11,
    cleanDataConsent := false, packageId := 50, isPlatformSigned := false,
    userConfirmed := true, physicalInputVerified := true }

theorem witness_launcher_densifies_without_private_gap :
    (projectLauncher true sampleLauncher).map (fun s => s.slotIndex) = [0] := by
  decide

theorem witness_viewer_valid_and_zero_fileid_denied :
    authorizeFilesClefViewer validPickerReg validViewerReq = .allow ∧
    authorizeFilesClefViewer validPickerReg { validViewerReq with requestedFileId := 0 } = .denyZeroFileId := by
  decide

theorem witness_camera_z1000_pass_and_overlay_denied :
    authorizeCameraAppFrame appIdCameraViewer validCameraState = .allow ∧
    authorizeCameraAppFrame appIdCameraViewer { validCameraState with maxOverlayZ := 1001 } = .denyOverlayOcclusion := by
  decide

theorem witness_installer_hijack_and_core_overwrite_denied :
    authorizeLocalApkInstall { validLocalInstallReq with existingAppInstalled := false, newSignerHash := 888, cleanDataConsent := false }
      = .denySignerChangeWithoutCleanData ∧
    authorizeLocalApkInstall { validLocalInstallReq with packageId := appIdSystemSettings, isPlatformSigned := false }
      = .denyCoreAppOverwrite := by
  decide

theorem witness_settings_remote_store_always_denied :
    authorizeSystemSettingsToggle appIdSystemSettings false false .remoteStoreToggle false true true 500
      = .denyRemoteStoreForbidden := by
  decide

inductive DialerLockState where
  | bfu
  | unlocked
  | screenLocked
  | emergencyWiped
  deriving DecidableEq

structure DialerSmsState32 where
  lockState : DialerLockState
  activeCall : Bool
  activeCallIsEmergency : Bool
  activeTargetCode : BitVec 32
  deriving DecidableEq

def isEmergencyDialCode32 (code : BitVec 32) : Bool :=
  code == BitVec.ofNat 32 112 || code == BitVec.ofNat 32 911 || code == BitVec.ofNat 32 999

def dialerPlaceCallVerified32
    (st : DialerSmsState32) (callerAppId targetCode : BitVec 32) : Option (Bool × DialerSmsState32) :=
  if callerAppId != BitVec.ofNat 32 appIdDialerSms then
    none
  else if targetCode == BitVec.ofNat 32 0 then
    none
  else
    let emergency := isEmergencyDialCode32 targetCode
    if !emergency && st.lockState != .unlocked then
      none
    else if st.activeCall && (st.activeCallIsEmergency || !emergency) then
      none
    else
      some (emergency, { st with activeCall := true, activeCallIsEmergency := emergency, activeTargetCode := targetCode })

def dialerSendSmsVerified32
    (st : DialerSmsState32) (callerAppId targetCode : BitVec 32)
    (payloadLen : Nat) (userConfirmed physicalConfirm : Bool) (dwellMs : Nat) : Bool :=
  callerAppId == BitVec.ofNat 32 appIdDialerSms &&
    st.lockState == .unlocked &&
    targetCode != BitVec.ofNat 32 0 &&
    payloadLen > 0 && payloadLen ≤ 160 &&
    userConfirmed && physicalConfirm && dwellMs ≥ installerConfirmDwellMs

def isSupportedViewerMagic32 (magic : BitVec 32) : Bool :=
  magic == BitVec.ofNat 32 0x25504446 ||
    magic == BitVec.ofNat 32 0x89504E47 ||
    (magic &&& BitVec.ofNat 32 0xFFFFFF00) == BitVec.ofNat 32 0xFFD8FF00

theorem dialerPlaceCallVerified32_rejects_normal_when_wiped_or_locked
    (st : DialerSmsState32) (callerAppId targetCode : BitVec 32)
    (hLocked : st.lockState ≠ .unlocked)
    (hNotEmerg : isEmergencyDialCode32 targetCode = false) :
    dialerPlaceCallVerified32 st callerAppId targetCode = none := by
  unfold dialerPlaceCallVerified32
  by_cases hApp : (callerAppId != BitVec.ofNat 32 appIdDialerSms) = true
  · simp [hApp]
  · by_cases hZero : (targetCode == BitVec.ofNat 32 0) = true
    · simp [hApp, hZero]
    · simp [hApp, hZero, hNotEmerg, hLocked]

theorem dialerPlaceCallVerified32_protects_active_emergency_call
    (st : DialerSmsState32) (callerAppId targetCode : BitVec 32)
    (hAct : st.activeCall = true) (hEmerg : st.activeCallIsEmergency = true) :
    dialerPlaceCallVerified32 st callerAppId targetCode = none := by
  unfold dialerPlaceCallVerified32
  by_cases hApp : (callerAppId != BitVec.ofNat 32 appIdDialerSms) = true
  · simp [hApp]
  · by_cases hZero : (targetCode == BitVec.ofNat 32 0) = true
    · simp [hApp, hZero]
    · by_cases hLock : ((!isEmergencyDialCode32 targetCode) && st.lockState != .unlocked) = true
      · simp [hApp, hZero, hLock]
      · simp [hApp, hZero, hLock, hAct, hEmerg]

theorem trackB_core_apps_exploit_rejections :
    let wipedDialer : DialerSmsState32 :=
      { lockState := .emergencyWiped, activeCall := false, activeCallIsEmergency := false, activeTargetCode := BitVec.ofNat 32 0 }
    dialerPlaceCallVerified32 wipedDialer (BitVec.ofNat 32 appIdDialerSms) (BitVec.ofNat 32 5550100) = none ∧
      (dialerPlaceCallVerified32 wipedDialer (BitVec.ofNat 32 appIdDialerSms) (BitVec.ofNat 32 112)).isSome = true ∧
      dialerSendSmsVerified32 wipedDialer (BitVec.ofNat 32 appIdDialerSms) (BitVec.ofNat 32 112) 10 true true 300 = false ∧
      isSupportedViewerMagic32 (BitVec.ofNat 32 0x7F454C46) = false ∧
      isSupportedViewerMagic32 (BitVec.ofNat 32 0xFFD8FFE0) = true ∧
      authorizeLocalApkInstall { validLocalInstallReq with existingAppInstalled := true, newVersionCode := 1, prevVersionCode := 5, newSignerHash := 999, cleanDataConsent := true } = .denyVersionRollback := by
  decide

end BraceCapstone
