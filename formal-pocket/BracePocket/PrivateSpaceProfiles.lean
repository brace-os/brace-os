set_option autoImplicit false

namespace BracePocket

def profileOwnerPersonal : Nat := 0
def profileWorkManaged : Nat := 1
def profilePrivateSpace : Nat := 2
def maxProfiles : Nat := 4
def profileStateStoppedLocked : Nat := 0
def profileStateRunningUnlocked : Nat := 1

inductive ProfileKind where
  | ownerPersonal
  | workManaged
  | privateSpace
  deriving DecidableEq, Repr

def ProfileKind.toCode (k : ProfileKind) : Nat :=
  match k with
  | .ownerPersonal => profileOwnerPersonal
  | .workManaged => profileWorkManaged
  | .privateSpace => profilePrivateSpace

def decodeProfileKind (code : Nat) : Option ProfileKind :=
  if code == profileOwnerPersonal then some .ownerPersonal
  else if code == profileWorkManaged then some .workManaged
  else if code == profilePrivateSpace then some .privateSpace
  else none

inductive ProfileRunState where
  | stoppedLocked
  | runningUnlocked
  deriving DecidableEq, Repr

def ProfileRunState.toCode (st : ProfileRunState) : Nat :=
  match st with
  | .stoppedLocked => profileStateStoppedLocked
  | .runningUnlocked => profileStateRunningUnlocked

def decodeProfileRunState (code : Nat) : Option ProfileRunState :=
  if code == profileStateStoppedLocked then some .stoppedLocked
  else if code == profileStateRunningUnlocked then some .runningUnlocked
  else none

inductive CallerRole where
  | app
  | keyManager
  deriving DecidableEq, Repr

inductive LockBarrierOp where
  | zeroizeRootKey
  | freezeApps
  | hideNotifications
  | dsbIsh
  deriving DecidableEq, Repr

def lockBarrierSequence : List LockBarrierOp :=
  [.zeroizeRootKey, .freezeApps, .hideNotifications, .dsbIsh]

structure ProfileEntry where
  profileId : Nat
  kind : ProfileKind
  runState : ProfileRunState
  fbeKeySlot : Nat
  expectedAuthToken : Nat
  fbeRootKeyWord : Nat
  vfsNamespaceId : Nat
  mvccDbId : Nat
  clipboardId : Nat
  binderTableId : Nat
  appsFrozen : Bool
  notificationsVisible : Bool
  dsbIshIssued : Bool
  barrierCount : Nat
  deriving DecidableEq, Repr

def profileEntryValid (p : ProfileEntry) : Prop :=
  p.profileId < maxProfiles ∧
  p.expectedAuthToken ≠ 0 ∧
  (p.kind = .ownerPersonal → p.profileId = profileOwnerPersonal) ∧
  (p.runState = .stoppedLocked →
    p.fbeRootKeyWord = 0 ∧ p.appsFrozen = true ∧ p.notificationsVisible = false) ∧
  (p.runState = .runningUnlocked →
    p.fbeRootKeyWord ≠ 0 ∧ p.appsFrozen = false ∧ p.notificationsVisible = true)

def profileEntryValidBool (p : ProfileEntry) : Bool :=
  (p.profileId < maxProfiles) &&
  (p.expectedAuthToken != 0) &&
  (match p.kind with
   | .ownerPersonal => p.profileId == profileOwnerPersonal
   | _ => true) &&
  (match p.runState with
   | .stoppedLocked => (p.fbeRootKeyWord == 0) && p.appsFrozen && !p.notificationsVisible
   | .runningUnlocked => (p.fbeRootKeyWord != 0) && !p.appsFrozen && p.notificationsVisible)

def resourcesDisjoint (a b : ProfileEntry) : Prop :=
  a.profileId ≠ b.profileId ∧
  a.fbeKeySlot ≠ b.fbeKeySlot ∧
  a.vfsNamespaceId ≠ b.vfsNamespaceId ∧
  a.mvccDbId ≠ b.mvccDbId ∧
  a.clipboardId ≠ b.clipboardId ∧
  a.binderTableId ≠ b.binderTableId ∧
  (a.runState = .runningUnlocked →
    b.runState = .runningUnlocked →
    a.fbeRootKeyWord ≠ b.fbeRootKeyWord)

def resourcesDisjointBool (a b : ProfileEntry) : Bool :=
  (a.profileId != b.profileId) &&
  (a.fbeKeySlot != b.fbeKeySlot) &&
  (a.vfsNamespaceId != b.vfsNamespaceId) &&
  (a.mvccDbId != b.mvccDbId) &&
  (a.clipboardId != b.clipboardId) &&
  (a.binderTableId != b.binderTableId) &&
  (match a.runState, b.runState with
   | .runningUnlocked, .runningUnlocked => a.fbeRootKeyWord != b.fbeRootKeyWord
   | _, _ => true)

def pairwiseDisjointResources (sys : List ProfileEntry) : Prop :=
  List.Pairwise resourcesDisjoint sys

def ownerUnique (sys : List ProfileEntry) : Prop :=
  ∀ p1 p2, p1 ∈ sys → p2 ∈ sys →
    p1.kind = .ownerPersonal → p2.kind = .ownerPersonal →
    p1.profileId = p2.profileId

def systemWellFormed (sys : List ProfileEntry) : Prop :=
  sys.length ≤ maxProfiles ∧
  (∀ p, p ∈ sys → profileEntryValid p) ∧
  pairwiseDisjointResources sys ∧
  ownerUnique sys

def isAlreadyLockedClean (p : ProfileEntry) : Bool :=
  (p.runState == .stoppedLocked) &&
  (p.fbeRootKeyWord == 0) &&
  p.appsFrozen &&
  !p.notificationsVisible &&
  p.dsbIshIssued

def lockEntry (p : ProfileEntry) : ProfileEntry :=
  if isAlreadyLockedClean p then
    p
  else
    { p with
      runState := .stoppedLocked
      fbeRootKeyWord := 0
      appsFrozen := true
      notificationsVisible := false
      dsbIshIssued := true
      barrierCount := p.barrierCount + 1 }

def lockProfile (sys : List ProfileEntry) (targetId : Nat) : List ProfileEntry :=
  sys.map (fun p => if p.profileId == targetId then lockEntry p else p)

def findProfile (sys : List ProfileEntry) (pid : Nat) : Option ProfileEntry :=
  sys.find? (fun p => p.profileId == pid)

def lockProfileChecked (sys : List ProfileEntry) (targetId : Nat) : Option (List ProfileEntry) :=
  match findProfile sys targetId with
  | none => none
  | some _ => some (lockProfile sys targetId)

def lockPrivateSpace (sys : List ProfileEntry) : List ProfileEntry :=
  sys.map (fun p => if p.kind == .privateSpace then lockEntry p else p)

def keyWordAvailable (sys : List ProfileEntry) (targetId : Nat) (keyWord : Nat) : Bool :=
  sys.all (fun p =>
    if p.profileId == targetId then true
    else match p.runState with
      | .runningUnlocked => p.fbeRootKeyWord != keyWord
      | .stoppedLocked => true)

def unlockEntry (p : ProfileEntry) (keyWord : Nat) : ProfileEntry :=
  { p with
    runState := .runningUnlocked
    fbeRootKeyWord := keyWord
    appsFrozen := false
    notificationsVisible := true
    dsbIshIssued := false }

def unlockProfile (sys : List ProfileEntry) (targetId authToken keyWord : Nat) : Option (List ProfileEntry) :=
  match findProfile sys targetId with
  | none => none
  | some p =>
    if p.runState != .stoppedLocked then none
    else if authToken == 0 || authToken != p.expectedAuthToken then none
    else if keyWord == 0 || !keyWordAvailable sys targetId keyWord then none
    else some (sys.map (fun q => if q.profileId == targetId then unlockEntry q keyWord else q))

def addProfile (sys : List ProfileEntry) (entry : ProfileEntry) : Option (List ProfileEntry) :=
  if sys.length < maxProfiles &&
     profileEntryValidBool entry &&
     sys.all (fun p => resourcesDisjointBool p entry) then
    some (sys ++ [entry])
  else
    none

def canDeliverNotification (sys : List ProfileEntry) (pid : Nat) : Bool :=
  match findProfile sys pid with
  | none => false
  | some p => (p.runState == .runningUnlocked) && p.notificationsVisible

def canScheduleApp (sys : List ProfileEntry) (pid : Nat) : Bool :=
  match findProfile sys pid with
  | none => false
  | some p => (p.runState == .runningUnlocked) && !p.appsFrozen

inductive ResourceRef where
  | vfs (namespaceId : Nat)
  | mvccDb (dbId : Nat)
  | clipboard (clipboardId : Nat)
  | binder (tableId : Nat)
  | fbeKey (slotId : Nat)
  deriving DecidableEq, Repr

def resourceBelongsTo (p : ProfileEntry) (r : ResourceRef) : Bool :=
  match r with
  | .vfs id => p.vfsNamespaceId == id
  | .mvccDb id => p.mvccDbId == id
  | .clipboard id => p.clipboardId == id
  | .binder id => p.binderTableId == id
  | .fbeKey id => p.fbeKeySlot == id

inductive AccessChannel where
  | vfs
  | mvccDb
  | clipboard
  | binder
  | shareSheet
  deriving DecidableEq, Repr

structure AccessRequest where
  srcProfileId : Nat
  dstProfileId : Nat
  channel : AccessChannel
  userConfirmed : Bool
  readOnly : Bool
  fileCount : Nat
  sharedResource : Option ResourceRef
  deriving DecidableEq, Repr

inductive AccessDecision where
  | allowSameProfile
  | allowShareSheetTransfer
  | allowKeyManagerAccess
  | denyProfileNotFound
  | denySourceLocked
  | denyDestUnavailable
  | denyCrossProfileChannel
  | denyUnconfirmedShare
  | denyWritableShare
  | denyNonSingleFileShare
  | denyUnboundShareResource
  | denyResourceMismatch
  | denyPrivilegedKeyAccess
  deriving DecidableEq, Repr

def isAllowed (d : AccessDecision) : Bool :=
  match d with
  | .allowSameProfile => true
  | .allowShareSheetTransfer => true
  | .allowKeyManagerAccess => true
  | _ => false

def authorizeAccess (sys : List ProfileEntry) (req : AccessRequest) : AccessDecision :=
  if req.srcProfileId == req.dstProfileId then
    match findProfile sys req.srcProfileId with
    | none => .denyProfileNotFound
    | some src =>
      if src.runState != .runningUnlocked then .denySourceLocked
      else .allowSameProfile
  else
    match req.channel with
    | .vfs => .denyCrossProfileChannel
    | .mvccDb => .denyCrossProfileChannel
    | .clipboard => .denyCrossProfileChannel
    | .binder => .denyCrossProfileChannel
    | .shareSheet =>
      match findProfile sys req.srcProfileId with
      | none => .denyProfileNotFound
      | some src =>
        if src.runState != .runningUnlocked then .denySourceLocked
        else if !req.userConfirmed then .denyUnconfirmedShare
        else if !req.readOnly then .denyWritableShare
        else if req.fileCount != 1 then .denyNonSingleFileShare
        else
          match req.sharedResource with
          | none => .denyUnboundShareResource
          | some r =>
            if !resourceBelongsTo src r then .denyResourceMismatch
            else
              match findProfile sys req.dstProfileId with
              | none => .denyDestUnavailable
              | some dst =>
                if dst.runState != .runningUnlocked then .denyDestUnavailable
                else .allowShareSheetTransfer

def authorizeBoundResource
    (sys : List ProfileEntry)
    (callerId : Nat)
    (role : CallerRole)
    (r : ResourceRef) : AccessDecision :=
  match findProfile sys callerId with
  | none => .denyProfileNotFound
  | some p =>
    if p.runState != .runningUnlocked then .denySourceLocked
    else
      match r, role with
      | .fbeKey _, .app => .denyPrivilegedKeyAccess
      | .fbeKey _, .keyManager =>
        if resourceBelongsTo p r then .allowKeyManagerAccess else .denyResourceMismatch
      | _, _ =>
        if resourceBelongsTo p r then .allowSameProfile else .denyResourceMismatch

def personalProfile : ProfileEntry :=
  { profileId := profileOwnerPersonal
    kind := .ownerPersonal
    runState := .runningUnlocked
    fbeKeySlot := 10
    expectedAuthToken := 0x11111111
    fbeRootKeyWord := 0xA11CE001
    vfsNamespaceId := 100
    mvccDbId := 200
    clipboardId := 300
    binderTableId := 400
    appsFrozen := false
    notificationsVisible := true
    dsbIshIssued := false
    barrierCount := 0 }

def workProfile : ProfileEntry :=
  { profileId := profileWorkManaged
    kind := .workManaged
    runState := .runningUnlocked
    fbeKeySlot := 11
    expectedAuthToken := 0x22222222
    fbeRootKeyWord := 0xB0B00002
    vfsNamespaceId := 101
    mvccDbId := 201
    clipboardId := 301
    binderTableId := 401
    appsFrozen := false
    notificationsVisible := true
    dsbIshIssued := false
    barrierCount := 0 }

def privateProfile : ProfileEntry :=
  { profileId := profilePrivateSpace
    kind := .privateSpace
    runState := .runningUnlocked
    fbeKeySlot := 12
    expectedAuthToken := 0x33333333
    fbeRootKeyWord := 0xC0DE0003
    vfsNamespaceId := 102
    mvccDbId := 202
    clipboardId := 302
    binderTableId := 402
    appsFrozen := false
    notificationsVisible := true
    dsbIshIssued := false
    barrierCount := 0 }

def guestProfileSlot3 : ProfileEntry :=
  { profileId := 3
    kind := .workManaged
    runState := .stoppedLocked
    fbeKeySlot := 13
    expectedAuthToken := 0x44444444
    fbeRootKeyWord := 0
    vfsNamespaceId := 103
    mvccDbId := 203
    clipboardId := 303
    binderTableId := 403
    appsFrozen := true
    notificationsVisible := false
    dsbIshIssued := false
    barrierCount := 0 }

def defaultThreeProfileSystem : List ProfileEntry :=
  [personalProfile, workProfile, privateProfile]

def lockedPrivateSystem : List ProfileEntry :=
  lockPrivateSpace defaultThreeProfileSystem

theorem profileOwnerPersonal_eq : profileOwnerPersonal = 0 := rfl
theorem profileWorkManaged_eq : profileWorkManaged = 1 := rfl
theorem profilePrivateSpace_eq : profilePrivateSpace = 2 := rfl
theorem maxProfiles_eq : maxProfiles = 4 := rfl
theorem profileStateStoppedLocked_eq : profileStateStoppedLocked = 0 := rfl
theorem profileStateRunningUnlocked_eq : profileStateRunningUnlocked = 1 := rfl

theorem maxProfiles_pos : 0 < maxProfiles := by
  decide

theorem profileCodes_pairwise_distinct :
    profileOwnerPersonal ≠ profileWorkManaged ∧
    profileOwnerPersonal ≠ profilePrivateSpace ∧
    profileWorkManaged ≠ profilePrivateSpace := by
  decide

theorem profileRunStates_distinct :
    profileStateStoppedLocked ≠ profileStateRunningUnlocked := by
  decide

theorem lockBarrierSequence_dsb_after_zeroize :
    lockBarrierSequence = [.zeroizeRootKey, .freezeApps, .hideNotifications, .dsbIsh] ∧
    lockBarrierSequence.idxOf .zeroizeRootKey < lockBarrierSequence.idxOf .dsbIsh := by
  decide

theorem profileCodes_lt_maxProfiles (k : ProfileKind) :
    k.toCode < maxProfiles := by
  cases k <;> decide

theorem decodeProfileKind_roundtrip (k : ProfileKind) :
    decodeProfileKind k.toCode = some k := by
  cases k <;> rfl

theorem decodeProfileKind_unknown_none (code : Nat)
    (h0 : code ≠ profileOwnerPersonal)
    (h1 : code ≠ profileWorkManaged)
    (h2 : code ≠ profilePrivateSpace) :
    decodeProfileKind code = none := by
  unfold decodeProfileKind
  have hb0 : (code == profileOwnerPersonal) = false := beq_false_of_ne h0
  have hb1 : (code == profileWorkManaged) = false := beq_false_of_ne h1
  have hb2 : (code == profilePrivateSpace) = false := beq_false_of_ne h2
  simp [hb0, hb1, hb2]

theorem decodeProfileRunState_roundtrip (st : ProfileRunState) :
    decodeProfileRunState st.toCode = some st := by
  cases st <;> rfl

theorem decodeProfileRunState_unknown_none (code : Nat)
    (h0 : code ≠ profileStateStoppedLocked)
    (h1 : code ≠ profileStateRunningUnlocked) :
    decodeProfileRunState code = none := by
  unfold decodeProfileRunState
  have hb0 : (code == profileStateStoppedLocked) = false := beq_false_of_ne h0
  have hb1 : (code == profileStateRunningUnlocked) = false := beq_false_of_ne h1
  simp [hb0, hb1]

theorem profileEntryValidBool_iff (p : ProfileEntry) :
    profileEntryValidBool p = true ↔ profileEntryValid p := by
  unfold profileEntryValidBool profileEntryValid
  cases hk : p.kind <;> cases hst : p.runState <;> simp [bne_iff_ne, and_assoc]

theorem resourcesDisjoint_symm {a b : ProfileEntry} (h : resourcesDisjoint a b) :
    resourcesDisjoint b a := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm,
    fun hb ha => (h7 ha hb).symm⟩

theorem resourcesDisjointBool_iff (a b : ProfileEntry) :
    resourcesDisjointBool a b = true ↔ resourcesDisjoint a b := by
  unfold resourcesDisjointBool resourcesDisjoint
  cases ha : a.runState <;> cases hb : b.runState <;> simp [bne_iff_ne, and_assoc]

theorem lockEntry_runState (p : ProfileEntry) :
    (lockEntry p).runState = .stoppedLocked := by
  unfold lockEntry
  split
  · rename_i hc
    simp only [isAlreadyLockedClean, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1.1
  · rfl

theorem lockEntry_runState_code (p : ProfileEntry) :
    (lockEntry p).runState.toCode = profileStateStoppedLocked := by
  rw [lockEntry_runState]
  rfl

theorem lockEntry_key_zero (p : ProfileEntry) :
    (lockEntry p).fbeRootKeyWord = 0 := by
  unfold lockEntry
  split
  · rename_i hc
    simp only [isAlreadyLockedClean, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1.2
  · rfl

theorem lockEntry_apps_frozen (p : ProfileEntry) :
    (lockEntry p).appsFrozen = true := by
  unfold lockEntry
  split
  · rename_i hc
    simp only [isAlreadyLockedClean, Bool.and_eq_true] at hc
    exact hc.1.1.2
  · rfl

theorem lockEntry_notifications_hidden (p : ProfileEntry) :
    (lockEntry p).notificationsVisible = false := by
  unfold lockEntry
  split
  · rename_i hc
    simp only [isAlreadyLockedClean, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc.1.2
  · rfl

theorem lockEntry_dsb_issued (p : ProfileEntry) :
    (lockEntry p).dsbIshIssued = true := by
  unfold lockEntry
  split
  · rename_i hc
    simp only [isAlreadyLockedClean, Bool.and_eq_true] at hc
    exact hc.2
  · rfl

theorem lockEntry_unlocked_increments_barrier (p : ProfileEntry)
    (hunl : p.runState = .runningUnlocked) :
    (lockEntry p).barrierCount = p.barrierCount + 1 := by
  unfold lockEntry
  have hnc : isAlreadyLockedClean p = false := by
    simp [isAlreadyLockedClean, hunl]
  simp [hnc]

theorem lockEntry_idempotent (p : ProfileEntry) :
    lockEntry (lockEntry p) = lockEntry p := by
  unfold lockEntry
  by_cases hc : isAlreadyLockedClean p = true
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hclean : isAlreadyLockedClean
        { p with
          runState := .stoppedLocked
          fbeRootKeyWord := 0
          appsFrozen := true
          notificationsVisible := false
          dsbIshIssued := true
          barrierCount := p.barrierCount + 1 } = true := by
      simp [isAlreadyLockedClean]
    simp [hclean]

theorem lockEntry_preserves_resources (p : ProfileEntry) :
    (lockEntry p).profileId = p.profileId ∧
    (lockEntry p).kind = p.kind ∧
    (lockEntry p).fbeKeySlot = p.fbeKeySlot ∧
    (lockEntry p).expectedAuthToken = p.expectedAuthToken ∧
    (lockEntry p).vfsNamespaceId = p.vfsNamespaceId ∧
    (lockEntry p).mvccDbId = p.mvccDbId ∧
    (lockEntry p).clipboardId = p.clipboardId ∧
    (lockEntry p).binderTableId = p.binderTableId := by
  unfold lockEntry
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lockEntry_preserves_valid {p : ProfileEntry} (h : profileEntryValid p) :
    profileEntryValid (lockEntry p) := by
  have hres := lockEntry_preserves_resources p
  refine ⟨by rw [hres.1]; exact h.1,
          by rw [hres.2.2.2.1]; exact h.2.1,
          by rw [hres.1, hres.2.1]; exact h.2.2.1,
          ?_, ?_⟩
  · intro _
    exact ⟨lockEntry_key_zero p, lockEntry_apps_frozen p, lockEntry_notifications_hidden p⟩
  · intro hcontra
    rw [lockEntry_runState] at hcontra
    cases hcontra

theorem resourcesDisjoint_lockEntry_left {a b : ProfileEntry} (h : resourcesDisjoint a b) :
    resourcesDisjoint (lockEntry a) b := by
  have hres := lockEntry_preserves_resources a
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨by rw [hres.1]; exact h1,
         by rw [hres.2.2.1]; exact h2,
         by rw [hres.2.2.2.2.1]; exact h3,
         by rw [hres.2.2.2.2.2.1]; exact h4,
         by rw [hres.2.2.2.2.2.2.1]; exact h5,
         by rw [hres.2.2.2.2.2.2.2]; exact h6,
         fun ha _ => by rw [lockEntry_runState] at ha; cases ha⟩

theorem resourcesDisjoint_lockEntry_right {a b : ProfileEntry} (h : resourcesDisjoint a b) :
    resourcesDisjoint a (lockEntry b) := by
  have hres := lockEntry_preserves_resources b
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  exact ⟨by rw [hres.1]; exact h1,
         by rw [hres.2.2.1]; exact h2,
         by rw [hres.2.2.2.2.1]; exact h3,
         by rw [hres.2.2.2.2.2.1]; exact h4,
         by rw [hres.2.2.2.2.2.2.1]; exact h5,
         by rw [hres.2.2.2.2.2.2.2]; exact h6,
         fun _ hb => by rw [lockEntry_runState] at hb; cases hb⟩

private theorem pairwise_map_lock_pred (f : ProfileEntry → Bool) (sys : List ProfileEntry)
    (hpw : pairwiseDisjointResources sys) :
    pairwiseDisjointResources (sys.map (fun p => if f p then lockEntry p else p)) := by
  unfold pairwiseDisjointResources at *
  induction hpw with
  | nil => exact List.Pairwise.nil
  | @cons a l hall _ ih =>
    simp only [List.map_cons]
    refine List.Pairwise.cons ?_ ih
    intro b hb
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    have hd := hall b0 hb0
    split
    · split
      · exact resourcesDisjoint_lockEntry_left (resourcesDisjoint_lockEntry_right hd)
      · exact resourcesDisjoint_lockEntry_left hd
    · split
      · exact resourcesDisjoint_lockEntry_right hd
      · exact hd

private theorem map_lock_preserves_valid (f : ProfileEntry → Bool) (sys : List ProfileEntry)
    (hv : ∀ p, p ∈ sys → profileEntryValid p) :
    ∀ p, p ∈ sys.map (fun q => if f q then lockEntry q else q) → profileEntryValid p := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have hqv := hv q hq
  split
  · exact lockEntry_preserves_valid hqv
  · exact hqv

private theorem map_lock_preserves_ownerUnique (f : ProfileEntry → Bool) (sys : List ProfileEntry)
    (ho : ownerUnique sys) :
    ownerUnique (sys.map (fun q => if f q then lockEntry q else q)) := by
  intro p1 p2 h1 h2 hk1 hk2
  rcases List.mem_map.mp h1 with ⟨q1, hq1, rfl⟩
  rcases List.mem_map.mp h2 with ⟨q2, hq2, rfl⟩
  have hr1 := lockEntry_preserves_resources q1
  have hr2 := lockEntry_preserves_resources q2
  have hq1k : q1.kind = .ownerPersonal := by
    split at hk1
    · rw [← hr1.2.1]; exact hk1
    · exact hk1
  have hq2k : q2.kind = .ownerPersonal := by
    split at hk2
    · rw [← hr2.2.1]; exact hk2
    · exact hk2
  have heq := ho q1 q2 hq1 hq2 hq1k hq2k
  split <;> split
  · rw [hr1.1, hr2.1]; exact heq
  · rw [hr1.1]; exact heq
  · rw [hr2.1]; exact heq
  · exact heq

theorem lockPrivateSpace_preserves_length (sys : List ProfileEntry) :
    (lockPrivateSpace sys).length = sys.length := by
  unfold lockPrivateSpace
  simp

theorem lockPrivateSpace_preserves_wellFormed {sys : List ProfileEntry}
    (hwf : systemWellFormed sys) :
    systemWellFormed (lockPrivateSpace sys) := by
  rcases hwf with ⟨hlen, hv, hpw, ho⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [lockPrivateSpace_preserves_length] using hlen
  · exact map_lock_preserves_valid (fun p => p.kind == .privateSpace) sys hv
  · exact pairwise_map_lock_pred (fun p => p.kind == .privateSpace) sys hpw
  · exact map_lock_preserves_ownerUnique (fun p => p.kind == .privateSpace) sys ho

theorem lockPrivateSpace_locks_all_private (sys : List ProfileEntry) :
    ∀ p, p ∈ lockPrivateSpace sys → p.kind = .privateSpace →
      p.runState = .stoppedLocked ∧
      p.fbeRootKeyWord = 0 ∧
      p.appsFrozen = true ∧
      p.notificationsVisible = false ∧
      p.dsbIshIssued = true := by
  intro p hp hk
  unfold lockPrivateSpace at hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  by_cases hqk : (q.kind == .privateSpace) = true
  · simp only [hqk, ↓reduceIte]
    exact ⟨lockEntry_runState q, lockEntry_key_zero q, lockEntry_apps_frozen q,
           lockEntry_notifications_hidden q, lockEntry_dsb_issued q⟩
  · simp [hqk] at hk ⊢
    exact False.elim (hqk (beq_iff_eq.mpr hk))

theorem lockPrivateSpace_preserves_non_private {sys : List ProfileEntry} {p : ProfileEntry}
    (hmem : p ∈ sys) (hnp : p.kind ≠ .privateSpace) :
    p ∈ lockPrivateSpace sys := by
  unfold lockPrivateSpace
  refine List.mem_map.mpr ⟨p, hmem, ?_⟩
  have hb : (p.kind == .privateSpace) = false := beq_false_of_ne hnp
  simp [hb]

theorem lockPrivateSpace_strictly_idempotent (sys : List ProfileEntry) :
    lockPrivateSpace (lockPrivateSpace sys) = lockPrivateSpace sys := by
  unfold lockPrivateSpace
  simp only [List.map_map]
  apply List.map_congr_left
  intro p _
  by_cases hk : p.kind = .privateSpace
  · have hkl : (lockEntry p).kind = .privateSpace := by rw [(lockEntry_preserves_resources p).2.1, hk]
    simp [hk, hkl, lockEntry_idempotent p]
  · simp [hk]

theorem lockProfileChecked_missing_none (sys : List ProfileEntry) (targetId : Nat)
    (hmiss : findProfile sys targetId = none) :
    lockProfileChecked sys targetId = none := by
  simp [lockProfileChecked, hmiss]

theorem lockProfile_preserves_wellFormed {sys : List ProfileEntry} (targetId : Nat)
    (hwf : systemWellFormed sys) :
    systemWellFormed (lockProfile sys targetId) := by
  rcases hwf with ⟨hlen, hv, hpw, ho⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lockProfile; simpa using hlen
  · exact map_lock_preserves_valid (fun p => p.profileId == targetId) sys hv
  · exact pairwise_map_lock_pred (fun p => p.profileId == targetId) sys hpw
  · exact map_lock_preserves_ownerUnique (fun p => p.profileId == targetId) sys ho

theorem lockProfile_locks_target (sys : List ProfileEntry) (targetId : Nat) :
    ∀ p, p ∈ lockProfile sys targetId → p.profileId = targetId →
      p.runState = .stoppedLocked ∧
      p.fbeRootKeyWord = 0 ∧
      p.appsFrozen = true ∧
      p.notificationsVisible = false ∧
      p.dsbIshIssued = true := by
  intro p hp hid
  unfold lockProfile at hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  by_cases hqid : (q.profileId == targetId) = true
  · simp only [hqid, ↓reduceIte]
    exact ⟨lockEntry_runState q, lockEntry_key_zero q, lockEntry_apps_frozen q,
           lockEntry_notifications_hidden q, lockEntry_dsb_issued q⟩
  · simp [hqid] at hid ⊢
    exact False.elim (hqid (beq_iff_eq.mpr hid))

theorem lockProfile_preserves_other {sys : List ProfileEntry} {targetId : Nat} {p : ProfileEntry}
    (hmem : p ∈ sys) (hne : p.profileId ≠ targetId) :
    p ∈ lockProfile sys targetId := by
  unfold lockProfile
  refine List.mem_map.mpr ⟨p, hmem, ?_⟩
  have hb : (p.profileId == targetId) = false := beq_false_of_ne hne
  simp [hb]

theorem unlockProfile_rejects_missing (sys : List ProfileEntry) (targetId authToken keyWord : Nat)
    (hmiss : findProfile sys targetId = none) :
    unlockProfile sys targetId authToken keyWord = none := by
  simp [unlockProfile, hmiss]

theorem unlockProfile_rejects_already_unlocked (sys : List ProfileEntry)
    (targetId authToken keyWord : Nat) (p : ProfileEntry)
    (hf : findProfile sys targetId = some p) (hunl : p.runState = .runningUnlocked) :
    unlockProfile sys targetId authToken keyWord = none := by
  simp [unlockProfile, hf, hunl]

theorem unlockProfile_rejects_wrong_credential (sys : List ProfileEntry)
    (targetId authToken keyWord : Nat) (p : ProfileEntry)
    (hf : findProfile sys targetId = some p) (hne : authToken ≠ p.expectedAuthToken) :
    unlockProfile sys targetId authToken keyWord = none := by
  have hb : (authToken != p.expectedAuthToken) = true := by simp [bne, beq_false_of_ne hne]
  unfold unlockProfile
  simp only [hf]
  split
  · rfl
  · simp [hb]

theorem unlockProfile_rejects_zero_key (sys : List ProfileEntry) (targetId authToken : Nat) :
    unlockProfile sys targetId authToken 0 = none := by
  unfold unlockProfile
  cases findProfile sys targetId with
  | none => rfl
  | some p =>
    split
    · rfl
    · split
      · rfl
      · simp

theorem unlockProfile_rejects_colliding_key (sys : List ProfileEntry)
    (targetId authToken keyWord : Nat)
    (hcol : keyWordAvailable sys targetId keyWord = false) :
    unlockProfile sys targetId authToken keyWord = none := by
  unfold unlockProfile
  cases findProfile sys targetId with
  | none => rfl
  | some p =>
    split
    · rfl
    · split
      · rfl
      · simp [hcol]

theorem unlockProfile_resets_dsb_preserves_barrier_count
    (p : ProfileEntry) (keyWord : Nat) :
    (unlockEntry p keyWord).dsbIshIssued = false ∧
    (unlockEntry p keyWord).barrierCount = p.barrierCount := by
  exact ⟨rfl, rfl⟩

private theorem keyWordAvailable_ne {sys : List ProfileEntry} {targetId keyWord : Nat} {q : ProfileEntry}
    (havail : keyWordAvailable sys targetId keyWord = true)
    (hmem : q ∈ sys)
    (hne : q.profileId ≠ targetId)
    (hunl : q.runState = .runningUnlocked) :
    q.fbeRootKeyWord ≠ keyWord := by
  unfold keyWordAvailable at havail
  have hq := List.all_eq_true.mp havail q hmem
  have hb : (q.profileId == targetId) = false := beq_false_of_ne hne
  simp [hb, hunl] at hq
  exact hq

theorem unlockProfile_preserves_wellFormed {sys sys' : List ProfileEntry}
    (targetId authToken keyWord : Nat)
    (hwf : systemWellFormed sys)
    (h : unlockProfile sys targetId authToken keyWord = some sys') :
    systemWellFormed sys' := by
  unfold unlockProfile at h
  cases hf : findProfile sys targetId with
  | none => simp [hf] at h
  | some p =>
    simp only [hf] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i hkeyOk
          injection h with hEq
          subst hEq
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hkeyOk
          have hne0 : keyWord ≠ 0 := hkeyOk.1
          have havail : keyWordAvailable sys targetId keyWord = true := by
            cases hc : keyWordAvailable sys targetId keyWord
            · simp [hc] at hkeyOk
            · rfl
          rcases hwf with ⟨hlen, hv, hpw, ho⟩
          refine ⟨by simpa using hlen, ?_, ?_, ?_⟩
          · intro q hq
            rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
            have hqv := hv q0 hq0
            split
            · refine ⟨hqv.1, hqv.2.1, hqv.2.2.1, ?_, ?_⟩
              · intro hc; cases hc
              · intro _; exact ⟨hne0, rfl, rfl⟩
            · exact hqv
          · have hsub : ∀ l : List ProfileEntry,
                (∀ q, q ∈ l → q ∈ sys) →
                List.Pairwise resourcesDisjoint l →
                List.Pairwise resourcesDisjoint (l.map (fun q => if q.profileId == targetId then unlockEntry q keyWord else q)) := by
              intro l hmemL hpwL
              induction hpwL with
              | nil => exact List.Pairwise.nil
              | @cons a t hall _ ih =>
                simp only [List.map_cons]
                refine List.Pairwise.cons ?_ (ih (fun q hq => hmemL q (List.mem_cons_of_mem a hq)))
                intro b hb
                rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
                have hd := hall b0 hb0
                have haMem : a ∈ sys := hmemL a List.mem_cons_self
                have hbMem : b0 ∈ sys := hmemL b0 (List.mem_cons_of_mem a hb0)
                rcases hd with ⟨hid, hs, hvfs, hdb, hcb, hbd, hk⟩
                by_cases haT : (a.profileId == targetId) = true
                · have haEq : a.profileId = targetId := beq_iff_eq.mp haT
                  have hbNe : b0.profileId ≠ targetId := by
                    intro hbEq; exact hid (haEq.trans hbEq.symm)
                  have hbF : (b0.profileId == targetId) = false := beq_false_of_ne hbNe
                  simp only [haT, hbF, ↓reduceIte, Bool.false_eq_true]
                  exact ⟨hid, hs, hvfs, hdb, hcb, hbd, fun _ hbU => (keyWordAvailable_ne havail hbMem hbNe hbU).symm⟩
                · have haNe : a.profileId ≠ targetId := fun heq => haT (beq_iff_eq.mpr heq)
                  by_cases hbT : (b0.profileId == targetId) = true
                  · simp only [haT, hbT, ↓reduceIte, Bool.false_eq_true]
                    exact ⟨hid, hs, hvfs, hdb, hcb, hbd, fun haU _ => keyWordAvailable_ne havail haMem haNe haU⟩
                  · simp only [haT, hbT, ↓reduceIte, Bool.false_eq_true]
                    exact ⟨hid, hs, hvfs, hdb, hcb, hbd, hk⟩
            exact hsub sys (fun _ h => h) hpw
          · intro p1 p2 h1 h2 hk1 hk2
            rcases List.mem_map.mp h1 with ⟨q1, hq1, rfl⟩
            rcases List.mem_map.mp h2 with ⟨q2, hq2, rfl⟩
            have hq1k : q1.kind = .ownerPersonal := by split at hk1 <;> exact hk1
            have hq2k : q2.kind = .ownerPersonal := by split at hk2 <;> exact hk2
            have heq := ho q1 q2 hq1 hq2 hq1k hq2k
            split <;> split <;> exact heq

theorem addProfile_rejects_when_full {sys : List ProfileEntry} {entry : ProfileEntry}
    (hfull : sys.length = maxProfiles) :
    addProfile sys entry = none := by
  unfold addProfile
  simp [hfull]

theorem addProfile_rejects_second_owner_personal {sys : List ProfileEntry} {existing entry : ProfileEntry}
    (hmem : existing ∈ sys)
    (_hek : existing.kind = .ownerPersonal)
    (hval : existing.profileId = profileOwnerPersonal)
    (hnk : entry.kind = .ownerPersonal) :
    addProfile sys entry = none := by
  unfold addProfile
  by_cases hpid : entry.profileId = profileOwnerPersonal
  · have hnotdisj : resourcesDisjointBool existing entry = false := by
      simp [resourcesDisjointBool, hval, hpid]
    have hall : sys.all (fun p => resourcesDisjointBool p entry) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      have := List.all_eq_true.mp ht existing hmem
      rw [hnotdisj] at this
      exact Bool.false_ne_true this
    simp [hall]
  · have hbad : profileEntryValidBool entry = false := by
      simp [profileEntryValidBool, hnk, beq_false_of_ne hpid]
    simp [hbad]

theorem addProfile_preserves_wellFormed {sys : List ProfileEntry} {entry : ProfileEntry}
    {sys' : List ProfileEntry}
    (hwf : systemWellFormed sys)
    (hadd : addProfile sys entry = some sys') :
    systemWellFormed sys' := by
  unfold addProfile at hadd
  split at hadd
  · rename_i hcond
    injection hadd with hEq
    subst hEq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hlt, hvalB⟩, hallB⟩
    have hvalE : profileEntryValid entry := (profileEntryValidBool_iff entry).mp hvalB
    rcases hwf with ⟨_, hv, hpw, ho⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; exact hlt
    · intro p hp
      rcases List.mem_append.mp hp with hpS | hpE
      · exact hv p hpS
      · rcases List.mem_singleton.mp hpE with rfl; exact hvalE
    · unfold pairwiseDisjointResources at *
      rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      have hbeq : b = entry := List.mem_singleton.mp hb
      subst hbeq
      exact (resourcesDisjointBool_iff a b).mp (List.all_eq_true.mp hallB a ha)
    · intro p1 p2 h1 h2 hk1 hk2
      rcases List.mem_append.mp h1 with h1S | h1E
      · rcases List.mem_append.mp h2 with h2S | h2E
        · exact ho p1 p2 h1S h2S hk1 hk2
        · rcases List.mem_singleton.mp h2E with rfl
          exact ((hv p1 h1S).2.2.1 hk1).trans (hvalE.2.2.1 hk2).symm
      · rcases List.mem_singleton.mp h1E with rfl
        rcases List.mem_append.mp h2 with h2S | h2E
        · exact (hvalE.2.2.1 hk1).trans ((hv p2 h2S).2.2.1 hk2).symm
        · rcases List.mem_singleton.mp h2E with rfl; rfl
  · cases hadd

private theorem findProfile_unique_of_pairwise {sys : List ProfileEntry} {p : ProfileEntry}
    (hpw : List.Pairwise resourcesDisjoint sys) (hmem : p ∈ sys) :
    findProfile sys p.profileId = some p := by
  unfold findProfile
  induction hpw with
  | nil => cases hmem
  | @cons a t hall _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hmemT
    · simp
    · have hne : a.profileId ≠ p.profileId := (hall p hmemT).1
      have hbf : (a.profileId == p.profileId) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hbf]
      exact ih hmemT

private theorem distinct_members_disjoint_of_pairwise {sys : List ProfileEntry} {p1 p2 : ProfileEntry}
    (hpw : List.Pairwise resourcesDisjoint sys)
    (h1 : p1 ∈ sys) (h2 : p2 ∈ sys) (hne : p1.profileId ≠ p2.profileId) :
    resourcesDisjoint p1 p2 := by
  induction hpw with
  | nil => cases h1
  | @cons a t hall _ ih =>
    rcases List.mem_cons.mp h1 with rfl | h1t
    · rcases List.mem_cons.mp h2 with rfl | h2t
      · exact False.elim (hne rfl)
      · exact hall p2 h2t
    · rcases List.mem_cons.mp h2 with rfl | h2t
      · exact resourcesDisjoint_symm (hall p1 h1t)
      · exact ih h1t h2t

theorem findProfile_mem {sys : List ProfileEntry} {pid : Nat} {p : ProfileEntry}
    (hf : findProfile sys pid = some p) :
    p ∈ sys ∧ p.profileId = pid := by
  unfold findProfile at hf
  induction sys with
  | nil => simp at hf
  | cons a rest ih =>
    simp only [List.find?_cons] at hf
    split at hf
    · rename_i hpred
      cases hf
      exact ⟨List.mem_cons_self, beq_iff_eq.mp hpred⟩
    · have ⟨hm, hid⟩ := ih hf
      exact ⟨List.mem_cons_of_mem a hm, hid⟩

theorem mem_findProfile_unique {sys : List ProfileEntry} {p : ProfileEntry}
    (hwf : systemWellFormed sys) (hmem : p ∈ sys) :
    findProfile sys p.profileId = some p :=
  findProfile_unique_of_pairwise hwf.2.2.1 hmem

theorem wellFormed_distinct_members_disjoint {sys : List ProfileEntry} {p1 p2 : ProfileEntry}
    (hwf : systemWellFormed sys)
    (h1 : p1 ∈ sys) (h2 : p2 ∈ sys) (hne : p1.profileId ≠ p2.profileId) :
    resourcesDisjoint p1 p2 :=
  distinct_members_disjoint_of_pairwise hwf.2.2.1 h1 h2 hne

theorem wellFormed_distinct_fbe_keys_disjoint {sys : List ProfileEntry} {p1 p2 : ProfileEntry}
    (hwf : systemWellFormed sys)
    (h1 : p1 ∈ sys) (h2 : p2 ∈ sys) (hne : p1.profileId ≠ p2.profileId) :
    p1.fbeKeySlot ≠ p2.fbeKeySlot ∧
    (p1.runState = .runningUnlocked → p2.runState = .runningUnlocked → p1.fbeRootKeyWord ≠ p2.fbeRootKeyWord) := by
  have hd := wellFormed_distinct_members_disjoint hwf h1 h2 hne
  exact ⟨hd.2.1, hd.2.2.2.2.2.2⟩

theorem wellFormed_distinct_namespaces_disjoint {sys : List ProfileEntry} {p1 p2 : ProfileEntry}
    (hwf : systemWellFormed sys)
    (h1 : p1 ∈ sys) (h2 : p2 ∈ sys) (hne : p1.profileId ≠ p2.profileId) :
    p1.vfsNamespaceId ≠ p2.vfsNamespaceId ∧
    p1.mvccDbId ≠ p2.mvccDbId ∧
    p1.clipboardId ≠ p2.clipboardId ∧
    p1.binderTableId ≠ p2.binderTableId := by
  have hd := wellFormed_distinct_members_disjoint hwf h1 h2 hne
  exact ⟨hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1⟩

theorem wellFormed_profileCount_le_max {sys : List ProfileEntry}
    (hwf : systemWellFormed sys) :
    sys.length ≤ maxProfiles :=
  hwf.1

theorem crossProfile_direct_channel_no_existence_or_lock_oracle
    (sys1 sys2 : List ProfileEntry) (req : AccessRequest)
    (hcross : req.srcProfileId ≠ req.dstProfileId)
    (hns : req.channel ≠ .shareSheet) :
    authorizeAccess sys1 req = .denyCrossProfileChannel ∧
    authorizeAccess sys1 req = authorizeAccess sys2 req := by
  have hne : (req.srcProfileId == req.dstProfileId) = false := beq_false_of_ne hcross
  cases hch : req.channel <;> simp_all [authorizeAccess]

theorem authorizeAccess_iff_strict (sys : List ProfileEntry) (req : AccessRequest) :
    isAllowed (authorizeAccess sys req) = true ↔
      ∃ src dst,
        findProfile sys req.srcProfileId = some src ∧
        findProfile sys req.dstProfileId = some dst ∧
        src.runState = .runningUnlocked ∧
        dst.runState = .runningUnlocked ∧
        (req.srcProfileId = req.dstProfileId ∨
          (req.channel = .shareSheet ∧
           req.userConfirmed = true ∧
           req.readOnly = true ∧
           req.fileCount = 1 ∧
           ∃ r, req.sharedResource = some r ∧ resourceBelongsTo src r = true)) := by
  unfold authorizeAccess
  constructor
  · intro hall
    by_cases hsame : (req.srcProfileId == req.dstProfileId) = true
    · have heq : req.srcProfileId = req.dstProfileId := beq_iff_eq.mp hsame
      simp only [hsame, ↓reduceIte] at hall
      cases hsrc : findProfile sys req.srcProfileId with
      | none => simp [hsrc, isAllowed] at hall
      | some src =>
        simp only [hsrc] at hall
        cases hsSt : src.runState with
        | stoppedLocked => simp [hsSt, isAllowed] at hall
        | runningUnlocked =>
          exact ⟨src, src, rfl, by rw [← heq]; exact hsrc, hsSt, hsSt, Or.inl heq⟩
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hall
      cases hch : req.channel with
      | vfs => simp [hch, isAllowed] at hall
      | mvccDb => simp [hch, isAllowed] at hall
      | clipboard => simp [hch, isAllowed] at hall
      | binder => simp [hch, isAllowed] at hall
      | shareSheet =>
        simp only [hch] at hall
        cases hsrc : findProfile sys req.srcProfileId with
        | none => simp [hsrc, isAllowed] at hall
        | some src =>
          simp only [hsrc] at hall
          cases hsSt : src.runState with
          | stoppedLocked => simp [hsSt, isAllowed] at hall
          | runningUnlocked =>
            simp only [hsSt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hall
            cases hcf : req.userConfirmed with
            | false => simp [hcf, isAllowed] at hall
            | true =>
              cases hro : req.readOnly with
              | false => simp [hcf, hro, isAllowed] at hall
              | true =>
                by_cases hfc : (req.fileCount != 1) = true
                · simp [hcf, hro, hfc, isAllowed] at hall
                · have hfc1 : req.fileCount = 1 := by
                    cases hcmp : (req.fileCount == 1)
                    · exfalso; exact hfc (by simp [bne, hcmp])
                    · exact beq_iff_eq.mp hcmp
                  simp only [hcf, hro, hfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hall
                  cases hres : req.sharedResource with
                  | none => simp [hres, isAllowed] at hall
                  | some r =>
                    simp only [hres] at hall
                    cases hown : resourceBelongsTo src r with
                    | false => simp [hown, isAllowed] at hall
                    | true =>
                      simp only [hown, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hall
                      cases hdst : findProfile sys req.dstProfileId with
                      | none => simp [hdst, isAllowed] at hall
                      | some dst =>
                        simp only [hdst] at hall
                        cases hdSt : dst.runState with
                        | stoppedLocked => simp [hdSt, isAllowed] at hall
                        | runningUnlocked =>
                          exact ⟨src, dst, rfl, rfl, hsSt, hdSt, Or.inr ⟨rfl, rfl, rfl, hfc1, r, rfl, hown⟩⟩
  · rintro ⟨src, dst, hsrc, hdst, hsSt, hdSt, hmode⟩
    rcases hmode with hsame | ⟨hch, hcf, hro, hfc, r, hres, hown⟩
    · rw [← hsame] at hdst
      rw [hsrc] at hdst
      cases hdst
      simp [← hsame, hsrc, hsSt, isAllowed]
    · by_cases hsame : (req.srcProfileId == req.dstProfileId) = true
      · simp [hsame, hsrc, hsSt, isAllowed]
      · simp [hsame, hch, hsrc, hsSt, hcf, hro, hfc, hres, hown, hdst, hdSt, isAllowed]

theorem crossProfile_nonShareSheet_always_denied (sys : List ProfileEntry) (req : AccessRequest)
    (hcross : req.srcProfileId ≠ req.dstProfileId)
    (hns : req.channel ≠ .shareSheet) :
    isAllowed (authorizeAccess sys req) = false := by
  rw [(crossProfile_direct_channel_no_existence_or_lock_oracle sys sys req hcross hns).1]
  rfl

theorem crossProfile_vfs_always_denied (sys : List ProfileEntry) (req : AccessRequest)
    (hcross : req.srcProfileId ≠ req.dstProfileId) (hch : req.channel = .vfs) :
    isAllowed (authorizeAccess sys req) = false :=
  crossProfile_nonShareSheet_always_denied sys req hcross (by rw [hch]; decide)

theorem crossProfile_mvccDb_always_denied (sys : List ProfileEntry) (req : AccessRequest)
    (hcross : req.srcProfileId ≠ req.dstProfileId) (hch : req.channel = .mvccDb) :
    isAllowed (authorizeAccess sys req) = false :=
  crossProfile_nonShareSheet_always_denied sys req hcross (by rw [hch]; decide)

theorem crossProfile_clipboard_always_denied (sys : List ProfileEntry) (req : AccessRequest)
    (hcross : req.srcProfileId ≠ req.dstProfileId) (hch : req.channel = .clipboard) :
    isAllowed (authorizeAccess sys req) = false :=
  crossProfile_nonShareSheet_always_denied sys req hcross (by rw [hch]; decide)

theorem crossProfile_binder_always_denied (sys : List ProfileEntry) (req : AccessRequest)
    (hcross : req.srcProfileId ≠ req.dstProfileId) (hch : req.channel = .binder) :
    isAllowed (authorizeAccess sys req) = false :=
  crossProfile_nonShareSheet_always_denied sys req hcross (by rw [hch]; decide)

theorem crossProfile_shareSheet_iff (sys : List ProfileEntry) (req : AccessRequest)
    (hcross : req.srcProfileId ≠ req.dstProfileId) (hch : req.channel = .shareSheet) :
    authorizeAccess sys req = .allowShareSheetTransfer ↔
      ∃ src dst r,
        findProfile sys req.srcProfileId = some src ∧
        findProfile sys req.dstProfileId = some dst ∧
        src.runState = .runningUnlocked ∧
        dst.runState = .runningUnlocked ∧
        req.userConfirmed = true ∧
        req.readOnly = true ∧
        req.fileCount = 1 ∧
        req.sharedResource = some r ∧
        resourceBelongsTo src r = true := by
  unfold authorizeAccess
  have hne : (req.srcProfileId == req.dstProfileId) = false := beq_false_of_ne hcross
  constructor
  · intro h
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hch] at h
    cases hsrc : findProfile sys req.srcProfileId with
    | none => simp [hsrc] at h
    | some src =>
      simp only [hsrc] at h
      cases hsSt : src.runState with
      | stoppedLocked => simp [hsSt] at h
      | runningUnlocked =>
        simp only [hsSt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        cases hcf : req.userConfirmed with
        | false => simp [hcf] at h
        | true =>
          cases hro : req.readOnly with
          | false => simp [hcf, hro] at h
          | true =>
            by_cases hfc : (req.fileCount != 1) = true
            · simp [hcf, hro, hfc] at h
            · have hfc1 : req.fileCount = 1 := by
                cases hcmp : (req.fileCount == 1)
                · exfalso; exact hfc (by simp [bne, hcmp])
                · exact beq_iff_eq.mp hcmp
              simp only [hcf, hro, hfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hres : req.sharedResource with
              | none => simp [hres] at h
              | some r =>
                simp only [hres] at h
                cases hown : resourceBelongsTo src r with
                | false => simp [hown] at h
                | true =>
                  simp only [hown, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hdst : findProfile sys req.dstProfileId with
                  | none => simp [hdst] at h
                  | some dst =>
                    simp only [hdst] at h
                    cases hdSt : dst.runState with
                    | stoppedLocked => simp [hdSt] at h
                    | runningUnlocked =>
                      exact ⟨src, dst, r, rfl, rfl, hsSt, hdSt, rfl, rfl, hfc1, rfl, hown⟩
  · rintro ⟨src, dst, r, hsrc, hdst, hsSt, hdSt, hcf, hro, hfc, hres, hown⟩
    simp [hne, hch, hsrc, hsSt, hcf, hro, hfc, hres, hown, hdst, hdSt]

theorem crossProfile_shareSheet_no_locked_vs_missing_oracle :
    authorizeAccess lockedPrivateSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.vfs 100) } = .denyDestUnavailable ∧
    authorizeAccess lockedPrivateSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := 3
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.vfs 100) } = .denyDestUnavailable := by
  decide

theorem app_cannot_read_own_raw_fbe_key (sys : List ProfileEntry) (callerId slotId : Nat) :
    isAllowed (authorizeBoundResource sys callerId .app (.fbeKey slotId)) = false := by
  unfold authorizeBoundResource
  cases findProfile sys callerId with
  | none => rfl
  | some p =>
    cases hst : p.runState <;> simp [hst, isAllowed]

theorem crossProfile_resourceRef_always_denied {sys : List ProfileEntry}
    {caller owner : ProfileEntry} {role : CallerRole} {r : ResourceRef}
    (hwf : systemWellFormed sys)
    (hc : caller ∈ sys) (ho : owner ∈ sys)
    (hne : caller.profileId ≠ owner.profileId)
    (hown : resourceBelongsTo owner r = true) :
    isAllowed (authorizeBoundResource sys caller.profileId role r) = false := by
  unfold authorizeBoundResource
  have hf : findProfile sys caller.profileId = some caller := mem_findProfile_unique hwf hc
  have hdisj := wellFormed_distinct_members_disjoint hwf hc ho hne
  rw [hf]
  cases hst : caller.runState with
  | stoppedLocked => simp [hst, isAllowed]
  | runningUnlocked =>
    have hnot : resourceBelongsTo caller r = false := by
      cases r with
      | vfs id =>
        simp only [resourceBelongsTo, beq_iff_eq] at hown; subst hown
        exact beq_false_of_ne hdisj.2.2.1
      | mvccDb id =>
        simp only [resourceBelongsTo, beq_iff_eq] at hown; subst hown
        exact beq_false_of_ne hdisj.2.2.2.1
      | clipboard id =>
        simp only [resourceBelongsTo, beq_iff_eq] at hown; subst hown
        exact beq_false_of_ne hdisj.2.2.2.2.1
      | binder id =>
        simp only [resourceBelongsTo, beq_iff_eq] at hown; subst hown
        exact beq_false_of_ne hdisj.2.2.2.2.2.1
      | fbeKey id =>
        simp only [resourceBelongsTo, beq_iff_eq] at hown; subst hown
        exact beq_false_of_ne hdisj.2.1
    cases r <;> cases role <;> simp [hst, hnot, isAllowed]

theorem after_lockPrivateSpace_no_access_from_private (sys : List ProfileEntry)
    (req : AccessRequest) {src : ProfileEntry}
    (hf : findProfile (lockPrivateSpace sys) req.srcProfileId = some src)
    (hk : src.kind = .privateSpace) :
    isAllowed (authorizeAccess (lockPrivateSpace sys) req) = false := by
  have hmem := (findProfile_mem hf).1
  have hst := (lockPrivateSpace_locks_all_private sys src hmem hk).1
  cases h : isAllowed (authorizeAccess (lockPrivateSpace sys) req)
  · rfl
  · rcases (authorizeAccess_iff_strict (lockPrivateSpace sys) req).mp h with ⟨s, _, hs, _, hsU, _, _⟩
    rw [hf] at hs; injection hs with hEq; subst hEq
    rw [hst] at hsU; cases hsU

theorem after_lockPrivateSpace_no_access_to_private (sys : List ProfileEntry)
    (req : AccessRequest) {dst : ProfileEntry}
    (hf : findProfile (lockPrivateSpace sys) req.dstProfileId = some dst)
    (hk : dst.kind = .privateSpace) :
    isAllowed (authorizeAccess (lockPrivateSpace sys) req) = false := by
  have hmem := (findProfile_mem hf).1
  have hst := (lockPrivateSpace_locks_all_private sys dst hmem hk).1
  cases h : isAllowed (authorizeAccess (lockPrivateSpace sys) req)
  · rfl
  · rcases (authorizeAccess_iff_strict (lockPrivateSpace sys) req).mp h with ⟨_, d, _, hd, _, hdU, _⟩
    rw [hf] at hd; injection hd with hEq; subst hEq
    rw [hst] at hdU; cases hdU

theorem after_lockPrivateSpace_no_bound_resource_access (sys : List ProfileEntry)
    (callerId : Nat) (role : CallerRole) (r : ResourceRef) {p : ProfileEntry}
    (hf : findProfile (lockPrivateSpace sys) callerId = some p)
    (hk : p.kind = .privateSpace) :
    authorizeBoundResource (lockPrivateSpace sys) callerId role r = .denySourceLocked := by
  have hmem := (findProfile_mem hf).1
  have hst := (lockPrivateSpace_locks_all_private sys p hmem hk).1
  unfold authorizeBoundResource
  simp [hf, hst]

theorem after_lockPrivateSpace_notifications_hidden (sys : List ProfileEntry)
    (pid : Nat) {p : ProfileEntry}
    (hf : findProfile (lockPrivateSpace sys) pid = some p)
    (hk : p.kind = .privateSpace) :
    p.notificationsVisible = false ∧
    canDeliverNotification (lockPrivateSpace sys) pid = false := by
  have hmem := (findProfile_mem hf).1
  have hlock := lockPrivateSpace_locks_all_private sys p hmem hk
  refine ⟨hlock.2.2.2.1, ?_⟩
  unfold canDeliverNotification
  simp [hf, hlock.2.2.2.1]

theorem after_lockPrivateSpace_apps_frozen (sys : List ProfileEntry)
    (pid : Nat) {p : ProfileEntry}
    (hf : findProfile (lockPrivateSpace sys) pid = some p)
    (hk : p.kind = .privateSpace) :
    p.appsFrozen = true ∧
    canScheduleApp (lockPrivateSpace sys) pid = false := by
  have hmem := (findProfile_mem hf).1
  have hlock := lockPrivateSpace_locks_all_private sys p hmem hk
  refine ⟨hlock.2.2.1, ?_⟩
  unfold canScheduleApp
  simp [hf, hlock.2.2.1]

theorem defaultThreeProfileSystem_wellFormed :
    systemWellFormed defaultThreeProfileSystem := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p hp
    simp only [defaultThreeProfileSystem, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (profileEntryValidBool_iff personalProfile).mp (by decide)
    · exact (profileEntryValidBool_iff workProfile).mp (by decide)
    · exact (profileEntryValidBool_iff privateProfile).mp (by decide)
  · unfold pairwiseDisjointResources defaultThreeProfileSystem
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (resourcesDisjointBool_iff personalProfile workProfile).mp (by decide)
      · exact (resourcesDisjointBool_iff personalProfile privateProfile).mp (by decide)
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl
      · exact (resourcesDisjointBool_iff workProfile privateProfile).mp (by decide)
  · intro p1 p2 h1 h2 hk1 hk2
    simp only [defaultThreeProfileSystem, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp_all [personalProfile, workProfile, privateProfile]

theorem lockedPrivateSystem_wellFormed :
    systemWellFormed lockedPrivateSystem :=
  lockPrivateSpace_preserves_wellFormed defaultThreeProfileSystem_wellFormed

theorem witness_attack_cross_profile_vfs_no_oracle :
    authorizeAccess lockedPrivateSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .vfs
        userConfirmed := false
        readOnly := false
        fileCount := 0
        sharedResource := none } = .denyCrossProfileChannel ∧
    authorizeAccess lockedPrivateSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := 3
        channel := .vfs
        userConfirmed := false
        readOnly := false
        fileCount := 0
        sharedResource := none } = .denyCrossProfileChannel := by
  decide

theorem witness_attack_cross_profile_mvccDb_denied :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileWorkManaged
        dstProfileId := profilePrivateSpace
        channel := .mvccDb
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.mvccDb 201) } = .denyCrossProfileChannel := by
  decide

theorem witness_attack_cross_profile_clipboard_denied :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .clipboard
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.clipboard 300) } = .denyCrossProfileChannel := by
  decide

theorem witness_attack_cross_profile_binder_denied :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileWorkManaged
        dstProfileId := profilePrivateSpace
        channel := .binder
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.binder 401) } = .denyCrossProfileChannel := by
  decide

theorem witness_attack_unconfirmed_sharesheet_denied :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .shareSheet
        userConfirmed := false
        readOnly := true
        fileCount := 1
        sharedResource := some (.vfs 100) } = .denyUnconfirmedShare := by
  decide

theorem witness_attack_writable_sharesheet_denied :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .shareSheet
        userConfirmed := true
        readOnly := false
        fileCount := 1
        sharedResource := some (.vfs 100) } = .denyWritableShare := by
  decide

theorem witness_attack_multi_file_sharesheet_denied :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 2
        sharedResource := some (.vfs 100) } = .denyNonSingleFileShare := by
  decide

theorem witness_attack_unbound_sharesheet_denied :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := none } = .denyUnboundShareResource := by
  decide

theorem witness_attack_locked_private_sharesheet_src_denied :
    authorizeAccess lockedPrivateSystem
      { srcProfileId := profilePrivateSpace
        dstProfileId := profileOwnerPersonal
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.vfs 102) } = .denySourceLocked := by
  decide

theorem witness_attack_locked_private_sharesheet_dst_denied :
    authorizeAccess lockedPrivateSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.vfs 100) } = .denyDestUnavailable := by
  decide

theorem witness_attack_app_raw_fbe_key_denied :
    authorizeBoundResource defaultThreeProfileSystem profilePrivateSpace .app (.fbeKey 12) =
      .denyPrivilegedKeyAccess := by
  decide

theorem witness_attack_spoofed_private_vfs_id_denied :
    authorizeBoundResource defaultThreeProfileSystem profileOwnerPersonal .app (.vfs 102) =
      .denyResourceMismatch := by
  decide

theorem witness_attack_spoofed_private_fbe_slot_denied :
    authorizeBoundResource defaultThreeProfileSystem profileOwnerPersonal .keyManager (.fbeKey 12) =
      .denyResourceMismatch := by
  decide

theorem witness_attack_unlock_wrong_token_rejected :
    unlockProfile lockedPrivateSystem profilePrivateSpace 0xBADBAD 0xD00D0004 = none := by
  decide

theorem witness_attack_unlock_already_unlocked_rejected :
    unlockProfile defaultThreeProfileSystem profilePrivateSpace 0x33333333 0xDEADBEEF = none := by
  decide

theorem witness_attack_unlock_zero_key_rejected :
    unlockProfile lockedPrivateSystem profilePrivateSpace 0x33333333 0 = none := by
  decide

theorem witness_attack_unlock_colliding_key_rejected :
    unlockProfile lockedPrivateSystem profilePrivateSpace 0x33333333 0xA11CE001 = none := by
  decide

theorem witness_attack_unknown_profile_kind_rejected :
    decodeProfileKind 99 = none := by
  decide

theorem witness_attack_add_second_owner_personal_rejected :
    addProfile defaultThreeProfileSystem
      { personalProfile with
        profileId := 3
        fbeKeySlot := 20
        fbeRootKeyWord := 0xFEEDFACE
        vfsNamespaceId := 110
        mvccDbId := 210
        clipboardId := 310
        binderTableId := 410 } = none := by
  decide

theorem witness_attack_add_fifth_profile_rejected :
    addProfile (defaultThreeProfileSystem ++ [guestProfileSlot3])
      { guestProfileSlot3 with
        profileId := 3
        fbeKeySlot := 99
        vfsNamespaceId := 999
        mvccDbId := 999
        clipboardId := 999
        binderTableId := 999 } = none := by
  decide

theorem witness_positive_confirmed_ro_single_file_sharesheet_allowed :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profilePrivateSpace
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.vfs 100) } = .allowShareSheetTransfer := by
  decide

theorem witness_positive_key_manager_own_fbe_key_allowed :
    authorizeBoundResource defaultThreeProfileSystem profilePrivateSpace .keyManager (.fbeKey 12) =
      .allowKeyManagerAccess := by
  decide

theorem witness_positive_same_profile_access_allowed :
    authorizeAccess defaultThreeProfileSystem
      { srcProfileId := profilePrivateSpace
        dstProfileId := profilePrivateSpace
        channel := .vfs
        userConfirmed := false
        readOnly := false
        fileCount := 0
        sharedResource := none } = .allowSameProfile := by
  decide

theorem witness_positive_lock_private_space_state :
    findProfile lockedPrivateSystem profilePrivateSpace =
      some { privateProfile with
        runState := .stoppedLocked
        fbeRootKeyWord := 0
        appsFrozen := true
        notificationsVisible := false
        dsbIshIssued := true
        barrierCount := 1 } ∧
    findProfile lockedPrivateSystem profileOwnerPersonal = some personalProfile ∧
    findProfile lockedPrivateSystem profileWorkManaged = some workProfile := by
  decide

theorem witness_positive_unlock_private_with_auth_and_fresh_key :
    (match unlockProfile lockedPrivateSystem profilePrivateSpace 0x33333333 0xD00D0004 with
     | none => false
     | some unlocked =>
       authorizeAccess unlocked
         { srcProfileId := profileOwnerPersonal
           dstProfileId := profilePrivateSpace
           channel := .shareSheet
           userConfirmed := true
           readOnly := true
           fileCount := 1
           sharedResource := some (.vfs 100) } == .allowShareSheetTransfer) = true := by
  decide

theorem witness_positive_fourth_profile_allowed :
    addProfile defaultThreeProfileSystem guestProfileSlot3 =
      some (defaultThreeProfileSystem ++ [guestProfileSlot3]) := by
  decide

theorem witness_positive_personal_work_share_unaffected_by_private_lock :
    authorizeAccess lockedPrivateSystem
      { srcProfileId := profileOwnerPersonal
        dstProfileId := profileWorkManaged
        channel := .shareSheet
        userConfirmed := true
        readOnly := true
        fileCount := 1
        sharedResource := some (.vfs 100) } = .allowShareSheetTransfer := by
  decide

structure ProfileRecord64 where
  profileId : Nat
  active : Bool
  unlocked : Bool
  appsFrozen : Bool
  fbeRootKeyWord : BitVec 64
  vfsNsId : BitVec 32
  deriving DecidableEq

structure ShareRequest64 where
  srcProfileId : Nat
  dstProfileId : Nat
  userConfirmed : Bool
  readOnly : Bool
  singleFile : Bool
  fileHandle : BitVec 64
  deriving DecidableEq

inductive CrossProfileGateResult64 where
  | allow
  | errProfileNotFound
  | errDestUnavailable
  | errInvalidHandle
  | errDenied
  deriving DecidableEq

def isValidHandleForNs64 (handle : BitVec 64) (nsId : BitVec 32) : Bool :=
  let hi := BitVec.ofNat 32 (handle.toNat >>> 32)
  let lo := handle &&& BitVec.ofNat 64 4294967295
  handle != BitVec.ofNat 64 0 && hi == nsId && lo != BitVec.ofNat 64 0

def evaluateCrossProfileGate64
    (deviceUnlocked : Bool)
    (src dst : ProfileRecord64)
    (channel : AccessChannel)
    (req : ShareRequest64) : CrossProfileGateResult64 :=
  if !deviceUnlocked then
    .errDestUnavailable
  else if !src.active then
    .errProfileNotFound
  else if !dst.active then
    .errDestUnavailable
  else if src.profileId != req.srcProfileId || dst.profileId != req.dstProfileId then
    .errDenied
  else if src.profileId == dst.profileId then
    if !src.unlocked || src.fbeRootKeyWord == BitVec.ofNat 64 0 || src.appsFrozen then
      .errDenied
    else
      .allow
  else if src.vfsNsId == dst.vfsNsId || src.fbeRootKeyWord == dst.fbeRootKeyWord then
    .errDenied
  else
    match channel with
    | .shareSheet =>
      if !src.unlocked || !dst.unlocked then
        .errDestUnavailable
      else if src.fbeRootKeyWord == BitVec.ofNat 64 0 || dst.fbeRootKeyWord == BitVec.ofNat 64 0 then
        .errDestUnavailable
      else if src.appsFrozen || dst.appsFrozen then
        .errDestUnavailable
      else if !req.userConfirmed || !req.readOnly || !req.singleFile then
        .errDenied
      else if !isValidHandleForNs64 req.fileHandle src.vfsNsId then
        .errInvalidHandle
      else
        .allow
    | _ => .errDenied

theorem evaluateCrossProfileGate64_hidden_non_oracle
    (deviceUnlocked : Bool) (hDev : deviceUnlocked = true)
    (src : ProfileRecord64) (hSrc : src.active = true)
    (req : ShareRequest64)
    (hSid : src.profileId = req.srcProfileId)
    (dstAbsent dstLocked : ProfileRecord64)
    (_hDidA : dstAbsent.profileId = req.dstProfileId)
    (hDidL : dstLocked.profileId = req.dstProfileId)
    (_hNeA : src.profileId ≠ dstAbsent.profileId)
    (hNeL : src.profileId ≠ dstLocked.profileId)
    (hDisjL : src.vfsNsId ≠ dstLocked.vfsNsId ∧ src.fbeRootKeyWord ≠ dstLocked.fbeRootKeyWord)
    (hAbs : dstAbsent.active = false)
    (hLckAct : dstLocked.active = true) (hLck : dstLocked.unlocked = false) :
    evaluateCrossProfileGate64 deviceUnlocked src dstAbsent .shareSheet req = .errDestUnavailable ∧
      evaluateCrossProfileGate64 deviceUnlocked src dstLocked .shareSheet req = .errDestUnavailable := by
  have hReqNeL : req.srcProfileId ≠ req.dstProfileId := by omega
  constructor
  · simp [evaluateCrossProfileGate64, hDev, hSrc, hAbs]
  · simp [evaluateCrossProfileGate64, hDev, hSrc, hLckAct, hSid, hDidL, hReqNeL, hDisjL.1, hDisjL.2, hLck]

theorem trackB_private_profiles_exploit_rejections :
    let src : ProfileRecord64 :=
      { profileId := 0, active := true, unlocked := true, appsFrozen := false
        fbeRootKeyWord := BitVec.ofNat 64 0xAAA1, vfsNsId := BitVec.ofNat 32 10 }
    let dstPrivateLocked : ProfileRecord64 :=
      { profileId := 2, active := true, unlocked := false, appsFrozen := true
        fbeRootKeyWord := BitVec.ofNat 64 0, vfsNsId := BitVec.ofNat 32 20 }
    let dstAbsent : ProfileRecord64 :=
      { profileId := 2, active := false, unlocked := false, appsFrozen := true
        fbeRootKeyWord := BitVec.ofNat 64 0, vfsNsId := BitVec.ofNat 32 20 }
    let dstPrivateUnlocked : ProfileRecord64 :=
      { profileId := 2, active := true, unlocked := true, appsFrozen := false
        fbeRootKeyWord := BitVec.ofNat 64 0xBBB2, vfsNsId := BitVec.ofNat 32 20 }
    let goodReq : ShareRequest64 :=
      { srcProfileId := 0, dstProfileId := 2, userConfirmed := true, readOnly := true, singleFile := true
        fileHandle := BitVec.ofNat 64 (10 * 4294967296 + 7) }
    let spoofNsReq : ShareRequest64 :=
      { goodReq with fileHandle := BitVec.ofNat 64 (20 * 4294967296 + 7) }
    evaluateCrossProfileGate64 false src dstPrivateUnlocked .shareSheet goodReq = .errDestUnavailable ∧
      evaluateCrossProfileGate64 true src dstAbsent .shareSheet goodReq = .errDestUnavailable ∧
      evaluateCrossProfileGate64 true src dstPrivateLocked .shareSheet goodReq = .errDestUnavailable ∧
      evaluateCrossProfileGate64 true src dstPrivateUnlocked .shareSheet spoofNsReq = .errInvalidHandle := by
  decide

end BracePocket
