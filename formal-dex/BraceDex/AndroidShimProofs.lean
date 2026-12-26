import BraceDex.ManagedHeapBinder

set_option autoImplicit false

namespace BraceDex

def bionicStubMin : Nat := 1
def bionicStubMax : Nat := 11
def bionicStubMalloc : Nat := 1
def bionicStubFree : Nat := 2
def bionicStubMemcpy : Nat := 3
def bionicStubMemmove : Nat := 4
def bionicStubMemset : Nat := 5
def bionicStubStrlen : Nat := 6
def bionicStubPthreadSelf : Nat := 7
def bionicStubDlopen : Nat := 8
def bionicStubDlsym : Nat := 9
def bionicStubErrno : Nat := 10
def bionicStubAbort : Nat := 11

def maxBionicSyms : Nat := 32
def maxBionicSymLen : Nat := 32
def bionicScratchCap : Nat := 256
def bionicAllocCap : Nat := 32

def errnoEnomem : Int := 12
def errnoEinval : Int := 22
def errnoEnosys : Int := 38

def systemDomain : Nat := 0
def serviceManagerHandle : Nat := 0
def serviceManagerNameHash : BitVec 64 := 0x9C21A9177840CA7B#64
def maxBinderServices : Nat := 16
def maxServicesPerDomain : Nat := 4
def maxBinderCaps : Nat := 64
def maxParcelRing : Nat := 8

def ashmemProtRead : BitVec 32 := 1#32
def ashmemProtWrite : BitVec 32 := 2#32
def ashmemProtExec : BitVec 32 := 4#32
def ashmemProtAll : BitVec 32 := 7#32

inductive JniError where
  | nullHandle
  | invalidHandle
  | staleRef
  | noFrame
  | tableFull
  | aborted
  | crossTable
  deriving DecidableEq, Repr

inductive TouchKind where
  | down
  | up
  | move
  | frame
  | cancel
  | other
  deriving DecidableEq, Repr

inductive MotionAction where
  | down
  | up
  | move
  | cancel
  | ignored
  deriving DecidableEq, Repr

def mapTouchToMotionAction : TouchKind → MotionAction
  | TouchKind.down => MotionAction.down
  | TouchKind.up => MotionAction.up
  | TouchKind.move => MotionAction.move
  | TouchKind.cancel => MotionAction.cancel
  | TouchKind.frame => MotionAction.ignored
  | TouchKind.other => MotionAction.ignored

def validateAndroidSurfaceZ (zOrder : Nat) : Bool :=
  zOrder < zSplitDivider

def validateObjHandleInHeap (heap : List HeapSlot) (h : BitVec 64) :
    Except JniError DecodedHandle :=
  if h == 0#64 then Except.error JniError.nullHandle
  else
    match decodeHandle h with
    | none => Except.error JniError.invalidHandle
    | some dec =>
      match derefSlot heap h with
      | none => Except.error JniError.staleRef
      | some _ => Except.ok dec

structure LocalRefSlot where
  active : Bool
  retired : Bool
  objHandle : BitVec 64
  genEpoch : Nat
  frameDepth : Nat
  deriving DecidableEq, Repr

structure GlobalRefSlot where
  active : Bool
  retired : Bool
  objHandle : BitVec 64
  genEpoch : Nat
  deriving DecidableEq, Repr

structure BionicSymEntry where
  name : String
  stubId : Nat
  deriving DecidableEq, Repr

structure JniEnvRef where
  tableId : Nat
  isGlobal : Bool
  slotIdx : Nat
  genEpoch : Nat
  deriving DecidableEq, Repr

structure JniEnv where
  tableId : Nat
  locals : List LocalRefSlot
  globals : List GlobalRefSlot
  frameDepth : Nat
  syms : List BionicSymEntry
  threadId : BitVec 64
  lastErrno : Int
  aborted : Bool
  stubCalls : Nat
  allocHandles : List (BitVec 64)
  deriving DecidableEq, Repr

def defaultBionicSyms : List BionicSymEntry :=
  [ ⟨"malloc", bionicStubMalloc⟩
  , ⟨"free", bionicStubFree⟩
  , ⟨"memcpy", bionicStubMemcpy⟩
  , ⟨"memmove", bionicStubMemmove⟩
  , ⟨"memset", bionicStubMemset⟩
  , ⟨"strlen", bionicStubStrlen⟩
  , ⟨"pthread_self", bionicStubPthreadSelf⟩
  , ⟨"dlopen", bionicStubDlopen⟩
  , ⟨"dlsym", bionicStubDlsym⟩
  , ⟨"__errno", bionicStubErrno⟩
  , ⟨"abort", bionicStubAbort⟩
  ]

def lookupBionicSym (syms : List BionicSymEntry) (name : String) : Option Nat :=
  match syms.find? (fun e => e.name == name) with
  | none => none
  | some e => some e.stubId

def registerBionicSym (env : JniEnv) (name : String) (stubId : Nat) :
    Option JniEnv :=
  if name.length == 0 || name.length > maxBionicSymLen ||
     stubId < bionicStubMin || stubId > bionicStubMax ||
     env.syms.length ≥ maxBionicSyms then
    none
  else
    some { env with syms := env.syms ++ [⟨name, stubId⟩] }

def mkEmptyJniEnv (tableId : Nat) (threadId : BitVec 64) : JniEnv :=
  { tableId := tableId
  , locals := []
  , globals := []
  , frameDepth := 0
  , syms := defaultBionicSyms
  , threadId := threadId
  , lastErrno := 0
  , aborted := false
  , stubCalls := 0
  , allocHandles := []
  }

def jniEnvPushLocalFrame (env : JniEnv) : Except JniError JniEnv :=
  if env.aborted then Except.error JniError.aborted
  else if env.frameDepth ≥ maxJniFrameDepth then Except.error JniError.tableFull
  else Except.ok { env with frameDepth := env.frameDepth + 1 }

def jniEnvPopLocalFrame (env : JniEnv) : Except JniError JniEnv :=
  if env.aborted then Except.error JniError.aborted
  else if env.frameDepth == 0 then Except.error JniError.noFrame
  else
    let curDepth := env.frameDepth
    let locals' := env.locals.map (fun s =>
      if s.active && !s.retired && s.frameDepth == curDepth then
        { s with active := false, retired := true, objHandle := 0#64 }
      else s)
    Except.ok { env with locals := locals', frameDepth := curDepth - 1 }

def findActiveLocalIdx (locals : List LocalRefSlot) (h : BitVec 64) (depth : Nat) :
    Option (Nat × LocalRefSlot) :=
  let rec go (idx : Nat) : List LocalRefSlot → Option (Nat × LocalRefSlot)
    | [] => none
    | s :: rest =>
      if s.active && !s.retired && s.objHandle == h && s.frameDepth == depth then
        some (idx, s)
      else go (idx + 1) rest
  go 0 locals

def findActiveGlobalIdx (globals : List GlobalRefSlot) (h : BitVec 64) :
    Option (Nat × GlobalRefSlot) :=
  let rec go (idx : Nat) : List GlobalRefSlot → Option (Nat × GlobalRefSlot)
    | [] => none
    | s :: rest =>
      if s.active && !s.retired && s.objHandle == h then
        some (idx, s)
      else go (idx + 1) rest
  go 0 globals

def jniEnvNewLocalRef (env : JniEnv) (heap : List HeapSlot) (objHandle : BitVec 64) :
    Except JniError (JniEnvRef × JniEnv) :=
  if env.aborted then Except.error JniError.aborted
  else
    match validateObjHandleInHeap heap objHandle with
    | Except.error e => Except.error e
    | Except.ok _ =>
      if env.frameDepth == 0 then Except.error JniError.noFrame
      else
        match findActiveLocalIdx env.locals objHandle env.frameDepth with
        | some (idx, s) =>
          Except.ok (⟨env.tableId, false, idx, s.genEpoch⟩, env)
        | none =>
          if env.locals.length ≥ maxJniLocalRefs then Except.error JniError.tableFull
          else
            let idx := env.locals.length
            let slot : LocalRefSlot :=
              { active := true
              , retired := false
              , objHandle := objHandle
              , genEpoch := 1
              , frameDepth := env.frameDepth
              }
            let env' := { env with locals := env.locals ++ [slot] }
            Except.ok (⟨env.tableId, false, idx, 1⟩, env')

def jniEnvNewGlobalRef (env : JniEnv) (heap : List HeapSlot) (objHandle : BitVec 64) :
    Except JniError (JniEnvRef × JniEnv) :=
  if env.aborted then Except.error JniError.aborted
  else
    match validateObjHandleInHeap heap objHandle with
    | Except.error e => Except.error e
    | Except.ok _ =>
      match findActiveGlobalIdx env.globals objHandle with
      | some (idx, s) =>
        Except.ok (⟨env.tableId, true, idx, s.genEpoch⟩, env)
      | none =>
        if env.globals.length ≥ maxJniGlobalRefs then Except.error JniError.tableFull
        else
          let idx := env.globals.length
          let slot : GlobalRefSlot :=
            { active := true
            , retired := false
            , objHandle := objHandle
            , genEpoch := 1
            }
          let env' := { env with globals := env.globals ++ [slot] }
          Except.ok (⟨env.tableId, true, idx, 1⟩, env')

def jniEnvDeleteLocalRef (env : JniEnv) (ref : JniEnvRef) : Except JniError JniEnv :=
  if env.aborted then Except.error JniError.aborted
  else if ref.isGlobal then Except.error JniError.invalidHandle
  else if ref.tableId != env.tableId || ref.genEpoch == 0 then Except.error JniError.crossTable
  else
    match env.locals[ref.slotIdx]? with
    | none => Except.error JniError.staleRef
    | some s =>
      if !s.active || s.retired || s.genEpoch != ref.genEpoch then
        Except.error JniError.staleRef
      else
        let locals' := env.locals.set ref.slotIdx
          { s with active := false, retired := true, objHandle := 0#64, genEpoch := s.genEpoch + 1 }
        Except.ok { env with locals := locals' }

def jniEnvDeleteGlobalRef (env : JniEnv) (ref : JniEnvRef) : Except JniError JniEnv :=
  if env.aborted then Except.error JniError.aborted
  else if !ref.isGlobal then Except.error JniError.invalidHandle
  else if ref.tableId != env.tableId || ref.genEpoch == 0 then Except.error JniError.crossTable
  else
    match env.globals[ref.slotIdx]? with
    | none => Except.error JniError.staleRef
    | some s =>
      if !s.active || s.retired || s.genEpoch != ref.genEpoch then
        Except.error JniError.staleRef
      else
        let globals' := env.globals.set ref.slotIdx
          { s with active := false, retired := true, objHandle := 0#64, genEpoch := s.genEpoch + 1 }
        Except.ok { env with globals := globals' }

def jniEnvResolveObj (env : JniEnv) (heap : List HeapSlot) (ref : JniEnvRef) :
    Except JniError (BitVec 64 × DecodedHandle) :=
  if env.aborted then Except.error JniError.aborted
  else if ref.tableId != env.tableId || ref.genEpoch == 0 then
    Except.error JniError.crossTable
  else if ref.isGlobal then
    match env.globals[ref.slotIdx]? with
    | none => Except.error JniError.staleRef
    | some s =>
      if !s.active || s.retired || s.genEpoch != ref.genEpoch then
        Except.error JniError.staleRef
      else
        match validateObjHandleInHeap heap s.objHandle with
        | Except.error e => Except.error e
        | Except.ok dec => Except.ok (s.objHandle, dec)
  else
    match env.locals[ref.slotIdx]? with
    | none => Except.error JniError.staleRef
    | some s =>
      if !s.active || s.retired || s.genEpoch != ref.genEpoch then
        Except.error JniError.staleRef
      else
        match validateObjHandleInHeap heap s.objHandle with
        | Except.error e => Except.error e
        | Except.ok dec => Except.ok (s.objHandle, dec)

structure BionicDispatchResult where
  ok : Bool
  retVal : Nat
  env : JniEnv
  heap : List HeapSlot
  deriving DecidableEq, Repr

def dispatchBionicStub (env : JniEnv) (heap : List HeapSlot) (backingArraySlots : List Nat)
    (stubId arg0 arg1 arg2 : Nat) (allocObjHandle freeHandle : BitVec 64) : BionicDispatchResult :=
  if env.aborted then
    { ok := false, retVal := 0, env := env, heap := heap }
  else if stubId < bionicStubMin || stubId > bionicStubMax then
    { ok := false, retVal := 0, env := { env with lastErrno := errnoEnosys }, heap := heap }
  else if stubId == bionicStubMalloc then
    if arg0 == 0 || arg0 > 0xFFFFFFFF || env.allocHandles.length ≥ bionicAllocCap then
      { ok := false, retVal := 0, env := { env with lastErrno := errnoEnomem, stubCalls := env.stubCalls + 1 }, heap := heap }
    else
      match validateObjHandleInHeap heap allocObjHandle with
      | Except.error _ =>
        { ok := false, retVal := 0, env := { env with lastErrno := errnoEnomem, stubCalls := env.stubCalls + 1 }, heap := heap }
      | Except.ok _ =>
        { ok := true
        , retVal := allocObjHandle.toNat
        , env := { env with allocHandles := env.allocHandles ++ [allocObjHandle], stubCalls := env.stubCalls + 1 }
        , heap := heap
        }
  else if stubId == bionicStubFree then
    if freeHandle == 0#64 then
      { ok := true, retVal := 0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
    else if !(env.allocHandles.contains freeHandle) then
      { ok := false, retVal := 0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
    else
      match validateObjHandleInHeap heap freeHandle with
      | Except.error _ =>
        { ok := false, retVal := 0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
      | Except.ok dec =>
        if backingArraySlots.contains dec.slotIdx then
          { ok := false, retVal := 0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
        else
          match reclaimSlot heap dec.slotIdx with
          | none =>
            { ok := false, retVal := 0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
          | some heap' =>
            let ah' := env.allocHandles.filter (fun x => x != freeHandle)
            { ok := true, retVal := 0, env := { env with allocHandles := ah', stubCalls := env.stubCalls + 1 }, heap := heap' }
  else if stubId == bionicStubMemcpy || stubId == bionicStubMemmove then
    if arg0 > bionicScratchCap || arg1 > bionicScratchCap ||
       arg2 > bionicScratchCap - arg0 || arg2 > bionicScratchCap - arg1 then
      { ok := false, retVal := 0, env := { env with lastErrno := errnoEinval, stubCalls := env.stubCalls + 1 }, heap := heap }
    else
      { ok := true, retVal := arg0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
  else if stubId == bionicStubMemset then
    if arg0 > bionicScratchCap || arg2 > bionicScratchCap - arg0 then
      { ok := false, retVal := 0, env := { env with lastErrno := errnoEinval, stubCalls := env.stubCalls + 1 }, heap := heap }
    else
      { ok := true, retVal := arg0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
  else if stubId == bionicStubStrlen then
    if arg0 ≥ bionicScratchCap then
      { ok := false, retVal := 0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
    else
      { ok := true, retVal := 0, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
  else if stubId == bionicStubPthreadSelf then
    { ok := true, retVal := env.threadId.toNat, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
  else if stubId == bionicStubDlopen || stubId == bionicStubDlsym then
    { ok := false, retVal := 0, env := { env with lastErrno := errnoEnosys, stubCalls := env.stubCalls + 1 }, heap := heap }
  else if stubId == bionicStubErrno then
    { ok := true, retVal := env.lastErrno.toNat, env := { env with stubCalls := env.stubCalls + 1 }, heap := heap }
  else
    { ok := false, retVal := 0, env := { env with aborted := true, stubCalls := env.stubCalls + 1 }, heap := heap }

theorem validateObjHandleInHeap_null (heap : List HeapSlot) :
    validateObjHandleInHeap heap 0#64 = Except.error JniError.nullHandle := by
  simp [validateObjHandleInHeap]

theorem validateObjHandleInHeap_ok_iff (heap : List HeapSlot) (h : BitVec 64) (dec : DecodedHandle) :
    validateObjHandleInHeap heap h = Except.ok dec ↔
      h ≠ 0#64 ∧ decodeHandle h = some dec ∧ (derefSlot heap h).isSome = true := by
  unfold validateObjHandleInHeap
  by_cases h0 : h == 0#64
  · have heq : h = 0#64 := beq_iff_eq.mp h0
    simp [heq]
  · have hne : h ≠ 0#64 := fun he => h0 (beq_iff_eq.mpr he)
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeHandle h with
    | none => simp
    | some d =>
      cases hds : derefSlot heap h with
      | none => simp
      | some s =>
        simp only [Except.ok.injEq, Option.some.injEq, Option.isSome_some, and_true]
        exact ⟨fun heq => ⟨hne, heq⟩, fun ⟨_, heq⟩ => heq⟩

theorem validateObjHandleInHeap_rejects_after_reclaim
    (heap heap' : List HeapSlot) (h : BitVec 64) (d : DecodedHandle) (oldSlot : HeapSlot)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some oldSlot)
    (hrec : reclaimSlot heap d.slotIdx = some heap') :
    ∀ dec, validateObjHandleInHeap heap' h ≠ Except.ok dec := by
  intro dec hok
  rw [validateObjHandleInHeap_ok_iff] at hok
  have hnone := reclaimSlot_invalidates_old_handle heap heap' h d oldSlot hd hderef hrec
  rw [hnone] at hok
  simp at hok

theorem validateObjHandleInHeap_rejects_after_realloc
    (heap heap' heap'' : List HeapSlot) (h : BitVec 64) (d : DecodedHandle) (oldSlot : HeapSlot)
    (isOld : Bool)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some oldSlot)
    (hrec : reclaimSlot heap d.slotIdx = some heap')
    (halloc : reallocReclaimedSlot heap' d.slotIdx isOld = some heap'') :
    ∀ dec, validateObjHandleInHeap heap'' h ≠ Except.ok dec := by
  intro dec hok
  rw [validateObjHandleInHeap_ok_iff] at hok
  have hnone := reallocReclaimedSlot_still_rejects_old_handle heap heap' heap'' h d oldSlot isOld hd hderef hrec halloc
  rw [hnone] at hok
  simp at hok

theorem jniEnvResolveObj_rejects_reclaimed_heap_slot
    (env : JniEnv) (heap heap' : List HeapSlot) (ref : JniEnvRef)
    (d : DecodedHandle) (oldSlot : HeapSlot) (objH : BitVec 64)
    (hd : decodeHandle objH = some d)
    (hderef : derefSlot heap objH = some oldSlot)
    (hrec : reclaimSlot heap d.slotIdx = some heap')
    (hStored :
      (if ref.isGlobal then
        match env.globals[ref.slotIdx]? with
        | some s => s.objHandle = objH
        | none => True
      else
        match env.locals[ref.slotIdx]? with
        | some s => s.objHandle = objH
        | none => True)) :
    ∀ res, jniEnvResolveObj env heap' ref ≠ Except.ok res := by
  intro res hok
  unfold jniEnvResolveObj at hok
  split at hok
  · contradiction
  · split at hok
    · contradiction
    · split at hok
      · rename_i hglob
        simp only [hglob, ↓reduceIte] at hStored
        cases hslot : env.globals[ref.slotIdx]? with
        | none => simp [hslot] at hok
        | some s =>
          simp only [hslot] at hok hStored
          split at hok
          · contradiction
          · rw [hStored] at hok
            cases hv : validateObjHandleInHeap heap' objH with
            | error e => simp [hv] at hok
            | ok dec => exact validateObjHandleInHeap_rejects_after_reclaim heap heap' objH d oldSlot hd hderef hrec dec hv
      · rename_i hnglob
        simp only [hnglob, Bool.false_eq_true, ↓reduceIte] at hStored
        cases hslot : env.locals[ref.slotIdx]? with
        | none => simp [hslot] at hok
        | some s =>
          simp only [hslot] at hok hStored
          split at hok
          · contradiction
          · rw [hStored] at hok
            cases hv : validateObjHandleInHeap heap' objH with
            | error e => simp [hv] at hok
            | ok dec => exact validateObjHandleInHeap_rejects_after_reclaim heap heap' objH d oldSlot hd hderef hrec dec hv

theorem jniEnvNewLocalRef_rejects_null (env : JniEnv) (heap : List HeapSlot) :
    (jniEnvNewLocalRef env heap 0#64).isOk = false := by
  unfold jniEnvNewLocalRef
  by_cases ha : env.aborted
  · simp [ha]; rfl
  · simp [ha, validateObjHandleInHeap_null]; rfl

theorem jniEnvNewLocalRef_rejects_reclaimed_handle
    (env : JniEnv) (heap heap' : List HeapSlot) (h : BitVec 64)
    (d : DecodedHandle) (oldSlot : HeapSlot)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some oldSlot)
    (hrec : reclaimSlot heap d.slotIdx = some heap') :
    (jniEnvNewLocalRef env heap' h).isOk = false := by
  unfold jniEnvNewLocalRef
  by_cases ha : env.aborted
  · simp [ha]; rfl
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases hv : validateObjHandleInHeap heap' h with
    | error e => rfl
    | ok dec =>
      exfalso
      exact validateObjHandleInHeap_rejects_after_reclaim heap heap' h d oldSlot hd hderef hrec dec hv

theorem jniEnvNewGlobalRef_rejects_reclaimed_handle
    (env : JniEnv) (heap heap' : List HeapSlot) (h : BitVec 64)
    (d : DecodedHandle) (oldSlot : HeapSlot)
    (hd : decodeHandle h = some d)
    (hderef : derefSlot heap h = some oldSlot)
    (hrec : reclaimSlot heap d.slotIdx = some heap') :
    (jniEnvNewGlobalRef env heap' h).isOk = false := by
  unfold jniEnvNewGlobalRef
  by_cases ha : env.aborted
  · simp [ha]; rfl
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases hv : validateObjHandleInHeap heap' h with
    | error e => rfl
    | ok dec =>
      exfalso
      exact validateObjHandleInHeap_rejects_after_reclaim heap heap' h d oldSlot hd hderef hrec dec hv

theorem jniEnvDeleteLocalRef_invalidates_resolve
    (env env' : JniEnv) (heap : List HeapSlot) (ref : JniEnvRef)
    (hdel : jniEnvDeleteLocalRef env ref = Except.ok env') :
    jniEnvResolveObj env' heap ref = Except.error JniError.staleRef := by
  unfold jniEnvDeleteLocalRef at hdel
  split at hdel
  · contradiction
  · split at hdel
    · contradiction
    · split at hdel
      · contradiction
      · rename_i hna hng htable
        cases hs : env.locals[ref.slotIdx]? with
        | none => simp [hs] at hdel
        | some s =>
          simp only [hs] at hdel
          split at hdel
          · contradiction
          · rename_i hact
            simp only [Except.ok.injEq] at hdel
            subst hdel
            have hlt : ref.slotIdx < env.locals.length :=
              List.getElem?_eq_some_iff.mp hs |>.1
            unfold jniEnvResolveObj
            simp only [hna, Bool.false_eq_true, ↓reduceIte, htable, hng, List.getElem?_set_self hlt]
            simp

theorem jniEnvDeleteGlobalRef_invalidates_resolve
    (env env' : JniEnv) (heap : List HeapSlot) (ref : JniEnvRef)
    (hdel : jniEnvDeleteGlobalRef env ref = Except.ok env') :
    jniEnvResolveObj env' heap ref = Except.error JniError.staleRef := by
  unfold jniEnvDeleteGlobalRef at hdel
  split at hdel
  · contradiction
  · split at hdel
    · contradiction
    · split at hdel
      · contradiction
      · rename_i hna hglob htable
        have hgtrue : ref.isGlobal = true := by
          cases hg : ref.isGlobal <;> simp_all
        cases hs : env.globals[ref.slotIdx]? with
        | none => simp [hs] at hdel
        | some s =>
          simp only [hs] at hdel
          split at hdel
          · contradiction
          · simp only [Except.ok.injEq] at hdel
            subst hdel
            have hlt : ref.slotIdx < env.globals.length :=
              List.getElem?_eq_some_iff.mp hs |>.1
            unfold jniEnvResolveObj
            simp only [hna, Bool.false_eq_true, ↓reduceIte, htable, hgtrue, List.getElem?_set_self hlt]
            simp

theorem jniEnvResolveObj_rejects_cross_table
    (env : JniEnv) (heap : List HeapSlot) (ref : JniEnvRef)
    (hne : ref.tableId ≠ env.tableId) (hna : env.aborted = false) :
    jniEnvResolveObj env heap ref = Except.error JniError.crossTable := by
  unfold jniEnvResolveObj
  have hbeq : (ref.tableId != env.tableId) = true := bne_iff_ne.mpr hne
  simp [hna, hbeq]

theorem dispatchBionicStub_aborted_latched
    (env : JniEnv) (heap : List HeapSlot) (backing : List Nat) (stubId arg0 arg1 arg2 : Nat)
    (allocH freeH : BitVec 64) (hab : env.aborted = true) :
    dispatchBionicStub env heap backing stubId arg0 arg1 arg2 allocH freeH =
      { ok := false, retVal := 0, env := env, heap := heap } := by
  simp [dispatchBionicStub, hab]

theorem dispatchBionicStub_abort_sets_latched
    (env : JniEnv) (heap : List HeapSlot) (backing : List Nat) (arg0 arg1 arg2 : Nat)
    (allocH freeH : BitVec 64) (hna : env.aborted = false) :
    (dispatchBionicStub env heap backing bionicStubAbort arg0 arg1 arg2 allocH freeH).env.aborted = true := by
  simp [dispatchBionicStub, hna, bionicStubAbort, bionicStubMin, bionicStubMax,
    bionicStubMalloc, bionicStubFree, bionicStubMemcpy, bionicStubMemmove,
    bionicStubMemset, bionicStubStrlen, bionicStubPthreadSelf,
    bionicStubDlopen, bionicStubDlsym, bionicStubErrno]

theorem dispatchBionicStub_dlopen_enosys
    (env : JniEnv) (heap : List HeapSlot) (backing : List Nat) (arg0 arg1 arg2 : Nat)
    (allocH freeH : BitVec 64) (hna : env.aborted = false) :
    let r := dispatchBionicStub env heap backing bionicStubDlopen arg0 arg1 arg2 allocH freeH
    r.ok = false ∧ r.retVal = 0 ∧ r.env.lastErrno = errnoEnosys := by
  simp [dispatchBionicStub, hna, bionicStubDlopen, bionicStubMin, bionicStubMax,
    bionicStubMalloc, bionicStubFree, bionicStubMemcpy, bionicStubMemmove,
    bionicStubMemset, bionicStubStrlen, bionicStubPthreadSelf, bionicStubDlsym, errnoEnosys]

theorem dispatchBionicStub_memcpy_oob_rejected
    (env : JniEnv) (heap : List HeapSlot) (backing : List Nat) (arg0 arg1 arg2 : Nat)
    (allocH freeH : BitVec 64) (hna : env.aborted = false)
    (hoob : arg0 > bionicScratchCap ∨ arg1 > bionicScratchCap ∨
      arg2 > bionicScratchCap - arg0 ∨ arg2 > bionicScratchCap - arg1) :
    let r := dispatchBionicStub env heap backing bionicStubMemcpy arg0 arg1 arg2 allocH freeH
    r.ok = false ∧ r.env.lastErrno = errnoEinval := by
  have hc : (arg0 > bionicScratchCap || arg1 > bionicScratchCap ||
      arg2 > bionicScratchCap - arg0 || arg2 > bionicScratchCap - arg1) = true := by
    rcases hoob with h1 | h2 | h3 | h4
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]
  simp [dispatchBionicStub, hna, bionicStubMemcpy, bionicStubMin, bionicStubMax,
    bionicStubMalloc, bionicStubFree, hc, errnoEinval]

theorem dispatchBionicStub_memset_fill_byte_valid :
    let env0 := mkEmptyJniEnv 1 99#64
    let r := dispatchBionicStub env0 [] [] bionicStubMemset 0 0xFF 16 0#64 0#64
    r.ok = true ∧ r.retVal = 0 ∧ r.env.lastErrno = 0 := by
  decide

theorem dispatchBionicStub_strlen_oob_preserves_errno (env : JniEnv) (heap : List HeapSlot)
    (backing : List Nat) (start arg1 arg2 : Nat) (allocH freeH : BitVec 64)
    (hna : env.aborted = false) (hoob : start ≥ bionicScratchCap) :
    let r := dispatchBionicStub env heap backing bionicStubStrlen start arg1 arg2 allocH freeH
    r.ok = false ∧ r.env.lastErrno = env.lastErrno := by
  simp [dispatchBionicStub, hna, bionicStubStrlen, bionicStubMin, bionicStubMax,
    bionicStubMalloc, bionicStubFree, bionicStubMemcpy, bionicStubMemmove, bionicStubMemset, hoob]

theorem dispatchBionicStub_free_zero_noop (env : JniEnv) (heap : List HeapSlot)
    (backing : List Nat) (arg0 arg1 arg2 : Nat) (allocH : BitVec 64)
    (hna : env.aborted = false) :
    let r := dispatchBionicStub env heap backing bionicStubFree arg0 arg1 arg2 allocH 0#64
    r.ok = true ∧ r.retVal = 0 ∧ r.heap = heap ∧ r.env.lastErrno = env.lastErrno := by
  simp [dispatchBionicStub, hna, bionicStubFree, bionicStubMin, bionicStubMax, bionicStubMalloc]

theorem dispatchBionicStub_attack_free_backing_array_rejected :
    let heap0 : List HeapSlot :=
      [ { occupied := true, quarantined := false, genEpoch := 1, mteTag := 5,
          isOldGen := false, refChildren := [], marked := false } ]
    let h0 := (encodeHandle 0 1 5).getD 0#64
    let env0 := { mkEmptyJniEnv 1 99#64 with allocHandles := [h0] }
    let r := dispatchBionicStub env0 heap0 [0] bionicStubFree 0 0 0 0#64 h0
    r.ok = false ∧ r.heap = heap0 ∧ r.env.lastErrno = 0 := by
  decide

theorem dispatchBionicStub_attack_double_free_rejected :
    let heap0 : List HeapSlot :=
      [ { occupied := true, quarantined := false, genEpoch := 1, mteTag := 5,
          isOldGen := false, refChildren := [], marked := false } ]
    let h0 := (encodeHandle 0 1 5).getD 0#64
    let env0 := { mkEmptyJniEnv 1 99#64 with allocHandles := [h0] }
    let r1 := dispatchBionicStub env0 heap0 [] bionicStubFree 0 0 0 0#64 h0
    let r2 := dispatchBionicStub r1.env r1.heap [] bionicStubFree 0 0 0 0#64 h0
    r1.ok = true ∧ r2.ok = false ∧ r2.env.lastErrno = env0.lastErrno := by
  decide

theorem jniEnvNewLocalRef_requires_pushed_frame (heap : List HeapSlot) (h : BitVec 64)
    (d : DecodedHandle) (s : HeapSlot)
    (hval : validateObjHandleInHeap heap h = Except.ok d)
    (hunused : derefSlot heap h = some s) :
    let env0 := mkEmptyJniEnv 1 99#64
    jniEnvNewLocalRef env0 heap h = Except.error JniError.noFrame := by
  have _ := hunused
  simp [mkEmptyJniEnv, jniEnvNewLocalRef, hval]

theorem defaultBionicSyms_rejects_execve :
    lookupBionicSym defaultBionicSyms "execve" = none ∧
    lookupBionicSym defaultBionicSyms "mmap" = none ∧
    lookupBionicSym defaultBionicSyms "malloc" = some bionicStubMalloc := by
  decide

theorem androidSurfaceZ_cannot_reach_split_divider :
    validateAndroidSurfaceZ 299 = true ∧
    validateAndroidSurfaceZ zSplitDivider = false ∧
    validateAndroidSurfaceZ zSystemHud = false := by
  decide

theorem mapTouchToMotionAction_exhaustive_safe :
    mapTouchToMotionAction TouchKind.down = MotionAction.down ∧
    mapTouchToMotionAction TouchKind.up = MotionAction.up ∧
    mapTouchToMotionAction TouchKind.move = MotionAction.move ∧
    mapTouchToMotionAction TouchKind.cancel = MotionAction.cancel ∧
    mapTouchToMotionAction TouchKind.frame = MotionAction.ignored ∧
    mapTouchToMotionAction TouchKind.other = MotionAction.ignored := by
  decide

inductive AppLifecycleState where
  | foreground
  | background
  | terminated
  | invalid
  deriving DecidableEq, Repr

inductive PermMode where
  | denied
  | oneTime
  | whileInUse
  deriving DecidableEq, Repr

structure InstalledAppRec where
  appId : Nat
  permEpoch : Nat
  keystoreRevokePending : Bool
  quarantineActive : Bool
  deriving DecidableEq, Repr

structure PermLeaseRec where
  active : Bool
  appId : Nat
  perm : Nat
  permEpoch : Nat
  mode : PermMode
  consumed : Bool
  suspended : Bool
  leaseId : Nat
  fgOnly : Bool
  deriving DecidableEq, Repr

structure PickerFileCapRec where
  valid : Bool
  capId : Nat
  ownerAppId : Nat
  inodeId : Nat
  grantGen : Nat
  canWrite : Bool
  deriving DecidableEq, Repr

structure LocalPkgPermState where
  apps : List InstalledAppRec
  leases : List PermLeaseRec
  pickerCaps : List PickerFileCapRec
  appStates : List (Nat × AppLifecycleState)
  deriving DecidableEq, Repr

def lookupInstalledApp (pkg : LocalPkgPermState) (appId : Nat) : Option InstalledAppRec :=
  pkg.apps.find? (fun a => a.appId == appId)

def lookupAppState (pkg : LocalPkgPermState) (appId : Nat) : AppLifecycleState :=
  match pkg.appStates.find? (fun p => p.1 == appId) with
  | none => AppLifecycleState.invalid
  | some p => p.2

def revokeAppLeases (leases : List PermLeaseRec) (appId : Nat) : List PermLeaseRec :=
  leases.map (fun l => if l.appId == appId then { l with active := false, consumed := true } else l)

def authorizePickerTableAccess (caps : List PickerFileCapRec)
    (capId appId inodeId grantGen : Nat) (needWrite : Bool) : Bool :=
  caps.any (fun c =>
    c.valid && c.capId == capId && c.ownerAppId == appId &&
    c.inodeId == inodeId && c.grantGen == grantGen &&
    (!needWrite || c.canWrite))

def checkOrConsumePerm (pkg : LocalPkgPermState) (appId perm leaseId reqEpoch : Nat) :
    Bool × LocalPkgPermState :=
  let st := lookupAppState pkg appId
  if st == AppLifecycleState.terminated || st == AppLifecycleState.invalid then
    (false, { pkg with leases := revokeAppLeases pkg.leases appId })
  else
    match lookupInstalledApp pkg appId with
    | none => (false, pkg)
    | some app =>
      if app.keystoreRevokePending || app.quarantineActive || app.permEpoch != reqEpoch then
        (false, pkg)
      else
        let rec go (seen : Bool) : List PermLeaseRec → Bool × List PermLeaseRec
          | [] => (seen, [])
          | l :: rest =>
            if !seen && l.active && l.appId == appId && l.perm == perm &&
               l.leaseId == leaseId && l.permEpoch == reqEpoch &&
               !l.suspended && !l.consumed && l.mode != PermMode.denied &&
               (!l.fgOnly || st == AppLifecycleState.foreground) then
              let l' := if l.mode == PermMode.oneTime then { l with consumed := true } else l
              let (_, rest') := go true rest
              (true, l' :: rest')
            else
              let (ok, rest') := go seen rest
              (ok, l :: rest')
        let (ok, leases') := go false pkg.leases
        (ok, { pkg with leases := leases' })

def validateAshmemProtBv (prot : BitVec 32) : Bool :=
  (prot &&& ~~~ashmemProtAll) == 0#32 &&
  (prot &&& (ashmemProtWrite ||| ashmemProtExec)) != (ashmemProtWrite ||| ashmemProtExec)

structure BinderServiceRec where
  handle : Nat
  ownerDomain : Nat
  epoch : Nat
  dead : Bool
  deriving DecidableEq, Repr

structure BinderCapRec where
  valid : Bool
  capId : Nat
  ownerDomain : Nat
  epoch : Nat
  revoked : Bool
  inodeId : Nat
  ownerAppId : Nat
  requiresPickerAuth : Bool
  grantedProt : BitVec 32
  deriving DecidableEq, Repr

structure ParcelItem where
  targetHandle : Nat
  targetEpoch : Nat
  capIds : List Nat
  protFlags : BitVec 32
  sizeBytes : Nat
  senderDomain : Nat
  senderAppId : Nat
  pickerAuth : Bool
  isAshmem : Bool
  deriving DecidableEq, Repr

structure BinderRouterState where
  services : List BinderServiceRec
  domainApps : List (Nat × Nat)
  caps : List BinderCapRec
  pickerCaps : List PickerFileCapRec
  parcelRing : List ParcelItem
  deathNotifs : Nat
  nextServiceEpoch : Nat
  nextCapEpoch : Nat
  deriving DecidableEq, Repr

inductive BinderError where
  | mustUseScoped
  | domainAppMismatch
  | appTerminated
  | keystoreRevoked
  | parcelBounds
  | ringFull
  | ashmemWxViolation
  | serviceDeadOrMissing
  | capInvalidOrRevoked
  | dupCapId
  | pickerUnauthorized
  | permDenied
  | serviceCapExceeded
  deriving DecidableEq, Repr

def domainBoundApp (rt : BinderRouterState) (domainId : Nat) : Option Nat :=
  match rt.domainApps.find? (fun p => p.1 == domainId) with
  | none => none
  | some p => some p.2

def domainHasBoundApp (rt : BinderRouterState) (domainId : Nat) : Bool :=
  (domainBoundApp rt domainId).isSome

def liveDomainServiceCount (rt : BinderRouterState) (domainId : Nat) : Nat :=
  (rt.services.filter (fun s => !s.dead && s.ownerDomain == domainId)).length

def bindDomainApp (rt : BinderRouterState) (domainId appId : Nat) : BinderRouterState :=
  let cleaned := rt.domainApps.filter (fun p => p.1 != domainId)
  { rt with domainApps := (domainId, appId) :: cleaned }

def registerService (rt : BinderRouterState) (handle ownerDomain : Nat) :
    Except BinderError BinderRouterState :=
  if rt.services.length ≥ maxBinderServices then
    Except.error BinderError.serviceCapExceeded
  else if ownerDomain != systemDomain &&
          liveDomainServiceCount rt ownerDomain ≥ maxServicesPerDomain then
    Except.error BinderError.serviceCapExceeded
  else
    let ep := rt.nextServiceEpoch
    let svc : BinderServiceRec := ⟨handle, ownerDomain, ep, false⟩
    Except.ok { rt with services := rt.services ++ [svc], nextServiceEpoch := ep + 1 }

def notifyBinderDeath (rt : BinderRouterState) (handle epoch : Nat) : BinderRouterState :=
  let services' := rt.services.map (fun s =>
    if !s.dead && s.handle == handle && s.epoch == epoch then { s with dead := true } else s)
  let ring' := rt.parcelRing.filter (fun p =>
    !(p.targetHandle == handle && p.targetEpoch == epoch))
  { rt with services := services', parcelRing := ring', deathNotifs := rt.deathNotifs + 1 }

def registerPickerCapForBinder (rt : BinderRouterState) (c : PickerFileCapRec) : BinderRouterState :=
  { rt with pickerCaps := c :: rt.pickerCaps.filter (fun x => x.capId != c.capId) }

def syncPickerRevocations (rt : BinderRouterState) (pkg : LocalPkgPermState) : BinderRouterState :=
  let pCaps' := rt.pickerCaps.filter (fun rc =>
    pkg.pickerCaps.any (fun pc =>
      pc.valid && pc.capId == rc.capId && pc.ownerAppId == rc.ownerAppId &&
      pc.inodeId == rc.inodeId && pc.grantGen == rc.grantGen))
  let caps' := rt.caps.map (fun bc =>
    if bc.valid && bc.requiresPickerAuth then
      let stillValid := pCaps'.any (fun rc =>
        rc.valid && rc.capId == bc.capId && rc.ownerAppId == bc.ownerAppId &&
        rc.inodeId == bc.inodeId && rc.grantGen == bc.epoch)
      if stillValid then bc else { bc with revoked := true }
    else bc)
  { rt with pickerCaps := pCaps', caps := caps' }

def allCapsUnique : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allCapsUnique xs

def validateParcelCap (rt : BinderRouterState) (pkg : LocalPkgPermState)
    (parcel : ParcelItem) (capEpoch : Nat) (cid : Nat) : Except BinderError Unit :=
  match rt.caps.find? (fun c => c.valid && c.capId == cid) with
  | none => Except.error BinderError.capInvalidOrRevoked
  | some c =>
    if c.revoked || c.epoch != capEpoch || c.ownerAppId != parcel.senderAppId then
      Except.error BinderError.capInvalidOrRevoked
    else if parcel.isAshmem && !validateAshmemProtBv (c.grantedProt ||| parcel.protFlags) then
      Except.error BinderError.ashmemWxViolation
    else if c.requiresPickerAuth then
      let needWrite := parcel.isAshmem && ((parcel.protFlags &&& ashmemProtWrite) != 0#32)
      let routerOk := authorizePickerTableAccess rt.pickerCaps cid parcel.senderAppId c.inodeId capEpoch needWrite
      let pkgOk := authorizePickerTableAccess pkg.pickerCaps cid parcel.senderAppId c.inodeId capEpoch needWrite
      if !routerOk || !pkgOk then Except.error BinderError.pickerUnauthorized
      else Except.ok ()
    else
      Except.ok ()

def validateAllParcelCaps (rt : BinderRouterState) (pkg : LocalPkgPermState)
    (parcel : ParcelItem) (capEpoch : Nat) : List Nat → Except BinderError Unit
  | [] => Except.ok ()
  | cid :: rest =>
    match validateParcelCap rt pkg parcel capEpoch cid with
    | Except.error e => Except.error e
    | Except.ok () => validateAllParcelCaps rt pkg parcel capEpoch rest

def validateRawParcelCap (rt : BinderRouterState) (parcel : ParcelItem)
    (capEpoch : Nat) (cid : Nat) : Except BinderError Unit :=
  match rt.caps.find? (fun c => c.valid && c.capId == cid) with
  | none => Except.error BinderError.capInvalidOrRevoked
  | some c =>
    if c.revoked || c.epoch != capEpoch || c.ownerDomain != parcel.senderDomain then
      Except.error BinderError.capInvalidOrRevoked
    else if c.requiresPickerAuth then
      Except.error BinderError.pickerUnauthorized
    else if parcel.isAshmem && !validateAshmemProtBv (c.grantedProt ||| parcel.protFlags) then
      Except.error BinderError.ashmemWxViolation
    else
      Except.ok ()

def validateAllRawParcelCaps (rt : BinderRouterState) (parcel : ParcelItem)
    (capEpoch : Nat) : List Nat → Except BinderError Unit
  | [] => Except.ok ()
  | cid :: rest =>
    match validateRawParcelCap rt parcel capEpoch cid with
    | Except.error e => Except.error e
    | Except.ok () => validateAllRawParcelCaps rt parcel capEpoch rest

def transactParcel (rt : BinderRouterState) (parcel : ParcelItem) (capEpoch : Nat) :
    Except BinderError BinderRouterState :=
  if parcel.senderDomain != systemDomain && domainHasBoundApp rt parcel.senderDomain then
    Except.error BinderError.mustUseScoped
  else if parcel.sizeBytes > maxParcelBytes || parcel.capIds.length > maxParcelCaps ||
          parcel.targetEpoch == 0 then
    Except.error BinderError.parcelBounds
  else if (if parcel.isAshmem then parcel.capIds.isEmpty || !validateAshmemProtBv parcel.protFlags
           else parcel.protFlags != 0#32) then
    Except.error BinderError.ashmemWxViolation
  else if rt.parcelRing.length ≥ maxParcelRing then
    Except.error BinderError.ringFull
  else if !rt.services.any (fun s => !s.dead && s.handle == parcel.targetHandle && s.epoch == parcel.targetEpoch) then
    Except.error BinderError.serviceDeadOrMissing
  else if !allCapsUnique parcel.capIds then
    Except.error BinderError.dupCapId
  else
    match validateAllRawParcelCaps rt parcel capEpoch parcel.capIds with
    | Except.error e => Except.error e
    | Except.ok () =>
      let caps' :=
        if parcel.isAshmem then
          rt.caps.map (fun c =>
            if c.valid && parcel.capIds.contains c.capId then
              { c with grantedProt := c.grantedProt ||| parcel.protFlags }
            else c)
        else rt.caps
      Except.ok { rt with caps := caps', parcelRing := rt.parcelRing ++ [{ parcel with pickerAuth := false }] }

def transactParcelScoped (rt : BinderRouterState) (pkg : LocalPkgPermState)
    (parcel : ParcelItem) (requiredPerm leaseId reqEpoch capEpoch : Nat) :
    Except BinderError (BinderRouterState × LocalPkgPermState) :=
  if domainBoundApp rt parcel.senderDomain != some parcel.senderAppId then
    Except.error BinderError.domainAppMismatch
  else
    let st := lookupAppState pkg parcel.senderAppId
    if st == AppLifecycleState.terminated || st == AppLifecycleState.invalid then
      Except.error BinderError.appTerminated
    else if parcel.sizeBytes > maxParcelBytes || parcel.capIds.length > maxParcelCaps ||
            parcel.targetEpoch == 0 then
      Except.error BinderError.parcelBounds
    else if rt.parcelRing.length ≥ maxParcelRing then
      Except.error BinderError.ringFull
    else if (if parcel.isAshmem then parcel.capIds.isEmpty || !validateAshmemProtBv parcel.protFlags
             else parcel.protFlags != 0#32) then
      Except.error BinderError.ashmemWxViolation
    else
      match lookupInstalledApp pkg parcel.senderAppId with
      | none => Except.error BinderError.appTerminated
      | some app =>
        if app.keystoreRevokePending || app.quarantineActive then
          Except.error BinderError.keystoreRevoked
        else if !rt.services.any (fun s => !s.dead && s.handle == parcel.targetHandle && s.epoch == parcel.targetEpoch) then
          Except.error BinderError.serviceDeadOrMissing
        else if !allCapsUnique parcel.capIds then
          Except.error BinderError.dupCapId
        else
          match validateAllParcelCaps rt pkg parcel capEpoch parcel.capIds with
          | Except.error e => Except.error e
          | Except.ok () =>
            let (permOk, pkg') :=
              if requiredPerm == 0 then (true, pkg)
              else checkOrConsumePerm pkg parcel.senderAppId requiredPerm leaseId reqEpoch
            if !permOk then Except.error BinderError.permDenied
            else
              let caps' :=
                if parcel.isAshmem then
                  rt.caps.map (fun c =>
                    if c.valid && parcel.capIds.contains c.capId then
                      { c with grantedProt := c.grantedProt ||| parcel.protFlags }
                    else c)
                else rt.caps
              let pickerUsed := parcel.capIds.any (fun cid =>
                rt.caps.any (fun c => c.valid && c.capId == cid && c.requiresPickerAuth))
              let p' := { parcel with pickerAuth := pickerUsed }
              Except.ok ({ rt with caps := caps', parcelRing := rt.parcelRing ++ [p'] }, pkg')

def popParcel (rt : BinderRouterState) : Option (ParcelItem × BinderRouterState) :=
  match rt.parcelRing with
  | [] => none
  | p :: rest => some (p, { rt with parcelRing := rest })

theorem validateAshmemProtBv_rejects_wx :
    validateAshmemProtBv (ashmemProtWrite ||| ashmemProtExec) = false ∧
    validateAshmemProtBv ashmemProtAll = false ∧
    validateAshmemProtBv 8#32 = false ∧
    validateAshmemProtBv (ashmemProtRead ||| ashmemProtExec) = true ∧
    validateAshmemProtBv (ashmemProtRead ||| ashmemProtWrite) = true := by
  decide

theorem transactParcel_blocked_for_bound_app_domain
    (rt : BinderRouterState) (parcel : ParcelItem) (capEpoch : Nat)
    (hnonSys : parcel.senderDomain ≠ systemDomain)
    (hbound : domainHasBoundApp rt parcel.senderDomain = true) :
    transactParcel rt parcel capEpoch = Except.error BinderError.mustUseScoped := by
  have hns : (parcel.senderDomain != systemDomain) = true := bne_iff_ne.mpr hnonSys
  simp [transactParcel, hns, hbound]

theorem transactParcelScoped_rejects_terminated_app
    (rt : BinderRouterState) (pkg : LocalPkgPermState) (parcel : ParcelItem)
    (requiredPerm leaseId reqEpoch capEpoch : Nat)
    (hterm : lookupAppState pkg parcel.senderAppId = AppLifecycleState.terminated) :
    (transactParcelScoped rt pkg parcel requiredPerm leaseId reqEpoch capEpoch).isOk = false := by
  unfold transactParcelScoped
  cases (domainBoundApp rt parcel.senderDomain != some parcel.senderAppId) with
  | true => simp only [↓reduceIte]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hterm]
    rfl

theorem transactParcelScoped_rejects_keystore_revoke_pending
    (rt : BinderRouterState) (pkg : LocalPkgPermState) (parcel : ParcelItem)
    (requiredPerm leaseId reqEpoch capEpoch : Nat) (app : InstalledAppRec)
    (hfound : lookupInstalledApp pkg parcel.senderAppId = some app)
    (hrev : app.keystoreRevokePending = true) :
    (transactParcelScoped rt pkg parcel requiredPerm leaseId reqEpoch capEpoch).isOk = false := by
  unfold transactParcelScoped
  cases (domainBoundApp rt parcel.senderDomain != some parcel.senderAppId) with
  | true => simp only [↓reduceIte]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (lookupAppState pkg parcel.senderAppId == AppLifecycleState.terminated ||
        lookupAppState pkg parcel.senderAppId == AppLifecycleState.invalid) with
    | true => simp only [↓reduceIte]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases (parcel.sizeBytes > maxParcelBytes || parcel.capIds.length > maxParcelCaps ||
          parcel.targetEpoch == 0) with
      | true => simp only [↓reduceIte]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : rt.parcelRing.length ≥ maxParcelRing
        · simp only [h4, ↓reduceIte]; rfl
        · simp only [h4, ↓reduceIte]
          cases (if parcel.isAshmem then parcel.capIds.isEmpty || !validateAshmemProtBv parcel.protFlags
              else parcel.protFlags != 0#32) with
          | true => simp only [↓reduceIte]; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hfound]
            have hkr : (app.keystoreRevokePending || app.quarantineActive) = true := by
              simp [hrev]
            simp only [hkr, ↓reduceIte]; rfl

theorem transactParcelScoped_invalid_cap_preserves_pkg_leases
    (rt : BinderRouterState) (pkg : LocalPkgPermState) (parcel : ParcelItem)
    (requiredPerm leaseId reqEpoch capEpoch : Nat) (err : BinderError)
    (hcapErr : validateAllParcelCaps rt pkg parcel capEpoch parcel.capIds = Except.error err) :
    ∀ res, transactParcelScoped rt pkg parcel requiredPerm leaseId reqEpoch capEpoch ≠ Except.ok res := by
  intro res hok
  unfold transactParcelScoped at hok
  by_cases h1 : (domainBoundApp rt parcel.senderDomain != some parcel.senderAppId) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hok; cases hok
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hok; dsimp only at hok
    by_cases h2 : (lookupAppState pkg parcel.senderAppId == AppLifecycleState.terminated ||
        lookupAppState pkg parcel.senderAppId == AppLifecycleState.invalid) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hok; cases hok
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hok
      by_cases h3 : (parcel.sizeBytes > maxParcelBytes || parcel.capIds.length > maxParcelCaps ||
          parcel.targetEpoch == 0) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hok; cases hok
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hok
        by_cases h4 : rt.parcelRing.length ≥ maxParcelRing
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)] at hok; cases hok
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)] at hok
          by_cases h5 : (if parcel.isAshmem then parcel.capIds.isEmpty || !validateAshmemProtBv parcel.protFlags
              else parcel.protFlags != 0#32) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)] at hok; cases hok
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h5)] at hok
            cases hlu : lookupInstalledApp pkg parcel.senderAppId with
            | none => rw [hlu] at hok; cases hok
            | some app =>
              rw [hlu] at hok; dsimp only at hok
              by_cases h6 : (app.keystoreRevokePending || app.quarantineActive) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)] at hok; cases hok
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)] at hok
                by_cases h7 : (!rt.services.any fun s =>
                    !s.dead && s.handle == parcel.targetHandle && s.epoch == parcel.targetEpoch) = true
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h7)] at hok; cases hok
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h7)] at hok
                  by_cases h8 : (!allCapsUnique parcel.capIds) = true
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)] at hok; cases hok
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false h8)] at hok
                    rw [hcapErr] at hok; cases hok

theorem registerService_rejects_fifth_domain_service
    (rt : BinderRouterState) (handle ownerDomain : Nat)
    (hnonSys : ownerDomain ≠ systemDomain)
    (hfull : liveDomainServiceCount rt ownerDomain ≥ maxServicesPerDomain) :
    registerService rt handle ownerDomain = Except.error BinderError.serviceCapExceeded := by
  unfold registerService
  have hne : (ownerDomain != systemDomain) = true := bne_iff_ne.mpr hnonSys
  split
  · rfl
  · split
    · rfl
    · rename_i hneg
      exfalso
      apply hneg
      simp [hne, hfull]

theorem notifyBinderDeath_purges_matching_parcels
    (rt : BinderRouterState) (handle epoch : Nat) :
    let rt' := notifyBinderDeath rt handle epoch
    (∀ p ∈ rt'.parcelRing, !(p.targetHandle == handle && p.targetEpoch == epoch) = true) ∧
    rt'.deathNotifs = rt.deathNotifs + 1 := by
  refine ⟨?_, rfl⟩
  intro p hp
  have hf := List.mem_filter.mp hp
  exact hf.2

theorem notifyBinderDeath_marks_service_dead
    (rt : BinderRouterState) (handle epoch : Nat) :
    ∀ s ∈ (notifyBinderDeath rt handle epoch).services,
      s.handle == handle && s.epoch == epoch → s.dead = true := by
  intro s hs hmatch
  have hm := List.mem_map.mp hs
  obtain ⟨s0, _, rfl⟩ := hm
  by_cases hd : !s0.dead && s0.handle == handle && s0.epoch == epoch
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hmatch ⊢
    cases hd0 : s0.dead with
    | true => rfl
    | false =>
      simp only [hd0, Bool.not_false, Bool.true_and, hmatch] at hd
      simp at hd

theorem syncPickerRevocations_marks_removed_picker_cap_revoked
    (rt : BinderRouterState) (pkg : LocalPkgPermState) (bc : BinderCapRec)
    (hbc : bc ∈ rt.caps) (hvalid : bc.valid = true) (hreq : bc.requiresPickerAuth = true)
    (hgone : ¬ pkg.pickerCaps.any (fun pc =>
      pc.valid && pc.capId == bc.capId && pc.ownerAppId == bc.ownerAppId &&
      pc.inodeId == bc.inodeId && pc.grantGen == bc.epoch) = true) :
    ∃ bc' ∈ (syncPickerRevocations rt pkg).caps,
      bc'.capId = bc.capId ∧ bc'.revoked = true := by
  refine ⟨{ bc with revoked := true }, ?_, rfl, rfl⟩
  unfold syncPickerRevocations
  refine List.mem_map.mpr ⟨bc, hbc, ?_⟩
  simp only [hvalid, hreq, Bool.and_self, ↓reduceIte]
  have hnone : ((rt.pickerCaps.filter (fun rc =>
      pkg.pickerCaps.any (fun pc =>
        pc.valid && pc.capId == rc.capId && pc.ownerAppId == rc.ownerAppId &&
        pc.inodeId == rc.inodeId && pc.grantGen == rc.grantGen))).any (fun rc =>
      rc.valid && rc.capId == bc.capId && rc.ownerAppId == bc.ownerAppId &&
      rc.inodeId == bc.inodeId && rc.grantGen == bc.epoch)) = false := by
    cases h : ((rt.pickerCaps.filter (fun rc =>
        pkg.pickerCaps.any (fun pc =>
          pc.valid && pc.capId == rc.capId && pc.ownerAppId == rc.ownerAppId &&
          pc.inodeId == rc.inodeId && pc.grantGen == rc.grantGen))).any (fun rc =>
        rc.valid && rc.capId == bc.capId && rc.ownerAppId == bc.ownerAppId &&
        rc.inodeId == bc.inodeId && rc.grantGen == bc.epoch)) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨rc, hrcF, hrcM⟩ := List.any_eq_true.mp h
      have hrcIn := (List.mem_filter.mp hrcF).2
      obtain ⟨pc, hpcIn, hpcM⟩ := List.any_eq_true.mp hrcIn
      simp only [Bool.and_eq_true, beq_iff_eq] at hrcM hpcM
      apply hgone
      refine List.any_eq_true.mpr ⟨pc, hpcIn, ?_⟩
      simp [hpcM.1.1.1.1, hpcM.1.1.1.2, hrcM.1.1.1.2, hpcM.1.1.2, hrcM.1.1.2,
        hpcM.1.2, hrcM.1.2, hpcM.2, hrcM.2]
  simp [hnone]

theorem transactParcelScoped_attack_cumulative_wx_rejected :
    let cap : BinderCapRec :=
      ⟨true, 7, 1, 1, false, 99, 42, false, ashmemProtRead ||| ashmemProtWrite⟩
    let svc : BinderServiceRec := ⟨10, 0, 1, false⟩
    let rt : BinderRouterState :=
      ⟨[svc], [(1, 42)], [cap], [], [], 0, 2, 2⟩
    let app : InstalledAppRec := ⟨42, 1, false, false⟩
    let lease : PermLeaseRec := ⟨true, 42, 3, 1, PermMode.oneTime, false, false, 5, false⟩
    let pkg : LocalPkgPermState := ⟨[app], [lease], [], [(42, AppLifecycleState.foreground)]⟩
    let parcel : ParcelItem := ⟨10, 1, [7], ashmemProtExec, 64, 1, 42, false, true⟩
    transactParcelScoped rt pkg parcel 3 5 1 1 = Except.error BinderError.ashmemWxViolation := by
  rfl

theorem transactParcelScoped_attack_invalid_cap_keeps_oneTime_lease :
    let cap : BinderCapRec := ⟨true, 7, 1, 1, true, 99, 42, false, ashmemProtRead⟩
    let svc : BinderServiceRec := ⟨10, 0, 1, false⟩
    let rt : BinderRouterState := ⟨[svc], [(1, 42)], [cap], [], [], 0, 2, 2⟩
    let app : InstalledAppRec := ⟨42, 1, false, false⟩
    let lease : PermLeaseRec := ⟨true, 42, 3, 1, PermMode.oneTime, false, false, 5, false⟩
    let pkg : LocalPkgPermState := ⟨[app], [lease], [], [(42, AppLifecycleState.foreground)]⟩
    let parcel : ParcelItem := ⟨10, 1, [7], ashmemProtRead, 64, 1, 42, false, true⟩
    (transactParcelScoped rt pkg parcel 3 5 1 1).isOk = false ∧
    (checkOrConsumePerm pkg 42 3 5 1).1 = true := by
  exact ⟨rfl, rfl⟩

theorem transactParcelScoped_attack_picker_revoke_blocks_parcel :
    let pCap : PickerFileCapRec := ⟨true, 12, 42, 777, 3, false⟩
    let cap : BinderCapRec := ⟨true, 12, 1, 3, false, 777, 42, true, ashmemProtRead⟩
    let svc : BinderServiceRec := ⟨10, 0, 1, false⟩
    let rt : BinderRouterState := ⟨[svc], [(1, 42)], [cap], [pCap], [], 0, 2, 4⟩
    let pkgRevoked : LocalPkgPermState := ⟨[⟨42, 1, false, false⟩], [], [], [(42, AppLifecycleState.foreground)]⟩
    let rtSynced := syncPickerRevocations rt pkgRevoked
    let parcel : ParcelItem := ⟨10, 1, [12], ashmemProtRead, 64, 1, 42, false, true⟩
    transactParcelScoped rtSynced pkgRevoked parcel 0 0 1 3 = Except.error BinderError.capInvalidOrRevoked := by
  rfl

theorem transactParcel_attack_ashmem_empty_caps_and_nonashmem_prot :
    let svc : BinderServiceRec := ⟨10, 0, 1, false⟩
    let cap : BinderCapRec := ⟨true, 12, 2, 1, false, 777, 0, true, ashmemProtRead⟩
    let rt : BinderRouterState := ⟨[svc], [], [cap], [], [], 0, 2, 2⟩
    let emptyAshmem : ParcelItem := ⟨10, 1, [], ashmemProtRead, 64, 2, 0, false, true⟩
    let nonAshmemProt : ParcelItem := ⟨10, 1, [], ashmemProtRead, 64, 2, 0, false, false⟩
    let pickerRaw : ParcelItem := ⟨10, 1, [12], ashmemProtRead, 64, 2, 0, false, true⟩
    transactParcel rt emptyAshmem 1 = Except.error BinderError.ashmemWxViolation ∧
    transactParcel rt nonAshmemProt 1 = Except.error BinderError.ashmemWxViolation ∧
    transactParcel rt pickerRaw 1 = Except.error BinderError.pickerUnauthorized := by
  exact ⟨rfl, rfl, rfl⟩

theorem jniEnvPopLocalFrame_retires_current_frame_locals
    (env env' : JniEnv) (heap : List HeapSlot) (ref : JniEnvRef) (s : LocalRefSlot)
    (hpop : jniEnvPopLocalFrame env = Except.ok env')
    (hnotglob : ref.isGlobal = false)
    (htab : ref.tableId = env.tableId) (hgen : ref.genEpoch ≠ 0)
    (hslot : env.locals[ref.slotIdx]? = some s)
    (hactive : s.active = true) (hnret : s.retired = false)
    (hdepth : s.frameDepth = env.frameDepth) :
    jniEnvResolveObj env' heap ref = Except.error JniError.staleRef := by
  unfold jniEnvPopLocalFrame at hpop
  by_cases ha : env.aborted
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hpop; cases hpop
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)] at hpop
    by_cases hd0 : (env.frameDepth == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at hpop; cases hpop
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at hpop
      simp only [Except.ok.injEq] at hpop
      subst hpop
      have htabf : (ref.tableId != env.tableId || ref.genEpoch == 0) = false := by
        simp [htab, hgen]
      unfold jniEnvResolveObj
      simp only [ha, Bool.false_eq_true, ↓reduceIte, htabf, hnotglob, List.getElem?_map, hslot]
      simp [hactive, hnret, hdepth]

theorem bindDomainApp_binds_and_blocks_raw_transact
    (rt : BinderRouterState) (dom app : Nat) (parcel : ParcelItem) (capEpoch : Nat)
    (hnonSys : dom ≠ systemDomain) (hdom : parcel.senderDomain = dom) :
    let rt' := bindDomainApp rt dom app
    domainBoundApp rt' dom = some app ∧
    transactParcel rt' parcel capEpoch = Except.error BinderError.mustUseScoped := by
  have h1 : domainBoundApp (bindDomainApp rt dom app) dom = some app := by
    simp [bindDomainApp, domainBoundApp]
  have h2 : domainHasBoundApp (bindDomainApp rt dom app) parcel.senderDomain = true := by
    simp [domainHasBoundApp, hdom, h1]
  exact ⟨h1, transactParcel_blocked_for_bound_app_domain (bindDomainApp rt dom app) parcel capEpoch
    (hdom ▸ hnonSys) h2⟩

theorem popParcel_fifo (rt : BinderRouterState) (p : ParcelItem) (rest : List ParcelItem)
    (hring : rt.parcelRing = p :: rest) :
    popParcel rt = some (p, { rt with parcelRing := rest }) := by
  simp [popParcel, hring]

theorem dispatchBionicStub_malloc_rejects_zero_and_oversize
    (env : JniEnv) (heap : List HeapSlot) (backing : List Nat) (sz arg1 arg2 : Nat)
    (allocH freeH : BitVec 64)
    (hna : env.aborted = false) (hbad : sz = 0 ∨ sz > 0xFFFFFFFF) :
    let r := dispatchBionicStub env heap backing bionicStubMalloc sz arg1 arg2 allocH freeH
    r.ok = false ∧ r.retVal = 0 ∧ r.env.lastErrno = errnoEnomem := by
  have hcond : (sz == 0 || sz > 0xFFFFFFFF || env.allocHandles.length ≥ bionicAllocCap) = true := by
    rcases hbad with rfl | hgt
    · simp
    · simp [hgt]
  simp [dispatchBionicStub, hna, bionicStubMalloc, bionicStubMin, bionicStubMax, hcond, errnoEnomem]

end BraceDex
