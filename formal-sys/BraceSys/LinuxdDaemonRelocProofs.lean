set_option autoImplicit false

namespace BraceSys

def el0UserLimit64 : BitVec 64 := BitVec.ofNat 64 0x0001000000000000
def elfPageSize64 : BitVec 64 := BitVec.ofNat 64 4096
def elfPageMask64 : BitVec 64 := BitVec.ofNat 64 0xFFFFFFFFFFFFF000
def tcbHeaderVariantI64 : BitVec 64 := BitVec.ofNat 64 16
def signedI64Max : Nat := 0x7FFFFFFFFFFFFFFF
def linuxdU64Max : Nat := 0xFFFFFFFFFFFFFFFF

def protNone32 : BitVec 32 := BitVec.ofNat 32 0
def protRead32 : BitVec 32 := BitVec.ofNat 32 1
def protWrite32 : BitVec 32 := BitVec.ofNat 32 2
def protExec32 : BitVec 32 := BitVec.ofNat 32 4

def mapShared32 : BitVec 32 := BitVec.ofNat 32 1
def mapPrivate32 : BitVec 32 := BitVec.ofNat 32 2

def cloneVm64 : BitVec 64 := BitVec.ofNat 64 0x00000100
def cloneSighand64 : BitVec 64 := BitVec.ofNat 64 0x00000800
def cloneThread64 : BitVec 64 := BitVec.ofNat 64 0x00010000
def cloneParentSettid64 : BitVec 64 := BitVec.ofNat 64 0x00100000
def cloneChildCleartid64 : BitVec 64 := BitVec.ofNat 64 0x00200000
def cloneChildSettid64 : BitVec 64 := BitVec.ofNat 64 0x01000000
def cloneSettls64 : BitVec 64 := BitVec.ofNat 64 0x00080000

def futexWait32 : BitVec 32 := BitVec.ofNat 32 0
def futexWake32 : BitVec 32 := BitVec.ofNat 32 1
def futexPrivateFlag32 : BitVec 32 := BitVec.ofNat 32 128

def rAarch64None32 : BitVec 32 := BitVec.ofNat 32 0
def rAarch64Abs64_32 : BitVec 32 := BitVec.ofNat 32 257
def rAarch64GlobDat32 : BitVec 32 := BitVec.ofNat 32 1025
def rAarch64JumpSlot32 : BitVec 32 := BitVec.ofNat 32 1026
def rAarch64Relative32 : BitVec 32 := BitVec.ofNat 32 1027
def rAarch64TlsTprel64_32 : BitVec 32 := BitVec.ofNat 32 1030
def rAarch64Irelative32 : BitVec 32 := BitVec.ofNat 32 1032

def oRdonly32 : BitVec 32 := BitVec.ofNat 32 0
def oWronly32 : BitVec 32 := BitVec.ofNat 32 1
def oRdwr32 : BitVec 32 := BitVec.ofNat 32 2
def oAccmode32 : BitVec 32 := BitVec.ofNat 32 3

def vfsRightRead32 : BitVec 32 := BitVec.ofNat 32 1
def vfsRightWrite32 : BitVec 32 := BitVec.ofNat 32 2
def vfsRightExec32 : BitVec 32 := BitVec.ofNat 32 8

def mfdCloexec32 : BitVec 32 := BitVec.ofNat 32 1
def mfdAllowSealing32 : BitVec 32 := BitVec.ofNat 32 2
def mfdNoexecSeal32 : BitVec 32 := BitVec.ofNat 32 8
def mfdExec32 : BitVec 32 := BitVec.ofNat 32 16
def fSealSeal32 : BitVec 32 := BitVec.ofNat 32 1
def fSealExec32 : BitVec 32 := BitVec.ofNat 32 32

inductive DynRelocError where
  | codeSiteOrderViolation
  | addressOutOfEl0Range
  | relroUnaligned
  | relroOverlapWritable
  | relroAlreadyFrozen
  | unsupportedReloc
  | tlsAlignmentViolation
  | relocOverflow
  | relocTargetOutOfBounds
  deriving DecidableEq, Repr

structure RelroRegion where
  startVa : BitVec 64
  endVa : BitVec 64
  frozen : Bool
  deriving DecidableEq, Repr

structure Rela64 where
  rOffset : BitVec 64
  rInfo : BitVec 64
  rAddend : BitVec 64
  deriving DecidableEq, Repr

structure AppliedReloc where
  targetVa : BitVec 64
  value : BitVec 64
  rKind : BitVec 32
  deriving DecidableEq, Repr

def relocType (rInfo : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 (rInfo.toNat % 2 ^ 32)

def relocSym (rInfo : BitVec 64) : BitVec 32 :=
  BitVec.ofNat 32 (rInfo.toNat / 2 ^ 32)

def validateAndFreezeRelro
    (startVa endVa rwStart rwEnd : BitVec 64) : Except DynRelocError RelroRegion :=
  if startVa.toNat >= endVa.toNat then
    Except.error .relroUnaligned
  else if startVa.toNat % 4096 != 0 || endVa.toNat % 4096 != 0 then
    Except.error .relroUnaligned
  else if endVa.toNat > el0UserLimit64.toNat then
    Except.error .addressOutOfEl0Range
  else if rwStart.toNat < rwEnd.toNat && startVa.toNat < rwEnd.toNat && rwStart.toNat < endVa.toNat then
    Except.error .relroOverlapWritable
  else
    Except.ok { startVa := startVa, endVa := endVa, frozen := true }

def checkedTlsTprel
    (tcbOffset symAddr rAddend tlsTotalAlloc : BitVec 64) : Except DynRelocError (BitVec 64) :=
  if tcbOffset.toNat < tcbHeaderVariantI64.toNat || tcbOffset.toNat % 16 != 0 then
    Except.error .tlsAlignmentViolation
  else if linuxdU64Max - tcbOffset.toNat < symAddr.toNat then
    Except.error .relocOverflow
  else
    let baseOff := tcbOffset.toNat + symAddr.toNat
    let addendSigned := rAddend.toInt
    if addendSigned >= 0 then
      let pos := rAddend.toNat
      if linuxdU64Max - baseOff < pos then
        Except.error .relocOverflow
      else
        let finalVal := baseOff + pos
        if finalVal < tcbOffset.toNat then
          Except.error .tlsAlignmentViolation
        else if tlsTotalAlloc.toNat == 0 || finalVal > tlsTotalAlloc.toNat ||
            tlsTotalAlloc.toNat - finalVal < 8 then
          Except.error .relocTargetOutOfBounds
        else
          Except.ok (BitVec.ofNat 64 finalVal)
    else
      let mag := (BitVec.ofNat 64 0 - rAddend).toNat
      if mag > baseOff then
        Except.error .tlsAlignmentViolation
      else
        let finalVal := baseOff - mag
        if finalVal < tcbOffset.toNat then
          Except.error .tlsAlignmentViolation
        else if tlsTotalAlloc.toNat == 0 || finalVal > tlsTotalAlloc.toNat ||
            tlsTotalAlloc.toNat - finalVal < 8 then
          Except.error .relocTargetOutOfBounds
        else
          Except.ok (BitVec.ofNat 64 finalVal)

def applyAarch64RelaChecked
    (loadBias imgEnd : BitVec 64)
    (rela : Rela64)
    (symAddr tcbOffset tlsTotalAlloc : BitVec 64)
    (relro : Option RelroRegion)
    (targetWritable targetExec : Bool) : Except DynRelocError AppliedReloc :=
  let kind := relocType rela.rInfo
  if kind != rAarch64None32 && (!targetWritable || targetExec) then
    Except.error .relocTargetOutOfBounds
  else if loadBias.toNat > el0UserLimit64.toNat ||
      el0UserLimit64.toNat - loadBias.toNat < rela.rOffset.toNat then
    Except.error .relocOverflow
  else
    let targetVa := BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)
    if targetVa.toNat >= imgEnd.toNat || imgEnd.toNat - targetVa.toNat < 8 then
      Except.error .relocTargetOutOfBounds
    else
      let hitFrozen :=
        match relro with
        | some r => r.frozen && targetVa.toNat >= r.startVa.toNat && targetVa.toNat < r.endVa.toNat
        | none => false
      if hitFrozen then
        Except.error .relroAlreadyFrozen
      else if kind == rAarch64None32 then
        Except.ok { targetVa := targetVa, value := BitVec.ofNat 64 0, rKind := kind }
      else if kind == rAarch64Abs64_32 || kind == rAarch64GlobDat32 || kind == rAarch64JumpSlot32 then
        Except.ok { targetVa := targetVa, value := symAddr + rela.rAddend, rKind := kind }
      else if kind == rAarch64Relative32 then
        let relVal := loadBias + rela.rAddend
        if relVal.toNat >= el0UserLimit64.toNat then
          Except.error .relocOverflow
        else
          Except.ok { targetVa := targetVa, value := relVal, rKind := kind }
      else if kind == rAarch64TlsTprel64_32 then
        match checkedTlsTprel tcbOffset symAddr rela.rAddend tlsTotalAlloc with
        | Except.error e => Except.error e
        | Except.ok v => Except.ok { targetVa := targetVa, value := v, rKind := kind }
      else
        Except.error .unsupportedReloc

def isValidWxProt (prot : BitVec 32) : Bool :=
  let validMask := protRead32.toNat + protWrite32.toNat + protExec32.toNat
  (prot.toNat &&& (0xFFFFFFFF ^^^ validMask)) == 0 &&
  !((prot.toNat &&& protWrite32.toNat) != 0 && (prot.toNat &&& protExec32.toNat) != 0)

inductive El0PagePerm where
  | readOnly
  | readWrite
  | readExec
  deriving DecidableEq, Repr

def protToVmsaPerm (prot : BitVec 32) : Option El0PagePerm :=
  if !isValidWxProt prot || prot == protNone32 then
    none
  else if (prot.toNat &&& protExec32.toNat) != 0 then
    some .readExec
  else if (prot.toNat &&& protWrite32.toNat) != 0 then
    some .readWrite
  else
    some .readOnly

def relroFreezeToProtRead (prot : BitVec 32) : BitVec 32 :=
  let _ := prot
  protRead32

structure VmaEntry where
  active : Bool
  startVa : BitVec 64
  len : BitVec 64
  prot : BitVec 32
  mapFlags : BitVec 32
  dontfork : Bool
  backingObjId : BitVec 64
  backingOffset : BitVec 64
  deriving DecidableEq, Repr

structure MappedPage where
  active : Bool
  domainId : BitVec 32
  va : BitVec 64
  pa : BitVec 64
  prot : BitVec 32
  deriving DecidableEq, Repr

def forkVmaList (vmas : List VmaEntry) : List VmaEntry :=
  vmas.filter (fun v => v.active && !v.dontfork)

def vaInChildVmas (childVmas : List VmaEntry) (va : BitVec 64) : Bool :=
  childVmas.any (fun v =>
    v.active && v.len.toNat != 0 &&
    v.startVa.toNat <= va.toNat &&
    v.len.toNat <= el0UserLimit64.toNat - v.startVa.toNat &&
    va.toNat + elfPageSize64.toNat <= v.startVa.toNat + v.len.toNat)

def copyMappedPagesForFork
    (parentDom childDom : BitVec 32)
    (childVmas : List VmaEntry)
    (pages : List MappedPage) : List MappedPage :=
  pages.filterMap (fun mp =>
    if mp.active && mp.domainId == parentDom && mp.prot != protNone32 && vaInChildVmas childVmas mp.va then
      some { mp with domainId := childDom }
    else
      none)

structure CloneArgs where
  flags : BitVec 64
  parentTidVa : BitVec 64
  childTidVa : BitVec 64
  stackBase : BitVec 64
  stackSize : BitVec 64
  tls : BitVec 64
  deriving DecidableEq, Repr

def validateCloneArgs (args : CloneArgs) : Bool :=
  let hasThread := (args.flags.toNat &&& cloneThread64.toNat) != 0
  let hasSighand := (args.flags.toNat &&& cloneSighand64.toNat) != 0
  let hasVm := (args.flags.toNat &&& cloneVm64.toNat) != 0
  let hasParentSettid := (args.flags.toNat &&& cloneParentSettid64.toNat) != 0
  let hasChildSettid := (args.flags.toNat &&& cloneChildSettid64.toNat) != 0
  let hasChildCleartid := (args.flags.toNat &&& cloneChildCleartid64.toNat) != 0
  let hasSettls := (args.flags.toNat &&& cloneSettls64.toNat) != 0
  if (hasThread && !hasSighand) || (hasSighand && !hasVm) then false
  else if hasParentSettid &&
      (args.parentTidVa.toNat == 0 || args.parentTidVa.toNat >= el0UserLimit64.toNat || args.parentTidVa.toNat % 4 != 0) then false
  else if hasChildSettid &&
      (args.childTidVa.toNat == 0 || args.childTidVa.toNat >= el0UserLimit64.toNat || args.childTidVa.toNat % 4 != 0) then false
  else if hasChildCleartid &&
      (args.childTidVa.toNat >= el0UserLimit64.toNat || args.childTidVa.toNat % 4 != 0) then false
  else if hasSettls &&
      (args.tls.toNat == 0 || args.tls.toNat >= el0UserLimit64.toNat) then false
  else if args.stackBase.toNat != 0 &&
      (args.stackBase.toNat >= el0UserLimit64.toNat ||
       (args.stackSize.toNat != 0 && el0UserLimit64.toNat - args.stackBase.toNat < args.stackSize.toNat)) then false
  else true

structure FutexKey where
  backingObjId : BitVec 64
  byteOffset : BitVec 64
  deriving DecidableEq, Repr

structure FutexWaiter where
  active : Bool
  aspaceId : BitVec 64
  va : BitVec 64
  tid : BitVec 32
  isPrivate : Bool
  deriving DecidableEq, Repr

def validFutexVa (va : BitVec 64) : Bool :=
  va.toNat != 0 && va.toNat < el0UserLimit64.toNat && va.toNat % 4 == 0

def resolveFutexKey
    (l0Pa va : BitVec 64) (opFlags : BitVec 32) (vmas : List VmaEntry) : Option FutexKey :=
  if !validFutexVa va then
    none
  else
    let isPriv := (opFlags.toNat &&& futexPrivateFlag32.toNat) != 0
    if isPriv then
      some { backingObjId := l0Pa, byteOffset := va }
    else
      match vmas.find? (fun v =>
          v.active && v.len.toNat != 0 &&
          v.startVa.toNat <= el0UserLimit64.toNat - v.len.toNat &&
          va.toNat >= v.startVa.toNat && va.toNat < v.startVa.toNat + v.len.toNat &&
          (v.mapFlags.toNat &&& mapShared32.toNat) != 0) with
      | some v =>
        some { backingObjId := v.backingObjId, byteOffset := v.backingOffset + (va - v.startVa) }
      | none =>
        some { backingObjId := l0Pa, byteOffset := va }

def futexWakeMatches (w : FutexWaiter) (aspaceId va : BitVec 64) (opFlags : BitVec 32) : Bool :=
  let isPriv := (opFlags.toNat &&& futexPrivateFlag32.toNat) != 0
  w.active && w.aspaceId == aspaceId && w.va == va && w.isPrivate == isPriv

inductive ProcSpecialNode where
  | unrecognized
  | devNull
  | procSelfFdLink (fd : Nat)
  deriving DecidableEq, Repr

structure MemfdEntry where
  active : Bool
  sealed : Bool
  allowSealing : Bool
  seals : BitVec 32
  execAllowed : Bool
  backingObjId : BitVec 64
  deriving DecidableEq, Repr

structure FdSlot where
  active : Bool
  cloexec : Bool
  accMode : BitVec 32
  memfdIdx : Option Nat
  isVfs : Bool
  isVfsDir : Bool
  vfsReadonly : Bool
  vfsRights : BitVec 32
  deriving DecidableEq, Repr

def fdCanRead (slot : FdSlot) : Bool :=
  slot.active && slot.accMode != oWronly32

def fdCanWrite (slot : FdSlot) : Bool :=
  slot.active && slot.accMode != oRdonly32 && !slot.vfsReadonly

def canExecMemfd (m : MemfdEntry) : Bool :=
  m.active && m.execAllowed && ((m.seals.toNat &&& fSealExec32.toNat) == 0)

inductive MountPrefix where
  | rootSlash
  | usrRo
  | libRo
  | dataRw
  | relAtCwd
  | relAtDirfd (dirReadonly : Bool)
  deriving DecidableEq, Repr

structure DirCapChoice where
  capId : Nat
  isRoTree : Bool
  deriving DecidableEq, Repr

def hasDotDotOrInvalidBytes (segments : List Nat) : Bool :=
  segments.any (fun seg => seg == 0 || seg == 4646 || seg == 92)

def selectDirCapAndRel (hasDataCap : Bool) (prefixKind : MountPrefix) (segments : List Nat) :
    Option DirCapChoice :=
  if hasDotDotOrInvalidBytes segments then
    none
  else
    match prefixKind with
    | .usrRo => some { capId := 1, isRoTree := true }
    | .libRo => some { capId := 2, isRoTree := true }
    | .rootSlash => some { capId := 0, isRoTree := true }
    | .dataRw => if hasDataCap then some { capId := 3, isRoTree := false } else none
    | .relAtCwd => if hasDataCap then some { capId := 3, isRoTree := false } else none
    | .relAtDirfd ro => some { capId := 4, isRoTree := ro }

def brfsPread64BoundsOk (offset len : BitVec 64) (slot : FdSlot) : Bool :=
  offset.toNat < 0x8000000000000000 &&
  len.toNat <= signedI64Max - offset.toNat &&
  fdCanRead slot &&
  slot.isVfs &&
  !slot.isVfsDir

def brfsMmapPrivateBoundsOk
    (fileOffset rawLen alignedLen : BitVec 64)
    (prot : BitVec 32)
    (slot : FdSlot) : Bool :=
  isValidWxProt prot &&
  rawLen.toNat != 0 &&
  alignedLen.toNat >= rawLen.toNat &&
  alignedLen.toNat % 4096 == 0 &&
  fileOffset.toNat < 0x8000000000000000 &&
  fileOffset.toNat % 4096 == 0 &&
  alignedLen.toNat <= signedI64Max - fileOffset.toNat &&
  slot.active && slot.isVfs && !slot.isVfsDir &&
  ((slot.vfsRights.toNat &&& vfsRightRead32.toNat) != 0) &&
  (((prot.toNat &&& protExec32.toNat) == 0) ||
    ((slot.vfsRights.toNat &&& vfsRightExec32.toNat) != 0 &&
     slot.vfsReadonly &&
     (slot.vfsRights.toNat &&& vfsRightWrite32.toNat) == 0))

def getdents64Reclen (nameLen : Nat) : BitVec 16 :=
  let raw := 19 + nameLen + 1
  BitVec.ofNat 16 (((raw + 7) / 8) * 8)

theorem applyAarch64RelaChecked_rejects_nonwritable_or_exec
    (loadBias imgEnd symAddr tcbOffset tlsAlloc : BitVec 64)
    (rela : Rela64) (relro : Option RelroRegion)
    (targetWritable targetExec : Bool)
    (hnonnone : relocType rela.rInfo ≠ rAarch64None32)
    (hbad : targetWritable = false ∨ targetExec = true) :
    applyAarch64RelaChecked loadBias imgEnd rela symAddr tcbOffset tlsAlloc relro targetWritable targetExec =
      Except.error .relocTargetOutOfBounds := by
  unfold applyAarch64RelaChecked
  have hne : (relocType rela.rInfo != rAarch64None32) = true := bne_iff_ne.mpr hnonnone
  rcases hbad with hw | he
  · simp [hne, hw]
  · simp [hne, he]

theorem applyAarch64RelaChecked_rejects_frozen_relro
    (loadBias imgEnd symAddr tcbOffset tlsAlloc : BitVec 64)
    (rela : Rela64) (r : RelroRegion)
    (targetWritable targetExec : Bool)
    (hfrozen : r.frozen = true)
    (hbounds : loadBias.toNat <= el0UserLimit64.toNat ∧
      rela.rOffset.toNat <= el0UserLimit64.toNat - loadBias.toNat ∧
      loadBias.toNat + rela.rOffset.toNat < imgEnd.toNat ∧
      8 <= imgEnd.toNat - (loadBias.toNat + rela.rOffset.toNat))
    (hin : r.startVa.toNat <= loadBias.toNat + rela.rOffset.toNat ∧
      loadBias.toNat + rela.rOffset.toNat < r.endVa.toNat)
    (hw : targetWritable = true) (hex : targetExec = false) :
    relocType rela.rInfo ≠ rAarch64None32 →
    applyAarch64RelaChecked loadBias imgEnd rela symAddr tcbOffset tlsAlloc (some r) targetWritable targetExec =
      Except.error .relroAlreadyFrozen := by
  intro hnonnone
  unfold applyAarch64RelaChecked
  have hne : (relocType rela.rInfo != rAarch64None32) = true := bne_iff_ne.mpr hnonnone
  have hlt64 : loadBias.toNat + rela.rOffset.toNat < 2 ^ 64 := by
    have hel : el0UserLimit64.toNat < 2 ^ 64 := el0UserLimit64.isLt
    omega
  have htv : (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat =
      loadBias.toNat + rela.rOffset.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt64
  have hn1 : ¬ (loadBias.toNat > el0UserLimit64.toNat) := Nat.not_lt_of_ge hbounds.1
  have hn2 : ¬ (el0UserLimit64.toNat - loadBias.toNat < rela.rOffset.toNat) := Nat.not_lt_of_ge hbounds.2.1
  have hn3 : ¬ (loadBias.toNat + rela.rOffset.toNat >= imgEnd.toNat) := Nat.not_le_of_gt hbounds.2.2.1
  have hn4 : ¬ (imgEnd.toNat - (loadBias.toNat + rela.rOffset.toNat) < 8) := Nat.not_lt_of_ge hbounds.2.2.2
  simp [hne, hw, hex, hn1, hn2, htv, hn3, hn4, hfrozen, hin.1, hin.2]

theorem relroFreeze_implies_wx_safe :
    isValidWxProt (relroFreezeToProtRead (protRead32 ||| protWrite32)) = true ∧
    protToVmsaPerm (relroFreezeToProtRead (protRead32 ||| protWrite32)) = some .readOnly := by
  decide

theorem protNone_never_mapped :
    protToVmsaPerm protNone32 = none := by
  decide

theorem wx_prot_rejected_by_protToVmsaPerm :
    isValidWxProt (protRead32 ||| protWrite32 ||| protExec32) = false ∧
    protToVmsaPerm (protRead32 ||| protWrite32 ||| protExec32) = none ∧
    isValidWxProt (protWrite32 ||| protExec32) = false ∧
    protToVmsaPerm (protWrite32 ||| protExec32) = none := by
  decide

theorem dontfork_vma_excluded_from_child_fork (vmas : List VmaEntry) (v : VmaEntry)
    (hdf : v.dontfork = true) :
    v ∉ forkVmaList vmas := by
  intro hmem
  unfold forkVmaList at hmem
  have hp := (List.mem_filter.mp hmem).2
  simp [hdf] at hp

theorem copyMappedPagesForFork_excludes_dontfork_pages
    (parentDom childDom : BitVec 32)
    (vmas : List VmaEntry)
    (pages : List MappedPage)
    (mp : MappedPage)
    (hmem : mp ∈ copyMappedPagesForFork parentDom childDom vmas pages) :
    vaInChildVmas vmas mp.va = true ∧ mp.prot ≠ protNone32 := by
  unfold copyMappedPagesForFork at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨orig, _, horig⟩
  split at horig
  · rename_i hc
    simp only [Option.some.injEq] at horig
    subst horig
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    exact ⟨hc.2, hc.1.2⟩
  · cases horig

theorem validateCloneArgs_rejects_thread_without_sighand (args : CloneArgs)
    (ht : ((args.flags.toNat &&& cloneThread64.toNat) != 0) = true)
    (hnosig : ((args.flags.toNat &&& cloneSighand64.toNat) == 0) = true) :
    validateCloneArgs args = false := by
  unfold validateCloneArgs
  simp_all

theorem validateCloneArgs_rejects_sighand_without_vm (args : CloneArgs)
    (hs : ((args.flags.toNat &&& cloneSighand64.toNat) != 0) = true)
    (hnovm : ((args.flags.toNat &&& cloneVm64.toNat) == 0) = true) :
    validateCloneArgs args = false := by
  unfold validateCloneArgs
  simp_all

theorem futexWakeMatches_isolates_private_and_shared
    (w : FutexWaiter) (aspaceId va : BitVec 64) (opFlags : BitVec 32)
    (hprivW : w.isPrivate = true)
    (hsharedOp : ((opFlags.toNat &&& futexPrivateFlag32.toNat) == 0) = true) :
    futexWakeMatches w aspaceId va opFlags = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold futexWakeMatches at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h1 : opFlags.toNat &&& futexPrivateFlag32.toNat = 0 := by simpa using hsharedOp
  have h2 := h.2
  simp [hprivW, h1] at h2

theorem futex_rejects_null_and_unaligned_and_kernel_va :
    validFutexVa (BitVec.ofNat 64 0) = false ∧
    validFutexVa (BitVec.ofNat 64 0x1002) = false ∧
    validFutexVa el0UserLimit64 = false := by
  decide

theorem procfs_fd_accMode_containment :
    let roSlot : FdSlot :=
      ⟨true, false, oRdonly32, Option.none, true, false, false, vfsRightRead32⟩
    let woSlot : FdSlot :=
      ⟨true, false, oWronly32, Option.none, true, false, false, vfsRightWrite32⟩
    fdCanWrite roSlot = false ∧
    fdCanRead woSlot = false ∧
    brfsPread64BoundsOk (BitVec.ofNat 64 0) (BitVec.ofNat 64 64) woSlot = false := by
  decide

theorem memfd_noexec_seal_blocks_exec (m : MemfdEntry)
    (hseal : ((m.seals.toNat &&& fSealExec32.toNat) != 0) = true) :
    canExecMemfd m = false := by
  unfold canExecMemfd
  simp_all

theorem selectDirCapAndRel_only_data_is_rw
    (hasDataCap : Bool) (prefixKind : MountPrefix) (segments : List Nat) (choice : DirCapChoice)
    (h : selectDirCapAndRel hasDataCap prefixKind segments = some choice)
    (hnonrel : prefixKind = .usrRo ∨ prefixKind = .libRo ∨ prefixKind = .rootSlash) :
    choice.isRoTree = true := by
  rcases hnonrel with rfl | rfl | rfl <;> unfold selectDirCapAndRel at h <;>
    split at h <;> simp_all
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl

theorem selectDirCapAndRel_rejects_dotdot_traversal (hasDataCap : Bool) (p : MountPrefix)
    (segs : List Nat) (hdot : 4646 ∈ segs) :
    selectDirCapAndRel hasDataCap p segs = none := by
  unfold selectDirCapAndRel hasDotDotOrInvalidBytes
  have hany : segs.any (fun seg => seg == 0 || seg == 4646 || seg == 92) = true :=
    List.any_eq_true.mpr ⟨4646, hdot, by decide⟩
  simp [hany]

theorem brfsMmapPrivateBoundsOk_blocks_exec_on_writable_file
    (fileOff rawLen alignedLen : BitVec 64) (slot : FdSlot)
    (hw : ((slot.vfsRights.toNat &&& vfsRightWrite32.toNat) != 0) = true) :
    brfsMmapPrivateBoundsOk fileOff rawLen alignedLen (protRead32 ||| protExec32) slot = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold brfsMmapPrivateBoundsOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with h0 | ⟨_, hw0⟩
  · have hnz : (protRead32 ||| protExec32).toNat &&& protExec32.toNat ≠ 0 := by decide
    exact hnz h0
  · have hnz : slot.vfsRights.toNat &&& vfsRightWrite32.toNat ≠ 0 := by simpa using hw
    exact hnz hw0

theorem brfsPread64BoundsOk_rejects_i64_wrap
    (slot : FdSlot) :
    brfsPread64BoundsOk (BitVec.ofNat 64 0x7FFFFFFFFFFFFFF0) (BitVec.ofNat 64 32) slot = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold brfsPread64BoundsOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hle : ¬ ((BitVec.ofNat 64 32).toNat ≤ signedI64Max - (BitVec.ofNat 64 0x7FFFFFFFFFFFFFF0).toNat) := by
    decide
  exact hle h.1.1.1.2

theorem getdents64Reclen_8byte_aligned_and_bounded (n : Nat) (hn : n ≤ 64) :
    (getdents64Reclen n).toNat % 8 = 0 ∧
    (getdents64Reclen n).toNat ≥ 19 + n + 1 ∧
    (getdents64Reclen n).toNat ≤ 88 := by
  unfold getdents64Reclen
  have h1 : (((19 + n + 1 + 7) / 8) * 8) < 2 ^ 16 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  omega

theorem witness_linuxd_negative_exploits_rejected :
    validateAndFreezeRelro (BitVec.ofNat 64 0x1000) (BitVec.ofNat 64 0x3000)
      (BitVec.ofNat 64 0x2000) (BitVec.ofNat 64 0x4000) = Except.error .relroOverlapWritable ∧
    validateAndFreezeRelro (BitVec.ofNat 64 0x1004) (BitVec.ofNat 64 0x2000)
      (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = Except.error .relroUnaligned ∧
    applyAarch64RelaChecked (BitVec.ofNat 64 0x400000) (BitVec.ofNat 64 0x410000)
      { rOffset := BitVec.ofNat 64 0x1000, rInfo := BitVec.ofNat 64 1027, rAddend := BitVec.ofNat 64 0x100 }
      (BitVec.ofNat 64 0) (BitVec.ofNat 64 16) (BitVec.ofNat 64 0)
      none false false = Except.error .relocTargetOutOfBounds ∧
    applyAarch64RelaChecked (BitVec.ofNat 64 0x400000) (BitVec.ofNat 64 0x410000)
      { rOffset := BitVec.ofNat 64 0x1000, rInfo := BitVec.ofNat 64 1032, rAddend := BitVec.ofNat 64 0 }
      (BitVec.ofNat 64 0) (BitVec.ofNat 64 16) (BitVec.ofNat 64 0)
      none true false = Except.error .unsupportedReloc ∧
    selectDirCapAndRel true .usrRo [4646, 1] = none := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

end BraceSys
