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
def rAarch64Copy32 : BitVec 32 := BitVec.ofNat 32 1024
def rAarch64GlobDat32 : BitVec 32 := BitVec.ofNat 32 1025
def rAarch64JumpSlot32 : BitVec 32 := BitVec.ofNat 32 1026
def rAarch64Relative32 : BitVec 32 := BitVec.ofNat 32 1027
def rAarch64TlsDtpmod64_32 : BitVec 32 := BitVec.ofNat 32 1028
def rAarch64TlsDtprel64_32 : BitVec 32 := BitVec.ofNat 32 1029
def rAarch64TlsTprel64_32 : BitVec 32 := BitVec.ofNat 32 1030
def rAarch64Tlsdesc32 : BitVec 32 := BitVec.ofNat 32 1031
def rAarch64Irelative32 : BitVec 32 := BitVec.ofNat 32 1032
def ptInterpMaxPathLen : Nat := 128
def relrBitmapStrideBytes : Nat := 63 * 8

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
  | elfPlanFailed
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

def validatePtInterpPhdr (bufLen pFilesz pOffset : Nat) : Bool :=
  pFilesz > 0 &&
  pFilesz ≤ ptInterpMaxPathLen &&
  pOffset ≤ bufLen &&
  pFilesz ≤ bufLen - pOffset

def validateInterpSegs : Nat → List Nat → Bool
  | 0, [] => false
  | segLen, [] => segLen > 0
  | segLen, b :: rest =>
    if b == 47 then
      if segLen == 0 then false
      else validateInterpSegs 0 rest
    else if b == 46 then
      if segLen == 0 then
        match rest with
        | [] => false
        | 47 :: _ => false
        | 46 :: [] => false
        | 46 :: 47 :: _ => false
        | _ => validateInterpSegs (segLen + 1) rest
      else
        if b >= 0x21 && b <= 0x7E && b != 92 then validateInterpSegs (segLen + 1) rest else false
    else
      if b >= 0x21 && b <= 0x7E && b != 92 then validateInterpSegs (segLen + 1) rest else false

def validateInterpPathBytes (raw : List Nat) : Bool :=
  if raw.length == 0 || raw.length > ptInterpMaxPathLen then false
  else
    match raw with
    | 47 :: rest =>
      match rest.reverse with
      | 0 :: bodyRev =>
        let body := bodyRev.reverse
        !body.isEmpty && !(body.contains 0) && validateInterpSegs 0 body
      | _ => false
    | _ => false

theorem validatePtInterpPhdr_no_oob (bufLen pFilesz pOffset : Nat)
    (h : validatePtInterpPhdr bufLen pFilesz pOffset = true) :
    pFilesz > 0 ∧ pFilesz ≤ ptInterpMaxPathLen ∧ pOffset + pFilesz ≤ bufLen := by
  unfold validatePtInterpPhdr at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem validateInterpPathBytes_accepts_canonical_ldso :
    validateInterpPathBytes
      [47, 108, 105, 98, 47, 108, 100, 45, 108, 105, 110, 117, 120, 45, 97, 97, 114, 99, 104, 54, 52, 46, 115, 111, 46, 49, 0] = true := by
  decide

theorem validateInterpPathBytes_rejects_exploits :
    validateInterpPathBytes [] = false ∧
    validateInterpPathBytes [47, 108, 105, 98] = false ∧
    validateInterpPathBytes [108, 105, 98, 47, 108, 100, 0] = false ∧
    validateInterpPathBytes [47, 46, 46, 47, 108, 100, 0] = false ∧
    validateInterpPathBytes [47, 108, 105, 98, 47, 46, 46, 47, 108, 100, 0] = false ∧
    validateInterpPathBytes [47, 47, 108, 100, 0] = false ∧
    validateInterpPathBytes [47, 108, 0, 100, 0] = false := by
  decide

def relroBlocksRange (relro : Option RelroRegion) (startVa : BitVec 64) (span : Nat) : Bool :=
  match relro with
  | none => false
  | some r =>
    if !r.frozen || span == 0 then false
    else if startVa.toNat > linuxdU64Max - span then true
    else startVa.toNat < r.endVa.toNat && r.startVa.toNat < startVa.toNat + span

def validateRelrTargetSlot (loadBias imgEnd addr : BitVec 64)
    (relro : Option RelroRegion) (targetWritable targetExec : Bool) : Except DynRelocError Unit :=
  if addr.toNat % 8 != 0 then
    Except.error .relocTargetOutOfBounds
  else if addr.toNat < loadBias.toNat || addr.toNat >= imgEnd.toNat || imgEnd.toNat - addr.toNat < 8 then
    Except.error .relocTargetOutOfBounds
  else if addr.toNat >= el0UserLimit64.toNat || el0UserLimit64.toNat - addr.toNat < 8 then
    Except.error .addressOutOfEl0Range
  else if relroBlocksRange relro addr 8 then
    Except.error .relroAlreadyFrozen
  else if !targetWritable || targetExec then
    Except.error .relocTargetOutOfBounds
  else
    Except.ok ()

def relrStepBase (loadBias imgEnd entry : BitVec 64)
    (relro : Option RelroRegion) (targetWritable targetExec : Bool) :
    Except DynRelocError (BitVec 64 × BitVec 64) :=
  if (entry.toNat &&& 1) != 0 then
    Except.error .relocTargetOutOfBounds
  else if loadBias.toNat > linuxdU64Max - entry.toNat then
    Except.error .relocOverflow
  else
    let addr := BitVec.ofNat 64 (loadBias.toNat + entry.toNat)
    match validateRelrTargetSlot loadBias imgEnd addr relro targetWritable targetExec with
    | Except.error e => Except.error e
    | Except.ok () =>
      if addr.toNat > linuxdU64Max - 8 then
        Except.error .relocOverflow
      else
        Except.ok (addr, BitVec.ofNat 64 (addr.toNat + 8))

def relrStepBitmapBit (hasWhere : Bool) (whereVa loadBias imgEnd : BitVec 64)
    (bitIdx : Nat) (relro : Option RelroRegion) (targetWritable targetExec : Bool) :
    Except DynRelocError (BitVec 64) :=
  if !hasWhere then
    Except.error .relocTargetOutOfBounds
  else if bitIdx == 0 || bitIdx >= 64 then
    Except.error .relocTargetOutOfBounds
  else
    let off := (bitIdx - 1) * 8
    if whereVa.toNat > linuxdU64Max - off then
      Except.error .relocOverflow
    else
      let addr := BitVec.ofNat 64 (whereVa.toNat + off)
      match validateRelrTargetSlot loadBias imgEnd addr relro targetWritable targetExec with
      | Except.error e => Except.error e
      | Except.ok () => Except.ok addr

def relrAdvanceAfterBitmap (whereVa : BitVec 64) : Except DynRelocError (BitVec 64) :=
  if whereVa.toNat > linuxdU64Max - relrBitmapStrideBytes then
    Except.error .relocOverflow
  else
    Except.ok (BitVec.ofNat 64 (whereVa.toNat + relrBitmapStrideBytes))

theorem relrAdvanceAfterBitmap_no_overflow (whereVa nextVa : BitVec 64)
    (h : relrAdvanceAfterBitmap whereVa = Except.ok nextVa) :
    whereVa.toNat + relrBitmapStrideBytes < 2 ^ 64 ∧
    nextVa.toNat = whereVa.toNat + relrBitmapStrideBytes := by
  unfold relrAdvanceAfterBitmap at h
  by_cases hov : whereVa.toNat > linuxdU64Max - relrBitmapStrideBytes
  · simp [hov] at h
  · simp only [hov, ↓reduceIte, Except.ok.injEq] at h
    have hlt64 : whereVa.toNat + relrBitmapStrideBytes < 2 ^ 64 := by
      unfold linuxdU64Max at hov
      unfold relrBitmapStrideBytes at hov ⊢
      omega
    have hnext : nextVa.toNat = whereVa.toNat + relrBitmapStrideBytes := by
      rw [← h, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt64
    exact ⟨hlt64, hnext⟩

theorem relrAdvanceAfterBitmap_rejects_wrap :
    relrAdvanceAfterBitmap (BitVec.ofNat 64 0xFFFFFFFFFFFFFF00) = Except.error .relocOverflow := rfl

theorem validateRelrTargetSlot_rejects_nonwritable_or_exec_or_unaligned
    (loadBias imgEnd addr : BitVec 64) (relro : Option RelroRegion)
    (targetWritable targetExec : Bool)
    (hbad : addr.toNat % 8 ≠ 0 ∨ targetWritable = false ∨ targetExec = true) :
    validateRelrTargetSlot loadBias imgEnd addr relro targetWritable targetExec ≠ Except.ok () := by
  unfold validateRelrTargetSlot
  rcases hbad with halign | hw | hex
  · simp [halign]
  · repeat (first | split | simp_all)
  · repeat (first | split | simp_all)

theorem validateRelrTargetSlot_rejects_frozen_relro
    (loadBias imgEnd addr : BitVec 64) (r : RelroRegion)
    (targetWritable targetExec : Bool)
    (hfrozen : r.frozen = true)
    (halign : addr.toNat % 8 = 0)
    (hbounds : loadBias.toNat ≤ addr.toNat ∧ addr.toNat < imgEnd.toNat ∧ 8 ≤ imgEnd.toNat - addr.toNat ∧
      addr.toNat < el0UserLimit64.toNat ∧ 8 ≤ el0UserLimit64.toNat - addr.toNat)
    (hin : r.startVa.toNat ≤ addr.toNat ∧ addr.toNat < r.endVa.toNat) :
    validateRelrTargetSlot loadBias imgEnd addr (some r) targetWritable targetExec =
      Except.error .relroAlreadyFrozen := by
  unfold validateRelrTargetSlot relroBlocksRange
  have hn1 : ¬ (addr.toNat < loadBias.toNat) := Nat.not_lt_of_ge hbounds.1
  have hn2 : ¬ (addr.toNat ≥ imgEnd.toNat) := Nat.not_le_of_gt hbounds.2.1
  have hn3 : ¬ (imgEnd.toNat - addr.toNat < 8) := Nat.not_lt_of_ge hbounds.2.2.1
  have hn4 : ¬ (addr.toNat ≥ el0UserLimit64.toNat) := Nat.not_le_of_gt hbounds.2.2.2.1
  have hn5 : ¬ (el0UserLimit64.toNat - addr.toNat < 8) := Nat.not_lt_of_ge hbounds.2.2.2.2
  have hn6 : ¬ (addr.toNat > linuxdU64Max - 8) := by
    have : el0UserLimit64.toNat < linuxdU64Max := by decide
    omega
  have hltStart : r.startVa.toNat < addr.toNat + 8 := by omega
  simp [halign, hn1, hn2, hn3, hn4, hn5, hfrozen, hn6, hin.2, hltStart]

theorem relrBitmap_requires_hasWhere (whereVa loadBias imgEnd : BitVec 64) (bitIdx : Nat)
    (relro : Option RelroRegion) (tw te : Bool) :
    relrStepBitmapBit false whereVa loadBias imgEnd bitIdx relro tw te =
      Except.error .relocTargetOutOfBounds := rfl

structure TlsRelocCtx where
  dtpmod : BitVec 64
  tcbOffset : BitVec 64
  tlsTotalAlloc : BitVec 64
  tlsMemsz : BitVec 64
  tlsdescResolverVa : BitVec 64
  tlsdescArg : BitVec 64
  deriving DecidableEq, Repr

structure AppliedRelocPair where
  targetVa : BitVec 64
  valueLo : BitVec 64
  valueHi : BitVec 64
  rKind : BitVec 32
  deriving DecidableEq, Repr

structure CopyRelocPlan where
  targetVa : BitVec 64
  srcVa : BitVec 64
  copySize : BitVec 64
  deriving DecidableEq, Repr

def checkedSignedAdd64 (base rAddend : BitVec 64) : Except DynRelocError (BitVec 64) :=
  if rAddend.toInt ≥ 0 then
    let pos := rAddend.toNat
    if base.toNat > linuxdU64Max - pos then Except.error .relocOverflow
    else Except.ok (BitVec.ofNat 64 (base.toNat + pos))
  else
    let mag := (BitVec.ofNat 64 0 - rAddend).toNat
    if mag > base.toNat then Except.error .relocOverflow
    else Except.ok (BitVec.ofNat 64 (base.toNat - mag))

def applyAarch64RelaWithCtx
    (loadBias imgEnd : BitVec 64) (rela : Rela64) (symAddr : BitVec 64)
    (ctx : TlsRelocCtx) (relro : Option RelroRegion)
    (targetWritable targetExec : Bool) : Except DynRelocError AppliedReloc :=
  let kind := relocType rela.rInfo
  if kind != rAarch64None32 && (!targetWritable || targetExec) then
    Except.error .relocTargetOutOfBounds
  else if loadBias.toNat > el0UserLimit64.toNat || el0UserLimit64.toNat - loadBias.toNat < rela.rOffset.toNat then
    Except.error .relocOverflow
  else
    let targetVa := BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)
    if targetVa.toNat >= imgEnd.toNat || imgEnd.toNat - targetVa.toNat < 8 then
      Except.error .relocTargetOutOfBounds
    else if relroBlocksRange relro targetVa 8 then
      Except.error .relroAlreadyFrozen
    else if kind == rAarch64TlsDtpmod64_32 then
      if ctx.dtpmod.toNat == 0 then Except.error .tlsAlignmentViolation
      else Except.ok { targetVa := targetVa, value := ctx.dtpmod, rKind := kind }
    else if kind == rAarch64TlsDtprel64_32 then
      match checkedSignedAdd64 symAddr rela.rAddend with
      | Except.error e => Except.error e
      | Except.ok v =>
        if ctx.tlsMemsz.toNat != 0 && v.toNat > ctx.tlsMemsz.toNat then
          Except.error .relocTargetOutOfBounds
        else
          Except.ok { targetVa := targetVa, value := v, rKind := kind }
    else
      applyAarch64RelaChecked loadBias imgEnd rela symAddr ctx.tcbOffset ctx.tlsTotalAlloc relro targetWritable targetExec

def applyAarch64TlsdescChecked
    (loadBias imgEnd : BitVec 64) (rela : Rela64) (ctx : TlsRelocCtx) (symAddr : BitVec 64)
    (relro : Option RelroRegion) (targetWritable targetExec : Bool) :
    Except DynRelocError AppliedRelocPair :=
  let kind := relocType rela.rInfo
  if kind != rAarch64Tlsdesc32 then
    Except.error .unsupportedReloc
  else if !targetWritable || targetExec then
    Except.error .relocTargetOutOfBounds
  else if loadBias.toNat > el0UserLimit64.toNat || el0UserLimit64.toNat - loadBias.toNat < rela.rOffset.toNat then
    Except.error .relocOverflow
  else
    let targetVa := BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)
    if targetVa.toNat % 8 != 0 || targetVa.toNat >= imgEnd.toNat || imgEnd.toNat - targetVa.toNat < 16 then
      Except.error .relocTargetOutOfBounds
    else if el0UserLimit64.toNat - targetVa.toNat < 16 then
      Except.error .addressOutOfEl0Range
    else if relroBlocksRange relro targetVa 16 then
      Except.error .relroAlreadyFrozen
    else if ctx.tlsdescResolverVa.toNat == 0 || ctx.tlsdescResolverVa.toNat >= el0UserLimit64.toNat then
      Except.error .tlsAlignmentViolation
    else
      if ctx.tlsTotalAlloc.toNat != 0 then
        match checkedTlsTprel ctx.tcbOffset symAddr rela.rAddend ctx.tlsTotalAlloc with
        | Except.error e => Except.error e
        | Except.ok argVal =>
          Except.ok { targetVa := targetVa, valueLo := ctx.tlsdescResolverVa, valueHi := argVal, rKind := rAarch64Tlsdesc32 }
      else
        Except.ok { targetVa := targetVa, valueLo := ctx.tlsdescResolverVa, valueHi := ctx.tlsdescArg, rKind := rAarch64Tlsdesc32 }

def planCopyRelocChecked
    (loadBias imgEnd : BitVec 64) (rela : Rela64) (symAddr symSize : BitVec 64)
    (relro : Option RelroRegion) (targetWritable targetExec : Bool) :
    Except DynRelocError CopyRelocPlan :=
  let kind := relocType rela.rInfo
  if kind != rAarch64Copy32 then
    Except.error .unsupportedReloc
  else if !targetWritable || targetExec then
    Except.error .relocTargetOutOfBounds
  else if symSize.toNat == 0 || symAddr.toNat == 0 || symAddr.toNat >= el0UserLimit64.toNat ||
      el0UserLimit64.toNat - symAddr.toNat < symSize.toNat then
    Except.error .relocTargetOutOfBounds
  else if loadBias.toNat > el0UserLimit64.toNat || el0UserLimit64.toNat - loadBias.toNat < rela.rOffset.toNat then
    Except.error .relocOverflow
  else
    let targetVa := BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)
    if targetVa.toNat >= imgEnd.toNat || imgEnd.toNat - targetVa.toNat < symSize.toNat ||
        el0UserLimit64.toNat - targetVa.toNat < symSize.toNat then
      Except.error .relocTargetOutOfBounds
    else if relroBlocksRange relro targetVa symSize.toNat then
      Except.error .relroAlreadyFrozen
    else
      Except.ok { targetVa := targetVa, srcVa := symAddr, copySize := symSize }

theorem applyAarch64TlsdescChecked_16byte_pair_bounds
    (loadBias imgEnd : BitVec 64) (rela : Rela64) (ctx : TlsRelocCtx) (symAddr : BitVec 64)
    (relro : Option RelroRegion) (tw te : Bool) (out : AppliedRelocPair)
    (h : applyAarch64TlsdescChecked loadBias imgEnd rela ctx symAddr relro tw te = Except.ok out) :
    tw = true ∧ te = false ∧
    out.targetVa.toNat % 8 = 0 ∧
    out.targetVa.toNat + 16 ≤ imgEnd.toNat ∧
    out.targetVa.toNat + 16 ≤ el0UserLimit64.toNat ∧
    out.valueLo.toNat > 0 ∧
    out.valueLo.toNat < el0UserLimit64.toNat ∧
    relroBlocksRange relro out.targetVa 16 = false := by
  have hel : el0UserLimit64.toNat = 0x0001000000000000 := rfl
  unfold applyAarch64TlsdescChecked at h
  by_cases h1 : (relocType rela.rInfo != rAarch64Tlsdesc32) = true
  · simp [h1] at h
  · by_cases h2 : (!tw || te) = true
    · simp [h1, h2] at h
    · by_cases h3 : (loadBias.toNat > el0UserLimit64.toNat || el0UserLimit64.toNat - loadBias.toNat < rela.rOffset.toNat) = true
      · simp [h1, h2, h3] at h
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h
        have htw : tw = true := by cases tw <;> simp_all
        have hte : te = false := by cases te <;> simp_all
        by_cases h4 : ((BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat % 8 != 0 ||
            (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat >= imgEnd.toNat ||
            imgEnd.toNat - (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat < 16) = true
        · simp only [h4, ↓reduceIte] at h; cases h
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h5 : el0UserLimit64.toNat - (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat < 16
          · simp only [h5, ↓reduceIte] at h; cases h
          · simp only [h5, ↓reduceIte] at h
            by_cases h6 : relroBlocksRange relro (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)) 16 = true
            · simp only [h6, ↓reduceIte] at h; cases h
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h7 : (ctx.tlsdescResolverVa.toNat == 0 || ctx.tlsdescResolverVa.toNat >= el0UserLimit64.toNat) = true
              · simp only [h7, ↓reduceIte] at h; cases h
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                have htvOut : out.targetVa = BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat) ∧
                    out.valueLo = ctx.tlsdescResolverVa := by
                  by_cases h8 : (ctx.tlsTotalAlloc.toNat != 0) = true
                  · simp only [h8, ↓reduceIte] at h
                    cases hm : checkedTlsTprel ctx.tcbOffset symAddr rela.rAddend ctx.tlsTotalAlloc with
                    | error e => simp [hm] at h
                    | ok argVal => simp [hm] at h; rw [← h]; exact ⟨rfl, rfl⟩
                  · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                    simp at h; rw [← h]; exact ⟨rfl, rfl⟩
                rw [htvOut.1, htvOut.2]
                have hrel : relroBlocksRange relro (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)) 16 = false :=
                  Bool.eq_false_iff.mpr h6
                simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at h4 h7
                exact ⟨htw, hte, by omega, by omega, by omega, by omega, by omega, hrel⟩

theorem planCopyRelocChecked_bounds
    (loadBias imgEnd : BitVec 64) (rela : Rela64) (symAddr symSize : BitVec 64)
    (relro : Option RelroRegion) (tw te : Bool) (plan : CopyRelocPlan)
    (h : planCopyRelocChecked loadBias imgEnd rela symAddr symSize relro tw te = Except.ok plan) :
    tw = true ∧ te = false ∧
    plan.copySize.toNat > 0 ∧
    plan.srcVa.toNat + plan.copySize.toNat ≤ el0UserLimit64.toNat ∧
    plan.targetVa.toNat + plan.copySize.toNat ≤ imgEnd.toNat ∧
    plan.targetVa.toNat + plan.copySize.toNat ≤ el0UserLimit64.toNat ∧
    relroBlocksRange relro plan.targetVa plan.copySize.toNat = false := by
  have hel : el0UserLimit64.toNat = 0x0001000000000000 := rfl
  unfold planCopyRelocChecked at h
  by_cases h1 : (relocType rela.rInfo != rAarch64Copy32) = true
  · simp [h1] at h
  · by_cases h2 : (!tw || te) = true
    · simp [h1, h2] at h
    · by_cases h3 : (symSize.toNat == 0 || symAddr.toNat == 0 || symAddr.toNat >= el0UserLimit64.toNat ||
          el0UserLimit64.toNat - symAddr.toNat < symSize.toNat) = true
      · simp [h1, h2, h3] at h
      · by_cases h4 : (loadBias.toNat > el0UserLimit64.toNat || el0UserLimit64.toNat - loadBias.toNat < rela.rOffset.toNat) = true
        · simp [h1, h2, h3, h4] at h
        · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte] at h
          have htw : tw = true := by cases tw <;> simp_all
          have hte : te = false := by cases te <;> simp_all
          by_cases h5 : ((BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat >= imgEnd.toNat ||
              imgEnd.toNat - (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat < symSize.toNat ||
              el0UserLimit64.toNat - (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)).toNat < symSize.toNat) = true
          · simp only [h5, ↓reduceIte] at h; cases h
          · by_cases h6 : relroBlocksRange relro (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)) symSize.toNat = true
            · simp only [h5, h6, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [h5, h6, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
              rw [← h]
              dsimp only
              have hrel : relroBlocksRange relro (BitVec.ofNat 64 (loadBias.toNat + rela.rOffset.toNat)) symSize.toNat = false :=
                Bool.eq_false_iff.mpr h6
              simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h3 h5
              exact ⟨htw, hte, by omega, by omega, by omega, by omega, hrel⟩

theorem applyAarch64RelaWithCtx_dtpmod_rejects_zero
    (loadBias imgEnd : BitVec 64) (rela : Rela64) (symAddr : BitVec 64)
    (ctx : TlsRelocCtx) (relro : Option RelroRegion) (tw te : Bool)
    (hkind : relocType rela.rInfo = rAarch64TlsDtpmod64_32)
    (hzero : ctx.dtpmod.toNat = 0) :
    ∃ err, applyAarch64RelaWithCtx loadBias imgEnd rela symAddr ctx relro tw te = Except.error err := by
  unfold applyAarch64RelaWithCtx
  simp only [hkind]
  repeat (first | split | simp_all | exact ⟨_, rfl⟩)

def wxCheckMmapMprotectMremap (prot maxProt : BitVec 32) : Bool :=
  isValidWxProt prot &&
  isValidWxProt maxProt &&
  ((prot.toNat &&& protWrite32.toNat) == 0 || (maxProt.toNat &&& protWrite32.toNat) != 0) &&
  ((prot.toNat &&& protExec32.toNat) == 0 || (maxProt.toNat &&& protExec32.toNat) != 0)

theorem wxCheckMmapMprotectMremap_blocks_wx_and_relro_escalation :
    wxCheckMmapMprotectMremap (protWrite32 ||| protExec32) (protRead32 ||| protWrite32 ||| protExec32) = false ∧
    wxCheckMmapMprotectMremap (relroFreezeToProtRead (protRead32 ||| protWrite32)) protRead32 = true ∧
    wxCheckMmapMprotectMremap (protRead32 ||| protWrite32) (relroFreezeToProtRead (protRead32 ||| protWrite32)) = false := by
  decide

structure OfdRefState where
  openProcFds : List Nat
  inFlightUnixQueue : List Nat
  resourceActive : Nat → Bool

def ofdHasLiveRef (st : OfdRefState) (ofdId : Nat) : Bool :=
  st.openProcFds.contains ofdId || st.inFlightUnixQueue.contains ofdId

def ofdInvariant (st : OfdRefState) : Prop :=
  ∀ ofdId, ofdHasLiveRef st ofdId = true → st.resourceActive ofdId = true

def closeProcFdOfd (st : OfdRefState) (ofdId : Nat) : OfdRefState :=
  let open' := st.openProcFds.erase ofdId
  let active' := fun id =>
    if id == ofdId && !(open'.contains ofdId || st.inFlightUnixQueue.contains ofdId) then false
    else st.resourceActive id
  { openProcFds := open', inFlightUnixQueue := st.inFlightUnixQueue, resourceActive := active' }

def recvmsgScmRightsOfd (st : OfdRefState) (ofdId : Nat) : OfdRefState :=
  if st.inFlightUnixQueue.contains ofdId then
    { openProcFds := ofdId :: st.openProcFds
      inFlightUnixQueue := st.inFlightUnixQueue.erase ofdId
      resourceActive := st.resourceActive }
  else
    st

theorem closeProcFdOfd_preserves_ofdInvariant (st : OfdRefState)
    (hinv : ofdInvariant st) (target : Nat) :
    ofdInvariant (closeProcFdOfd st target) := by
  intro id hid
  unfold closeProcFdOfd at hid ⊢
  unfold ofdHasLiveRef at hid
  dsimp only at hid ⊢
  by_cases heq : id = target
  · subst heq
    have hcond : ((id == id) && !((st.openProcFds.erase id).contains id || st.inFlightUnixQueue.contains id)) = false := by
      rw [hid]; simp
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    apply hinv
    unfold ofdHasLiveRef
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hid ⊢
    rcases hid with hm | hm
    · exact Or.inl (List.mem_of_mem_erase hm)
    · exact Or.inr hm
  · have hne : (id == target) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply hinv
    unfold ofdHasLiveRef
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hid ⊢
    rcases hid with hm | hm
    · exact Or.inl (List.mem_of_mem_erase hm)
    · exact Or.inr hm

theorem closeProcFdOfd_preserves_inflight_resource (st : OfdRefState)
    (hinv : ofdInvariant st) (ofdId : Nat)
    (hinq : ofdId ∈ st.inFlightUnixQueue) :
    (closeProcFdOfd st ofdId).resourceActive ofdId = true ∧
    (recvmsgScmRightsOfd (closeProcFdOfd st ofdId) ofdId).resourceActive ofdId = true ∧
    ofdId ∈ (recvmsgScmRightsOfd (closeProcFdOfd st ofdId) ofdId).openProcFds := by
  have h1 : (closeProcFdOfd st ofdId).resourceActive ofdId = true := by
    apply closeProcFdOfd_preserves_ofdInvariant st hinv ofdId ofdId
    unfold ofdHasLiveRef closeProcFdOfd
    simp [hinq]
  have hcont : ofdId ∈ (closeProcFdOfd st ofdId).inFlightUnixQueue := by
    unfold closeProcFdOfd
    exact hinq
  refine ⟨h1, ?_, ?_⟩
  · unfold recvmsgScmRightsOfd
    simp [hcont, h1]
  · unfold recvmsgScmRightsOfd
    simp [hcont]

theorem closeProcFdOfd_frees_when_last_ref_gone (st : OfdRefState) (ofdId : Nat)
    (hnotOpen : ofdId ∉ st.openProcFds.erase ofdId)
    (hnotQueue : ofdId ∉ st.inFlightUnixQueue) :
    (closeProcFdOfd st ofdId).resourceActive ofdId = false := by
  unfold closeProcFdOfd
  simp [hnotOpen, hnotQueue]

theorem witness_relr_and_tlsdesc_and_copy_negative_rejected :
    applyAarch64RelaWithCtx (BitVec.ofNat 64 0x400000) (BitVec.ofNat 64 0x410000)
      { rOffset := BitVec.ofNat 64 0x1000, rInfo := BitVec.ofNat 64 1028, rAddend := BitVec.ofNat 64 0 }
      (BitVec.ofNat 64 0)
      { dtpmod := 0#64, tcbOffset := 16#64, tlsTotalAlloc := 64#64, tlsMemsz := 32#64, tlsdescResolverVa := 0x401000#64, tlsdescArg := 0#64 }
      none true false = Except.error .tlsAlignmentViolation ∧
    applyAarch64TlsdescChecked (BitVec.ofNat 64 0x400000) (BitVec.ofNat 64 0x410000)
      { rOffset := BitVec.ofNat 64 0x1004, rInfo := BitVec.ofNat 64 1031, rAddend := BitVec.ofNat 64 0 }
      { dtpmod := 1#64, tcbOffset := 16#64, tlsTotalAlloc := 64#64, tlsMemsz := 32#64, tlsdescResolverVa := 0x401000#64, tlsdescArg := 0#64 }
      (BitVec.ofNat 64 8) none true false = Except.error .relocTargetOutOfBounds ∧
    planCopyRelocChecked (BitVec.ofNat 64 0x400000) (BitVec.ofNat 64 0x410000)
      { rOffset := BitVec.ofNat 64 0x1000, rInfo := BitVec.ofNat 64 1024, rAddend := BitVec.ofNat 64 0 }
      (BitVec.ofNat 64 0x500000) (BitVec.ofNat 64 0) none true false = Except.error .relocTargetOutOfBounds := by
  exact ⟨rfl, rfl, rfl⟩

structure VmaPermState where
  active : Bool
  startVa : BitVec 64
  len : BitVec 64
  prot : BitVec 32
  maxProt : BitVec 32
  deriving DecidableEq, Repr

def freezeVmaRelroFull (v : VmaPermState) : Except Int VmaPermState :=
  if !v.active || v.len.toNat == 0 then
    Except.error (-12)
  else if (v.maxProt.toNat &&& protRead32.toNat) == 0 then
    Except.error (-13)
  else
    Except.ok { v with prot := protRead32, maxProt := protRead32 }

def vmaMprotectChecked (v : VmaPermState) (newProt : BitVec 32) : Except Int VmaPermState :=
  if !v.active then
    Except.error (-12)
  else if !isValidWxProt newProt then
    Except.error (-22)
  else if ((newProt.toNat &&& protWrite32.toNat) != 0 && (v.maxProt.toNat &&& protWrite32.toNat) == 0) ||
      ((newProt.toNat &&& protExec32.toNat) != 0 && (v.maxProt.toNat &&& protExec32.toNat) == 0) ||
      ((newProt.toNat &&& protRead32.toNat) != 0 && (v.maxProt.toNat &&& protRead32.toNat) == 0) then
    Except.error (-13)
  else
    Except.ok { v with prot := newProt }

theorem freezeRelro_locks_prot_and_maxProt_and_rejects_rw_mprotect
    (v v' : VmaPermState) (h : freezeVmaRelroFull v = Except.ok v') :
    v'.prot = protRead32 ∧
    v'.maxProt = protRead32 ∧
    vmaMprotectChecked v' (protRead32 ||| protWrite32) = Except.error (-13) := by
  unfold freezeVmaRelroFull at h
  by_cases h1 : (!v.active || v.len.toNat == 0) = true
  · simp [h1] at h
  · by_cases h2 : ((v.maxProt.toNat &&& protRead32.toNat) == 0) = true
    · simp [h1, h2] at h
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      rw [← h]
      have hact : v.active = true := by cases ha : v.active <;> simp_all
      refine ⟨rfl, rfl, ?_⟩
      unfold vmaMprotectChecked
      simp [hact, protRead32, protWrite32, protExec32, isValidWxProt]

def vaRangesOverlap64 (aLo aHi bLo bHi : BitVec 64) : Bool :=
  if aLo.toNat >= aHi.toNat || bLo.toNat >= bHi.toNat then false
  else aLo.toNat < bHi.toNat && bLo.toNat < aHi.toNat

structure DualElfPlanInput where
  mainHasInterp : Bool
  interpHasInterp : Bool
  tlsBlockBase : BitVec 64
  mainTlsPresent : Bool
  mainTlsTotalAlloc : BitVec 64
  interpTlsPresent : Bool
  interpTlsTotalAlloc : BitVec 64
  mainLo : BitVec 64
  mainHi : BitVec 64
  interpLo : BitVec 64
  interpHi : BitVec 64
  deriving DecidableEq, Repr

def pageAlignUp64 (n : Nat) : Nat :=
  ((n + 4095) / 4096) * 4096

def planDualElfSecurityCheck (inp : DualElfPlanInput) : Except DynRelocError (BitVec 64) :=
  if !inp.mainHasInterp || inp.interpHasInterp then
    Except.error .elfPlanFailed
  else
    let mainSpan := if inp.mainTlsPresent then pageAlignUp64 inp.mainTlsTotalAlloc.toNat else 0
    if inp.tlsBlockBase.toNat > el0UserLimit64.toNat ||
        el0UserLimit64.toNat - inp.tlsBlockBase.toNat < mainSpan then
      Except.error .addressOutOfEl0Range
    else
      let interpTlsBase := BitVec.ofNat 64 (inp.tlsBlockBase.toNat + mainSpan)
      if vaRangesOverlap64 inp.mainLo inp.mainHi inp.interpLo inp.interpHi then
        Except.error .codeSiteOrderViolation
      else if inp.mainTlsPresent && inp.mainTlsTotalAlloc.toNat > 0 &&
          (inp.tlsBlockBase.toNat + inp.mainTlsTotalAlloc.toNat > el0UserLimit64.toNat ||
           vaRangesOverlap64 inp.tlsBlockBase (BitVec.ofNat 64 (inp.tlsBlockBase.toNat + inp.mainTlsTotalAlloc.toNat)) inp.mainLo inp.mainHi ||
           vaRangesOverlap64 inp.tlsBlockBase (BitVec.ofNat 64 (inp.tlsBlockBase.toNat + inp.mainTlsTotalAlloc.toNat)) inp.interpLo inp.interpHi) then
        Except.error .codeSiteOrderViolation
      else if inp.interpTlsPresent && inp.interpTlsTotalAlloc.toNat > 0 &&
          (interpTlsBase.toNat + inp.interpTlsTotalAlloc.toNat > el0UserLimit64.toNat ||
           vaRangesOverlap64 interpTlsBase (BitVec.ofNat 64 (interpTlsBase.toNat + inp.interpTlsTotalAlloc.toNat)) inp.mainLo inp.mainHi ||
           vaRangesOverlap64 interpTlsBase (BitVec.ofNat 64 (interpTlsBase.toNat + inp.interpTlsTotalAlloc.toNat)) inp.interpLo inp.interpHi ||
           (inp.mainTlsPresent && vaRangesOverlap64 interpTlsBase (BitVec.ofNat 64 (interpTlsBase.toNat + inp.interpTlsTotalAlloc.toNat))
              inp.tlsBlockBase (BitVec.ofNat 64 (inp.tlsBlockBase.toNat + inp.mainTlsTotalAlloc.toNat)))) then
        Except.error .codeSiteOrderViolation
      else
        Except.ok interpTlsBase

theorem planDualElfSecurityCheck_rejects_nested_interp (inp : DualElfPlanInput)
    (hnested : inp.interpHasInterp = true) :
    planDualElfSecurityCheck inp = Except.error .elfPlanFailed := by
  unfold planDualElfSecurityCheck
  simp [hnested]

theorem planDualElfSecurityCheck_disjoint_tls (inp : DualElfPlanInput) (interpTlsBase : BitVec 64)
    (hm : inp.mainTlsPresent = true)
    (hok : planDualElfSecurityCheck inp = Except.ok interpTlsBase) :
    inp.tlsBlockBase.toNat + inp.mainTlsTotalAlloc.toNat ≤ interpTlsBase.toNat := by
  unfold planDualElfSecurityCheck at hok
  have hel : el0UserLimit64.toNat = 0x0001000000000000 := rfl
  repeat (first | split at hok | contradiction | simp_all)
  subst hok
  unfold pageAlignUp64
  have hlt : inp.tlsBlockBase.toNat + ((inp.mainTlsTotalAlloc.toNat + 4095) / 4096) * 4096 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

def scmRecvPrecheck (freeFdsIn3ToMax neededFds bufCap : Nat) : Except Int Unit :=
  if neededFds > 16 then Except.error (-40)
  else if bufCap < neededFds then Except.error (-28)
  else if freeFdsIn3ToMax < neededFds then Except.error (-24)
  else Except.ok ()

theorem scmRecvPrecheck_rejects_emfile_before_drain
    (freeFds neededFds bufCap : Nat)
    (hle : neededFds ≤ 16) (hcap : neededFds ≤ bufCap) (hno : freeFds < neededFds) :
    scmRecvPrecheck freeFds neededFds bufCap = Except.error (-24) := by
  unfold scmRecvPrecheck
  have h1 : ¬ (neededFds > 16) := Nat.not_lt_of_ge hle
  have h2 : ¬ (bufCap < neededFds) := Nat.not_lt_of_ge hcap
  simp [h1, h2, hno]

structure PipeScmRefState where
  procReaders : Nat
  procWriters : Nat
  queuedReaders : Nat
  queuedWriters : Nat
  deriving DecidableEq, Repr

def PipeScmRefState.totalReaders (st : PipeScmRefState) : Nat :=
  st.procReaders + st.queuedReaders

def pipeSendmsgEnqueue (st : PipeScmRefState) (isReader : Bool) : PipeScmRefState :=
  if isReader then { st with queuedReaders := st.queuedReaders + 1 }
  else { st with queuedWriters := st.queuedWriters + 1 }

def pipeRecvmsgInstall (st : PipeScmRefState) (isReader : Bool) : PipeScmRefState :=
  if isReader then
    if st.queuedReaders > 0 then
      { st with procReaders := st.procReaders + 1, queuedReaders := st.queuedReaders - 1 }
    else st
  else
    if st.queuedWriters > 0 then
      { st with procWriters := st.procWriters + 1, queuedWriters := st.queuedWriters - 1 }
    else st

def pipeCloseProcFd (st : PipeScmRefState) (isReader : Bool) : PipeScmRefState :=
  if isReader then { st with procReaders := st.procReaders - 1 }
  else { st with procWriters := st.procWriters - 1 }

theorem pipeScmRef_symmetry_and_non_premature_close (st : PipeScmRefState)
    (hproc : st.procReaders ≥ 1) :
    let st1 := pipeSendmsgEnqueue st true
    let st2 := pipeCloseProcFd st1 true
    let st3 := pipeRecvmsgInstall st2 true
    st1.totalReaders = st.totalReaders + 1 ∧
    st2.totalReaders = st.totalReaders ∧
    st2.totalReaders ≥ 1 ∧
    st3.totalReaders = st.totalReaders ∧
    st3.procReaders = st.procReaders := by
  unfold pipeSendmsgEnqueue pipeCloseProcFd pipeRecvmsgInstall PipeScmRefState.totalReaders
  dsimp only
  have hq : st.queuedReaders + 1 > 0 := Nat.succ_pos _
  simp only [↓reduceIte, hq]
  omega

def maxGuestPages : Nat := 262144
def maxMappedPages : Nat := 262144
def guestPoolWords : Nat := 4096
def guestPoolPageBytes : Nat := 4096
def memfdArenaLimit : Nat := 0x40000000
def memfdRegionMaxBytes : Nat := 0x10000000
def maxVfsHandles : Nat := 1024
def maxMemfdRegions : Nat := 256
def maxUnixSocks : Nat := 128
def maxPipes : Nat := 64
def maxEpolls : Nat := 32

def guestPoolWordIdx (idx : Nat) : Nat := idx / 64
def guestPoolBitIdx (idx : Nat) : Nat := idx % 64
def guestPoolSeedWords (count : Nat) : Nat := (count + 63) / 64

def guestPoolContains (seeded : Bool) (basePa totalPages pa : Nat) : Bool :=
  seeded && (pa % guestPoolPageBytes == 0) && (pa ≥ basePa) && ((pa - basePa) / guestPoolPageBytes < totalPages)

theorem guestPool_1gib_layout_exact :
    guestPoolWords * 64 = maxGuestPages ∧
    maxGuestPages * guestPoolPageBytes = 0x40000000 ∧
    guestPoolWords * 8 = 32768 ∧
    maxMappedPages = maxGuestPages := by
  decide

theorem linuxd_scaled_limits_exact :
    memfdArenaLimit = 0x40000000 ∧
    memfdRegionMaxBytes = 0x10000000 ∧
    memfdRegionMaxBytes * 4 = memfdArenaLimit ∧
    maxVfsHandles = 1024 ∧
    maxMemfdRegions = 256 ∧
    maxUnixSocks = 128 ∧
    maxPipes = 64 ∧
    maxEpolls = 32 ∧
    maxUnixSocks < 255 := by
  decide

theorem guestPool_word_idx_in_bounds (idx : Nat) (h : idx < maxGuestPages) :
    guestPoolWordIdx idx < guestPoolWords ∧ guestPoolBitIdx idx < 64 := by
  unfold guestPoolWordIdx guestPoolBitIdx maxGuestPages guestPoolWords at *
  omega

theorem guestPool_seed_words_covers_all (count : Nat) (hpos : 0 < count) (hle : count ≤ maxGuestPages) :
    count ≤ guestPoolSeedWords count * 64 ∧
    1 ≤ guestPoolSeedWords count ∧
    guestPoolSeedWords count ≤ guestPoolWords := by
  unfold guestPoolSeedWords maxGuestPages guestPoolWords at *
  omega

theorem guestPoolContains_implies_in_range (seeded : Bool) (basePa totalPages pa : Nat)
    (htot : totalPages ≤ maxGuestPages)
    (h : guestPoolContains seeded basePa totalPages pa = true) :
    seeded = true ∧
    basePa ≤ pa ∧
    pa % guestPoolPageBytes = 0 ∧
    guestPoolWordIdx ((pa - basePa) / guestPoolPageBytes) < guestPoolWords ∧
    pa < basePa + maxGuestPages * guestPoolPageBytes := by
  unfold guestPoolContains guestPoolWordIdx guestPoolPageBytes maxGuestPages guestPoolWords at *
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hs, ha⟩, hge⟩, hidx⟩
  refine ⟨hs, hge, ha, ?_, ?_⟩
  · omega
  · omega

def afUnix32 : BitVec 32 := BitVec.ofNat 32 1
def afInet32 : BitVec 32 := BitVec.ofNat 32 2
def sockStream32 : BitVec 32 := BitVec.ofNat 32 1
def sockDgram32 : BitVec 32 := BitVec.ofNat 32 2
def sockNonblock32 : BitVec 32 := BitVec.ofNat 32 2048
def sockCloexec32 : BitVec 32 := BitVec.ofNat 32 524288

def errnoEperm : Int := -1
def errnoEbadf : Int := -9
def errnoEinval : Int := -22
def errnoEnosys : Int := -38
def errnoEnotsock : Int := -88
def errnoEafnosupport : Int := -97

def userRangeOk64 (addr len : BitVec 64) : Bool :=
  addr.toNat != 0 &&
  addr.toNat < el0UserLimit64.toNat &&
  len.toNat <= el0UserLimit64.toNat - addr.toNat

theorem userRangeOk64_implies_no_overflow_and_below_limit (addr len : BitVec 64)
    (h : userRangeOk64 addr len = true) :
    addr.toNat > 0 ∧
    addr.toNat + len.toNat ≤ el0UserLimit64.toNat ∧
    addr.toNat + len.toNat < 2 ^ 64 := by
  unfold userRangeOk64 at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  have hel : el0UserLimit64.toNat < 2 ^ 64 := el0UserLimit64.isLt
  omega

theorem userRangeOk64_rejects_null_wrap_and_kernel :
    userRangeOk64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 16) = false ∧
    userRangeOk64 (BitVec.ofNat 64 0xFFFFFFFFFFFFFFF0) (BitVec.ofNat 64 32) = false ∧
    userRangeOk64 (BitVec.ofNat 64 0x0000FFFFFFFFFFF0) (BitVec.ofNat 64 32) = false ∧
    userRangeOk64 el0UserLimit64 (BitVec.ofNat 64 1) = false := by
  decide

def validateSocketArgs (domain rawType : BitVec 32) : Except Int Unit :=
  if domain != afUnix32 && domain != afInet32 then
    Except.error errnoEafnosupport
  else
    let baseType := rawType.toNat &&& 0xF
    let extra := rawType.toNat &&& (0xFFFFFFFF ^^^ 0xF)
    let allowedExtra := sockNonblock32.toNat ||| sockCloexec32.toNat
    if (baseType != sockStream32.toNat && baseType != sockDgram32.toNat) ||
        (extra &&& (0xFFFFFFFF ^^^ allowedExtra)) != 0 then
      Except.error errnoEinval
    else
      Except.ok ()

theorem validateSocketArgs_rejects_bad_family (domain rawType : BitVec 32)
    (hnotUnix : domain ≠ afUnix32) (hnotInet : domain ≠ afInet32) :
    validateSocketArgs domain rawType = Except.error errnoEafnosupport := by
  unfold validateSocketArgs
  have h1 : (domain != afUnix32) = true := bne_iff_ne.mpr hnotUnix
  have h2 : (domain != afInet32) = true := bne_iff_ne.mpr hnotInet
  simp [h1, h2]

theorem validateSocketArgs_rejects_bad_type_flags (domain rawType : BitVec 32)
    (hfam : domain = afUnix32 ∨ domain = afInet32)
    (hbad : (rawType.toNat &&& 0xF ≠ 1 ∧ rawType.toNat &&& 0xF ≠ 2) ∨
      ((rawType.toNat &&& (0xFFFFFFFF ^^^ 0xF)) &&&
        (0xFFFFFFFF ^^^ (sockNonblock32.toNat ||| sockCloexec32.toNat))) ≠ 0) :
    validateSocketArgs domain rawType = Except.error errnoEinval := by
  unfold validateSocketArgs
  have hcond : (domain != afUnix32 && domain != afInet32) = false := by
    rcases hfam with rfl | rfl <;> decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rcases hbad with ⟨hb1, hb2⟩ | hfl
  · have h1 : ((rawType.toNat &&& 0xF) != sockStream32.toNat) = true := bne_iff_ne.mpr hb1
    have h2 : ((rawType.toNat &&& 0xF) != sockDgram32.toNat) = true := bne_iff_ne.mpr hb2
    simp [h1, h2]
  · have hfl' : rawType.toNat &&& 4294967280 &&&
        (4294967295 ^^^ (sockNonblock32.toNat ||| sockCloexec32.toNat)) ≠ 0 := by
      simpa using hfl
    simp [hfl']

theorem validateSocketArgs_accepts_unix_inet_valid :
    validateSocketArgs afUnix32 sockStream32 = Except.ok () ∧
    validateSocketArgs afInet32 (sockStream32 ||| sockNonblock32 ||| sockCloexec32) = Except.ok () ∧
    validateSocketArgs afInet32 sockDgram32 = Except.ok () := by
  exact ⟨rfl, rfl, rfl⟩

def checkSockFdOk (active isSock : Bool) : Except Int Unit :=
  if !active then Except.error errnoEbadf
  else if !isSock then Except.error errnoEnotsock
  else Except.ok ()

theorem checkSockFdOk_requires_active_socket (active isSock : Bool)
    (h : checkSockFdOk active isSock = Except.ok ()) :
    active = true ∧ isSock = true := by
  unfold checkSockFdOk at h
  cases active <;> cases isSock <;> simp_all

def newfstatatBufOk (v : VmaPermState) (bufVa : BitVec 64) : Bool :=
  v.active &&
  isValidWxProt v.prot &&
  ((v.prot.toNat &&& protWrite32.toNat) != 0) &&
  ((v.prot.toNat &&& protExec32.toNat) == 0) &&
  userRangeOk64 bufVa (BitVec.ofNat 64 128) &&
  v.startVa.toNat <= bufVa.toNat &&
  v.len.toNat <= el0UserLimit64.toNat - v.startVa.toNat &&
  bufVa.toNat + 128 <= v.startVa.toNat + v.len.toNat

theorem newfstatatBufOk_preserves_wx_and_bounds (v : VmaPermState) (bufVa : BitVec 64)
    (h : newfstatatBufOk v bufVa = true) :
    isValidWxProt v.prot = true ∧
    (v.prot.toNat &&& protWrite32.toNat) ≠ 0 ∧
    (v.prot.toNat &&& protExec32.toNat) = 0 ∧
    bufVa.toNat + 128 ≤ el0UserLimit64.toNat := by
  unfold newfstatatBufOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  have hrange := userRangeOk64_implies_no_overflow_and_below_limit bufVa (BitVec.ofNat 64 128) h.1.1.1.2
  have h128 : (BitVec.ofNat 64 128).toNat = 128 := rfl
  rw [h128] at hrange
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, hrange.2.1⟩

theorem newfstatatBufOk_rejects_ro_and_exec (startVa len bufVa : BitVec 64) :
    newfstatatBufOk { active := true, startVa := startVa, len := len, prot := protRead32, maxProt := protRead32 } bufVa = false ∧
    newfstatatBufOk { active := true, startVa := startVa, len := len, prot := protRead32 ||| protExec32, maxProt := protRead32 ||| protExec32 } bufVa = false := by
  unfold newfstatatBufOk
  simp [protRead32, protWrite32, protExec32]

def dispatchChrootResult (_path : BitVec 64) : Int := errnoEperm
def dispatchShmResult : Int := errnoEnosys

theorem chroot_always_eperm_and_shm_enosys (path : BitVec 64) :
    dispatchChrootResult path = errnoEperm ∧ dispatchShmResult = errnoEnosys := by
  exact ⟨rfl, rfl⟩

end BraceSys
