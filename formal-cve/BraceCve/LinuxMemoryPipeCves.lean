set_option autoImplicit false

namespace BraceCve

abbrev DomainId := Nat
abbrev SlabId := Nat
abbrev Byte := BitVec 8
abbrev Addr64 := BitVec 64
abbrev SizeClass32 := BitVec 32
abbrev FrameId := Nat
abbrev ObjId := Nat
abbrev ProcId := Nat
abbrev Vaddr := Nat
abbrev PipeId := Nat
abbrev RuleIdx := Nat
abbrev EpochGen := Nat

def zeroByte : Byte := BitVec.ofNat 8 0

def encodePtrByte (ptr : Addr64) (i : Nat) : Byte :=
  BitVec.ofNat 8 ((ptr.toNat / (256 ^ i)) % 256)

def encodeSizeByte (sz : SizeClass32) (i : Nat) : Byte :=
  BitVec.ofNat 8 ((sz.toNat / (256 ^ i)) % 256)

def readByteFn (f : Nat -> Byte) (off : Nat) : Byte :=
  f off

def writeByteFn (f : Nat -> Byte) (off : Nat) (v : Byte) : Nat -> Byte :=
  fun k => if k = off then v else f k

def zeroRangeFn (f : Nat -> Byte) (lo hi : Nat) : Nat -> Byte :=
  fun k => if lo <= k ∧ k < hi then zeroByte else f k

def writeFreeHeader (f : Nat -> Byte) (nextAddr : Addr64) (sz : SizeClass32) : Nat -> Byte :=
  fun k =>
    if k < 8 then encodePtrByte nextAddr k
    else if k < 12 then encodeSizeByte sz (k - 8)
    else if k < 16 then zeroByte
    else f k

def writeVulnFreeHeader (f : Nat -> Byte) (nextAddr : Addr64) (sz : SizeClass32) : Nat -> Byte :=
  fun k =>
    if k < 8 then encodePtrByte nextAddr k
    else if k < 12 then encodeSizeByte sz (k - 8)
    else f k

structure FrameMeta where
  frameId : FrameId
  zeroed : Bool
  mapped : Bool
  owner : Option DomainId
  bytes : Nat -> Byte

structure SlabSlot where
  owner : Option DomainId
  classSize : Nat
  bytes : Nat -> Byte
  nextPtr : Option SlabId
  nextAddr : Addr64

structure SlabAllocatorState where
  slots : SlabId -> SlabSlot
  freeHead : Option SlabId
  frames : FrameId -> FrameMeta

def writeSlotByte (s : SlabAllocatorState) (id : SlabId) (d : DomainId) (off : Nat) (v : Byte) :
    SlabAllocatorState :=
  let sl := s.slots id
  if sl.owner = some d ∧ off < sl.classSize then
    { s with slots := fun j => if j = id then { sl with bytes := writeByteFn sl.bytes off v } else s.slots j }
  else s

def freeUnscrubbed (s : SlabAllocatorState) (id : SlabId) (d : DomainId) (kernelNext : Addr64) :
    SlabAllocatorState :=
  let sl := s.slots id
  if sl.owner = some d ∧ 16 <= sl.classSize then
    let sz := BitVec.ofNat 32 sl.classSize
    let updated : SlabSlot := {
      sl with
      owner := none
      bytes := writeVulnFreeHeader sl.bytes kernelNext sz
      nextPtr := s.freeHead
      nextAddr := kernelNext
    }
    { s with
      slots := fun j => if j = id then updated else s.slots j
      freeHead := some id
    }
  else s

def allocUnscrubbed (s : SlabAllocatorState) (d : DomainId) : SlabAllocatorState × Option SlabId :=
  match s.freeHead with
  | none => (s, none)
  | some id =>
    let sl := s.slots id
    let updated : SlabSlot := { sl with owner := some d, nextPtr := none }
    ({ s with
      slots := fun j => if j = id then updated else s.slots j
      freeHead := sl.nextPtr
    }, some id)

def freeScrubPayload (s : SlabAllocatorState) (id : SlabId) (d : DomainId) (kernelNext : Addr64) :
    SlabAllocatorState :=
  let sl := s.slots id
  if sl.owner = some d ∧ 16 <= sl.classSize then
    let sz := BitVec.ofNat 32 sl.classSize
    let scrubbed := zeroRangeFn sl.bytes 16 sl.classSize
    let updated : SlabSlot := {
      sl with
      owner := none
      bytes := writeFreeHeader scrubbed kernelNext sz
      nextPtr := s.freeHead
      nextAddr := kernelNext
    }
    { s with
      slots := fun j => if j = id then updated else s.slots j
      freeHead := some id
    }
  else s

def allocScrubFull (s : SlabAllocatorState) (d : DomainId) : SlabAllocatorState × Option SlabId :=
  match s.freeHead with
  | none => (s, none)
  | some id =>
    let sl := s.slots id
    let poppedNext := sl.nextPtr
    let scrubbed := zeroRangeFn sl.bytes 0 sl.classSize
    let updated : SlabSlot := {
      sl with
      owner := some d
      bytes := scrubbed
      nextPtr := none
      nextAddr := BitVec.ofNat 64 0
    }
    ({ s with
      slots := fun j => if j = id then updated else s.slots j
      freeHead := poppedNext
    }, some id)

def reallocScrubShrink (s : SlabAllocatorState) (id : SlabId) (d : DomainId) (newSize oldSize : Nat) :
    SlabAllocatorState :=
  let sl := s.slots id
  if sl.owner = some d ∧ newSize <= oldSize ∧ oldSize <= sl.classSize then
    let updated : SlabSlot := { sl with bytes := zeroRangeFn sl.bytes newSize oldSize }
    { s with slots := fun j => if j = id then updated else s.slots j }
  else s

def zeroFrameMeta (s : SlabAllocatorState) (fid : FrameId) : SlabAllocatorState :=
  let fm := s.frames fid
  if !fm.mapped then
    let updated : FrameMeta := { fm with zeroed := true, bytes := fun _ => zeroByte }
    { s with frames := fun j => if j = fid then updated else s.frames j }
  else s

def mapFrameChecked (s : SlabAllocatorState) (fid : FrameId) (d : DomainId) : SlabAllocatorState :=
  let fm := s.frames fid
  if fm.zeroed ∧ !fm.mapped then
    let updated : FrameMeta := { fm with mapped := true, owner := some d }
    { s with frames := fun j => if j = fid then updated else s.frames j }
  else s

def freeSlotPayloadZeroInv (s : SlabAllocatorState) : Prop :=
  ∀ id off, (s.slots id).owner = none -> 12 <= off -> off < (s.slots id).classSize ->
    (s.slots id).bytes off = zeroByte

def frameZeroedBeforeMapInv (s : SlabAllocatorState) : Prop :=
  ∀ fid, (s.frames fid).zeroed = true -> (s.frames fid).mapped = false ->
    ∀ off, (s.frames fid).bytes off = zeroByte

def frameMappedMustBeZeroedInv (s : SlabAllocatorState) : Prop :=
  ∀ fid, (s.frames fid).mapped = true -> (s.frames fid).zeroed = true

def slabStateInv (s : SlabAllocatorState) : Prop :=
  freeSlotPayloadZeroInv s ∧ frameZeroedBeforeMapInv s ∧ frameMappedMustBeZeroedInv s

inductive SlabOp where
  | write (id : SlabId) (d : DomainId) (off : Nat) (v : Byte)
  | free (id : SlabId) (d : DomainId) (kernelNext : Addr64)
  | alloc (d : DomainId)
  | reallocShrink (id : SlabId) (d : DomainId) (newSize oldSize : Nat)
  | zeroFrame (fid : FrameId)
  | mapFrame (fid : FrameId) (d : DomainId)

def applySlabOp (s : SlabAllocatorState) (op : SlabOp) : SlabAllocatorState :=
  match op with
  | SlabOp.write id d off v => writeSlotByte s id d off v
  | SlabOp.free id d kn => freeScrubPayload s id d kn
  | SlabOp.alloc d => (allocScrubFull s d).1
  | SlabOp.reallocShrink id d ns os => reallocScrubShrink s id d ns os
  | SlabOp.zeroFrame fid => zeroFrameMeta s fid
  | SlabOp.mapFrame fid d => mapFrameChecked s fid d

def execSlabTrace (s : SlabAllocatorState) (ops : List SlabOp) : SlabAllocatorState :=
  match ops with
  | [] => s
  | op :: rest => execSlabTrace (applySlabOp s op) rest

def vulnAppA : DomainId := 1
def vulnAppB : DomainId := 2
def vulnSecretByte : Byte := BitVec.ofNat 8 0xA7
def vulnKernelNext : Addr64 := BitVec.ofNat 64 0xFFFF888000123456

def vulnSlabInit : SlabAllocatorState := {
  slots := fun _ => {
    owner := some vulnAppA
    classSize := 64
    bytes := fun _ => zeroByte
    nextPtr := none
    nextAddr := BitVec.ofNat 64 0
  }
  freeHead := none
  frames := fun fid => {
    frameId := fid
    zeroed := true
    mapped := false
    owner := none
    bytes := fun _ => zeroByte
  }
}

theorem unzeroed_slab_leak_vulnerable_witness :
    let s1 := writeSlotByte vulnSlabInit 0 vulnAppA 24 vulnSecretByte
    let s2 := freeUnscrubbed s1 0 vulnAppA vulnKernelNext
    let res := allocUnscrubbed s2 vulnAppB
    ∃ sid,
      res.2 = some sid ∧
      (res.1.slots sid).owner = some vulnAppB ∧
      (res.1.slots sid).bytes 24 = vulnSecretByte ∧
      (res.1.slots sid).bytes 0 = encodePtrByte vulnKernelNext 0 ∧
      (res.1.slots sid).bytes 0 ≠ zeroByte := by
  refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

theorem cve_2017_6074_freelist_pointer_leak_full_witness :
    let s1 := writeSlotByte vulnSlabInit 0 vulnAppA 24 vulnSecretByte
    let s2 := freeUnscrubbed s1 0 vulnAppA vulnKernelNext
    let res := allocUnscrubbed s2 vulnAppB
    ∃ sid,
      res.2 = some sid ∧
      (res.1.slots sid).bytes 0 = BitVec.ofNat 8 0x56 ∧
      (res.1.slots sid).bytes 1 = BitVec.ofNat 8 0x34 ∧
      (res.1.slots sid).bytes 2 = BitVec.ofNat 8 0x12 ∧
      (res.1.slots sid).bytes 8 = BitVec.ofNat 8 64 := by
  refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

theorem cve_2017_6074_secret_residual_after_free_witness :
    let s1 := writeSlotByte vulnSlabInit 0 vulnAppA 24 vulnSecretByte
    let s2 := freeUnscrubbed s1 0 vulnAppA vulnKernelNext
    (s2.slots 0).owner = none ∧ (s2.slots 0).bytes 24 = vulnSecretByte := by
  constructor <;> decide

theorem zeroRangeFn_eq_zero (f : Nat -> Byte) (lo hi off : Nat) (hlo : lo <= off) (hhi : off < hi) :
    zeroRangeFn f lo hi off = zeroByte := by
  simp [zeroRangeFn, hlo, hhi]

theorem zeroRangeFn_outside (f : Nat -> Byte) (lo hi off : Nat) (h : off < lo ∨ hi <= off) :
    zeroRangeFn f lo hi off = f off := by
  simp [zeroRangeFn]
  intro hlo hhi
  omega

theorem freeScrubPayload_zeroes_payload (s : SlabAllocatorState) (id : SlabId) (d : DomainId)
    (kn : Addr64) (hown : (s.slots id).owner = some d) (hcls : 16 <= (s.slots id).classSize)
    (off : Nat) (hlo : 12 <= off) (hhi : off < (s.slots id).classSize) :
    ((freeScrubPayload s id d kn).slots id).bytes off = zeroByte := by
  simp [freeScrubPayload, hown, hcls, writeFreeHeader, zeroRangeFn]
  split
  · omega
  · split
    · omega
    · split
      · rfl
      · split
        · rfl
        · omega

theorem freeScrubPayload_sets_owner_none (s : SlabAllocatorState) (id : SlabId) (d : DomainId)
    (kn : Addr64) (hown : (s.slots id).owner = some d) (hcls : 16 <= (s.slots id).classSize) :
    ((freeScrubPayload s id d kn).slots id).owner = none := by
  simp [freeScrubPayload, hown, hcls]

theorem freeScrubPayload_preserves_freeInv (s : SlabAllocatorState) (id : SlabId) (d : DomainId)
    (kn : Addr64) (hinv : freeSlotPayloadZeroInv s) :
    freeSlotPayloadZeroInv (freeScrubPayload s id d kn) := by
  intro j off hj hlo hhi
  unfold freeScrubPayload at hj hhi ⊢
  by_cases hcond : (s.slots id).owner = some d ∧ 16 <= (s.slots id).classSize
  · simp [hcond] at hj hhi ⊢
    by_cases hjeq : j = id
    · subst hjeq
      simp at hhi ⊢
      have h12 : ¬ off < 12 := by omega
      have h8 : ¬ off < 8 := by omega
      simp [writeFreeHeader, h8, h12]
      intro h16
      exact zeroRangeFn_eq_zero _ 16 _ off h16 hhi
    · simp [hjeq] at hj hhi ⊢
      exact hinv j off hj hlo hhi
  · simp [hcond] at hj hhi ⊢
    exact hinv j off hj hlo hhi

theorem allocScrubFull_zeroes_all (s : SlabAllocatorState) (d : DomainId) (sid : SlabId)
    (hres : (allocScrubFull s d).2 = some sid) (off : Nat) (hoff : off < (s.slots sid).classSize) :
    ((allocScrubFull s d).1.slots sid).bytes off = zeroByte := by
  unfold allocScrubFull at hres ⊢
  cases hhead : s.freeHead with
  | none =>
    simp [hhead] at hres
  | some hid =>
    simp [hhead] at hres
    subst hres
    simp [zeroRangeFn, hoff]

theorem brace_immune_unzeroed_slab_reuse (s : SlabAllocatorState) (id : SlabId) (appA appB : DomainId)
    (kn : Addr64) (off : Nat) (v : Byte)
    (hown : (s.slots id).owner = some appA) (hcls : 16 <= (s.slots id).classSize)
    (hoff : off < (s.slots id).classSize) :
    let s1 := writeSlotByte s id appA off v
    let s2 := freeScrubPayload s1 id appA kn
    let res := allocScrubFull s2 appB
    ∃ sid,
      res.2 = some sid ∧
      (res.1.slots sid).owner = some appB ∧
      (res.1.slots sid).bytes off = zeroByte := by
  have hcls1 : 16 <= ((writeSlotByte s id appA off v).slots id).classSize := by
    simp [writeSlotByte, hown, hoff, hcls]
  have hown1 : ((writeSlotByte s id appA off v).slots id).owner = some appA := by
    simp [writeSlotByte, hown, hoff]
  have hhead : (freeScrubPayload (writeSlotByte s id appA off v) id appA kn).freeHead = some id := by
    simp [freeScrubPayload, hown1, hcls1]
  have hcls2 : ((freeScrubPayload (writeSlotByte s id appA off v) id appA kn).slots id).classSize =
      (s.slots id).classSize := by
    simp [freeScrubPayload, writeSlotByte, hown, hoff, hcls]
  refine ⟨id, ?_, ?_, ?_⟩
  · simp [allocScrubFull, hhead]
  · simp [allocScrubFull, hhead]
  · exact allocScrubFull_zeroes_all _ appB id (by simp [allocScrubFull, hhead]) off (by rw [hcls2]; exact hoff)

theorem brace_immune_freelist_pointer_leak (s : SlabAllocatorState) (d : DomainId) (sid : SlabId)
    (hres : (allocScrubFull s d).2 = some sid) (hcls : 8 <= (s.slots sid).classSize)
    (i : Nat) (hi : i < 8) :
    ((allocScrubFull s d).1.slots sid).bytes i = zeroByte := by
  exact allocScrubFull_zeroes_all s d sid hres i (by omega)

theorem brace_immune_cve_2017_6074_size_class_leak (s : SlabAllocatorState) (d : DomainId)
    (sid : SlabId) (hres : (allocScrubFull s d).2 = some sid) (hcls : 12 <= (s.slots sid).classSize)
    (i : Nat) (hi : i < 12) :
    ((allocScrubFull s d).1.slots sid).bytes i = zeroByte := by
  exact allocScrubFull_zeroes_all s d sid hres i (by omega)

theorem brace_immune_realloc_shrink_residual (s : SlabAllocatorState) (id : SlabId) (d : DomainId)
    (newSize oldSize off : Nat)
    (hown : (s.slots id).owner = some d) (hord : newSize <= oldSize)
    (hbound : oldSize <= (s.slots id).classSize) (hlo : newSize <= off) (hhi : off < oldSize) :
    ((reallocScrubShrink s id d newSize oldSize).slots id).bytes off = zeroByte := by
  simp [reallocScrubShrink, hown, hord, hbound, zeroRangeFn, hlo, hhi]

theorem reallocScrubShrink_preserves_live_prefix (s : SlabAllocatorState) (id : SlabId) (d : DomainId)
    (newSize oldSize off : Nat) (hlo : off < newSize) :
    ((reallocScrubShrink s id d newSize oldSize).slots id).bytes off = (s.slots id).bytes off := by
  unfold reallocScrubShrink
  by_cases hcond : (s.slots id).owner = some d ∧ newSize <= oldSize ∧ oldSize <= (s.slots id).classSize
  · simp [hcond, zeroRangeFn]
    omega
  · simp [hcond]

theorem writeSlotByte_preserves_freeInv (s : SlabAllocatorState) (id : SlabId) (d : DomainId)
    (off : Nat) (v : Byte) (hinv : freeSlotPayloadZeroInv s) :
    freeSlotPayloadZeroInv (writeSlotByte s id d off v) := by
  intro j k hj hlo hhi
  unfold writeSlotByte at hj hhi ⊢
  by_cases hcond : (s.slots id).owner = some d ∧ off < (s.slots id).classSize
  · simp [hcond] at hj hhi ⊢
    by_cases hjeq : j = id
    · subst hjeq
      simp at hj
    · simp [hjeq] at hj hhi ⊢
      exact hinv j k hj hlo hhi
  · simp [hcond] at hj hhi ⊢
    exact hinv j k hj hlo hhi

theorem allocScrubFull_preserves_freeInv (s : SlabAllocatorState) (d : DomainId)
    (hinv : freeSlotPayloadZeroInv s) :
    freeSlotPayloadZeroInv (allocScrubFull s d).1 := by
  intro j k hj hlo hhi
  unfold allocScrubFull at hj hhi ⊢
  cases hhead : s.freeHead with
  | none =>
    simp [hhead] at hj hhi ⊢
    exact hinv j k hj hlo hhi
  | some hid =>
    simp [hhead] at hj hhi ⊢
    by_cases hjeq : j = hid
    · subst hjeq
      simp at hj
    · simp [hjeq] at hj hhi ⊢
      exact hinv j k hj hlo hhi

theorem reallocScrubShrink_preserves_freeInv (s : SlabAllocatorState) (id : SlabId) (d : DomainId)
    (newSize oldSize : Nat) (hinv : freeSlotPayloadZeroInv s) :
    freeSlotPayloadZeroInv (reallocScrubShrink s id d newSize oldSize) := by
  intro j k hj hlo hhi
  unfold reallocScrubShrink at hj hhi ⊢
  by_cases hcond : (s.slots id).owner = some d ∧ newSize <= oldSize ∧ oldSize <= (s.slots id).classSize
  · simp [hcond] at hj hhi ⊢
    by_cases hjeq : j = id
    · subst hjeq
      simp at hj
    · simp [hjeq] at hj hhi ⊢
      exact hinv j k hj hlo hhi
  · simp [hcond] at hj hhi ⊢
    exact hinv j k hj hlo hhi

theorem zeroFrameMeta_preserves_frameInv (s : SlabAllocatorState) (fid : FrameId)
    (hz : frameZeroedBeforeMapInv s) (hm : frameMappedMustBeZeroedInv s) :
    frameZeroedBeforeMapInv (zeroFrameMeta s fid) ∧
    frameMappedMustBeZeroedInv (zeroFrameMeta s fid) := by
  constructor
  · intro j hjz hjm off
    unfold zeroFrameMeta at hjz hjm ⊢
    by_cases hnm : (s.frames fid).mapped = false
    · simp [hnm] at hjz hjm ⊢
      by_cases hjeq : j = fid
      · subst hjeq
        simp
      · simp [hjeq] at hjz hjm ⊢
        exact hz j hjz hjm off
    · simp [hnm] at hjz hjm ⊢
      exact hz j hjz hjm off
  · intro j hjm
    unfold zeroFrameMeta at hjm ⊢
    by_cases hnm : (s.frames fid).mapped = false
    · simp [hnm] at hjm ⊢
      by_cases hjeq : j = fid
      · subst hjeq
        simp at hjm
      · simp [hjeq] at hjm ⊢
        exact hm j hjm
    · simp [hnm] at hjm ⊢
      exact hm j hjm

theorem mapFrameChecked_requires_zeroed (s : SlabAllocatorState) (fid : FrameId) (d : DomainId)
    (hinv : frameZeroedBeforeMapInv s) (hz : (s.frames fid).zeroed = true)
    (hnm : (s.frames fid).mapped = false) (off : Nat) :
    ((mapFrameChecked s fid d).frames fid).bytes off = zeroByte := by
  simp [mapFrameChecked, hz, hnm]
  exact hinv fid hz hnm off

theorem mapFrameChecked_preserves_frameInv (s : SlabAllocatorState) (fid : FrameId) (d : DomainId)
    (hz : frameZeroedBeforeMapInv s) (hm : frameMappedMustBeZeroedInv s) :
    frameZeroedBeforeMapInv (mapFrameChecked s fid d) ∧
    frameMappedMustBeZeroedInv (mapFrameChecked s fid d) := by
  constructor
  · intro j hjz hjm off
    unfold mapFrameChecked at hjz hjm ⊢
    by_cases hcond : (s.frames fid).zeroed = true ∧ (s.frames fid).mapped = false
    · simp [hcond] at hjz hjm ⊢
      by_cases hjeq : j = fid
      · subst hjeq
        simp at hjm
      · simp [hjeq] at hjz hjm ⊢
        exact hz j hjz hjm off
    · simp [hcond] at hjz hjm ⊢
      exact hz j hjz hjm off
  · intro j hjm
    unfold mapFrameChecked at hjm ⊢
    by_cases hcond : (s.frames fid).zeroed = true ∧ (s.frames fid).mapped = false
    · simp [hcond] at hjm ⊢
      by_cases hjeq : j = fid
      · subst hjeq
        simp
      · simp [hjeq] at hjm ⊢
        exact hm j hjm
    · simp [hcond] at hjm ⊢
      exact hm j hjm

theorem applySlabOp_preserves_inv (s : SlabAllocatorState) (op : SlabOp) (hinv : slabStateInv s) :
    slabStateInv (applySlabOp s op) := by
  rcases hinv with ⟨hfree, hfz, hfm⟩
  cases op with
  | write id d off v =>
    refine ⟨writeSlotByte_preserves_freeInv s id d off v hfree, ?_, ?_⟩
    · unfold applySlabOp writeSlotByte
      by_cases h : (s.slots id).owner = some d ∧ off < (s.slots id).classSize <;> simp [h] <;> exact hfz
    · unfold applySlabOp writeSlotByte
      by_cases h : (s.slots id).owner = some d ∧ off < (s.slots id).classSize <;> simp [h] <;> exact hfm
  | free id d kn =>
    refine ⟨freeScrubPayload_preserves_freeInv s id d kn hfree, ?_, ?_⟩
    · unfold applySlabOp freeScrubPayload
      by_cases h : (s.slots id).owner = some d ∧ 16 <= (s.slots id).classSize <;> simp [h] <;> exact hfz
    · unfold applySlabOp freeScrubPayload
      by_cases h : (s.slots id).owner = some d ∧ 16 <= (s.slots id).classSize <;> simp [h] <;> exact hfm
  | alloc d =>
    refine ⟨allocScrubFull_preserves_freeInv s d hfree, ?_, ?_⟩
    · unfold applySlabOp allocScrubFull
      cases s.freeHead <;> exact hfz
    · unfold applySlabOp allocScrubFull
      cases s.freeHead <;> exact hfm
  | reallocShrink id d ns os =>
    refine ⟨reallocScrubShrink_preserves_freeInv s id d ns os hfree, ?_, ?_⟩
    · unfold applySlabOp reallocScrubShrink
      by_cases h : (s.slots id).owner = some d ∧ ns <= os ∧ os <= (s.slots id).classSize <;> simp [h] <;> exact hfz
    · unfold applySlabOp reallocScrubShrink
      by_cases h : (s.slots id).owner = some d ∧ ns <= os ∧ os <= (s.slots id).classSize <;> simp [h] <;> exact hfm
  | zeroFrame fid =>
    have hf := zeroFrameMeta_preserves_frameInv s fid hfz hfm
    refine ⟨?_, hf.1, hf.2⟩
    unfold applySlabOp zeroFrameMeta
    by_cases h : (s.frames fid).mapped = false <;> simp [h] <;> exact hfree
  | mapFrame fid d =>
    have hf := mapFrameChecked_preserves_frameInv s fid d hfz hfm
    refine ⟨?_, hf.1, hf.2⟩
    unfold applySlabOp mapFrameChecked
    by_cases h : (s.frames fid).zeroed = true ∧ (s.frames fid).mapped = false <;> simp [h] <;> exact hfree

theorem execSlabTrace_preserves_inv (ops : List SlabOp) (s : SlabAllocatorState)
    (hinv : slabStateInv s) :
    slabStateInv (execSlabTrace s ops) := by
  induction ops generalizing s with
  | nil => exact hinv
  | cons op rest ih =>
    exact ih (applySlabOp s op) (applySlabOp_preserves_inv s op hinv)

theorem brace_immune_multi_tenant_trace (s0 : SlabAllocatorState) (ops : List SlabOp)
    (appB : DomainId) (sid : SlabId) (hinv : slabStateInv s0)
    (hres : (allocScrubFull (execSlabTrace s0 ops) appB).2 = some sid) :
    let sf := execSlabTrace s0 ops
    let res := allocScrubFull sf appB
    slabStateInv sf ∧
    (∀ off, off < (sf.slots sid).classSize -> (res.1.slots sid).bytes off = zeroByte) ∧
    (∀ i, i < 8 -> i < (sf.slots sid).classSize -> (res.1.slots sid).bytes i = zeroByte) ∧
    (∀ foff, (sf.slots foff).owner = none ->
      ∀ off, 12 <= off -> off < (sf.slots foff).classSize ->
        (sf.slots foff).bytes off = zeroByte) := by
  have hinvf : slabStateInv (execSlabTrace s0 ops) := execSlabTrace_preserves_inv ops s0 hinv
  refine ⟨hinvf, ?_, ?_, ?_⟩
  · intro off hoff
    exact allocScrubFull_zeroes_all _ appB sid hres off hoff
  · intro i hi hcls
    exact allocScrubFull_zeroes_all _ appB sid hres i hcls
  · intro foff hown off hlo hhi
    exact hinvf.1 foff off hown hlo hhi

theorem brace_immune_cve_2017_6074_map_unzeroed_noop (s : SlabAllocatorState) (fid : FrameId)
    (d : DomainId) (hunz : (s.frames fid).zeroed = false) :
    mapFrameChecked s fid d = s := by
  simp [mapFrameChecked, hunz]

theorem brace_immune_cve_2017_6074_free_owner_guard (s : SlabAllocatorState) (id : SlabId)
    (d : DomainId) (kn : Addr64) (hneq : (s.slots id).owner ≠ some d) :
    freeScrubPayload s id d kn = s := by
  simp [freeScrubPayload, hneq]

theorem brace_immune_cve_2017_6074_write_owner_guard (s : SlabAllocatorState) (id : SlabId)
    (d : DomainId) (off : Nat) (v : Byte) (hneq : (s.slots id).owner ≠ some d) :
    writeSlotByte s id d off v = s := by
  simp [writeSlotByte, hneq]

structure ProtFlags where
  read : Bool
  write : Bool
  exec : Bool
deriving DecidableEq

structure CapRights where
  canRead : Bool
  canWrite : Bool
  canExec : Bool
deriving DecidableEq

def wxValid (p : ProtFlags) : Bool :=
  !(p.write && p.exec)

def protSub (a b : ProtFlags) : Bool :=
  (!a.read || b.read) && (!a.write || b.write) && (!a.exec || b.exec)

inductive PteTarget where
  | roShared (obj : ObjId)
  | privateCow (fid : FrameId)
deriving DecidableEq

structure VulnCowState where
  backing : ObjId -> Nat -> Byte
  privFrame : FrameId -> Nat -> Byte
  pte : Option PteTarget
  midFaultRetryReady : Bool

def vulnCowPreparePrivate (s : VulnCowState) (fid : FrameId) : VulnCowState :=
  { s with pte := some (PteTarget.privateCow fid), midFaultRetryReady := true }

def vulnCowMadviseDrop (s : VulnCowState) : VulnCowState :=
  { s with pte := none }

def vulnCowRetryWrite (s : VulnCowState) (obj : ObjId) (off : Nat) (val : Byte) : VulnCowState :=
  match s.pte with
  | some (PteTarget.privateCow fid) =>
    { s with privFrame := fun j k => if j = fid ∧ k = off then val else s.privFrame j k }
  | _ =>
    if s.midFaultRetryReady then
      { s with backing := fun j k => if j = obj ∧ k = off then val else s.backing j k }
    else s

def vulnRoObj : ObjId := 7
def vulnPayloadByte : Byte := BitVec.ofNat 8 0x7F

def vulnCowInit : VulnCowState := {
  backing := fun _ _ => zeroByte
  privFrame := fun _ _ => zeroByte
  pte := some (PteTarget.roShared vulnRoObj)
  midFaultRetryReady := false
}

theorem cve_2016_5195_dirty_cow_vulnerable_witness :
    let s1 := vulnCowPreparePrivate vulnCowInit 10
    let s2 := vulnCowMadviseDrop s1
    let s3 := vulnCowRetryWrite s2 vulnRoObj 0 vulnPayloadByte
    s2.pte = none ∧
    s3.backing vulnRoObj 0 = vulnPayloadByte ∧
    s3.backing vulnRoObj 0 ≠ vulnCowInit.backing vulnRoObj 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

structure VmaEntry where
  objId : ObjId
  maxProt : ProtFlags
  curProt : ProtFlags
  rights : CapRights

structure CowSystemState where
  backing : ObjId -> Nat -> Byte
  backingRo : ObjId -> Bool
  privFrames : FrameId -> Nat -> Byte
  vmas : ProcId -> Vaddr -> Option VmaEntry
  ptes : ProcId -> Vaddr -> Option PteTarget
  nextFrame : FrameId

def resolveCowWriteFault (s : CowSystemState) (p : ProcId) (va : Vaddr) (off : Nat) (val : Byte) :
    CowSystemState :=
  match s.vmas p va with
  | none => s
  | some vma =>
    if !vma.curProt.write then s
    else
      match s.ptes p va with
      | some (PteTarget.privateCow fid) =>
        { s with privFrames := fun j k => if j = fid ∧ k = off then val else s.privFrames j k }
      | _ =>
        let fid := s.nextFrame
        let copied : Nat -> Byte := fun k => if k = off then val else s.backing vma.objId k
        { s with
          privFrames := fun j => if j = fid then copied else s.privFrames j
          ptes := fun q a => if q = p ∧ a = va then some (PteTarget.privateCow fid) else s.ptes q a
          nextFrame := fid + 1
        }

def madviseDontneed (s : CowSystemState) (p : ProcId) (va : Vaddr) : CowSystemState :=
  { s with ptes := fun q a => if q = p ∧ a = va then none else s.ptes q a }

def forkProc (s : CowSystemState) (parent child : ProcId) : CowSystemState :=
  if child = parent then s
  else
    { s with
      vmas := fun q a => if q = child then s.vmas parent a else s.vmas q a
      ptes := fun q a =>
        if q = child then
          match s.vmas parent a with
          | some vma => some (PteTarget.roShared vma.objId)
          | none => none
        else s.ptes q a
    }

def vmaMmapChecked (s : CowSystemState) (p : ProcId) (va : Vaddr) (obj : ObjId)
    (maxP curP : ProtFlags) (r : CapRights) : CowSystemState :=
  if wxValid curP && wxValid maxP && protSub curP maxP then
    let vma : VmaEntry := { objId := obj, maxProt := maxP, curProt := curP, rights := r }
    { s with
      vmas := fun q a => if q = p ∧ a = va then some vma else s.vmas q a
      ptes := fun q a => if q = p ∧ a = va then some (PteTarget.roShared obj) else s.ptes q a
    }
  else s

def vmaMprotectChecked (s : CowSystemState) (p : ProcId) (va : Vaddr) (newProt : ProtFlags) :
    CowSystemState :=
  match s.vmas p va with
  | none => s
  | some vma =>
    if wxValid newProt && protSub newProt vma.maxProt then
      let updated := { vma with curProt := newProt }
      { s with vmas := fun q a => if q = p ∧ a = va then some updated else s.vmas q a }
    else s

def directWriteChecked (s : CowSystemState) (p : ProcId) (va : Vaddr) (off : Nat) (val : Byte) :
    CowSystemState :=
  match s.vmas p va with
  | none => s
  | some vma =>
    if vma.rights.canWrite && vma.curProt.write && !s.backingRo vma.objId then
      { s with backing := fun j k => if j = vma.objId ∧ k = off then val else s.backing j k }
    else s

def vmaWxInv (s : CowSystemState) : Prop :=
  ∀ p va vma, s.vmas p va = some vma ->
    !(vma.curProt.write && vma.curProt.exec) = true ∧
    protSub vma.curProt vma.maxProt = true

inductive CowOp where
  | cowFault (p : ProcId) (va : Vaddr) (off : Nat) (val : Byte)
  | madvise (p : ProcId) (va : Vaddr)
  | fork (parent child : ProcId)
  | mmap (p : ProcId) (va : Vaddr) (obj : ObjId) (maxP curP : ProtFlags) (r : CapRights)
  | mprotect (p : ProcId) (va : Vaddr) (newProt : ProtFlags)
  | directWrite (p : ProcId) (va : Vaddr) (off : Nat) (val : Byte)

def applyCowOp (s : CowSystemState) (op : CowOp) : CowSystemState :=
  match op with
  | CowOp.cowFault p va off val => resolveCowWriteFault s p va off val
  | CowOp.madvise p va => madviseDontneed s p va
  | CowOp.fork par ch => forkProc s par ch
  | CowOp.mmap p va obj maxP curP r => vmaMmapChecked s p va obj maxP curP r
  | CowOp.mprotect p va np => vmaMprotectChecked s p va np
  | CowOp.directWrite p va off val => directWriteChecked s p va off val

def execCowTrace (s : CowSystemState) (ops : List CowOp) : CowSystemState :=
  match ops with
  | [] => s
  | op :: rest => execCowTrace (applyCowOp s op) rest

def noWriteCapForObj (s : CowSystemState) (obj : ObjId) : Prop :=
  ∀ p va vma, s.vmas p va = some vma -> vma.objId = obj -> vma.rights.canWrite = false

def opGrantsNoWriteCap (obj : ObjId) (op : CowOp) : Prop :=
  match op with
  | CowOp.mmap _ _ o _ _ r => o = obj -> r.canWrite = false
  | _ => True

def traceGrantsNoWriteCap (obj : ObjId) (ops : List CowOp) : Prop :=
  ∀ op, op ∈ ops -> opGrantsNoWriteCap obj op

theorem resolveCowWriteFault_preserves_backing (s : CowSystemState) (p : ProcId) (va : Vaddr)
    (off : Nat) (val : Byte) :
    (resolveCowWriteFault s p va off val).backing = s.backing := by
  unfold resolveCowWriteFault
  cases h : s.vmas p va with
  | none => rfl
  | some vma =>
    by_cases hw : (!vma.curProt.write) = true
    · simp [hw]
    · simp [hw]
      cases hp : s.ptes p va with
      | none => rfl
      | some tgt =>
        cases tgt <;> rfl

theorem madviseDontneed_preserves_backing (s : CowSystemState) (p : ProcId) (va : Vaddr) :
    (madviseDontneed s p va).backing = s.backing := rfl

theorem forkProc_preserves_backing (s : CowSystemState) (par ch : ProcId) :
    (forkProc s par ch).backing = s.backing := by
  unfold forkProc
  by_cases h : ch = par <;> simp [h]

theorem vmaMmapChecked_preserves_backing (s : CowSystemState) (p : ProcId) (va : Vaddr)
    (obj : ObjId) (maxP curP : ProtFlags) (r : CapRights) :
    (vmaMmapChecked s p va obj maxP curP r).backing = s.backing := by
  unfold vmaMmapChecked
  by_cases h : (wxValid curP && wxValid maxP && protSub curP maxP) = true <;> simp [h]

theorem vmaMprotectChecked_preserves_backing (s : CowSystemState) (p : ProcId) (va : Vaddr)
    (np : ProtFlags) :
    (vmaMprotectChecked s p va np).backing = s.backing := by
  unfold vmaMprotectChecked
  cases h : s.vmas p va with
  | none => rfl
  | some vma =>
    by_cases hp : (wxValid np && protSub np vma.maxProt) = true <;> simp [hp]

theorem directWriteChecked_preserves_ro_backing (s : CowSystemState) (p : ProcId) (va : Vaddr)
    (off : Nat) (val : Byte) (obj : ObjId) (hno : noWriteCapForObj s obj) :
    (directWriteChecked s p va off val).backing obj = s.backing obj := by
  unfold directWriteChecked
  cases hv : s.vmas p va with
  | none => rfl
  | some vma =>
    by_cases hcond : (vma.rights.canWrite && vma.curProt.write && !s.backingRo vma.objId) = true
    · simp [hcond]
      funext k
      have hw : vma.rights.canWrite = true := by
        simp [Bool.and_eq_true] at hcond
        exact hcond.1.1
      have hne : obj ≠ vma.objId := by
        intro heq
        have hf := hno p va vma hv heq.symm
        rw [hw] at hf
        cases hf
      simp [hne]
    · simp [hcond]

theorem applyCowOp_preserves_noWriteCap (s : CowSystemState) (obj : ObjId) (op : CowOp)
    (hno : noWriteCapForObj s obj) (hop : opGrantsNoWriteCap obj op) :
    noWriteCapForObj (applyCowOp s op) obj := by
  intro p va vma hvma hobj
  cases op with
  | cowFault qp qva off val =>
    unfold applyCowOp resolveCowWriteFault at hvma
    cases h : s.vmas qp qva with
    | none =>
      simp [h] at hvma
      exact hno p va vma hvma hobj
    | some v =>
      by_cases hw : (!v.curProt.write) = true
      · simp [h, hw] at hvma
        exact hno p va vma hvma hobj
      · simp [h, hw] at hvma
        cases hp : s.ptes qp qva with
        | none =>
          simp [hp] at hvma
          exact hno p va vma hvma hobj
        | some tgt =>
          cases tgt <;> simp [hp] at hvma <;> exact hno p va vma hvma hobj
  | madvise qp qva =>
    exact hno p va vma hvma hobj
  | fork par ch =>
    unfold applyCowOp forkProc at hvma
    by_cases hcp : ch = par
    · simp [hcp] at hvma
      exact hno p va vma hvma hobj
    · simp [hcp] at hvma
      by_cases hpc : p = ch
      · simp [hpc] at hvma
        exact hno par va vma hvma hobj
      · simp [hpc] at hvma
        exact hno p va vma hvma hobj
  | mmap qp qva o maxP curP r =>
    unfold applyCowOp vmaMmapChecked at hvma
    by_cases hcond : (wxValid curP && wxValid maxP && protSub curP maxP) = true
    · simp [hcond] at hvma
      by_cases heq : p = qp ∧ va = qva
      · simp [heq] at hvma
        subst hvma
        exact hop hobj
      · simp [heq] at hvma
        exact hno p va vma hvma hobj
    · simp [hcond] at hvma
      exact hno p va vma hvma hobj
  | mprotect qp qva np =>
    unfold applyCowOp vmaMprotectChecked at hvma
    cases h : s.vmas qp qva with
    | none =>
      simp [h] at hvma
      exact hno p va vma hvma hobj
    | some v =>
      by_cases hp : (wxValid np && protSub np v.maxProt) = true
      · simp [h, hp] at hvma
        by_cases heq : p = qp ∧ va = qva
        · simp [heq] at hvma
          subst hvma
          exact hno qp qva v h hobj
        · simp [heq] at hvma
          exact hno p va vma hvma hobj
      · simp [h, hp] at hvma
        exact hno p va vma hvma hobj
  | directWrite qp qva off val =>
    unfold applyCowOp directWriteChecked at hvma
    cases h : s.vmas qp qva with
    | none =>
      simp [h] at hvma
      exact hno p va vma hvma hobj
    | some v =>
      by_cases hc : (v.rights.canWrite && v.curProt.write && !s.backingRo v.objId) = true
      · simp [h, hc] at hvma
        exact hno p va vma hvma hobj
      · simp [h, hc] at hvma
        exact hno p va vma hvma hobj

theorem applyCowOp_preserves_ro_backing (s : CowSystemState) (obj : ObjId) (op : CowOp)
    (hno : noWriteCapForObj s obj) :
    (applyCowOp s op).backing obj = s.backing obj := by
  cases op with
  | cowFault p va off val =>
    exact congrFun (resolveCowWriteFault_preserves_backing s p va off val) obj
  | madvise p va =>
    exact congrFun (madviseDontneed_preserves_backing s p va) obj
  | fork par ch =>
    exact congrFun (forkProc_preserves_backing s par ch) obj
  | mmap p va o maxP curP r =>
    exact congrFun (vmaMmapChecked_preserves_backing s p va o maxP curP r) obj
  | mprotect p va np =>
    exact congrFun (vmaMprotectChecked_preserves_backing s p va np) obj
  | directWrite p va off val =>
    exact directWriteChecked_preserves_ro_backing s p va off val obj hno

theorem brace_immune_cve_2016_5195_dirty_cow (s0 : CowSystemState) (obj : ObjId)
    (ops : List CowOp) (hno : noWriteCapForObj s0 obj) (htr : traceGrantsNoWriteCap obj ops) :
    (execCowTrace s0 ops).backing obj = s0.backing obj := by
  induction ops generalizing s0 with
  | nil => rfl
  | cons op rest ih =>
    have hop : opGrantsNoWriteCap obj op := htr op (List.mem_cons_self)
    have hrest : traceGrantsNoWriteCap obj rest := fun o ho => htr o (List.mem_cons_of_mem op ho)
    have hno1 : noWriteCapForObj (applyCowOp s0 op) obj :=
      applyCowOp_preserves_noWriteCap s0 obj op hno hop
    have hstep : (applyCowOp s0 op).backing obj = s0.backing obj :=
      applyCowOp_preserves_ro_backing s0 obj op hno
    calc
      (execCowTrace (applyCowOp s0 op) rest).backing obj
          = (applyCowOp s0 op).backing obj := ih (applyCowOp s0 op) hno1 hrest
      _ = s0.backing obj := hstep

theorem applyCowOp_preserves_wxInv (s : CowSystemState) (op : CowOp) (hinv : vmaWxInv s) :
    vmaWxInv (applyCowOp s op) := by
  intro p va vma hvma
  cases op with
  | cowFault qp qva off val =>
    unfold applyCowOp resolveCowWriteFault at hvma
    cases h : s.vmas qp qva with
    | none =>
      simp [h] at hvma
      exact hinv p va vma hvma
    | some v =>
      by_cases hw : (!v.curProt.write) = true
      · simp [h, hw] at hvma
        exact hinv p va vma hvma
      · simp [h, hw] at hvma
        cases hp : s.ptes qp qva with
        | none =>
          simp [hp] at hvma
          exact hinv p va vma hvma
        | some tgt =>
          cases tgt <;> simp [hp] at hvma <;> exact hinv p va vma hvma
  | madvise qp qva =>
    exact hinv p va vma hvma
  | fork par ch =>
    unfold applyCowOp forkProc at hvma
    by_cases hcp : ch = par
    · simp [hcp] at hvma
      exact hinv p va vma hvma
    · simp [hcp] at hvma
      by_cases hpc : p = ch
      · simp [hpc] at hvma
        exact hinv par va vma hvma
      · simp [hpc] at hvma
        exact hinv p va vma hvma
  | mmap qp qva o maxP curP r =>
    unfold applyCowOp vmaMmapChecked at hvma
    by_cases hcond : (wxValid curP && wxValid maxP && protSub curP maxP) = true
    · simp [hcond] at hvma
      by_cases heq : p = qp ∧ va = qva
      · simp [heq] at hvma
        subst hvma
        simp [Bool.and_eq_true, wxValid] at hcond
        exact ⟨by simp [hcond.1.1], hcond.2⟩
      · simp [heq] at hvma
        exact hinv p va vma hvma
    · simp [hcond] at hvma
      exact hinv p va vma hvma
  | mprotect qp qva np =>
    unfold applyCowOp vmaMprotectChecked at hvma
    cases h : s.vmas qp qva with
    | none =>
      simp [h] at hvma
      exact hinv p va vma hvma
    | some v =>
      by_cases hp : (wxValid np && protSub np v.maxProt) = true
      · simp [h, hp] at hvma
        by_cases heq : p = qp ∧ va = qva
        · simp [heq] at hvma
          subst hvma
          simp [Bool.and_eq_true, wxValid] at hp
          exact ⟨by simp [hp.1], hp.2⟩
        · simp [heq] at hvma
          exact hinv p va vma hvma
      · simp [h, hp] at hvma
        exact hinv p va vma hvma
  | directWrite qp qva off val =>
    unfold applyCowOp directWriteChecked at hvma
    cases h : s.vmas qp qva with
    | none =>
      simp [h] at hvma
      exact hinv p va vma hvma
    | some v =>
      by_cases hc : (v.rights.canWrite && v.curProt.write && !s.backingRo v.objId) = true
      · simp [h, hc] at hvma
        exact hinv p va vma hvma
      · simp [h, hc] at hvma
        exact hinv p va vma hvma

theorem brace_immune_vma_wx_invariant (s0 : CowSystemState) (ops : List CowOp)
    (hinv : vmaWxInv s0) :
    vmaWxInv (execCowTrace s0 ops) := by
  induction ops generalizing s0 with
  | nil => exact hinv
  | cons op rest ih =>
    exact ih (applyCowOp s0 op) (applyCowOp_preserves_wxInv s0 op hinv)

theorem brace_immune_cve_2016_5195_madvise_retry_safe (s : CowSystemState) (p : ProcId)
    (va : Vaddr) (off : Nat) (val : Byte) (obj : ObjId) :
    (resolveCowWriteFault (madviseDontneed (resolveCowWriteFault s p va off val) p va)
      p va off val).backing obj = s.backing obj := by
  rw [resolveCowWriteFault_preserves_backing, madviseDontneed_preserves_backing,
    resolveCowWriteFault_preserves_backing]

theorem brace_immune_cve_2016_5195_ro_obj_direct_write_blocked (s : CowSystemState) (p : ProcId)
    (va : Vaddr) (off : Nat) (val : Byte) (vma : VmaEntry)
    (hv : s.vmas p va = some vma) (hro : s.backingRo vma.objId = true) :
    directWriteChecked s p va off val = s := by
  simp [directWriteChecked, hv, hro]

theorem brace_immune_cve_2016_5195_mprotect_cannot_exceed_max (s : CowSystemState) (p : ProcId)
    (va : Vaddr) (np : ProtFlags) (vma : VmaEntry)
    (hv : s.vmas p va = some vma) (hnot : protSub np vma.maxProt = false) :
    vmaMprotectChecked s p va np = s := by
  simp [vmaMprotectChecked, hv, hnot]

theorem brace_immune_cve_2016_5195_mprotect_rejects_wx (s : CowSystemState) (p : ProcId)
    (va : Vaddr) (np : ProtFlags) (vma : VmaEntry)
    (hv : s.vmas p va = some vma) (hw : np.write = true) (hx : np.exec = true) :
    vmaMprotectChecked s p va np = s := by
  simp [vmaMprotectChecked, hv, wxValid, hw, hx]

theorem brace_immune_cve_2016_5195_mmap_rejects_wx (s : CowSystemState) (p : ProcId)
    (va : Vaddr) (obj : ObjId) (maxP curP : ProtFlags) (r : CapRights)
    (hw : curP.write = true) (hx : curP.exec = true) :
    vmaMmapChecked s p va obj maxP curP r = s := by
  simp [vmaMmapChecked, wxValid, hw, hx]

theorem brace_immune_cve_2016_5195_fork_child_ro_pte (s : CowSystemState) (par ch : ProcId)
    (va : Vaddr) (vma : VmaEntry) (hne : ch ≠ par) (hv : s.vmas par va = some vma) :
    (forkProc s par ch).ptes ch va = some (PteTarget.roShared vma.objId) := by
  simp [forkProc, hne, hv]

theorem brace_immune_cve_2016_5195_backing_ro_flags_immutable (s0 : CowSystemState)
    (ops : List CowOp) :
    (execCowTrace s0 ops).backingRo = s0.backingRo := by
  induction ops generalizing s0 with
  | nil => rfl
  | cons op rest ih =>
    have hstep : (applyCowOp s0 op).backingRo = s0.backingRo := by
      cases op with
      | cowFault p va off val =>
        dsimp [applyCowOp, resolveCowWriteFault]
        cases s0.vmas p va with
        | none => rfl
        | some vma =>
          by_cases hw : vma.curProt.write = false
          · simp [hw]
          · simp [hw]
            cases s0.ptes p va with
            | none => rfl
            | some tgt => cases tgt <;> rfl
      | madvise p va => rfl
      | fork par ch =>
        dsimp [applyCowOp, forkProc]
        by_cases h : ch = par <;> simp [h]
      | mmap p va obj maxP curP r =>
        dsimp [applyCowOp, vmaMmapChecked]
        by_cases h : (wxValid curP && wxValid maxP && protSub curP maxP) = true <;> simp [h]
      | mprotect p va np =>
        dsimp [applyCowOp, vmaMprotectChecked]
        cases s0.vmas p va with
        | none => rfl
        | some vma =>
          by_cases hp : (wxValid np && protSub np vma.maxProt) = true <;> simp [hp]
      | directWrite p va off val =>
        dsimp [applyCowOp, directWriteChecked]
        cases s0.vmas p va with
        | none => rfl
        | some vma =>
          by_cases hc : (vma.rights.canWrite && vma.curProt.write && !s0.backingRo vma.objId) = true <;>
            simp [hc]
    calc
      (execCowTrace (applyCowOp s0 op) rest).backingRo
          = (applyCowOp s0 op).backingRo := ih (applyCowOp s0 op)
      _ = s0.backingRo := hstep

structure VulnPipeBuf where
  frameId : FrameId
  canMerge : Bool
  offset : Nat
  len : Nat
  isPageCache : Bool

structure VulnPipeState where
  pageCache : FrameId -> Nat -> Byte
  slot : VulnPipeBuf

def vulnPipeWriteInitial (s : VulnPipeState) : VulnPipeState :=
  { s with slot := { s.slot with canMerge := true, len := 1 } }

def vulnPipeReadNoClear (s : VulnPipeState) : VulnPipeState :=
  { s with slot := { s.slot with len := 0 } }

def vulnPipeSpliceRoCache (s : VulnPipeState) (fid : FrameId) : VulnPipeState :=
  { s with slot := { s.slot with frameId := fid, offset := 0, len := 1, isPageCache := true } }

def vulnPipeMergeWrite (s : VulnPipeState) (val : Byte) : VulnPipeState :=
  if s.slot.canMerge then
    let fid := s.slot.frameId
    let off := s.slot.offset + s.slot.len
    { s with pageCache := fun j k => if j = fid ∧ k = off then val else s.pageCache j k }
  else s

def vulnRoCacheFrame : FrameId := 42
def vulnInjectedByte : Byte := BitVec.ofNat 8 0x58

def vulnPipeInit : VulnPipeState := {
  pageCache := fun _ _ => zeroByte
  slot := {
    frameId := 0
    canMerge := false
    offset := 0
    len := 0
    isPageCache := false
  }
}

theorem cve_2022_0847_dirty_pipe_vulnerable_witness :
    let s1 := vulnPipeWriteInitial vulnPipeInit
    let s2 := vulnPipeReadNoClear s1
    let s3 := vulnPipeSpliceRoCache s2 vulnRoCacheFrame
    let s4 := vulnPipeMergeWrite s3 vulnInjectedByte
    s3.slot.canMerge = true ∧
    s3.slot.isPageCache = true ∧
    s4.pageCache vulnRoCacheFrame 1 = vulnInjectedByte ∧
    s4.pageCache vulnRoCacheFrame 1 ≠ vulnPipeInit.pageCache vulnRoCacheFrame 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

structure PipeRing where
  buf : Nat -> Byte
  capacity : Nat
  readPos : Nat
  writePos : Nat
  count : Nat
  readers : Nat
  writers : Nat

structure PipeVfsState where
  vfsFrames : FrameId -> Nat -> Byte
  pipes : PipeId -> PipeRing

def inUnreadRange (p : PipeRing) (i : Nat) : Prop :=
  ∃ k, k < p.count ∧ i = (p.readPos + k) % p.capacity

def pipeRingInv (p : PipeRing) : Prop :=
  0 < p.capacity ∧
  p.readPos < p.capacity ∧
  p.writePos < p.capacity ∧
  p.count <= p.capacity ∧
  p.writePos = (p.readPos + p.count) % p.capacity ∧
  (∀ i, ¬ inUnreadRange p i -> p.buf i = zeroByte)

def allPipesInv (s : PipeVfsState) : Prop :=
  ∀ pid, pipeRingInv (s.pipes pid)

def pipeWrite (s : PipeVfsState) (pid : PipeId) (val : Byte) : PipeVfsState :=
  let p := s.pipes pid
  if 0 < p.writers ∧ p.count < p.capacity then
    let updated : PipeRing := {
      p with
      buf := writeByteFn p.buf p.writePos val
      writePos := (p.writePos + 1) % p.capacity
      count := p.count + 1
    }
    { s with pipes := fun q => if q = pid then updated else s.pipes q }
  else s

def spliceCopyFromRo (s : PipeVfsState) (pid : PipeId) (fid : FrameId) (off : Nat) : PipeVfsState :=
  let p := s.pipes pid
  let copied := s.vfsFrames fid off
  if 0 < p.writers ∧ p.count < p.capacity then
    let updated : PipeRing := {
      p with
      buf := writeByteFn p.buf p.writePos copied
      writePos := (p.writePos + 1) % p.capacity
      count := p.count + 1
    }
    { s with pipes := fun q => if q = pid then updated else s.pipes q }
  else s

def pipeRead (s : PipeVfsState) (pid : PipeId) : PipeVfsState × Option Byte :=
  let p := s.pipes pid
  if 0 < p.readers ∧ 0 < p.count then
    let out := p.buf p.readPos
    let updated : PipeRing := {
      p with
      buf := writeByteFn p.buf p.readPos zeroByte
      readPos := (p.readPos + 1) % p.capacity
      count := p.count - 1
    }
    ({ s with pipes := fun q => if q = pid then updated else s.pipes q }, some out)
  else (s, none)

def pipeCloseReader (s : PipeVfsState) (pid : PipeId) : PipeVfsState :=
  let p := s.pipes pid
  let nr := p.readers - 1
  if nr = 0 ∧ p.writers = 0 then
    let scrubbed : PipeRing := {
      p with
      buf := fun _ => zeroByte
      readPos := 0
      writePos := 0
      count := 0
      readers := 0
      writers := 0
    }
    { s with pipes := fun q => if q = pid then scrubbed else s.pipes q }
  else
    let updated : PipeRing := { p with readers := nr }
    { s with pipes := fun q => if q = pid then updated else s.pipes q }

def pipeCloseWriter (s : PipeVfsState) (pid : PipeId) : PipeVfsState :=
  let p := s.pipes pid
  let nw := p.writers - 1
  if p.readers = 0 ∧ nw = 0 then
    let scrubbed : PipeRing := {
      p with
      buf := fun _ => zeroByte
      readPos := 0
      writePos := 0
      count := 0
      readers := 0
      writers := 0
    }
    { s with pipes := fun q => if q = pid then scrubbed else s.pipes q }
  else
    let updated : PipeRing := { p with writers := nw }
    { s with pipes := fun q => if q = pid then updated else s.pipes q }

inductive PipeOp where
  | write (pid : PipeId) (val : Byte)
  | spliceRo (pid : PipeId) (fid : FrameId) (off : Nat)
  | read (pid : PipeId)
  | closeReader (pid : PipeId)
  | closeWriter (pid : PipeId)

def applyPipeOp (s : PipeVfsState) (op : PipeOp) : PipeVfsState :=
  match op with
  | PipeOp.write pid val => pipeWrite s pid val
  | PipeOp.spliceRo pid fid off => spliceCopyFromRo s pid fid off
  | PipeOp.read pid => (pipeRead s pid).1
  | PipeOp.closeReader pid => pipeCloseReader s pid
  | PipeOp.closeWriter pid => pipeCloseWriter s pid

def execPipeTrace (s : PipeVfsState) (ops : List PipeOp) : PipeVfsState :=
  match ops with
  | [] => s
  | op :: rest => execPipeTrace (applyPipeOp s op) rest

theorem pipeRing_enqueue_preserves_inv (p : PipeRing) (val : Byte)
    (hinv : pipeRingInv p) (hroom : p.count < p.capacity) :
    pipeRingInv {
      p with
      buf := writeByteFn p.buf p.writePos val
      writePos := (p.writePos + 1) % p.capacity
      count := p.count + 1
    } := by
  rcases hinv with ⟨hcap, hrd, hwr, hcnt, hwp, hzero⟩
  refine ⟨hcap, hrd, Nat.mod_lt _ hcap, by dsimp; omega, ?_, ?_⟩
  · simp [hwp, Nat.add_assoc]
  · intro i hnot
    have hnotOld : ¬ inUnreadRange p i := by
      intro ⟨k, hk, hi⟩
      exact hnot ⟨k, by dsimp; omega, hi⟩
    have hneWr : i ≠ p.writePos := by
      intro heq
      apply hnot
      refine ⟨p.count, by dsimp; omega, ?_⟩
      dsimp
      rw [heq, hwp]
    simp [writeByteFn, hneWr]
    exact hzero i hnotOld

theorem pipeRing_dequeue_preserves_inv (p : PipeRing)
    (hinv : pipeRingInv p) (hpos : 0 < p.count) :
    pipeRingInv {
      p with
      buf := writeByteFn p.buf p.readPos zeroByte
      readPos := (p.readPos + 1) % p.capacity
      count := p.count - 1
    } := by
  rcases hinv with ⟨hcap, hrd, hwr, hcnt, hwp, hzero⟩
  refine ⟨hcap, Nat.mod_lt _ hcap, hwr, by dsimp; omega, ?_, ?_⟩
  · dsimp
    rw [hwp, Nat.mod_add_mod]
    have hsum : p.readPos + 1 + (p.count - 1) = p.readPos + p.count := by omega
    rw [hsum]
  · intro i hnot
    by_cases hirq : i = p.readPos
    · simp [writeByteFn, hirq]
    · simp [writeByteFn, hirq]
      apply hzero i
      intro ⟨k, hk, hi⟩
      cases k with
      | zero =>
        simp [Nat.mod_eq_of_lt hrd] at hi
        exact hirq hi
      | succ k' =>
        apply hnot
        refine ⟨k', by dsimp; omega, ?_⟩
        dsimp
        rw [Nat.mod_add_mod]
        have hsum : p.readPos + 1 + k' = p.readPos + (k' + 1) := by omega
        rw [hsum]
        exact hi

theorem pipeRing_scrubbed_inv (p : PipeRing) (hcap : 0 < p.capacity) :
    pipeRingInv {
      p with
      buf := fun _ => zeroByte
      readPos := 0
      writePos := 0
      count := 0
      readers := 0
      writers := 0
    } := by
  refine ⟨hcap, hcap, hcap, Nat.zero_le _, ?_, ?_⟩
  · simp
  · intro _ _
    rfl

theorem applyPipeOp_preserves_vfs (s : PipeVfsState) (op : PipeOp) :
    (applyPipeOp s op).vfsFrames = s.vfsFrames := by
  cases op with
  | write pid val =>
    unfold applyPipeOp pipeWrite
    by_cases h : 0 < (s.pipes pid).writers ∧ (s.pipes pid).count < (s.pipes pid).capacity <;>
      simp [h]
  | spliceRo pid fid off =>
    unfold applyPipeOp spliceCopyFromRo
    by_cases h : 0 < (s.pipes pid).writers ∧ (s.pipes pid).count < (s.pipes pid).capacity <;>
      simp [h]
  | read pid =>
    unfold applyPipeOp pipeRead
    by_cases h : 0 < (s.pipes pid).readers ∧ 0 < (s.pipes pid).count <;>
      simp [h]
  | closeReader pid =>
    unfold applyPipeOp pipeCloseReader
    by_cases h : (s.pipes pid).readers - 1 = 0 ∧ (s.pipes pid).writers = 0 <;>
      simp [h]
  | closeWriter pid =>
    unfold applyPipeOp pipeCloseWriter
    by_cases h : (s.pipes pid).readers = 0 ∧ (s.pipes pid).writers - 1 = 0 <;>
      simp [h]

theorem brace_immune_cve_2022_0847_dirty_pipe (s0 : PipeVfsState) (ops : List PipeOp) :
    (execPipeTrace s0 ops).vfsFrames = s0.vfsFrames := by
  induction ops generalizing s0 with
  | nil => rfl
  | cons op rest ih =>
    calc
      (execPipeTrace (applyPipeOp s0 op) rest).vfsFrames
          = (applyPipeOp s0 op).vfsFrames := ih (applyPipeOp s0 op)
      _ = s0.vfsFrames := applyPipeOp_preserves_vfs s0 op

theorem applyPipeOp_preserves_pipesInv (s : PipeVfsState) (op : PipeOp) (hinv : allPipesInv s) :
    allPipesInv (applyPipeOp s op) := by
  intro q
  cases op with
  | write pid val =>
    unfold applyPipeOp pipeWrite
    by_cases h : 0 < (s.pipes pid).writers ∧ (s.pipes pid).count < (s.pipes pid).capacity
    · simp [h]
      by_cases hq : q = pid
      · subst hq
        simp
        exact pipeRing_enqueue_preserves_inv (s.pipes q) val (hinv q) h.2
      · simp [hq]
        exact hinv q
    · simp [h]
      exact hinv q
  | spliceRo pid fid off =>
    unfold applyPipeOp spliceCopyFromRo
    by_cases h : 0 < (s.pipes pid).writers ∧ (s.pipes pid).count < (s.pipes pid).capacity
    · simp [h]
      by_cases hq : q = pid
      · subst hq
        simp
        exact pipeRing_enqueue_preserves_inv (s.pipes q) (s.vfsFrames fid off) (hinv q) h.2
      · simp [hq]
        exact hinv q
    · simp [h]
      exact hinv q
  | read pid =>
    unfold applyPipeOp pipeRead
    by_cases h : 0 < (s.pipes pid).readers ∧ 0 < (s.pipes pid).count
    · simp [h]
      by_cases hq : q = pid
      · subst hq
        simp
        exact pipeRing_dequeue_preserves_inv (s.pipes q) (hinv q) h.2
      · simp [hq]
        exact hinv q
    · simp [h]
      exact hinv q
  | closeReader pid =>
    unfold applyPipeOp pipeCloseReader
    by_cases h : (s.pipes pid).readers - 1 = 0 ∧ (s.pipes pid).writers = 0
    · simp [h]
      by_cases hq : q = pid
      · subst hq
        simp
        exact pipeRing_scrubbed_inv (s.pipes q) (hinv q).1
      · simp [hq]
        exact hinv q
    · simp [h]
      by_cases hq : q = pid
      · subst hq
        simp
        rcases hinv q with ⟨hc, hr, hw, hct, hwp, hz⟩
        exact ⟨hc, hr, hw, hct, hwp, hz⟩
      · simp [hq]
        exact hinv q
  | closeWriter pid =>
    unfold applyPipeOp pipeCloseWriter
    by_cases h : (s.pipes pid).readers = 0 ∧ (s.pipes pid).writers - 1 = 0
    · simp [h]
      by_cases hq : q = pid
      · subst hq
        simp
        exact pipeRing_scrubbed_inv (s.pipes q) (hinv q).1
      · simp [hq]
        exact hinv q
    · simp [h]
      by_cases hq : q = pid
      · subst hq
        simp
        rcases hinv q with ⟨hc, hr, hw, hct, hwp, hz⟩
        exact ⟨hc, hr, hw, hct, hwp, hz⟩
      · simp [hq]
        exact hinv q

theorem execPipeTrace_preserves_pipesInv (ops : List PipeOp) (s0 : PipeVfsState)
    (hinv : allPipesInv s0) :
    allPipesInv (execPipeTrace s0 ops) := by
  induction ops generalizing s0 with
  | nil => exact hinv
  | cons op rest ih =>
    exact ih (applyPipeOp s0 op) (applyPipeOp_preserves_pipesInv s0 op hinv)

theorem brace_immune_pipe_residual_bytes (s0 : PipeVfsState) (ops : List PipeOp)
    (pid : PipeId) (i : Nat) (hinv : allPipesInv s0)
    (hnot : ¬ inUnreadRange ((execPipeTrace s0 ops).pipes pid) i) :
    ((execPipeTrace s0 ops).pipes pid).buf i = zeroByte := by
  exact (execPipeTrace_preserves_pipesInv ops s0 hinv pid).2.2.2.2.2 i hnot

theorem brace_immune_cve_2022_0847_read_scrubs_slot (s : PipeVfsState) (pid : PipeId)
    (hr : 0 < (s.pipes pid).readers) (hc : 0 < (s.pipes pid).count) :
    ((pipeRead s pid).1.pipes pid).buf (s.pipes pid).readPos = zeroByte := by
  simp [pipeRead, hr, hc, writeByteFn]

theorem brace_immune_cve_2022_0847_close_reader_scrubs_all (s : PipeVfsState) (pid : PipeId)
    (hr : (s.pipes pid).readers - 1 = 0) (hw : (s.pipes pid).writers = 0) (i : Nat) :
    ((pipeCloseReader s pid).pipes pid).buf i = zeroByte := by
  simp [pipeCloseReader, hr, hw]

theorem brace_immune_cve_2022_0847_close_writer_scrubs_all (s : PipeVfsState) (pid : PipeId)
    (hr : (s.pipes pid).readers = 0) (hw : (s.pipes pid).writers - 1 = 0) (i : Nat) :
    ((pipeCloseWriter s pid).pipes pid).buf i = zeroByte := by
  simp [pipeCloseWriter, hr, hw]

theorem brace_immune_cve_2022_0847_splice_value_copies (s : PipeVfsState) (pid : PipeId)
    (fid : FrameId) (off : Nat) (hw : 0 < (s.pipes pid).writers)
    (hroom : (s.pipes pid).count < (s.pipes pid).capacity) :
    ((spliceCopyFromRo s pid fid off).pipes pid).buf (s.pipes pid).writePos = s.vfsFrames fid off ∧
    (spliceCopyFromRo s pid fid off).vfsFrames = s.vfsFrames := by
  simp [spliceCopyFromRo, hw, hroom, writeByteFn]

theorem brace_immune_cve_2022_0847_splice_then_write_no_vfs_mutation (s : PipeVfsState)
    (pid : PipeId) (fid : FrameId) (off : Nat) (val : Byte) :
    (pipeWrite (spliceCopyFromRo s pid fid off) pid val).vfsFrames fid off = s.vfsFrames fid off := by
  have h := brace_immune_cve_2022_0847_dirty_pipe s
    [PipeOp.spliceRo pid fid off, PipeOp.write pid val]
  simp [execPipeTrace, applyPipeOp] at h
  exact congrFun (congrFun h fid) off

theorem brace_immune_cve_2022_0847_pipe_isolation (s : PipeVfsState) (pid1 pid2 : PipeId)
    (val : Byte) (hne : pid1 ≠ pid2) :
    (pipeWrite s pid1 val).pipes pid2 = s.pipes pid2 := by
  unfold pipeWrite
  by_cases h : 0 < (s.pipes pid1).writers ∧ (s.pipes pid1).count < (s.pipes pid1).capacity
  · simp [h, hne.symm]
  · simp [h]

theorem brace_immune_cve_2022_0847_closed_writer_rejects_write (s : PipeVfsState) (pid : PipeId)
    (val : Byte) (hw : (s.pipes pid).writers = 0) :
    pipeWrite s pid val = s := by
  simp [pipeWrite, hw]

theorem brace_immune_cve_2022_0847_empty_pipe_read_none (s : PipeVfsState) (pid : PipeId)
    (hc : (s.pipes pid).count = 0) :
    (pipeRead s pid).2 = none := by
  simp [pipeRead, hc]

theorem brace_immune_cve_2022_0847_full_pipe_write_noop (s : PipeVfsState) (pid : PipeId)
    (val : Byte) (hfull : (s.pipes pid).count = (s.pipes pid).capacity) :
    pipeWrite s pid val = s := by
  simp [pipeWrite, hfull]

inductive RuleAction where
  | accept
  | drop
  | redirect (target : Nat)
deriving DecidableEq

structure VulnRuleSlot where
  active : Bool
  action : RuleAction
deriving DecidableEq

structure VulnRuleTable where
  slots : RuleIdx -> VulnRuleSlot

def vulnNftRollbackFree (t : VulnRuleTable) (idx : RuleIdx) : VulnRuleTable :=
  { slots := fun j => if j = idx then { active := false, action := RuleAction.accept } else t.slots j }

def vulnNftReallocSlot (t : VulnRuleTable) (idx : RuleIdx) (act : RuleAction) : VulnRuleTable :=
  { slots := fun j => if j = idx then { active := true, action := act } else t.slots j }

def vulnNftUntaggedLookup (t : VulnRuleTable) (idx : RuleIdx) : Option RuleAction :=
  if (t.slots idx).active then some (t.slots idx).action else none

def vulnNftInit : VulnRuleTable :=
  { slots := fun j =>
    if j = 3 then { active := true, action := RuleAction.accept }
    else { active := false, action := RuleAction.accept } }

theorem cve_2024_1086_nft_uaf_vulnerable_witness :
    let t1 := vulnNftRollbackFree vulnNftInit 3
    let t2 := vulnNftReallocSlot t1 3 RuleAction.drop
    let staleIdx := 3
    vulnNftUntaggedLookup t1 staleIdx = none ∧
    vulnNftUntaggedLookup t2 staleIdx = some RuleAction.drop := by
  constructor <;> decide

structure RuleHandle where
  index : RuleIdx
  gen : EpochGen
deriving DecidableEq

structure RuleSlot where
  active : Bool
  gen : EpochGen
  action : RuleAction
deriving DecidableEq

structure EpochRuleTable where
  capacity : Nat
  slots : RuleIdx -> RuleSlot
  nextGen : EpochGen
  maxGen : EpochGen
  aborted : Bool

def lookupRule (t : EpochRuleTable) (h : RuleHandle) : Option RuleSlot :=
  if t.aborted || h.gen == 0 then none
  else if h.index < t.capacity ∧ (t.slots h.index).active ∧ (t.slots h.index).gen = h.gen then
    some (t.slots h.index)
  else none

def insertRule (t : EpochRuleTable) (idx : RuleIdx) (act : RuleAction) :
    EpochRuleTable × Option RuleHandle :=
  if t.aborted = false ∧ idx < t.capacity ∧ (t.slots idx).active = false ∧ t.nextGen < t.maxGen then
    let g := t.nextGen
    let slot : RuleSlot := { active := true, gen := g, action := act }
    ({ t with
      slots := fun j => if j = idx then slot else t.slots j
      nextGen := g + 1
    }, some { index := idx, gen := g })
  else (t, none)

def deleteRule (t : EpochRuleTable) (h : RuleHandle) : EpochRuleTable :=
  if t.aborted = false ∧ h.index < t.capacity ∧ (t.slots h.index).active = true ∧ (t.slots h.index).gen = h.gen then
    let old := t.slots h.index
    { t with slots := fun j => if j = h.index then { old with active := false } else t.slots j }
  else t

def rollbackBatch (t : EpochRuleTable) : EpochRuleTable :=
  { t with
    aborted := true
    slots := fun j => { t.slots j with active := false }
  }

def recoverFromAbort (t : EpochRuleTable) : EpochRuleTable :=
  if t.aborted then { t with aborted := false } else t

inductive RuleOp where
  | insert (idx : RuleIdx) (act : RuleAction)
  | delete (h : RuleHandle)
  | rollback
  | recover

def applyRuleOp (t : EpochRuleTable) (op : RuleOp) : EpochRuleTable :=
  match op with
  | RuleOp.insert idx act => (insertRule t idx act).1
  | RuleOp.delete h => deleteRule t h
  | RuleOp.rollback => rollbackBatch t
  | RuleOp.recover => recoverFromAbort t

def execRuleTrace (t : EpochRuleTable) (ops : List RuleOp) : EpochRuleTable :=
  match ops with
  | [] => t
  | op :: rest => execRuleTrace (applyRuleOp t op) rest

def epochTableInv (t : EpochRuleTable) : Prop :=
  t.nextGen <= t.maxGen ∧
  (∀ i, (t.slots i).active = true -> (t.slots i).gen < t.nextGen)

def staleHandleInv (t : EpochRuleTable) (h : RuleHandle) : Prop :=
  h.gen < t.nextGen ∧
  ((t.slots h.index).active = true -> (t.slots h.index).gen ≠ h.gen)

theorem applyRuleOp_nextGen_mono (t : EpochRuleTable) (op : RuleOp) :
    t.nextGen <= (applyRuleOp t op).nextGen := by
  cases op with
  | insert idx act =>
    unfold applyRuleOp insertRule
    by_cases h : t.aborted = false ∧ idx < t.capacity ∧ (t.slots idx).active = false ∧
        t.nextGen < t.maxGen
    · simp [h]
    · simp [h]
  | delete h =>
    unfold applyRuleOp deleteRule
    by_cases hc : t.aborted = false ∧ h.index < t.capacity ∧ (t.slots h.index).active = true ∧
        (t.slots h.index).gen = h.gen <;> simp [hc]
  | rollback => simp [applyRuleOp, rollbackBatch]
  | recover =>
    unfold applyRuleOp recoverFromAbort
    by_cases h : t.aborted = true <;> simp [h]

theorem execRuleTrace_nextGen_mono (t : EpochRuleTable) (ops : List RuleOp) :
    t.nextGen <= (execRuleTrace t ops).nextGen := by
  induction ops generalizing t with
  | nil => exact Nat.le_refl _
  | cons op rest ih =>
    exact Nat.le_trans (applyRuleOp_nextGen_mono t op) (ih (applyRuleOp t op))

theorem applyRuleOp_preserves_epochInv (t : EpochRuleTable) (op : RuleOp)
    (hinv : epochTableInv t) :
    epochTableInv (applyRuleOp t op) := by
  rcases hinv with ⟨hmax, hlt⟩
  cases op with
  | insert idx act =>
    unfold applyRuleOp insertRule
    by_cases h : t.aborted = false ∧ idx < t.capacity ∧ (t.slots idx).active = false ∧
        t.nextGen < t.maxGen
    · simp [h]
      refine ⟨Nat.succ_le_of_lt h.2.2.2, ?_⟩
      intro i hi
      by_cases heq : i = idx
      · subst heq
        simp
      · simp [heq] at hi ⊢
        exact Nat.lt_succ_of_lt (hlt i hi)
    · simp [h]
      exact ⟨hmax, hlt⟩
  | delete hd =>
    unfold applyRuleOp deleteRule
    by_cases h : t.aborted = false ∧ hd.index < t.capacity ∧ (t.slots hd.index).active = true ∧
        (t.slots hd.index).gen = hd.gen
    · simp [h]
      refine ⟨hmax, ?_⟩
      intro i hi
      by_cases heq : i = hd.index
      · subst heq
        simp at hi
      · simp [heq] at hi ⊢
        exact hlt i hi
    · simp [h]
      exact ⟨hmax, hlt⟩
  | rollback =>
    refine ⟨hmax, ?_⟩
    intro i hi
    simp [applyRuleOp, rollbackBatch] at hi
  | recover =>
    unfold applyRuleOp recoverFromAbort
    by_cases h : t.aborted = true
    · simp [h]
      exact ⟨hmax, hlt⟩
    · simp [h]
      exact ⟨hmax, hlt⟩

theorem execRuleTrace_preserves_epochInv (t : EpochRuleTable) (ops : List RuleOp)
    (hinv : epochTableInv t) :
    epochTableInv (execRuleTrace t ops) := by
  induction ops generalizing t with
  | nil => exact hinv
  | cons op rest ih =>
    exact ih (applyRuleOp t op) (applyRuleOp_preserves_epochInv t op hinv)

theorem applyRuleOp_preserves_stale (t : EpochRuleTable) (h : RuleHandle) (op : RuleOp)
    (hs : staleHandleInv t h) :
    staleHandleInv (applyRuleOp t op) h := by
  rcases hs with ⟨hgen, hneq⟩
  cases op with
  | insert idx act =>
    unfold applyRuleOp insertRule
    by_cases hc : t.aborted = false ∧ idx < t.capacity ∧ (t.slots idx).active = false ∧
        t.nextGen < t.maxGen
    · simp [hc]
      refine ⟨Nat.lt_succ_of_lt hgen, ?_⟩
      intro ha
      by_cases heq : h.index = idx
      · simp [heq]
        exact Nat.ne_of_gt hgen
      · simp [heq] at ha ⊢
        exact hneq ha
    · simp [hc]
      exact ⟨hgen, hneq⟩
  | delete hd =>
    unfold applyRuleOp deleteRule
    by_cases hc : t.aborted = false ∧ hd.index < t.capacity ∧ (t.slots hd.index).active = true ∧
        (t.slots hd.index).gen = hd.gen
    · simp [hc]
      refine ⟨hgen, ?_⟩
      intro ha
      by_cases heq : h.index = hd.index
      · simp [heq] at ha
      · simp [heq] at ha ⊢
        exact hneq ha
    · simp [hc]
      exact ⟨hgen, hneq⟩
  | rollback =>
    refine ⟨hgen, ?_⟩
    intro ha
    simp [applyRuleOp, rollbackBatch] at ha
  | recover =>
    unfold applyRuleOp recoverFromAbort
    by_cases hc : t.aborted = true
    · simp [hc]
      exact ⟨hgen, hneq⟩
    · simp [hc]
      exact ⟨hgen, hneq⟩

theorem execRuleTrace_preserves_stale (t : EpochRuleTable) (h : RuleHandle) (ops : List RuleOp)
    (hs : staleHandleInv t h) :
    staleHandleInv (execRuleTrace t ops) h := by
  induction ops generalizing t with
  | nil => exact hs
  | cons op rest ih =>
    exact ih (applyRuleOp t op) (applyRuleOp_preserves_stale t h op hs)

theorem stale_implies_lookup_none (t : EpochRuleTable) (h : RuleHandle)
    (hs : staleHandleInv t h) :
    lookupRule t h = none := by
  unfold lookupRule
  by_cases ha : t.aborted = true
  · simp [ha]
  · by_cases hg : h.gen = 0
    · simp [ha, hg]
    · simp [ha, hg]
      intro _ hact
      exact hs.2 hact

theorem brace_immune_cve_2024_1086_epoch_table (t : EpochRuleTable) (h : RuleHandle)
    (ops : List RuleOp) (hinv : epochTableInv t) (hprev : h.gen < t.nextGen) :
    let t1 := rollbackBatch t
    let t2 := execRuleTrace t1 ops
    epochTableInv t2 ∧ lookupRule t2 h = none := by
  have hinv1 : epochTableInv (rollbackBatch t) := by
    refine ⟨hinv.1, ?_⟩
    intro i hi
    simp [rollbackBatch] at hi
  have hstale1 : staleHandleInv (rollbackBatch t) h := by
    refine ⟨hprev, ?_⟩
    intro hi
    simp [rollbackBatch] at hi
  have hinv2 := execRuleTrace_preserves_epochInv (rollbackBatch t) ops hinv1
  have hstale2 := execRuleTrace_preserves_stale (rollbackBatch t) h ops hstale1
  exact ⟨hinv2, stale_implies_lookup_none _ h hstale2⟩

theorem brace_immune_cve_2024_1086_deleted_handle_never_revives (t : EpochRuleTable)
    (h : RuleHandle) (ops : List RuleOp) (hgen : h.gen < t.nextGen)
    (hvalid : lookupRule t h = some (t.slots h.index)) :
    lookupRule (execRuleTrace (deleteRule t h) ops) h = none := by
  unfold lookupRule at hvalid
  by_cases hab : t.aborted = true
  · simp [hab] at hvalid
  · by_cases hg0 : h.gen = 0
    · simp [hab, hg0] at hvalid
    · simp [hab, hg0] at hvalid
      rcases hvalid with ⟨hidx, hact, heq⟩
      have haf : t.aborted = false := by cases h' : t.aborted <;> simp_all
      have hstale0 : staleHandleInv (deleteRule t h) h := by
        unfold deleteRule
        simp [haf, hidx, hact, heq]
        refine ⟨hgen, ?_⟩
        intro hfalse
        simp at hfalse
      exact stale_implies_lookup_none _ h (execRuleTrace_preserves_stale _ h ops hstale0)

theorem brace_immune_cve_2024_1086_insert_sets_fresh_gen (t : EpochRuleTable) (idx : RuleIdx)
    (act : RuleAction) (h : RuleHandle) (hres : (insertRule t idx act).2 = some h) :
    h.index = idx ∧ h.gen = t.nextGen ∧ h.gen < (insertRule t idx act).1.nextGen := by
  unfold insertRule at hres ⊢
  by_cases hc : t.aborted = false ∧ idx < t.capacity ∧ (t.slots idx).active = false ∧
      t.nextGen < t.maxGen
  · simp [hc] at hres ⊢
    rw [← hres]
    simp
  · simp [hc] at hres

theorem brace_immune_cve_2024_1086_exhaustion_fails_closed (t : EpochRuleTable) (idx : RuleIdx)
    (act : RuleAction) (hexh : t.nextGen = t.maxGen) :
    insertRule t idx act = (t, none) := by
  simp [insertRule, hexh]

theorem brace_immune_cve_2024_1086_rollback_aborts_and_clears (t : EpochRuleTable) (i : RuleIdx) :
    (rollbackBatch t).aborted = true ∧ ((rollbackBatch t).slots i).active = false := by
  simp [rollbackBatch]

theorem brace_immune_cve_2024_1086_aborted_lookup_none (t : EpochRuleTable) (h : RuleHandle)
    (hab : t.aborted = true) :
    lookupRule t h = none := by
  simp [lookupRule, hab]

theorem brace_immune_cve_2024_1086_aborted_insert_noop (t : EpochRuleTable) (idx : RuleIdx)
    (act : RuleAction) (hab : t.aborted = true) :
    insertRule t idx act = (t, none) := by
  simp [insertRule, hab]

theorem brace_immune_cve_2024_1086_aborted_delete_noop (t : EpochRuleTable) (h : RuleHandle)
    (hab : t.aborted = true) :
    deleteRule t h = t := by
  simp [deleteRule, hab]

theorem brace_immune_cve_2024_1086_nextGen_bounded_by_max (t : EpochRuleTable) (ops : List RuleOp)
    (hinv : epochTableInv t) :
    (execRuleTrace t ops).nextGen <= t.maxGen := by
  have hmaxEq : (execRuleTrace t ops).maxGen = t.maxGen := by
    induction ops generalizing t with
    | nil => rfl
    | cons op rest ih =>
      have hstep : (applyRuleOp t op).maxGen = t.maxGen := by
        cases op with
        | insert idx act =>
          unfold applyRuleOp insertRule
          by_cases h : t.aborted = false ∧ idx < t.capacity ∧ (t.slots idx).active = false ∧
              t.nextGen < t.maxGen <;> simp [h]
        | delete h =>
          unfold applyRuleOp deleteRule
          by_cases hc : t.aborted = false ∧ h.index < t.capacity ∧ (t.slots h.index).active = true ∧
              (t.slots h.index).gen = h.gen <;> simp [hc]
        | rollback => rfl
        | recover =>
          unfold applyRuleOp recoverFromAbort
          by_cases h : t.aborted = true <;> simp [h]
      calc
        (execRuleTrace (applyRuleOp t op) rest).maxGen
            = (applyRuleOp t op).maxGen := ih (applyRuleOp t op) (applyRuleOp_preserves_epochInv t op hinv)
        _ = t.maxGen := hstep
  have hfin := (execRuleTrace_preserves_epochInv t ops hinv).1
  rw [hmaxEq] at hfin
  exact hfin

theorem brace_immune_cve_2024_1086_recycled_slot_strictly_newer (t : EpochRuleTable)
    (idx : RuleIdx) (act1 act2 : RuleAction) (h1 h2 : RuleHandle)
    (hr1 : (insertRule t idx act1).2 = some h1)
    (hr2 : (insertRule (deleteRule (insertRule t idx act1).1 h1) idx act2).2 = some h2) :
    h1.gen < h2.gen ∧ h1 ≠ h2 := by
  have hi1 := brace_immune_cve_2024_1086_insert_sets_fresh_gen t idx act1 h1 hr1
  have hi2 := brace_immune_cve_2024_1086_insert_sets_fresh_gen
    (deleteRule (insertRule t idx act1).1 h1) idx act2 h2 hr2
  have hmono : (insertRule t idx act1).1.nextGen <=
      (deleteRule (insertRule t idx act1).1 h1).nextGen :=
    applyRuleOp_nextGen_mono (insertRule t idx act1).1 (RuleOp.delete h1)
  have hlt : h1.gen < h2.gen := Nat.lt_of_lt_of_le hi1.2.2 (hi2.2.1 ▸ hmono)
  refine ⟨hlt, ?_⟩
  intro heq
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

theorem brace_immune_cve_2024_1086_live_lookup_matches_gen (t : EpochRuleTable) (h : RuleHandle)
    (slot : RuleSlot) (hl : lookupRule t h = some slot) :
    t.aborted = false ∧ h.index < t.capacity ∧ slot.active = true ∧ slot.gen = h.gen := by
  unfold lookupRule at hl
  by_cases ha : t.aborted = true
  · simp [ha] at hl
  · by_cases hg0 : h.gen = 0
    · simp [ha, hg0] at hl
    · simp [ha, hg0] at hl
      rcases hl with ⟨⟨hidx, hact, hgen⟩, hslot⟩
      subst hslot
      have haf : t.aborted = false := by cases h : t.aborted <;> simp_all
      exact ⟨haf, hidx, hact, hgen⟩

theorem all_four_cve_witnesses_exist :
    (∃ sid,
      (allocUnscrubbed (freeUnscrubbed (writeSlotByte vulnSlabInit 0 vulnAppA 24 vulnSecretByte)
        0 vulnAppA vulnKernelNext) vulnAppB).2 = some sid) ∧
    (vulnCowRetryWrite (vulnCowMadviseDrop (vulnCowPreparePrivate vulnCowInit 10))
      vulnRoObj 0 vulnPayloadByte).backing vulnRoObj 0 = vulnPayloadByte ∧
    (vulnPipeMergeWrite (vulnPipeSpliceRoCache (vulnPipeReadNoClear
      (vulnPipeWriteInitial vulnPipeInit)) vulnRoCacheFrame)
      vulnInjectedByte).pageCache vulnRoCacheFrame 1 = vulnInjectedByte ∧
    vulnNftUntaggedLookup
      (vulnNftReallocSlot (vulnNftRollbackFree vulnNftInit 3) 3 RuleAction.drop) 3 =
      some RuleAction.drop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨0, by decide⟩
  · exact cve_2016_5195_dirty_cow_vulnerable_witness.2.1
  · exact cve_2022_0847_dirty_pipe_vulnerable_witness.2.2.1
  · exact cve_2024_1086_nft_uaf_vulnerable_witness.2

theorem brace_combined_memory_pipe_epoch_immunity
    (sSlab : SlabAllocatorState) (opsSlab : List SlabOp) (appB : DomainId) (sid : SlabId)
    (hSlabInv : slabStateInv sSlab)
    (hSlabRes : (allocScrubFull (execSlabTrace sSlab opsSlab) appB).2 = some sid)
    (sCow : CowSystemState) (obj : ObjId) (opsCow : List CowOp)
    (hCowWx : vmaWxInv sCow) (hNoW : noWriteCapForObj sCow obj)
    (hTrW : traceGrantsNoWriteCap obj opsCow)
    (sPipe : PipeVfsState) (opsPipe : List PipeOp) (pid : PipeId) (slotIdx : Nat)
    (hPipeInv : allPipesInv sPipe)
    (hPipeUnread : ¬ inUnreadRange ((execPipeTrace sPipe opsPipe).pipes pid) slotIdx)
    (tRule : EpochRuleTable) (hRule : RuleHandle) (opsRule : List RuleOp)
    (hRuleInv : epochTableInv tRule) (hRulePrev : hRule.gen < tRule.nextGen) :
    (∀ off, off < ((execSlabTrace sSlab opsSlab).slots sid).classSize ->
      ((allocScrubFull (execSlabTrace sSlab opsSlab) appB).1.slots sid).bytes off = zeroByte) ∧
    (execCowTrace sCow opsCow).backing obj = sCow.backing obj ∧
    vmaWxInv (execCowTrace sCow opsCow) ∧
    (execPipeTrace sPipe opsPipe).vfsFrames = sPipe.vfsFrames ∧
    ((execPipeTrace sPipe opsPipe).pipes pid).buf slotIdx = zeroByte ∧
    lookupRule (execRuleTrace (rollbackBatch tRule) opsRule) hRule = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (brace_immune_multi_tenant_trace sSlab opsSlab appB sid hSlabInv hSlabRes).2.1
  · exact brace_immune_cve_2016_5195_dirty_cow sCow obj opsCow hNoW hTrW
  · exact brace_immune_vma_wx_invariant sCow opsCow hCowWx
  · exact brace_immune_cve_2022_0847_dirty_pipe sPipe opsPipe
  · exact brace_immune_pipe_residual_bytes sPipe opsPipe pid slotIdx hPipeInv hPipeUnread
  · exact (brace_immune_cve_2024_1086_epoch_table tRule hRule opsRule hRuleInv hRulePrev).2

theorem brace_cve_2017_6074_frame_zero_preserved_across_trace (s0 : SlabAllocatorState)
    (ops : List SlabOp) (fid : FrameId) (hinv : slabStateInv s0)
    (hmap : ((execSlabTrace s0 ops).frames fid).mapped = true) :
    ((execSlabTrace s0 ops).frames fid).zeroed = true := by
  exact (execSlabTrace_preserves_inv ops s0 hinv).2.2 fid hmap

theorem brace_cve_2016_5195_wx_check_sound (p : ProtFlags) (h : wxValid p = true) :
    ¬ (p.write = true ∧ p.exec = true) := by
  intro ⟨hw, hx⟩
  simp [wxValid, hw, hx] at h

theorem brace_cve_2016_5195_protSub_refl (p : ProtFlags) :
    protSub p p = true := by
  cases p
  simp [protSub]

theorem brace_cve_2016_5195_protSub_trans (a b c : ProtFlags)
    (hab : protSub a b = true) (hbc : protSub b c = true) :
    protSub a c = true := by
  cases a with
  | mk r1 w1 x1 =>
    cases b with
    | mk r2 w2 x2 =>
      cases c with
      | mk r3 w3 x3 =>
        cases r1 <;> cases w1 <;> cases x1 <;>
        cases r2 <;> cases w2 <;> cases x2 <;>
        cases r3 <;> cases w3 <;> cases x3 <;>
        simp [protSub] at hab hbc ⊢

theorem brace_cve_2022_0847_unread_range_bounded (p : PipeRing) (i : Nat)
    (hinv : pipeRingInv p) (hr : inUnreadRange p i) :
    i < p.capacity := by
  rcases hr with ⟨k, _, hi⟩
  rw [hi]
  exact Nat.mod_lt _ hinv.1

theorem brace_cve_2024_1086_empty_table_inv (cap maxG : Nat) :
    epochTableInv {
      capacity := cap
      slots := fun _ => { active := false, gen := 0, action := RuleAction.accept }
      nextGen := 0
      maxGen := maxG
      aborted := false
    } := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro _ hi
  simp at hi

theorem brace_cve_2024_1086_gen_zero_not_stale_on_fresh (t : EpochRuleTable) (h : RuleHandle)
    (hnext : t.nextGen = 0) :
    ¬ staleHandleInv t h := by
  intro hs
  have hlt := hs.1
  rw [hnext] at hlt
  exact Nat.not_lt_zero _ hlt

theorem brace_cve_2017_6074_dual_scrub_idempotent (f : Nat -> Byte) (lo hi : Nat) :
    zeroRangeFn (zeroRangeFn f lo hi) lo hi = zeroRangeFn f lo hi := by
  funext k
  unfold zeroRangeFn
  by_cases h : lo <= k ∧ k < hi <;> simp [h]

theorem brace_cve_2024_1086_lookup_rejects_gen_zero (t : EpochRuleTable) (idx : RuleIdx) :
    lookupRule t { index := idx, gen := 0 } = none := by
  simp [lookupRule]

def unixPeerSentinel : BitVec 8 := 0xFF#8
def maxUnixSocks : Nat := 8

structure UnixSockSlot where
  active : Bool
  ofdId : BitVec 64
  peerId : BitVec 64
  peerIdx : BitVec 8
deriving DecidableEq

structure UnixSockTable where
  socks : Nat -> UnixSockSlot

def resolveUnixPeer (t : UnixSockTable) (si : Nat) : Option Nat :=
  if si >= maxUnixSocks then none
  else
    let s := t.socks si
    if !s.active then none
    else
      let peer := s.peerIdx.toNat
      if peer >= maxUnixSocks || peer == si then none
      else
        let p := t.socks peer
        if !p.active || p.ofdId != s.peerId || s.peerId == 0#64 then none
        else some peer

def closeUnixSock (t : UnixSockTable) (si : Nat) : UnixSockTable :=
  { socks := fun idx =>
      if idx == si then
        { active := false, ofdId := 0#64, peerId := 0#64, peerIdx := unixPeerSentinel }
      else
        let cur := t.socks idx
        if cur.peerIdx == BitVec.ofNat 8 si then
          { cur with peerIdx := unixPeerSentinel }
        else
          cur }

theorem brace_immune_unix_peer_rejects_sentinel_0xff (t : UnixSockTable) (si : Nat)
    (hsent : (t.socks si).peerIdx = unixPeerSentinel) :
    resolveUnixPeer t si = none := by
  unfold resolveUnixPeer
  split
  · rfl
  · dsimp only
    split
    · rfl
    · have htoNat : (t.socks si).peerIdx.toNat = 255 := by
        rw [hsent]; decide
      have hge : 255 >= maxUnixSocks := by decide
      simp [htoNat, hge]

theorem brace_immune_unix_peer_rejects_self_loop (t : UnixSockTable) (si : Nat)
    (hsi : si < maxUnixSocks) (hself : (t.socks si).peerIdx = BitVec.ofNat 8 si) :
    resolveUnixPeer t si = none := by
  unfold resolveUnixPeer
  have hnotge : ¬ (si >= maxUnixSocks) := by omega
  simp only [hnotge, ite_false]
  split
  · rfl
  · have hlt256 : si < 256 := by unfold maxUnixSocks at hsi; omega
    have htoNat : (t.socks si).peerIdx.toNat = si := by
      rw [hself, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
    simp [htoNat]

theorem brace_immune_unix_peer_rejects_stale_ofd_tag (t : UnixSockTable) (si peer : Nat)
    (hsi : si < maxUnixSocks) (hp : peer < maxUnixSocks) (hne : peer ≠ si)
    (hidx : (t.socks si).peerIdx = BitVec.ofNat 8 peer)
    (hstale : (t.socks peer).ofdId ≠ (t.socks si).peerId) :
    resolveUnixPeer t si = none := by
  unfold resolveUnixPeer
  have hnotge : ¬ (si >= maxUnixSocks) := by omega
  simp only [hnotge, ite_false]
  split
  · rfl
  · have hlt256 : peer < 256 := by unfold maxUnixSocks at hp; omega
    have htoNat : (t.socks si).peerIdx.toNat = peer := by
      rw [hidx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
    have hnotgep : ¬ (peer >= maxUnixSocks) := by omega
    have hbne : (peer == si) = false := beq_eq_false_iff_ne.mpr hne
    have hofd : ((t.socks peer).ofdId != (t.socks si).peerId) = true := bne_iff_ne.mpr hstale
    simp [htoNat, hnotgep, hbne, hofd]

theorem brace_immune_unix_close_clears_peer_backrefs (t : UnixSockTable) (si other : Nat)
    (hne : other ≠ si) (hpoint : (t.socks other).peerIdx = BitVec.ofNat 8 si) :
    ((closeUnixSock t si).socks other).peerIdx = unixPeerSentinel ∧
    resolveUnixPeer (closeUnixSock t si) other = none := by
  have hidx : ((closeUnixSock t si).socks other).peerIdx = unixPeerSentinel := by
    simp [closeUnixSock, hne, hpoint]
  exact ⟨hidx, brace_immune_unix_peer_rejects_sentinel_0xff (closeUnixSock t si) other hidx⟩

def fSealSeal : BitVec 32 := 1#32
def fSealShrink : BitVec 32 := 2#32
def fSealGrow : BitVec 32 := 4#32
def fSealWrite : BitVec 32 := 8#32
def fSealExec : BitVec 32 := 16#32
def mfdSealsAll : BitVec 32 := 0x1F#32

structure MemfdEntry where
  active : Bool
  allowSealing : Bool
  seals : BitVec 32
  execAllowed : Bool
  backingObjId : BitVec 64
deriving DecidableEq

structure MemfdFd where
  active : Bool
  memfdIdx : Option Nat
deriving DecidableEq

structure MemfdTable where
  maxFds : Nat
  maxMemfds : Nat
  fds : Nat -> MemfdFd
  memfds : Nat -> MemfdEntry

def memfdAddSeals (m : MemfdEntry) (newSeals : BitVec 32) : Option MemfdEntry :=
  if !m.active || !m.allowSealing || ((m.seals &&& fSealSeal) != 0#32) then none
  else if (newSeals &&& (~~~mfdSealsAll)) != 0#32 then none
  else
    let combined := m.seals ||| newSeals
    let execOk := if (combined &&& fSealExec) != 0#32 then false else m.execAllowed
    some { m with seals := combined, execAllowed := execOk }

def memfdWriteAllowed (m : MemfdEntry) : Bool :=
  m.active && ((m.seals &&& (fSealWrite ||| fSealShrink)) == 0#32)

def memfdExecAllowed (m : MemfdEntry) : Bool :=
  m.active && m.execAllowed && ((m.seals &&& fSealExec) == 0#32)

def hasOtherMemfdRef (t : MemfdTable) (closedFd mIdx : Nat) : Bool :=
  (List.range t.maxFds).any (fun j => j != closedFd && (t.fds j).active && (t.fds j).memfdIdx == some mIdx)

def closeMemfdFd (t : MemfdTable) (fd : Nat) : MemfdTable :=
  if fd >= t.maxFds || !(t.fds fd).active then t
  else
    let mOpt := (t.fds fd).memfdIdx
    let fds' : Nat -> MemfdFd := fun j => if j == fd then { active := false, memfdIdx := none } else t.fds j
    match mOpt with
    | none => { t with fds := fds' }
    | some mi =>
      if mi >= t.maxMemfds then { t with fds := fds' }
      else if hasOtherMemfdRef t fd mi then { t with fds := fds' }
      else
        let memfds' : Nat -> MemfdEntry := fun k => if k == mi then { t.memfds k with active := false } else t.memfds k
        { t with fds := fds', memfds := memfds' }

theorem brace_immune_memfd_rejects_seal_after_f_seal_seal (m : MemfdEntry) (newSeals : BitVec 32)
    (hsealed : (m.seals &&& fSealSeal) ≠ 0#32) :
    memfdAddSeals m newSeals = none := by
  have hne : ((m.seals &&& fSealSeal) != 0#32) = true := bne_iff_ne.mpr hsealed
  simp [memfdAddSeals, hne]

theorem brace_immune_memfd_rejects_unknown_seal_bits (m : MemfdEntry) (newSeals : BitVec 32)
    (hbad : (newSeals &&& (~~~mfdSealsAll)) ≠ 0#32) :
    memfdAddSeals m newSeals = none := by
  unfold memfdAddSeals
  split
  · rfl
  · simp [hbad]

theorem brace_immune_memfd_rejects_write_when_sealed (m : MemfdEntry)
    (hw : (m.seals &&& (fSealWrite ||| fSealShrink)) ≠ 0#32) :
    memfdWriteAllowed m = false := by
  have hbeq : ((m.seals &&& (fSealWrite ||| fSealShrink)) == 0#32) = false := beq_eq_false_iff_ne.mpr hw
  simp [memfdWriteAllowed, hbeq]

theorem brace_immune_memfd_seal_exec_blocks_exec (m m' : MemfdEntry) (newSeals : BitVec 32)
    (hadd : memfdAddSeals m newSeals = some m')
    (hex : (newSeals &&& fSealExec) ≠ 0#32) :
    m'.execAllowed = false ∧ memfdExecAllowed m' = false := by
  unfold memfdAddSeals at hadd
  split at hadd
  · contradiction
  · split at hadd
    · contradiction
    · cases hadd
      have hcomb : ((m.seals ||| newSeals) &&& fSealExec) ≠ 0#32 := by
        intro hzero
        apply hex
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hz := congrArg (fun x => x.getLsbD i) hzero
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hz ⊢
        by_cases hfe : fSealExec.getLsbD i = true
        · have hz' : (m.seals.getLsbD i || newSeals.getLsbD i) = false := by
            rw [hfe, Bool.and_true] at hz
            exact hz
          have hns : newSeals.getLsbD i = false := (Bool.or_eq_false_iff.mp hz').2
          simp [hfe, hns]
        · have hfeF : fSealExec.getLsbD i = false := Bool.eq_false_iff.mpr hfe
          simp [hfeF]
      have hne : (((m.seals ||| newSeals) &&& fSealExec) != 0#32) = true := bne_iff_ne.mpr hcomb
      have hbeq : (((m.seals ||| newSeals) &&& fSealExec) == 0#32) = false := beq_eq_false_iff_ne.mpr hcomb
      simp [hne, memfdExecAllowed, hbeq]

theorem brace_immune_memfd_close_preserves_when_dup_alive (t : MemfdTable) (fd1 fd2 mi : Nat)
    (hfd1 : fd1 < t.maxFds) (hfd2 : fd2 < t.maxFds) (hne : fd1 ≠ fd2)
    (hact1 : (t.fds fd1).active = true) (hact2 : (t.fds fd2).active = true)
    (hm1 : (t.fds fd1).memfdIdx = some mi) (hm2 : (t.fds fd2).memfdIdx = some mi)
    (hmi : mi < t.maxMemfds) (hmact : (t.memfds mi).active = true) :
    ((closeMemfdFd t fd1).memfds mi).active = true ∧
    ((closeMemfdFd t fd1).fds fd2).active = true := by
  have hother : hasOtherMemfdRef t fd1 mi = true := by
    unfold hasOtherMemfdRef
    apply List.any_eq_true.mpr
    refine ⟨fd2, List.mem_range.mpr hfd2, ?_⟩
    have hbne : (fd2 != fd1) = true := bne_iff_ne.mpr hne.symm
    simp [hbne, hact2, hm2]
  have hnotge1 : ¬ (fd1 >= t.maxFds) := by omega
  have hnotge2 : ¬ (mi >= t.maxMemfds) := by omega
  unfold closeMemfdFd
  simp [hnotge1, hact1, hm1, hnotge2, hother, hmact, hne.symm, hact2]

def maxEpollInstances : Nat := 4

structure EpollNode where
  active : Bool
  ofdId : BitVec 64
  watches : List (BitVec 64)
deriving DecidableEq

structure EpollGraph where
  nodes : Nat -> EpollNode
  ofdRefs : BitVec 64 -> Nat

def epollReachable (g : EpollGraph) : Nat -> BitVec 64 -> BitVec 64 -> Bool
  | 0, _, _ => false
  | fuel + 1, curOfd, targetOfd =>
    if curOfd == targetOfd then true
    else
      (List.range maxEpollInstances).any (fun s =>
        let nd := g.nodes s
        nd.active && (nd.ofdId == curOfd) &&
        nd.watches.any (fun w => epollReachable g fuel w targetOfd))

def epollWouldCycle (g : EpollGraph) (epOfd targetOfd : BitVec 64) : Bool :=
  epollReachable g maxEpollInstances targetOfd epOfd

def epollCtlAdd (g : EpollGraph) (epIdx : Nat) (targetOfd : BitVec 64) : Option EpollGraph :=
  if epIdx >= maxEpollInstances then none
  else
    let nd := g.nodes epIdx
    if !nd.active then none
    else if epollWouldCycle g nd.ofdId targetOfd then none
    else if nd.watches.contains targetOfd then none
    else
      some { g with nodes := fun i => if i == epIdx then { nd with watches := targetOfd :: nd.watches } else g.nodes i }

def epollCloseFd (g : EpollGraph) (ofdId : BitVec 64) : EpollGraph :=
  if g.ofdRefs ofdId <= 1 then
    { ofdRefs := fun x => if x == ofdId then 0 else g.ofdRefs x
      nodes := fun i =>
        let nd := g.nodes i
        { nd with watches := nd.watches.filter (fun w => w != ofdId) } }
  else
    { g with ofdRefs := fun x => if x == ofdId then g.ofdRefs x - 1 else g.ofdRefs x }

theorem brace_immune_epoll_rejects_self_watch (g : EpollGraph) (epIdx : Nat)
    (hidx : epIdx < maxEpollInstances) :
    epollCtlAdd g epIdx (g.nodes epIdx).ofdId = none := by
  unfold epollCtlAdd epollWouldCycle
  have hnotge : ¬ (epIdx >= maxEpollInstances) := by omega
  simp only [hnotge, ite_false]
  split
  · rfl
  · have hcyc : epollReachable g maxEpollInstances (g.nodes epIdx).ofdId (g.nodes epIdx).ofdId = true := by
      unfold maxEpollInstances epollReachable
      simp
    simp [hcyc]

theorem brace_immune_epoll_rejects_two_hop_cycle (g : EpollGraph) (epA epB : Nat)
    (ha : epA < maxEpollInstances) (hb : epB < maxEpollInstances)
    (hactA : (g.nodes epA).active = true) (hactB : (g.nodes epB).active = true)
    (hwatch : (g.nodes epB).ofdId ∈ (g.nodes epA).watches) :
    epollCtlAdd g epB (g.nodes epA).ofdId = none := by
  unfold epollCtlAdd epollWouldCycle
  have hnotge : ¬ (epB >= maxEpollInstances) := by omega
  simp only [hnotge, hactB, Bool.not_true, Bool.false_eq_true, ite_false]
  have hreach : epollReachable g maxEpollInstances (g.nodes epA).ofdId (g.nodes epB).ofdId = true := by
    unfold maxEpollInstances epollReachable
    by_cases heq : (g.nodes epA).ofdId == (g.nodes epB).ofdId
    · simp [heq]
    · simp only [heq]
      apply List.any_eq_true.mpr
      refine ⟨epA, List.mem_range.mpr ha, ?_⟩
      simp only [beq_self_eq_true, hactA, Bool.true_and]
      apply List.any_eq_true.mpr
      refine ⟨(g.nodes epB).ofdId, hwatch, ?_⟩
      simp [epollReachable]
  simp [hreach]

theorem brace_immune_epoll_rejects_would_cycle (g : EpollGraph) (epIdx : Nat) (targetOfd : BitVec 64)
    (hcyc : epollWouldCycle g (g.nodes epIdx).ofdId targetOfd = true) :
    epollCtlAdd g epIdx targetOfd = none := by
  unfold epollCtlAdd
  split
  · rfl
  · dsimp only
    split
    · rfl
    · simp

theorem brace_immune_epoll_dup_close_preserves_watch (g : EpollGraph) (ofdId : BitVec 64) (epIdx : Nat)
    (hdup : g.ofdRefs ofdId >= 2) :
    (epollCloseFd g ofdId).nodes epIdx = g.nodes epIdx ∧
    (epollCloseFd g ofdId).ofdRefs ofdId = g.ofdRefs ofdId - 1 := by
  have hnotle : ¬ (g.ofdRefs ofdId <= 1) := by omega
  simp [epollCloseFd, hnotle]

def ptyBufCap : Nat := 1024

structure PtyState where
  active : Bool
  m2sLen : Nat
  s2mLen : Nat
  echo : Bool
  canonical : Bool
  lineReady : Bool
  m2sBuf : Nat -> BitVec 8
  s2mBuf : Nat -> BitVec 8

def ptyInv (p : PtyState) : Prop :=
  p.m2sLen <= ptyBufCap ∧ p.s2mLen <= ptyBufCap

def ptyWriteMasterByte (p : PtyState) (ch : BitVec 8) : Option PtyState :=
  if !p.active then none
  else if p.m2sLen >= ptyBufCap then none
  else if p.echo && (p.s2mLen >= ptyBufCap) then none
  else
    let m2s' : Nat -> BitVec 8 := fun i => if i == p.m2sLen then ch else p.m2sBuf i
    let s2m' : Nat -> BitVec 8 := if p.echo then (fun i => if i == p.s2mLen then ch else p.s2mBuf i) else p.s2mBuf
    let s2mLen' := if p.echo then p.s2mLen + 1 else p.s2mLen
    let lr' := if !p.canonical || ch == 10#8 then true else p.lineReady
    some {
      p with
      m2sLen := p.m2sLen + 1
      s2mLen := s2mLen'
      lineReady := lr'
      m2sBuf := m2s'
      s2mBuf := s2m'
    }

def ptyReadMaster (p : PtyState) (reqLen : Nat) : Option (PtyState × Nat) :=
  if !p.active || p.s2mLen == 0 || reqLen == 0 then none
  else
    let toRead := min reqLen p.s2mLen
    let rem := p.s2mLen - toRead
    let s2m' : Nat -> BitVec 8 := fun i => if i < rem then p.s2mBuf (toRead + i) else 0#8
    some ({ p with s2mLen := rem, s2mBuf := s2m' }, toRead)

theorem brace_immune_pty_inactive_rejects_io (p : PtyState) (ch : BitVec 8) (reqLen : Nat)
    (hinact : p.active = false) :
    ptyWriteMasterByte p ch = none ∧ ptyReadMaster p reqLen = none := by
  simp [ptyWriteMasterByte, ptyReadMaster, hinact]

theorem brace_immune_pty_full_m2s_rejects_write (p : PtyState) (ch : BitVec 8)
    (hfull : p.m2sLen >= ptyBufCap) :
    ptyWriteMasterByte p ch = none := by
  unfold ptyWriteMasterByte
  split
  · rfl
  · simp

theorem brace_immune_pty_echo_full_s2m_rejects_write (p : PtyState) (ch : BitVec 8)
    (hecho : p.echo = true) (hfull : p.s2mLen >= ptyBufCap) :
    ptyWriteMasterByte p ch = none := by
  unfold ptyWriteMasterByte
  split
  · rfl
  · split
    · rfl
    · simp [hecho, hfull]

theorem brace_immune_pty_write_preserves_inv (p p' : PtyState) (ch : BitVec 8)
    (hinv : ptyInv p) (hw : ptyWriteMasterByte p ch = some p') :
    ptyInv p' := by
  unfold ptyWriteMasterByte at hw
  split at hw
  · contradiction
  · split at hw
    · contradiction
    · split at hw
      · contradiction
      · rename_i hm hs
        have hlt : p.m2sLen < ptyBufCap := by omega
        rcases Option.some.inj hw with rfl
        refine ⟨hlt, ?_⟩
        cases he : p.echo
        · simp [hinv.2]
        · simp only [he, Bool.true_and, decide_eq_true_eq] at hs
          simp only [ite_true]
          omega

theorem brace_immune_pty_read_master_drains_and_bounds (p p' : PtyState) (reqLen toRead : Nat)
    (hinv : ptyInv p) (hr : ptyReadMaster p reqLen = some (p', toRead)) :
    ptyInv p' ∧ p'.s2mLen + toRead = p.s2mLen ∧ toRead > 0 ∧ p'.s2mLen < p.s2mLen := by
  unfold ptyReadMaster at hr
  split at hr
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hok
    rcases hok with ⟨⟨_, hnz⟩, hrnz⟩
    have hpair := Option.some.inj hr
    have hm2s : p'.m2sLen = p.m2sLen := (congrArg (fun x => x.1.m2sLen) hpair).symm
    have hp' : p'.s2mLen = p.s2mLen - min reqLen p.s2mLen := by
      have hf := congrArg (fun x => x.1.s2mLen) hpair
      exact hf.symm
    have htr : toRead = min reqLen p.s2mLen := by
      have hs := congrArg Prod.snd hpair
      exact hs.symm
    unfold ptyInv
    rw [hm2s, hp', htr]
    have hpos : min reqLen p.s2mLen > 0 := Nat.lt_min.mpr ⟨by omega, by omega⟩
    have hle : min reqLen p.s2mLen <= p.s2mLen := Nat.min_le_right reqLen p.s2mLen
    have hbound : p.s2mLen <= ptyBufCap := hinv.2
    refine ⟨⟨hinv.1, by omega⟩, by omega, hpos, by omega⟩

end BraceCve
