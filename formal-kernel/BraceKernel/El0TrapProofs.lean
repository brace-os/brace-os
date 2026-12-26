import Arm64.Step
import Arm64.System
import BraceKernel.FramePtCap

set_option autoImplicit false

namespace BraceKernel

def el0VaLimit64 : BitVec 64 := 0x0001000000000000#64
def kernelVaMin64 : BitVec 64 := 0xFFFF800000000000#64
def maxAddr64 : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

def trapFrameBytes : Nat := 304
def trapGprCount : Nat := 31
def trapArenaPages : Nat := 10
def trapPageBytes : Nat := 4096
def trapArenaTotalBytes : Nat := trapArenaPages * trapPageBytes

def arenaHdrOff : Nat := 0x0000
def arenaExitsOff : Nat := 0x0400
def arenaPipesOff : Nat := 0x0600
def arenaWaitersOff : Nat := 0x0A00
def arenaCspaceOff : Nat := 0x1200
def arenaTasksOff : Nat := 0x2000
def arenaFpsimdOff : Nat := 0x5000

def vecEl1SpxSync : Nat := 4
def vecEl1SpxIrq : Nat := 5
def vecEl0A64Sync : Nat := 8
def vecEl0A64Irq : Nat := 9

def ecFpAsimd : Nat := 0x07
def ecSvcA64 : Nat := 0x15
def ecSve : Nat := 0x19
def intidNsPhysTimer : Nat := 30
def intidVirtTimer : Nat := 27

def pteValid64 : BitVec 64 := 1#64 <<< 0
def pteTable64 : BitVec 64 := 1#64 <<< 1
def ptePage64 : BitVec 64 := 1#64 <<< 1
def pteShInner64 : BitVec 64 := 3#64 <<< 8
def pteAf64 : BitVec 64 := 1#64 <<< 10
def pteNg64 : BitVec 64 := 1#64 <<< 11
def ptePxn64 : BitVec 64 := 1#64 <<< 53
def pteUxn64 : BitVec 64 := 1#64 <<< 54
def pteAddrMask64 : BitVec 64 := 0x0000FFFFFFFFF000#64
def pteApUserRw : BitVec 2 := 1#2
def pteApUserRo : BitVec 2 := 3#2

def mairIdxNormalWB : Nat := 0
def mairIdxNormalNC : Nat := 1
def mairIdxDeviceNGnRnE : Nat := 2

def isValidEl0Elr (val : BitVec 64) : Bool :=
  val != 0#64 && val < el0VaLimit64 && ((val &&& 3#64) == 0#64)

def isValidEl0Spsr (val : BitVec 64) : Bool :=
  ((val &&& 0xF#64) == 0#64) &&
  ((val &&& 0x3C0#64) == 0#64) &&
  ((val &&& (~~~0xF0000000#64)) == 0#64)

def isValidEl0Sp (val : BitVec 64) : Bool :=
  val != 0#64 && val < el0VaLimit64 && ((val &&& 15#64) == 0#64)

def isValidFrameSp (frameSp : Nat) : Bool :=
  frameSp != 0 &&
  (frameSp % 16 == 0) &&
  (frameSp ≥ 0xFFFF800000000000) &&
  (frameSp ≤ 0xFFFFFFFFFFFFFFFF - trapFrameBytes)

structure El0TrapFrame where
  elrEl1 : BitVec 64
  spsrEl1 : BitVec 64
  spEl0 : BitVec 64
  esrEl1 : BitVec 64
  farEl1 : BitVec 64
  tpidrEl0 : BitVec 64
  x0 : BitVec 64
  x8 : BitVec 64
  tpidrroEl0 : BitVec 64 := 0#64
  gprsZeroed : Bool := true
deriving DecidableEq, Repr

structure El0SchedCtx where
  tid : Nat
  domainId : Nat
  asid : BitVec 16
  ttbr0Pa : BitVec 64
  elrEl1 : BitVec 64
  spsrEl1 : BitVec 64
  spEl0 : BitVec 64
  tpidrEl0 : BitVec 64
  runnable : Bool
  killed : Bool
  asidGeneration : BitVec 64 := 1#64
  tpidrroEl0 : BitVec 64 := 0#64
deriving DecidableEq, Repr

inductive El0TrapOutcome where
  | returnSameTask
  | switchedContext
  | killedDomainSwitched
  | noRunnableTasks
  | rejectedForgedContext
  | el1SyncHandled
  | el1FaultHalted
deriving DecidableEq, Repr

def isReturningToEl0 : El0TrapOutcome → Bool
  | .returnSameTask => true
  | .switchedContext => true
  | .killedDomainSwitched => true
  | _ => false

def sanitizeEl0FrameAndCtx (f : El0TrapFrame) (ctx : El0SchedCtx) : Bool :=
  isValidEl0Spsr f.spsrEl1 &&
  isValidEl0Elr f.elrEl1 &&
  isValidEl0Sp f.spEl0 &&
  !ctx.killed &&
  ctx.runnable &&
  (ctx.domainId != 0) &&
  (ctx.asid != 0#16) &&
  (ctx.asidGeneration != 0#64) &&
  (ctx.ttbr0Pa != 0#64) &&
  ((ctx.ttbr0Pa &&& 0xFFF#64) == 0#64) &&
  ((ctx.ttbr0Pa &&& (~~~0x0000FFFFFFFFF000#64)) == 0#64)

def schedIsValidEl0Ctx (ctx : El0SchedCtx) : Bool :=
  !ctx.killed &&
  ctx.runnable &&
  (ctx.domainId != 0) &&
  (ctx.asid != 0#16) &&
  (ctx.asidGeneration != 0#64) &&
  (ctx.ttbr0Pa != 0#64) &&
  ((ctx.ttbr0Pa &&& 0xFFF#64) == 0#64) &&
  ((ctx.ttbr0Pa &&& (~~~0x0000FFFFFFFFF000#64)) == 0#64) &&
  isValidEl0Elr ctx.elrEl1 &&
  isValidEl0Spsr ctx.spsrEl1 &&
  isValidEl0Sp ctx.spEl0

def scrubTrapFrame (f : El0TrapFrame) : El0TrapFrame :=
  { f with
    elrEl1 := 0#64, spsrEl1 := 0#64, spEl0 := 0#64, tpidrEl0 := 0#64,
    tpidrroEl0 := 0#64, x0 := 0#64, x8 := 0#64, gprsZeroed := true }

def loadCtxIntoFrame (f : El0TrapFrame) (ctx : El0SchedCtx) : Option El0TrapFrame :=
  if schedIsValidEl0Ctx ctx then
    some { f with
      elrEl1 := ctx.elrEl1
      spsrEl1 := ctx.spsrEl1
      spEl0 := ctx.spEl0
      tpidrEl0 := ctx.tpidrEl0
      tpidrroEl0 := ctx.tpidrroEl0 }
  else
    none

def stageEl0TrapReturn (frameSp : Nat) (ctx : El0SchedCtx) : Option El0TrapFrame :=
  if !isValidFrameSp frameSp then none
  else if !schedIsValidEl0Ctx ctx then none
  else
    some {
      elrEl1 := ctx.elrEl1
      spsrEl1 := ctx.spsrEl1
      spEl0 := ctx.spEl0
      esrEl1 := 0#64
      farEl1 := 0#64
      tpidrEl0 := ctx.tpidrEl0
      x0 := 0#64
      x8 := 0#64
      tpidrroEl0 := ctx.tpidrroEl0
      gprsZeroed := true
    }

def el1TrapDispatchStep (f : El0TrapFrame) (vecSlot : Nat) (curCtx : El0SchedCtx)
    (nextCtxOpt : Option El0SchedCtx) (timerIrq : Bool)
    (iss : BitVec 32 := 0x42#32) (irqHwAckOk : Bool := true) : El0TrapOutcome × El0TrapFrame :=
  let ec := (BitVec.extractLsb' 26 6 f.esrEl1).toNat
  if vecSlot == vecEl0A64Sync then
    if ec == ecSvcA64 then
      if sanitizeEl0FrameAndCtx f curCtx then
        (.returnSameTask, { f with x0 := 0#64 })
      else
        (.rejectedForgedContext, scrubTrapFrame f)
    else
      match nextCtxOpt with
      | some nxt =>
        match loadCtxIntoFrame f nxt with
        | some f' => (.killedDomainSwitched, f')
        | none => (.noRunnableTasks, scrubTrapFrame f)
      | none => (.noRunnableTasks, scrubTrapFrame f)
  else if vecSlot == vecEl0A64Irq then
    if !irqHwAckOk then
      (.el1FaultHalted, f)
    else if timerIrq then
      if sanitizeEl0FrameAndCtx f curCtx then
        match nextCtxOpt with
        | some nxt =>
          match loadCtxIntoFrame f nxt with
          | some f' => (.switchedContext, f')
          | none => (.rejectedForgedContext, scrubTrapFrame f)
        | none => (.returnSameTask, f)
      else
        (.rejectedForgedContext, scrubTrapFrame f)
    else
      if sanitizeEl0FrameAndCtx f curCtx then (.returnSameTask, f)
      else (.rejectedForgedContext, scrubTrapFrame f)
  else if vecSlot == vecEl1SpxIrq then
    if !irqHwAckOk then
      (.el1FaultHalted, f)
    else if timerIrq then
      match nextCtxOpt with
      | some nxt =>
        match loadCtxIntoFrame f nxt with
        | some f' => (.switchedContext, f')
        | none => (.el1SyncHandled, f)
      | none => (.el1SyncHandled, f)
    else
      (.el1SyncHandled, f)
  else if vecSlot ≥ 8 && vecSlot < 16 then
    match nextCtxOpt with
    | some nxt =>
      match loadCtxIntoFrame f nxt with
      | some f' => (.killedDomainSwitched, f')
      | none => (.noRunnableTasks, scrubTrapFrame f)
    | none => (.noRunnableTasks, scrubTrapFrame f)
  else if vecSlot == vecEl1SpxSync && ec == ecSvcA64 && (iss &&& 0xFFFF#32) == 0x42#32 then
    (.el1SyncHandled, f)
  else
    (.el1FaultHalted, f)

theorem validEl0Spsr_fields (spsr : BitVec 64) (h : isValidEl0Spsr spsr = true) :
    (spsr &&& 0xF#64) = 0#64 ∧
    (spsr &&& 0x3C0#64) = 0#64 ∧
    (spsr &&& (~~~0xF0000000#64)) = 0#64 ∧
    (Arm64.setPStateBits spsr).el = .el0 ∧
    (Arm64.setPStateBits spsr).spSel = false ∧
    (Arm64.setPStateBits spsr).d = false ∧
    (Arm64.setPStateBits spsr).a = false ∧
    (Arm64.setPStateBits spsr).i = false ∧
    (Arm64.setPStateBits spsr).f = false ∧
    (Arm64.setPStateBits spsr).il = false ∧
    (Arm64.setPStateBits spsr).btype = 0#2 ∧
    (Arm64.setPStateBits spsr).pan = false := by
  unfold isValidEl0Spsr at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hm, hdaif⟩, hrest⟩
  have hbit : ∀ k : Nat, k < 64 → (~~~0xF0000000#64 : BitVec 64).getLsbD k = true →
      spsr.getLsbD k = false := by
    intro k hk hmask
    have hc := congrArg (fun x => x.getLsbD k) hrest
    rw [BitVec.getLsbD_and, hmask] at hc
    simpa using hc
  have h0 : spsr.getLsbD 0 = false := hbit 0 (by decide) (by decide)
  have h1 : spsr.getLsbD 1 = false := hbit 1 (by decide) (by decide)
  have h2 : spsr.getLsbD 2 = false := hbit 2 (by decide) (by decide)
  have h3 : spsr.getLsbD 3 = false := hbit 3 (by decide) (by decide)
  have h6 : spsr.getLsbD 6 = false := hbit 6 (by decide) (by decide)
  have h7 : spsr.getLsbD 7 = false := hbit 7 (by decide) (by decide)
  have h8 : spsr.getLsbD 8 = false := hbit 8 (by decide) (by decide)
  have h9 : spsr.getLsbD 9 = false := hbit 9 (by decide) (by decide)
  have h10 : spsr.getLsbD 10 = false := hbit 10 (by decide) (by decide)
  have h11 : spsr.getLsbD 11 = false := hbit 11 (by decide) (by decide)
  have h20 : spsr.getLsbD 20 = false := hbit 20 (by decide) (by decide)
  have h22 : spsr.getLsbD 22 = false := hbit 22 (by decide) (by decide)
  have helBits : BitVec.extractLsb' 2 2 spsr = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i, hi with
    | 0, _ => simpa using h2
    | 1, _ => simpa using h3
  have hbtBits : BitVec.extractLsb' 10 2 spsr = 0#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    match i, hi with
    | 0, _ => simpa using h10
    | 1, _ => simpa using h11
  refine ⟨hm, hdaif, hrest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Arm64.setPStateBits, helBits, Arm64.ExceptionLevel.fromBits]
  · simpa [Arm64.setPStateBits] using h0
  · simpa [Arm64.setPStateBits] using h9
  · simpa [Arm64.setPStateBits] using h8
  · simpa [Arm64.setPStateBits] using h7
  · simpa [Arm64.setPStateBits] using h6
  · simpa [Arm64.setPStateBits] using h20
  · simp [Arm64.setPStateBits, hbtBits]
  · simpa [Arm64.setPStateBits] using h22

theorem validEl0Spsr_execEret_drops_to_el0_unmasked (s : Arm64.ArchState) (spsr : BitVec 64)
    (hel : s.pstate.el = .el1)
    (hspsr : Arm64.readSysReg s Arm64.SysRegId.SPSR_EL1 = spsr)
    (hv : isValidEl0Spsr spsr = true) :
    ∃ s', Arm64.execEret s none = Except.ok (s', none) ∧
      s'.pstate.el = .el0 ∧
      s'.pstate.spSel = false ∧
      s'.pstate.d = false ∧
      s'.pstate.a = false ∧
      s'.pstate.i = false ∧
      s'.pstate.f = false ∧
      s'.pstate.il = false ∧
      s'.pc = Arm64.readSysReg s Arm64.SysRegId.ELR_EL1 := by
  have hf := validEl0Spsr_fields spsr hv
  obtain ⟨_, _, hrest, h_el, h_sp, h_d, h_a, h_i, h_f, h_il, _, _⟩ := hf
  have h4 : spsr.getLsbD 4 = false := by
    have hc := congrArg (fun x => x.getLsbD 4) hrest
    rw [BitVec.getLsbD_and, show (~~~0xF0000000#64 : BitVec 64).getLsbD 4 = true by decide] at hc
    simpa using hc
  have h1 : spsr.getLsbD 1 = false := by
    have hc := congrArg (fun x => x.getLsbD 1) hrest
    rw [BitVec.getLsbD_and, show (~~~0xF0000000#64 : BitVec 64).getLsbD 1 = true by decide] at hc
    simpa using hc
  refine ⟨{ s with
    pc := Arm64.readSysReg s Arm64.SysRegId.ELR_EL1
    pstate := Arm64.setPStateBits spsr
    excl := Arm64.ExclusiveMonitor.clear
    waiting := false }, ?_, h_el, h_sp, h_d, h_a, h_i, h_f, h_il, rfl⟩
  simp only [Arm64.execEret, hel, hspsr, h4, h1, h_el, h_sp, Arm64.ExceptionLevel.toNat]
  rfl

theorem stageEl0TrapReturn_safe (frameSp : Nat) (ctx : El0SchedCtx) (f : El0TrapFrame)
    (h : stageEl0TrapReturn frameSp ctx = some f) :
    isValidFrameSp frameSp = true ∧
    (f.spsrEl1 &&& 0xF#64) = 0#64 ∧
    (f.spsrEl1 &&& 0x3C0#64) = 0#64 ∧
    f.elrEl1 < el0VaLimit64 ∧
    f.elrEl1 ≠ 0#64 ∧
    (f.elrEl1 &&& 3#64) = 0#64 ∧
    f.spEl0 < el0VaLimit64 ∧
    (Arm64.setPStateBits f.spsrEl1).el = .el0 ∧
    (Arm64.setPStateBits f.spsrEl1).i = false := by
  unfold stageEl0TrapReturn at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hsp hctx
      have hctxT : schedIsValidEl0Ctx ctx = true := by
        cases hc : schedIsValidEl0Ctx ctx <;> simp_all
      cases h
      unfold schedIsValidEl0Ctx isValidEl0Elr isValidEl0Sp at hctxT
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hctxT
      rcases hctxT with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, ⟨⟨helrNz, helrLt⟩, _⟩⟩, hspsr⟩, ⟨_, hspLt⟩, _⟩
      have hsf := validEl0Spsr_fields ctx.spsrEl1 hspsr
      exact ⟨by cases hsf0 : isValidFrameSp frameSp <;> simp_all,
        hsf.1, hsf.2.1, helrLt, helrNz, by
          cases hctxT' : (ctx.elrEl1 &&& 3#64 == 0#64)
          · unfold schedIsValidEl0Ctx isValidEl0Elr at *
            simp_all
          · exact beq_iff_eq.mp hctxT',
        hspLt, hsf.2.2.2.1, hsf.2.2.2.2.2.2.2.1⟩

theorem el1TrapDispatchStep_el0_return_safe (f f' : El0TrapFrame) (vecSlot : Nat)
    (curCtx : El0SchedCtx) (nextCtxOpt : Option El0SchedCtx) (timerIrq : Bool)
    (out : El0TrapOutcome)
    (hstep : el1TrapDispatchStep f vecSlot curCtx nextCtxOpt timerIrq = (out, f'))
    (hret : isReturningToEl0 out = true) :
    (f'.spsrEl1 &&& 0xF#64) = 0#64 ∧
    (f'.spsrEl1 &&& 0x3C0#64) = 0#64 ∧
    f'.elrEl1 < el0VaLimit64 ∧
    f'.elrEl1 ≠ 0#64 ∧
    f'.spEl0 < el0VaLimit64 ∧
    (Arm64.setPStateBits f'.spsrEl1).el = .el0 ∧
    (Arm64.setPStateBits f'.spsrEl1).i = false := by
  have hsan : ∀ x : El0TrapFrame, sanitizeEl0FrameAndCtx x curCtx = true →
      (x.spsrEl1 &&& 0xF#64) = 0#64 ∧ (x.spsrEl1 &&& 0x3C0#64) = 0#64 ∧
      x.elrEl1 < el0VaLimit64 ∧ x.elrEl1 ≠ 0#64 ∧ x.spEl0 < el0VaLimit64 ∧
      (Arm64.setPStateBits x.spsrEl1).el = .el0 ∧ (Arm64.setPStateBits x.spsrEl1).i = false := by
    intro x hs
    unfold sanitizeEl0FrameAndCtx isValidEl0Elr isValidEl0Sp at hs
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hspsr, ⟨⟨helrNz, helrLt⟩, _⟩⟩, ⟨⟨_, hspLt⟩, _⟩⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    have hsf := validEl0Spsr_fields x.spsrEl1 hspsr
    exact ⟨hsf.1, hsf.2.1, helrLt, helrNz, hspLt, hsf.2.2.2.1, hsf.2.2.2.2.2.2.2.1⟩
  have hload : ∀ (nxt : El0SchedCtx) (x y : El0TrapFrame), loadCtxIntoFrame x nxt = some y →
      (y.spsrEl1 &&& 0xF#64) = 0#64 ∧ (y.spsrEl1 &&& 0x3C0#64) = 0#64 ∧
      y.elrEl1 < el0VaLimit64 ∧ y.elrEl1 ≠ 0#64 ∧ y.spEl0 < el0VaLimit64 ∧
      (Arm64.setPStateBits y.spsrEl1).el = .el0 ∧ (Arm64.setPStateBits y.spsrEl1).i = false := by
    intro nxt x y hl
    unfold loadCtxIntoFrame at hl
    split at hl
    · rename_i hctx
      cases hl
      unfold schedIsValidEl0Ctx isValidEl0Elr isValidEl0Sp at hctx
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hctx
      rcases hctx with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, ⟨⟨helrNz, helrLt⟩, _⟩⟩, hspsr⟩, ⟨⟨_, hspLt⟩, _⟩⟩
      have hsf := validEl0Spsr_fields nxt.spsrEl1 hspsr
      exact ⟨hsf.1, hsf.2.1, helrLt, helrNz, hspLt, hsf.2.2.2.1, hsf.2.2.2.2.2.2.2.1⟩
    · cases hl
  unfold el1TrapDispatchStep at hstep
  dsimp only at hstep
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  split at hstep
  · split at hstep
    · split at hstep
      · rcases hstep with ⟨rfl, rfl⟩
        simp only [isReturningToEl0] at hret
        exact hsan f ‹_›
      · rcases hstep with ⟨rfl, rfl⟩
        simp [isReturningToEl0] at hret
    · cases nextCtxOpt with
      | none => rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
      | some nxt =>
        dsimp only at hstep
        cases hl : loadCtxIntoFrame f nxt with
        | none => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
        | some y => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact hload nxt f y hl
  · split at hstep
    · split at hstep
      · split at hstep
        · cases nextCtxOpt with
          | none => rcases hstep with ⟨rfl, rfl⟩; exact hsan f ‹_›
          | some nxt =>
            dsimp only at hstep
            cases hl : loadCtxIntoFrame f nxt with
            | none => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
            | some y => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact hload nxt f y hl
        · rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
      · split at hstep
        · rcases hstep with ⟨rfl, rfl⟩; exact hsan f ‹_›
        · rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
    · split at hstep
      · split at hstep
        · cases nextCtxOpt with
          | none => rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
          | some nxt =>
            dsimp only at hstep
            cases hl : loadCtxIntoFrame f nxt with
            | none => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
            | some y => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact hload nxt f y hl
        · rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
      · split at hstep
        · cases nextCtxOpt with
          | none => rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
          | some nxt =>
            dsimp only at hstep
            cases hl : loadCtxIntoFrame f nxt with
            | none => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
            | some y => simp [hl] at hstep; rcases hstep with ⟨rfl, rfl⟩; exact hload nxt f y hl
        · split at hstep
          · rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret
          · rcases hstep with ⟨rfl, rfl⟩; simp [isReturningToEl0] at hret

theorem isValidEl0Spsr_rejects_forged_el_and_daif :
    isValidEl0Spsr 0x04#64 = false ∧
    isValidEl0Spsr 0x05#64 = false ∧
    isValidEl0Spsr 0x08#64 = false ∧
    isValidEl0Spsr 0x01#64 = false ∧
    isValidEl0Spsr 0x10#64 = false ∧
    isValidEl0Spsr 0x80#64 = false ∧
    isValidEl0Spsr 0x40#64 = false ∧
    isValidEl0Spsr 0x100#64 = false ∧
    isValidEl0Spsr 0x200#64 = false ∧
    isValidEl0Spsr 0xF0000000#64 = true := by
  decide

theorem isValidEl0Elr_rejects_kernel_va :
    isValidEl0Elr 0#64 = false ∧
    isValidEl0Elr 0x0001000000000000#64 = false ∧
    isValidEl0Elr 0xFFFF800040080000#64 = false ∧
    isValidEl0Elr 0x0000000000400002#64 = false ∧
    isValidEl0Elr 0x0000000000400000#64 = true := by
  decide

theorem svc_forged_spsr_scrubs_and_rejects (f : El0TrapFrame) (curCtx : El0SchedCtx)
    (hsvc : (BitVec.extractLsb' 26 6 f.esrEl1).toNat = ecSvcA64)
    (hbad : isValidEl0Spsr f.spsrEl1 = false) :
    el1TrapDispatchStep f vecEl0A64Sync curCtx none false =
      (.rejectedForgedContext, scrubTrapFrame f) := by
  have hsan : sanitizeEl0FrameAndCtx f curCtx = false := by
    unfold sanitizeEl0FrameAndCtx; simp [hbad]
  unfold el1TrapDispatchStep
  simp [vecEl0A64Sync, hsvc, hsan]

inductive El0MemAttr where
  | deviceNGnRnE
  | normalNC
  | normalWB
deriving DecidableEq, Repr

inductive El0PagePerm where
  | readOnly
  | readWrite
  | readExec
deriving DecidableEq, Repr

def mairIndexOf : El0MemAttr → BitVec 64
  | .deviceNGnRnE => 2#64
  | .normalNC => 1#64
  | .normalWB => 0#64

def encodeLeafPte64 (pa : BitVec 64) (attr : El0MemAttr) (ap : BitVec 2) (uxn pxn : Bool) : BitVec 64 :=
  let base := (pa &&& pteAddrMask64) ||| pteValid64 ||| ptePage64 ||| pteAf64
  let withAttr := base ||| (mairIndexOf attr <<< 2) ||| ((BitVec.zeroExtend 64 ap) <<< 6)
  let withPxn := if pxn then withAttr ||| ptePxn64 else withAttr
  if uxn then withPxn ||| pteUxn64 else withPxn

def encodeEl0LeafPte (pa : BitVec 64) (attr : El0MemAttr) (perm : El0PagePerm) (asid : BitVec 16) :
    Option (BitVec 64) :=
  if asid == 0#16 || pa == 0#64 || ((pa &&& 0xFFF#64) != 0#64) || ((pa &&& (~~~pteAddrMask64)) != 0#64) then
    none
  else if perm == .readExec && attr == .deviceNGnRnE then
    none
  else
    let ap := match perm with
      | .readOnly => pteApUserRo
      | .readWrite => pteApUserRw
      | .readExec => pteApUserRo
    let uxn := match perm with
      | .readOnly => true
      | .readWrite => true
      | .readExec => false
    let d := encodeLeafPte64 pa attr ap uxn true ||| pteNg64
    let d' := if attr != .deviceNGnRnE then d ||| pteShInner64 else d
    some d'

def encodeEl0LeafPteFlags (pa : BitVec 64) (attr : El0MemAttr) (write exec : Bool) (asid : BitVec 16) :
    Option (BitVec 64) :=
  if write && exec then none
  else
    let perm := if write then El0PagePerm.readWrite else if exec then El0PagePerm.readExec else El0PagePerm.readOnly
    encodeEl0LeafPte pa attr perm asid

def verifyEl0LeafPte (desc : BitVec 64) : Bool :=
  if (desc &&& pteValid64) == 0#64 || (desc &&& ptePage64) == 0#64 || (desc &&& pteAf64) == 0#64 then false
  else if (desc &&& pteNg64) == 0#64 || (desc &&& ptePxn64) == 0#64 then false
  else if (desc &&& pteAddrMask64) == 0#64 then false
  else
    let attrIdx := (desc >>> 2) &&& 7#64
    if attrIdx > 2#64 then false
    else if attrIdx == 2#64 && ((desc &&& pteUxn64) == 0#64 || (desc &&& ptePxn64) == 0#64) then false
    else
      let ap := (desc >>> 6) &&& 3#64
      if ap != BitVec.zeroExtend 64 pteApUserRw && ap != BitVec.zeroExtend 64 pteApUserRo then false
      else if ap == BitVec.zeroExtend 64 pteApUserRw && (desc &&& pteUxn64) == 0#64 then false
      else true

private theorem bit64_mask_ne_zero (x y : BitVec 64) (k : Nat) (_hk : k < 64)
    (hx : x.getLsbD k = true) (hy : y.getLsbD k = true) :
    (x &&& y) ≠ 0#64 := by
  intro h
  have hc := congrArg (fun z => z.getLsbD k) h
  simp [BitVec.getLsbD_and, hx, hy] at hc

private theorem encodeLeafPte64_addr_eq (pa : BitVec 64) (attr : El0MemAttr) (ap : BitVec 2) (uxn pxn : Bool)
    (hpa : (pa &&& (~~~pteAddrMask64)) = 0#64) :
    (encodeLeafPte64 pa attr ap uxn pxn &&& pteAddrMask64) = pa := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hzero : ∀ j : Nat, j < 64 → (j < 12 ∨ 48 ≤ j) → pa.getLsbD j = false := by
    intro j hj hrange
    have hm : (~~~pteAddrMask64 : BitVec 64).getLsbD j = true := by
      have hsub : ∀ i : Fin 64, (i.val < 12 ∨ 48 ≤ i.val) → (~~~pteAddrMask64 : BitVec 64).getLsbD i.val = true := by
        decide
      exact hsub ⟨j, hj⟩ hrange
    have hc := congrArg (fun z => z.getLsbD j) hpa
    simp [BitVec.getLsbD_and, hm] at hc
    exact hc
  cases uxn <;> cases pxn <;>
    simp only [encodeLeafPte64, ite_true, ite_false, Bool.false_eq_true] <;>
    (by_cases h12 : k < 12
     · have hp := hzero k hk (Or.inl h12)
       have hm : (pteAddrMask64 : BitVec 64).getLsbD k = false := by
         have : ∀ j : Fin 12, (pteAddrMask64 : BitVec 64).getLsbD j.val = false := by decide
         exact this ⟨k, h12⟩
       simp [BitVec.getLsbD_and, hm, hp]
     · by_cases h48 : 48 ≤ k
       · have hp := hzero k hk (Or.inr h48)
         have hm : (pteAddrMask64 : BitVec 64).getLsbD k = false := by
           have : ∀ j : Fin 64, 48 ≤ j.val → (pteAddrMask64 : BitVec 64).getLsbD j.val = false := by decide
           exact this ⟨k, hk⟩ (by dsimp; omega)
         simp [BitVec.getLsbD_and, hm, hp]
       · have hm : (pteAddrMask64 : BitVec 64).getLsbD k = true := by
           have : ∀ j : Fin 64, 12 ≤ j.val → j.val < 48 → (pteAddrMask64 : BitVec 64).getLsbD j.val = true := by decide
           exact this ⟨k, hk⟩ (by dsimp; omega) (by dsimp; omega)
         have hbits : (pteValid64 : BitVec 64).getLsbD k = false ∧
             (ptePage64 : BitVec 64).getLsbD k = false ∧
             (pteAf64 : BitVec 64).getLsbD k = false ∧
             (ptePxn64 : BitVec 64).getLsbD k = false ∧
             (pteUxn64 : BitVec 64).getLsbD k = false := by
           have : ∀ j : Fin 64, 12 ≤ j.val → j.val < 48 →
               (pteValid64 : BitVec 64).getLsbD j.val = false ∧
               (ptePage64 : BitVec 64).getLsbD j.val = false ∧
               (pteAf64 : BitVec 64).getLsbD j.val = false ∧
               (ptePxn64 : BitVec 64).getLsbD j.val = false ∧
               (pteUxn64 : BitVec 64).getLsbD j.val = false := by decide
           exact this ⟨k, hk⟩ (by dsimp; omega) (by dsimp; omega)
         have hmair : (mairIndexOf attr).getLsbD (k - 2) = false := by
           cases attr <;> simp only [mairIndexOf]
           · have : ∀ j : Fin 64, 12 ≤ j.val → (2#64 : BitVec 64).getLsbD (j.val - 2) = false := by decide
             exact this ⟨k, hk⟩ (by dsimp; omega)
           · have : ∀ j : Fin 64, 12 ≤ j.val → (1#64 : BitVec 64).getLsbD (j.val - 2) = false := by decide
             exact this ⟨k, hk⟩ (by dsimp; omega)
           · exact BitVec.getLsbD_zero
         have h5 : (BitVec.zeroExtend 64 ap).getLsbD (k - 6) = false :=
           Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ap.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
         simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
           hk, decide_true, Bool.true_and, Bool.and_true, Bool.or_false,
           show ¬(k < 2) by omega, show ¬(k < 6) by omega,
           decide_false, Bool.not_false, hm, hbits, hmair, h5])

theorem encodeEl0LeafPte_always_valid (pa : BitVec 64) (attr : El0MemAttr)
    (perm : El0PagePerm) (asid : BitVec 16) (desc : BitVec 64)
    (h : encodeEl0LeafPte pa attr perm asid = some desc) :
    verifyEl0LeafPte desc = true ∧
    (desc &&& pteNg64) ≠ 0#64 ∧
    (desc &&& ptePxn64) ≠ 0#64 ∧
    (attr = .deviceNGnRnE → perm ≠ .readExec ∧ (desc &&& pteUxn64) ≠ 0#64) ∧
    (perm = .readWrite → (desc &&& pteUxn64) ≠ 0#64) := by
  unfold encodeEl0LeafPte at h
  split at h
  · cases h
  · rename_i hbad1
    split at h
    · cases h
    · rename_i hbad2
      have hpaNz : pa ≠ 0#64 := by
        intro h0; apply hbad1; simp [h0]
      have hpaMask : (pa &&& (~~~pteAddrMask64)) = 0#64 := by
        by_cases hm : (pa &&& (~~~pteAddrMask64)) = 0#64
        · exact hm
        · exfalso; apply hbad1; simp [hm]
      have hdescAddr : (desc &&& pteAddrMask64) = pa := by
        cases h
        cases attr
        · have hng : (pteNg64 &&& pteAddrMask64) = 0#64 := by decide
          simp only [bne_iff_ne, ne_eq, not_true_eq_false, ↓reduceIte, BitVec.and_or_distrib_right,
            encodeLeafPte64_addr_eq _ _ _ _ true hpaMask, hng, BitVec.or_zero]
        · have hng : ((pteNg64 ||| pteShInner64) &&& pteAddrMask64) = 0#64 := by decide
          simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
            BitVec.and_or_distrib_right, BitVec.or_assoc,
            encodeLeafPte64_addr_eq _ _ _ _ true hpaMask, hng, BitVec.or_zero]
        · have hng : ((pteNg64 ||| pteShInner64) &&& pteAddrMask64) = 0#64 := by decide
          simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
            BitVec.and_or_distrib_right, BitVec.or_assoc,
            encodeLeafPte64_addr_eq _ _ _ _ true hpaMask, hng, BitVec.or_zero]
      have hvalidBit : desc.getLsbD 0 = true := by
        cases h; cases attr <;> cases perm <;> simp [encodeLeafPte64, pteValid64]
      have hpageBit : desc.getLsbD 1 = true := by
        cases h; cases attr <;> cases perm <;> simp [encodeLeafPte64, ptePage64]
      have hafBit : desc.getLsbD 10 = true := by
        cases h; cases attr <;> cases perm <;> simp [encodeLeafPte64, pteAf64]
      have hngBit : desc.getLsbD 11 = true := by
        cases h; cases attr <;> cases perm <;> simp [encodeLeafPte64, pteNg64]
      have hpxnBit : desc.getLsbD 53 = true := by
        cases h; cases attr <;> cases perm <;> simp [encodeLeafPte64, ptePxn64]
      have hngNz : (desc &&& pteNg64) ≠ 0#64 :=
        bit64_mask_ne_zero desc pteNg64 11 (by decide) hngBit (by decide)
      have hpxnNz : (desc &&& ptePxn64) ≠ 0#64 :=
        bit64_mask_ne_zero desc ptePxn64 53 (by decide) hpxnBit (by decide)
      have hvalidNz : (desc &&& pteValid64) ≠ 0#64 :=
        bit64_mask_ne_zero desc pteValid64 0 (by decide) hvalidBit (by decide)
      have hpageNz : (desc &&& ptePage64) ≠ 0#64 :=
        bit64_mask_ne_zero desc ptePage64 1 (by decide) hpageBit (by decide)
      have hafNz : (desc &&& pteAf64) ≠ 0#64 :=
        bit64_mask_ne_zero desc pteAf64 10 (by decide) hafBit (by decide)
      have huxnRw : perm = .readWrite → (desc &&& pteUxn64) ≠ 0#64 := by
        intro hrw; subst hrw
        have hbit54 : desc.getLsbD 54 = true := by
          cases h; cases attr <;> simp [encodeLeafPte64, pteUxn64]
        exact bit64_mask_ne_zero desc pteUxn64 54 (by decide) hbit54 (by decide)
      have hdev : attr = .deviceNGnRnE → perm ≠ .readExec ∧ (desc &&& pteUxn64) ≠ 0#64 := by
        intro hat; subst hat
        have hne : perm ≠ .readExec := by
          intro hrx; subst hrx; apply hbad2; decide
        have hbit54 : desc.getLsbD 54 = true := by
          cases h; cases perm
          · simp [encodeLeafPte64, pteUxn64]
          · simp [encodeLeafPte64, pteUxn64]
          · exact absurd rfl hne
        exact ⟨hne, bit64_mask_ne_zero desc pteUxn64 54 (by decide) hbit54 (by decide)⟩
      have hpaLowZero : ∀ k : Fin 12, pa.getLsbD k.val = false := by
        intro k
        have hm : (0xFFF#64 : BitVec 64).getLsbD k.val = true := by
          have : ∀ j : Fin 12, (0xFFF#64 : BitVec 64).getLsbD j.val = true := by decide
          exact this k
        have hp0 : (pa &&& 0xFFF#64) = 0#64 := by
          by_cases h0 : (pa &&& 0xFFF#64) = 0#64
          · exact h0
          · exfalso; apply hbad1; simp [h0]
        have hc := congrArg (fun z => z.getLsbD k.val) hp0
        rw [BitVec.getLsbD_and, hm] at hc
        simpa using hc
      have hattrExtract : (desc >>> 2) &&& 7#64 = mairIndexOf attr := by
        cases h
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        by_cases h3 : k < 3
        · have hp2k : pa.getLsbD (2 + k) = false := hpaLowZero ⟨2 + k, by omega⟩
          cases attr <;> cases perm <;>
            simp [encodeLeafPte64, mairIndexOf, pteValid64, ptePage64, pteAf64, pteNg64,
              ptePxn64, pteUxn64, pteShInner64, pteAddrMask64, pteApUserRo, pteApUserRw,
              BitVec.getLsbD_and, BitVec.getLsbD_or, hk, hp2k] <;>
            (have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
             rcases hcases with rfl | rfl | rfl <;> decide +revert)
        · have hm : (7#64 : BitVec 64).getLsbD k = false := by
            have : ∀ j : Fin 64, 3 ≤ j.val → (7#64 : BitVec 64).getLsbD j.val = false := by decide
            exact this ⟨k, hk⟩ (by dsimp; omega)
          have hma : (mairIndexOf attr).getLsbD k = false := by
            cases attr <;>
              (have : ∀ j : Fin 64, 3 ≤ j.val → (0#64 : BitVec 64).getLsbD j.val = false ∧
                (1#64 : BitVec 64).getLsbD j.val = false ∧ (2#64 : BitVec 64).getLsbD j.val = false := by decide;
               rcases this ⟨k, hk⟩ (by dsimp; omega) with ⟨h0, h1, h2⟩; first | exact h0 | exact h1 | exact h2)
          simp [BitVec.getLsbD_and, hm, hma]
      have hapExtract : (desc >>> 6) &&& 3#64 =
          BitVec.zeroExtend 64 (match perm with | .readOnly => pteApUserRo | .readWrite => pteApUserRw | .readExec => pteApUserRo) := by
        cases h
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        by_cases h2 : k < 2
        · have hp6k : pa.getLsbD (6 + k) = false := hpaLowZero ⟨6 + k, by omega⟩
          cases attr <;> cases perm <;>
            simp [encodeLeafPte64, mairIndexOf, pteValid64, ptePage64, pteAf64, pteNg64,
              ptePxn64, pteUxn64, pteShInner64, pteAddrMask64, pteApUserRo, pteApUserRw,
              BitVec.getLsbD_and, BitVec.getLsbD_or, hk, hp6k] <;>
            (have hcases : k = 0 ∨ k = 1 := by omega
             rcases hcases with rfl | rfl <;> decide +revert)
        · have hm : (3#64 : BitVec 64).getLsbD k = false := by
            have : ∀ j : Fin 64, 2 ≤ j.val → (3#64 : BitVec 64).getLsbD j.val = false := by decide
            exact this ⟨k, hk⟩ (by dsimp; omega)
          have hma : (BitVec.zeroExtend 64 (match perm with | .readOnly => pteApUserRo | .readWrite => pteApUserRw | .readExec => pteApUserRo)).getLsbD k = false := by
            cases perm <;>
              (have : ∀ j : Fin 64, 2 ≤ j.val → (BitVec.zeroExtend 64 pteApUserRo).getLsbD j.val = false ∧
                (BitVec.zeroExtend 64 pteApUserRw).getLsbD j.val = false := by decide;
               rcases this ⟨k, hk⟩ (by dsimp; omega) with ⟨h0, h1⟩; first | exact h0 | exact h1)
          simp [BitVec.getLsbD_and, hm, hma]
      refine ⟨?_, hngNz, hpxnNz, hdev, huxnRw⟩
      unfold verifyEl0LeafPte
      have hv0 : ((desc &&& pteValid64) == 0#64) = false := beq_eq_false_iff_ne.mpr hvalidNz
      have hv1 : ((desc &&& ptePage64) == 0#64) = false := beq_eq_false_iff_ne.mpr hpageNz
      have hv2 : ((desc &&& pteAf64) == 0#64) = false := beq_eq_false_iff_ne.mpr hafNz
      have hv3 : ((desc &&& pteNg64) == 0#64) = false := beq_eq_false_iff_ne.mpr hngNz
      have hv4 : ((desc &&& ptePxn64) == 0#64) = false := beq_eq_false_iff_ne.mpr hpxnNz
      have hv5 : ((desc &&& pteAddrMask64) == 0#64) = false := by
        rw [hdescAddr]; exact beq_eq_false_iff_ne.mpr hpaNz
      simp only [hv0, hv1, hv2, hv3, hv4, hv5, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hattrExtract, hapExtract]
      cases attr
      · have hne : perm ≠ .readExec := (hdev rfl).1
        have hux := (hdev rfl).2
        have huxF : ((desc &&& pteUxn64) == 0#64) = false := beq_eq_false_iff_ne.mpr hux
        cases perm
        · simp [mairIndexOf, pteApUserRo, pteApUserRw, huxF]
        · simp [mairIndexOf, pteApUserRo, pteApUserRw, huxF]
        · exact absurd rfl hne
      · cases perm
        · simp [mairIndexOf, pteApUserRo, pteApUserRw]
        · have huxF : ((desc &&& pteUxn64) == 0#64) = false := beq_eq_false_iff_ne.mpr (huxnRw rfl)
          simp [mairIndexOf, pteApUserRo, pteApUserRw, huxF]
        · simp [mairIndexOf, pteApUserRo, pteApUserRw]
      · cases perm
        · simp [mairIndexOf, pteApUserRo, pteApUserRw]
        · have huxF : ((desc &&& pteUxn64) == 0#64) = false := beq_eq_false_iff_ne.mpr (huxnRw rfl)
          simp [mairIndexOf, pteApUserRo, pteApUserRw, huxF]
        · simp [mairIndexOf, pteApUserRo, pteApUserRw]

theorem encodeEl0LeafPteFlags_rejects_wx (pa : BitVec 64) (attr : El0MemAttr) (asid : BitVec 16) :
    encodeEl0LeafPteFlags pa attr true true asid = none := by
  rfl

theorem encodeEl0LeafPte_rejects_device_exec (pa : BitVec 64) (asid : BitVec 16) :
    encodeEl0LeafPte pa .deviceNGnRnE .readExec asid = none := by
  unfold encodeEl0LeafPte
  split <;> simp

theorem encodeEl0LeafPte_rejects_zero_asid (pa : BitVec 64) (attr : El0MemAttr) (perm : El0PagePerm) :
    encodeEl0LeafPte pa attr perm 0#16 = none := by
  unfold encodeEl0LeafPte
  simp

theorem verifyEl0LeafPte_requires_ng_pxn_wxn_device_uxn (desc : BitVec 64)
    (h : verifyEl0LeafPte desc = true) :
    (desc &&& pteNg64) ≠ 0#64 ∧
    (desc &&& ptePxn64) ≠ 0#64 ∧
    (((desc >>> 2) &&& 7#64) = 2#64 → (desc &&& pteUxn64) ≠ 0#64) ∧
    (((desc >>> 6) &&& 3#64) = BitVec.zeroExtend 64 pteApUserRw → (desc &&& pteUxn64) ≠ 0#64) := by
  unfold verifyEl0LeafPte at h
  dsimp only at h
  by_cases h1 : ((desc &&& pteValid64) == 0#64 || (desc &&& ptePage64) == 0#64 || (desc &&& pteAf64) == 0#64) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : ((desc &&& pteNg64) == 0#64 || (desc &&& ptePxn64) == 0#64) = true
    · simp [h2] at h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2
      refine ⟨h2.1, h2.2, ?_, ?_⟩
      · intro hdev
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i hnot
              by_cases hux : (desc &&& pteUxn64) = 0#64
              · exfalso; apply hnot
                simp [hdev, hux]
              · exact hux
      · intro hrw
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · rename_i hnot
                  by_cases hux : (desc &&& pteUxn64) = 0#64
                  · exfalso; apply hnot
                    simp [hrw, hux]
                  · exact hux

theorem ng_tlb_asid_isolation (vmid asid1 asid2 : BitVec 16) (va : BitVec 64)
    (e1 : Arm64.TlbEntry) (hne : asid1 ≠ asid2)
    (hng : e1.global = false) (hasid : e1.asid = asid1) :
    Arm64.tlbLookup { entries := [e1], conflictFault := false } vmid asid2 va .el0 = none := by
  unfold Arm64.tlbLookup
  have hbe : (e1.asid == asid2) = false := beq_eq_false_iff_ne.mpr (by rw [hasid]; exact hne)
  simp [hng, hbe]

theorem ng_tlbi_aside1is_preserves_other_asid (vmid asid1 asid2 : BitVec 16)
    (e2 : Arm64.TlbEntry) (hne : asid1 ≠ asid2) (hasid2 : e2.asid = asid2) :
    Arm64.tlbiMatches vmid (.aside1is asid1) e2 = false := by
  unfold Arm64.tlbiMatches
  have hbe : (e2.asid == asid1) = false := beq_eq_false_iff_ne.mpr (by rw [hasid2]; exact hne.symm)
  simp [hbe]

theorem ng_tlbi_aside1is_flushes_matching_asid (vmid asid1 : BitVec 16) (e1 : Arm64.TlbEntry)
    (hel : e1.el = .el1) (hvmid : e1.vmid = vmid) (hng : e1.global = false) (hasid : e1.asid = asid1) :
    Arm64.tlbiMatches vmid (.aside1is asid1) e1 = true := by
  unfold Arm64.tlbiMatches
  simp [hel, hvmid, hng, hasid]

theorem el0_unmasked_irq_allows_gicv3_timer_preemption (st : Arm64.SystemState)
    (spsr : BitVec 64) (intid : Nat)
    (hspsr : isValidEl0Spsr spsr = true)
    (hpstate : st.pe.pstate = Arm64.setPStateBits spsr)
    (hpirq : st.pendingIrq = some intid)
    (hcan : Arm64.gicCanAck st.gic intid = true) :
    Arm64.pendingIrqFiring st = some (.irq, intid) ∧
    (Arm64.stepPe st).gic.active intid = true ∧
    (Arm64.stepPe st).gic.pending intid = false := by
  have hi : st.pe.pstate.i = false := by
    rw [hpstate]
    exact (validEl0Spsr_fields spsr hspsr).2.2.2.2.2.2.2.1
  have hfire : Arm64.pendingIrqFiring st = some (.irq, intid) := by
    simp [Arm64.pendingIrqFiring, hpirq, hi, hcan]
  refine ⟨hfire, ?_, ?_⟩
  · simp [Arm64.stepPe, hfire, Arm64.gicAckIar1, hcan]
  · simp [Arm64.stepPe, hfire, Arm64.gicAckIar1, hcan]

theorem el0_timer_intid_30_27_valid_ack (g : Arm64.GicState) (intid : Nat)
    (htimer : intid = intidNsPhysTimer ∨ intid = intidVirtTimer)
    (hen : g.enabled intid = true) (hpend : g.pending intid = true) (hact : g.active intid = false)
    (hprio : (g.priority intid).toNat < g.pmr.toNat)
    (hrun : (g.priority intid).toNat < Arm64.gicRunningPriority g) :
    Arm64.gicCanAck g intid = true ∧
    (Arm64.gicWriteDir (Arm64.gicAckIar1 g (some intid)).2 intid).active intid = false := by
  have hlt : intid < 1020 := by
    rcases htimer with rfl | rfl <;> decide
  have hcan : Arm64.gicCanAck g intid = true := by
    simp [Arm64.gicCanAck, hlt, hen, hpend, hact, hprio, hrun]
  refine ⟨hcan, ?_⟩
  simp [Arm64.gicAckIar1, hcan, Arm64.gicWriteDir, show ¬(intid ≥ 1020) by omega]

def trapArenaBaseValid (baseVa : Nat) : Bool :=
  (baseVa != 0) &&
  (baseVa % 4096 == 0) &&
  (baseVa ≥ 0xFFFF800000000000) &&
  (baseVa ≤ 0xFFFFFFFFFFFFFFFF - trapArenaTotalBytes)

def trapRuntimeHdrMaxBytes : Nat := 1024
def trapExitsMaxBytes : Nat := 512
def trapPipesMaxBytes : Nat := 1024
def trapWaitersMaxBytes : Nat := 2048
def trapCspaceMaxBytes : Nat := 2560
def trapTasksMaxBytes : Nat := 12288
def trapFpsimdMaxBytes : Nat := 17408

theorem trapArena_size_and_region_bounds :
    trapArenaTotalBytes = 40960 ∧
    arenaHdrOff + trapRuntimeHdrMaxBytes ≤ arenaExitsOff ∧
    arenaExitsOff + trapExitsMaxBytes ≤ arenaPipesOff ∧
    arenaPipesOff + trapPipesMaxBytes ≤ arenaWaitersOff ∧
    arenaWaitersOff + trapWaitersMaxBytes ≤ arenaCspaceOff ∧
    arenaCspaceOff + trapCspaceMaxBytes ≤ arenaTasksOff ∧
    arenaTasksOff + trapTasksMaxBytes ≤ arenaFpsimdOff ∧
    arenaFpsimdOff + trapFpsimdMaxBytes ≤ trapArenaTotalBytes ∧
    trapArenaTotalBytes ≤ 40960 := by
  decide

theorem trapArena_base_no_overflow (baseVa : Nat) (h : trapArenaBaseValid baseVa = true) :
    baseVa + trapArenaTotalBytes ≤ 0xFFFFFFFFFFFFFFFF ∧
    baseVa + arenaTasksOff + trapTasksMaxBytes ≤ baseVa + trapArenaTotalBytes ∧
    baseVa + arenaFpsimdOff + trapFpsimdMaxBytes ≤ baseVa + trapArenaTotalBytes ∧
    baseVa % 4096 = 0 := by
  unfold trapArenaBaseValid at h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨_, halign⟩, _⟩, hbound⟩
  refine ⟨by omega, ?_, ?_, halign⟩
  · have htb : arenaTasksOff + trapTasksMaxBytes ≤ trapArenaTotalBytes := by decide
    omega
  · have hfb : arenaFpsimdOff + trapFpsimdMaxBytes ≤ trapArenaTotalBytes := by decide
    omega

theorem isValidFrameSp_bounds (frameSp : Nat) (h : isValidFrameSp frameSp = true) :
    frameSp ≠ 0 ∧
    frameSp % 16 = 0 ∧
    0xFFFF800000000000 ≤ frameSp ∧
    frameSp + trapFrameBytes ≤ 0xFFFFFFFFFFFFFFFF := by
  unfold isValidFrameSp at h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnz, hal⟩, hmin⟩, hmax⟩
  exact ⟨hnz, hal, hmin, by omega⟩

def mairEl1Value64 : BitVec 64 :=
  (0xff#64 <<< 0) ||| (0x44#64 <<< 8) ||| (0x00#64 <<< 16)

def pteDbm64 : BitVec 64 := 1#64 <<< 51
def pteContiguous64 : BitVec 64 := 1#64 <<< 52
def pteNt64 : BitVec 64 := 1#64 <<< 16
def pteRes0Mask64 : BitVec 64 := (0x1FF#64 <<< 55) ||| (0x7#64 <<< 48) ||| pteNt64

def verifyEl0LeafPteVmsaStrict (desc : BitVec 64) : Bool :=
  if !verifyEl0LeafPte desc then false
  else if (desc &&& pteRes0Mask64) != 0#64 then false
  else if (desc &&& pteContiguous64) != 0#64 then false
  else if (desc &&& pteDbm64) != 0#64 then false
  else
    let attrIdx := (desc >>> 2) &&& 7#64
    if attrIdx != 2#64 && (desc &&& pteShInner64) != pteShInner64 then false
    else true

def encodeEl0LeafPteVmsa (pa : BitVec 64) (attr : El0MemAttr) (perm : El0PagePerm) (asid : BitVec 16) :
    Option (BitVec 64) :=
  match encodeEl0LeafPte pa attr perm asid with
  | none => none
  | some d =>
    match attr with
    | .deviceNGnRnE => some d
    | _ => some (d ||| pteShInner64)

inductive TrapEarlyError where
  | none
  | invalidFrameSp
  | perCoreArenaErr
  | storeHdrFailed
  | storeFrameFailed
  | noRunnableTasks
  | rejectedForgedContext
  | el1FaultHalted
deriving DecidableEq, Repr

def earlyErrorCode : TrapEarlyError → BitVec 32
  | .none => 0#32
  | .invalidFrameSp => 1#32
  | .perCoreArenaErr => 2#32
  | .storeHdrFailed => 3#32
  | .storeFrameFailed => 4#32
  | .noRunnableTasks => 5#32
  | .rejectedForgedContext => 6#32
  | .el1FaultHalted => 7#32

structure TrapDispatchState where
  ttbr0 : BitVec 64
  irqMasked : Bool
  parkedUnrecoverable : Bool
  lastError : TrapEarlyError
  activeIdx : Nat
  schedTasksCount : Nat
deriving DecidableEq, Repr

def parkEl1Unrecoverable (st : TrapDispatchState) (err : TrapEarlyError) : TrapDispatchState :=
  { st with
    ttbr0 := 0#64
    irqMasked := true
    parkedUnrecoverable := true
    lastError := err }

def dispatchEarlyTrap (st : TrapDispatchState) (code : BitVec 32) (hwMode : Bool := true) :
    TrapDispatchState :=
  if code == 0#32 then st
  else if code == 1#32 then { st with lastError := .invalidFrameSp }
  else if code == 2#32 then { st with lastError := .perCoreArenaErr }
  else if code == 3#32 then
    if hwMode then parkEl1Unrecoverable st .storeHdrFailed
    else { st with lastError := .storeHdrFailed }
  else if code == 4#32 then
    if hwMode then parkEl1Unrecoverable st .storeFrameFailed
    else { st with lastError := .storeFrameFailed }
  else if code == 5#32 then
    if hwMode then parkEl1Unrecoverable st .noRunnableTasks
    else { st with lastError := .noRunnableTasks }
  else if code == 6#32 then
    if hwMode then parkEl1Unrecoverable st .rejectedForgedContext
    else { st with lastError := .rejectedForgedContext }
  else if code == 7#32 then
    if hwMode then parkEl1Unrecoverable st .el1FaultHalted
    else { st with lastError := .el1FaultHalted }
  else
    { st with lastError := .el1FaultHalted }

def sysSchedYieldNr64 : BitVec 64 := 0x104#64

def handleSchedYieldAtomic (st : TrapDispatchState) (nextIdx : Option Nat) : TrapDispatchState :=
  match nextIdx with
  | none => st
  | some idx =>
    if idx < st.schedTasksCount then { st with activeIdx := idx }
    else st

inductive CapKindMini where
  | frame
  | pageTable
  | endpoint
  | cnode
  | asid
deriving DecidableEq, Repr

def capAllowsEndpointIpc (kind : CapKindMini) (hasSendOrCallRight : Bool) : Bool :=
  match kind with
  | .endpoint => hasSendOrCallRight
  | _ => false

theorem mair_el1_value_matches_vmsa_indices :
    (mairEl1Value64 &&& 0xff#64) = 0xff#64 ∧
    ((mairEl1Value64 >>> 8) &&& 0xff#64) = 0x44#64 ∧
    ((mairEl1Value64 >>> 16) &&& 0xff#64) = 0x00#64 ∧
    mairIndexOf .normalWB = 0#64 ∧
    mairIndexOf .normalNC = 1#64 ∧
    mairIndexOf .deviceNGnRnE = 2#64 := by
  decide

theorem verifyEl0LeafPteVmsaStrict_rejects_res0_bits (desc : BitVec 64)
    (h : (desc &&& pteRes0Mask64) ≠ 0#64) :
    verifyEl0LeafPteVmsaStrict desc = false := by
  unfold verifyEl0LeafPteVmsaStrict
  split
  · rfl
  · simp [h]

theorem verifyEl0LeafPteVmsaStrict_rejects_contiguous (desc : BitVec 64)
    (h : (desc &&& pteContiguous64) ≠ 0#64) :
    verifyEl0LeafPteVmsaStrict desc = false := by
  unfold verifyEl0LeafPteVmsaStrict
  split
  · rfl
  · split
    · rfl
    · simp [h]

theorem verifyEl0LeafPteVmsaStrict_rejects_dbm (desc : BitVec 64)
    (h : (desc &&& pteDbm64) ≠ 0#64) :
    verifyEl0LeafPteVmsaStrict desc = false := by
  unfold verifyEl0LeafPteVmsaStrict
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp [h]

theorem verifyEl0LeafPteVmsaStrict_rejects_missing_sh_inner_on_normal (desc : BitVec 64)
    (hNotDev : ((desc >>> 2) &&& 7#64) ≠ 2#64)
    (hNoSh : (desc &&& pteShInner64) ≠ pteShInner64) :
    verifyEl0LeafPteVmsaStrict desc = false := by
  unfold verifyEl0LeafPteVmsaStrict
  have h1 : (((desc >>> 2) &&& 7#64) != 2#64) = true := bne_iff_ne.mpr hNotDev
  have h2 : ((desc &&& pteShInner64) != pteShInner64) = true := bne_iff_ne.mpr hNoSh
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp [h1, h2]

theorem verifyEl0LeafPteVmsaStrict_rejects_device_exec (desc : BitVec 64)
    (hDev : ((desc >>> 2) &&& 7#64) = 2#64)
    (hExec : (desc &&& pteUxn64) = 0#64) :
    verifyEl0LeafPteVmsaStrict desc = false := by
  unfold verifyEl0LeafPteVmsaStrict verifyEl0LeafPte
  dsimp only
  simp [hDev, hExec]

theorem dispatchEarlyTrap_3_to_7_parks_el1 (st : TrapDispatchState) (code : BitVec 32)
    (hcode : code = 3#32 ∨ code = 4#32 ∨ code = 5#32 ∨ code = 6#32 ∨ code = 7#32) :
    let st' := dispatchEarlyTrap st code true
    st'.parkedUnrecoverable = true ∧ st'.ttbr0 = 0#64 ∧ st'.irqMasked = true := by
  rcases hcode with rfl | rfl | rfl | rfl | rfl <;>
    simp [dispatchEarlyTrap, parkEl1Unrecoverable]

theorem dispatchEarlyTrap_1_and_2_do_not_park (st : TrapDispatchState) (code : BitVec 32)
    (hNotParked : st.parkedUnrecoverable = false)
    (hcode : code = 1#32 ∨ code = 2#32) :
    (dispatchEarlyTrap st code true).parkedUnrecoverable = false ∧
    (dispatchEarlyTrap st code true).ttbr0 = st.ttbr0 := by
  rcases hcode with rfl | rfl <;> simp [dispatchEarlyTrap, hNotParked]

theorem el1TrapDispatchStep_spx_sync_requires_iss_0x42 (f : El0TrapFrame)
    (curCtx : El0SchedCtx) (iss : BitVec 32)
    (hbad : (iss &&& 0xFFFF#32) ≠ 0x42#32) :
    (el1TrapDispatchStep f vecEl1SpxSync curCtx none false iss true).1 = .el1FaultHalted := by
  unfold el1TrapDispatchStep
  have hb : ((iss &&& 0xFFFF#32) == 0x42#32) = false := beq_eq_false_iff_ne.mpr hbad
  simp [vecEl1SpxSync, vecEl0A64Sync, vecEl0A64Irq, vecEl1SpxIrq, hb]

theorem el1TrapDispatchStep_irq_hw_err_halts (f : El0TrapFrame)
    (vecSlot : Nat) (curCtx : El0SchedCtx) (nextCtxOpt : Option El0SchedCtx) (timerIrq : Bool)
    (hIrq : vecSlot = vecEl0A64Irq ∨ vecSlot = vecEl1SpxIrq) :
    (el1TrapDispatchStep f vecSlot curCtx nextCtxOpt timerIrq 0x42#32 false).1 = .el1FaultHalted := by
  rcases hIrq with rfl | rfl <;>
    simp [el1TrapDispatchStep, vecEl0A64Sync, vecEl0A64Irq, vecEl1SpxIrq]

theorem stageEl0TrapReturn_rejects_zero_asid_gen_and_zeros_gprs
    (frameSp : Nat) (ctx : El0SchedCtx) (f : El0TrapFrame) :
    (stageEl0TrapReturn frameSp { ctx with asidGeneration := 0#64 } = none) ∧
    (stageEl0TrapReturn frameSp ctx = some f →
      f.gprsZeroed = true ∧ f.tpidrroEl0 = ctx.tpidrroEl0) := by
  constructor
  · unfold stageEl0TrapReturn schedIsValidEl0Ctx
    simp
  · intro h
    unfold stageEl0TrapReturn at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨rfl, rfl⟩

theorem capAllowsEndpointIpc_rejects_non_endpoint (kind : CapKindMini) (hasRight : Bool)
    (hNotEp : kind ≠ .endpoint) :
    capAllowsEndpointIpc kind hasRight = false := by
  cases kind <;> simp [capAllowsEndpointIpc] at *

theorem handleSchedYieldAtomic_rejects_oob_idx (st : TrapDispatchState) (idx : Nat)
    (hoob : idx ≥ st.schedTasksCount) :
    handleSchedYieldAtomic st (some idx) = st := by
  unfold handleSchedYieldAtomic
  have hnot : ¬(idx < st.schedTasksCount) := by omega
  simp [hnot]

def cpacrFpenMask64 : BitVec 64 := 3#64 <<< 20
def cpacrFpenEl0El1_64 : BitVec 64 := 3#64 <<< 20
def cpacrZenMask64 : BitVec 64 := 3#64 <<< 16
def fpcrAllowedMask64 : BitVec 64 := 0x07C89F00#64
def fpsrAllowedMask64 : BitVec 64 := 0x0800009F#64

def fpSimdQU64Count : Nat := 64
def fpSimdRegBytes : Nat := 528
def fpBankOffFpsr : Nat := 512
def fpBankOffFpcr : Nat := 520
def fpBankOffMigrated : Nat := 528
def fpBankOffGen : Nat := 536
def fpSimdSlotBytes : Nat := 544

theorem fpSimdBank_layout_bounds :
    fpSimdQU64Count * 8 = 512 ∧
    fpBankOffFpsr = 512 ∧
    fpBankOffFpcr = 520 ∧
    fpSimdRegBytes = 528 ∧
    fpBankOffMigrated = 528 ∧
    fpBankOffGen = 536 ∧
    fpSimdSlotBytes = 544 ∧
    fpSimdSlotBytes % 16 = 0 ∧
    32 * fpSimdSlotBytes = trapFpsimdMaxBytes := by
  decide

def isValidCpacrEl1Write (val : BitVec 64) : Bool :=
  let fpen := val &&& cpacrFpenMask64
  ((val &&& cpacrZenMask64) == 0#64) &&
  ((fpen == 0#64) || (fpen == cpacrFpenEl0El1_64))

def isCpacrFpEnabled (cpacr : BitVec 64) : Bool :=
  ((cpacr &&& cpacrFpenMask64) == cpacrFpenEl0El1_64) &&
  ((cpacr &&& cpacrZenMask64) == 0#64)

def msrCpacrEl1Checked (_cur val : BitVec 64) : Option (BitVec 64) :=
  if isValidCpacrEl1Write val then some val else none

def sanitizeFpcr (val : BitVec 64) : BitVec 64 :=
  val &&& fpcrAllowedMask64

def sanitizeFpsr (val : BitVec 64) : BitVec 64 :=
  val &&& fpsrAllowedMask64

def readFpcrChecked (cpacr fpcr : BitVec 64) : Option (BitVec 64) :=
  if isCpacrFpEnabled cpacr then some (sanitizeFpcr fpcr) else none

def writeFpcrChecked (cpacr val : BitVec 64) : Option (BitVec 64) :=
  if isCpacrFpEnabled cpacr then some (sanitizeFpcr val) else none

def readFpsrChecked (cpacr fpsr : BitVec 64) : Option (BitVec 64) :=
  if isCpacrFpEnabled cpacr then some (sanitizeFpsr fpsr) else none

def writeFpsrChecked (cpacr val : BitVec 64) : Option (BitVec 64) :=
  if isCpacrFpEnabled cpacr then some (sanitizeFpsr val) else none

theorem isValidCpacrEl1Write_enforces_zen_zero_and_fpen_0_or_3 (val : BitVec 64)
    (h : isValidCpacrEl1Write val = true) :
    (val &&& cpacrZenMask64) = 0#64 ∧
    ((val &&& cpacrFpenMask64) = 0#64 ∨ (val &&& cpacrFpenMask64) = cpacrFpenEl0El1_64) := by
  unfold isValidCpacrEl1Write at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem isValidCpacrEl1Write_rejects_fpen_01_10_and_zen_nonzero :
    isValidCpacrEl1Write (1#64 <<< 20) = false ∧
    isValidCpacrEl1Write (2#64 <<< 20) = false ∧
    isValidCpacrEl1Write (1#64 <<< 16) = false ∧
    isValidCpacrEl1Write (2#64 <<< 16) = false ∧
    isValidCpacrEl1Write (3#64 <<< 16) = false ∧
    isValidCpacrEl1Write ((3#64 <<< 20) ||| (3#64 <<< 16)) = false ∧
    isValidCpacrEl1Write 0#64 = true ∧
    isValidCpacrEl1Write cpacrFpenEl0El1_64 = true := by
  decide

theorem msrCpacrEl1Checked_rejects_el1_only_reserved_and_sve (cur : BitVec 64) :
    msrCpacrEl1Checked cur (1#64 <<< 20) = none ∧
    msrCpacrEl1Checked cur (2#64 <<< 20) = none ∧
    msrCpacrEl1Checked cur (1#64 <<< 16) = none ∧
    msrCpacrEl1Checked cur (3#64 <<< 16) = none := by
  simp [msrCpacrEl1Checked]
  decide

theorem isValidCpacrEl1Write_arm64_sve_always_traps (s : Arm64.ArchState) (val : BitVec 64)
    (hval : isValidCpacrEl1Write val = true)
    (hreg : Arm64.readSysReg s Arm64.SysRegId.CPACR_EL1 = val)
    (hel : s.pstate.el = .el0 ∨ s.pstate.el = .el1) :
    ∃ f, (f.ec = .ecSve ∨ f.ec = .ecFpSimd) ∧ Arm64.sveTrap? s = some f := by
  have hinv := isValidCpacrEl1Write_enforces_zen_zero_and_fpen_0_or_3 val hval
  have hzen0 : Arm64.cpacrZen s = 0#2 := by
    unfold Arm64.cpacrZen
    rw [hreg]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hc := congrArg (fun x => x.getLsbD (16 + i)) hinv.1
    have hmask : (cpacrZenMask64 : BitVec 64).getLsbD (16 + i) = true := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
    simp only [BitVec.getLsbD_and, hmask, Bool.and_true, BitVec.getLsbD_zero] at hc
    simp [hi, hc]
  rcases hinv.2 with hf0 | hf3
  · have hfpen0 : Arm64.cpacrFpen s = 0#2 := by
      unfold Arm64.cpacrFpen
      rw [hreg]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hc := congrArg (fun x => x.getLsbD (20 + i)) hf0
      have hmask : (cpacrFpenMask64 : BitVec 64).getLsbD (20 + i) = true := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
      simp only [BitVec.getLsbD_and, hmask, Bool.and_true, BitVec.getLsbD_zero] at hc
      simp [hi, hc]
    obtain ⟨f, hec, htr⟩ := Arm64.sveTrap_checks_fpen_before_zen s hfpen0 hzen0 hel
    exact ⟨f, Or.inr hec, htr⟩
  · have hfpen3 : Arm64.cpacrFpen s = 3#2 := by
      unfold Arm64.cpacrFpen
      rw [hreg]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hc := congrArg (fun x => x.getLsbD (20 + i)) hf3
      have hmask : (cpacrFpenMask64 : BitVec 64).getLsbD (20 + i) = true := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
      have hval3 : (cpacrFpenEl0El1_64 : BitVec 64).getLsbD (20 + i) = true := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
      simp only [BitVec.getLsbD_and, hmask, Bool.and_true, hval3] at hc
      have h3 : (3#2 : BitVec 2).getLsbD i = true := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
      simp [hi, hc, h3]
    obtain ⟨f, hec, htr⟩ := Arm64.zen_00_traps_sve s hfpen3 hzen0 hel
    exact ⟨f, Or.inl hec, htr⟩

theorem sanitizeFpcr_masks_res0 (val : BitVec 64) :
    (sanitizeFpcr val &&& (~~~fpcrAllowedMask64)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [sanitizeFpcr, hi]

theorem sanitizeFpsr_masks_res0 (val : BitVec 64) :
    (sanitizeFpsr val &&& (~~~fpsrAllowedMask64)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [sanitizeFpsr, hi]

theorem fpcr_fpsr_access_with_fpen_zero_denied (cpacr fpcr fpsr val : BitVec 64)
    (hdis : (cpacr &&& cpacrFpenMask64) = 0#64) :
    readFpcrChecked cpacr fpcr = none ∧
    writeFpcrChecked cpacr val = none ∧
    readFpsrChecked cpacr fpsr = none ∧
    writeFpsrChecked cpacr val = none := by
  have hne : isCpacrFpEnabled cpacr = false := by
    unfold isCpacrFpEnabled
    rw [hdis, show (0#64 == cpacrFpenEl0El1_64) = false by decide]
    rfl
  simp [readFpcrChecked, writeFpcrChecked, readFpsrChecked, writeFpsrChecked, hne]

theorem fpcr_fpsr_checked_when_enabled (cpacr fpcr fpsr val : BitVec 64)
    (hen : isCpacrFpEnabled cpacr = true) :
    readFpcrChecked cpacr fpcr = some (sanitizeFpcr fpcr) ∧
    writeFpcrChecked cpacr val = some (sanitizeFpcr val) ∧
    readFpsrChecked cpacr fpsr = some (sanitizeFpsr fpsr) ∧
    writeFpsrChecked cpacr val = some (sanitizeFpsr val) := by
  simp [readFpcrChecked, writeFpcrChecked, readFpsrChecked, writeFpsrChecked, hen]

def isValidFpAsimdIss (iss : BitVec 32) : Bool :=
  (iss == 0#32) || (iss == 0x01E00000#32)

structure FpSimdBankModel where
  ownerSlot : Nat
  domainId : Nat
  qRegsZeroed : Bool
  secretTag : Nat
  fpsr : BitVec 64
  fpcr : BitVec 64
  migrated : Nat
  generation : Nat
deriving DecidableEq, Repr

def emptyFpSimdBankModel (slot : Nat) : FpSimdBankModel :=
  { ownerSlot := slot
    domainId := 0
    qRegsZeroed := true
    secretTag := 0
    fpsr := 0#64
    fpcr := 0#64
    migrated := 1
    generation := 1 }

structure LazyFpTask where
  tid : Nat
  domainId : Nat
  asid : BitVec 16
  ttbr0Pa : BitVec 64
  elrEl1 : BitVec 64
  spsrEl1 : BitVec 64
  spEl0 : BitVec 64
  tpidrEl0 : BitVec 64
  runnable : Bool
  killed : Bool
  fpDirty : Bool
  asidGeneration : BitVec 64 := 1#64
  tpidrroEl0 : BitVec 64 := 0#64
deriving DecidableEq, Repr

def lazyFpTaskToEl0Ctx (t : LazyFpTask) : El0SchedCtx :=
  { tid := t.tid
    domainId := t.domainId
    asid := t.asid
    ttbr0Pa := t.ttbr0Pa
    elrEl1 := t.elrEl1
    spsrEl1 := t.spsrEl1
    spEl0 := t.spEl0
    tpidrEl0 := t.tpidrEl0
    runnable := t.runnable
    killed := t.killed
    asidGeneration := t.asidGeneration
    tpidrroEl0 := t.tpidrroEl0 }

structure LazyFpKernelState where
  activeIdx : Nat
  tasks : Nat → LazyFpTask
  banks : Nat → FpSimdBankModel
  fpOwnerValid : Bool
  fpOwnerSlot : Nat
  fpOwnerDomain : Nat
  cpacrEl1 : BitVec 64
  hwQRegsZeroed : Bool
  hwSecretTag : Nat
  hwFpsr : BitVec 64
  hwFpcr : BitVec 64
  lastFaultEc : Nat

def updateTaskFn (f : Nat → LazyFpTask) (k : Nat) (v : LazyFpTask) : Nat → LazyFpTask :=
  fun i => if i = k then v else f i

def updateBankFn (f : Nat → FpSimdBankModel) (k : Nat) (v : FpSimdBankModel) : Nat → FpSimdBankModel :=
  fun i => if i = k then v else f i

def scrubFpSimdBankModel (b : FpSimdBankModel) : FpSimdBankModel :=
  { b with
    qRegsZeroed := true
    secretTag := 0
    fpsr := 0#64
    fpcr := 0#64
    migrated := 1
    generation := b.generation + 1 }

def releaseFlushBank (st : LazyFpKernelState) (slot : Nat) : LazyFpKernelState :=
  let b := st.banks slot
  let b' := { b with
    qRegsZeroed := st.hwQRegsZeroed
    secretTag := st.hwSecretTag
    fpsr := sanitizeFpsr st.hwFpsr
    fpcr := sanitizeFpcr st.hwFpcr
    migrated := 1
    generation := b.generation + 1 }
  { st with
    banks := updateBankFn st.banks slot b'
    cpacrEl1 := 0#64 }

def claimRestoreBank (st : LazyFpKernelState) (slot : Nat) : Option LazyFpKernelState :=
  let b := st.banks slot
  if b.migrated != 1 then none
  else
    let b' := { b with migrated := 0 }
    some { st with
      banks := updateBankFn st.banks slot b'
      cpacrEl1 := cpacrFpenEl0El1_64
      hwQRegsZeroed := b.qRegsZeroed
      hwSecretTag := b.secretTag
      hwFpsr := sanitizeFpsr b.fpsr
      hwFpcr := sanitizeFpcr b.fpcr }

def lazyFpKillDomain (st : LazyFpKernelState) (dom : Nat) (slotCount : Nat) : LazyFpKernelState :=
  if dom = 0 then st
  else
    let ownerKilled := st.fpOwnerValid && st.fpOwnerDomain == dom
    let tasks' : Nat → LazyFpTask := fun i =>
      let t := st.tasks i
      if i < slotCount && t.domainId == dom then
        { t with
          killed := true
          runnable := false
          fpDirty := false
          elrEl1 := 0#64
          spsrEl1 := 0#64
          spEl0 := 0#64
          tpidrEl0 := 0#64
          tpidrroEl0 := 0#64
          ttbr0Pa := 0#64 }
      else t
    let banks' : Nat → FpSimdBankModel := fun i =>
      let t := st.tasks i
      if i < slotCount && t.domainId == dom then scrubFpSimdBankModel (st.banks i)
      else st.banks i
    if ownerKilled then
      { st with
        tasks := tasks'
        banks := banks'
        fpOwnerValid := false
        fpOwnerSlot := 0
        fpOwnerDomain := 0
        cpacrEl1 := 0#64
        hwQRegsZeroed := true
        hwSecretTag := 0
        hwFpsr := 0#64
        hwFpcr := 0#64 }
    else
      { st with
        tasks := tasks'
        banks := banks' }

def lazyFpHandleAsimdTrap (st : LazyFpKernelState) (f : El0TrapFrame)
    (slotCount : Nat) : El0TrapOutcome × El0TrapFrame × LazyFpKernelState :=
  let cur := st.activeIdx
  let curTask := st.tasks cur
  let ec := (BitVec.extractLsb' 26 6 f.esrEl1).toNat
  let iss := BitVec.extractLsb' 0 25 f.esrEl1
  if ec == ecSve then
    let stKilled := lazyFpKillDomain { st with lastFaultEc := ecSve } curTask.domainId slotCount
    (.noRunnableTasks, scrubTrapFrame f, stKilled)
  else if ec != ecFpAsimd then
    (.el1FaultHalted, f, { st with lastFaultEc := ec })
  else if !(cur < slotCount) then
    (.rejectedForgedContext, scrubTrapFrame f, { st with lastFaultEc := ecFpAsimd })
  else if !sanitizeEl0FrameAndCtx f (lazyFpTaskToEl0Ctx curTask) then
    let stKilled := lazyFpKillDomain { st with lastFaultEc := ecFpAsimd } curTask.domainId slotCount
    (.rejectedForgedContext, scrubTrapFrame f, stKilled)
  else if !isValidFpAsimdIss (BitVec.zeroExtend 32 iss) then
    let stKilled := lazyFpKillDomain { st with lastFaultEc := ecFpAsimd } curTask.domainId slotCount
    (.rejectedForgedContext, scrubTrapFrame f, stKilled)
  else
    let alreadyOwner := st.fpOwnerValid && st.fpOwnerSlot == cur && st.fpOwnerDomain == curTask.domainId
    let stAfterEvict :=
      if st.fpOwnerValid && st.fpOwnerSlot != cur then
        let prev := st.fpOwnerSlot
        let stFlushed := releaseFlushBank st prev
        let prevTask := stFlushed.tasks prev
        { stFlushed with
          tasks := updateTaskFn stFlushed.tasks prev { prevTask with fpDirty := false }
          fpOwnerValid := false
          fpOwnerSlot := 0
          fpOwnerDomain := 0 }
      else st
    let stAfterClaimOpt :=
      if alreadyOwner then some { stAfterEvict with cpacrEl1 := cpacrFpenEl0El1_64 }
      else claimRestoreBank stAfterEvict cur
    match stAfterClaimOpt with
    | none =>
      let stKilled := lazyFpKillDomain { st with lastFaultEc := ecFpAsimd } curTask.domainId slotCount
      (.rejectedForgedContext, scrubTrapFrame f, stKilled)
    | some stClaimed =>
      let curTask' := { (stClaimed.tasks cur) with fpDirty := true }
      let stFinal := { stClaimed with
        tasks := updateTaskFn stClaimed.tasks cur curTask'
        fpOwnerValid := true
        fpOwnerSlot := cur
        fpOwnerDomain := curTask.domainId
        cpacrEl1 := cpacrFpenEl0El1_64 }
      (.returnSameTask, f, stFinal)

def lazyFpSwitchTask (st : LazyFpKernelState) (f : El0TrapFrame)
    (toIdx : Nat) (slotCount : Nat) : Option (El0TrapFrame × LazyFpKernelState) :=
  if !(toIdx < slotCount) then none
  else
    let nextTask := st.tasks toIdx
    if !schedIsValidEl0Ctx (lazyFpTaskToEl0Ctx nextTask) then none
    else
      match loadCtxIntoFrame f (lazyFpTaskToEl0Ctx nextTask) with
      | none => none
      | some f' =>
        let fromTask := st.tasks st.activeIdx
        let fromDomain := fromTask.domainId
        let crossDomain := (fromDomain != 0 && fromDomain != nextTask.domainId) ||
                           (st.fpOwnerValid && st.fpOwnerDomain != nextTask.domainId)
        if crossDomain then
          let stFlushed :=
            if st.fpOwnerValid then
              let ownerSlot := st.fpOwnerSlot
              let s1 := releaseFlushBank st ownerSlot
              let ownerTask := s1.tasks ownerSlot
              { s1 with tasks := updateTaskFn s1.tasks ownerSlot { ownerTask with fpDirty := false } }
            else st
          let stZeroed := { stFlushed with
            activeIdx := toIdx
            fpOwnerValid := false
            fpOwnerSlot := 0
            fpOwnerDomain := 0
            cpacrEl1 := 0#64
            hwQRegsZeroed := true
            hwSecretTag := 0
            hwFpsr := 0#64
            hwFpcr := 0#64 }
          some (f', stZeroed)
        else
          let nextCpacr :=
            if st.fpOwnerValid && st.fpOwnerSlot == toIdx && st.fpOwnerDomain == nextTask.domainId then
              cpacrFpenEl0El1_64
            else
              0#64
          some (f', { st with activeIdx := toIdx, cpacrEl1 := nextCpacr })

def LazyFpStateInv (st : LazyFpKernelState) (slotCount : Nat) : Prop :=
  isValidCpacrEl1Write st.cpacrEl1 = true ∧
  (isCpacrFpEnabled st.cpacrEl1 = true →
    st.fpOwnerValid = true ∧ st.fpOwnerDomain = (st.tasks st.activeIdx).domainId) ∧
  (st.fpOwnerValid = false →
    st.cpacrEl1 = 0#64 ∧
    st.hwQRegsZeroed = true ∧
    st.hwSecretTag = 0 ∧
    st.hwFpsr = 0#64 ∧
    st.hwFpcr = 0#64) ∧
  (st.fpOwnerValid = true →
    st.fpOwnerSlot < slotCount ∧
    (st.tasks st.fpOwnerSlot).domainId = st.fpOwnerDomain ∧
    (st.banks st.fpOwnerSlot).migrated = 0) ∧
  (∀ i, i < slotCount →
    (st.fpOwnerValid = false ∨ i ≠ st.fpOwnerSlot) →
    (st.banks i).migrated = 1) ∧
  (∀ i, i < slotCount →
    (st.tasks i).killed = true →
    (st.tasks i).fpDirty = false ∧
    (st.banks i).qRegsZeroed = true ∧
    (st.banks i).secretTag = 0 ∧
    (st.banks i).fpsr = 0#64 ∧
    (st.banks i).fpcr = 0#64 ∧
    (st.banks i).migrated = 1)

theorem ecFpAsimd_preserves_exact_elr_and_enables_fpen
    (st : LazyFpKernelState) (f f' : El0TrapFrame) (st' : LazyFpKernelState)
    (slotCount : Nat) (out : El0TrapOutcome)
    (hstep : lazyFpHandleAsimdTrap st f slotCount = (out, f', st'))
    (hout : out = .returnSameTask) :
    f'.elrEl1 = f.elrEl1 ∧
    f'.spsrEl1 = f.spsrEl1 ∧
    f'.spEl0 = f.spEl0 ∧
    st'.cpacrEl1 = cpacrFpenEl0El1_64 ∧
    isCpacrFpEnabled st'.cpacrEl1 = true ∧
    isValidCpacrEl1Write st'.cpacrEl1 = true ∧
    st'.fpOwnerValid = true ∧
    st'.fpOwnerSlot = st.activeIdx ∧
    st'.fpOwnerDomain = (st.tasks st.activeIdx).domainId ∧
    (st'.tasks st.activeIdx).fpDirty = true := by
  unfold lazyFpHandleAsimdTrap at hstep
  dsimp only at hstep
  split at hstep
  · rcases hstep with ⟨rfl, rfl, rfl⟩; cases hout
  · split at hstep
    · rcases hstep with ⟨rfl, rfl, rfl⟩; cases hout
    · split at hstep
      · rcases hstep with ⟨rfl, rfl, rfl⟩; cases hout
      · split at hstep
        · rcases hstep with ⟨rfl, rfl, rfl⟩; cases hout
        · split at hstep
          · rcases hstep with ⟨rfl, rfl, rfl⟩; cases hout
          · split at hstep
            · rcases hstep with ⟨rfl, rfl, rfl⟩; cases hout
            · rcases hstep with ⟨_, rfl, rfl⟩
              refine ⟨rfl, rfl, rfl, rfl, by simp [isCpacrFpEnabled]; decide,
                by simp [isValidCpacrEl1Write]; decide, rfl, rfl, rfl, ?_⟩
              simp [updateTaskFn]

theorem ecSve_0x19_kills_domain_and_scrubs_fp
    (st : LazyFpKernelState) (f : El0TrapFrame) (slotCount : Nat)
    (hinv : LazyFpStateInv st slotCount)
    (hownDom : st.fpOwnerValid = false ∨ st.fpOwnerDomain = (st.tasks st.activeIdx).domainId)
    (hsve : (BitVec.extractLsb' 26 6 f.esrEl1).toNat = ecSve)
    (hdom : (st.tasks st.activeIdx).domainId ≠ 0)
    (hcur : st.activeIdx < slotCount) :
    let (out, f', st') := lazyFpHandleAsimdTrap st f slotCount
    out = .noRunnableTasks ∧
    f' = scrubTrapFrame f ∧
    st'.fpOwnerValid = false ∧
    st'.cpacrEl1 = 0#64 ∧
    st'.hwQRegsZeroed = true ∧
    st'.hwSecretTag = 0 ∧
    (st'.tasks st.activeIdx).killed = true ∧
    (st'.tasks st.activeIdx).fpDirty = false ∧
    (st'.banks st.activeIdx).qRegsZeroed = true ∧
    (st'.banks st.activeIdx).secretTag = 0 ∧
    (st'.banks st.activeIdx).migrated = 1 := by
  have hec : ((BitVec.extractLsb' 26 6 f.esrEl1).toNat == ecSve) = true := beq_iff_eq.mpr hsve
  unfold lazyFpHandleAsimdTrap
  dsimp only
  rw [hec]
  simp only [↓reduceIte, lazyFpKillDomain, hdom]
  rcases hownDom with hf | hsame
  · obtain ⟨hcp, hq, hsec, _, _⟩ := hinv.2.2.1 hf
    simp [hf, hcp, hq, hsec, hcur, scrubFpSimdBankModel]
  · cases hv : st.fpOwnerValid
    · obtain ⟨hcp, hq, hsec, _, _⟩ := hinv.2.2.1 hv
      simp [hcp, hq, hsec, hcur, scrubFpSimdBankModel]
    · simp [hsame, hcur, scrubFpSimdBankModel]

theorem unmigrated_bank_claim_rejected_and_kills_domain
    (st : LazyFpKernelState) (f : El0TrapFrame) (slotCount : Nat)
    (hcur : st.activeIdx < slotCount)
    (hec : (BitVec.extractLsb' 26 6 f.esrEl1).toNat = ecFpAsimd)
    (hsan : sanitizeEl0FrameAndCtx f (lazyFpTaskToEl0Ctx (st.tasks st.activeIdx)) = true)
    (hiss : isValidFpAsimdIss (BitVec.zeroExtend 32 (BitVec.extractLsb' 0 25 f.esrEl1)) = true)
    (hnotSame : !(st.fpOwnerValid && st.fpOwnerSlot == st.activeIdx &&
                  st.fpOwnerDomain == (st.tasks st.activeIdx).domainId) = true)
    (hunmig : (st.banks st.activeIdx).migrated ≠ 1)
    (hother : ∀ i, i ≠ st.activeIdx → (st.banks st.activeIdx).migrated ≠ 1) :
    let (out, f', st') := lazyFpHandleAsimdTrap st f slotCount
    out = .rejectedForgedContext ∧
    f' = scrubTrapFrame f ∧
    (st'.tasks st.activeIdx).killed = true ∧
    (st'.tasks st.activeIdx).fpDirty = false ∧
    (st'.banks st.activeIdx).qRegsZeroed = true ∧
    (st'.banks st.activeIdx).secretTag = 0 ∧
    (st'.banks st.activeIdx).migrated = 1 := by
  have _ := hother
  have hdom : (st.tasks st.activeIdx).domainId ≠ 0 := by
    unfold sanitizeEl0FrameAndCtx lazyFpTaskToEl0Ctx at hsan
    simp only [Bool.and_eq_true, bne_iff_ne] at hsan
    exact hsan.1.1.1.1.1.2
  have hne_sve : (ecFpAsimd == ecSve) = false := by decide
  have hec_eq : (BitVec.extractLsb' 26 6 f.esrEl1).toNat == ecFpAsimd := beq_iff_eq.mpr hec
  have halr : (st.fpOwnerValid && st.fpOwnerSlot == st.activeIdx &&
      st.fpOwnerDomain == (st.tasks st.activeIdx).domainId) = false := by
    cases h : (st.fpOwnerValid && st.fpOwnerSlot == st.activeIdx &&
      st.fpOwnerDomain == (st.tasks st.activeIdx).domainId) <;> simp_all
  have hclaim_none : ∀ s1 : LazyFpKernelState,
      (s1.banks st.activeIdx).migrated = (st.banks st.activeIdx).migrated →
      claimRestoreBank s1 st.activeIdx = none := by
    intro s1 hm
    unfold claimRestoreBank
    have hbne : ((s1.banks st.activeIdx).migrated != 1) = true := bne_iff_ne.mpr (by rw [hm]; exact hunmig)
    simp [hbne]
  have hevict_eq : (if st.fpOwnerValid && st.fpOwnerSlot != st.activeIdx then
      let prev := st.fpOwnerSlot
      let stFlushed := releaseFlushBank st prev
      let prevTask := stFlushed.tasks prev
      { stFlushed with
        tasks := updateTaskFn stFlushed.tasks prev { prevTask with fpDirty := false }
        fpOwnerValid := false
        fpOwnerSlot := 0
        fpOwnerDomain := 0 }
    else st).banks st.activeIdx = st.banks st.activeIdx := by
    split
    · rename_i hdiff
      simp only [Bool.and_eq_true, bne_iff_ne] at hdiff
      simp [releaseFlushBank, updateBankFn, Ne.symm hdiff.2]
    · rfl
  have hclaim_eq : (if (st.fpOwnerValid && st.fpOwnerSlot == st.activeIdx &&
      st.fpOwnerDomain == (st.tasks st.activeIdx).domainId) = true then
      some { (if st.fpOwnerValid && st.fpOwnerSlot != st.activeIdx then
        let prev := st.fpOwnerSlot
        let stFlushed := releaseFlushBank st prev
        let prevTask := stFlushed.tasks prev
        { stFlushed with
          tasks := updateTaskFn stFlushed.tasks prev { prevTask with fpDirty := false }
          fpOwnerValid := false
          fpOwnerSlot := 0
          fpOwnerDomain := 0 }
      else st) with cpacrEl1 := cpacrFpenEl0El1_64 }
    else claimRestoreBank (if st.fpOwnerValid && st.fpOwnerSlot != st.activeIdx then
      let prev := st.fpOwnerSlot
      let stFlushed := releaseFlushBank st prev
      let prevTask := stFlushed.tasks prev
      { stFlushed with
        tasks := updateTaskFn stFlushed.tasks prev { prevTask with fpDirty := false }
        fpOwnerValid := false
        fpOwnerSlot := 0
        fpOwnerDomain := 0 }
    else st) st.activeIdx) = none := by
    rw [halr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hclaim_none _ (congrArg FpSimdBankModel.migrated hevict_eq)
  unfold lazyFpHandleAsimdTrap
  dsimp only
  simp only [hec, hne_sve, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    hcur, hsan, hiss, hclaim_eq]
  simp only [lazyFpKillDomain, hdom, ↓reduceIte]
  cases (st.fpOwnerValid && st.fpOwnerDomain == (st.tasks st.activeIdx).domainId) <;>
    simp [hcur, scrubFpSimdBankModel]

theorem forged_el0_frame_on_fp_asimd_rejected
    (st : LazyFpKernelState) (f : El0TrapFrame) (slotCount : Nat)
    (hcur : st.activeIdx < slotCount)
    (hec : (BitVec.extractLsb' 26 6 f.esrEl1).toNat = ecFpAsimd)
    (hbad : isValidEl0Spsr f.spsrEl1 = false ∨ isValidEl0Elr f.elrEl1 = false ∨ isValidEl0Sp f.spEl0 = false) :
    let (out, f', st') := lazyFpHandleAsimdTrap st f slotCount
    out = .rejectedForgedContext ∧
    f' = scrubTrapFrame f ∧
    ((st.tasks st.activeIdx).domainId ≠ 0 →
      (st'.tasks st.activeIdx).killed = true ∧
      (st'.tasks st.activeIdx).fpDirty = false ∧
      (st'.banks st.activeIdx).qRegsZeroed = true ∧
      (st'.banks st.activeIdx).migrated = 1) := by
  have hsan : sanitizeEl0FrameAndCtx f (lazyFpTaskToEl0Ctx (st.tasks st.activeIdx)) = false := by
    unfold sanitizeEl0FrameAndCtx
    rcases hbad with hb | hb | hb <;> simp [hb]
  have hne_sve : (ecFpAsimd == ecSve) = false := by decide
  unfold lazyFpHandleAsimdTrap
  dsimp only
  simp only [hec, hne_sve, Bool.false_eq_true, ↓reduceIte, hcur, hsan]
  refine ⟨rfl, rfl, ?_⟩
  intro hdom
  simp only [lazyFpKillDomain, hdom, ↓reduceIte]
  cases (st.fpOwnerValid && st.fpOwnerDomain == (st.tasks st.activeIdx).domainId) <;>
    simp [hcur, scrubFpSimdBankModel]

theorem invalid_iss_on_fp_asimd_rejected
    (st : LazyFpKernelState) (f : El0TrapFrame) (slotCount : Nat)
    (hcur : st.activeIdx < slotCount)
    (hec : (BitVec.extractLsb' 26 6 f.esrEl1).toNat = ecFpAsimd)
    (hsan : sanitizeEl0FrameAndCtx f (lazyFpTaskToEl0Ctx (st.tasks st.activeIdx)) = true)
    (hbadIss : isValidFpAsimdIss (BitVec.zeroExtend 32 (BitVec.extractLsb' 0 25 f.esrEl1)) = false) :
    let (out, f', st') := lazyFpHandleAsimdTrap st f slotCount
    out = .rejectedForgedContext ∧
    f' = scrubTrapFrame f ∧
    (st'.tasks st.activeIdx).killed = true ∧
    (st'.tasks st.activeIdx).fpDirty = false ∧
    (st'.banks st.activeIdx).qRegsZeroed = true ∧
    (st'.banks st.activeIdx).migrated = 1 := by
  have hdom : (st.tasks st.activeIdx).domainId ≠ 0 := by
    unfold sanitizeEl0FrameAndCtx lazyFpTaskToEl0Ctx at hsan
    simp only [Bool.and_eq_true, bne_iff_ne] at hsan
    exact hsan.1.1.1.1.1.2
  have hne_sve : (ecFpAsimd == ecSve) = false := by decide
  unfold lazyFpHandleAsimdTrap
  dsimp only
  simp only [hec, hne_sve, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    hcur, hsan, hbadIss]
  simp only [lazyFpKillDomain, hdom, ↓reduceIte]
  cases (st.fpOwnerValid && st.fpOwnerDomain == (st.tasks st.activeIdx).domainId) <;>
    simp [hcur, scrubFpSimdBankModel]

theorem lazyFpSwitchTask_cross_domain_flushes_and_zeros_hw
    (st : LazyFpKernelState) (f f' : El0TrapFrame) (st' : LazyFpKernelState)
    (toIdx slotCount : Nat)
    (hsw : lazyFpSwitchTask st f toIdx slotCount = some (f', st'))
    (hcross : (((st.tasks st.activeIdx).domainId != 0 &&
                (st.tasks st.activeIdx).domainId != (st.tasks toIdx).domainId) ||
               (st.fpOwnerValid && st.fpOwnerDomain != (st.tasks toIdx).domainId)) = true) :
    st'.activeIdx = toIdx ∧
    st'.fpOwnerValid = false ∧
    st'.cpacrEl1 = 0#64 ∧
    isCpacrFpEnabled st'.cpacrEl1 = false ∧
    st'.hwQRegsZeroed = true ∧
    st'.hwSecretTag = 0 ∧
    st'.hwFpsr = 0#64 ∧
    st'.hwFpcr = 0#64 ∧
    (st.fpOwnerValid = true →
      (st'.banks st.fpOwnerSlot).migrated = 1 ∧
      (st'.banks st.fpOwnerSlot).secretTag = st.hwSecretTag ∧
      (st'.banks st.fpOwnerSlot).qRegsZeroed = st.hwQRegsZeroed ∧
      (st'.tasks st.fpOwnerSlot).fpDirty = false) := by
  unfold lazyFpSwitchTask at hsw
  dsimp only at hsw
  split at hsw
  · cases hsw
  · split at hsw
    · cases hsw
    · cases hl : loadCtxIntoFrame f (lazyFpTaskToEl0Ctx (st.tasks toIdx)) with
      | none => simp [hl] at hsw
      | some fLoaded =>
        simp only [hl, Option.some.injEq, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        refine ⟨rfl, rfl, rfl, by simp [isCpacrFpEnabled]; decide, rfl, rfl, rfl, rfl, ?_⟩
        intro hown
        simp [hown, releaseFlushBank, updateBankFn, updateTaskFn]

theorem lazyFpSwitchTask_intra_domain_preserves_owner_and_gates_cpacr
    (st : LazyFpKernelState) (f f' : El0TrapFrame) (st' : LazyFpKernelState)
    (toIdx slotCount : Nat)
    (hsw : lazyFpSwitchTask st f toIdx slotCount = some (f', st'))
    (hsameDom : (((st.tasks st.activeIdx).domainId != 0 &&
                  (st.tasks st.activeIdx).domainId != (st.tasks toIdx).domainId) ||
                 (st.fpOwnerValid && st.fpOwnerDomain != (st.tasks toIdx).domainId)) = false) :
    st'.activeIdx = toIdx ∧
    st'.fpOwnerValid = st.fpOwnerValid ∧
    st'.fpOwnerSlot = st.fpOwnerSlot ∧
    st'.fpOwnerDomain = st.fpOwnerDomain ∧
    st'.banks = st.banks ∧
    (toIdx ≠ st.fpOwnerSlot → st'.cpacrEl1 = 0#64 ∧ isCpacrFpEnabled st'.cpacrEl1 = false) ∧
    (st.fpOwnerValid = true → toIdx = st.fpOwnerSlot → st.fpOwnerDomain = (st.tasks toIdx).domainId →
      st'.cpacrEl1 = cpacrFpenEl0El1_64 ∧ isCpacrFpEnabled st'.cpacrEl1 = true) := by
  unfold lazyFpSwitchTask at hsw
  dsimp only at hsw
  split at hsw
  · cases hsw
  · split at hsw
    · cases hsw
    · cases hl : loadCtxIntoFrame f (lazyFpTaskToEl0Ctx (st.tasks toIdx)) with
      | none => simp [hl] at hsw
      | some fLoaded =>
        simp only [hl, hsameDom, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · intro hne
          have hb : (st.fpOwnerSlot == toIdx) = false := beq_eq_false_iff_ne.mpr hne.symm
          simp [hb]
          decide
        · intro hv heq hdom
          subst heq
          simp [hv, hdom]
          decide

theorem lazyFp_cross_domain_noninterference
    (stA stA' : LazyFpKernelState) (fA fB : El0TrapFrame)
    (toIdxB slotCount : Nat)
    (domA domB secretA : Nat)
    (hdomNe : domA ≠ domB) (_hdomANz : domA ≠ 0) (hdomBNz : domB ≠ 0)
    (hownA : stA.fpOwnerValid = true ∧ stA.fpOwnerDomain = domA ∧
             (stA.tasks stA.activeIdx).domainId = domA ∧ stA.hwSecretTag = secretA)
    (hnextB : toIdxB < slotCount ∧ (stA.tasks toIdxB).domainId = domB ∧
              stA.fpOwnerSlot ≠ toIdxB ∧ (stA.banks toIdxB).qRegsZeroed = true ∧
              (stA.banks toIdxB).secretTag = 0 ∧ (stA.banks toIdxB).migrated = 1)
    (hsw : lazyFpSwitchTask stA fA toIdxB slotCount = some (fB, stA')) :
    stA'.fpOwnerValid = false ∧
    stA'.cpacrEl1 = 0#64 ∧
    stA'.hwQRegsZeroed = true ∧
    stA'.hwSecretTag = 0 ∧
    stA'.hwFpsr = 0#64 ∧
    stA'.hwFpcr = 0#64 ∧
    (stA'.banks toIdxB).qRegsZeroed = true ∧
    (stA'.banks toIdxB).secretTag = 0 ∧
    (stA'.banks stA.fpOwnerSlot).migrated = 1 ∧
    (stA'.banks stA.fpOwnerSlot).secretTag = secretA := by
  have _ := hdomBNz
  have hcross : (((stA.tasks stA.activeIdx).domainId != 0 &&
                  (stA.tasks stA.activeIdx).domainId != (stA.tasks toIdxB).domainId) ||
                 (stA.fpOwnerValid && stA.fpOwnerDomain != (stA.tasks toIdxB).domainId)) = true := by
    simp [hownA.1, hownA.2.1, hnextB.2.1, hdomNe]
  have hres := lazyFpSwitchTask_cross_domain_flushes_and_zeros_hw stA fA fB stA' toIdxB slotCount hsw hcross
  have hfl := hres.2.2.2.2.2.2.2.2 hownA.1
  unfold lazyFpSwitchTask at hsw
  dsimp only at hsw
  split at hsw
  · cases hsw
  · split at hsw
    · cases hsw
    · cases hl : loadCtxIntoFrame fA (lazyFpTaskToEl0Ctx (stA.tasks toIdxB)) with
      | none => simp [hl] at hsw
      | some fLoaded =>
        simp only [hl] at hsw
        split at hsw
        · simp only [Option.some.injEq, Prod.mk.injEq] at hsw
          rcases hsw with ⟨rfl, rfl⟩
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hfl.1, ?_⟩
          · simp [hownA.1, releaseFlushBank, updateBankFn, Ne.symm hnextB.2.2.1, hnextB.2.2.2.1]
          · simp [hownA.1, releaseFlushBank, updateBankFn, Ne.symm hnextB.2.2.1, hnextB.2.2.2.2.1]
          · rw [← hownA.2.2.2]; exact hfl.2.1
        · rename_i hnc
          exact absurd hownA.1 hnc

theorem lazyFpKillDomain_scrubs_all_domain_banks_and_zeros_hw
    (st : LazyFpKernelState) (dom slotCount : Nat)
    (hdom : dom ≠ 0) :
    let st' := lazyFpKillDomain st dom slotCount
    (∀ i, i < slotCount → (st.tasks i).domainId = dom →
      (st'.tasks i).killed = true ∧
      (st'.tasks i).runnable = false ∧
      (st'.tasks i).fpDirty = false ∧
      (st'.banks i).qRegsZeroed = true ∧
      (st'.banks i).secretTag = 0 ∧
      (st'.banks i).fpsr = 0#64 ∧
      (st'.banks i).fpcr = 0#64 ∧
      (st'.banks i).migrated = 1) ∧
    (st.fpOwnerValid = true → st.fpOwnerDomain = dom →
      st'.fpOwnerValid = false ∧
      st'.cpacrEl1 = 0#64 ∧
      st'.hwQRegsZeroed = true ∧
      st'.hwSecretTag = 0 ∧
      st'.hwFpsr = 0#64 ∧
      st'.hwFpcr = 0#64) := by
  dsimp only
  constructor
  · intro i hi htd
    unfold lazyFpKillDomain
    simp only [hdom, ↓reduceIte]
    split <;> simp [hi, htd, scrubFpSimdBankModel]
  · intro hv hd
    unfold lazyFpKillDomain
    simp [hdom, hv, hd]

structure SmpBankMigrateState where
  fpBankVal : Nat
  migrated : Nat
  p0CpacrFpen : Nat
  p1CpacrFpen : Nat
  p0DmbIshstDone : Bool
  p0Released : Bool
  p1ObservedMigrated : Option Nat
  p1DmbIshldDone : Bool
  p1CasWon : Bool
  p1ObservedBank : Option Nat
deriving DecidableEq, Repr

def smpInitMigrateState : SmpBankMigrateState :=
  { fpBankVal := 0
    migrated := 0
    p0CpacrFpen := 3
    p1CpacrFpen := 0
    p0DmbIshstDone := false
    p0Released := false
    p1ObservedMigrated := none
    p1DmbIshldDone := false
    p1CasWon := false
    p1ObservedBank := none }

def smpP0FlushWriteBank (s : SmpBankMigrateState) (val : Nat) : SmpBankMigrateState :=
  if s.p0CpacrFpen == 3 && !s.p0Released then
    { s with fpBankVal := val }
  else s

def smpP0DmbIshstAndDisableCpacr (s : SmpBankMigrateState) : SmpBankMigrateState :=
  if s.p0CpacrFpen == 3 && !s.p0Released then
    { s with p0DmbIshstDone := true, p0CpacrFpen := 0 }
  else s

def smpP0StlrMigrated (s : SmpBankMigrateState) : Option SmpBankMigrateState :=
  if s.p0DmbIshstDone && s.p0CpacrFpen == 0 && !s.p0Released then
    some { s with migrated := 1, p0Released := true }
  else none

def smpP1LdarMigrated (s : SmpBankMigrateState) : SmpBankMigrateState :=
  { s with p1ObservedMigrated := some s.migrated }

def smpP1DmbIshldAndCas (s : SmpBankMigrateState) : Bool × SmpBankMigrateState :=
  if s.p1ObservedMigrated == some 1 && s.migrated == 1 then
    (true, { s with migrated := 0, p1DmbIshldDone := true, p1CasWon := true })
  else
    (false, { s with p1DmbIshldDone := true, p1CasWon := false })

def smpP1EnableCpacrAndLoadBank (s : SmpBankMigrateState) : Option SmpBankMigrateState :=
  if s.p1CasWon && s.p1DmbIshldDone then
    some { s with p1CpacrFpen := 3, p1ObservedBank := some s.fpBankVal }
  else none

def smpCasClaimExclusive (migratedBefore : Nat) (core1Attempts core2Attempts : Bool) :
    Nat × Bool × Bool :=
  if core1Attempts && migratedBefore == 1 then
    (0, true, false)
  else if core2Attempts && migratedBefore == 1 then
    (0, false, true)
  else
    (migratedBefore, false, false)

theorem smp_cas_exclusive_ownership (migratedBefore : Nat) (c1 c2 : Bool) :
    let (migratedAfter, won1, won2) := smpCasClaimExclusive migratedBefore c1 c2
    ¬ (won1 = true ∧ won2 = true) ∧
    ((won1 = true ∨ won2 = true) → migratedBefore = 1 ∧ migratedAfter = 0) ∧
    (migratedBefore ≠ 1 → won1 = false ∧ won2 = false ∧ migratedAfter = migratedBefore) := by
  unfold smpCasClaimExclusive
  cases c1 <;> cases c2 <;> by_cases hm : migratedBefore = 1 <;> simp [hm]

theorem smp_release_requires_dmb_and_fpen_zero (s s' : SmpBankMigrateState)
    (h : smpP0StlrMigrated s = some s') :
    s.p0DmbIshstDone = true ∧
    s.p0CpacrFpen = 0 ∧
    s'.migrated = 1 ∧
    s'.p0Released = true ∧
    s'.p0CpacrFpen = 0 := by
  unfold smpP0StlrMigrated at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    cases h
    exact ⟨hc.1.1, hc.1.2, rfl, rfl, hc.1.2⟩
  · cases h

theorem litmus_12_lazy_fp_cross_core_migrate_forbidden (val : Nat) (hval : val = 1) :
    let s1 := smpP0FlushWriteBank smpInitMigrateState val
    let s2 := smpP0DmbIshstAndDisableCpacr s1
    match smpP0StlrMigrated s2 with
    | none => False
    | some s3 =>
      let s4 := smpP1LdarMigrated s3
      let (won, s5) := smpP1DmbIshldAndCas s4
      match smpP1EnableCpacrAndLoadBank s5 with
      | none => False
      | some s6 =>
        won = true ∧
        s6.p1ObservedMigrated = some 1 ∧
        s6.p1ObservedBank = some 1 ∧
        ¬ (s6.p1ObservedMigrated = some 1 ∧ s6.p1ObservedBank = some 0) ∧
        ¬ (s6.p0CpacrFpen = 3 ∧ s6.p1CpacrFpen = 3) := by
  subst hval
  simp [smpInitMigrateState, smpP0FlushWriteBank, smpP0DmbIshstAndDisableCpacr,
    smpP0StlrMigrated, smpP1LdarMigrated, smpP1DmbIshldAndCas, smpP1EnableCpacrAndLoadBank]

theorem litmus_12_unreleased_p1_cannot_claim (s : SmpBankMigrateState)
    (hunrel : s.migrated = 0) :
    let s1 := smpP1LdarMigrated s
    let (won, s2) := smpP1DmbIshldAndCas s1
    won = false ∧
    s1.p1ObservedMigrated = some 0 ∧
    smpP1EnableCpacrAndLoadBank s2 = none := by
  simp [smpP1LdarMigrated, smpP1DmbIshldAndCas, smpP1EnableCpacrAndLoadBank, hunrel]

end BraceKernel
