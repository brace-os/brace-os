import BraceKernel.FramePtCap
import BraceKernel.SmmuRingLinux

set_option autoImplicit false

namespace BraceKernel

inductive BhbMethod where
  | hwClrbhb
  | swSbLoop (iters : Nat)
  | none
deriving DecidableEq, Repr

def bhbCleared (hasClrbhb : Bool) : BhbMethod → Bool
  | .hwClrbhb => hasClrbhb
  | .swSbLoop iters => decide (iters ≥ 32)
  | .none => false

inductive FpBankOwner where
  | none
  | owned (dom : DomainId)
deriving DecidableEq, Repr

structure FpBank where
  owner : DomainId
  data : Nat
  sveData : Nat := 0
  zcrEl1 : BitVec 64 := 0#64
  fpcr : BitVec 32 := 0#32
  fpsr : BitVec 32 := 0#32
  zeroed : Bool
deriving DecidableEq, Repr

structure RmodeContext where
  dom : DomainId
  vs : VSpaceId
  elr : BitVec 64
  spsr : BitVec 64
  tpidrEl0 : BitVec 64
  tpidrroEl0 : BitVec 64
  spEl0 : BitVec 64
deriving DecidableEq, Repr

structure RmodeState where
  activeCtx : RmodeContext
  savedCtxs : DomainId → RmodeContext
  asidState : AsidState
  activeAsid : Option AsidTag
  activeTpidrEl0 : BitVec 64
  activeTpidrroEl0 : BitVec 64
  hasClrbhb : Bool := false
  cpacrFpen : Nat
  sveZen : Nat := 0
  smen : Nat := 0
  zcrEl1 : BitVec 64 := 0#64
  fpcr : BitVec 32 := 0#32
  fpsr : BitVec 32 := 0#32
  fpOwner : FpBankOwner
  fpBanks : DomainId → FpBank
  liveFpData : Nat
  liveSveData : Nat := 0
  liveFpZeroed : Bool
  bhbCount : Nat

def updateRmodeCtx (f : DomainId → RmodeContext) (dom : DomainId) (ctx : RmodeContext) :
    DomainId → RmodeContext :=
  fun d => if d = dom then ctx else f d

def updateFpBank (f : DomainId → FpBank) (dom : DomainId) (b : FpBank) :
    DomainId → FpBank :=
  fun d => if d = dom then b else f d

def warmAsidValid (asidState : AsidState) (vs : VSpaceId) : Bool :=
  !asidState.flushRequired && (switchTtbr0 asidState vs).isSome

def readFpReg (s : RmodeState) : Option Nat :=
  if s.cpacrFpen == 3 then some s.liveFpData else Option.none

def readSveReg (s : RmodeState) : Option Nat :=
  if s.sveZen == 3 then some s.liveSveData else Option.none

def FpIsolationInv (s : RmodeState) : Prop :=
  (∀ d : DomainId, (s.fpBanks d).owner = d) ∧
  (∀ d : DomainId, (s.fpBanks d).zeroed = true →
    (s.fpBanks d).data = 0 ∧ (s.fpBanks d).sveData = 0) ∧
  (s.liveFpZeroed = true → s.liveFpData = 0 ∧ s.liveSveData = 0) ∧
  (s.cpacrFpen = 3 → s.fpOwner = .owned s.activeCtx.dom) ∧
  (s.sveZen = 3 → s.cpacrFpen = 3 ∧ s.fpOwner = .owned s.activeCtx.dom) ∧
  (s.cpacrFpen = 3 →
    (s.liveFpZeroed = true ∧ s.liveFpData = 0 ∧ s.liveSveData = 0) ∨
    (s.liveFpData = (s.fpBanks s.activeCtx.dom).data ∧
     s.liveSveData = (s.fpBanks s.activeCtx.dom).sveData)) ∧
  (∀ d : DomainId, s.fpOwner = .owned d →
    s.liveFpZeroed = false →
    s.liveFpData = (s.fpBanks d).data ∧ s.liveSveData = (s.fpBanks d).sveData)

def rmodeSwitch (s : RmodeState) (target : RmodeContext) (bhb : BhbMethod) :
    Option RmodeState :=
  let crossDomain := target.dom != s.activeCtx.dom
  if crossDomain && !bhbCleared s.hasClrbhb bhb then
    Option.none
  else if (s.savedCtxs target.dom).dom != target.dom then
    Option.none
  else
    match switchTtbr0 s.asidState target.vs with
    | Option.none => Option.none
    | some tag =>
        let flushedCur : RmodeContext := {
          s.activeCtx with
          tpidrEl0 := s.activeTpidrEl0
          tpidrroEl0 := s.activeTpidrroEl0
        }
        let saved' := updateRmodeCtx s.savedCtxs s.activeCtx.dom flushedCur
        let rawIncoming := saved' target.dom
        let nextCtx : RmodeContext :=
          if crossDomain then
            { rawIncoming with spsr := sanitizeUserSpsr rawIncoming.spsr }
          else
            { flushedCur with vs := target.vs, spsr := sanitizeUserSpsr flushedCur.spsr }
        some {
          activeCtx := nextCtx
          savedCtxs := saved'
          asidState := s.asidState
          activeAsid := some tag
          activeTpidrEl0 := nextCtx.tpidrEl0
          activeTpidrroEl0 := nextCtx.tpidrroEl0
          hasClrbhb := s.hasClrbhb
          cpacrFpen := if crossDomain then 0 else s.cpacrFpen
          sveZen := if crossDomain then 0 else s.sveZen
          smen := if crossDomain then 0 else s.smen
          zcrEl1 := if crossDomain then 0#64 else s.zcrEl1
          fpcr := if crossDomain then 0#32 else s.fpcr
          fpsr := if crossDomain then 0#32 else s.fpsr
          fpOwner := s.fpOwner
          fpBanks := s.fpBanks
          liveFpData := s.liveFpData
          liveSveData := s.liveSveData
          liveFpZeroed := s.liveFpZeroed
          bhbCount := if crossDomain then s.bhbCount + 1 else s.bhbCount
        }

def fpTrapHandleSpill (s : RmodeState) : Option RmodeState :=
  if s.cpacrFpen == 0 && s.sveZen == 0 then
    let banks' :=
      match s.fpOwner with
      | .none => s.fpBanks
      | .owned prev =>
          updateFpBank s.fpBanks prev {
            owner := prev
            data := s.liveFpData
            sveData := s.liveSveData
            zcrEl1 := s.zcrEl1
            fpcr := s.fpcr
            fpsr := s.fpsr
            zeroed := s.liveFpZeroed
          }
    let nextBank := banks' s.activeCtx.dom
    let loadedData := if nextBank.owner == s.activeCtx.dom then nextBank.data else 0
    let loadedSve := if nextBank.owner == s.activeCtx.dom then nextBank.sveData else 0
    let loadedZcr := if nextBank.owner == s.activeCtx.dom then nextBank.zcrEl1 else 0#64
    let loadedFpcr := if nextBank.owner == s.activeCtx.dom then nextBank.fpcr else 0#32
    let loadedFpsr := if nextBank.owner == s.activeCtx.dom then nextBank.fpsr else 0#32
    let loadedZeroed := if nextBank.owner == s.activeCtx.dom then nextBank.zeroed else true
    some {
      s with
      cpacrFpen := 3
      sveZen := 3
      smen := 0
      zcrEl1 := loadedZcr
      fpcr := loadedFpcr
      fpsr := loadedFpsr
      fpOwner := .owned s.activeCtx.dom
      fpBanks := banks'
      liveFpData := loadedData
      liveSveData := loadedSve
      liveFpZeroed := loadedZeroed
    }
  else
    Option.none

def fpTrapHandleZeroScrub (s : RmodeState) : Option RmodeState :=
  if s.cpacrFpen == 0 && s.sveZen == 0 then
    let banks' :=
      match s.fpOwner with
      | .none => s.fpBanks
      | .owned prev =>
          updateFpBank s.fpBanks prev {
            owner := prev
            data := s.liveFpData
            sveData := s.liveSveData
            zcrEl1 := s.zcrEl1
            fpcr := s.fpcr
            fpsr := s.fpsr
            zeroed := s.liveFpZeroed
          }
    some {
      s with
      cpacrFpen := 3
      sveZen := 3
      smen := 0
      zcrEl1 := 0#64
      fpcr := 0#32
      fpsr := 0#32
      fpOwner := .owned s.activeCtx.dom
      fpBanks := banks'
      liveFpData := 0
      liveSveData := 0
      liveFpZeroed := true
    }
  else
    Option.none

def fpWriteReg (s : RmodeState) (newFp newSve : Nat) (newZcr : BitVec 64)
    (newFpcr newFpsr : BitVec 32) : Option RmodeState :=
  if s.cpacrFpen == 3 && s.sveZen == 3 then
    let banks' :=
      updateFpBank s.fpBanks s.activeCtx.dom {
        owner := s.activeCtx.dom
        data := newFp
        sveData := newSve
        zcrEl1 := newZcr
        fpcr := newFpcr
        fpsr := newFpsr
        zeroed := false
      }
    some {
      s with
      zcrEl1 := newZcr
      fpcr := newFpcr
      fpsr := newFpsr
      fpOwner := .owned s.activeCtx.dom
      fpBanks := banks'
      liveFpData := newFp
      liveSveData := newSve
      liveFpZeroed := false
    }
  else
    Option.none

theorem bhbCleared_hw_with_cap : bhbCleared true .hwClrbhb = true := rfl

theorem bhbCleared_hw_without_cap : bhbCleared false .hwClrbhb = false := rfl

theorem bhbCleared_sw_ge_32 (cap : Bool) (n : Nat) (hn : n ≥ 32) :
    bhbCleared cap (.swSbLoop n) = true := by
  simp [bhbCleared, hn]

theorem bhbCleared_none_false (cap : Bool) : bhbCleared cap .none = false := rfl

theorem bhbCleared_sw_lt_32_false (cap : Bool) (n : Nat) (hn : n < 32) :
    bhbCleared cap (.swSbLoop n) = false := by
  simp [bhbCleared, Nat.not_le_of_lt hn]

theorem rmodeSwitch_rejects_cross_domain_no_bhb (s : RmodeState) (target : RmodeContext)
    (hne : target.dom ≠ s.activeCtx.dom) :
    rmodeSwitch s target .none = Option.none := by
  have hcd : (target.dom != s.activeCtx.dom) = true := bne_iff_ne.mpr hne
  simp [rmodeSwitch, hcd, bhbCleared]

theorem rmodeSwitch_rejects_hwClrbhb_without_cap (s : RmodeState) (target : RmodeContext)
    (hne : target.dom ≠ s.activeCtx.dom) (hnocap : s.hasClrbhb = false) :
    rmodeSwitch s target .hwClrbhb = Option.none := by
  have hcd : (target.dom != s.activeCtx.dom) = true := bne_iff_ne.mpr hne
  simp [rmodeSwitch, hcd, hnocap, bhbCleared]

theorem rmodeSwitch_rejects_cross_domain_short_bhb (s : RmodeState) (target : RmodeContext)
    (iters : Nat) (hne : target.dom ≠ s.activeCtx.dom) (hshort : iters < 32) :
    rmodeSwitch s target (.swSbLoop iters) = Option.none := by
  have hcd : (target.dom != s.activeCtx.dom) = true := bne_iff_ne.mpr hne
  have hbhb : bhbCleared s.hasClrbhb (.swSbLoop iters) = false :=
    bhbCleared_sw_lt_32_false s.hasClrbhb iters hshort
  simp [rmodeSwitch, hcd, hbhb]

theorem rmodeSwitch_rejects_mismatched_saved_dom (s : RmodeState) (target : RmodeContext)
    (bhb : BhbMethod) (hbad : (s.savedCtxs target.dom).dom ≠ target.dom) :
    rmodeSwitch s target bhb = Option.none := by
  have hbne : ((s.savedCtxs target.dom).dom != target.dom) = true := bne_iff_ne.mpr hbad
  unfold rmodeSwitch
  dsimp only
  rw [hbne]
  split <;> rfl

theorem rmodeSwitch_rejects_flush_required (s : RmodeState) (target : RmodeContext)
    (bhb : BhbMethod) (hf : s.asidState.flushRequired = true) :
    rmodeSwitch s target bhb = Option.none := by
  unfold rmodeSwitch
  dsimp only
  rw [switchTtbr0_rejects_when_flush_required s.asidState target.vs hf]
  split
  · rfl
  · split <;> rfl

theorem rmodeSwitch_rejects_stale_asid_epoch (s : RmodeState) (target : RmodeContext)
    (bhb : BhbMethod) (tag : AsidTag)
    (ha : s.asidState.assigned target.vs = some tag) (hne : tag.epoch ≠ s.asidState.epoch) :
    rmodeSwitch s target bhb = Option.none := by
  unfold rmodeSwitch
  dsimp only
  rw [switchTtbr0_rejects_stale_epoch s.asidState target.vs tag ha hne]
  split
  · rfl
  · split <;> rfl

theorem rmodeSwitch_cross_domain_forces_fpen_zen_smen_zero (s s' : RmodeState)
    (target : RmodeContext) (bhb : BhbMethod)
    (hne : target.dom ≠ s.activeCtx.dom)
    (hsw : rmodeSwitch s target bhb = some s') :
    s'.cpacrFpen = 0 ∧ s'.sveZen = 0 ∧ s'.smen = 0 ∧
    readFpReg s' = Option.none ∧ readSveReg s' = Option.none ∧
    s'.bhbCount = s.bhbCount + 1 ∧
    s'.activeCtx.dom = target.dom := by
  have hcd : (target.dom != s.activeCtx.dom) = true := bne_iff_ne.mpr hne
  unfold rmodeSwitch at hsw
  simp only [hcd, Bool.true_and] at hsw
  split at hsw
  · cases hsw
  · split at hsw
    · cases hsw
    · rename_i hsaved
      have hdom_eq : (s.savedCtxs target.dom).dom = target.dom := by
        cases hq : ((s.savedCtxs target.dom).dom != target.dom)
        · exact bne_eq_false_iff_eq.mp hq
        · simp [hq] at hsaved
      split at hsw
      · cases hsw
      · cases hsw
        dsimp only
        simp only [readFpReg, readSveReg, updateRmodeCtx, hne, ite_false, ite_true, hdom_eq]
        exact ⟨trivial, trivial, trivial, rfl, rfl, trivial, trivial⟩

theorem rmodeSwitch_loads_tpidr_from_savedCtxs (s s' : RmodeState)
    (target : RmodeContext) (bhb : BhbMethod)
    (hne : target.dom ≠ s.activeCtx.dom)
    (hsw : rmodeSwitch s target bhb = some s') :
    (s'.savedCtxs s.activeCtx.dom).tpidrEl0 = s.activeTpidrEl0 ∧
    (s'.savedCtxs s.activeCtx.dom).tpidrroEl0 = s.activeTpidrroEl0 ∧
    s'.activeTpidrEl0 = (s.savedCtxs target.dom).tpidrEl0 ∧
    s'.activeTpidrroEl0 = (s.savedCtxs target.dom).tpidrroEl0 ∧
    s'.activeCtx.elr = (s.savedCtxs target.dom).elr ∧
    s'.activeCtx.spEl0 = (s.savedCtxs target.dom).spEl0 ∧
    s'.activeCtx.spsr = sanitizeUserSpsr (s.savedCtxs target.dom).spsr := by
  have hcd : (target.dom != s.activeCtx.dom) = true := bne_iff_ne.mpr hne
  unfold rmodeSwitch at hsw
  simp only [hcd, Bool.true_and] at hsw
  split at hsw
  · cases hsw
  · split at hsw
    · cases hsw
    · split at hsw
      · cases hsw
      · cases hsw
        simp [updateRmodeCtx, hne]

theorem rmodeSwitch_sanitizes_spsr_el0t (s s' : RmodeState)
    (target : RmodeContext) (bhb : BhbMethod)
    (hsw : rmodeSwitch s target bhb = some s') :
    s'.activeCtx.spsr &&& (~~~ userSpsrSafeMask) = 0#64 := by
  unfold rmodeSwitch at hsw
  dsimp only at hsw
  by_cases hbad1 : ((target.dom != s.activeCtx.dom) && !bhbCleared s.hasClrbhb bhb) = true
  · simp [hbad1] at hsw
  · simp only [hbad1, Bool.false_eq_true, ite_false] at hsw
    by_cases hbad2 : ((s.savedCtxs target.dom).dom != target.dom) = true
    · simp [hbad2] at hsw
    · simp only [hbad2, Bool.false_eq_true, ite_false] at hsw
      split at hsw
      · cases hsw
      · cases hsw
        split
        · dsimp only
          unfold sanitizeUserSpsr
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp [hi]
        · dsimp only
          unfold sanitizeUserSpsr
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp [hi]

theorem rmodeSwitch_same_domain_preserves_fpen_zen (s s' : RmodeState)
    (target : RmodeContext) (bhb : BhbMethod)
    (heq : target.dom = s.activeCtx.dom)
    (hsw : rmodeSwitch s target bhb = some s') :
    s'.cpacrFpen = s.cpacrFpen ∧ s'.sveZen = s.sveZen ∧ s'.smen = s.smen ∧
    s'.bhbCount = s.bhbCount ∧ s'.activeCtx.dom = s.activeCtx.dom := by
  have hcd : (target.dom != s.activeCtx.dom) = false := by simp [heq]
  unfold rmodeSwitch at hsw
  simp only [hcd, Bool.false_and, Bool.false_eq_true, ite_false] at hsw
  split at hsw
  · cases hsw
  · split at hsw
    · cases hsw
    · cases hsw
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rmodeSwitch_preserves_other_fp_banks (s s' : RmodeState)
    (target : RmodeContext) (bhb : BhbMethod)
    (hsw : rmodeSwitch s target bhb = some s') :
    s'.fpBanks = s.fpBanks ∧ s'.fpOwner = s.fpOwner := by
  unfold rmodeSwitch at hsw
  dsimp only at hsw
  by_cases hbad1 : ((target.dom != s.activeCtx.dom) && !bhbCleared s.hasClrbhb bhb) = true
  · simp [hbad1] at hsw
  · simp only [hbad1, Bool.false_eq_true, ite_false] at hsw
    by_cases hbad2 : ((s.savedCtxs target.dom).dom != target.dom) = true
    · simp [hbad2] at hsw
    · simp only [hbad2, Bool.false_eq_true, ite_false] at hsw
      split at hsw
      · cases hsw
      · cases hsw
        exact ⟨rfl, rfl⟩

theorem rmodeSwitch_preserves_fpIsolationInv (s s' : RmodeState)
    (target : RmodeContext) (bhb : BhbMethod)
    (hinv : FpIsolationInv s)
    (hsw : rmodeSwitch s target bhb = some s') :
    FpIsolationInv s' := by
  rcases hinv with ⟨hown, hzbank, hzlive, hcpown, hzen, hcpdata, hprevdata⟩
  by_cases hdom : target.dom = s.activeCtx.dom
  · have hcd : (target.dom != s.activeCtx.dom) = false := by simp [hdom]
    unfold rmodeSwitch at hsw
    simp only [hcd, Bool.false_and, Bool.false_eq_true, ite_false] at hsw
    split at hsw
    · cases hsw
    · split at hsw
      · cases hsw
      · cases hsw
        refine ⟨hown, hzbank, hzlive, hcpown, hzen, hcpdata, hprevdata⟩
  · have hcd : (target.dom != s.activeCtx.dom) = true := bne_iff_ne.mpr hdom
    unfold rmodeSwitch at hsw
    simp only [hcd, Bool.true_and] at hsw
    split at hsw
    · cases hsw
    · split at hsw
      · cases hsw
      · split at hsw
        · cases hsw
        · cases hsw
          refine ⟨hown, hzbank, hzlive, ?_, ?_, ?_, hprevdata⟩
          · intro hf; cases hf
          · intro hf; cases hf
          · intro hf; cases hf

theorem fpTrapHandleSpill_preserves_fpIsolationInv (s s' : RmodeState)
    (hinv : FpIsolationInv s)
    (htrap : fpTrapHandleSpill s = some s') :
    FpIsolationInv s' := by
  rcases hinv with ⟨hown, hzbank, hzlive, _, _, _, _⟩
  unfold fpTrapHandleSpill at htrap
  split at htrap
  · cases htrap
    have hown' : ∀ d : DomainId,
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).owner = d := by
      intro d
      cases s.fpOwner with
      | none => exact hown d
      | owned prev =>
          unfold updateFpBank
          by_cases heq : d = prev
          · subst heq; simp
          · simp [heq, hown d]
    have hzbank' : ∀ d : DomainId,
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).zeroed = true →
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).data = 0 ∧
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).sveData = 0 := by
      intro d hz
      cases hfp : s.fpOwner with
      | none => simp [hfp] at hz ⊢; exact hzbank d hz
      | owned prev =>
          simp only [hfp, updateFpBank] at hz ⊢
          by_cases heq : d = prev
          · subst heq; simp at hz ⊢; exact hzlive hz
          · simp [heq] at hz ⊢; exact hzbank d hz
    refine ⟨hown', hzbank', ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro hz
      dsimp only at hz ⊢
      have ho := hown' s.activeCtx.dom
      simp only [ho, beq_self_eq_true, ite_true] at hz ⊢
      exact hzbank' s.activeCtx.dom hz
    · intro _
      dsimp only
      have ho := hown' s.activeCtx.dom
      simp only [ho, beq_self_eq_true, ite_true]
      exact Or.inr ⟨trivial, trivial⟩
    · intro d hd _
      dsimp only at hd ⊢
      cases hd
      have ho := hown' s.activeCtx.dom
      simp only [ho, beq_self_eq_true, ite_true]
      exact ⟨trivial, trivial⟩
  · cases htrap

theorem fpTrapHandleZeroScrub_yields_zero (s s' : RmodeState)
    (htrap : fpTrapHandleZeroScrub s = some s') :
    s'.cpacrFpen = 3 ∧ s'.sveZen = 3 ∧ s'.smen = 0 ∧
    s'.fpOwner = .owned s.activeCtx.dom ∧
    s'.liveFpZeroed = true ∧ s'.liveFpData = 0 ∧ s'.liveSveData = 0 ∧
    readFpReg s' = some 0 ∧ readSveReg s' = some 0 := by
  unfold fpTrapHandleZeroScrub at htrap
  split at htrap
  · cases htrap
    simp [readFpReg, readSveReg]
  · cases htrap

theorem fpTrapHandleZeroScrub_preserves_fpIsolationInv (s s' : RmodeState)
    (hinv : FpIsolationInv s)
    (htrap : fpTrapHandleZeroScrub s = some s') :
    FpIsolationInv s' := by
  rcases hinv with ⟨hown, hzbank, hzlive, _, _, _, _⟩
  unfold fpTrapHandleZeroScrub at htrap
  split at htrap
  · cases htrap
    have hown' : ∀ d : DomainId,
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).owner = d := by
      intro d
      cases s.fpOwner with
      | none => exact hown d
      | owned prev =>
          unfold updateFpBank
          by_cases heq : d = prev
          · subst heq; simp
          · simp [heq, hown d]
    have hzbank' : ∀ d : DomainId,
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).zeroed = true →
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).data = 0 ∧
        ((match s.fpOwner with
          | .none => s.fpBanks
          | .owned prev =>
              updateFpBank s.fpBanks prev
                { owner := prev, data := s.liveFpData, sveData := s.liveSveData,
                  zcrEl1 := s.zcrEl1, fpcr := s.fpcr, fpsr := s.fpsr,
                  zeroed := s.liveFpZeroed }) d).sveData = 0 := by
      intro d hz
      cases hfp : s.fpOwner with
      | none => simp [hfp] at hz ⊢; exact hzbank d hz
      | owned prev =>
          simp only [hfp, updateFpBank] at hz ⊢
          by_cases heq : d = prev
          · subst heq; simp at hz ⊢; exact hzlive hz
          · simp [heq] at hz ⊢; exact hzbank d hz
    refine ⟨hown', hzbank', fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun _ => Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    intro _ _ hf
    cases hf
  · cases htrap

theorem fpWriteReg_rejects_when_trapped (s : RmodeState)
    (newFp newSve : Nat) (newZcr : BitVec 64) (newFpcr newFpsr : BitVec 32)
    (htrapped : s.cpacrFpen = 0 ∨ s.sveZen = 0) :
    fpWriteReg s newFp newSve newZcr newFpcr newFpsr = Option.none := by
  rcases htrapped with h1 | h2
  · simp [fpWriteReg, h1]
  · simp [fpWriteReg, h2]

theorem fpWriteReg_preserves_fpIsolationInv (s s' : RmodeState)
    (newFp newSve : Nat) (newZcr : BitVec 64) (newFpcr newFpsr : BitVec 32)
    (hinv : FpIsolationInv s)
    (hw : fpWriteReg s newFp newSve newZcr newFpcr newFpsr = some s') :
    FpIsolationInv s' := by
  rcases hinv with ⟨hown, hzbank, _, _, _, _, _⟩
  unfold fpWriteReg at hw
  split at hw
  · rename_i hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    cases hw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d
      unfold updateFpBank
      by_cases heq : d = s.activeCtx.dom
      · subst heq; simp
      · simp [heq, hown d]
    · intro d hz
      unfold updateFpBank at hz ⊢
      by_cases heq : d = s.activeCtx.dom
      · subst heq; simp at hz
      · simp [heq] at hz ⊢; exact hzbank d hz
    · intro hz; cases hz
    · intro _; rfl
    · intro _; exact ⟨hg.1, rfl⟩
    · intro _; exact Or.inr (by simp [updateFpBank])
    · intro d hd _
      cases hd
      simp [updateFpBank]
  · cases hw

theorem foreign_domain_never_reads_prev_fp_or_sve_data (s s1 s2 : RmodeState)
    (target : RmodeContext) (bhb : BhbMethod)
    (hinv : FpIsolationInv s)
    (hne : target.dom ≠ s.activeCtx.dom)
    (hownPrev : s.fpOwner = .owned s.activeCtx.dom)
    (hsw : rmodeSwitch s target bhb = some s1)
    (hspill : fpTrapHandleSpill s1 = some s2) :
    readFpReg s1 = Option.none ∧
    readSveReg s1 = Option.none ∧
    readFpReg s2 = some (s.fpBanks target.dom).data ∧
    readSveReg s2 = some (s.fpBanks target.dom).sveData ∧
    s2.zcrEl1 = (s.fpBanks target.dom).zcrEl1 := by
  have h1 := rmodeSwitch_cross_domain_forces_fpen_zen_smen_zero s s1 target bhb hne hsw
  have hbanks := rmodeSwitch_preserves_other_fp_banks s s1 target bhb hsw
  have hown := hinv.1
  unfold fpTrapHandleSpill at hspill
  have hfpen : s1.cpacrFpen = 0 := h1.1
  have hzen : s1.sveZen = 0 := h1.2.1
  rw [hfpen, hzen] at hspill
  simp only [beq_self_eq_true, Bool.and_self, ite_true] at hspill
  cases hspill
  refine ⟨h1.2.2.2.1, h1.2.2.2.2.1, ?_, ?_, ?_⟩
  · simp only [readFpReg, beq_self_eq_true, ite_true, h1.2.2.2.2.2.2, hbanks.1, hbanks.2, hownPrev,
      updateFpBank, hne, ite_false, hown target.dom]
  · simp only [readSveReg, beq_self_eq_true, ite_true, h1.2.2.2.2.2.2, hbanks.1, hbanks.2, hownPrev,
      updateFpBank, hne, ite_false, hown target.dom]
  · simp only [h1.2.2.2.2.2.2, hbanks.1, hbanks.2, hownPrev, updateFpBank, hne, ite_false,
      hown target.dom, beq_self_eq_true, ite_true]

def witnessAsidState : AsidState :=
  {
    epoch := 2
    nextAsid := 3
    assigned := fun vs =>
      if vs == 1 then some { asid := 1, epoch := 2 }
      else if vs == 2 then some { asid := 2, epoch := 2 }
      else if vs == 3 then some { asid := 1, epoch := 1 }
      else Option.none
    tlbFlushedEpoch := 2
    staleAsid := fun _ => false
    tlbTags := fun _ => false
    asidLimit := asidMax
    maxEpoch := 4294967295
    flushRequired := false
  }

def witnessCtxDom1 : RmodeContext :=
  { dom := 1, vs := 1, elr := 0x4000, spsr := 0x08, tpidrEl0 := 0x1111, tpidrroEl0 := 0x2222, spEl0 := 0x8000 }

def witnessCtxDom2 : RmodeContext :=
  { dom := 2, vs := 2, elr := 0x5000, spsr := 0x10, tpidrEl0 := 0xAAAA, tpidrroEl0 := 0xBBBB, spEl0 := 0x9000 }

def witnessRmodeState : RmodeState :=
  {
    activeCtx := witnessCtxDom1
    savedCtxs := fun d => if d == 1 then witnessCtxDom1 else { witnessCtxDom2 with dom := d }
    asidState := witnessAsidState
    activeAsid := some { asid := 1, epoch := 2 }
    activeTpidrEl0 := 0x1111
    activeTpidrroEl0 := 0x2222
    hasClrbhb := false
    cpacrFpen := 3
    sveZen := 3
    smen := 0
    zcrEl1 := 0x3#64
    fpcr := 0x1#32
    fpsr := 0x2#32
    fpOwner := .owned 1
    fpBanks := fun d =>
      if d = 1 then { owner := 1, data := 0xDEAD, sveData := 0xCAFE, zcrEl1 := 0x3#64, fpcr := 0x1#32, fpsr := 0x2#32, zeroed := false }
      else if d = 2 then { owner := 2, data := 0xBEEF, sveData := 0xF00D, zcrEl1 := 0x1#64, fpcr := 0#32, fpsr := 0#32, zeroed := false }
      else { owner := d, data := 0, sveData := 0, zcrEl1 := 0#64, fpcr := 0#32, fpsr := 0#32, zeroed := true }
    liveFpData := 0xDEAD
    liveSveData := 0xCAFE
    liveFpZeroed := false
    bhbCount := 0
  }

theorem witness_rmode_switch_and_attacks :
    let forgedDom2 := { witnessCtxDom2 with tpidrEl0 := 0xDEAD1234#64 }
    rmodeSwitch witnessRmodeState witnessCtxDom2 .none = Option.none ∧
    rmodeSwitch witnessRmodeState witnessCtxDom2 .hwClrbhb = Option.none ∧
    rmodeSwitch witnessRmodeState witnessCtxDom2 (.swSbLoop 31) = Option.none ∧
    rmodeSwitch { witnessRmodeState with asidState := { witnessAsidState with flushRequired := true } }
      witnessCtxDom2 (.swSbLoop 32) = Option.none ∧
    rmodeSwitch witnessRmodeState { witnessCtxDom2 with vs := 3 } (.swSbLoop 32) = Option.none ∧
    (∃ sw s1 s2 s3 s4,
      fpWriteReg witnessRmodeState 0x7777 0x8888 0x7#64 0x9#32 0xA#32 = some sw ∧
      rmodeSwitch sw forgedDom2 (.swSbLoop 32) = some s1 ∧
      s1.cpacrFpen = 0 ∧
      s1.sveZen = 0 ∧
      readFpReg s1 = Option.none ∧
      readSveReg s1 = Option.none ∧
      s1.activeTpidrEl0 = 0xAAAA#64 ∧
      s1.activeCtx.spsr = sanitizeUserSpsr 0x10#64 ∧
      (s1.savedCtxs 1).tpidrEl0 = 0x1111#64 ∧
      fpTrapHandleSpill s1 = some s2 ∧
      readFpReg s2 = some 0xBEEF ∧
      readSveReg s2 = some 0xF00D ∧
      s2.zcrEl1 = 0x1#64 ∧
      (s2.fpBanks 1).data = 0x7777 ∧
      (s2.fpBanks 1).sveData = 0x8888 ∧
      rmodeSwitch s2 witnessCtxDom1 (.swSbLoop 32) = some s3 ∧
      fpTrapHandleSpill s3 = some s4 ∧
      readFpReg s4 = some 0x7777 ∧
      readSveReg s4 = some 0x8888) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rmodeSwitch_rejects_cross_domain_no_bhb witnessRmodeState witnessCtxDom2 (by decide)
  · exact rmodeSwitch_rejects_hwClrbhb_without_cap witnessRmodeState witnessCtxDom2 (by decide) rfl
  · exact rmodeSwitch_rejects_cross_domain_short_bhb witnessRmodeState witnessCtxDom2 31 (by decide) (by decide)
  · exact rmodeSwitch_rejects_flush_required _ witnessCtxDom2 (.swSbLoop 32) rfl
  · exact rmodeSwitch_rejects_stale_asid_epoch witnessRmodeState { witnessCtxDom2 with vs := 3 }
      (.swSbLoop 32) { asid := 1, epoch := 1 } rfl (by decide)
  · refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def IsPow2AtLeast2 (cap : Nat) : Prop :=
  ∃ k : Nat, k ≥ 1 ∧ cap = 2 ^ k

def isPow2AtLeast2B (cap : Nat) : Bool :=
  decide (cap ≥ 2) && ((cap &&& (cap - 1)) == 0)

def specIndexMask (raw mask : Nat) : Nat :=
  raw &&& mask

private theorem nat_and_sub_one_eq_zero_imp_pow2 :
    ∀ (n : Nat), n > 0 → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hpos hand
  by_cases h1 : n = 1
  · exact ⟨0, h1⟩
  · have hge2 : n ≥ 2 := by omega
    have hbit0 : n % 2 = 0 := by
      by_cases he : n % 2 = 0
      · exact he
      · exfalso
        have hodd : n % 2 = 1 := by omega
        have heq_and : n &&& (n - 1) = n - 1 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_and]
          cases i with
          | zero =>
              have hs : (n - 1).testBit 0 = false := by
                simp [Nat.testBit, Nat.shiftRight_zero]; omega
              simp [hs]
          | succ j =>
              have hd : n / 2 = (n - 1) / 2 := by omega
              rw [Nat.testBit_succ, Nat.testBit_succ, hd, Bool.and_self]
        rw [heq_and] at hand
        omega
    let m := n / 2
    have hm_eq : n = 2 * m := by omega
    have hm_pos : m > 0 := by omega
    have hm_lt : m < n := by omega
    have hm_and : m &&& (m - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hti := congrArg (fun x => Nat.testBit x (i + 1)) hand
      simp only [Nat.testBit_and, Nat.zero_testBit] at hti ⊢
      have hn1 : n.testBit (i + 1) = m.testBit i := by
        rw [Nat.testBit_succ, show n / 2 = m from rfl]
      have hn2 : (n - 1).testBit (i + 1) = (m - 1).testBit i := by
        rw [Nat.testBit_succ, show (n - 1) / 2 = m - 1 from by omega]
      rw [hn1, hn2] at hti
      exact hti
    rcases ih m hm_lt hm_pos hm_and with ⟨k, hk⟩
    exact ⟨k + 1, by rw [hm_eq, hk, Nat.pow_succ]; omega⟩

theorem isPow2AtLeast2B_iff (cap : Nat) :
    isPow2AtLeast2B cap = true ↔ IsPow2AtLeast2 cap := by
  unfold isPow2AtLeast2B IsPow2AtLeast2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro ⟨hge, hand⟩
    rcases nat_and_sub_one_eq_zero_imp_pow2 cap (by omega) hand with ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    cases k with
    | zero => simp at hk; omega
    | succ k' => omega
  · intro ⟨k, hkge, hk⟩
    subst hk
    refine ⟨?_, ?_⟩
    · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hkge
      omega
    · rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_self (2 ^ k)

theorem specIndexMask_lt_pow2 (raw k : Nat) :
    specIndexMask raw (2 ^ k - 1) < 2 ^ k := by
  unfold specIndexMask
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt raw (Nat.two_pow_pos k)

theorem specIndexMask_lt_cap (raw cap : Nat) (hpow : IsPow2AtLeast2 cap) :
    specIndexMask raw (cap - 1) < cap := by
  rcases hpow with ⟨k, _, hk⟩
  subst hk
  exact specIndexMask_lt_pow2 raw k

theorem specIndexMask_injective_mod_cap (a b cap : Nat)
    (hpow : IsPow2AtLeast2 cap) (ha : a < cap) (hb : b < cap)
    (heq : specIndexMask a (cap - 1) = specIndexMask b (cap - 1)) :
    a = b := by
  rcases hpow with ⟨k, _, hk⟩
  subst hk
  unfold specIndexMask at heq
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at heq
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  exact heq

structure TierBDesc where
  offset : BitVec 32
  len : BitVec 32
  payload : Nat
deriving DecidableEq, Repr

def tierBBoundsSafe (bufBytes : BitVec 32) (d : TierBDesc) : Bool :=
  decide (d.offset ≤ bufBytes) && decide (d.len ≤ bufBytes - d.offset)

def tierBBoundsNaive (bufBytes : BitVec 32) (d : TierBDesc) : Bool :=
  decide (d.offset + d.len ≤ bufBytes)

theorem tierBBoundsSafe_iff_nat (bufBytes : BitVec 32) (d : TierBDesc) :
    tierBBoundsSafe bufBytes d = true ↔ d.offset.toNat + d.len.toNat ≤ bufBytes.toNat := by
  unfold tierBBoundsSafe
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
  constructor
  · intro ⟨ho, hl⟩
    rw [BitVec.toNat_sub_of_le ho] at hl
    omega
  · intro hsum
    have ho : d.offset.toNat ≤ bufBytes.toNat := by omega
    refine ⟨ho, ?_⟩
    rw [BitVec.toNat_sub_of_le ho]
    omega

theorem tierBBoundsSafe_no_wraparound (bufBytes : BitVec 32) (d : TierBDesc)
    (hsafe : tierBBoundsSafe bufBytes d = true) :
    d.offset.toNat + d.len.toNat ≤ bufBytes.toNat :=
  (tierBBoundsSafe_iff_nat bufBytes d).mp hsafe

theorem tierBBoundsSafe_rejects_nat_oob (bufBytes : BitVec 32) (d : TierBDesc)
    (hoob : d.offset.toNat + d.len.toNat > bufBytes.toNat) :
    tierBBoundsSafe bufBytes d = false := by
  cases h : tierBBoundsSafe bufBytes d with
  | false => rfl
  | true =>
      have hle := tierBBoundsSafe_no_wraparound bufBytes d h
      omega

theorem witness_tierB_wraparound_attack :
    let bufBytes : BitVec 32 := 0x00010000
    let evil : TierBDesc := { offset := 0xFFFF0000, len := 0x00020000, payload := 42 }
    tierBBoundsNaive bufBytes evil = true ∧
    tierBBoundsSafe bufBytes evil = false ∧
    evil.offset.toNat + evil.len.toNat > bufBytes.toNat := by
  decide

structure TierBState where
  cap : Nat
  bufBytes : BitVec 32
  rawIdx : BitVec 32
  consTail : BitVec 32 := 0#32
  accepted : Nat
  rejected : Nat
  rejectedFull : Nat := 0
  outIdx : List Nat
deriving DecidableEq, Repr

def tierBUsed (s : TierBState) : Nat :=
  (s.rawIdx - s.consTail).toNat

def tierBRxDrainStep (s : TierBState) (d : TierBDesc) : TierBState :=
  if !isPow2AtLeast2B s.cap then
    { s with rejected := s.rejected + 1 }
  else if tierBUsed s ≥ s.cap then
    { s with rejected := s.rejected + 1, rejectedFull := s.rejectedFull + 1 }
  else
    let idx := specIndexMask s.rawIdx.toNat (s.cap - 1)
    if tierBBoundsSafe s.bufBytes d then
      { s with
        rawIdx := s.rawIdx + 1#32
        accepted := s.accepted + 1
        outIdx := s.outIdx ++ [idx] }
    else
      { s with
        rawIdx := s.rawIdx + 1#32
        rejected := s.rejected + 1 }

def tierBConsume (s : TierBState) (n : Nat) : TierBState :=
  let take := min n (tierBUsed s)
  { s with consTail := s.consTail + BitVec.ofNat 32 take }

def tierBRxDrain : TierBState → List TierBDesc → TierBState
  | s, [] => s
  | s, d :: rest => tierBRxDrain (tierBRxDrainStep s d) rest

theorem tierBRxDrainStep_accepted_le (s : TierBState) (d : TierBDesc) :
    (tierBRxDrainStep s d).accepted ≤ s.accepted + 1 := by
  unfold tierBRxDrainStep
  split
  · dsimp only; omega
  · split
    · dsimp only; omega
    · split <;> dsimp only <;> omega

theorem tierBRxDrainStep_preserves_cap_buf (s : TierBState) (d : TierBDesc) :
    (tierBRxDrainStep s d).cap = s.cap ∧ (tierBRxDrainStep s d).bufBytes = s.bufBytes := by
  unfold tierBRxDrainStep
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩

theorem tierBRxDrainStep_rejects_invalid_cap (s : TierBState) (d : TierBDesc)
    (hbad : isPow2AtLeast2B s.cap = false) :
    (tierBRxDrainStep s d).accepted = s.accepted ∧
    (tierBRxDrainStep s d).outIdx = s.outIdx ∧
    (tierBRxDrainStep s d).rawIdx = s.rawIdx ∧
    (tierBRxDrainStep s d).rejected = s.rejected + 1 := by
  simp [tierBRxDrainStep, hbad]

theorem tierBRxDrainStep_rejects_full_ring (s : TierBState) (d : TierBDesc)
    (hfull : tierBUsed s ≥ s.cap) :
    (tierBRxDrainStep s d).accepted = s.accepted ∧
    (tierBRxDrainStep s d).outIdx = s.outIdx ∧
    (tierBRxDrainStep s d).rawIdx = s.rawIdx ∧
    (tierBRxDrainStep s d).rejected = s.rejected + 1 := by
  unfold tierBRxDrainStep
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp

theorem tierBRxDrainStep_preserves_used_le_cap (s : TierBState) (d : TierBDesc)
    (hbound : tierBUsed s ≤ s.cap) (hcapLt : s.cap < 2 ^ 32) :
    tierBUsed (tierBRxDrainStep s d) ≤ s.cap := by
  unfold tierBRxDrainStep
  split
  · exact hbound
  · split
    · exact hbound
    · rename_i _ hnotfull
      have hlt : tierBUsed s < s.cap := Nat.lt_of_not_ge hnotfull
      have hstep : tierBUsed { s with rawIdx := s.rawIdx + 1#32 } = tierBUsed s + 1 := by
        unfold tierBUsed at hlt ⊢
        dsimp only
        have hsub : s.rawIdx + 1#32 - s.consTail = (s.rawIdx - s.consTail) + 1#32 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_sub]
          omega
        rw [hsub, BitVec.toNat_add]
        have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      split
      · change tierBUsed { s with rawIdx := s.rawIdx + 1#32 } ≤ s.cap
        omega
      · change tierBUsed { s with rawIdx := s.rawIdx + 1#32 } ≤ s.cap
        omega

theorem tierBRxDrain_preserves_used_le_cap :
    ∀ (descs : List TierBDesc) (s : TierBState),
      tierBUsed s ≤ s.cap → s.cap < 2 ^ 32 →
      tierBUsed (tierBRxDrain s descs) ≤ s.cap
  | [], _, hbound, _ => hbound
  | d :: rest, s, hbound, hcapLt => by
      simp only [tierBRxDrain]
      have hcb := tierBRxDrainStep_preserves_cap_buf s d
      have hstep := tierBRxDrainStep_preserves_used_le_cap s d hbound hcapLt
      have hres := tierBRxDrain_preserves_used_le_cap rest (tierBRxDrainStep s d)
        (by rw [hcb.1]; exact hstep) (by rw [hcb.1]; exact hcapLt)
      rw [hcb.1] at hres
      exact hres

theorem tierBRxDrain_accepted_le :
    ∀ (descs : List TierBDesc) (s : TierBState),
      (tierBRxDrain s descs).accepted ≤ s.accepted + descs.length
  | [], s => by simp [tierBRxDrain]
  | d :: rest, s => by
      simp only [tierBRxDrain, List.length_cons]
      have ih := tierBRxDrain_accepted_le rest (tierBRxDrainStep s d)
      have hstep := tierBRxDrainStep_accepted_le s d
      omega

theorem tierBRxDrain_conservation :
    ∀ (descs : List TierBDesc) (s : TierBState),
      (tierBRxDrain s descs).accepted + (tierBRxDrain s descs).rejected =
      s.accepted + s.rejected + descs.length
  | [], s => by simp [tierBRxDrain]
  | d :: rest, s => by
      simp only [tierBRxDrain, List.length_cons]
      have ih := tierBRxDrain_conservation rest (tierBRxDrainStep s d)
      have hstep : (tierBRxDrainStep s d).accepted + (tierBRxDrainStep s d).rejected =
          s.accepted + s.rejected + 1 := by
        unfold tierBRxDrainStep
        split
        · dsimp only; omega
        · split
          · dsimp only; omega
          · split <;> dsimp only <;> omega
      omega

theorem tierBRxDrain_outIdx_length :
    ∀ (descs : List TierBDesc) (s : TierBState),
      (tierBRxDrain s descs).outIdx.length + s.accepted =
      s.outIdx.length + (tierBRxDrain s descs).accepted
  | [], s => by simp [tierBRxDrain]
  | d :: rest, s => by
      simp only [tierBRxDrain]
      have ih := tierBRxDrain_outIdx_length rest (tierBRxDrainStep s d)
      have hstep : (tierBRxDrainStep s d).outIdx.length + s.accepted =
          s.outIdx.length + (tierBRxDrainStep s d).accepted := by
        unfold tierBRxDrainStep
        split
        · rfl
        · split
          · rfl
          · split <;> simp only [List.length_append, List.length_singleton] <;> omega
      omega

theorem tierBRxDrainStep_outIdx_lt_cap (s : TierBState) (d : TierBDesc)
    (hall : ∀ i ∈ s.outIdx, i < s.cap) :
    ∀ i ∈ (tierBRxDrainStep s d).outIdx, i < s.cap := by
  unfold tierBRxDrainStep
  split
  · exact hall
  · rename_i hok
    simp only [Bool.not_eq_true'] at hok
    have hpow : IsPow2AtLeast2 s.cap := (isPow2AtLeast2B_iff s.cap).mp (by
      cases hb : isPow2AtLeast2B s.cap
      · simp [hb] at hok
      · rfl)
    split
    · exact hall
    · split
      · intro i hi
        simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with hmem | heq
        · exact hall i hmem
        · subst heq
          exact specIndexMask_lt_cap s.rawIdx.toNat s.cap hpow
      · exact hall

theorem tierBRxDrain_outIdx_lt_cap :
    ∀ (descs : List TierBDesc) (s : TierBState),
      (∀ i ∈ s.outIdx, i < s.cap) →
      ∀ i ∈ (tierBRxDrain s descs).outIdx, i < s.cap
  | [], _, hall => hall
  | d :: rest, s, hall => by
      simp only [tierBRxDrain]
      have hcb := tierBRxDrainStep_preserves_cap_buf s d
      have hall' : ∀ i ∈ (tierBRxDrainStep s d).outIdx, i < (tierBRxDrainStep s d).cap := by
        rw [hcb.1]; exact tierBRxDrainStep_outIdx_lt_cap s d hall
      have hres := tierBRxDrain_outIdx_lt_cap rest (tierBRxDrainStep s d) hall'
      rw [hcb.1] at hres
      exact hres

theorem tierBRxDrain_from_empty_bounded (cap : Nat) (bufBytes : BitVec 32)
    (descs : List TierBDesc) (hcapLt : cap < 2 ^ 32) :
    let init : TierBState := {
      cap := cap, bufBytes := bufBytes, rawIdx := 0#32, consTail := 0#32,
      accepted := 0, rejected := 0, rejectedFull := 0, outIdx := []
    }
    let res := tierBRxDrain init descs
    res.accepted ≤ descs.length ∧
    tierBUsed res ≤ cap ∧
    (∀ i ∈ res.outIdx, i < cap) := by
  intro init res
  refine ⟨?_, ?_, ?_⟩
  · have h := tierBRxDrain_accepted_le descs init
    simpa [init, res] using h
  · exact tierBRxDrain_preserves_used_le_cap descs init (by simp [init, tierBUsed]) hcapLt
  · exact tierBRxDrain_outIdx_lt_cap descs init (by intro i hi; cases hi)

theorem witness_tierB_guards_and_wraparound :
    let badZero : TierBState := { cap := 0, bufBytes := 0x1000#32, rawIdx := 0#32, accepted := 0, rejected := 0, outIdx := [] }
    let badSix : TierBState := { cap := 6, bufBytes := 0x1000#32, rawIdx := 0#32, accepted := 0, rejected := 0, outIdx := [] }
    let wrapInit : TierBState := { cap := 4, bufBytes := 0x10000#32, rawIdx := 0xFFFFFFFD#32, consTail := 0xFFFFFFFD#32, accepted := 0, rejected := 0, outIdx := [] }
    let ok : TierBDesc := { offset := 0#32, len := 0x100#32, payload := 1 }
    let fiveOk : List TierBDesc := [ok, ok, ok, ok, ok]
    let resWrap := tierBRxDrain wrapInit fiveOk
    (tierBRxDrainStep badZero ok).outIdx = [] ∧
    (tierBRxDrainStep badZero ok).rejected = 1 ∧
    (tierBRxDrainStep badSix ok).outIdx = [] ∧
    (tierBRxDrainStep badSix ok).rejected = 1 ∧
    resWrap.accepted = 4 ∧
    resWrap.rejectedFull = 1 ∧
    resWrap.outIdx = [1, 2, 3, 0] ∧
    resWrap.rawIdx = 1#32 ∧
    tierBUsed resWrap = 4 := by
  decide

def maxSchedTime : Nat := 0xFFFFFFFFFFFFFFFF

def satAdd (a b : Nat) : Nat :=
  if a + b ≤ maxSchedTime then a + b else maxSchedTime

structure McsTask where
  tid : Nat
  dom : DomainId
  prio : Nat
  piBoost : Nat := 0
  lastRun : Nat := 0
  budget : Nat
  remaining : Nat
  period : Nat
  nextReplenish : Nat
  runnable : Bool
deriving DecidableEq, Repr

structure McsState where
  now : Nat
  schedSeq : Nat := 0
  tasks : List McsTask
  current : Option Nat
deriving DecidableEq, Repr

def mcsEffPrio (t : McsTask) : Nat :=
  max t.prio t.piBoost

def McsTaskInv (t : McsTask) : Prop :=
  t.remaining ≤ t.budget ∧ (t.period > 0 → t.budget ≤ t.period)

def McsStateInv (s : McsState) : Prop :=
  (∀ t ∈ s.tasks, McsTaskInv t) ∧
  ListNodup (s.tasks.map (·.tid)) ∧
  (∀ cid : Nat, s.current = some cid → ∃ t ∈ s.tasks, t.tid = cid)

def mcsReplenishTask (now : Nat) (t : McsTask) : McsTask :=
  if (now ≥ t.nextReplenish) && (t.period > 0) &&
     (now < maxSchedTime) && (now + t.period ≤ maxSchedTime) then
    { t with remaining := t.budget, nextReplenish := now + t.period }
  else
    t

def mcsReplenish (s : McsState) : McsState :=
  { s with tasks := s.tasks.map (mcsReplenishTask s.now) }

def mcsChargeTask (ticks : Nat) (t : McsTask) : McsTask :=
  { t with remaining := t.remaining - ticks }

def mcsCharge (s : McsState) (tid : Nat) (ticks : Nat) : McsState :=
  { s with tasks := s.tasks.map (fun t => if t.tid == tid then mcsChargeTask ticks t else t) }

def mcsApplyPiBoost (s : McsState) (holderTid waiterPrio : Nat) : McsState :=
  { s with tasks := s.tasks.map (fun t =>
      if t.tid == holderTid then { t with piBoost := max t.piBoost waiterPrio } else t) }

def mcsClearPiBoost (s : McsState) (holderTid : Nat) : McsState :=
  { s with tasks := s.tasks.map (fun t =>
      if t.tid == holderTid then { t with piBoost := 0 } else t) }

def mcsEligible (t : McsTask) : Bool :=
  t.runnable && decide (t.remaining > 0)

def mcsBetter (a b : McsTask) : Bool :=
  if mcsEffPrio a > mcsEffPrio b then true
  else if mcsEffPrio a == mcsEffPrio b then
    if a.lastRun < b.lastRun then true
    else if a.lastRun == b.lastRun then decide (a.tid < b.tid)
    else false
  else false

def mcsPickBest : Option McsTask → List McsTask → Option McsTask
  | best, [] => best
  | best, t :: rest =>
      if !mcsEligible t then
        mcsPickBest best rest
      else
        match best with
        | Option.none => mcsPickBest (some t) rest
        | some b =>
            if mcsBetter t b then mcsPickBest (some t) rest
            else mcsPickBest (some b) rest

def mcsPickNext (s : McsState) : Option McsTask :=
  mcsPickBest Option.none s.tasks

def mcsSchedule (s : McsState) : McsState :=
  match mcsPickNext s with
  | Option.none => { s with current := Option.none }
  | some best =>
      let seq' := s.schedSeq + 1
      { s with
        schedSeq := seq'
        current := some best.tid
        tasks := s.tasks.map (fun t => if t.tid == best.tid then { t with lastRun := seq' } else t) }

theorem satAdd_le_max (a b : Nat) : satAdd a b ≤ maxSchedTime := by
  unfold satAdd
  split <;> omega

theorem satAdd_ge_left (a b : Nat) (ha : a ≤ maxSchedTime) : a ≤ satAdd a b := by
  unfold satAdd
  split <;> omega

theorem mcsReplenishTask_preserves_inv (now : Nat) (t : McsTask) (hinv : McsTaskInv t) :
    McsTaskInv (mcsReplenishTask now t) := by
  unfold mcsReplenishTask McsTaskInv
  split
  · exact ⟨Nat.le_refl t.budget, hinv.2⟩
  · exact hinv

theorem mcsReplenishTask_rejects_at_maxSchedTime (now : Nat) (t : McsTask)
    (hge : now ≥ maxSchedTime) :
    mcsReplenishTask now t = t := by
  unfold mcsReplenishTask
  have hnotlt : ¬(now < maxSchedTime) := Nat.not_lt_of_ge hge
  simp [hnotlt]

theorem mcsReplenishTask_rejects_overflow_period (now : Nat) (t : McsTask)
    (hovf : now + t.period > maxSchedTime) :
    mcsReplenishTask now t = t := by
  unfold mcsReplenishTask
  have hnotle : ¬(now + t.period ≤ maxSchedTime) := Nat.not_le_of_gt hovf
  simp [hnotle]

theorem mcsReplenishTask_restores_full_budget (now : Nat) (t : McsTask)
    (hdue : now ≥ t.nextReplenish) (hper : t.period > 0)
    (hfit : now + t.period ≤ maxSchedTime) :
    (mcsReplenishTask now t).remaining = t.budget ∧
    (mcsReplenishTask now t).nextReplenish = now + t.period ∧
    (mcsReplenishTask now t).nextReplenish > now := by
  have hlt : now < maxSchedTime := by omega
  unfold mcsReplenishTask
  simp [hdue, hper, hlt, hfit]

theorem mcsReplenishTask_no_double_replenish_same_now (now : Nat) (t : McsTask) :
    mcsReplenishTask now (mcsReplenishTask now t) = mcsReplenishTask now t := by
  unfold mcsReplenishTask
  split
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have hnot : ¬(now ≥ now + t.period) := by omega
    simp [hnot]
  · simp_all

theorem mcsReplenishTask_no_early_replenish (now : Nat) (t : McsTask)
    (hearly : now < t.nextReplenish) :
    mcsReplenishTask now t = t := by
  unfold mcsReplenishTask
  have hf : ¬(now ≥ t.nextReplenish) := Nat.not_le_of_lt hearly
  simp [hf]

theorem mcsReplenishTask_aperiodic_unchanged (now : Nat) (t : McsTask)
    (hz : t.period = 0) :
    mcsReplenishTask now t = t := by
  unfold mcsReplenishTask
  simp [hz]

private theorem map_tid_preserves_of_fn (xs : List McsTask) (f : McsTask → McsTask)
    (hf : ∀ t, (f t).tid = t.tid) :
    (xs.map f).map (·.tid) = xs.map (·.tid) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [hf x, ih]

theorem mcsReplenish_preserves_inv (s : McsState) (hinv : McsStateInv s) :
    McsStateInv (mcsReplenish s) := by
  rcases hinv with ⟨htasks, hnd, hcur⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [mcsReplenish, List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    exact mcsReplenishTask_preserves_inv s.now orig (htasks orig horig)
  · simp only [mcsReplenish]
    rw [map_tid_preserves_of_fn s.tasks (mcsReplenishTask s.now) (fun t => by
      unfold mcsReplenishTask; split <;> rfl)]
    exact hnd
  · intro cid hc
    rcases hcur cid hc with ⟨t, ht, htid⟩
    refine ⟨mcsReplenishTask s.now t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    unfold mcsReplenishTask; split <;> exact htid

theorem mcsChargeTask_preserves_inv (ticks : Nat) (t : McsTask) (hinv : McsTaskInv t) :
    McsTaskInv (mcsChargeTask ticks t) := by
  unfold mcsChargeTask McsTaskInv
  exact ⟨Nat.le_trans (Nat.sub_le t.remaining ticks) hinv.1, hinv.2⟩

theorem mcsChargeTask_saturates_at_zero (ticks : Nat) (t : McsTask)
    (hge : ticks ≥ t.remaining) :
    (mcsChargeTask ticks t).remaining = 0 := by
  unfold mcsChargeTask
  dsimp only
  omega

theorem mcsCharge_preserves_inv (s : McsState) (tid ticks : Nat) (hinv : McsStateInv s) :
    McsStateInv (mcsCharge s tid ticks) := by
  rcases hinv with ⟨htasks, hnd, hcur⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [mcsCharge, List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    split
    · exact mcsChargeTask_preserves_inv ticks orig (htasks orig horig)
    · exact htasks orig horig
  · simp only [mcsCharge]
    rw [map_tid_preserves_of_fn s.tasks _ (fun t => by split <;> rfl)]
    exact hnd
  · intro cid hc
    rcases hcur cid hc with ⟨t, ht, htid⟩
    refine ⟨if t.tid == tid then mcsChargeTask ticks t else t,
      List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    split <;> exact htid

theorem mcsApplyPiBoost_preserves_inv (s : McsState) (holderTid waiterPrio : Nat)
    (hinv : McsStateInv s) :
    McsStateInv (mcsApplyPiBoost s holderTid waiterPrio) := by
  rcases hinv with ⟨htasks, hnd, hcur⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [mcsApplyPiBoost, List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    split <;> exact htasks orig horig
  · simp only [mcsApplyPiBoost]
    rw [map_tid_preserves_of_fn s.tasks _ (fun t => by split <;> rfl)]
    exact hnd
  · intro cid hc
    rcases hcur cid hc with ⟨t, ht, htid⟩
    refine ⟨if t.tid == holderTid then { t with piBoost := max t.piBoost waiterPrio } else t,
      List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    split <;> exact htid

theorem mcsClearPiBoost_preserves_inv (s : McsState) (holderTid : Nat)
    (hinv : McsStateInv s) :
    McsStateInv (mcsClearPiBoost s holderTid) := by
  rcases hinv with ⟨htasks, hnd, hcur⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [mcsClearPiBoost, List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    split <;> exact htasks orig horig
  · simp only [mcsClearPiBoost]
    rw [map_tid_preserves_of_fn s.tasks _ (fun t => by split <;> rfl)]
    exact hnd
  · intro cid hc
    rcases hcur cid hc with ⟨t, ht, htid⟩
    refine ⟨if t.tid == holderTid then { t with piBoost := 0 } else t,
      List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    split <;> exact htid

theorem mcsPickBest_some_props :
    ∀ (xs : List McsTask) (acc res : McsTask),
      mcsEligible acc = true →
      mcsPickBest (some acc) xs = some res →
      (res = acc ∨ res ∈ xs) ∧
      mcsEligible res = true ∧
      mcsEffPrio acc ≤ mcsEffPrio res ∧
      (∀ t ∈ xs, mcsEligible t = true → mcsEffPrio t ≤ mcsEffPrio res)
  | [], acc, res, hacc, h => by
      simp only [mcsPickBest] at h
      cases h
      exact ⟨Or.inl rfl, hacc, Nat.le_refl _, fun _ hm => nomatch hm⟩
  | t :: rest, acc, res, hacc, h => by
      simp only [mcsPickBest] at h
      by_cases he : mcsEligible t = true
      · simp only [he, Bool.not_true, Bool.false_eq_true, ite_false] at h
        by_cases hb : mcsBetter t acc = true
        · simp only [hb, ite_true] at h
          have ih := mcsPickBest_some_props rest t res he h
          have htp : mcsEffPrio acc ≤ mcsEffPrio t := by
            unfold mcsBetter at hb
            split at hb
            · omega
            · split at hb
              · rename_i heq; simp only [beq_iff_eq] at heq; omega
              · cases hb
          refine ⟨?_, ih.2.1, Nat.le_trans htp ih.2.2.1, ?_⟩
          · rcases ih.1 with rfl | hm
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inr (List.mem_cons_of_mem _ hm)
          · intro x hx hxe
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact ih.2.2.1
            · exact ih.2.2.2 x hxr hxe
        · simp only [hb, Bool.false_eq_true, ite_false] at h
          have ih := mcsPickBest_some_props rest acc res hacc h
          have hle : mcsEffPrio t ≤ mcsEffPrio acc := by
            unfold mcsBetter at hb
            by_cases hgt : mcsEffPrio t > mcsEffPrio acc
            · simp [hgt] at hb
            · omega
          refine ⟨?_, ih.2.1, ih.2.2.1, ?_⟩
          · rcases ih.1 with rfl | hm
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hm)
          · intro x hx hxe
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact Nat.le_trans hle ih.2.2.1
            · exact ih.2.2.2 x hxr hxe
      · have hne : mcsEligible t = false := Bool.eq_false_iff.mpr he
        simp only [hne, Bool.not_false, ite_true] at h
        have ih := mcsPickBest_some_props rest acc res hacc h
        refine ⟨?_, ih.2.1, ih.2.2.1, ?_⟩
        · rcases ih.1 with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hm)
        · intro x hx hxe
          rcases List.mem_cons.mp hx with rfl | hxr
          · rw [hne] at hxe; cases hxe
          · exact ih.2.2.2 x hxr hxe

theorem mcsPickBest_none_props :
    ∀ (xs : List McsTask) (res : McsTask),
      mcsPickBest Option.none xs = some res →
      res ∈ xs ∧
      mcsEligible res = true ∧
      (∀ t ∈ xs, mcsEligible t = true → mcsEffPrio t ≤ mcsEffPrio res)
  | [], _, h => by simp [mcsPickBest] at h
  | t :: rest, res, h => by
      simp only [mcsPickBest] at h
      by_cases he : mcsEligible t = true
      · simp only [he, Bool.not_true, Bool.false_eq_true, ite_false] at h
        have hp := mcsPickBest_some_props rest t res he h
        refine ⟨?_, hp.2.1, ?_⟩
        · rcases hp.1 with rfl | hm
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ hm
        · intro x hx hxe
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hp.2.2.1
          · exact hp.2.2.2 x hxr hxe
      · have hne : mcsEligible t = false := Bool.eq_false_iff.mpr he
        simp only [hne, Bool.not_false, ite_true] at h
        have hp := mcsPickBest_none_props rest res h
        refine ⟨List.mem_cons_of_mem _ hp.1, hp.2.1, ?_⟩
        intro x hx hxe
        rcases List.mem_cons.mp hx with rfl | hxr
        · rw [hne] at hxe; cases hxe
        · exact hp.2.2 x hxr hxe

theorem mcsPickBest_none_iff :
    ∀ (xs : List McsTask),
      mcsPickBest Option.none xs = Option.none ↔ ∀ t ∈ xs, mcsEligible t = false
  | [] => by simp [mcsPickBest]
  | t :: rest => by
      simp only [mcsPickBest]
      by_cases he : mcsEligible t = true
      · simp only [he, Bool.not_true, Bool.false_eq_true, ite_false]
        have hnot : ∀ (ys : List McsTask) (acc : McsTask), mcsPickBest (some acc) ys ≠ Option.none := by
          intro ys
          induction ys with
          | nil => intro acc; simp [mcsPickBest]
          | cons y yr ih =>
              intro acc
              simp only [mcsPickBest]
              split
              · exact ih acc
              · split
                · exact ih y
                · exact ih acc
        constructor
        · intro h; exact absurd h (hnot rest t)
        · intro hall; have := hall t (List.mem_cons_self ..); rw [he] at this; cases this
      · have hne : mcsEligible t = false := Bool.eq_false_iff.mpr he
        simp only [hne, Bool.not_false, ite_true]
        rw [mcsPickBest_none_iff rest]
        constructor
        · intro hall x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hne
          · exact hall x hxr
        · intro hall x hx
          exact hall x (List.mem_cons_of_mem _ hx)

theorem mcsPickNext_some_eligible (s : McsState) (t : McsTask)
    (h : mcsPickNext s = some t) :
    t ∈ s.tasks ∧ t.runnable = true ∧ t.remaining > 0 := by
  have hp := mcsPickBest_none_props s.tasks t h
  have he := hp.2.1
  simp only [mcsEligible, Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨hp.1, he.1, he.2⟩

theorem mcsPickNext_highest_prio (s : McsState) (best : McsTask)
    (h : mcsPickNext s = some best) :
    ∀ t ∈ s.tasks, t.runnable = true → t.remaining > 0 → mcsEffPrio t ≤ mcsEffPrio best := by
  have hp := mcsPickBest_none_props s.tasks best h
  intro t ht hr hpos
  exact hp.2.2 t ht (by simp [mcsEligible, hr, hpos])

theorem mcsSchedule_preserves_inv (s : McsState) (hinv : McsStateInv s) :
    McsStateInv (mcsSchedule s) := by
  rcases hinv with ⟨htasks, hnd, _⟩
  unfold mcsSchedule
  cases hpick : mcsPickNext s with
  | none =>
      exact ⟨htasks, hnd, fun _ h => nomatch h⟩
  | some best =>
      have hmem := (mcsPickNext_some_eligible s best hpick).1
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [List.mem_map] at ht
        rcases ht with ⟨orig, horig, rfl⟩
        split <;> exact htasks orig horig
      · rw [map_tid_preserves_of_fn s.tasks _ (fun t => by split <;> rfl)]
        exact hnd
      · intro cid hc
        dsimp only at hc
        cases hc
        refine ⟨{ best with lastRun := s.schedSeq + 1 }, ?_, rfl⟩
        exact List.mem_map.mpr ⟨best, hmem, by simp⟩

theorem mcsPickNext_exhausted_never_picked (s : McsState) (bad good : McsTask)
    (hexh : bad.remaining = 0)
    (hgood : good ∈ s.tasks) (hrun : good.runnable = true) (hpos : good.remaining > 0) :
    mcsPickNext s ≠ some bad ∧ ∃ best, mcsPickNext s = some best ∧ best.remaining > 0 := by
  constructor
  · intro heq
    have hb := mcsPickNext_some_eligible s bad heq
    omega
  · cases hpick : mcsPickNext s with
    | none =>
        have hall := (mcsPickBest_none_iff s.tasks).mp hpick
        have hg := hall good hgood
        simp [mcsEligible, hrun, hpos] at hg
    | some best =>
        exact ⟨best, rfl, (mcsPickNext_some_eligible s best hpick).2.2⟩

theorem witness_mcs_budget_preemption_pi_and_maxTime :
    let hi : McsTask := { tid := 1, dom := 1, prio := 10, budget := 5, remaining := 5, period := 20, nextReplenish := 20, runnable := true }
    let med : McsTask := { tid := 3, dom := 3, prio := 7, budget := 6, remaining := 6, period := 30, nextReplenish := 30, runnable := true }
    let lo : McsTask := { tid := 2, dom := 2, prio := 5, budget := 8, remaining := 8, period := 40, nextReplenish := 40, runnable := true }
    let s0 : McsState := { now := 0, tasks := [hi, lo], current := some 1 }
    let s1 : McsState := mcsSchedule (mcsCharge s0 1 5)
    let s2 : McsState := { s1 with now := 20 }
    let s3 : McsState := mcsSchedule (mcsReplenish s2)
    let sMax : McsTask := { hi with remaining := 0, nextReplenish := maxSchedTime }
    let sNear : McsTask := { hi with remaining := 0, nextReplenish := maxSchedTime - 2 }
    let sPi0 : McsState := { now := 0, tasks := [med, lo], current := some 3 }
    let sPi1 : McsState := mcsSchedule (mcsApplyPiBoost sPi0 2 10)
    (mcsPickNext s0).map (fun t => t.tid) = some 1 ∧
    s1.current = some 2 ∧
    s3.current = some 1 ∧
    (mcsReplenishTask maxSchedTime sMax).remaining = 0 ∧
    (mcsReplenishTask (maxSchedTime - 2) sNear).remaining = 0 ∧
    (mcsPickNext sPi0).map (fun t => t.tid) = some 3 ∧
    sPi1.current = some 2 := by
  decide

theorem witness_mcs_round_robin_fairness :
    let t1 : McsTask := { tid := 1, dom := 1, prio := 5, lastRun := 0, budget := 5, remaining := 5, period := 10, nextReplenish := 10, runnable := true }
    let t2 : McsTask := { tid := 2, dom := 2, prio := 5, lastRun := 0, budget := 5, remaining := 5, period := 10, nextReplenish := 10, runnable := true }
    let s0 : McsState := { now := 0, schedSeq := 0, tasks := [t1, t2], current := Option.none }
    let s1 := mcsSchedule s0
    let s2 := mcsSchedule s1
    let s3 := mcsSchedule s2
    s1.current = some 1 ∧ s2.current = some 2 ∧ s3.current = some 1 := by
  decide

abbrev CoreId := Nat

def numCores : Nat := 64

structure McsNode where
  queued : Bool
  locked : Bool
  holding : Bool
  next : Option CoreId
deriving DecidableEq, Repr

structure McsQueueLock where
  tail : Option CoreId
  nodes : CoreId → McsNode
  waitQueue : List CoreId

def setMcsNode (f : CoreId → McsNode) (c : CoreId) (n : McsNode) : CoreId → McsNode :=
  fun k => if k = c then n else f k

def nextInList : List CoreId → CoreId → Option CoreId
  | [], _ => Option.none
  | [_], _ => Option.none
  | a :: b :: rest, c => if c = a then some b else nextInList (b :: rest) c

theorem nextInList_not_mem :
    ∀ (xs : List CoreId) (c : CoreId), c ∉ xs → nextInList xs c = Option.none
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, c, hnm => by
      have hne : c ≠ a := fun heq => hnm (by rw [heq]; exact List.mem_cons_self ..)
      have hnm' : c ∉ b :: rest := fun hm => hnm (List.mem_cons_of_mem _ hm)
      simp [nextInList, hne, nextInList_not_mem (b :: rest) c hnm']

theorem nextInList_append_singleton_of_nodup :
    ∀ (xs : List CoreId) (c x : CoreId),
      ListNodup xs →
      c ∉ xs →
      nextInList (xs ++ [c]) x =
        match xs.getLast? with
        | some p => if x = p then some c else nextInList xs x
        | Option.none => Option.none
  | [], _, _, _, _ => rfl
  | [a], c, x, _, _ => by
      simp only [List.cons_append, List.nil_append, nextInList, List.getLast?_singleton]
  | a :: b :: rest, c, x, hnd, hnm => by
      cases hnd with
      | cons hna hnd' =>
          have hnm' : c ∉ b :: rest := fun hm => hnm (List.mem_cons_of_mem _ hm)
          have hne_a : a ≠ (b :: rest).getLast (by simp) := by
            intro heq
            exact hna (heq ▸ List.getLast_mem (by simp))
          have hlast_eq : (a :: b :: rest).getLast? = some ((b :: rest).getLast (by simp)) := by
            simp [List.getLast?_eq_some_getLast]
          have hlast_sub : (b :: rest).getLast? = some ((b :: rest).getLast (by simp)) := by
            exact List.getLast?_eq_some_getLast (by simp)
          simp only [List.cons_append, nextInList, hlast_eq]
          by_cases hxa : x = a
          · subst hxa
            simp [hne_a]
          · simp only [hxa, ite_false]
            have ih := nextInList_append_singleton_of_nodup (b :: rest) c x hnd' hnm'
            rw [hlast_sub] at ih
            exact ih

theorem listNodup_append_singleton :
    ∀ (xs : List CoreId) (c : CoreId),
      ListNodup xs → c ∉ xs → ListNodup (xs ++ [c])
  | [], _, _, _ => ListNodup.cons (by intro h; cases h) ListNodup.nil
  | a :: rest, c, hnd, hnm => by
      cases hnd with
      | cons hna hnd' =>
          have hne : a ≠ c := fun heq => hnm (by rw [heq]; exact List.mem_cons_self ..)
          have hnm' : c ∉ rest := fun hm => hnm (List.mem_cons_of_mem _ hm)
          apply ListNodup.cons
          · intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hna h1
            · exact hne (List.mem_singleton.mp h2)
          · exact listNodup_append_singleton rest c hnd' hnm'

theorem listNodup_tail : ∀ (xs : List CoreId), ListNodup xs → ListNodup xs.tail
  | [], _ => ListNodup.nil
  | [_], _ => ListNodup.nil
  | _ :: b :: rest, hnd => by
      cases hnd with
      | cons _ hnd' => exact hnd'

theorem getLast?_append_singleton :
    ∀ (xs : List CoreId) (c : CoreId), (xs ++ [c]).getLast? = some c
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: rest, c => by
      simp only [List.cons_append, List.getLast?_cons_cons]
      exact getLast?_append_singleton (b :: rest) c

theorem getLast?_tail_of_two (a b : CoreId) (rest : List CoreId) :
    (a :: b :: rest).getLast? = (b :: rest).getLast? := by
  simp [List.getLast?_cons_cons]

structure McsLockInv (l : McsQueueLock) : Prop where
  queueValid : ∀ c ∈ l.waitQueue, c < numCores
  queueNodup : ListNodup l.waitQueue
  tailExact : l.tail = l.waitQueue.getLast?
  holderExact : ∀ c : CoreId, (l.nodes c).holding = true ↔ l.waitQueue.head? = some c
  lockedExact : ∀ c : CoreId, (l.nodes c).locked = true ↔ c ∈ l.waitQueue.tail
  queuedExact : ∀ c : CoreId, (l.nodes c).queued = true ↔ c ∈ l.waitQueue
  nextExact : ∀ c : CoreId, (l.nodes c).next = nextInList l.waitQueue c

def initMcsLock : McsQueueLock :=
  {
    tail := Option.none
    nodes := fun _ => { queued := false, locked := false, holding := false, next := Option.none }
    waitQueue := []
  }

def mcsAcquire (l : McsQueueLock) (c : CoreId) : Option McsQueueLock :=
  if (c < numCores) && !(l.nodes c).queued then
    match l.tail with
    | Option.none =>
        let node : McsNode := { queued := true, locked := false, holding := true, next := Option.none }
        some {
          tail := some c
          nodes := setMcsNode l.nodes c node
          waitQueue := [c]
        }
    | some prev =>
        let prevNode : McsNode := { l.nodes prev with next := some c }
        let nodes1 := setMcsNode l.nodes prev prevNode
        let node : McsNode := { queued := true, locked := true, holding := false, next := Option.none }
        some {
          tail := some c
          nodes := setMcsNode nodes1 c node
          waitQueue := l.waitQueue ++ [c]
        }
  else
    Option.none

def mcsRelease (l : McsQueueLock) (c : CoreId) : Option McsQueueLock :=
  if (c < numCores) && (l.nodes c).holding then
    match (l.nodes c).next with
    | Option.none =>
        if l.tail == some c then
          let cleared : McsNode := { queued := false, locked := false, holding := false, next := Option.none }
          some {
            tail := Option.none
            nodes := setMcsNode l.nodes c cleared
            waitQueue := []
          }
        else
          Option.none
    | some succ =>
        let cleared : McsNode := { queued := false, locked := false, holding := false, next := Option.none }
        let nodes1 := setMcsNode l.nodes c cleared
        let succNode : McsNode := { l.nodes succ with locked := false, holding := true }
        some {
          tail := l.tail
          nodes := setMcsNode nodes1 succ succNode
          waitQueue := l.waitQueue.tail
        }
  else
    Option.none

theorem initMcsLock_inv : McsLockInv initMcsLock := by
  refine ⟨?_, ListNodup.nil, rfl, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _; simp [initMcsLock]
  · intro _; simp [initMcsLock]
  · intro _; simp [initMcsLock]
  · intro _; rfl

theorem mcs_mutual_exclusion (l : McsQueueLock) (c1 c2 : CoreId)
    (hinv : McsLockInv l)
    (h1 : (l.nodes c1).holding = true) (h2 : (l.nodes c2).holding = true) :
    c1 = c2 := by
  have hh1 := (hinv.holderExact c1).mp h1
  have hh2 := (hinv.holderExact c2).mp h2
  rw [hh1] at hh2
  exact Option.some.inj hh2

theorem mcs_waiter_spins_locally (l : McsQueueLock) (c : CoreId)
    (hinv : McsLockInv l) (hwait : c ∈ l.waitQueue.tail) :
    (l.nodes c).locked = true ∧ (l.nodes c).holding = false := by
  refine ⟨(hinv.lockedExact c).mpr hwait, ?_⟩
  cases hq : l.waitQueue with
  | nil => simp [hq] at hwait
  | cons hd tl =>
      simp only [hq, List.tail_cons] at hwait
      have hnd := hinv.queueNodup
      rw [hq] at hnd
      cases hnd with
      | cons hnh _ =>
          have hne : c ≠ hd := fun heq => hnh (heq ▸ hwait)
          cases hh : (l.nodes c).holding with
          | false => rfl
          | true =>
              have hhd := (hinv.holderExact c).mp hh
              simp [hq] at hhd
              exact absurd hhd.symm hne

theorem mcsAcquire_rejects_oob_core (l : McsQueueLock) (c : CoreId) (hoob : c ≥ numCores) :
    mcsAcquire l c = Option.none := by
  have hlt : ¬(c < numCores) := Nat.not_lt_of_ge hoob
  simp [mcsAcquire, hlt]

theorem mcsAcquire_rejects_already_queued (l : McsQueueLock) (c : CoreId)
    (hq : (l.nodes c).queued = true) :
    mcsAcquire l c = Option.none := by
  simp [mcsAcquire, hq]

theorem mcsAcquire_empty_grants_immediately (l : McsQueueLock) (l' : McsQueueLock) (c : CoreId)
    (htail : l.tail = Option.none) (hacq : mcsAcquire l c = some l') :
    (l'.nodes c).holding = true ∧ (l'.nodes c).locked = false ∧
    l'.tail = some c ∧ l'.waitQueue = [c] := by
  unfold mcsAcquire at hacq
  split at hacq
  · rw [htail] at hacq
    cases hacq
    simp [setMcsNode]
  · cases hacq

theorem mcsAcquire_contended_spins_on_own_flag (l l' : McsQueueLock) (prev c : CoreId)
    (htail : l.tail = some prev) (hinv : McsLockInv l)
    (hacq : mcsAcquire l c = some l') :
    (l'.nodes c).locked = true ∧
    (l'.nodes c).holding = false ∧
    (l'.nodes prev).next = some c ∧
    l'.tail = some c ∧
    ∀ other : CoreId, other ≠ c → (l'.nodes other).locked = (l.nodes other).locked ∧
      (l'.nodes other).holding = (l.nodes other).holding := by
  unfold mcsAcquire at hacq
  split at hacq
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    rw [htail] at hacq
    cases hacq
    have hprevMem : prev ∈ l.waitQueue := by
      have ht := hinv.tailExact
      rw [htail] at ht
      exact List.mem_of_getLast? ht.symm
    have hcNotMem : c ∉ l.waitQueue := by
      intro hm; have := (hinv.queuedExact c).mpr hm; rw [hg.2] at this; cases this
    have hne : prev ≠ c := fun heq => hcNotMem (heq ▸ hprevMem)
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · simp [setMcsNode]
    · simp [setMcsNode]
    · simp [setMcsNode, hne]
    · intro other ho
      simp only [setMcsNode, ho, ite_false]
      by_cases hop : other = prev
      · subst hop; simp
      · simp [hop]
  · cases hacq

theorem mcsAcquire_preserves_inv (l l' : McsQueueLock) (c : CoreId)
    (hinv : McsLockInv l) (hacq : mcsAcquire l c = some l') :
    McsLockInv l' := by
  unfold mcsAcquire at hacq
  split at hacq
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    rcases hg with ⟨hlt, hnq⟩
    have hcNotMem : c ∉ l.waitQueue := fun hm => by
      have := (hinv.queuedExact c).mpr hm; rw [hnq] at this; cases this
    cases htail : l.tail with
    | none =>
        rw [htail] at hacq
        cases hacq
        have hemp : l.waitQueue = [] := by
          have ht := hinv.tailExact
          rw [htail] at ht
          cases hq : l.waitQueue with
          | nil => rfl
          | cons a rest =>
              rw [hq] at ht
              have hne : (a :: rest) ≠ [] := List.cons_ne_nil a rest
              rw [List.getLast?_eq_some_getLast hne] at ht
              cases ht
        refine ⟨?_, ListNodup.cons (by simp) ListNodup.nil, rfl, ?_, ?_, ?_, ?_⟩
        · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hlt
        · intro x
          dsimp only [setMcsNode]
          by_cases hxc : x = c
          · subst hxc; simp
          · simp only [hxc, ite_false, List.head?_cons, Option.some.injEq, Ne.symm hxc, iff_false]
            have hh := hinv.holderExact x
            rw [hemp] at hh
            intro ht; have := hh.mp ht; cases this
        · intro x
          dsimp only [setMcsNode]
          by_cases hxc : x = c
          · subst hxc; simp
          · simp only [hxc, ite_false, List.tail_cons, List.not_mem_nil, iff_false]
            have hl := hinv.lockedExact x
            rw [hemp] at hl
            intro ht; have := hl.mp ht; cases this
        · intro x
          dsimp only [setMcsNode]
          by_cases hxc : x = c
          · subst hxc; simp
          · simp only [hxc, ite_false, List.mem_singleton, iff_false]
            have hq := hinv.queuedExact x
            rw [hemp] at hq
            intro ht; have := hq.mp ht; cases this
        · intro x
          dsimp only [setMcsNode]
          by_cases hxc : x = c
          · subst hxc; simp [nextInList]
          · simp only [hxc, ite_false, nextInList]
            rw [hinv.nextExact x, hemp]; rfl
    | some prev =>
        rw [htail] at hacq
        cases hacq
        have hlast : l.waitQueue.getLast? = some prev := htail ▸ hinv.tailExact.symm
        have hprevMem : prev ∈ l.waitQueue := List.mem_of_getLast? hlast
        have hne_prev_c : prev ≠ c := fun heq => hcNotMem (heq ▸ hprevMem)
        have hnonempty : l.waitQueue ≠ [] := by
          intro hemp; rw [hemp] at hlast; cases hlast
        refine ⟨?_, listNodup_append_singleton l.waitQueue c hinv.queueNodup hcNotMem,
          (getLast?_append_singleton l.waitQueue c).symm, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | heq
          · exact hinv.queueValid x hm
          · subst heq; exact hlt
        · intro x
          dsimp only [setMcsNode]
          have hhead : (l.waitQueue ++ [c]).head? = l.waitQueue.head? := by
            cases hq : l.waitQueue with
            | nil => exact absurd hq hnonempty
            | cons a rest => rfl
          rw [hhead]
          by_cases hxc : x = c
          · subst hxc
            simp only [ite_true, Bool.false_eq_true, false_iff]
            intro hh
            exact hcNotMem (List.mem_of_head? hh)
          · simp only [hxc, ite_false]
            by_cases hxp : x = prev
            · simp [hxp, hinv.holderExact prev]
            · simp [hxp, hinv.holderExact x]
        · intro x
          dsimp only [setMcsNode]
          have htl : (l.waitQueue ++ [c]).tail = l.waitQueue.tail ++ [c] := by
            cases hq : l.waitQueue with
            | nil => exact absurd hq hnonempty
            | cons a rest => rfl
          rw [htl]
          by_cases hxc : x = c
          · subst hxc; simp
          · simp only [hxc, ite_false, List.mem_append, List.mem_singleton, or_false]
            by_cases hxp : x = prev
            · simp [hxp, hinv.lockedExact prev]
            · simp [hxp, hinv.lockedExact x]
        · intro x
          dsimp only [setMcsNode]
          by_cases hxc : x = c
          · subst hxc; simp
          · simp only [hxc, ite_false, List.mem_append, List.mem_singleton, or_false]
            by_cases hxp : x = prev
            · simp [hxp, hinv.queuedExact prev]
            · simp [hxp, hinv.queuedExact x]
        · intro x
          dsimp only [setMcsNode]
          rw [nextInList_append_singleton_of_nodup l.waitQueue c x hinv.queueNodup hcNotMem, hlast]
          dsimp only
          by_cases hxc : x = c
          · simp [hxc, Ne.symm hne_prev_c, nextInList_not_mem l.waitQueue c hcNotMem]
          · simp only [hxc, ite_false]
            by_cases hxp : x = prev
            · simp [hxp]
            · simp [hxp, hinv.nextExact x]
  · cases hacq

theorem mcsRelease_rejects_non_holder (l : McsQueueLock) (c : CoreId)
    (hnh : (l.nodes c).holding = false) :
    mcsRelease l c = Option.none := by
  simp [mcsRelease, hnh]

theorem mcsRelease_sole_holder_clears_tail (l l' : McsQueueLock) (c : CoreId)
    (hnext : (l.nodes c).next = Option.none)
    (hrel : mcsRelease l c = some l') :
    l'.tail = Option.none ∧ l'.waitQueue = [] ∧ (l'.nodes c).holding = false := by
  unfold mcsRelease at hrel
  split at hrel
  · rw [hnext] at hrel
    dsimp only at hrel
    by_cases ht : (l.tail == some c) = true
    · simp only [ht, ite_true] at hrel
      cases hrel; simp [setMcsNode]
    · simp [ht] at hrel
  · cases hrel

theorem mcsRelease_transfers_to_fifo_successor (l l' : McsQueueLock) (c succ : CoreId)
    (hinv : McsLockInv l)
    (hnext : (l.nodes c).next = some succ)
    (hrel : mcsRelease l c = some l') :
    (l'.nodes c).holding = false ∧
    (l'.nodes c).queued = false ∧
    (l'.nodes succ).holding = true ∧
    (l'.nodes succ).locked = false ∧
    l'.waitQueue = l.waitQueue.tail ∧
    (∀ w ∈ l'.waitQueue.tail, (l'.nodes w).locked = true ∧ (l'.nodes w).queued = true) := by
  unfold mcsRelease at hrel
  split at hrel
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rw [hnext] at hrel
    cases hrel
    have hhead : l.waitQueue.head? = some c := (hinv.holderExact c).mp hg.2
    have hnx := hinv.nextExact c
    rw [hnext] at hnx
    have hq_shape : ∃ rest, l.waitQueue = c :: succ :: rest := by
      cases hq : l.waitQueue with
      | nil => rw [hq] at hhead; cases hhead
      | cons a tl =>
          rw [hq] at hhead; cases hhead
          cases tl with
          | nil => rw [hq] at hnx; cases hnx
          | cons b rest =>
              rw [hq] at hnx
              simp [nextInList] at hnx
              exact ⟨rest, by rw [hnx]⟩
    rcases hq_shape with ⟨rest, hq⟩
    have hnd := hinv.queueNodup
    rw [hq] at hnd
    cases hnd with
    | cons hnc hnd_sr =>
        cases hnd_sr with
        | cons hns _ =>
            have hne_cs : succ ≠ c := fun heq => hnc (by rw [heq]; exact List.mem_cons_self ..)
            refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
            · simp [setMcsNode, Ne.symm hne_cs]
            · simp [setMcsNode, Ne.symm hne_cs]
            · simp [setMcsNode]
            · simp [setMcsNode]
            · intro w hw
              simp only [hq, List.tail_cons] at hw
              have hne_ws : w ≠ succ := fun heq => hns (heq ▸ hw)
              have hne_wc : w ≠ c := fun heq => hnc (List.mem_cons_of_mem _ (heq ▸ hw))
              have hmem_tl : w ∈ l.waitQueue.tail := by
                rw [hq, List.tail_cons]; exact List.mem_cons_of_mem _ hw
              have hmem_all : w ∈ l.waitQueue := List.mem_of_mem_tail hmem_tl
              simp [setMcsNode, hne_ws, hne_wc,
                (hinv.lockedExact w).mpr hmem_tl, (hinv.queuedExact w).mpr hmem_all]
  · cases hrel

theorem mcsRelease_preserves_inv (l l' : McsQueueLock) (c : CoreId)
    (hinv : McsLockInv l) (hrel : mcsRelease l c = some l') :
    McsLockInv l' := by
  unfold mcsRelease at hrel
  split at hrel
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have hhead : l.waitQueue.head? = some c := (hinv.holderExact c).mp hg.2
    cases hn : (l.nodes c).next with
    | none =>
        rw [hn] at hrel
        dsimp only at hrel
        by_cases ht : (l.tail == some c) = true
        · simp only [ht, ite_true] at hrel
          cases hrel
          have hnx := hinv.nextExact c
          rw [hn] at hnx
          have hq_eq : l.waitQueue = [c] := by
            cases hq : l.waitQueue with
            | nil => rw [hq] at hhead; cases hhead
            | cons a tl =>
                rw [hq] at hhead; cases hhead
                cases tl with
                | nil => rfl
                | cons b rest => rw [hq] at hnx; simp [nextInList] at hnx
          refine ⟨?_, ListNodup.nil, rfl, ?_, ?_, ?_, ?_⟩
          · intro _ hm; cases hm
          · intro x
            dsimp only [setMcsNode]
            by_cases hxc : x = c
            · subst hxc; simp
            · simp only [hxc, ite_false, List.head?_nil, reduceCtorEq, iff_false]
              intro hh
              have := (hinv.holderExact x).mp hh
              rw [hq_eq] at this; simp at this; exact hxc this.symm
          · intro x
            dsimp only [setMcsNode]
            by_cases hxc : x = c
            · subst hxc; simp
            · simp only [hxc, ite_false, List.tail_nil, List.not_mem_nil, iff_false]
              intro hl
              have := (hinv.lockedExact x).mp hl
              rw [hq_eq] at this; cases this
          · intro x
            dsimp only [setMcsNode]
            by_cases hxc : x = c
            · subst hxc; simp
            · simp only [hxc, ite_false, List.not_mem_nil, iff_false]
              intro hm
              have := (hinv.queuedExact x).mp hm
              rw [hq_eq] at this; simp at this; exact hxc this
          · intro x
            dsimp only [setMcsNode]
            by_cases hxc : x = c
            · subst hxc; simp [nextInList]
            · simp only [hxc, ite_false, nextInList]
              rw [hinv.nextExact x, hq_eq]; rfl
        · simp [ht] at hrel
    | some succ =>
        rw [hn] at hrel
        cases hrel
        have hnx := hinv.nextExact c
        rw [hn] at hnx
        have hq_shape : ∃ rest, l.waitQueue = c :: succ :: rest := by
          cases hq : l.waitQueue with
          | nil => rw [hq] at hhead; cases hhead
          | cons a tl =>
              rw [hq] at hhead; cases hhead
              cases tl with
              | nil => rw [hq] at hnx; cases hnx
              | cons b rest =>
                  rw [hq] at hnx; simp [nextInList] at hnx
                  exact ⟨rest, by rw [hnx]⟩
        rcases hq_shape with ⟨rest, hq⟩
        have hnd := hinv.queueNodup
        rw [hq] at hnd
        cases hnd with
        | cons hnc hnd_sr =>
            cases hnd_sr with
            | cons hns hnd_r =>
                have hne_sc : succ ≠ c := fun heq => hnc (by rw [heq]; exact List.mem_cons_self ..)
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro x hx; rw [hq, List.tail_cons] at hx
                  exact hinv.queueValid x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
                · rw [hq, List.tail_cons]; exact ListNodup.cons hns hnd_r
                · rw [hq, List.tail_cons, hinv.tailExact, hq, getLast?_tail_of_two]
                · intro x
                  rw [hq, List.tail_cons]
                  dsimp only [setMcsNode]
                  by_cases hxs : x = succ
                  · subst hxs; simp
                  · simp only [hxs, ite_false, List.head?_cons, Option.some.injEq, Ne.symm hxs, iff_false]
                    by_cases hxc : x = c
                    · subst hxc; simp
                    · simp only [hxc, ite_false]
                      intro hh
                      have := (hinv.holderExact x).mp hh
                      rw [hq] at this; simp at this; exact hxc this.symm
                · intro x
                  rw [hq, List.tail_cons, List.tail_cons]
                  dsimp only [setMcsNode]
                  by_cases hxs : x = succ
                  · subst hxs; simp [hns]
                  · simp only [hxs, ite_false]
                    by_cases hxc : x = c
                    · rw [hxc]; simp [show c ∉ rest from fun hm => hnc (List.mem_cons_of_mem _ hm)]
                    · simp only [hxc, ite_false]
                      rw [hinv.lockedExact x, hq, List.tail_cons]
                      simp [hxs]
                · intro x
                  rw [hq, List.tail_cons]
                  dsimp only [setMcsNode]
                  by_cases hxs : x = succ
                  · rw [hxs]
                    have hsq : (l.nodes succ).queued = true :=
                      (hinv.queuedExact succ).mpr (by rw [hq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
                    simp [hsq]
                  · simp only [hxs, ite_false]
                    by_cases hxc : x = c
                    · subst hxc; simp [hnc]
                    · simp only [hxc, ite_false]
                      rw [hinv.queuedExact x, hq]
                      simp [hxc]
                · intro x
                  rw [hq, List.tail_cons]
                  dsimp only [setMcsNode]
                  by_cases hxs : x = succ
                  · rw [hxs]
                    have hsucc_nx := hinv.nextExact succ
                    rw [hq] at hsucc_nx
                    simp only [nextInList, hne_sc, ite_false] at hsucc_nx
                    simp [hsucc_nx]
                  · simp only [hxs, ite_false]
                    by_cases hxc : x = c
                    · rw [hxc]
                      simp [nextInList_not_mem (succ :: rest) c hnc]
                    · simp only [hxc, ite_false]
                      have hx_nx := hinv.nextExact x
                      rw [hq] at hx_nx
                      simp only [nextInList, hxc, ite_false] at hx_nx
                      exact hx_nx
  · cases hrel

theorem witness_mcs_3core_fifo_handoff :
    ∃ l1 l2 l3 l4 l5 l6,
      mcsAcquire initMcsLock 0 = some l1 ∧
      mcsAcquire l1 1 = some l2 ∧
      mcsAcquire l2 2 = some l3 ∧
      mcsAcquire l3 2 = Option.none ∧
      mcsRelease l3 2 = Option.none ∧
      (l3.nodes 0).holding = true ∧
      (l3.nodes 1).locked = true ∧
      (l3.nodes 2).locked = true ∧
      mcsRelease l3 0 = some l4 ∧
      (l4.nodes 1).holding = true ∧
      (l4.nodes 1).locked = false ∧
      (l4.nodes 2).locked = true ∧
      mcsRelease l4 1 = some l5 ∧
      (l5.nodes 2).holding = true ∧
      mcsRelease l5 2 = some l6 ∧
      l6.tail = Option.none := by
  refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive McsPhase where
  | idle
  | linking (prev : CoreId)
  | queuedSpin
  | holding
  | releasingCheckTail
deriving DecidableEq, Repr

structure McsSplitNode where
  phase : McsPhase
  locked : Bool
  next : Option CoreId
deriving DecidableEq, Repr

structure McsSplitLock where
  tail : Option CoreId
  nodes : CoreId → McsSplitNode
  queue : List CoreId

def setSplitNode (f : CoreId → McsSplitNode) (c : CoreId) (n : McsSplitNode) :
    CoreId → McsSplitNode :=
  fun k => if k = c then n else f k

def mcsIsHoldingPhase : McsPhase → Bool
  | .holding => true
  | .releasingCheckTail => true
  | _ => false

def initMcsSplitLock : McsSplitLock :=
  {
    tail := Option.none
    nodes := fun _ => { phase := .idle, locked := false, next := Option.none }
    queue := []
  }

def mcsAcqSwpal (l : McsSplitLock) (c : CoreId) : Option McsSplitLock :=
  if (c < numCores) && ((l.nodes c).phase == .idle) then
    match l.tail with
    | Option.none =>
        some {
          tail := some c
          nodes := setSplitNode l.nodes c { phase := .holding, locked := false, next := Option.none }
          queue := [c]
        }
    | some prev =>
        some {
          tail := some c
          nodes := setSplitNode l.nodes c { phase := .linking prev, locked := true, next := Option.none }
          queue := l.queue ++ [c]
        }
  else
    Option.none

def mcsAcqLinkPrev (l : McsSplitLock) (c : CoreId) : Option McsSplitLock :=
  match (l.nodes c).phase with
  | .linking prev =>
      let nodes1 := setSplitNode l.nodes prev { l.nodes prev with next := some c }
      let nodes2 := setSplitNode nodes1 c { l.nodes c with phase := .queuedSpin }
      some { l with nodes := nodes2 }
  | _ => Option.none

def mcsRelReadNextNone (l : McsSplitLock) (c : CoreId) : Option McsSplitLock :=
  if (l.nodes c).phase == .holding && (l.nodes c).next.isNone then
    some { l with nodes := setSplitNode l.nodes c { l.nodes c with phase := .releasingCheckTail } }
  else
    Option.none

def mcsRelCasalTail (l : McsSplitLock) (c : CoreId) : Option McsSplitLock :=
  if (l.nodes c).phase == .releasingCheckTail then
    if l.tail == some c then
      some {
        tail := Option.none
        nodes := setSplitNode l.nodes c { phase := .idle, locked := false, next := Option.none }
        queue := []
      }
    else
      some {
        l with
        nodes := setSplitNode l.nodes c { l.nodes c with phase := .holding }
      }
  else
    Option.none

def mcsRelHandoff (l : McsSplitLock) (c succ : CoreId) : Option McsSplitLock :=
  if mcsIsHoldingPhase (l.nodes c).phase && ((l.nodes c).next == some succ) then
    let nodes1 := setSplitNode l.nodes c { phase := .idle, locked := false, next := Option.none }
    let nodes2 := setSplitNode nodes1 succ { l.nodes succ with phase := .holding, locked := false }
    some {
      tail := l.tail
      nodes := nodes2
      queue := l.queue.tail
    }
  else
    Option.none

private theorem nextInList_mem_left :
    ∀ (xs : List CoreId) (k s : CoreId), nextInList xs k = some s → k ∈ xs
  | [], _, _, hk => nomatch hk
  | [_], _, _, hk => nomatch hk
  | a :: b :: rest, k, s, hk => by
      simp only [nextInList] at hk
      by_cases hka : k = a
      · subst hka; exact List.mem_cons_self ..
      · simp only [hka, ite_false] at hk
        exact List.mem_cons_of_mem _ (nextInList_mem_left (b :: rest) k s hk)

private theorem nextInList_mem_right_tail :
    ∀ (xs : List CoreId) (k s : CoreId), nextInList xs k = some s → s ∈ xs.tail
  | [], _, _, hk => nomatch hk
  | [_], _, _, hk => nomatch hk
  | _ :: b :: rest, k, s, hk => by
      simp only [nextInList] at hk
      split at hk
      · cases hk; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (nextInList_mem_right_tail (b :: rest) k s hk)

private theorem nextInList_mem_right :
    ∀ (xs : List CoreId) (k s : CoreId), nextInList xs k = some s → s ∈ xs :=
  fun xs k s hk => List.mem_of_mem_tail (nextInList_mem_right_tail xs k s hk)

private theorem nextInList_not_self :
    ∀ (xs : List CoreId) (k : CoreId), ListNodup xs → nextInList xs k ≠ some k
  | [], _, _ => by simp [nextInList]
  | [_], _, _ => by simp [nextInList]
  | a :: b :: rest, k, hnd => by
      cases hnd with
      | cons hna hnd_b =>
          simp only [nextInList]
          by_cases hka : k = a
          · subst hka
            simp only [ite_true]
            intro hab; cases hab
            exact hna (List.mem_cons_self ..)
          · simp only [hka, ite_false]
            exact nextInList_not_self (b :: rest) k hnd_b

private theorem nextInList_no_two_cycle :
    ∀ (xs : List CoreId) (a b : CoreId),
      ListNodup xs → nextInList xs a = some b → nextInList xs b ≠ some a
  | [], _, _, _, hab => nomatch hab
  | [_], _, _, _, hab => nomatch hab
  | u :: v :: vs, a, b, hnd, hab => by
      intro hba
      cases hnd with
      | cons hnu hnd_v =>
          simp only [nextInList] at hab hba
          by_cases hau : a = u
          · subst hau
            simp only [ite_true, Option.some.injEq] at hab
            subst hab
            have hva : v ≠ a := fun he => hnu (he ▸ List.mem_cons_self ..)
            simp only [hva, ite_false] at hba
            exact hnu (nextInList_mem_right (v :: vs) v a hba)
          · simp only [hau, ite_false] at hab
            by_cases hbu : b = u
            · subst hbu
              exact hnu (nextInList_mem_right (v :: vs) a b hab)
            · simp only [hbu, ite_false] at hba
              exact nextInList_no_two_cycle (v :: vs) a b hnd_v hab hba

private theorem nextInList_getLast_none :
    ∀ (xs : List CoreId) (p : CoreId),
      ListNodup xs → xs.getLast? = some p → nextInList xs p = Option.none
  | [], _, _, hl => nomatch hl
  | [_], _, _, _ => rfl
  | a :: b :: rest, p, hnd, hl => by
      cases hnd with
      | cons hna hnd_b =>
          simp only [List.getLast?_cons_cons] at hl
          have hpm : p ∈ b :: rest := List.mem_of_getLast? hl
          have hpa : p ≠ a := fun he => hna (he ▸ hpm)
          simp only [nextInList, hpa, ite_false]
          exact nextInList_getLast_none (b :: rest) p hnd_b hl

private theorem nextInList_det (xs : List CoreId) (k a b : CoreId)
    (ha : nextInList xs k = some a) (hb : nextInList xs k = some b) : a = b := by
  rw [ha] at hb
  exact Option.some.inj hb

structure McsSplitInv (l : McsSplitLock) : Prop where
  queueValid : ∀ c ∈ l.queue, c < numCores
  queueNodup : ListNodup l.queue
  tailExact : l.tail = l.queue.getLast?
  holderExact : ∀ c : CoreId, mcsIsHoldingPhase (l.nodes c).phase = true ↔ l.queue.head? = some c
  idleExact : ∀ c : CoreId, (l.nodes c).phase = .idle ↔ c ∉ l.queue
  linkExact : ∀ c prev : CoreId, (l.nodes c).phase = .linking prev →
    nextInList l.queue prev = some c ∧ (l.nodes prev).next = Option.none ∧ c ∈ l.queue.tail
  nextLink : ∀ c : CoreId,
    (l.nodes c).next = nextInList l.queue c ∨
    (∃ succ : CoreId, nextInList l.queue c = some succ ∧
      (l.nodes c).next = Option.none ∧ (l.nodes succ).phase = .linking c)
  checkTailTailEq : ∀ c : CoreId, (l.nodes c).phase = .releasingCheckTail →
    l.tail = some c → (l.nodes c).next = Option.none

theorem initMcsSplitLock_inv : McsSplitInv initMcsSplitLock := by
  refine {
    queueValid := fun _ h => nomatch h
    queueNodup := ListNodup.nil
    tailExact := rfl
    holderExact := fun _ => by simp [initMcsSplitLock, mcsIsHoldingPhase]
    idleExact := fun _ => by simp [initMcsSplitLock]
    linkExact := fun _ _ h => nomatch h
    nextLink := fun _ => Or.inl rfl
    checkTailTailEq := fun _ h _ => nomatch h
  }

theorem mcsSplit_mutual_exclusion (l : McsSplitLock) (c1 c2 : CoreId)
    (hinv : McsSplitInv l)
    (h1 : mcsIsHoldingPhase (l.nodes c1).phase = true)
    (h2 : mcsIsHoldingPhase (l.nodes c2).phase = true) :
    c1 = c2 := by
  have hh1 := (hinv.holderExact c1).mp h1
  have hh2 := (hinv.holderExact c2).mp h2
  rw [hh1] at hh2
  exact Option.some.inj hh2

theorem mcsAcqSwpal_preserves_inv (l l' : McsSplitLock) (c : CoreId)
    (hinv : McsSplitInv l) (h : mcsAcqSwpal l c = some l') :
    McsSplitInv l' := by
  unfold mcsAcqSwpal at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hlt, hidle⟩
    have hcNotMem : c ∉ l.queue := (hinv.idleExact c).mp hidle
    cases htail : l.tail with
    | none =>
        rw [htail] at h
        cases h
        have hemp : l.queue = [] := by
          have ht := hinv.tailExact
          rw [htail] at ht
          cases hq : l.queue with
          | nil => rfl
          | cons a rest =>
              rw [hq] at ht
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a rest)] at ht
              cases ht
        refine {
          queueValid := fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; exact hlt
          queueNodup := ListNodup.cons (by simp) ListNodup.nil
          tailExact := rfl
          holderExact := fun x => by
            dsimp only [setSplitNode]
            by_cases hxc : x = c
            · subst hxc; simp [mcsIsHoldingPhase]
            · simp only [hxc, ite_false, List.head?_cons, Option.some.injEq, Ne.symm hxc, iff_false]
              have hh := hinv.holderExact x
              rw [hemp] at hh
              intro ht; cases hh.mp ht
          idleExact := fun x => by
            dsimp only [setSplitNode]
            by_cases hxc : x = c
            · subst hxc; simp
            · simp [hxc, hinv.idleExact x, hemp]
          linkExact := fun x prev hx => by
            dsimp only [setSplitNode] at hx
            by_cases hxc : x = c
            · rw [hxc] at hx; simp at hx
            · simp only [hxc, ite_false] at hx
              have hmem := (hinv.linkExact x prev hx).2.2
              rw [hemp] at hmem; cases hmem
          nextLink := fun x => by
            dsimp only [setSplitNode]
            by_cases hxc : x = c
            · rw [hxc]; exact Or.inl (by simp [nextInList])
            · simp only [hxc, ite_false, nextInList]
              rcases hinv.nextLink x with hn | ⟨succ, hns, _, _⟩
              · rw [hemp] at hn; exact Or.inl hn
              · rw [hemp] at hns; cases hns
          checkTailTailEq := fun x hx _ => by
            dsimp only [setSplitNode] at hx
            by_cases hxc : x = c
            · rw [hxc] at hx; simp at hx
            · simp only [hxc, ite_false] at hx
              have hmem := List.mem_of_head? ((hinv.holderExact x).mp (by simp [hx, mcsIsHoldingPhase]))
              rw [hemp] at hmem; cases hmem
        }
    | some prev =>
        rw [htail] at h
        cases h
        have hlast : l.queue.getLast? = some prev := htail ▸ hinv.tailExact.symm
        have hprevMem : prev ∈ l.queue := List.mem_of_getLast? hlast
        have hne_prev_c : prev ≠ c := fun heq => hcNotMem (heq ▸ hprevMem)
        have hnonempty : l.queue ≠ [] := fun hemp => by rw [hemp] at hlast; cases hlast
        have hprev_last_none : nextInList l.queue prev = Option.none :=
          nextInList_getLast_none l.queue prev hinv.queueNodup hlast
        have hprev_nx_none : (l.nodes prev).next = Option.none := by
          rcases hinv.nextLink prev with hn | ⟨_, hns, _, _⟩
          · rw [hn, hprev_last_none]
          · rw [hprev_last_none] at hns; cases hns
        have htail_mem : c ∈ (l.queue ++ [c]).tail := by
          cases hq : l.queue with
          | nil => exact absurd hq hnonempty
          | cons _ _ => simp
        refine {
          queueValid := fun x hx => by
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hm | heq
            · exact hinv.queueValid x hm
            · subst heq; exact hlt
          queueNodup := listNodup_append_singleton l.queue c hinv.queueNodup hcNotMem
          tailExact := (getLast?_append_singleton l.queue c).symm
          holderExact := fun x => by
            have hhead : (l.queue ++ [c]).head? = l.queue.head? := by
              cases hq : l.queue with
              | nil => exact absurd hq hnonempty
              | cons _ _ => rfl
            rw [hhead]
            dsimp only [setSplitNode]
            by_cases hxc : x = c
            · rw [hxc]
              simp only [ite_true, mcsIsHoldingPhase, Bool.false_eq_true, false_iff]
              intro hh; exact hcNotMem (List.mem_of_head? hh)
            · simp only [hxc, ite_false]
              exact hinv.holderExact x
          idleExact := fun x => by
            dsimp only [setSplitNode]
            by_cases hxc : x = c
            · rw [hxc]; simp
            · simp only [hxc, ite_false, List.mem_append, List.mem_singleton, or_false]
              exact hinv.idleExact x
          linkExact := fun x p hx => by
            dsimp only [setSplitNode] at hx
            by_cases hxc : x = c
            · rw [hxc] at hx
              simp only [ite_true, McsPhase.linking.injEq] at hx
              subst hx
              refine ⟨?_, ?_, ?_⟩
              · rw [nextInList_append_singleton_of_nodup l.queue c prev hinv.queueNodup hcNotMem, hlast]
                simp [hxc]
              · simp [setSplitNode, hne_prev_c, hprev_nx_none]
              · simp [hxc, htail_mem]
            · simp only [hxc, ite_false] at hx
              have hlk := hinv.linkExact x p hx
              have hpne_prev : p ≠ prev := fun heq => by
                rw [heq, hprev_last_none] at hlk; cases hlk.1
              have hpne_c : p ≠ c := fun heq =>
                hcNotMem (nextInList_mem_left l.queue c x (heq ▸ hlk.1))
              refine ⟨?_, by simp [setSplitNode, hpne_c, hlk.2.1], ?_⟩
              · rw [nextInList_append_singleton_of_nodup l.queue c p hinv.queueNodup hcNotMem, hlast]
                simp [hpne_prev, hlk.1]
              · cases hq : l.queue with
                | nil => exact absurd hq hnonempty
                | cons a rest =>
                    have hm := hlk.2.2; rw [hq, List.tail_cons] at hm
                    simp [hm]
          nextLink := fun x => by
            dsimp only [setSplitNode]
            rw [nextInList_append_singleton_of_nodup l.queue c x hinv.queueNodup hcNotMem, hlast]
            dsimp only
            by_cases hxc : x = c
            · rw [hxc]
              exact Or.inl (by simp [Ne.symm hne_prev_c, nextInList_not_mem l.queue c hcNotMem])
            · simp only [hxc, ite_false]
              by_cases hxp : x = prev
              · rw [hxp]
                exact Or.inr ⟨c, by simp, hprev_nx_none, by simp⟩
              · simp only [hxp, ite_false]
                rcases hinv.nextLink x with hn | ⟨succ, hns, hnn, hsp⟩
                · exact Or.inl hn
                · have hsc : succ ≠ c := fun heq =>
                    hcNotMem (nextInList_mem_right l.queue x c (heq ▸ hns))
                  exact Or.inr ⟨succ, hns, hnn, by simp [hsc, hsp]⟩
          checkTailTailEq := fun x hx htx => by
            dsimp only at htx
            have hxc : x = c := Option.some.inj htx.symm
            rw [hxc] at hx
            simp [setSplitNode] at hx
        }
  · cases h

theorem mcsAcqLinkPrev_preserves_inv (l l' : McsSplitLock) (c : CoreId)
    (hinv : McsSplitInv l) (h : mcsAcqLinkPrev l c = some l') :
    McsSplitInv l' := by
  unfold mcsAcqLinkPrev at h
  cases hph : (l.nodes c).phase with
  | linking prev =>
      rw [hph] at h
      cases h
      have hlk := hinv.linkExact c prev hph
      have hne_pc : prev ≠ c := fun heq =>
        nextInList_not_self l.queue prev hinv.queueNodup (heq ▸ hlk.1)
      have hprev_not_tail : l.tail ≠ some prev := fun ht => by
        have hlast : l.queue.getLast? = some prev := ht ▸ hinv.tailExact.symm
        have hn := nextInList_getLast_none l.queue prev hinv.queueNodup hlast
        rw [hlk.1] at hn; cases hn
      refine {
        queueValid := hinv.queueValid
        queueNodup := hinv.queueNodup
        tailExact := hinv.tailExact
        holderExact := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc
            simp only [ite_true, mcsIsHoldingPhase, Bool.false_eq_true, false_iff]
            intro hh
            have h1 := (hinv.holderExact x).mpr hh
            simp [hph, mcsIsHoldingPhase] at h1
          · by_cases hxp : x = prev
            · subst hxp; simp [hxc, hinv.holderExact x]
            · simp [hxc, hxp, hinv.holderExact x]
        idleExact := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc; simp [List.mem_of_mem_tail hlk.2.2]
          · by_cases hxp : x = prev
            · subst hxp; simp [hxc, hinv.idleExact x]
            · simp [hxc, hxp, hinv.idleExact x]
        linkExact := fun x p hx => by
          dsimp only [setSplitNode] at hx
          by_cases hxc : x = c
          · subst hxc; simp at hx
          · have hx_old : (l.nodes x).phase = .linking p := by
              by_cases hxp : x = prev
              · subst hxp; simp [hxc] at hx; exact hx
              · simp [hxc, hxp] at hx; exact hx
            have hlkX := hinv.linkExact x p hx_old
            have hp_ne_prev : p ≠ prev := fun heq =>
              hxc (nextInList_det l.queue prev x c (heq ▸ hlkX.1) hlk.1)
            refine ⟨hlkX.1, ?_, hlkX.2.2⟩
            dsimp only [setSplitNode]
            by_cases hpc : p = c
            · subst hpc
              exact by
                have heq_n : (if p = p then
                    { phase := McsPhase.queuedSpin, locked := (l.nodes p).locked, next := (l.nodes p).next }
                  else if p = prev then
                    { phase := (l.nodes prev).phase, locked := (l.nodes prev).locked, next := some p }
                  else l.nodes p).next = none := by
                  simp only [ite_true]
                  exact hlkX.2.1
                exact heq_n
            · simp [hpc, hp_ne_prev, hlkX.2.1]
        nextLink := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc
            rcases hinv.nextLink x with hn | ⟨succ, hns, hnn, hsp⟩
            · exact Or.inl (by simp [hn])
            · have hsc : succ ≠ x := fun heq => by
                rw [heq, hph] at hsp
                exact hne_pc (McsPhase.linking.inj hsp)
              have hsp_ne_prev : succ ≠ prev := fun heq =>
                nextInList_no_two_cycle l.queue prev x hinv.queueNodup hlk.1 (heq ▸ hns)
              exact Or.inr ⟨succ, hns, by simp [hnn], by simp [hsc, hsp_ne_prev, hsp]⟩
          · by_cases hxp : x = prev
            · subst hxp
              exact Or.inl (by simp [hne_pc, hlk.1])
            · simp only [hxc, hxp, ite_false]
              rcases hinv.nextLink x with hn | ⟨succ, hns, hnn, hsp⟩
              · exact Or.inl hn
              · have hsc : succ ≠ c := fun heq => by
                  rw [heq, hph] at hsp
                  exact hxp (McsPhase.linking.inj hsp).symm
                have hsp_eq : (if succ = c then
                    { phase := McsPhase.queuedSpin, locked := (l.nodes c).locked, next := (l.nodes c).next }
                  else if succ = prev then
                    { phase := (l.nodes prev).phase, locked := (l.nodes prev).locked, next := some c }
                  else l.nodes succ).phase = .linking x := by
                  by_cases hspp : succ = prev
                  · subst hspp; simp [hsc, hsp]
                  · simp [hsc, hspp, hsp]
                exact Or.inr ⟨succ, hns, hnn, hsp_eq⟩
        checkTailTailEq := fun x hx htx => by
          dsimp only [setSplitNode] at hx ⊢
          by_cases hxc : x = c
          · subst hxc; simp at hx
          · by_cases hxp : x = prev
            · exact absurd (hxp ▸ htx) hprev_not_tail
            · simp only [hxc, hxp, ite_false] at hx ⊢
              exact hinv.checkTailTailEq x hx htx
      }
  | idle => rw [hph] at h; cases h
  | queuedSpin => rw [hph] at h; cases h
  | holding => rw [hph] at h; cases h
  | releasingCheckTail => rw [hph] at h; cases h

theorem mcsRelReadNextNone_preserves_inv (l l' : McsSplitLock) (c : CoreId)
    (hinv : McsSplitInv l) (h : mcsRelReadNextNone l c = some l') :
    McsSplitInv l' := by
  unfold mcsRelReadNextNone at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hg
    cases h
    refine {
      queueValid := hinv.queueValid
      queueNodup := hinv.queueNodup
      tailExact := hinv.tailExact
      holderExact := fun x => by
        dsimp only [setSplitNode]
        by_cases hxc : x = c
        · subst hxc
          simp [mcsIsHoldingPhase, (hinv.holderExact x).mp (by simp [hg.1, mcsIsHoldingPhase])]
        · simp [hxc, hinv.holderExact x]
      idleExact := fun x => by
        dsimp only [setSplitNode]
        by_cases hxc : x = c
        · subst hxc
          have hmem : x ∈ l.queue :=
            List.mem_of_head? ((hinv.holderExact x).mp (by simp [hg.1, mcsIsHoldingPhase]))
          simp [hmem]
        · simp [hxc, hinv.idleExact x]
      linkExact := fun x p hx => by
        dsimp only [setSplitNode] at hx
        by_cases hxc : x = c
        · subst hxc; simp at hx
        · simp only [hxc, ite_false] at hx
          have hlk := hinv.linkExact x p hx
          refine ⟨hlk.1, ?_, hlk.2.2⟩
          dsimp only [setSplitNode]
          by_cases hpc : p = c
          · subst hpc; simp [hg.2]
          · simp [hpc, hlk.2.1]
      nextLink := fun x => by
        dsimp only [setSplitNode]
        by_cases hxc : x = c
        · subst hxc
          rcases hinv.nextLink x with hn | ⟨succ, hns, hnn, hsp⟩
          · exact Or.inl (by simp [hn])
          · have hsc : succ ≠ x := fun heq => by rw [heq, hg.1] at hsp; cases hsp
            exact Or.inr ⟨succ, hns, by simp [hnn], by simp [hsc, hsp]⟩
        · simp only [hxc, ite_false]
          rcases hinv.nextLink x with hn | ⟨succ, hns, hnn, hsp⟩
          · exact Or.inl hn
          · have hsc : succ ≠ c := fun heq => by rw [heq, hg.1] at hsp; cases hsp
            exact Or.inr ⟨succ, hns, hnn, by simp [hsc, hsp]⟩
      checkTailTailEq := fun x hx htx => by
        dsimp only [setSplitNode] at hx ⊢
        by_cases hxc : x = c
        · subst hxc; simp [hg.2]
        · simp only [hxc, ite_false] at hx ⊢
          exact hinv.checkTailTailEq x hx htx
    }
  · cases h

theorem mcsRelCasalTail_preserves_inv (l l' : McsSplitLock) (c : CoreId)
    (hinv : McsSplitInv l) (h : mcsRelCasalTail l c = some l') :
    McsSplitInv l' := by
  unfold mcsRelCasalTail at h
  split at h
  · rename_i hph
    simp only [beq_iff_eq] at hph
    have hhead : l.queue.head? = some c :=
      (hinv.holderExact c).mp (by simp [hph, mcsIsHoldingPhase])
    by_cases ht : (l.tail == some c) = true
    · simp only [ht, ite_true] at h
      cases h
      have hlast : l.queue.getLast? = some c := by
        simp only [beq_iff_eq] at ht; rw [← hinv.tailExact, ht]
      have hq_eq : l.queue = [c] := by
        cases hq : l.queue with
        | nil => rw [hq] at hhead; cases hhead
        | cons a tl =>
            rw [hq] at hhead; cases hhead
            cases tl with
            | nil => rfl
            | cons b rest =>
                have hnd := hinv.queueNodup; rw [hq] at hnd
                cases hnd with
                | cons hna _ =>
                    rw [hq, getLast?_tail_of_two] at hlast
                    exact absurd (List.mem_of_getLast? hlast) hna
      refine {
        queueValid := fun _ hm => nomatch hm
        queueNodup := ListNodup.nil
        tailExact := rfl
        holderExact := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc; simp [mcsIsHoldingPhase]
          · simp only [hxc, ite_false, List.head?_nil, reduceCtorEq, iff_false]
            intro hh
            have h1 := (hinv.holderExact x).mp hh
            rw [hq_eq] at h1; simp at h1; exact hxc h1.symm
        idleExact := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc; simp
          · simp only [hxc, ite_false, List.not_mem_nil, not_false_eq_true, iff_true]
            exact (hinv.idleExact x).mpr (by rw [hq_eq]; simp [hxc])
        linkExact := fun x p hx => by
          dsimp only [setSplitNode] at hx
          by_cases hxc : x = c
          · subst hxc; simp at hx
          · simp only [hxc, ite_false] at hx
            have hmem := (hinv.linkExact x p hx).2.2
            rw [hq_eq] at hmem; cases hmem
        nextLink := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc; exact Or.inl (by simp [nextInList])
          · simp only [hxc, ite_false, nextInList]
            rcases hinv.nextLink x with hn | ⟨succ, hns, _, _⟩
            · rw [hq_eq] at hn; exact Or.inl hn
            · rw [hq_eq] at hns; cases hns
        checkTailTailEq := fun _ _ htx => nomatch htx
      }
    · simp only [ht, Bool.false_eq_true, ite_false] at h
      cases h
      refine {
        queueValid := hinv.queueValid
        queueNodup := hinv.queueNodup
        tailExact := hinv.tailExact
        holderExact := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc; simp [mcsIsHoldingPhase, hhead]
          · simp [hxc, hinv.holderExact x]
        idleExact := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc; simp [List.mem_of_head? hhead]
          · simp [hxc, hinv.idleExact x]
        linkExact := fun x p hx => by
          dsimp only [setSplitNode] at hx
          by_cases hxc : x = c
          · subst hxc; simp at hx
          · simp only [hxc, ite_false] at hx
            have hlk := hinv.linkExact x p hx
            refine ⟨hlk.1, ?_, hlk.2.2⟩
            dsimp only [setSplitNode]
            by_cases hpc : p = c
            · subst hpc; simp [hlk.2.1]
            · simp [hpc, hlk.2.1]
        nextLink := fun x => by
          dsimp only [setSplitNode]
          by_cases hxc : x = c
          · subst hxc
            rcases hinv.nextLink x with hn | ⟨succ, hns, hnn, hsp⟩
            · exact Or.inl (by simp [hn])
            · have hsc : succ ≠ x := fun heq => by rw [heq, hph] at hsp; cases hsp
              exact Or.inr ⟨succ, hns, by simp [hnn], by simp [hsc, hsp]⟩
          · simp only [hxc, ite_false]
            rcases hinv.nextLink x with hn | ⟨succ, hns, hnn, hsp⟩
            · exact Or.inl hn
            · have hsc : succ ≠ c := fun heq => by rw [heq, hph] at hsp; cases hsp
              exact Or.inr ⟨succ, hns, hnn, by simp [hsc, hsp]⟩
        checkTailTailEq := fun x hx htx => by
          dsimp only [setSplitNode] at hx ⊢
          by_cases hxc : x = c
          · subst hxc; simp at hx
          · simp only [hxc, ite_false] at hx ⊢
            exact hinv.checkTailTailEq x hx htx
      }
  · cases h

theorem mcsRelHandoff_preserves_inv (l l' : McsSplitLock) (c succ : CoreId)
    (hinv : McsSplitInv l) (h : mcsRelHandoff l c succ = some l') :
    McsSplitInv l' := by
  unfold mcsRelHandoff at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    cases h
    have hhead : l.queue.head? = some c := (hinv.holderExact c).mp hg.1
    have hnx : nextInList l.queue c = some succ := by
      rcases hinv.nextLink c with hn | ⟨_, _, hnn, _⟩
      · rw [← hn, hg.2]
      · rw [hnn] at hg; cases hg.2
    have hq_shape : ∃ rest, l.queue = c :: succ :: rest := by
      cases hq : l.queue with
      | nil => rw [hq] at hhead; cases hhead
      | cons a tl =>
          rw [hq] at hhead; cases hhead
          cases tl with
          | nil => rw [hq] at hnx; cases hnx
          | cons b rest =>
              rw [hq] at hnx; simp [nextInList] at hnx
              exact ⟨rest, by rw [hnx]⟩
    rcases hq_shape with ⟨rest, hq⟩
    have hnd := hinv.queueNodup
    rw [hq] at hnd
    cases hnd with
    | cons hnc hnd_sr =>
        cases hnd_sr with
        | cons hns hnd_r =>
            have hne_sc : succ ≠ c := fun heq => hnc (by rw [heq]; exact List.mem_cons_self ..)
            refine {
              queueValid := fun x hx => by
                rw [hq, List.tail_cons] at hx
                exact hinv.queueValid x (by rw [hq]; exact List.mem_cons_of_mem _ hx)
              queueNodup := by rw [hq, List.tail_cons]; exact ListNodup.cons hns hnd_r
              tailExact := by rw [hq, List.tail_cons, hinv.tailExact, hq, getLast?_tail_of_two]
              holderExact := fun x => by
                dsimp only [setSplitNode]
                rw [hq, List.tail_cons]
                by_cases hxs : x = succ
                · subst hxs; simp [mcsIsHoldingPhase]
                · simp only [hxs, ite_false, List.head?_cons, Option.some.injEq, Ne.symm hxs, iff_false]
                  by_cases hxc : x = c
                  · subst hxc; simp [mcsIsHoldingPhase]
                  · simp only [hxc, ite_false]
                    intro hh
                    have h1 := (hinv.holderExact x).mp hh
                    rw [hq] at h1; simp at h1; exact hxc h1.symm
              idleExact := fun x => by
                dsimp only [setSplitNode]
                rw [hq, List.tail_cons]
                by_cases hxs : x = succ
                · subst hxs; simp
                · by_cases hxc : x = c
                  · subst hxc; simp [hxs, hnc]
                  · simp only [hxs, hxc, ite_false, hinv.idleExact x, hq]
                    simp [hxc]
              linkExact := fun x p hx => by
                dsimp only [setSplitNode] at hx
                rw [hq, List.tail_cons]
                by_cases hxs : x = succ
                · subst hxs; simp at hx
                · by_cases hxc : x = c
                  · subst hxc; simp [hxs] at hx
                  · simp only [hxs, hxc, ite_false] at hx
                    have hlk := hinv.linkExact x p hx
                    have hp_ne_c : p ≠ c := fun heq =>
                      hxs (nextInList_det l.queue c x succ (heq ▸ hlk.1) hnx)
                    refine ⟨?_, ?_, ?_⟩
                    · have h1 := hlk.1; rw [hq] at h1
                      simp only [nextInList, hp_ne_c, ite_false] at h1
                      exact h1
                    · dsimp only [setSplitNode]
                      by_cases hps : p = succ
                      · subst hps; simp [hlk.2.1]
                      · simp [hps, hp_ne_c, hlk.2.1]
                    · have hxm := hlk.2.2; rw [hq, List.tail_cons] at hxm
                      rcases List.mem_cons.mp hxm with rfl | hm
                      · exact absurd rfl hxs
                      · exact hm
              nextLink := fun x => by
                dsimp only [setSplitNode]
                rw [hq, List.tail_cons]
                by_cases hxs : x = succ
                · subst hxs
                  have hsucc_nx : nextInList (x :: rest) x = nextInList l.queue x := by
                    rw [hq]; simp [nextInList, hne_sc]
                  rw [hsucc_nx]
                  rcases hinv.nextLink x with hn | ⟨s2, hns2, hnn2, hsp2⟩
                  · exact Or.inl (by simp [hn])
                  · have hs2_ne_s : s2 ≠ x := fun heq =>
                      nextInList_not_self (x :: rest) x (ListNodup.cons hns hnd_r)
                        (by rw [← hsucc_nx] at hns2; exact heq ▸ hns2)
                    have hs2_ne_c : s2 ≠ c := fun heq =>
                      hnc (by
                        have hm := (hinv.linkExact c x (heq ▸ hsp2)).2.2
                        rw [hq, List.tail_cons] at hm
                        exact hm)
                    exact Or.inr ⟨s2, hns2, by simp [hnn2], by simp [hs2_ne_s, hs2_ne_c, hsp2]⟩
                · by_cases hxc : x = c
                  · subst hxc
                    exact Or.inl (by simp [hxs, nextInList_not_mem (succ :: rest) x hnc])
                  · simp only [hxs, hxc, ite_false]
                    have hx_nx : nextInList (succ :: rest) x = nextInList l.queue x := by
                      rw [hq]; simp [nextInList, hxc]
                    rw [hx_nx]
                    rcases hinv.nextLink x with hn | ⟨s2, hns2, hnn2, hsp2⟩
                    · exact Or.inl hn
                    · have hs2_ne_s : s2 ≠ succ := fun heq => by
                        rw [← hx_nx, heq] at hns2
                        exact hns (nextInList_mem_right_tail (succ :: rest) x succ hns2)
                      have hs2_ne_c : s2 ≠ c := fun heq =>
                        hnc (by
                          have hm := (hinv.linkExact c x (heq ▸ hsp2)).2.2
                          rw [hq, List.tail_cons] at hm
                          exact hm)
                      exact Or.inr ⟨s2, hns2, hnn2, by simp [hs2_ne_s, hs2_ne_c, hsp2]⟩
              checkTailTailEq := fun x hx htx => by
                dsimp only [setSplitNode] at hx ⊢
                by_cases hxs : x = succ
                · subst hxs; simp at hx
                · by_cases hxc : x = c
                  · subst hxc; simp [hxs] at hx
                  · simp only [hxs, hxc, ite_false] at hx ⊢
                    exact hinv.checkTailTailEq x hx htx
            }
  · cases h

theorem witness_mcs_split_phase_race_no_lost_waiter :
    ∃ l1 l2 l3 l4 l5 l6,
      mcsAcqSwpal initMcsSplitLock 0 = some l1 ∧
      mcsRelReadNextNone l1 0 = some l2 ∧
      (l2.nodes 0).phase = .releasingCheckTail ∧
      mcsAcqSwpal l2 1 = some l3 ∧
      (l3.nodes 1).phase = .linking 0 ∧
      (l3.nodes 0).next = Option.none ∧
      mcsRelCasalTail l3 0 = some l4 ∧
      (l4.nodes 0).phase = .holding ∧
      l4.tail = some 1 ∧
      mcsAcqLinkPrev l4 1 = some l5 ∧
      (l5.nodes 0).next = some 1 ∧
      mcsRelHandoff l5 0 1 = some l6 ∧
      (l6.nodes 0).phase = .idle ∧
      (l6.nodes 1).phase = .holding ∧
      (l6.nodes 1).locked = false := by
  refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure FrameSlot where
  pa : Pa
  owner : DomainId
  zeroed : Bool
deriving DecidableEq, Repr

structure CpuFramePool where
  localFree : List FrameSlot
  remoteFree : List FrameSlot
  allocated : List FrameSlot
deriving DecidableEq, Repr

structure SmpFrameSystem where
  pools : CoreId → CpuFramePool
  globalFree : List FrameSlot
  totalFrames : Nat

def setCpuPool (f : CoreId → CpuFramePool) (c : CoreId) (p : CpuFramePool) :
    CoreId → CpuFramePool :=
  fun k => if k = c then p else f k

def poolFrameCount (p : CpuFramePool) : Nat :=
  p.localFree.length + p.remoteFree.length + p.allocated.length

def sumCoreFrames (pools : CoreId → CpuFramePool) : Nat → Nat
  | 0 => 0
  | n + 1 => sumCoreFrames pools n + poolFrameCount (pools n)

def totalSystemFrames (s : SmpFrameSystem) : Nat :=
  sumCoreFrames s.pools numCores + s.globalFree.length

def countPaList : List FrameSlot → Pa → Nat
  | [], _ => 0
  | sl :: rest, pa => (if sl.pa = pa then 1 else 0) + countPaList rest pa

def countPaPool (p : CpuFramePool) (pa : Pa) : Nat :=
  countPaList p.localFree pa + countPaList p.remoteFree pa + countPaList p.allocated pa

def countPaCores (pools : CoreId → CpuFramePool) : Nat → Pa → Nat
  | 0, _ => 0
  | n + 1, pa => countPaCores pools n pa + countPaPool (pools n) pa

def countPaSystem (s : SmpFrameSystem) (pa : Pa) : Nat :=
  countPaCores s.pools numCores pa + countPaList s.globalFree pa

def UniquePaInv (s : SmpFrameSystem) : Prop :=
  ∀ pa : Pa, countPaSystem s pa ≤ 1

def SmpPoolInv (s : SmpFrameSystem) : Prop :=
  UniquePaInv s ∧ totalSystemFrames s = s.totalFrames

def removeByPa : List FrameSlot → Pa → Option (FrameSlot × List FrameSlot)
  | [], _ => Option.none
  | sl :: rest, pa =>
      if sl.pa == pa then
        some (sl, rest)
      else
        match removeByPa rest pa with
        | Option.none => Option.none
        | some (found, rest') => some (found, sl :: rest')

def takeEligibleLocal (targetDom : DomainId) :
    List FrameSlot → Option (FrameSlot × List FrameSlot)
  | [] => Option.none
  | sl :: rest =>
      if (sl.owner == targetDom) || sl.zeroed then
        some (sl, rest)
      else
        match takeEligibleLocal targetDom rest with
        | Option.none => Option.none
        | some (found, rest') => some (found, sl :: rest')

def scrubByPa : List FrameSlot → Pa → Option (List FrameSlot)
  | [], _ => Option.none
  | sl :: rest, pa =>
      if sl.pa == pa then
        some ({ sl with zeroed := true } :: rest)
      else
        match scrubByPa rest pa with
        | Option.none => Option.none
        | some rest' => some (sl :: rest')

def allocPoolFrame (s : SmpFrameSystem) (core : CoreId) (targetDom : DomainId) :
    Option (SmpFrameSystem × FrameSlot) :=
  if core < numCores then
    let p := s.pools core
    match takeEligibleLocal targetDom p.localFree with
    | Option.none => Option.none
    | some (sl, rest) =>
        let allocSl : FrameSlot := { sl with owner := targetDom, zeroed := false }
        let p' : CpuFramePool := {
          localFree := rest
          remoteFree := p.remoteFree
          allocated := allocSl :: p.allocated
        }
        some ({ s with pools := setCpuPool s.pools core p' }, allocSl)
  else
    Option.none

def localFreeFrame (s : SmpFrameSystem) (core : CoreId) (pa : Pa) :
    Option SmpFrameSystem :=
  if core < numCores then
    let p := s.pools core
    match removeByPa p.allocated pa with
    | Option.none => Option.none
    | some (sl, restAlloc) =>
        let dirtySl : FrameSlot := { sl with zeroed := false }
        let p' : CpuFramePool := {
          localFree := dirtySl :: p.localFree
          remoteFree := p.remoteFree
          allocated := restAlloc
        }
        some { s with pools := setCpuPool s.pools core p' }
  else
    Option.none

def remoteFreeFrame (s : SmpFrameSystem) (srcCore ownerCore : CoreId) (pa : Pa) :
    Option SmpFrameSystem :=
  if (srcCore < numCores) && (ownerCore < numCores) && (srcCore != ownerCore) then
    let srcP := s.pools srcCore
    match removeByPa srcP.allocated pa with
    | Option.none => Option.none
    | some (sl, restAlloc) =>
        let srcP' : CpuFramePool := { srcP with allocated := restAlloc }
        let pools1 := setCpuPool s.pools srcCore srcP'
        let ownP := pools1 ownerCore
        let dirtySl : FrameSlot := { sl with zeroed := false }
        let ownP' : CpuFramePool := { ownP with remoteFree := dirtySl :: ownP.remoteFree }
        some { s with pools := setCpuPool pools1 ownerCore ownP' }
  else
    Option.none

def drainRemoteFree (s : SmpFrameSystem) (core : CoreId) : Option SmpFrameSystem :=
  if core < numCores then
    let p := s.pools core
    let p' : CpuFramePool := {
      localFree := p.localFree ++ p.remoteFree
      remoteFree := []
      allocated := p.allocated
    }
    some { s with pools := setCpuPool s.pools core p' }
  else
    Option.none

def scrubLocalFree (s : SmpFrameSystem) (core : CoreId) (pa : Pa) : Option SmpFrameSystem :=
  if core < numCores then
    let p := s.pools core
    match scrubByPa p.localFree pa with
    | Option.none => Option.none
    | some lf' =>
        let p' : CpuFramePool := { p with localFree := lf' }
        some { s with pools := setCpuPool s.pools core p' }
  else
    Option.none

def spillToGlobalFree (s : SmpFrameSystem) (core : CoreId) (pa : Pa) :
    Option SmpFrameSystem :=
  if core < numCores then
    let p := s.pools core
    match removeByPa p.localFree pa with
    | Option.none => Option.none
    | some (sl, restLf) =>
        let p' : CpuFramePool := { p with localFree := restLf }
        some {
          s with
          pools := setCpuPool s.pools core p'
          globalFree := { sl with zeroed := false } :: s.globalFree
        }
  else
    Option.none

def refillFromGlobalFree (s : SmpFrameSystem) (core : CoreId) :
    Option SmpFrameSystem :=
  if core < numCores then
    match s.globalFree with
    | [] => Option.none
    | sl :: restGf =>
        let p := s.pools core
        let p' : CpuFramePool := { p with localFree := { sl with zeroed := false } :: p.localFree }
        some {
          s with
          pools := setCpuPool s.pools core p'
          globalFree := restGf
        }
  else
    Option.none

theorem countPaList_append :
    ∀ (xs ys : List FrameSlot) (pa : Pa),
      countPaList (xs ++ ys) pa = countPaList xs pa + countPaList ys pa
  | [], _, _ => by simp [countPaList]
  | _ :: rest, ys, pa => by
      simp only [List.cons_append, countPaList, countPaList_append rest ys pa]
      omega

theorem removeByPa_length :
    ∀ (xs : List FrameSlot) (pa : Pa) (sl : FrameSlot) (rest : List FrameSlot),
      removeByPa xs pa = some (sl, rest) →
      sl.pa = pa ∧ xs.length = rest.length + 1
  | [], _, _, _, h => by simp [removeByPa] at h
  | x :: xs, pa, sl, rest, h => by
      unfold removeByPa at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq
        cases h
        exact ⟨heq, rfl⟩
      · cases hrec_eq : removeByPa xs pa with
        | none => simp [hrec_eq] at h
        | some p =>
            rcases p with ⟨found, rest'⟩
            simp [hrec_eq] at h
            rcases h with ⟨rfl, rfl⟩
            have ih := removeByPa_length xs pa found rest' hrec_eq
            exact ⟨ih.1, by simp [ih.2]⟩

theorem removeByPa_countPa :
    ∀ (xs : List FrameSlot) (pa : Pa) (sl : FrameSlot) (rest : List FrameSlot) (q : Pa),
      removeByPa xs pa = some (sl, rest) →
      countPaList xs q = countPaList rest q + (if sl.pa = q then 1 else 0)
  | [], _, _, _, _, h => by simp [removeByPa] at h
  | x :: xs, pa, sl, rest, q, h => by
      unfold removeByPa at h
      split at h
      · cases h; simp [countPaList]; omega
      · cases hrec_eq : removeByPa xs pa with
        | none => simp [hrec_eq] at h
        | some p =>
            rcases p with ⟨found, rest'⟩
            simp [hrec_eq] at h
            rcases h with ⟨rfl, rfl⟩
            have ih := removeByPa_countPa xs pa found rest' q hrec_eq
            simp only [countPaList, ih]
            omega

theorem takeEligibleLocal_length :
    ∀ (targetDom : DomainId) (xs : List FrameSlot) (sl : FrameSlot) (rest : List FrameSlot),
      takeEligibleLocal targetDom xs = some (sl, rest) →
      (sl.owner = targetDom ∨ sl.zeroed = true) ∧ xs.length = rest.length + 1
  | _, [], _, _, h => by simp [takeEligibleLocal] at h
  | targetDom, x :: xs, sl, rest, h => by
      unfold takeEligibleLocal at h
      split at h
      · rename_i helig
        simp only [Bool.or_eq_true, beq_iff_eq] at helig
        cases h
        exact ⟨helig, rfl⟩
      · cases hrec_eq : takeEligibleLocal targetDom xs with
        | none => simp [hrec_eq] at h
        | some p =>
            rcases p with ⟨found, rest'⟩
            simp [hrec_eq] at h
            rcases h with ⟨rfl, rfl⟩
            have ih := takeEligibleLocal_length targetDom xs found rest' hrec_eq
            exact ⟨ih.1, by simp [ih.2]⟩

theorem takeEligibleLocal_countPa :
    ∀ (targetDom : DomainId) (xs : List FrameSlot) (sl : FrameSlot) (rest : List FrameSlot) (q : Pa),
      takeEligibleLocal targetDom xs = some (sl, rest) →
      countPaList xs q = countPaList rest q + (if sl.pa = q then 1 else 0)
  | _, [], _, _, _, h => by simp [takeEligibleLocal] at h
  | targetDom, x :: xs, sl, rest, q, h => by
      unfold takeEligibleLocal at h
      split at h
      · cases h; simp [countPaList]; omega
      · cases hrec_eq : takeEligibleLocal targetDom xs with
        | none => simp [hrec_eq] at h
        | some p =>
            rcases p with ⟨found, rest'⟩
            simp [hrec_eq] at h
            rcases h with ⟨rfl, rfl⟩
            have ih := takeEligibleLocal_countPa targetDom xs found rest' q hrec_eq
            simp only [countPaList, ih]
            omega

theorem scrubByPa_length :
    ∀ (xs : List FrameSlot) (pa : Pa) (xs' : List FrameSlot),
      scrubByPa xs pa = some xs' → xs'.length = xs.length
  | [], _, _, h => by simp [scrubByPa] at h
  | x :: xs, pa, xs', h => by
      unfold scrubByPa at h
      split at h
      · cases h; rfl
      · split at h
        · cases h
        · rename_i rest' hrec
          cases h
          simp [scrubByPa_length xs pa rest' hrec]

theorem scrubByPa_countPa :
    ∀ (xs : List FrameSlot) (pa : Pa) (xs' : List FrameSlot) (q : Pa),
      scrubByPa xs pa = some xs' → countPaList xs' q = countPaList xs q
  | [], _, _, _, h => by simp [scrubByPa] at h
  | x :: xs, pa, xs', q, h => by
      unfold scrubByPa at h
      split at h
      · cases h; simp [countPaList]
      · split at h
        · cases h
        · rename_i rest' hrec
          cases h
          simp [countPaList, scrubByPa_countPa xs pa rest' q hrec]

theorem sumCoreFrames_set_ge (pools : CoreId → CpuFramePool) (c : CoreId) (p : CpuFramePool) :
    ∀ n : Nat, n ≤ c → sumCoreFrames (setCpuPool pools c p) n = sumCoreFrames pools n
  | 0, _ => rfl
  | n + 1, hle => by
      have hne : n ≠ c := by omega
      simp only [sumCoreFrames, setCpuPool, hne, ite_false]
      rw [sumCoreFrames_set_ge pools c p n (by omega)]

theorem sumCoreFrames_set_eq (pools : CoreId → CpuFramePool) (c : CoreId) (p : CpuFramePool) :
    ∀ n : Nat, c < n →
      sumCoreFrames (setCpuPool pools c p) n + poolFrameCount (pools c) =
      sumCoreFrames pools n + poolFrameCount p
  | 0, h => absurd h (Nat.not_lt_zero c)
  | n + 1, h => by
      by_cases heq : n = c
      · rw [heq]
        simp only [sumCoreFrames, setCpuPool, ite_true,
          sumCoreFrames_set_ge pools c p c (Nat.le_refl c)]
        omega
      · simp only [sumCoreFrames, setCpuPool, heq, ite_false]
        have hlt : c < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm heq)
        have ih := sumCoreFrames_set_eq pools c p n hlt
        omega

theorem countPaCores_set_ge (pools : CoreId → CpuFramePool) (c : CoreId) (p : CpuFramePool) (q : Pa) :
    ∀ n : Nat, n ≤ c → countPaCores (setCpuPool pools c p) n q = countPaCores pools n q
  | 0, _ => rfl
  | n + 1, hle => by
      have hne : n ≠ c := by omega
      simp only [countPaCores, setCpuPool, hne, ite_false]
      rw [countPaCores_set_ge pools c p q n (by omega)]

theorem countPaCores_set_eq (pools : CoreId → CpuFramePool) (c : CoreId) (p : CpuFramePool) (q : Pa) :
    ∀ n : Nat, c < n →
      countPaCores (setCpuPool pools c p) n q + countPaPool (pools c) q =
      countPaCores pools n q + countPaPool p q
  | 0, h => absurd h (Nat.not_lt_zero c)
  | n + 1, h => by
      by_cases heq : n = c
      · rw [heq]
        simp only [countPaCores, setCpuPool, ite_true,
          countPaCores_set_ge pools c p q c (Nat.le_refl c)]
        omega
      · simp only [countPaCores, setCpuPool, heq, ite_false]
        have hlt : c < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm heq)
        have ih := countPaCores_set_eq pools c p q n hlt
        omega

private theorem countPaPool_le_countPaCores :
    ∀ (pools : CoreId → CpuFramePool) (n c : CoreId) (q : Pa),
      c < n → countPaPool (pools c) q ≤ countPaCores pools n q
  | _, 0, c, _, h => absurd h (Nat.not_lt_zero c)
  | pools, n + 1, c, q, h => by
      simp only [countPaCores]
      by_cases heq : c = n
      · subst heq; exact Nat.le_add_left _ _
      · have ih := countPaPool_le_countPaCores pools n c q (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) heq)
        exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem allocPoolFrame_conserves_total (s s' : SmpFrameSystem) (core : CoreId)
    (targetDom : DomainId) (sl : FrameSlot)
    (h : allocPoolFrame s core targetDom = some (s', sl)) :
    totalSystemFrames s' = totalSystemFrames s := by
  unfold allocPoolFrame at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · rename_i found rest htake
      cases h
      have hlen := (takeEligibleLocal_length targetDom (s.pools core).localFree found rest htake).2
      unfold totalSystemFrames
      have hsum := sumCoreFrames_set_eq s.pools core
        { localFree := rest,
          remoteFree := (s.pools core).remoteFree,
          allocated := { found with owner := targetDom, zeroed := false } :: (s.pools core).allocated }
        numCores hlt
      dsimp only [poolFrameCount] at hsum ⊢
      simp only [List.length_cons] at hsum
      omega
  · cases h

theorem allocPoolFrame_preserves_countPa (s s' : SmpFrameSystem) (core : CoreId)
    (targetDom : DomainId) (sl : FrameSlot) (q : Pa)
    (h : allocPoolFrame s core targetDom = some (s', sl)) :
    countPaSystem s' q = countPaSystem s q := by
  unfold allocPoolFrame at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · rename_i found rest htake
      cases h
      have hcnt := takeEligibleLocal_countPa targetDom (s.pools core).localFree found rest q htake
      unfold countPaSystem
      have hsum := countPaCores_set_eq s.pools core
        { localFree := rest,
          remoteFree := (s.pools core).remoteFree,
          allocated := { found with owner := targetDom, zeroed := false } :: (s.pools core).allocated }
        q numCores hlt
      dsimp only [countPaPool, countPaList] at hsum ⊢
      omega
  · cases h

theorem allocPoolFrame_clears_zeroed (s s' : SmpFrameSystem) (core : CoreId)
    (targetDom : DomainId) (sl : FrameSlot)
    (h : allocPoolFrame s core targetDom = some (s', sl)) :
    sl.owner = targetDom ∧ sl.zeroed = false := by
  unfold allocPoolFrame at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem allocPoolFrame_preserves_inv (s s' : SmpFrameSystem) (core : CoreId)
    (targetDom : DomainId) (sl : FrameSlot)
    (hinv : SmpPoolInv s)
    (h : allocPoolFrame s core targetDom = some (s', sl)) :
    SmpPoolInv s' := by
  have htot := allocPoolFrame_conserves_total s s' core targetDom sl h
  have htf : s'.totalFrames = s.totalFrames := by
    unfold allocPoolFrame at h; split at h
    · dsimp only at h; split at h <;> cases h; rfl
    · cases h
  refine ⟨fun q => ?_, by rw [htot, htf]; exact hinv.2⟩
  rw [allocPoolFrame_preserves_countPa s s' core targetDom sl q h]
  exact hinv.1 q

theorem allocPoolFrame_rejects_unscrubbed_cross_domain (s : SmpFrameSystem) (core : CoreId)
    (targetDom : DomainId) (sl : FrameSlot)
    (hlf : (s.pools core).localFree = [sl])
    (hdom : sl.owner ≠ targetDom) (hdirty : sl.zeroed = false) :
    allocPoolFrame s core targetDom = Option.none := by
  unfold allocPoolFrame
  split
  · dsimp only
    rw [hlf]
    have hbeq : (sl.owner == targetDom) = false := beq_eq_false_iff_ne.mpr hdom
    simp [takeEligibleLocal, hbeq, hdirty]
  · rfl

theorem localFreeFrame_conserves_total (s s' : SmpFrameSystem) (core : CoreId) (pa : Pa)
    (h : localFreeFrame s core pa = some s') :
    totalSystemFrames s' = totalSystemFrames s := by
  unfold localFreeFrame at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · rename_i sl restAlloc hrem
      cases h
      have hlen := (removeByPa_length (s.pools core).allocated pa sl restAlloc hrem).2
      unfold totalSystemFrames
      have hsum := sumCoreFrames_set_eq s.pools core
        { localFree := { sl with zeroed := false } :: (s.pools core).localFree,
          remoteFree := (s.pools core).remoteFree,
          allocated := restAlloc } numCores hlt
      dsimp only [poolFrameCount] at hsum ⊢
      simp only [List.length_cons] at hsum
      omega
  · cases h

theorem localFreeFrame_preserves_countPa (s s' : SmpFrameSystem) (core : CoreId) (pa q : Pa)
    (h : localFreeFrame s core pa = some s') :
    countPaSystem s' q = countPaSystem s q := by
  unfold localFreeFrame at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · rename_i sl restAlloc hrem
      cases h
      have hcnt := removeByPa_countPa (s.pools core).allocated pa sl restAlloc q hrem
      unfold countPaSystem
      have hsum := countPaCores_set_eq s.pools core
        { localFree := { sl with zeroed := false } :: (s.pools core).localFree,
          remoteFree := (s.pools core).remoteFree,
          allocated := restAlloc } q numCores hlt
      dsimp only [countPaPool, countPaList] at hsum ⊢
      omega
  · cases h

theorem localFreeFrame_preserves_inv (s s' : SmpFrameSystem) (core : CoreId) (pa : Pa)
    (hinv : SmpPoolInv s) (h : localFreeFrame s core pa = some s') :
    SmpPoolInv s' := by
  have htot := localFreeFrame_conserves_total s s' core pa h
  have htf : s'.totalFrames = s.totalFrames := by
    unfold localFreeFrame at h; split at h
    · dsimp only at h; split at h <;> cases h; rfl
    · cases h
  refine ⟨fun q => ?_, by rw [htot, htf]; exact hinv.2⟩
  rw [localFreeFrame_preserves_countPa s s' core pa q h]
  exact hinv.1 q

theorem localFreeFrame_clears_zeroed (s s' : SmpFrameSystem) (core : CoreId) (pa : Pa)
    (h : localFreeFrame s core pa = some s') :
    ∃ sl rest, (s'.pools core).localFree = sl :: rest ∧ sl.pa = pa ∧ sl.zeroed = false := by
  unfold localFreeFrame at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i sl restAlloc hrem
      cases h
      exact ⟨{ sl with zeroed := false }, (s.pools core).localFree, by simp [setCpuPool],
        (removeByPa_length _ _ _ _ hrem).1, rfl⟩
  · cases h

theorem remoteFreeFrame_conserves_total (s s' : SmpFrameSystem)
    (src owner : CoreId) (pa : Pa)
    (h : remoteFreeFrame s src owner pa = some s') :
    totalSystemFrames s' = totalSystemFrames s := by
  unfold remoteFreeFrame at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
    rcases hg with ⟨⟨hsrc, hown⟩, hne⟩
    dsimp only at h
    split at h
    · cases h
    · rename_i sl restAlloc hrem
      cases h
      have hlen := (removeByPa_length (s.pools src).allocated pa sl restAlloc hrem).2
      unfold totalSystemFrames
      have hs1 := sumCoreFrames_set_eq s.pools src
        { s.pools src with allocated := restAlloc } numCores hsrc
      have hs2 := sumCoreFrames_set_eq
        (setCpuPool s.pools src { s.pools src with allocated := restAlloc }) owner
        { (setCpuPool s.pools src { s.pools src with allocated := restAlloc }) owner with
          remoteFree := { sl with zeroed := false } ::
            ((setCpuPool s.pools src { s.pools src with allocated := restAlloc }) owner).remoteFree }
        numCores hown
      have hne_sym : owner ≠ src := Ne.symm hne
      dsimp only [setCpuPool, poolFrameCount] at hs1 hs2 ⊢
      simp only [hne_sym, ite_false, List.length_cons] at hs2 ⊢
      omega
  · cases h

theorem remoteFreeFrame_preserves_countPa (s s' : SmpFrameSystem)
    (src owner : CoreId) (pa q : Pa)
    (h : remoteFreeFrame s src owner pa = some s') :
    countPaSystem s' q = countPaSystem s q := by
  unfold remoteFreeFrame at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
    rcases hg with ⟨⟨hsrc, hown⟩, hne⟩
    dsimp only at h
    split at h
    · cases h
    · rename_i sl restAlloc hrem
      cases h
      have hcnt := removeByPa_countPa (s.pools src).allocated pa sl restAlloc q hrem
      unfold countPaSystem
      have hc1 := countPaCores_set_eq s.pools src
        { s.pools src with allocated := restAlloc } q numCores hsrc
      have hc2 := countPaCores_set_eq
        (setCpuPool s.pools src { s.pools src with allocated := restAlloc }) owner
        { (setCpuPool s.pools src { s.pools src with allocated := restAlloc }) owner with
          remoteFree := { sl with zeroed := false } ::
            ((setCpuPool s.pools src { s.pools src with allocated := restAlloc }) owner).remoteFree }
        q numCores hown
      have hne_sym : owner ≠ src := Ne.symm hne
      dsimp only [setCpuPool, countPaPool] at hc1 hc2 ⊢
      simp only [hne_sym, ite_false, countPaList] at hc2 ⊢
      omega
  · cases h

theorem remoteFreeFrame_preserves_inv (s s' : SmpFrameSystem)
    (src owner : CoreId) (pa : Pa)
    (hinv : SmpPoolInv s) (h : remoteFreeFrame s src owner pa = some s') :
    SmpPoolInv s' := by
  have htot := remoteFreeFrame_conserves_total s s' src owner pa h
  have htf : s'.totalFrames = s.totalFrames := by
    unfold remoteFreeFrame at h; split at h
    · dsimp only at h; split at h <;> cases h; rfl
    · cases h
  refine ⟨fun q => ?_, by rw [htot, htf]; exact hinv.2⟩
  rw [remoteFreeFrame_preserves_countPa s s' src owner pa q h]
  exact hinv.1 q

theorem remoteFreeFrame_with_unique_pa_no_live_copy (s s' : SmpFrameSystem)
    (src owner : CoreId) (pa : Pa)
    (huniq : UniquePaInv s)
    (h : remoteFreeFrame s src owner pa = some s') :
    countPaList (s'.pools src).allocated pa = 0 := by
  unfold remoteFreeFrame at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
    dsimp only at h
    split at h
    · cases h
    · rename_i sl restAlloc hrem
      cases h
      have heq_pa := (removeByPa_length (s.pools src).allocated pa sl restAlloc hrem).1
      have hcnt := removeByPa_countPa (s.pools src).allocated pa sl restAlloc pa hrem
      rw [heq_pa, ite_eq_left rfl] at hcnt
      have hle_sys : countPaPool (s.pools src) pa ≤ countPaSystem s pa :=
        Nat.le_trans (countPaPool_le_countPaCores s.pools numCores src pa hg.1.1) (Nat.le_add_right _ _)
      have hle1 : countPaSystem s pa ≤ 1 := huniq pa
      have hne_sym : src ≠ owner := hg.2
      simp only [setCpuPool, hne_sym, ite_false, ite_true]
      dsimp only [countPaPool] at hle_sys
      omega
  · cases h

theorem drainRemoteFree_conserves_total (s s' : SmpFrameSystem) (core : CoreId)
    (h : drainRemoteFree s core = some s') :
    totalSystemFrames s' = totalSystemFrames s := by
  unfold drainRemoteFree at h
  split at h
  · rename_i hlt
    cases h
    unfold totalSystemFrames
    have hsum := sumCoreFrames_set_eq s.pools core
      { localFree := (s.pools core).localFree ++ (s.pools core).remoteFree,
        remoteFree := [],
        allocated := (s.pools core).allocated } numCores hlt
    dsimp only [poolFrameCount] at hsum ⊢
    simp only [List.length_append, List.length_nil] at hsum
    omega
  · cases h

theorem drainRemoteFree_preserves_countPa (s s' : SmpFrameSystem) (core : CoreId) (q : Pa)
    (h : drainRemoteFree s core = some s') :
    countPaSystem s' q = countPaSystem s q := by
  unfold drainRemoteFree at h
  split at h
  · rename_i hlt
    cases h
    unfold countPaSystem
    have hsum := countPaCores_set_eq s.pools core
      { localFree := (s.pools core).localFree ++ (s.pools core).remoteFree,
        remoteFree := [],
        allocated := (s.pools core).allocated } q numCores hlt
    dsimp only [countPaPool] at hsum ⊢
    simp only [countPaList_append, countPaList] at hsum
    omega
  · cases h

theorem drainRemoteFree_preserves_inv (s s' : SmpFrameSystem) (core : CoreId)
    (hinv : SmpPoolInv s) (h : drainRemoteFree s core = some s') :
    SmpPoolInv s' := by
  have htot := drainRemoteFree_conserves_total s s' core h
  have htf : s'.totalFrames = s.totalFrames := by
    unfold drainRemoteFree at h; split at h <;> cases h; rfl
  refine ⟨fun q => ?_, by rw [htot, htf]; exact hinv.2⟩
  rw [drainRemoteFree_preserves_countPa s s' core q h]
  exact hinv.1 q

theorem scrubLocalFree_conserves_total (s s' : SmpFrameSystem) (core : CoreId) (pa : Pa)
    (h : scrubLocalFree s core pa = some s') :
    totalSystemFrames s' = totalSystemFrames s := by
  unfold scrubLocalFree at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · rename_i lf' hsc
      cases h
      have hlen := scrubByPa_length (s.pools core).localFree pa lf' hsc
      unfold totalSystemFrames
      have hsum := sumCoreFrames_set_eq s.pools core
        { s.pools core with localFree := lf' } numCores hlt
      dsimp only [poolFrameCount] at hsum ⊢
      omega
  · cases h

theorem scrubLocalFree_preserves_countPa (s s' : SmpFrameSystem) (core : CoreId) (pa q : Pa)
    (h : scrubLocalFree s core pa = some s') :
    countPaSystem s' q = countPaSystem s q := by
  unfold scrubLocalFree at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · rename_i lf' hsc
      cases h
      have hcnt := scrubByPa_countPa (s.pools core).localFree pa lf' q hsc
      unfold countPaSystem
      have hsum := countPaCores_set_eq s.pools core
        { s.pools core with localFree := lf' } q numCores hlt
      dsimp only [countPaPool] at hsum ⊢
      omega
  · cases h

theorem scrubLocalFree_preserves_inv (s s' : SmpFrameSystem) (core : CoreId) (pa : Pa)
    (hinv : SmpPoolInv s) (h : scrubLocalFree s core pa = some s') :
    SmpPoolInv s' := by
  have htot := scrubLocalFree_conserves_total s s' core pa h
  have htf : s'.totalFrames = s.totalFrames := by
    unfold scrubLocalFree at h; split at h
    · dsimp only at h; split at h <;> cases h; rfl
    · cases h
  refine ⟨fun q => ?_, by rw [htot, htf]; exact hinv.2⟩
  rw [scrubLocalFree_preserves_countPa s s' core pa q h]
  exact hinv.1 q

theorem spillToGlobalFree_preserves_inv (s s' : SmpFrameSystem) (core : CoreId) (pa : Pa)
    (hinv : SmpPoolInv s) (h : spillToGlobalFree s core pa = some s') :
    SmpPoolInv s' := by
  unfold spillToGlobalFree at h
  split at h
  · rename_i hlt
    dsimp only at h
    split at h
    · cases h
    · rename_i sl restLf hrem
      cases h
      have hlen := (removeByPa_length (s.pools core).localFree pa sl restLf hrem).2
      refine ⟨fun q => ?_, ?_⟩
      · have hcnt := removeByPa_countPa (s.pools core).localFree pa sl restLf q hrem
        unfold countPaSystem
        have hsum := countPaCores_set_eq s.pools core
          { s.pools core with localFree := restLf } q numCores hlt
        have hq := hinv.1 q
        unfold countPaSystem at hq
        dsimp only [countPaPool, countPaList] at hsum ⊢
        omega
      · unfold totalSystemFrames
        have hsum := sumCoreFrames_set_eq s.pools core
          { s.pools core with localFree := restLf } numCores hlt
        have htot := hinv.2
        unfold totalSystemFrames at htot
        dsimp only [poolFrameCount] at hsum ⊢
        simp only [List.length_cons]
        omega
  · cases h

theorem refillFromGlobalFree_preserves_inv (s s' : SmpFrameSystem) (core : CoreId)
    (hinv : SmpPoolInv s) (h : refillFromGlobalFree s core = some s') :
    SmpPoolInv s' := by
  unfold refillFromGlobalFree at h
  split at h
  · rename_i hlt
    split at h
    · cases h
    · rename_i _ sl restGf hgf
      cases h
      refine ⟨fun q => ?_, ?_⟩
      · have hsum := countPaCores_set_eq s.pools core
          { s.pools core with localFree := { sl with zeroed := false } :: (s.pools core).localFree }
          q numCores hlt
        have hq := hinv.1 q
        unfold countPaSystem at hq ⊢
        rw [hgf] at hq
        dsimp only [countPaPool] at hsum ⊢
        simp only [countPaList] at hsum hq ⊢
        omega
      · unfold totalSystemFrames
        have hsum := sumCoreFrames_set_eq s.pools core
          { s.pools core with localFree := { sl with zeroed := false } :: (s.pools core).localFree }
          numCores hlt
        have htot := hinv.2
        unfold totalSystemFrames at htot
        rw [hgf] at htot
        dsimp only [poolFrameCount] at hsum ⊢
        simp only [List.length_cons] at hsum htot ⊢
        omega
  · cases h

def witnessFramePoolSys : SmpFrameSystem :=
  {
    pools := fun c =>
      if c = 0 then { localFree := [], remoteFree := [], allocated := [] }
      else if c = 1 then
        { localFree := [], remoteFree := [],
          allocated := [{ pa := 0x1000, owner := 1, zeroed := false }] }
      else { localFree := [], remoteFree := [], allocated := [] }
    globalFree := [{ pa := 0x2000, owner := 0, zeroed := true }]
    totalFrames := 2
  }

theorem witness_pool_hol_bypass_local_free_and_zeroed :
    let dirtyDom1 : FrameSlot := { pa := 0x3000, owner := 1, zeroed := false }
    let cleanDom2 : FrameSlot := { pa := 0x4000, owner := 2, zeroed := true }
    let sys : SmpFrameSystem :=
      { pools := fun c => if c = 0 then { localFree := [dirtyDom1, cleanDom2], remoteFree := [], allocated := [] }
                          else { localFree := [], remoteFree := [], allocated := [] }
        globalFree := []
        totalFrames := 2 }
    ∃ s1 sl s2,
      allocPoolFrame sys 0 2 = some (s1, sl) ∧
      sl.pa = 0x4000 ∧
      sl.owner = 2 ∧
      sl.zeroed = false ∧
      localFreeFrame s1 0 0x4000 = some s2 ∧
      allocPoolFrame s2 0 3 = Option.none := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem witness_pool_remote_free_scrub_isolation :
    ∃ s1 s2 s3 s4 sl,
      remoteFreeFrame witnessFramePoolSys 1 0 0x1000 = some s1 ∧
      drainRemoteFree s1 0 = some s2 ∧
      allocPoolFrame s2 0 2 = Option.none ∧
      scrubLocalFree s2 0 0x1000 = some s3 ∧
      allocPoolFrame s3 0 2 = some (s4, sl) ∧
      sl.owner = 2 ∧ sl.pa = 0x1000 ∧ sl.zeroed = false ∧
      totalSystemFrames s4 = totalSystemFrames witnessFramePoolSys ∧
      countPaSystem s4 0x1000 = 1 := by
  let s1 : SmpFrameSystem := {
    witnessFramePoolSys with
    pools := setCpuPool
      (setCpuPool witnessFramePoolSys.pools 1 { localFree := [], remoteFree := [], allocated := [] })
      0 { localFree := [], remoteFree := [{ pa := 0x1000, owner := 1, zeroed := false }], allocated := [] }
  }
  let s2 : SmpFrameSystem := {
    s1 with
    pools := setCpuPool s1.pools 0
      { localFree := [{ pa := 0x1000, owner := 1, zeroed := false }], remoteFree := [], allocated := [] }
  }
  let s3 : SmpFrameSystem := {
    s2 with
    pools := setCpuPool s2.pools 0
      { localFree := [{ pa := 0x1000, owner := 1, zeroed := true }], remoteFree := [], allocated := [] }
  }
  let sl : FrameSlot := { pa := 0x1000, owner := 2, zeroed := false }
  let s4 : SmpFrameSystem := {
    s3 with
    pools := setCpuPool s3.pools 0 { localFree := [], remoteFree := [], allocated := [sl] }
  }
  have h1 : remoteFreeFrame witnessFramePoolSys 1 0 0x1000 = some s1 := rfl
  have h2 : drainRemoteFree s1 0 = some s2 := rfl
  have h3 : scrubLocalFree s2 0 0x1000 = some s3 := rfl
  have h4 : allocPoolFrame s3 0 2 = some (s4, sl) := rfl
  refine ⟨s1, s2, s3, s4, sl, h1, h2, rfl, h3, h4, rfl, rfl, rfl, ?_, ?_⟩
  · rw [allocPoolFrame_conserves_total s3 s4 0 2 sl h4]
    rw [scrubLocalFree_conserves_total s2 s3 0 0x1000 h3]
    rw [drainRemoteFree_conserves_total s1 s2 0 h2]
    exact remoteFreeFrame_conserves_total witnessFramePoolSys s1 1 0 0x1000 h1
  · rw [allocPoolFrame_preserves_countPa s3 s4 0 2 sl 0x1000 h4]
    rw [scrubLocalFree_preserves_countPa s2 s3 0 0x1000 0x1000 h3]
    rw [drainRemoteFree_preserves_countPa s1 s2 0 0x1000 h2]
    rw [remoteFreeFrame_preserves_countPa witnessFramePoolSys s1 1 0 0x1000 0x1000 h1]
    have hstep : ∀ n : Nat,
        countPaCores witnessFramePoolSys.pools n 0x1000 = (if 1 < n then 1 else 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
          simp only [countPaCores, ih]
          by_cases h0 : k = 0
          · subst h0; simp [witnessFramePoolSys, countPaPool, countPaList]
          · by_cases h1k : k = 1
            · subst h1k; simp [witnessFramePoolSys, countPaPool, countPaList]
            · simp [witnessFramePoolSys, h0, h1k, countPaPool, countPaList]
              split <;> split <;> omega
    unfold countPaSystem
    rw [hstep numCores]
    simp [numCores, witnessFramePoolSys, countPaList]

structure SgiRescheduleState where
  senderEpoch : Nat
  publishedEpoch : Nat
  dsbSyDone : Bool
  sgiSent : Bool
  sgiSentEpoch : Nat
  sgiEnforcedBarrier : Bool
  receiverIsbDone : Bool := false
  remoteAcked : Bool
  remoteObservedEpoch : Nat
deriving DecidableEq, Repr

def initSgiState : SgiRescheduleState :=
  {
    senderEpoch := 0
    publishedEpoch := 0
    dsbSyDone := false
    sgiSent := false
    sgiSentEpoch := 0
    sgiEnforcedBarrier := false
    receiverIsbDone := false
    remoteAcked := false
    remoteObservedEpoch := 0
  }

def sgiPublishUpdate (s : SgiRescheduleState) : SgiRescheduleState :=
  {
    s with
    senderEpoch := s.senderEpoch + 1
    dsbSyDone := false
    sgiSent := false
    sgiEnforcedBarrier := false
    receiverIsbDone := false
    remoteAcked := false
  }

def sgiPublishChecked (s : SgiRescheduleState) : Option SgiRescheduleState :=
  if s.sgiSent && !s.remoteAcked then
    Option.none
  else
    some (sgiPublishUpdate s)

def sgiDsbSy (s : SgiRescheduleState) : SgiRescheduleState :=
  {
    s with
    dsbSyDone := true
    publishedEpoch := s.senderEpoch
  }

def sgiSendIpi (s : SgiRescheduleState) : Option SgiRescheduleState :=
  if s.dsbSyDone then
    some {
      s with
      sgiSent := true
      sgiSentEpoch := s.publishedEpoch
      sgiEnforcedBarrier := true
      receiverIsbDone := false
    }
  else
    Option.none

def sgiSendIpiUnsafe (s : SgiRescheduleState) : SgiRescheduleState :=
  {
    s with
    sgiSent := true
    sgiSentEpoch := s.publishedEpoch
    sgiEnforcedBarrier := s.dsbSyDone
    receiverIsbDone := false
  }

def sgiReceiverIsb (s : SgiRescheduleState) : SgiRescheduleState :=
  if s.sgiSent then { s with receiverIsbDone := true } else s

def sgiRemoteAck (s : SgiRescheduleState) (observedStale : Bool) : SgiRescheduleState :=
  if !s.sgiSent then
    s
  else if s.sgiEnforcedBarrier && s.receiverIsbDone then
    { s with remoteAcked := true, remoteObservedEpoch := s.sgiSentEpoch }
  else
    {
      s with
      remoteAcked := true
      remoteObservedEpoch := if observedStale then s.remoteObservedEpoch else s.senderEpoch
    }

structure SgiInv (s : SgiRescheduleState) : Prop where
  pubBound : s.publishedEpoch ≤ s.senderEpoch
  dsbPub : s.dsbSyDone = true → s.publishedEpoch = s.senderEpoch
  sentFresh : s.sgiSent = true → s.sgiEnforcedBarrier = true → s.sgiSentEpoch = s.senderEpoch
  ackFresh : s.remoteAcked = true → s.sgiEnforcedBarrier = true →
    s.receiverIsbDone = true → s.remoteObservedEpoch = s.senderEpoch

theorem initSgiState_inv : SgiInv initSgiState := by
  refine ⟨Nat.le_refl 0, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

theorem sgiPublishChecked_rejects_inflight (s : SgiRescheduleState)
    (hsent : s.sgiSent = true) (hnoack : s.remoteAcked = false) :
    sgiPublishChecked s = Option.none := by
  simp [sgiPublishChecked, hsent, hnoack]

theorem sgiSendIpi_rejects_without_dsb_sy (s : SgiRescheduleState) (hno : s.dsbSyDone = false) :
    sgiSendIpi s = Option.none := by
  simp [sgiSendIpi, hno]

theorem sgiPublishUpdate_clears_dsb_sy (s : SgiRescheduleState) :
    (sgiPublishUpdate s).dsbSyDone = false ∧
    (sgiPublishUpdate s).senderEpoch = s.senderEpoch + 1 ∧
    sgiSendIpi (sgiPublishUpdate s) = Option.none := by
  simp [sgiPublishUpdate, sgiSendIpi]

theorem sgiDsbSy_publishes_sender_epoch (s : SgiRescheduleState) :
    (sgiDsbSy s).dsbSyDone = true ∧ (sgiDsbSy s).publishedEpoch = s.senderEpoch := by
  simp [sgiDsbSy]

theorem sgiSendIpi_requires_dsb_sy_and_sets_epoch (s s' : SgiRescheduleState)
    (hinv : SgiInv s) (hsend : sgiSendIpi s = some s') :
    s.dsbSyDone = true ∧ s'.sgiSent = true ∧ s'.sgiEnforcedBarrier = true ∧
    s'.sgiSentEpoch = s.senderEpoch := by
  unfold sgiSendIpi at hsend
  split at hsend
  · rename_i hd
    cases hsend
    exact ⟨hd, rfl, rfl, hinv.dsbPub hd⟩
  · cases hsend

theorem sgi_safe_protocol_preserves_inv (s : SgiRescheduleState) (observedStale : Bool)
    (hinv : SgiInv s) (hidle : !(s.sgiSent && !s.remoteAcked) = true) :
    ∃ s1 s3,
      sgiPublishChecked s = some s1 ∧
      sgiSendIpi (sgiDsbSy s1) = some s3 ∧
      SgiInv (sgiRemoteAck (sgiReceiverIsb s3) observedStale) ∧
      (sgiRemoteAck (sgiReceiverIsb s3) observedStale).remoteAcked = true ∧
      (sgiRemoteAck (sgiReceiverIsb s3) observedStale).remoteObservedEpoch = s.senderEpoch + 1 := by
  have hpub : sgiPublishChecked s = some (sgiPublishUpdate s) := by
    unfold sgiPublishChecked
    have hf : (s.sgiSent && !s.remoteAcked) = false := by
      cases hb : (s.sgiSent && !s.remoteAcked) <;> simp_all
    simp [hf]
  have hpubInv : s.publishedEpoch ≤ s.senderEpoch + 1 := Nat.le_succ_of_le hinv.pubBound
  refine ⟨sgiPublishUpdate s, _, hpub, rfl, ?_, rfl, rfl⟩
  refine ⟨Nat.le_refl _, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sgi_unsafe_no_dsb_allows_stale_observation (s : SgiRescheduleState)
    (hstale : s.remoteObservedEpoch ≤ s.senderEpoch) :
    let s1 := sgiPublishUpdate s
    let s2 := sgiSendIpiUnsafe s1
    let s3 := sgiRemoteAck (sgiReceiverIsb s2) true
    s3.remoteAcked = true ∧ s3.remoteObservedEpoch < s3.senderEpoch := by
  dsimp only [sgiPublishUpdate, sgiSendIpiUnsafe, sgiReceiverIsb, sgiRemoteAck]
  exact ⟨rfl, Nat.lt_succ_of_le hstale⟩

theorem sgi_missing_receiver_isb_allows_stale_observation (s : SgiRescheduleState)
    (hstale : s.remoteObservedEpoch ≤ s.senderEpoch) :
    let s1 := sgiPublishUpdate s
    let s2 := sgiDsbSy s1
    match sgiSendIpi s2 with
    | Option.none => False
    | some s3 => (sgiRemoteAck s3 true).remoteObservedEpoch < (sgiRemoteAck s3 true).senderEpoch := by
  dsimp only [sgiPublishUpdate, sgiDsbSy, sgiSendIpi, sgiRemoteAck]
  exact Nat.lt_succ_of_le hstale

theorem witness_sgi_missing_dsb_sy_and_isb_attacks :
    let s1 := sgiPublishUpdate initSgiState
    let s2 := sgiSendIpiUnsafe s1
    let s3 := sgiRemoteAck (sgiReceiverIsb s2) true
    sgiSendIpi s1 = Option.none ∧
    s3.remoteAcked = true ∧
    s3.remoteObservedEpoch = 0 ∧
    s3.senderEpoch = 1 ∧
    (∃ sSafe,
      sgiSendIpi (sgiDsbSy s1) = some sSafe ∧
      sgiPublishChecked sSafe = Option.none ∧
      (sgiRemoteAck sSafe true).remoteObservedEpoch = 0 ∧
      (sgiRemoteAck (sgiReceiverIsb sSafe) true).remoteObservedEpoch = 1) := by
  refine ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩

def freeNodeMagic32 : BitVec 32 := 0x46524545#32

structure SlabNodeHeader where
  next : BitVec 64
  sizeClass : BitVec 32
  magicTag : BitVec 32
  scrubbed : Bool
deriving DecidableEq, Repr

def slabFreeChecked (node : SlabNodeHeader) (sizeClass : BitVec 32) : Option SlabNodeHeader :=
  if node.magicTag == freeNodeMagic32 then none
  else some { node with magicTag := freeNodeMagic32, sizeClass := sizeClass, scrubbed := true }

def physRamMinPa64 : BitVec 64 := 0x40000000#64
def physRamMaxPa64 : BitVec 64 := 0x100000000#64
def kernelVaOffset64 : BitVec 64 := 0xFFFFFF8000000000#64
def pageBytes64 : BitVec 64 := 4096#64

structure PhysPagePoolState where
  basePa : BitVec 64
  vaBase : BitVec 64
  totalPages : Nat
  freeCount : Nat
  allocatedMask : BitVec 64
  seeded : Bool
  scrubbed : Bool
deriving DecidableEq, Repr

def physPageSeedChecked (basePa : BitVec 64) (count : Nat) : Option PhysPagePoolState :=
  if basePa == 0#64 || (basePa &&& 0xFFF#64) != 0#64 then none
  else if basePa < physRamMinPa64 || basePa ≥ physRamMaxPa64 then none
  else if count == 0 || count > 64 then none
  else
    let span : BitVec 64 := BitVec.ofNat 64 (count * 4096)
    if span > physRamMaxPa64 - basePa then none
    else some {
      basePa := basePa
      vaBase := 0#64
      totalPages := count
      freeCount := count
      allocatedMask := 0#64
      seeded := true
      scrubbed := false
    }

def physPageBindVaChecked (pool : PhysPagePoolState) (vaBase : BitVec 64) : Option PhysPagePoolState :=
  if !pool.seeded || pool.vaBase != 0#64 || pool.freeCount != pool.totalPages then none
  else if vaBase == 0#64 || (vaBase &&& 0xFFF#64) != 0#64 then none
  else if vaBase != pool.basePa + kernelVaOffset64 then none
  else some { pool with vaBase := vaBase, scrubbed := true }

def physPagePaToVaChecked (pool : PhysPagePoolState) (pa : BitVec 64) : Option (BitVec 64) :=
  if !pool.seeded || pool.vaBase == 0#64 || (pa &&& 0xFFF#64) != 0#64 then none
  else if pa < pool.basePa then none
  else
    let off := pa - pool.basePa
    if off.toNat ≥ pool.totalPages * 4096 then none
    else some (pool.vaBase + off)

def physFreePageChecked (pool : PhysPagePoolState) (pa : BitVec 64) : Option PhysPagePoolState :=
  if !pool.seeded || pool.vaBase == 0#64 || (pa &&& 0xFFF#64) != 0#64 || pa < pool.basePa then none
  else
    let off := pa - pool.basePa
    let idx := off.toNat / 4096
    if idx ≥ pool.totalPages then none
    else
      let bit := 1#64 <<< idx
      if (pool.allocatedMask &&& bit) == 0#64 then none
      else some {
        pool with
        allocatedMask := pool.allocatedMask &&& ~~~bit
        freeCount := pool.freeCount + 1
        scrubbed := true
      }

structure SchedCtx64 where
  id : BitVec 32
  budgetNs : BitVec 64
  remainingNs : BitVec 64
  periodNs : BitVec 64
  nextReplenishNs : BitVec 64
  priority : BitVec 32
  runnable : Bool
  killed : Bool
  fpDirty : Bool
  domainId : BitVec 32
  asid : BitVec 16
  asidGeneration : BitVec 64
  ttbr0Pa : BitVec 64
deriving DecidableEq, Repr

def u64Max64 : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64

def schedTaskReplenish64 (t : SchedCtx64) (nowNs : BitVec 64) : SchedCtx64 :=
  if !t.killed && t.periodNs > 0#64 && nowNs ≥ t.nextReplenishNs then
    let effBudget := if t.budgetNs ≤ t.periodNs then t.budgetNs else t.periodNs
    let nextRep :=
      if u64Max64 - nowNs < t.periodNs then u64Max64
      else nowNs + t.periodNs
    { t with remainingNs := effBudget, nextReplenishNs := nextRep }
  else t

def schedIsValidEl0Ctx64 (ctx : SchedCtx64) : Bool :=
  !ctx.killed && ctx.runnable &&
  ctx.domainId != 0#32 && ctx.asid != 0#16 && ctx.asidGeneration != 0#64 &&
  ctx.ttbr0Pa != 0#64 && (ctx.ttbr0Pa &&& 0xFFF#64) == 0#64 &&
  (ctx.ttbr0Pa &&& ~~~0x0000_FFFF_FFFF_F000#64) == 0#64

structure RmodeSwitchState where
  activeIdx : Nat
  activeAsid : BitVec 16
  activeTtbr0 : BitVec 64
  activeDomain : BitVec 32
  bhbCleared : Bool
  fpCleared : Bool
deriving DecidableEq, Repr

def rmodeSwitchContextChecked (st : RmodeSwitchState) (toIdx : Nat)
    (toCtx : SchedCtx64) (nextTtbr0 : BitVec 64) : Option RmodeSwitchState :=
  if toCtx.killed || !toCtx.runnable || toCtx.remainingNs == 0#64 then none
  else if !schedIsValidEl0Ctx64 toCtx then none
  else if nextTtbr0 != toCtx.ttbr0Pa then none
  else
    let crossDom := st.activeDomain != toCtx.domainId
    some {
      activeIdx := toIdx
      activeAsid := toCtx.asid
      activeTtbr0 := nextTtbr0
      activeDomain := toCtx.domainId
      bhbCleared := if crossDom then true else st.bhbCleared
      fpCleared := if crossDom then true else st.fpCleared
    }

theorem slabFreeChecked_rejects_double_free (node : SlabNodeHeader) (cls1 cls2 : BitVec 32)
    (node1 : SlabNodeHeader)
    (h1 : slabFreeChecked node cls1 = some node1) :
    slabFreeChecked node1 cls2 = none := by
  unfold slabFreeChecked at h1 ⊢
  split at h1
  · contradiction
  · cases h1
    simp

theorem physPageBindVaChecked_rejects_wrong_va_offset (pool : PhysPagePoolState) (vaBase : BitVec 64)
    (hWrong : vaBase ≠ pool.basePa + kernelVaOffset64) :
    physPageBindVaChecked pool vaBase = none := by
  unfold physPageBindVaChecked
  split
  · rfl
  · split
    · rfl
    · simp [hWrong]

theorem physFreePageChecked_rejects_unallocated_or_double_free (pool : PhysPagePoolState)
    (pa : BitVec 64) (hUnalloc : (pool.allocatedMask &&& (1#64 <<< ((pa - pool.basePa).toNat / 4096))) = 0#64) :
    physFreePageChecked pool pa = none := by
  unfold physFreePageChecked
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [hUnalloc]
      simp

theorem schedTaskReplenish64_saturates_never_wraps (t : SchedCtx64) (nowNs : BitVec 64)
    (hActive : t.killed = false ∧ t.periodNs > 0#64 ∧ nowNs ≥ t.nextReplenishNs) :
    let t' := schedTaskReplenish64 t nowNs
    t'.remainingNs ≤ t.periodNs ∧
    t'.nextReplenishNs ≥ nowNs := by
  unfold schedTaskReplenish64
  have hC : (!t.killed && t.periodNs > 0#64 && nowNs ≥ t.nextReplenishNs) = true := by
    simp [hActive.1, hActive.2.1, hActive.2.2]
  simp only [hC, ↓reduceIte]
  constructor
  · split
    · assumption
    · exact BitVec.le_refl _
  · split
    · change nowNs.toNat ≤ u64Max64.toNat
      have hlt : nowNs.toNat < 2 ^ 64 := nowNs.isLt
      have hu : u64Max64.toNat = 2 ^ 64 - 1 := by decide
      omega
    · rename_i hno
      change ¬ ((u64Max64 - nowNs).toNat < t.periodNs.toNat) at hno
      have h1 : nowNs.toNat + t.periodNs.toNat < 2 ^ 64 := by
        have hs : (u64Max64 - nowNs).toNat = u64Max64.toNat - nowNs.toNat :=
          BitVec.toNat_sub_of_le (by
            have hu : u64Max64.toNat = 2 ^ 64 - 1 := by decide
            have hn := nowNs.isLt
            change nowNs.toNat ≤ u64Max64.toNat; omega)
        have hu : u64Max64.toNat = 2 ^ 64 - 1 := by decide
        omega
      change nowNs.toNat ≤ (nowNs + t.periodNs).toNat
      rw [BitVec.toNat_add]
      have hmod : (nowNs.toNat + t.periodNs.toNat) % 2 ^ 64 = nowNs.toNat + t.periodNs.toNat :=
        Nat.mod_eq_of_lt h1
      omega

theorem schedIsValidEl0Ctx64_rejects_kernel_ttbr0_or_zero_asid (ctx : SchedCtx64)
    (hBad : ctx.asid = 0#16 ∨ ctx.asidGeneration = 0#64 ∨ ctx.domainId = 0#32 ∨
      ctx.ttbr0Pa = 0#64 ∨ (ctx.ttbr0Pa &&& ~~~0x0000_FFFF_FFFF_F000#64) ≠ 0#64) :
    schedIsValidEl0Ctx64 ctx = false := by
  unfold schedIsValidEl0Ctx64
  rcases hBad with h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp only [Bool.and_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq]
    by_cases hk : (ctx.killed = true ∨ ctx.runnable = false ∨ ctx.domainId = 0#32 ∨
        ctx.asid = 0#16 ∨ ctx.asidGeneration = 0#64 ∨ ctx.ttbr0Pa = 0#64 ∨
        ctx.ttbr0Pa &&& 0xFFF#64 ≠ 0#64)
    · rcases hk with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> simp [h1]
    · right; exact beq_eq_false_iff_ne.mpr h

theorem rmodeSwitchContextChecked_syncs_asid_ttbr0_and_scrubs_cross_domain
    (st st' : RmodeSwitchState) (toIdx : Nat) (toCtx : SchedCtx64) (nextTtbr0 : BitVec 64)
    (hCross : st.activeDomain ≠ toCtx.domainId)
    (h : rmodeSwitchContextChecked st toIdx toCtx nextTtbr0 = some st') :
    st'.activeIdx = toIdx ∧
    st'.activeAsid = toCtx.asid ∧
    st'.activeTtbr0 = toCtx.ttbr0Pa ∧
    st'.activeDomain = toCtx.domainId ∧
    st'.bhbCleared = true ∧
    st'.fpCleared = true := by
  unfold rmodeSwitchContextChecked at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i hEq
        have heq : nextTtbr0 = toCtx.ttbr0Pa := by
          cases hb : (nextTtbr0 != toCtx.ttbr0Pa) with
          | true => exact absurd hb hEq
          | false => exact bne_eq_false_iff_eq.mp hb
        have hc : (st.activeDomain != toCtx.domainId) = true := bne_iff_ne.mpr hCross
        cases h
        exact ⟨rfl, rfl, heq, rfl, by simp [hc], by simp [hc]⟩

theorem rmodeSwitchContextChecked_rejects_ttbr0_mismatch
    (st : RmodeSwitchState) (toIdx : Nat) (toCtx : SchedCtx64) (nextTtbr0 : BitVec 64)
    (hmis : nextTtbr0 ≠ toCtx.ttbr0Pa) :
    rmodeSwitchContextChecked st toIdx toCtx nextTtbr0 = none := by
  unfold rmodeSwitchContextChecked
  split
  · rfl
  · split
    · rfl
    · simp [hmis]

end BraceKernel
