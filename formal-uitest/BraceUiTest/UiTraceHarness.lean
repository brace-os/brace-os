import BraceUiTest.SimdPixelOracle

set_option autoImplicit false

namespace BraceUiTest

def oneQ16 : Int := 65536
def maxPosQ16 : Int := 268435456
def maxVelQ16 : Int := 536870912
def springMaxSteps : Nat := 240
def backCommitProgress : Nat := 350
def flingVelThreshold : Int := 600
def backCancelVelThreshold : Int := -250
def minTouchTargetDp : Nat := 48
def splitDividerDp : Nat := 8
def splitMinPaneDp : Nat := 220
def minPromptDwellMs : Nat := 250
def wcagBwCrossover : Nat := 1791
def budget120HzUs : Nat := 8333

def minSplitScreenH : Nat := 2 * splitMinPaneDp + splitDividerDp
def maxWidgetDepth : Nat := 16
def wcagLumMax : Nat := 10000
def wcagLumOffset : Nat := 500
def wcagMinNumerator : Nat := 9
def wcagMinDenominator : Nat := 2

def ltpoHoldoffMs : Nat := 150
def ltpoMinDwellMs : Nat := 100
def ltpoIdle10HzMs : Nat := 500
def ltpoIdle1HzMs : Nat := 1500

theorem minSplitScreenH_eq : minSplitScreenH = 448 := by
  decide

theorem zOrder_hierarchy_strict :
    zSplitDivider < zSystemHud ∧ zSystemHud < zHardwareOverlay := by
  decide

theorem oneQ16_lt_maxPosQ16 : oneQ16 < maxPosQ16 := by
  decide

theorem maxPosQ16_lt_maxVelQ16 : maxPosQ16 < maxVelQ16 := by
  decide

theorem backCancelVelThreshold_neg : backCancelVelThreshold < 0 := by
  decide

structure FrameSliceBudget where
  touchIrqUs : Nat
  gestureRouterUs : Nat
  springStepUs : Nat
  layoutClipUs : Nat
  gpuEncodeUs : Nat
  gpuRasterUs : Nat
  jitterGuardUs : Nat
  deriving Repr, DecidableEq

def FrameSliceBudget.totalUs (b : FrameSliceBudget) : Nat :=
  b.touchIrqUs + b.gestureRouterUs + b.springStepUs +
  b.layoutClipUs + b.gpuEncodeUs + b.gpuRasterUs + b.jitterGuardUs

def checkFrameBudgetUs (b : FrameSliceBudget) : Bool :=
  decide (b.totalUs ≤ budget120HzUs)

def canonical120HzSlice : FrameSliceBudget :=
  { touchIrqUs := 400
    gestureRouterUs := 300
    springStepUs := 200
    layoutClipUs := 1100
    gpuEncodeUs := 1400
    gpuRasterUs := 4133
    jitterGuardUs := 800 }

theorem frame120Hz_slice_sum_eq_budget :
    canonical120HzSlice.totalUs = budget120HzUs := by
  decide

theorem frame120Hz_slice_check_ok :
    checkFrameBudgetUs canonical120HzSlice = true := by
  decide

def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo
  else if x > hi then hi
  else x

def clampPosQ16 (pos : Int) : Int :=
  clampInt pos (-maxPosQ16) maxPosQ16

def clampVelQ16 (vel : Int) : Int :=
  clampInt vel (-maxVelQ16) maxVelQ16

theorem clampInt_ge_lo (x lo hi : Int) (h : lo ≤ hi) :
    lo ≤ clampInt x lo hi := by
  unfold clampInt
  split <;> omega

theorem clampInt_le_hi (x lo hi : Int) (h : lo ≤ hi) :
    clampInt x lo hi ≤ hi := by
  unfold clampInt
  split <;> omega

theorem clampInt_id_of_bounds (x lo hi : Int) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clampInt x lo hi = x := by
  unfold clampInt
  have h1 : ¬ x < lo := by omega
  have h2 : ¬ x > hi := by omega
  simp [h1, h2]

theorem clampPosQ16_bounded (pos : Int) :
    -maxPosQ16 ≤ clampPosQ16 pos ∧ clampPosQ16 pos ≤ maxPosQ16 := by
  unfold clampPosQ16
  constructor
  · exact clampInt_ge_lo pos (-maxPosQ16) maxPosQ16 (by decide)
  · exact clampInt_le_hi pos (-maxPosQ16) maxPosQ16 (by decide)

theorem clampVelQ16_bounded (vel : Int) :
    -maxVelQ16 ≤ clampVelQ16 vel ∧ clampVelQ16 vel ≤ maxVelQ16 := by
  unfold clampVelQ16
  constructor
  · exact clampInt_ge_lo vel (-maxVelQ16) maxVelQ16 (by decide)
  · exact clampInt_le_hi vel (-maxVelQ16) maxVelQ16 (by decide)

theorem clampPosQ16_idempotent (pos : Int) :
    clampPosQ16 (clampPosQ16 pos) = clampPosQ16 pos := by
  have hb := clampPosQ16_bounded pos
  exact clampInt_id_of_bounds (clampPosQ16 pos) (-maxPosQ16) maxPosQ16 hb.1 hb.2

def stepSpringQ16 (pos vel target : Int) (instant : Bool) : Int × Int :=
  let tgt := clampPosQ16 target
  if instant then
    (tgt, 0)
  else
    let p := clampPosQ16 pos
    let v := clampVelQ16 vel
    let disp := tgt - p
    let raw := Int.tdiv (disp + v) 4
    let vStep :=
      if raw == 0 && disp != 0 && v == 0 then
        if disp > 0 then 1 else -1
      else
        raw
    let nextVel := clampVelQ16 vStep
    let nextPos := clampPosQ16 (p + nextVel)
    (nextPos, nextVel)

theorem stepSpringQ16_instant_eq (pos vel target : Int) :
    stepSpringQ16 pos vel target true = (clampPosQ16 target, 0) := by
  simp [stepSpringQ16]

theorem stepSpringQ16_pos_bounded (pos vel target : Int) (instant : Bool) :
    -maxPosQ16 ≤ (stepSpringQ16 pos vel target instant).1 ∧
    (stepSpringQ16 pos vel target instant).1 ≤ maxPosQ16 := by
  unfold stepSpringQ16
  cases instant
  · exact clampPosQ16_bounded _
  · exact clampPosQ16_bounded target

theorem stepSpringQ16_vel_bounded (pos vel target : Int) (instant : Bool) :
    -maxVelQ16 ≤ (stepSpringQ16 pos vel target instant).2 ∧
    (stepSpringQ16 pos vel target instant).2 ≤ maxVelQ16 := by
  unfold stepSpringQ16
  cases instant
  · exact clampVelQ16_bounded _
  · simp [maxVelQ16]

theorem stepSpringQ16_fixed_point (target : Int) (instant : Bool) :
    let t := clampPosQ16 target
    stepSpringQ16 t 0 t instant = (t, 0) := by
  intro t
  have ht : clampPosQ16 t = t := clampPosQ16_idempotent target
  have hv : clampVelQ16 0 = 0 := by decide
  cases instant
  · simp [stepSpringQ16, ht, hv]
  · simp [stepSpringQ16, ht]

theorem stepSpringQ16_deadzone_pos (pos target : Int)
    (hp : -maxPosQ16 ≤ pos ∧ pos ≤ maxPosQ16)
    (ht : -maxPosQ16 ≤ target ∧ target ≤ maxPosQ16)
    (hdispPos : 0 < target - pos)
    (hrawZero : Int.tdiv (target - pos) 4 = 0) :
    stepSpringQ16 pos 0 target false = (pos + 1, 1) := by
  unfold stepSpringQ16
  have hcp : clampPosQ16 pos = pos := clampInt_id_of_bounds pos (-maxPosQ16) maxPosQ16 hp.1 hp.2
  have hct : clampPosQ16 target = target := clampInt_id_of_bounds target (-maxPosQ16) maxPosQ16 ht.1 ht.2
  have hcv : clampVelQ16 0 = 0 := by decide
  have hcv1 : clampVelQ16 1 = 1 := by decide
  have hne : (target - pos != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    omega
  have hlt : pos < target := by omega
  have hcp1 : clampPosQ16 (pos + 1) = pos + 1 :=
    clampInt_id_of_bounds (pos + 1) (-maxPosQ16) maxPosQ16 (by omega) (by omega)
  simp [hcp, hct, hcv, hrawZero, hne, hlt, hcv1, hcp1]

theorem stepSpringQ16_deadzone_neg (pos target : Int)
    (hp : -maxPosQ16 ≤ pos ∧ pos ≤ maxPosQ16)
    (ht : -maxPosQ16 ≤ target ∧ target ≤ maxPosQ16)
    (hdispNeg : target - pos < 0)
    (hrawZero : Int.tdiv (target - pos) 4 = 0) :
    stepSpringQ16 pos 0 target false = (pos - 1, -1) := by
  unfold stepSpringQ16
  have hcp : clampPosQ16 pos = pos := clampInt_id_of_bounds pos (-maxPosQ16) maxPosQ16 hp.1 hp.2
  have hct : clampPosQ16 target = target := clampInt_id_of_bounds target (-maxPosQ16) maxPosQ16 ht.1 ht.2
  have hcv : clampVelQ16 0 = 0 := by decide
  have hcv1 : clampVelQ16 (-1) = -1 := by decide
  have hne : (target - pos != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    omega
  have hnotLt : ¬ pos < target := by omega
  have hcp1 : clampPosQ16 (pos + -1) = pos - 1 := by
    have heq : pos + -1 = pos - 1 := by omega
    rw [heq]
    exact clampInt_id_of_bounds (pos - 1) (-maxPosQ16) maxPosQ16 (by omega) (by omega)
  simp [hcp, hct, hcv, hrawZero, hne, hnotLt, hcv1, hcp1]

theorem stepSpringQ16_fast (pos vel target nextVel : Int)
    (hp : -maxPosQ16 ≤ pos ∧ pos ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ vel ∧ vel ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ target ∧ target ≤ maxPosQ16)
    (hraw : Int.tdiv (target - pos + vel) 4 = nextVel)
    (hne : nextVel ≠ 0)
    (hnv : -maxVelQ16 ≤ nextVel ∧ nextVel ≤ maxVelQ16)
    (hnp : -maxPosQ16 ≤ pos + nextVel ∧ pos + nextVel ≤ maxPosQ16) :
    stepSpringQ16 pos vel target false = (pos + nextVel, nextVel) := by
  unfold stepSpringQ16
  have hcp : clampPosQ16 pos = pos := clampInt_id_of_bounds pos (-maxPosQ16) maxPosQ16 hp.1 hp.2
  have hcv : clampVelQ16 vel = vel := clampInt_id_of_bounds vel (-maxVelQ16) maxVelQ16 hv.1 hv.2
  have hct : clampPosQ16 target = target := clampInt_id_of_bounds target (-maxPosQ16) maxPosQ16 ht.1 ht.2
  have hcnv : clampVelQ16 nextVel = nextVel := clampInt_id_of_bounds nextVel (-maxVelQ16) maxVelQ16 hnv.1 hnv.2
  have hcnp : clampPosQ16 (pos + nextVel) = pos + nextVel :=
    clampInt_id_of_bounds (pos + nextVel) (-maxPosQ16) maxPosQ16 hnp.1 hnp.2
  simp only [Bool.false_eq_true, ↓reduceIte, hcp, hcv, hct, hraw]
  have hcond : (nextVel == 0 && target - pos != 0 && vel == 0) = false := by
    simp [hne]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, hcnv, hcnp]

theorem stepSpringQ16_zero_from_vel (pos vel target : Int)
    (hp : -maxPosQ16 ≤ pos ∧ pos ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ vel ∧ vel ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ target ∧ target ≤ maxPosQ16)
    (hvelNe : vel ≠ 0)
    (hraw : Int.tdiv (target - pos + vel) 4 = 0) :
    stepSpringQ16 pos vel target false = (pos, 0) := by
  unfold stepSpringQ16
  have hcp : clampPosQ16 pos = pos := clampInt_id_of_bounds pos (-maxPosQ16) maxPosQ16 hp.1 hp.2
  have hcv : clampVelQ16 vel = vel := clampInt_id_of_bounds vel (-maxVelQ16) maxVelQ16 hv.1 hv.2
  have hct : clampPosQ16 target = target := clampInt_id_of_bounds target (-maxPosQ16) maxPosQ16 ht.1 ht.2
  have hcv0 : clampVelQ16 0 = 0 := by decide
  simp only [Bool.false_eq_true, ↓reduceIte, hcp, hcv, hct, hraw]
  have hcond : ((0 : Int) == 0 && target - pos != 0 && vel == 0) = false := by
    simp [hvelNe]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, hcv0, Int.add_zero, hcp]

theorem clampInt_neg_symm (x bound : Int) (hb : 0 ≤ bound) :
    clampInt (-x) (-bound) bound = -clampInt x (-bound) bound := by
  unfold clampInt
  split <;> split <;> omega

theorem stepSpringQ16_neg (pos vel target : Int) (instant : Bool) :
    stepSpringQ16 (-pos) (-vel) (-target) instant =
      let r := stepSpringQ16 pos vel target instant
      (-r.1, -r.2) := by
  have hcpos : ∀ z : Int, clampPosQ16 (-z) = -clampPosQ16 z :=
    fun z => clampInt_neg_symm z maxPosQ16 (by decide)
  have hcvel : ∀ z : Int, clampVelQ16 (-z) = -clampVelQ16 z :=
    fun z => clampInt_neg_symm z maxVelQ16 (by decide)
  cases instant
  · unfold stepSpringQ16
    simp only [Bool.false_eq_true, ↓reduceIte, hcpos, hcvel]
    generalize clampPosQ16 pos = p
    generalize clampVelQ16 vel = v
    generalize clampPosQ16 target = t
    have hdisp : -t - -p = -(t - p) := by omega
    have hsum : -(t - p) + -v = -(t - p + v) := by omega
    have htdiv : Int.tdiv (-(t - p + v)) 4 = -Int.tdiv (t - p + v) 4 := Int.neg_tdiv _ _
    simp only [hdisp, hsum, htdiv]
    have hstep_eq :
        (if (-Int.tdiv (t - p + v) 4 == 0 && -(t - p) != 0 && -v == 0) = true then
          if -(t - p) > 0 then (1 : Int) else -1
        else -Int.tdiv (t - p + v) 4) =
        -(if (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true then
          if t - p > 0 then (1 : Int) else -1
        else Int.tdiv (t - p + v) 4) := by
      generalize Int.tdiv (t - p + v) 4 = raw
      generalize t - p = disp
      split <;> split <;> simp_all only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        gt_iff_lt] <;> omega
    rw [hstep_eq, hcvel]
    have hadd :
        -p + -clampVelQ16
          (if (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true then
            if t - p > 0 then (1 : Int) else -1
          else Int.tdiv (t - p + v) 4) =
        -(p + clampVelQ16
          (if (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true then
            if t - p > 0 then (1 : Int) else -1
          else Int.tdiv (t - p + v) 4)) := by omega
    rw [hadd, hcpos]
  · simp [stepSpringQ16, hcpos]

def springPot (p v tgt : Int) : Nat :=
  (tgt - p).natAbs + (tgt - p - v).natAbs

private theorem int_tdiv4_rem_bound (s : Int) :
    -3 ≤ s - 4 * Int.tdiv s 4 ∧ s - 4 * Int.tdiv s 4 ≤ 3 := by
  have hq : Int.tdiv s 4 = if s ≥ 0 then s / 4 else -((-s) / 4) := by
    by_cases hs : s ≥ 0
    · simp only [hs, ↓reduceIte]
      exact Int.tdiv_eq_ediv_of_nonneg hs
    · simp only [hs, ↓reduceIte]
      have hneg : -s ≥ 0 := by omega
      have ht : Int.tdiv (-s) 4 = (-s) / 4 := Int.tdiv_eq_ediv_of_nonneg hneg
      have hsym : Int.tdiv (-s) 4 = -Int.tdiv s 4 := Int.neg_tdiv s 4
      omega
  rw [hq]
  split <;> omega

private theorem int_tdiv4_exact_bound (s : Int) :
    (Int.tdiv s 4 > 0 → 4 * Int.tdiv s 4 ≤ s ∧ s ≤ 4 * Int.tdiv s 4 + 3) ∧
    (Int.tdiv s 4 < 0 → 4 * Int.tdiv s 4 - 3 ≤ s ∧ s ≤ 4 * Int.tdiv s 4) ∧
    (Int.tdiv s 4 = 0 → -3 ≤ s ∧ s ≤ 3) := by
  have hq : Int.tdiv s 4 = if s ≥ 0 then s / 4 else -((-s) / 4) := by
    by_cases hs : s ≥ 0
    · simp only [hs, ↓reduceIte]
      exact Int.tdiv_eq_ediv_of_nonneg hs
    · simp only [hs, ↓reduceIte]
      have hneg : -s ≥ 0 := by omega
      have ht : Int.tdiv (-s) 4 = (-s) / 4 := Int.tdiv_eq_ediv_of_nonneg hneg
      have hsym : Int.tdiv (-s) 4 = -Int.tdiv s 4 := Int.neg_tdiv s 4
      omega
  rw [hq]
  split <;> omega

private theorem clampPosQ16_pot_le (p q t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16) (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16) :
    (t - clampPosQ16 (p + q)).natAbs ≤ (t - (p + q)).natAbs ∧
    (t - clampPosQ16 (p + q) - q).natAbs ≤ (t - (p + q) - q).natAbs := by
  unfold clampPosQ16 clampInt
  split
  · have hlo : p + q < -maxPosQ16 := by assumption
    constructor <;> omega
  · split
    · have hhi : p + q > maxPosQ16 := by assumption
      constructor <;> omega
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem stepSpringQ16_pot_contract (p v t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hbig : springPot p v t ≥ 10) :
    4 * springPot (stepSpringQ16 p v t false).1 (stepSpringQ16 p v t false).2 t ≤
      3 * springPot p v t + 9 := by
  unfold stepSpringQ16
  have hcp : clampPosQ16 p = p := clampInt_id_of_bounds p (-maxPosQ16) maxPosQ16 hp.1 hp.2
  have hcv : clampVelQ16 v = v := clampInt_id_of_bounds v (-maxVelQ16) maxVelQ16 hv.1 hv.2
  have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
  simp only [Bool.false_eq_true, ↓reduceIte, hcp, hcv, hct]
  have hr := int_tdiv4_rem_bound (t - p + v)
  have hraw_ne_or_v_ne : ¬ (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true := by
    intro hbad
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
    unfold springPot at hbig
    omega
  simp only [hraw_ne_or_v_ne, Bool.false_eq_true, ↓reduceIte]
  have hq_bound : -maxVelQ16 ≤ Int.tdiv (t - p + v) 4 ∧ Int.tdiv (t - p + v) 4 ≤ maxVelQ16 := by
    unfold maxPosQ16 maxVelQ16 at *
    omega
  have hcq : clampVelQ16 (Int.tdiv (t - p + v) 4) = Int.tdiv (t - p + v) 4 :=
    clampInt_id_of_bounds _ (-maxVelQ16) maxVelQ16 hq_bound.1 hq_bound.2
  rw [hcq]
  have hclamp_le := clampPosQ16_pot_le p (Int.tdiv (t - p + v) 4) t hp ht
  unfold springPot at hbig ⊢
  omega

private theorem springPot_shrinks_by_step (M : Nat) (_hM : M ≥ 10)
    (p v t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hpot : springPot p v t ≤ M) :
    springPot (stepSpringQ16 p v t false).1 (stepSpringQ16 p v t false).2 t ≤
      if springPot p v t ≥ 10 then (3 * M + 9) / 4 else 9 := by
  by_cases hbig : springPot p v t ≥ 10
  · simp only [hbig, ↓reduceIte]
    have hc := stepSpringQ16_pot_contract p v t hp hv ht hbig
    omega
  · simp only [hbig, ↓reduceIte]
    unfold stepSpringQ16
    have hcp : clampPosQ16 p = p := clampInt_id_of_bounds p (-maxPosQ16) maxPosQ16 hp.1 hp.2
    have hcv : clampVelQ16 v = v := clampInt_id_of_bounds v (-maxVelQ16) maxVelQ16 hv.1 hv.2
    have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
    simp only [Bool.false_eq_true, ↓reduceIte, hcp, hcv, hct]
    have hr := int_tdiv4_rem_bound (t - p + v)
    unfold springPot at hbig ⊢
    by_cases hdz : (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true
    · simp only [hdz, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hdz
      split
      · have hcv1 : clampVelQ16 1 = 1 := by decide
        have hcp1 : clampPosQ16 (p + 1) = p + 1 :=
          clampInt_id_of_bounds (p + 1) (-maxPosQ16) maxPosQ16 (by omega) (by omega)
        rw [hcv1, hcp1]
        omega
      · have hcv1 : clampVelQ16 (-1) = -1 := by decide
        have hcp1 : clampPosQ16 (p + -1) = p - 1 := by
          have heq : p + -1 = p - 1 := by omega
          rw [heq]
          exact clampInt_id_of_bounds (p - 1) (-maxPosQ16) maxPosQ16 (by omega) (by omega)
        rw [hcv1, hcp1]
        omega
    · have hdzf : (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = false := by
        cases hx : (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) <;> simp_all
      simp only [hdzf, Bool.false_eq_true, ↓reduceIte]
      have hq_bound : -maxVelQ16 ≤ Int.tdiv (t - p + v) 4 ∧ Int.tdiv (t - p + v) 4 ≤ maxVelQ16 := by
        unfold maxPosQ16 maxVelQ16 at *
        omega
      have hcq : clampVelQ16 (Int.tdiv (t - p + v) 4) = Int.tdiv (t - p + v) 4 :=
        clampInt_id_of_bounds _ (-maxVelQ16) maxVelQ16 hq_bound.1 hq_bound.2
      rw [hcq]
      have hclamp_le := clampPosQ16_pot_le p (Int.tdiv (t - p + v) 4) t hp ht
      omega

def springPotUpper : Nat → Nat
  | 0 => 1610612736
  | k + 1 => max 9 ((3 * springPotUpper k + 9) / 4)

private theorem springPotUpper_step_le (a b : Nat) (h : a ≤ b) :
    max 9 ((3 * a + 9) / 4) ≤ max 9 ((3 * b + 9) / 4) := by
  omega

private theorem springPotUpper_add_le (k a b : Nat) (h : springPotUpper a ≤ b) :
    springPotUpper (a + k) ≤ Nat.rec b (fun _ acc => max 9 ((3 * acc + 9) / 4)) k := by
  induction k with
  | zero => exact h
  | succ m ih =>
    rw [Nat.add_succ]
    exact springPotUpper_step_le _ _ ih

private theorem springPotUpper_72_aux1 : springPotUpper 24 ≤ 1630000 := by
  decide

private theorem springPotUpper_72_aux2 :
    (Nat.rec 1630000 (fun _ acc => max 9 ((3 * acc + 9) / 4)) 24 : Nat) ≤ 2000 := by
  decide

private theorem springPotUpper_72_aux3 :
    (Nat.rec 2000 (fun _ acc => max 9 ((3 * acc + 9) / 4)) 24 : Nat) = 9 := by
  decide

theorem springPotUpper_ge_9 (k : Nat) : springPotUpper k ≥ 9 := by
  cases k with
  | zero => decide
  | succ m =>
    unfold springPotUpper
    omega

theorem springPotUpper_72 : springPotUpper 72 = 9 := by
  have h1 : springPotUpper 48 ≤ 2000 :=
    Nat.le_trans (springPotUpper_add_le 24 24 1630000 springPotUpper_72_aux1) springPotUpper_72_aux2
  have h2 : springPotUpper 72 ≤ 9 :=
    Nat.le_trans (springPotUpper_add_le 24 48 2000 h1) (Nat.le_of_eq springPotUpper_72_aux3)
  have hge := springPotUpper_ge_9 72
  omega

theorem springPotUpper_120 : springPotUpper 120 = 9 := by
  have hmono : ∀ k, springPotUpper (72 + k) = 9 := by
    intro k
    induction k with
    | zero => exact springPotUpper_72
    | succ m ih =>
      rw [Nat.add_succ]
      show max 9 ((3 * springPotUpper (72 + m) + 9) / 4) = 9
      rw [ih]
      decide
  exact hmono 48

private theorem springPot_le_after_step (M : Nat) (hM : M ≥ 9) (p v t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hpot : springPot p v t ≤ M) :
    springPot (stepSpringQ16 p v t false).1 (stepSpringQ16 p v t false).2 t ≤
      max 9 ((3 * M + 9) / 4) := by
  by_cases hM10 : M ≥ 10
  · have h := springPot_shrinks_by_step M hM10 p v t hp hv ht hpot
    split at h <;> omega
  · have hM9 : M = 9 := by omega
    subst hM9
    have hnot : ¬ springPot p v t ≥ 10 := by omega
    unfold stepSpringQ16
    have hcp : clampPosQ16 p = p := clampInt_id_of_bounds p (-maxPosQ16) maxPosQ16 hp.1 hp.2
    have hcv : clampVelQ16 v = v := clampInt_id_of_bounds v (-maxVelQ16) maxVelQ16 hv.1 hv.2
    have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
    simp only [Bool.false_eq_true, ↓reduceIte, hcp, hcv, hct]
    have hr := int_tdiv4_rem_bound (t - p + v)
    unfold springPot at hpot ⊢
    by_cases hdz : (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true
    · simp only [hdz, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hdz
      split
      · have hcv1 : clampVelQ16 1 = 1 := by decide
        have hcp1 : clampPosQ16 (p + 1) = p + 1 :=
          clampInt_id_of_bounds (p + 1) (-maxPosQ16) maxPosQ16 (by omega) (by omega)
        rw [hcv1, hcp1]
        omega
      · have hcv1 : clampVelQ16 (-1) = -1 := by decide
        have hcp1 : clampPosQ16 (p + -1) = p - 1 := by
          have heq : p + -1 = p - 1 := by omega
          rw [heq]
          exact clampInt_id_of_bounds (p - 1) (-maxPosQ16) maxPosQ16 (by omega) (by omega)
        rw [hcv1, hcp1]
        omega
    · have hdzf : (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = false := by
        cases hx : (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) <;> simp_all
      simp only [hdzf, Bool.false_eq_true, ↓reduceIte]
      have hq_bound : -maxVelQ16 ≤ Int.tdiv (t - p + v) 4 ∧ Int.tdiv (t - p + v) 4 ≤ maxVelQ16 := by
        unfold maxPosQ16 maxVelQ16 at *
        omega
      have hcq : clampVelQ16 (Int.tdiv (t - p + v) 4) = Int.tdiv (t - p + v) 4 :=
        clampInt_id_of_bounds _ (-maxVelQ16) maxVelQ16 hq_bound.1 hq_bound.2
      rw [hcq]
      have hclamp_le := clampPosQ16_pot_le p (Int.tdiv (t - p + v) 4) t hp ht
      omega

structure SpringState where
  pos : Int
  vel : Int
  target : Int
  deriving Repr, DecidableEq

def retargetSpring (s : SpringState) (newTarget : Int) : SpringState :=
  { pos := s.pos, vel := s.vel, target := clampPosQ16 newTarget }

theorem retargetSpring_preserves_pos (s : SpringState) (newTarget : Int) :
    (retargetSpring s newTarget).pos = s.pos := rfl

theorem retargetSpring_preserves_vel (s : SpringState) (newTarget : Int) :
    (retargetSpring s newTarget).vel = s.vel := rfl

theorem retargetSpring_target_bounded (s : SpringState) (newTarget : Int) :
    -maxPosQ16 ≤ (retargetSpring s newTarget).target ∧
    (retargetSpring s newTarget).target ≤ maxPosQ16 := by
  exact clampPosQ16_bounded newTarget

theorem retargetSpring_vel_jump_bounded (pos vel newTarget : Int)
    (_hp : -maxPosQ16 ≤ pos ∧ pos ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ vel ∧ vel ≤ maxVelQ16) :
    let next := stepSpringQ16 pos vel (retargetSpring { pos := pos, vel := vel, target := 0 } newTarget).target false
    (next.2 - vel).natAbs ≤ maxVelQ16.toNat * 2 := by
  have hb := stepSpringQ16_vel_bounded pos vel (clampPosQ16 newTarget) false
  dsimp only [retargetSpring]
  unfold maxVelQ16 at *
  omega

structure SpringTraceResult where
  pos : Int
  vel : Int
  steps : Nat
  settled : Bool
  deriving Repr, DecidableEq

def runSpringTraceLoop (fuel stepsDone : Nat) (pos vel target : Int) (instant : Bool) : SpringTraceResult :=
  let tgt := clampPosQ16 target
  if pos == tgt && vel == 0 then
    { pos := pos, vel := vel, steps := stepsDone, settled := true }
  else
    match fuel with
    | 0 => { pos := pos, vel := vel, steps := stepsDone, settled := false }
    | k + 1 =>
      let next := stepSpringQ16 pos vel tgt instant
      runSpringTraceLoop k (stepsDone + 1) next.1 next.2 tgt instant

def runSpringTrace (fuel : Nat) (pos vel target : Int) (instant : Bool) : SpringTraceResult :=
  runSpringTraceLoop fuel 0 pos vel target instant

private def smallSpringSettlesAux (d v : Int) : Nat → Bool
  | 0 => d == 0 && v == 0
  | k + 1 =>
    if d == 0 && v == 0 then true
    else
      let raw := Int.tdiv (d + v) 4
      let vStep :=
        if raw == 0 && d != 0 && v == 0 then
          if d > 0 then 1 else -1
        else raw
      smallSpringSettlesAux (d - vStep) vStep k

private def smallRank (d v : Int) : Nat :=
  if d == 0 && v == 0 then 0
  else if d == 0 && (v == 1 || v == -1) then 1
  else if (d == 1 || d == -1) && v == 0 then 2
  else if (d == 1 && v == 1) || (d == -1 && v == -1) then 3
  else if (d == 2 || d == -2) && v == 0 then 4
  else if (d == 2 && v == 1) || (d == -2 && v == -1) then 5
  else if (d == 3 && v == 1) || (d == -3 && v == -1) then 11
  else 2 * (d.natAbs + (d - v).natAbs) + 2

private theorem smallRank_le_20 (d v : Int) (hpot : d.natAbs + (d - v).natAbs ≤ 9) :
    smallRank d v ≤ 20 := by
  unfold smallRank
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

private theorem smallRank_eq_zero_iff (d v : Int) :
    smallRank d v = 0 ↔ d = 0 ∧ v = 0 := by
  unfold smallRank
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    have hne : ¬ (d = 0 ∧ v = 0) := by
      intro hd
      apply h
      simp [hd.1, hd.2]
    constructor
    · intro hz
      split at hz <;> try omega
      split at hz <;> try omega
      split at hz <;> try omega
      split at hz <;> try omega
      split at hz <;> try omega
      split at hz <;> omega
    · intro hd
      exact absurd hd hne

private theorem smallRank_strict_step_ok (d v : Int)
    (hpot : d.natAbs + (d - v).natAbs ≤ 9) (hne : ¬ (d = 0 ∧ v = 0)) :
    let raw := Int.tdiv (d + v) 4
    let vs :=
      if raw == 0 && d != 0 && v == 0 then
        if d > 0 then 1 else -1
      else raw
    smallRank (d - vs) vs < smallRank d v := by
  have hd_mem : d ∈ [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by
    simp; omega
  have hv_mem : v ∈ [-18, -17, -16, -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
      1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
    simp; omega
  have hdec : ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int).all (fun d' =>
    ([-18, -17, -16, -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0,
      1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List Int).all (fun v' =>
      !(d'.natAbs + (d' - v').natAbs ≤ 9) || (d' == 0 && v' == 0) ||
        decide (let raw := Int.tdiv (d' + v') 4
                let vs := if raw == 0 && d' != 0 && v' == 0 then (if d' > 0 then 1 else -1) else raw
                smallRank (d' - vs) vs < smallRank d' v'))) = true := by
    decide
  rw [List.all_eq_true] at hdec
  have h1 := hdec d hd_mem
  rw [List.all_eq_true] at h1
  have h2 := h1 v hv_mem
  have hdz : (d == 0 && v == 0) = false := by
    cases h : (d == 0 && v == 0)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hne h
  simp only [hpot, decide_true, Bool.not_true, Bool.false_or, hdz, Bool.false_or, decide_eq_true_eq] at h2
  exact h2

private theorem smallRank_wall_strict (d v : Int)
    (hpot : d.natAbs + (d - v).natAbs ≤ 9) (hne : ¬ (d = 0 ∧ v = 0))
    (d2 : Int)
    (hd2 : let raw := Int.tdiv (d + v) 4
           let vs := if raw == 0 && d != 0 && v == 0 then (if d > 0 then 1 else -1) else raw
           (vs > 0 ∧ d - vs < d2 ∧ d2 ≤ 0) ∨ (vs < 0 ∧ 0 ≤ d2 ∧ d2 < d - vs)) :
    let raw := Int.tdiv (d + v) 4
    let vs := if raw == 0 && d != 0 && v == 0 then (if d > 0 then 1 else -1) else raw
    smallRank d2 vs < smallRank d v := by
  dsimp only at hd2 ⊢
  generalize hvs_eq : (if (Int.tdiv (d + v) 4 == 0 && d != 0 && v == 0) = true then
      if d > 0 then (1 : Int) else -1
    else Int.tdiv (d + v) 4) = vs at hd2 ⊢
  have hpot_d2 : d2.natAbs + (d2 - vs).natAbs ≤ d.natAbs + (d - v).natAbs - 1 := by
    have hr := int_tdiv4_exact_bound (d + v)
    by_cases hdz : (Int.tdiv (d + v) 4 == 0 && d != 0 && v == 0) = true
    · rw [hdz] at hvs_eq
      simp only [↓reduceIte] at hvs_eq
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hdz
      split at hvs_eq <;> omega
    · have hdzf : (Int.tdiv (d + v) 4 == 0 && d != 0 && v == 0) = false := by
        cases hx : (Int.tdiv (d + v) 4 == 0 && d != 0 && v == 0) <;> simp_all
      rw [hdzf] at hvs_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hvs_eq
      rcases hd2 with ⟨hpos, hlo, hhi⟩ | ⟨hneg, hlo, hhi⟩ <;> omega
  have h_lhs_le : smallRank d2 vs ≤ 2 * (d2.natAbs + (d2 - vs).natAbs) + 2 := by
    unfold smallRank
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · rename_i h
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          · split
            · rename_i h
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              rcases h with ⟨rfl | rfl, rfl⟩ <;> decide
            · split
              · rename_i h
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
              · split
                · rename_i h
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
                  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
                · exact Nat.le_refl _
  by_cases hspecial : d.natAbs ≤ 3 ∧ v.natAbs ≤ 1
  · have hcheck : ([-3, -2, -1, 0, 1, 2, 3] : List Int).all (fun d' =>
      ([-1, 0, 1] : List Int).all (fun v' =>
        ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int).all (fun d2' =>
          (d' == 0 && v' == 0) ||
          decide (let raw := Int.tdiv (d' + v') 4
                  let vs' := if raw == 0 && d' != 0 && v' == 0 then (if d' > 0 then 1 else -1) else raw
                  !((vs' > 0 ∧ d' - vs' < d2' ∧ d2' ≤ 0) ∨ (vs' < 0 ∧ 0 ≤ d2' ∧ d2' < d' - vs')) ||
                    smallRank d2' vs' < smallRank d' v')))) = true := by
      decide
    have hd_mem : d ∈ [-3, -2, -1, 0, 1, 2, 3] := by
      have h1 := hspecial.1; simp; omega
    have hv_mem : v ∈ [-1, 0, 1] := by
      have h2 := hspecial.2; simp; omega
    have hd2_mem : d2 ∈ [-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by
      have hr := int_tdiv4_rem_bound (d + v)
      simp; omega
    rw [List.all_eq_true] at hcheck
    have h1 := hcheck d hd_mem
    rw [List.all_eq_true] at h1
    have h2 := h1 v hv_mem
    rw [List.all_eq_true] at h2
    have h3 := h2 d2 hd2_mem
    have hdz : (d == 0 && v == 0) = false := by
      cases h : (d == 0 && v == 0)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact hne h
    simp only [hdz, Bool.false_or, decide_eq_true_eq, hvs_eq] at h3
    by_cases hc : (vs > 0 ∧ d - vs < d2 ∧ d2 ≤ 0) ∨ (vs < 0 ∧ 0 ≤ d2 ∧ d2 < d - vs)
    · simpa [hc] using h3
    · exact absurd hd2 hc
  · have h_rhs_eq : smallRank d v = 2 * (d.natAbs + (d - v).natAbs) + 2 := by
      unfold smallRank
      split
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
      · split
        · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega
        · split
          · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega
          · split
            · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega
            · split
              · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega
              · split
                · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega
                · split
                  · rename_i h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; omega
                  · rfl
    have hpos : d.natAbs + (d - v).natAbs ≥ 1 := by omega
    omega

private theorem smallSpring_step_pot_le_9 (p v t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hpot : springPot p v t ≤ 9) :
    springPot (stepSpringQ16 p v t false).1 (stepSpringQ16 p v t false).2 t ≤ 9 := by
  have h := springPot_le_after_step 9 (by omega) p v t hp hv ht hpot
  have h9 : max 9 ((3 * 9 + 9) / 4) = 9 := by decide
  rwa [h9] at h

private theorem smallSpring_unclamped_v (p v t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16) :
    (stepSpringQ16 p v t false).2 =
      (let raw := Int.tdiv (t - p + v) 4
       if raw == 0 && t - p != 0 && v == 0 then
         if t - p > 0 then 1 else -1
       else raw) := by
  unfold stepSpringQ16
  have hcp : clampPosQ16 p = p := clampInt_id_of_bounds p (-maxPosQ16) maxPosQ16 hp.1 hp.2
  have hcv : clampVelQ16 v = v := clampInt_id_of_bounds v (-maxVelQ16) maxVelQ16 hv.1 hv.2
  have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
  simp only [Bool.false_eq_true, ↓reduceIte, hcp, hcv, hct]
  have hr := int_tdiv4_rem_bound (t - p + v)
  unfold maxPosQ16 maxVelQ16 at *
  have hb : -536870912 ≤ (if (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true then
      if t - p > 0 then (1 : Int) else -1
    else Int.tdiv (t - p + v) 4) ∧
    (if (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true then
      if t - p > 0 then (1 : Int) else -1
    else Int.tdiv (t - p + v) 4) ≤ 536870912 := by
    split
    · split <;> omega
    · omega
  exact clampInt_id_of_bounds _ (-536870912) 536870912 hb.1 hb.2

private theorem smallSpring_step_rank_lt (p v t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hpot : springPot p v t ≤ 9) (hne : ¬ (p = t ∧ v = 0)) :
    smallRank (t - (stepSpringQ16 p v t false).1) (stepSpringQ16 p v t false).2 <
      smallRank (t - p) v := by
  have hne_dv : ¬ (t - p = 0 ∧ v = 0) := fun hd => hne ⟨by omega, hd.2⟩
  have hvs := smallSpring_unclamped_v p v t hp hv ht
  have hnext_p : (stepSpringQ16 p v t false).1 = clampPosQ16 (p + (stepSpringQ16 p v t false).2) := by
    unfold stepSpringQ16
    have hcp : clampPosQ16 p = p := clampInt_id_of_bounds p (-maxPosQ16) maxPosQ16 hp.1 hp.2
    have hcv : clampVelQ16 v = v := clampInt_id_of_bounds v (-maxVelQ16) maxVelQ16 hv.1 hv.2
    have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
    simp only [Bool.false_eq_true, ↓reduceIte, hcp, hcv, hct]
  rw [hnext_p, hvs]
  dsimp only
  generalize hvs_eq : (if (Int.tdiv (t - p + v) 4 == 0 && t - p != 0 && v == 0) = true then
      if t - p > 0 then (1 : Int) else -1
    else Int.tdiv (t - p + v) 4) = vs
  unfold clampPosQ16 clampInt
  split
  · rename_i hlo
    have hvs_neg : vs < 0 := by omega
    have hd2_bounds : 0 ≤ t - -maxPosQ16 ∧ t - -maxPosQ16 < t - p - vs := by omega
    have hw := smallRank_wall_strict (t - p) v hpot hne_dv (t - -maxPosQ16)
    dsimp only at hw
    rw [hvs_eq] at hw
    exact hw (Or.inr ⟨hvs_neg, hd2_bounds⟩)
  · split
    · rename_i hhi
      have hvs_pos : vs > 0 := by omega
      have hd2_bounds : t - p - vs < t - maxPosQ16 ∧ t - maxPosQ16 ≤ 0 := by omega
      have hw := smallRank_wall_strict (t - p) v hpot hne_dv (t - maxPosQ16)
      dsimp only at hw
      rw [hvs_eq] at hw
      exact hw (Or.inl ⟨hvs_pos, hd2_bounds⟩)
    · have hd_eq : t - (p + vs) = t - p - vs := by omega
      rw [hd_eq]
      have hs := smallRank_strict_step_ok (t - p) v hpot hne_dv
      dsimp only at hs
      rw [hvs_eq] at hs
      exact hs

private theorem runSpringTraceLoop_small_rank (rk : Nat) :
    ∀ (fuel stepsDone : Nat) (p v t : Int),
      -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16 →
      -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16 →
      -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16 →
      springPot p v t ≤ 9 →
      smallRank (t - p) v ≤ rk →
      rk ≤ fuel →
      (runSpringTraceLoop fuel stepsDone p v t false).settled = true := by
  induction rk with
  | zero =>
    intro fuel stepsDone p v t _ _ ht _ hrk _
    have h0 : smallRank (t - p) v = 0 := by omega
    have hdv := (smallRank_eq_zero_iff (t - p) v).mp h0
    have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
    have hpeq : p = t := by omega
    unfold runSpringTraceLoop
    simp [hct, hpeq, hdv.2]
  | succ r ihr =>
    intro fuel stepsDone p v t hp hv ht hpot hrk hfuel
    have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
    by_cases hdone : p = t ∧ v = 0
    · unfold runSpringTraceLoop
      simp [hct, hdone.1, hdone.2]
    · cases fuel with
      | zero => omega
      | succ f' =>
        have hcond : (p == t && v == 0) = false := by
          cases h : (p == t && v == 0)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact hdone h
        have hstep_eq : runSpringTraceLoop (f' + 1) stepsDone p v t false =
            runSpringTraceLoop f' (stepsDone + 1) (stepSpringQ16 p v t false).1
              (stepSpringQ16 p v t false).2 t false := by
          conv => lhs; unfold runSpringTraceLoop
          simp [hct, hcond]
        rw [hstep_eq]
        have hnp := stepSpringQ16_pos_bounded p v t false
        have hnv := stepSpringQ16_vel_bounded p v t false
        have hpot' := smallSpring_step_pot_le_9 p v t hp hv ht hpot
        have hlt := smallSpring_step_rank_lt p v t hp hv ht hpot hdone
        exact ihr f' (stepsDone + 1) _ _ t hnp hnv ht hpot' (by omega) (by omega)

private theorem runSpringTraceLoop_small_settles (fuel stepsDone : Nat) (p v t : Int)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hpot : springPot p v t ≤ 9)
    (hfuel : 20 ≤ fuel) :
    (runSpringTraceLoop fuel stepsDone p v t false).settled = true :=
  runSpringTraceLoop_small_rank 20 fuel stepsDone p v t hp hv ht hpot (smallRank_le_20 (t - p) v hpot) hfuel

private theorem runSpringTraceLoop_pot_reaches_9 (steps : Nat) :
    ∀ (j fuel stepsDone : Nat) (p v t : Int),
      -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16 →
      -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16 →
      -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16 →
      springPot p v t ≤ springPotUpper j →
      springPotUpper (j + steps) = 9 →
      steps + 20 ≤ fuel →
      (runSpringTraceLoop fuel stepsDone p v t false).settled = true := by
  induction steps with
  | zero =>
    intro j fuel stepsDone p v t hp hv ht hpot h9 hfuel
    rw [Nat.add_zero] at h9
    rw [h9] at hpot
    exact runSpringTraceLoop_small_settles fuel stepsDone p v t hp hv ht hpot (by omega)
  | succ k ih =>
    intro j fuel stepsDone p v t hp hv ht hpot h9 hfuel
    cases fuel with
    | zero => omega
    | succ f' =>
      have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
      by_cases hdone : p = t ∧ v = 0
      · unfold runSpringTraceLoop
        simp [hct, hdone.1, hdone.2]
      · have hcond : (p == t && v == 0) = false := by
          cases h : (p == t && v == 0)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact hdone h
        have hstep_eq : runSpringTraceLoop (f' + 1) stepsDone p v t false =
            runSpringTraceLoop f' (stepsDone + 1) (stepSpringQ16 p v t false).1
              (stepSpringQ16 p v t false).2 t false := by
          conv => lhs; unfold runSpringTraceLoop
          simp [hct, hcond]
        rw [hstep_eq]
        have hnp := stepSpringQ16_pos_bounded p v t false
        have hnv := stepSpringQ16_vel_bounded p v t false
        have hpot' : springPot (stepSpringQ16 p v t false).1 (stepSpringQ16 p v t false).2 t ≤
            springPotUpper (j + 1) :=
          springPot_le_after_step (springPotUpper j) (springPotUpper_ge_9 j) p v t hp hv ht hpot
        have hidx : j + 1 + k = j + (k + 1) := by omega
        exact ih (j + 1) f' (stepsDone + 1) _ _ t hnp hnv ht hpot' (by rwa [hidx]) (by omega)

theorem runSpringTraceLoop_steps_le (fuel : Nat) :
    ∀ (stepsDone : Nat) (pos vel target : Int) (instant : Bool),
      (runSpringTraceLoop fuel stepsDone pos vel target instant).steps ≤ stepsDone + fuel := by
  induction fuel with
  | zero =>
    intro stepsDone pos vel target instant
    unfold runSpringTraceLoop
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · simp [hcond]
    · simp [hcond]
  | succ k ih =>
    intro stepsDone pos vel target instant
    unfold runSpringTraceLoop
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have h := ih (stepsDone + 1)
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).1
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).2
        (clampPosQ16 target) instant
      omega

theorem runSpringTrace_steps_le_fuel (fuel : Nat) (pos vel target : Int) (instant : Bool) :
    (runSpringTrace fuel pos vel target instant).steps ≤ fuel := by
  have h := runSpringTraceLoop_steps_le fuel 0 pos vel target instant
  simpa [runSpringTrace] using h

theorem runSpringTraceLoop_settled_sound (fuel : Nat) :
    ∀ (stepsDone : Nat) (pos vel target : Int) (instant : Bool),
      (runSpringTraceLoop fuel stepsDone pos vel target instant).settled = true →
      (runSpringTraceLoop fuel stepsDone pos vel target instant).pos = clampPosQ16 target ∧
      (runSpringTraceLoop fuel stepsDone pos vel target instant).vel = 0 := by
  induction fuel with
  | zero =>
    intro stepsDone pos vel target instant hs
    unfold runSpringTraceLoop at hs ⊢
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond
    · simp [hcond] at hs
  | succ k ih =>
    intro stepsDone pos vel target instant hs
    unfold runSpringTraceLoop at hs ⊢
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have h := ih (stepsDone + 1)
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).1
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).2
        (clampPosQ16 target) instant hs
      rw [clampPosQ16_idempotent] at h
      exact h

theorem runSpringTraceLoop_extra_fuel (f1 : Nat) :
    ∀ (f2 stepsDone : Nat) (pos vel target : Int) (instant : Bool),
      (runSpringTraceLoop f1 stepsDone pos vel target instant).settled = true →
      runSpringTraceLoop (f1 + f2) stepsDone pos vel target instant =
        runSpringTraceLoop f1 stepsDone pos vel target instant := by
  induction f1 with
  | zero =>
    intro f2 stepsDone pos vel target instant hs
    unfold runSpringTraceLoop at hs
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · cases f2 <;> unfold runSpringTraceLoop <;> simp [hcond]
    · simp [hcond] at hs
  | succ k ih =>
    intro f2 stepsDone pos vel target instant hs
    rw [Nat.succ_add]
    unfold runSpringTraceLoop at hs ⊢
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      exact ih f2 (stepsDone + 1)
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).1
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).2
        (clampPosQ16 target) instant hs

theorem runSpringTraceLoop_step_unsettled (k stepsDone : Nat) (pos vel target : Int) (instant : Bool)
    (hpos : pos ≠ clampPosQ16 target ∨ vel ≠ 0) :
    runSpringTraceLoop (k + 1) stepsDone pos vel target instant =
      let next := stepSpringQ16 pos vel (clampPosQ16 target) instant
      runSpringTraceLoop k (stepsDone + 1) next.1 next.2 (clampPosQ16 target) instant := by
  have hcond : (pos == clampPosQ16 target && vel == 0) = false := by
    cases hpos with
    | inl hp => simp [hp]
    | inr hv => simp [hv]
  conv => lhs; unfold runSpringTraceLoop
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]

theorem runSpringTrace_settled_sound (fuel : Nat) (pos vel target : Int) (instant : Bool)
    (hs : (runSpringTrace fuel pos vel target instant).settled = true) :
    (runSpringTrace fuel pos vel target instant).pos = clampPosQ16 target ∧
    (runSpringTrace fuel pos vel target instant).vel = 0 :=
  runSpringTraceLoop_settled_sound fuel 0 pos vel target instant hs

theorem runSpringTrace_universal_settles (pos vel target : Int) :
    let r := runSpringTrace springMaxSteps pos vel target false
    r.settled = true ∧ r.pos = clampPosQ16 target ∧ r.vel = 0 ∧ r.steps ≤ springMaxSteps := by
  have hsettled : (runSpringTrace springMaxSteps pos vel target false).settled = true := by
    unfold runSpringTrace springMaxSteps
    have ht : -maxPosQ16 ≤ clampPosQ16 target ∧ clampPosQ16 target ≤ maxPosQ16 := clampPosQ16_bounded target
    by_cases hdone : pos = clampPosQ16 target ∧ vel = 0
    · unfold runSpringTraceLoop
      simp [hdone.1, hdone.2]
    · have hcond : (pos == clampPosQ16 target && vel == 0) = false := by
        cases h : (pos == clampPosQ16 target && vel == 0)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hdone h
      have hstep : runSpringTraceLoop 240 0 pos vel target false =
          runSpringTraceLoop 239 1 (stepSpringQ16 pos vel (clampPosQ16 target) false).1
            (stepSpringQ16 pos vel (clampPosQ16 target) false).2 (clampPosQ16 target) false := by
        conv => lhs; unfold runSpringTraceLoop
        simp [hcond]
      rw [hstep]
      have hnp := stepSpringQ16_pos_bounded pos vel (clampPosQ16 target) false
      have hnv := stepSpringQ16_vel_bounded pos vel (clampPosQ16 target) false
      have hpot0 : springPot (stepSpringQ16 pos vel (clampPosQ16 target) false).1
          (stepSpringQ16 pos vel (clampPosQ16 target) false).2 (clampPosQ16 target) ≤ springPotUpper 0 := by
        unfold springPot springPotUpper maxPosQ16 maxVelQ16 at *
        omega
      exact runSpringTraceLoop_pot_reaches_9 72 0 239 1 _ _ (clampPosQ16 target) hnp hnv ht hpot0 springPotUpper_72 (by omega)
  have hsound := runSpringTrace_settled_sound springMaxSteps pos vel target false hsettled
  have hle := runSpringTrace_steps_le_fuel springMaxSteps pos vel target false
  exact ⟨hsettled, hsound.1, hsound.2, hle⟩

theorem runSpringTrace_already_settled (fuel : Nat) (pos vel target : Int) (instant : Bool)
    (hp : pos = clampPosQ16 target) (hv : vel = 0) :
    runSpringTrace fuel pos vel target instant =
      { pos := clampPosQ16 target, vel := 0, steps := 0, settled := true } := by
  unfold runSpringTrace runSpringTraceLoop
  simp [hp, hv]

theorem runSpringTrace_instant_settled (fuel : Nat) (pos vel target : Int) (hf : 1 ≤ fuel) :
    let r := runSpringTrace fuel pos vel target true
    r.settled = true ∧ r.pos = clampPosQ16 target ∧ r.vel = 0 ∧ r.steps ≤ 1 := by
  intro r
  cases fuel with
  | zero => omega
  | succ k =>
    show (runSpringTraceLoop (k + 1) 0 pos vel target true).settled = true ∧
      (runSpringTraceLoop (k + 1) 0 pos vel target true).pos = clampPosQ16 target ∧
      (runSpringTraceLoop (k + 1) 0 pos vel target true).vel = 0 ∧
      (runSpringTraceLoop (k + 1) 0 pos vel target true).steps ≤ 1
    unfold runSpringTraceLoop
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨trivial, hcond.1, hcond.2, Nat.zero_le 1⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, stepSpringQ16_instant_eq, clampPosQ16_idempotent]
      unfold runSpringTraceLoop
      simp [clampPosQ16_idempotent]

theorem runSpringTraceLoop_neg (fuel : Nat) :
    ∀ (stepsDone : Nat) (pos vel target : Int) (instant : Bool),
      runSpringTraceLoop fuel stepsDone (-pos) (-vel) (-target) instant =
        let r := runSpringTraceLoop fuel stepsDone pos vel target instant
        { pos := -r.pos, vel := -r.vel, steps := r.steps, settled := r.settled } := by
  have hcpos : ∀ z : Int, clampPosQ16 (-z) = -clampPosQ16 z :=
    fun z => clampInt_neg_symm z maxPosQ16 (by decide)
  induction fuel with
  | zero =>
    intro stepsDone pos vel target instant
    unfold runSpringTraceLoop
    simp only [hcpos]
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · have hcn : (-pos == -clampPosQ16 target && -vel == 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond ⊢; omega
      simp only [hcond, hcn, ↓reduceIte]
    · have hcn : (-pos == -clampPosQ16 target && -vel == 0) = false := by
        cases h : (-pos == -clampPosQ16 target && -vel == 0)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          apply hcond
          simp only [Bool.and_eq_true, beq_iff_eq]
          omega
      have hcf : (pos == clampPosQ16 target && vel == 0) = false := by
        cases h : (pos == clampPosQ16 target && vel == 0)
        · rfl
        · exact absurd h hcond
      simp [hcf, hcn]
  | succ k ih =>
    intro stepsDone pos vel target instant
    unfold runSpringTraceLoop
    simp only [hcpos]
    by_cases hcond : (pos == clampPosQ16 target && vel == 0) = true
    · have hcn : (-pos == -clampPosQ16 target && -vel == 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond ⊢; omega
      simp only [hcond, hcn, ↓reduceIte]
    · have hcn : (-pos == -clampPosQ16 target && -vel == 0) = false := by
        cases h : (-pos == -clampPosQ16 target && -vel == 0)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          apply hcond
          simp only [Bool.and_eq_true, beq_iff_eq]
          omega
      have hcf : (pos == clampPosQ16 target && vel == 0) = false := by
        cases h : (pos == clampPosQ16 target && vel == 0)
        · rfl
        · exact absurd h hcond
      simp only [hcf, hcn, Bool.false_eq_true, ↓reduceIte]
      have hstep := stepSpringQ16_neg pos vel (clampPosQ16 target) instant
      rw [hstep]
      simpa [hcpos] using ih (stepsDone + 1)
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).1
        (stepSpringQ16 pos vel (clampPosQ16 target) instant).2
        (clampPosQ16 target) instant

def runMidFlightRetarget (prefixSteps totalFuel : Nat) (pos vel t1 t2 : Int) :
    SpringTraceResult × SpringState × SpringTraceResult :=
  let mid := runSpringTrace prefixSteps pos vel t1 false
  let re := retargetSpring { pos := mid.pos, vel := mid.vel, target := clampPosQ16 t1 } t2
  let after := runSpringTrace (totalFuel - mid.steps) re.pos re.vel re.target false
  (mid, re, after)

def runMidFlightRetargetChecked (prefixSteps totalFuel : Nat) (pos vel t1 t2 : Int) :
    Option (SpringTraceResult × SpringState × SpringTraceResult) :=
  if prefixSteps ≤ totalFuel then
    some (runMidFlightRetarget prefixSteps totalFuel pos vel t1 t2)
  else
    none

theorem runMidFlightRetargetChecked_rejects_excess (prefixSteps totalFuel : Nat)
    (pos vel t1 t2 : Int) (h : prefixSteps > totalFuel) :
    runMidFlightRetargetChecked prefixSteps totalFuel pos vel t1 t2 = none := by
  unfold runMidFlightRetargetChecked
  have hn : ¬ prefixSteps ≤ totalFuel := by omega
  simp [hn]

private theorem runTraceLoop_step_fast (k s : Nat) (p v t nv np : Int) (s1 : Nat)
    (hs1 : s + 1 = s1)
    (hneq : p ≠ t ∨ v ≠ 0)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hraw : Int.tdiv (t - p + v) 4 = nv)
    (hne : nv ≠ 0)
    (hnv : -maxVelQ16 ≤ nv ∧ nv ≤ maxVelQ16)
    (hnp_eq : p + nv = np)
    (hnp : -maxPosQ16 ≤ np ∧ np ≤ maxPosQ16) :
    runSpringTraceLoop (k + 1) s p v t false =
      runSpringTraceLoop k s1 np nv t false := by
  subst hs1 hnp_eq
  have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
  rw [runSpringTraceLoop_step_unsettled k s p v t false (by rwa [hct])]
  rw [hct]
  rw [stepSpringQ16_fast p v t nv hp hv ht hraw hne hnv hnp]

private theorem runTraceLoop_step_zero_vel (k s : Nat) (p v t : Int) (s1 : Nat)
    (hs1 : s + 1 = s1)
    (hvelNe : v ≠ 0)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (hv : -maxVelQ16 ≤ v ∧ v ≤ maxVelQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hraw : Int.tdiv (t - p + v) 4 = 0) :
    runSpringTraceLoop (k + 1) s p v t false =
      runSpringTraceLoop k s1 p 0 t false := by
  subst hs1
  have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
  rw [runSpringTraceLoop_step_unsettled k s p v t false (Or.inr hvelNe)]
  rw [hct]
  rw [stepSpringQ16_zero_from_vel p v t hp hv ht hvelNe hraw]

private theorem runTraceLoop_step_deadzone_pos (k s : Nat) (p t np : Int) (s1 : Nat)
    (hs1 : s + 1 = s1)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hdispPos : 0 < t - p)
    (hrawZero : Int.tdiv (t - p) 4 = 0)
    (hnp_eq : p + 1 = np) :
    runSpringTraceLoop (k + 1) s p 0 t false =
      runSpringTraceLoop k s1 np 1 t false := by
  subst hs1 hnp_eq
  have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
  rw [runSpringTraceLoop_step_unsettled k s p 0 t false (Or.inl (by omega))]
  rw [hct]
  rw [stepSpringQ16_deadzone_pos p t hp ht hdispPos hrawZero]

private theorem runTraceLoop_step_deadzone_neg (k s : Nat) (p t np : Int) (s1 : Nat)
    (hs1 : s + 1 = s1)
    (hp : -maxPosQ16 ≤ p ∧ p ≤ maxPosQ16)
    (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16)
    (hdispNeg : t - p < 0)
    (hrawZero : Int.tdiv (t - p) 4 = 0)
    (hnp_eq : p - 1 = np) :
    runSpringTraceLoop (k + 1) s p 0 t false =
      runSpringTraceLoop k s1 np (-1) t false := by
  subst hs1 hnp_eq
  have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
  rw [runSpringTraceLoop_step_unsettled k s p 0 t false (Or.inl (by omega))]
  rw [hct]
  rw [stepSpringQ16_deadzone_neg p t hp ht hdispNeg hrawZero]

private theorem runTraceLoop_done (k s : Nat) (p t : Int)
    (heq : p = t) (ht : -maxPosQ16 ≤ t ∧ t ≤ maxPosQ16) :
    runSpringTraceLoop k s p 0 t false =
      { pos := t, vel := 0, steps := s, settled := true } := by
  have hct : clampPosQ16 t = t := clampInt_id_of_bounds t (-maxPosQ16) maxPosQ16 ht.1 ht.2
  unfold runSpringTraceLoop
  simp [hct, heq]

private theorem runTrace_6_to_oneQ16 :
    runSpringTrace 6 0 0 oneQ16 false =
      { pos := 61440, vel := 3072, steps := 6, settled := false } := by
  unfold runSpringTrace oneQ16
  rw [runTraceLoop_step_fast 5 0 0 0 65536 16384 16384 1 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 4 1 16384 16384 65536 16384 32768 2 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 3 2 32768 16384 65536 12288 45056 3 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 2 3 45056 12288 65536 8192 53248 4 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 1 4 53248 8192 65536 5120 58368 5 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 0 5 58368 5120 65536 3072 61440 6 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  unfold runSpringTraceLoop
  have hct : clampPosQ16 65536 = 65536 := by decide
  simp [hct]

private theorem runTrace_24_to_oneQ16 :
    runSpringTrace 24 0 0 oneQ16 false =
      { pos := oneQ16, vel := 0, steps := 24, settled := true } := by
  unfold runSpringTrace oneQ16
  rw [runTraceLoop_step_fast 23 0 0 0 65536 16384 16384 1 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 22 1 16384 16384 65536 16384 32768 2 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 21 2 32768 16384 65536 12288 45056 3 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 20 3 45056 12288 65536 8192 53248 4 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 19 4 53248 8192 65536 5120 58368 5 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 18 5 58368 5120 65536 3072 61440 6 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 17 6 61440 3072 65536 1792 63232 7 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 16 7 63232 1792 65536 1024 64256 8 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 15 8 64256 1024 65536 576 64832 9 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 14 9 64832 576 65536 320 65152 10 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 13 10 65152 320 65536 176 65328 11 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 12 11 65328 176 65536 96 65424 12 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 11 12 65424 96 65536 52 65476 13 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 10 13 65476 52 65536 28 65504 14 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 9 14 65504 28 65536 15 65519 15 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 8 15 65519 15 65536 8 65527 16 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 7 16 65527 8 65536 4 65531 17 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 6 17 65531 4 65536 2 65533 18 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 5 18 65533 2 65536 1 65534 19 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_zero_vel 4 19 65534 1 65536 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [runTraceLoop_step_deadzone_pos 3 20 65534 65536 65535 21 rfl (by decide) (by decide) (by omega) (by decide) rfl]
  rw [runTraceLoop_step_zero_vel 2 21 65535 1 65536 22 rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [runTraceLoop_step_deadzone_pos 1 22 65535 65536 65536 23 rfl (by decide) (by decide) (by omega) (by decide) rfl]
  rw [runTraceLoop_step_zero_vel 0 23 65536 1 65536 24 rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact runTraceLoop_done 0 24 65536 65536 rfl (by decide)

theorem runSpringTrace_zero_to_oneQ16_witness :
    let r := runSpringTrace springMaxSteps 0 0 oneQ16 false
    r.pos = oneQ16 ∧ r.vel = 0 ∧ r.settled = true ∧ r.steps ≤ springMaxSteps := by
  have heq : runSpringTrace springMaxSteps 0 0 oneQ16 false =
      { pos := oneQ16, vel := 0, steps := 24, settled := true } := by
    unfold runSpringTrace springMaxSteps
    have hs : (runSpringTraceLoop 24 0 0 0 oneQ16 false).settled = true := by
      rw [show runSpringTraceLoop 24 0 0 0 oneQ16 false =
        { pos := oneQ16, vel := 0, steps := 24, settled := true } from runTrace_24_to_oneQ16]
    have hextra := runSpringTraceLoop_extra_fuel 24 216 0 0 0 oneQ16 false hs
    simpa [runSpringTrace] using hextra.trans runTrace_24_to_oneQ16
  dsimp only
  rw [heq]
  decide

theorem runSpringTrace_neg_to_zero_witness :
    let r := runSpringTrace springMaxSteps 0 0 (-oneQ16) false
    r.pos = -oneQ16 ∧ r.vel = 0 ∧ r.settled = true ∧ r.steps ≤ springMaxSteps := by
  have h24 : runSpringTrace 24 0 0 (-oneQ16) false =
      { pos := -oneQ16, vel := 0, steps := 24, settled := true } := by
    unfold runSpringTrace
    have hn := runSpringTraceLoop_neg 24 0 0 0 oneQ16 false
    simp only [Int.neg_zero] at hn
    rw [hn]
    have hpos : runSpringTraceLoop 24 0 0 0 oneQ16 false =
        { pos := oneQ16, vel := 0, steps := 24, settled := true } := runTrace_24_to_oneQ16
    rw [hpos]
    simp
  have heq : runSpringTrace springMaxSteps 0 0 (-oneQ16) false =
      { pos := -oneQ16, vel := 0, steps := 24, settled := true } := by
    unfold runSpringTrace springMaxSteps
    have hs : (runSpringTraceLoop 24 0 0 0 (-oneQ16) false).settled = true := by
      rw [show runSpringTraceLoop 24 0 0 0 (-oneQ16) false =
        { pos := -oneQ16, vel := 0, steps := 24, settled := true } from h24]
    have hextra := runSpringTraceLoop_extra_fuel 24 216 0 0 0 (-oneQ16) false hs
    simpa [runSpringTrace] using hextra.trans h24
  dsimp only
  rw [heq]
  decide

theorem runSpringTrace_deadzone_pos_witness :
    runSpringTrace springMaxSteps 65534 0 65536 false =
      { pos := 65536, vel := 0, steps := 4, settled := true } := by
  decide

theorem runSpringTrace_deadzone_neg_witness :
    runSpringTrace springMaxSteps (-65534) 0 (-65536) false =
      { pos := -65536, vel := 0, steps := 4, settled := true } := by
  decide

theorem runSpringTrace_deadzone_single_step_witness :
    stepSpringQ16 65535 0 65536 false = (65536, 1) := by
  decide

private theorem runTrace_25_retarget_to_zero :
    runSpringTrace 25 61440 3072 0 false =
      { pos := 0, vel := 0, steps := 25, settled := true } := by
  unfold runSpringTrace
  rw [runTraceLoop_step_fast 24 0 61440 3072 0 (-14592) 46848 1 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 23 1 46848 (-14592) 0 (-15360) 31488 2 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 22 2 31488 (-15360) 0 (-11712) 19776 3 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 21 3 19776 (-11712) 0 (-7872) 11904 4 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 20 4 11904 (-7872) 0 (-4944) 6960 5 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 19 5 6960 (-4944) 0 (-2976) 3984 6 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 18 6 3984 (-2976) 0 (-1740) 2244 7 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 17 7 2244 (-1740) 0 (-996) 1248 8 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 16 8 1248 (-996) 0 (-561) 687 9 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 15 9 687 (-561) 0 (-312) 375 10 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 14 10 375 (-312) 0 (-171) 204 11 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 13 11 204 (-171) 0 (-93) 111 12 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 12 12 111 (-93) 0 (-51) 60 13 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 11 13 60 (-51) 0 (-27) 33 14 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 10 14 33 (-27) 0 (-15) 18 15 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 9 15 18 (-15) 0 (-8) 10 16 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 8 16 10 (-8) 0 (-4) 6 17 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 7 17 6 (-4) 0 (-2) 4 18 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 6 18 4 (-2) 0 (-1) 3 19 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_fast 5 19 3 (-1) 0 (-1) 2 20 rfl (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)]
  rw [runTraceLoop_step_zero_vel 4 20 2 (-1) 0 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [runTraceLoop_step_deadzone_neg 3 21 2 0 1 22 rfl (by decide) (by decide) (by omega) (by decide) rfl]
  rw [runTraceLoop_step_zero_vel 2 22 1 (-1) 0 23 rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [runTraceLoop_step_deadzone_neg 1 23 1 0 0 24 rfl (by decide) (by decide) (by omega) (by decide) rfl]
  rw [runTraceLoop_step_zero_vel 0 24 0 (-1) 0 25 rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact runTraceLoop_done 0 25 0 0 rfl (by decide)

theorem runSpringTrace_midflight_retarget_witness :
    let res := runMidFlightRetarget 6 springMaxSteps 0 0 oneQ16 0
    let mid := res.1
    let re := res.2.1
    let after := res.2.2
    mid.settled = false ∧
    mid.vel > 0 ∧
    re.pos = mid.pos ∧
    re.vel = mid.vel ∧
    after.pos = 0 ∧
    after.vel = 0 ∧
    after.settled = true ∧
    mid.steps + after.steps ≤ springMaxSteps := by
  have hafter : runSpringTrace (springMaxSteps - 6) 61440 3072 0 false =
      { pos := 0, vel := 0, steps := 25, settled := true } := by
    unfold runSpringTrace springMaxSteps
    have hs : (runSpringTraceLoop 25 0 61440 3072 0 false).settled = true := by
      rw [show runSpringTraceLoop 25 0 61440 3072 0 false =
        { pos := 0, vel := 0, steps := 25, settled := true } from runTrace_25_retarget_to_zero]
    have hextra := runSpringTraceLoop_extra_fuel 25 209 0 61440 3072 0 false hs
    simpa [runSpringTrace] using hextra.trans runTrace_25_retarget_to_zero
  dsimp only [runMidFlightRetarget, retargetSpring]
  rw [runTrace_6_to_oneQ16]
  have hc0 : clampPosQ16 0 = 0 := by decide
  simp only [hc0]
  rw [hafter]
  decide

theorem runSpringTrace_target_clamp_witness :
    let r := runSpringTrace 1 0 0 (maxPosQ16 + 1000) true
    r.pos = maxPosQ16 ∧ r.vel = 0 ∧ r.settled = true := by
  decide

inductive BackDecision where
  | cancel
  | commit (newDepth : Nat)
  | cancelOrRoot
  deriving Repr, DecidableEq

inductive BackDecisionStrict where
  | cancel
  | stayRoot
  | commit (newDepth : Nat)
  deriving Repr, DecidableEq

def decidePredictiveBack (progressPermille : Nat) (velDpS : Int) (navDepth : Nat) : BackDecision :=
  if velDpS ≤ backCancelVelThreshold then
    BackDecision.cancel
  else if (progressPermille ≥ backCommitProgress || velDpS ≥ flingVelThreshold) && navDepth > 1 then
    BackDecision.commit (navDepth - 1)
  else
    BackDecision.cancelOrRoot

def decidePredictiveBackStrict (progressPermille : Nat) (velDpS : Int) (navDepth : Nat) :
    Option BackDecisionStrict :=
  if navDepth == 0 || progressPermille > 1000 then
    none
  else if velDpS ≤ backCancelVelThreshold then
    some BackDecisionStrict.cancel
  else if navDepth == 1 then
    some BackDecisionStrict.stayRoot
  else if progressPermille ≥ backCommitProgress || velDpS ≥ flingVelThreshold then
    some (BackDecisionStrict.commit (navDepth - 1))
  else
    some BackDecisionStrict.cancel

theorem decidePredictiveBackStrict_rejects_zero_depth (p : Nat) (v : Int) :
    decidePredictiveBackStrict p v 0 = none := by
  simp [decidePredictiveBackStrict]

theorem decidePredictiveBackStrict_rejects_progress_gt_1000 (p : Nat) (v : Int) (d : Nat)
    (hp : p > 1000) :
    decidePredictiveBackStrict p v d = none := by
  simp [decidePredictiveBackStrict, hp]

theorem decidePredictiveBackStrict_root_stays_root (p : Nat) (v : Int)
    (hp : p ≤ 1000) (hv : v > backCancelVelThreshold) :
    decidePredictiveBackStrict p v 1 = some BackDecisionStrict.stayRoot := by
  unfold decidePredictiveBackStrict
  have h1 : ¬ p > 1000 := by omega
  have h2 : ¬ v ≤ backCancelVelThreshold := by omega
  simp [h1, h2]

theorem decidePredictiveBack_cancel_veto (progressPermille : Nat) (velDpS : Int) (navDepth : Nat)
    (hv : velDpS ≤ backCancelVelThreshold) :
    decidePredictiveBack progressPermille velDpS navDepth = BackDecision.cancel := by
  simp [decidePredictiveBack, hv]

theorem decidePredictiveBack_veto_overrides_900_witness :
    decidePredictiveBack 900 backCancelVelThreshold 4 = BackDecision.cancel := by
  decide

theorem decidePredictiveBack_fling_commits (progressPermille : Nat) (velDpS : Int) (navDepth : Nat)
    (hf : velDpS ≥ flingVelThreshold) (hd : navDepth > 1) :
    decidePredictiveBack progressPermille velDpS navDepth = BackDecision.commit (navDepth - 1) := by
  have hnv : ¬ velDpS ≤ backCancelVelThreshold := by
    unfold backCancelVelThreshold flingVelThreshold at *
    omega
  simp [decidePredictiveBack, hnv, hf, hd]

theorem decidePredictiveBack_progress_commits (progressPermille : Nat) (velDpS : Int) (navDepth : Nat)
    (hv : velDpS > backCancelVelThreshold) (hp : progressPermille ≥ backCommitProgress) (hd : navDepth > 1) :
    decidePredictiveBack progressPermille velDpS navDepth = BackDecision.commit (navDepth - 1) := by
  have hnv : ¬ velDpS ≤ backCancelVelThreshold := by omega
  simp [decidePredictiveBack, hnv, hp, hd]

theorem decidePredictiveBack_root_never_underflows (progressPermille : Nat) (velDpS : Int) (navDepth : Nat)
    (hd : navDepth ≤ 1) :
    ∀ newDepth, decidePredictiveBack progressPermille velDpS navDepth ≠ BackDecision.commit newDepth := by
  intro newDepth
  unfold decidePredictiveBack
  split
  · simp
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    · simp

theorem decidePredictiveBack_commit_depth_ge_one (progressPermille : Nat) (velDpS : Int)
    (navDepth newDepth : Nat)
    (h : decidePredictiveBack progressPermille velDpS navDepth = BackDecision.commit newDepth) :
    1 ≤ newDepth ∧ newDepth < navDepth := by
  unfold decidePredictiveBack at h
  split at h
  · simp at h
  · split at h
    · rename_i hc
      simp only [BackDecision.commit.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    · simp at h

theorem decidePredictiveBack_low_progress_low_vel_cancels (progressPermille : Nat) (velDpS : Int)
    (navDepth : Nat) (hvLo : velDpS > backCancelVelThreshold)
    (hvHi : velDpS < flingVelThreshold) (hp : progressPermille < backCommitProgress) :
    decidePredictiveBack progressPermille velDpS navDepth = BackDecision.cancelOrRoot := by
  have hnv : ¬ velDpS ≤ backCancelVelThreshold := by omega
  have hnp : ¬ progressPermille ≥ backCommitProgress := by omega
  have hnf : ¬ velDpS ≥ flingVelThreshold := by omega
  simp [decidePredictiveBack, hnv, hnp, hnf]

theorem decidePredictiveBack_fling_witness :
    decidePredictiveBack 100 600 3 = BackDecision.commit 2 := by
  decide

theorem decidePredictiveBack_root_guard_witness :
    decidePredictiveBack 950 900 1 = BackDecision.cancelOrRoot := by
  decide

def computeSplitPanes (screenH topWanted : Nat) : Option (Nat × Nat) :=
  if screenH < minSplitScreenH then
    none
  else
    let maxTop := screenH - splitDividerDp - splitMinPaneDp
    let topH :=
      if topWanted < splitMinPaneDp then splitMinPaneDp
      else if topWanted > maxTop then maxTop
      else topWanted
    let botH := screenH - splitDividerDp - topH
    some (topH, botH)

theorem computeSplitPanes_none_of_too_small (screenH topWanted : Nat)
    (h : screenH < minSplitScreenH) :
    computeSplitPanes screenH topWanted = none := by
  simp [computeSplitPanes, h]

theorem computeSplitPanes_complete (screenH topWanted : Nat)
    (h : screenH ≥ minSplitScreenH) :
    ∃ p, computeSplitPanes screenH topWanted = some p := by
  unfold computeSplitPanes
  have hnot : ¬ screenH < minSplitScreenH := by omega
  simp [hnot]

theorem computeSplitPanes_sound (screenH topWanted topH botH : Nat)
    (h : computeSplitPanes screenH topWanted = some (topH, botH)) :
    screenH ≥ minSplitScreenH ∧
    topH ≥ splitMinPaneDp ∧
    botH ≥ splitMinPaneDp ∧
    topH + splitDividerDp + botH = screenH := by
  unfold computeSplitPanes at h
  split at h
  · simp at h
  · rename_i hge
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    unfold minSplitScreenH splitMinPaneDp splitDividerDp at *
    obtain ⟨htop, hbot⟩ := h
    subst htop hbot
    split <;> try omega
    split <;> omega

theorem computeSplitPanes_preserves_wanted (screenH topWanted : Nat)
    (hlo : splitMinPaneDp ≤ topWanted)
    (hhi : topWanted + splitDividerDp + splitMinPaneDp ≤ screenH) :
    computeSplitPanes screenH topWanted =
      some (topWanted, screenH - splitDividerDp - topWanted) := by
  unfold computeSplitPanes minSplitScreenH splitMinPaneDp splitDividerDp at *
  have hge : ¬ screenH < 2 * 220 + 8 := by omega
  have h1 : ¬ topWanted < 220 := by omega
  have h2 : ¬ topWanted > screenH - 8 - 220 := by omega
  simp [hge, h1, h2]

theorem computeSplitPanes_clamps_small_top (screenH topWanted : Nat)
    (hs : screenH ≥ minSplitScreenH) (ht : topWanted < splitMinPaneDp) :
    computeSplitPanes screenH topWanted =
      some (splitMinPaneDp, screenH - splitDividerDp - splitMinPaneDp) := by
  unfold computeSplitPanes minSplitScreenH splitMinPaneDp splitDividerDp at *
  have hge : ¬ screenH < 2 * 220 + 8 := by omega
  simp [hge, ht]

theorem computeSplitPanes_clamps_large_top (screenH topWanted : Nat)
    (hs : screenH ≥ minSplitScreenH)
    (ht : topWanted > screenH - splitDividerDp - splitMinPaneDp) :
    computeSplitPanes screenH topWanted =
      some (screenH - splitDividerDp - splitMinPaneDp, splitMinPaneDp) := by
  unfold computeSplitPanes minSplitScreenH splitMinPaneDp splitDividerDp at *
  have hge : ¬ screenH < 2 * 220 + 8 := by omega
  have h1 : ¬ topWanted < 220 := by omega
  have heq : screenH - 8 - (screenH - 8 - 220) = 220 := by omega
  simp [hge, h1, ht, heq]

theorem computeSplitPanes_min_boundary_witness :
    computeSplitPanes 448 300 = some (220, 220) := by
  decide

theorem computeSplitPanes_too_small_witness :
    computeSplitPanes 447 220 = none := by
  decide

def consumeImeInsetOnce (imeH : Nat) (alreadyConsumed : Bool) : Nat × Bool :=
  if alreadyConsumed then
    (0, true)
  else
    (imeH, true)

theorem consumeImeInsetOnce_first (imeH : Nat) :
    consumeImeInsetOnce imeH false = (imeH, true) := rfl

theorem consumeImeInsetOnce_second_zero (imeH : Nat) :
    consumeImeInsetOnce imeH true = (0, true) := rfl

theorem consumeImeInsetOnce_always_true (imeH : Nat) (flag : Bool) :
    (consumeImeInsetOnce imeH flag).2 = true := by
  cases flag <;> rfl

theorem consumeImeInsetOnce_double_total (imeH : Nat) :
    let r1 := consumeImeInsetOnce imeH false
    let r2 := consumeImeInsetOnce imeH r1.2
    r1.1 + r2.1 = imeH ∧ r2.2 = true := by
  simp [consumeImeInsetOnce]

theorem consumeImeInsetOnce_triple_total (imeH : Nat) :
    let r1 := consumeImeInsetOnce imeH false
    let r2 := consumeImeInsetOnce imeH r1.2
    let r3 := consumeImeInsetOnce imeH r2.2
    r1.1 + r2.1 + r3.1 = imeH ∧ r3.2 = true := by
  simp [consumeImeInsetOnce]

def wcagPickBlackOrWhite (lum0To10000 : Nat) : Bool :=
  lum0To10000 > wcagBwCrossover

def wcagContrastAaOk (fgLum bgLum : Nat) : Bool :=
  let hi := max fgLum bgLum
  let lo := min fgLum bgLum
  fgLum ≤ wcagLumMax &&
  bgLum ≤ wcagLumMax &&
  wcagMinDenominator * (hi + wcagLumOffset) ≥ wcagMinNumerator * (lo + wcagLumOffset)

def wcagRatioGe (fg1 bg1 fg2 bg2 : Nat) : Prop :=
  (max fg1 bg1 + wcagLumOffset) * (min fg2 bg2 + wcagLumOffset) ≥
  (max fg2 bg2 + wcagLumOffset) * (min fg1 bg1 + wcagLumOffset)

theorem wcagPickBlackOrWhite_black_above (lum : Nat) (h : lum > wcagBwCrossover) :
    wcagPickBlackOrWhite lum = true := by
  simp [wcagPickBlackOrWhite, h]

theorem wcagPickBlackOrWhite_white_le (lum : Nat) (h : lum ≤ wcagBwCrossover) :
    wcagPickBlackOrWhite lum = false := by
  simp [wcagPickBlackOrWhite]
  omega

theorem wcagPickBlackOrWhite_crossover_witness :
    wcagPickBlackOrWhite 1791 = false ∧ wcagPickBlackOrWhite 1792 = true := by
  decide

theorem wcagContrastAaOk_symm (fg bg : Nat) :
    wcagContrastAaOk fg bg = wcagContrastAaOk bg fg := by
  unfold wcagContrastAaOk
  rw [Nat.max_comm, Nat.min_comm]
  by_cases hf : fg ≤ wcagLumMax <;> by_cases hb : bg ≤ wcagLumMax <;> simp [hf, hb]

theorem wcagContrastAaOk_bounds (fg bg : Nat) (h : wcagContrastAaOk fg bg = true) :
    fg ≤ wcagLumMax ∧ bg ≤ wcagLumMax := by
  unfold wcagContrastAaOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem wcagPickBlackOrWhite_always_aa (lum : Nat) (hl : lum ≤ wcagLumMax) :
    let fg := if wcagPickBlackOrWhite lum then 0 else wcagLumMax
    wcagContrastAaOk fg lum = true := by
  dsimp only
  unfold wcagContrastAaOk wcagPickBlackOrWhite wcagBwCrossover wcagLumMax wcagLumOffset wcagMinNumerator wcagMinDenominator at *
  by_cases hgt : lum > 1791
  · have hmax : max 0 lum = lum := Nat.max_eq_right (Nat.zero_le lum)
    have hmin : min 0 lum = 0 := Nat.min_eq_left (Nat.zero_le lum)
    simp [hgt, hmax, hmin]
    omega
  · have hmax : max 10000 lum = 10000 := Nat.max_eq_left hl
    have hmin : min 10000 lum = lum := Nat.min_eq_right hl
    simp [hgt, hmax, hmin]
    omega

theorem wcagPickBlackOrWhite_optimal (lum : Nat) (hl : lum ≤ wcagLumMax) :
    let picked := if wcagPickBlackOrWhite lum then 0 else wcagLumMax
    let other := if wcagPickBlackOrWhite lum then wcagLumMax else 0
    wcagRatioGe picked lum other lum := by
  dsimp only
  unfold wcagRatioGe wcagPickBlackOrWhite wcagBwCrossover wcagLumMax wcagLumOffset at *
  by_cases hgt : lum > 1791
  · simp only [hgt, decide_true, ↓reduceIte]
    have h1 : max 0 lum = lum := Nat.max_eq_right (Nat.zero_le lum)
    have h2 : min 0 lum = 0 := Nat.min_eq_left (Nat.zero_le lum)
    have h3 : max 10000 lum = 10000 := Nat.max_eq_left hl
    have h4 : min 10000 lum = lum := Nat.min_eq_right hl
    rw [h1, h2, h3, h4]
    have hsq : (lum + 500) * (lum + 500) ≥ 10500 * 500 := by
      have hlo : 2292 ≤ lum + 500 := by omega
      have hmul : 2292 * 2292 ≤ (lum + 500) * (lum + 500) := Nat.mul_le_mul hlo hlo
      omega
    exact hsq
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h1 : max 10000 lum = 10000 := Nat.max_eq_left hl
    have h2 : min 10000 lum = lum := Nat.min_eq_right hl
    have h3 : max 0 lum = lum := Nat.max_eq_right (Nat.zero_le lum)
    have h4 : min 0 lum = 0 := Nat.min_eq_left (Nat.zero_le lum)
    rw [h1, h2, h3, h4]
    have hhi : lum + 500 ≤ 2291 := by omega
    have hmul : (lum + 500) * (lum + 500) ≤ 2291 * 2291 := Nat.mul_le_mul hhi hhi
    exact Nat.le_trans hmul (by decide)

theorem wcagContrastAaOk_black_threshold_witness :
    wcagContrastAaOk 0 1750 = true ∧ wcagContrastAaOk 0 1749 = false := by
  decide

theorem wcagContrastAaOk_white_threshold_witness :
    wcagContrastAaOk 10000 1833 = true ∧ wcagContrastAaOk 10000 1834 = false := by
  decide

def checkTapjackingDwell (dwellMs : Nat) (obscured : Bool) : Bool :=
  dwellMs ≥ minPromptDwellMs && !obscured

def checkTapjackingStrict (dwellMs occludingCount : Nat) (isSynthetic inAcceptBtn : Bool) : Bool :=
  decide (occludingCount = 0 ∧ dwellMs ≥ minPromptDwellMs) && !isSynthetic && inAcceptBtn

theorem checkTapjackingDwell_iff (dwellMs : Nat) (obscured : Bool) :
    checkTapjackingDwell dwellMs obscured = true ↔
      dwellMs ≥ minPromptDwellMs ∧ obscured = false := by
  unfold checkTapjackingDwell
  cases obscured <;> simp

theorem checkTapjackingDwell_obscured_reject (dwellMs : Nat) :
    checkTapjackingDwell dwellMs true = false := by
  simp [checkTapjackingDwell]

theorem checkTapjackingDwell_short_reject (dwellMs : Nat) (obscured : Bool)
    (h : dwellMs < minPromptDwellMs) :
    checkTapjackingDwell dwellMs obscured = false := by
  unfold checkTapjackingDwell
  have hn : ¬ dwellMs ≥ minPromptDwellMs := by omega
  simp [hn]

theorem checkTapjackingStrict_iff (dwellMs occludingCount : Nat) (isSynthetic inAcceptBtn : Bool) :
    checkTapjackingStrict dwellMs occludingCount isSynthetic inAcceptBtn = true ↔
      occludingCount = 0 ∧ dwellMs ≥ minPromptDwellMs ∧ isSynthetic = false ∧ inAcceptBtn = true := by
  unfold checkTapjackingStrict
  cases isSynthetic <;> cases inAcceptBtn <;> simp

theorem checkTapjackingDwell_boundary_witness :
    checkTapjackingDwell 249 false = false ∧
    checkTapjackingDwell 250 false = true ∧
    checkTapjackingDwell 500 true = false := by
  decide

def selectLtpoHz (touchDown springSettled videoPlaying deepIdle : Bool) (dirtyCount : Nat) : Nat :=
  if touchDown || !springSettled then
    120
  else if videoPlaying then
    60
  else if dirtyCount > 0 then
    60
  else if deepIdle then
    1
  else
    10

structure LtpoState where
  currentHz : Nat
  dwellMs : Nat
  deriving Repr, DecidableEq

def ltpoStepHysteresis (st : LtpoState) (touchDown springSettled videoPlaying : Bool)
    (idleMs deltaMs : Nat) : LtpoState :=
  if touchDown || !springSettled then
    { currentHz := 120, dwellMs := 0 }
  else if st.dwellMs < ltpoMinDwellMs then
    { currentHz := st.currentHz, dwellMs := st.dwellMs + deltaMs }
  else if videoPlaying then
    if st.currentHz == 60 then { currentHz := 60, dwellMs := st.dwellMs + deltaMs }
    else { currentHz := 60, dwellMs := 0 }
  else if idleMs ≥ ltpoIdle1HzMs then
    if st.currentHz == 1 then { currentHz := 1, dwellMs := st.dwellMs + deltaMs }
    else { currentHz := 1, dwellMs := 0 }
  else if idleMs ≥ ltpoIdle10HzMs then
    if st.currentHz == 10 then { currentHz := 10, dwellMs := st.dwellMs + deltaMs }
    else { currentHz := 10, dwellMs := 0 }
  else if idleMs ≥ ltpoHoldoffMs then
    if st.currentHz == 60 then { currentHz := 60, dwellMs := st.dwellMs + deltaMs }
    else { currentHz := 60, dwellMs := 0 }
  else
    { currentHz := st.currentHz, dwellMs := st.dwellMs + deltaMs }

theorem ltpoStepHysteresis_touch_immediate_120 (st : LtpoState)
    (springSettled videoPlaying : Bool) (idleMs deltaMs : Nat) :
    (ltpoStepHysteresis st true springSettled videoPlaying idleMs deltaMs).currentHz = 120 := by
  simp [ltpoStepHysteresis]

theorem ltpoStepHysteresis_respects_min_dwell (st : LtpoState)
    (videoPlaying : Bool) (idleMs deltaMs : Nat) (hdwell : st.dwellMs < ltpoMinDwellMs) :
    (ltpoStepHysteresis st false true videoPlaying idleMs deltaMs).currentHz = st.currentHz := by
  simp [ltpoStepHysteresis, hdwell]

theorem ltpoStepHysteresis_idle_witness :
    (ltpoStepHysteresis { currentHz := 120, dwellMs := 100 } false true false 150 16).currentHz = 60 ∧
    (ltpoStepHysteresis { currentHz := 60, dwellMs := 100 } false true false 500 16).currentHz = 10 ∧
    (ltpoStepHysteresis { currentHz := 10, dwellMs := 100 } false true false 1500 16).currentHz = 1 ∧
    (ltpoStepHysteresis { currentHz := 120, dwellMs := 50 } false true false 1500 16).currentHz = 120 := by
  decide

theorem selectLtpoHz_touch_120 (springSettled videoPlaying deepIdle : Bool) (dirtyCount : Nat) :
    selectLtpoHz true springSettled videoPlaying deepIdle dirtyCount = 120 := by
  simp [selectLtpoHz]

theorem selectLtpoHz_unsettled_120 (touchDown videoPlaying deepIdle : Bool) (dirtyCount : Nat) :
    selectLtpoHz touchDown false videoPlaying deepIdle dirtyCount = 120 := by
  simp [selectLtpoHz]

theorem selectLtpoHz_video_60 (deepIdle : Bool) (dirtyCount : Nat) :
    selectLtpoHz false true true deepIdle dirtyCount = 60 := by
  simp [selectLtpoHz]

theorem selectLtpoHz_dirty_60 (deepIdle : Bool) (dirtyCount : Nat) (hd : dirtyCount > 0) :
    selectLtpoHz false true false deepIdle dirtyCount = 60 := by
  simp [selectLtpoHz, hd]

theorem selectLtpoHz_deep_idle_1 :
    selectLtpoHz false true false true 0 = 1 := rfl

theorem selectLtpoHz_ambient_idle_10 :
    selectLtpoHz false true false false 0 = 10 := rfl

theorem selectLtpoHz_valid_tier (touchDown springSettled videoPlaying deepIdle : Bool)
    (dirtyCount : Nat) :
    let hz := selectLtpoHz touchDown springSettled videoPlaying deepIdle dirtyCount
    hz = 1 ∨ hz = 10 ∨ hz = 60 ∨ hz = 120 := by
  unfold selectLtpoHz
  cases touchDown <;> cases springSettled <;> cases videoPlaying <;> cases deepIdle <;>
    by_cases hd : dirtyCount > 0 <;> simp [hd]

structure WidgetNode where
  id : Nat
  wDp : Nat
  hDp : Nat
  fgLum : Nat
  bgLum : Nat
  zOrder : Nat
  depth : Nat
  imeAppliedCount : Nat
  deriving Repr, DecidableEq

def auditWidgetNode (n : WidgetNode) : Bool :=
  n.wDp ≥ minTouchTargetDp &&
  n.hDp ≥ minTouchTargetDp &&
  wcagContrastAaOk n.fgLum n.bgLum &&
  n.zOrder < zSplitDivider &&
  n.depth ≤ maxWidgetDepth &&
  n.imeAppliedCount ≤ 1

def totalImeApplied : List WidgetNode → Nat
  | [] => 0
  | n :: rest => n.imeAppliedCount + totalImeApplied rest

def uniqueWidgetIds : List WidgetNode → Bool
  | [] => true
  | n :: rest => rest.all (fun m => m.id != n.id) && uniqueWidgetIds rest

def auditWidgetTree (nodes : List WidgetNode) : Bool :=
  nodes.all auditWidgetNode &&
  uniqueWidgetIds nodes &&
  decide (totalImeApplied nodes ≤ 1)

theorem auditWidgetNode_sound (n : WidgetNode) (h : auditWidgetNode n = true) :
    n.wDp ≥ minTouchTargetDp ∧
    n.hDp ≥ minTouchTargetDp ∧
    wcagContrastAaOk n.fgLum n.bgLum = true ∧
    n.zOrder < zSplitDivider ∧
    n.depth ≤ maxWidgetDepth ∧
    n.imeAppliedCount ≤ 1 := by
  unfold auditWidgetNode at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem auditWidgetNode_z_below_hud (n : WidgetNode) (h : auditWidgetNode n = true) :
    n.zOrder < zSystemHud := by
  have hs := auditWidgetNode_sound n h
  have hz := zOrder_hierarchy_strict
  omega

theorem auditWidgetNode_z_below_hw_overlay (n : WidgetNode) (h : auditWidgetNode n = true) :
    n.zOrder < zHardwareOverlay := by
  have hs := auditWidgetNode_sound n h
  have hz := zOrder_hierarchy_strict
  omega

theorem auditWidgetTree_iff (nodes : List WidgetNode) :
    auditWidgetTree nodes = true ↔
      (∀ n ∈ nodes, auditWidgetNode n = true) ∧
      uniqueWidgetIds nodes = true ∧
      totalImeApplied nodes ≤ 1 := by
  unfold auditWidgetTree
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem auditWidgetTree_sound (nodes : List WidgetNode) (h : auditWidgetTree nodes = true)
    (n : WidgetNode) (hmem : n ∈ nodes) :
    n.wDp ≥ minTouchTargetDp ∧
    n.hDp ≥ minTouchTargetDp ∧
    wcagContrastAaOk n.fgLum n.bgLum = true ∧
    n.zOrder < zSplitDivider ∧
    n.zOrder < zSystemHud ∧
    n.depth ≤ maxWidgetDepth ∧
    n.imeAppliedCount ≤ 1 ∧
    totalImeApplied nodes ≤ 1 ∧
    uniqueWidgetIds nodes = true := by
  have hiff := (auditWidgetTree_iff nodes).mp h
  have hn := hiff.1 n hmem
  have hs := auditWidgetNode_sound n hn
  have hz := auditWidgetNode_z_below_hud n hn
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hz, hs.2.2.2.2.1, hs.2.2.2.2.2, hiff.2.2, hiff.2.1⟩

def validWidgetA : WidgetNode :=
  { id := 1, wDp := 48, hDp := 48, fgLum := 0, bgLum := 10000, zOrder := 10, depth := 2, imeAppliedCount := 1 }

def validWidgetB : WidgetNode :=
  { id := 2, wDp := 120, hDp := 56, fgLum := 10000, bgLum := 500, zOrder := 299, depth := 16, imeAppliedCount := 0 }

theorem auditWidgetTree_valid_witness :
    auditWidgetTree [validWidgetA, validWidgetB] = true := by
  decide

theorem auditWidgetTree_attack_tree_double_ime :
    auditWidgetTree [validWidgetA, { validWidgetB with imeAppliedCount := 1 }] = false := by
  decide

theorem auditWidgetTree_attack_duplicate_id :
    auditWidgetTree [validWidgetA, { validWidgetB with id := 1 }] = false := by
  decide

theorem auditWidgetNode_attack_tiny_16dp :
    auditWidgetNode { validWidgetA with wDp := 16 } = false ∧
    auditWidgetNode { validWidgetA with hDp := 16 } = false := by
  decide

theorem auditWidgetNode_attack_low_contrast :
    auditWidgetNode { validWidgetA with fgLum := 5000, bgLum := 5200 } = false := by
  decide

theorem auditWidgetNode_attack_z_1000_spoof :
    auditWidgetNode { validWidgetA with zOrder := zSystemHud } = false := by
  decide

theorem auditWidgetNode_attack_z_300_boundary :
    auditWidgetNode { validWidgetA with zOrder := zSplitDivider } = false := by
  decide

theorem auditWidgetNode_attack_double_ime :
    auditWidgetNode { validWidgetA with imeAppliedCount := 2 } = false := by
  decide

theorem auditWidgetNode_attack_deep_tree :
    auditWidgetNode { validWidgetA with depth := 17 } = false := by
  decide

theorem auditWidgetNode_attack_oob_lum :
    auditWidgetNode { validWidgetA with fgLum := 10001 } = false := by
  decide

theorem auditWidgetTree_attack_poisoned_witness :
    auditWidgetTree [validWidgetA, { validWidgetB with zOrder := zSystemHud }] = false ∧
    auditWidgetTree [validWidgetA, { validWidgetB with wDp := 16 }] = false := by
  decide

end BraceUiTest
