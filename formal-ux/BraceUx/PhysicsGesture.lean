set_option autoImplicit false

namespace BraceUx

def oneQ16 : Int := 65536
def halfQ16 : Int := 32768
def dt120HzQ16 : Int := 546
def maxDtQ16 : Int := 1092
def maxPosQ16 : Int := 268435456
def maxVelQ16 : Int := 536870912
def epsPosQ16 : Int := 6554
def epsVelQ16 : Int := 65536
def springMaxSteps : Nat := 240
def decelNormalFactorQ16 : Int := 32702
def decelSnappyFactorQ16 : Int := 13042
def decelFastFactorQ16 : Int := 6488
def rubberBandCQ16 : Int := 36045

def presetQuickSnapKDt : Int := 344883
def presetQuickSnapCDt : Int := 27445
def presetPillMorphKDt : Int := 239502
def presetPillMorphCDt : Int := 22871
def presetAppCloseKDt : Int := 175961
def presetAppCloseCDt : Int := 19604
def presetOverlayKDt : Int := 71257
def presetOverlayCDt : Int := 12475

def maxExclusionHeightDp : Nat := 200
def ltpoStepUpDelayMs : Nat := 0
def ltpoHoldoffMs : Nat := 150
def ltpoMinDwellMs : Nat := 100
def ltpoIdle10HzMs : Nat := 500
def ltpoIdle1HzMs : Nat := 1500

def frameSliceTouchIrqUs : Nat := 400
def frameSliceGestureRouterUs : Nat := 300
def frameSliceSpringStepUs : Nat := 200
def frameSliceLayoutClipUs : Nat := 1100
def frameSliceGpuEncodeUs : Nat := 1400
def frameSliceGpuRasterUs : Nat := 4133
def frameSliceJitterGuardUs : Nat := 800

def clampInt (lo hi x : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

inductive AnimSpeedScale where
  | instant0x
  | snappy05x
  | standard10x
  deriving DecidableEq

def effectiveAnimSpeed (reducedMotion : Bool) (pref : AnimSpeedScale) : AnimSpeedScale :=
  if reducedMotion then .instant0x else pref

def scaleDurationMs (speed : AnimSpeedScale) (baseMs : Nat) : Nat :=
  match speed with
  | .instant0x => 0
  | .snappy05x => baseMs / 2
  | .standard10x => baseMs

inductive SpringPreset where
  | quickSnap
  | pillMorph
  | appClose
  | overlay
  deriving DecidableEq

def SpringPreset.kDt : SpringPreset → Int
  | .quickSnap => presetQuickSnapKDt
  | .pillMorph => presetPillMorphKDt
  | .appClose => presetAppCloseKDt
  | .overlay => presetOverlayKDt

def SpringPreset.cDt : SpringPreset → Int
  | .quickSnap => presetQuickSnapCDt
  | .pillMorph => presetPillMorphCDt
  | .appClose => presetAppCloseCDt
  | .overlay => presetOverlayCDt

inductive DecelRate where
  | normal
  | snappy
  | fast
  deriving DecidableEq

def DecelRate.factorQ16 : DecelRate → Int
  | .normal => decelNormalFactorQ16
  | .snappy => decelSnappyFactorQ16
  | .fast => decelFastFactorQ16

structure SpringQ16 where
  pos : Int
  vel : Int
  target : Int
  settleEps : Int
  deriving DecidableEq

def absInt (x : Int) : Int :=
  Int.ofNat (Int.natAbs x)

def normalizeSpring (s : SpringQ16) : SpringQ16 :=
  { pos := clampInt (-maxPosQ16) maxPosQ16 s.pos
    vel := clampInt (-maxVelQ16) maxVelQ16 s.vel
    target := clampInt (-maxPosQ16) maxPosQ16 s.target
    settleEps := if s.settleEps < 0 then 0 else s.settleEps }

def isSpringSettled (s : SpringQ16) : Bool :=
  s.pos == s.target && s.vel == 0

def isWithinSettleEps (s : SpringQ16) : Bool :=
  decide (0 ≤ s.settleEps ∧ absInt (s.target - s.pos) ≤ s.settleEps ∧ absInt s.vel ≤ s.settleEps)

def rawSpringVel (speed : AnimSpeedScale) (s : SpringQ16) : Int :=
  let disp := s.target - s.pos
  match speed with
  | .instant0x => 0
  | .snappy05x => Int.tdiv disp 2
  | .standard10x => Int.tdiv (disp + s.vel) 4

def clampEps (e : Int) : Int :=
  if e < 0 then 0 else e

theorem clampEps_nonneg (e : Int) : 0 ≤ clampEps e := by
  unfold clampEps
  split <;> omega

theorem clampEps_eq_self (e : Int) (he : 0 ≤ e) : clampEps e = e := by
  unfold clampEps
  split <;> omega

def stepSpring (speed : AnimSpeedScale) (s : SpringQ16) : SpringQ16 :=
  let tgt := clampInt (-maxPosQ16) maxPosQ16 s.target
  let base : SpringQ16 := { s with target := tgt, settleEps := clampEps s.settleEps }
  match speed with
  | .instant0x =>
    { base with pos := tgt, vel := 0 }
  | _ =>
    if isSpringSettled base then
      base
    else if isWithinSettleEps base then
      { base with pos := tgt, vel := 0 }
    else if base.vel == 0 && absInt (tgt - base.pos) ≤ 1 then
      { base with pos := tgt, vel := 0 }
    else
      let rawV0 := rawSpringVel speed base
      let rawV :=
        if rawV0 == 0 && base.vel == 0 && base.pos != tgt then
          if base.pos < tgt then 1 else -1
        else
          rawV0
      let newVel := clampInt (-maxVelQ16) maxVelQ16 rawV
      let newPos := clampInt (-maxPosQ16) maxPosQ16 (base.pos + newVel)
      { base with pos := newPos, vel := newVel }

def stepSpringN (speed : AnimSpeedScale) : Nat → SpringQ16 → SpringQ16
  | 0, s => s
  | n + 1, s => stepSpringN speed n (stepSpring speed s)

def stepSpringWithWatchdog (speed : AnimSpeedScale) (steps : Nat) (s : SpringQ16) : SpringQ16 × Nat :=
  let tgt := clampInt (-maxPosQ16) maxPosQ16 s.target
  let eps := if s.settleEps < 0 then 0 else s.settleEps
  if steps ≥ springMaxSteps then
    ({ s with pos := tgt, vel := 0, target := tgt, settleEps := eps }, springMaxSteps)
  else
    let next := stepSpring speed s
    if isSpringSettled next then
      (next, steps + 1)
    else
      (next, steps + 1)

def stepSpringEulerQ16 (preset : SpringPreset) (dtQ16 : Int) (s : SpringQ16) : SpringQ16 :=
  let base := normalizeSpring s
  let dt := clampInt 0 maxDtQ16 dtQ16
  if isSpringSettled base then
    base
  else if absInt (base.target - base.pos) ≤ epsPosQ16 && absInt base.vel ≤ epsVelQ16 then
    { base with pos := base.target, vel := 0 }
  else
    let disp := base.target - base.pos
    let accelDt := Int.tdiv (disp * preset.kDt - base.vel * preset.cDt) oneQ16
    let newVel := clampInt (-maxVelQ16) maxVelQ16 (base.vel + accelDt)
    let newPos := clampInt (-maxPosQ16) maxPosQ16 (base.pos + Int.tdiv (newVel * dt) oneQ16)
    { base with pos := newPos, vel := newVel }

def regrabSpring (s : SpringQ16) (newTarget newVel : Int) : SpringQ16 :=
  { pos := s.pos
    vel := clampInt (-maxVelQ16) maxVelQ16 newVel
    target := clampInt (-maxPosQ16) maxPosQ16 newTarget
    settleEps := if s.settleEps < 0 then 0 else s.settleEps }

def springEnergy (s : SpringQ16) : Int :=
  let d := s.target - s.pos
  d * d + s.vel * s.vel

def projectThrow (pos vel : Int) : Int :=
  let v := clampInt (-maxVelQ16) maxVelQ16 vel
  clampInt (-maxPosQ16) maxPosQ16 (pos + Int.tdiv (v * 3) 8)

def projectThrowQ16 (rate : DecelRate) (pos vel : Int) : Int :=
  let v := clampInt (-maxVelQ16) maxVelQ16 vel
  clampInt (-maxPosQ16) maxPosQ16 (pos + Int.tdiv (v * rate.factorQ16) oneQ16)

def rubberBandQ16 (overshoot dim : Int) : Int :=
  if dim ≤ 0 || overshoot ≤ 0 then
    0
  else
    let scaled := overshoot * rubberBandCQ16
    Int.tdiv (scaled * dim) (dim * oneQ16 + scaled)

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  exact Int.natCast_nonneg _

theorem absInt_eq_ite (x : Int) : absInt x = if x < 0 then -x else x := by
  cases x with
  | ofNat n =>
    simp [absInt]
    omega
  | negSucc n =>
    simp [absInt]

theorem absInt_le_iff (x m : Int) : absInt x ≤ m ↔ -m ≤ x ∧ x ≤ m := by
  rw [absInt_eq_ite]
  split <;> omega

theorem clampInt_ge_lo (lo hi x : Int) (h : lo ≤ hi) : lo ≤ clampInt lo hi x := by
  unfold clampInt
  split
  · exact Int.le_refl lo
  · split <;> omega

theorem clampInt_le_hi (lo hi x : Int) (h : lo ≤ hi) : clampInt lo hi x ≤ hi := by
  unfold clampInt
  split
  · exact h
  · split <;> omega

theorem clampInt_abs_le (m x : Int) (hm : 0 ≤ m) : absInt (clampInt (-m) m x) ≤ m := by
  rw [absInt_le_iff]
  constructor
  · exact clampInt_ge_lo (-m) m x (by omega)
  · exact clampInt_le_hi (-m) m x (by omega)

theorem clampInt_eq_self (lo hi x : Int) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clampInt lo hi x = x := by
  unfold clampInt
  omega

theorem clampInt_idempotent (lo hi x : Int) (h : lo ≤ hi) :
    clampInt lo hi (clampInt lo hi x) = clampInt lo hi x := by
  exact clampInt_eq_self lo hi _ (clampInt_ge_lo lo hi x h) (clampInt_le_hi lo hi x h)

theorem clampInt_monotone (lo hi x y : Int) (hlo : lo ≤ hi) (hxy : x ≤ y) :
    clampInt lo hi x ≤ clampInt lo hi y := by
  unfold clampInt
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem clampInt_odd (m x : Int) (hm : 0 ≤ m) :
    clampInt (-m) m (-x) = -clampInt (-m) m x := by
  unfold clampInt
  split <;> split <;> omega

theorem clampInt_dist_le (m target x : Int) (ht : absInt target ≤ m) :
    absInt (target - clampInt (-m) m x) ≤ absInt (target - x) := by
  have hm : -m ≤ target ∧ target ≤ m := (absInt_le_iff target m).mp ht
  unfold clampInt
  rw [absInt_eq_ite, absInt_eq_ite]
  split
  · split <;> split <;> omega
  · split
    · split <;> split <;> omega
    · exact Int.le_refl _

theorem effectiveAnimSpeed_reducedMotion (pref : AnimSpeedScale) :
    effectiveAnimSpeed true pref = .instant0x := by
  rfl

theorem scaleDurationMs_monotone (baseMs : Nat) :
    scaleDurationMs .instant0x baseMs ≤ scaleDurationMs .snappy05x baseMs ∧
      scaleDurationMs .snappy05x baseMs ≤ scaleDurationMs .standard10x baseMs := by
  simp only [scaleDurationMs]
  omega

theorem scaleDurationMs_reducedMotion_zero (pref : AnimSpeedScale) (baseMs : Nat) :
    scaleDurationMs (effectiveAnimSpeed true pref) baseMs = 0 := by
  rfl

theorem frame_budget_sum_exact :
    frameSliceTouchIrqUs + frameSliceGestureRouterUs + frameSliceSpringStepUs +
      frameSliceLayoutClipUs + frameSliceGpuEncodeUs + frameSliceGpuRasterUs +
      frameSliceJitterGuardUs = 8333 := by
  decide

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    rw [Int.negSucc_eq, Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

private theorem int_mul_le_mul_of_nonpos_left {a b c : Int} (hbc : b ≤ c) (ha : a ≤ 0) :
    a * c ≤ a * b := by
  have h1 : (-a) * b ≤ (-a) * c := Int.mul_le_mul_of_nonneg_left hbc (by omega)
  rw [Int.neg_mul, Int.neg_mul] at h1
  omega

private theorem int_tdiv_neg (a b : Int) : Int.tdiv (-a) b = -Int.tdiv a b := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      cases b with
      | ofNat m => simp [Int.tdiv]
      | negSucc m => simp [Int.tdiv]
    | succ k =>
      cases b with
      | ofNat m => rfl
      | negSucc m =>
        change Int.ofNat ((k + 1) / (m + 1)) = -(-Int.ofNat ((k + 1) / (m + 1)))
        omega
  | negSucc n =>
    cases b with
    | ofNat m =>
      change Int.ofNat ((n + 1) / m) = -(-Int.ofNat ((n + 1) / m))
      omega
    | negSucc m => rfl

private theorem int_tdiv_monotone_pos (a b k : Int) (hab : a ≤ b) (hk : 0 < k) :
    Int.tdiv a k ≤ Int.tdiv b k := by
  cases k with
  | negSucc _ => omega
  | ofNat kn =>
    cases a with
    | ofNat an =>
      cases b with
      | negSucc bn =>
        have hlt : Int.negSucc bn < Int.ofNat an :=
          Int.lt_of_lt_of_le (Int.negSucc_lt_zero bn) (Int.natCast_nonneg an)
        exact (Int.not_le_of_gt hlt hab).elim
      | ofNat bn =>
        have hle : an ≤ bn := Int.ofNat_le.mp hab
        exact Int.ofNat_le.mpr (Nat.div_le_div_right hle)
    | negSucc an =>
      cases b with
      | ofNat bn =>
        change -Int.ofNat ((an + 1) / kn) ≤ Int.ofNat (bn / kn)
        exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
      | negSucc bn =>
        have hle : bn + 1 ≤ an + 1 := by omega
        have hd : (bn + 1) / kn ≤ (an + 1) / kn := Nat.div_le_div_right hle
        change -Int.ofNat ((an + 1) / kn) ≤ -Int.ofNat ((bn + 1) / kn)
        exact Int.neg_le_neg (Int.ofNat_le.mpr hd)

private theorem clampInt_tdiv_bound (m x k : Int) (hm : 0 ≤ m) (hk : 0 < k) :
    let v := clampInt (-m) m (Int.tdiv x k)
    (0 ≤ v ∧ k * v ≤ x) ∨ (v ≤ 0 ∧ x ≤ k * v) := by
  intro v
  have hv_def : v = clampInt (-m) m (Int.tdiv x k) := rfl
  have hk_nn : 0 ≤ k := Int.le_of_lt hk
  cases k with
  | negSucc _ => omega
  | ofNat kn =>
    cases x with
    | ofNat xn =>
      left
      have hdiv_eq : Int.tdiv (Int.ofNat xn) (Int.ofNat kn) = Int.ofNat (xn / kn) := rfl
      have hq_nn : 0 ≤ Int.tdiv (Int.ofNat xn) (Int.ofNat kn) := by
        rw [hdiv_eq]; exact Int.natCast_nonneg _
      have hmul_nat : kn * (xn / kn) ≤ xn := Nat.mul_div_le xn kn
      have hmul : Int.ofNat kn * Int.tdiv (Int.ofNat xn) (Int.ofNat kn) ≤ Int.ofNat xn := by
        rw [hdiv_eq]
        exact Int.ofNat_le.mpr hmul_nat
      have hv_nn : 0 ≤ v := by
        rw [hv_def]; unfold clampInt; split <;> (try split) <;> omega
      have hv_le : v ≤ Int.tdiv (Int.ofNat xn) (Int.ofNat kn) := by
        rw [hv_def]; unfold clampInt; split <;> (try split) <;> omega
      exact ⟨hv_nn, Int.le_trans (Int.mul_le_mul_of_nonneg_left hv_le hk_nn) hmul⟩
    | negSucc xn =>
      right
      have hdiv_eq : Int.tdiv (Int.negSucc xn) (Int.ofNat kn) = -Int.ofNat ((xn + 1) / kn) := rfl
      have hq_np : Int.tdiv (Int.negSucc xn) (Int.ofNat kn) ≤ 0 := by
        rw [hdiv_eq]
        exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
      have hmul_nat : kn * ((xn + 1) / kn) ≤ xn + 1 := Nat.mul_div_le (xn + 1) kn
      have hmul : Int.negSucc xn ≤ Int.ofNat kn * Int.tdiv (Int.negSucc xn) (Int.ofNat kn) := by
        rw [hdiv_eq, Int.mul_neg]
        have h1 : Int.ofNat kn * Int.ofNat ((xn + 1) / kn) ≤ Int.ofNat (xn + 1) :=
          Int.ofNat_le.mpr hmul_nat
        have h2 : Int.negSucc xn = -Int.ofNat (xn + 1) := rfl
        rw [h2]
        omega
      have hv_np : v ≤ 0 := by
        rw [hv_def]; unfold clampInt; split <;> (try split) <;> omega
      have hv_ge : Int.tdiv (Int.negSucc xn) (Int.ofNat kn) ≤ v := by
        rw [hv_def]; unfold clampInt; split <;> (try split) <;> omega
      exact ⟨hv_np, Int.le_trans hmul (Int.mul_le_mul_of_nonneg_left hv_ge hk_nn)⟩

private theorem sq_le_of_abs_le (a b : Int) (h : absInt a ≤ absInt b) : a * a ≤ b * b := by
  have hba : -absInt b ≤ a ∧ a ≤ absInt b := (absInt_le_iff a (absInt b)).mp h
  have h1 : 0 ≤ (absInt b - a) * (absInt b + a) :=
    Int.mul_nonneg (by omega) (by omega)
  have hsq_b : absInt b * absInt b = b * b := by
    rw [absInt_eq_ite]
    split
    · rw [Int.neg_mul_neg]
    · rfl
  have hexp : (absInt b - a) * (absInt b + a) = absInt b * absInt b - a * a := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hc : absInt b * a = a * absInt b := Int.mul_comm _ _
    omega
  omega

private theorem energy_drop_standard (d v vc : Int)
    (h : (0 ≤ vc ∧ 4 * vc ≤ d + v) ∨ (vc ≤ 0 ∧ d + v ≤ 4 * vc)) :
    (d - vc) * (d - vc) + vc * vc ≤ d * d + v * v := by
  have hdv : 2 * vc * (4 * vc - v) ≤ 2 * vc * d := by
    cases h with
    | inl hp =>
      exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    | inr hn =>
      exact int_mul_le_mul_of_nonpos_left (by omega) (by omega)
  have hsq1 : 0 ≤ 5 * (vc * vc) := Int.mul_nonneg (by omega) (int_mul_self_nonneg vc)
  have hsq2 : 0 ≤ (v - vc) * (v - vc) := int_mul_self_nonneg (v - vc)
  have hdiff : d * d + v * v - ((d - vc) * (d - vc) + vc * vc) =
      2 * vc * d + v * v - 2 * (vc * vc) := by
    have h1 : (d - vc) * (d - vc) = d * d - 2 * vc * d + vc * vc := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : d * vc = vc * d := Int.mul_comm d vc
      have ha : 2 * vc * d = vc * d + vc * d := by
        rw [Int.mul_assoc, Int.two_mul]
      omega
    omega
  have hlow : 2 * vc * (4 * vc - v) + v * v - 2 * (vc * vc) =
      5 * (vc * vc) + (v - vc) * (v - vc) := by
    have h1 : 2 * vc * (4 * vc - v) = 8 * (vc * vc) - 2 * (vc * v) := by
      rw [Int.mul_sub]
      have h2 : 2 * vc * (4 * vc) = 8 * (vc * vc) := by
        calc 2 * vc * (4 * vc) = (2 * 4) * (vc * vc) := by
              rw [Int.mul_assoc, Int.mul_left_comm vc 4 vc, ← Int.mul_assoc]
          _ = 8 * (vc * vc) := rfl
      have h3 : 2 * vc * v = 2 * (vc * v) := Int.mul_assoc 2 vc v
      omega
    have h4 : (v - vc) * (v - vc) = v * v - 2 * (vc * v) + vc * vc := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : v * vc = vc * v := Int.mul_comm v vc
      omega
    omega
  omega

private theorem energy_drop_snappy (d v vc : Int)
    (h : (0 ≤ vc ∧ 2 * vc ≤ d) ∨ (vc ≤ 0 ∧ d ≤ 2 * vc)) :
    (d - vc) * (d - vc) + vc * vc ≤ d * d + v * v := by
  have hdv : 2 * vc * (2 * vc) ≤ 2 * vc * d := by
    cases h with
    | inl hp =>
      exact Int.mul_le_mul_of_nonneg_left hp.2 (by omega)
    | inr hn =>
      exact int_mul_le_mul_of_nonpos_left hn.2 (by omega)
  have hsq1 : 0 ≤ 2 * (vc * vc) := Int.mul_nonneg (by omega) (int_mul_self_nonneg vc)
  have hsq2 : 0 ≤ v * v := int_mul_self_nonneg v
  have hdiff : d * d + v * v - ((d - vc) * (d - vc) + vc * vc) =
      2 * vc * d + v * v - 2 * (vc * vc) := by
    have h1 : (d - vc) * (d - vc) = d * d - 2 * vc * d + vc * vc := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : d * vc = vc * d := Int.mul_comm d vc
      have ha : 2 * vc * d = vc * d + vc * d := by
        rw [Int.mul_assoc, Int.two_mul]
      omega
    omega
  have h4 : 2 * vc * (2 * vc) = 4 * (vc * vc) := by
    calc 2 * vc * (2 * vc) = (2 * 2) * (vc * vc) := by
          rw [Int.mul_assoc, Int.mul_left_comm vc 2 vc, ← Int.mul_assoc]
      _ = 4 * (vc * vc) := rfl
  omega

private theorem energy_drop_unit_nudge (d : Int) (hd : absInt d ≥ 1) :
    let vc := if 0 < d then (1 : Int) else -1
    (d - vc) * (d - vc) + vc * vc ≤ d * d := by
  intro vc
  by_cases hpos : 0 < d
  · have hvc : vc = 1 := by simp [vc, hpos]
    rw [hvc]
    have h1 : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    omega
  · have hneg : d ≤ -1 := by
      rw [absInt_eq_ite] at hd
      split at hd <;> omega
    have hvc : vc = -1 := by simp [vc, hpos]
    rw [hvc]
    have h1 : (d - -1) * (d - -1) = d * d + 2 * d + 1 := by
      have hd1 : d - -1 = d + 1 := by omega
      rw [hd1, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    omega

theorem stepSpring_instant0x_exact (s : SpringQ16) :
    (stepSpring .instant0x s).pos = clampInt (-maxPosQ16) maxPosQ16 s.target ∧
      (stepSpring .instant0x s).vel = 0 := by
  exact ⟨rfl, rfl⟩

theorem stepSpring_instant0x_settled (s : SpringQ16) :
    isSpringSettled (stepSpring .instant0x s) = true := by
  simp [stepSpring, isSpringSettled]

theorem stepSpring_target_bounded (speed : AnimSpeedScale) (s : SpringQ16) :
    absInt (stepSpring speed s).target ≤ maxPosQ16 := by
  have hb : absInt (clampInt (-maxPosQ16) maxPosQ16 s.target) ≤ maxPosQ16 :=
    clampInt_abs_le maxPosQ16 s.target (by decide)
  cases speed <;> unfold stepSpring <;> dsimp only
  · exact hb
  · split
    · exact hb
    · split
      · exact hb
      · split
        · exact hb
        · exact hb
  · split
    · exact hb
    · split
      · exact hb
      · split
        · exact hb
        · exact hb

theorem stepSpring_settleEps_nonneg (speed : AnimSpeedScale) (s : SpringQ16) :
    0 ≤ (stepSpring speed s).settleEps := by
  have he : 0 ≤ clampEps s.settleEps := clampEps_nonneg s.settleEps
  cases speed <;> unfold stepSpring <;> dsimp only
  · exact he
  · split
    · exact he
    · split
      · exact he
      · split
        · exact he
        · exact he
  · split
    · exact he
    · split
      · exact he
      · split
        · exact he
        · exact he

theorem regrabSpring_pos_c0 (s : SpringQ16) (newTarget newVel : Int) :
    (regrabSpring s newTarget newVel).pos = s.pos := by
  rfl

theorem regrabSpring_vel_bounded (s : SpringQ16) (newTarget newVel : Int) :
    absInt (regrabSpring s newTarget newVel).vel ≤ maxVelQ16 := by
  exact clampInt_abs_le maxVelQ16 newVel (by decide)

theorem regrabSpring_target_bounded (s : SpringQ16) (newTarget newVel : Int) :
    absInt (regrabSpring s newTarget newVel).target ≤ maxPosQ16 := by
  exact clampInt_abs_le maxPosQ16 newTarget (by decide)

theorem regrabSpring_settleEps_nonneg (s : SpringQ16) (newTarget newVel : Int) :
    0 ≤ (regrabSpring s newTarget newVel).settleEps := by
  unfold regrabSpring
  dsimp only
  split <;> omega

theorem stepSpring_vel_bounded (speed : AnimSpeedScale) (s : SpringQ16)
    (hv : absInt s.vel ≤ maxVelQ16) :
    absInt (stepSpring speed s).vel ≤ maxVelQ16 := by
  cases speed <;> unfold stepSpring <;> dsimp only
  · simp [absInt, maxVelQ16]
  · split
    · exact hv
    · split
      · simp [absInt, maxVelQ16]
      · split
        · simp [absInt, maxVelQ16]
        · exact clampInt_abs_le maxVelQ16 _ (by decide)
  · split
    · exact hv
    · split
      · simp [absInt, maxVelQ16]
      · split
        · simp [absInt, maxVelQ16]
        · exact clampInt_abs_le maxVelQ16 _ (by decide)

theorem stepSpring_pos_bounded (speed : AnimSpeedScale) (s : SpringQ16)
    (hp : absInt s.pos ≤ maxPosQ16) :
    absInt (stepSpring speed s).pos ≤ maxPosQ16 := by
  have ht : absInt (clampInt (-maxPosQ16) maxPosQ16 s.target) ≤ maxPosQ16 :=
    clampInt_abs_le maxPosQ16 s.target (by decide)
  cases speed <;> unfold stepSpring <;> dsimp only
  · exact ht
  · split
    · exact hp
    · split
      · exact ht
      · split
        · exact ht
        · exact clampInt_abs_le maxPosQ16 _ (by decide)
  · split
    · exact hp
    · split
      · exact ht
      · split
        · exact ht
        · exact clampInt_abs_le maxPosQ16 _ (by decide)

theorem springEnergy_nonneg (s : SpringQ16) : 0 ≤ springEnergy s := by
  unfold springEnergy
  exact Int.add_nonneg (int_mul_self_nonneg _) (int_mul_self_nonneg _)

theorem stepSpring_energy_nonincreasing (speed : AnimSpeedScale) (s : SpringQ16)
    (ht : absInt s.target ≤ maxPosQ16) :
    springEnergy (stepSpring speed s) ≤ springEnergy s := by
  have ht_eq : clampInt (-maxPosQ16) maxPosQ16 s.target = s.target := by
    have hm := (absInt_le_iff s.target maxPosQ16).mp ht
    exact clampInt_eq_self (-maxPosQ16) maxPosQ16 s.target hm.1 hm.2
  have he_nn : 0 ≤ springEnergy s := springEnergy_nonneg s
  cases speed
  · simp only [stepSpring, ht_eq, springEnergy]
    have hz : (s.target - s.target) * (s.target - s.target) + 0 * 0 = 0 := by omega
    rw [hz]
    exact he_nn
  · unfold stepSpring
    dsimp only
    rw [ht_eq]
    split
    · exact Int.le_refl _
    · split
      · simp only [springEnergy]
        have hz : (s.target - s.target) * (s.target - s.target) + 0 * 0 = 0 := by omega
        rw [hz]; exact he_nn
      · split
        · simp only [springEnergy]
          have hz : (s.target - s.target) * (s.target - s.target) + 0 * 0 = 0 := by omega
          rw [hz]; exact he_nn
        · simp only [springEnergy, rawSpringVel]
          let d := s.target - s.pos
          by_cases hnudge : ((s.target - s.pos).tdiv 2 == 0 && s.vel == 0 && s.pos != s.target) = true
          · simp only [hnudge, ite_true]
            have hne : s.pos ≠ s.target := by
              simp [Bool.and_eq_true] at hnudge; exact hnudge.2
            have hv0 : s.vel = 0 := by
              simp [Bool.and_eq_true] at hnudge; exact hnudge.1.2
            have hdge : absInt d ≥ 1 := by
              rw [absInt_eq_ite]; split <;> omega
            let vc : Int := if s.pos < s.target then 1 else -1
            have hvc_eq : clampInt (-maxVelQ16) maxVelQ16 vc = vc := by
              unfold vc; split <;> decide
            change (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + clampInt (-maxVelQ16) maxVelQ16 vc)) *
                (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + clampInt (-maxVelQ16) maxVelQ16 vc)) +
                clampInt (-maxVelQ16) maxVelQ16 vc * clampInt (-maxVelQ16) maxVelQ16 vc ≤
              d * d + s.vel * s.vel
            rw [hvc_eq]
            have hdist := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
            have hsub : s.target - (s.pos + vc) = d - vc := by omega
            rw [hsub] at hdist
            have hsq := sq_le_of_abs_le _ _ hdist
            have hvc_d : vc = if 0 < d then (1 : Int) else -1 := by
              unfold vc; split <;> split <;> omega
            have hdrop := energy_drop_unit_nudge d hdge
            rw [← hvc_d] at hdrop
            rw [hv0]
            omega
          · simp only [hnudge]
            let vc := clampInt (-maxVelQ16) maxVelQ16 (Int.tdiv d 2)
            have hdist : absInt (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) ≤
                absInt (s.target - (s.pos + vc)) := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
            have hsub : s.target - (s.pos + vc) = d - vc := by omega
            rw [hsub] at hdist
            have hsq := sq_le_of_abs_le _ _ hdist
            have hb := clampInt_tdiv_bound maxVelQ16 d 2 (by decide) (by decide)
            have hdrop := energy_drop_snappy d s.vel vc hb
            change (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) *
                (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) + vc * vc ≤
              d * d + s.vel * s.vel
            omega
  · unfold stepSpring
    dsimp only
    rw [ht_eq]
    split
    · exact Int.le_refl _
    · split
      · simp only [springEnergy]
        have hz : (s.target - s.target) * (s.target - s.target) + 0 * 0 = 0 := by omega
        rw [hz]; exact he_nn
      · split
        · simp only [springEnergy]
          have hz : (s.target - s.target) * (s.target - s.target) + 0 * 0 = 0 := by omega
          rw [hz]; exact he_nn
        · simp only [springEnergy, rawSpringVel]
          let d := s.target - s.pos
          by_cases hnudge : ((s.target - s.pos + s.vel).tdiv 4 == 0 && s.vel == 0 && s.pos != s.target) = true
          · simp only [hnudge, ite_true]
            have hne : s.pos ≠ s.target := by
              simp [Bool.and_eq_true] at hnudge; exact hnudge.2
            have hv0 : s.vel = 0 := by
              simp [Bool.and_eq_true] at hnudge; exact hnudge.1.2
            have hdge : absInt d ≥ 1 := by
              rw [absInt_eq_ite]; split <;> omega
            let vc : Int := if s.pos < s.target then 1 else -1
            have hvc_eq : clampInt (-maxVelQ16) maxVelQ16 vc = vc := by
              unfold vc; split <;> decide
            change (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + clampInt (-maxVelQ16) maxVelQ16 vc)) *
                (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + clampInt (-maxVelQ16) maxVelQ16 vc)) +
                clampInt (-maxVelQ16) maxVelQ16 vc * clampInt (-maxVelQ16) maxVelQ16 vc ≤
              d * d + s.vel * s.vel
            rw [hvc_eq]
            have hdist := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
            have hsub : s.target - (s.pos + vc) = d - vc := by omega
            rw [hsub] at hdist
            have hsq := sq_le_of_abs_le _ _ hdist
            have hvc_d : vc = if 0 < d then (1 : Int) else -1 := by
              unfold vc; split <;> split <;> omega
            have hdrop := energy_drop_unit_nudge d hdge
            rw [← hvc_d] at hdrop
            rw [hv0]
            omega
          · simp only [hnudge]
            let vc := clampInt (-maxVelQ16) maxVelQ16 (Int.tdiv (d + s.vel) 4)
            have hdist : absInt (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) ≤
                absInt (s.target - (s.pos + vc)) := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
            have hsub : s.target - (s.pos + vc) = d - vc := by omega
            rw [hsub] at hdist
            have hsq := sq_le_of_abs_le _ _ hdist
            have hb := clampInt_tdiv_bound maxVelQ16 (d + s.vel) 4 (by decide) (by decide)
            have hdrop := energy_drop_standard d s.vel vc hb
            change (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) *
                (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) + vc * vc ≤
              d * d + s.vel * s.vel
            omega

theorem stepSpring_snappy_no_overshoot (s : SpringQ16)
    (ht : absInt s.target ≤ maxPosQ16) :
    absInt ((stepSpring .snappy05x s).target - (stepSpring .snappy05x s).pos) ≤
      absInt (s.target - s.pos) := by
  have ht_eq : clampInt (-maxPosQ16) maxPosQ16 s.target = s.target := by
    have hm := (absInt_le_iff s.target maxPosQ16).mp ht
    exact clampInt_eq_self (-maxPosQ16) maxPosQ16 s.target hm.1 hm.2
  unfold stepSpring
  dsimp only
  rw [ht_eq]
  split
  · exact Int.le_refl _
  · split
    · simp [absInt]
    · split
      · simp [absInt]
      · simp only [rawSpringVel]
        let d := s.target - s.pos
        by_cases hnudge : ((s.target - s.pos).tdiv 2 == 0 && s.vel == 0 && s.pos != s.target) = true
        · simp only [hnudge, ite_true]
          have hne : s.pos ≠ s.target := by
            simp [Bool.and_eq_true] at hnudge; exact hnudge.2
          let vc : Int := if s.pos < s.target then 1 else -1
          have hvc_eq : clampInt (-maxVelQ16) maxVelQ16 vc = vc := by
            unfold vc; split <;> decide
          change absInt (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + clampInt (-maxVelQ16) maxVelQ16 vc)) ≤ absInt d
          rw [hvc_eq]
          have hdist := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
          have hsub : s.target - (s.pos + vc) = d - vc := by omega
          rw [hsub] at hdist
          have hcont : absInt (d - vc) ≤ absInt d := by
            unfold vc
            rw [absInt_eq_ite, absInt_eq_ite]
            split <;> split <;> split <;> omega
          exact Int.le_trans hdist hcont
        · simp only [hnudge]
          let vc := clampInt (-maxVelQ16) maxVelQ16 (Int.tdiv d 2)
          have hdist := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
          have hsub : s.target - (s.pos + vc) = d - vc := by omega
          rw [hsub] at hdist
          have hb := clampInt_tdiv_bound maxVelQ16 d 2 (by decide) (by decide)
          have hcont : absInt (d - vc) ≤ absInt d := by
            rw [absInt_eq_ite, absInt_eq_ite]
            cases hb with
            | inl hp => split <;> split <;> omega
            | inr hn => split <;> split <;> omega
          change absInt (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) ≤ absInt d
          exact Int.le_trans hdist hcont

theorem stepSpring_zero_vel_contraction (speed : AnimSpeedScale) (s : SpringQ16)
    (hv : s.vel = 0) (ht : absInt s.target ≤ maxPosQ16) :
    absInt ((stepSpring speed s).target - (stepSpring speed s).pos) ≤
      absInt (s.target - s.pos) := by
  have ht_eq : clampInt (-maxPosQ16) maxPosQ16 s.target = s.target := by
    have hm := (absInt_le_iff s.target maxPosQ16).mp ht
    exact clampInt_eq_self (-maxPosQ16) maxPosQ16 s.target hm.1 hm.2
  cases speed
  · simp [stepSpring, ht_eq, absInt]
  · exact stepSpring_snappy_no_overshoot s ht
  · unfold stepSpring
    dsimp only
    rw [ht_eq]
    split
    · exact Int.le_refl _
    · split
      · simp [absInt]
      · split
        · simp [absInt]
        · simp only [rawSpringVel]
          let d := s.target - s.pos
          by_cases hnudge : ((s.target - s.pos + s.vel).tdiv 4 == 0 && s.vel == 0 && s.pos != s.target) = true
          · simp only [hnudge, ite_true]
            have hne : s.pos ≠ s.target := by
              simp [Bool.and_eq_true] at hnudge; exact hnudge.2
            let vc : Int := if s.pos < s.target then 1 else -1
            have hvc_eq : clampInt (-maxVelQ16) maxVelQ16 vc = vc := by
              unfold vc; split <;> decide
            change absInt (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + clampInt (-maxVelQ16) maxVelQ16 vc)) ≤ absInt d
            rw [hvc_eq]
            have hdist := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
            have hsub : s.target - (s.pos + vc) = d - vc := by omega
            rw [hsub] at hdist
            have hcont : absInt (d - vc) ≤ absInt d := by
              unfold vc
              rw [absInt_eq_ite, absInt_eq_ite]
              split <;> split <;> split <;> omega
            exact Int.le_trans hdist hcont
          · simp only [hnudge]
            let vc := clampInt (-maxVelQ16) maxVelQ16 (Int.tdiv (d + s.vel) 4)
            have hdist := clampInt_dist_le maxPosQ16 s.target (s.pos + vc) ht
            have hsub : s.target - (s.pos + vc) = d - vc := by omega
            rw [hsub] at hdist
            have hb := clampInt_tdiv_bound maxVelQ16 (d + s.vel) 4 (by decide) (by decide)
            have hvc : vc = clampInt (-maxVelQ16) maxVelQ16 (Int.tdiv (d + s.vel) 4) := rfl
            have hcont : absInt (d - vc) ≤ absInt d := by
              rw [absInt_eq_ite, absInt_eq_ite]
              rw [hv, Int.add_zero] at hb hvc
              rw [← hvc] at hb
              cases hb with
              | inl hp => split <;> split <;> omega
              | inr hn => split <;> split <;> omega
            change absInt (s.target - clampInt (-maxPosQ16) maxPosQ16 (s.pos + vc)) ≤ absInt d
            exact Int.le_trans hdist hcont

theorem stepSpring_no_deadzone_zero_vel (speed : AnimSpeedScale) (s : SpringQ16)
    (hp : absInt s.pos ≤ maxPosQ16) (ht : absInt s.target ≤ maxPosQ16)
    (hv : s.vel = 0) (hun : isSpringSettled s = false) :
    stepSpring speed s ≠ s := by
  have ht_eq : clampInt (-maxPosQ16) maxPosQ16 s.target = s.target := by
    have hm := (absInt_le_iff s.target maxPosQ16).mp ht
    exact clampInt_eq_self (-maxPosQ16) maxPosQ16 s.target hm.1 hm.2
  have hne : s.pos ≠ s.target := by
    intro heq
    have : isSpringSettled s = true := by simp [isSpringSettled, heq, hv]
    rw [hun] at this
    cases this
  intro heq_s
  have hpos_eq : (stepSpring speed s).pos = s.pos := congrArg SpringQ16.pos heq_s
  have hp_b := (absInt_le_iff s.pos maxPosQ16).mp hp
  have ht_b := (absInt_le_iff s.target maxPosQ16).mp ht
  have hstep_ne : ∀ (v : Int), v ≠ 0 →
      (0 < v → s.pos < s.target) → (v < 0 → s.target < s.pos) →
      clampInt (-maxPosQ16) maxPosQ16 (s.pos + clampInt (-maxVelQ16) maxVelQ16 v) ≠ s.pos := by
    intro v hvne hpos hneg
    by_cases hgt : 0 < v
    · have h1 : 0 < clampInt (-maxVelQ16) maxVelQ16 v := by
        unfold clampInt maxVelQ16; split <;> (try split) <;> omega
      have h2 := hpos hgt
      have hp2 := hp_b.2; have ht2 := ht_b.2
      generalize hcv : clampInt (-maxVelQ16) maxVelQ16 v = cv at h1 ⊢
      unfold clampInt; split <;> (try split) <;> omega
    · have hlt : v < 0 := by omega
      have h1 : clampInt (-maxVelQ16) maxVelQ16 v < 0 := by
        unfold clampInt maxVelQ16; split <;> (try split) <;> omega
      have h2 := hneg hlt
      have hp1 := hp_b.1; have ht1 := ht_b.1
      generalize hcv : clampInt (-maxVelQ16) maxVelQ16 v = cv at h1 ⊢
      unfold clampInt; split <;> (try split) <;> omega
  cases speed
  · simp [stepSpring, ht_eq] at hpos_eq
    exact hne hpos_eq.symm
  · unfold stepSpring at hpos_eq
    dsimp only at hpos_eq
    rw [ht_eq] at hpos_eq
    split at hpos_eq
    · rename_i hs
      have hset : isSpringSettled s = true := by simpa [isSpringSettled] using hs
      rw [hun] at hset; cases hset
    · split at hpos_eq
      · exact hne hpos_eq.symm
      · split at hpos_eq
        · exact hne hpos_eq.symm
        · simp only [rawSpringVel] at hpos_eq
          by_cases hnudge : ((s.target - s.pos).tdiv 2 == 0 && s.vel == 0 && s.pos != s.target) = true
          · simp only [hnudge, ite_true] at hpos_eq
            exact hstep_ne (if s.pos < s.target then 1 else -1) (by split <;> omega) (by split <;> omega) (by split <;> omega) hpos_eq
          · simp only [hnudge] at hpos_eq
            have hraw_ne : Int.tdiv (s.target - s.pos) 2 ≠ 0 := by
              intro hz
              exact hnudge (by simp [hz, hv, hne])
            have hpos_d : 0 < Int.tdiv (s.target - s.pos) 2 → s.pos < s.target := by
              intro h; by_cases hlt : s.pos < s.target
              · exact hlt
              · have hnp : s.target - s.pos ≤ 0 := by omega
                have := int_tdiv_monotone_pos (s.target - s.pos) 0 2 hnp (by decide)
                have hz : Int.tdiv 0 2 = 0 := rfl
                omega
            have hneg_d : Int.tdiv (s.target - s.pos) 2 < 0 → s.target < s.pos := by
              intro h; by_cases hlt : s.target < s.pos
              · exact hlt
              · have hnn : 0 ≤ s.target - s.pos := by omega
                have := int_tdiv_monotone_pos 0 (s.target - s.pos) 2 hnn (by decide)
                have hz : Int.tdiv 0 2 = 0 := rfl
                omega
            exact hstep_ne _ hraw_ne hpos_d hneg_d hpos_eq
  · unfold stepSpring at hpos_eq
    dsimp only at hpos_eq
    rw [ht_eq] at hpos_eq
    split at hpos_eq
    · rename_i hs
      have hset : isSpringSettled s = true := by simpa [isSpringSettled] using hs
      rw [hun] at hset; cases hset
    · split at hpos_eq
      · exact hne hpos_eq.symm
      · split at hpos_eq
        · exact hne hpos_eq.symm
        · simp only [rawSpringVel] at hpos_eq
          by_cases hnudge : ((s.target - s.pos + s.vel).tdiv 4 == 0 && s.vel == 0 && s.pos != s.target) = true
          · simp only [hnudge, ite_true] at hpos_eq
            exact hstep_ne (if s.pos < s.target then 1 else -1) (by split <;> omega) (by split <;> omega) (by split <;> omega) hpos_eq
          · simp only [hnudge] at hpos_eq
            have hraw_ne : Int.tdiv (s.target - s.pos + s.vel) 4 ≠ 0 := by
              intro hz
              apply hnudge
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
              exact ⟨⟨hz, hv⟩, hne⟩
            have hpos_d : 0 < Int.tdiv (s.target - s.pos + s.vel) 4 → s.pos < s.target := by
              intro h; rw [hv, Int.add_zero] at h; by_cases hlt : s.pos < s.target
              · exact hlt
              · have hnp : s.target - s.pos ≤ 0 := by omega
                have := int_tdiv_monotone_pos (s.target - s.pos) 0 4 hnp (by decide)
                have hz : Int.tdiv 0 4 = 0 := rfl
                omega
            have hneg_d : Int.tdiv (s.target - s.pos + s.vel) 4 < 0 → s.target < s.pos := by
              intro h; rw [hv, Int.add_zero] at h; by_cases hlt : s.target < s.pos
              · exact hlt
              · have hnn : 0 ≤ s.target - s.pos := by omega
                have := int_tdiv_monotone_pos 0 (s.target - s.pos) 4 hnn (by decide)
                have hz : Int.tdiv 0 4 = 0 := rfl
                omega
            exact hstep_ne _ hraw_ne hpos_d hneg_d hpos_eq

theorem stepSpring_watchdog_settles (speed : AnimSpeedScale) (s : SpringQ16) :
    isSpringSettled (stepSpringWithWatchdog speed springMaxSteps s).1 = true := by
  simp [stepSpringWithWatchdog, isSpringSettled]

theorem stepSpring_settled_fixed (speed : AnimSpeedScale) (s : SpringQ16)
    (ht : absInt s.target ≤ maxPosQ16) (he : 0 ≤ s.settleEps)
    (hs : isSpringSettled s = true) :
    stepSpring speed s = s := by
  have ht_eq : clampInt (-maxPosQ16) maxPosQ16 s.target = s.target := by
    have hm := (absInt_le_iff s.target maxPosQ16).mp ht
    exact clampInt_eq_self (-maxPosQ16) maxPosQ16 s.target hm.1 hm.2
  have he_eq : clampEps s.settleEps = s.settleEps := clampEps_eq_self s.settleEps he
  have hp : s.pos = s.target := by
    have h1 : (s.pos == s.target && s.vel == 0) = true := hs
    simp [Bool.and_eq_true] at h1
    exact h1.1
  have hv : s.vel = 0 := by
    have h1 : (s.pos == s.target && s.vel == 0) = true := hs
    simp [Bool.and_eq_true] at h1
    exact h1.2
  cases speed
  · cases s
    dsimp at hp hv ht_eq he_eq
    simp [stepSpring, ht_eq, he_eq, hp, hv]
  · simp [stepSpring, ht_eq, he_eq, hs]
  · simp [stepSpring, ht_eq, he_eq, hs]

theorem stepSpring_withinEps_snaps (speed : AnimSpeedScale) (s : SpringQ16)
    (ht : absInt s.target ≤ maxPosQ16) (hw : isWithinSettleEps s = true) :
    isSpringSettled (stepSpring speed s) = true := by
  have ht_eq : clampInt (-maxPosQ16) maxPosQ16 s.target = s.target := by
    have hm := (absInt_le_iff s.target maxPosQ16).mp ht
    exact clampInt_eq_self (-maxPosQ16) maxPosQ16 s.target hm.1 hm.2
  have he_nn : 0 ≤ s.settleEps := by
    unfold isWithinSettleEps at hw
    simp at hw
    exact hw.1
  have he_eq : clampEps s.settleEps = s.settleEps := clampEps_eq_self s.settleEps he_nn
  cases speed
  · simp [stepSpring, isSpringSettled]
  · unfold stepSpring; dsimp only; rw [ht_eq, he_eq]
    split
    · assumption
    · simp [isSpringSettled]
  · unfold stepSpring; dsimp only; rw [ht_eq, he_eq]
    split
    · assumption
    · simp [isSpringSettled]

theorem stepSpring_withinEps_stays (speed : AnimSpeedScale) (s : SpringQ16)
    (ht : absInt s.target ≤ maxPosQ16) (hw : isWithinSettleEps s = true) :
    isWithinSettleEps (stepSpring speed s) = true := by
  have ht_eq : clampInt (-maxPosQ16) maxPosQ16 s.target = s.target := by
    have hm := (absInt_le_iff s.target maxPosQ16).mp ht
    exact clampInt_eq_self (-maxPosQ16) maxPosQ16 s.target hm.1 hm.2
  have heps : 0 ≤ s.settleEps := by
    unfold isWithinSettleEps at hw
    simp at hw
    exact hw.1
  have he_eq : clampEps s.settleEps = s.settleEps := clampEps_eq_self s.settleEps heps
  cases speed
  · simp [stepSpring, ht_eq, he_eq, isWithinSettleEps, absInt, heps]
  · unfold stepSpring; dsimp only; rw [ht_eq, he_eq]
    split
    · exact hw
    · simp [isWithinSettleEps, absInt, heps]
  · unfold stepSpring; dsimp only; rw [ht_eq, he_eq]
    split
    · exact hw
    · simp [isWithinSettleEps, absInt, heps]

theorem stepSpringEulerQ16_bounds (preset : SpringPreset) (dtQ16 : Int) (s : SpringQ16) :
    absInt (stepSpringEulerQ16 preset dtQ16 s).pos ≤ maxPosQ16 ∧
      absInt (stepSpringEulerQ16 preset dtQ16 s).vel ≤ maxVelQ16 ∧
      absInt (stepSpringEulerQ16 preset dtQ16 s).target ≤ maxPosQ16 := by
  have hp := clampInt_abs_le maxPosQ16 s.pos (by decide)
  have hv := clampInt_abs_le maxVelQ16 s.vel (by decide)
  have ht := clampInt_abs_le maxPosQ16 s.target (by decide)
  unfold stepSpringEulerQ16
  dsimp only
  split
  · exact ⟨hp, hv, ht⟩
  · split
    · exact ⟨ht, by simp [absInt, maxVelQ16], ht⟩
    · exact ⟨clampInt_abs_le maxPosQ16 _ (by decide), clampInt_abs_le maxVelQ16 _ (by decide), ht⟩

theorem projectThrow_bounded (pos vel : Int) :
    absInt (projectThrow pos vel) ≤ maxPosQ16 := by
  exact clampInt_abs_le maxPosQ16 _ (by decide)

theorem projectThrow_zero_vel (pos : Int) (hp : absInt pos ≤ maxPosQ16) :
    projectThrow pos 0 = pos := by
  unfold projectThrow
  dsimp only
  have hm := (absInt_le_iff pos maxPosQ16).mp hp
  have hv : clampInt (-maxVelQ16) maxVelQ16 0 = 0 := by decide
  rw [hv]
  have hz : Int.tdiv (0 * 3) 8 = 0 := rfl
  rw [hz, Int.add_zero]
  exact clampInt_eq_self (-maxPosQ16) maxPosQ16 pos hm.1 hm.2

theorem projectThrow_odd_zero (vel : Int) :
    projectThrow 0 (-vel) = -projectThrow 0 vel := by
  unfold projectThrow
  dsimp only
  have hc1 := clampInt_odd maxVelQ16 vel (by decide)
  rw [hc1, Int.zero_add, Int.zero_add, Int.neg_mul, int_tdiv_neg]
  exact clampInt_odd maxPosQ16 (Int.tdiv (clampInt (-maxVelQ16) maxVelQ16 vel * 3) 8) (by decide)

theorem projectThrow_monotone_vel (pos v1 v2 : Int) (h : v1 ≤ v2) :
    projectThrow pos v1 ≤ projectThrow pos v2 := by
  unfold projectThrow
  dsimp only
  have h1 := clampInt_monotone (-maxVelQ16) maxVelQ16 v1 v2 (by decide) h
  have h2 : clampInt (-maxVelQ16) maxVelQ16 v1 * 3 ≤ clampInt (-maxVelQ16) maxVelQ16 v2 * 3 := by
    omega
  have h3 := int_tdiv_monotone_pos _ _ 8 h2 (by decide)
  exact clampInt_monotone (-maxPosQ16) maxPosQ16 _ _ (by decide) (by omega)

theorem projectThrow_monotone_pos (p1 p2 vel : Int) (h : p1 ≤ p2) :
    projectThrow p1 vel ≤ projectThrow p2 vel := by
  unfold projectThrow
  dsimp only
  exact clampInt_monotone (-maxPosQ16) maxPosQ16 _ _ (by decide) (by omega)

theorem projectThrowQ16_bounded (rate : DecelRate) (pos vel : Int) :
    absInt (projectThrowQ16 rate pos vel) ≤ maxPosQ16 := by
  exact clampInt_abs_le maxPosQ16 _ (by decide)

theorem projectThrowQ16_odd_zero (rate : DecelRate) (vel : Int) :
    projectThrowQ16 rate 0 (-vel) = -projectThrowQ16 rate 0 vel := by
  unfold projectThrowQ16
  dsimp only
  have hc1 := clampInt_odd maxVelQ16 vel (by decide)
  rw [hc1, Int.zero_add, Int.zero_add, Int.neg_mul, int_tdiv_neg]
  exact clampInt_odd maxPosQ16 _ (by decide)

theorem projectThrowQ16_monotone_vel (rate : DecelRate) (pos v1 v2 : Int) (h : v1 ≤ v2) :
    projectThrowQ16 rate pos v1 ≤ projectThrowQ16 rate pos v2 := by
  unfold projectThrowQ16
  dsimp only
  have h1 := clampInt_monotone (-maxVelQ16) maxVelQ16 v1 v2 (by decide) h
  have hr : 0 ≤ rate.factorQ16 := by cases rate <;> decide
  have h2 : clampInt (-maxVelQ16) maxVelQ16 v1 * rate.factorQ16 ≤
      clampInt (-maxVelQ16) maxVelQ16 v2 * rate.factorQ16 :=
    Int.mul_le_mul_of_nonneg_right h1 hr
  have h3 := int_tdiv_monotone_pos _ _ oneQ16 h2 (by decide)
  exact clampInt_monotone (-maxPosQ16) maxPosQ16 _ _ (by decide) (by omega)

theorem witness_fast_flick_crosses_home_threshold :
    let pos := 140 * oneQ16
    let threshold := 200 * oneQ16
    let fastVel := 176 * oneQ16
    let slowVel := 48 * oneQ16
    absInt fastVel ≤ maxVelQ16 ∧
      absInt slowVel ≤ maxVelQ16 ∧
      projectThrow pos fastVel ≥ threshold ∧
      projectThrow pos slowVel < threshold := by
  decide

theorem witness_spring_deadzone_eliminated :
    let s1 : SpringQ16 := { pos := 0, vel := 0, target := 3, settleEps := 2 }
    let s2 : SpringQ16 := { pos := 0, vel := 0, target := 1, settleEps := 0 }
    stepSpring .standard10x s1 ≠ s1 ∧
      isSpringSettled (stepSpring .snappy05x s2) = true := by
  decide

inductive GestureClass where
  | idle
  | trackingPreSlop
  | committedEdgeBackLeft
  | committedEdgeBackRight
  | committedHomeMorph
  | committedHomeScrub
  | committedScroll
  | committedHorizontalDrag
  deriving DecidableEq

structure ExclusionRect where
  topPx : Nat
  heightPx : Nat
  deriving DecidableEq

def clampExclusionRect (r : ExclusionRect) : ExclusionRect :=
  { topPx := r.topPx, heightPx := min r.heightPx maxExclusionHeightDp }

theorem clampExclusionRect_bounded (r : ExclusionRect) :
    (clampExclusionRect r).heightPx ≤ maxExclusionHeightDp := by
  exact Nat.min_le_right r.heightPx maxExclusionHeightDp

structure ArbiterState where
  cls : GestureClass
  childTouchCancelled : Bool
  pointerActive : Bool
  activePointerId : Option Nat
  activeMask : Nat
  clientObservedMask : Nat
  startX : Int
  startY : Int
  curX : Int
  curY : Int
  screenW : Int
  screenH : Int
  edgeGutterPx : Int
  homeBarPx : Int
  slopPx : Int
  deriving DecidableEq

def isCommittedGesture : GestureClass → Bool
  | .committedEdgeBackLeft => true
  | .committedEdgeBackRight => true
  | .committedHomeMorph => true
  | .committedHomeScrub => true
  | .committedScroll => true
  | .committedHorizontalDrag => true
  | .idle => false
  | .trackingPreSlop => false

def isSystemExclusiveGesture : GestureClass → Bool
  | .committedEdgeBackLeft => true
  | .committedEdgeBackRight => true
  | .committedHomeMorph => true
  | .committedHomeScrub => true
  | .idle => false
  | .trackingPreSlop => false
  | .committedScroll => false
  | .committedHorizontalDrag => false

def childCanReceiveTap (s : ArbiterState) : Bool :=
  s.pointerActive && !s.childTouchCancelled &&
    (s.cls == .idle || s.cls == .trackingPreSlop)

def arbiterInvariant (s : ArbiterState) : Prop :=
  (s.cls ≠ .idle ↔ s.pointerActive = true) ∧
  (isSystemExclusiveGesture s.cls = true → s.childTouchCancelled = true) ∧
  (s.pointerActive = true → s.activePointerId.isSome = true)

def classifyFromSlop (s : ArbiterState) (x y : Int) : GestureClass :=
  let dx := x - s.startX
  let dy := y - s.startY
  let adx := absInt dx
  let ady := absInt dy
  if adx < s.slopPx && ady < s.slopPx then
    .trackingPreSlop
  else if 0 ≤ s.startX && s.startX ≤ s.edgeGutterPx && dx > 0 && adx ≥ s.slopPx && 2 * ady ≤ adx then
    .committedEdgeBackLeft
  else if s.startX ≥ s.screenW - s.edgeGutterPx && s.startX ≤ s.screenW && dx < 0 && adx ≥ s.slopPx && 2 * ady ≤ adx then
    .committedEdgeBackRight
  else if s.startY ≥ s.screenH - s.homeBarPx && ady ≥ s.slopPx && ady ≥ adx && dy < 0 then
    .committedHomeMorph
  else if s.startY ≥ s.screenH - s.homeBarPx && adx ≥ s.slopPx && adx > ady then
    .committedHomeScrub
  else if ady ≥ s.slopPx && ady > adx then
    .committedScroll
  else
    .committedHorizontalDrag

def pointerBit (pointerId : Nat) : Nat :=
  1 <<< (pointerId % 32)

def onTouchDown (s : ArbiterState) (x y : Int) (pointerId : Nat := 0) : ArbiterState :=
  let bit := pointerBit pointerId
  if s.pointerActive then
    { s with activeMask := s.activeMask ||| bit }
  else
    { s with
      cls := .trackingPreSlop
      childTouchCancelled := false
      pointerActive := true
      activePointerId := some pointerId
      activeMask := bit
      clientObservedMask := bit
      startX := x
      startY := y
      curX := x
      curY := y }

def onTouchMove (s : ArbiterState) (x y : Int) : ArbiterState :=
  if !s.pointerActive then
    { s with cls := .idle, activePointerId := none, activeMask := 0 }
  else
    match s.cls with
    | .idle =>
      { s with pointerActive := false, activePointerId := none, activeMask := 0 }
    | .trackingPreSlop =>
      let nextCls := classifyFromSlop s x y
      let cancelChild := isSystemExclusiveGesture nextCls
      { s with
        cls := nextCls
        childTouchCancelled := s.childTouchCancelled || cancelChild
        clientObservedMask := if cancelChild then 0 else s.clientObservedMask
        curX := x
        curY := y }
    | _ =>
      let healCancel := s.childTouchCancelled || isSystemExclusiveGesture s.cls
      { s with childTouchCancelled := healCancel, curX := x, curY := y }

def onTouchUp (s : ArbiterState) : ArbiterState :=
  { s with
    cls := .idle
    childTouchCancelled := false
    pointerActive := false
    activePointerId := none
    activeMask := 0
    clientObservedMask := 0 }

def onTouchCancel (s : ArbiterState) : ArbiterState :=
  { s with
    cls := .idle
    childTouchCancelled := true
    pointerActive := false
    activePointerId := none
    activeMask := 0
    clientObservedMask := 0 }

theorem gesture_classes_disjoint_left_right :
    GestureClass.committedEdgeBackLeft ≠ GestureClass.committedEdgeBackRight := by
  decide

theorem gesture_classes_disjoint_edge_home :
    GestureClass.committedEdgeBackLeft ≠ GestureClass.committedHomeMorph ∧
      GestureClass.committedEdgeBackRight ≠ GestureClass.committedHomeMorph ∧
      GestureClass.committedHomeMorph ≠ GestureClass.committedHomeScrub := by
  decide

theorem gesture_classes_disjoint_home_scroll :
    GestureClass.committedHomeMorph ≠ GestureClass.committedScroll ∧
      GestureClass.committedHomeScrub ≠ GestureClass.committedScroll ∧
      GestureClass.committedScroll ≠ GestureClass.committedHorizontalDrag := by
  decide

theorem arbiterInvariant_onTouchDown (s : ArbiterState) (x y : Int) (pid : Nat)
    (hinv : arbiterInvariant s) :
    arbiterInvariant (onTouchDown s x y pid) := by
  unfold onTouchDown
  cases hpa : s.pointerActive with
  | true =>
    simp only [ite_true]
    exact ⟨⟨fun _ => rfl, fun _ => hinv.1.mpr hpa⟩, hinv.2.1, fun _ => hinv.2.2 hpa⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro _; rfl
      · intro _ h; cases h
    · intro h; simp [isSystemExclusiveGesture] at h
    · intro _; rfl

theorem onTouchDown_ignores_secondary_while_active (s : ArbiterState) (x y : Int) (pid : Nat)
    (hpa : s.pointerActive = true) :
    let s' := onTouchDown s x y pid
    s'.cls = s.cls ∧
      s'.childTouchCancelled = s.childTouchCancelled ∧
      s'.activePointerId = s.activePointerId ∧
      s'.startX = s.startX ∧
      s'.startY = s.startY := by
  simp [onTouchDown, hpa]

theorem arbiterInvariant_onTouchMove (s : ArbiterState) (x y : Int)
    (hptr : s.pointerActive = true → s.activePointerId.isSome = true) :
    arbiterInvariant (onTouchMove s x y) := by
  unfold onTouchMove
  cases hpa : s.pointerActive with
  | false =>
    simp only [Bool.not_false, ite_true]
    refine ⟨⟨fun h => absurd rfl h, fun h => by cases h⟩, ?_, fun h => by cases h⟩
    intro h; simp [isSystemExclusiveGesture] at h
  | true =>
    have hpid : s.activePointerId.isSome = true := hptr hpa
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hc : s.cls with
    | idle =>
      refine ⟨⟨fun h => absurd rfl h, fun h => by cases h⟩, ?_, fun h => by cases h⟩
      intro h; simp [isSystemExclusiveGesture] at h
    | trackingPreSlop =>
      dsimp only [arbiterInvariant]
      refine ⟨⟨fun _ => rfl, fun _ => ?_⟩, ?_, fun _ => hpid⟩
      · unfold classifyFromSlop; dsimp only
        split
        · intro h; cases h
        · split
          · intro h; cases h
          · split
            · intro h; cases h
            · split
              · intro h; cases h
              · split
                · intro h; cases h
                · split <;> (intro h; cases h)
      · intro hs
        simp [hs]
    | committedEdgeBackLeft =>
      exact ⟨⟨fun _ => rfl, fun _ h => by cases h⟩, fun _ => by simp [isSystemExclusiveGesture], fun _ => hpid⟩
    | committedEdgeBackRight =>
      exact ⟨⟨fun _ => rfl, fun _ h => by cases h⟩, fun _ => by simp [isSystemExclusiveGesture], fun _ => hpid⟩
    | committedHomeMorph =>
      exact ⟨⟨fun _ => rfl, fun _ h => by cases h⟩, fun _ => by simp [isSystemExclusiveGesture], fun _ => hpid⟩
    | committedHomeScrub =>
      exact ⟨⟨fun _ => rfl, fun _ h => by cases h⟩, fun _ => by simp [isSystemExclusiveGesture], fun _ => hpid⟩
    | committedScroll =>
      exact ⟨⟨fun _ => rfl, fun _ h => by cases h⟩, fun hs => by simp [isSystemExclusiveGesture] at hs, fun _ => hpid⟩
    | committedHorizontalDrag =>
      exact ⟨⟨fun _ => rfl, fun _ h => by cases h⟩, fun hs => by simp [isSystemExclusiveGesture] at hs, fun _ => hpid⟩

theorem onTouchMove_self_heals_stuck_idle (s : ArbiterState) (x y : Int)
    (hc : s.cls = .idle) :
    (onTouchMove s x y).cls = .idle ∧
      (onTouchMove s x y).pointerActive = false ∧
      (onTouchMove s x y).activePointerId = none := by
  unfold onTouchMove
  cases s.pointerActive <;> simp [hc]

theorem arbiterInvariant_onTouchUp (s : ArbiterState) :
    arbiterInvariant (onTouchUp s) := by
  refine ⟨⟨fun h => absurd rfl h, fun h => by cases h⟩, ?_, fun h => by cases h⟩
  intro h; simp [onTouchUp, isSystemExclusiveGesture] at h

theorem arbiterInvariant_onTouchCancel (s : ArbiterState) :
    arbiterInvariant (onTouchCancel s) := by
  refine ⟨⟨fun h => absurd rfl h, fun h => by cases h⟩, ?_, fun h => by cases h⟩
  intro h; simp [onTouchCancel, isSystemExclusiveGesture] at h

theorem active_gesture_implies_pointerActive (s : ArbiterState)
    (hinv : arbiterInvariant s) (hact : s.cls ≠ .idle) :
    s.pointerActive = true := by
  exact hinv.1.mp hact

theorem pointerActive_implies_active_gesture (s : ArbiterState)
    (hinv : arbiterInvariant s) (hpa : s.pointerActive = true) :
    s.cls ≠ .idle := by
  exact hinv.1.mpr hpa

theorem committed_gesture_locked_on_move (s : ArbiterState) (x y : Int)
    (hpa : s.pointerActive = true)
    (hc : isCommittedGesture s.cls = true) :
    (onTouchMove s x y).cls = s.cls := by
  unfold onTouchMove
  rw [hpa]
  cases hcls : s.cls <;> simp [hcls, isCommittedGesture] at hc ⊢

theorem preslop_claim_cancels_child (s : ArbiterState) (x y : Int)
    (hpa : s.pointerActive = true)
    (hpre : s.cls = .trackingPreSlop)
    (hsys : isSystemExclusiveGesture (onTouchMove s x y).cls = true) :
    (onTouchMove s x y).childTouchCancelled = true ∧
      (onTouchMove s x y).clientObservedMask = 0 := by
  have hdef : onTouchMove s x y =
      { s with
        cls := classifyFromSlop s x y
        childTouchCancelled := s.childTouchCancelled || isSystemExclusiveGesture (classifyFromSlop s x y)
        clientObservedMask := if isSystemExclusiveGesture (classifyFromSlop s x y) then 0 else s.clientObservedMask
        curX := x
        curY := y } := by
    simp [onTouchMove, hpa, hpre]
  rw [hdef] at hsys ⊢
  simp [hsys]

theorem system_gesture_blocks_child_tap (s : ArbiterState)
    (hinv : arbiterInvariant s)
    (hsys : isSystemExclusiveGesture s.cls = true) :
    childCanReceiveTap s = false := by
  have hcancel : s.childTouchCancelled = true := hinv.2.1 hsys
  simp [childCanReceiveTap, hcancel]

theorem committed_gesture_blocks_child_tap (s : ArbiterState)
    (hc : isCommittedGesture s.cls = true) :
    childCanReceiveTap s = false := by
  cases hcls : s.cls <;> simp [hcls, isCommittedGesture] at hc <;>
    simp [childCanReceiveTap, hcls]

theorem sub_slop_stays_tracking (s : ArbiterState) (x y : Int)
    (hdx : absInt (x - s.startX) < s.slopPx)
    (hdy : absInt (y - s.startY) < s.slopPx) :
    classifyFromSlop s x y = .trackingPreSlop := by
  simp [classifyFromSlop, hdx, hdy]

theorem classifyFromSlop_never_preslop_past_slop (s : ArbiterState) (x y : Int)
    (h : absInt (x - s.startX) ≥ s.slopPx ∨ absInt (y - s.startY) ≥ s.slopPx) :
    classifyFromSlop s x y ≠ .trackingPreSlop := by
  unfold classifyFromSlop
  dsimp only
  split
  · rename_i hlt
    simp [Bool.and_eq_true] at hlt
    omega
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · split <;> decide

theorem classify_edge_back_left (s : ArbiterState) (x y : Int)
    (hlo : 0 ≤ s.startX)
    (hzone : s.startX ≤ s.edgeGutterPx)
    (hin : x - s.startX > 0)
    (hslop : absInt (x - s.startX) ≥ s.slopPx)
    (hdom : 2 * absInt (y - s.startY) ≤ absInt (x - s.startX)) :
    classifyFromSlop s x y = .committedEdgeBackLeft := by
  unfold classifyFromSlop
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · omega
  · split
    · rfl
    · omega

theorem classify_edge_back_right (s : ArbiterState) (x y : Int)
    (hzone : s.startX ≥ s.screenW - s.edgeGutterPx)
    (hhi : s.startX ≤ s.screenW)
    (hin : x - s.startX < 0)
    (hslop : absInt (x - s.startX) ≥ s.slopPx)
    (hdom : 2 * absInt (y - s.startY) ≤ absInt (x - s.startX)) :
    classifyFromSlop s x y = .committedEdgeBackRight := by
  unfold classifyFromSlop
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · omega
  · split
    · omega
    · split
      · rfl
      · omega

theorem classify_home_morph (s : ArbiterState) (x y : Int)
    (hzone : s.startY ≥ s.screenH - s.homeBarPx)
    (hup : y - s.startY < 0)
    (hslop : absInt (y - s.startY) ≥ s.slopPx)
    (hdom : absInt (y - s.startY) ≥ absInt (x - s.startX))
    (hnotleft : ¬ (0 ≤ s.startX ∧ s.startX ≤ s.edgeGutterPx ∧ x - s.startX > 0 ∧ 2 * absInt (y - s.startY) ≤ absInt (x - s.startX)))
    (hnotright : ¬ (s.startX ≥ s.screenW - s.edgeGutterPx ∧ s.startX ≤ s.screenW ∧ x - s.startX < 0 ∧ 2 * absInt (y - s.startY) ≤ absInt (x - s.startX))) :
    classifyFromSlop s x y = .committedHomeMorph := by
  unfold classifyFromSlop
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · rfl
        · omega

theorem onTouchUp_resets_idle (s : ArbiterState) :
    (onTouchUp s).cls = .idle ∧
      (onTouchUp s).pointerActive = false ∧
      (onTouchUp s).activePointerId = none ∧
      (onTouchUp s).activeMask = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem onTouchCancel_resets_idle (s : ArbiterState) :
    (onTouchCancel s).cls = .idle ∧
      (onTouchCancel s).pointerActive = false ∧
      (onTouchCancel s).childTouchCancelled = true ∧
      (onTouchCancel s).activePointerId = none ∧
      (onTouchCancel s).activeMask = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def phoneBaseArbiter : ArbiterState :=
  { cls := .idle
    childTouchCancelled := false
    pointerActive := false
    activePointerId := none
    activeMask := 0
    clientObservedMask := 0
    startX := 0
    startY := 0
    curX := 0
    curY := 0
    screenW := 390
    screenH := 844
    edgeGutterPx := 24
    homeBarPx := 32
    slopPx := 8 }

theorem witness_phone_gestures :
    (onTouchMove (onTouchDown phoneBaseArbiter 10 400) 35 405).cls = .committedEdgeBackLeft ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 10 400) 35 405).childTouchCancelled = true ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 380 400) 355 402).cls = .committedEdgeBackRight ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 195 830) 195 800).cls = .committedHomeMorph ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 195 830) 240 828).cls = .committedHomeScrub ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 195 400) 197 370).cls = .committedScroll ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 195 400) 197 370).childTouchCancelled = false ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 195 400) 350 400).cls = .committedHorizontalDrag ∧
      (onTouchMove (onTouchDown phoneBaseArbiter 195 400) 245 450).cls = .committedHorizontalDrag := by
  decide

theorem witness_corner_up_right_home_wins :
    (onTouchMove (onTouchDown phoneBaseArbiter 10 830) 30 810).cls = .committedHomeMorph := by
  decide

inductive RefreshHz where
  | hz1
  | hz10
  | hz60
  | hz120
  deriving DecidableEq

def RefreshHz.budgetUs : RefreshHz → Nat
  | .hz1 => 1000000
  | .hz10 => 100000
  | .hz60 => 16666
  | .hz120 => 8333

def RefreshHz.toHz : RefreshHz → Nat
  | .hz1 => 1
  | .hz10 => 10
  | .hz60 => 60
  | .hz120 => 120

def selectRefreshHz (touchDown springSettled videoPlaying deepIdle : Bool) : RefreshHz :=
  if touchDown || !springSettled then
    .hz120
  else if videoPlaying then
    .hz60
  else if deepIdle then
    .hz1
  else
    .hz10

structure LtpoGovernorState where
  currentHz : RefreshHz
  msSinceMotion : Nat
  msSinceLastDrop : Nat
  deriving DecidableEq

def stepLtpoGovernor (st : LtpoGovernorState) (touchDown springSettled videoPlaying : Bool) : LtpoGovernorState :=
  if touchDown || !springSettled then
    { currentHz := .hz120, msSinceMotion := 0, msSinceLastDrop := 0 }
  else if st.msSinceMotion < ltpoHoldoffMs || st.msSinceLastDrop < ltpoMinDwellMs then
    { st with currentHz := st.currentHz }
  else
    let target := selectRefreshHz false true videoPlaying (st.msSinceMotion ≥ ltpoIdle1HzMs)
    if target.toHz < st.currentHz.toHz then
      { st with currentHz := target, msSinceLastDrop := 0 }
    else
      { st with currentHz := target }

def isAntiJankCompliant (touchDown springSettled : Bool) (hz : RefreshHz) : Prop :=
  (touchDown = true ∨ springSettled = false) → hz = .hz120

theorem stepLtpoGovernor_instant_step_up (st : LtpoGovernorState)
    (touchDown springSettled videoPlaying : Bool)
    (h : touchDown = true ∨ springSettled = false) :
    (stepLtpoGovernor st touchDown springSettled videoPlaying).currentHz = .hz120 := by
  unfold stepLtpoGovernor
  cases h with
  | inl ht => simp [ht]
  | inr hs => simp [hs]

theorem stepLtpoGovernor_respects_holdoff_and_dwell (st : LtpoGovernorState) (videoPlaying : Bool)
    (h : st.msSinceMotion < ltpoHoldoffMs ∨ st.msSinceLastDrop < ltpoMinDwellMs) :
    (stepLtpoGovernor st false true videoPlaying).currentHz = st.currentHz := by
  unfold stepLtpoGovernor
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  cases h with
  | inl hm => simp [hm]
  | inr hd => simp [hd]

theorem selectRefreshHz_touch_120 (springSettled videoPlaying deepIdle : Bool) :
    selectRefreshHz true springSettled videoPlaying deepIdle = .hz120 := by
  simp [selectRefreshHz]

theorem selectRefreshHz_touch_budget (springSettled videoPlaying deepIdle : Bool) :
    (selectRefreshHz true springSettled videoPlaying deepIdle).budgetUs = 8333 := by
  simp [selectRefreshHz, RefreshHz.budgetUs]

theorem selectRefreshHz_unsettled_120 (touchDown videoPlaying deepIdle : Bool) :
    selectRefreshHz touchDown false videoPlaying deepIdle = .hz120 := by
  simp [selectRefreshHz]

theorem selectRefreshHz_unsettled_budget (touchDown videoPlaying deepIdle : Bool) :
    (selectRefreshHz touchDown false videoPlaying deepIdle).budgetUs = 8333 := by
  simp [selectRefreshHz, RefreshHz.budgetUs]

theorem selectRefreshHz_video_60 (deepIdle : Bool) :
    selectRefreshHz false true true deepIdle = .hz60 := by
  simp [selectRefreshHz]

theorem selectRefreshHz_video_budget (deepIdle : Bool) :
    (selectRefreshHz false true true deepIdle).budgetUs = 16666 := by
  simp [selectRefreshHz, RefreshHz.budgetUs]

theorem selectRefreshHz_cooldown_10 :
    selectRefreshHz false true false false = .hz10 := by
  rfl

theorem selectRefreshHz_deep_idle_1 :
    selectRefreshHz false true false true = .hz1 := by
  rfl

theorem refreshHz_budget_strict_order :
    RefreshHz.hz120.budgetUs < RefreshHz.hz60.budgetUs ∧
      RefreshHz.hz60.budgetUs < RefreshHz.hz10.budgetUs ∧
      RefreshHz.hz10.budgetUs < RefreshHz.hz1.budgetUs := by
  decide

theorem refreshHz_fits_one_second (r : RefreshHz) :
    r.toHz * r.budgetUs ≤ 1000000 := by
  cases r <;> decide

theorem selectRefreshHz_anti_jank (touchDown springSettled videoPlaying deepIdle : Bool) :
    isAntiJankCompliant touchDown springSettled
      (selectRefreshHz touchDown springSettled videoPlaying deepIdle) := by
  intro h
  cases h with
  | inl ht =>
    rw [ht]
    exact selectRefreshHz_touch_120 springSettled videoPlaying deepIdle
  | inr hs =>
    rw [hs]
    exact selectRefreshHz_unsettled_120 touchDown videoPlaying deepIdle

theorem witness_reject_60hz_during_drag :
    selectRefreshHz true true true false ≠ .hz60 ∧
      selectRefreshHz true true true false = .hz120 := by
  decide

theorem witness_reject_60hz_during_unsettled_spring :
    selectRefreshHz false false true true ≠ .hz60 ∧
      selectRefreshHz false false true true = .hz120 := by
  decide

theorem witness_reject_1hz_during_video :
    selectRefreshHz false true true true ≠ .hz1 ∧
      selectRefreshHz false true true true = .hz60 := by
  decide

theorem gesture_regrab_paces_120hz (a : ArbiterState) (x y : Int)
    (s : SpringQ16) (newTarget newVel : Int) (videoPlaying deepIdle : Bool) :
    (regrabSpring s newTarget newVel).pos = s.pos ∧
      selectRefreshHz (onTouchDown a x y).pointerActive
        (isSpringSettled (regrabSpring s newTarget newVel)) videoPlaying deepIdle = .hz120 := by
  refine ⟨rfl, ?_⟩
  unfold onTouchDown
  cases a.pointerActive <;> simp [selectRefreshHz]

theorem settled_instant_allows_idle_pacing (s : SpringQ16) (deepIdle : Bool) :
    let s' := stepSpring .instant0x s
    isSpringSettled s' = true ∧
      selectRefreshHz false (isSpringSettled s') false deepIdle =
        if deepIdle then .hz1 else .hz10 := by
  intro s'
  have hs : isSpringSettled s' = true := stepSpring_instant0x_settled s
  refine ⟨hs, ?_⟩
  cases deepIdle <;> simp [hs, selectRefreshHz]

theorem watchdog_spring_releases_120hz (speed : AnimSpeedScale) (s : SpringQ16) (deepIdle : Bool) :
    let s' := (stepSpringWithWatchdog speed springMaxSteps s).1
    isSpringSettled s' = true ∧
      selectRefreshHz false (isSpringSettled s') false deepIdle =
        if deepIdle then .hz1 else .hz10 := by
  intro s'
  have hs : isSpringSettled s' = true := stepSpring_watchdog_settles speed s
  refine ⟨hs, ?_⟩
  cases deepIdle <;> simp [hs, selectRefreshHz]

end BraceUx
