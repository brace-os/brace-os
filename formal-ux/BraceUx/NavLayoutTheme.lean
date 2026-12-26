set_option autoImplicit false

namespace BraceUx

def defaultCommitThresholdPermille : Nat := 350
def strictCommitThresholdPermille : Nat := 500
def defaultFlingVelocityThreshold : Int := 600
def defaultCancelVelocityThreshold : Int := -250
def previewMinScalePermille : Nat := 850
def previewMaxScalePermille : Nat := 1000
def splitDividerDp : Nat := 8
def splitMinPaneDp : Nat := 220
def imeGapDp : Nat := 8
def minTouchTargetDp : Nat := 48
def layoutMaxDepth : Nat := 16
def layoutMaxPassesPerNode : Nat := 2
def maxLuminance : Nat := 10000
def wcagOffset : Nat := 500
def wcagBwCrossover : Nat := 1791
def lumWeightR : Nat := 2126
def lumWeightG : Nat := 7152
def lumWeightB : Nat := 722
def privacyHaloMinRatioX10 : Nat := 30

structure NavStack where
  root : Nat
  tail : List Nat
  deriving DecidableEq

def NavStack.depth (s : NavStack) : Nat :=
  s.tail.length + 1

def NavStack.top (s : NavStack) : Nat :=
  match s.tail with
  | [] => s.root
  | d :: _ => d

def NavStack.push (s : NavStack) (dest : Nat) : NavStack :=
  { root := s.root, tail := dest :: s.tail }

def NavStack.pop (s : NavStack) : NavStack :=
  match s.tail with
  | [] => s
  | _ :: rest => { root := s.root, tail := rest }

def NavStack.atRoot (s : NavStack) : Bool :=
  s.tail.isEmpty

structure BackGestureState where
  navStack : NavStack
  active : Bool
  progressPermille : Nat
  flingVelocity : Int
  stackGen : Nat
  previewStartGen : Nat
  deriving DecidableEq

def clampPermille (progress : Nat) : Nat :=
  min progress 1000

def previewScalePermille (progress : Nat) : Nat :=
  1000 - (150 * min progress 1000) / 1000

def beginPredictiveBack (s : BackGestureState) : BackGestureState :=
  { navStack := s.navStack
    active := true
    progressPermille := 0
    flingVelocity := 0
    stackGen := s.stackGen
    previewStartGen := s.stackGen }

def pushDestination (s : BackGestureState) (dest : Nat) : BackGestureState :=
  { s with
    navStack := s.navStack.push dest
    stackGen := s.stackGen + 1 }

def updatePredictiveBack (s : BackGestureState) (progress : Nat) : BackGestureState :=
  { s with
    active := true
    progressPermille := min progress 1000 }

def updatePredictiveBackWithVelocity (s : BackGestureState) (progress : Nat) (flingVel : Int) : BackGestureState :=
  { s with
    active := true
    progressPermille := min progress 1000
    flingVelocity := flingVel }

def cancelPredictiveBack (s : BackGestureState) : BackGestureState :=
  { s with
    active := false
    progressPermille := 0
    flingVelocity := 0 }

def shouldCommitBackWithVeto
    (progress : Nat) (flingVel : Int)
    (commitThreshold : Nat) (flingThreshold : Int) (cancelThreshold : Int) : Bool :=
  decide (commitThreshold > 0) &&
    decide (flingThreshold > 0) &&
    decide (flingVel > cancelThreshold) &&
    (decide (progress ≥ commitThreshold) || decide (flingVel ≥ flingThreshold))

def shouldCommitBack (progress : Nat) (flingVel : Int) (commitThreshold : Nat) (flingThreshold : Int) : Bool :=
  shouldCommitBackWithVeto progress flingVel commitThreshold flingThreshold defaultCancelVelocityThreshold

def commitPredictiveBack (s : BackGestureState) (commitThreshold : Nat) (flingThreshold : Int) : BackGestureState :=
  if s.active && s.stackGen == s.previewStartGen &&
      shouldCommitBack s.progressPermille s.flingVelocity commitThreshold flingThreshold then
    { navStack := s.navStack.pop
      active := false
      progressPermille := 0
      flingVelocity := 0
      stackGen := s.stackGen + 1
      previewStartGen := s.stackGen + 1 }
  else
    { navStack := s.navStack
      active := false
      progressPermille := 0
      flingVelocity := 0
      stackGen := s.stackGen
      previewStartGen := s.stackGen }

def commitPredictiveBackDefault (s : BackGestureState) : BackGestureState :=
  commitPredictiveBack s defaultCommitThresholdPermille defaultFlingVelocityThreshold

theorem navStack_depth_pos (s : NavStack) : 1 ≤ s.depth := by
  unfold NavStack.depth
  omega

theorem navStack_pop_root_eq (s : NavStack) : s.pop.root = s.root := by
  cases s with
  | mk r t => cases t <;> rfl

theorem navStack_push_root_eq (s : NavStack) (dest : Nat) : (s.push dest).root = s.root := by
  rfl

theorem navStack_push_pop (s : NavStack) (dest : Nat) : (s.push dest).pop = s := by
  rfl

theorem navStack_top_push (s : NavStack) (dest : Nat) : (s.push dest).top = dest := by
  rfl

theorem navStack_atRoot_iff_depth_one (s : NavStack) : s.atRoot = true ↔ s.depth = 1 := by
  cases s with
  | mk r t =>
    cases t <;> simp [NavStack.atRoot, NavStack.depth]

theorem navStack_push_not_atRoot (s : NavStack) (dest : Nat) : (s.push dest).atRoot = false := by
  rfl

theorem navStack_atRoot_pop_eq (s : NavStack) (h : s.atRoot = true) : s.pop = s := by
  cases s with
  | mk r t =>
    cases t with
    | nil => rfl
    | cons d rest => simp [NavStack.atRoot] at h

theorem navStack_pop_at_root (s : NavStack) (h : s.depth = 1) : s.pop = s := by
  exact navStack_atRoot_pop_eq s ((navStack_atRoot_iff_depth_one s).mpr h)

theorem navStack_pop_depth_ge_two (s : NavStack) (h : 2 ≤ s.depth) :
    s.pop.depth = s.depth - 1 := by
  cases s with
  | mk r t =>
    cases t with
    | nil => simp [NavStack.depth] at h
    | cons d rest => simp [NavStack.pop, NavStack.depth]

theorem navStack_pop_depth_le (s : NavStack) : s.pop.depth ≤ s.depth := by
  cases s with
  | mk r t =>
    cases t <;> simp [NavStack.pop, NavStack.depth]

theorem navStack_pop_depth_pos (s : NavStack) : 1 ≤ s.pop.depth := by
  exact navStack_depth_pos s.pop

theorem previewScalePermille_bounds (progress : Nat) :
    previewMinScalePermille ≤ previewScalePermille progress ∧
      previewScalePermille progress ≤ previewMaxScalePermille := by
  unfold previewMinScalePermille previewMaxScalePermille previewScalePermille
  have hm : min progress 1000 ≤ 1000 := Nat.min_le_right progress 1000
  omega

theorem previewScalePermille_zero : previewScalePermille 0 = previewMaxScalePermille := by
  decide

theorem previewScalePermille_full : previewScalePermille 1000 = previewMinScalePermille := by
  decide

theorem previewScalePermille_above_max (progress : Nat) (h : 1000 ≤ progress) :
    previewScalePermille progress = previewMinScalePermille := by
  unfold previewScalePermille previewMinScalePermille
  rw [Nat.min_eq_right h]

theorem previewScalePermille_antitone {p1 p2 : Nat} (h : p1 ≤ p2) :
    previewScalePermille p2 ≤ previewScalePermille p1 := by
  unfold previewScalePermille
  have hm : min p1 1000 ≤ min p2 1000 := by omega
  have hmul : 150 * min p1 1000 ≤ 150 * min p2 1000 := Nat.mul_le_mul_left 150 hm
  have hdiv : (150 * min p1 1000) / 1000 ≤ (150 * min p2 1000) / 1000 :=
    Nat.div_le_div_right hmul
  omega

theorem updatePredictiveBack_preserves_navStack (s : BackGestureState) (p : Nat) :
    (updatePredictiveBack s p).navStack = s.navStack := by
  rfl

theorem updatePredictiveBackWithVelocity_preserves_navStack
    (s : BackGestureState) (p : Nat) (v : Int) :
    (updatePredictiveBackWithVelocity s p v).navStack = s.navStack := by
  rfl

theorem cancelPredictiveBack_exact_reversibility (s : BackGestureState) (p : Nat)
    (hi : s.active = false) (hp : s.progressPermille = 0) (hv : s.flingVelocity = 0) :
    cancelPredictiveBack (updatePredictiveBack s p) = s := by
  cases s
  dsimp at hi hp hv
  subst hi hp hv
  rfl

theorem cancelPredictiveBack_withVelocity_reversibility (s : BackGestureState) (p : Nat) (v : Int)
    (hi : s.active = false) (hp : s.progressPermille = 0) (hv : s.flingVelocity = 0) :
    cancelPredictiveBack (updatePredictiveBackWithVelocity s p v) = s := by
  cases s
  dsimp at hi hp hv
  subst hi hp hv
  rfl

theorem commitPredictiveBack_inactive_noop (s : BackGestureState) (ct : Nat) (ft : Int)
    (hinact : s.active = false) :
    (commitPredictiveBack s ct ft).navStack = s.navStack ∧
      (commitPredictiveBack s ct ft).active = false := by
  simp [commitPredictiveBack, hinact]

theorem commitPredictiveBack_toctou_aborts (s : BackGestureState) (ct : Nat) (ft : Int)
    (hstale : s.stackGen ≠ s.previewStartGen) :
    (commitPredictiveBack s ct ft).navStack = s.navStack ∧
      (commitPredictiveBack s ct ft).active = false := by
  simp [commitPredictiveBack, hstale]

theorem commitPredictiveBack_rejects_reverse_veto (s : BackGestureState) (ct : Nat) (ft : Int)
    (hveto : s.flingVelocity ≤ defaultCancelVelocityThreshold) :
    (commitPredictiveBack s ct ft).navStack = s.navStack ∧
      (commitPredictiveBack s ct ft).active = false := by
  have hnv : ¬ (s.flingVelocity > defaultCancelVelocityThreshold) := by omega
  simp [commitPredictiveBack, shouldCommitBack, shouldCommitBackWithVeto, hnv]

theorem commitPredictiveBack_rejects_zero_thresholds (s : BackGestureState) (ct : Nat) (ft : Int)
    (h : ct = 0 ∨ ft ≤ 0) :
    (commitPredictiveBack s ct ft).navStack = s.navStack ∧
      (commitPredictiveBack s ct ft).active = false := by
  cases h with
  | inl hct => simp [commitPredictiveBack, shouldCommitBack, shouldCommitBackWithVeto, hct]
  | inr hft =>
    have hnf : ¬ (ft > 0) := by omega
    simp [commitPredictiveBack, shouldCommitBack, shouldCommitBackWithVeto, hnf]

theorem commitPredictiveBack_pops_when_deep
    (s : BackGestureState) (ct : Nat) (ft : Int)
    (hAct : s.active = true)
    (hGen : s.stackGen = s.previewStartGen)
    (hCt : ct > 0) (hFt : ft > 0)
    (hNoVeto : s.flingVelocity > defaultCancelVelocityThreshold)
    (hDepth : 2 ≤ s.navStack.depth)
    (hCommit : s.progressPermille ≥ ct ∨ s.flingVelocity ≥ ft) :
    (commitPredictiveBack s ct ft).navStack = s.navStack.pop ∧
      (commitPredictiveBack s ct ft).navStack.depth = s.navStack.depth - 1 ∧
      (commitPredictiveBack s ct ft).active = false := by
  have hsc : shouldCommitBack s.progressPermille s.flingVelocity ct ft = true := by
    unfold shouldCommitBack shouldCommitBackWithVeto
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hCt, hFt⟩, hNoVeto⟩, hCommit⟩
  unfold commitPredictiveBack
  simp [hAct, hGen, hsc]
  exact navStack_pop_depth_ge_two s.navStack hDepth

theorem commitPredictiveBack_safe_at_root
    (s : BackGestureState) (ct : Nat) (ft : Int)
    (hRoot : s.navStack.depth = 1) :
    (commitPredictiveBack s ct ft).navStack = s.navStack ∧
      (commitPredictiveBack s ct ft).navStack.root = s.navStack.root ∧
      (commitPredictiveBack s ct ft).active = false := by
  unfold commitPredictiveBack
  split
  · exact ⟨navStack_pop_at_root s.navStack hRoot, navStack_pop_root_eq s.navStack, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem commitPredictiveBack_rejects_micro_swipe
    (s : BackGestureState) (ct : Nat) (ft : Int)
    (hLowP : s.progressPermille < ct)
    (hLowV : s.flingVelocity < ft) :
    (commitPredictiveBack s ct ft).navStack = s.navStack ∧
      (commitPredictiveBack s ct ft).active = false := by
  have hnp : ¬ (s.progressPermille ≥ ct) := by omega
  have hnv : ¬ (s.flingVelocity ≥ ft) := by omega
  have hsc : shouldCommitBack s.progressPermille s.flingVelocity ct ft = false := by
    simp [shouldCommitBack, shouldCommitBackWithVeto, hnp, hnv]
  simp [commitPredictiveBack, hsc]

theorem commitPredictiveBack_preserves_root
    (s : BackGestureState) (ct : Nat) (ft : Int) :
    (commitPredictiveBack s ct ft).navStack.root = s.navStack.root := by
  unfold commitPredictiveBack
  split
  · exact navStack_pop_root_eq s.navStack
  · rfl

theorem commitPredictiveBack_depth_pos
    (s : BackGestureState) (ct : Nat) (ft : Int) :
    1 ≤ (commitPredictiveBack s ct ft).navStack.depth := by
  exact navStack_depth_pos (commitPredictiveBack s ct ft).navStack

theorem witness_micro_swipe_rejected :
    let st : BackGestureState := {
      navStack := { root := 0, tail := [7, 3] }
      active := true
      progressPermille := 120
      flingVelocity := 400
      stackGen := 1
      previewStartGen := 1
    }
    (commitPredictiveBackDefault st).navStack = st.navStack ∧
      (commitPredictiveBackDefault st).active = false := by
  decide

theorem witness_fling_commits_back :
    let st : BackGestureState := {
      navStack := { root := 0, tail := [7] }
      active := true
      progressPermille := 100
      flingVelocity := 600
      stackGen := 2
      previewStartGen := 2
    }
    (commitPredictiveBackDefault st).navStack = { root := 0, tail := [] } ∧
      (commitPredictiveBackDefault st).navStack.depth = 1 := by
  decide

theorem witness_reverse_veto_blocks_pop :
    let st : BackGestureState := {
      navStack := { root := 0, tail := [7] }
      active := true
      progressPermille := 600
      flingVelocity := -250
      stackGen := 2
      previewStartGen := 2
    }
    (commitPredictiveBackDefault st).navStack = st.navStack ∧
      (commitPredictiveBackDefault st).active = false := by
  decide

theorem witness_toctou_push_blocks_pop :
    let st0 : BackGestureState := {
      navStack := { root := 0, tail := [7] }
      active := false
      progressPermille := 0
      flingVelocity := 0
      stackGen := 5
      previewStartGen := 5
    }
    let st1 := updatePredictiveBack (beginPredictiveBack st0) 600
    let st2 := pushDestination st1 9
    (commitPredictiveBackDefault st2).navStack = st2.navStack := by
  decide

theorem witness_drag_commits_at_root_safe :
    let st : BackGestureState := {
      navStack := { root := 0, tail := [] }
      active := true
      progressPermille := 500
      flingVelocity := 0
      stackGen := 1
      previewStartGen := 1
    }
    (commitPredictiveBackDefault st).navStack = { root := 0, tail := [] } ∧
      (commitPredictiveBackDefault st).navStack.depth = 1 := by
  decide

inductive SplitRatio where
  | oneThird
  | half
  | twoThirds
  deriving DecidableEq

structure SplitPanes where
  primaryTop : Nat
  primaryBottom : Nat
  dividerTop : Nat
  dividerBottom : Nat
  secondaryTop : Nat
  secondaryBottom : Nat
  primaryH : Nat
  dividerH : Nat
  secondaryH : Nat
  deriving DecidableEq

def clampNat (x lo hi : Nat) : Nat :=
  if x < lo then lo else if x > hi then hi else x

def targetPrimaryHeight (available : Nat) (ratio : SplitRatio) : Nat :=
  match ratio with
  | .oneThird => available / 3
  | .half => available / 2
  | .twoThirds => (available * 2) / 3

def computeSplitPanes (usableH dividerH minPaneH : Nat) (ratio : SplitRatio) : Option SplitPanes :=
  if minPaneH = 0 || usableH < 2 * minPaneH + dividerH then
    none
  else
    let available := usableH - dividerH
    let primaryH := clampNat (targetPrimaryHeight available ratio) minPaneH (available - minPaneH)
    let secondaryH := available - primaryH
    some {
      primaryTop := 0
      primaryBottom := primaryH
      dividerTop := primaryH
      dividerBottom := primaryH + dividerH
      secondaryTop := primaryH + dividerH
      secondaryBottom := usableH
      primaryH := primaryH
      dividerH := dividerH
      secondaryH := secondaryH
    }

theorem clampNat_bounds (x lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ clampNat x lo hi ∧ clampNat x lo hi ≤ hi := by
  unfold clampNat
  by_cases h1 : x < lo
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : x > hi
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]; omega

theorem computeSplitPanes_none_when_zero_min_pane
    (usableH dividerH : Nat) (ratio : SplitRatio) :
    computeSplitPanes usableH dividerH 0 ratio = none := by
  simp [computeSplitPanes]

theorem computeSplitPanes_none_when_too_small
    (usableH dividerH minPaneH : Nat) (ratio : SplitRatio)
    (h : usableH < 2 * minPaneH + dividerH) :
    computeSplitPanes usableH dividerH minPaneH ratio = none := by
  simp [computeSplitPanes, h]

theorem computeSplitPanes_some_when_sufficient
    (usableH dividerH minPaneH : Nat) (ratio : SplitRatio)
    (hMin : 0 < minPaneH)
    (h : 2 * minPaneH + dividerH ≤ usableH) :
    (computeSplitPanes usableH dividerH minPaneH ratio).isSome = true := by
  unfold computeSplitPanes
  have hnz : minPaneH ≠ 0 := by omega
  have hns : ¬ (usableH < 2 * minPaneH + dividerH) := by omega
  simp [hnz, hns]

theorem computeSplitPanes_geometry
    (usableH dividerH minPaneH : Nat) (ratio : SplitRatio) (p : SplitPanes)
    (h : computeSplitPanes usableH dividerH minPaneH ratio = some p) :
    p.primaryTop = 0 ∧
      p.primaryBottom = p.dividerTop ∧
      p.dividerBottom = p.secondaryTop ∧
      p.secondaryBottom = usableH ∧
      p.primaryH ≥ minPaneH ∧
      p.secondaryH ≥ minPaneH ∧
      0 < p.primaryH ∧
      0 < p.secondaryH ∧
      p.dividerH = dividerH ∧
      p.primaryH + p.dividerH + p.secondaryH = usableH := by
  unfold computeSplitPanes at h
  by_cases hbad : (decide (minPaneH = 0) || decide (usableH < 2 * minPaneH + dividerH)) = true
  · rw [ite_eq_left hbad] at h
    cases h
  · rw [ite_eq_right hbad] at h
    injection h with hp
    subst hp
    dsimp only
    simp [Bool.or_eq_true] at hbad
    have hnz : 0 < minPaneH := by omega
    have hsuf : 2 * minPaneH + dividerH ≤ usableH := by omega
    have hlo_hi : minPaneH ≤ (usableH - dividerH) - minPaneH := by omega
    have hclamp := clampNat_bounds (targetPrimaryHeight (usableH - dividerH) ratio) minPaneH ((usableH - dividerH) - minPaneH) hlo_hi
    omega

theorem computeSplitPanes_no_overlap
    (usableH dividerH minPaneH : Nat) (ratio : SplitRatio) (p : SplitPanes)
    (h : computeSplitPanes usableH dividerH minPaneH ratio = some p) :
    p.primaryBottom ≤ p.dividerTop ∧
      p.dividerBottom ≤ p.secondaryTop ∧
      p.primaryBottom ≤ p.secondaryTop := by
  have hg := computeSplitPanes_geometry usableH dividerH minPaneH ratio p h
  rcases hg with ⟨_, h1, h2, _, _, _, _, _, _, _⟩
  exact ⟨Nat.le_of_eq h1, Nat.le_of_eq h2, Nat.le_trans (Nat.le_of_eq h1) (by
    unfold computeSplitPanes at h
    by_cases hbad : (decide (minPaneH = 0) || decide (usableH < 2 * minPaneH + dividerH)) = true
    · rw [ite_eq_left hbad] at h; cases h
    · rw [ite_eq_right hbad] at h; injection h with hp; subst hp; dsimp only; omega)⟩

def resolveImeFocusOffsetWithGap (screenH imeH gapDp fieldTop fieldBottom : Nat) : Nat :=
  if imeH = 0 || fieldBottom < fieldTop then
    0
  else
    let visibleBottom := if imeH + gapDp ≥ screenH then 0 else screenH - imeH - gapDp
    if fieldBottom ≤ visibleBottom then
      0
    else if fieldBottom - fieldTop > visibleBottom then
      fieldTop
    else
      fieldBottom - visibleBottom

def resolveImeFocusOffset (screenH imeH fieldTop fieldBottom : Nat) : Nat :=
  resolveImeFocusOffsetWithGap screenH imeH imeGapDp fieldTop fieldBottom

def consumeImeInset (totalImeInset alreadyConsumed : Nat) : Nat × Nat :=
  let take := if alreadyConsumed ≥ totalImeInset then 0 else totalImeInset - alreadyConsumed
  (take, 0)

theorem consumeImeInset_zero_residual (totalImeInset alreadyConsumed : Nat) :
    (consumeImeInset totalImeInset alreadyConsumed).2 = 0 := by
  rfl

theorem resolveImeFocusOffsetWithGap_clears_or_aligns_top
    (screenH imeH gapDp fieldTop fieldBottom : Nat)
    (hIme : 0 < imeH)
    (hOrd : fieldTop ≤ fieldBottom) :
    let off := resolveImeFocusOffsetWithGap screenH imeH gapDp fieldTop fieldBottom
    let visibleBottom := if imeH + gapDp ≥ screenH then 0 else screenH - imeH - gapDp
    off ≤ fieldTop ∧
      (fieldBottom - off ≤ visibleBottom ∨ fieldTop - off = 0) := by
  dsimp only
  unfold resolveImeFocusOffsetWithGap
  have hne : imeH ≠ 0 := by omega
  have hnoinv : ¬ (fieldBottom < fieldTop) := by omega
  simp only [hne, hnoinv, decide_false, Bool.or_self, Bool.false_eq_true, ite_false]
  by_cases hsat : imeH + gapDp ≥ screenH
  · simp only [hsat, ite_true]
    by_cases hfb : fieldBottom ≤ 0
    · simp only [hfb, ite_true]; exact ⟨Nat.zero_le _, Or.inl (by omega)⟩
    · simp only [hfb, ite_false]
      by_cases htall : fieldBottom - fieldTop > 0
      · simp only [htall, ite_true]; exact ⟨Nat.le_refl _, Or.inr (Nat.sub_self _)⟩
      · simp only [htall, ite_false]; exact ⟨by omega, Or.inl (by omega)⟩
  · simp only [hsat, ite_false]
    by_cases hfb : fieldBottom ≤ screenH - imeH - gapDp
    · simp only [hfb, ite_true]; exact ⟨Nat.zero_le _, Or.inl (by omega)⟩
    · simp only [hfb, ite_false]
      by_cases htall : fieldBottom - fieldTop > screenH - imeH - gapDp
      · simp only [htall, ite_true]; exact ⟨Nat.le_refl _, Or.inr (Nat.sub_self _)⟩
      · simp only [htall, ite_false]; exact ⟨by omega, Or.inl (by omega)⟩

theorem resolveImeFocusOffsetWithGap_zero_when_visible
    (screenH imeH gapDp fieldTop fieldBottom : Nat)
    (h : fieldBottom ≤ screenH - imeH - gapDp)
    (hnoov : imeH + gapDp < screenH) :
    resolveImeFocusOffsetWithGap screenH imeH gapDp fieldTop fieldBottom = 0 := by
  unfold resolveImeFocusOffsetWithGap
  split
  · rfl
  · have hv : ¬ (imeH + gapDp ≥ screenH) := by omega
    simp [hv, h]

theorem resolveImeFocusOffset_zero_when_no_ime
    (screenH fieldTop fieldBottom : Nat) :
    resolveImeFocusOffset screenH 0 fieldTop fieldBottom = 0 := by
  rfl

theorem resolveImeFocusOffset_tall_field_aligns_top :
    resolveImeFocusOffset 844 500 200 700 = 200 := by
  decide

theorem resolveImeFocusOffset_inverted_rect_zero :
    resolveImeFocusOffset 844 336 700 600 = 0 := by
  decide

theorem witness_split_half_phone :
    ∃ p : SplitPanes,
      computeSplitPanes 800 splitDividerDp splitMinPaneDp SplitRatio.half = some p ∧
        p.primaryH = 396 ∧ p.secondaryH = 396 ∧ p.secondaryBottom = 800 := by
  refine ⟨{
    primaryTop := 0
    primaryBottom := 396
    dividerTop := 396
    dividerBottom := 404
    secondaryTop := 404
    secondaryBottom := 800
    primaryH := 396
    dividerH := 8
    secondaryH := 396
  }, ?_⟩
  decide

theorem witness_split_refused_compact :
    computeSplitPanes 400 splitDividerDp splitMinPaneDp SplitRatio.oneThird = none := by
  decide

theorem witness_ime_lifts_covered_field_with_gap :
    resolveImeFocusOffset 844 336 600 648 = 148 ∧
      648 - resolveImeFocusOffset 844 336 600 648 = 500 := by
  decide

structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  deriving DecidableEq

inductive UxBox where
  | leaf (w h : Nat)
  | row (children : List UxBox)
  | col (children : List UxBox)

structure PlacedBox where
  bounds : Rect
  children : List PlacedBox

def maxNat (a b : Nat) : Nat :=
  if a ≥ b then a else b

mutual
  def boxDepth : UxBox → Nat
    | .leaf _ _ => 1
    | .row cs => 1 + listMaxDepth cs
    | .col cs => 1 + listMaxDepth cs

  def listMaxDepth : List UxBox → Nat
    | [] => 0
    | c :: rest => maxNat (boxDepth c) (listMaxDepth rest)
end

def layoutMemoMeasureCalls (nodeCount : Nat) : Nat :=
  layoutMaxPassesPerNode * nodeCount

theorem layoutMemoMeasureCalls_linear (nodeCount : Nat) :
    layoutMemoMeasureCalls nodeCount = 2 * nodeCount := by
  rfl

mutual
  def layoutAt (x y : Nat) : UxBox → PlacedBox
    | .leaf w h =>
      { bounds := { x := x, y := y, w := w, h := h }, children := [] }
    | .row cs =>
      let res := layoutRowChildren x y cs
      { bounds := { x := x, y := y, w := res.2.1, h := res.2.2 }, children := res.1 }
    | .col cs =>
      let res := layoutColChildren x y cs
      { bounds := { x := x, y := y, w := res.2.1, h := res.2.2 }, children := res.1 }

  def layoutRowChildren (curX y : Nat) : List UxBox → List PlacedBox × Nat × Nat
    | [] => ([], 0, 0)
    | c :: rest =>
      let placed := layoutAt curX y c
      let tail := layoutRowChildren (curX + placed.bounds.w) y rest
      (placed :: tail.1, placed.bounds.w + tail.2.1, maxNat placed.bounds.h tail.2.2)

  def layoutColChildren (x curY : Nat) : List UxBox → List PlacedBox × Nat × Nat
    | [] => ([], 0, 0)
    | c :: rest =>
      let placed := layoutAt x curY c
      let tail := layoutColChildren x (curY + placed.bounds.h) rest
      (placed :: tail.1, maxNat placed.bounds.w tail.2.1, placed.bounds.h + tail.2.2)
end

def layoutInContainer (parentW parentH : Nat) (b : UxBox) : Option PlacedBox :=
  let pb := layoutAt 0 0 b
  if boxDepth b ≤ layoutMaxDepth && pb.bounds.w ≤ parentW && pb.bounds.h ≤ parentH then
    some pb
  else
    none

def rectContains (outer inner : Rect) : Prop :=
  outer.x ≤ inner.x ∧
    outer.y ≤ inner.y ∧
    inner.x + inner.w ≤ outer.x + outer.w ∧
    inner.y + inner.h ≤ outer.y + outer.h

def nonOverlapX (r1 r2 : Rect) : Prop :=
  r1.x + r1.w ≤ r2.x ∨ r2.x + r2.w ≤ r1.x

def nonOverlapY (r1 r2 : Rect) : Prop :=
  r1.y + r1.h ≤ r2.y ∨ r2.y + r2.h ≤ r1.y

def pairwiseNonOverlapX : List PlacedBox → Prop
  | [] => True
  | p :: rest => (∀ q, q ∈ rest → nonOverlapX p.bounds q.bounds) ∧ pairwiseNonOverlapX rest

def pairwiseNonOverlapY : List PlacedBox → Prop
  | [] => True
  | p :: rest => (∀ q, q ∈ rest → nonOverlapY p.bounds q.bounds) ∧ pairwiseNonOverlapY rest

mutual
  def placedTreeContained : PlacedBox → Prop
    | { bounds := b, children := cs } => placedListContained b cs

  def placedListContained (parent : Rect) : List PlacedBox → Prop
    | [] => True
    | c :: rest => rectContains parent c.bounds ∧ placedTreeContained c ∧ placedListContained parent rest
end

theorem maxNat_ge_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  split <;> omega

theorem maxNat_ge_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  split <;> omega

theorem rectContains_trans {a b c : Rect} (hab : rectContains a b) (hbc : rectContains b c) :
    rectContains a c := by
  unfold rectContains at hab hbc ⊢
  omega

theorem layoutAt_origin (x y : Nat) (b : UxBox) :
    (layoutAt x y b).bounds.x = x ∧ (layoutAt x y b).bounds.y = y := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem layoutRowChildren_contained (curX y : Nat) (cs : List UxBox) :
    let res := layoutRowChildren curX y cs
    ∀ q, q ∈ res.1 →
      rectContains { x := curX, y := y, w := res.2.1, h := res.2.2 } q.bounds := by
  dsimp only
  induction cs generalizing curX with
  | nil =>
    intro q hq
    simp [layoutRowChildren] at hq
  | cons c rest ih =>
    intro q hq
    change q ∈ (layoutAt curX y c) :: (layoutRowChildren (curX + (layoutAt curX y c).bounds.w) y rest).1 at hq
    rw [List.mem_cons] at hq
    have hlo := layoutAt_origin curX y c
    cases hq with
    | inl hEq =>
      subst hEq
      have hmaxL := maxNat_ge_left (layoutAt curX y c).bounds.h (layoutRowChildren (curX + (layoutAt curX y c).bounds.w) y rest).2.2
      unfold rectContains
      dsimp only [layoutRowChildren]
      omega
    | inr hMem =>
      have htail := ih (curX + (layoutAt curX y c).bounds.w) q hMem
      have hmaxR := maxNat_ge_right (layoutAt curX y c).bounds.h (layoutRowChildren (curX + (layoutAt curX y c).bounds.w) y rest).2.2
      unfold rectContains at htail ⊢
      dsimp only [layoutRowChildren] at htail ⊢
      omega

theorem layoutColChildren_contained (x curY : Nat) (cs : List UxBox) :
    let res := layoutColChildren x curY cs
    ∀ q, q ∈ res.1 →
      rectContains { x := x, y := curY, w := res.2.1, h := res.2.2 } q.bounds := by
  dsimp only
  induction cs generalizing curY with
  | nil =>
    intro q hq
    simp [layoutColChildren] at hq
  | cons c rest ih =>
    intro q hq
    change q ∈ (layoutAt x curY c) :: (layoutColChildren x (curY + (layoutAt x curY c).bounds.h) rest).1 at hq
    rw [List.mem_cons] at hq
    have hlo := layoutAt_origin x curY c
    cases hq with
    | inl hEq =>
      subst hEq
      have hmaxL := maxNat_ge_left (layoutAt x curY c).bounds.w (layoutColChildren x (curY + (layoutAt x curY c).bounds.h) rest).2.1
      unfold rectContains
      dsimp only [layoutColChildren]
      omega
    | inr hMem =>
      have htail := ih (curY + (layoutAt x curY c).bounds.h) q hMem
      have hmaxR := maxNat_ge_right (layoutAt x curY c).bounds.w (layoutColChildren x (curY + (layoutAt x curY c).bounds.h) rest).2.1
      unfold rectContains at htail ⊢
      dsimp only [layoutColChildren] at htail ⊢
      omega

theorem layoutRowChildren_pairwise_nonOverlapX (curX y : Nat) (cs : List UxBox) :
    pairwiseNonOverlapX (layoutRowChildren curX y cs).1 := by
  induction cs generalizing curX with
  | nil => simp [layoutRowChildren, pairwiseNonOverlapX]
  | cons c rest ih =>
    simp only [layoutRowChildren, pairwiseNonOverlapX]
    refine ⟨?_, ih (curX + (layoutAt curX y c).bounds.w)⟩
    intro q hq
    have hlo := layoutAt_origin curX y c
    have hcont := layoutRowChildren_contained (curX + (layoutAt curX y c).bounds.w) y rest q hq
    unfold rectContains at hcont
    dsimp only at hcont
    unfold nonOverlapX
    omega

theorem layoutColChildren_pairwise_nonOverlapY (x curY : Nat) (cs : List UxBox) :
    pairwiseNonOverlapY (layoutColChildren x curY cs).1 := by
  induction cs generalizing curY with
  | nil => simp [layoutColChildren, pairwiseNonOverlapY]
  | cons c rest ih =>
    simp only [layoutColChildren, pairwiseNonOverlapY]
    refine ⟨?_, ih (curY + (layoutAt x curY c).bounds.h)⟩
    intro q hq
    have hlo := layoutAt_origin x curY c
    have hcont := layoutColChildren_contained x (curY + (layoutAt x curY c).bounds.h) rest q hq
    unfold rectContains at hcont
    dsimp only at hcont
    unfold nonOverlapY
    omega

theorem placedListContained_weaken {p1 p2 : Rect} {cs : List PlacedBox}
    (h : rectContains p2 p1) (hc : placedListContained p1 cs) :
    placedListContained p2 cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    exact ⟨rectContains_trans h hc.1, hc.2.1, ih hc.2.2⟩

mutual
  theorem layoutAt_tree_contained (x y : Nat) (b : UxBox) :
      placedTreeContained (layoutAt x y b) := by
    cases b with
    | leaf w h => simp [layoutAt, placedTreeContained, placedListContained]
    | row cs => exact layoutRowChildren_tree_contained x y cs
    | col cs => exact layoutColChildren_tree_contained x y cs

  theorem layoutRowChildren_tree_contained (curX y : Nat) (cs : List UxBox) :
      placedListContained
        { x := curX, y := y, w := (layoutRowChildren curX y cs).2.1, h := (layoutRowChildren curX y cs).2.2 }
        (layoutRowChildren curX y cs).1 := by
    cases cs with
    | nil => simp [layoutRowChildren, placedListContained]
    | cons c rest =>
      have hlo := layoutAt_origin curX y c
      have hhead := layoutRowChildren_contained curX y (c :: rest) (layoutAt curX y c) (by simp [layoutRowChildren])
      have hsub : rectContains
          { x := curX, y := y, w := (layoutRowChildren curX y (c :: rest)).2.1, h := (layoutRowChildren curX y (c :: rest)).2.2 }
          {
            x := curX + (layoutAt curX y c).bounds.w
            y := y
            w := (layoutRowChildren (curX + (layoutAt curX y c).bounds.w) y rest).2.1
            h := (layoutRowChildren (curX + (layoutAt curX y c).bounds.w) y rest).2.2
          } := by
        have hmaxR := maxNat_ge_right (layoutAt curX y c).bounds.h (layoutRowChildren (curX + (layoutAt curX y c).bounds.w) y rest).2.2
        unfold rectContains
        dsimp only [layoutRowChildren]
        omega
      exact ⟨hhead, layoutAt_tree_contained curX y c,
        placedListContained_weaken hsub (layoutRowChildren_tree_contained (curX + (layoutAt curX y c).bounds.w) y rest)⟩

  theorem layoutColChildren_tree_contained (x curY : Nat) (cs : List UxBox) :
      placedListContained
        { x := x, y := curY, w := (layoutColChildren x curY cs).2.1, h := (layoutColChildren x curY cs).2.2 }
        (layoutColChildren x curY cs).1 := by
    cases cs with
    | nil => simp [layoutColChildren, placedListContained]
    | cons c rest =>
      have hlo := layoutAt_origin x curY c
      have hhead := layoutColChildren_contained x curY (c :: rest) (layoutAt x curY c) (by simp [layoutColChildren])
      have hsub : rectContains
          { x := x, y := curY, w := (layoutColChildren x curY (c :: rest)).2.1, h := (layoutColChildren x curY (c :: rest)).2.2 }
          {
            x := x
            y := curY + (layoutAt x curY c).bounds.h
            w := (layoutColChildren x (curY + (layoutAt x curY c).bounds.h) rest).2.1
            h := (layoutColChildren x (curY + (layoutAt x curY c).bounds.h) rest).2.2
          } := by
        have hmaxR := maxNat_ge_right (layoutAt x curY c).bounds.w (layoutColChildren x (curY + (layoutAt x curY c).bounds.h) rest).2.1
        unfold rectContains
        dsimp only [layoutColChildren]
        omega
      exact ⟨hhead, layoutAt_tree_contained x curY c,
        placedListContained_weaken hsub (layoutColChildren_tree_contained x (curY + (layoutAt x curY c).bounds.h) rest)⟩
end

theorem layoutAt_row_pairwise_nonOverlapX (x y : Nat) (cs : List UxBox) :
    pairwiseNonOverlapX (layoutAt x y (UxBox.row cs)).children := by
  exact layoutRowChildren_pairwise_nonOverlapX x y cs

theorem layoutAt_col_pairwise_nonOverlapY (x y : Nat) (cs : List UxBox) :
    pairwiseNonOverlapY (layoutAt x y (UxBox.col cs)).children := by
  exact layoutColChildren_pairwise_nonOverlapY x y cs

theorem layoutAt_children_contained (x y : Nat) (b : UxBox) :
    ∀ c, c ∈ (layoutAt x y b).children → rectContains (layoutAt x y b).bounds c.bounds := by
  cases b with
  | leaf w h =>
    intro c hc; simp [layoutAt] at hc
  | row cs =>
    intro c hc; exact layoutRowChildren_contained x y cs c hc
  | col cs =>
    intro c hc; exact layoutColChildren_contained x y cs c hc

theorem layoutInContainer_tree_contained
    (parentW parentH : Nat) (b : UxBox) (pb : PlacedBox)
    (h : layoutInContainer parentW parentH b = some pb) :
    boxDepth b ≤ layoutMaxDepth ∧
      rectContains { x := 0, y := 0, w := parentW, h := parentH } pb.bounds ∧
      placedListContained { x := 0, y := 0, w := parentW, h := parentH } pb.children := by
  unfold layoutInContainer at h
  dsimp only at h
  split at h
  · rename_i hfit
    injection h with hpb
    subst hpb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
    have hlo := layoutAt_origin 0 0 b
    have houter : rectContains { x := 0, y := 0, w := parentW, h := parentH } (layoutAt 0 0 b).bounds := by
      unfold rectContains; dsimp only; omega
    have htree := layoutAt_tree_contained 0 0 b
    cases hpb_eq : layoutAt 0 0 b with
    | mk bnd ch =>
      have houter' : rectContains { x := 0, y := 0, w := parentW, h := parentH } bnd := by
        simpa [hpb_eq] using houter
      have htree' : placedListContained bnd ch := by
        simpa [hpb_eq, placedTreeContained] using htree
      exact ⟨hfit.1.1, houter', placedListContained_weaken houter' htree'⟩
  · cases h

theorem layoutInContainer_children_contained
    (parentW parentH : Nat) (b : UxBox) (pb : PlacedBox)
    (h : layoutInContainer parentW parentH b = some pb) :
    rectContains { x := 0, y := 0, w := parentW, h := parentH } pb.bounds ∧
      ∀ c, c ∈ pb.children →
        rectContains { x := 0, y := 0, w := parentW, h := parentH } c.bounds := by
  have ht := layoutInContainer_tree_contained parentW parentH b pb h
  refine ⟨ht.2.1, ?_⟩
  intro c hc
  exact rectContains_trans ht.2.1 (by
    unfold layoutInContainer at h
    dsimp only at h
    split at h
    · injection h with hpb
      subst hpb
      exact layoutAt_children_contained 0 0 b c hc
    · cases h)

theorem layoutInContainer_rejects_overflow
    (parentW parentH : Nat) (b : UxBox)
    (h : parentW < (layoutAt 0 0 b).bounds.w ∨ parentH < (layoutAt 0 0 b).bounds.h) :
    layoutInContainer parentW parentH b = none := by
  unfold layoutInContainer
  cases h with
  | inl hw =>
    have hf : decide ((layoutAt 0 0 b).bounds.w ≤ parentW) = false := decide_eq_false (by omega)
    simp [hf]
  | inr hh =>
    have hf : decide ((layoutAt 0 0 b).bounds.h ≤ parentH) = false := decide_eq_false (by omega)
    simp [hf]

theorem layoutInContainer_rejects_deep_tree
    (parentW parentH : Nat) (b : UxBox)
    (h : layoutMaxDepth < boxDepth b) :
    layoutInContainer parentW parentH b = none := by
  unfold layoutInContainer
  have hf : decide (boxDepth b ≤ layoutMaxDepth) = false := decide_eq_false (by omega)
  simp [hf]

def expandHitSlopTo48dp (rect : Rect) (dpiScale : Nat) : Rect :=
  let effScale := if dpiScale = 0 then 1 else dpiScale
  let minPx := minTouchTargetDp * effScale
  let newW := maxNat rect.w minPx
  let newH := maxNat rect.h minPx
  let padLeft := (newW - rect.w) / 2
  let padTop := (newH - rect.h) / 2
  { x := rect.x - padLeft
    y := rect.y - padTop
    w := newW
    h := newH }

def pointInRect (px py : Nat) (r : Rect) : Bool :=
  decide (r.x ≤ px ∧ px < r.x + r.w ∧ r.y ≤ py ∧ py < r.y + r.h)

def arbitrateVisualFirst (idx : Nat) : List Rect → Nat → Nat → Option Nat
  | [], _, _ => none
  | r :: rest, px, py =>
    if pointInRect px py r then
      some idx
    else
      arbitrateVisualFirst (idx + 1) rest px py

theorem arbitrateVisualFirst_winner_contains_point
    (idx : Nat) (rs : List Rect) (px py winner : Nat)
    (h : arbitrateVisualFirst idx rs px py = some winner) :
    ∃ r, rs[winner - idx]? = some r ∧ pointInRect px py r = true := by
  induction rs generalizing idx with
  | nil => simp [arbitrateVisualFirst] at h
  | cons r rest ih =>
    unfold arbitrateVisualFirst at h
    split at h
    · rename_i hhit
      injection h with hw
      subst hw
      exact ⟨r, by simp, hhit⟩
    · rename_i hmiss
      obtain ⟨r', hr', hp'⟩ := ih (idx + 1) h
      have hgt : idx < winner := by
        have hge : ∀ (k : Nat) (l : List Rect) (w : Nat), arbitrateVisualFirst k l px py = some w → k ≤ w := by
          intro k l
          induction l generalizing k with
          | nil => intro w hf; simp [arbitrateVisualFirst] at hf
          | cons a tl ihl =>
            intro w hf
            unfold arbitrateVisualFirst at hf
            split at hf
            · injection hf with heq; omega
            · have := ihl (k + 1) w hf; omega
        have := hge (idx + 1) rest winner h
        omega
      refine ⟨r', ?_, hp'⟩
      have hsub : winner - idx = (winner - (idx + 1)) + 1 := by omega
      rw [hsub]
      exact hr'

theorem expandHitSlopTo48dp_meets_floor (rect : Rect) (dpiScale : Nat) :
    let effScale := if dpiScale = 0 then 1 else dpiScale
    minTouchTargetDp * effScale ≤ (expandHitSlopTo48dp rect dpiScale).w ∧
      minTouchTargetDp * effScale ≤ (expandHitSlopTo48dp rect dpiScale).h := by
  unfold expandHitSlopTo48dp
  exact ⟨maxNat_ge_right _ _, maxNat_ge_right _ _⟩

theorem expandHitSlopTo48dp_never_collapses_zero_scale (rect : Rect) :
    minTouchTargetDp ≤ (expandHitSlopTo48dp rect 0).w ∧
      minTouchTargetDp ≤ (expandHitSlopTo48dp rect 0).h := by
  have h := expandHitSlopTo48dp_meets_floor rect 0
  simpa using h

theorem expandHitSlopTo48dp_contains_visual (rect : Rect) (dpiScale : Nat) :
    rectContains (expandHitSlopTo48dp rect dpiScale) rect := by
  unfold expandHitSlopTo48dp rectContains
  dsimp only
  have hw := maxNat_ge_left rect.w (minTouchTargetDp * if dpiScale = 0 then 1 else dpiScale)
  have hh := maxNat_ge_left rect.h (minTouchTargetDp * if dpiScale = 0 then 1 else dpiScale)
  omega

theorem expandHitSlopTo48dp_idempotent_when_compliant
    (rect : Rect) (dpiScale : Nat)
    (hpos : 0 < dpiScale)
    (hw : minTouchTargetDp * dpiScale ≤ rect.w)
    (hh : minTouchTargetDp * dpiScale ≤ rect.h) :
    expandHitSlopTo48dp rect dpiScale = rect := by
  cases rect with
  | mk x y w h =>
    have hnz : dpiScale ≠ 0 := by omega
    unfold expandHitSlopTo48dp maxNat
    dsimp only
    simp [hnz, hw, hh]

theorem witness_hit_slop_icon_24dp_2x :
    let icon : Rect := { x := 100, y := 100, w := 48, h := 48 }
    let expanded := expandHitSlopTo48dp icon 2
    expanded = { x := 76, y := 76, w := 96, h := 96 } ∧
      minTouchTargetDp * 2 ≤ expanded.w ∧
      minTouchTargetDp * 2 ≤ expanded.h := by
  decide

theorem witness_row_layout_fits_and_non_overlapping :
    let toolbar := UxBox.row [UxBox.leaf 48 48, UxBox.leaf 120 48, UxBox.leaf 48 48]
    (layoutInContainer 360 64 toolbar).isSome = true ∧
      (layoutAt 0 0 toolbar).bounds = { x := 0, y := 0, w := 216, h := 48 } := by
  decide

def clampLuminance (l : Nat) : Nat :=
  min l maxLuminance

def srgbByteToLinearScaled (c : Nat) : Nat :=
  let v := min c 255
  if v ≤ 10 then
    (v * 10000) / (255 * 1292 / 100)
  else
    let num := v * 1000 + 14025
    let den := 269025
    let base := (num * 10000) / den
    min maxLuminance ((base * base) / 10000)

def computeRelativeLuminance (r g b : Nat) : Nat :=
  min maxLuminance
    ((lumWeightR * srgbByteToLinearScaled r +
      lumWeightG * srgbByteToLinearScaled g +
      lumWeightB * srgbByteToLinearScaled b) / maxLuminance)

theorem lum_weights_sum_10000 :
    lumWeightR + lumWeightG + lumWeightB = maxLuminance := by
  decide

theorem computeRelativeLuminance_bounded (r g b : Nat) :
    computeRelativeLuminance r g b ≤ maxLuminance := by
  exact Nat.min_le_left _ _

def meetsWcagAA_Text (l1 l2 : Nat) : Bool :=
  let a := clampLuminance l1
  let b := clampLuminance l2
  (max a b + wcagOffset) * 10 ≥ 45 * (min a b + wcagOffset)

def meetsWcagAA_Ui (l1 l2 : Nat) : Bool :=
  let a := clampLuminance l1
  let b := clampLuminance l2
  (max a b + wcagOffset) * 10 ≥ 30 * (min a b + wcagOffset)

def privacyHaloPasses (dotL haloL : Nat) : Bool :=
  let a := clampLuminance dotL
  let b := clampLuminance haloL
  (max a b + wcagOffset) * 10 ≥ privacyHaloMinRatioX10 * (min a b + wcagOffset)

def resolveAccessibleInk (bgL candidateInkL : Nat) : Nat :=
  let bg := clampLuminance bgL
  let cand := clampLuminance candidateInkL
  if meetsWcagAA_Text bg cand then
    cand
  else if bg ≤ wcagBwCrossover then
    maxLuminance
  else
    0

structure DynamicPalette where
  surfaceL : Nat
  onSurfaceL : Nat
  accentL : Nat
  onAccentL : Nat
  deriving DecidableEq

def resolveDynamicPalette (surfaceL candidateOnSurfaceL accentL candidateOnAccentL : Nat) : DynamicPalette :=
  let sL := clampLuminance surfaceL
  let rawAL := clampLuminance accentL
  let aL := if meetsWcagAA_Ui sL rawAL then rawAL else resolveAccessibleInk sL rawAL
  { surfaceL := sL
    onSurfaceL := resolveAccessibleInk sL candidateOnSurfaceL
    accentL := aL
    onAccentL := resolveAccessibleInk aL candidateOnAccentL }

theorem clampLuminance_bounded (l : Nat) : clampLuminance l ≤ maxLuminance := by
  exact Nat.min_le_right l maxLuminance

theorem clampLuminance_eq_self (l : Nat) (h : l ≤ maxLuminance) : clampLuminance l = l := by
  exact Nat.min_eq_left h

theorem meetsWcagAA_Text_symm (l1 l2 : Nat) :
    meetsWcagAA_Text l1 l2 = meetsWcagAA_Text l2 l1 := by
  unfold meetsWcagAA_Text
  dsimp only
  rw [Nat.max_comm, Nat.min_comm]

theorem meetsWcagAA_Ui_symm (l1 l2 : Nat) :
    meetsWcagAA_Ui l1 l2 = meetsWcagAA_Ui l2 l1 := by
  unfold meetsWcagAA_Ui
  dsimp only
  rw [Nat.max_comm, Nat.min_comm]

theorem privacyHaloPasses_eq_ui (l1 l2 : Nat) :
    privacyHaloPasses l1 l2 = meetsWcagAA_Ui l1 l2 := by
  rfl

theorem meetsWcagAA_Text_implies_Ui (l1 l2 : Nat) (h : meetsWcagAA_Text l1 l2 = true) :
    meetsWcagAA_Ui l1 l2 = true := by
  unfold meetsWcagAA_Text at h
  unfold meetsWcagAA_Ui
  have hge := of_decide_eq_true h
  have hmono : 30 * (min (clampLuminance l1) (clampLuminance l2) + wcagOffset) ≤
      45 * (min (clampLuminance l1) (clampLuminance l2) + wcagOffset) :=
    Nat.mul_le_mul_right _ (by decide)
  exact decide_eq_true (Nat.le_trans hmono hge)

theorem wcag_black_passes_iff (bgL : Nat) (h : bgL ≤ maxLuminance) :
    meetsWcagAA_Text bgL 0 = true ↔ 1750 ≤ bgL := by
  have hb := clampLuminance_eq_self bgL h
  have h0 : clampLuminance 0 = 0 := by decide
  unfold meetsWcagAA_Text wcagOffset
  dsimp only
  rw [hb, h0, Nat.max_zero, Nat.min_zero]
  constructor
  · intro hp
    have hge := of_decide_eq_true hp
    omega
  · intro hge
    exact decide_eq_true (by omega)

theorem wcag_white_passes_iff (bgL : Nat) (h : bgL ≤ maxLuminance) :
    meetsWcagAA_Text bgL maxLuminance = true ↔ bgL ≤ 1833 := by
  have hb := clampLuminance_eq_self bgL h
  have hw : clampLuminance maxLuminance = 10000 := by decide
  unfold meetsWcagAA_Text wcagOffset
  dsimp only
  rw [hb, hw]
  have hmax : max bgL 10000 = 10000 := Nat.max_eq_right h
  have hmin : min bgL 10000 = bgL := Nat.min_eq_left h
  rw [hmax, hmin]
  constructor
  · intro hp
    have hge := of_decide_eq_true hp
    omega
  · intro hle
    exact decide_eq_true (by omega)

theorem wcag_dual_pass_band (bgL : Nat) (hlo : 1750 ≤ bgL) (hhi : bgL ≤ 1833) :
    meetsWcagAA_Text bgL 0 = true ∧ meetsWcagAA_Text bgL maxLuminance = true := by
  have hle : bgL ≤ maxLuminance := by unfold maxLuminance; omega
  exact ⟨(wcag_black_passes_iff bgL hle).mpr hlo, (wcag_white_passes_iff bgL hle).mpr hhi⟩

theorem wcag_black_or_white_universal (bgL : Nat) (h : bgL ≤ maxLuminance) :
    meetsWcagAA_Text bgL 0 = true ∨ meetsWcagAA_Text bgL maxLuminance = true := by
  by_cases h1 : 1750 ≤ bgL
  · left; exact (wcag_black_passes_iff bgL h).mpr h1
  · right; exact (wcag_white_passes_iff bgL h).mpr (by omega)

theorem resolveAccessibleInk_bounded (bgL candidateInkL : Nat) :
    resolveAccessibleInk bgL candidateInkL ≤ maxLuminance := by
  unfold resolveAccessibleInk
  dsimp only
  split
  · exact clampLuminance_bounded candidateInkL
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem resolveAccessibleInk_universal (bgL candidateInkL : Nat) :
    meetsWcagAA_Text (clampLuminance bgL) (resolveAccessibleInk bgL candidateInkL) = true := by
  have hbg := clampLuminance_bounded bgL
  unfold resolveAccessibleInk
  dsimp only
  split
  · assumption
  · split
    · rename_i hle
      exact (wcag_white_passes_iff (clampLuminance bgL) hbg).mpr (by unfold wcagBwCrossover at hle; omega)
    · rename_i hgt
      exact (wcag_black_passes_iff (clampLuminance bgL) hbg).mpr (by unfold wcagBwCrossover at hgt; omega)

theorem resolveAccessibleInk_preserves_compliant
    (bgL candidateInkL : Nat)
    (hCand : candidateInkL ≤ maxLuminance)
    (h : meetsWcagAA_Text bgL candidateInkL = true) :
    resolveAccessibleInk bgL candidateInkL = candidateInkL := by
  unfold resolveAccessibleInk
  dsimp only
  have hce : clampLuminance candidateInkL = candidateInkL := clampLuminance_eq_self candidateInkL hCand
  have hme : meetsWcagAA_Text (clampLuminance bgL) (clampLuminance candidateInkL) = true := by
    unfold meetsWcagAA_Text at h ⊢
    dsimp only at h ⊢
    rw [clampLuminance_eq_self _ (clampLuminance_bounded _), clampLuminance_eq_self _ (clampLuminance_bounded _)]
    exact h
  rw [ite_eq_left hme, hce]

theorem resolveAccessibleInk_ui_universal (bgL candidateInkL : Nat) :
    meetsWcagAA_Ui (clampLuminance bgL) (resolveAccessibleInk bgL candidateInkL) = true := by
  exact meetsWcagAA_Text_implies_Ui _ _ (resolveAccessibleInk_universal bgL candidateInkL)

theorem resolveDynamicPalette_accessible
    (surfaceL candidateOnSurfaceL accentL candidateOnAccentL : Nat) :
    let p := resolveDynamicPalette surfaceL candidateOnSurfaceL accentL candidateOnAccentL
    p.surfaceL ≤ maxLuminance ∧
      p.onSurfaceL ≤ maxLuminance ∧
      p.accentL ≤ maxLuminance ∧
      p.onAccentL ≤ maxLuminance ∧
      meetsWcagAA_Text p.surfaceL p.onSurfaceL = true ∧
      meetsWcagAA_Text p.accentL p.onAccentL = true ∧
      meetsWcagAA_Ui p.surfaceL p.accentL = true := by
  dsimp only [resolveDynamicPalette]
  have hs := clampLuminance_bounded surfaceL
  have hcs : clampLuminance (clampLuminance surfaceL) = clampLuminance surfaceL :=
    clampLuminance_eq_self _ hs
  have ha : (if meetsWcagAA_Ui (clampLuminance surfaceL) (clampLuminance accentL) then clampLuminance accentL else resolveAccessibleInk (clampLuminance surfaceL) (clampLuminance accentL)) ≤ maxLuminance := by
    split
    · exact clampLuminance_bounded accentL
    · exact resolveAccessibleInk_bounded _ _
  have hca : clampLuminance (if meetsWcagAA_Ui (clampLuminance surfaceL) (clampLuminance accentL) then clampLuminance accentL else resolveAccessibleInk (clampLuminance surfaceL) (clampLuminance accentL)) =
      (if meetsWcagAA_Ui (clampLuminance surfaceL) (clampLuminance accentL) then clampLuminance accentL else resolveAccessibleInk (clampLuminance surfaceL) (clampLuminance accentL)) :=
    clampLuminance_eq_self _ ha
  refine ⟨hs, resolveAccessibleInk_bounded _ _, ha, resolveAccessibleInk_bounded _ _, ?_, ?_, ?_⟩
  · have := resolveAccessibleInk_universal (clampLuminance surfaceL) candidateOnSurfaceL
    rwa [hcs] at this
  · have := resolveAccessibleInk_universal (if meetsWcagAA_Ui (clampLuminance surfaceL) (clampLuminance accentL) then clampLuminance accentL else resolveAccessibleInk (clampLuminance surfaceL) (clampLuminance accentL)) candidateOnAccentL
    rwa [hca] at this
  · split
    · assumption
    · have := resolveAccessibleInk_ui_universal (clampLuminance surfaceL) (clampLuminance accentL)
      rwa [hcs] at this

theorem witness_out_of_gamut_clamped :
    resolveAccessibleInk 0 50000 ≤ maxLuminance ∧
      resolveAccessibleInk 0 50000 = 10000 := by
  decide

theorem witness_crossover_1750_picks_white :
    resolveAccessibleInk 1750 1750 = 10000 ∧
      meetsWcagAA_Text 1750 10000 = true := by
  decide

theorem witness_pastel_contrast_fail :
    meetsWcagAA_Text 6000 3500 = false := by
  decide

theorem witness_pastel_contrast_fixed :
    resolveAccessibleInk 6000 3500 = 0 ∧
      meetsWcagAA_Text 6000 (resolveAccessibleInk 6000 3500) = true := by
  decide

theorem witness_crossover_1800 :
    meetsWcagAA_Text 1800 0 = true ∧
      meetsWcagAA_Text 1800 maxLuminance = true := by
  decide

structure NavStack64 where
  rootDest : BitVec 32
  entries : List (BitVec 32)
  stackGen : BitVec 64
  deriving DecidableEq

structure PredictiveBackSession64 where
  active : Bool
  progressPermille : BitVec 32
  scalePermille : BitVec 32
  previewStartGen : BitVec 64
  nav : NavStack64
  deriving DecidableEq

def maxNavDepth64 : Nat := 32

def navPush64 (stack : NavStack64) (dest : BitVec 32) : Option NavStack64 :=
  if stack.entries.length ≥ maxNavDepth64 then
    none
  else
    some
      { rootDest := stack.rootDest
        entries := stack.entries ++ [dest]
        stackGen := stack.stackGen + BitVec.ofNat 64 1 }

def navPop64 (stack : NavStack64) : NavStack64 :=
  if stack.entries.isEmpty then
    stack
  else
    { rootDest := stack.rootDest
      entries := stack.entries.dropLast
      stackGen := stack.stackGen + BitVec.ofNat 64 1 }

def beginEdgeBack64 (nav : NavStack64) : PredictiveBackSession64 :=
  { active := true
    progressPermille := BitVec.ofNat 32 0
    scalePermille := BitVec.ofNat 32 previewMaxScalePermille
    previewStartGen := nav.stackGen
    nav := nav }

def updateEdgeBack64 (sess : PredictiveBackSession64) (progress : BitVec 32) : PredictiveBackSession64 :=
  if !sess.active then
    sess
  else
    let p := if progress.toNat > previewMaxScalePermille then BitVec.ofNat 32 previewMaxScalePermille else progress
    { sess with
      progressPermille := p
      scalePermille := BitVec.ofNat 32 (previewScalePermille p.toNat) }

def commitEdgeBackAgainstLive64 (sess : PredictiveBackSession64) (liveNav : NavStack64) (flingVel : Int) : NavStack64 :=
  if !sess.active then
    liveNav
  else if liveNav.stackGen != sess.previewStartGen then
    liveNav
  else if flingVel ≤ defaultCancelVelocityThreshold then
    liveNav
  else if sess.progressPermille.toNat ≥ defaultCommitThresholdPermille || flingVel ≥ defaultFlingVelocityThreshold then
    navPop64 liveNav
  else
    liveNav

theorem commitEdgeBackAgainstLive64_rejects_stale_toctou
    (sess : PredictiveBackSession64) (liveNav : NavStack64) (flingVel : Int)
    (hStale : liveNav.stackGen ≠ sess.previewStartGen) :
    commitEdgeBackAgainstLive64 sess liveNav flingVel = liveNav := by
  unfold commitEdgeBackAgainstLive64
  by_cases hAct : sess.active
  · simp [hAct, hStale]
  · simp [hAct]

theorem witness_shell_nav_toctou_exploit_rejected :
    let nav0 : NavStack64 := { rootDest := BitVec.ofNat 32 1, entries := [BitVec.ofNat 32 2], stackGen := BitVec.ofNat 64 1 }
    let sess := updateEdgeBack64 (beginEdgeBack64 nav0) (BitVec.ofNat 32 500)
    (match navPush64 nav0 (BitVec.ofNat 32 3) with
     | none => false
     | some liveNav =>
       commitEdgeBackAgainstLive64 sess liveNav 800 == liveNav && liveNav.entries.length == 2) = true := by
  decide

end BraceUx
