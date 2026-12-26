set_option autoImplicit false

namespace BraceKernel

abbrev Pa := Nat
abbrev VSpaceId := Nat
abbrev CapId := Nat

structure FrameMeta where
  refs : Nat
  allocated : Bool
  reserved : Bool
deriving DecidableEq, Repr

structure FrameState where
  frames : Pa → FrameMeta
  totalFrames : Nat
  freeCount : Nat
  totalRefs : Nat
  maxRefs : Nat := 4294967295

def setFrame (f : Pa → FrameMeta) (pa : Pa) (m : FrameMeta) : Pa → FrameMeta :=
  fun p => if p = pa then m else f p

theorem setFrame_self (f : Pa → FrameMeta) (pa : Pa) (m : FrameMeta) :
    setFrame f pa m pa = m := by
  unfold setFrame
  simp

theorem setFrame_ne (f : Pa → FrameMeta) (pa p : Pa) (m : FrameMeta) (h : p ≠ pa) :
    setFrame f pa m p = f p := by
  unfold setFrame
  simp [h]

def isFreeFlag (m : FrameMeta) : Nat :=
  if !m.reserved && !m.allocated then 1 else 0

def isAllocFlag (m : FrameMeta) : Nat :=
  if !m.reserved && m.allocated then 1 else 0

def isResFlag (m : FrameMeta) : Nat :=
  if m.reserved then 1 else 0

def countFree (f : Pa → FrameMeta) : Nat → Nat
  | 0 => 0
  | n + 1 => countFree f n + isFreeFlag (f n)

def countAllocated (f : Pa → FrameMeta) : Nat → Nat
  | 0 => 0
  | n + 1 => countAllocated f n + isAllocFlag (f n)

def countReserved (f : Pa → FrameMeta) : Nat → Nat
  | 0 => 0
  | n + 1 => countReserved f n + isResFlag (f n)

def countRefs (f : Pa → FrameMeta) : Nat → Nat
  | 0 => 0
  | n + 1 => countRefs f n + (f n).refs

theorem flags_sum_one (m : FrameMeta) :
    isFreeFlag m + isAllocFlag m + isResFlag m = 1 := by
  unfold isFreeFlag isAllocFlag isResFlag
  cases m.reserved <;> cases m.allocated <;> rfl

theorem countFree_add_allocated_add_reserved (f : Pa → FrameMeta) :
    ∀ n : Nat, countFree f n + countAllocated f n + countReserved f n = n
  | 0 => rfl
  | n + 1 => by
      have ih := countFree_add_allocated_add_reserved f n
      have hf := flags_sum_one (f n)
      simp only [countFree, countAllocated, countReserved]
      omega

theorem countFree_set_ge (f : Pa → FrameMeta) (pa : Pa) (m : FrameMeta) :
    ∀ n : Nat, n ≤ pa → countFree (setFrame f pa m) n = countFree f n
  | 0, _ => rfl
  | n + 1, hle => by
      have hne : n ≠ pa := by omega
      simp only [countFree, setFrame_ne f pa n m hne]
      rw [countFree_set_ge f pa m n (by omega)]

theorem countFree_set_eq (f : Pa → FrameMeta) (pa : Pa) (m : FrameMeta) :
    ∀ n : Nat, pa < n →
      countFree (setFrame f pa m) n + isFreeFlag (f pa) =
      countFree f n + isFreeFlag m
  | 0, h => absurd h (Nat.not_lt_zero pa)
  | n + 1, h => by
      by_cases heq : n = pa
      · rw [heq]
        simp only [countFree, setFrame_self, countFree_set_ge f pa m pa (Nat.le_refl pa)]
        omega
      · simp only [countFree, setFrame_ne f pa n m heq]
        have hlt : pa < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm heq)
        have ih := countFree_set_eq f pa m n hlt
        omega

theorem countRefs_set_ge (f : Pa → FrameMeta) (pa : Pa) (m : FrameMeta) :
    ∀ n : Nat, n ≤ pa → countRefs (setFrame f pa m) n = countRefs f n
  | 0, _ => rfl
  | n + 1, hle => by
      have hne : n ≠ pa := by omega
      simp only [countRefs, setFrame_ne f pa n m hne]
      rw [countRefs_set_ge f pa m n (by omega)]

theorem countRefs_set_eq (f : Pa → FrameMeta) (pa : Pa) (m : FrameMeta) :
    ∀ n : Nat, pa < n →
      countRefs (setFrame f pa m) n + (f pa).refs = countRefs f n + m.refs
  | 0, h => absurd h (Nat.not_lt_zero pa)
  | n + 1, h => by
      by_cases heq : n = pa
      · rw [heq]
        simp only [countRefs, setFrame_self, countRefs_set_ge f pa m pa (Nat.le_refl pa)]
        omega
      · simp only [countRefs, setFrame_ne f pa n m heq]
        have hlt : pa < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm heq)
        have ih := countRefs_set_eq f pa m n hlt
        omega

structure FrameInv (s : FrameState) : Prop where
  refsOnlyAllocated : ∀ p : Pa, (s.frames p).refs > 0 → (s.frames p).allocated = true
  refsBounded : ∀ p : Pa, (s.frames p).refs ≤ s.maxRefs
  reservedNeverAllocated : ∀ p : Pa, (s.frames p).reserved = true → (s.frames p).allocated = false
  oobNeverAllocated : ∀ p : Pa, p ≥ s.totalFrames → (s.frames p).allocated = false ∧ (s.frames p).refs = 0
  freeCountExact : s.freeCount = countFree s.frames s.totalFrames
  totalRefsExact : s.totalRefs = countRefs s.frames s.totalFrames

def isFree (s : FrameState) (pa : Pa) : Bool :=
  (pa < s.totalFrames) && !(s.frames pa).reserved && !(s.frames pa).allocated && ((s.frames pa).refs == 0)

def useFrame (s : FrameState) (pa : Pa) : Prop :=
  pa < s.totalFrames ∧ (s.frames pa).reserved = false ∧ (s.frames pa).allocated = true ∧ (s.frames pa).refs > 0

def allocFrame (s : FrameState) (pa : Pa) : Option FrameState :=
  if isFree s pa && (s.freeCount > 0) then
    some {
      frames := setFrame s.frames pa { refs := 0, allocated := true, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount - 1
      totalRefs := s.totalRefs
      maxRefs := s.maxRefs
    }
  else
    none

def retainFrame (s : FrameState) (pa : Pa) : Option FrameState :=
  if (pa < s.totalFrames) && !(s.frames pa).reserved && (s.frames pa).allocated && ((s.frames pa).refs < s.maxRefs) then
    some {
      frames := setFrame s.frames pa { refs := (s.frames pa).refs + 1, allocated := true, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount
      totalRefs := s.totalRefs + 1
      maxRefs := s.maxRefs
    }
  else
    none

def releaseFrame (s : FrameState) (pa : Pa) : Option FrameState :=
  if (pa < s.totalFrames) && !(s.frames pa).reserved && (s.frames pa).allocated && ((s.frames pa).refs > 0) && (s.totalRefs > 0) then
    some {
      frames := setFrame s.frames pa { refs := (s.frames pa).refs - 1, allocated := true, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount
      totalRefs := s.totalRefs - 1
      maxRefs := s.maxRefs
    }
  else
    none

def freeFrame (s : FrameState) (pa : Pa) : Option FrameState :=
  if (pa < s.totalFrames) && !(s.frames pa).reserved && (s.frames pa).allocated && ((s.frames pa).refs == 0) then
    some {
      frames := setFrame s.frames pa { refs := 0, allocated := false, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount + 1
      totalRefs := s.totalRefs
      maxRefs := s.maxRefs
    }
  else
    none

theorem frame_pool_conservation (s : FrameState) (hinv : FrameInv s) :
    s.freeCount + countAllocated s.frames s.totalFrames + countReserved s.frames s.totalFrames = s.totalFrames := by
  rw [hinv.freeCountExact]
  exact countFree_add_allocated_add_reserved s.frames s.totalFrames

theorem allocFrame_requires_free (s s' : FrameState) (pa : Pa)
    (h : allocFrame s pa = some s') :
    isFree s pa = true ∧ s.freeCount > 0 ∧
    s' = {
      frames := setFrame s.frames pa { refs := 0, allocated := true, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount - 1
      totalRefs := s.totalRefs
      maxRefs := s.maxRefs
    } := by
  unfold allocFrame at h
  split at h
  · rename_i hg
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact ⟨hg.1, hg.2, rfl⟩
  · cases h

theorem allocFrame_rejects_zero_freeCount (s : FrameState) (pa : Pa)
    (hz : s.freeCount = 0) : allocFrame s pa = none := by
  unfold allocFrame
  simp [hz]

theorem retainFrame_inv_eq (s s' : FrameState) (pa : Pa)
    (h : retainFrame s pa = some s') :
    pa < s.totalFrames ∧ (s.frames pa).reserved = false ∧ (s.frames pa).allocated = true ∧
    (s.frames pa).refs < s.maxRefs ∧
    s' = {
      frames := setFrame s.frames pa { refs := (s.frames pa).refs + 1, allocated := true, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount
      totalRefs := s.totalRefs + 1
      maxRefs := s.maxRefs
    } := by
  unfold retainFrame at h
  split at h
  · rename_i hg
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    exact ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2, rfl⟩
  · cases h

theorem retainFrame_rejects_overflow (s : FrameState) (pa : Pa)
    (hfull : (s.frames pa).refs ≥ s.maxRefs) : retainFrame s pa = none := by
  unfold retainFrame
  have hlt : ¬((s.frames pa).refs < s.maxRefs) := Nat.not_lt_of_ge hfull
  simp [hlt]

theorem releaseFrame_inv_eq (s s' : FrameState) (pa : Pa)
    (h : releaseFrame s pa = some s') :
    pa < s.totalFrames ∧ (s.frames pa).reserved = false ∧ (s.frames pa).allocated = true ∧
    (s.frames pa).refs > 0 ∧ s.totalRefs > 0 ∧
    s' = {
      frames := setFrame s.frames pa { refs := (s.frames pa).refs - 1, allocated := true, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount
      totalRefs := s.totalRefs - 1
      maxRefs := s.maxRefs
    } := by
  unfold releaseFrame at h
  split at h
  · rename_i hg
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2, rfl⟩
  · cases h

theorem releaseFrame_rejects_zero_totalRefs (s : FrameState) (pa : Pa)
    (hz : s.totalRefs = 0) : releaseFrame s pa = none := by
  unfold releaseFrame
  simp [hz]

theorem freeFrame_inv_eq (s s' : FrameState) (pa : Pa)
    (h : freeFrame s pa = some s') :
    pa < s.totalFrames ∧ (s.frames pa).reserved = false ∧ (s.frames pa).allocated = true ∧
    (s.frames pa).refs = 0 ∧
    s' = {
      frames := setFrame s.frames pa { refs := 0, allocated := false, reserved := false }
      totalFrames := s.totalFrames
      freeCount := s.freeCount + 1
      totalRefs := s.totalRefs
      maxRefs := s.maxRefs
    } := by
  unfold freeFrame at h
  split at h
  · rename_i hg
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hg
    exact ⟨hg.1.1.1, hg.1.1.2, hg.1.2, hg.2, rfl⟩
  · cases h

theorem allocFrame_rejects_reserved (s : FrameState) (pa : Pa)
    (hres : (s.frames pa).reserved = true) : allocFrame s pa = none := by
  unfold allocFrame isFree
  simp [hres]

theorem freeFrame_rejects_reserved (s : FrameState) (pa : Pa)
    (hres : (s.frames pa).reserved = true) : freeFrame s pa = none := by
  unfold freeFrame
  simp [hres]

theorem retainFrame_rejects_reserved (s : FrameState) (pa : Pa)
    (hres : (s.frames pa).reserved = true) : retainFrame s pa = none := by
  unfold retainFrame
  simp [hres]

theorem allocFrame_preserves_reserved_disjoint (s s' : FrameState) (pa : Pa)
    (hinv : FrameInv s) (h : allocFrame s pa = some s') :
    ∀ p : Pa, (s.frames p).reserved = true →
      (s'.frames p).reserved = true ∧ (s'.frames p).allocated = false ∧ (s'.frames p).refs = 0 := by
  rcases allocFrame_requires_free s s' pa h with ⟨hf, _, hs⟩
  subst hs
  intro p hres
  have hne : p ≠ pa := by
    intro heq
    rw [heq] at hres
    unfold isFree at hf
    simp [hres] at hf
  have hnotalloc := hinv.reservedNeverAllocated p hres
  have hzero : (s.frames p).refs = 0 := by
    cases hrz : (s.frames p).refs with
    | zero => rfl
    | succ k =>
        have ha := hinv.refsOnlyAllocated p (by omega)
        rw [hnotalloc] at ha
        cases ha
  simp [setFrame_ne _ _ _ _ hne, hres, hnotalloc, hzero]

theorem freeFrame_rejects_live_refs (s : FrameState) (pa : Pa)
    (hpos : (s.frames pa).refs > 0) : freeFrame s pa = none := by
  unfold freeFrame
  have hne : ((s.frames pa).refs == 0) = false := by
    cases h : (s.frames pa).refs with
    | zero => omega
    | succ k => rfl
  simp [hne]

theorem freeFrame_rejects_double_free (s s' : FrameState) (pa : Pa)
    (h : freeFrame s pa = some s') : freeFrame s' pa = none := by
  rcases freeFrame_inv_eq s s' pa h with ⟨_, _, _, _, hs⟩
  subst hs
  unfold freeFrame
  simp [setFrame_self]

theorem freeFrame_disables_use (s s' : FrameState) (pa : Pa)
    (h : freeFrame s pa = some s') : ¬ useFrame s' pa := by
  rcases freeFrame_inv_eq s s' pa h with ⟨_, _, _, _, hs⟩
  subst hs
  unfold useFrame
  simp [setFrame_self]

theorem retainFrame_rejects_free (s : FrameState) (pa : Pa)
    (hfree : (s.frames pa).allocated = false) : retainFrame s pa = none := by
  unfold retainFrame
  simp [hfree]

theorem releaseFrame_rejects_zero (s : FrameState) (pa : Pa)
    (hz : (s.frames pa).refs = 0) : releaseFrame s pa = none := by
  unfold releaseFrame
  simp [hz]

theorem release_to_zero_disables_use (s s' : FrameState) (pa : Pa)
    (hone : (s.frames pa).refs = 1) (h : releaseFrame s pa = some s') :
    ¬ useFrame s' pa := by
  rcases releaseFrame_inv_eq s s' pa h with ⟨_, _, _, _, _, hs⟩
  subst hs
  unfold useFrame
  simp [setFrame_self, hone]

theorem allocFrame_freeCount_pos (s s' : FrameState) (pa : Pa)
    (_hinv : FrameInv s) (h : allocFrame s pa = some s') : s.freeCount > 0 := by
  exact (allocFrame_requires_free s s' pa h).2.1

theorem allocFrame_preserves_inv (s s' : FrameState) (pa : Pa)
    (hinv : FrameInv s) (h : allocFrame s pa = some s') : FrameInv s' := by
  rcases allocFrame_requires_free s s' pa h with ⟨hf, _, hs⟩
  subst hs
  unfold isFree at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hf
  rcases hf with ⟨⟨⟨hlt, hnr⟩, hna⟩, hzr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self] at hp; cases hp
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.refsOnlyAllocated p hp
  · intro p
    dsimp only
    by_cases heq : p = pa
    · rw [heq, setFrame_self]; exact Nat.zero_le _
    · rw [setFrame_ne _ _ _ _ heq]; exact hinv.refsBounded p
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self] at hp; cases hp
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.reservedNeverAllocated p hp
  · intro p hp
    dsimp only at hp ⊢
    have hne : p ≠ pa := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hp)
    rw [setFrame_ne _ _ _ _ hne]
    exact hinv.oobNeverAllocated p hp
  · dsimp only
    have hcf := countFree_set_eq s.frames pa { refs := 0, allocated := true, reserved := false } s.totalFrames hlt
    have hold : isFreeFlag (s.frames pa) = 1 := by unfold isFreeFlag; simp [hnr, hna]
    have hnew : isFreeFlag { refs := 0, allocated := true, reserved := false } = 0 := rfl
    rw [hold, hnew] at hcf
    have hfc := hinv.freeCountExact
    omega
  · dsimp only
    have hcr := countRefs_set_eq s.frames pa { refs := 0, allocated := true, reserved := false } s.totalFrames hlt
    dsimp only at hcr
    rw [hzr] at hcr
    have htr := hinv.totalRefsExact
    omega

theorem retainFrame_preserves_inv (s s' : FrameState) (pa : Pa)
    (hinv : FrameInv s) (h : retainFrame s pa = some s') : FrameInv s' := by
  rcases retainFrame_inv_eq s s' pa h with ⟨hlt, hnr, hall, hbound, hs⟩
  subst hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self]
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.refsOnlyAllocated p hp
  · intro p
    dsimp only
    by_cases heq : p = pa
    · rw [heq, setFrame_self]; exact Nat.succ_le_of_lt hbound
    · rw [setFrame_ne _ _ _ _ heq]; exact hinv.refsBounded p
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self] at hp; cases hp
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.reservedNeverAllocated p hp
  · intro p hp
    dsimp only at hp ⊢
    have hne : p ≠ pa := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hp)
    rw [setFrame_ne _ _ _ _ hne]
    exact hinv.oobNeverAllocated p hp
  · dsimp only
    have hcf := countFree_set_eq s.frames pa { refs := (s.frames pa).refs + 1, allocated := true, reserved := false } s.totalFrames hlt
    have hold : isFreeFlag (s.frames pa) = 0 := by unfold isFreeFlag; simp [hnr, hall]
    have hnew : isFreeFlag { refs := (s.frames pa).refs + 1, allocated := true, reserved := false } = 0 := rfl
    rw [hold, hnew] at hcf
    have hfc := hinv.freeCountExact
    omega
  · dsimp only
    have hcr := countRefs_set_eq s.frames pa { refs := (s.frames pa).refs + 1, allocated := true, reserved := false } s.totalFrames hlt
    dsimp only at hcr
    have htr := hinv.totalRefsExact
    omega

theorem releaseFrame_preserves_inv (s s' : FrameState) (pa : Pa)
    (hinv : FrameInv s) (h : releaseFrame s pa = some s') : FrameInv s' := by
  rcases releaseFrame_inv_eq s s' pa h with ⟨hlt, hnr, hall, hpos, _, hs⟩
  subst hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self]
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.refsOnlyAllocated p hp
  · intro p
    dsimp only
    by_cases heq : p = pa
    · rw [heq, setFrame_self]; exact Nat.le_trans (Nat.sub_le _ _) (hinv.refsBounded pa)
    · rw [setFrame_ne _ _ _ _ heq]; exact hinv.refsBounded p
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self] at hp; cases hp
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.reservedNeverAllocated p hp
  · intro p hp
    dsimp only at hp ⊢
    have hne : p ≠ pa := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hp)
    rw [setFrame_ne _ _ _ _ hne]
    exact hinv.oobNeverAllocated p hp
  · dsimp only
    have hcf := countFree_set_eq s.frames pa { refs := (s.frames pa).refs - 1, allocated := true, reserved := false } s.totalFrames hlt
    have hold : isFreeFlag (s.frames pa) = 0 := by unfold isFreeFlag; simp [hnr, hall]
    have hnew : isFreeFlag { refs := (s.frames pa).refs - 1, allocated := true, reserved := false } = 0 := rfl
    rw [hold, hnew] at hcf
    have hfc := hinv.freeCountExact
    omega
  · dsimp only
    have hcr := countRefs_set_eq s.frames pa { refs := (s.frames pa).refs - 1, allocated := true, reserved := false } s.totalFrames hlt
    dsimp only at hcr
    have htr := hinv.totalRefsExact
    omega

theorem freeFrame_preserves_inv (s s' : FrameState) (pa : Pa)
    (hinv : FrameInv s) (h : freeFrame s pa = some s') : FrameInv s' := by
  rcases freeFrame_inv_eq s s' pa h with ⟨hlt, hnr, hall, hzr, hs⟩
  subst hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self] at hp; cases hp
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.refsOnlyAllocated p hp
  · intro p
    dsimp only
    by_cases heq : p = pa
    · rw [heq, setFrame_self]; exact Nat.zero_le _
    · rw [setFrame_ne _ _ _ _ heq]; exact hinv.refsBounded p
  · intro p hp
    dsimp only at hp ⊢
    by_cases heq : p = pa
    · rw [heq, setFrame_self] at hp; cases hp
    · rw [setFrame_ne _ _ _ _ heq] at hp ⊢; exact hinv.reservedNeverAllocated p hp
  · intro p hp
    dsimp only at hp ⊢
    have hne : p ≠ pa := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hp)
    rw [setFrame_ne _ _ _ _ hne]
    exact hinv.oobNeverAllocated p hp
  · dsimp only
    have hcf := countFree_set_eq s.frames pa { refs := 0, allocated := false, reserved := false } s.totalFrames hlt
    have hold : isFreeFlag (s.frames pa) = 0 := by unfold isFreeFlag; simp [hnr, hall]
    have hnew : isFreeFlag { refs := 0, allocated := false, reserved := false } = 1 := rfl
    rw [hold, hnew] at hcf
    have hfc := hinv.freeCountExact
    omega
  · dsimp only
    have hcr := countRefs_set_eq s.frames pa { refs := 0, allocated := false, reserved := false } s.totalFrames hlt
    dsimp only at hcr
    rw [hzr] at hcr
    have htr := hinv.totalRefsExact
    omega

def witnessFrameState : FrameState :=
  { frames := fun p =>
      if p = 0 then { refs := 0, allocated := false, reserved := true }
      else { refs := 0, allocated := false, reserved := false }
    totalFrames := 4
    freeCount := 3
    totalRefs := 0
    maxRefs := 4294967295 }

theorem witness_retain_overflow_rejected :
    let full : FrameState := {
      frames := fun p => if p = 1 then { refs := 4294967295, allocated := true, reserved := false }
                         else { refs := 0, allocated := false, reserved := false }
      totalFrames := 4
      freeCount := 3
      totalRefs := 4294967295
      maxRefs := 4294967295
    }
    retainFrame full 1 = none ∧
    allocFrame { full with freeCount := 0 } 2 = none ∧
    releaseFrame { full with totalRefs := 0 } 1 = none := by
  decide

theorem witnessFrameState_inv : FrameInv witnessFrameState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    unfold witnessFrameState at hp
    by_cases h0 : p = 0 <;> simp [h0] at hp
  · intro p
    unfold witnessFrameState
    by_cases h0 : p = 0 <;> simp [h0]
  · intro p hp
    unfold witnessFrameState at hp ⊢
    by_cases h0 : p = 0 <;> simp [h0] at hp ⊢
  · intro p hp
    unfold witnessFrameState at hp ⊢
    dsimp only at hp ⊢
    have h0 : p ≠ 0 := by intro heq; subst heq; cases hp
    simp [h0]
  · decide
  · decide

theorem witness_frame_lifecycle :
    ∃ s1 s2 s3 s4 : FrameState,
      allocFrame witnessFrameState 1 = some s1 ∧
      retainFrame s1 1 = some s2 ∧
      releaseFrame s2 1 = some s3 ∧
      freeFrame s3 1 = some s4 ∧
      s1.freeCount = 2 ∧
      s2.totalRefs = 1 ∧
      s3.totalRefs = 0 ∧
      s4.freeCount = 3 := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure VAddr4 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
deriving DecidableEq, Repr

def validVAddr4B (va : VAddr4) : Bool :=
  (va.l0 < 512) && (va.l1 < 512) && (va.l2 < 512) && (va.l3 < 512)

def validVAddr4 (va : VAddr4) : Prop :=
  va.l0 < 512 ∧ va.l1 < 512 ∧ va.l2 < 512 ∧ va.l3 < 512

def isCanonical48 (rawVa : Nat) : Bool :=
  (rawVa < 0x0000800000000000) ||
  ((0xFFFF800000000000 ≤ rawVa) && (rawVa < 0x10000000000000000))

def decodeVAddr4 (rawVa : Nat) : Option VAddr4 :=
  if (rawVa < 0x0001000000000000) && (rawVa % 4096 == 0) then
    some {
      l0 := (rawVa / (512 * 512 * 512 * 4096)) % 512
      l1 := (rawVa / (512 * 512 * 4096)) % 512
      l2 := (rawVa / (512 * 4096)) % 512
      l3 := (rawVa / 4096) % 512
    }
  else
    none

def encodeVAddr4 (va : VAddr4) : Nat :=
  (((va.l0 * 512 + va.l1) * 512 + va.l2) * 512 + va.l3) * 4096

theorem encodeVAddr4_bound (va : VAddr4) (hv : validVAddr4 va) :
    encodeVAddr4 va < 0x0001000000000000 ∧ encodeVAddr4 va % 4096 = 0 := by
  rcases hv with ⟨h0, h1, h2, h3⟩
  unfold encodeVAddr4
  constructor <;> omega

theorem decode_encode_vaddr4 (va : VAddr4) (hv : validVAddr4 va) :
    decodeVAddr4 (encodeVAddr4 va) = some va := by
  rcases encodeVAddr4_bound va hv with ⟨hb, ha⟩
  rcases hv with ⟨h0, h1, h2, h3⟩
  cases va
  simp only [decodeVAddr4, hb, ha, beq_self_eq_true, Bool.and_true, decide_true, ite_true]
  simp only [encodeVAddr4] at *
  congr 1
  congr 1 <;> omega

theorem encode_decode_vaddr4 (rawVa : Nat) (va : VAddr4)
    (h : decodeVAddr4 rawVa = some va) :
    encodeVAddr4 va = rawVa ∧ validVAddr4 va ∧ rawVa % 4096 = 0 := by
  unfold decodeVAddr4 at h
  split at h
  · rename_i hg
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    rcases hg with ⟨hlt, halign⟩
    refine ⟨?_, ?_, halign⟩
    · unfold encodeVAddr4; dsimp only; omega
    · unfold validVAddr4; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · cases h

theorem decode_rejects_high_and_unaligned :
    decodeVAddr4 0xFFFF000000001000 = none ∧
    decodeVAddr4 0x1001 = none ∧
    isCanonical48 0xFFFF000000001000 = false ∧
    isCanonical48 0xFFFF800000001000 = true := by
  decide

structure PtePerms where
  read : Bool
  write : Bool
  execEl0 : Bool
  execEl1 : Bool
  userAccessible : Bool
deriving DecidableEq, Repr

def wxnOk (p : PtePerms) : Bool :=
  !(p.write && (p.execEl0 || p.execEl1))

inductive AccessMode where
  | el0Read
  | el0Write
  | el0Exec
  | el1Read
  | el1Write
  | el1Exec
deriving DecidableEq, Repr

def permitAccess (pan : Bool) (wxn : Bool) (perms : PtePerms) (mode : AccessMode) : Bool :=
  match mode with
  | .el0Read => perms.userAccessible && perms.read
  | .el0Write => perms.userAccessible && perms.write
  | .el0Exec => perms.userAccessible && perms.execEl0 && (!wxn || !perms.write)
  | .el1Read => perms.read && (!pan || !perms.userAccessible)
  | .el1Write => perms.write && (!pan || !perms.userAccessible)
  | .el1Exec => perms.execEl1 && !perms.userAccessible && (!wxn || !perms.write)

theorem wxn_blocks_rw_exec (pan : Bool) (perms : PtePerms) (hw : perms.write = true) :
    permitAccess pan true perms .el0Exec = false ∧
    permitAccess pan true perms .el1Exec = false := by
  simp [permitAccess, hw]

theorem wxnOk_implies_no_rw_exec (perms : PtePerms) (h : wxnOk perms = true)
    (hw : perms.write = true) :
    perms.execEl0 = false ∧ perms.execEl1 = false := by
  unfold wxnOk at h
  simp [hw] at h
  exact h

theorem pan_blocks_el1_user_rw (wxn : Bool) (perms : PtePerms) (hu : perms.userAccessible = true) :
    permitAccess true wxn perms .el1Read = false ∧
    permitAccess true wxn perms .el1Write = false := by
  simp [permitAccess, hu]

theorem pxn_blocks_el1_exec_user_page (pan wxn : Bool) (perms : PtePerms)
    (hu : perms.userAccessible = true) :
    permitAccess pan wxn perms .el1Exec = false := by
  simp [permitAccess, hu]

inductive PtePhase where
  | invalid
  | live (pa : Pa) (perms : PtePerms)
  | breaking (oldPa : Pa) (dsbIshstDone : Bool) (tlbiDone : Bool) (dsbIshDone : Bool)
  | tlbiQuiesced (oldPa : Pa)
deriving DecidableEq, Repr

structure PtSlot where
  vs : VSpaceId
  va : VAddr4
deriving DecidableEq, Repr

structure PtState where
  entries : PtSlot → PtePhase
  tlbiEpoch : Nat

def ptAccessAllowed (s : PtState) (pan wxn : Bool) (vs : VSpaceId) (va : VAddr4)
    (mode : AccessMode) : Bool :=
  match s.entries ⟨vs, va⟩ with
  | .live _ perms => permitAccess pan wxn perms mode
  | _ => false

theorem ptAccessAllowed_pxn_wxn (s : PtState) (pan : Bool) (vs : VSpaceId) (va : VAddr4)
    (pa : Pa) (perms : PtePerms) (he : s.entries ⟨vs, va⟩ = .live pa perms) :
    (perms.userAccessible = true → ptAccessAllowed s pan true vs va .el1Exec = false) ∧
    (perms.write = true → ptAccessAllowed s pan true vs va .el0Exec = false ∧
                          ptAccessAllowed s pan true vs va .el1Exec = false) := by
  refine ⟨fun hu => ?_, fun hw => ?_⟩
  · unfold ptAccessAllowed; rw [he]; exact pxn_blocks_el1_exec_user_page pan true perms hu
  · unfold ptAccessAllowed; rw [he]; exact wxn_blocks_rw_exec pan perms hw

def setEntry (m : PtSlot → PtePhase) (slot : PtSlot) (ph : PtePhase) : PtSlot → PtePhase :=
  fun k => if k = slot then ph else m k

theorem setEntry_self (m : PtSlot → PtePhase) (slot : PtSlot) (ph : PtePhase) :
    setEntry m slot ph slot = ph := by
  unfold setEntry; simp

theorem setEntry_ne (m : PtSlot → PtePhase) (slot k : PtSlot) (ph : PtePhase) (h : k ≠ slot) :
    setEntry m slot ph k = m k := by
  unfold setEntry; simp [h]

def ptMap (s : PtState) (vs : VSpaceId) (va : VAddr4) (pa : Pa) (perms : PtePerms) : Option PtState :=
  if validVAddr4B va && (s.entries ⟨vs, va⟩ == .invalid) && wxnOk perms then
    some {
      entries := setEntry s.entries ⟨vs, va⟩ (.live pa perms)
      tlbiEpoch := s.tlbiEpoch
    }
  else
    none

def ptBeginBreak (s : PtState) (vs : VSpaceId) (va : VAddr4) : Option PtState :=
  match s.entries ⟨vs, va⟩ with
  | .live oldPa _ =>
      some {
        entries := setEntry s.entries ⟨vs, va⟩ (.breaking oldPa false false false)
        tlbiEpoch := s.tlbiEpoch
      }
  | _ => none

def ptDsbIshst (s : PtState) (vs : VSpaceId) (va : VAddr4) : Option PtState :=
  match s.entries ⟨vs, va⟩ with
  | .breaking oldPa false false false =>
      some {
        entries := setEntry s.entries ⟨vs, va⟩ (.breaking oldPa true false false)
        tlbiEpoch := s.tlbiEpoch
      }
  | _ => none

def ptIssueTlbi (s : PtState) (vs : VSpaceId) (va : VAddr4) : Option PtState :=
  match s.entries ⟨vs, va⟩ with
  | .breaking oldPa true false false =>
      some {
        entries := setEntry s.entries ⟨vs, va⟩ (.breaking oldPa true true false)
        tlbiEpoch := s.tlbiEpoch + 1
      }
  | _ => none

def ptDsbIsh (s : PtState) (vs : VSpaceId) (va : VAddr4) : Option PtState :=
  match s.entries ⟨vs, va⟩ with
  | .breaking oldPa true true false =>
      some {
        entries := setEntry s.entries ⟨vs, va⟩ (.breaking oldPa true true true)
        tlbiEpoch := s.tlbiEpoch
      }
  | _ => none

def ptCompleteTlbi (s : PtState) (vs : VSpaceId) (va : VAddr4) : Option PtState :=
  match s.entries ⟨vs, va⟩ with
  | .breaking oldPa true true true =>
      some {
        entries := setEntry s.entries ⟨vs, va⟩ (.tlbiQuiesced oldPa)
        tlbiEpoch := s.tlbiEpoch
      }
  | _ => none

def ptRemap (s : PtState) (vs : VSpaceId) (va : VAddr4) (newPa : Pa) (perms : PtePerms) : Option PtState :=
  match s.entries ⟨vs, va⟩ with
  | .tlbiQuiesced _ =>
      if validVAddr4B va && wxnOk perms then
        some {
          entries := setEntry s.entries ⟨vs, va⟩ (.live newPa perms)
          tlbiEpoch := s.tlbiEpoch
        }
      else
        none
  | _ => none

def ptUnmap (s : PtState) (vs : VSpaceId) (va : VAddr4) : Option PtState :=
  match s.entries ⟨vs, va⟩ with
  | .tlbiQuiesced _ =>
      some {
        entries := setEntry s.entries ⟨vs, va⟩ .invalid
        tlbiEpoch := s.tlbiEpoch
      }
  | _ => none

theorem ptMap_inv_eq (s s' : PtState) (vs : VSpaceId) (va : VAddr4)
    (pa : Pa) (perms : PtePerms) (h : ptMap s vs va pa perms = some s') :
    validVAddr4B va = true ∧ s.entries ⟨vs, va⟩ = .invalid ∧ wxnOk perms = true ∧
    s' = { entries := setEntry s.entries ⟨vs, va⟩ (.live pa perms), tlbiEpoch := s.tlbiEpoch } := by
  unfold ptMap at h
  split at h
  · rename_i hg
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact ⟨hg.1.1, hg.1.2, hg.2, rfl⟩
  · cases h

theorem ptRemap_inv_eq (s s' : PtState) (vs : VSpaceId) (va : VAddr4)
    (newPa : Pa) (perms : PtePerms) (h : ptRemap s vs va newPa perms = some s') :
    ∃ oldPa : Pa, s.entries ⟨vs, va⟩ = .tlbiQuiesced oldPa ∧
    validVAddr4B va = true ∧ wxnOk perms = true ∧
    s' = { entries := setEntry s.entries ⟨vs, va⟩ (.live newPa perms), tlbiEpoch := s.tlbiEpoch } := by
  unfold ptRemap at h
  cases he : s.entries ⟨vs, va⟩ with
  | tlbiQuiesced oldPa =>
      rw [he] at h
      dsimp only at h
      split at h
      · rename_i hg
        injection h with hs
        simp only [Bool.and_eq_true] at hg
        exact ⟨oldPa, rfl, hg.1, hg.2, hs.symm⟩
      · exact nomatch h
  | invalid => simp [he] at h
  | live _ _ => simp [he] at h
  | breaking _ _ _ _ => simp [he] at h

theorem ptCompleteTlbi_inv_eq (s s' : PtState) (vs : VSpaceId) (va : VAddr4)
    (h : ptCompleteTlbi s vs va = some s') :
    ∃ oldPa : Pa,
      s.entries ⟨vs, va⟩ = .breaking oldPa true true true ∧
      s' = { entries := setEntry s.entries ⟨vs, va⟩ (.tlbiQuiesced oldPa), tlbiEpoch := s.tlbiEpoch } := by
  unfold ptCompleteTlbi at h
  cases he : s.entries ⟨vs, va⟩ with
  | breaking oldPa b1 b2 b3 =>
      cases b1 <;> cases b2 <;> cases b3 <;> simp [he] at h
      subst h
      exact ⟨oldPa, rfl, rfl⟩
  | invalid => simp [he] at h
  | live _ _ => simp [he] at h
  | tlbiQuiesced _ => simp [he] at h

theorem live_overwrite_rejected (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (pa newPa : Pa) (perms newPerms : PtePerms)
    (hlive : s.entries ⟨vs, va⟩ = .live pa perms) :
    ptMap s vs va newPa newPerms = none := by
  unfold ptMap
  simp [hlive]

theorem remap_from_live_rejected (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (pa newPa : Pa) (perms newPerms : PtePerms)
    (hlive : s.entries ⟨vs, va⟩ = .live pa perms) :
    ptRemap s vs va newPa newPerms = none := by
  unfold ptRemap
  simp [hlive]

theorem remap_without_tlbi_rejected (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (oldPa newPa : Pa) (b1 b2 b3 : Bool) (newPerms : PtePerms)
    (hbrk : s.entries ⟨vs, va⟩ = .breaking oldPa b1 b2 b3) :
    ptRemap s vs va newPa newPerms = none := by
  unfold ptRemap
  simp [hbrk]

theorem unmap_from_live_rejected (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (pa : Pa) (perms : PtePerms)
    (hlive : s.entries ⟨vs, va⟩ = .live pa perms) :
    ptUnmap s vs va = none := by
  unfold ptUnmap
  simp [hlive]

theorem unmap_without_tlbi_rejected (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (oldPa : Pa) (b1 b2 b3 : Bool)
    (hbrk : s.entries ⟨vs, va⟩ = .breaking oldPa b1 b2 b3) :
    ptUnmap s vs va = none := by
  unfold ptUnmap
  simp [hbrk]

theorem ptIssueTlbi_requires_dsb_ishst (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (oldPa : Pa) (hbrk : s.entries ⟨vs, va⟩ = .breaking oldPa false false false) :
    ptIssueTlbi s vs va = none := by
  unfold ptIssueTlbi
  rw [hbrk]

theorem ptDsbIsh_requires_tlbi (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (oldPa : Pa) (b1 : Bool) (hbrk : s.entries ⟨vs, va⟩ = .breaking oldPa b1 false false) :
    ptDsbIsh s vs va = none := by
  unfold ptDsbIsh
  cases b1 <;> rw [hbrk]

theorem complete_tlbi_requires_dsb_ish (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (oldPa : Pa) (b1 b2 : Bool)
    (hbrk : s.entries ⟨vs, va⟩ = .breaking oldPa b1 b2 false) :
    ptCompleteTlbi s vs va = none := by
  unfold ptCompleteTlbi
  cases b1 <;> cases b2 <;> rw [hbrk]

theorem begin_break_blocks_immediate_complete (s s1 : PtState) (vs : VSpaceId) (va : VAddr4)
    (hbrk : ptBeginBreak s vs va = some s1) :
    ptCompleteTlbi s1 vs va = none := by
  unfold ptBeginBreak at hbrk
  cases he : s.entries ⟨vs, va⟩ with
  | live oldPa perms =>
      rw [he] at hbrk; cases hbrk
      unfold ptCompleteTlbi
      simp [setEntry_self]
  | invalid => rw [he] at hbrk; cases hbrk
  | breaking _ _ _ _ => rw [he] at hbrk; cases hbrk
  | tlbiQuiesced _ => rw [he] at hbrk; cases hbrk

theorem single_tlbi_does_not_complete_other_slot
    (s s1 : PtState) (vs1 vs2 : VSpaceId) (va1 va2 : VAddr4) (oldPa2 : Pa)
    (hne : (⟨vs1, va1⟩ : PtSlot) ≠ ⟨vs2, va2⟩)
    (hbrk2 : s.entries ⟨vs2, va2⟩ = .breaking oldPa2 true false false)
    (htlbi1 : ptIssueTlbi s vs1 va1 = some s1) :
    ptCompleteTlbi s1 vs2 va2 = none := by
  unfold ptIssueTlbi at htlbi1
  cases he1 : s.entries ⟨vs1, va1⟩ with
  | breaking oldPa1 b1 b2 b3 =>
      cases b1 <;> cases b2 <;> cases b3 <;> simp [he1] at htlbi1
      subst htlbi1
      unfold ptCompleteTlbi
      simp [setEntry_ne s.entries ⟨vs1, va1⟩ ⟨vs2, va2⟩ _ (Ne.symm hne), hbrk2]
  | invalid => simp [he1] at htlbi1
  | live _ _ => simp [he1] at htlbi1
  | tlbiQuiesced _ => simp [he1] at htlbi1

theorem ptMap_rejects_wxn_violation (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (pa : Pa) (perms : PtePerms)
    (hw : perms.write = true) (hx : perms.execEl0 = true ∨ perms.execEl1 = true) :
    ptMap s vs va pa perms = none := by
  unfold ptMap wxnOk
  rcases hx with hx0 | hx1
  · simp [hw, hx0]
  · simp [hw, hx1]

theorem ptRemap_rejects_wxn_violation (s : PtState) (vs : VSpaceId) (va : VAddr4)
    (newPa : Pa) (perms : PtePerms)
    (hw : perms.write = true) (hx : perms.execEl0 = true ∨ perms.execEl1 = true) :
    ptRemap s vs va newPa perms = none := by
  unfold ptRemap wxnOk
  cases s.entries ⟨vs, va⟩ with
  | tlbiQuiesced _ =>
      rcases hx with hx0 | hx1
      · simp [hw, hx0]
      · simp [hw, hx1]
  | invalid => rfl
  | live _ _ => rfl
  | breaking _ _ _ _ => rfl

theorem disjoint_vspace_noninterference_map (s s' : PtState) (vs1 vs2 : VSpaceId)
    (va1 va2 : VAddr4) (pa : Pa) (perms : PtePerms)
    (hne : vs1 ≠ vs2) (h : ptMap s vs1 va1 pa perms = some s') :
    s'.entries ⟨vs2, va2⟩ = s.entries ⟨vs2, va2⟩ := by
  rcases ptMap_inv_eq s s' vs1 va1 pa perms h with ⟨_, _, _, hs⟩
  subst hs
  have hslot : (⟨vs2, va2⟩ : PtSlot) ≠ ⟨vs1, va1⟩ := by
    intro heq; cases heq; exact hne rfl
  exact setEntry_ne s.entries ⟨vs1, va1⟩ ⟨vs2, va2⟩ (.live pa perms) hslot

theorem disjoint_vspace_noninterference_break (s s' : PtState) (vs1 vs2 : VSpaceId)
    (va1 va2 : VAddr4) (hne : vs1 ≠ vs2) (h : ptBeginBreak s vs1 va1 = some s') :
    s'.entries ⟨vs2, va2⟩ = s.entries ⟨vs2, va2⟩ := by
  unfold ptBeginBreak at h
  cases he : s.entries ⟨vs1, va1⟩ with
  | live oldPa perms =>
      rw [he] at h; cases h
      have hslot : (⟨vs2, va2⟩ : PtSlot) ≠ ⟨vs1, va1⟩ := by
        intro heq; cases heq; exact hne rfl
      exact setEntry_ne s.entries ⟨vs1, va1⟩ ⟨vs2, va2⟩ (.breaking oldPa false false false) hslot
  | invalid => rw [he] at h; cases h
  | breaking _ _ _ _ => rw [he] at h; cases h
  | tlbiQuiesced _ => rw [he] at h; cases h

theorem disjoint_vspace_noninterference_remap (s s' : PtState) (vs1 vs2 : VSpaceId)
    (va1 va2 : VAddr4) (newPa : Pa) (perms : PtePerms)
    (hne : vs1 ≠ vs2) (h : ptRemap s vs1 va1 newPa perms = some s') :
    s'.entries ⟨vs2, va2⟩ = s.entries ⟨vs2, va2⟩ := by
  rcases ptRemap_inv_eq s s' vs1 va1 newPa perms h with ⟨_, _, _, _, hs⟩
  subst hs
  have hslot : (⟨vs2, va2⟩ : PtSlot) ≠ ⟨vs1, va1⟩ := by
    intro heq; cases heq; exact hne rfl
  exact setEntry_ne s.entries ⟨vs1, va1⟩ ⟨vs2, va2⟩ (.live newPa perms) hslot

theorem disjoint_vspace_noninterference_unmap (s s' : PtState) (vs1 vs2 : VSpaceId)
    (va1 va2 : VAddr4) (hne : vs1 ≠ vs2) (h : ptUnmap s vs1 va1 = some s') :
    s'.entries ⟨vs2, va2⟩ = s.entries ⟨vs2, va2⟩ := by
  unfold ptUnmap at h
  cases he : s.entries ⟨vs1, va1⟩ with
  | tlbiQuiesced _ =>
      rw [he] at h; cases h
      have hslot : (⟨vs2, va2⟩ : PtSlot) ≠ ⟨vs1, va1⟩ := by
        intro heq; cases heq; exact hne rfl
      exact setEntry_ne s.entries ⟨vs1, va1⟩ ⟨vs2, va2⟩ .invalid hslot
  | invalid => rw [he] at h; cases h
  | live _ _ => rw [he] at h; cases h
  | breaking _ _ _ _ => rw [he] at h; cases h

inductive ListNodup {α : Type} : List α → Prop where
  | nil : ListNodup []
  | cons {x : α} {xs : List α} : x ∉ xs → ListNodup xs → ListNodup (x :: xs)

def ptePinsPa (phase : PtePhase) (pa : Pa) : Bool :=
  match phase with
  | .invalid => false
  | .live p _ => p == pa
  | .breaking p _ _ _ => p == pa
  | .tlbiQuiesced p => p == pa

def pteLivePa (phase : PtePhase) (pa : Pa) : Bool :=
  match phase with
  | .live p _ => p == pa
  | _ => false

def pinFlag (phase : PtePhase) (pa : Pa) : Nat :=
  if ptePinsPa phase pa then 1 else 0

def countPinned (entries : PtSlot → PtePhase) (pa : Pa) : List PtSlot → Nat
  | [] => 0
  | slot :: rest => countPinned entries pa rest + pinFlag (entries slot) pa

def countLive (entries : PtSlot → PtePhase) (pa : Pa) : List PtSlot → Nat
  | [] => 0
  | slot :: rest => countLive entries pa rest + (if pteLivePa (entries slot) pa then 1 else 0)

theorem countPinned_set_not_mem (entries : PtSlot → PtePhase) (target : PtSlot)
    (ph : PtePhase) (pa : Pa) :
    ∀ slots : List PtSlot, target ∉ slots →
      countPinned (setEntry entries target ph) pa slots = countPinned entries pa slots
  | [], _ => rfl
  | s :: rest, hnm => by
      have hne : s ≠ target := by intro heq; subst heq; exact hnm (List.Mem.head _)
      have hrest : target ∉ rest := by intro hm; exact hnm (List.Mem.tail _ hm)
      simp only [countPinned, setEntry_ne entries target s ph hne]
      rw [countPinned_set_not_mem entries target ph pa rest hrest]

theorem countPinned_set_mem (entries : PtSlot → PtePhase) (target : PtSlot)
    (ph : PtePhase) (pa : Pa) :
    ∀ slots : List PtSlot, ListNodup slots → target ∈ slots →
      countPinned (setEntry entries target ph) pa slots + pinFlag (entries target) pa =
      countPinned entries pa slots + pinFlag ph pa
  | [], _, hmem => by cases hmem
  | s :: rest, hnd, hmem => by
      cases hnd with
      | cons hnm hndRest =>
          cases hmem with
          | head =>
              simp only [countPinned, setEntry_self,
                         countPinned_set_not_mem entries target ph pa rest hnm]
              omega
          | tail _ hm =>
              have hne : s ≠ target := by intro heq; subst heq; exact hnm hm
              simp only [countPinned, setEntry_ne entries target s ph hne]
              have ih := countPinned_set_mem entries target ph pa rest hndRest hm
              omega

theorem countPinned_eq_countLive_of_quiesced (entries : PtSlot → PtePhase) (pa : Pa) :
    ∀ slots : List PtSlot,
      (∀ slot : PtSlot, slot ∈ slots →
        match entries slot with
        | .breaking _ _ _ _ => False
        | .tlbiQuiesced _ => False
        | _ => True) →
      countPinned entries pa slots = countLive entries pa slots
  | [], _ => rfl
  | s :: rest, hq => by
      simp only [countPinned, countLive]
      have hs := hq s (List.Mem.head _)
      have ih := countPinned_eq_countLive_of_quiesced entries pa rest
        (fun x hx => hq x (List.Mem.tail _ hx))
      rw [ih]
      cases he : entries s with
      | invalid => simp [pinFlag, ptePinsPa, pteLivePa]
      | live p perms => simp [pinFlag, ptePinsPa, pteLivePa]
      | breaking p _ _ _ => rw [he] at hs; exact hs.elim
      | tlbiQuiesced p => rw [he] at hs; exact hs.elim

def addSlot (slots : List PtSlot) (slot : PtSlot) : List PtSlot :=
  if slot ∈ slots then slots else slot :: slots

theorem addSlot_nodup (slots : List PtSlot) (slot : PtSlot) (hnd : ListNodup slots) :
    ListNodup (addSlot slots slot) := by
  unfold addSlot
  split
  · exact hnd
  · rename_i hnm; exact ListNodup.cons hnm hnd

theorem addSlot_mem_self (slots : List PtSlot) (slot : PtSlot) :
    slot ∈ addSlot slots slot := by
  unfold addSlot
  split
  · assumption
  · exact List.Mem.head _

theorem addSlot_mem_mono (slots : List PtSlot) (slot x : PtSlot) (hx : x ∈ slots) :
    x ∈ addSlot slots slot := by
  unfold addSlot
  split
  · exact hx
  · exact List.Mem.tail _ hx

structure FramePtState where
  frames : FrameState
  pt : PtState
  slots : List PtSlot

def allQuiesced (s : FramePtState) : Prop :=
  ∀ slot : PtSlot, slot ∈ s.slots →
    match s.pt.entries slot with
    | .breaking _ _ _ _ => False
    | .tlbiQuiesced _ => False
    | _ => True

structure FramePtInv (s : FramePtState) : Prop where
  frameInv : FrameInv s.frames
  wxnLive : ∀ slot : PtSlot, ∀ pa : Pa, ∀ perms : PtePerms,
    s.pt.entries slot = .live pa perms → wxnOk perms = true
  slotsNodup : ListNodup s.slots
  activeTracked : ∀ slot : PtSlot, s.pt.entries slot ≠ .invalid → slot ∈ s.slots
  refcountExact : ∀ pa : Pa, (s.frames.frames pa).refs = countPinned s.pt.entries pa s.slots

theorem frame_refcount_matches_live_ptes (s : FramePtState)
    (hinv : FramePtInv s) (hq : allQuiesced s) :
    ∀ pa : Pa, (s.frames.frames pa).refs = countLive s.pt.entries pa s.slots := by
  intro pa
  rw [hinv.refcountExact pa]
  exact countPinned_eq_countLive_of_quiesced s.pt.entries pa s.slots hq

theorem countPinned_pos_of_mem (entries : PtSlot → PtePhase) (pa : Pa) (target : PtSlot)
    (hpin : ptePinsPa (entries target) pa = true) :
    ∀ slots : List PtSlot, target ∈ slots → countPinned entries pa slots > 0
  | [], hm => by cases hm
  | s :: rest, hm => by
      simp only [countPinned]
      cases hm with
      | head => simp [pinFlag, hpin]
      | tail _ hrest =>
          have ih := countPinned_pos_of_mem entries pa target hpin rest hrest
          omega

def kAllocFrame (s : FramePtState) (pa : Pa) : Option FramePtState :=
  match allocFrame s.frames pa with
  | none => none
  | some f' => some { frames := f', pt := s.pt, slots := s.slots }

def kFreeFrame (s : FramePtState) (pa : Pa) : Option FramePtState :=
  match freeFrame s.frames pa with
  | none => none
  | some f' => some { frames := f', pt := s.pt, slots := s.slots }

def kPtMap (s : FramePtState) (vs : VSpaceId) (va : VAddr4) (pa : Pa) (perms : PtePerms) :
    Option FramePtState :=
  match ptMap s.pt vs va pa perms, retainFrame s.frames pa with
  | some pt', some f' => some { frames := f', pt := pt', slots := addSlot s.slots ⟨vs, va⟩ }
  | _, _ => none

def kPtBeginBreak (s : FramePtState) (vs : VSpaceId) (va : VAddr4) : Option FramePtState :=
  match ptBeginBreak s.pt vs va with
  | some pt' => some { frames := s.frames, pt := pt', slots := s.slots }
  | none => none

def kPtDsbIshst (s : FramePtState) (vs : VSpaceId) (va : VAddr4) : Option FramePtState :=
  match ptDsbIshst s.pt vs va with
  | some pt' => some { frames := s.frames, pt := pt', slots := s.slots }
  | none => none

def kPtIssueTlbi (s : FramePtState) (vs : VSpaceId) (va : VAddr4) : Option FramePtState :=
  match ptIssueTlbi s.pt vs va with
  | some pt' => some { frames := s.frames, pt := pt', slots := s.slots }
  | none => none

def kPtDsbIsh (s : FramePtState) (vs : VSpaceId) (va : VAddr4) : Option FramePtState :=
  match ptDsbIsh s.pt vs va with
  | some pt' => some { frames := s.frames, pt := pt', slots := s.slots }
  | none => none

def kPtCompleteTlbi (s : FramePtState) (vs : VSpaceId) (va : VAddr4) : Option FramePtState :=
  match ptCompleteTlbi s.pt vs va with
  | some pt' => some { frames := s.frames, pt := pt', slots := s.slots }
  | none => none

def kPtUnmap (s : FramePtState) (vs : VSpaceId) (va : VAddr4) : Option FramePtState :=
  match s.pt.entries ⟨vs, va⟩ with
  | .tlbiQuiesced oldPa =>
      match ptUnmap s.pt vs va, releaseFrame s.frames oldPa with
      | some pt', some f' => some { frames := f', pt := pt', slots := s.slots }
      | _, _ => none
  | _ => none

def kPtRemap (s : FramePtState) (vs : VSpaceId) (va : VAddr4) (newPa : Pa) (perms : PtePerms) :
    Option FramePtState :=
  match s.pt.entries ⟨vs, va⟩ with
  | .tlbiQuiesced oldPa =>
      match ptRemap s.pt vs va newPa perms, releaseFrame s.frames oldPa with
      | some pt', some f1 =>
          match retainFrame f1 newPa with
          | some f2 => some { frames := f2, pt := pt', slots := s.slots }
          | none => none
      | _, _ => none
  | _ => none

theorem kAllocFrame_preserves_inv (s s' : FramePtState) (pa : Pa)
    (hinv : FramePtInv s) (h : kAllocFrame s pa = some s') : FramePtInv s' := by
  unfold kAllocFrame at h
  cases hf : allocFrame s.frames pa with
  | none => rw [hf] at h; cases h
  | some f' =>
      rw [hf] at h; cases h
      have hfinv := allocFrame_preserves_inv s.frames f' pa hinv.frameInv hf
      rcases allocFrame_requires_free s.frames f' pa hf with ⟨hfree, _, hfeq⟩
      subst hfeq
      unfold isFree at hfree
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hfree
      refine ⟨hfinv, hinv.wxnLive, hinv.slotsNodup, hinv.activeTracked, ?_⟩
      intro p
      dsimp only
      by_cases heq : p = pa
      · rw [heq, setFrame_self]
        dsimp only
        have hr := hinv.refcountExact pa
        omega
      · rw [setFrame_ne _ _ _ _ heq]
        exact hinv.refcountExact p

theorem kFreeFrame_preserves_inv (s s' : FramePtState) (pa : Pa)
    (hinv : FramePtInv s) (h : kFreeFrame s pa = some s') : FramePtInv s' := by
  unfold kFreeFrame at h
  cases hf : freeFrame s.frames pa with
  | none => rw [hf] at h; cases h
  | some f' =>
      rw [hf] at h; cases h
      have hfinv := freeFrame_preserves_inv s.frames f' pa hinv.frameInv hf
      rcases freeFrame_inv_eq s.frames f' pa hf with ⟨_, _, _, hzr, hfeq⟩
      subst hfeq
      refine ⟨hfinv, hinv.wxnLive, hinv.slotsNodup, hinv.activeTracked, ?_⟩
      intro p
      dsimp only
      by_cases heq : p = pa
      · rw [heq, setFrame_self]
        dsimp only
        have hr := hinv.refcountExact pa
        omega
      · rw [setFrame_ne _ _ _ _ heq]
        exact hinv.refcountExact p

theorem kFreeFrame_blocked_while_pinned (s : FramePtState) (slot : PtSlot) (pa : Pa)
    (hinv : FramePtInv s) (hpin : ptePinsPa (s.pt.entries slot) pa = true) :
    kFreeFrame s pa = none := by
  have hne : s.pt.entries slot ≠ .invalid := by
    intro hbad; rw [hbad] at hpin; cases hpin
  have hmem := hinv.activeTracked slot hne
  have hpos := countPinned_pos_of_mem s.pt.entries pa slot hpin s.slots hmem
  rw [← hinv.refcountExact pa] at hpos
  unfold kFreeFrame
  rw [freeFrame_rejects_live_refs s.frames pa hpos]

theorem pinFlag_live_eq (pa p : Pa) (perms : PtePerms) :
    pinFlag (.live pa perms) p = (if p = pa then 1 else 0) := by
  unfold pinFlag ptePinsPa
  by_cases h : p = pa
  · subst h; simp
  · have hb : (pa == p) = false := by
      cases hh : (pa == p) with
      | false => rfl
      | true => exact absurd (eq_of_beq hh).symm h
    simp [h, hb]

theorem pinFlag_breaking_eq (pa p : Pa) (b1 b2 b3 : Bool) :
    pinFlag (.breaking pa b1 b2 b3) p = (if p = pa then 1 else 0) := by
  unfold pinFlag ptePinsPa
  by_cases h : p = pa
  · subst h; simp
  · have hb : (pa == p) = false := by
      cases hh : (pa == p) with
      | false => rfl
      | true => exact absurd (eq_of_beq hh).symm h
    simp [h, hb]

theorem pinFlag_quiesced_eq (pa p : Pa) :
    pinFlag (.tlbiQuiesced pa) p = (if p = pa then 1 else 0) := by
  unfold pinFlag ptePinsPa
  by_cases h : p = pa
  · subst h; simp
  · have hb : (pa == p) = false := by
      cases hh : (pa == p) with
      | false => rfl
      | true => exact absurd (eq_of_beq hh).symm h
    simp [h, hb]

theorem kPtMap_preserves_inv (s s' : FramePtState) (vs : VSpaceId) (va : VAddr4)
    (pa : Pa) (perms : PtePerms) (hinv : FramePtInv s) (h : kPtMap s vs va pa perms = some s') :
    FramePtInv s' := by
  unfold kPtMap at h
  cases hpt : ptMap s.pt vs va pa perms with
  | none => rw [hpt] at h; cases h
  | some pt' =>
      cases hf : retainFrame s.frames pa with
      | none => rw [hpt, hf] at h; cases h
      | some f' =>
          rw [hpt, hf] at h; cases h
          have hfinv := retainFrame_preserves_inv s.frames f' pa hinv.frameInv hf
          rcases ptMap_inv_eq s.pt pt' vs va pa perms hpt with ⟨_, hinvSlot, hwxn, hpeq⟩
          rcases retainFrame_inv_eq s.frames f' pa hf with ⟨_, _, _, _, hfeq⟩
          subst hpeq; subst hfeq
          refine ⟨hfinv, ?_, addSlot_nodup s.slots ⟨vs, va⟩ hinv.slotsNodup, ?_, ?_⟩
          · intro sl p pr hlive
            dsimp only at hlive
            by_cases heq : sl = ⟨vs, va⟩
            · rw [heq, setEntry_self] at hlive; cases hlive; exact hwxn
            · rw [setEntry_ne _ _ _ _ heq] at hlive; exact hinv.wxnLive sl p pr hlive
          · intro sl hne
            dsimp only at hne
            by_cases heq : sl = ⟨vs, va⟩
            · rw [heq]; exact addSlot_mem_self s.slots ⟨vs, va⟩
            · rw [setEntry_ne _ _ _ _ heq] at hne
              exact addSlot_mem_mono s.slots ⟨vs, va⟩ sl (hinv.activeTracked sl hne)
          · intro p
            dsimp only
            have hndNew := addSlot_nodup s.slots ⟨vs, va⟩ hinv.slotsNodup
            have hmemNew := addSlot_mem_self s.slots ⟨vs, va⟩
            have hcnt_add : countPinned s.pt.entries p (addSlot s.slots ⟨vs, va⟩) =
                countPinned s.pt.entries p s.slots := by
              unfold addSlot
              split
              · rfl
              · simp [countPinned, hinvSlot, pinFlag, ptePinsPa]
            have hcm := countPinned_set_mem s.pt.entries ⟨vs, va⟩ (.live pa perms) p
              (addSlot s.slots ⟨vs, va⟩) hndNew hmemNew
            rw [hinvSlot, hcnt_add, pinFlag_live_eq] at hcm
            have hzero : pinFlag .invalid p = 0 := rfl
            rw [hzero] at hcm
            have href := hinv.refcountExact p
            by_cases heq : p = pa
            · subst heq; rw [setFrame_self]; simp at hcm; dsimp only; omega
            · rw [setFrame_ne _ _ _ _ heq]; simp [heq] at hcm; omega

theorem kPtBeginBreak_preserves_inv (s s' : FramePtState) (vs : VSpaceId) (va : VAddr4)
    (hinv : FramePtInv s) (h : kPtBeginBreak s vs va = some s') : FramePtInv s' := by
  unfold kPtBeginBreak at h
  cases hpt : ptBeginBreak s.pt vs va with
  | none => rw [hpt] at h; cases h
  | some pt' =>
      rw [hpt] at h; cases h
      unfold ptBeginBreak at hpt
      cases he : s.pt.entries ⟨vs, va⟩ with
      | invalid => rw [he] at hpt; cases hpt
      | breaking _ _ _ _ => rw [he] at hpt; cases hpt
      | tlbiQuiesced _ => rw [he] at hpt; cases hpt
      | live oldPa perms =>
          rw [he] at hpt; cases hpt
          have hmem : ⟨vs, va⟩ ∈ s.slots := hinv.activeTracked ⟨vs, va⟩ (by intro hbad; rw [he] at hbad; cases hbad)
          refine ⟨hinv.frameInv, ?_, hinv.slotsNodup, ?_, ?_⟩
          · intro sl p pr hlive
            dsimp only at hlive
            by_cases heq : sl = ⟨vs, va⟩
            · rw [heq, setEntry_self] at hlive; cases hlive
            · rw [setEntry_ne _ _ _ _ heq] at hlive; exact hinv.wxnLive sl p pr hlive
          · intro sl hne
            dsimp only at hne
            by_cases heq : sl = ⟨vs, va⟩
            · rw [heq]; exact hmem
            · rw [setEntry_ne _ _ _ _ heq] at hne; exact hinv.activeTracked sl hne
          · intro p
            dsimp only
            have hcm := countPinned_set_mem s.pt.entries ⟨vs, va⟩
              (.breaking oldPa false false false) p s.slots hinv.slotsNodup hmem
            rw [he, pinFlag_live_eq, pinFlag_breaking_eq] at hcm
            have href := hinv.refcountExact p
            omega

theorem kPtIssueTlbi_preserves_inv (s s' : FramePtState) (vs : VSpaceId) (va : VAddr4)
    (hinv : FramePtInv s) (h : kPtIssueTlbi s vs va = some s') : FramePtInv s' := by
  unfold kPtIssueTlbi at h
  cases hpt : ptIssueTlbi s.pt vs va with
  | none => rw [hpt] at h; cases h
  | some pt' =>
      rw [hpt] at h; cases h
      unfold ptIssueTlbi at hpt
      cases he : s.pt.entries ⟨vs, va⟩ with
      | invalid => simp [he] at hpt
      | live _ _ => simp [he] at hpt
      | tlbiQuiesced _ => simp [he] at hpt
      | breaking oldPa b1 b2 b3 =>
          cases b1 <;> cases b2 <;> cases b3 <;> simp [he] at hpt
          subst hpt
          have hmem : ⟨vs, va⟩ ∈ s.slots := hinv.activeTracked ⟨vs, va⟩ (by intro hbad; rw [he] at hbad; cases hbad)
          refine ⟨hinv.frameInv, ?_, hinv.slotsNodup, ?_, ?_⟩
          · intro sl p pr hlive
            dsimp only at hlive
            by_cases heq : sl = ⟨vs, va⟩
            · rw [heq, setEntry_self] at hlive; cases hlive
            · rw [setEntry_ne _ _ _ _ heq] at hlive; exact hinv.wxnLive sl p pr hlive
          · intro sl hne
            dsimp only at hne
            by_cases heq : sl = ⟨vs, va⟩
            · rw [heq]; exact hmem
            · rw [setEntry_ne _ _ _ _ heq] at hne; exact hinv.activeTracked sl hne
          · intro p
            dsimp only
            have hcm := countPinned_set_mem s.pt.entries ⟨vs, va⟩
              (.breaking oldPa true true false) p s.slots hinv.slotsNodup hmem
            rw [he, pinFlag_breaking_eq, pinFlag_breaking_eq] at hcm
            have href := hinv.refcountExact p
            omega

theorem kPtCompleteTlbi_preserves_inv (s s' : FramePtState) (vs : VSpaceId) (va : VAddr4)
    (hinv : FramePtInv s) (h : kPtCompleteTlbi s vs va = some s') : FramePtInv s' := by
  unfold kPtCompleteTlbi at h
  cases hpt : ptCompleteTlbi s.pt vs va with
  | none => rw [hpt] at h; cases h
  | some pt' =>
      rw [hpt] at h; cases h
      rcases ptCompleteTlbi_inv_eq s.pt pt' vs va hpt with ⟨oldPa, he, hpeq⟩
      subst hpeq
      have hmem : ⟨vs, va⟩ ∈ s.slots := hinv.activeTracked ⟨vs, va⟩ (by intro hbad; rw [he] at hbad; cases hbad)
      refine ⟨hinv.frameInv, ?_, hinv.slotsNodup, ?_, ?_⟩
      · intro sl p pr hlive
        dsimp only at hlive
        by_cases heq : sl = ⟨vs, va⟩
        · rw [heq, setEntry_self] at hlive; cases hlive
        · rw [setEntry_ne _ _ _ _ heq] at hlive; exact hinv.wxnLive sl p pr hlive
      · intro sl hne
        dsimp only at hne
        by_cases heq : sl = ⟨vs, va⟩
        · rw [heq]; exact hmem
        · rw [setEntry_ne _ _ _ _ heq] at hne; exact hinv.activeTracked sl hne
      · intro p
        dsimp only
        have hcm := countPinned_set_mem s.pt.entries ⟨vs, va⟩ (.tlbiQuiesced oldPa) p
          s.slots hinv.slotsNodup hmem
        rw [he, pinFlag_breaking_eq, pinFlag_quiesced_eq] at hcm
        have href := hinv.refcountExact p
        omega

theorem kPtUnmap_preserves_inv (s s' : FramePtState) (vs : VSpaceId) (va : VAddr4)
    (hinv : FramePtInv s) (h : kPtUnmap s vs va = some s') : FramePtInv s' := by
  unfold kPtUnmap at h
  cases he : s.pt.entries ⟨vs, va⟩ with
  | invalid => rw [he] at h; cases h
  | live _ _ => rw [he] at h; cases h
  | breaking _ _ _ _ => rw [he] at h; cases h
  | tlbiQuiesced oldPa =>
      rw [he] at h
      cases hpt : ptUnmap s.pt vs va with
      | none => simp [hpt] at h
      | some pt' =>
          cases hf : releaseFrame s.frames oldPa with
          | none => simp [hpt, hf] at h
          | some f' =>
              simp [hpt, hf] at h
              subst h
              have hfinv := releaseFrame_preserves_inv s.frames f' oldPa hinv.frameInv hf
              unfold ptUnmap at hpt
              rw [he] at hpt; dsimp only at hpt; injection hpt with hpeq; subst hpeq
              rcases releaseFrame_inv_eq s.frames f' oldPa hf with ⟨_, _, _, hpos, _, hfeq⟩
              subst hfeq
              have hmem : ⟨vs, va⟩ ∈ s.slots := hinv.activeTracked ⟨vs, va⟩ (by intro hbad; rw [he] at hbad; cases hbad)
              refine ⟨hfinv, ?_, hinv.slotsNodup, ?_, ?_⟩
              · intro sl p pr hlive
                dsimp only at hlive
                by_cases heq : sl = ⟨vs, va⟩
                · rw [heq, setEntry_self] at hlive; cases hlive
                · rw [setEntry_ne _ _ _ _ heq] at hlive; exact hinv.wxnLive sl p pr hlive
              · intro sl hne
                dsimp only at hne
                by_cases heq : sl = ⟨vs, va⟩
                · rw [heq, setEntry_self] at hne; exact absurd rfl hne
                · rw [setEntry_ne _ _ _ _ heq] at hne; exact hinv.activeTracked sl hne
              · intro p
                dsimp only
                have hcm := countPinned_set_mem s.pt.entries ⟨vs, va⟩ .invalid p
                  s.slots hinv.slotsNodup hmem
                rw [he, pinFlag_quiesced_eq] at hcm
                have hzero : pinFlag .invalid p = 0 := rfl
                rw [hzero] at hcm
                have href := hinv.refcountExact p
                by_cases heq : p = oldPa
                · subst heq; rw [setFrame_self]; simp at hcm; dsimp only; omega
                · rw [setFrame_ne _ _ _ _ heq]; simp [heq] at hcm; omega

theorem kPtRemap_preserves_inv (s s' : FramePtState) (vs : VSpaceId) (va : VAddr4)
    (newPa : Pa) (perms : PtePerms) (hinv : FramePtInv s)
    (h : kPtRemap s vs va newPa perms = some s') : FramePtInv s' := by
  unfold kPtRemap at h
  cases he : s.pt.entries ⟨vs, va⟩ with
  | invalid => rw [he] at h; cases h
  | live _ _ => rw [he] at h; cases h
  | breaking _ _ _ _ => rw [he] at h; cases h
  | tlbiQuiesced oldPa =>
      rw [he] at h
      cases hpt : ptRemap s.pt vs va newPa perms with
      | none => simp [hpt] at h
      | some pt' =>
          cases hf1 : releaseFrame s.frames oldPa with
          | none => simp [hpt, hf1] at h
          | some f1 =>
              cases hf2 : retainFrame f1 newPa with
              | none => simp [hpt, hf1, hf2] at h
              | some f2 =>
                  simp [hpt, hf1, hf2] at h
                  subst h
                  have hf1inv := releaseFrame_preserves_inv s.frames f1 oldPa hinv.frameInv hf1
                  have hf2inv := retainFrame_preserves_inv f1 f2 newPa hf1inv hf2
                  rcases ptRemap_inv_eq s.pt pt' vs va newPa perms hpt with ⟨_, _, _, hwxn, hpeq⟩
                  rcases releaseFrame_inv_eq s.frames f1 oldPa hf1 with ⟨_, _, _, hposOld, _, hf1eq⟩
                  rcases retainFrame_inv_eq f1 f2 newPa hf2 with ⟨_, _, _, _, hf2eq⟩
                  subst hpeq; subst hf2eq; subst hf1eq
                  have hmem : ⟨vs, va⟩ ∈ s.slots := hinv.activeTracked ⟨vs, va⟩ (by intro hbad; rw [he] at hbad; cases hbad)
                  refine ⟨hf2inv, ?_, hinv.slotsNodup, ?_, ?_⟩
                  · intro sl p pr hlive
                    dsimp only at hlive
                    by_cases heq : sl = ⟨vs, va⟩
                    · rw [heq, setEntry_self] at hlive; cases hlive; exact hwxn
                    · rw [setEntry_ne _ _ _ _ heq] at hlive; exact hinv.wxnLive sl p pr hlive
                  · intro sl hne
                    dsimp only at hne
                    by_cases heq : sl = ⟨vs, va⟩
                    · rw [heq]; exact hmem
                    · rw [setEntry_ne _ _ _ _ heq] at hne; exact hinv.activeTracked sl hne
                  · intro p
                    dsimp only
                    have hcm := countPinned_set_mem s.pt.entries ⟨vs, va⟩ (.live newPa perms) p
                      s.slots hinv.slotsNodup hmem
                    rw [he, pinFlag_quiesced_eq, pinFlag_live_eq] at hcm
                    have href := hinv.refcountExact p
                    by_cases hpnew : p = newPa <;> by_cases hpold : p = oldPa
                    · subst hpnew; subst hpold
                      rw [setFrame_self, setFrame_self]
                      simp at hcm
                      dsimp only
                      omega
                    · subst hpnew
                      rw [setFrame_self, setFrame_ne _ _ _ _ hpold]
                      simp [hpold] at hcm
                      dsimp only
                      omega
                    · subst hpold
                      rw [setFrame_ne _ _ _ _ hpnew, setFrame_self]
                      simp [hpnew] at hcm
                      dsimp only
                      omega
                    · rw [setFrame_ne _ _ _ _ hpnew, setFrame_ne _ _ _ _ hpold]
                      simp [hpnew, hpold] at hcm
                      omega

theorem framePtInv_implies_wxn_blocks_rw_exec (s : FramePtState) (hinv : FramePtInv s)
    (pan : Bool) (vs : VSpaceId) (va : VAddr4) (pa : Pa) (perms : PtePerms)
    (hlive : s.pt.entries ⟨vs, va⟩ = .live pa perms)
    (hw : perms.write = true) :
    ptAccessAllowed s.pt pan true vs va .el0Exec = false ∧
    ptAccessAllowed s.pt pan true vs va .el1Exec = false ∧
    perms.execEl0 = false ∧ perms.execEl1 = false := by
  have hwxn := hinv.wxnLive ⟨vs, va⟩ pa perms hlive
  have hno := wxnOk_implies_no_rw_exec perms hwxn hw
  have hblk := (ptAccessAllowed_pxn_wxn s.pt pan vs va pa perms hlive).2 hw
  exact ⟨hblk.1, hblk.2, hno.1, hno.2⟩

theorem kPtMap_preserves_allQuiesced (s s' : FramePtState) (vs : VSpaceId) (va : VAddr4)
    (pa : Pa) (perms : PtePerms) (hq : allQuiesced s)
    (h : kPtMap s vs va pa perms = some s') : allQuiesced s' := by
  unfold kPtMap at h
  cases hpt : ptMap s.pt vs va pa perms with
  | none => rw [hpt] at h; cases h
  | some pt' =>
      cases hf : retainFrame s.frames pa with
      | none => rw [hpt, hf] at h; cases h
      | some f' =>
          rw [hpt, hf] at h; cases h
          rcases ptMap_inv_eq s.pt pt' vs va pa perms hpt with ⟨_, _, _, hpeq⟩
          subst hpeq
          intro sl hmem
          dsimp only
          by_cases heq : sl = ⟨vs, va⟩
          · rw [heq, setEntry_self]; trivial
          · rw [setEntry_ne _ _ _ _ heq]
            unfold addSlot at hmem
            split at hmem
            · exact hq sl hmem
            · cases hmem with
              | head => exact absurd rfl heq
              | tail _ ht => exact hq sl ht

def witnessPtPermsRO : PtePerms :=
  { read := true, write := false, execEl0 := true, execEl1 := false, userAccessible := true }

def witnessPtState : FramePtState :=
  { frames := witnessFrameState
    pt := { entries := fun _ => .invalid, tlbiEpoch := 0 }
    slots := [] }

theorem witnessPtState_inv : FramePtInv witnessPtState := by
  refine ⟨witnessFrameState_inv, ?_, ListNodup.nil, ?_, ?_⟩
  · intro _ _ _ h; cases h
  · intro _ h; exact absurd rfl h
  · intro pa; unfold witnessPtState witnessFrameState countPinned; by_cases h0 : pa = 0 <;> simp [h0]

theorem witness_allQuiesced_refcount_matches_live :
    ∃ s1 s2 : FramePtState,
      kAllocFrame witnessPtState 1 = some s1 ∧
      kPtMap s1 0 ⟨0, 0, 0, 1⟩ 1 witnessPtPermsRO = some s2 ∧
      allQuiesced s2 ∧
      (s2.frames.frames 1).refs = countLive s2.pt.entries 1 s2.slots ∧
      (s2.frames.frames 1).refs = 1 := by
  have h1 : kAllocFrame witnessPtState 1 = some {
      frames := { frames := setFrame witnessFrameState.frames 1 { refs := 0, allocated := true, reserved := false }, totalFrames := 4, freeCount := 2, totalRefs := 0, maxRefs := 4294967295 }
      pt := witnessPtState.pt
      slots := []
    } := rfl
  let s1 : FramePtState := {
      frames := { frames := setFrame witnessFrameState.frames 1 { refs := 0, allocated := true, reserved := false }, totalFrames := 4, freeCount := 2, totalRefs := 0, maxRefs := 4294967295 }
      pt := witnessPtState.pt
      slots := []
    }
  have hinv1 : FramePtInv s1 := kAllocFrame_preserves_inv witnessPtState s1 1 witnessPtState_inv h1
  let s2 : FramePtState := {
      frames := { frames := setFrame s1.frames.frames 1 { refs := 1, allocated := true, reserved := false }, totalFrames := 4, freeCount := 2, totalRefs := 1, maxRefs := 4294967295 }
      pt := { entries := setEntry s1.pt.entries ⟨0, ⟨0, 0, 0, 1⟩⟩ (.live 1 witnessPtPermsRO), tlbiEpoch := 0 }
      slots := [⟨0, ⟨0, 0, 0, 1⟩⟩]
    }
  have h2 : kPtMap s1 0 ⟨0, 0, 0, 1⟩ 1 witnessPtPermsRO = some s2 := rfl
  have hinv2 : FramePtInv s2 := kPtMap_preserves_inv s1 s2 0 ⟨0, 0, 0, 1⟩ 1 witnessPtPermsRO hinv1 h2
  have hq0 : allQuiesced s1 := fun _ hm => by cases hm
  have hq2 : allQuiesced s2 := kPtMap_preserves_allQuiesced s1 s2 0 ⟨0, 0, 0, 1⟩ 1 witnessPtPermsRO hq0 h2
  exact ⟨s1, s2, h1, h2, hq2, frame_refcount_matches_live_ptes s2 hinv2 hq2 1, rfl⟩

theorem witness_bbm_remap_cycle :
    ∃ s1 s2 s3 s4 s5 s6 s7 s8 : FramePtState,
      kAllocFrame witnessPtState 1 = some s1 ∧
      kAllocFrame s1 2 = some s2 ∧
      kPtMap s2 0 ⟨0, 0, 0, 1⟩ 1 witnessPtPermsRO = some s3 ∧
      kPtBeginBreak s3 0 ⟨0, 0, 0, 1⟩ = some s4 ∧
      kPtDsbIshst s4 0 ⟨0, 0, 0, 1⟩ = some s5 ∧
      kPtIssueTlbi s5 0 ⟨0, 0, 0, 1⟩ = some s6 ∧
      kPtDsbIsh s6 0 ⟨0, 0, 0, 1⟩ = some s7 ∧
      kPtCompleteTlbi s7 0 ⟨0, 0, 0, 1⟩ = some s8 ∧
      (∃ s9 : FramePtState,
        kPtRemap s8 0 ⟨0, 0, 0, 1⟩ 2 witnessPtPermsRO = some s9 ∧
        (s9.frames.frames 1).refs = 0 ∧
        (s9.frames.frames 2).refs = 1) := by
  exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl, rfl⟩⟩

structure CapRights where
  read : Bool
  write : Bool
  exec : Bool
  grant : Bool
  derive : Bool
  revoke : Bool
deriving DecidableEq, Repr

def CapRights.subset (a b : CapRights) : Bool :=
  (!a.read || b.read) &&
  (!a.write || b.write) &&
  (!a.exec || b.exec) &&
  (!a.grant || b.grant) &&
  (!a.derive || b.derive) &&
  (!a.revoke || b.revoke)

theorem capRights_subset_refl (a : CapRights) : CapRights.subset a a = true := by
  cases a; simp [CapRights.subset]

theorem bool_imp_trans (a b c : Bool)
    (hab : (!a || b) = true) (hbc : (!b || c) = true) : (!a || c) = true := by
  cases a <;> cases b <;> cases c <;> simp at hab hbc ⊢

theorem capRights_subset_trans (a b c : CapRights)
    (hab : CapRights.subset a b = true) (hbc : CapRights.subset b c = true) :
    CapRights.subset a c = true := by
  cases a; cases b; cases c
  simp only [CapRights.subset, Bool.and_eq_true] at *
  rcases hab with ⟨⟨⟨⟨⟨hr1, hw1⟩, hx1⟩, hg1⟩, hd1⟩, hv1⟩
  rcases hbc with ⟨⟨⟨⟨⟨hr2, hw2⟩, hx2⟩, hg2⟩, hd2⟩, hv2⟩
  exact ⟨⟨⟨⟨⟨bool_imp_trans _ _ _ hr1 hr2, bool_imp_trans _ _ _ hw1 hw2⟩,
             bool_imp_trans _ _ _ hx1 hx2⟩, bool_imp_trans _ _ _ hg1 hg2⟩,
           bool_imp_trans _ _ _ hd1 hd2⟩, bool_imp_trans _ _ _ hv1 hv2⟩

structure CapEntry where
  id : CapId
  parent : Option CapId
  objId : Nat
  rights : CapRights
  alive : Bool
deriving DecidableEq, Repr

structure CSpaceState where
  caps : CapId → Option CapEntry
  nextId : CapId

def setCap (m : CapId → Option CapEntry) (cid : CapId) (e : Option CapEntry) :
    CapId → Option CapEntry :=
  fun k => if k = cid then e else m k

theorem setCap_self (m : CapId → Option CapEntry) (cid : CapId) (e : Option CapEntry) :
    setCap m cid e cid = e := by
  unfold setCap; simp

theorem setCap_ne (m : CapId → Option CapEntry) (cid k : CapId) (e : Option CapEntry) (h : k ≠ cid) :
    setCap m cid e k = m k := by
  unfold setCap; simp [h]

def isDescendantFuel (caps : CapId → Option CapEntry) : Nat → CapId → CapId → Bool
  | 0, _, _ => false
  | fuel + 1, ancestor, node =>
      match caps node with
      | none => false
      | some e =>
          match e.parent with
          | none => false
          | some p => if p == ancestor then true else isDescendantFuel caps fuel ancestor p

inductive IsAncestor (caps : CapId → Option CapEntry) : CapId → CapId → Prop where
  | parent (a b : CapId) (e : CapEntry) :
      caps b = some e → e.parent = some a → IsAncestor caps a b
  | step (a b c : CapId) (e : CapEntry) :
      caps c = some e → e.parent = some b → IsAncestor caps a b → IsAncestor caps a c

structure CSpaceInv (s : CSpaceState) : Prop where
  idMatch : ∀ cid : CapId, ∀ e : CapEntry, s.caps cid = some e → e.id = cid
  boundByNext : ∀ cid : CapId, ∀ e : CapEntry, s.caps cid = some e → cid < s.nextId
  parentLtChild : ∀ cid : CapId, ∀ e : CapEntry, ∀ p : CapId,
    s.caps cid = some e → e.parent = some p → p < cid
  parentExists : ∀ cid : CapId, ∀ e : CapEntry, ∀ p : CapId,
    s.caps cid = some e → e.parent = some p → ∃ pe : CapEntry, s.caps p = some pe
  rightsLeParent : ∀ cid : CapId, ∀ e : CapEntry, ∀ p : CapId, ∀ pe : CapEntry,
    s.caps cid = some e → e.parent = some p → s.caps p = some pe →
    CapRights.subset e.rights pe.rights = true
  aliveImpliesParentAlive : ∀ cid : CapId, ∀ e : CapEntry, ∀ p : CapId, ∀ pe : CapEntry,
    s.caps cid = some e → e.alive = true → e.parent = some p → s.caps p = some pe →
    pe.alive = true

theorem isAncestor_lt (s : CSpaceState) (hinv : CSpaceInv s) :
    ∀ a b : CapId, IsAncestor s.caps a b → a < b := by
  intro a b h
  induction h with
  | parent x e hc hp => exact hinv.parentLtChild _ e _ hc hp
  | step y z e hc hp _ ih =>
      have hbc := hinv.parentLtChild z e y hc hp
      exact Nat.lt_trans ih hbc

theorem isAncestor_irrefl (s : CSpaceState) (hinv : CSpaceInv s) (a : CapId) :
    ¬ IsAncestor s.caps a a := by
  intro h
  have hlt := isAncestor_lt s hinv a a h
  exact Nat.lt_irrefl a hlt

theorem isDescendantFuel_sound (caps : CapId → Option CapEntry) :
    ∀ fuel : Nat, ∀ a b : CapId, isDescendantFuel caps fuel a b = true → IsAncestor caps a b
  | 0, _, _, h => by cases h
  | fuel + 1, a, b, h => by
      simp only [isDescendantFuel] at h
      cases hc : caps b with
      | none => rw [hc] at h; simp at h
      | some e =>
          rw [hc] at h; dsimp only at h
          cases hp : e.parent with
          | none => rw [hp] at h; simp at h
          | some p =>
              rw [hp] at h
              by_cases heq : p = a
              · rw [heq] at hp; exact IsAncestor.parent a b e hc hp
              · have hne : (p == a) = false := by
                  cases hb : (p == a) with
                  | false => rfl
                  | true => exact absurd (eq_of_beq hb) heq
                simp [hne] at h
                exact IsAncestor.step a p b e hc hp (isDescendantFuel_sound caps fuel a p h)

theorem isDescendantFuel_mono (caps : CapId → Option CapEntry) :
    ∀ f1 f2 : Nat, f1 ≤ f2 → ∀ a b : CapId,
      isDescendantFuel caps f1 a b = true → isDescendantFuel caps f2 a b = true
  | 0, _, _, _, _, h => by cases h
  | f1 + 1, 0, hle, _, _, _ => absurd hle (Nat.not_succ_le_zero f1)
  | f1 + 1, f2 + 1, hle, a, b, h => by
      simp only [isDescendantFuel] at h ⊢
      cases hc : caps b with
      | none => rw [hc] at h; simp at h
      | some e =>
          simp only [hc] at h ⊢
          cases hp : e.parent with
          | none => rw [hp] at h; simp at h
          | some p =>
              simp only [hp] at h ⊢
              by_cases heq : p = a
              · rw [heq]; simp
              · have hne : (p == a) = false := by
                  cases hb : (p == a) with
                  | false => rfl
                  | true => exact absurd (eq_of_beq hb) heq
                simp [hne] at h ⊢
                exact isDescendantFuel_mono caps f1 f2 (Nat.le_of_succ_le_succ hle) a p h

theorem isDescendantFuel_complete (s : CSpaceState) (hinv : CSpaceInv s)
    (a b : CapId) (h : IsAncestor s.caps a b) :
    isDescendantFuel s.caps (b + 1) a b = true := by
  induction h with
  | parent x e hc hp =>
      simp [isDescendantFuel, hc, hp]
  | step y z e hc hp _ ih =>
      have hbc := hinv.parentLtChild z e y hc hp
      have hmono := isDescendantFuel_mono s.caps (y + 1) z hbc _ y ih
      simp only [isDescendantFuel, hc, hp]
      by_cases heq : y = a
      · rw [heq]; simp
      · have hne : (y == a) = false := by
          cases hb : (y == a) with
          | false => rfl
          | true => exact absurd (eq_of_beq hb) heq
        rw [hne]; simp [hmono]

theorem isDescendantFuel_sufficient (s : CSpaceState) (hinv : CSpaceInv s)
    (a b : CapId) (h : IsAncestor s.caps a b) :
    isDescendantFuel s.caps s.nextId a b = true := by
  have hb := isDescendantFuel_complete s hinv a b h
  have hbound : b < s.nextId := by
    cases h with
    | parent _ e hc _ => exact hinv.boundByNext b e hc
    | step _ _ e hc _ _ => exact hinv.boundByNext b e hc
  exact isDescendantFuel_mono s.caps (b + 1) s.nextId hbound a b hb

theorem isAncestor_rights_subset (s : CSpaceState) (hinv : CSpaceInv s)
    (a b : CapId) (h : IsAncestor s.caps a b) :
    ∀ ae be : CapEntry, s.caps a = some ae → s.caps b = some be →
      CapRights.subset be.rights ae.rights = true := by
  induction h with
  | parent x e hc hp =>
      intro ae be ha hb
      rw [hc] at hb; injection hb with hbe; subst hbe
      exact hinv.rightsLeParent x e _ ae hc hp ha
  | step y z e hc hp _ ih =>
      intro ae ce ha hc'
      rw [hc] at hc'; injection hc' with hce; subst hce
      rcases hinv.parentExists z e y hc hp with ⟨be, hbe⟩
      have hcb := hinv.rightsLeParent z e y be hc hp hbe
      have hba := ih ae be ha hbe
      exact capRights_subset_trans e.rights be.rights ae.rights hcb hba

def mintRootCap (s : CSpaceState) (objId : Nat) (rights : CapRights) : CSpaceState × CapId :=
  ({ caps := setCap s.caps s.nextId (some { id := s.nextId, parent := none, objId := objId, rights := rights, alive := true })
     nextId := s.nextId + 1 }, s.nextId)

def deriveCap (s : CSpaceState) (parentId : CapId) (reqRights : CapRights) : Option (CSpaceState × CapId) :=
  match s.caps parentId with
  | none => none
  | some pEntry =>
      if pEntry.alive && pEntry.rights.derive && CapRights.subset reqRights pEntry.rights then
        some ({
          caps := setCap s.caps s.nextId
            (some { id := s.nextId, parent := some parentId, objId := pEntry.objId, rights := reqRights, alive := true })
          nextId := s.nextId + 1
        }, s.nextId)
      else
        none

def grantCap (s : CSpaceState) (srcId : CapId) (reqRights : CapRights) : Option (CSpaceState × CapId) :=
  match s.caps srcId with
  | none => none
  | some pEntry =>
      if pEntry.alive && pEntry.rights.grant && CapRights.subset reqRights pEntry.rights then
        some ({
          caps := setCap s.caps s.nextId
            (some { id := s.nextId, parent := some srcId, objId := pEntry.objId, rights := reqRights, alive := true })
          nextId := s.nextId + 1
        }, s.nextId)
      else
        none

theorem grantCap_rejects_without_grant_right (s : CSpaceState) (srcId : CapId) (pE : CapEntry)
    (req : CapRights) (hp : s.caps srcId = some pE) (hng : pE.rights.grant = false) :
    grantCap s srcId req = none := by
  unfold grantCap
  rw [hp]
  simp [hng]

def revokeSubtree (s : CSpaceState) (rootId : CapId) : Option CSpaceState :=
  match s.caps rootId with
  | none => none
  | some rEntry =>
      if rEntry.alive && rEntry.rights.revoke then
        some {
          caps := fun cid =>
            match s.caps cid with
            | none => none
            | some e =>
                if isDescendantFuel s.caps s.nextId rootId cid then
                  some { id := e.id, parent := e.parent, objId := e.objId, rights := e.rights, alive := false }
                else
                  some e
          nextId := s.nextId
        }
      else
        none

def revokeSubtreeChecked (s : CSpaceState) (rootId : CapId) (fuel : Nat) : Option CSpaceState :=
  if fuel < s.nextId then none else revokeSubtree s rootId

theorem revokeSubtreeChecked_low_fuel_none (s : CSpaceState) (rootId : CapId) (fuel : Nat)
    (hlow : fuel < s.nextId) : revokeSubtreeChecked s rootId fuel = none := by
  unfold revokeSubtreeChecked
  simp [hlow]

def capAlive (s : CSpaceState) (cid : CapId) : Bool :=
  match s.caps cid with
  | some e => e.alive
  | none => false

theorem deriveCap_inv_eq (s s' : CSpaceState) (parentId childId : CapId) (req : CapRights)
    (h : deriveCap s parentId req = some (s', childId)) :
    ∃ pEntry : CapEntry,
      s.caps parentId = some pEntry ∧
      pEntry.alive = true ∧
      pEntry.rights.derive = true ∧
      CapRights.subset req pEntry.rights = true ∧
      childId = s.nextId ∧
      s' = {
        caps := setCap s.caps s.nextId
          (some { id := s.nextId, parent := some parentId, objId := pEntry.objId, rights := req, alive := true })
        nextId := s.nextId + 1
      } := by
  unfold deriveCap at h
  cases hp : s.caps parentId with
  | none => simp [hp] at h
  | some pEntry =>
      rw [hp] at h; dsimp only at h
      split at h
      · rename_i hg
        injection h with hpair
        have hs' : s' = {
          caps := setCap s.caps s.nextId
            (some { id := s.nextId, parent := some parentId, objId := pEntry.objId, rights := req, alive := true })
          nextId := s.nextId + 1
        } := (congrArg Prod.fst hpair).symm
        have hc' : childId = s.nextId := (congrArg Prod.snd hpair).symm
        simp only [Bool.and_eq_true] at hg
        exact ⟨pEntry, rfl, hg.1.1, hg.1.2, hg.2, hc', hs'⟩
      · exact nomatch h

theorem revokeSubtree_inv_eq (s s' : CSpaceState) (rootId : CapId)
    (h : revokeSubtree s rootId = some s') :
    ∃ rEntry : CapEntry,
      s.caps rootId = some rEntry ∧
      rEntry.alive = true ∧
      rEntry.rights.revoke = true ∧
      s' = {
        caps := fun cid =>
          match s.caps cid with
          | none => none
          | some e =>
              if isDescendantFuel s.caps s.nextId rootId cid then
                some { id := e.id, parent := e.parent, objId := e.objId, rights := e.rights, alive := false }
              else
                some e
        nextId := s.nextId
      } := by
  unfold revokeSubtree at h
  cases hr : s.caps rootId with
  | none => simp [hr] at h
  | some rEntry =>
      rw [hr] at h; dsimp only at h
      split at h
      · rename_i hg
        injection h with hs'
        simp only [Bool.and_eq_true] at hg
        exact ⟨rEntry, rfl, hg.1, hg.2, hs'.symm⟩
      · exact nomatch h

theorem mintRootCap_preserves_inv (s : CSpaceState) (objId : Nat) (rights : CapRights)
    (hinv : CSpaceInv s) : CSpaceInv (mintRootCap s objId rights).1 := by
  unfold mintRootCap
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid e hc
    dsimp only at hc
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; cases hc; exact heq.symm
    · rw [setCap_ne _ _ _ _ heq] at hc; exact hinv.idMatch cid e hc
  · intro cid e hc
    dsimp only at hc ⊢
    by_cases heq : cid = s.nextId
    · subst heq; exact Nat.lt_succ_self _
    · rw [setCap_ne _ _ _ _ heq] at hc; exact Nat.lt_succ_of_lt (hinv.boundByNext cid e hc)
  · intro cid e p hc hp
    dsimp only at hc
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; cases hc; cases hp
    · rw [setCap_ne _ _ _ _ heq] at hc; exact hinv.parentLtChild cid e p hc hp
  · intro cid e p hc hp
    dsimp only at hc ⊢
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; cases hc; cases hp
    · rw [setCap_ne _ _ _ _ heq] at hc
      rcases hinv.parentExists cid e p hc hp with ⟨pe, hpe⟩
      have hplt := hinv.boundByNext p pe hpe
      have hpne : p ≠ s.nextId := Nat.ne_of_lt hplt
      exact ⟨pe, by rw [setCap_ne _ _ _ _ hpne]; exact hpe⟩
  · intro cid e p pe hc hp hpe
    dsimp only at hc hpe
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; cases hc; cases hp
    · rw [setCap_ne _ _ _ _ heq] at hc
      have hplt := hinv.parentLtChild cid e p hc hp
      have hcb := hinv.boundByNext cid e hc
      have hpne : p ≠ s.nextId := Nat.ne_of_lt (Nat.lt_trans hplt hcb)
      rw [setCap_ne _ _ _ _ hpne] at hpe
      exact hinv.rightsLeParent cid e p pe hc hp hpe
  · intro cid e p pe hc ha hp hpe
    dsimp only at hc hpe
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; cases hc; cases hp
    · rw [setCap_ne _ _ _ _ heq] at hc
      have hplt := hinv.parentLtChild cid e p hc hp
      have hcb := hinv.boundByNext cid e hc
      have hpne : p ≠ s.nextId := Nat.ne_of_lt (Nat.lt_trans hplt hcb)
      rw [setCap_ne _ _ _ _ hpne] at hpe
      exact hinv.aliveImpliesParentAlive cid e p pe hc ha hp hpe

theorem derive_rights_subset (s s' : CSpaceState) (parentId childId : CapId) (req : CapRights)
    (h : deriveCap s parentId req = some (s', childId)) :
    ∃ pE cE : CapEntry,
      s.caps parentId = some pE ∧
      s'.caps childId = some cE ∧
      CapRights.subset cE.rights pE.rights = true := by
  rcases deriveCap_inv_eq s s' parentId childId req h with ⟨pE, hp, _, _, hsub, hcid, hs⟩
  subst hs; subst hcid
  exact ⟨pE, _, hp, setCap_self _ _ _, hsub⟩

theorem derive_cannot_forge_read (s : CSpaceState) (parentId : CapId) (pE : CapEntry) (req : CapRights)
    (hp : s.caps parentId = some pE) (hno : pE.rights.read = false) (hreq : req.read = true) :
    deriveCap s parentId req = none := by
  unfold deriveCap
  rw [hp]
  simp [CapRights.subset, hno, hreq]

theorem derive_cannot_forge_write (s : CSpaceState) (parentId : CapId) (pE : CapEntry) (req : CapRights)
    (hp : s.caps parentId = some pE) (hno : pE.rights.write = false) (hreq : req.write = true) :
    deriveCap s parentId req = none := by
  unfold deriveCap
  rw [hp]
  simp [CapRights.subset, hno, hreq]

theorem derive_cannot_forge_grant (s : CSpaceState) (parentId : CapId) (pE : CapEntry) (req : CapRights)
    (hp : s.caps parentId = some pE) (hno : pE.rights.grant = false) (hreq : req.grant = true) :
    deriveCap s parentId req = none := by
  unfold deriveCap
  rw [hp]
  simp [CapRights.subset, hno, hreq]

theorem derive_cannot_forge_exec (s : CSpaceState) (parentId : CapId) (pE : CapEntry) (req : CapRights)
    (hp : s.caps parentId = some pE) (hno : pE.rights.exec = false) (hreq : req.exec = true) :
    deriveCap s parentId req = none := by
  unfold deriveCap
  rw [hp]
  simp [CapRights.subset, hno, hreq]

theorem derive_cannot_forge_derive (s : CSpaceState) (parentId : CapId) (pE : CapEntry) (req : CapRights)
    (hp : s.caps parentId = some pE) (hno : pE.rights.derive = false) (hreq : req.derive = true) :
    deriveCap s parentId req = none := by
  unfold deriveCap
  rw [hp]
  simp [CapRights.subset, hno, hreq]

theorem derive_cannot_forge_revoke (s : CSpaceState) (parentId : CapId) (pE : CapEntry) (req : CapRights)
    (hp : s.caps parentId = some pE) (hno : pE.rights.revoke = false) (hreq : req.revoke = true) :
    deriveCap s parentId req = none := by
  unfold deriveCap
  rw [hp]
  simp [CapRights.subset, hno, hreq]

theorem derive_preserves_objId (s s' : CSpaceState) (parentId childId : CapId) (req : CapRights)
    (h : deriveCap s parentId req = some (s', childId)) :
    ∃ pE cE : CapEntry, s.caps parentId = some pE ∧ s'.caps childId = some cE ∧ cE.objId = pE.objId := by
  rcases deriveCap_inv_eq s s' parentId childId req h with ⟨pE, hp, _, _, _, hcid, hs⟩
  subst hs; subst hcid
  exact ⟨pE, _, hp, setCap_self _ _ _, rfl⟩

theorem derive_from_revoked_rejected (s : CSpaceState) (parentId : CapId) (pE : CapEntry) (req : CapRights)
    (hp : s.caps parentId = some pE) (hdead : pE.alive = false) :
    deriveCap s parentId req = none := by
  unfold deriveCap
  rw [hp]
  simp [hdead]

theorem derive_preserves_inv (s s' : CSpaceState) (parentId childId : CapId) (req : CapRights)
    (hinv : CSpaceInv s) (h : deriveCap s parentId req = some (s', childId)) :
    CSpaceInv s' := by
  rcases deriveCap_inv_eq s s' parentId childId req h with ⟨pEntry, hp, halive, _, hsub, _, hs⟩
  subst hs
  have hpb := hinv.boundByNext parentId pEntry hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid e hc
    dsimp only at hc
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; cases hc; exact heq.symm
    · rw [setCap_ne _ _ _ _ heq] at hc; exact hinv.idMatch cid e hc
  · intro cid e hc
    dsimp only at hc ⊢
    by_cases heq : cid = s.nextId
    · subst heq; exact Nat.lt_succ_self _
    · rw [setCap_ne _ _ _ _ heq] at hc; exact Nat.lt_succ_of_lt (hinv.boundByNext cid e hc)
  · intro cid e p hc hp'
    dsimp only at hc
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; injection hc with he; subst he; injection hp' with hpe; subst hpe; rw [heq]; exact hpb
    · rw [setCap_ne _ _ _ _ heq] at hc; exact hinv.parentLtChild cid e p hc hp'
  · intro cid e p hc hp'
    dsimp only at hc ⊢
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; injection hc with he; subst he; injection hp' with hpe; subst hpe
      have hne : parentId ≠ s.nextId := Nat.ne_of_lt hpb
      exact ⟨pEntry, by rw [setCap_ne _ _ _ _ hne]; exact hp⟩
    · rw [setCap_ne _ _ _ _ heq] at hc
      rcases hinv.parentExists cid e p hc hp' with ⟨pe, hpe⟩
      have hlt := hinv.boundByNext p pe hpe
      have hne : p ≠ s.nextId := Nat.ne_of_lt hlt
      exact ⟨pe, by rw [setCap_ne _ _ _ _ hne]; exact hpe⟩
  · intro cid e p pe hc hp' hpe
    dsimp only at hc hpe
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; injection hc with he; subst he; injection hp' with hpeq; subst hpeq
      have hne : parentId ≠ s.nextId := Nat.ne_of_lt hpb
      rw [setCap_ne _ _ _ _ hne, hp] at hpe
      injection hpe with hpe'
      subst hpe'
      exact hsub
    · rw [setCap_ne _ _ _ _ heq] at hc
      have hlt := hinv.parentLtChild cid e p hc hp'
      have hcb := hinv.boundByNext cid e hc
      have hne : p ≠ s.nextId := Nat.ne_of_lt (Nat.lt_trans hlt hcb)
      rw [setCap_ne _ _ _ _ hne] at hpe
      exact hinv.rightsLeParent cid e p pe hc hp' hpe
  · intro cid e p pe hc ha hp' hpe
    dsimp only at hc hpe
    by_cases heq : cid = s.nextId
    · rw [heq, setCap_self] at hc; injection hc with he; subst he; injection hp' with hpeq; subst hpeq
      have hne : parentId ≠ s.nextId := Nat.ne_of_lt hpb
      rw [setCap_ne _ _ _ _ hne, hp] at hpe
      injection hpe with hpe'
      subst hpe'
      exact halive
    · rw [setCap_ne _ _ _ _ heq] at hc
      have hlt := hinv.parentLtChild cid e p hc hp'
      have hcb := hinv.boundByNext cid e hc
      have hne : p ≠ s.nextId := Nat.ne_of_lt (Nat.lt_trans hlt hcb)
      rw [setCap_ne _ _ _ _ hne] at hpe
      exact hinv.aliveImpliesParentAlive cid e p pe hc ha hp' hpe

theorem revoke_deletes_all_descendants (s s' : CSpaceState) (rootId d : CapId)
    (hinv : CSpaceInv s) (hrev : revokeSubtree s rootId = some s')
    (hanc : IsAncestor s.caps rootId d) :
    capAlive s' d = false := by
  have hdesc := isDescendantFuel_sufficient s hinv rootId d hanc
  rcases revokeSubtree_inv_eq s s' rootId hrev with ⟨_, _, _, _, hs⟩
  subst hs
  unfold capAlive
  dsimp only
  cases hd : s.caps d with
  | none => simp
  | some de => simp [hdesc]

theorem revoke_preserves_self (s s' : CSpaceState) (rootId : CapId)
    (hinv : CSpaceInv s) (hrev : revokeSubtree s rootId = some s') :
    capAlive s' rootId = true := by
  rcases revokeSubtree_inv_eq s s' rootId hrev with ⟨rEntry, hr, halive, _, hs⟩
  subst hs
  have hnot : isDescendantFuel s.caps s.nextId rootId rootId = false := by
    cases hd : isDescendantFuel s.caps s.nextId rootId rootId with
    | false => rfl
    | true => exact absurd (isDescendantFuel_sound s.caps s.nextId rootId rootId hd) (isAncestor_irrefl s hinv rootId)
  unfold capAlive
  simp [hr, hnot, halive]

theorem revoke_preserves_non_descendants (s s' : CSpaceState) (rootId x : CapId)
    (hrev : revokeSubtree s rootId = some s')
    (hnot : ¬ IsAncestor s.caps rootId x) :
    s'.caps x = s.caps x := by
  rcases revokeSubtree_inv_eq s s' rootId hrev with ⟨_, _, _, _, hs⟩
  subst hs
  have hfalse : isDescendantFuel s.caps s.nextId rootId x = false := by
    cases hd : isDescendantFuel s.caps s.nextId rootId x with
    | false => rfl
    | true => exact absurd (isDescendantFuel_sound s.caps s.nextId rootId x hd) hnot
  dsimp only
  cases hx : s.caps x with
  | none => rfl
  | some xe => simp [hfalse]

theorem isAncestor_step_right (caps : CapId → Option CapEntry) (a b c : CapId)
    (e : CapEntry) (hab : IsAncestor caps a b) (hc : caps c = some e) (hp : e.parent = some b) :
    IsAncestor caps a c :=
  IsAncestor.step a b c e hc hp hab

theorem revoke_preserves_inv (s s' : CSpaceState) (rootId : CapId)
    (hinv : CSpaceInv s) (hrev : revokeSubtree s rootId = some s') :
    CSpaceInv s' := by
  rcases revokeSubtree_inv_eq s s' rootId hrev with ⟨_, _, _, _, hs⟩
  subst hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid e hc
    dsimp only at hc
    cases ho : s.caps cid with
    | none => simp [ho] at hc
    | some oe =>
        rw [ho] at hc; dsimp only at hc
        split at hc
        · injection hc with he; subst he; exact hinv.idMatch cid oe ho
        · injection hc with he; subst he; exact hinv.idMatch cid oe ho
  · intro cid e hc
    dsimp only at hc ⊢
    cases ho : s.caps cid with
    | none => simp [ho] at hc
    | some oe => exact hinv.boundByNext cid oe ho
  · intro cid e p hc hp
    dsimp only at hc
    cases ho : s.caps cid with
    | none => simp [ho] at hc
    | some oe =>
        rw [ho] at hc; dsimp only at hc
        split at hc
        · injection hc with he; subst he; exact hinv.parentLtChild cid oe p ho hp
        · injection hc with he; subst he; exact hinv.parentLtChild cid oe p ho hp
  · intro cid e p hc hp
    dsimp only at hc ⊢
    cases ho : s.caps cid with
    | none => simp [ho] at hc
    | some oe =>
        rw [ho] at hc; dsimp only at hc
        have hpo : oe.parent = some p := by
          split at hc
          · injection hc with he; subst he; exact hp
          · injection hc with he; subst he; exact hp
        rcases hinv.parentExists cid oe p ho hpo with ⟨pe, hpe⟩
        rw [hpe]; dsimp only
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  · intro cid e p pe hc hp hpe
    dsimp only at hc hpe
    cases ho : s.caps cid with
    | none => simp [ho] at hc
    | some oe =>
        rw [ho] at hc; dsimp only at hc
        cases hop : s.caps p with
        | none => simp [hop] at hpe
        | some ope =>
            rw [hop] at hpe; dsimp only at hpe
            have hpair : e.rights = oe.rights ∧ oe.parent = some p := by
              split at hc
              · injection hc with he; subst he; exact ⟨rfl, hp⟩
              · injection hc with he; subst he; exact ⟨rfl, hp⟩
            have hrp : pe.rights = ope.rights := by
              split at hpe
              · injection hpe with he; subst he; rfl
              · injection hpe with he; subst he; rfl
            rw [hpair.1, hrp]
            exact hinv.rightsLeParent cid oe p ope ho hpair.2 hop
  · intro cid e p pe hc ha hp hpe
    dsimp only at hc hpe
    cases ho : s.caps cid with
    | none => simp [ho] at hc
    | some oe =>
        rw [ho] at hc; dsimp only at hc
        cases hop : s.caps p with
        | none => simp [hop] at hpe
        | some ope =>
            rw [hop] at hpe; dsimp only at hpe
            have hcid_not : isDescendantFuel s.caps s.nextId rootId cid = false := by
              split at hc
              · injection hc with he; subst he; simp at ha
              · rename_i hne; exact Bool.eq_false_iff.mpr hne
            have hcid_info : oe.alive = true ∧ oe.parent = some p := by
              split at hc
              · injection hc with he; subst he; simp at ha
              · injection hc with he; subst he; exact ⟨ha, hp⟩
            have hp_not : isDescendantFuel s.caps s.nextId rootId p = false := by
              cases hpd : isDescendantFuel s.caps s.nextId rootId p with
              | false => rfl
              | true =>
                  have hanc_p := isDescendantFuel_sound s.caps s.nextId rootId p hpd
                  have hanc_c := isAncestor_step_right s.caps rootId p cid oe hanc_p ho hcid_info.2
                  have hdesc_c := isDescendantFuel_sufficient s hinv rootId cid hanc_c
                  rw [hdesc_c] at hcid_not
                  cases hcid_not
            rw [hp_not] at hpe
            simp only [Bool.false_eq_true, ite_false] at hpe
            injection hpe with hpeq
            rw [← hpeq]
            exact hinv.aliveImpliesParentAlive cid oe p ope ho hcid_info.1 hcid_info.2 hop

def fullRights : CapRights :=
  { read := true, write := true, exec := true, grant := true, derive := true, revoke := true }

def rwRights : CapRights :=
  { read := true, write := true, exec := false, grant := false, derive := true, revoke := true }

def roRights : CapRights :=
  { read := true, write := false, exec := false, grant := false, derive := false, revoke := false }

def emptyCSpace : CSpaceState :=
  { caps := fun _ => none, nextId := 0 }

theorem emptyCSpace_inv : CSpaceInv emptyCSpace :=
  { idMatch := fun _ _ h => by cases h
    boundByNext := fun _ _ h => by cases h
    parentLtChild := fun _ _ _ h _ => by cases h
    parentExists := fun _ _ _ h _ => by cases h
    rightsLeParent := fun _ _ _ _ h _ _ => by cases h
    aliveImpliesParentAlive := fun _ _ _ _ h _ _ _ => by cases h }

structure CapPtState where
  cspace : CSpaceState
  fp : FramePtState
  slotCap : PtSlot → Option CapId

def capPtRevokeAndTearDown (s : CapPtState) (rootId : CapId) : Option CapPtState :=
  match revokeSubtree s.cspace rootId with
  | none => none
  | some cs' =>
      let pt' : PtState := {
        entries := fun sl =>
          match s.slotCap sl with
          | some cid => if capAlive cs' cid then s.fp.pt.entries sl else .invalid
          | none => s.fp.pt.entries sl
        tlbiEpoch := s.fp.pt.tlbiEpoch + 1
      }
      some { cspace := cs', fp := { s.fp with pt := pt' }, slotCap := s.slotCap }

theorem capPt_revoke_clears_descendant_slot (s s' : CapPtState) (rootId d : CapId)
    (sl : PtSlot) (hinv : CSpaceInv s.cspace)
    (hbind : s.slotCap sl = some d)
    (hanc : IsAncestor s.cspace.caps rootId d)
    (hrev : capPtRevokeAndTearDown s rootId = some s') :
    s'.fp.pt.entries sl = .invalid := by
  unfold capPtRevokeAndTearDown at hrev
  cases hr : revokeSubtree s.cspace rootId with
  | none => simp [hr] at hrev
  | some cs' =>
      simp [hr] at hrev
      subst hrev
      have hdead := revoke_deletes_all_descendants s.cspace cs' rootId d hinv hr hanc
      simp [hbind, hdead]

theorem witness_cspace_dag_revoke_preserves_sibling :
    ∃ s0 s1 s2 s3 s4 : CSpaceState,
      mintRootCap emptyCSpace 42 fullRights = (s0, 0) ∧
      deriveCap s0 0 rwRights = some (s1, 1) ∧
      deriveCap s1 0 rwRights = some (s2, 2) ∧
      deriveCap s2 1 roRights = some (s3, 3) ∧
      revokeSubtree s3 1 = some s4 ∧
      capAlive s4 0 = true ∧
      capAlive s4 1 = true ∧
      capAlive s4 2 = true ∧
      capAlive s4 3 = false := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem witness_revoke_chain_no_fuel_escape :
    ∃ s0 s1 s2 s3 : CSpaceState,
      mintRootCap emptyCSpace 7 fullRights = (s0, 0) ∧
      deriveCap s0 0 rwRights = some (s1, 1) ∧
      deriveCap s1 1 roRights = some (s2, 2) ∧
      revokeSubtreeChecked s2 0 1 = none ∧
      revokeSubtree s2 0 = some s3 ∧
      capAlive s3 1 = false ∧
      capAlive s3 2 = false := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def asidMax : Nat := 65536
def asidMax8 : Nat := 256

def asidToHw (a : Nat) : BitVec 16 := BitVec.ofNat 16 a
def asidToHw8 (a : Nat) : BitVec 8 := BitVec.ofNat 8 a

theorem asidToHw8_inj (a1 a2 : Nat) (h1 : a1 < asidMax8) (h2 : a2 < asidMax8)
    (heq : asidToHw8 a1 = asidToHw8 a2) : a1 = a2 := by
  have hv := congrArg BitVec.toNat heq
  simp only [asidToHw8, BitVec.toNat_ofNat, asidMax8] at hv h1 h2
  have hm1 : a1 % 256 = a1 := Nat.mod_eq_of_lt h1
  have hm2 : a2 % 256 = a2 := Nat.mod_eq_of_lt h2
  rw [hm1, hm2] at hv
  exact hv

theorem witness_asid8_truncates_257_eq_1 : asidToHw8 1 = asidToHw8 257 := by
  decide

theorem asidToHw_inj (a1 a2 : Nat) (h1 : a1 < asidMax) (h2 : a2 < asidMax)
    (heq : asidToHw a1 = asidToHw a2) : a1 = a2 := by
  have hv := congrArg BitVec.toNat heq
  simp only [asidToHw, BitVec.toNat_ofNat, asidMax] at hv h1 h2
  have hm1 : a1 % 65536 = a1 := Nat.mod_eq_of_lt h1
  have hm2 : a2 % 65536 = a2 := Nat.mod_eq_of_lt h2
  rw [hm1, hm2] at hv
  exact hv

structure AsidTag where
  asid : Nat
  epoch : Nat
deriving DecidableEq, Repr

structure AsidState where
  epoch : Nat
  nextAsid : Nat
  assigned : VSpaceId → Option AsidTag
  tlbFlushedEpoch : Nat
  staleAsid : Nat → Bool
  tlbTags : AsidTag → Bool
  asidLimit : Nat := asidMax
  maxEpoch : Nat := 4294967295
  flushRequired : Bool := false

def hasCurrentAsid (s : AsidState) (vs : VSpaceId) : Bool :=
  match s.assigned vs with
  | some tag => (tag.epoch == s.epoch) && !s.flushRequired
  | none => false

def switchTtbr0 (s : AsidState) (vs : VSpaceId) : Option AsidTag :=
  if s.flushRequired then
    none
  else
    match s.assigned vs with
    | some tag => if (tag.epoch == s.epoch) && !(s.staleAsid tag.asid) then some tag else none
    | none => none

theorem switchTtbr0_rejects_when_flush_required (s : AsidState) (vs : VSpaceId)
    (hf : s.flushRequired = true) : switchTtbr0 s vs = none := by
  unfold switchTtbr0
  simp [hf]

theorem switchTtbr0_rejects_stale_epoch (s : AsidState) (vs : VSpaceId) (tag : AsidTag)
    (ha : s.assigned vs = some tag) (hne : tag.epoch ≠ s.epoch) :
    switchTtbr0 s vs = none := by
  unfold switchTtbr0
  split
  · rfl
  · rw [ha]
    have hf : (tag.epoch == s.epoch) = false := beq_eq_false_iff_ne.mpr hne
    simp [hf]

structure AsidInv (s : AsidState) : Prop where
  nextBound : 1 ≤ s.nextAsid ∧ s.nextAsid ≤ asidMax
  assignedValid : ∀ vs : VSpaceId, ∀ tag : AsidTag,
    s.assigned vs = some tag → 1 ≤ tag.asid ∧ tag.asid < asidMax ∧ tag.epoch ≤ s.epoch
  activeBelowNext : ∀ vs : VSpaceId, ∀ tag : AsidTag,
    s.assigned vs = some tag → tag.epoch = s.epoch → tag.asid < s.nextAsid
  activeInjective : ∀ vs1 vs2 : VSpaceId, ∀ t1 t2 : AsidTag,
    s.assigned vs1 = some t1 → s.assigned vs2 = some t2 →
    t1.epoch = s.epoch → t2.epoch = s.epoch → t1.asid = t2.asid → vs1 = vs2
  tlbEpochBound : s.tlbFlushedEpoch ≤ s.epoch
  tlbEpochCurrent : ∀ tag : AsidTag, s.tlbTags tag = true → tag.epoch ≤ s.epoch
  tlbAsidValid : ∀ tag : AsidTag, s.tlbTags tag = true → 1 ≤ tag.asid ∧ tag.asid < asidMax
  staleSound : ∀ a e : Nat, e < s.epoch → s.tlbTags ⟨a, e⟩ = true → s.staleAsid a = true

def allocAsid (s : AsidState) (vs : VSpaceId) : Option (AsidState × AsidTag) :=
  if !(s.flushRequired) && !(hasCurrentAsid s vs) && (s.nextAsid < s.asidLimit) && (s.nextAsid < asidMax) && !(s.staleAsid s.nextAsid) then
    let tag : AsidTag := { asid := s.nextAsid, epoch := s.epoch }
    some ({
      epoch := s.epoch
      nextAsid := s.nextAsid + 1
      assigned := fun k => if k = vs then some tag else s.assigned k
      tlbFlushedEpoch := s.tlbFlushedEpoch
      staleAsid := s.staleAsid
      tlbTags := fun t => if t = tag then true else s.tlbTags t
      asidLimit := s.asidLimit
      maxEpoch := s.maxEpoch
      flushRequired := s.flushRequired
    }, tag)
  else
    none

theorem allocAsid_rejects_already_current (s : AsidState) (vs : VSpaceId) (tag : AsidTag)
    (hf : s.flushRequired = false) (ha : s.assigned vs = some tag) (he : tag.epoch = s.epoch) :
    allocAsid s vs = none := by
  unfold allocAsid hasCurrentAsid
  simp [hf, ha, he]

def rolloverEpoch (s : AsidState) : AsidState :=
  let nextEp := if s.epoch + 1 ≥ s.maxEpoch then 0 else s.epoch + 1
  let wrapped := s.epoch + 1 ≥ s.maxEpoch
  { epoch := nextEp
    nextAsid := 1
    assigned := fun _ => none
    tlbFlushedEpoch := if wrapped then 0 else s.tlbFlushedEpoch
    staleAsid := fun a => s.staleAsid a || ((1 ≤ a) && (a < asidMax))
    tlbTags := s.tlbTags
    asidLimit := s.asidLimit
    maxEpoch := s.maxEpoch
    flushRequired := wrapped }

theorem rollover_wraparound_requires_flush (s : AsidState)
    (hwrap : s.epoch + 1 ≥ s.maxEpoch) (vs : VSpaceId) :
    (rolloverEpoch s).epoch = 0 ∧
    (rolloverEpoch s).flushRequired = true ∧
    allocAsid (rolloverEpoch s) vs = none ∧
    switchTtbr0 (rolloverEpoch s) vs = none := by
  unfold rolloverEpoch
  simp [hwrap, allocAsid, switchTtbr0]

def tlbiAside1is (s : AsidState) (a : Nat) : AsidState :=
  { epoch := s.epoch
    nextAsid := s.nextAsid
    assigned := s.assigned
    tlbFlushedEpoch := s.tlbFlushedEpoch
    staleAsid := fun k => if k = a then false else s.staleAsid k
    tlbTags := fun t => if (t.asid == a) && (t.epoch < s.epoch) then false else s.tlbTags t
    asidLimit := s.asidLimit
    maxEpoch := s.maxEpoch
    flushRequired := s.flushRequired }

def tlbiVmalle1is (s : AsidState) : AsidState :=
  { epoch := s.epoch
    nextAsid := s.nextAsid
    assigned := s.assigned
    tlbFlushedEpoch := s.epoch
    staleAsid := fun _ => false
    tlbTags := fun t => if t.epoch < s.epoch then false else s.tlbTags t
    asidLimit := s.asidLimit
    maxEpoch := s.maxEpoch
    flushRequired := false }

theorem allocAsid_inv_eq (s s' : AsidState) (vs : VSpaceId) (tag : AsidTag)
    (h : allocAsid s vs = some (s', tag)) :
    s.flushRequired = false ∧ hasCurrentAsid s vs = false ∧
    s.nextAsid < s.asidLimit ∧ s.nextAsid < asidMax ∧ s.staleAsid s.nextAsid = false ∧
    tag = { asid := s.nextAsid, epoch := s.epoch } ∧
    s' = {
      epoch := s.epoch
      nextAsid := s.nextAsid + 1
      assigned := fun k => if k = vs then some tag else s.assigned k
      tlbFlushedEpoch := s.tlbFlushedEpoch
      staleAsid := s.staleAsid
      tlbTags := fun t => if t = tag then true else s.tlbTags t
      asidLimit := s.asidLimit
      maxEpoch := s.maxEpoch
      flushRequired := s.flushRequired
    } := by
  unfold allocAsid at h
  split at h
  · rename_i hg
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2, rfl, rfl⟩
  · cases h

theorem active_asids_never_collide (s : AsidState) (hinv : AsidInv s)
    (vs1 vs2 : VSpaceId) (t1 t2 : AsidTag)
    (ha1 : s.assigned vs1 = some t1) (ha2 : s.assigned vs2 = some t2)
    (he1 : t1.epoch = s.epoch) (he2 : t2.epoch = s.epoch)
    (hne : vs1 ≠ vs2) :
    t1.asid ≠ t2.asid ∧ asidToHw t1.asid ≠ asidToHw t2.asid := by
  have hneq : t1.asid ≠ t2.asid := by
    intro heq
    exact hne (hinv.activeInjective vs1 vs2 t1 t2 ha1 ha2 he1 he2 heq)
  have hlt1 := (hinv.assignedValid vs1 t1 ha1).2.1
  have hlt2 := (hinv.assignedValid vs2 t2 ha2).2.1
  exact ⟨hneq, fun hhw => hneq (asidToHw_inj t1.asid t2.asid hlt1 hlt2 hhw)⟩

theorem allocAsid_valid_16bit (s s' : AsidState) (vs : VSpaceId) (tag : AsidTag)
    (hinv : AsidInv s) (h : allocAsid s vs = some (s', tag)) :
    1 ≤ tag.asid ∧ tag.asid < asidMax ∧ tag.epoch = s.epoch := by
  rcases allocAsid_inv_eq s s' vs tag h with ⟨_, _, _, hlt, _, ht, _⟩
  subst ht
  exact ⟨hinv.nextBound.1, hlt, rfl⟩

theorem zero_stale_reuse_before_tlbi (s s' : AsidState) (vs : VSpaceId) (tag : AsidTag)
    (hinv : AsidInv s) (h : allocAsid s vs = some (s', tag)) :
    ∀ e : Nat, e < s.epoch → s.tlbTags ⟨tag.asid, e⟩ = false := by
  rcases allocAsid_inv_eq s s' vs tag h with ⟨_, _, _, _, hns, ht, _⟩
  subst ht
  intro e he
  cases htval : s.tlbTags ⟨s.nextAsid, e⟩ with
  | false => rfl
  | true =>
      have hst := hinv.staleSound s.nextAsid e he htval
      rw [hns] at hst; cases hst

theorem allocAsid_preserves_inv (s s' : AsidState) (vs : VSpaceId) (tag : AsidTag)
    (hinv : AsidInv s) (h : allocAsid s vs = some (s', tag)) : AsidInv s' := by
  rcases allocAsid_inv_eq s s' vs tag h with ⟨_, _, _, hlt, _, ht, hs⟩
  subst hs; subst ht
  refine ⟨?_, ?_, ?_, ?_, hinv.tlbEpochBound, ?_, ?_, ?_⟩
  · dsimp only; have hb := hinv.nextBound; exact ⟨Nat.le_trans hb.1 (Nat.le_succ _), Nat.succ_le_of_lt hlt⟩
  · intro k t hk
    dsimp only at hk
    split at hk
    · cases hk; exact ⟨hinv.nextBound.1, hlt, Nat.le_refl _⟩
    · exact hinv.assignedValid k t hk
  · intro k t hk he
    dsimp only at hk he
    split at hk
    · cases hk; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hinv.activeBelowNext k t hk he)
  · intro v1 v2 t1 t2 h1 h2 he1 he2 haeq
    dsimp only at h1 h2 he1 he2
    by_cases hv1 : v1 = vs <;> by_cases hv2 : v2 = vs
    · rw [hv1, hv2]
    · simp [hv1] at h1; subst h1
      simp [hv2] at h2
      have hlt2 := hinv.activeBelowNext v2 t2 h2 he2
      dsimp only at haeq; omega
    · simp [hv1] at h1
      simp [hv2] at h2; subst h2
      have hlt1 := hinv.activeBelowNext v1 t1 h1 he1
      dsimp only at haeq; omega
    · simp [hv1] at h1; simp [hv2] at h2
      exact hinv.activeInjective v1 v2 t1 t2 h1 h2 he1 he2 haeq
  · intro t ht
    dsimp only at ht ⊢
    split at ht
    · rename_i heq; subst heq; exact Nat.le_refl _
    · exact hinv.tlbEpochCurrent t ht
  · intro t ht
    dsimp only at ht ⊢
    split at ht
    · rename_i heq; subst heq; exact ⟨hinv.nextBound.1, hlt⟩
    · exact hinv.tlbAsidValid t ht
  · intro a e he ht
    dsimp only at ht ⊢
    have hne : ({ asid := a, epoch := e } : AsidTag) ≠ { asid := s.nextAsid, epoch := s.epoch } := by
      intro heq; injection heq with _ hepeq; subst hepeq; exact Nat.lt_irrefl _ he
    simp [hne] at ht
    exact hinv.staleSound a e he ht

theorem rollover_bumps_epoch (s : AsidState) (hnowrap : s.epoch + 1 < s.maxEpoch) :
    (rolloverEpoch s).epoch = s.epoch + 1 ∧ (rolloverEpoch s).nextAsid = 1 := by
  have hnot : ¬(s.epoch + 1 ≥ s.maxEpoch) := Nat.not_le_of_gt hnowrap
  simp [rolloverEpoch, hnot]

theorem rolloverEpoch_preserves_inv (s : AsidState) (hinv : AsidInv s)
    (hnowrap : s.epoch + 1 < s.maxEpoch) :
    AsidInv (rolloverEpoch s) := by
  have hnot : ¬(s.epoch + 1 ≥ s.maxEpoch) := Nat.not_le_of_gt hnowrap
  unfold rolloverEpoch
  simp only [hnot, ite_false]
  refine ⟨⟨Nat.le_refl 1, Nat.succ_le_of_lt (by unfold asidMax; exact Nat.zero_lt_succ 65535)⟩, ?_, ?_, ?_, ?_, ?_, hinv.tlbAsidValid, ?_⟩
  · intro _ _ ha; cases ha
  · intro _ _ ha _; cases ha
  · intro _ _ _ _ ha _ _ _ _; cases ha
  · dsimp only; exact Nat.le_succ_of_le hinv.tlbEpochBound
  · intro tag ht
    have hcur := hinv.tlbEpochCurrent tag ht
    dsimp only; exact Nat.le_succ_of_le hcur
  · intro a e _ ht
    dsimp only
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr (hinv.tlbAsidValid ⟨a, e⟩ ht)

theorem allocAsid_after_rollover_rejected_without_tlbi (s : AsidState) (vs : VSpaceId) :
    allocAsid (rolloverEpoch s) vs = none := by
  unfold allocAsid rolloverEpoch
  simp [asidMax]

theorem tlbiAside1is_preserves_inv (s : AsidState) (a : Nat) (hinv : AsidInv s) :
    AsidInv (tlbiAside1is s a) := by
  unfold tlbiAside1is
  refine ⟨hinv.nextBound, hinv.assignedValid, hinv.activeBelowNext, hinv.activeInjective,
          hinv.tlbEpochBound, ?_, ?_, ?_⟩
  · intro tag ht
    dsimp only at ht
    split at ht
    · cases ht
    · exact hinv.tlbEpochCurrent tag ht
  · intro tag ht
    dsimp only at ht
    split at ht
    · cases ht
    · exact hinv.tlbAsidValid tag ht
  · intro k e he ht
    dsimp only at ht ⊢
    by_cases hka : k = a
    · subst hka; simp [he] at ht
    · have hne : ((k == a) && (e < s.epoch)) = false := by
        cases hb : (k == a) with
        | false => rfl
        | true => exact absurd (eq_of_beq hb) hka
      simp [hne] at ht
      simp [hka]
      exact hinv.staleSound k e he ht

theorem tlbiAside1is_clears_target_stale (s : AsidState) (a e : Nat) (he : e < s.epoch) :
    (tlbiAside1is s a).tlbTags ⟨a, e⟩ = false := by
  unfold tlbiAside1is
  simp [he]

theorem tlbiVmalle1is_flushes_all_stale (s : AsidState) :
    (tlbiVmalle1is s).tlbFlushedEpoch = (tlbiVmalle1is s).epoch ∧
    (∀ a e : Nat, e < (tlbiVmalle1is s).epoch → (tlbiVmalle1is s).tlbTags ⟨a, e⟩ = false) := by
  unfold tlbiVmalle1is
  refine ⟨rfl, ?_⟩
  intro a e he
  simp [he]

theorem tlbiVmalle1is_preserves_inv (s : AsidState) (hinv : AsidInv s) :
    AsidInv (tlbiVmalle1is s) := by
  unfold tlbiVmalle1is
  refine ⟨hinv.nextBound, hinv.assignedValid, hinv.activeBelowNext, hinv.activeInjective,
          Nat.le_refl _, ?_, ?_, ?_⟩
  · intro tag ht
    dsimp only at ht
    split at ht
    · cases ht
    · exact hinv.tlbEpochCurrent tag ht
  · intro tag ht
    dsimp only at ht
    split at ht
    · cases ht
    · exact hinv.tlbAsidValid tag ht
  · intro a e he ht
    simp [he] at ht

theorem rollover_then_vmalle1is_allows_alloc (s : AsidState) (vs : VSpaceId)
    (hlim : 1 < s.asidLimit) (hnowrap : s.epoch + 1 < s.maxEpoch) :
    ∃ s' : AsidState,
      allocAsid (tlbiVmalle1is (rolloverEpoch s)) vs = some (s', { asid := 1, epoch := s.epoch + 1 }) := by
  have hnot : ¬(s.epoch + 1 ≥ s.maxEpoch) := Nat.not_le_of_gt hnowrap
  unfold allocAsid tlbiVmalle1is rolloverEpoch hasCurrentAsid
  simp [hnot, hlim, asidMax]

def initAsidState : AsidState :=
  { epoch := 0
    nextAsid := 1
    assigned := fun _ => none
    tlbFlushedEpoch := 0
    staleAsid := fun _ => false
    tlbTags := fun _ => false }

theorem initAsidState_inv : AsidInv initAsidState :=
  { nextBound := ⟨Nat.le_refl 1, Nat.succ_le_of_lt (by unfold asidMax; exact Nat.zero_lt_succ 65535)⟩
    assignedValid := fun _ _ h => by cases h
    activeBelowNext := fun _ _ h _ => by cases h
    activeInjective := fun _ _ _ _ h _ _ _ _ => by cases h
    tlbEpochBound := Nat.le_refl 0
    tlbEpochCurrent := fun _ h => by cases h
    tlbAsidValid := fun _ h => by cases h
    staleSound := fun _ _ _ h => by cases h }

theorem witness_asid_rollover_cycle :
    ∃ s1 s2 s3 s4 : AsidState,
      allocAsid initAsidState 0 = some (s1, { asid := 1, epoch := 0 }) ∧
      allocAsid s1 1 = some (s2, { asid := 2, epoch := 0 }) ∧
      allocAsid s1 0 = none ∧
      allocAsid (rolloverEpoch s2) 2 = none ∧
      s3 = tlbiAside1is (rolloverEpoch s2) 1 ∧
      allocAsid s3 2 = some (s4, { asid := 1, epoch := 1 }) ∧
      switchTtbr0 s3 0 = none ∧
      s3.tlbTags ⟨1, 0⟩ = false ∧
      s3.tlbTags ⟨2, 0⟩ = true := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem witness_asid_8bit_and_rollover_wrap :
    let s8 : AsidState := { initAsidState with asidLimit := asidMax8, maxEpoch := 2, epoch := 1 }
    let sr := rolloverEpoch s8
    sr.epoch = 0 ∧
    sr.flushRequired = true ∧
    allocAsid sr 0 = none ∧
    switchTtbr0 sr 0 = none ∧
    (tlbiVmalle1is sr).flushRequired = false := by
  decide

inductive BbmTlbiOp where
  | none
  | vmalle1isAll
  | vae1isLeaf (asid : BitVec 16) (va : BitVec 64)
deriving DecidableEq, Repr

structure BbmPteSlot where
  live : Bool
  breaking : Bool
  pteCleared : Bool
  dsbIshstDone : Bool
  tlbiOp : BbmTlbiOp
  dsbIshDone : Bool
  isbDone : Bool
  refcount : Nat
deriving DecidableEq, Repr

inductive VmsaBbmErr where
  | invalidTransition
  | unalignedPa
  | missingDsbIshst
  | missingQuiescence
  | wxViolation
  | invalidVa
  | alreadyMapped
  | notMapped
  | refcountPrematureDrop
deriving DecidableEq, Repr

def bbmBreakStep (s : BbmPteSlot) (paAligned : Bool) : Except VmsaBbmErr BbmPteSlot :=
  if !s.live || s.breaking then .error .invalidTransition
  else if !paAligned then .error .unalignedPa
  else .ok {
    s with
    live := false
    breaking := true
    pteCleared := true
    dsbIshstDone := false
    tlbiOp := .none
    dsbIshDone := false
    isbDone := false
  }

def bbmDsbIshstStep (s : BbmPteSlot) : Except VmsaBbmErr BbmPteSlot :=
  if !s.breaking || !s.pteCleared then .error .invalidTransition
  else .ok { s with dsbIshstDone := true }

def bbmTlbiAndSyncStep (s : BbmPteSlot) (asid : BitVec 16) (va : BitVec 64) :
    Except VmsaBbmErr BbmPteSlot :=
  if !s.breaking || !s.pteCleared then .error .invalidTransition
  else if !s.dsbIshstDone then .error .missingDsbIshst
  else
    let op := if asid == 0#16 then .vmalle1isAll else .vae1isLeaf asid va
    .ok {
      s with
      breaking := false
      tlbiOp := op
      dsbIshDone := true
      isbDone := true
    }

def bbmReleaseRefcountStep (s : BbmPteSlot) : Except VmsaBbmErr BbmPteSlot :=
  if s.live || s.breaking || (s.tlbiOp == .none) || !s.dsbIshDone || !s.isbDone then
    .error .refcountPrematureDrop
  else if s.refcount == 0 then
    .error .invalidTransition
  else
    .ok { s with refcount := s.refcount - 1 }

def capPtRevokeBbmProtocol (s : BbmPteSlot) (asid : BitVec 16) (va : BitVec 64) :
    Except VmsaBbmErr BbmPteSlot := do
  let s1 ← bbmBreakStep s true
  let s2 ← bbmDsbIshstStep s1
  let s3 ← bbmTlbiAndSyncStep s2 asid va
  bbmReleaseRefcountStep s3

def bbmMakeChecked (s : BbmPteSlot) (newPa : BitVec 64) (attr : Nat) (ap : BitVec 8)
    (uxn pxn : Bool) : Except VmsaBbmErr BbmPteSlot :=
  if s.live then .error .invalidTransition
  else if s.breaking || !s.dsbIshDone || !s.isbDone then .error .missingQuiescence
  else if newPa == 0#64 || (newPa &&& 0xFFF#64) != 0#64 ||
          (newPa &&& ~~~0x0000_FFFF_FFFF_F000#64) != 0#64 then
    .error .unalignedPa
  else
    let apBits := ap &&& 3#8
    let isWritable := (apBits == 0#8) || (apBits == 1#8)
    let isUser := (apBits == 1#8) || (apBits == 3#8)
    let isDevice := attr == 2
    if (isWritable && (!uxn || !pxn)) || (isUser && !pxn) || (isDevice && (!uxn || !pxn)) then
      .error .wxViolation
    else
      .ok { s with live := true, breaking := false }

structure AsidAllocState where
  nextAsid : BitVec 16
  generation : BitVec 64
  maxAsid : BitVec 16
  tlbiVmalle1isIssued : Bool
deriving DecidableEq, Repr

def asidAllocNextStep (a : AsidAllocState) : BitVec 16 × BitVec 64 × Bool × AsidAllocState :=
  if a.nextAsid < a.maxAsid then
    let asid := a.nextAsid
    (asid, a.generation, false, { a with nextAsid := asid + 1#16, tlbiVmalle1isIssued := false })
  else
    let gen' := a.generation + 1#64
    let genSafe := if gen' == 0#64 then 1#64 else gen'
    (1#16, genSafe, true, { a with nextAsid := 2#16, generation := genSafe, tlbiVmalle1isIssued := true })

structure El0DomainPtState where
  domainId : BitVec 32
  asid : BitVec 16
  asidGeneration : BitVec 64
  l0Pa : BitVec 64
  mappedVas : List (BitVec 64)
  ptPages : BitVec 32
deriving DecidableEq, Repr

def vmsaEl0VaLimit64 : BitVec 64 := 0x0001_0000_0000_0000#64

def el0DomainMapPage (pt : El0DomainPtState) (va pa : BitVec 64) (attr : Nat) (permExec permWrite : Bool) :
    Except VmsaBbmErr El0DomainPtState :=
  if pt.domainId == 0#32 || pt.asid == 0#16 || pt.asidGeneration == 0#64 || pt.l0Pa == 0#64 then
    .error .invalidTransition
  else if va ≥ vmsaEl0VaLimit64 || (va &&& 0xFFF#64) != 0#64 then
    .error .invalidVa
  else if pa == 0#64 || (pa &&& 0xFFF#64) != 0#64 ||
          (pa &&& ~~~0x0000_FFFF_FFFF_F000#64) != 0#64 then
    .error .unalignedPa
  else if permWrite && permExec then
    .error .wxViolation
  else if attr == 2 && permExec then
    .error .wxViolation
  else if pt.mappedVas.contains va then
    .error .alreadyMapped
  else
    .ok { pt with mappedVas := va :: pt.mappedVas }

def el0DomainUnmapPage (pt : El0DomainPtState) (va : BitVec 64) :
    Except VmsaBbmErr El0DomainPtState :=
  if va ≥ vmsaEl0VaLimit64 || (va &&& 0xFFF#64) != 0#64 then
    .error .invalidVa
  else if !pt.mappedVas.contains va then
    .error .notMapped
  else
    .ok { pt with mappedVas := pt.mappedVas.filter (· != va) }

theorem bbmTlbiAndSyncStep_rejects_missing_dsb_ishst (s : BbmPteSlot)
    (asid : BitVec 16) (va : BitVec 64)
    (hNoDsb : s.dsbIshstDone = false) :
    bbmTlbiAndSyncStep s asid va = .error .missingDsbIshst ∨
    bbmTlbiAndSyncStep s asid va = .error .invalidTransition := by
  unfold bbmTlbiAndSyncStep
  by_cases h1 : (!s.breaking || !s.pteCleared) = true
  · right; simp [h1]
  · left; simp [h1, hNoDsb]

theorem bbmTlbiAndSyncStep_zero_asid_issues_vmalle1isAll (s s' : BbmPteSlot) (va : BitVec 64)
    (h : bbmTlbiAndSyncStep s 0#16 va = .ok s') :
    s'.tlbiOp = .vmalle1isAll ∧ s'.dsbIshDone = true ∧ s'.isbDone = true := by
  unfold bbmTlbiAndSyncStep at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      exact ⟨rfl, rfl, rfl⟩

theorem bbmMakeChecked_rejects_wx_user_or_device_exec (s : BbmPteSlot) (newPa : BitVec 64)
    (attr : Nat) (ap : BitVec 8) (uxn pxn : Bool)
    (hReady : s.live = false ∧ s.breaking = false ∧ s.dsbIshDone = true ∧ s.isbDone = true)
    (hPa : newPa ≠ 0#64 ∧ (newPa &&& 0xFFF#64) = 0#64 ∧
      (newPa &&& ~~~0x0000_FFFF_FFFF_F000#64) = 0#64)
    (hBad : (((ap &&& 3#8) == 0#8 || (ap &&& 3#8) == 1#8) && (!uxn || !pxn)) = true ∨
      (((ap &&& 3#8) == 1#8 || (ap &&& 3#8) == 3#8) && !pxn) = true ∨
      (attr == 2 && (!uxn || !pxn)) = true) :
    bbmMakeChecked s newPa attr ap uxn pxn = .error .wxViolation := by
  unfold bbmMakeChecked
  have hPa1 : (newPa == 0#64) = false := beq_eq_false_iff_ne.mpr hPa.1
  have hPa2 : ((newPa &&& 0xFFF#64) != 0#64) = false := by simp [hPa.2.1]
  have hPa3 : ((newPa &&& ~~~0x0000_FFFF_FFFF_F000#64) != 0#64) = false := by
    rw [hPa.2.2]; rfl
  simp only [hReady.1, hReady.2.1, hReady.2.2.1, hReady.2.2.2, hPa1, hPa2, hPa3,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rcases hBad with h | h | h <;> simp [h]

theorem asidAllocNextStep_wrap_issues_vmalle1is_and_bumps_generation (a : AsidAllocState)
    (hSat : ¬(a.nextAsid < a.maxAsid)) :
    let (_, gen', cleared, a') := asidAllocNextStep a
    cleared = true ∧ a'.tlbiVmalle1isIssued = true ∧ gen' ≠ 0#64 ∧ a'.nextAsid = 2#16 := by
  unfold asidAllocNextStep
  simp only [hSat, ↓reduceIte]
  by_cases hz : (a.generation + 1#64 == 0#64) = true
  · simp [hz]
  · simp [hz]
    exact beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hz)

theorem bbmReleaseRefcountStep_rejects_live_or_unflushed_pte (s : BbmPteSlot)
    (hUnsafe : s.live = true ∨ s.breaking = true ∨ s.tlbiOp = .none ∨
      s.dsbIshDone = false ∨ s.isbDone = false) :
    bbmReleaseRefcountStep s = .error .refcountPrematureDrop := by
  unfold bbmReleaseRefcountStep
  rcases hUnsafe with h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]

theorem capPtRevokeBbmProtocol_enforces_break_dsb_tlbi_before_refcount
    (s s' : BbmPteSlot) (asid : BitVec 16) (va : BitVec 64)
    (h : capPtRevokeBbmProtocol s asid va = .ok s') :
    s.live = true ∧ s.refcount > 0 ∧
    s'.live = false ∧ s'.breaking = false ∧
    s'.dsbIshstDone = true ∧ s'.dsbIshDone = true ∧ s'.isbDone = true ∧
    s'.refcount = s.refcount - 1 := by
  unfold capPtRevokeBbmProtocol at h
  cases hb : bbmBreakStep s true with
  | error e => simp [hb, Bind.bind, Except.bind] at h
  | ok s1 =>
    cases hd : bbmDsbIshstStep s1 with
    | error e => simp [hb, hd, Bind.bind, Except.bind] at h
    | ok s2 =>
      cases ht : bbmTlbiAndSyncStep s2 asid va with
      | error e => simp [hb, hd, ht, Bind.bind, Except.bind] at h
      | ok s3 =>
        simp only [hb, hd, ht, Bind.bind, Except.bind] at h
        unfold bbmBreakStep at hb
        by_cases h1 : (!s.live || s.breaking) = true
        · simp [h1] at hb
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hb
          cases hb
          unfold bbmDsbIshstStep at hd
          simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hd
          cases hd
          unfold bbmTlbiAndSyncStep at ht
          simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at ht
          cases ht
          unfold bbmReleaseRefcountStep at h
          dsimp only at h
          by_cases hAsid : (asid == 0#16) = true <;> by_cases hRef : (s.refcount == 0) = true
          · simp [hAsid, hRef] at h
          · simp only [hAsid, hRef, ↓reduceIte, Bool.false_or, Bool.not_true, Bool.or_self,
              Bool.false_eq_true] at h
            have hLive : s.live = true := by cases hl : s.live <;> simp_all
            have hr : s.refcount > 0 := Nat.pos_of_ne_zero fun hz => hRef (beq_iff_eq.mpr hz)
            cases h
            exact ⟨hLive, hr, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp [hAsid, hRef] at h
          · simp only [hAsid, hRef, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_true,
              Bool.or_self] at h
            have hLive : s.live = true := by cases hl : s.live <;> simp_all
            have hr : s.refcount > 0 := Nat.pos_of_ne_zero fun hz => hRef (beq_iff_eq.mpr hz)
            cases h
            exact ⟨hLive, hr, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem el0DomainMapPage_rejects_kernel_va_wx_and_device_exec (pt : El0DomainPtState)
    (va pa : BitVec 64) :
    (va ≥ vmsaEl0VaLimit64 → el0DomainMapPage pt va pa 0 false false ≠ .ok pt) ∧
    (el0DomainMapPage pt 0x1000#64 0x2000#64 0 true true ≠ .ok { pt with mappedVas := 0x1000#64 :: pt.mappedVas }) ∧
    (el0DomainMapPage pt 0x1000#64 0x2000#64 2 true false ≠ .ok { pt with mappedVas := 0x1000#64 :: pt.mappedVas }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hK hOk
    unfold el0DomainMapPage at hOk
    split at hOk
    · contradiction
    · simp [hK] at hOk
  · intro hOk
    unfold el0DomainMapPage at hOk
    repeat (split at hOk <;> try contradiction)
  · intro hOk
    unfold el0DomainMapPage at hOk
    repeat (split at hOk <;> try contradiction)

end BraceKernel
