set_option autoImplicit false

namespace BraceCve

structure VulnCapHandle where
  slot : Nat
  gen : Nat
deriving DecidableEq, Repr

structure VulnCapEntry where
  gen : Nat
  parentSlot : Nat
  parentGen : Nat
  privileged : Bool
  alive : Bool
deriving DecidableEq, Repr

structure VulnCSpace where
  slots : Nat → Option VulnCapEntry
  nextGen : Nat
  modulus : Nat

def setVulnSlot (m : Nat → Option VulnCapEntry) (sl : Nat) (e : Option VulnCapEntry) :
    Nat → Option VulnCapEntry :=
  fun k => if k = sl then e else m k

def vulnWrapGen (g modulus : Nat) : Nat :=
  (g + 1) % modulus

def vulnLookup (s : VulnCSpace) (h : VulnCapHandle) : Option VulnCapEntry :=
  match s.slots h.slot with
  | some e => if e.alive && (e.gen == h.gen) then some e else none
  | none => none

def vulnInsert (s : VulnCSpace) (sl parentSlot parentGen : Nat) (privileged : Bool) : VulnCSpace :=
  let g := s.nextGen
  {
    slots := setVulnSlot s.slots sl (some {
      gen := g
      parentSlot := parentSlot
      parentGen := parentGen
      privileged := privileged
      alive := true
    })
    nextGen := vulnWrapGen g s.modulus
    modulus := s.modulus
  }

def vulnRevokeByParentSlotOnly (s : VulnCSpace) (targetSlot : Nat) : VulnCSpace :=
  {
    slots := fun sl =>
      match s.slots sl with
      | none => none
      | some e =>
          if sl = targetSlot || e.parentSlot = targetSlot then
            some { e with alive := false }
          else
            some e
    nextGen := s.nextGen
    modulus := s.modulus
  }

def vulnRefcountInc32 (r : Nat) : Nat :=
  (r + 1) % 4294967296

theorem cve_2016_7644_gen_wrap_uaf_vulnerable_witness :
    ∃ (s0 s1 s2 : VulnCSpace) (stale : VulnCapHandle) (oldE newE : VulnCapEntry),
      stale.slot = 0 ∧
      stale.gen = 1 ∧
      s1 = vulnInsert s0 0 99 0 false ∧
      vulnLookup s1 stale = some oldE ∧
      oldE.privileged = false ∧
      s2.modulus = s1.modulus ∧
      s2.nextGen = stale.gen ∧
      vulnLookup (vulnInsert s2 0 99 0 true) stale = some newE ∧
      newE.privileged = true ∧
      newE.alive = true := by
  let s0 : VulnCSpace := { slots := fun _ => none, nextGen := 1, modulus := 4 }
  let s1 := vulnInsert s0 0 99 0 false
  let s2 : VulnCSpace := { slots := fun _ => none, nextGen := vulnWrapGen 4 4, modulus := 4 }
  let stale : VulnCapHandle := { slot := 0, gen := 1 }
  let oldE : VulnCapEntry := { gen := 1, parentSlot := 99, parentGen := 0, privileged := false, alive := true }
  let newE : VulnCapEntry := { gen := 1, parentSlot := 99, parentGen := 0, privileged := true, alive := true }
  refine ⟨s0, s1, s2, stale, oldE, newE, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · decide
  · decide
  · decide

theorem cve_2016_7644_refcount_wrap_uaf_vulnerable_witness :
    ∃ (r : Nat),
      r = 4294967295 ∧
      r > 0 ∧
      vulnRefcountInc32 r = 0 := by
  refine ⟨4294967295, rfl, by omega, ?_⟩
  decide

theorem cve_2016_7644_missing_parent_gen_alias_witness :
    ∃ (eChild eNewParent : VulnCapEntry),
      eChild.parentSlot = 3 ∧
      eChild.parentGen = 1 ∧
      eNewParent.gen = 2 ∧
      eChild.parentSlot = 3 ∧
      eChild.parentGen ≠ eNewParent.gen := by
  let eChild : VulnCapEntry := { gen := 5, parentSlot := 3, parentGen := 1, privileged := false, alive := true }
  let eNewParent : VulnCapEntry := { gen := 2, parentSlot := 0, parentGen := 0, privileged := true, alive := true }
  refine ⟨eChild, eNewParent, rfl, rfl, rfl, rfl, by decide⟩

theorem cve_2017_13861_orphan_child_vulnerable_witness :
    ∃ (s sRevoked : VulnCSpace) (unrelatedChild orphanChild : VulnCapEntry),
      s.slots 1 = some unrelatedChild ∧
      unrelatedChild.parentSlot = 0 ∧
      unrelatedChild.parentGen = 2 ∧
      unrelatedChild.alive = true ∧
      s.slots 2 = some orphanChild ∧
      orphanChild.parentSlot = 9 ∧
      orphanChild.parentGen = 1 ∧
      orphanChild.alive = true ∧
      sRevoked = vulnRevokeByParentSlotOnly s 0 ∧
      (∃ e1, sRevoked.slots 1 = some e1 ∧ e1.alive = false) ∧
      (∃ e2, sRevoked.slots 2 = some e2 ∧ e2.alive = true) := by
  let newParent : VulnCapEntry := { gen := 2, parentSlot := 8, parentGen := 0, privileged := true, alive := true }
  let unrelatedChild : VulnCapEntry := { gen := 3, parentSlot := 0, parentGen := 2, privileged := true, alive := true }
  let orphanChild : VulnCapEntry := { gen := 4, parentSlot := 9, parentGen := 1, privileged := false, alive := true }
  let s : VulnCSpace := {
    slots := fun sl =>
      if sl = 0 then some newParent
      else if sl = 1 then some unrelatedChild
      else if sl = 2 then some orphanChild
      else none
    nextGen := 5
    modulus := 1024
  }
  let sRevoked := vulnRevokeByParentSlotOnly s 0
  refine ⟨s, sRevoked, unrelatedChild, orphanChild, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨{ unrelatedChild with alive := false }, ?_, rfl⟩
    simp [sRevoked, vulnRevokeByParentSlotOnly, s, unrelatedChild]
  · refine ⟨orphanChild, ?_, rfl⟩
    simp [sRevoked, vulnRevokeByParentSlotOnly, s, orphanChild]

theorem cve_2017_13861_collateral_revoke_vulnerable_witness :
    ∃ (s : VulnCSpace) (child : VulnCapEntry),
      s.slots 1 = some child ∧
      child.parentSlot = 0 ∧
      child.parentGen = 10 ∧
      child.alive = true ∧
      ∃ e', (vulnRevokeByParentSlotOnly s 0).slots 1 = some e' ∧ e'.alive = false := by
  let child : VulnCapEntry := { gen := 11, parentSlot := 0, parentGen := 10, privileged := false, alive := true }
  let s : VulnCSpace := {
    slots := fun sl => if sl = 1 then some child else none
    nextGen := 12
    modulus := 1024
  }
  refine ⟨s, child, rfl, rfl, rfl, rfl, { child with alive := false }, ?_, rfl⟩
  simp [vulnRevokeByParentSlotOnly, s, child]

theorem cve_2017_13861_missed_descendant_vulnerable_witness :
    ∃ (s : VulnCSpace) (grandchild : VulnCapEntry),
      s.slots 0 = some { gen := 1, parentSlot := 0, parentGen := 0, privileged := true, alive := true } ∧
      s.slots 1 = some { gen := 2, parentSlot := 0, parentGen := 1, privileged := false, alive := true } ∧
      s.slots 2 = some grandchild ∧
      grandchild.parentSlot = 1 ∧
      grandchild.parentGen = 2 ∧
      ∃ g', (vulnRevokeByParentSlotOnly s 0).slots 2 = some g' ∧ g'.alive = true := by
  let root : VulnCapEntry := { gen := 1, parentSlot := 0, parentGen := 0, privileged := true, alive := true }
  let child : VulnCapEntry := { gen := 2, parentSlot := 0, parentGen := 1, privileged := false, alive := true }
  let grandchild : VulnCapEntry := { gen := 3, parentSlot := 1, parentGen := 2, privileged := false, alive := true }
  let s : VulnCSpace := {
    slots := fun sl =>
      if sl = 0 then some root
      else if sl = 1 then some child
      else if sl = 2 then some grandchild
      else none
    nextGen := 4
    modulus := 1024
  }
  refine ⟨s, grandchild, rfl, rfl, rfl, rfl, rfl, grandchild, ?_, rfl⟩
  simp [vulnRevokeByParentSlotOnly, s]

inductive CapObjKind where
  | endpoint
  | notification
  | frame
  | vspace
  | thread
  | irq
deriving DecidableEq, Repr

def rightRead : Nat := 0x01
def rightWrite : Nat := 0x02
def rightExec : Nat := 0x04
def rightGrant : Nat := 0x08
def rightDerived : Nat := 0x10
def rightManage : Nat := 0x20
def rightIpcSend : Nat := 0x40
def rightIpcRecv : Nat := 0x80
def knownRightsMask : Nat := 0xFF

def isMemoryKind (k : CapObjKind) : Bool :=
  match k with
  | CapObjKind.frame => true
  | CapObjKind.vspace => true
  | _ => false

def validateCapRights (kind : CapObjKind) (rights : Nat) : Bool :=
  let onlyKnown := (rights &&& knownRightsMask) == rights
  let hasWrite := (rights &&& rightWrite) != 0
  let hasExec := (rights &&& rightExec) != 0
  let wxViolation := isMemoryKind kind && hasWrite && hasExec
  onlyKnown && !wxViolation

theorem validateCapRights_unknown_bits_rejected (kind : CapObjKind) (rights : Nat)
    (h : rights > knownRightsMask) :
    validateCapRights kind rights = false := by
  unfold validateCapRights
  have hle : rights &&& knownRightsMask ≤ knownRightsMask := Nat.and_le_right
  have hne : (rights &&& knownRightsMask) ≠ rights := by omega
  have hbeq : ((rights &&& knownRightsMask) == rights) = false := beq_false_of_ne hne
  simp [hbeq]

theorem validateCapRights_frame_wx_rejected (rights : Nat)
    (hw : rights &&& rightWrite ≠ 0) (hx : rights &&& rightExec ≠ 0) :
    validateCapRights CapObjKind.frame rights = false := by
  unfold validateCapRights isMemoryKind
  have hbw : ((rights &&& rightWrite) != 0) = true := bne_iff_ne.mpr hw
  have hbx : ((rights &&& rightExec) != 0) = true := bne_iff_ne.mpr hx
  simp [hbw, hbx]

theorem validateCapRights_vspace_wx_rejected (rights : Nat)
    (hw : rights &&& rightWrite ≠ 0) (hx : rights &&& rightExec ≠ 0) :
    validateCapRights CapObjKind.vspace rights = false := by
  unfold validateCapRights isMemoryKind
  have hbw : ((rights &&& rightWrite) != 0) = true := bne_iff_ne.mpr hw
  have hbx : ((rights &&& rightExec) != 0) = true := bne_iff_ne.mpr hx
  simp [hbw, hbx]

theorem validateCapRights_attenuate_preserves (kind : CapObjKind) (parent child : Nat)
    (hval : validateCapRights kind parent = true)
    (hsub : child &&& parent = child) :
    validateCapRights kind child = true := by
  unfold validateCapRights at hval ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at hval ⊢
  rcases hval with ⟨hknown, hnowx⟩
  have hchild_known : child &&& knownRightsMask = child := by
    rw [← hsub, Nat.and_assoc, hknown]
  refine ⟨hchild_known, ?_⟩
  rcases hnowx with hleft | hx0
  · rcases hleft with hnotmem | hw0
    · exact Or.inl (Or.inl hnotmem)
    · have hw_zero : parent &&& rightWrite = 0 := by
        cases h : parent &&& rightWrite with
        | zero => rfl
        | succ n =>
            exfalso
            have : ((parent &&& rightWrite) != 0) = true := bne_iff_ne.mpr (by omega)
            rw [this] at hw0
            cases hw0
      have hcw_zero : child &&& rightWrite = 0 := by
        rw [← hsub, Nat.and_assoc, hw_zero, Nat.and_zero]
      exact Or.inl (Or.inr (by simp [hcw_zero]))
  · have hx_zero : parent &&& rightExec = 0 := by
      cases h : parent &&& rightExec with
      | zero => rfl
      | succ n =>
          exfalso
          have : ((parent &&& rightExec) != 0) = true := bne_iff_ne.mpr (by omega)
          rw [this] at hx0
          cases hx0
    have hcx_zero : child &&& rightExec = 0 := by
      rw [← hsub, Nat.and_assoc, hx_zero, Nat.and_zero]
    exact Or.inr (by simp [hcx_zero])

theorem validateCapRights_non_exec_mem_allowed :
    validateCapRights CapObjKind.frame (rightRead ||| rightWrite) = true ∧
    validateCapRights CapObjKind.frame (rightRead ||| rightExec) = true ∧
    validateCapRights CapObjKind.vspace (rightRead ||| rightWrite) = true := by
  decide

structure CapHandle where
  slot : Nat
  gen : Nat
deriving DecidableEq, Repr

structure CapEntry where
  gen : Nat
  objId : Nat
  kind : CapObjKind
  rights : Nat
  parentSlot : Option Nat
  parentGen : Nat
  alive : Bool
deriving DecidableEq, Repr

inductive CSpaceError where
  | genExhausted
  | invalidHandle
  | slotOccupied
  | slotOutOfBounds
  | invalidRights
  | cannotAttenuate
  | notAlive
deriving DecidableEq, Repr

structure CSpaceState where
  slots : Nat → Option CapEntry
  maxSlots : Nat
  nextGen : Nat
  maxGen : Nat
  retired : Nat → Bool

def setCapSlot (m : Nat → Option CapEntry) (sl : Nat) (e : Option CapEntry) :
    Nat → Option CapEntry :=
  fun k => if k = sl then e else m k

def cspaceInit (maxSlots maxGen : Nat) (_hmax : 1 ≤ maxGen) : CSpaceState :=
  {
    slots := fun _ => none
    maxSlots := maxSlots
    nextGen := 1
    maxGen := maxGen
    retired := fun _ => false
  }

def cspaceLookup (s : CSpaceState) (h : CapHandle) : Option CapEntry :=
  if h.gen == 0 || h.slot >= s.maxSlots then
    none
  else
    match s.slots h.slot with
    | none => none
    | some e =>
        if e.alive && (e.gen == h.gen) then some e else none

inductive IsCapDescendant (slots : Nat → Option CapEntry) (targetSlot targetGen : Nat) :
    Nat → Nat → Prop where
  | self : IsCapDescendant slots targetSlot targetGen targetSlot targetGen
  | step (sl g ps pg : Nat) (e : CapEntry) :
      slots sl = some e →
      e.gen = g →
      e.parentSlot = some ps →
      e.parentGen = pg →
      IsCapDescendant slots targetSlot targetGen ps pg →
      IsCapDescendant slots targetSlot targetGen sl g

def isDescendantFuel (slots : Nat → Option CapEntry) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, targetSlot, targetGen, sl, g =>
      if sl == targetSlot && g == targetGen then
        true
      else
        match slots sl with
        | none => false
        | some e =>
            if e.gen == g then
              match e.parentSlot with
              | none => false
              | some ps => isDescendantFuel slots fuel targetSlot targetGen ps e.parentGen
            else
              false

theorem isDescendantFuel_sound (slots : Nat → Option CapEntry) :
    ∀ (fuel targetSlot targetGen sl g : Nat),
      isDescendantFuel slots fuel targetSlot targetGen sl g = true →
      IsCapDescendant slots targetSlot targetGen sl g
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, targetSlot, targetGen, sl, g, h => by
      simp only [isDescendantFuel] at h
      split at h
      · rename_i heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rw [heq.1, heq.2]
        exact IsCapDescendant.self
      · cases hs : slots sl with
        | none => rw [hs] at h; cases h
        | some e =>
            rw [hs] at h
            dsimp only at h
            split at h
            · rename_i hgen
              have hgeneq : e.gen = g := eq_of_beq hgen
              cases hp : e.parentSlot with
              | none => rw [hp] at h; cases h
              | some ps =>
                  rw [hp] at h
                  have ih := isDescendantFuel_sound slots fuel targetSlot targetGen ps e.parentGen h
                  exact IsCapDescendant.step sl g ps e.parentGen e hs hgeneq hp rfl ih
            · cases h

def cspaceAlloc (s : CSpaceState) (sl objId : Nat) (kind : CapObjKind) (rights : Nat) :
    Except CSpaceError (CapHandle × CSpaceState) :=
  if s.nextGen >= s.maxGen then
    Except.error CSpaceError.genExhausted
  else if sl >= s.maxSlots then
    Except.error CSpaceError.slotOutOfBounds
  else if (s.slots sl).isSome then
    Except.error CSpaceError.slotOccupied
  else if !validateCapRights kind rights then
    Except.error CSpaceError.invalidRights
  else
    let g := s.nextGen
    let entry : CapEntry := {
      gen := g
      objId := objId
      kind := kind
      rights := rights
      parentSlot := none
      parentGen := 0
      alive := true
    }
    Except.ok (
      { slot := sl, gen := g },
      {
        slots := setCapSlot s.slots sl (some entry)
        maxSlots := s.maxSlots
        nextGen := g + 1
        maxGen := s.maxGen
        retired := s.retired
      }
    )

def cspaceAttenuate (s : CSpaceState) (parent : CapHandle) (childSlot newRights : Nat) :
    Except CSpaceError (CapHandle × CSpaceState) :=
  if s.nextGen >= s.maxGen then
    Except.error CSpaceError.genExhausted
  else if childSlot >= s.maxSlots then
    Except.error CSpaceError.slotOutOfBounds
  else if (s.slots childSlot).isSome then
    Except.error CSpaceError.slotOccupied
  else
    match cspaceLookup s parent with
    | none => Except.error CSpaceError.invalidHandle
    | some pe =>
        if (pe.rights &&& rightGrant) == 0 then
          Except.error CSpaceError.cannotAttenuate
        else if (newRights &&& pe.rights) != newRights then
          Except.error CSpaceError.cannotAttenuate
        else if !validateCapRights pe.kind newRights then
          Except.error CSpaceError.invalidRights
        else
          let g := s.nextGen
          let entry : CapEntry := {
            gen := g
            objId := pe.objId
            kind := pe.kind
            rights := newRights
            parentSlot := some parent.slot
            parentGen := pe.gen
            alive := true
          }
          Except.ok (
            { slot := childSlot, gen := g },
            {
              slots := setCapSlot s.slots childSlot (some entry)
              maxSlots := s.maxSlots
              nextGen := g + 1
              maxGen := s.maxGen
              retired := s.retired
            }
          )

def hasKilledGenInRange (slots : Nat → Option CapEntry) (fuel targetSlot targetGen g : Nat) :
    Nat → Bool
  | 0 => false
  | n + 1 =>
      let here :=
        match slots n with
        | none => false
        | some e =>
            (e.gen == g) && isDescendantFuel slots fuel targetSlot targetGen n e.gen
      here || hasKilledGenInRange slots fuel targetSlot targetGen g n

theorem hasKilledGenInRange_sound (slots : Nat → Option CapEntry)
    (fuel targetSlot targetGen g : Nat) :
    ∀ n : Nat,
      hasKilledGenInRange slots fuel targetSlot targetGen g n = true →
      ∃ sl, sl < n ∧ ∃ e, slots sl = some e ∧ e.gen = g ∧
        isDescendantFuel slots fuel targetSlot targetGen sl e.gen = true
  | 0, h => by cases h
  | n + 1, h => by
      simp only [hasKilledGenInRange, Bool.or_eq_true] at h
      rcases h with hhere | hrest
      · cases hs : slots n with
        | none => rw [hs] at hhere; cases hhere
        | some e =>
            rw [hs] at hhere
            simp only [Bool.and_eq_true, beq_iff_eq] at hhere
            exact ⟨n, by omega, e, hs, hhere.1, hhere.2⟩
      · obtain ⟨sl, hlt, e, hs, hgen, hk⟩ :=
          hasKilledGenInRange_sound slots fuel targetSlot targetGen g n hrest
        exact ⟨sl, by omega, e, hs, hgen, hk⟩

theorem hasKilledGenInRange_complete (slots : Nat → Option CapEntry)
    (fuel targetSlot targetGen g sl : Nat) (e : CapEntry)
    (hs : slots sl = some e) (hgen : e.gen = g)
    (hk : isDescendantFuel slots fuel targetSlot targetGen sl e.gen = true) :
    ∀ n : Nat, sl < n →
      hasKilledGenInRange slots fuel targetSlot targetGen g n = true
  | 0, h => absurd h (Nat.not_lt_zero sl)
  | n + 1, h => by
      simp only [hasKilledGenInRange, Bool.or_eq_true]
      by_cases heq : sl = n
      · left
        subst heq
        rw [hs]
        simp only [hgen, beq_self_eq_true, Bool.true_and]
        rw [← hgen]
        exact hk
      · right
        exact hasKilledGenInRange_complete slots fuel targetSlot targetGen g sl e hs hgen hk n (by omega)

def cspaceRevokeSubtree (s : CSpaceState) (target : CapHandle) : CSpaceState :=
  let kill (sl : Nat) (e : CapEntry) : Bool :=
    isDescendantFuel s.slots s.nextGen target.slot target.gen sl e.gen
  {
    slots := fun sl =>
      match s.slots sl with
      | none => none
      | some e =>
          if kill sl e then
            some { e with alive := false }
          else
            some e
    maxSlots := s.maxSlots
    nextGen := s.nextGen
    maxGen := s.maxGen
    retired := fun g =>
      s.retired g || hasKilledGenInRange s.slots s.nextGen target.slot target.gen g s.maxSlots
  }

def cspaceRevoke (s : CSpaceState) (target : CapHandle) : CSpaceState :=
  cspaceRevokeSubtree s target

def cspaceRecycleSlot (s : CSpaceState) (sl : Nat) : Except CSpaceError CSpaceState :=
  if sl >= s.maxSlots then
    Except.error CSpaceError.slotOutOfBounds
  else
    match s.slots sl with
    | none => Except.error CSpaceError.invalidHandle
    | some e =>
        if e.alive then
          Except.error CSpaceError.slotOccupied
        else
          Except.ok {
            s with
            slots := setCapSlot s.slots sl none
            retired := fun g => s.retired g || (g == e.gen)
          }

structure CSpaceInv (s : CSpaceState) : Prop where
  nextGenPos : 1 ≤ s.nextGen
  nextGenLeMax : s.nextGen ≤ s.maxGen
  slotBounds : ∀ sl e, s.slots sl = some e → sl < s.maxSlots
  slotGenPos : ∀ sl e, s.slots sl = some e → 0 < e.gen
  slotGenLtNext : ∀ sl e, s.slots sl = some e → e.gen < s.nextGen
  slotGenUnique : ∀ s1 s2 e1 e2,
    s.slots s1 = some e1 → s.slots s2 = some e2 → e1.gen = e2.gen → s1 = s2
  slotRightsValid : ∀ sl e, s.slots sl = some e → validateCapRights e.kind e.rights = true
  parentGenLt : ∀ sl e ps, s.slots sl = some e → e.parentSlot = some ps → e.parentGen < e.gen
  parentExistsAlive : ∀ sl e ps,
    s.slots sl = some e → e.parentSlot = some ps → e.alive = true →
    ∃ pe, s.slots ps = some pe ∧ pe.gen = e.parentGen ∧ pe.alive = true ∧
      (e.rights &&& pe.rights) = e.rights
  retiredLtNext : ∀ g, s.retired g = true → g < s.nextGen
  retiredNotAlive : ∀ sl e, s.slots sl = some e → s.retired e.gen = true → e.alive = false

theorem cspaceRecycleSlot_preserves_inv (s s' : CSpaceState) (hinv : CSpaceInv s)
    (sl : Nat) (hok : cspaceRecycleSlot s sl = Except.ok s') :
    CSpaceInv s' := by
  unfold cspaceRecycleSlot at hok
  split at hok; · cases hok
  cases hs : s.slots sl with
  | none => rw [hs] at hok; cases hok
  | some e =>
      rw [hs] at hok
      dsimp only at hok
      split at hok; · cases hok
      rename_i hnot_alive
      have hdead : e.alive = false := by
        cases h : e.alive with
        | false => rfl
        | true => simp [h] at hnot_alive
      have he_lt : e.gen < s.nextGen := hinv.slotGenLtNext sl e hs
      cases hok
      refine ⟨hinv.nextGenPos, hinv.nextGenLeMax, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k ek hk
        dsimp only at hk
        unfold setCapSlot at hk
        split at hk
        · cases hk
        · exact hinv.slotBounds k ek hk
      · intro k ek hk
        dsimp only at hk
        unfold setCapSlot at hk
        split at hk
        · cases hk
        · exact hinv.slotGenPos k ek hk
      · intro k ek hk
        dsimp only at hk ⊢
        unfold setCapSlot at hk
        split at hk
        · cases hk
        · exact hinv.slotGenLtNext k ek hk
      · intro s1 s2 e1 e2 h1 h2 hgeq
        dsimp only at h1 h2
        unfold setCapSlot at h1 h2
        split at h1 <;> split at h2
        · cases h1
        · cases h1
        · cases h2
        · exact hinv.slotGenUnique s1 s2 e1 e2 h1 h2 hgeq
      · intro k ek hk
        dsimp only at hk
        unfold setCapSlot at hk
        split at hk
        · cases hk
        · exact hinv.slotRightsValid k ek hk
      · intro k ek ps hk hp
        dsimp only at hk
        unfold setCapSlot at hk
        split at hk
        · cases hk
        · exact hinv.parentGenLt k ek ps hk hp
      · intro k ek ps hk hp hal
        dsimp only at hk ⊢
        unfold setCapSlot at hk
        split at hk
        · cases hk
        · obtain ⟨pe, hpe, hpg, hpal, hsub⟩ := hinv.parentExistsAlive k ek ps hk hp hal
          have hne : ps ≠ sl := by
            intro heq
            subst heq
            rw [hs] at hpe
            cases hpe
            rw [hdead] at hpal
            cases hpal
          refine ⟨pe, ?_, hpg, hpal, hsub⟩
          unfold setCapSlot
          simp [hne, hpe]
      · intro g hg
        dsimp only at hg ⊢
        simp only [Bool.or_eq_true, beq_iff_eq] at hg
        cases hg with
        | inl hr => exact hinv.retiredLtNext g hr
        | inr heq => subst heq; exact he_lt
      · intro k ek hk hret
        dsimp only at hk hret
        unfold setCapSlot at hk
        split at hk
        · cases hk
        · rename_i hne
          simp only [Bool.or_eq_true, beq_iff_eq] at hret
          cases hret with
          | inl hr => exact hinv.retiredNotAlive k ek hk hr
          | inr heq =>
              have hks : k = sl := hinv.slotGenUnique k sl ek e hk hs heq
              exact absurd hks hne

theorem cspaceInit_satisfies_inv (maxSlots maxGen : Nat) (hmax : 1 ≤ maxGen) :
    CSpaceInv (cspaceInit maxSlots maxGen hmax) := by
  refine ⟨Nat.le_refl 1, hmax, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sl e h; cases h
  · intro sl e h; cases h
  · intro sl e h; cases h
  · intro s1 s2 e1 e2 h1; cases h1
  · intro sl e h; cases h
  · intro sl e ps h; cases h
  · intro sl e ps h; cases h
  · intro g h; cases h
  · intro sl e h; cases h

theorem isDescendantFuel_complete (s : CSpaceState) (hinv : CSpaceInv s)
    (targetSlot targetGen : Nat) :
    ∀ sl g : Nat,
      IsCapDescendant s.slots targetSlot targetGen sl g →
      ∀ fuel : Nat, g < fuel →
      isDescendantFuel s.slots fuel targetSlot targetGen sl g = true := by
  intro sl g hdesc
  induction hdesc with
  | self =>
      intro fuel hlt
      cases fuel with
      | zero => omega
      | succ f =>
          simp [isDescendantFuel]
  | step sl' g' ps pg e hs hgen hp hpg _ ih =>
      intro fuel hlt
      cases fuel with
      | zero => omega
      | succ f =>
          simp only [isDescendantFuel]
          by_cases heq : (sl' == targetSlot && g' == targetGen) = true
          · simp [heq]
          · simp only [heq, Bool.false_eq_true, ite_false]
            rw [hs]
            dsimp only
            rw [show (e.gen == g') = true from beq_iff_eq.mpr hgen]
            simp only [ite_true]
            rw [hp]
            dsimp only
            have hparent_lt : e.parentGen < e.gen := hinv.parentGenLt sl' e ps hs hp
            rw [hpg]
            exact ih f (by omega)

theorem brace_immune_cspace_zero_gen_rejected (s : CSpaceState) (sl : Nat) :
    cspaceLookup s { slot := sl, gen := 0 } = none := by
  simp [cspaceLookup]

theorem brace_immune_cspace_wx (s : CSpaceState) (hinv : CSpaceInv s)
    (sl : Nat) (e : CapEntry) (hs : s.slots sl = some e) :
    (e.rights &&& knownRightsMask) = e.rights ∧
    (isMemoryKind e.kind = true → ¬(e.rights &&& rightWrite ≠ 0 ∧ e.rights &&& rightExec ≠ 0)) := by
  have hval := hinv.slotRightsValid sl e hs
  unfold validateCapRights at hval
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at hval
  rcases hval with ⟨hknown, hnowx⟩
  refine ⟨hknown, ?_⟩
  intro hmem ⟨hw, hx⟩
  rcases hnowx with hleft | hnotx
  · rcases hleft with hnotmem | hnotw
    · rw [hmem] at hnotmem; cases hnotmem
    · have : ((e.rights &&& rightWrite) != 0) = true := bne_iff_ne.mpr hw
      rw [this] at hnotw; cases hnotw
  · have : ((e.rights &&& rightExec) != 0) = true := bne_iff_ne.mpr hx
    rw [this] at hnotx; cases hnotx

theorem cspaceAlloc_gen_exhausted_fail_closed (s : CSpaceState)
    (sl objId : Nat) (kind : CapObjKind) (rights : Nat)
    (hexh : s.nextGen ≥ s.maxGen) :
    cspaceAlloc s sl objId kind rights = Except.error CSpaceError.genExhausted := by
  unfold cspaceAlloc
  simp [hexh]

theorem cspaceAttenuate_gen_exhausted_fail_closed (s : CSpaceState)
    (parent : CapHandle) (childSlot newRights : Nat)
    (hexh : s.nextGen ≥ s.maxGen) :
    cspaceAttenuate s parent childSlot newRights = Except.error CSpaceError.genExhausted := by
  unfold cspaceAttenuate
  simp [hexh]

theorem cspaceAlloc_increments_gen (s s' : CSpaceState) (h : CapHandle)
    (sl objId : Nat) (kind : CapObjKind) (rights : Nat)
    (hok : cspaceAlloc s sl objId kind rights = Except.ok (h, s')) :
    s'.nextGen = s.nextGen + 1 ∧ h.gen = s.nextGen ∧ h.slot = sl := by
  unfold cspaceAlloc at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  cases hok
  exact ⟨rfl, rfl, rfl⟩

theorem cspaceAttenuate_increments_gen (s s' : CSpaceState) (h parent : CapHandle)
    (childSlot newRights : Nat)
    (hok : cspaceAttenuate s parent childSlot newRights = Except.ok (h, s')) :
    s'.nextGen = s.nextGen + 1 ∧ h.gen = s.nextGen ∧ h.slot = childSlot := by
  unfold cspaceAttenuate at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  cases hl : cspaceLookup s parent with
  | none => rw [hl] at hok; cases hok
  | some pe =>
      rw [hl] at hok
      dsimp only at hok
      split at hok; · cases hok
      split at hok; · cases hok
      split at hok; · cases hok
      cases hok
      exact ⟨rfl, rfl, rfl⟩

theorem cspaceRevoke_preserves_nextGen (s : CSpaceState) (target : CapHandle) :
    (cspaceRevokeSubtree s target).nextGen = s.nextGen := rfl

theorem cspaceLookup_spec (s : CSpaceState) (h : CapHandle) (e : CapEntry)
    (hl : cspaceLookup s h = some e) :
    h.gen ≠ 0 ∧ h.slot < s.maxSlots ∧ s.slots h.slot = some e ∧ e.gen = h.gen ∧ e.alive = true := by
  unfold cspaceLookup at hl
  split at hl
  · cases hl
  · rename_i hok
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok
    cases hs : s.slots h.slot with
    | none => rw [hs] at hl; cases hl
    | some x =>
        rw [hs] at hl
        dsimp only at hl
        split at hl
        · rename_i hal
          cases hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hal
          exact ⟨hok.1, Nat.lt_of_not_ge hok.2, rfl, hal.2, hal.1⟩
        · cases hl

theorem cspaceAlloc_preserves_inv (s s' : CSpaceState) (hinv : CSpaceInv s)
    (h : CapHandle) (sl objId : Nat) (kind : CapObjKind) (rights : Nat)
    (hok : cspaceAlloc s sl objId kind rights = Except.ok (h, s')) :
    CSpaceInv s' := by
  unfold cspaceAlloc at hok
  split at hok; · cases hok
  rename_i hgen_lt
  split at hok; · cases hok
  rename_i hsl_lt
  split at hok; · cases hok
  rename_i hempty
  split at hok; · cases hok
  rename_i hrights
  cases hok
  have hlt : s.nextGen < s.maxGen := Nat.lt_of_not_ge hgen_lt
  have hsl : sl < s.maxSlots := Nat.lt_of_not_ge hsl_lt
  have hnone : s.slots sl = none := Option.not_isSome_iff_eq_none.mp hempty
  have hval : validateCapRights kind rights = true := by
    cases hv : validateCapRights kind rights
    · simp [hv] at hrights
    · rfl
  refine ⟨by dsimp only; have := hinv.nextGenPos; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k e he
    dsimp only at he
    unfold setCapSlot at he
    split at he
    · rename_i heq; subst heq; exact hsl
    · exact hinv.slotBounds k e he
  · intro k e he
    dsimp only at he
    unfold setCapSlot at he
    split at he
    · cases he; dsimp only; have := hinv.nextGenPos; omega
    · exact hinv.slotGenPos k e he
  · intro k e he
    dsimp only at he ⊢
    unfold setCapSlot at he
    split at he
    · cases he; dsimp only; omega
    · have := hinv.slotGenLtNext k e he; omega
  · intro s1 s2 e1 e2 h1 h2 hgeq
    dsimp only at h1 h2
    unfold setCapSlot at h1 h2
    split at h1 <;> split at h2
    · rename_i hs1 hs2; exact hs1.trans hs2.symm
    · cases h1
      have hlt2 := hinv.slotGenLtNext s2 e2 h2
      dsimp only at hgeq; omega
    · cases h2
      have hlt1 := hinv.slotGenLtNext s1 e1 h1
      dsimp only at hgeq; omega
    · exact hinv.slotGenUnique s1 s2 e1 e2 h1 h2 hgeq
  · intro k e he
    dsimp only at he
    unfold setCapSlot at he
    split at he
    · cases he; exact hval
    · exact hinv.slotRightsValid k e he
  · intro k e ps he hp
    dsimp only at he
    unfold setCapSlot at he
    split at he
    · cases he; cases hp
    · exact hinv.parentGenLt k e ps he hp
  · intro k e ps he hp hal
    dsimp only at he ⊢
    unfold setCapSlot at he
    split at he
    · cases he; cases hp
    · obtain ⟨pe, hpe, hpg, hpal, hsub⟩ := hinv.parentExistsAlive k e ps he hp hal
      refine ⟨pe, ?_, hpg, hpal, hsub⟩
      unfold setCapSlot
      have hne : ps ≠ sl := fun heq => by rw [heq, hnone] at hpe; cases hpe
      simp [hne, hpe]
  · intro g hg
    dsimp only at hg ⊢
    have := hinv.retiredLtNext g hg
    omega
  · intro k e he hret
    dsimp only at he hret
    unfold setCapSlot at he
    split at he
    · cases he
      have := hinv.retiredLtNext s.nextGen hret
      omega
    · exact hinv.retiredNotAlive k e he hret

theorem cspaceAttenuate_records_parent_gen (s s' : CSpaceState) (h parent : CapHandle)
    (childSlot newRights : Nat) (childEntry : CapEntry)
    (hok : cspaceAttenuate s parent childSlot newRights = Except.ok (h, s'))
    (hs : s'.slots childSlot = some childEntry) :
    childEntry.parentSlot = some parent.slot ∧
    childEntry.parentGen = parent.gen ∧
    (∃ pe, cspaceLookup s parent = some pe ∧ (childEntry.rights &&& pe.rights) = childEntry.rights) := by
  unfold cspaceAttenuate at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  cases hl : cspaceLookup s parent with
  | none => rw [hl] at hok; cases hok
  | some pe =>
      rw [hl] at hok
      dsimp only at hok
      split at hok; · cases hok
      split at hok; · cases hok
      rename_i hsub
      split at hok; · cases hok
      cases hok
      simp only [setCapSlot, ite_true] at hs
      cases hs
      have ⟨_, _, _, hpe_gen, _⟩ := cspaceLookup_spec s parent pe hl
      have hsub_eq : (newRights &&& pe.rights) = newRights := by
        cases hb : (newRights &&& pe.rights) == newRights
        · exfalso
          have hne : newRights &&& pe.rights ≠ newRights := ne_of_beq_false hb
          simp [hne] at hsub
        · exact eq_of_beq hb
      exact ⟨rfl, hpe_gen, pe, rfl, hsub_eq⟩

theorem cspaceAttenuate_preserves_inv (s s' : CSpaceState) (hinv : CSpaceInv s)
    (h parent : CapHandle) (childSlot newRights : Nat)
    (hok : cspaceAttenuate s parent childSlot newRights = Except.ok (h, s')) :
    CSpaceInv s' := by
  unfold cspaceAttenuate at hok
  split at hok; · cases hok
  rename_i hgen_lt
  split at hok; · cases hok
  rename_i hsl_lt
  split at hok; · cases hok
  rename_i hempty
  cases hl : cspaceLookup s parent with
  | none => rw [hl] at hok; cases hok
  | some pe =>
      rw [hl] at hok
      dsimp only at hok
      split at hok; · cases hok
      rename_i _hgrant
      split at hok; · cases hok
      rename_i hsub
      split at hok; · cases hok
      rename_i hval_not
      cases hok
      have hlt : s.nextGen < s.maxGen := Nat.lt_of_not_ge hgen_lt
      have hsl : childSlot < s.maxSlots := Nat.lt_of_not_ge hsl_lt
      have hnone : s.slots childSlot = none := Option.not_isSome_iff_eq_none.mp hempty
      have ⟨_, _, hps, hpe_gen, hpe_alive⟩ := cspaceLookup_spec s parent pe hl
      have hpe_lt : pe.gen < s.nextGen := hinv.slotGenLtNext parent.slot pe hps
      have hsub_eq : (newRights &&& pe.rights) = newRights := by
        cases hb : (newRights &&& pe.rights) == newRights
        · exfalso
          have hne : newRights &&& pe.rights ≠ newRights := ne_of_beq_false hb
          simp [hne] at hsub
        · exact eq_of_beq hb
      have hval : validateCapRights pe.kind newRights = true := by
        cases hv : validateCapRights pe.kind newRights
        · simp [hv] at hval_not
        · rfl
      refine ⟨by dsimp only; have := hinv.nextGenPos; omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k e he
        dsimp only at he
        unfold setCapSlot at he
        split at he
        · rename_i heq; subst heq; exact hsl
        · exact hinv.slotBounds k e he
      · intro k e he
        dsimp only at he
        unfold setCapSlot at he
        split at he
        · cases he; dsimp only; have := hinv.nextGenPos; omega
        · exact hinv.slotGenPos k e he
      · intro k e he
        dsimp only at he ⊢
        unfold setCapSlot at he
        split at he
        · cases he; dsimp only; omega
        · have := hinv.slotGenLtNext k e he; omega
      · intro s1 s2 e1 e2 h1 h2 hgeq
        dsimp only at h1 h2
        unfold setCapSlot at h1 h2
        split at h1 <;> split at h2
        · rename_i hs1 hs2; exact hs1.trans hs2.symm
        · cases h1
          have hlt2 := hinv.slotGenLtNext s2 e2 h2
          dsimp only at hgeq; omega
        · cases h2
          have hlt1 := hinv.slotGenLtNext s1 e1 h1
          dsimp only at hgeq; omega
        · exact hinv.slotGenUnique s1 s2 e1 e2 h1 h2 hgeq
      · intro k e he
        dsimp only at he
        unfold setCapSlot at he
        split at he
        · cases he; exact hval
        · exact hinv.slotRightsValid k e he
      · intro k e ps he hp
        dsimp only at he
        unfold setCapSlot at he
        split at he
        · cases he; exact hpe_lt
        · exact hinv.parentGenLt k e ps he hp
      · intro k e ps he hp hal
        dsimp only at he ⊢
        unfold setCapSlot at he
        split at he
        · cases he; cases hp
          refine ⟨pe, ?_, rfl, hpe_alive, hsub_eq⟩
          unfold setCapSlot
          have hne : parent.slot ≠ childSlot := fun heq => by rw [heq, hnone] at hps; cases hps
          simp [hne, hps]
        · obtain ⟨p2, hp2, hpg2, hpa2, hsub2⟩ := hinv.parentExistsAlive k e ps he hp hal
          refine ⟨p2, ?_, hpg2, hpa2, hsub2⟩
          unfold setCapSlot
          have hne : ps ≠ childSlot := fun heq => by rw [heq, hnone] at hp2; cases hp2
          simp [hne, hp2]
      · intro g hg
        dsimp only at hg ⊢
        have := hinv.retiredLtNext g hg
        omega
      · intro k e he hret
        dsimp only at he hret
        unfold setCapSlot at he
        split at he
        · cases he
          have := hinv.retiredLtNext s.nextGen hret
          omega
        · exact hinv.retiredNotAlive k e he hret

theorem cspaceRevokeSubtree_preserves_inv (s : CSpaceState) (hinv : CSpaceInv s)
    (target : CapHandle) :
    CSpaceInv (cspaceRevokeSubtree s target) := by
  refine ⟨hinv.nextGenPos, hinv.nextGenLeMax, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sl e he
    simp only [cspaceRevokeSubtree] at he
    cases hs : s.slots sl with
    | none => rw [hs] at he; cases he
    | some x =>
        rw [hs] at he; dsimp only at he
        split at he
        · cases he; exact hinv.slotBounds sl _ hs
        · cases he; exact hinv.slotBounds sl _ hs
  · intro sl e he
    simp only [cspaceRevokeSubtree] at he
    cases hs : s.slots sl with
    | none => rw [hs] at he; cases he
    | some x =>
        rw [hs] at he; dsimp only at he
        split at he
        · cases he; exact hinv.slotGenPos sl x hs
        · cases he; exact hinv.slotGenPos sl _ hs
  · intro sl e he
    simp only [cspaceRevokeSubtree] at he
    cases hs : s.slots sl with
    | none => rw [hs] at he; cases he
    | some x =>
        rw [hs] at he; dsimp only at he
        split at he
        · cases he; exact hinv.slotGenLtNext sl x hs
        · cases he; exact hinv.slotGenLtNext sl _ hs
  · intro s1 s2 e1 e2 h1 h2 hgeq
    simp only [cspaceRevokeSubtree] at h1 h2
    cases hs1 : s.slots s1 with
    | none => rw [hs1] at h1; cases h1
    | some x1 =>
        cases hs2 : s.slots s2 with
        | none => rw [hs2] at h2; cases h2
        | some x2 =>
            rw [hs1] at h1; rw [hs2] at h2; dsimp only at h1 h2
            split at h1 <;> split at h2
            · cases h1; cases h2; exact hinv.slotGenUnique s1 s2 _ _ hs1 hs2 hgeq
            · cases h1; cases h2; exact hinv.slotGenUnique s1 s2 _ _ hs1 hs2 hgeq
            · cases h1; cases h2; exact hinv.slotGenUnique s1 s2 _ _ hs1 hs2 hgeq
            · cases h1; cases h2; exact hinv.slotGenUnique s1 s2 _ _ hs1 hs2 hgeq
  · intro sl e he
    simp only [cspaceRevokeSubtree] at he
    cases hs : s.slots sl with
    | none => rw [hs] at he; cases he
    | some x =>
        rw [hs] at he; dsimp only at he
        split at he
        · cases he; exact hinv.slotRightsValid sl x hs
        · cases he; exact hinv.slotRightsValid sl _ hs
  · intro sl e ps he hp
    simp only [cspaceRevokeSubtree] at he
    cases hs : s.slots sl with
    | none => rw [hs] at he; cases he
    | some x =>
        rw [hs] at he; dsimp only at he
        split at he
        · cases he; exact hinv.parentGenLt sl x ps hs hp
        · cases he; exact hinv.parentGenLt sl _ ps hs hp
  · intro sl e ps he hp hal
    simp only [cspaceRevokeSubtree] at he
    cases hs : s.slots sl with
    | none => rw [hs] at he; cases he
    | some x =>
        rw [hs] at he; dsimp only at he
        split at he
        · cases he; cases hal
        · rename_i hnotkill
          cases he
          obtain ⟨pe, hpe, hpg, hpal, hsub⟩ := hinv.parentExistsAlive sl e ps hs hp hal
          have hparent_not_kill : isDescendantFuel s.slots s.nextGen target.slot target.gen ps pe.gen = false := by
            cases hk : isDescendantFuel s.slots s.nextGen target.slot target.gen ps pe.gen
            · rfl
            · exfalso
              have hpdesc := isDescendantFuel_sound s.slots s.nextGen target.slot target.gen ps pe.gen hk
              have hc_desc : IsCapDescendant s.slots target.slot target.gen sl e.gen :=
                IsCapDescendant.step sl e.gen ps pe.gen e hs rfl hp hpg.symm hpdesc
              have hx_lt : e.gen < s.nextGen := hinv.slotGenLtNext sl e hs
              have hkc := isDescendantFuel_complete s hinv target.slot target.gen sl e.gen hc_desc s.nextGen hx_lt
              exact hnotkill hkc
          refine ⟨pe, ?_, hpg, hpal, hsub⟩
          simp only [cspaceRevokeSubtree, hpe, hparent_not_kill, Bool.false_eq_true, ite_false]
  · intro g hg
    simp only [cspaceRevokeSubtree, Bool.or_eq_true] at hg
    rcases hg with hret | hrange
    · exact hinv.retiredLtNext g hret
    · obtain ⟨sl, _, e, hs, heq, _⟩ :=
        hasKilledGenInRange_sound s.slots s.nextGen target.slot target.gen g s.maxSlots hrange
      rw [← heq]; exact hinv.slotGenLtNext sl e hs
  · intro sl e he hret
    simp only [cspaceRevokeSubtree, Bool.or_eq_true] at he hret
    cases hs : s.slots sl with
    | none => rw [hs] at he; cases he
    | some x =>
        rw [hs] at he; dsimp only at he
        split at he
        · cases he; rfl
        · rename_i hnotkill
          cases he
          rcases hret with hr | hrange
          · exact hinv.retiredNotAlive sl e hs hr
          · obtain ⟨s2, _, e2, hs2, hgeq, hk2⟩ :=
              hasKilledGenInRange_sound s.slots s.nextGen target.slot target.gen e.gen s.maxSlots hrange
            have hseq : sl = s2 := hinv.slotGenUnique sl s2 e e2 hs hs2 hgeq.symm
            subst hseq
            rw [hs] at hs2
            cases hs2
            exact absurd hk2 hnotkill

inductive CSpaceStep : CSpaceState → CSpaceState → Prop where
  | alloc (s s' : CSpaceState) (h : CapHandle) (sl objId : Nat) (kind : CapObjKind) (rights : Nat) :
      cspaceAlloc s sl objId kind rights = Except.ok (h, s') → CSpaceStep s s'
  | attenuate (s s' : CSpaceState) (h parent : CapHandle) (childSlot newRights : Nat) :
      cspaceAttenuate s parent childSlot newRights = Except.ok (h, s') → CSpaceStep s s'
  | revoke (s : CSpaceState) (target : CapHandle) :
      CSpaceStep s (cspaceRevokeSubtree s target)
  | recycle (s s' : CSpaceState) (sl : Nat) :
      cspaceRecycleSlot s sl = Except.ok s' → CSpaceStep s s'

inductive CSpaceSteps : CSpaceState → CSpaceState → Prop where
  | refl (s : CSpaceState) : CSpaceSteps s s
  | trans (s1 s2 s3 : CSpaceState) :
      CSpaceStep s1 s2 → CSpaceSteps s2 s3 → CSpaceSteps s1 s3

theorem brace_immune_cspace_gen_monotonic (s s' : CSpaceState) (hstep : CSpaceStep s s') :
    s.nextGen ≤ s'.nextGen := by
  cases hstep with
  | alloc _ h sl objId kind rights hok =>
      have ⟨heq, _, _⟩ := cspaceAlloc_increments_gen s s' h sl objId kind rights hok
      omega
  | attenuate _ h parent childSlot newRights hok =>
      have ⟨heq, _, _⟩ := cspaceAttenuate_increments_gen s s' h parent childSlot newRights hok
      omega
  | revoke target =>
      exact Nat.le_refl s.nextGen
  | recycle _ sl hok =>
      unfold cspaceRecycleSlot at hok
      split at hok; · cases hok
      cases hs : s.slots sl with
      | none => rw [hs] at hok; cases hok
      | some e =>
          rw [hs] at hok; dsimp only at hok
          split at hok; · cases hok
          cases hok; exact Nat.le_refl s.nextGen

theorem cspaceStep_preserves_inv (s s' : CSpaceState) (hinv : CSpaceInv s) (hstep : CSpaceStep s s') :
    CSpaceInv s' := by
  cases hstep with
  | alloc _ h sl objId kind rights hok =>
      exact cspaceAlloc_preserves_inv s s' hinv h sl objId kind rights hok
  | attenuate _ h parent childSlot newRights hok =>
      exact cspaceAttenuate_preserves_inv s s' hinv h parent childSlot newRights hok
  | revoke target =>
      exact cspaceRevokeSubtree_preserves_inv s hinv target
  | recycle _ sl hok =>
      exact cspaceRecycleSlot_preserves_inv s s' hinv sl hok

theorem cspaceStep_retired_monotone (s s' : CSpaceState) (g : Nat)
    (hstep : CSpaceStep s s') (hret : s.retired g = true) :
    s'.retired g = true := by
  cases hstep with
  | alloc _ h sl objId kind rights hok =>
      unfold cspaceAlloc at hok
      split at hok; · cases hok
      split at hok; · cases hok
      split at hok; · cases hok
      split at hok; · cases hok
      cases hok
      exact hret
  | attenuate _ h parent childSlot newRights hok =>
      unfold cspaceAttenuate at hok
      split at hok; · cases hok
      split at hok; · cases hok
      split at hok; · cases hok
      cases hl : cspaceLookup s parent with
      | none => rw [hl] at hok; cases hok
      | some pe =>
          rw [hl] at hok
          dsimp only at hok
          split at hok; · cases hok
          split at hok; · cases hok
          split at hok; · cases hok
          cases hok
          exact hret
  | revoke target =>
      simp [cspaceRevokeSubtree, hret]
  | recycle _ sl hok =>
      unfold cspaceRecycleSlot at hok
      split at hok; · cases hok
      cases hs : s.slots sl with
      | none => rw [hs] at hok; cases hok
      | some e =>
          rw [hs] at hok; dsimp only at hok
          split at hok; · cases hok
          cases hok; simp [hret]

theorem cspaceSteps_preserves_inv (s s' : CSpaceState) (hinv : CSpaceInv s)
    (hsteps : CSpaceSteps s s') :
    CSpaceInv s' := by
  induction hsteps with
  | refl => exact hinv
  | trans s1 s2 s3 hs _ ih => exact ih (cspaceStep_preserves_inv s1 s2 hinv hs)

theorem cspaceSteps_gen_monotonic (s s' : CSpaceState) (hsteps : CSpaceSteps s s') :
    s.nextGen ≤ s'.nextGen := by
  induction hsteps with
  | refl => exact Nat.le_refl _
  | trans s1 s2 s3 hs _ ih =>
      exact Nat.le_trans (brace_immune_cspace_gen_monotonic s1 s2 hs) ih

theorem cspaceSteps_retired_monotone (s s' : CSpaceState) (g : Nat)
    (hsteps : CSpaceSteps s s') (hret : s.retired g = true) :
    s'.retired g = true := by
  induction hsteps with
  | refl => exact hret
  | trans s1 s2 s3 hs _ ih => exact ih (cspaceStep_retired_monotone s1 s2 g hs hret)

theorem brace_immune_cve_2016_7644_no_handle_alias (s s' : CSpaceState) (hinv : CSpaceInv s)
    (stale newH : CapHandle) (sl objId : Nat) (kind : CapObjKind) (rights : Nat)
    (hret : s.retired stale.gen = true)
    (hok : cspaceAlloc s sl objId kind rights = Except.ok (newH, s')) :
    stale.gen ≠ newH.gen ∧ cspaceLookup s' stale = none := by
  have hlt : stale.gen < s.nextGen := hinv.retiredLtNext stale.gen hret
  have ⟨_, hgen, _⟩ := cspaceAlloc_increments_gen s s' newH sl objId kind rights hok
  have hne : stale.gen ≠ newH.gen := by omega
  have hinv' := cspaceAlloc_preserves_inv s s' hinv newH sl objId kind rights hok
  have hret' := cspaceStep_retired_monotone s s' stale.gen (CSpaceStep.alloc s s' newH sl objId kind rights hok) hret
  have hnone : cspaceLookup s' stale = none := by
    cases hl : cspaceLookup s' stale with
    | none => rfl
    | some e =>
        have ⟨_, _, hs, hegen, hal⟩ := cspaceLookup_spec s' stale e hl
        rw [← hegen] at hret'
        have hdead := hinv'.retiredNotAlive stale.slot e hs hret'
        rw [hal] at hdead
        cases hdead
  exact ⟨hne, hnone⟩

theorem brace_immune_cve_2016_7644_multi_step_no_alias (s s' : CSpaceState) (hinv : CSpaceInv s)
    (stale : CapHandle) (hret : s.retired stale.gen = true) (hsteps : CSpaceSteps s s') :
    cspaceLookup s' stale = none := by
  have hinv' := cspaceSteps_preserves_inv s s' hinv hsteps
  have hret' := cspaceSteps_retired_monotone s s' stale.gen hsteps hret
  cases hl : cspaceLookup s' stale with
  | none => rfl
  | some e =>
      have ⟨_, _, hs, hegen, hal⟩ := cspaceLookup_spec s' stale e hl
      rw [← hegen] at hret'
      have hdead := hinv'.retiredNotAlive stale.slot e hs hret'
      rw [hal] at hdead
      cases hdead

theorem brace_immune_cve_2017_13861_transitive_revoke (s : CSpaceState) (hinv : CSpaceInv s)
    (target : CapHandle) (sl : Nat) (e : CapEntry)
    (hs : s.slots sl = some e) :
    let s' := cspaceRevokeSubtree s target
    (IsCapDescendant s.slots target.slot target.gen sl e.gen →
      ∃ e', s'.slots sl = some e' ∧ e'.alive = false ∧ s'.retired e.gen = true) ∧
    (¬IsCapDescendant s.slots target.slot target.gen sl e.gen →
      s'.slots sl = some e) := by
  dsimp only
  constructor
  · intro hdesc
    have hlt : e.gen < s.nextGen := hinv.slotGenLtNext sl e hs
    have hkill := isDescendantFuel_complete s hinv target.slot target.gen sl e.gen hdesc s.nextGen hlt
    refine ⟨{ e with alive := false }, ?_, rfl, ?_⟩
    · simp [cspaceRevokeSubtree, hs, hkill]
    · simp only [cspaceRevokeSubtree, Bool.or_eq_true]
      exact Or.inr (hasKilledGenInRange_complete s.slots s.nextGen target.slot target.gen e.gen sl e hs rfl hkill s.maxSlots (hinv.slotBounds sl e hs))
  · intro hnotdesc
    have hkill_false : isDescendantFuel s.slots s.nextGen target.slot target.gen sl e.gen = false := by
      cases hk : isDescendantFuel s.slots s.nextGen target.slot target.gen sl e.gen
      · rfl
      · exact absurd (isDescendantFuel_sound s.slots s.nextGen target.slot target.gen sl e.gen hk) hnotdesc
    simp [cspaceRevokeSubtree, hs, hkill_false]

theorem cspaceRevoke_kills_target (s : CSpaceState) (hinv : CSpaceInv s)
    (target : CapHandle) (e : CapEntry)
    (hl : cspaceLookup s target = some e) :
    cspaceLookup (cspaceRevokeSubtree s target) target = none := by
  have ⟨_, _, hs, hgen, _⟩ := cspaceLookup_spec s target e hl
  have hdesc : IsCapDescendant s.slots target.slot target.gen target.slot e.gen := by
    rw [hgen]; exact IsCapDescendant.self
  obtain ⟨e', hs', hdead, _⟩ :=
    (brace_immune_cve_2017_13861_transitive_revoke s hinv target target.slot e hs).1 hdesc
  cases hlk : cspaceLookup (cspaceRevokeSubtree s target) target with
  | none => rfl
  | some x =>
      have ⟨_, _, hxs, _, hxalive⟩ := cspaceLookup_spec (cspaceRevokeSubtree s target) target x hlk
      rw [hs'] at hxs
      cases hxs
      rw [hdead] at hxalive
      cases hxalive

theorem cspaceRevoke_preserves_unrelated_reused_slot (s : CSpaceState) (hinv : CSpaceInv s)
    (oldParentSlot oldParentGen newParentGen childSlot : Nat) (child : CapEntry)
    (hs : s.slots childSlot = some child)
    (hp : child.parentSlot = some oldParentSlot)
    (hpg : child.parentGen = newParentGen)
    (hne : newParentGen ≠ oldParentGen)
    (hnot_target : ¬(childSlot = oldParentSlot ∧ child.gen = oldParentGen))
    (hnew_root : ∃ np, s.slots oldParentSlot = some np ∧ np.gen = newParentGen ∧ np.parentSlot = none) :
    (cspaceRevokeSubtree s { slot := oldParentSlot, gen := oldParentGen }).slots childSlot = some child := by
  have hnotdesc : ¬IsCapDescendant s.slots oldParentSlot oldParentGen childSlot child.gen := by
    intro hdesc
    cases hdesc with
    | self => exact hnot_target ⟨rfl, rfl⟩
    | step _ _ ps pg e' hs' _ hp' hpg' hparent_desc =>
        rw [hs] at hs'; cases hs'
        rw [hp] at hp'; cases hp'
        rw [hpg] at hpg'; subst hpg'
        obtain ⟨np, hnp, hnp_gen, hnp_none⟩ := hnew_root
        cases hparent_desc with
        | self => exact hne rfl
        | step _ _ _ _ e2 hs2 hgen2 hp2 _ _ =>
            rw [hnp] at hs2; cases hs2
            rw [hnp_none] at hp2; cases hp2
  exact (brace_immune_cve_2017_13861_transitive_revoke s hinv { slot := oldParentSlot, gen := oldParentGen } childSlot child hs).2 hnotdesc

theorem brace_immune_cspace_attenuate_requires_grant (s : CSpaceState)
    (parent : CapHandle) (childSlot newRights : Nat) (pe : CapEntry)
    (hgen : s.nextGen < s.maxGen) (hsl : childSlot < s.maxSlots)
    (hempty : s.slots childSlot = none)
    (hl : cspaceLookup s parent = some pe)
    (hno_grant : (pe.rights &&& rightGrant) = 0) :
    cspaceAttenuate s parent childSlot newRights = Except.error CSpaceError.cannotAttenuate := by
  unfold cspaceAttenuate
  simp [Nat.not_le_of_gt hgen, Nat.not_le_of_gt hsl, hempty, hl, hno_grant]

def checkedRefInc (cur maxRef : Nat) : Option Nat :=
  if cur < maxRef then some (cur + 1) else none

def checkedRefDec (cur : Nat) : Option Nat :=
  if cur > 0 then some (cur - 1) else none

theorem checkedRefInc_overflow_fail_closed (maxRef : Nat) :
    checkedRefInc maxRef maxRef = none := by
  simp [checkedRefInc]

theorem checkedRefInc_strict_mono (cur maxRef next : Nat)
    (h : checkedRefInc cur maxRef = some next) :
    next = cur + 1 ∧ cur < next ∧ next ≤ maxRef := by
  unfold checkedRefInc at h
  split at h
  · cases h; omega
  · cases h

theorem checkedRefDec_underflow_fail_closed :
    checkedRefDec 0 = none := by
  simp [checkedRefDec]

theorem brace_immune_cve_2016_7644_refcount_no_wrap (cur next : Nat)
    (h : checkedRefInc cur 4294967295 = some next) :
    next ≠ 0 ∧ next = cur + 1 ∧ next ≤ 4294967295 := by
  have ⟨heq, _, hle⟩ := checkedRefInc_strict_mono cur 4294967295 next h
  exact ⟨by omega, heq, hle⟩

structure VulnIomfbState where
  tableLen : Nat
  tableRead : Nat → Nat
  secretWord : Nat

def vulnIomfbReadScalar (s : VulnIomfbState) (userScalar : BitVec 32) : Nat :=
  s.tableRead userScalar.toNat

theorem cve_2021_30807_iomfb_vulnerable_witness :
    ∃ (s : VulnIomfbState) (userScalar : BitVec 32),
      userScalar.toNat ≥ s.tableLen ∧
      vulnIomfbReadScalar s userScalar = s.secretWord ∧
      s.secretWord ≠ 0 := by
  let secret := 0xDEADBEEF
  let s : VulnIomfbState := {
    tableLen := 16
    tableRead := fun idx => if idx = 20 then secret else 0
    secretWord := secret
  }
  refine ⟨s, BitVec.ofNat 32 20, by decide, by decide, by decide⟩

theorem cve_2021_30807_iomfb_neg_cast_witness :
    ∃ (s : VulnIomfbState) (userScalar : BitVec 32),
      userScalar = BitVec.ofNat 32 0xFFFFFFFF ∧
      userScalar.toNat ≥ s.tableLen ∧
      vulnIomfbReadScalar s userScalar = s.secretWord := by
  let secret := 0xCAFEBABE
  let s : VulnIomfbState := {
    tableLen := 64
    tableRead := fun idx => if idx = 0xFFFFFFFF then secret else 0
    secretWord := secret
  }
  refine ⟨s, BitVec.ofNat 32 0xFFFFFFFF, rfl, by decide, by decide⟩

theorem cve_2021_30807_iomfb_cross_domain_witness :
    ∃ (s : VulnIomfbState) (userScalar : BitVec 32),
      userScalar.toNat ≥ s.tableLen ∧
      vulnIomfbReadScalar s userScalar = s.secretWord ∧
      s.secretWord ≠ 0 := by
  let secret := 0x80001337
  let s : VulnIomfbState := {
    tableLen := 8
    tableRead := fun idx => if idx = 64 then secret else 0
    secretWord := secret
  }
  refine ⟨s, BitVec.ofNat 32 64, by decide, by decide, by decide⟩

def specIndexMask (raw mask : Nat) : Nat :=
  raw &&& mask

theorem specIndexMask_le_mask (raw mask : Nat) :
    specIndexMask raw mask ≤ mask :=
  Nat.and_le_right

theorem specIndexMask_lt_pow2 (raw k : Nat) :
    specIndexMask raw (2 ^ k - 1) < 2 ^ k := by
  unfold specIndexMask
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hle : raw &&& (2 ^ k - 1) ≤ 2 ^ k - 1 := Nat.and_le_right
  omega

theorem specIndexMask_lt_cap_of_pow2 (raw cap : Nat)
    (hpow : ∃ k : Nat, cap = 2 ^ k) :
    specIndexMask raw (cap - 1) < cap := by
  obtain ⟨k, rfl⟩ := hpow
  exact specIndexMask_lt_pow2 raw k

theorem specIndexMask_eq_self_of_lt_pow2 (raw k : Nat) (hlt : raw < 2 ^ k) :
    specIndexMask raw (2 ^ k - 1) = raw := by
  unfold specIndexMask
  exact Nat.and_two_pow_sub_one_eq_mod raw k ▸ Nat.mod_eq_of_lt hlt

theorem specIndexMask_idempotent (raw mask : Nat) :
    specIndexMask (specIndexMask raw mask) mask = specIndexMask raw mask := by
  unfold specIndexMask
  rw [Nat.and_assoc, Nat.and_self]

structure SurfaceEntry where
  valid : Bool
  ownerDomain : Nat
  epoch : Nat
  physBase : Nat
  sizeBytes : Nat
deriving DecidableEq, Repr

structure SurfaceHandle where
  idx : Nat
  domainId : Nat
  epoch : Nat
deriving DecidableEq, Repr

structure CompositorState where
  surfaces : Nat → SurfaceEntry
  maxSurfaces : Nat
  pow2Exp : Nat
  maxEqPow2 : maxSurfaces = 2 ^ pow2Exp

def checkedSurfaceLookup (s : CompositorState) (h : SurfaceHandle) : Option SurfaceEntry :=
  if h.idx >= s.maxSurfaces then
    none
  else
    let safeIdx := specIndexMask h.idx (s.maxSurfaces - 1)
    let e := s.surfaces safeIdx
    if e.valid && (e.ownerDomain == h.domainId) && (e.epoch == h.epoch) then
      some e
    else
      none

def checkedSurfaceLookupSpecSafe (s : CompositorState) (h : SurfaceHandle) :
    Nat × Option SurfaceEntry :=
  let safeIdx := specIndexMask h.idx (s.maxSurfaces - 1)
  (safeIdx, checkedSurfaceLookup s h)

theorem checkedSurfaceLookup_rejects_oob (s : CompositorState) (h : SurfaceHandle)
    (hoob : h.idx ≥ s.maxSurfaces) :
    checkedSurfaceLookup s h = none := by
  simp [checkedSurfaceLookup, hoob]

theorem checkedSurfaceLookup_rejects_wrong_domain (s : CompositorState) (h : SurfaceHandle)
    (hlt : h.idx < s.maxSurfaces)
    (hdom : (s.surfaces h.idx).ownerDomain ≠ h.domainId) :
    checkedSurfaceLookup s h = none := by
  unfold checkedSurfaceLookup
  have hnotge : ¬(h.idx ≥ s.maxSurfaces) := Nat.not_le_of_gt hlt
  have hidx_eq : specIndexMask h.idx (s.maxSurfaces - 1) = h.idx := by
    rw [s.maxEqPow2] at hlt ⊢
    exact specIndexMask_eq_self_of_lt_pow2 h.idx s.pow2Exp hlt
  simp [hnotge, hidx_eq, hdom]

theorem checkedSurfaceLookup_rejects_stale_epoch (s : CompositorState) (h : SurfaceHandle)
    (hlt : h.idx < s.maxSurfaces)
    (hep : (s.surfaces h.idx).epoch ≠ h.epoch) :
    checkedSurfaceLookup s h = none := by
  unfold checkedSurfaceLookup
  have hnotge : ¬(h.idx ≥ s.maxSurfaces) := Nat.not_le_of_gt hlt
  have hidx_eq : specIndexMask h.idx (s.maxSurfaces - 1) = h.idx := by
    rw [s.maxEqPow2] at hlt ⊢
    exact specIndexMask_eq_self_of_lt_pow2 h.idx s.pow2Exp hlt
  simp [hnotge, hidx_eq, hep]

theorem checkedSurfaceLookup_rejects_invalid (s : CompositorState) (h : SurfaceHandle)
    (hlt : h.idx < s.maxSurfaces)
    (hinv : (s.surfaces h.idx).valid = false) :
    checkedSurfaceLookup s h = none := by
  unfold checkedSurfaceLookup
  have hnotge : ¬(h.idx ≥ s.maxSurfaces) := Nat.not_le_of_gt hlt
  have hidx_eq : specIndexMask h.idx (s.maxSurfaces - 1) = h.idx := by
    rw [s.maxEqPow2] at hlt ⊢
    exact specIndexMask_eq_self_of_lt_pow2 h.idx s.pow2Exp hlt
  simp [hnotge, hidx_eq, hinv]

theorem checkedSurfaceLookup_spec_index_always_bounded (s : CompositorState) (h : SurfaceHandle) :
    (checkedSurfaceLookupSpecSafe s h).1 < s.maxSurfaces := by
  unfold checkedSurfaceLookupSpecSafe
  exact specIndexMask_lt_cap_of_pow2 h.idx s.maxSurfaces ⟨s.pow2Exp, s.maxEqPow2⟩

theorem checkedSurfaceLookup_spec_hit_iff_authorized (s : CompositorState) (h : SurfaceHandle)
    (e : SurfaceEntry) :
    checkedSurfaceLookup s h = some e ↔
      h.idx < s.maxSurfaces ∧
      s.surfaces h.idx = e ∧
      e.valid = true ∧
      e.ownerDomain = h.domainId ∧
      e.epoch = h.epoch := by
  constructor
  · intro hl
    unfold checkedSurfaceLookup at hl
    split at hl
    · cases hl
    · rename_i hge
      have hlt : h.idx < s.maxSurfaces := Nat.lt_of_not_ge hge
      have hidx_eq : specIndexMask h.idx (s.maxSurfaces - 1) = h.idx := by
        rw [s.maxEqPow2] at hlt ⊢
        exact specIndexMask_eq_self_of_lt_pow2 h.idx s.pow2Exp hlt
      rw [hidx_eq] at hl
      dsimp only at hl
      split at hl
      · rename_i hok
        cases hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hlt, rfl, hok.1.1, hok.1.2, hok.2⟩
      · cases hl
  · rintro ⟨hlt, heq, hval, hdom, hep⟩
    unfold checkedSurfaceLookup
    have hnotge : ¬(h.idx ≥ s.maxSurfaces) := Nat.not_le_of_gt hlt
    have hidx_eq : specIndexMask h.idx (s.maxSurfaces - 1) = h.idx := by
      rw [s.maxEqPow2] at hlt ⊢
      exact specIndexMask_eq_self_of_lt_pow2 h.idx s.pow2Exp hlt
    simp [hnotge, hidx_eq, heq, hval, hdom, hep]

theorem checkedSurfaceLookup_u32_max_rejected (s : CompositorState) (dom ep : Nat)
    (hmax : s.maxSurfaces ≤ 0xFFFFFFFF) :
    checkedSurfaceLookup s { idx := (BitVec.ofNat 32 0xFFFFFFFF).toNat, domainId := dom, epoch := ep } = none := by
  apply checkedSurfaceLookup_rejects_oob
  dsimp only
  have hval : (BitVec.ofNat 32 0xFFFFFFFF).toNat = 0xFFFFFFFF := by decide
  omega

theorem checkedSurfaceLookup_non_vacuous_hit :
    ∃ (s : CompositorState) (h : SurfaceHandle) (e : SurfaceEntry),
      checkedSurfaceLookup s h = some e := by
  let e : SurfaceEntry := { valid := true, ownerDomain := 7, epoch := 3, physBase := 0x40000000, sizeBytes := 0x10000 }
  let s : CompositorState := {
    surfaces := fun _ => e
    maxSurfaces := 16
    pow2Exp := 4
    maxEqPow2 := by decide
  }
  refine ⟨s, { idx := 5, domainId := 7, epoch := 3 }, e, ?_⟩
  exact (checkedSurfaceLookup_spec_hit_iff_authorized s { idx := 5, domainId := 7, epoch := 3 } e).mpr
    ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem brace_immune_cve_2021_30807_compositor_surface (s : CompositorState) (h : SurfaceHandle) :
    (checkedSurfaceLookupSpecSafe s h).1 < s.maxSurfaces ∧
    (∀ e, (checkedSurfaceLookupSpecSafe s h).2 = some e →
      h.idx < s.maxSurfaces ∧
      s.surfaces h.idx = e ∧
      e.valid = true ∧
      e.ownerDomain = h.domainId ∧
      e.epoch = h.epoch) ∧
    (h.idx ≥ s.maxSurfaces → (checkedSurfaceLookupSpecSafe s h).2 = none) := by
  refine ⟨checkedSurfaceLookup_spec_index_always_bounded s h, ?_, ?_⟩
  · intro e he
    exact (checkedSurfaceLookup_spec_hit_iff_authorized s h e).mp he
  · intro hoob
    exact checkedSurfaceLookup_rejects_oob s h hoob

theorem brace_immune_cve_2021_30807_domain_isolation (s : CompositorState)
    (h1 h2 : SurfaceHandle) (e1 e2 : SurfaceEntry)
    (hl1 : checkedSurfaceLookup s h1 = some e1)
    (hl2 : checkedSurfaceLookup s h2 = some e2)
    (hdiff : h1.domainId ≠ h2.domainId) :
    e1.ownerDomain ≠ e2.ownerDomain := by
  have ⟨_, _, _, hd1, _⟩ := (checkedSurfaceLookup_spec_hit_iff_authorized s h1 e1).mp hl1
  have ⟨_, _, _, hd2, _⟩ := (checkedSurfaceLookup_spec_hit_iff_authorized s h2 e2).mp hl2
  omega

def vulnImageAlloc32 (width height bpp : Nat) : Nat :=
  (width * height * bpp) % 4294967296

theorem cve_2023_41064_dim_wrap_vulnerable_witness :
    let w := 0x10001
    let h := 0x10000
    let bpp := 4
    let actualPixels := w * h * bpp
    vulnImageAlloc32 w h bpp = 0x40000 ∧
    vulnImageAlloc32 w h bpp < actualPixels := by
  decide

theorem cve_2023_41064_zero_dim_wrap_vulnerable_witness :
    let w := 0x10000
    let h := 0x10000
    let bpp := 4
    vulnImageAlloc32 w h bpp = 0 ∧ w * h * bpp > 0 := by
  decide

theorem cve_2023_41064_heap_overflow_write_witness :
    let allocSize := vulnImageAlloc32 0x10001 0x10000 4
    let writeSize := 0x10001 * 0x10000 * 4
    writeSize - allocSize = 0x400000000 ∧ writeSize > allocSize := by
  decide

structure VulnParserCaps where
  netCap : Nat
  keystoreCap : Nat
  fsCap : Nat
deriving DecidableEq, Repr

def vulnCanExfiltrate (c : VulnParserCaps) : Bool :=
  (c.netCap > 0) && (c.keystoreCap > 0)

def vulnCanHarvestFs (c : VulnParserCaps) : Bool :=
  c.fsCap > 0

theorem cve_2023_41061_sandbox_escape_vulnerable_witness :
    ∃ (c : VulnParserCaps),
      vulnCanExfiltrate c = true ∧
      c.netCap > 0 ∧
      c.keystoreCap > 0 := by
  exact ⟨{ netCap := 1, keystoreCap := 1, fsCap := 0 }, by decide, by decide, by decide⟩

theorem cve_2023_41061_fs_harvest_vulnerable_witness :
    ∃ (c : VulnParserCaps),
      vulnCanHarvestFs c = true ∧
      c.fsCap > 0 := by
  exact ⟨{ netCap := 0, keystoreCap := 0, fsCap := 1 }, by decide, by decide⟩

def maxU64 : Nat := 18446744073709551615

def checkedImageAllocSize (width height bpp maxPixelsBytes : Nat) : Option Nat :=
  if width == 0 || height == 0 || bpp == 0 || bpp > 16 || maxPixelsBytes > maxU64 then
    none
  else
    let exact := width * height * bpp
    if exact ≤ maxPixelsBytes then some exact else none

theorem checkedImageAllocSize_rejects_zero_width (height bpp cap : Nat) :
    checkedImageAllocSize 0 height bpp cap = none := by
  simp [checkedImageAllocSize]

theorem checkedImageAllocSize_rejects_zero_height (width bpp cap : Nat) :
    checkedImageAllocSize width 0 bpp cap = none := by
  simp [checkedImageAllocSize]

theorem checkedImageAllocSize_rejects_zero_bpp (width height cap : Nat) :
    checkedImageAllocSize width height 0 cap = none := by
  simp [checkedImageAllocSize]

theorem checkedImageAllocSize_rejects_excess_bpp (width height bpp cap : Nat)
    (hb : bpp > 16) :
    checkedImageAllocSize width height bpp cap = none := by
  unfold checkedImageAllocSize
  have hgt : decide (bpp > 16) = true := decide_eq_true hb
  simp [hgt]

theorem checkedImageAllocSize_exact_product (width height bpp cap n : Nat)
    (hok : checkedImageAllocSize width height bpp cap = some n) :
    width > 0 ∧ height > 0 ∧ bpp > 0 ∧ bpp ≤ 16 ∧ n = width * height * bpp ∧ n ≤ cap ∧ n ≤ maxU64 := by
  unfold checkedImageAllocSize at hok
  split at hok
  · cases hok
  · rename_i hbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    dsimp only at hok
    split at hok
    · cases hok
      rename_i hle
      have hcap : cap ≤ maxU64 := Nat.le_of_not_gt hbad.2
      exact ⟨Nat.pos_of_ne_zero hbad.1.1.1.1, Nat.pos_of_ne_zero hbad.1.1.1.2,
        Nat.pos_of_ne_zero hbad.1.1.2, Nat.le_of_not_gt hbad.1.2, rfl, hle, Nat.le_trans hle hcap⟩
    · cases hok

theorem checkedImageAllocSize_no_u32_wrap (width height bpp cap n : Nat)
    (hok : checkedImageAllocSize width height bpp cap = some n) :
    n = width * height * bpp ∧ n ≤ cap ∧ n ≤ maxU64 := by
  have ⟨_, _, _, _, heq, hcap, hu64⟩ := checkedImageAllocSize_exact_product width height bpp cap n hok
  exact ⟨heq, hcap, hu64⟩

theorem checkedImageAllocSize_rejects_blastpass_payload (cap : Nat)
    (hcap : cap ≤ 4294967295) :
    checkedImageAllocSize 0x10001 0x10000 4 cap = none := by
  unfold checkedImageAllocSize
  split
  · rfl
  · dsimp only
    split
    · rename_i hle
      have : 0x10001 * 0x10000 * 4 = 17180131328 := by decide
      omega
    · rfl

theorem checkedImageAllocSize_non_vacuous_valid :
    checkedImageAllocSize 1920 1080 4 16777216 = some 8294400 := by
  decide

theorem checkedImageAllocSize_row_stride_bounded (width height bpp cap n y : Nat)
    (hok : checkedImageAllocSize width height bpp cap = some n)
    (hy : y < height) :
    y * (width * bpp) + width * bpp ≤ n := by
  have ⟨_, _, _, _, heq, _, _⟩ := checkedImageAllocSize_exact_product width height bpp cap n hok
  rw [heq]
  have hrow : (y + 1) ≤ height := hy
  calc
    y * (width * bpp) + width * bpp = (y + 1) * (width * bpp) := by
      rw [Nat.add_mul, Nat.one_mul]
    _ ≤ height * (width * bpp) := Nat.mul_le_mul_right (width * bpp) hrow
    _ = width * height * bpp := by
      rw [← Nat.mul_assoc, Nat.mul_comm height width]

structure El0ViewerPolicy where
  isEl0 : Bool
  allowedNetCaps : Nat
  allowedKeystoreCaps : Nat
  allowedFsCaps : Nat
  writableExecPages : Nat
deriving DecidableEq, Repr

def zeroCapViewerPolicy : El0ViewerPolicy :=
  {
    isEl0 := true
    allowedNetCaps := 0
    allowedKeystoreCaps := 0
    allowedFsCaps := 0
    writableExecPages := 0
  }

def policyCanExfiltrate (p : El0ViewerPolicy) : Bool :=
  (p.allowedNetCaps > 0) && ((p.allowedKeystoreCaps > 0) || (p.allowedFsCaps > 0))

def policyCanHarvestFs (p : El0ViewerPolicy) : Bool :=
  p.allowedFsCaps > 0

def attenuateViewerPolicy (p : El0ViewerPolicy) (netMask ksMask fsMask wxMask : Nat) : El0ViewerPolicy :=
  {
    isEl0 := p.isEl0
    allowedNetCaps := p.allowedNetCaps &&& netMask
    allowedKeystoreCaps := p.allowedKeystoreCaps &&& ksMask
    allowedFsCaps := p.allowedFsCaps &&& fsMask
    writableExecPages := p.writableExecPages &&& wxMask
  }

theorem zeroCapViewer_no_net : zeroCapViewerPolicy.allowedNetCaps = 0 := rfl

theorem zeroCapViewer_no_keystore : zeroCapViewerPolicy.allowedKeystoreCaps = 0 := rfl

theorem zeroCapViewer_no_fs : zeroCapViewerPolicy.allowedFsCaps = 0 := rfl

theorem zeroCapViewer_no_wx : zeroCapViewerPolicy.writableExecPages = 0 := rfl

theorem zeroCapViewer_cannot_exfiltrate :
    policyCanExfiltrate zeroCapViewerPolicy = false := rfl

theorem zeroCapViewer_cannot_harvest_fs :
    policyCanHarvestFs zeroCapViewerPolicy = false := rfl

theorem zeroCapViewer_attenuation_closed (netMask ksMask fsMask wxMask : Nat) :
    attenuateViewerPolicy zeroCapViewerPolicy netMask ksMask fsMask wxMask = zeroCapViewerPolicy := by
  unfold attenuateViewerPolicy zeroCapViewerPolicy
  simp [Nat.zero_and]

theorem brace_immune_cve_2023_41061_zero_cap_sandbox (p : El0ViewerPolicy)
    (hel0 : p.isEl0 = true)
    (hnet : p.allowedNetCaps = 0)
    (hks : p.allowedKeystoreCaps = 0)
    (hfs : p.allowedFsCaps = 0)
    (hwx : p.writableExecPages = 0) :
    p.isEl0 = true ∧
    policyCanExfiltrate p = false ∧
    policyCanHarvestFs p = false ∧
    p.allowedKeystoreCaps = 0 ∧
    p.writableExecPages = 0 ∧
    ∀ nm km fm wm, policyCanExfiltrate (attenuateViewerPolicy p nm km fm wm) = false := by
  refine ⟨hel0, ?_, ?_, hks, hwx, ?_⟩
  · simp [policyCanExfiltrate, hnet]
  · simp [policyCanHarvestFs, hfs]
  · intro nm km fm wm
    simp [policyCanExfiltrate, attenuateViewerPolicy, hnet]

theorem brace_immune_cve_2023_41064_checked_dims_and_zero_cap_sandbox
    (width height bpp cap : Nat) (p : El0ViewerPolicy)
    (hp : p = zeroCapViewerPolicy) :
    (∀ n, checkedImageAllocSize width height bpp cap = some n →
      width > 0 ∧ height > 0 ∧ bpp > 0 ∧ bpp ≤ 16 ∧
      n = width * height * bpp ∧ n ≤ cap ∧ n ≤ maxU64) ∧
    (cap ≤ 4294967295 → checkedImageAllocSize 0x10001 0x10000 4 cap = none) ∧
    p.isEl0 = true ∧
    p.allowedNetCaps = 0 ∧
    p.allowedKeystoreCaps = 0 ∧
    p.allowedFsCaps = 0 ∧
    policyCanExfiltrate p = false ∧
    policyCanHarvestFs p = false := by
  subst hp
  exact ⟨fun n hok => checkedImageAllocSize_exact_product width height bpp cap n hok,
    fun hle => checkedImageAllocSize_rejects_blastpass_payload cap hle,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

structure ShmDesc where
  offset : Nat
  len : Nat
deriving DecidableEq, Repr

def doubleFetchCopy (memCheck memUse : Nat → ShmDesc) (slot bufCap : Nat) : Option (Nat × Nat) :=
  let dCheck := memCheck slot
  if dCheck.offset ≤ bufCap && dCheck.len ≤ bufCap - dCheck.offset then
    let dUse := memUse slot
    some (dUse.offset, dUse.len)
  else
    none

theorem double_fetch_toctou_vulnerable_witness :
    ∃ (memCheck memUse : Nat → ShmDesc) (slot bufCap off len : Nat),
      doubleFetchCopy memCheck memUse slot bufCap = some (off, len) ∧
      off + len > bufCap := by
  let memCheck : Nat → ShmDesc := fun _ => { offset := 0, len := 16 }
  let memUse : Nat → ShmDesc := fun _ => { offset := 0, len := 4096 }
  refine ⟨memCheck, memUse, 0, 64, 0, 4096, by decide, by decide⟩

theorem double_fetch_offset_toctou_vulnerable_witness :
    ∃ (memCheck memUse : Nat → ShmDesc) (slot bufCap off len : Nat),
      doubleFetchCopy memCheck memUse slot bufCap = some (off, len) ∧
      off + len > bufCap := by
  let memCheck : Nat → ShmDesc := fun _ => { offset := 4, len := 8 }
  let memUse : Nat → ShmDesc := fun _ => { offset := 1024, len := 8 }
  refine ⟨memCheck, memUse, 0, 64, 1024, 8, by decide, by decide⟩

theorem double_fetch_wrap_toctou_vulnerable_witness :
    ∃ (memCheck memUse : Nat → ShmDesc) (slot bufCap off len : Nat),
      doubleFetchCopy memCheck memUse slot bufCap = some (off, len) ∧
      off + len > bufCap := by
  let memCheck : Nat → ShmDesc := fun _ => { offset := 0, len := 4 }
  let memUse : Nat → ShmDesc := fun _ => { offset := 4294967290, len := 16 }
  refine ⟨memCheck, memUse, 0, 64, 4294967290, 16, by decide, by decide⟩

def readOnceSnapshot (memBefore memAfter : Nat → ShmDesc) (slot : Nat) (torn : Bool) : Option ShmDesc :=
  if torn then
    none
  else if memBefore slot == memAfter slot then
    some (memBefore slot)
  else
    none

def validateSnapshot (bufCap : Nat) (d : ShmDesc) : Bool :=
  decide (d.offset ≤ bufCap) && decide (d.len ≤ bufCap - d.offset)

def validateSnapshotU32 (bufCap off len : BitVec 32) : Bool :=
  decide (off ≤ bufCap) && decide (len ≤ bufCap - off)

def singleFetchBoundedCopy (memBefore memAfter _memLater : Nat → ShmDesc)
    (slot bufCap : Nat) (torn : Bool) : Option (Nat × Nat) :=
  match readOnceSnapshot memBefore memAfter slot torn with
  | none => none
  | some d =>
      if validateSnapshot bufCap d then
        some (d.offset, d.len)
      else
        none

def boundedSliceWrite (buf : Nat → Nat) (bufCap off len fillVal : Nat) : Nat → Nat :=
  if off ≤ bufCap && len ≤ bufCap - off then
    fun i => if off ≤ i && i < off + len then fillVal else buf i
  else
    buf

theorem readOnceSnapshot_rejects_torn (memBefore memAfter : Nat → ShmDesc) (slot : Nat) :
    readOnceSnapshot memBefore memAfter slot true = none := rfl

theorem readOnceSnapshot_consistent_when_stable (mem : Nat → ShmDesc) (slot : Nat) :
    readOnceSnapshot mem mem slot false = some (mem slot) := by
  simp [readOnceSnapshot]

theorem readOnceSnapshot_is_atomic_choice (memBefore memAfter : Nat → ShmDesc)
    (slot : Nat) (d : ShmDesc)
    (h : readOnceSnapshot memBefore memAfter slot false = some d) :
    d = memBefore slot ∧ d = memAfter slot := by
  unfold readOnceSnapshot at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i heq
    cases h
    exact ⟨rfl, eq_of_beq heq⟩
  · cases h

theorem validateSnapshot_no_oob (bufCap : Nat) (d : ShmDesc)
    (h : validateSnapshot bufCap d = true) :
    d.offset + d.len ≤ bufCap ∧ ∀ i, i < d.len → d.offset + i < bufCap := by
  unfold validateSnapshot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by omega, fun i hi => by omega⟩

theorem validateSnapshot_u32_no_overflow (bufCap off len : BitVec 32)
    (h : validateSnapshotU32 bufCap off len = true) :
    off.toNat + len.toNat ≤ bufCap.toNat := by
  unfold validateSnapshotU32 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hoff, hlen⟩ := h
  have hoff_nat : off.toNat ≤ bufCap.toNat := hoff
  have hsub_nat : (bufCap - off).toNat = bufCap.toNat - off.toNat :=
    BitVec.toNat_sub_of_le hoff_nat
  have hlen_nat : len.toNat ≤ (bufCap - off).toNat := hlen
  rw [hsub_nat] at hlen_nat
  omega

theorem validateSnapshot_rejects_overflow_u32 :
    validateSnapshotU32 (BitVec.ofNat 32 64) (BitVec.ofNat 32 4294967290) (BitVec.ofNat 32 16) = false := by
  decide

theorem singleFetchBoundedCopy_ignores_later_mutation
    (memBefore memAfter memLater1 memLater2 : Nat → ShmDesc)
    (slot bufCap : Nat) (torn : Bool) :
    singleFetchBoundedCopy memBefore memAfter memLater1 slot bufCap torn =
    singleFetchBoundedCopy memBefore memAfter memLater2 slot bufCap torn := rfl

theorem singleFetchBoundedCopy_rejects_torn
    (memBefore memAfter memLater : Nat → ShmDesc) (slot bufCap : Nat) :
    singleFetchBoundedCopy memBefore memAfter memLater slot bufCap true = none := rfl

theorem singleFetchBoundedCopy_rejects_oob
    (memBefore memAfter memLater : Nat → ShmDesc) (slot bufCap : Nat) (d : ShmDesc)
    (hsnap : readOnceSnapshot memBefore memAfter slot false = some d)
    (hoob : d.offset + d.len > bufCap) :
    singleFetchBoundedCopy memBefore memAfter memLater slot bufCap false = none := by
  unfold singleFetchBoundedCopy
  rw [hsnap]
  dsimp only
  have hfalse : validateSnapshot bufCap d = false := by
    cases hv : validateSnapshot bufCap d
    · rfl
    · have ⟨hle, _⟩ := validateSnapshot_no_oob bufCap d hv
      omega
  simp [hfalse]

theorem singleFetchBoundedCopy_non_vacuous_hit :
    ∃ (mem : Nat → ShmDesc),
      singleFetchBoundedCopy mem mem mem 0 64 false = some (8, 16) := by
  refine ⟨fun _ => { offset := 8, len := 16 }, by decide⟩

theorem singleFetchBoundedWrite_in_bounds (buf : Nat → Nat) (bufCap off len fillVal i : Nat)
    (h : off + len ≤ bufCap) (hi : i < len) :
    boundedSliceWrite buf bufCap off len fillVal (off + i) = fillVal ∧ off + i < bufCap := by
  have hcond : (decide (off ≤ bufCap) && decide (len ≤ bufCap - off)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨?_, by omega⟩
  have hr : (decide (off ≤ off + i) && decide (off + i < off + len)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [boundedSliceWrite, hcond, ite_true, hr]

theorem singleFetchBoundedWrite_preserves_outside (buf : Nat → Nat) (bufCap off len fillVal i : Nat)
    (hout : i < off ∨ off + len ≤ i) :
    boundedSliceWrite buf bufCap off len fillVal i = buf i := by
  unfold boundedSliceWrite
  split
  · have hfalse : (decide (off ≤ i) && decide (i < off + len)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [hfalse]
  · rfl

theorem brace_immune_single_fetch_snapshot
    (memBefore memAfter : Nat → ShmDesc) (slot bufCap : Nat) (torn : Bool) :
    (∀ memLater1 memLater2,
      singleFetchBoundedCopy memBefore memAfter memLater1 slot bufCap torn =
      singleFetchBoundedCopy memBefore memAfter memLater2 slot bufCap torn) ∧
    (∀ memLater off len,
      singleFetchBoundedCopy memBefore memAfter memLater slot bufCap torn = some (off, len) →
      torn = false ∧
      ∃ d, readOnceSnapshot memBefore memAfter slot false = some d ∧
        (d = memBefore slot ∨ d = memAfter slot) ∧
        d.offset = off ∧
        d.len = len ∧
        off + len ≤ bufCap ∧
        (∀ i, i < len → off + i < bufCap)) := by
  refine ⟨fun m1 m2 => rfl, ?_⟩
  intro memLater off len hok
  cases torn with
  | true =>
      rw [singleFetchBoundedCopy_rejects_torn] at hok
      cases hok
  | false =>
      unfold singleFetchBoundedCopy at hok
      cases hsnap : readOnceSnapshot memBefore memAfter slot false with
      | none => rw [hsnap] at hok; cases hok
      | some d =>
          rw [hsnap] at hok
          dsimp only at hok
          cases hv : validateSnapshot bufCap d with
          | false => rw [hv] at hok; cases hok
          | true =>
              rw [hv] at hok
              cases hok
              have hchoice := readOnceSnapshot_is_atomic_choice memBefore memAfter slot d hsnap
              have ⟨hle, hidx⟩ := validateSnapshot_no_oob bufCap d hv
              exact ⟨rfl, d, rfl, Or.inl hchoice.1, rfl, rfl, hle, hidx⟩

theorem brace_immune_cve_2018_4407_iodataqueue_toctou
    (memBefore memAfter : Nat → ShmDesc) (slot bufCap : Nat) (buf : Nat → Nat) (fillVal : Nat) :
    ∀ memLater off len,
      singleFetchBoundedCopy memBefore memAfter memLater slot bufCap false = some (off, len) →
      off + len ≤ bufCap ∧
      (∀ i, i < len → boundedSliceWrite buf bufCap off len fillVal (off + i) = fillVal ∧ off + i < bufCap) ∧
      (∀ i, i < off ∨ off + len ≤ i → boundedSliceWrite buf bufCap off len fillVal i = buf i) := by
  intro memLater off len hok
  have ⟨_, _, _, _, _, _, hle, _⟩ :=
    (brace_immune_single_fetch_snapshot memBefore memAfter slot bufCap false).2 memLater off len hok
  exact ⟨hle,
    fun i hi => singleFetchBoundedWrite_in_bounds buf bufCap off len fillVal i hle hi,
    fun i hout => singleFetchBoundedWrite_preserves_outside buf bufCap off len fillVal i hout⟩

end BraceCve
