set_option autoImplicit false

namespace BraceCve

def systemTokenPtr : Nat := 0xFFFFF80000100000
def unprivTokenPtr : Nat := 0xFFFF880000402000

def u32Mod : Nat := 4294967296
def u64Mod : Nat := 18446744073709551616

def el0UserLimit : Nat := 0x0001000000000000
def kernelHigherHalfBase : Nat := 0xFFFF800000000000

def validRightsMask : Nat := 0xFF

structure MonolithicProcess where
  pid : Nat
  tokenPtr : Nat
  isElevated : Bool
  windowHandle : Nat
  guiOffset : Nat

def win32kOobWrite (proc : MonolithicProcess) (oobValue : Nat) : MonolithicProcess :=
  { proc with tokenPtr := oobValue, isElevated := oobValue == systemTokenPtr }

def win32kCallbackMutate (proc : MonolithicProcess) (triggered : Bool) : MonolithicProcess :=
  if triggered then win32kOobWrite proc systemTokenPtr else proc

def win32kResetElevation (proc : MonolithicProcess) : MonolithicProcess :=
  { proc with isElevated := proc.tokenPtr == systemTokenPtr }

def sampleUnprivProcess : MonolithicProcess :=
  { pid := 4120, tokenPtr := unprivTokenPtr, isElevated := false, windowHandle := 0x20042, guiOffset := 0x180 }

structure El0Surface where
  surfaceId : Nat
  ownerDom : Nat
  width : Nat
  height : Nat
  fbOffset : Nat
  dirty : Bool
  pixelWord : Nat

structure El1CapEntry where
  capId : Nat
  domainId : Nat
  objectId : Nat
  rights : Nat
  isSystem : Bool
deriving DecidableEq

structure El1Domain where
  domainId : Nat
  isPrivileged : Bool
  el0CredHint : Nat

structure BraceGuiState where
  surfaces : List El0Surface
  domains : List El1Domain
  cspace : List El1CapEntry
  nextCapId : Nat
  shellDomainId : Nat

inductive El0GuiOp where
  | blitPixel (callerDom surfaceId offset word : Nat)
  | markDirty (callerDom surfaceId : Nat) (flag : Bool)
  | resizeSurface (callerDom surfaceId w h : Nat)
  | spoofCredHint (domainId forgedPtr : Nat)
  | delegateUiCap (callerDom callerCapId targetDom reqRights : Nat)
  | userCallbackTrap (callerDom targetDom forgedCapId forgedObjId forgedRights : Nat)
      (forgedSystem forgedPriv : Bool)
  | noop

def findEl1Cap (cspace : List El1CapEntry) (cid : Nat) : Option El1CapEntry :=
  cspace.find? (fun c => c.capId == cid)

def guiRightsSubset (sub sup : Nat) : Bool :=
  (sub &&& sup) == sub

def applySurfaceOp (op : El0GuiOp) (s : El0Surface) : El0Surface :=
  match op with
  | El0GuiOp.blitPixel callerDom sid off word =>
    if s.surfaceId == sid && s.ownerDom == callerDom && off < s.width * s.height then
      { s with fbOffset := off, pixelWord := word }
    else s
  | El0GuiOp.markDirty callerDom sid flag =>
    if s.surfaceId == sid && s.ownerDom == callerDom then { s with dirty := flag } else s
  | El0GuiOp.resizeSurface callerDom sid w h =>
    if s.surfaceId == sid && s.ownerDom == callerDom && w <= 4096 && h <= 4096 then
      { s with width := w, height := h }
    else s
  | El0GuiOp.spoofCredHint _ _ => s
  | El0GuiOp.delegateUiCap _ _ _ _ => s
  | El0GuiOp.userCallbackTrap _ _ _ _ _ _ _ => s
  | El0GuiOp.noop => s

def applyDomainHintOp (op : El0GuiOp) (d : El1Domain) : El1Domain :=
  match op with
  | El0GuiOp.spoofCredHint did forgedPtr =>
    if d.domainId == did then { d with el0CredHint := forgedPtr } else d
  | El0GuiOp.userCallbackTrap callerDom _ _ _ _ _ _ =>
    if d.domainId == callerDom then d else d
  | _ => d

def delegateUiCapInCspace (cspace : List El1CapEntry) (nextCapId : Nat)
    (callerDom callerCapId targetDom reqRights : Nat) : Option (El1CapEntry × List El1CapEntry × Nat) :=
  match findEl1Cap cspace callerCapId with
  | none => none
  | some cap =>
    if cap.domainId == callerDom &&
       !cap.isSystem &&
       guiRightsSubset reqRights cap.rights &&
       guiRightsSubset reqRights validRightsMask then
      let deleg : El1CapEntry := {
        capId := nextCapId
        domainId := targetDom
        objectId := cap.objectId
        rights := reqRights
        isSystem := false
      }
      some (deleg, deleg :: cspace, nextCapId + 1)
    else
      none

def handleEl0CallbackTrap (cspace : List El1CapEntry) (nextCapId : Nat)
    (callerDom targetDom forgedCapId forgedObjId forgedRights : Nat)
    (forgedSystem forgedPriv : Bool) : Option (List El1CapEntry × Nat) :=
  if forgedSystem || forgedPriv || callerDom != targetDom then
    none
  else
    match findEl1Cap cspace forgedCapId with
    | none => none
    | some cap =>
      if cap.domainId == callerDom &&
         cap.objectId == forgedObjId &&
         !cap.isSystem &&
         guiRightsSubset forgedRights cap.rights &&
         guiRightsSubset forgedRights validRightsMask then
        some (cspace, nextCapId)
      else
        none

def applyCspaceOp (cspace : List El1CapEntry) (nextCapId : Nat) (op : El0GuiOp) :
    List El1CapEntry × Nat :=
  match op with
  | El0GuiOp.delegateUiCap callerDom callerCapId targetDom reqRights =>
    match delegateUiCapInCspace cspace nextCapId callerDom callerCapId targetDom reqRights with
    | some (_, cs', nid') => (cs', nid')
    | none => (cspace, nextCapId)
  | El0GuiOp.userCallbackTrap callerDom targetDom forgedCapId forgedObjId forgedRights forgedSystem forgedPriv =>
    match handleEl0CallbackTrap cspace nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights forgedSystem forgedPriv with
    | some res => res
    | none => (cspace, nextCapId)
  | _ => (cspace, nextCapId)

def stepEl0Gui (st : BraceGuiState) (op : El0GuiOp) : BraceGuiState :=
  let csRes := applyCspaceOp st.cspace st.nextCapId op
  {
    surfaces := st.surfaces.map (applySurfaceOp op)
    domains := st.domains.map (applyDomainHintOp op)
    cspace := csRes.1
    nextCapId := csRes.2
    shellDomainId := st.shellDomainId
  }

def stepEl0GuiSeq (st : BraceGuiState) : List El0GuiOp → BraceGuiState
  | [] => st
  | op :: rest => stepEl0GuiSeq (stepEl0Gui st op) rest

def hasSystemAuthority (st : BraceGuiState) (domId : Nat) : Prop :=
  ∃ c, c ∈ st.cspace ∧ c.domainId = domId ∧ c.isSystem = true

def noSystemCap (st : BraceGuiState) (domId : Nat) : Prop :=
  ∀ c, c ∈ st.cspace → c.domainId = domId → c.isSystem = false

def isDomainPrivileged (st : BraceGuiState) (domId : Nat) : Prop :=
  ∃ d, d ∈ st.domains ∧ d.domainId = domId ∧ d.isPrivileged = true

def hasCapForObj (st : BraceGuiState) (domId objId : Nat) : Prop :=
  ∃ c, c ∈ st.cspace ∧ c.domainId = domId ∧ c.objectId = objId

def cspaceValid (st : BraceGuiState) : Prop :=
  ∀ c, c ∈ st.cspace → c.isSystem = true → isDomainPrivileged st c.domainId

private theorem findEl1Cap_mem (cspace : List El1CapEntry) (cid : Nat) (c : El1CapEntry)
    (h : findEl1Cap cspace cid = some c) :
    c ∈ cspace ∧ c.capId = cid := by
  unfold findEl1Cap at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hp := List.find?_some h
  simpa using hp

private theorem applyDomainHintOp_domainId (op : El0GuiOp) (d : El1Domain) :
    (applyDomainHintOp op d).domainId = d.domainId := by
  cases op with
  | spoofCredHint did forgedPtr =>
    simp only [applyDomainHintOp]
    split <;> rfl
  | userCallbackTrap callerDom _ _ _ _ _ _ =>
    simp only [applyDomainHintOp]
    split <;> rfl
  | blitPixel _ _ _ _ => rfl
  | markDirty _ _ _ => rfl
  | resizeSurface _ _ _ _ => rfl
  | delegateUiCap _ _ _ _ => rfl
  | noop => rfl

private theorem applyDomainHintOp_isPrivileged (op : El0GuiOp) (d : El1Domain) :
    (applyDomainHintOp op d).isPrivileged = d.isPrivileged := by
  cases op with
  | spoofCredHint did forgedPtr =>
    simp only [applyDomainHintOp]
    split <;> rfl
  | userCallbackTrap callerDom _ _ _ _ _ _ =>
    simp only [applyDomainHintOp]
    split <;> rfl
  | blitPixel _ _ _ _ => rfl
  | markDirty _ _ _ => rfl
  | resizeSurface _ _ _ _ => rfl
  | delegateUiCap _ _ _ _ => rfl
  | noop => rfl

private theorem handleEl0CallbackTrap_preserves_cspace (cspace : List El1CapEntry) (nextCapId : Nat)
    (callerDom targetDom forgedCapId forgedObjId forgedRights : Nat)
    (forgedSystem forgedPriv : Bool) :
    (match handleEl0CallbackTrap cspace nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights forgedSystem forgedPriv with
     | some res => res
     | none => (cspace, nextCapId)).1 = cspace := by
  unfold handleEl0CallbackTrap
  by_cases hbad : (forgedSystem || forgedPriv || callerDom != targetDom) = true
  · simp [hbad]
  · simp only [hbad, Bool.false_eq_true, ite_false]
    cases hfind : findEl1Cap cspace forgedCapId with
    | none => simp
    | some cap =>
      simp only []
      by_cases hcond : (cap.domainId == callerDom && cap.objectId == forgedObjId && !cap.isSystem &&
          guiRightsSubset forgedRights cap.rights && guiRightsSubset forgedRights validRightsMask) = true
      · simp [hcond]
      · simp [hcond]

private theorem delegateUiCapInCspace_cspace_cases (cspace : List El1CapEntry) (nextCapId : Nat)
    (callerDom callerCapId targetDom reqRights : Nat) :
    (∃ cap, findEl1Cap cspace callerCapId = some cap ∧
      let deleg : El1CapEntry := { capId := nextCapId, domainId := targetDom, objectId := cap.objectId, rights := reqRights, isSystem := false }
      (match delegateUiCapInCspace cspace nextCapId callerDom callerCapId targetDom reqRights with
       | some (_, cs', nid') => (cs', nid')
       | none => (cspace, nextCapId)).1 = deleg :: cspace) ∨
    (match delegateUiCapInCspace cspace nextCapId callerDom callerCapId targetDom reqRights with
     | some (_, cs', nid') => (cs', nid')
     | none => (cspace, nextCapId)).1 = cspace := by
  cases hfind : findEl1Cap cspace callerCapId with
  | none =>
    right
    simp [delegateUiCapInCspace, hfind]
  | some cap =>
    unfold delegateUiCapInCspace
    simp only [hfind]
    by_cases hcond : (cap.domainId == callerDom && !cap.isSystem &&
        guiRightsSubset reqRights cap.rights && guiRightsSubset reqRights validRightsMask) = true
    · left
      refine ⟨cap, rfl, ?_⟩
      simp [hcond]
    · right
      simp [hcond]

private theorem applyCspaceOp_system_iff (cspace : List El1CapEntry) (nextCapId : Nat)
    (op : El0GuiOp) (domId : Nat) :
    (∃ c, c ∈ (applyCspaceOp cspace nextCapId op).1 ∧ c.domainId = domId ∧ c.isSystem = true) ↔
    (∃ c, c ∈ cspace ∧ c.domainId = domId ∧ c.isSystem = true) := by
  cases op with
  | delegateUiCap callerDom callerCapId targetDom reqRights =>
    simp only [applyCspaceOp]
    rcases delegateUiCapInCspace_cspace_cases cspace nextCapId callerDom callerCapId targetDom reqRights with ⟨cap, _, hcs⟩ | hcs
    · rw [hcs]
      constructor
      · rintro ⟨c, hc, hdom, hsys⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · simp at hsys
        · exact ⟨c, hmem, hdom, hsys⟩
      · rintro ⟨c, hc, hdom, hsys⟩
        exact ⟨c, List.mem_cons_of_mem _ hc, hdom, hsys⟩
    · rw [hcs]
  | userCallbackTrap callerDom targetDom forgedCapId forgedObjId forgedRights forgedSystem forgedPriv =>
    simp only [applyCspaceOp, handleEl0CallbackTrap_preserves_cspace]
  | blitPixel _ _ _ _ => exact Iff.rfl
  | markDirty _ _ _ => exact Iff.rfl
  | resizeSurface _ _ _ _ => exact Iff.rfl
  | spoofCredHint _ _ => exact Iff.rfl
  | noop => exact Iff.rfl

private theorem applyCspaceOp_preserves_old_caps (cspace : List El1CapEntry) (nextCapId : Nat)
    (op : El0GuiOp) (c : El1CapEntry) (hc : c ∈ cspace) :
    c ∈ (applyCspaceOp cspace nextCapId op).1 := by
  cases op with
  | delegateUiCap callerDom callerCapId targetDom reqRights =>
    simp only [applyCspaceOp]
    rcases delegateUiCapInCspace_cspace_cases cspace nextCapId callerDom callerCapId targetDom reqRights with ⟨_, _, hcs⟩ | hcs
    · rw [hcs]; exact List.mem_cons_of_mem _ hc
    · rw [hcs]; exact hc
  | userCallbackTrap callerDom targetDom forgedCapId forgedObjId forgedRights forgedSystem forgedPriv =>
    simp only [applyCspaceOp, handleEl0CallbackTrap_preserves_cspace]
    exact hc
  | blitPixel _ _ _ _ => exact hc
  | markDirty _ _ _ => exact hc
  | resizeSurface _ _ _ _ => exact hc
  | spoofCredHint _ _ => exact hc
  | noop => exact hc

private theorem applyCspaceOp_obj_mem (cspace : List El1CapEntry) (nextCapId : Nat)
    (op : El0GuiOp) (c : El1CapEntry)
    (hc : c ∈ (applyCspaceOp cspace nextCapId op).1) :
    c ∈ cspace ∨ (∃ p, p ∈ cspace ∧ p.objectId = c.objectId ∧ c.isSystem = false) := by
  cases op with
  | delegateUiCap callerDom callerCapId targetDom reqRights =>
    simp only [applyCspaceOp] at hc
    rcases delegateUiCapInCspace_cspace_cases cspace nextCapId callerDom callerCapId targetDom reqRights with ⟨cap, hfind, hcs⟩ | hcs
    · rw [hcs] at hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inr ⟨cap, (findEl1Cap_mem cspace callerCapId cap hfind).1, rfl, rfl⟩
      · exact Or.inl hmem
    · rw [hcs] at hc
      exact Or.inl hc
  | userCallbackTrap callerDom targetDom forgedCapId forgedObjId forgedRights forgedSystem forgedPriv =>
    simp only [applyCspaceOp, handleEl0CallbackTrap_preserves_cspace] at hc
    exact Or.inl hc
  | blitPixel _ _ _ _ => exact Or.inl hc
  | markDirty _ _ _ => exact Or.inl hc
  | resizeSurface _ _ _ _ => exact Or.inl hc
  | spoofCredHint _ _ => exact Or.inl hc
  | noop => exact Or.inl hc

theorem cve_2021_1732_unpriv_starts_safe :
    sampleUnprivProcess.tokenPtr ≠ systemTokenPtr ∧
    sampleUnprivProcess.isElevated = false := by
  constructor
  · decide
  · rfl

theorem cve_2021_1732_token_steal_vulnerable_witness :
    ∃ (proc : MonolithicProcess) (oobValue : Nat),
      proc.tokenPtr ≠ systemTokenPtr ∧
      proc.isElevated = false ∧
      (win32kOobWrite proc oobValue).tokenPtr = systemTokenPtr ∧
      (win32kOobWrite proc oobValue).isElevated = true := by
  refine ⟨sampleUnprivProcess, systemTokenPtr, ?_, rfl, rfl, ?_⟩
  · decide
  · simp [win32kOobWrite]

theorem cve_2021_1732_callback_escalates_witness :
    sampleUnprivProcess.isElevated = false ∧
    (win32kCallbackMutate sampleUnprivProcess true).tokenPtr = systemTokenPtr ∧
    (win32kCallbackMutate sampleUnprivProcess true).isElevated = true := by
  refine ⟨rfl, rfl, ?_⟩
  simp [win32kCallbackMutate, win32kOobWrite]

theorem cve_2021_1732_oob_breaks_privilege_invariant (proc : MonolithicProcess) :
    (win32kOobWrite proc systemTokenPtr).tokenPtr = systemTokenPtr ∧
    (win32kOobWrite proc systemTokenPtr).isElevated = true := by
  simp [win32kOobWrite]

theorem cve_2021_1732_reset_preserves_stolen_token (proc : MonolithicProcess) :
    (win32kResetElevation (win32kOobWrite proc systemTokenPtr)).tokenPtr = systemTokenPtr ∧
    (win32kResetElevation (win32kOobWrite proc systemTokenPtr)).isElevated = true := by
  simp [win32kResetElevation, win32kOobWrite]

theorem cve_2021_1732_cspace_preserved_by_el0_step (st : BraceGuiState) (op : El0GuiOp) :
    ∀ c, c ∈ st.cspace → c ∈ (stepEl0Gui st op).cspace := by
  intro c hc
  exact applyCspaceOp_preserves_old_caps st.cspace st.nextCapId op c hc

theorem cve_2021_1732_delegate_mutates_cspace_witness :
    let cap0 : El1CapEntry := { capId := 1, domainId := 10, objectId := 55, rights := 0x03, isSystem := false }
    let st0 : BraceGuiState := {
      surfaces := []
      domains := [{ domainId := 10, isPrivileged := false, el0CredHint := 0 }]
      cspace := [cap0]
      nextCapId := 2
      shellDomainId := 1
    }
    let st1 := stepEl0Gui st0 (El0GuiOp.delegateUiCap 10 1 11 0x01)
    st1.cspace.length = st0.cspace.length + 1 ∧
    st1.cspace ≠ st0.cspace := by
  decide

theorem cve_2021_1732_shell_domain_preserved_by_el0_step (st : BraceGuiState) (op : El0GuiOp) :
    (stepEl0Gui st op).shellDomainId = st.shellDomainId := by
  cases op <;> simp [stepEl0Gui]

theorem cve_2021_1732_domain_priv_preserved_by_el0_step (st : BraceGuiState) (op : El0GuiOp) (domId : Nat) :
    isDomainPrivileged (stepEl0Gui st op) domId ↔ isDomainPrivileged st domId := by
  constructor
  · rintro ⟨d', hd', hid, hpriv⟩
    simp only [stepEl0Gui, List.mem_map] at hd'
    rcases hd' with ⟨d, hd, rfl⟩
    rw [applyDomainHintOp_domainId] at hid
    rw [applyDomainHintOp_isPrivileged] at hpriv
    exact ⟨d, hd, hid, hpriv⟩
  · rintro ⟨d, hd, hid, hpriv⟩
    refine ⟨applyDomainHintOp op d, ?_, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨d, hd, rfl⟩
    · rw [applyDomainHintOp_domainId]; exact hid
    · rw [applyDomainHintOp_isPrivileged]; exact hpriv

theorem cve_2021_1732_domain_count_preserved_by_el0_step (st : BraceGuiState) (op : El0GuiOp) :
    (stepEl0Gui st op).domains.length = st.domains.length := by
  simp [stepEl0Gui]

theorem cve_2021_1732_surface_count_preserved_by_el0_step (st : BraceGuiState) (op : El0GuiOp) :
    (stepEl0Gui st op).surfaces.length = st.surfaces.length := by
  simp [stepEl0Gui]

theorem brace_immune_cve_2021_1732_el0_gui_isolation (st : BraceGuiState) (op : El0GuiOp) (domId : Nat) :
    (∀ c, c ∈ st.cspace → c ∈ (stepEl0Gui st op).cspace) ∧
    (hasSystemAuthority (stepEl0Gui st op) domId ↔ hasSystemAuthority st domId) ∧
    (isDomainPrivileged (stepEl0Gui st op) domId ↔ isDomainPrivileged st domId) := by
  refine ⟨cve_2021_1732_cspace_preserved_by_el0_step st op, ?_, cve_2021_1732_domain_priv_preserved_by_el0_step st op domId⟩
  exact applyCspaceOp_system_iff st.cspace st.nextCapId op domId

theorem brace_immune_cve_2021_1732_seq_no_escalation (st : BraceGuiState) (ops : List El0GuiOp) (domId : Nat) :
    hasSystemAuthority (stepEl0GuiSeq st ops) domId ↔ hasSystemAuthority st domId := by
  induction ops generalizing st with
  | nil => exact Iff.rfl
  | cons op rest ih =>
    simp only [stepEl0GuiSeq]
    exact (ih (stepEl0Gui st op)).trans (applyCspaceOp_system_iff st.cspace st.nextCapId op domId)

theorem brace_immune_cve_2021_1732_seq_priv_invariant (st : BraceGuiState) (ops : List El0GuiOp) (domId : Nat) :
    isDomainPrivileged (stepEl0GuiSeq st ops) domId ↔ isDomainPrivileged st domId := by
  induction ops generalizing st with
  | nil => exact Iff.rfl
  | cons op rest ih =>
    simp only [stepEl0GuiSeq]
    exact (ih (stepEl0Gui st op)).trans (cve_2021_1732_domain_priv_preserved_by_el0_step st op domId)

theorem brace_immune_no_ambient_system_token (st : BraceGuiState) (ops : List El0GuiOp) (domId : Nat)
    (hno : noSystemCap st domId) :
    noSystemCap (stepEl0GuiSeq st ops) domId ∧ ¬ hasSystemAuthority (stepEl0GuiSeq st ops) domId := by
  have hnot : ¬ hasSystemAuthority st domId := by
    rintro ⟨c, hc, hdom, hsys⟩
    have hf := hno c hc hdom
    rw [hf] at hsys
    contradiction
  have hnotSeq : ¬ hasSystemAuthority (stepEl0GuiSeq st ops) domId := by
    intro hsys
    exact hnot ((brace_immune_cve_2021_1732_seq_no_escalation st ops domId).mp hsys)
  refine ⟨?_, hnotSeq⟩
  intro c hc hdom
  cases hcs : c.isSystem with
  | false => rfl
  | true =>
    exfalso
    exact hnotSeq ⟨c, hc, hdom, hcs⟩

theorem brace_immune_cve_2021_1732_spoof_hint_ineffective (st : BraceGuiState) (targetDom forgedPtr domId : Nat) :
    let st' := stepEl0Gui st (El0GuiOp.spoofCredHint targetDom forgedPtr)
    st'.cspace = st.cspace ∧
    st'.surfaces = st.surfaces ∧
    (hasSystemAuthority st' domId ↔ hasSystemAuthority st domId) ∧
    (isDomainPrivileged st' domId ↔ isDomainPrivileged st domId) := by
  refine ⟨rfl, ?_, Iff.rfl, cve_2021_1732_domain_priv_preserved_by_el0_step st _ domId⟩
  have hid : applySurfaceOp (El0GuiOp.spoofCredHint targetDom forgedPtr) = id := by
    funext s
    rfl
  simp [stepEl0Gui, hid]

theorem brace_immune_cve_2021_1732_cspace_valid_preserved (st : BraceGuiState) (op : El0GuiOp)
    (hv : cspaceValid st) :
    cspaceValid (stepEl0Gui st op) := by
  intro c hc hsys
  have hmem := applyCspaceOp_obj_mem st.cspace st.nextCapId op c hc
  rcases hmem with hold | ⟨_, _, _, hfalse⟩
  · exact (cve_2021_1732_domain_priv_preserved_by_el0_step st op c.domainId).mpr (hv c hold hsys)
  · rw [hfalse] at hsys
    contradiction

theorem brace_immune_cve_2021_1732_cspace_valid_seq (st : BraceGuiState) (ops : List El0GuiOp)
    (hv : cspaceValid st) :
    cspaceValid (stepEl0GuiSeq st ops) := by
  induction ops generalizing st with
  | nil => exact hv
  | cons op rest ih =>
    simp only [stepEl0GuiSeq]
    exact ih (stepEl0Gui st op) (brace_immune_cve_2021_1732_cspace_valid_preserved st op hv)

theorem brace_immune_cve_2021_1732_no_new_obj_authority (st : BraceGuiState) (op : El0GuiOp)
    (objId : Nat) (hnone : ∀ domId, ¬ hasCapForObj st domId objId) :
    ∀ domId, ¬ hasCapForObj (stepEl0Gui st op) domId objId := by
  intro domId ⟨c, hc, hdom, hobj⟩
  rcases applyCspaceOp_obj_mem st.cspace st.nextCapId op c hc with hold | ⟨p, hp, hpobj, _⟩
  · exact hnone domId ⟨c, hold, hdom, hobj⟩
  · exact hnone p.domainId ⟨p, hp, rfl, hpobj.trans hobj⟩

theorem brace_immune_cve_2021_1732_non_system_gui_unprivileged (st : BraceGuiState) (ops : List El0GuiOp)
    (domId : Nat) (hv : cspaceValid st) (hunpriv : ¬ isDomainPrivileged st domId) :
    ¬ hasSystemAuthority (stepEl0GuiSeq st ops) domId := by
  rintro hsys
  have hsys0 := (brace_immune_cve_2021_1732_seq_no_escalation st ops domId).mp hsys
  rcases hsys0 with ⟨c, hc, hdom, hcsys⟩
  have hpriv := hv c hc hcsys
  rw [hdom] at hpriv
  exact hunpriv hpriv

theorem brace_immune_cve_2021_1732_rejects_callback_system_escalation
    (cspace : List El1CapEntry) (nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights : Nat)
    (forgedPriv : Bool) :
    handleEl0CallbackTrap cspace nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights true forgedPriv = none := by
  simp [handleEl0CallbackTrap]

theorem brace_immune_cve_2021_1732_rejects_callback_priv_escalation
    (cspace : List El1CapEntry) (nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights : Nat)
    (forgedSystem : Bool) :
    handleEl0CallbackTrap cspace nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights forgedSystem true = none := by
  simp [handleEl0CallbackTrap, Bool.or_true]

theorem brace_immune_cve_2021_1732_rejects_callback_cross_domain
    (cspace : List El1CapEntry) (nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights : Nat)
    (hne : callerDom ≠ targetDom) :
    handleEl0CallbackTrap cspace nextCapId callerDom targetDom forgedCapId forgedObjId forgedRights false false = none := by
  have hneB : (callerDom != targetDom) = true := bne_iff_ne.mpr hne
  simp [handleEl0CallbackTrap, hneB]

theorem brace_immune_cve_2021_1732_rejects_system_cap_delegation
    (cspace : List El1CapEntry) (nextCapId callerDom callerCapId targetDom reqRights : Nat)
    (cap : El1CapEntry) (hfind : findEl1Cap cspace callerCapId = some cap) (hsys : cap.isSystem = true) :
    delegateUiCapInCspace cspace nextCapId callerDom callerCapId targetDom reqRights = none := by
  simp [delegateUiCapInCspace, hfind, hsys]

theorem brace_immune_cve_2021_1732_rejects_cross_domain_surface_blit
    (callerDom sid off word : Nat) (s : El0Surface) (hne : s.ownerDom ≠ callerDom) :
    applySurfaceOp (El0GuiOp.blitPixel callerDom sid off word) s = s := by
  have hbeq : (s.ownerDom == callerDom) = false := beq_eq_false_iff_ne.mpr hne
  simp [applySurfaceOp, hbeq]

theorem brace_immune_cve_2021_1732_surface_op_preserves_id (op : El0GuiOp) (s : El0Surface) :
    (applySurfaceOp op s).surfaceId = s.surfaceId := by
  cases op with
  | blitPixel callerDom sid off word =>
    simp only [applySurfaceOp]; split <;> rfl
  | markDirty callerDom sid flag =>
    simp only [applySurfaceOp]; split <;> rfl
  | resizeSurface callerDom sid w h =>
    simp only [applySurfaceOp]; split <;> rfl
  | spoofCredHint _ _ => rfl
  | delegateUiCap _ _ _ _ => rfl
  | userCallbackTrap _ _ _ _ _ _ _ => rfl
  | noop => rfl

def applySurfaceOpChecked (op : El0GuiOp) (s : El0Surface) : Option El0Surface :=
  match op with
  | El0GuiOp.blitPixel callerDom sid off word =>
    if s.surfaceId == sid then
      if s.ownerDom == callerDom && off < s.width * s.height then
        some { s with fbOffset := off, pixelWord := word }
      else
        none
    else
      some s
  | El0GuiOp.markDirty callerDom sid flag =>
    if s.surfaceId == sid then
      if s.ownerDom == callerDom then some { s with dirty := flag } else none
    else some s
  | El0GuiOp.resizeSurface callerDom sid w h =>
    if s.surfaceId == sid then
      if s.ownerDom == callerDom && w <= 4096 && h <= 4096 then some { s with width := w, height := h } else none
    else some s
  | El0GuiOp.spoofCredHint _ _ => some s
  | El0GuiOp.delegateUiCap _ _ _ _ => some s
  | El0GuiOp.userCallbackTrap _ _ _ _ _ _ _ => some s
  | El0GuiOp.noop => some s

theorem brace_immune_cve_2021_1732_checked_blit_in_bounds (callerDom sid off word : Nat) (s s' : El0Surface)
    (heq : s.surfaceId = sid)
    (hok : applySurfaceOpChecked (El0GuiOp.blitPixel callerDom sid off word) s = some s') :
    s'.fbOffset < s.width * s.height ∧ s.ownerDom = callerDom := by
  unfold applySurfaceOpChecked at hok
  simp only [heq, beq_self_eq_true, ite_true] at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    cases hok
    exact ⟨hcond.2, hcond.1⟩
  · cases hok

theorem brace_immune_cve_2021_1732_checked_blit_rejects_oob (callerDom sid off word : Nat) (s : El0Surface)
    (heq : s.surfaceId = sid)
    (hoob : s.width * s.height ≤ off) :
    applySurfaceOpChecked (El0GuiOp.blitPixel callerDom sid off word) s = none := by
  unfold applySurfaceOpChecked
  simp [heq, Nat.not_lt_of_ge hoob]

theorem brace_immune_cve_2021_1732_checked_blit_rejects_wrong_owner (callerDom sid off word : Nat) (s : El0Surface)
    (heq : s.surfaceId = sid) (hne : s.ownerDom ≠ callerDom) :
    applySurfaceOpChecked (El0GuiOp.blitPixel callerDom sid off word) s = none := by
  have hbeq : (s.ownerDom == callerDom) = false := beq_eq_false_iff_ne.mpr hne
  unfold applySurfaceOpChecked
  simp [heq, hbeq]

def vulnPoolAlloc32 (count elemSize hdr : Nat) : Nat :=
  (count * elemSize + hdr) % u32Mod

def vulnPoolAlloc64 (count elemSize hdr : Nat) : Nat :=
  (count * elemSize + hdr) % u64Mod

def checkedPoolSize (maxPool count elemSize hdr : Nat) : Option Nat :=
  if 0 < elemSize ∧ hdr ≤ maxPool ∧ count ≤ (maxPool - hdr) / elemSize then
    some (count * elemSize + hdr)
  else
    none

def checkedPoolSize32 (count elemSize hdr : Nat) : Option Nat :=
  checkedPoolSize (u32Mod - 1) count elemSize hdr

def checkedPoolSize64 (count elemSize hdr : Nat) : Option Nat :=
  checkedPoolSize (u64Mod - 1) count elemSize hdr

private theorem mul_add_le_of_div_check (maxPool count elemSize hdr : Nat)
    (he : 0 < elemSize) (hh : hdr ≤ maxPool) (hc : count ≤ (maxPool - hdr) / elemSize) :
    count * elemSize + hdr ≤ maxPool := by
  have h1 : count * elemSize ≤ maxPool - hdr := (Nat.le_div_iff_mul_le he).mp hc
  omega

private theorem div_check_of_mul_add_le (maxPool count elemSize hdr : Nat)
    (he : 0 < elemSize) (hle : count * elemSize + hdr ≤ maxPool) :
    hdr ≤ maxPool ∧ count ≤ (maxPool - hdr) / elemSize := by
  constructor
  · omega
  · exact (Nat.le_div_iff_mul_le he).mpr (by omega)

theorem cve_2015_0057_alloc_wrap32_witness :
    let count : Nat := 0x10000001
    let elemSize : Nat := 16
    let hdr : Nat := 16
    vulnPoolAlloc32 count elemSize hdr = 32 ∧
    vulnPoolAlloc32 count elemSize hdr < count * elemSize := by
  decide

theorem cve_2015_0057_alloc_wrap64_witness :
    let count : Nat := 0x1000000000000001
    let elemSize : Nat := 16
    let hdr : Nat := 16
    vulnPoolAlloc64 count elemSize hdr = 32 ∧
    vulnPoolAlloc64 count elemSize hdr < count * elemSize := by
  decide

theorem cve_2015_0057_alloc_wrap_vulnerable_witness :
    (∃ count elemSize hdr : Nat,
      0 < elemSize ∧
      vulnPoolAlloc32 count elemSize hdr < count * elemSize ∧
      vulnPoolAlloc32 count elemSize hdr < count * elemSize + hdr) ∧
    (∃ count elemSize hdr : Nat,
      0 < elemSize ∧
      vulnPoolAlloc64 count elemSize hdr < count * elemSize ∧
      vulnPoolAlloc64 count elemSize hdr < count * elemSize + hdr) := by
  constructor
  · refine ⟨0x10000001, 16, 16, by decide, ?_, ?_⟩ <;> decide
  · refine ⟨0x1000000000000001, 16, 16, by decide, ?_, ?_⟩ <;> decide

theorem cve_2015_0057_hdr_wrap32_witness :
    let count : Nat := 0xFFFFFFF0
    let elemSize : Nat := 1
    let hdr : Nat := 32
    count * elemSize < u32Mod ∧
    vulnPoolAlloc32 count elemSize hdr = 16 ∧
    vulnPoolAlloc32 count elemSize hdr < count * elemSize := by
  decide

theorem cve_2015_0057_hdr_wrap64_witness :
    let count : Nat := 0xFFFFFFFFFFFFFFF0
    let elemSize : Nat := 1
    let hdr : Nat := 32
    count * elemSize < u64Mod ∧
    vulnPoolAlloc64 count elemSize hdr = 16 ∧
    vulnPoolAlloc64 count elemSize hdr < count * elemSize := by
  decide

theorem cve_2015_0057_wrap32_strictly_undersized (count elemSize hdr : Nat)
    (hwrap : u32Mod ≤ count * elemSize + hdr) :
    vulnPoolAlloc32 count elemSize hdr < count * elemSize + hdr := by
  have hmod : (count * elemSize + hdr) % u32Mod < u32Mod := Nat.mod_lt _ (by decide)
  exact Nat.lt_of_lt_of_le hmod hwrap

theorem cve_2015_0057_wrap64_strictly_undersized (count elemSize hdr : Nat)
    (hwrap : u64Mod ≤ count * elemSize + hdr) :
    vulnPoolAlloc64 count elemSize hdr < count * elemSize + hdr := by
  have hmod : (count * elemSize + hdr) % u64Mod < u64Mod := Nat.mod_lt _ (by decide)
  exact Nat.lt_of_lt_of_le hmod hwrap

theorem brace_immune_cve_2015_0057_checked_alloc_iff (maxPool count elemSize hdr sz : Nat) :
    checkedPoolSize maxPool count elemSize hdr = some sz ↔
    0 < elemSize ∧ sz = count * elemSize + hdr ∧ sz ≤ maxPool := by
  unfold checkedPoolSize
  constructor
  · intro h
    split at h
    · rename_i hcond
      rcases hcond with ⟨he, hh, hc⟩
      have hsz : count * elemSize + hdr = sz := Option.some.inj h
      subst hsz
      exact ⟨he, rfl, mul_add_le_of_div_check maxPool count elemSize hdr he hh hc⟩
    · contradiction
  · rintro ⟨he, rfl, hle⟩
    have ⟨hh, hc⟩ := div_check_of_mul_add_le maxPool count elemSize hdr he hle
    simp [he, hh, hc]

theorem brace_immune_cve_2015_0057_checked_alloc (maxPool count elemSize hdr sz : Nat)
    (hmax : maxPool < u64Mod)
    (hchk : checkedPoolSize maxPool count elemSize hdr = some sz) :
    sz = count * elemSize + hdr ∧ sz ≤ maxPool ∧ sz < u64Mod := by
  have ⟨_, heq, hle⟩ := (brace_immune_cve_2015_0057_checked_alloc_iff maxPool count elemSize hdr sz).mp hchk
  exact ⟨heq, hle, Nat.lt_of_le_of_lt hle hmax⟩

theorem brace_immune_cve_2015_0057_checked_alloc_none_iff (maxPool count elemSize hdr : Nat) :
    checkedPoolSize maxPool count elemSize hdr = none ↔
    elemSize = 0 ∨ maxPool < count * elemSize + hdr := by
  unfold checkedPoolSize
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i hneg
      by_cases he : 0 < elemSize
      · right
        by_cases hgt : maxPool < count * elemSize + hdr
        · exact hgt
        · exfalso
          have ⟨hh, hc⟩ := div_check_of_mul_add_le maxPool count elemSize hdr he (Nat.le_of_not_lt hgt)
          exact hneg ⟨he, hh, hc⟩
      · left; omega
  · intro hor
    split
    · rename_i hcond
      rcases hcond with ⟨he, hh, hc⟩
      have hle := mul_add_le_of_div_check maxPool count elemSize hdr he hh hc
      rcases hor with hz | hgt
      · omega
      · omega
    · rfl

theorem brace_immune_cve_2015_0057_checked_alloc32_exact (count elemSize hdr sz : Nat)
    (hchk : checkedPoolSize32 count elemSize hdr = some sz) :
    sz = count * elemSize + hdr ∧ sz < u32Mod := by
  have ⟨_, heq, hle⟩ := (brace_immune_cve_2015_0057_checked_alloc_iff (u32Mod - 1) count elemSize hdr sz).mp hchk
  exact ⟨heq, by unfold u32Mod at hle ⊢; omega⟩

theorem brace_immune_cve_2015_0057_checked_alloc64_exact (count elemSize hdr sz : Nat)
    (hchk : checkedPoolSize64 count elemSize hdr = some sz) :
    sz = count * elemSize + hdr ∧ sz < u64Mod := by
  have ⟨_, heq, hle⟩ := (brace_immune_cve_2015_0057_checked_alloc_iff (u64Mod - 1) count elemSize hdr sz).mp hchk
  exact ⟨heq, by unfold u64Mod at hle ⊢; omega⟩

theorem brace_immune_cve_2015_0057_no_wrap32_after_check (count elemSize hdr sz : Nat)
    (hchk : checkedPoolSize32 count elemSize hdr = some sz) :
    vulnPoolAlloc32 count elemSize hdr = sz := by
  have ⟨heq, hlt⟩ := brace_immune_cve_2015_0057_checked_alloc32_exact count elemSize hdr sz hchk
  unfold vulnPoolAlloc32
  rw [← heq]
  exact Nat.mod_eq_of_lt hlt

theorem brace_immune_cve_2015_0057_no_wrap64_after_check (count elemSize hdr sz : Nat)
    (hchk : checkedPoolSize64 count elemSize hdr = some sz) :
    vulnPoolAlloc64 count elemSize hdr = sz := by
  have ⟨heq, hlt⟩ := brace_immune_cve_2015_0057_checked_alloc64_exact count elemSize hdr sz hchk
  unfold vulnPoolAlloc64
  rw [← heq]
  exact Nat.mod_eq_of_lt hlt

theorem brace_immune_cve_2015_0057_rejects_zero_elem (maxPool count hdr : Nat) :
    checkedPoolSize maxPool count 0 hdr = none := by
  simp [checkedPoolSize]

theorem brace_immune_cve_2015_0057_rejects_hdr_gt_max (maxPool count elemSize hdr : Nat)
    (hgt : maxPool < hdr) :
    checkedPoolSize maxPool count elemSize hdr = none := by
  apply (brace_immune_cve_2015_0057_checked_alloc_none_iff maxPool count elemSize hdr).mpr
  right
  omega

theorem brace_immune_cve_2015_0057_rejects_wrap32_witness :
    checkedPoolSize32 0x10000001 16 16 = none := by
  decide

theorem brace_immune_cve_2015_0057_rejects_wrap64_witness :
    checkedPoolSize64 0x1000000000000001 16 16 = none := by
  decide

theorem brace_immune_cve_2015_0057_elem_in_bounds (maxPool count elemSize hdr sz : Nat)
    (hchk : checkedPoolSize maxPool count elemSize hdr = some sz) (i : Nat) (hi : i < count) :
    hdr + (i + 1) * elemSize ≤ sz ∧ hdr + (i + 1) * elemSize ≤ maxPool := by
  have ⟨_, heq, hle⟩ := (brace_immune_cve_2015_0057_checked_alloc_iff maxPool count elemSize hdr sz).mp hchk
  have hmul : (i + 1) * elemSize ≤ count * elemSize := Nat.mul_le_mul_right elemSize (Nat.succ_le_of_lt hi)
  have hbound : hdr + (i + 1) * elemSize ≤ sz := by omega
  exact ⟨hbound, Nat.le_trans hbound hle⟩

theorem brace_immune_cve_2015_0057_hdr_fits_in_alloc (maxPool count elemSize hdr sz : Nat)
    (hchk : checkedPoolSize maxPool count elemSize hdr = some sz) :
    hdr ≤ sz ∧ count * elemSize ≤ sz := by
  have ⟨_, heq, _⟩ := (brace_immune_cve_2015_0057_checked_alloc_iff maxPool count elemSize hdr sz).mp hchk
  omega

def afdVulnCopyTarget (addr offset : Nat) : Nat :=
  (addr + offset) % u64Mod

def isKernelHigherHalf (va : Nat) : Prop :=
  kernelHigherHalfBase ≤ va ∧ va < u64Mod

def isNonCanonicalHole (va : Nat) : Prop :=
  el0UserLimit ≤ va ∧ va < kernelHigherHalfBase

def isEl0UserAddr (va : Nat) : Prop :=
  va < el0UserLimit

def afdNaiveCheck (addr len : Nat) : Bool :=
  (addr + len) % u64Mod < el0UserLimit

def el0RangeValidProp (addr len : Nat) : Prop :=
  addr < el0UserLimit ∧ len ≤ el0UserLimit - addr

def el0RangeValid (addr len : Nat) : Bool :=
  decide (addr < el0UserLimit ∧ len ≤ el0UserLimit - addr)

def afdCheckedWrite (addr len k : Nat) : Option Nat :=
  if addr < el0UserLimit ∧ len ≤ el0UserLimit - addr ∧ k < len then
    some (addr + k)
  else
    none

def kernelObjectRange (base size : Nat) : Prop :=
  isKernelHigherHalf base ∧ size ≤ u64Mod - base

def rangesDisjoint (a1 l1 a2 l2 : Nat) : Prop :=
  ∀ k1 k2, k1 < l1 → k2 < l2 → a1 + k1 ≠ a2 + k2

theorem cve_2023_28218_direct_kernel_write_witness :
    let addr : Nat := kernelHigherHalfBase + 0x1000
    isKernelHigherHalf (afdVulnCopyTarget addr 0) := by
  unfold isKernelHigherHalf afdVulnCopyTarget kernelHigherHalfBase u64Mod
  decide

theorem cve_2023_28218_wrap_bypasses_naive_check_witness :
    let addr : Nat := 0xFFFFFFFFFFFFF000
    let len : Nat := 0x2000
    afdNaiveCheck addr len = true ∧
    isKernelHigherHalf addr ∧
    u64Mod ≤ addr + len := by
  unfold afdNaiveCheck isKernelHigherHalf el0UserLimit kernelHigherHalfBase u64Mod
  decide

theorem cve_2023_28218_wild_copy_vulnerable_witness :
    (∃ addr offset : Nat,
      isKernelHigherHalf (afdVulnCopyTarget addr offset)) ∧
    (∃ addr len : Nat,
      afdNaiveCheck addr len = true ∧
      isKernelHigherHalf addr ∧
      u64Mod ≤ addr + len) := by
  constructor
  · exact ⟨kernelHigherHalfBase + 0x1000, 0, cve_2023_28218_direct_kernel_write_witness⟩
  · exact ⟨0xFFFFFFFFFFFFF000, 0x2000, cve_2023_28218_wrap_bypasses_naive_check_witness⟩

theorem cve_2023_28218_user_to_kernel_overflow_witness :
    let addr : Nat := el0UserLimit - 8
    let len : Nat := kernelHigherHalfBase - el0UserLimit + 16
    isEl0UserAddr addr ∧
    isKernelHigherHalf (afdVulnCopyTarget addr (len - 8)) ∧
    addr + len < u64Mod := by
  unfold isEl0UserAddr isKernelHigherHalf afdVulnCopyTarget el0UserLimit kernelHigherHalfBase u64Mod
  decide

theorem brace_immune_cve_2023_28218_el0_lt_kernel :
    el0UserLimit < kernelHigherHalfBase := by
  decide

theorem brace_immune_cve_2023_28218_kernel_lt_u64 :
    kernelHigherHalfBase < u64Mod := by
  decide

theorem brace_immune_cve_2023_28218_el0_range_firewall (addr len : Nat)
    (hv : el0RangeValidProp addr len) :
    (∀ k, k < len → addr + k < el0UserLimit ∧ addr + k < kernelHigherHalfBase ∧ addr + k < u64Mod) ∧
    addr + len ≤ el0UserLimit ∧
    addr + len < kernelHigherHalfBase ∧
    addr + len < u64Mod := by
  rcases hv with ⟨haddr, hlen⟩
  have h1 : el0UserLimit < kernelHigherHalfBase := brace_immune_cve_2023_28218_el0_lt_kernel
  have h2 : kernelHigherHalfBase < u64Mod := brace_immune_cve_2023_28218_kernel_lt_u64
  have hend : addr + len ≤ el0UserLimit := by omega
  refine ⟨?_, hend, by omega, by omega⟩
  intro k hk
  exact ⟨by omega, by omega, by omega⟩

theorem brace_immune_cve_2023_28218_el0_range_valid_bool_iff (addr len : Nat) :
    el0RangeValid addr len = true ↔ el0RangeValidProp addr len := by
  unfold el0RangeValid el0RangeValidProp
  exact decide_eq_true_iff

theorem brace_immune_cve_2023_28218_never_higher_half (addr len k : Nat)
    (hv : el0RangeValidProp addr len) (hk : k < len) :
    ¬ isKernelHigherHalf (addr + k) := by
  have hlt := ((brace_immune_cve_2023_28218_el0_range_firewall addr len hv).1 k hk).2.1
  rintro ⟨hge, _⟩
  omega

theorem brace_immune_cve_2023_28218_never_non_canonical (addr len k : Nat)
    (hv : el0RangeValidProp addr len) (hk : k < len) :
    ¬ isNonCanonicalHole (addr + k) := by
  have hlt := ((brace_immune_cve_2023_28218_el0_range_firewall addr len hv).1 k hk).1
  rintro ⟨hge, _⟩
  omega

theorem brace_immune_cve_2023_28218_no_u64_wrap (addr len : Nat)
    (hv : el0RangeValidProp addr len) :
    afdVulnCopyTarget addr len = addr + len := by
  have hlt := (brace_immune_cve_2023_28218_el0_range_firewall addr len hv).2.2.2
  exact Nat.mod_eq_of_lt hlt

theorem brace_immune_cve_2023_28218_byte_no_u64_wrap (addr len k : Nat)
    (hv : el0RangeValidProp addr len) (hk : k < len) :
    afdVulnCopyTarget addr k = addr + k := by
  have hlt := ((brace_immune_cve_2023_28218_el0_range_firewall addr len hv).1 k hk).2.2
  exact Nat.mod_eq_of_lt hlt

theorem brace_immune_cve_2023_28218_checked_write_safe (addr len k va : Nat)
    (hw : afdCheckedWrite addr len k = some va) :
    isEl0UserAddr va ∧ ¬ isKernelHigherHalf va ∧ va < u64Mod := by
  unfold afdCheckedWrite at hw
  split at hw
  · rename_i hcond
    rcases hcond with ⟨haddr, hlen, hk⟩
    have hva : addr + k = va := Option.some.inj hw
    subst hva
    have hv : el0RangeValidProp addr len := ⟨haddr, hlen⟩
    have hbyte := (brace_immune_cve_2023_28218_el0_range_firewall addr len hv).1 k hk
    exact ⟨hbyte.1, brace_immune_cve_2023_28218_never_higher_half addr len k hv hk, hbyte.2.2⟩
  · contradiction

theorem brace_immune_cve_2023_28218_checked_write_none_on_kernel (addr len k : Nat)
    (hkern : isKernelHigherHalf addr) :
    afdCheckedWrite addr len k = none := by
  unfold afdCheckedWrite
  have h1 : el0UserLimit < kernelHigherHalfBase := brace_immune_cve_2023_28218_el0_lt_kernel
  have hge := hkern.1
  have hnot : ¬ (addr < el0UserLimit ∧ len ≤ el0UserLimit - addr ∧ k < len) := by omega
  simp [hnot]

theorem brace_immune_cve_2023_28218_rejects_naive_wrap_witness :
    el0RangeValid 0xFFFFFFFFFFFFF000 0x2000 = false := by
  decide

theorem brace_immune_cve_2023_28218_rejects_kernel_base (len : Nat) :
    el0RangeValid kernelHigherHalfBase len = false := by
  unfold el0RangeValid
  have h1 : el0UserLimit < kernelHigherHalfBase := brace_immune_cve_2023_28218_el0_lt_kernel
  have hnot : ¬ (kernelHigherHalfBase < el0UserLimit ∧ len ≤ el0UserLimit - kernelHigherHalfBase) := by omega
  simp [hnot]

theorem brace_immune_cve_2023_28218_rejects_boundary_crossing (addr len : Nat)
    (hcross : el0UserLimit < addr + len) :
    el0RangeValid addr len = false := by
  unfold el0RangeValid
  have hnot : ¬ (addr < el0UserLimit ∧ len ≤ el0UserLimit - addr) := by omega
  simp [hnot]

theorem brace_immune_cve_2023_28218_disjoint_from_kernel_obj (addr len kbase ksize : Nat)
    (hv : el0RangeValidProp addr len) (hk : kernelObjectRange kbase ksize) :
    rangesDisjoint addr len kbase ksize := by
  intro k1 k2 hk1 _
  have hlt := ((brace_immune_cve_2023_28218_el0_range_firewall addr len hv).1 k1 hk1).2.1
  have hge := hk.1.1
  omega

theorem brace_immune_cve_2023_28218_subrange_valid (addr len off subLen : Nat)
    (hv : el0RangeValidProp addr len) (hsub : subLen ≤ len - off)
    (hnonempty : off < len) :
    el0RangeValidProp (addr + off) subLen := by
  rcases hv with ⟨haddr, hlen⟩
  constructor <;> omega

theorem brace_immune_cve_2023_28218_zero_len_valid_iff (addr : Nat) :
    el0RangeValidProp addr 0 ↔ addr < el0UserLimit := by
  unfold el0RangeValidProp
  omega

theorem brace_immune_cve_2023_28218_end_strictly_below_kernel (addr len : Nat)
    (hv : el0RangeValidProp addr len) :
    addr + len < kernelHigherHalfBase :=
  (brace_immune_cve_2023_28218_el0_range_firewall addr len hv).2.2.1

def rightsSubset (sub sup : Nat) : Bool :=
  (sub &&& sup) == sub

def rightsSubsetProp (sub sup : Nat) : Prop :=
  ∀ b, sub.testBit b = true → sup.testBit b = true

structure Cap where
  capId : Nat
  domainId : Nat
  objectId : Nat
  rights : Nat

structure BrokerState where
  caps : List Cap
  brokerDomainId : Nat
  brokerOwnRights : Nat
  nextCapId : Nat

def vulnPrintBrokerExec (brokerOwnRights : Nat) (_callerCap : Cap) (requestedRights : Nat) : Nat :=
  requestedRights &&& brokerOwnRights

def lookupCap (caps : List Cap) (capId : Nat) : Option Cap :=
  caps.find? (fun c => c.capId == capId)

def brokerDelegate (st : BrokerState) (callerDomain callerCapId targetDomain requestedRights : Nat) :
    Option (Cap × BrokerState) :=
  match lookupCap st.caps callerCapId with
  | none => none
  | some cap =>
    if cap.domainId == callerDomain &&
       rightsSubset requestedRights cap.rights &&
       rightsSubset requestedRights validRightsMask then
      let delegated : Cap := {
        capId := st.nextCapId
        domainId := targetDomain
        objectId := cap.objectId
        rights := requestedRights
      }
      some (delegated, { st with caps := delegated :: st.caps, nextCapId := st.nextCapId + 1 })
    else
      none

def execDelegateChain (st : BrokerState) (cur : Cap) : List (Nat × Nat) → Option (Cap × BrokerState)
  | [] => some (cur, st)
  | (targetDomain, reqRights) :: rest =>
    match brokerDelegate st cur.domainId cur.capId targetDomain reqRights with
    | none => none
    | some (nextCap, st') => execDelegateChain st' nextCap rest

inductive DelegationChain : BrokerState → Cap → Cap → Prop where
  | refl (st : BrokerState) (c : Cap) : DelegationChain st c c
  | step (st st' : BrokerState) (c0 c1 c2 : Cap) (callerDom callerCapId targetDom req : Nat)
      (hprev : DelegationChain st c0 c1)
      (hdel : brokerDelegate st callerDom callerCapId targetDom req = some (c2, st'))
      (hmatch : lookupCap st.caps callerCapId = some c1) :
      DelegationChain st' c0 c2

theorem rightsSubsetProp_refl (r : Nat) : rightsSubsetProp r r := by
  intro _ h
  exact h

theorem rightsSubsetProp_trans (a b c : Nat)
    (hab : rightsSubsetProp a b) (hbc : rightsSubsetProp b c) :
    rightsSubsetProp a c := by
  intro bit ha
  exact hbc bit (hab bit ha)

theorem rightsSubsetProp_antisymm (a b : Nat)
    (hab : rightsSubsetProp a b) (hba : rightsSubsetProp b a) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro bit
  cases ha : a.testBit bit <;> cases hb : b.testBit bit
  · rfl
  · have h := hba bit hb; rw [ha] at h; contradiction
  · have h := hab bit ha; rw [hb] at h; contradiction
  · rfl

theorem rightsSubset_iff (sub sup : Nat) :
    rightsSubset sub sup = true ↔ rightsSubsetProp sub sup := by
  unfold rightsSubset rightsSubsetProp
  constructor
  · intro h bit hsub
    have heq : sub &&& sup = sub := beq_iff_eq.mp h
    have ht : (sub &&& sup).testBit bit = sub.testBit bit := congrArg (fun n => n.testBit bit) heq
    rw [Nat.testBit_and, hsub, Bool.true_and] at ht
    exact ht
  · intro hsub
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.testBit_and]
    cases hb : sub.testBit bit
    · simp
    · simp [hsub bit hb]

theorem lookupCap_mem (caps : List Cap) (cid : Nat) (c : Cap)
    (h : lookupCap caps cid = some c) :
    c ∈ caps ∧ c.capId = cid := by
  unfold lookupCap at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hp := List.find?_some h
  exact beq_iff_eq.mp hp

theorem cve_2021_34527_confused_deputy_vulnerable_witness :
    let callerCap : Cap := { capId := 1, domainId := 10, objectId := 99, rights := 0x01 }
    let granted := vulnPrintBrokerExec 0xFF callerCap 0xFF
    granted = 0xFF ∧ ¬ rightsSubsetProp granted callerCap.rights := by
  refine ⟨rfl, ?_⟩
  intro hsub
  have h := hsub 7 (by decide)
  revert h
  decide

theorem cve_2021_34527_empty_caller_gets_admin_witness :
    let callerCap : Cap := { capId := 2, domainId := 11, objectId := 99, rights := 0 }
    vulnPrintBrokerExec 0xFF callerCap 0xFF = 0xFF ∧ callerCap.rights = 0 := by
  exact ⟨rfl, rfl⟩

theorem cve_2021_34527_amplification_witness :
    let callerCap : Cap := { capId := 3, domainId := 12, objectId := 77, rights := 0x03 }
    let granted := vulnPrintBrokerExec 0xFF callerCap 0xFF
    callerCap.rights.testBit 7 = false ∧ granted.testBit 7 = true := by
  decide

theorem cve_2021_34527_confused_deputy_general (brokerOwnRights : Nat) (callerCap : Cap) (req : Nat)
    (hbroker : rightsSubsetProp req brokerOwnRights)
    (hexcess : ¬ rightsSubsetProp req callerCap.rights) :
    ¬ rightsSubsetProp (vulnPrintBrokerExec brokerOwnRights callerCap req) callerCap.rights := by
  have heq : vulnPrintBrokerExec brokerOwnRights callerCap req = req := by
    unfold vulnPrintBrokerExec
    exact beq_iff_eq.mp ((rightsSubset_iff req brokerOwnRights).mpr hbroker)
  rw [heq]
  exact hexcess

theorem brace_immune_cve_2021_34527_attenuated_delegation
    (st st' : BrokerState) (callerDom callerCapId targetDom req : Nat) (deleg : Cap)
    (hdel : brokerDelegate st callerDom callerCapId targetDom req = some (deleg, st')) :
    ∃ callerCap,
      lookupCap st.caps callerCapId = some callerCap ∧
      callerCap ∈ st.caps ∧
      callerCap.domainId = callerDom ∧
      deleg.objectId = callerCap.objectId ∧
      deleg.domainId = targetDom ∧
      deleg.rights = req ∧
      rightsSubsetProp deleg.rights callerCap.rights ∧
      rightsSubsetProp deleg.rights validRightsMask ∧
      st'.brokerOwnRights = st.brokerOwnRights ∧
      st'.brokerDomainId = st.brokerDomainId := by
  unfold brokerDelegate at hdel
  cases hl : lookupCap st.caps callerCapId with
  | none =>
    rw [hl] at hdel
    contradiction
  | some callerCap =>
    rw [hl] at hdel
    dsimp only at hdel
    split at hdel
    · rename_i hcond
      have hpair := Option.some.inj hdel
      have hdeleg : ({ capId := st.nextCapId, domainId := targetDom, objectId := callerCap.objectId, rights := req } : Cap) = deleg :=
        congrArg Prod.fst hpair
      have hst' := congrArg Prod.snd hpair
      subst hdeleg
      subst hst'
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hdom, hsubCap⟩, hsubMask⟩
      exact ⟨callerCap, rfl, (lookupCap_mem st.caps callerCapId callerCap hl).1, hdom, rfl, rfl, rfl,
        (rightsSubset_iff req callerCap.rights).mp hsubCap,
        (rightsSubset_iff req validRightsMask).mp hsubMask,
        rfl, rfl⟩
    · contradiction

theorem brace_immune_cve_2021_34527_no_authority_amplification
    (st st' : BrokerState) (callerDom callerCapId targetDom req : Nat) (callerCap deleg : Cap)
    (hl : lookupCap st.caps callerCapId = some callerCap)
    (hdel : brokerDelegate st callerDom callerCapId targetDom req = some (deleg, st')) :
    ∀ b, deleg.rights.testBit b = true → callerCap.rights.testBit b = true := by
  rcases brace_immune_cve_2021_34527_attenuated_delegation st st' callerDom callerCapId targetDom req deleg hdel with
    ⟨cap, hl', _, _, _, _, _, hsub, _, _, _⟩
  rw [hl] at hl'
  have hcap : callerCap = cap := Option.some.inj hl'
  subst hcap
  exact hsub

theorem brace_immune_cve_2021_34527_rejects_missing_cap
    (st : BrokerState) (callerDom callerCapId targetDom req : Nat)
    (hmiss : lookupCap st.caps callerCapId = none) :
    brokerDelegate st callerDom callerCapId targetDom req = none := by
  simp [brokerDelegate, hmiss]

theorem brace_immune_cve_2021_34527_rejects_domain_mismatch
    (st : BrokerState) (callerDom callerCapId targetDom req : Nat) (c : Cap)
    (hl : lookupCap st.caps callerCapId = some c)
    (hne : c.domainId ≠ callerDom) :
    brokerDelegate st callerDom callerCapId targetDom req = none := by
  unfold brokerDelegate
  rw [hl]
  have hf : (c.domainId == callerDom) = false := beq_eq_false_iff_ne.mpr hne
  simp [hf]

theorem brace_immune_cve_2021_34527_rejects_excess_rights
    (st : BrokerState) (callerDom callerCapId targetDom req : Nat) (c : Cap)
    (hl : lookupCap st.caps callerCapId = some c)
    (hexcess : ¬ rightsSubsetProp req c.rights) :
    brokerDelegate st callerDom callerCapId targetDom req = none := by
  unfold brokerDelegate
  rw [hl]
  have hf : rightsSubset req c.rights = false := by
    cases hb : rightsSubset req c.rights
    · rfl
    · exact absurd ((rightsSubset_iff req c.rights).mp hb) hexcess
  simp [hf]

theorem brace_immune_cve_2021_34527_rejects_invalid_mask
    (st : BrokerState) (callerDom callerCapId targetDom req : Nat)
    (hbad : ¬ rightsSubsetProp req validRightsMask) :
    brokerDelegate st callerDom callerCapId targetDom req = none := by
  unfold brokerDelegate
  cases hl : lookupCap st.caps callerCapId with
  | none => rfl
  | some c =>
    have hf : rightsSubset req validRightsMask = false := by
      cases hb : rightsSubset req validRightsMask
      · rfl
      · exact absurd ((rightsSubset_iff req validRightsMask).mp hb) hbad
    simp [hf]

theorem brace_immune_cve_2021_34527_preserves_existing_caps
    (st st' : BrokerState) (callerDom callerCapId targetDom req : Nat) (deleg : Cap)
    (hdel : brokerDelegate st callerDom callerCapId targetDom req = some (deleg, st')) :
    ∀ c ∈ st.caps, c ∈ st'.caps := by
  unfold brokerDelegate at hdel
  cases hl : lookupCap st.caps callerCapId with
  | none => rw [hl] at hdel; contradiction
  | some callerCap =>
    rw [hl] at hdel
    dsimp only at hdel
    split at hdel
    · have hst' := congrArg Prod.snd (Option.some.inj hdel)
      subst hst'
      intro c hc
      exact List.mem_cons_of_mem _ hc
    · contradiction

theorem brace_immune_cve_2021_34527_broker_rights_irrelevant
    (st : BrokerState) (callerDom callerCapId targetDom req altRights : Nat)
    (hdeny : brokerDelegate st callerDom callerCapId targetDom req = none) :
    brokerDelegate { st with brokerOwnRights := altRights } callerDom callerCapId targetDom req = none := by
  unfold brokerDelegate at hdeny ⊢
  cases hl : lookupCap st.caps callerCapId with
  | none =>
    simp
  | some c =>
    rw [hl] at hdeny
    dsimp only at hdeny ⊢
    split at hdeny
    · contradiction
    · rename_i hneg
      simp [hneg]

theorem brace_immune_cve_2021_34527_delegated_cap_lookup_fresh
    (st st' : BrokerState) (callerDom callerCapId targetDom req : Nat) (deleg : Cap)
    (hfresh : ∀ c ∈ st.caps, c.capId < st.nextCapId)
    (hdel : brokerDelegate st callerDom callerCapId targetDom req = some (deleg, st')) :
    lookupCap st'.caps deleg.capId = some deleg ∧
    ∀ c ∈ st'.caps, c.capId < st'.nextCapId := by
  unfold brokerDelegate at hdel
  cases hl : lookupCap st.caps callerCapId with
  | none => rw [hl] at hdel; contradiction
  | some callerCap =>
    rw [hl] at hdel
    dsimp only at hdel
    split at hdel
    · have hpair := Option.some.inj hdel
      have hdeleg : ({ capId := st.nextCapId, domainId := targetDom, objectId := callerCap.objectId, rights := req } : Cap) = deleg :=
        congrArg Prod.fst hpair
      have hst' := congrArg Prod.snd hpair
      subst hdeleg
      subst hst'
      constructor
      · simp [lookupCap]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Nat.lt_succ_self st.nextCapId
        · exact Nat.lt_trans (hfresh c hmem) (Nat.lt_succ_self st.nextCapId)
    · contradiction

theorem brace_immune_cve_2021_34527_multihop_transitivity
    (st st' : BrokerState) (startCap finalCap : Cap) (hops : List (Nat × Nat))
    (hlStart : lookupCap st.caps startCap.capId = some startCap)
    (hchain : execDelegateChain st startCap hops = some (finalCap, st')) :
    rightsSubsetProp finalCap.rights startCap.rights ∧
    finalCap.objectId = startCap.objectId := by
  induction hops generalizing st startCap with
  | nil =>
    simp only [execDelegateChain, Option.some.injEq, Prod.mk.injEq] at hchain
    rcases hchain with ⟨rfl, _⟩
    exact ⟨rightsSubsetProp_refl _, rfl⟩
  | cons hop rest ih =>
    rcases hop with ⟨targetDom, reqRights⟩
    simp only [execDelegateChain] at hchain
    cases hdel : brokerDelegate st startCap.domainId startCap.capId targetDom reqRights with
    | none =>
      rw [hdel] at hchain
      contradiction
    | some pair =>
      rcases pair with ⟨nextCap, stMid⟩
      rw [hdel] at hchain
      have hlNext : lookupCap stMid.caps nextCap.capId = some nextCap := by
        unfold brokerDelegate at hdel
        rw [hlStart] at hdel
        dsimp only at hdel
        split at hdel
        · have hpair := Option.some.inj hdel
          have hdeleg : ({ capId := st.nextCapId, domainId := targetDom, objectId := startCap.objectId, rights := reqRights } : Cap) = nextCap :=
            congrArg Prod.fst hpair
          have hstMid := congrArg Prod.snd hpair
          subst hdeleg
          subst hstMid
          simp [lookupCap]
        · contradiction
      rcases brace_immune_cve_2021_34527_attenuated_delegation st stMid startCap.domainId startCap.capId targetDom reqRights nextCap hdel with
        ⟨callerCap, hl, _, _, hobj, _, _, hsub, _, _, _⟩
      rw [hlStart] at hl
      have hcapEq : startCap = callerCap := Option.some.inj hl
      subst hcapEq
      have hrest := ih stMid nextCap hlNext hchain
      exact ⟨rightsSubsetProp_trans finalCap.rights nextCap.rights startCap.rights hrest.1 hsub, hrest.2.trans hobj⟩

theorem brace_immune_cve_2021_34527_multihop_no_bit_minting
    (st st' : BrokerState) (startCap finalCap : Cap) (hops : List (Nat × Nat))
    (hlStart : lookupCap st.caps startCap.capId = some startCap)
    (hchain : execDelegateChain st startCap hops = some (finalCap, st'))
    (b : Nat) (habsent : startCap.rights.testBit b = false) :
    finalCap.rights.testBit b = false := by
  have hsub := (brace_immune_cve_2021_34527_multihop_transitivity st st' startCap finalCap hops hlStart hchain).1
  cases hf : finalCap.rights.testBit b
  · rfl
  · have ht := hsub b hf
    rw [habsent] at ht
    contradiction

theorem brace_immune_cve_2021_34527_multihop_inductive
    (st : BrokerState) (c0 cFinal : Cap) (hchain : DelegationChain st c0 cFinal) :
    rightsSubsetProp cFinal.rights c0.rights ∧ cFinal.objectId = c0.objectId := by
  induction hchain with
  | refl _ c =>
    exact ⟨rightsSubsetProp_refl c.rights, rfl⟩
  | step st1 st2 c0 c1 c2 callerDom callerCapId targetDom req _ hdel hmatch ih =>
    rcases brace_immune_cve_2021_34527_attenuated_delegation st1 st2 callerDom callerCapId targetDom req c2 hdel with
      ⟨cap, hl, _, _, hobj, _, _, hsub, _, _, _⟩
    rw [hmatch] at hl
    have heq : c1 = cap := Option.some.inj hl
    subst heq
    exact ⟨rightsSubsetProp_trans c2.rights c1.rights c0.rights hsub ih.1, hobj.trans ih.2⟩

theorem brace_immune_cve_2021_34527_printnightmare_witness_rejected :
    let callerCap : Cap := { capId := 1, domainId := 10, objectId := 99, rights := 0x01 }
    let st : BrokerState := { caps := [callerCap], brokerDomainId := 0, brokerOwnRights := 0xFF, nextCapId := 2 }
    brokerDelegate st 10 1 10 0xFF = none := by
  decide

def el0UserLimit64 : BitVec 64 := 0x0001000000000000#64
def kernelHigherHalfBase64 : BitVec 64 := 0xFFFF800000000000#64

def afdNaiveCheck64 (addr len : BitVec 64) : Bool :=
  (addr + len) < el0UserLimit64

def el0RangeValid64 (addr len : BitVec 64) : Bool :=
  decide (addr < el0UserLimit64) && decide (len ≤ el0UserLimit64 - addr)

def checkedPoolSizeBv32 (count elemSize hdr : BitVec 32) : Option (BitVec 32) :=
  if elemSize != 0#32 && hdr ≤ 0xFFFFFFFF#32 && count ≤ (0xFFFFFFFF#32 - hdr) / elemSize then
    some (count * elemSize + hdr)
  else
    none

def checkedPoolSizeBv64 (count elemSize hdr : BitVec 64) : Option (BitVec 64) :=
  if elemSize != 0#64 && hdr ≤ 0xFFFFFFFFFFFFFFFF#64 && count ≤ (0xFFFFFFFFFFFFFFFF#64 - hdr) / elemSize then
    some (count * elemSize + hdr)
  else
    none

theorem brace_immune_cve_2023_28218_bv64_no_wrap (addr len : BitVec 64)
    (h : el0RangeValid64 addr len = true) :
    addr.toNat < el0UserLimit64.toNat ∧
    addr.toNat + len.toNat ≤ el0UserLimit64.toNat ∧
    (addr + len).toNat = addr.toNat + len.toNat ∧
    (addr + len) < kernelHigherHalfBase64 := by
  unfold el0RangeValid64 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨ha, hl⟩
  change addr.toNat < el0UserLimit64.toNat at ha
  have hsub : (el0UserLimit64 - addr).toNat = el0UserLimit64.toNat - addr.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_of_lt ha)]
  change len.toNat ≤ (el0UserLimit64 - addr).toNat at hl
  rw [hsub] at hl
  have hlim : el0UserLimit64.toNat = 0x0001000000000000 := by decide
  have hkern : kernelHigherHalfBase64.toNat = 0xFFFF800000000000 := by decide
  have hsum : addr.toNat + len.toNat ≤ el0UserLimit64.toNat := by omega
  have hlt264 : addr.toNat + len.toNat < 2 ^ 64 := by omega
  have hadd : (addr + len).toNat = addr.toNat + len.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt264]
  refine ⟨ha, hsum, hadd, ?_⟩
  change (addr + len).toNat < kernelHigherHalfBase64.toNat
  omega

theorem brace_immune_cve_2023_28218_bv64_rejects_naive_wrap_witness :
    let addr : BitVec 64 := 0xFFFFFFFFFFFFF000#64
    let len : BitVec 64 := 0x2000#64
    afdNaiveCheck64 addr len = true ∧ el0RangeValid64 addr len = false := by
  decide

theorem brace_immune_cve_2015_0057_bv32_rejects_wrap_witness :
    let count : BitVec 32 := 0x10000001#32
    let elemSize : BitVec 32 := 16#32
    let hdr : BitVec 32 := 16#32
    count * elemSize + hdr = 32#32 ∧ checkedPoolSizeBv32 count elemSize hdr = none := by
  decide

theorem brace_immune_cve_2015_0057_bv64_rejects_wrap_witness :
    let count : BitVec 64 := 0x1000000000000001#64
    let elemSize : BitVec 64 := 16#64
    let hdr : BitVec 64 := 16#64
    count * elemSize + hdr = 32#64 ∧ checkedPoolSizeBv64 count elemSize hdr = none := by
  decide

theorem brace_immune_cve_2021_1732_stepEl0Gui_callback_exploit_rejected :
    let cap0 : El1CapEntry := { capId := 1, domainId := 10, objectId := 55, rights := 0x03, isSystem := false }
    let st0 : BraceGuiState := {
      surfaces := [{ surfaceId := 1, ownerDom := 10, width := 64, height := 64, fbOffset := 0, dirty := false, pixelWord := 0 }]
      domains := [{ domainId := 10, isPrivileged := false, el0CredHint := 0 }]
      cspace := [cap0]
      nextCapId := 2
      shellDomainId := 1
    }
    let st1 := stepEl0Gui st0 (El0GuiOp.userCallbackTrap 10 10 1 55 0xFF true true)
    let st2 := stepEl0Gui st1 (El0GuiOp.blitPixel 10 1 4096 0xDEAD)
    st1.cspace = st0.cspace ∧
    ¬ hasSystemAuthority st2 10 ∧
    ¬ isDomainPrivileged st2 10 ∧
    st2.surfaces = st0.surfaces := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro ⟨c, hc, _, hsys⟩
    simp [stepEl0Gui, applyCspaceOp, handleEl0CallbackTrap] at hc
    rcases hc with rfl
    simp at hsys
  · intro ⟨d, hd, _, hpriv⟩
    simp [stepEl0Gui, applyDomainHintOp] at hd
    rcases hd with rfl
    simp at hpriv
  · simp [stepEl0Gui, applySurfaceOp]

end BraceCve
