import BraceWholeOs.WholeOsStateAndOps

set_option autoImplicit false

namespace BraceWholeOs

theorem prot_isWx_clear_w (p : ProtFlags) : ({ p with w := false }).isWx = false := by
  cases p
  simp [ProtFlags.isWx]

theorem prot_within_clear_w (p q : ProtFlags) (h : p.within q = true) :
    ({ p with w := false }).within q = true := by
  cases p; cases q
  simp only [ProtFlags.within, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  exact ⟨⟨h.1.1, Or.inl trivial⟩, h.2⟩

theorem prot_isWx_set_w_of_not_x (p : ProtFlags) (hx : p.x = false) :
    ({ p with w := true }).isWx = false := by
  cases p
  simp only [ProtFlags.isWx] at *
  simp_all

theorem prot_within_set_w (p q : ProtFlags) (h : p.within q = true) (hw : q.w = true) :
    ({ p with w := true }).within q = true := by
  cases p; cases q
  simp only [ProtFlags.within, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  exact ⟨⟨h.1.1, Or.inr hw⟩, h.2⟩

theorem inCapSubtree_active_fuel_bound (s : WholeOsState) (hinv : invCapSafety s)
    (rootIdx rootGen : Nat) :
    ∀ fuel idx,
      (s.caps idx).active = true ->
      inCapSubtree s.caps rootIdx rootGen fuel idx = true ->
      ∀ fuel', (s.caps idx).gen ≤ fuel' ->
        inCapSubtree s.caps rootIdx rootGen fuel' idx = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx _ hsub fuel' _
    simp only [inCapSubtree, Bool.and_eq_true, beq_iff_eq] at hsub
    rcases hsub with ⟨rfl, hgen⟩
    exact inCapSubtree_self s.caps idx rootGen fuel' hgen
  | succ f ih =>
    intro idx hact hsub fuel' hle
    simp only [inCapSubtree] at hsub
    by_cases hroot : ((idx == rootIdx) && ((s.caps idx).gen == rootGen)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hroot
      rcases hroot with ⟨rfl, hgen⟩
      exact inCapSubtree_self s.caps idx rootGen fuel' hgen
    · simp only [hroot, Bool.false_eq_true, ↓reduceIte] at hsub
      by_cases hstop : (((s.caps idx).parentSlot == idx) || !((s.caps (s.caps idx).parentSlot).gen == (s.caps idx).parentGen)) = true
      · simp [hstop] at hsub
      · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hsub
        have hne_par : (s.caps idx).parentSlot ≠ idx := by
          intro heq
          simp [heq] at hstop
        rcases hinv idx hact with ⟨_, _, hpar⟩
        rcases hpar hne_par with ⟨hpact, hpg, hplt, _⟩
        cases fuel' with
        | zero => omega
        | succ f2 =>
          have hp_le : (s.caps (s.caps idx).parentSlot).gen ≤ f2 := by omega
          exact inCapSubtree_parent s.caps rootIdx rootGen f2 idx hne_par hpg
            (ih (s.caps idx).parentSlot hpact hsub f2 hp_le)

theorem invCapSafety_revoke (s : WholeOsState) (parentIdx : Nat)
    (hinv : invCapSafety s) :
    invCapSafety { s with
      caps := fun i =>
        if inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen i then
          { s.caps i with active := false }
        else
          s.caps i
      auditCounter := s.auditCounter + 1 } := by
  intro i hact
  dsimp only at hact ⊢
  by_cases hi : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen i = true
  · simp [hi] at hact
  · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hact ⊢
    rcases hinv i hact with ⟨hgen, hwx, hpar⟩
    refine ⟨hgen, hwx, ?_⟩
    intro hne
    rcases hpar hne with ⟨hpact, hpg, hplt, hrm⟩
    have hnot_par : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen (s.caps i).parentSlot = false := by
      cases hp_in : inCapSubtree s.caps parentIdx (s.caps parentIdx).gen s.nextGen (s.caps i).parentSlot
      · rfl
      · exfalso
        have hnext_pos : 0 < s.nextGen := by omega
        cases hn : s.nextGen with
        | zero => omega
        | succ k =>
          rw [hn] at hgen hp_in hi
          have hpk : (s.caps (s.caps i).parentSlot).gen ≤ k := by omega
          have hsub_k := inCapSubtree_active_fuel_bound s hinv parentIdx (s.caps parentIdx).gen
            (k + 1) (s.caps i).parentSlot hpact hp_in k hpk
          have hi_in := inCapSubtree_parent s.caps parentIdx (s.caps parentIdx).gen k i hne hpg hsub_k
          rw [hi_in] at hi
          exact hi rfl
    simp [hnot_par, hpact, hpg, hrm]
    rw [← hpg]
    exact hplt

theorem invBinderLiveness_clearService (s : WholeOsState) (svc : Nat)
    (h : invBinderLiveness s) :
    ∀ pId p, clearParcelsForService s.binderParcels svc pId = some p ->
      p.delivered = false ->
      updateFn s.serviceAlive svc false p.targetService = true ∧
      (s.slots p.payloadSlot).allocated = true := by
  intro pId p hp hnd
  cases hraw : s.binderParcels pId with
  | none =>
    simp [clearParcelsForService, hraw] at hp
  | some q =>
    by_cases hsvc : q.targetService = svc
    · simp [clearParcelsForService, hraw, hsvc] at hp
    · simp [clearParcelsForService, hraw, hsvc] at hp
      subst hp
      rcases h pId q hraw hnd with ⟨hsa, ha⟩
      exact ⟨by simp [updateFn, hsvc, hsa], ha⟩

theorem invBinderLiveness_clearSlot_and_update (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invBinderLiveness s) :
    ∀ pId p, clearParcelsForSlot s.binderParcels slot pId = some p ->
      p.delivered = false ->
      s.serviceAlive p.targetService = true ∧
      (updateFn s.slots slot ms p.payloadSlot).allocated = true := by
  intro pId p hp hnd
  cases hraw : s.binderParcels pId with
  | none =>
    simp [clearParcelsForSlot, hraw] at hp
  | some q =>
    by_cases hslot : q.payloadSlot = slot
    · simp [clearParcelsForSlot, hraw, hslot] at hp
    · simp [clearParcelsForSlot, hraw, hslot] at hp
      subst hp
      rcases h pId q hraw hnd with ⟨hsa, ha⟩
      exact ⟨hsa, by simp [updateFn, hslot, ha]⟩

theorem invBinderLiveness_update_slot_allocated (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invBinderLiveness s) (halloc : ms.allocated = true) :
    ∀ pId p, s.binderParcels pId = some p -> p.delivered = false ->
      s.serviceAlive p.targetService = true ∧
      (updateFn s.slots slot ms p.payloadSlot).allocated = true := by
  intro pId p hp hnd
  rcases h pId p hp hnd with ⟨hsa, ha⟩
  refine ⟨hsa, ?_⟩
  by_cases hs : p.payloadSlot = slot
  · simp [updateFn, hs, halloc]
  · simp [updateFn, hs, ha]

theorem invMemWxAndMaxProt_update_slot (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invMemWxAndMaxProt s)
    (h1 : ms.prot.isWx = false) (h2 : ms.maxProt.isWx = false)
    (h3 : ms.prot.within ms.maxProt = true) :
    ∀ i, (updateFn s.slots slot ms i).prot.isWx = false ∧
      (updateFn s.slots slot ms i).maxProt.isWx = false ∧
      (updateFn s.slots slot ms i).prot.within (updateFn s.slots slot ms i).maxProt = true := by
  intro i
  by_cases hi : i = slot
  · simp [updateFn, hi, h1, h2, h3]
  · simp [updateFn, hi, h i]

theorem invDmaSmmuIsolation_update_slot_nodma (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invDmaSmmuIsolation s) (hdma : ms.inFlightDma = false) :
    ∀ i, (updateFn s.slots slot ms i).inFlightDma = true ->
      (updateFn s.slots slot ms i).allocated = true ∧
      (updateFn s.slots slot ms i).dmaStreamId > 0 ∧
      s.smmuBypassDisabled = true := by
  intro i hi_dma
  by_cases hi : i = slot
  · simp [updateFn, hi, hdma] at hi_dma
  · simp only [updateFn, hi, ↓reduceIte] at hi_dma ⊢
    exact h i hi_dma

theorem invDmaSmmuIsolation_update_slot_smmu (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invDmaSmmuIsolation s)
    (hsmmu : s.smmuBypassDisabled = true)
    (halloc : ms.allocated = true)
    (hsid : ms.inFlightDma = true -> ms.dmaStreamId > 0) :
    ∀ i, (updateFn s.slots slot ms i).inFlightDma = true ->
      (updateFn s.slots slot ms i).allocated = true ∧
      (updateFn s.slots slot ms i).dmaStreamId > 0 ∧
      s.smmuBypassDisabled = true := by
  intro i hi_dma
  by_cases hi : i = slot
  · simp only [updateFn, hi, ↓reduceIte] at hi_dma ⊢
    exact ⟨halloc, hsid hi_dma, hsmmu⟩
  · simp only [updateFn, hi, ↓reduceIte] at hi_dma ⊢
    exact h i hi_dma

theorem invZeroedFreeMemory_update_slot_alloc (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invZeroedFreeMemory s) (halloc : ms.allocated = true) :
    (∀ i, (updateFn s.slots slot ms i).allocated = false ->
      (updateFn s.slots slot ms i).zeroed = true ∧ (updateFn s.slots slot ms i).secretTag = 0) ∧
    (s.pipeOpen = false ->
      s.pipeBufZeroed = true ∧ s.pipeUnread = 0 ∧ s.pipeSecretTag = 0) := by
  constructor
  · intro i hi_free
    by_cases hi : i = slot
    · simp [updateFn, hi, halloc] at hi_free
    · simp only [updateFn, hi, ↓reduceIte] at hi_free ⊢
      exact h.1 i hi_free
  · exact h.2

theorem invZeroedFreeMemory_update_slot_empty (s : WholeOsState) (slot : Nat)
    (h : invZeroedFreeMemory s) :
    (∀ i, (updateFn s.slots slot emptyMemSlot i).allocated = false ->
      (updateFn s.slots slot emptyMemSlot i).zeroed = true ∧
      (updateFn s.slots slot emptyMemSlot i).secretTag = 0) ∧
    (s.pipeOpen = false ->
      s.pipeBufZeroed = true ∧ s.pipeUnread = 0 ∧ s.pipeSecretTag = 0) := by
  constructor
  · intro i hi_free
    by_cases hi : i = slot
    · simp [updateFn, hi, emptyMemSlot]
    · simp only [updateFn, hi, ↓reduceIte] at hi_free ⊢
      exact h.1 i hi_free
  · exact h.2

theorem invZeroedFreeMemory_update_slot_same_alloc (s : WholeOsState) (slot : Nat) (ms : MemSlot)
    (h : invZeroedFreeMemory s) (halloc : ms.allocated = (s.slots slot).allocated)
    (hfree_eq : (s.slots slot).allocated = false -> ms.zeroed = true ∧ ms.secretTag = 0) :
    (∀ i, (updateFn s.slots slot ms i).allocated = false ->
      (updateFn s.slots slot ms i).zeroed = true ∧ (updateFn s.slots slot ms i).secretTag = 0) ∧
    (s.pipeOpen = false ->
      s.pipeBufZeroed = true ∧ s.pipeUnread = 0 ∧ s.pipeSecretTag = 0) := by
  constructor
  · intro i hi_free
    by_cases hi : i = slot
    · simp only [updateFn, hi, ↓reduceIte] at hi_free ⊢
      rw [halloc] at hi_free
      exact hfree_eq hi_free
    · simp only [updateFn, hi, ↓reduceIte] at hi_free ⊢
      exact h.1 i hi_free
  · exact h.2

theorem inv_audit_bump (s : WholeOsState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv { s with auditCounter := s.auditCounter + 1 } := h

theorem invLazyFpNeon_switchForegroundCleanFp (s : WholeOsState) (targetDomain : DomainId)
    (h : invLazyFpNeon s) :
    invLazyFpNeon (switchForegroundCleanFp s targetDomain) := by
  rcases h with ⟨hzen, hfpen, hfpenOwn, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
  unfold switchForegroundCleanFp
  by_cases hcross : (s.fpOwnerValid && s.fpOwnerDomain != targetDomain) = true
  · simp only [hcross, ↓reduceIte]
    refine ⟨rfl, Or.inl rfl, (fun hc => by cases hc), (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl),
      (fun hv => by cases hv), ?_, ?_⟩
    · intro i _
      by_cases hi : i = s.fpOwnerSlot
      · subst hi; simp [updateFn]
      · simp only [updateFn, hi, ↓reduceIte]
        exact hotherMig i (Or.inr hi)
    · intro i
      by_cases hi : i = s.fpOwnerSlot
      · subst hi
        simp only [updateFn, ↓reduceIte]
        rcases hbankClean s.fpOwnerSlot with ⟨hc1, hc2, _⟩
        exact ⟨hc1, hc2, fun hz => hhwZ hz⟩
      · simp only [updateFn, hi, ↓reduceIte]
        exact hbankClean i
  · simp only [hcross, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, Or.inl rfl, (fun hc => by cases hc), hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩

theorem halClaimBoardMmio_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (mask : BitVec 64) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.halClaimBoardMmio mask)).2 := by
  simp only [stepWholeOs, stepHalOp]
  split
  · exact h
  · exact h

theorem halSubregionMmio_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (parentMask subMask : BitVec 64) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.halSubregionMmio parentMask subMask)).2 := by
  simp only [stepWholeOs, stepHalOp]
  split
  · exact h
  · exact h

theorem halClaimDmaRegion_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot streamId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.halClaimDmaRegion slot streamId)).2 := by
  simp only [stepWholeOs, stepHalOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 (h2 slot).1 (h2 slot).2.1 (h2 slot).2.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1.1.2
    · exact invDmaSmmuIsolation_update_slot_smmu s slot _ h5 hc.2 hc.1.1.1.2 (fun _ => hc.1.2)
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1.1.2
  · exact h

theorem halDmaIo_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot streamId epoch : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.halDmaIo slot streamId epoch)).2 := by
  simp only [stepWholeOs, stepHalOp]
  split
  · exact h
  · exact h

theorem halCacheMaint_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.halCacheMaint slot)).2 := by
  simp only [stepWholeOs, stepHalOp]
  split
  · exact h
  · exact h

theorem halEnforceSctlr_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (wxn spanZero smmuBypassOff : Bool) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.halEnforceSctlr wxn spanZero smmuBypassOff)).2 := by
  simp only [stepWholeOs, stepHalOp]
  split
  · rcases h with ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨⟨rfl, rfl, rfl⟩, h2, h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12, h13⟩
    intro i hi
    exact ⟨(h5 i hi).1, (h5 i hi).2.1, rfl⟩
  · exact h

theorem halCpacrFpControl_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (fpen zen : Nat) (fpcrClean fpsrClean : Bool) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.halCpacrFpControl fpen zen fpcrClean fpsrClean)).2 := by
  simp only [stepWholeOs, stepHalOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    rcases h13 with ⟨_, _, _, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      rfl, hc.1.1.1.2, ?_, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
    intro hf3
    rcases hc.2 with hne | ⟨hv, hd⟩
    · exact absurd hf3 hne
    · exact ⟨hv, hd⟩
  · exact h

theorem kernAllocSlab_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (owner : DomainId) (secretTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernAllocSlab slot owner secretTag)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 prot_isWx_rw prot_isWx_rw (prot_within_refl ProtFlags.rw)
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 rfl
    · exact invDmaSmmuIsolation_update_slot_nodma s slot _ h5 rfl
    · exact invBinderLiveness_clearSlot_and_update s slot _ h6
  · exact h

theorem kernFreeSlab_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernFreeSlab slot)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot emptyMemSlot h2 prot_isWx_none prot_isWx_none (prot_within_refl ProtFlags.none)
    · exact invZeroedFreeMemory_update_slot_empty s slot h3
    · exact invDmaSmmuIsolation_update_slot_nodma s slot emptyMemSlot h5 rfl
    · exact invBinderLiveness_clearSlot_and_update s slot emptyMemSlot h6
  · exact h

theorem kernReallocSlab_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (newOwner : DomainId) (newSecretTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernReallocSlab slot newOwner newSecretTag)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 prot_isWx_rw prot_isWx_rw (prot_within_refl ProtFlags.rw)
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 rfl
    · exact invDmaSmmuIsolation_update_slot_nodma s slot _ h5 rfl
    · exact invBinderLiveness_clearSlot_and_update s slot _ h6
  · exact h

theorem kernDrainRemoteSlab_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (owner : DomainId) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernDrainRemoteSlab slot owner)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot emptyMemSlot h2 prot_isWx_none prot_isWx_none (prot_within_refl ProtFlags.none)
    · exact invZeroedFreeMemory_update_slot_empty s slot h3
    · exact invDmaSmmuIsolation_update_slot_nodma s slot emptyMemSlot h5 rfl
    · exact invBinderLiveness_clearSlot_and_update s slot emptyMemSlot h6
  · exact h

theorem kernMintCap_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (capIdx slot : Nat) (target : DomainId) (rightsMask : Nat) (maxProtWx : Bool)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernMintCap capIdx slot target rightsMask maxProtWx)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    intro i hi
    dsimp only at hi ⊢
    by_cases heq : i = capIdx
    · simp only [updateFn, heq, ↓reduceIte]
      refine ⟨Nat.lt_succ_self s.nextGen, trivial, ?_⟩
      intro hne
      exact absurd rfl hne
    · simp only [updateFn, heq, ↓reduceIte] at hi ⊢
      rcases h4 i hi with ⟨hgen, hwx, hpar⟩
      refine ⟨Nat.lt_succ_of_lt hgen, hwx, ?_⟩
      intro hne
      rcases hpar hne with ⟨hpact, hpg, hplt, hrm⟩
      have hpar_ne : (s.caps i).parentSlot ≠ capIdx := by
        intro hpeq
        rw [hpeq, hc.1.2] at hpact
        cases hpact
      simp only [hpar_ne, ↓reduceIte]
      exact ⟨hpact, hpg, hplt, hrm⟩
  · exact h

theorem kernDeriveCap_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (parentIdx childIdx rightsMask : Nat) (maxProtWx : Bool)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernDeriveCap parentIdx childIdx rightsMask maxProtWx)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hp_act : (s.caps parentIdx).active = true := hc.1.1.1.1.1
    have hc_inact : (s.caps childIdx).active = false := hc.1.1.1.1.2
    have hpc_ne : parentIdx ≠ childIdx := hc.1.1.1.2
    have hrm_eq : (rightsMask &&& (s.caps parentIdx).rightsMask) = rightsMask := hc.1.2
    intro i hi
    dsimp only at hi ⊢
    by_cases heq : i = childIdx
    · simp only [updateFn, heq, ↓reduceIte]
      refine ⟨Nat.lt_succ_self s.nextGen, trivial, ?_⟩
      intro _
      simp only [hpc_ne, ↓reduceIte]
      exact ⟨hp_act, trivial, (h4 parentIdx hp_act).1, hrm_eq⟩
    · simp only [updateFn, heq, ↓reduceIte] at hi ⊢
      rcases h4 i hi with ⟨hgen, hwx, hpar⟩
      refine ⟨Nat.lt_succ_of_lt hgen, hwx, ?_⟩
      intro hne
      rcases hpar hne with ⟨hpact, hpg, hplt, hrm⟩
      have hpar_ne : (s.caps i).parentSlot ≠ childIdx := by
        intro hpeq
        rw [hpeq, hc_inact] at hpact
        cases hpact
      simp only [hpar_ne, ↓reduceIte]
      exact ⟨hpact, hpg, hplt, hrm⟩
  · exact h

theorem kernRevokeCapSubtree_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (parentIdx childIdx : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernRevokeCapSubtree parentIdx childIdx)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, invCapSafety_revoke s parentIdx h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · exact h

theorem kernMapPte_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (prot : ProtFlags) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernMapPte slot prot)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 hc.1.2 (h2 slot).2.1 hc.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1.2
    · exact invDmaSmmuIsolation_update_slot_smmu s slot _ h5 h1.2.2 hc.1.1.2 (fun hd => (h5 slot hd).2.1)
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1.2
  · exact h

theorem kernBreakPte_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernBreakPte slot)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 prot_isWx_none (h2 slot).2.1 (prot_within_none _)
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.2
    · exact invDmaSmmuIsolation_update_slot_smmu s slot _ h5 h1.2.2 hc.2 (fun hd => (h5 slot hd).2.1)
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.2
  · exact h

theorem kernDmaSubmit_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot streamId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernDmaSubmit slot streamId)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 (h2 slot).1 (h2 slot).2.1 (h2 slot).2.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1.1.2
    · exact invDmaSmmuIsolation_update_slot_smmu s slot _ h5 hc.2 hc.1.1.1.2 (fun _ => hc.1.2)
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1.1.2
  · exact h

theorem kernDmaComplete_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot streamId epoch : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernDmaComplete slot streamId epoch)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 (h2 slot).1 (h2 slot).2.1 (h2 slot).2.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1.1.2
    · exact invDmaSmmuIsolation_update_slot_nodma s slot _ h5 rfl
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1.1.2
  · exact h

theorem kernContextSwitch_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (targetDomain : DomainId) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernContextSwitch targetDomain)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hfg : (switchForegroundCleanFp s targetDomain).foregroundDomain = targetDomain := by
      unfold switchForegroundCleanFp
      split <;> rfl
    have h11' : invUiPrivacyAndPocket { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      refine ⟨?_, ?_, ?_⟩
      · have h11_1 := h11.1
        unfold switchForegroundCleanFp at *
        split <;> exact h11_1
      · intro hpl
        have : (switchForegroundCleanFp s targetDomain).privateSpaceLocked = s.privateSpaceLocked := by
          unfold switchForegroundCleanFp; split <;> rfl
        have hps : (switchForegroundCleanFp s targetDomain).privateSpaceDomain = s.privateSpaceDomain := by
          unfold switchForegroundCleanFp; split <;> rfl
        dsimp only at hpl ⊢
        rw [this] at hpl
        rw [hfg, hps]
        rcases hc.2 with hf | hne
        · rw [hpl] at hf; cases hf
        · exact hne
      · have h11_3 := h11.2.2
        unfold switchForegroundCleanFp at *
        split <;> exact h11_3
    have h13' : invLazyFpNeon { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      simpa [invLazyFpNeon] using invLazyFpNeon_switchForegroundCleanFp s targetDomain h13
    have hrest :
        invHwHardening { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invMemWxAndMaxProt { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invZeroedFreeMemory { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invCapSafety { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invDmaSmmuIsolation { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invBinderLiveness { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invCnsa2Only { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invVaultKeystore { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invTlsAndPkg { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invPlatformBoot { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invWebviewAndA11y { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      unfold switchForegroundCleanFp
      split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12⟩
    exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.2.2.2.1, h11', hrest.2.2.2.2.2.2.2.2.2.2, h13'⟩
  · exact h

theorem kernResetDomain_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (targetDomain : DomainId) (slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernResetDomain targetDomain slot)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, ?_⟩
    · exact invMemWxAndMaxProt_update_slot s slot emptyMemSlot h2 prot_isWx_none prot_isWx_none (prot_within_refl ProtFlags.none)
    · exact invZeroedFreeMemory_update_slot_empty s slot h3
    · exact invDmaSmmuIsolation_update_slot_nodma s slot emptyMemSlot h5 rfl
    · exact invBinderLiveness_clearSlot_and_update s slot emptyMemSlot h6
    · rcases h13 with ⟨_, hfpen, hfpenOwn, hnoOwn, hhwZ, hownBank, hotherMig, hbankClean⟩
      by_cases hclr : (s.fpOwnerValid && (s.fpOwnerDomain == targetDomain || s.fpOwnerSlot == slot)) = true
      · simp only [hclr, ↓reduceIte]
        refine ⟨rfl, Or.inl rfl, (fun hc => by cases hc), (fun _ => ⟨rfl, rfl⟩), (fun _ => rfl),
          (fun hv => by cases hv), ?_, ?_⟩
        · intro i _
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]
            by_cases hio : i = s.fpOwnerSlot
            · subst hio; simp [emptyFpBankEntry]
            · simp only [hio, ↓reduceIte]
              exact hotherMig i (Or.inr hio)
        · intro i
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]
            by_cases hio : i = s.fpOwnerSlot
            · subst hio; simp [emptyFpBankEntry]
            · simp only [hio, ↓reduceIte]
              exact hbankClean i
      · simp only [hclr, Bool.false_eq_true, ↓reduceIte]
        have hne_slot : s.fpOwnerValid = true → s.fpOwnerSlot ≠ slot := by
          intro hv heq
          simp [hv, heq] at hclr
        refine ⟨rfl, hfpen, hfpenOwn, hnoOwn, hhwZ, ?_, ?_, ?_⟩
        · intro hv
          simp only [updateFn, hne_slot hv, ↓reduceIte]
          exact hownBank hv
        · intro i hi
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]
            exact hotherMig i hi
        · intro i
          by_cases his : i = slot
          · subst his; simp [updateFn, emptyFpBankEntry]
          · simp only [updateFn, his, ↓reduceIte]
            exact hbankClean i
  · exact h

theorem kernEl0FpTrap_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (issValid : Bool) (newSecretTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.kernEl0FpTrap slot issValid newSecretTag)).2 := by
  simp only [stepWholeOs, stepKernOp]
  split
  · rename_i hc
    dsimp only
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    rcases h13 with ⟨_, _, _, _, hhwZ, _, hotherMig, hbankClean⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
    refine ⟨rfl, Or.inr rfl, (fun _ => ⟨rfl, rfl⟩), (fun hf => by cases hf), ?_, ?_, ?_, ?_⟩
    · intro hz
      simp only [beq_iff_eq] at hz
      exact hz
    · intro _
      simp [updateFn]
    · intro i hi
      rcases hi with hf | hne
      · cases hf
      · dsimp only at hne
        simp only [updateFn, hne, ↓reduceIte]
        by_cases hflush : (s.fpOwnerValid && s.fpOwnerSlot != slot) = true
        · simp only [hflush, ↓reduceIte]
          by_cases hio : i = s.fpOwnerSlot
          · subst hio; simp [updateFn]
          · simp only [updateFn, hio, ↓reduceIte]
            exact hotherMig i (Or.inr hio)
        · simp only [hflush, Bool.false_eq_true, ↓reduceIte]
          have hnot_old : s.fpOwnerValid = false ∨ i ≠ s.fpOwnerSlot := by
            cases hv : s.fpOwnerValid
            · exact Or.inl rfl
            · right
              intro heq
              subst heq
              simp [hv] at hflush
              exact hne hflush
          exact hotherMig i hnot_old
    · intro i
      by_cases his : i = slot
      · subst his
        simp only [updateFn, ↓reduceIte, beq_iff_eq]
        exact ⟨trivial, trivial, fun hz => hz⟩
      · simp only [updateFn, his, ↓reduceIte]
        by_cases hflush : (s.fpOwnerValid && s.fpOwnerSlot != slot) = true
        · simp only [hflush, ↓reduceIte]
          by_cases hio : i = s.fpOwnerSlot
          · subst hio
            simp only [updateFn, ↓reduceIte]
            exact ⟨trivial, trivial, fun hz => hhwZ hz⟩
          · simp only [updateFn, hio, ↓reduceIte]
            exact hbankClean i
        · simp only [hflush, Bool.false_eq_true, ↓reduceIte]
          exact hbankClean i
  · exact h

theorem driverMmioIo_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (mask : BitVec 64) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.driverMmioIo mask)).2 := by
  simp only [stepWholeOs, stepDriverMobileOp]
  split
  · exact h
  · exact h

theorem driverDmaRingStep_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot streamId epoch : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.driverDmaRingStep slot streamId epoch)).2 := by
  simp only [stepWholeOs, stepDriverMobileOp]
  split
  · exact h
  · exact h

theorem mobileSmmuGrant_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot streamId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.mobileSmmuGrant slot streamId)).2 := by
  simp only [stepWholeOs, stepDriverMobileOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 (h2 slot).1 (h2 slot).2.1 (h2 slot).2.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1.1.2
    · exact invDmaSmmuIsolation_update_slot_smmu s slot _ h5 hc.2 hc.1.1.1.2 (fun _ => hc.1.2)
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1.1.2
  · exact h

theorem mobileDmaTransfer_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot streamId epoch : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.mobileDmaTransfer slot streamId epoch)).2 := by
  simp only [stepWholeOs, stepDriverMobileOp]
  split
  · exact h
  · exact h

theorem linuxMmap_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (prot maxProt : ProtFlags) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.linuxMmap slot prot maxProt)).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 hc.1.1.2 hc.1.2 hc.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 rfl
    · exact invDmaSmmuIsolation_update_slot_nodma s slot _ h5 rfl
    · exact invBinderLiveness_clearSlot_and_update s slot _ h6
  · exact h

theorem linuxMprotect_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (newProt : ProtFlags) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.linuxMprotect slot newProt)).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 hc.1.2 (h2 slot).2.1 hc.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1.1
    · exact invDmaSmmuIsolation_update_slot_smmu s slot _ h5 h1.2.2 hc.1.1.1 (fun hd => (h5 slot hd).2.1)
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1.1
  · exact h

theorem linuxFork_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (srcSlot dstSlot : Nat) (childDomain : DomainId) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.linuxFork srcSlot dstSlot childDomain)).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hsrc_alloc : (s.slots srcSlot).allocated = true := hc.1.1.1.1.2
    have hro_wx : ({ (s.slots srcSlot).prot with w := false }).isWx = false :=
      prot_isWx_clear_w (s.slots srcSlot).prot
    have hro_within : ({ (s.slots srcSlot).prot with w := false }).within (s.slots srcSlot).maxProt = true :=
      prot_within_clear_w (s.slots srcSlot).prot (s.slots srcSlot).maxProt (h2 srcSlot).2.2
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · intro i
      dsimp only
      by_cases hd : i = dstSlot
      · simp only [updateFn, hd, ↓reduceIte]
        exact ⟨hro_wx, (h2 srcSlot).2.1, hro_within⟩
      · simp only [updateFn, hd, ↓reduceIte]
        by_cases hs : i = srcSlot
        · simp only [hs, ↓reduceIte]
          exact ⟨hro_wx, (h2 srcSlot).2.1, hro_within⟩
        · simp only [hs, ↓reduceIte]
          exact h2 i
    · constructor
      · intro i hi_free
        dsimp only at hi_free ⊢
        by_cases hd : i = dstSlot
        · simp only [updateFn, hd, ↓reduceIte] at hi_free
          cases hi_free
        · simp only [updateFn, hd, ↓reduceIte] at hi_free ⊢
          by_cases hs : i = srcSlot
          · simp only [hs, ↓reduceIte] at hi_free
            rw [hsrc_alloc] at hi_free
            cases hi_free
          · simp only [hs, ↓reduceIte] at hi_free ⊢
            exact h3.1 i hi_free
      · exact h3.2
    · intro i hi_dma
      dsimp only at hi_dma ⊢
      by_cases hd : i = dstSlot
      · simp only [updateFn, hd, ↓reduceIte] at hi_dma
        cases hi_dma
      · simp only [updateFn, hd, ↓reduceIte] at hi_dma ⊢
        by_cases hs : i = srcSlot
        · simp only [hs, ↓reduceIte] at hi_dma ⊢
          exact ⟨hsrc_alloc, (h5 srcSlot hi_dma).2.1, h1.2.2⟩
        · simp only [hs, ↓reduceIte] at hi_dma ⊢
          exact h5 i hi_dma
    · intro pId p hp hnd
      dsimp only at hp ⊢
      cases hraw : s.binderParcels pId with
      | none => simp [clearParcelsForSlot, hraw] at hp
      | some q =>
        by_cases hq_dst : q.payloadSlot = dstSlot
        · simp [clearParcelsForSlot, hraw, hq_dst] at hp
        · simp [clearParcelsForSlot, hraw, hq_dst] at hp
          subst hp
          rcases h6 pId q hraw hnd with ⟨hsa, ha⟩
          refine ⟨hsa, ?_⟩
          simp only [updateFn, hq_dst, ↓reduceIte]
          by_cases hq_src : q.payloadSlot = srcSlot
          · simp only [hq_src, ↓reduceIte]
            exact hsrc_alloc
          · simp only [hq_src, ↓reduceIte]
            exact ha
  · exact h

theorem linuxCowWriteFault_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.linuxCowWriteFault slot)).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have halloc : (s.slots slot).allocated = true := hc.1.1.1.1
    have hwx : ({ (s.slots slot).prot with w := true }).isWx = false :=
      prot_isWx_set_w_of_not_x (s.slots slot).prot hc.2
    have hwithin : ({ (s.slots slot).prot with w := true }).within (s.slots slot).maxProt = true :=
      prot_within_set_w (s.slots slot).prot (s.slots slot).maxProt (h2 slot).2.2 hc.1.2
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 hwx (h2 slot).2.1 hwithin
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 halloc
    · exact invDmaSmmuIsolation_update_slot_smmu s slot _ h5 h1.2.2 halloc (fun hd => (h5 slot hd).2.1)
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 halloc
  · exact h

theorem linuxPipeWrite_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (secretTag len : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.linuxPipeWrite secretTag len)).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, ⟨h3.1, ?_⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    intro hc
    cases hc
  · exact h

theorem linuxPipeRead_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (len : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.linuxPipeRead len)).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, ⟨h3.1, ?_⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    intro hclosed
    rw [hc.1.1] at hclosed
    cases hclosed
  · exact h

theorem linuxPipeClose_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx .linuxPipeClose).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, ⟨h3.1, fun _ => ⟨rfl, rfl, rfl⟩⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · exact h

theorem linuxSpliceCopy_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (dstSlot len : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.linuxSpliceCopy dstSlot len)).2 := by
  simp only [stepWholeOs, stepLinuxOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have hpipe : s.pipeOpen = true := hc.1.1.1.1.1.1.1
    have halloc : (s.slots dstSlot).allocated = true := hc.1.1.1.2
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s dstSlot _ h2 (h2 dstSlot).1 (h2 dstSlot).2.1 (h2 dstSlot).2.2
    · constructor
      · intro i hi_free
        dsimp only at hi_free ⊢
        by_cases heq : i = dstSlot
        · simp only [updateFn, heq, ↓reduceIte] at hi_free
          rw [halloc] at hi_free
          cases hi_free
        · simp only [updateFn, heq, ↓reduceIte] at hi_free ⊢
          exact h3.1 i hi_free
      · intro hclosed; rw [hpipe] at hclosed; cases hclosed
    · exact invDmaSmmuIsolation_update_slot_nodma s dstSlot _ h5 hc.2
    · exact invBinderLiveness_update_slot_allocated s dstSlot _ h6 halloc
  · exact h

theorem fsCowCommit_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot newSecretTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.fsCowCommit slot newSecretTag)).2 := by
  simp only [stepWholeOs, stepSysDexOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot _ h2 (h2 slot).1 (h2 slot).2.1 (h2 slot).2.2
    · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1
    · exact invDmaSmmuIsolation_update_slot_nodma s slot _ h5 hc.2
    · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1
  · exact h

theorem netTcpTlsIo_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (sessionId dataTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.netTcpTlsIo sessionId dataTag)).2 := by
  simp only [stepWholeOs, stepSysDexOp]
  split
  · exact h
  · exact h

theorem shellDispatch_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (targetDomain : DomainId) (cmdId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.shellDispatch targetDomain cmdId)).2 := by
  simp only [stepWholeOs, stepSysDexOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hfg : (switchForegroundCleanFp s targetDomain).foregroundDomain = targetDomain := by
      unfold switchForegroundCleanFp; split <;> rfl
    have h11' : invUiPrivacyAndPocket { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      refine ⟨?_, ?_, ?_⟩
      · have h11_1 := h11.1; unfold switchForegroundCleanFp at *; split <;> exact h11_1
      · intro hpl
        have : (switchForegroundCleanFp s targetDomain).privateSpaceLocked = s.privateSpaceLocked := by
          unfold switchForegroundCleanFp; split <;> rfl
        have hps : (switchForegroundCleanFp s targetDomain).privateSpaceDomain = s.privateSpaceDomain := by
          unfold switchForegroundCleanFp; split <;> rfl
        dsimp only at hpl ⊢; rw [this] at hpl; rw [hfg, hps]
        rcases hc.2 with hf | hne
        · rw [hpl] at hf; cases hf
        · exact hne
      · have h11_3 := h11.2.2; unfold switchForegroundCleanFp at *; split <;> exact h11_3
    have h13' : invLazyFpNeon { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      simpa [invLazyFpNeon] using invLazyFpNeon_switchForegroundCleanFp s targetDomain h13
    have hrest :
        invHwHardening { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invMemWxAndMaxProt { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invZeroedFreeMemory { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invCapSafety { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invDmaSmmuIsolation { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invBinderLiveness { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invCnsa2Only { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invVaultKeystore { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invTlsAndPkg { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invPlatformBoot { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invWebviewAndA11y { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      unfold switchForegroundCleanFp; split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12⟩
    exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.2.2.2.1, h11', hrest.2.2.2.2.2.2.2.2.2.2, h13'⟩
  · exact h

theorem dexVerifyTranslate_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (pkgId slot : Nat) (prot : ProtFlags) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.dexVerifyTranslate pkgId slot prot)).2 := by
  simp only [stepWholeOs, stepSysDexOp]
  cases hp : s.pkgs pkgId with
  | none => exact h
  | some pkg =>
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, h8, h9, h10, h11, h12, h13⟩
      · exact invMemWxAndMaxProt_update_slot s slot _ h2 hc.1.2 (h2 slot).2.1 hc.2
      · exact invZeroedFreeMemory_update_slot_alloc s slot _ h3 hc.1.1.1.2
      · exact invDmaSmmuIsolation_update_slot_nodma s slot _ h5 hc.1.1.2
      · exact invBinderLiveness_update_slot_allocated s slot _ h6 hc.1.1.1.2
    · exact h

theorem dexGcAccess_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.dexGcAccess slot)).2 := by
  simp only [stepWholeOs, stepSysDexOp]
  split
  · exact h
  · exact h

theorem binderSendParcel_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (parcelId serviceId payloadSlot : Nat) (targetDomain : DomainId)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.binderSendParcel parcelId serviceId payloadSlot targetDomain)).2 := by
  simp only [stepWholeOs, stepBinderOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11, h12, h13⟩
    intro pId p hp hnd
    by_cases heq : pId = parcelId
    · simp only [updateFn, heq, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      exact ⟨hc.1.1.1, hc.1.1.2⟩
    · simp only [updateFn, heq, ↓reduceIte] at hp
      exact h6 pId p hp hnd
  · exact h

theorem binderReadParcel_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (parcelId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.binderReadParcel parcelId)).2 := by
  simp only [stepWholeOs, stepBinderOp]
  cases hraw : s.binderParcels parcelId with
  | none => exact h
  | some q =>
    dsimp only
    split
    · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11, h12, h13⟩
      intro pId p hp hnd
      dsimp only at hp
      by_cases heq : pId = parcelId
      · simp only [updateFn, heq, ↓reduceIte, Option.some.injEq] at hp
        rw [← hp] at hnd
        cases hnd
      · simp only [updateFn, heq, ↓reduceIte] at hp
        exact h6 pId p hp hnd
    · exact h

theorem binderServiceDeath_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (serviceId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.binderServiceDeath serviceId)).2 := by
  simp only [stepWholeOs, stepBinderOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, invBinderLiveness_clearService s serviceId h6, h7, h8, h9, h10, h11, h12, h13⟩
  · exact h

theorem secCreateKey_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (keyIdx : Nat) (isCe : Bool) (capGen keySecret : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.secCreateKey keyIdx isCe capGen keySecret)).2 := by
  simp only [stepWholeOs, stepSecTlsOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12, h13⟩
    intro k
    by_cases hk : k = keyIdx
    · simp only [updateFn, hk, ↓reduceIte]
      constructor
      · intro hf; cases hf
      · intro hw; exact absurd hw hc.1.1.1.1.1.2
    · simp only [updateFn, hk, ↓reduceIte]
      exact h8 k
  · exact h

theorem secUseKeyAead_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (keyIdx aad : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.secUseKeyAead keyIdx aad)).2 := by
  simp only [stepWholeOs, stepSecTlsOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12, h13⟩
    intro k
    by_cases hk : k = keyIdx
    · simp only [updateFn, hk, ↓reduceIte]
      constructor
      · intro hf; rw [hc.1.1.1.1.1.2] at hf; cases hf
      · intro hw; exact absurd hw hc.1.1.1.1.1.1
    · simp only [updateFn, hk, ↓reduceIte]
      exact h8 k
  · exact h

theorem secTransitionLock_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (newState : LockState) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.secTransitionLock newState)).2 := by
  simp only [stepWholeOs, stepSecTlsOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, ⟨?_, h11.2.1, h11.2.2⟩, h12, h13⟩
    · intro k
      exact ⟨(h8 k).1, fun hw => absurd hw hc.1.2⟩
    · intro hu
      cases hn : newState with
      | unlocked => rfl
      | bfu => simp [hn] at hu
      | screenLocked => simp [hn] at hu
      | emergencyWiped => simp [hn] at hu
  · exact h

theorem secEmergencyWipe_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (keyIdx slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.secEmergencyWipe keyIdx slot)).2 := by
  simp only [stepWholeOs, stepSecTlsOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, ?_, ?_, h4, ?_, ?_, h7, ?_, h9, h10, ⟨?_, h11.2.1, h11.2.2⟩, h12, h13⟩
    · exact invMemWxAndMaxProt_update_slot s slot emptyMemSlot h2 prot_isWx_none prot_isWx_none (prot_within_refl ProtFlags.none)
    · exact invZeroedFreeMemory_update_slot_empty s slot h3
    · exact invDmaSmmuIsolation_update_slot_nodma s slot emptyMemSlot h5 rfl
    · exact invBinderLiveness_clearSlot_and_update s slot emptyMemSlot h6
    · intro k
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · intro hu; cases hu
  · exact h

theorem tlsHandshakeSelect_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (sessionId : Nat) (useCnsa2 authOk : Bool) (serverSecret : Nat)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.tlsHandshakeSelect sessionId useCnsa2 authOk serverSecret)).2 := by
  simp only [stepWholeOs, stepSecTlsOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨?_, h9.2⟩, h10, h11, h12, h13⟩
    intro id ha
    by_cases heq : id = sessionId
    · simp [updateFn, heq]
    · simp only [updateFn, heq, ↓reduceIte] at ha ⊢
      exact h9.1 id ha
  · exact h

theorem tlsAppData_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (sessionId dataTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.tlsAppData sessionId dataTag)).2 := by
  simp only [stepWholeOs, stepSecTlsOp]
  split
  · exact h
  · exact h

theorem tlsKeyUpdate_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (sessionId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.tlsKeyUpdate sessionId)).2 := by
  simp only [stepWholeOs, stepSecTlsOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨?_, h9.2⟩, h10, h11, h12, h13⟩
    intro id ha
    by_cases heq : id = sessionId
    · simp only [updateFn, heq, ↓reduceIte] at ha ⊢
      exact h9.1 sessionId ha
    · simp only [updateFn, heq, ↓reduceIte] at ha ⊢
      exact h9.1 id ha
  · exact h

theorem pkgLocalInstall_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (pkgId appId versionCode : Nat) (signerNonZero isCnsa2 hasDexAtZero : Bool)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.pkgLocalInstall pkgId appId versionCode signerNonZero isCnsa2 hasDexAtZero)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  cases hpkg : s.pkgs pkgId with
  | none =>
    dsimp only
    split
    · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨h9.1, ?_⟩, h10, h11, h12, h13⟩
      intro id p hp
      dsimp only at hp
      by_cases heq : id = pkgId
      · simp only [updateFn, heq, ↓reduceIte, Option.some.injEq] at hp
        rw [← hp]
        exact ⟨rfl, rfl, rfl⟩
      · simp only [updateFn, heq, ↓reduceIte] at hp
        exact h9.2 id p hp
    · exact h
  | some old =>
    dsimp only
    split
    · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨h9.1, ?_⟩, h10, h11, h12, h13⟩
      intro id p hp
      dsimp only at hp
      by_cases heq : id = pkgId
      · simp only [updateFn, heq, ↓reduceIte, Option.some.injEq] at hp
        rw [← hp]
        exact ⟨rfl, rfl, rfl⟩
      · simp only [updateFn, heq, ↓reduceIte] at hp
        exact h9.2 id p hp
    · exact h

theorem permGrantScoped_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (leaseId : Nat) (ownerDomain : DomainId) (perm : PermKind) (oneTime : Bool)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.permGrantScoped leaseId ownerDomain perm oneTime)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨h11.1, h11.2.1, ?_⟩, h12, h13⟩
    intro id ha ho
    by_cases heq : id = leaseId
    · simp [updateFn, heq]
    · simp only [updateFn, heq, ↓reduceIte] at ha ho ⊢
      exact h11.2.2 id ha ho
  · exact h

theorem permUseScoped_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (leaseId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.permUseScoped leaseId)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  split
  · split
    · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨h11.1, h11.2.1, ?_⟩, h12, h13⟩
      intro id ha ho
      by_cases heq : id = leaseId
      · simp [updateFn, heq] at ha
      · simp only [updateFn, heq, ↓reduceIte] at ha ho ⊢
        exact h11.2.2 id ha ho
    · exact h
  · exact h

theorem permBackgroundExit_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (leaseId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.permBackgroundExit leaseId)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨h11.1, h11.2.1, ?_⟩, h12, h13⟩
    intro id ha ho
    by_cases heq : id = leaseId
    · simp [updateFn, heq] at ha
    · simp only [updateFn, heq, ↓reduceIte] at ha ho ⊢
      exact h11.2.2 id ha ho
  · exact h

theorem platVerifyBoot_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (imgRollback : Nat) (cnsa2SigOk : Bool) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.platVerifyBoot imgRollback cnsa2SigOk)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨Nat.le_trans h10.1 hc.1.2, h10.2⟩, h11, h12, h13⟩
  · exact h

theorem platWirelessHandshake_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (sessionId : Nat) (useCnsa2 authOk : Bool) (serverSecret : Nat)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.platWirelessHandshake sessionId useCnsa2 authOk serverSecret)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨?_, h9.2⟩, h10, h11, h12, h13⟩
    intro id ha
    by_cases heq : id = sessionId
    · simp [updateFn, heq]
    · simp only [updateFn, heq, ↓reduceIte] at ha ⊢
      exact h9.1 id ha
  · exact h

theorem platImeInput_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (targetDomain : DomainId) (inputTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.platImeInput targetDomain inputTag)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hfg : (switchForegroundCleanFp s targetDomain).foregroundDomain = targetDomain := by
      unfold switchForegroundCleanFp; split <;> rfl
    have h11' : invUiPrivacyAndPocket { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      refine ⟨?_, ?_, ?_⟩
      · have h11_1 := h11.1; unfold switchForegroundCleanFp at *; split <;> exact h11_1
      · intro hpl
        have : (switchForegroundCleanFp s targetDomain).privateSpaceLocked = s.privateSpaceLocked := by
          unfold switchForegroundCleanFp; split <;> rfl
        have hps : (switchForegroundCleanFp s targetDomain).privateSpaceDomain = s.privateSpaceDomain := by
          unfold switchForegroundCleanFp; split <;> rfl
        dsimp only at hpl ⊢; rw [this] at hpl; rw [hfg, hps]
        rcases hc.2 with hf | hne
        · rw [hpl] at hf; cases hf
        · exact hne
      · have h11_3 := h11.2.2; unfold switchForegroundCleanFp at *; split <;> exact h11_3
    have h13' : invLazyFpNeon { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      simpa [invLazyFpNeon] using invLazyFpNeon_switchForegroundCleanFp s targetDomain h13
    have hrest :
        invHwHardening { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invMemWxAndMaxProt { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invZeroedFreeMemory { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invCapSafety { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invDmaSmmuIsolation { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invBinderLiveness { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invCnsa2Only { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invVaultKeystore { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invTlsAndPkg { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invPlatformBoot { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } ∧
        invWebviewAndA11y { switchForegroundCleanFp s targetDomain with auditCounter := s.auditCounter + 1 } := by
      unfold switchForegroundCleanFp; split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12⟩
    exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.2.2.2.1, h11', hrest.2.2.2.2.2.2.2.2.2.2, h13'⟩
  · exact h

theorem platPasskeyAutofill_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (originId : Nat) (targetDomain : DomainId) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.platPasskeyAutofill originId targetDomain)).2 := by
  simp only [stepWholeOs, stepPkgPermPlatOp]
  cases ho : s.origins originId with
  | none => exact h
  | some o =>
    dsimp only
    split
    · exact h
    · exact h

theorem pocketUsbcAttach_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (requestData : Bool) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.pocketUsbcAttach requestData)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · rename_i hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨?_, h11.2.1, h11.2.2⟩, h12, h13⟩
    intro hu
    dsimp only at hu
    subst hu
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    exact hc.2
  · exact h

theorem pocketThermalStep_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (emergency : Bool) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.pocketThermalStep emergency)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · exact h
  · exact h

theorem pocketEmergencyCall_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (active : Bool) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.pocketEmergencyCall active)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split <;> exact h

theorem pocketSetPrivateSpaceLock_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (locked : Bool) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.pocketSetPrivateSpaceLock locked)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · cases locked
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨h11.1, (fun hc => by cases hc), h11.2.2⟩, h12, h13⟩
    · simp only [↓reduceIte]
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      let newFg :=
        if s.foregroundDomain == s.privateSpaceDomain then
          if s.privateSpaceDomain == 0 then 1 else 0
        else s.foregroundDomain
      have hfg : (switchForegroundCleanFp s newFg).foregroundDomain = newFg := by
        unfold switchForegroundCleanFp; split <;> rfl
      have h11' : invUiPrivacyAndPocket { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } := by
        refine ⟨?_, ?_, ?_⟩
        · have h11_1 := h11.1; unfold switchForegroundCleanFp at *; split <;> exact h11_1
        · intro _
          have hps : (switchForegroundCleanFp s newFg).privateSpaceDomain = s.privateSpaceDomain := by
            unfold switchForegroundCleanFp; split <;> rfl
          dsimp only; rw [hfg, hps]
          by_cases hfgEq : s.foregroundDomain = s.privateSpaceDomain
          · simp only [newFg, hfgEq, beq_self_eq_true, ↓reduceIte]
            by_cases hp : s.privateSpaceDomain = 0
            · simp [hp]
            · simp [hp, Ne.symm hp]
          · simp [newFg, hfgEq]
        · have h11_3 := h11.2.2; unfold switchForegroundCleanFp at *; split <;> exact h11_3
      have h13' : invLazyFpNeon { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } := by
        simpa [invLazyFpNeon] using invLazyFpNeon_switchForegroundCleanFp s newFg h13
      have hrest :
          invHwHardening { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invMemWxAndMaxProt { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invZeroedFreeMemory { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invCapSafety { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invDmaSmmuIsolation { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invBinderLiveness { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invCnsa2Only { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invVaultKeystore { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invTlsAndPkg { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invPlatformBoot { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } ∧
          invWebviewAndA11y { switchForegroundCleanFp s newFg with privateSpaceLocked := true, auditCounter := s.auditCounter + 1 } := by
        unfold switchForegroundCleanFp; split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12⟩
      exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
        hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
        hrest.2.2.2.2.2.2.2.2.2.1, h11', hrest.2.2.2.2.2.2.2.2.2.2, h13'⟩
  · exact h

theorem appCrossDomainIntent_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (targetDomain : DomainId) (dataTag : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.appCrossDomainIntent targetDomain dataTag)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · exact h
  · exact h

theorem capA11yAction_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (serviceId : Nat) (targetDomain : DomainId) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.capA11yAction serviceId targetDomain)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · exact h
  · exact h

theorem capWebviewMapPage_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (originId : Nat) (boundDomain : DomainId) (wxClean : Bool) (originSecret : Nat)
    (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.capWebviewMapPage originId boundDomain wxClean originSecret)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split <;> split
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨?_, h12.2⟩, h13⟩
    intro id o ho
    by_cases heq : id = originId
    · simp only [updateFn, heq, ↓reduceIte, Option.some.injEq] at ho
      subst ho
      rfl
    · simp only [updateFn, heq, ↓reduceIte] at ho
      exact h12.1 id o ho
  · exact h
  · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨?_, h12.2⟩, h13⟩
    intro id o ho
    by_cases heq : id = originId
    · simp only [updateFn, heq, ↓reduceIte, Option.some.injEq] at ho
      subst ho
      rfl
    · simp only [updateFn, heq, ↓reduceIte] at ho
      exact h12.1 id o ho
  · exact h

theorem capWebviewCrossOrigin_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (srcOriginId dstOriginId : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.capWebviewCrossOrigin srcOriginId dstOriginId)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  cases hsrc : s.origins srcOriginId with
  | none => exact h
  | some srcO =>
    cases hdst : s.origins dstOriginId with
    | none => exact h
    | some dstO =>
      dsimp only
      split
      · exact h
      · exact h

theorem capOAuthCallback_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (nonce : Nat) (targetDomain : DomainId) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.capOAuthCallback nonce targetDomain)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · exact h
  · exact h

theorem uiCompositorTap_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (targetDomain : DomainId) (elapsedMs : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.uiCompositorTap targetDomain elapsedMs)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hc
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hfg : (switchForegroundCleanFp s targetDomain).foregroundDomain = targetDomain := by
      unfold switchForegroundCleanFp; split <;> rfl
    have h11' : invUiPrivacyAndPocket { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } := by
      refine ⟨?_, ?_, ?_⟩
      · have h11_1 := h11.1; unfold switchForegroundCleanFp at *; split <;> exact h11_1
      · intro hpl
        have : (switchForegroundCleanFp s targetDomain).privateSpaceLocked = s.privateSpaceLocked := by
          unfold switchForegroundCleanFp; split <;> rfl
        have hps : (switchForegroundCleanFp s targetDomain).privateSpaceDomain = s.privateSpaceDomain := by
          unfold switchForegroundCleanFp; split <;> rfl
        dsimp only at hpl ⊢; rw [this] at hpl; rw [hfg, hps]
        rcases hc.2 with hf | hne
        · rw [hpl] at hf; cases hf
        · exact hne
      · have h11_3 := h11.2.2; unfold switchForegroundCleanFp at *; split <;> exact h11_3
    have h13' : invLazyFpNeon { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } := by
      simpa [invLazyFpNeon] using invLazyFpNeon_switchForegroundCleanFp s targetDomain h13
    have hrest :
        invHwHardening { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invMemWxAndMaxProt { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invZeroedFreeMemory { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invCapSafety { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invDmaSmmuIsolation { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invBinderLiveness { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invCnsa2Only { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invVaultKeystore { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invTlsAndPkg { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invPlatformBoot { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } ∧
        invWebviewAndA11y { switchForegroundCleanFp s targetDomain with dwellMs := elapsedMs, auditCounter := s.auditCounter + 1 } := by
      unfold switchForegroundCleanFp; split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12⟩
    exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
      hrest.2.2.2.2.2.2.2.2.2.1, h11', hrest.2.2.2.2.2.2.2.2.2.2, h13'⟩
  · exact h

theorem pureReadObserver_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (slot : Nat) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx (.pureReadObserver slot)).2 := by
  simp only [stepWholeOs, stepPocketCapUiOp]
  split
  · exact h
  · exact h

theorem stepHalOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepHalOp s ctx op).2 := by
  cases op
  · exact halClaimBoardMmio_preserves_security_inv s ctx _ h
  · exact halSubregionMmio_preserves_security_inv s ctx _ _ h
  · exact halClaimDmaRegion_preserves_security_inv s ctx _ _ h
  · exact halDmaIo_preserves_security_inv s ctx _ _ _ h
  · exact halCacheMaint_preserves_security_inv s ctx _ h
  · exact halEnforceSctlr_preserves_security_inv s ctx _ _ _ h
  · exact halCpacrFpControl_preserves_security_inv s ctx _ _ _ _ h
  all_goals exact h

theorem stepKernOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepKernOp s ctx op).2 := by
  cases op
  case kernAllocSlab => exact kernAllocSlab_preserves_security_inv s ctx _ _ _ h
  case kernFreeSlab => exact kernFreeSlab_preserves_security_inv s ctx _ h
  case kernReallocSlab => exact kernReallocSlab_preserves_security_inv s ctx _ _ _ h
  case kernDrainRemoteSlab => exact kernDrainRemoteSlab_preserves_security_inv s ctx _ _ h
  case kernMintCap => exact kernMintCap_preserves_security_inv s ctx _ _ _ _ _ h
  case kernDeriveCap => exact kernDeriveCap_preserves_security_inv s ctx _ _ _ _ h
  case kernRevokeCapSubtree p c => exact kernRevokeCapSubtree_preserves_security_inv s ctx p c h
  case kernMapPte => exact kernMapPte_preserves_security_inv s ctx _ _ h
  case kernBreakPte => exact kernBreakPte_preserves_security_inv s ctx _ h
  case kernDmaSubmit => exact kernDmaSubmit_preserves_security_inv s ctx _ _ h
  case kernDmaComplete => exact kernDmaComplete_preserves_security_inv s ctx _ _ _ h
  case kernContextSwitch => exact kernContextSwitch_preserves_security_inv s ctx _ h
  case kernResetDomain => exact kernResetDomain_preserves_security_inv s ctx _ _ h
  case kernEl0FpTrap => exact kernEl0FpTrap_preserves_security_inv s ctx _ _ _ h
  all_goals exact h

theorem stepDriverMobileOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepDriverMobileOp s ctx op).2 := by
  cases op
  case driverMmioIo => exact driverMmioIo_preserves_security_inv s ctx _ h
  case driverDmaRingStep => exact driverDmaRingStep_preserves_security_inv s ctx _ _ _ h
  case mobileSmmuGrant => exact mobileSmmuGrant_preserves_security_inv s ctx _ _ h
  case mobileDmaTransfer => exact mobileDmaTransfer_preserves_security_inv s ctx _ _ _ h
  all_goals exact h

theorem stepLinuxOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepLinuxOp s ctx op).2 := by
  cases op
  case linuxMmap => exact linuxMmap_preserves_security_inv s ctx _ _ _ h
  case linuxMprotect => exact linuxMprotect_preserves_security_inv s ctx _ _ h
  case linuxFork => exact linuxFork_preserves_security_inv s ctx _ _ _ h
  case linuxCowWriteFault => exact linuxCowWriteFault_preserves_security_inv s ctx _ h
  case linuxPipeWrite => exact linuxPipeWrite_preserves_security_inv s ctx _ _ h
  case linuxPipeRead => exact linuxPipeRead_preserves_security_inv s ctx _ h
  case linuxPipeClose => exact linuxPipeClose_preserves_security_inv s ctx h
  case linuxSpliceCopy => exact linuxSpliceCopy_preserves_security_inv s ctx _ _ h
  all_goals exact h

theorem stepSysDexOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepSysDexOp s ctx op).2 := by
  cases op
  case fsCowCommit => exact fsCowCommit_preserves_security_inv s ctx _ _ h
  case netTcpTlsIo => exact netTcpTlsIo_preserves_security_inv s ctx _ _ h
  case shellDispatch => exact shellDispatch_preserves_security_inv s ctx _ _ h
  case dexVerifyTranslate => exact dexVerifyTranslate_preserves_security_inv s ctx _ _ _ h
  case dexGcAccess => exact dexGcAccess_preserves_security_inv s ctx _ h
  all_goals exact h

theorem stepBinderOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepBinderOp s ctx op).2 := by
  cases op
  case binderSendParcel => exact binderSendParcel_preserves_security_inv s ctx _ _ _ _ h
  case binderReadParcel => exact binderReadParcel_preserves_security_inv s ctx _ h
  case binderServiceDeath => exact binderServiceDeath_preserves_security_inv s ctx _ h
  all_goals exact h

theorem stepSecTlsOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepSecTlsOp s ctx op).2 := by
  cases op
  case secCreateKey => exact secCreateKey_preserves_security_inv s ctx _ _ _ _ h
  case secUseKeyAead => exact secUseKeyAead_preserves_security_inv s ctx _ _ h
  case secTransitionLock => exact secTransitionLock_preserves_security_inv s ctx _ h
  case secEmergencyWipe k sl => exact secEmergencyWipe_preserves_security_inv s ctx k sl h
  case tlsHandshakeSelect => exact tlsHandshakeSelect_preserves_security_inv s ctx _ _ _ _ h
  case tlsAppData => exact tlsAppData_preserves_security_inv s ctx _ _ h
  case tlsKeyUpdate => exact tlsKeyUpdate_preserves_security_inv s ctx _ h
  all_goals exact h

theorem stepPkgPermPlatOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepPkgPermPlatOp s ctx op).2 := by
  cases op
  case pkgLocalInstall => exact pkgLocalInstall_preserves_security_inv s ctx _ _ _ _ _ _ h
  case permGrantScoped => exact permGrantScoped_preserves_security_inv s ctx _ _ _ _ h
  case permUseScoped => exact permUseScoped_preserves_security_inv s ctx _ h
  case permBackgroundExit => exact permBackgroundExit_preserves_security_inv s ctx _ h
  case platVerifyBoot => exact platVerifyBoot_preserves_security_inv s ctx _ _ h
  case platWirelessHandshake => exact platWirelessHandshake_preserves_security_inv s ctx _ _ _ _ h
  case platImeInput => exact platImeInput_preserves_security_inv s ctx _ _ h
  case platPasskeyAutofill => exact platPasskeyAutofill_preserves_security_inv s ctx _ _ h
  all_goals exact h

theorem stepPocketCapUiOp_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepPocketCapUiOp s ctx op).2 := by
  cases op
  case pocketUsbcAttach => exact pocketUsbcAttach_preserves_security_inv s ctx _ h
  case pocketThermalStep => exact pocketThermalStep_preserves_security_inv s ctx _ h
  case pocketEmergencyCall => exact pocketEmergencyCall_preserves_security_inv s ctx _ h
  case pocketSetPrivateSpaceLock => exact pocketSetPrivateSpaceLock_preserves_security_inv s ctx _ h
  case appCrossDomainIntent => exact appCrossDomainIntent_preserves_security_inv s ctx _ _ h
  case capA11yAction => exact capA11yAction_preserves_security_inv s ctx _ _ h
  case capWebviewMapPage => exact capWebviewMapPage_preserves_security_inv s ctx _ _ _ _ h
  case capWebviewCrossOrigin => exact capWebviewCrossOrigin_preserves_security_inv s ctx _ _ h
  case capOAuthCallback => exact capOAuthCallback_preserves_security_inv s ctx _ _ h
  case uiCompositorTap => exact uiCompositorTap_preserves_security_inv s ctx _ _ h
  case pureReadObserver => exact pureReadObserver_preserves_security_inv s ctx _ h
  all_goals exact h

theorem stepWholeOs_preserves_security_inv (s : WholeOsState) (ctx : CallerCtx)
    (op : WholeOsOp) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (stepWholeOs s ctx op).2 := by
  cases op
  · exact halClaimBoardMmio_preserves_security_inv s ctx _ h
  · exact halSubregionMmio_preserves_security_inv s ctx _ _ h
  · exact halClaimDmaRegion_preserves_security_inv s ctx _ _ h
  · exact halDmaIo_preserves_security_inv s ctx _ _ _ h
  · exact halCacheMaint_preserves_security_inv s ctx _ h
  · exact halEnforceSctlr_preserves_security_inv s ctx _ _ _ h
  · exact halCpacrFpControl_preserves_security_inv s ctx _ _ _ _ h
  · exact kernAllocSlab_preserves_security_inv s ctx _ _ _ h
  · exact kernFreeSlab_preserves_security_inv s ctx _ h
  · exact kernReallocSlab_preserves_security_inv s ctx _ _ _ h
  · exact kernDrainRemoteSlab_preserves_security_inv s ctx _ _ h
  · exact kernMintCap_preserves_security_inv s ctx _ _ _ _ _ h
  · exact kernDeriveCap_preserves_security_inv s ctx _ _ _ _ h
  · exact kernRevokeCapSubtree_preserves_security_inv s ctx _ _ h
  · exact kernMapPte_preserves_security_inv s ctx _ _ h
  · exact kernBreakPte_preserves_security_inv s ctx _ h
  · exact kernDmaSubmit_preserves_security_inv s ctx _ _ h
  · exact kernDmaComplete_preserves_security_inv s ctx _ _ _ h
  · exact kernContextSwitch_preserves_security_inv s ctx _ h
  · exact kernResetDomain_preserves_security_inv s ctx _ _ h
  · exact kernEl0FpTrap_preserves_security_inv s ctx _ _ _ h
  · exact driverMmioIo_preserves_security_inv s ctx _ h
  · exact driverDmaRingStep_preserves_security_inv s ctx _ _ _ h
  · exact mobileSmmuGrant_preserves_security_inv s ctx _ _ h
  · exact mobileDmaTransfer_preserves_security_inv s ctx _ _ _ h
  · exact linuxMmap_preserves_security_inv s ctx _ _ _ h
  · exact linuxMprotect_preserves_security_inv s ctx _ _ h
  · exact linuxFork_preserves_security_inv s ctx _ _ _ h
  · exact linuxCowWriteFault_preserves_security_inv s ctx _ h
  · exact linuxPipeWrite_preserves_security_inv s ctx _ _ h
  · exact linuxPipeRead_preserves_security_inv s ctx _ h
  · exact linuxPipeClose_preserves_security_inv s ctx h
  · exact linuxSpliceCopy_preserves_security_inv s ctx _ _ h
  · exact fsCowCommit_preserves_security_inv s ctx _ _ h
  · exact netTcpTlsIo_preserves_security_inv s ctx _ _ h
  · exact shellDispatch_preserves_security_inv s ctx _ _ h
  · exact dexVerifyTranslate_preserves_security_inv s ctx _ _ _ h
  · exact dexGcAccess_preserves_security_inv s ctx _ h
  · exact binderSendParcel_preserves_security_inv s ctx _ _ _ _ h
  · exact binderReadParcel_preserves_security_inv s ctx _ h
  · exact binderServiceDeath_preserves_security_inv s ctx _ h
  · exact secCreateKey_preserves_security_inv s ctx _ _ _ _ h
  · exact secUseKeyAead_preserves_security_inv s ctx _ _ h
  · exact secTransitionLock_preserves_security_inv s ctx _ h
  · exact secEmergencyWipe_preserves_security_inv s ctx _ _ h
  · exact tlsHandshakeSelect_preserves_security_inv s ctx _ _ _ _ h
  · exact tlsAppData_preserves_security_inv s ctx _ _ h
  · exact tlsKeyUpdate_preserves_security_inv s ctx _ h
  · exact pkgLocalInstall_preserves_security_inv s ctx _ _ _ _ _ _ h
  · exact permGrantScoped_preserves_security_inv s ctx _ _ _ _ h
  · exact permUseScoped_preserves_security_inv s ctx _ h
  · exact permBackgroundExit_preserves_security_inv s ctx _ h
  · exact platVerifyBoot_preserves_security_inv s ctx _ _ h
  · exact platWirelessHandshake_preserves_security_inv s ctx _ _ _ _ h
  · exact platImeInput_preserves_security_inv s ctx _ _ h
  · exact platPasskeyAutofill_preserves_security_inv s ctx _ _ h
  · exact pocketUsbcAttach_preserves_security_inv s ctx _ h
  · exact pocketThermalStep_preserves_security_inv s ctx _ h
  · exact pocketEmergencyCall_preserves_security_inv s ctx _ h
  · exact pocketSetPrivateSpaceLock_preserves_security_inv s ctx _ h
  · exact appCrossDomainIntent_preserves_security_inv s ctx _ _ h
  · exact capA11yAction_preserves_security_inv s ctx _ _ h
  · exact capWebviewMapPage_preserves_security_inv s ctx _ _ _ _ h
  · exact capWebviewCrossOrigin_preserves_security_inv s ctx _ _ h
  · exact capOAuthCallback_preserves_security_inv s ctx _ _ h
  · exact uiCompositorTap_preserves_security_inv s ctx _ _ h
  · exact pureReadObserver_preserves_security_inv s ctx _ h

theorem execTrace_preserves_security_inv (s : WholeOsState)
    (trace : List (CallerCtx × WholeOsOp)) (h : WholeOsSecurityInv s) :
    WholeOsSecurityInv (execTrace s trace) := by
  induction trace generalizing s with
  | nil => exact h
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact ih (stepWholeOs s ctx op).2 (stepWholeOs_preserves_security_inv s ctx op h)

theorem reachable_from_boot_preserves_inv (trace : List (CallerCtx × WholeOsOp)) :
    WholeOsSecurityInv (execTrace bootInitState trace) :=
  execTrace_preserves_security_inv bootInitState trace bootInitState_security_inv

theorem reachable_from_boot_never_vulnerable (trace : List (CallerCtx × WholeOsOp)) :
    WholeOsSecurityInv (execTrace bootInitState trace) ∧
    ¬ HasSecurityVulnerability (execTrace bootInitState trace) :=
  let h := reachable_from_boot_preserves_inv trace
  ⟨h, security_inv_excludes_vulnerability (execTrace bootInitState trace) h⟩

theorem reachable_from_boot_append_never_vulnerable
    (t1 t2 : List (CallerCtx × WholeOsOp)) :
    ¬ HasSecurityVulnerability (execTrace (execTrace bootInitState t1) t2) := by
  rw [← execTrace_append]
  exact (reachable_from_boot_never_vulnerable (t1 ++ t2)).2

theorem no_trace_vulnHwBypass (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnHwBypass (execTrace bootInitState trace) :=
  invHwHardening_excludes_vulnHwBypass _ (reachable_from_boot_preserves_inv trace).1

theorem no_trace_vulnWxOrMaxProt (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnWxOrMaxProt (execTrace bootInitState trace) :=
  invMemWxAndMaxProt_excludes_vulnWxOrMaxProt _ (reachable_from_boot_preserves_inv trace).2.1

theorem no_trace_vulnUnzeroedFreeMemory (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnUnzeroedFreeMemory (execTrace bootInitState trace) :=
  invZeroedFreeMemory_excludes_vulnUnzeroedFreeMemory _ (reachable_from_boot_preserves_inv trace).2.2.1

theorem no_trace_vulnCapViolation (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnCapViolation (execTrace bootInitState trace) :=
  invCapSafety_excludes_vulnCapViolation _ (reachable_from_boot_preserves_inv trace).2.2.2.1

theorem no_trace_vulnDmaBypass (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnDmaBypass (execTrace bootInitState trace) :=
  invDmaSmmuIsolation_excludes_vulnDmaBypass _ (reachable_from_boot_preserves_inv trace).2.2.2.2.1

theorem no_trace_vulnBinderStaleOrCross (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnBinderStaleOrCross (execTrace bootInitState trace) :=
  invBinderLiveness_excludes_vulnBinderStaleOrCross _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.1

theorem no_trace_vulnClassicalCrypto (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnClassicalCrypto (execTrace bootInitState trace) :=
  invCnsa2Only_excludes_vulnClassicalCrypto _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.1

theorem no_trace_vulnVaultExposure (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnVaultExposure (execTrace bootInitState trace) :=
  invVaultKeystore_excludes_vulnVaultExposure _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.1

theorem no_trace_vulnTlsOrPkgBypass (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnTlsOrPkgBypass (execTrace bootInitState trace) :=
  invTlsAndPkg_excludes_vulnTlsOrPkgBypass _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.1

theorem no_trace_vulnBootRollback (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnBootRollback (execTrace bootInitState trace) :=
  invPlatformBoot_excludes_vulnBootRollback _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.1

theorem no_trace_vulnUiPrivacyLeak (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnUiPrivacyLeak (execTrace bootInitState trace) :=
  invUiPrivacyAndPocket_excludes_vulnUiPrivacyLeak _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.1

theorem no_trace_vulnWebviewOrA11yBypass (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnWebviewOrA11yBypass (execTrace bootInitState trace) :=
  invWebviewAndA11y_excludes_vulnWebviewOrA11yBypass _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.2.1

theorem no_trace_vulnLazyFpLeak (trace : List (CallerCtx × WholeOsOp)) :
    ¬ vulnLazyFpLeak (execTrace bootInitState trace) :=
  invLazyFpNeon_excludes_vulnLazyFpLeak _ (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.2.2

theorem no_trace_cpacr_zen_zero (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).cpacrZen = 0 :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.2.2.1

theorem no_trace_cpacr_fpen_valid (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).cpacrFpen = 0 ∨
    (execTrace bootInitState trace).cpacrFpen = 3 :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem no_trace_unowned_hw_fp_zeroed (trace : List (CallerCtx × WholeOsOp))
    (hno : (execTrace bootInitState trace).fpOwnerValid = false) :
    (execTrace bootInitState trace).hwFpZeroed = true ∧
    (execTrace bootInitState trace).hwFpSecretTag = 0 :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hno

theorem no_trace_sctlr_wxn_disabled (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).sctlrWxn = true :=
  (reachable_from_boot_preserves_inv trace).1.1

theorem no_trace_sctlr_span_nonzero (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).sctlrSpanZero = true :=
  (reachable_from_boot_preserves_inv trace).1.2.1

theorem no_trace_smmu_bypass_enabled (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).smmuBypassDisabled = true :=
  (reachable_from_boot_preserves_inv trace).1.2.2

theorem no_trace_slot_wx (trace : List (CallerCtx × WholeOsOp)) (slot : Nat) :
    ((execTrace bootInitState trace).slots slot).prot.isWx = false :=
  ((reachable_from_boot_preserves_inv trace).2.1 slot).1

theorem no_trace_slot_maxProt_wx (trace : List (CallerCtx × WholeOsOp)) (slot : Nat) :
    ((execTrace bootInitState trace).slots slot).maxProt.isWx = false :=
  ((reachable_from_boot_preserves_inv trace).2.1 slot).2.1

theorem no_trace_slot_exceeds_maxProt (trace : List (CallerCtx × WholeOsOp)) (slot : Nat) :
    ((execTrace bootInitState trace).slots slot).prot.within
      ((execTrace bootInitState trace).slots slot).maxProt = true :=
  ((reachable_from_boot_preserves_inv trace).2.1 slot).2.2

theorem no_trace_free_slot_unzeroed (trace : List (CallerCtx × WholeOsOp)) (slot : Nat)
    (hfree : ((execTrace bootInitState trace).slots slot).allocated = false) :
    ((execTrace bootInitState trace).slots slot).zeroed = true ∧
    ((execTrace bootInitState trace).slots slot).secretTag = 0 :=
  (reachable_from_boot_preserves_inv trace).2.2.1.1 slot hfree

theorem no_trace_closed_pipe_unzeroed (trace : List (CallerCtx × WholeOsOp))
    (hclosed : (execTrace bootInitState trace).pipeOpen = false) :
    (execTrace bootInitState trace).pipeBufZeroed = true ∧
    (execTrace bootInitState trace).pipeUnread = 0 ∧
    (execTrace bootInitState trace).pipeSecretTag = 0 :=
  (reachable_from_boot_preserves_inv trace).2.2.1.2 hclosed

theorem no_trace_cross_domain_unzeroed_free_reuse (trace : List (CallerCtx × WholeOsOp))
    (slot : Nat) (hfree : ((execTrace bootInitState trace).slots slot).allocated = false) :
    ((execTrace bootInitState trace).slots slot).zeroed = true ∧
    ((execTrace bootInitState trace).slots slot).secretTag = 0 :=
  no_trace_free_slot_unzeroed trace slot hfree

theorem no_trace_active_cap_wx (trace : List (CallerCtx × WholeOsOp)) (capIdx : Nat)
    (hact : ((execTrace bootInitState trace).caps capIdx).active = true) :
    ((execTrace bootInitState trace).caps capIdx).maxProtWx = false :=
  ((reachable_from_boot_preserves_inv trace).2.2.2.1 capIdx hact).2.1

theorem no_trace_cap_rights_amplification (trace : List (CallerCtx × WholeOsOp)) (capIdx : Nat)
    (hact : ((execTrace bootInitState trace).caps capIdx).active = true)
    (hne : ((execTrace bootInitState trace).caps capIdx).parentSlot ≠ capIdx) :
    (((execTrace bootInitState trace).caps capIdx).rightsMask &&&
      ((execTrace bootInitState trace).caps
        ((execTrace bootInitState trace).caps capIdx).parentSlot).rightsMask) =
      ((execTrace bootInitState trace).caps capIdx).rightsMask :=
  (((reachable_from_boot_preserves_inv trace).2.2.2.1 capIdx hact).2.2 hne).2.2.2

theorem no_trace_inflight_dma_free_slot (trace : List (CallerCtx × WholeOsOp)) (slot : Nat)
    (hdma : ((execTrace bootInitState trace).slots slot).inFlightDma = true) :
    ((execTrace bootInitState trace).slots slot).allocated = true :=
  ((reachable_from_boot_preserves_inv trace).2.2.2.2.1 slot hdma).1

theorem no_trace_inflight_dma_zero_stream (trace : List (CallerCtx × WholeOsOp)) (slot : Nat)
    (hdma : ((execTrace bootInitState trace).slots slot).inFlightDma = true) :
    ((execTrace bootInitState trace).slots slot).dmaStreamId > 0 :=
  ((reachable_from_boot_preserves_inv trace).2.2.2.2.1 slot hdma).2.1

theorem no_trace_dead_service_undelivered_parcel (trace : List (CallerCtx × WholeOsOp))
    (pId : Nat) (p : BinderParcel)
    (hp : (execTrace bootInitState trace).binderParcels pId = some p)
    (hnd : p.delivered = false) :
    (execTrace bootInitState trace).serviceAlive p.targetService = true ∧
    ((execTrace bootInitState trace).slots p.payloadSlot).allocated = true :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.1 pId p hp hnd

theorem no_trace_classical_crypto_active (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).activeClassicalCrypto = false :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.1.2

theorem no_trace_cnsa2_disabled (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).cnsa2Only = true :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.1.1

theorem no_trace_wiped_vault_zeroed (trace : List (CallerCtx × WholeOsOp)) (k : Nat)
    (hw : (execTrace bootInitState trace).lockState = .emergencyWiped) :
    ((execTrace bootInitState trace).vaultSlots k).active = false ∧
    ((execTrace bootInitState trace).vaultSlots k).zeroed = true ∧
    ((execTrace bootInitState trace).vaultSlots k).keySecret = 0 :=
  ((reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.1 k).2 hw

theorem no_trace_tls_classical_authenticated (trace : List (CallerCtx × WholeOsOp)) (id : Nat)
    (hauth : ((execTrace bootInitState trace).tlsSessions id).authenticated = true) :
    ((execTrace bootInitState trace).tlsSessions id).cnsa2Suite = true ∧
    ((execTrace bootInitState trace).tlsSessions id).aborted = false :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.1.1 id hauth

theorem no_trace_pkg_dex_at_zero (trace : List (CallerCtx × WholeOsOp)) (id : Nat)
    (p : InstalledPkg) (hp : (execTrace bootInitState trace).pkgs id = some p) :
    p.hasDexAtZero = false :=
  ((reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.1.2 id p hp).2.2

theorem no_trace_pkg_unsigned (trace : List (CallerCtx × WholeOsOp)) (id : Nat)
    (p : InstalledPkg) (hp : (execTrace bootInitState trace).pkgs id = some p) :
    p.signerNonZero = true :=
  ((reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.1.2 id p hp).1

theorem no_trace_pkg_classical_sig (trace : List (CallerCtx × WholeOsOp)) (id : Nat)
    (p : InstalledPkg) (hp : (execTrace bootInitState trace).pkgs id = some p) :
    p.isCnsa2MlDsa87 = true :=
  ((reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.1.2 id p hp).2.1

theorem no_trace_boot_rollback_zero (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).bootRollbackCounter ≥ 1 :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.1.1

theorem no_trace_usbc_data_while_locked (trace : List (CallerCtx × WholeOsOp))
    (hlocked : (execTrace bootInitState trace).lockState ≠ .unlocked) :
    (execTrace bootInitState trace).usbcDataAllowed = false := by
  cases hu : (execTrace bootInitState trace).usbcDataAllowed
  · rfl
  · exact absurd ((reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.1.1 hu) hlocked

theorem no_trace_private_space_foreground_while_locked (trace : List (CallerCtx × WholeOsOp))
    (hpl : (execTrace bootInitState trace).privateSpaceLocked = true) :
    (execTrace bootInitState trace).foregroundDomain ≠
      (execTrace bootInitState trace).privateSpaceDomain :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.1.2.1 hpl

theorem no_trace_onetime_lease_used_while_active (trace : List (CallerCtx × WholeOsOp))
    (id : Nat) (ha : ((execTrace bootInitState trace).leases id).active = true)
    (ho : ((execTrace bootInitState trace).leases id).oneTime = true) :
    ((execTrace bootInitState trace).leases id).used = false :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.1.2.2 id ha ho

theorem no_trace_webview_wx_origin (trace : List (CallerCtx × WholeOsOp))
    (id : Nat) (o : WebOrigin) (ho : (execTrace bootInitState trace).origins id = some o) :
    o.wxClean = true :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.2.1.1 id o ho

theorem no_trace_occluded_top_surface (trace : List (CallerCtx × WholeOsOp)) :
    (execTrace bootInitState trace).topSurfaceUnoccluded = true :=
  (reachable_from_boot_preserves_inv trace).2.2.2.2.2.2.2.2.2.2.2.1.2

theorem no_trace_bfu_ce_key_use_denied (trace : List (CallerCtx × WholeOsOp))
    (ctx : CallerCtx) (keyIdx aad : Nat)
    (hbfu : (execTrace bootInitState trace).lockState = .bfu)
    (hce : ((execTrace bootInitState trace).vaultSlots keyIdx).isCe = true) :
    (stepWholeOs (execTrace bootInitState trace) ctx (.secUseKeyAead keyIdx aad)).1 = .denied :=
  secUseKeyAead_ce_bfu_denied (execTrace bootInitState trace) ctx keyIdx aad hce hbfu

theorem no_trace_double_claimed_mmio_denied (trace : List (CallerCtx × WholeOsOp))
    (ctx : CallerCtx) (mask : BitVec 64)
    (hcov : ((execTrace bootInitState trace).claimedBoardMask &&& mask) ≠ 0) :
    (stepWholeOs (execTrace bootInitState trace) ctx (.halClaimBoardMmio mask)).1 = .denied :=
  halClaimBoardMmio_overlap_denied (execTrace bootInitState trace) ctx mask hcov

theorem claim_mmio_prevents_second_claim (s : WholeOsState) (ctx1 ctx2 : CallerCtx)
    (mask : BitVec 64)
    (hok : (stepWholeOs s ctx1 (.halClaimBoardMmio mask)).1 = .ok) :
    (stepWholeOs (stepWholeOs s ctx1 (.halClaimBoardMmio mask)).2 ctx2 (.halClaimBoardMmio mask)).1 = .denied := by
  have hstep1 : stepWholeOs s ctx1 (.halClaimBoardMmio mask) =
      if (ctx1.isHalInit || ctx1.isKernel) && mask != 0 && ((s.claimedBoardMask &&& mask) == 0) then
        (.ok, { s with claimedBoardMask := s.claimedBoardMask ||| mask, auditCounter := s.auditCounter + 1 })
      else (.denied, s) := rfl
  rw [hstep1] at hok ⊢
  by_cases hcond : ((ctx1.isHalInit || ctx1.isKernel) && mask != 0 && ((s.claimedBoardMask &&& mask) == 0)) = true
  · rw [ite_eq_left hcond] at hok ⊢
    dsimp only
    have hmask_ne : mask ≠ 0 := by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      exact hcond.1.2
    have hmask : (s.claimedBoardMask ||| mask) &&& mask = mask := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases mask.getLsbD i <;> simp
    have hne : ((s.claimedBoardMask ||| mask) &&& mask) ≠ 0 := by
      rw [hmask]
      exact hmask_ne
    exact halClaimBoardMmio_overlap_denied
      { s with claimedBoardMask := s.claimedBoardMask ||| mask, auditCounter := s.auditCounter + 1 }
      ctx2 mask hne
  · rw [ite_eq_right hcond] at hok
    cases hok

theorem no_trace_emergency_wiped_create_key_denied (trace : List (CallerCtx × WholeOsOp))
    (ctx : CallerCtx) (keyIdx : Nat) (isCe : Bool) (capGen secret : Nat)
    (hw : (execTrace bootInitState trace).lockState = .emergencyWiped) :
    (stepWholeOs (execTrace bootInitState trace) ctx (.secCreateKey keyIdx isCe capGen secret)).1 = .denied :=
  secCreateKey_after_wipe_denied (execTrace bootInitState trace) ctx keyIdx isCe capGen secret hw

theorem no_trace_emergency_wiped_unlock_denied (trace : List (CallerCtx × WholeOsOp))
    (ctx : CallerCtx) (newState : LockState)
    (hw : (execTrace bootInitState trace).lockState = .emergencyWiped) :
    (stepWholeOs (execTrace bootInitState trace) ctx (.secTransitionLock newState)).1 = .denied :=
  secTransitionLock_from_wiped_denied (execTrace bootInitState trace) ctx newState hw

theorem no_trace_boot_rollback_monotone (s : WholeOsState) (ctx : CallerCtx) (op : WholeOsOp) :
    s.bootRollbackCounter ≤ (stepWholeOs s ctx op).2.bootRollbackCounter := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp, stepLinuxOp,
    stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp, stepPocketCapUiOp,
    switchForegroundCleanFp]
  all_goals first
    | exact Nat.le_refl _
    | (split; exact Nat.le_refl _; exact Nat.le_refl _)
    | (split; rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2; exact Nat.le_refl _)
    | (repeat (first | exact Nat.le_refl _ | split))

theorem execTrace_boot_rollback_monotone (s : WholeOsState) (trace : List (CallerCtx × WholeOsOp)) :
    s.bootRollbackCounter ≤ (execTrace s trace).bootRollbackCounter := by
  induction trace generalizing s with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact Nat.le_trans (no_trace_boot_rollback_monotone s ctx op)
        (ih (stepWholeOs s ctx op).2)

theorem stepWholeOs_emergency_wiped_sticky (s : WholeOsState) (ctx : CallerCtx) (op : WholeOsOp)
    (hw : s.lockState = .emergencyWiped) :
    (stepWholeOs s ctx op).2.lockState = .emergencyWiped := by
  cases op <;> simp only [stepWholeOs, stepHalOp, stepKernOp, stepDriverMobileOp, stepLinuxOp,
    stepSysDexOp, stepBinderOp, stepSecTlsOp, stepPkgPermPlatOp, stepPocketCapUiOp,
    switchForegroundCleanFp]
  all_goals first
    | exact hw
    | (repeat (first | exact hw | rfl | split | (simp_all)))

theorem execTrace_emergency_wiped_sticky (s : WholeOsState) (trace : List (CallerCtx × WholeOsOp))
    (hw : s.lockState = .emergencyWiped) :
    (execTrace s trace).lockState = .emergencyWiped := by
  induction trace generalizing s with
  | nil => exact hw
  | cons hd tl ih =>
    cases hd with
    | mk ctx op =>
      exact ih (stepWholeOs s ctx op).2 (stepWholeOs_emergency_wiped_sticky s ctx op hw)

theorem no_trace_unattested_a11y_denied (trace : List (CallerCtx × WholeOsOp))
    (ctx : CallerCtx) (serviceId : Nat) (target : DomainId)
    (hu : (execTrace bootInitState trace).a11yAttested serviceId = false) :
    (stepWholeOs (execTrace bootInitState trace) ctx (.capA11yAction serviceId target)).1 = .denied :=
  capA11yAction_unattested_denied (execTrace bootInitState trace) ctx serviceId target hu

theorem no_trace_replay_oauth_denied (trace : List (CallerCtx × WholeOsOp))
    (ctx : CallerCtx) (nonce : Nat) (target : DomainId)
    (hs : (execTrace bootInitState trace).spentOAuthNonces nonce = true) :
    (stepWholeOs (execTrace bootInitState trace) ctx (.capOAuthCallback nonce target)).1 = .denied :=
  capOAuthCallback_replay_denied (execTrace bootInitState trace) ctx nonce target hs

theorem no_trace_dex_at_zero_install_denied (trace : List (CallerCtx × WholeOsOp))
    (ctx : CallerCtx) (pkgId appId ver : Nat) (sig isCnsa2 : Bool) :
    (stepWholeOs (execTrace bootInitState trace) ctx
      (.pkgLocalInstall pkgId appId ver sig isCnsa2 true)).1 = .denied :=
  pkgLocalInstall_dex_at_zero_denied (execTrace bootInitState trace) ctx pkgId appId ver sig isCnsa2

end BraceWholeOs
