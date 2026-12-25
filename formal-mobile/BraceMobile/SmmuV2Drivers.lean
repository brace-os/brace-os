set_option autoImplicit false

namespace BraceMobile

structure SmmuV2Cr0 where
  clientpd : Bool
  usfcfg : Bool
  gfie : Bool
  gcfgfie : Bool

def bypassDisabled (cr0 : SmmuV2Cr0) : Bool :=
  !cr0.clientpd && cr0.usfcfg

def globalFaultEnabled (cr0 : SmmuV2Cr0) : Bool :=
  cr0.gfie && cr0.gcfgfie

structure SmrEntry where
  valid : Bool
  id : BitVec 15
  mask : BitVec 15

def smrMatches (e : SmrEntry) (sid : BitVec 15) : Bool :=
  e.valid && (((sid ^^^ e.id) &&& (~~~e.mask)) == 0#15)

def smrPairDisjoint (a b : SmrEntry) : Bool :=
  !a.valid || !b.valid || (((a.id ^^^ b.id) &&& (~~~(a.mask ||| b.mask))) != 0#15)

def allDisjointFrom (e : SmrEntry) : List SmrEntry -> Bool
  | [] => true
  | x :: xs => smrPairDisjoint e x && allDisjointFrom e xs

def tableDisjoint : List SmrEntry -> Bool
  | [] => true
  | x :: xs => allDisjointFrom x xs && tableDisjoint xs

def findSmrIndexFrom : Nat -> List SmrEntry -> BitVec 15 -> Option Nat
  | _, [], _ => none
  | idx, e :: es, sid =>
      if smrMatches e sid then some idx else findSmrIndexFrom (idx + 1) es sid

def findSmrIndex (smrs : List SmrEntry) (sid : BitVec 15) : Option Nat :=
  findSmrIndexFrom 0 smrs sid

inductive S2crType where
  | fault
  | trans (cb : Nat)
  | bypass
deriving DecidableEq, Repr

structure S2crEntry where
  s2crType : S2crType
  shcfg : Nat
  memattr : Nat

def s2crNoBypass (e : S2crEntry) : Bool :=
  match e.s2crType with
  | S2crType.bypass => false
  | _ => true

def s2crCbInRange (numCb : Nat) (e : S2crEntry) : Bool :=
  match e.s2crType with
  | S2crType.trans cb => cb < numCb
  | _ => true

def s2crTableValid (s2crs : List S2crEntry) : Bool :=
  s2crs.all s2crNoBypass

def smmuV2StreamDecision
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (sid : BitVec 15) : S2crType :=
  if cr0.clientpd then
    S2crType.bypass
  else
    match findSmrIndex smrs sid with
    | none =>
        if cr0.usfcfg then S2crType.fault else S2crType.bypass
    | some idx =>
        match s2crs[idx]? with
        | some e => e.s2crType
        | none => if cr0.usfcfg then S2crType.fault else S2crType.bypass

structure ContextBank where
  id : Nat
  asid : Nat
  sctlrM : Bool
  tcrValid : Bool
  pages : List Nat
deriving DecidableEq, Repr

def cbAllowsPa (cb : ContextBank) (pa : Nat) : Bool :=
  cb.sctlrM && cb.tcrValid && cb.pages.contains pa

def pagesDisjoint (p1 p2 : List Nat) : Bool :=
  p1.all (fun p => !p2.contains p)

def cbIdsUnique : List ContextBank -> Bool
  | [] => true
  | cb :: rest => rest.all (fun x => x.id != cb.id) && cbIdsUnique rest

def cbTableValid (cbs : List ContextBank) : Bool :=
  cbIdsUnique cbs && cbs.all (fun cb => cb.sctlrM && cb.tcrValid)

def findCbById : List ContextBank -> Nat -> Option ContextBank
  | [], _ => none
  | cb :: cbs, target => if cb.id == target then some cb else findCbById cbs target

def smmuV2ConfigSecure
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (cbs : List ContextBank) : Bool :=
  bypassDisabled cr0 &&
  globalFaultEnabled cr0 &&
  tableDisjoint smrs &&
  s2crTableValid s2crs &&
  s2crs.all (s2crCbInRange cbs.length) &&
  cbTableValid cbs

def dmaAuthorized
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (cbs : List ContextBank)
    (sid : BitVec 15)
    (pa : Nat) : Bool :=
  match smmuV2StreamDecision cr0 smrs s2crs sid with
  | S2crType.trans cbId =>
      match findCbById cbs cbId with
      | some cb => cbAllowsPa cb pa
      | none => false
  | _ => false

structure TeardownState where
  s2crDetached : Bool
  tlbiCbAsidDone : Bool
  tlbGSyncDone : Bool
  gsActive : Bool
deriving DecidableEq, Repr

def smmuV2ReclaimSafe (s : TeardownState) : Bool :=
  s.s2crDetached && s.tlbiCbAsidDone && s.tlbGSyncDone && !s.gsActive

def detachS2cr (_s : TeardownState) : TeardownState :=
  { s2crDetached := true, tlbiCbAsidDone := false, tlbGSyncDone := false, gsActive := true }

def tlbiCbAsid (s : TeardownState) : TeardownState :=
  if s.s2crDetached then
    { s with tlbiCbAsidDone := true, tlbGSyncDone := false, gsActive := true }
  else s

def tlbGSync (s : TeardownState) : TeardownState :=
  if s.tlbiCbAsidDone then
    { s with tlbGSyncDone := true, gsActive := true }
  else s

def waitGSyncClear (s : TeardownState) (hwGsCleared : Bool) : TeardownState :=
  if s.tlbGSyncDone && hwGsCleared then { s with gsActive := false } else s

theorem bypassDisabled_true_iff (cr0 : SmmuV2Cr0) :
    bypassDisabled cr0 = true ↔ cr0.clientpd = false ∧ cr0.usfcfg = true := by
  unfold bypassDisabled
  cases cr0.clientpd <;> cases cr0.usfcfg <;> simp

theorem globalFaultEnabled_true_iff (cr0 : SmmuV2Cr0) :
    globalFaultEnabled cr0 = true ↔ cr0.gfie = true ∧ cr0.gcfgfie = true := by
  unfold globalFaultEnabled
  cases cr0.gfie <;> cases cr0.gcfgfie <;> simp

theorem unmatched_stream_faults_when_bypassDisabled
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (sid : BitVec 15)
    (hbp : bypassDisabled cr0 = true)
    (hunmatched : findSmrIndex smrs sid = none) :
    smmuV2StreamDecision cr0 smrs s2crs sid = S2crType.fault := by
  have h := (bypassDisabled_true_iff cr0).mp hbp
  unfold smmuV2StreamDecision
  rw [h.1, h.2, hunmatched]
  rfl

theorem missing_s2cr_faults_when_bypassDisabled
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (sid : BitVec 15)
    (idx : Nat)
    (hbp : bypassDisabled cr0 = true)
    (hfound : findSmrIndex smrs sid = some idx)
    (hmiss : s2crs[idx]? = none) :
    smmuV2StreamDecision cr0 smrs s2crs sid = S2crType.fault := by
  have h := (bypassDisabled_true_iff cr0).mp hbp
  unfold smmuV2StreamDecision
  rw [h.1, h.2, hfound]
  simp [hmiss]

theorem no_bypass_decision_when_secure
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (sid : BitVec 15)
    (hbp : bypassDisabled cr0 = true)
    (hs2cr : s2crTableValid s2crs = true) :
    smmuV2StreamDecision cr0 smrs s2crs sid ≠ S2crType.bypass := by
  have h := (bypassDisabled_true_iff cr0).mp hbp
  unfold smmuV2StreamDecision
  rw [h.1, h.2]
  cases hfind : findSmrIndex smrs sid with
  | none => simp
  | some idx =>
      cases hget : s2crs[idx]? with
      | none => simp [hget]
      | some e =>
          simp only [hget]
          have hmem : e ∈ s2crs := List.mem_of_getElem? hget
          have hnb : s2crNoBypass e = true := List.all_eq_true.mp hs2cr e hmem
          unfold s2crNoBypass at hnb
          cases ht : e.s2crType <;> simp_all

theorem witness_bypass_clientpd_true :
    bypassDisabled { clientpd := true, usfcfg := true, gfie := true, gcfgfie := true } = false ∧
    smmuV2StreamDecision
      { clientpd := true, usfcfg := true, gfie := true, gcfgfie := true }
      [] [] 0x0042#15 = S2crType.bypass := by
  constructor <;> decide

theorem witness_bypass_usfcfg_false :
    bypassDisabled { clientpd := false, usfcfg := false, gfie := true, gcfgfie := true } = false ∧
    smmuV2StreamDecision
      { clientpd := false, usfcfg := false, gfie := true, gcfgfie := true }
      [] [] 0x0042#15 = S2crType.bypass := by
  constructor <;> decide

theorem smrMatches_self (e : SmrEntry) (hv : e.valid = true) :
    smrMatches e e.id = true := by
  unfold smrMatches
  rw [hv]
  simp

theorem smrPairDisjoint_symm (a b : SmrEntry) :
    smrPairDisjoint a b = smrPairDisjoint b a := by
  unfold smrPairDisjoint
  rw [Bool.or_comm (!a.valid) (!b.valid)]
  have h1 : a.id ^^^ b.id = b.id ^^^ a.id := BitVec.xor_comm a.id b.id
  have h2 : a.mask ||| b.mask = b.mask ||| a.mask := BitVec.or_comm a.mask b.mask
  rw [h1, h2]

theorem smrPairDisjoint_no_multimatch
    (a b : SmrEntry)
    (hdisj : smrPairDisjoint a b = true)
    (sid : BitVec 15) :
    !(smrMatches a sid && smrMatches b sid) = true := by
  by_cases hboth : smrMatches a sid && smrMatches b sid
  · exfalso
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hboth
    unfold smrMatches at ha hb
    have ⟨hva, hma⟩ := Bool.and_eq_true_iff.mp ha
    have ⟨hvb, hmb⟩ := Bool.and_eq_true_iff.mp hb
    have hza : (sid ^^^ a.id) &&& (~~~a.mask) = 0#15 := beq_iff_eq.mp hma
    have hzb : (sid ^^^ b.id) &&& (~~~b.mask) = 0#15 := beq_iff_eq.mp hmb
    unfold smrPairDisjoint at hdisj
    rw [hva, hvb] at hdisj
    simp at hdisj
    have hdiff_zero : (a.id ^^^ b.id) &&& (~~~(a.mask ||| b.mask)) = 0#15 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hba : ((sid ^^^ a.id) &&& (~~~a.mask)).getLsbD i = false := by
        rw [hza]; simp
      have hbb : ((sid ^^^ b.id) &&& (~~~b.mask)).getLsbD i = false := by
        rw [hzb]; simp
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_or, hi,
        decide_true, Bool.true_and, BitVec.getLsbD_zero] at hba hbb ⊢
      cases hsi : sid.getLsbD i <;>
        cases hai : a.id.getLsbD i <;>
        cases hbi : b.id.getLsbD i <;>
        cases hma' : a.mask.getLsbD i <;>
        cases hmb' : b.mask.getLsbD i <;>
        simp_all
    exact hdisj hdiff_zero
  · cases h : smrMatches a sid && smrMatches b sid
    · rfl
    · exact False.elim (hboth h)

theorem smrPairDisjoint_complete
    (a b : SmrEntry)
    (hover : smrPairDisjoint a b = false) :
    ∃ sid : BitVec 15, smrMatches a sid = true ∧ smrMatches b sid = true := by
  unfold smrPairDisjoint at hover
  have h1 := (Bool.or_eq_false_iff.mp hover)
  have h2 := (Bool.or_eq_false_iff.mp h1.1)
  have hva : a.valid = true := by cases h : a.valid <;> simp_all
  have hvb : b.valid = true := by cases h : b.valid <;> simp_all
  have hdiff : (a.id ^^^ b.id) &&& (~~~(a.mask ||| b.mask)) = 0#15 := by
    have hne : (((a.id ^^^ b.id) &&& (~~~(a.mask ||| b.mask))) != 0#15) = false := h1.2
    cases hc : (((a.id ^^^ b.id) &&& (~~~(a.mask ||| b.mask))) == 0#15)
    · exfalso; simp [bne, hc] at hne
    · exact beq_iff_eq.mp hc
  let sid : BitVec 15 := (a.id &&& (~~~a.mask)) ||| (b.id &&& a.mask)
  refine ⟨sid, ?_, ?_⟩
  · unfold smrMatches
    rw [hva]; simp only [Bool.true_and, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [sid, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
      BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    cases hai : a.id.getLsbD i <;> cases hbi : b.id.getLsbD i <;>
      cases hma : a.mask.getLsbD i <;> simp
  · unfold smrMatches
    rw [hvb]; simp only [Bool.true_and, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hdb : ((a.id ^^^ b.id) &&& (~~~(a.mask ||| b.mask))).getLsbD i = false := by
      rw [hdiff]; simp
    simp only [sid, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
      BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hdb ⊢
    cases hai : a.id.getLsbD i <;> cases hbi : b.id.getLsbD i <;>
      cases hma : a.mask.getLsbD i <;> cases hmb : b.mask.getLsbD i <;> simp_all

theorem allDisjointFrom_mem
    (e x : SmrEntry)
    (xs : List SmrEntry)
    (hall : allDisjointFrom e xs = true)
    (hmem : x ∈ xs) :
    smrPairDisjoint e x = true := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
      unfold allDisjointFrom at hall
      have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hall
      cases List.mem_cons.mp hmem with
      | inl heq => subst heq; exact hhead
      | inr hrest => exact ih htail hrest

theorem tableDisjoint_pair_lt
    (smrs : List SmrEntry)
    (htd : tableDisjoint smrs = true)
    (i j : Nat)
    (ei ej : SmrEntry)
    (hlt : i < j)
    (hi : smrs[i]? = some ei)
    (hj : smrs[j]? = some ej) :
    smrPairDisjoint ei ej = true := by
  induction smrs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
      unfold tableDisjoint at htd
      have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp htd
      cases i with
      | zero =>
          simp at hi
          subst hi
          cases j with
          | zero => omega
          | succ j' =>
              simp at hj
              exact allDisjointFrom_mem x ej xs hhead (List.mem_of_getElem? hj)
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp at hi hj
              exact ih htail i' j' (by omega) hi hj

theorem tableDisjoint_no_pair_multimatch
    (smrs : List SmrEntry)
    (htd : tableDisjoint smrs = true)
    (i j : Nat)
    (ei ej : SmrEntry)
    (hne : i ≠ j)
    (hi : smrs[i]? = some ei)
    (hj : smrs[j]? = some ej)
    (sid : BitVec 15) :
    !(smrMatches ei sid && smrMatches ej sid) = true := by
  by_cases hlt : i < j
  · exact smrPairDisjoint_no_multimatch ei ej (tableDisjoint_pair_lt smrs htd i j ei ej hlt hi hj) sid
  · have hgt : j < i := by omega
    have hdisj : smrPairDisjoint ej ei = true :=
      tableDisjoint_pair_lt smrs htd j i ej ei hgt hj hi
    rw [smrPairDisjoint_symm] at hdisj
    exact smrPairDisjoint_no_multimatch ei ej hdisj sid

theorem witness_smr_multimatch_attack :
    let a : SmrEntry := { valid := true, id := 0x0100#15, mask := 0x000F#15 }
    let b : SmrEntry := { valid := true, id := 0x0104#15, mask := 0x0003#15 }
    let sid : BitVec 15 := 0x0105#15
    smrPairDisjoint a b = false ∧ smrMatches a sid = true ∧ smrMatches b sid = true := by
  decide

theorem witness_smr_disjoint_pass :
    let a : SmrEntry := { valid := true, id := 0x0100#15, mask := 0x000F#15 }
    let b : SmrEntry := { valid := true, id := 0x0110#15, mask := 0x000F#15 }
    smrPairDisjoint a b = true := by
  decide

theorem findCbById_unique (cbs : List ContextBank) (cb : ContextBank)
    (huniq : cbIdsUnique cbs = true)
    (hmem : cb ∈ cbs) :
    findCbById cbs cb.id = some cb := by
  induction cbs with
  | nil => cases hmem
  | cons x xs ih =>
      unfold cbIdsUnique at huniq
      have ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp huniq
      unfold findCbById
      cases List.mem_cons.mp hmem with
      | inl heq =>
          subst heq
          simp
      | inr hrest =>
          have hne : x.id ≠ cb.id := by
            have h := List.all_eq_true.mp hhead cb hrest
            simpa [bne_iff_ne] using Ne.symm (by simpa [bne_iff_ne] using h)
          have hbeq : (x.id == cb.id) = false := beq_false_of_ne hne
          simp [hbeq]
          exact ih htail hrest

theorem dmaAuthorized_requires_sctlrM
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (cbs : List ContextBank)
    (sid : BitVec 15)
    (pa : Nat)
    (hauth : dmaAuthorized cr0 smrs s2crs cbs sid pa = true) :
    ∃ cb, cb ∈ cbs ∧ cb.sctlrM = true ∧ cb.tcrValid = true ∧ pa ∈ cb.pages := by
  unfold dmaAuthorized at hauth
  cases hdec : smmuV2StreamDecision cr0 smrs s2crs sid with
  | fault => simp [hdec] at hauth
  | bypass => simp [hdec] at hauth
  | trans cbId =>
      simp only [hdec] at hauth
      cases hfind : findCbById cbs cbId with
      | none => simp [hfind] at hauth
      | some cb =>
          simp only [hfind] at hauth
          have hmem : cb ∈ cbs := by
            induction cbs with
            | nil => simp [findCbById] at hfind
            | cons x xs ih =>
                unfold findCbById at hfind
                split at hfind
                · injection hfind with hx; subst hx; exact List.mem_cons_self
                · exact List.mem_cons_of_mem x (ih hfind)
          unfold cbAllowsPa at hauth
          have h1 := Bool.and_eq_true_iff.mp hauth
          have h2 := Bool.and_eq_true_iff.mp h1.1
          exact ⟨cb, hmem, h2.1, h2.2, List.contains_iff_mem.mp h1.2⟩

theorem cross_domain_cb_dma_isolation
    (cbA cbB : ContextBank)
    (pa : Nat)
    (hdisj : pagesDisjoint cbA.pages cbB.pages = true)
    (hallowA : cbAllowsPa cbA pa = true) :
    cbAllowsPa cbB pa = false := by
  unfold cbAllowsPa at hallowA ⊢
  unfold pagesDisjoint at hdisj
  have hmemA : pa ∈ cbA.pages := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hallowA).2
  have hnotB : (!cbB.pages.contains pa) = true := List.all_eq_true.mp hdisj pa hmemA
  have hcbF : cbB.pages.contains pa = false := by simpa using hnotB
  rw [hcbF, Bool.and_false]

theorem smmu_secure_config_dma_isolation
    (cr0 : SmmuV2Cr0)
    (smrs : List SmrEntry)
    (s2crs : List S2crEntry)
    (cbs : List ContextBank)
    (cbA cbB : ContextBank)
    (sidA sidB : BitVec 15)
    (pa : Nat)
    (hsec : smmuV2ConfigSecure cr0 smrs s2crs cbs = true)
    (hmemA : cbA ∈ cbs)
    (hmemB : cbB ∈ cbs)
    (hdecA : smmuV2StreamDecision cr0 smrs s2crs sidA = S2crType.trans cbA.id)
    (hdecB : smmuV2StreamDecision cr0 smrs s2crs sidB = S2crType.trans cbB.id)
    (hdisj : pagesDisjoint cbA.pages cbB.pages = true)
    (hauthA : dmaAuthorized cr0 smrs s2crs cbs sidA pa = true) :
    dmaAuthorized cr0 smrs s2crs cbs sidB pa = false := by
  unfold smmuV2ConfigSecure cbTableValid at hsec
  have huniq : cbIdsUnique cbs = true := by
    simp only [Bool.and_eq_true] at hsec
    exact hsec.2.1
  have hfindA : findCbById cbs cbA.id = some cbA := findCbById_unique cbs cbA huniq hmemA
  have hfindB : findCbById cbs cbB.id = some cbB := findCbById_unique cbs cbB huniq hmemB
  unfold dmaAuthorized at hauthA ⊢
  rw [hdecA] at hauthA
  simp only [hfindA] at hauthA
  rw [hdecB]
  simp only [hfindB]
  exact cross_domain_cb_dma_isolation cbA cbB pa hdisj hauthA

theorem smmu_disabled_sctlrM_denies_dma (cb : ContextBank) (pa : Nat)
    (hOff : cb.sctlrM = false) :
    cbAllowsPa cb pa = false := by
  unfold cbAllowsPa
  simp [hOff]

theorem smmuV2ReclaimSafe_ordered_teardown (s : TeardownState) :
    smmuV2ReclaimSafe (waitGSyncClear (tlbGSync (tlbiCbAsid (detachS2cr s))) true) = true := by
  unfold detachS2cr tlbiCbAsid tlbGSync waitGSyncClear smmuV2ReclaimSafe
  simp

theorem detachS2cr_invalidates_stale_flags (s : TeardownState) :
    smmuV2ReclaimSafe (detachS2cr s) = false := by
  unfold detachS2cr smmuV2ReclaimSafe
  simp

theorem tlbiCbAsid_invalidates_stale_sync (s : TeardownState) :
    smmuV2ReclaimSafe (tlbiCbAsid s) = false := by
  unfold tlbiCbAsid smmuV2ReclaimSafe
  split
  · simp
  · rename_i hn
    have hfalse : s.s2crDetached = false := by
      cases hc : s.s2crDetached <;> simp_all
    simp [hfalse]

theorem tlbGSync_keeps_gsActive (s : TeardownState) :
    smmuV2ReclaimSafe (tlbGSync s) = false := by
  unfold tlbGSync smmuV2ReclaimSafe
  split
  · simp
  · rename_i hn
    have hfalse : s.tlbiCbAsidDone = false := by
      cases hc : s.tlbiCbAsidDone <;> simp_all
    simp [hfalse]

theorem waitGSyncClear_timeout_not_reclaimSafe (s : TeardownState)
    (hActive : s.gsActive = true) :
    smmuV2ReclaimSafe (waitGSyncClear s false) = false := by
  unfold waitGSyncClear smmuV2ReclaimSafe
  simp [hActive]

theorem smmuV2ReclaimSafe_false_before_detach (s : TeardownState) (h : s.s2crDetached = false) :
    smmuV2ReclaimSafe s = false := by
  unfold smmuV2ReclaimSafe
  rw [h]
  simp

theorem smmuV2ReclaimSafe_false_before_tlbi (s : TeardownState) (h : s.tlbiCbAsidDone = false) :
    smmuV2ReclaimSafe s = false := by
  unfold smmuV2ReclaimSafe
  rw [h]
  simp

theorem smmuV2ReclaimSafe_false_before_sync (s : TeardownState) (h : s.tlbGSyncDone = false) :
    smmuV2ReclaimSafe s = false := by
  unfold smmuV2ReclaimSafe
  rw [h]
  simp

theorem smmuV2ReclaimSafe_false_while_gsActive (s : TeardownState) (h : s.gsActive = true) :
    smmuV2ReclaimSafe s = false := by
  unfold smmuV2ReclaimSafe
  rw [h]
  simp

theorem tlbi_without_detach_not_reclaimSafe
    (s : TeardownState)
    (hw : Bool)
    (h : s.s2crDetached = false) :
    smmuV2ReclaimSafe (waitGSyncClear (tlbGSync (tlbiCbAsid s)) hw) = false := by
  unfold tlbiCbAsid
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold tlbGSync waitGSyncClear
  split
  · split
    · exact smmuV2ReclaimSafe_false_before_detach _ h
    · exact smmuV2ReclaimSafe_false_before_detach _ h
  · split
    · exact smmuV2ReclaimSafe_false_before_detach _ h
    · exact smmuV2ReclaimSafe_false_before_detach _ h

def slotMask (slot : BitVec 5) : BitVec 32 :=
  1#32 <<< slot.toNat

def setDoorbellMask (dbr : BitVec 32) (slot : BitVec 5) : BitVec 32 :=
  dbr ||| (1#32 <<< slot.toNat)

def clearDoorbellMask (slot : BitVec 5) : BitVec 32 :=
  ~~~(1#32 <<< slot.toNat)

def applyUtrlClr (dbr : BitVec 32) (clrMask : BitVec 32) : BitVec 32 :=
  dbr &&& clrMask

private theorem one_shiftLeft_getLsbD (n k : Nat) (hk : k < 32) :
    (1#32 <<< n).getLsbD k = (k == n) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hkn : k < n
  · have hne : (k == n) = false := beq_false_of_ne (by omega)
    simp [hk, hkn, hne]
  · simp only [hk, decide_true, Bool.true_and, hkn, decide_false, Bool.not_false]
    change (BitVec.ofNat 32 1).getLsbD (k - n) = (k == n)
    have hlt : k - n < 32 := by omega
    rw [BitVec.getLsbD_ofNat]
    simp only [hlt, decide_true, Bool.true_and]
    by_cases heq : k = n
    · subst heq; simp
    · have hne : (k == n) = false := beq_false_of_ne heq
      rw [hne]
      cases hsub : k - n with
      | zero => omega
      | succ m => simp [Nat.testBit_succ]

theorem setDoorbellMask_sets_target (dbr : BitVec 32) (slot : BitVec 5) :
    (setDoorbellMask dbr slot).getLsbD slot.toNat = true := by
  unfold setDoorbellMask
  rw [BitVec.getLsbD_or, one_shiftLeft_getLsbD slot.toNat slot.toNat slot.isLt]
  simp

theorem setDoorbellMask_preserves_other
    (dbr : BitVec 32)
    (slot : BitVec 5)
    (k : Nat)
    (hk : k < 32)
    (hne : k ≠ slot.toNat) :
    (setDoorbellMask dbr slot).getLsbD k = dbr.getLsbD k := by
  unfold setDoorbellMask
  rw [BitVec.getLsbD_or, one_shiftLeft_getLsbD slot.toNat k hk]
  have hbeq : (k == slot.toNat) = false := beq_false_of_ne hne
  simp [hbeq]

theorem clearDoorbellMask_cancels_target (dbr : BitVec 32) (slot : BitVec 5) :
    (applyUtrlClr dbr (clearDoorbellMask slot)).getLsbD slot.toNat = false := by
  unfold applyUtrlClr clearDoorbellMask
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
    one_shiftLeft_getLsbD slot.toNat slot.toNat slot.isLt]
  simp

theorem clearDoorbellMask_preserves_other
    (dbr : BitVec 32)
    (slot : BitVec 5)
    (k : Nat)
    (hk : k < 32)
    (hne : k ≠ slot.toNat) :
    (applyUtrlClr dbr (clearDoorbellMask slot)).getLsbD k = dbr.getLsbD k := by
  unfold applyUtrlClr clearDoorbellMask
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
    one_shiftLeft_getLsbD slot.toNat k hk]
  have hbeq : (k == slot.toNat) = false := beq_false_of_ne hne
  simp [hbeq, hk]

theorem clearDoorbellMask_exact_single_bit
    (dbr : BitVec 32)
    (slot : BitVec 5)
    (k : Nat)
    (hk : k < 32) :
    (applyUtrlClr (setDoorbellMask dbr slot) (clearDoorbellMask slot)).getLsbD k =
      (if k = slot.toNat then false else dbr.getLsbD k) := by
  by_cases heq : k = slot.toNat
  · subst heq
    simp [clearDoorbellMask_cancels_target]
  · simp [heq, clearDoorbellMask_preserves_other _ slot k hk heq,
      setDoorbellMask_preserves_other dbr slot k hk heq]

theorem witness_utrlclr_positive_mask_polarity_bug :
    let dbr : BitVec 32 := 0xFFFFFFFF#32
    let slot : BitVec 5 := 5#5
    let buggyClr : BitVec 32 := applyUtrlClr dbr (slotMask slot)
    buggyClr.getLsbD 5 = true ∧
    buggyClr.getLsbD 0 = false ∧
    buggyClr.getLsbD 31 = false ∧
    buggyClr = 0x00000020#32 := by
  decide

theorem witness_utrlclr_negative_mask_correct :
    let dbr : BitVec 32 := 0xFFFFFFFF#32
    let slot : BitVec 5 := 5#5
    let fixedClr : BitVec 32 := applyUtrlClr dbr (clearDoorbellMask slot)
    fixedClr.getLsbD 5 = false ∧
    fixedClr.getLsbD 0 = true ∧
    fixedClr.getLsbD 31 = true ∧
    fixedClr = 0xFFFFFFDF#32 := by
  decide

structure UfsSlotState where
  inFlight : Bool
  quiesced : Bool
  devGen : Nat
  armedGen : Nat
deriving DecidableEq, Repr

def canRearm (s : UfsSlotState) (curDevGen : Nat) : Bool :=
  !s.inFlight && s.quiesced && (s.armedGen < curDevGen) && (s.devGen ≤ curDevGen)

def armSlot (s : UfsSlotState) (curDevGen : Nat) : Option UfsSlotState :=
  if canRearm s curDevGen then
    some { inFlight := true, quiesced := false, devGen := curDevGen, armedGen := curDevGen }
  else
    none

def abortAndQuiesce (s : UfsSlotState) (newDevGen : Nat) (utrlClrCleared : Bool) : Option UfsSlotState :=
  if utrlClrCleared && s.devGen < newDevGen then
    some { inFlight := false, quiesced := true, devGen := newDevGen, armedGen := s.armedGen }
  else
    none

theorem armSlot_rejects_inflight (s : UfsSlotState) (g : Nat) (h : s.inFlight = true) :
    armSlot s g = none := by
  unfold armSlot canRearm
  rw [h]
  simp

theorem armSlot_rejects_unquiesced (s : UfsSlotState) (g : Nat) (h : s.quiesced = false) :
    armSlot s g = none := by
  unfold armSlot canRearm
  rw [h]
  simp

theorem armSlot_rejects_stale_gen (s : UfsSlotState) (g : Nat) (h : g ≤ s.armedGen) :
    armSlot s g = none := by
  unfold armSlot canRearm
  have hlt : ¬ (s.armedGen < g) := by omega
  simp [hlt]

theorem armSlot_rejects_devGen_rollback (s : UfsSlotState) (g : Nat) (h : g < s.devGen) :
    armSlot s g = none := by
  unfold armSlot canRearm
  have hle : ¬ (s.devGen ≤ g) := by omega
  simp [hle]

theorem armSlot_succeeds_only_when_safe
    (s s' : UfsSlotState)
    (g : Nat)
    (h : armSlot s g = some s') :
    s.inFlight = false ∧ s.quiesced = true ∧ s.armedGen < g ∧ s.devGen ≤ g ∧
    s'.inFlight = true ∧ s'.quiesced = false ∧ s'.devGen = g ∧ s'.armedGen = g := by
  unfold armSlot canRearm at h
  split at h
  · rename_i hcond
    injection h with hs
    subst hs
    cases hin : s.inFlight <;> cases hq : s.quiesced <;> simp_all
  · contradiction

theorem abort_rejects_uncleared_utrlclr (s : UfsSlotState) (newGen : Nat) :
    abortAndQuiesce s newGen false = none := by
  unfold abortAndQuiesce
  simp

theorem abort_requires_gen_increment
    (s s' : UfsSlotState)
    (newGen : Nat)
    (utrlClrCleared : Bool)
    (h : abortAndQuiesce s newGen utrlClrCleared = some s') :
    utrlClrCleared = true ∧ s.devGen < newGen ∧
    s'.inFlight = false ∧ s'.quiesced = true ∧ s'.devGen = newGen := by
  unfold abortAndQuiesce at h
  split at h
  · rename_i hcond
    injection h with hs
    subst hs
    cases utrlClrCleared <;> simp_all
  · contradiction

def adma2MaxSteps : Nat := 256
def adma2MaxSegLen : Nat := 65536

structure Adma2Attr where
  valid : Bool
  endFlag : Bool
  intFlag : Bool
  act : BitVec 2
deriving DecidableEq, Repr

def attrActTran (a : Adma2Attr) : Bool := a.act == 2#2
def attrActLink (a : Adma2Attr) : Bool := a.act == 3#2
def attrValid (a : Adma2Attr) : Bool := a.valid && (a.act != 1#2)
def attrEnd (a : Adma2Attr) : Bool := a.endFlag

def decodeAdma2Len (rawLen : Nat) : Nat :=
  if rawLen == 0 then adma2MaxSegLen else rawLen

structure Adma2Desc where
  attr : Adma2Attr
  addr : Nat
  len : Nat
  linkTarget : Nat
deriving DecidableEq, Repr

structure DmaSegment where
  addr : Nat
  len : Nat
deriving DecidableEq, Repr

def segContained (bufBase bufLimit : Nat) (seg : DmaSegment) : Bool :=
  (bufBase ≤ seg.addr) &&
  (seg.addr ≤ bufLimit) &&
  (seg.len ≤ bufLimit - seg.addr) &&
  (seg.addr % 4 == 0) &&
  (1 ≤ seg.len) &&
  (seg.len ≤ adma2MaxSegLen)

inductive Adma2Result where
  | complete (segs : List DmaSegment)
  | faultInvalid
  | faultCycle
  | faultBounds
  | faultFuelExhausted
  | faultStepLimit
deriving DecidableEq, Repr

structure Adma2WalkState where
  idx : Nat
  visited : List Nat
  emitted : List DmaSegment
deriving DecidableEq, Repr

def walkAdma2Fuel
    (fuel : Nat)
    (descs : List Adma2Desc)
    (bufBase bufLimit : Nat)
    (st : Adma2WalkState) : Adma2Result :=
  match fuel with
  | 0 => Adma2Result.faultFuelExhausted
  | n + 1 =>
      if st.visited.length ≥ adma2MaxSteps then
        Adma2Result.faultStepLimit
      else if st.visited.contains st.idx then
        Adma2Result.faultCycle
      else
        match descs[st.idx]? with
        | none => Adma2Result.faultInvalid
        | some d =>
            if !attrValid d.attr then
              Adma2Result.faultInvalid
            else if attrActLink d.attr then
              if attrEnd d.attr then
                Adma2Result.faultInvalid
              else if d.linkTarget == st.idx || (st.idx :: st.visited).contains d.linkTarget then
                Adma2Result.faultCycle
              else
                walkAdma2Fuel n descs bufBase bufLimit
                  { idx := d.linkTarget, visited := st.idx :: st.visited, emitted := st.emitted }
            else if attrActTran d.attr then
              if d.len > 65535 then
                Adma2Result.faultInvalid
              else
                let seg : DmaSegment := { addr := d.addr, len := decodeAdma2Len d.len }
                if !segContained bufBase bufLimit seg then
                  Adma2Result.faultBounds
                else
                  let emitted' := seg :: st.emitted
                  if attrEnd d.attr then
                    Adma2Result.complete emitted'.reverse
                  else
                    walkAdma2Fuel n descs bufBase bufLimit
                      { idx := st.idx + 1, visited := st.idx :: st.visited, emitted := emitted' }
            else
              if attrEnd d.attr then
                if st.emitted.isEmpty then
                  Adma2Result.faultInvalid
                else
                  Adma2Result.complete st.emitted.reverse
              else
                walkAdma2Fuel n descs bufBase bufLimit
                  { idx := st.idx + 1, visited := st.idx :: st.visited, emitted := st.emitted }

def walkAdma2 (fuel : Nat) (descs : List Adma2Desc) (bufBase bufLimit : Nat) : Adma2Result :=
  walkAdma2Fuel fuel descs bufBase bufLimit { idx := 0, visited := [], emitted := [] }

theorem decodeAdma2Len_zero : decodeAdma2Len 0 = 65536 := rfl

theorem decodeAdma2Len_pos_le (rawLen : Nat) (hle : rawLen ≤ 65535) :
    1 ≤ decodeAdma2Len rawLen ∧ decodeAdma2Len rawLen ≤ 65536 := by
  unfold decodeAdma2Len adma2MaxSegLen
  by_cases hz : rawLen = 0
  · simp [hz]
  · simp [hz]; omega

theorem walkAdma2Fuel_zero_exhausted
    (descs : List Adma2Desc)
    (bufBase bufLimit : Nat)
    (st : Adma2WalkState) :
    walkAdma2Fuel 0 descs bufBase bufLimit st = Adma2Result.faultFuelExhausted := rfl

theorem walkAdma2Fuel_steps_bounded
    (fuel : Nat)
    (descs : List Adma2Desc)
    (bufBase bufLimit : Nat)
    (st : Adma2WalkState)
    (segs : List DmaSegment)
    (h : walkAdma2Fuel fuel descs bufBase bufLimit st = Adma2Result.complete segs) :
    segs.length ≤ st.emitted.length + fuel := by
  induction fuel generalizing st with
  | zero => simp [walkAdma2Fuel] at h
  | succ n ih =>
      unfold walkAdma2Fuel at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · cases hget : descs[st.idx]? with
          | none => simp [hget] at h
          | some d =>
              simp only [hget] at h
              split at h
              · contradiction
              · split at h
                · split at h
                  · contradiction
                  · split at h
                    · contradiction
                    · have hrec := ih _ h
                      dsimp only at hrec
                      omega
                · split at h
                  · split at h
                    · contradiction
                    · split at h
                      · contradiction
                      · split at h
                        · injection h with hs
                          subst hs
                          simp only [List.length_reverse, List.length_cons]
                          omega
                        · have hrec := ih _ h
                          simp only [List.length_cons] at hrec
                          omega
                  · split at h
                    · split at h
                      · contradiction
                      · injection h with hs
                        subst hs
                        simp only [List.length_reverse]
                        omega
                    · have hrec := ih _ h
                      dsimp only at hrec
                      omega

theorem walkAdma2Fuel_all_segments_contained
    (fuel : Nat)
    (descs : List Adma2Desc)
    (bufBase bufLimit : Nat)
    (st : Adma2WalkState)
    (segs : List DmaSegment)
    (hinit : ∀ s ∈ st.emitted, segContained bufBase bufLimit s = true)
    (h : walkAdma2Fuel fuel descs bufBase bufLimit st = Adma2Result.complete segs) :
    ∀ s ∈ segs, segContained bufBase bufLimit s = true := by
  induction fuel generalizing st with
  | zero => simp [walkAdma2Fuel] at h
  | succ n ih =>
      unfold walkAdma2Fuel at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · cases hget : descs[st.idx]? with
          | none => simp [hget] at h
          | some d =>
              simp only [hget] at h
              split at h
              · contradiction
              · split at h
                · split at h
                  · contradiction
                  · split at h
                    · contradiction
                    · exact ih { idx := d.linkTarget, visited := st.idx :: st.visited, emitted := st.emitted } hinit h
                · split at h
                  · split at h
                    · contradiction
                    · split at h
                      · contradiction
                      · rename_i hnotoob
                        have hseg : segContained bufBase bufLimit
                            { addr := d.addr, len := decodeAdma2Len d.len } = true := by
                          cases hc : segContained bufBase bufLimit
                              { addr := d.addr, len := decodeAdma2Len d.len }
                          · simp [hc] at hnotoob
                          · rfl
                        have hinit' : ∀ s ∈ ({ addr := d.addr, len := decodeAdma2Len d.len } : DmaSegment) :: st.emitted,
                            segContained bufBase bufLimit s = true := by
                          intro s hs
                          cases List.mem_cons.mp hs with
                          | inl heq => subst heq; exact hseg
                          | inr hrest => exact hinit s hrest
                        split at h
                        · injection h with hs
                          subst hs
                          intro s hsrev
                          exact hinit' s (List.mem_reverse.mp hsrev)
                        · exact ih { idx := st.idx + 1, visited := st.idx :: st.visited,
                                     emitted := { addr := d.addr, len := decodeAdma2Len d.len } :: st.emitted } hinit' h
                  · split at h
                    · split at h
                      · contradiction
                      · injection h with hs
                        subst hs
                        intro s hsrev
                        exact hinit s (List.mem_reverse.mp hsrev)
                    · exact ih { idx := st.idx + 1, visited := st.idx :: st.visited, emitted := st.emitted } hinit h

theorem walkAdma2_start_all_segments_contained
    (fuel : Nat)
    (descs : List Adma2Desc)
    (bufBase bufLimit : Nat)
    (segs : List DmaSegment)
    (h : walkAdma2 fuel descs bufBase bufLimit = Adma2Result.complete segs) :
    ∀ s ∈ segs, segContained bufBase bufLimit s = true :=
  walkAdma2Fuel_all_segments_contained fuel descs bufBase bufLimit
    { idx := 0, visited := [], emitted := [] } segs (fun _ hs => by cases hs) h

theorem segContained_sound
    (bufBase bufLimit : Nat)
    (seg : DmaSegment)
    (h : segContained bufBase bufLimit seg = true) :
    bufBase ≤ seg.addr ∧
    seg.addr + seg.len ≤ bufLimit ∧
    seg.addr % 4 = 0 ∧
    1 ≤ seg.len ∧
    seg.len ≤ 65536 := by
  unfold segContained adma2MaxSegLen at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, by omega, h.1.1.2, h.1.2, h.2⟩

theorem witness_adma2_zero_len_rejected_at_limit :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 2#2 },
        addr := 4096, len := 0, linkTarget := 0 }
    walkAdma2 4 [d0] 0 4096 = Adma2Result.faultBounds := by
  decide

theorem witness_adma2_zero_len_decoded_65536 :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 2#2 },
        addr := 4096, len := 0, linkTarget := 0 }
    walkAdma2 4 [d0] 4096 (4096 + 65536) = Adma2Result.complete [{ addr := 4096, len := 65536 }] := by
  decide

theorem witness_adma2_link_with_end_rejected :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 3#2 },
        addr := 0, len := 0, linkTarget := 1 }
    let d1 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 2#2 },
        addr := 0, len := 512, linkTarget := 0 }
    walkAdma2 4 [d0, d1] 0 4096 = Adma2Result.faultInvalid := by
  decide

theorem witness_adma2_empty_nop_end_rejected :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 0#2 },
        addr := 0, len := 0, linkTarget := 0 }
    walkAdma2 4 [d0] 0 4096 = Adma2Result.faultInvalid := by
  decide

theorem witness_adma2_unaligned_addr_rejected :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 2#2 },
        addr := 0x1002, len := 512, linkTarget := 0 }
    walkAdma2 4 [d0] 0x1000 0x2000 = Adma2Result.faultBounds := by
  decide

theorem witness_adma2_below_bufBase_rejected :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 2#2 },
        addr := 0x0F00, len := 256, linkTarget := 0 }
    walkAdma2 4 [d0] 0x1000 0x2000 = Adma2Result.faultBounds := by
  decide

theorem witness_adma2_valid_chain :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := false, intFlag := false, act := 2#2 },
        addr := 0x1000, len := 0x200, linkTarget := 0 }
    let d1 : Adma2Desc :=
      { attr := { valid := true, endFlag := false, intFlag := false, act := 3#2 },
        addr := 0, len := 0, linkTarget := 3 }
    let d2 : Adma2Desc :=
      { attr := { valid := false, endFlag := false, intFlag := false, act := 0#2 },
        addr := 0, len := 0, linkTarget := 0 }
    let d3 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := true, act := 2#2 },
        addr := 0x1400, len := 0x100, linkTarget := 0 }
    walkAdma2 8 [d0, d1, d2, d3] 0x1000 0x2000 =
      Adma2Result.complete [{ addr := 0x1000, len := 0x200 }, { addr := 0x1400, len := 0x100 }] := by
  decide

theorem witness_adma2_self_loop_rejected :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := false, intFlag := false, act := 3#2 },
        addr := 0, len := 0, linkTarget := 0 }
    walkAdma2 16 [d0] 0 0x2000 = Adma2Result.faultCycle := by
  decide

theorem witness_adma2_two_cycle_rejected :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := false, intFlag := false, act := 3#2 },
        addr := 0, len := 0, linkTarget := 1 }
    let d1 : Adma2Desc :=
      { attr := { valid := true, endFlag := false, intFlag := false, act := 3#2 },
        addr := 0, len := 0, linkTarget := 0 }
    walkAdma2 16 [d0, d1] 0 0x2000 = Adma2Result.faultCycle := by
  decide

theorem witness_adma2_oob_rejected :
    let d0 : Adma2Desc :=
      { attr := { valid := true, endFlag := true, intFlag := false, act := 2#2 },
        addr := 0x1F00, len := 0x200, linkTarget := 0 }
    walkAdma2 4 [d0] 0x1000 0x2000 = Adma2Result.faultBounds := by
  decide

structure TrbSlot where
  paramLo : BitVec 32
  paramHi : BitVec 32
  status : BitVec 32
  controlCycle : Bool
  isLink : Bool
  toggleCycle : Bool
  written : Bool
deriving DecidableEq, Repr

def initDataSlot : TrbSlot :=
  { paramLo := 0#32, paramHi := 0#32, status := 0#32,
    controlCycle := false, isLink := false, toggleCycle := false, written := false }

def initLinkSlot (toggle : Bool) : TrbSlot :=
  { paramLo := 0#32, paramHi := 0#32, status := 0#32,
    controlCycle := false, isLink := true, toggleCycle := toggle, written := false }

def writePayload (slot : TrbSlot) (pLo pHi st : BitVec 32) : TrbSlot :=
  { slot with paramLo := pLo, paramHi := pHi, status := st, written := true }

def commitCycle (slot : TrbSlot) (pcs : Bool) : Option TrbSlot :=
  if slot.written then some { slot with controlCycle := pcs } else none

def publishTrb (slot : TrbSlot) (pLo pHi st : BitVec 32) (pcs : Bool) : Option TrbSlot :=
  commitCycle (writePayload slot pLo pHi st) pcs

def consumerCanRead (slot : TrbSlot) (ccs : Bool) : Bool :=
  slot.controlCycle == ccs

def writePayloadSafe (slot : TrbSlot) (ccs : Bool) (pLo pHi st : BitVec 32) : Option TrbSlot :=
  if consumerCanRead slot ccs then none else some (writePayload slot pLo pHi st)

structure XhciRingState where
  dataCount : Nat
  enqIdx : Nat
  deqIdx : Nat
  pcs : Bool
  ccs : Bool
  slots : List TrbSlot
  enqLap : Nat
  deqLap : Nat
deriving DecidableEq, Repr

def initXhciRing (dataCount : Nat) (linkToggle : Bool) : XhciRingState :=
  { dataCount := dataCount,
    enqIdx := 0,
    deqIdx := 0,
    pcs := true,
    ccs := true,
    slots := List.replicate dataCount initDataSlot ++ [initLinkSlot linkToggle],
    enqLap := 0,
    deqLap := 0 }

def ringOccupancyInv (s : XhciRingState) : Prop :=
  (s.enqLap = s.deqLap ∧ s.deqIdx ≤ s.enqIdx) ∨
  (s.enqLap = s.deqLap + 1 ∧ s.enqIdx < s.deqIdx)

def ringStateInv (s : XhciRingState) : Prop :=
  0 < s.dataCount ∧
  s.slots.length = s.dataCount + 1 ∧
  s.enqIdx ≤ s.dataCount ∧
  s.deqIdx ≤ s.dataCount ∧
  ringOccupancyInv s ∧
  (∀ i : Nat, ∀ slot : TrbSlot,
    s.slots[i]? = some slot ->
    slot.isLink = true ->
    i = s.dataCount) ∧
  (∀ i : Nat, ∀ slot : TrbSlot,
    s.slots[i]? = some slot ->
    slot.controlCycle = s.ccs ->
    slot.written = true) ∧
  (∀ i : Nat, ∀ slot : TrbSlot,
    s.slots[i]? = some slot ->
    slot.controlCycle = s.pcs ->
    slot.written = true) ∧
  (∀ i : Nat, i < s.enqIdx -> ∀ slot : TrbSlot,
    s.slots[i]? = some slot ->
    slot.controlCycle = s.pcs ∧ slot.written = true) ∧
  (∀ i : Nat, ∀ slot : TrbSlot,
    s.slots[i]? = some slot ->
    slot.isLink = true ->
    slot.toggleCycle = true ->
    slot.controlCycle = s.ccs ->
    s.pcs = !s.ccs)

theorem writePayloadSafe_rejects_live_slot (slot : TrbSlot) (ccs : Bool) (pLo pHi st : BitVec 32)
    (hlive : consumerCanRead slot ccs = true) :
    writePayloadSafe slot ccs pLo pHi st = none := by
  unfold writePayloadSafe
  simp [hlive]

theorem publishTrb_sets_written_and_cycle
    (slot : TrbSlot) (pLo pHi st : BitVec 32) (pcs : Bool) :
    ∃ slot',
      publishTrb slot pLo pHi st pcs = some slot' ∧
      slot'.written = true ∧
      slot'.controlCycle = pcs ∧
      slot'.paramLo = pLo ∧
      slot'.paramHi = pHi ∧
      slot'.status = st := by
  exact ⟨{ slot with paramLo := pLo, paramHi := pHi, status := st,
                     controlCycle := pcs, written := true }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writePayload_preserves_controlCycle
    (slot : TrbSlot) (pLo pHi st : BitVec 32) :
    (writePayload slot pLo pHi st).controlCycle = slot.controlCycle := rfl

theorem consumer_ignores_uncommitted_write
    (slot : TrbSlot) (pLo pHi st : BitVec 32) (ccs : Bool)
    (hne : slot.controlCycle ≠ ccs) :
    consumerCanRead (writePayload slot pLo pHi st) ccs = false := by
  unfold consumerCanRead writePayload
  simp [hne]

theorem commitCycle_rejects_unwritten
    (slot : TrbSlot) (pcs : Bool)
    (hw : slot.written = false) :
    commitCycle slot pcs = none := by
  unfold commitCycle
  simp [hw]

private theorem getElem?_set_eq {α : Type} (xs : List α) (i j : Nat) (v : α) (slot : α)
    (hget : (xs.set i v)[j]? = some slot) :
    (j = i ∧ slot = v) ∨ (j ≠ i ∧ xs[j]? = some slot) := by
  by_cases hji : j = i
  · subst hji
    left
    refine ⟨rfl, ?_⟩
    by_cases hlt : j < xs.length
    · rw [List.getElem?_set_self hlt] at hget
      injection hget with h
      exact h.symm
    · rw [List.getElem?_eq_none (by simpa using hlt)] at hget
      contradiction
  · right
    refine ⟨hji, ?_⟩
    rw [List.getElem?_set_ne (Ne.symm hji)] at hget
    exact hget

theorem ringInv_init (dataCount : Nat) (hpos : 0 < dataCount) (linkToggle : Bool) :
    ringStateInv (initXhciRing dataCount linkToggle) := by
  unfold ringStateInv ringOccupancyInv initXhciRing
  refine ⟨hpos, by simp, Nat.zero_le _, Nat.zero_le _, Or.inl ⟨rfl, Nat.le_refl _⟩,
          ?_, ?_, ?_, ?_, ?_⟩
  · intro i slot hget hlk
    by_cases hlt : i < dataCount
    · rw [List.getElem?_append_left (by simpa using hlt)] at hget
      have hmem := List.mem_of_getElem? hget
      have heq := List.eq_of_mem_replicate hmem
      subst heq; simp [initDataSlot] at hlk
    · have hlen_lt : i < dataCount + 1 := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        simpa using this
      dsimp only
      omega
  · intro i slot hget hcyc
    have hmem : slot ∈ List.replicate dataCount initDataSlot ++ [initLinkSlot linkToggle] :=
      List.mem_of_getElem? hget
    cases List.mem_append.mp hmem with
    | inl hrep =>
        have heq := List.eq_of_mem_replicate hrep
        subst heq; simp [initDataSlot] at hcyc
    | inr hlnk =>
        simp at hlnk; subst hlnk; simp [initLinkSlot] at hcyc
  · intro i slot hget hcyc
    have hmem : slot ∈ List.replicate dataCount initDataSlot ++ [initLinkSlot linkToggle] :=
      List.mem_of_getElem? hget
    cases List.mem_append.mp hmem with
    | inl hrep =>
        have heq := List.eq_of_mem_replicate hrep
        subst heq; simp [initDataSlot] at hcyc
    | inr hlnk =>
        simp at hlnk; subst hlnk; simp [initLinkSlot] at hcyc
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i slot hget _ _ hcyc
    have hmem : slot ∈ List.replicate dataCount initDataSlot ++ [initLinkSlot linkToggle] :=
      List.mem_of_getElem? hget
    cases List.mem_append.mp hmem with
    | inl hrep =>
        have heq := List.eq_of_mem_replicate hrep
        subst heq; simp [initDataSlot] at hcyc
    | inr hlnk =>
        simp at hlnk; subst hlnk; simp [initLinkSlot] at hcyc

def ringCanProduceData (s : XhciRingState) : Bool :=
  (s.enqIdx < s.dataCount) &&
  ((s.enqLap == s.deqLap) || (s.enqLap == s.deqLap + 1 && s.enqIdx + 1 < s.deqIdx))

def ringCanProduceLink (s : XhciRingState) : Bool :=
  (s.enqIdx == s.dataCount) && (s.enqLap == s.deqLap) && (0 < s.deqIdx)

def ringCanConsume (s : XhciRingState) : Bool :=
  (s.enqLap == s.deqLap && s.deqIdx < s.enqIdx) || (s.enqLap == s.deqLap + 1)

def produceDataStep
    (s : XhciRingState)
    (pLo pHi st : BitVec 32) : Option XhciRingState :=
  if ringCanProduceData s then
    match s.slots[s.enqIdx]? with
    | some slot =>
        if !slot.isLink then
          match publishTrb slot pLo pHi st s.pcs with
          | some slot' =>
              some { s with
                enqIdx := s.enqIdx + 1,
                slots := s.slots.set s.enqIdx slot' }
          | none => none
        else
          none
    | none => none
  else
    none

def produceLinkStep (s : XhciRingState) : Option XhciRingState :=
  if ringCanProduceLink s then
    match s.slots[s.enqIdx]? with
    | some slot =>
        if slot.isLink then
          match publishTrb slot 0#32 0#32 0#32 s.pcs with
          | some slot' =>
              let nextPcs := if slot.toggleCycle then !s.pcs else s.pcs
              some { s with
                enqIdx := 0,
                pcs := nextPcs,
                slots := s.slots.set s.enqIdx slot',
                enqLap := s.enqLap + 1 }
          | none => none
        else
          none
    | none => none
  else
    none

def consumeStep (s : XhciRingState) : Option (Option TrbSlot × XhciRingState) :=
  if ringCanConsume s then
    match s.slots[s.deqIdx]? with
    | some slot =>
        if consumerCanRead slot s.ccs then
          if slot.isLink then
            let nextCcs := if slot.toggleCycle then !s.ccs else s.ccs
            some (none, { s with deqIdx := 0, ccs := nextCcs, deqLap := s.deqLap + 1 })
          else if s.deqIdx < s.dataCount then
            some (some slot, { s with deqIdx := s.deqIdx + 1 })
          else
            none
        else
          none
    | none => none
  else
    none

theorem ringInv_preserved_writePayload
    (s : XhciRingState)
    (slot : TrbSlot)
    (pLo pHi st : BitVec 32)
    (hinv : ringStateInv s)
    (hget : s.slots[s.enqIdx]? = some slot)
    (hnotLive : consumerCanRead slot s.ccs = false) :
    ringStateInv { s with slots := s.slots.set s.enqIdx (writePayload slot pLo pHi st) } := by
  have _ := hnotLive
  rcases hinv with ⟨hpos, hlen, he, hd, hocc, hlnkPos, hccs, hpcs, hprefix, hlink⟩
  refine ⟨hpos, by simpa using hlen, he, hd, hocc, ?_, ?_, ?_, ?_, ?_⟩
  · intro j sl hj hlk
    cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
    | inl hpair =>
        have hnl : slot.isLink = true := by
          have : sl.isLink = slot.isLink := by rw [hpair.2]; rfl
          rw [← this]; exact hlk
        rw [hpair.1]; exact hlnkPos s.enqIdx slot hget hnl
    | inr hne => exact hlnkPos j sl hne.2 hlk
  · intro j sl hj hc
    cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
    | inl hpair => rw [hpair.2]; rfl
    | inr hne => exact hccs j sl hne.2 hc
  · intro j sl hj hc
    cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
    | inl hpair => rw [hpair.2]; rfl
    | inr hne => exact hpcs j sl hne.2 hc
  · intro j hj sl hsl
    cases getElem?_set_eq s.slots s.enqIdx j _ sl hsl with
    | inl hpair => exact absurd (hpair.1 ▸ hj) (Nat.lt_irrefl _)
    | inr hne => exact hprefix j hj sl hne.2
  · intro j sl hj his htog hc
    cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
    | inl hpair =>
        have hsl_eq := hpair.2; subst hsl_eq
        exact hlink s.enqIdx slot hget his htog hc
    | inr hne => exact hlink j sl hne.2 his htog hc

theorem ringInv_preserved_produceData
    (s s' : XhciRingState)
    (pLo pHi st : BitVec 32)
    (hinv : ringStateInv s)
    (hstep : produceDataStep s pLo pHi st = some s') :
    ringStateInv s' := by
  rcases hinv with ⟨hpos, hlen, he, hd, hocc, hlnkPos, hccs, hpcs, hprefix, hlink⟩
  unfold produceDataStep ringCanProduceData at hstep
  split at hstep
  · rename_i hcan
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcan
    have hlt : s.enqIdx < s.dataCount := hcan.1
    have hocc' : ringOccupancyInv { s with enqIdx := s.enqIdx + 1 } := by
      unfold ringOccupancyInv at hocc ⊢
      dsimp only
      rcases hcan.2 with hsame | ⟨hnext, hroom⟩
      · rcases hocc with ⟨_, hdle⟩ | ⟨hnext, _⟩
        · exact Or.inl ⟨hsame, by omega⟩
        · omega
      · exact Or.inr ⟨hnext, hroom⟩
    cases hget : s.slots[s.enqIdx]? with
    | none => simp [hget] at hstep
    | some slot =>
        simp only [hget] at hstep
        split at hstep
        · rename_i hnotlink
          unfold publishTrb writePayload commitCycle at hstep
          simp only [↓reduceIte] at hstep
          injection hstep with hs
          subst hs
          refine ⟨hpos, by simpa using hlen, Nat.succ_le_of_lt hlt, hd, hocc', ?_, ?_, ?_, ?_, ?_⟩
          · intro j sl hj hlk
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair =>
                have hnl : slot.isLink = false := by simpa using hnotlink
                have : sl.isLink = false := by rw [hpair.2]; exact hnl
                simp [this] at hlk
            | inr hne => exact hlnkPos j sl hne.2 hlk
          · intro j sl hj hc
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair => rw [hpair.2]
            | inr hne => exact hccs j sl hne.2 hc
          · intro j sl hj hc
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair => rw [hpair.2]
            | inr hne => exact hpcs j sl hne.2 hc
          · intro j hj sl hsl
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hsl with
            | inl hpair => rw [hpair.2]; exact ⟨rfl, rfl⟩
            | inr hne =>
                have hjlt : j < s.enqIdx := by
                  have h1 : j < s.enqIdx + 1 := hj
                  have h2 : j ≠ s.enqIdx := hne.1
                  omega
                exact hprefix j hjlt sl hne.2
          · intro j sl hj his htog hc
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair =>
                have hnl : slot.isLink = false := by simpa using hnotlink
                have : sl.isLink = false := by rw [hpair.2]; exact hnl
                simp [this] at his
            | inr hne => exact hlink j sl hne.2 his htog hc
        · contradiction
  · contradiction

theorem ringInv_preserved_produceLink
    (s s' : XhciRingState)
    (hinv : ringStateInv s)
    (hstep : produceLinkStep s = some s') :
    ringStateInv s' := by
  rcases hinv with ⟨hpos, hlen, he, hd, hocc, hlnkPos, hccs, hpcs, hprefix, hlink⟩
  unfold produceLinkStep ringCanProduceLink at hstep
  split at hstep
  · rename_i hcan
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcan
    have heq : s.enqIdx = s.dataCount := hcan.1.1
    have hlap : s.enqLap = s.deqLap := hcan.1.2
    have hdeqPos : 0 < s.deqIdx := hcan.2
    cases hget : s.slots[s.enqIdx]? with
    | none => simp [hget] at hstep
    | some slot =>
        simp only [hget] at hstep
        split at hstep
        · rename_i hislink
          unfold publishTrb writePayload commitCycle at hstep
          simp only [↓reduceIte] at hstep
          injection hstep with hs
          subst hs
          refine ⟨hpos, by simpa using hlen, Nat.zero_le _, hd,
                  Or.inr ⟨by simp [hlap], hdeqPos⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro j sl hj hlk
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair => rw [hpair.1]; exact heq
            | inr hne => exact hlnkPos j sl hne.2 hlk
          · intro j sl hj hc
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair => rw [hpair.2]
            | inr hne => exact hccs j sl hne.2 hc
          · intro j sl hj hc
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair => rw [hpair.2]
            | inr hne =>
                have hjlt_len : j < s.slots.length := (List.getElem?_eq_some_iff.mp hne.2).1
                have hjlt : j < s.enqIdx := by
                  have h1 : j ≠ s.enqIdx := hne.1
                  omega
                exact (hprefix j hjlt sl hne.2).2
          · intro j hj
            exact absurd hj (Nat.not_lt_zero j)
          · intro j sl hj his htog hc
            cases getElem?_set_eq s.slots s.enqIdx j _ sl hj with
            | inl hpair =>
                have hsl_eq := hpair.2; subst hsl_eq
                dsimp only at htog hc ⊢
                rw [htog]; simp only [↓reduceIte]
                cases hc1 : s.ccs <;> cases hp1 : s.pcs <;> simp_all
            | inr hne =>
                have hj_eq : j = s.dataCount := hlnkPos j sl hne.2 his
                omega
        · contradiction
  · contradiction

theorem ringInv_preserved_consumeStep
    (s s' : XhciRingState)
    (out : Option TrbSlot)
    (hinv : ringStateInv s)
    (hstep : consumeStep s = some (out, s')) :
    ringStateInv s' := by
  rcases hinv with ⟨hpos, hlen, he, hd, hocc, hlnkPos, hccs, hpcs, hprefix, hlink⟩
  unfold consumeStep ringCanConsume at hstep
  split at hstep
  · rename_i hcan
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcan
    cases hget : s.slots[s.deqIdx]? with
    | none => simp [hget] at hstep
    | some slot =>
        simp only [hget] at hstep
        split at hstep
        · rename_i hread
          have hread_eq : slot.controlCycle = s.ccs := beq_iff_eq.mp hread
          split at hstep
          · rename_i hislink
            injection hstep with hpair
            have hs : s' = { s with
                deqIdx := 0,
                ccs := if slot.toggleCycle then !s.ccs else s.ccs,
                deqLap := s.deqLap + 1 } := (Prod.mk.inj hpair).2.symm
            subst hs
            have hdeq_eq : s.deqIdx = s.dataCount := hlnkPos s.deqIdx slot hget hislink
            refine ⟨hpos, hlen, he, Nat.zero_le _, ?_, hlnkPos, ?_, hpcs, hprefix, ?_⟩
            · rcases hcan with ⟨_, hlt⟩ | hnext
              · omega
              · exact Or.inl ⟨hnext, Nat.zero_le _⟩
            · intro j sl hj hc
              cases htog : slot.toggleCycle with
              | false =>
                  simp [htog] at hc; exact hccs j sl hj hc
              | true =>
                  simp [htog] at hc
                  have hflip : s.pcs = !s.ccs := hlink s.deqIdx slot hget hislink htog hread_eq
                  have hmatch : sl.controlCycle = s.pcs := by rw [hc, hflip]
                  exact hpcs j sl hj hmatch
            · intro j sl hj his htog' hc
              cases hstog : slot.toggleCycle with
              | false =>
                  simp [hstog] at hc ⊢
                  exact hlink j sl hj his htog' hc
              | true =>
                  have hj_eq : j = s.deqIdx := by rw [hlnkPos j sl hj his, hdeq_eq]
                  subst hj_eq
                  rw [hget] at hj
                  injection hj with hslot
                  subst hslot
                  simp [hstog] at hc
                  cases hc1 : s.ccs <;> simp_all
          · split at hstep
            · rename_i hlt
              injection hstep with hpair
              have hs : s' = { s with deqIdx := s.deqIdx + 1 } := (Prod.mk.inj hpair).2.symm
              subst hs
              have hocc' : ringOccupancyInv { s with deqIdx := s.deqIdx + 1 } := by
                unfold ringOccupancyInv at hocc ⊢
                dsimp only
                rcases hcan with ⟨hsame, hdl⟩ | hnext
                · exact Or.inl ⟨hsame, by omega⟩
                · rcases hocc with ⟨hsame, _⟩ | ⟨_, hdl⟩
                  · omega
                  · exact Or.inr ⟨hnext, by omega⟩
              exact ⟨hpos, hlen, he, Nat.succ_le_of_lt hlt, hocc', hlnkPos, hccs, hpcs, hprefix, hlink⟩
            · cases hstep
        · cases hstep
  · cases hstep

theorem xhci_producer_cannot_overrun_full_ring :
    let s0 := initXhciRing 1 true
    match produceDataStep s0 0x1111#32 0#32 0#32 with
    | some s1 => produceLinkStep s1 = none
    | none => False := by
  simp [initXhciRing, produceDataStep, produceLinkStep, ringCanProduceData,
    ringCanProduceLink, publishTrb, writePayload, commitCycle, initDataSlot, initLinkSlot]

theorem consumer_never_observes_partial_trb
    (s : XhciRingState)
    (slot : TrbSlot)
    (hinv : ringStateInv s)
    (hget : s.slots[s.deqIdx]? = some slot)
    (hread : consumerCanRead slot s.ccs = true) :
    slot.written = true := by
  rcases hinv with ⟨_, _, _, _, _, _, hccs, _, _, _⟩
  unfold consumerCanRead at hread
  exact hccs s.deqIdx slot hget (beq_iff_eq.mp hread)

theorem wraparound_preserves_cycle_alignment
    (s s1 s2 : XhciRingState)
    (linkSlot : TrbSlot)
    (hpos : s.enqIdx = s.dataCount ∧ s.deqIdx = s.dataCount)
    (hdataPos : 0 < s.dataCount)
    (hlap : s.enqLap = s.deqLap)
    (hget : s.slots[s.dataCount]? = some linkSlot)
    (hlnk : linkSlot.isLink = true)
    (htog : linkSlot.toggleCycle = true)
    (halign : s.pcs = s.ccs)
    (hp : produceLinkStep s = some s1)
    (hc : consumeStep s1 = some (none, s2)) :
    s2.enqIdx = 0 ∧ s2.deqIdx = 0 ∧ s2.pcs = s2.ccs ∧ s2.pcs = !s.pcs := by
  unfold produceLinkStep ringCanProduceLink at hp
  simp only [hpos.1, hpos.2, hlap, hdataPos, beq_self_eq_true, decide_true, Bool.and_self,
             ↓reduceIte, hget, hlnk, htog] at hp
  unfold publishTrb writePayload commitCycle at hp
  simp only [↓reduceIte] at hp
  injection hp with hs1
  subst hs1
  unfold consumeStep ringCanConsume at hc
  have hlen_lt : s.dataCount < s.slots.length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hset_self :
      (s.slots.set s.dataCount
        { paramLo := 0#32, paramHi := 0#32, status := 0#32,
          controlCycle := s.ccs, isLink := true, toggleCycle := true, written := true })[s.dataCount]? =
      some { paramLo := 0#32, paramHi := 0#32, status := 0#32,
             controlCycle := s.ccs, isLink := true, toggleCycle := true, written := true } := by
    rw [List.getElem?_set_self hlen_lt]
  rw [halign, hlnk, htog] at hc
  simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte,
             hset_self, consumerCanRead] at hc
  injection hc with hpair
  have hs2 := (Prod.mk.inj hpair).2.symm
  subst hs2
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [halign]

theorem witness_link_toggle_false_stale_read_from_init :
    let s0 := initXhciRing 1 false
    match produceDataStep s0 0xDEAD#32 0#32 0#32 with
    | some s1 =>
      match consumeStep s1 with
      | some (some t0, s2) =>
        match produceLinkStep s2 with
        | some s3 =>
          match consumeStep s3 with
          | some (none, s4) =>
              t0.paramLo = 0xDEAD#32 ∧
              s4.enqIdx = 0 ∧ s4.deqIdx = 0 ∧
              s4.pcs = true ∧ s4.ccs = true ∧
              match s4.slots[0]? with
              | some slot0 => consumerCanRead slot0 s4.ccs = true ∧ slot0.paramLo = 0xDEAD#32
              | none => False
          | _ => False
        | none => False
      | _ => False
    | none => False := by
  simp [initXhciRing, produceDataStep, produceLinkStep, consumeStep,
    ringCanProduceData, ringCanProduceLink, ringCanConsume,
    publishTrb, writePayload, commitCycle, consumerCanRead, initDataSlot, initLinkSlot]

theorem witness_link_toggle_false_deadlock :
    let linkNoToggle : TrbSlot := initLinkSlot false
    let s0 : XhciRingState :=
      { dataCount := 1, enqIdx := 0, deqIdx := 0, pcs := true, ccs := false,
        slots := [initDataSlot, linkNoToggle], enqLap := 1, deqLap := 1 }
    match produceDataStep s0 0x1234#32 0#32 0#32 with
    | some s1 => consumeStep s1 = none
    | none => False := by
  simp [produceDataStep, consumeStep, ringCanProduceData, ringCanConsume,
    publishTrb, writePayload, commitCycle, consumerCanRead, initDataSlot, initLinkSlot]

theorem witness_xhci_full_lap_with_toggle :
    let s0 := initXhciRing 2 true
    match produceDataStep s0 0xAAAA#32 0#32 1#32 with
    | some s1 =>
      match consumeStep s1 with
      | some (some t0, s2) =>
        match produceDataStep s2 0xBBBB#32 0#32 2#32 with
        | some s3 =>
          match consumeStep s3 with
          | some (some t1, s4) =>
            match produceLinkStep s4 with
            | some s5 =>
              match consumeStep s5 with
              | some (none, s6) =>
                  t0.paramLo = 0xAAAA#32 ∧ t0.written = true ∧
                  t1.paramLo = 0xBBBB#32 ∧ t1.written = true ∧
                  s6.enqIdx = 0 ∧ s6.deqIdx = 0 ∧
                  s6.pcs = false ∧ s6.ccs = false
              | _ => False
            | none => False
          | _ => False
        | none => False
      | _ => False
    | none => False := by
  simp [initXhciRing, produceDataStep, produceLinkStep, consumeStep,
    ringCanProduceData, ringCanProduceLink, ringCanConsume,
    publishTrb, writePayload, commitCycle, consumerCanRead, initDataSlot, initLinkSlot]

def ecamBarStart : Nat := 0x10000000
def ecamBarEnd : Nat := 0x3eff0000
def minBarSize : Nat := 4096

def isPow2 (n : Nat) : Bool :=
  (0 < n) && ((n &&& (n - 1)) == 0)

def alignUpBv (addr size : BitVec 64) : BitVec 64 :=
  (addr + (size - 1#64)) &&& ~~~(size - 1#64)

def alignUpNat (addr size : Nat) : Nat :=
  ((addr + (size - 1)) / size) * size

private theorem nat_pow2_of_isPow2 (n : Nat) (h : isPow2 n = true) :
    ∃ k : Nat, n = 2 ^ k := by
  unfold isPow2 at h
  have ⟨hpos_b, hand_b⟩ := Bool.and_eq_true_iff.mp h
  have hpos : 0 < n := by simpa using hpos_b
  have hand : n &&& (n - 1) = 0 := beq_iff_eq.mp hand_b
  have hk_exists : ∀ m : Nat, 0 < m -> m &&& (m - 1) = 0 -> ∃ k, m = 2 ^ k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm hzero
        by_cases h1 : m = 1
        · exact ⟨0, by simp [h1]⟩
        · have hge2 : m ≥ 2 := by omega
          have hbit0 : m.testBit 0 = false := by
            have h0 : (m &&& (m - 1)).testBit 0 = false := by rw [hzero]; simp
            rw [Nat.testBit_and] at h0
            cases hm0 : m.testBit 0 with
            | false => rfl
            | true =>
                have hgt0 : m ≥ 3 := by
                  have : m % 2 = 1 := by simpa [Nat.testBit_zero] using hm0
                  omega
                have htop : (m &&& (m - 1)) = 0 := hzero
                have hhalf_pos : m / 2 > 0 := by omega
                have hhalf_and : (m / 2) &&& (m / 2) = 0 := by
                  have hx : (m / 2) &&& (m / 2) = (m &&& (m - 1)) / 2 := by
                    apply Nat.eq_of_testBit_eq
                    intro i
                    rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and]
                    have hdiv_eq : (m - 1) / 2 = m / 2 := by
                      have : m % 2 = 1 := by simpa [Nat.testBit_zero] using hm0
                      omega
                    have htb_eq : (m - 1).testBit (i + 1) = m.testBit (i + 1) := by
                      rw [← Nat.testBit_div_two (m - 1) i, hdiv_eq, Nat.testBit_div_two]
                    rw [htb_eq, Nat.testBit_div_two m i]
                  rw [hx, htop]
                rw [Nat.and_self] at hhalf_and
                omega
          have heven : m % 2 = 0 := by simpa [Nat.testBit_zero] using hbit0
          have hhalf_pos : 0 < m / 2 := by omega
          have hhalf_lt : m / 2 < m := by omega
          have hhalf_zero : (m / 2) &&& (m / 2 - 1) = 0 := by
            apply Nat.eq_of_testBit_eq
            intro i
            have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
            have ht : (m &&& (m - 1)).testBit (i + 1) = false := by rw [hzero]; simp
            rw [Nat.testBit_and] at ht
            rw [Nat.testBit_and]
            have h1' : (m / 2).testBit i = m.testBit (i + 1) := Nat.testBit_div_two m i
            have h2' : (m / 2 - 1).testBit i = (m - 1).testBit (i + 1) := by
              rw [← hdiv]; exact Nat.testBit_div_two (m - 1) i
            rw [h1', h2', Nat.zero_testBit]
            exact ht
          obtain ⟨k', hk'⟩ := ih (m / 2) hhalf_lt hhalf_pos hhalf_zero
          refine ⟨k' + 1, ?_⟩
          rw [Nat.pow_succ]; omega
  exact hk_exists n hpos hand

theorem alignUpBv_eq_alignUpNat
    (addr size : Nat)
    (hp2 : isPow2 size = true)
    (hsize64 : size < 2 ^ 64)
    (hnoovf : addr + (size - 1) < 2 ^ 64) :
    (alignUpBv (BitVec.ofNat 64 addr) (BitVec.ofNat 64 size)).toNat = alignUpNat addr size := by
  obtain ⟨k, hk⟩ := nat_pow2_of_isPow2 size hp2
  subst hk
  have hk_lt : k < 64 := by
    cases Nat.lt_or_ge k 64 with
    | inl hlt => exact hlt
    | inr hge =>
        have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
        omega
  unfold alignUpBv alignUpNat
  have hx_lt : addr + (2 ^ k - 1) < 2 ^ 64 := hnoovf
  have hs_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hmod_s : 2 ^ k % 2 ^ 64 = 2 ^ k := Nat.mod_eq_of_lt hsize64
  have hsub_eq : (BitVec.ofNat 64 (2 ^ k) - 1#64).toNat = 2 ^ k - 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [hmod_s]
    change (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = 2 ^ k - 1
    omega
  have hadd_eq : (BitVec.ofNat 64 addr + (BitVec.ofNat 64 (2 ^ k) - 1#64)).toNat =
      addr + (2 ^ k - 1) := by
    rw [BitVec.toNat_add, hsub_eq, BitVec.toNat_ofNat]
    have ha_lt : addr < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt ha_lt]
    exact Nat.mod_eq_of_lt hx_lt
  apply Nat.eq_of_testBit_eq
  intro i
  change ((BitVec.ofNat 64 addr + (BitVec.ofNat 64 (2 ^ k) - 1#64)) &&&
      ~~~(BitVec.ofNat 64 (2 ^ k) - 1#64)).getLsbD i =
      (((addr + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k).testBit i
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi : i < 64
  · simp only [hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD, BitVec.getLsbD, hadd_eq, hsub_eq]
    by_cases hik : i < k
    · have hmask : (2 ^ k - 1).testBit i = true := by
        rw [Nat.testBit_two_pow_sub_one]; simp [hik]
      have hrhs : (((addr + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k).testBit i = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp [show ¬(k ≤ i) by omega]
      simp [hmask, hrhs]
    · have hmask : (2 ^ k - 1).testBit i = false := by
        rw [Nat.testBit_two_pow_sub_one]; simp [hik]
      have hrhs : (((addr + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k).testBit i =
          (addr + (2 ^ k - 1)).testBit i := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp only [show k ≤ i by omega, decide_true, Bool.true_and]
        rw [Nat.testBit_div_two_pow]
        congr 1; omega
      simp [hmask, hrhs]
  · simp only [hi, decide_false, Bool.false_and, Bool.and_false]
    have hge : 64 ≤ i := by omega
    have hrhs : (((addr + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k).testBit i = false := by
      have h1 : ((addr + (2 ^ k - 1)) / 2 ^ k) * 2 ^ k ≤ addr + (2 ^ k - 1) :=
        Nat.div_mul_le_self _ _
      exact Nat.testBit_lt_two_pow (by
        have h2 : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
        omega)
    exact hrhs.symm

theorem alignUpNat_aligned (addr size : Nat) :
    alignUpNat addr size % size = 0 := by
  unfold alignUpNat
  exact Nat.mul_mod_left _ _

theorem alignUpNat_ge (addr size : Nat) (hpos : 0 < size) :
    addr ≤ alignUpNat addr size := by
  unfold alignUpNat
  have h := Nat.div_add_mod (addr + (size - 1)) size
  have hmod : (addr + (size - 1)) % size < size := Nat.mod_lt _ hpos
  have hmul : ((addr + (size - 1)) / size) * size = size * ((addr + (size - 1)) / size) :=
    Nat.mul_comm _ _
  omega

theorem alignUpBv_aligned
    (addr size : Nat)
    (hp2 : isPow2 size = true)
    (hsize64 : size < 2 ^ 64)
    (hnoovf : addr + (size - 1) < 2 ^ 64) :
    (alignUpBv (BitVec.ofNat 64 addr) (BitVec.ofNat 64 size)).toNat % size = 0 := by
  rw [alignUpBv_eq_alignUpNat addr size hp2 hsize64 hnoovf]
  exact alignUpNat_aligned addr size

structure BarAlloc where
  base : Nat
  size : Nat
  barIdx : Nat
  is64 : Bool
deriving DecidableEq, Repr

def barSlots (b : BarAlloc) : List Nat :=
  if b.is64 then [b.barIdx, b.barIdx + 1] else [b.barIdx]

def barIdxValid (barIdx : Nat) (is64 : Bool) : Bool :=
  if is64 then barIdx < 5 else barIdx < 6

def barSlotsDisjoint (a b : BarAlloc) : Bool :=
  (barSlots a).all (fun s => !(barSlots b).contains s)

def barsDisjoint (a b : BarAlloc) : Bool :=
  (a.base + a.size ≤ b.base) || (b.base + b.size ≤ a.base)

structure BarAllocator where
  cursor : Nat
  allocated : List BarAlloc
deriving DecidableEq, Repr

def initBarAllocator : BarAllocator :=
  { cursor := ecamBarStart, allocated := [] }

def nextBarIndex (barIdx : Nat) (is64 : Bool) : Nat :=
  if is64 then barIdx + 2 else barIdx + 1

def allocBar
    (a : BarAllocator)
    (size : Nat)
    (barIdx : Nat)
    (is64 : Bool) : Option (BarAlloc × BarAllocator) :=
  let probe : BarAlloc := { base := 0, size := 0, barIdx := barIdx, is64 := is64 }
  if !isPow2 size then
    none
  else if !(minBarSize ≤ size) then
    none
  else if !(size ≤ ecamBarEnd - ecamBarStart) then
    none
  else if !barIdxValid barIdx is64 then
    none
  else if !a.allocated.all (fun prev => barSlotsDisjoint probe prev) then
    none
  else
    let base := (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat
    if a.cursor ≤ base && base ≤ ecamBarEnd && size ≤ ecamBarEnd - base then
      let b : BarAlloc := { base := base, size := size, barIdx := barIdx, is64 := is64 }
      some (b, { cursor := base + size, allocated := b :: a.allocated })
    else
      none

def allocInv (a : BarAllocator) : Prop :=
  ecamBarStart ≤ a.cursor ∧
  a.cursor ≤ ecamBarEnd ∧
  (∀ b ∈ a.allocated,
    ecamBarStart ≤ b.base ∧
    b.base + b.size ≤ a.cursor ∧
    minBarSize ≤ b.size ∧
    b.base % b.size = 0 ∧
    isPow2 b.size = true ∧
    barIdxValid b.barIdx b.is64 = true) ∧
  a.allocated.Pairwise (fun x y => barsDisjoint x y = true ∧ barSlotsDisjoint x y = true)

theorem allocInv_init : allocInv initBarAllocator := by
  unfold allocInv initBarAllocator ecamBarStart ecamBarEnd
  refine ⟨Nat.le_refl _, by decide, ?_, List.Pairwise.nil⟩
  intro b hb; cases hb

theorem allocBar_preserves_inv
    (a a' : BarAllocator)
    (b : BarAlloc)
    (size barIdx : Nat)
    (is64 : Bool)
    (hinv : allocInv a)
    (halloc : allocBar a size barIdx is64 = some (b, a')) :
    allocInv a' := by
  rcases hinv with ⟨hlo, hhi, hall, hpw⟩
  unfold allocBar at halloc
  dsimp only at halloc
  split at halloc
  · contradiction
  · rename_i hp2_not
    have hp2 : isPow2 size = true := by cases h : isPow2 size <;> simp_all
    split at halloc
    · contradiction
    · rename_i hmin_not
      have hmin : minBarSize ≤ size := by
        cases h : decide (minBarSize ≤ size) <;> simp_all
      split at halloc
      · contradiction
      · rename_i hsz_not
        have hsz_bound : size ≤ ecamBarEnd - ecamBarStart := by
          cases h : decide (size ≤ ecamBarEnd - ecamBarStart) <;> simp_all
        split at halloc
        · contradiction
        · rename_i hidx_not
          have hidx_ok : barIdxValid barIdx is64 = true := by
            cases h : barIdxValid barIdx is64 <;> simp_all
          split at halloc
          · contradiction
          · rename_i hslot_not
            have hslot_ok : a.allocated.all
                (fun prev => barSlotsDisjoint { base := 0, size := 0, barIdx := barIdx, is64 := is64 } prev) = true := by
              cases h : a.allocated.all
                  (fun prev => barSlotsDisjoint { base := 0, size := 0, barIdx := barIdx, is64 := is64 } prev) <;>
                simp_all
            have hsize64 : size < 2 ^ 64 := by
              unfold ecamBarStart ecamBarEnd at hsz_bound; omega
            have hnoovf : a.cursor + (size - 1) < 2 ^ 64 := by
              unfold ecamBarEnd at hhi
              unfold ecamBarStart ecamBarEnd at hsz_bound; omega
            split at halloc
            · rename_i hfit
              injection halloc with hpair
              have ha' : a' = {
                  cursor := (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat + size,
                  allocated := {
                    base := (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat,
                    size := size, barIdx := barIdx, is64 := is64 } :: a.allocated } :=
                (Prod.mk.inj hpair).2.symm
              have h1 := (Bool.and_eq_true_iff.mp hfit).1
              have h2 := (Bool.and_eq_true_iff.mp hfit).2
              have hge : a.cursor ≤ (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat := by
                simpa using (Bool.and_eq_true_iff.mp h1).1
              have hble : (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat ≤ ecamBarEnd := by
                simpa using (Bool.and_eq_true_iff.mp h1).2
              have hsle : size ≤ ecamBarEnd -
                  (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat := by
                simpa using h2
              have halign :
                  (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat % size = 0 :=
                alignUpBv_aligned a.cursor size hp2 hsize64 hnoovf
              rw [ha']
              refine ⟨?_, ?_, ?_, ?_⟩
              · change ecamBarStart ≤
                  (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat + size
                omega
              · change (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat + size ≤
                  ecamBarEnd
                omega
              · intro x hx
                cases List.mem_cons.mp hx with
                | inl hxb =>
                    subst hxb
                    refine ⟨?_, Nat.le_refl _, hmin, halign, hp2, hidx_ok⟩
                    change ecamBarStart ≤
                      (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat
                    omega
                | inr hxold =>
                    have ho := hall x hxold
                    refine ⟨ho.1, ?_, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2⟩
                    change x.base + x.size ≤
                      (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat + size
                    omega
              · refine List.Pairwise.cons ?_ hpw
                intro prev hprev
                have ho := hall prev hprev
                have hdisj : prev.base + prev.size ≤
                    (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat := by omega
                have hsd : barSlotsDisjoint
                    { base := (alignUpBv (BitVec.ofNat 64 a.cursor) (BitVec.ofNat 64 size)).toNat,
                      size := size, barIdx := barIdx, is64 := is64 } prev = true := by
                  have := List.all_eq_true.mp hslot_ok prev hprev
                  simpa [barSlotsDisjoint, barSlots] using this
                exact ⟨by unfold barsDisjoint; simp [hdisj], hsd⟩
            · contradiction

private theorem allocBar_allocated_eq
    (a a' : BarAllocator)
    (b : BarAlloc)
    (size barIdx : Nat)
    (is64 : Bool)
    (halloc : allocBar a size barIdx is64 = some (b, a')) :
    a'.allocated = b :: a.allocated := by
  unfold allocBar at halloc
  dsimp only at halloc
  split at halloc
  · contradiction
  · split at halloc
    · contradiction
    · split at halloc
      · contradiction
      · split at halloc
        · contradiction
        · split at halloc
          · contradiction
          · split at halloc
            · injection halloc with hpair
              have hb := (Prod.mk.inj hpair).1.symm
              have ha' := (Prod.mk.inj hpair).2.symm
              rw [ha', hb]
            · contradiction

theorem allocBar_in_window
    (a a' : BarAllocator)
    (b : BarAlloc)
    (size barIdx : Nat)
    (is64 : Bool)
    (hinv : allocInv a)
    (halloc : allocBar a size barIdx is64 = some (b, a')) :
    ecamBarStart ≤ b.base ∧ b.base + b.size ≤ ecamBarEnd := by
  have hinv' := allocBar_preserves_inv a a' b size barIdx is64 hinv halloc
  have hmem : b ∈ a'.allocated := by
    rw [allocBar_allocated_eq a a' b size barIdx is64 halloc]
    exact List.mem_cons_self ..
  have hb := hinv'.2.2.1 b hmem
  exact ⟨hb.1, Nat.le_trans hb.2.1 hinv'.2.1⟩

theorem allocBar_aligned
    (a a' : BarAllocator)
    (b : BarAlloc)
    (size barIdx : Nat)
    (is64 : Bool)
    (hinv : allocInv a)
    (halloc : allocBar a size barIdx is64 = some (b, a')) :
    b.base % b.size = 0 := by
  have hinv' := allocBar_preserves_inv a a' b size barIdx is64 hinv halloc
  have hmem : b ∈ a'.allocated := by
    rw [allocBar_allocated_eq a a' b size barIdx is64 halloc]
    exact List.mem_cons_self ..
  exact (hinv'.2.2.1 b hmem).2.2.2.1

theorem allocBar_min_page_size
    (a a' : BarAllocator)
    (b : BarAlloc)
    (size barIdx : Nat)
    (is64 : Bool)
    (hinv : allocInv a)
    (halloc : allocBar a size barIdx is64 = some (b, a')) :
    4096 ≤ b.size := by
  have hinv' := allocBar_preserves_inv a a' b size barIdx is64 hinv halloc
  have hmem : b ∈ a'.allocated := by
    rw [allocBar_allocated_eq a a' b size barIdx is64 halloc]
    exact List.mem_cons_self ..
  exact (hinv'.2.2.1 b hmem).2.2.1

theorem allocBar_barIdx_valid
    (a a' : BarAllocator)
    (b : BarAlloc)
    (size barIdx : Nat)
    (is64 : Bool)
    (hinv : allocInv a)
    (halloc : allocBar a size barIdx is64 = some (b, a')) :
    barIdxValid b.barIdx b.is64 = true := by
  have hinv' := allocBar_preserves_inv a a' b size barIdx is64 hinv halloc
  have hmem : b ∈ a'.allocated := by
    rw [allocBar_allocated_eq a a' b size barIdx is64 halloc]
    exact List.mem_cons_self ..
  exact (hinv'.2.2.1 b hmem).2.2.2.2.2

theorem allocBar_disjoint_from_existing
    (a a' : BarAllocator)
    (b prev : BarAlloc)
    (size barIdx : Nat)
    (is64 : Bool)
    (hinv : allocInv a)
    (halloc : allocBar a size barIdx is64 = some (b, a'))
    (hprev : prev ∈ a.allocated) :
    barsDisjoint b prev = true ∧ barSlotsDisjoint b prev = true := by
  have hinv' := allocBar_preserves_inv a a' b size barIdx is64 hinv halloc
  have hpw := hinv'.2.2.2
  rw [allocBar_allocated_eq a a' b size barIdx is64 halloc] at hpw
  exact (List.pairwise_cons.mp hpw).1 prev hprev

theorem allocBar_rejects_overflow_general
    (a : BarAllocator)
    (size barIdx : Nat)
    (is64 : Bool)
    (hover : size > ecamBarEnd - ecamBarStart) :
    allocBar a size barIdx is64 = none := by
  unfold allocBar
  dsimp only
  split
  · rfl
  · split
    · rfl
    · have hfalse : ¬ (size ≤ ecamBarEnd - ecamBarStart) := by omega
      simp [hfalse]

theorem nextBarIndex_64bit_skips_upper (i : Nat) :
    nextBarIndex i true = i + 2 ∧ nextBarIndex i true ≠ i + 1 := by
  unfold nextBarIndex; simp

theorem nextBarIndex_32bit_steps_one (i : Nat) :
    nextBarIndex i false = i + 1 := by
  unfold nextBarIndex; simp

theorem witness_bar_alloc_rejects_barIdx_5_64bit :
    allocBar initBarAllocator 0x1000 5 true = none := by
  decide

theorem witness_bar_alloc_rejects_subpage_size :
    allocBar initBarAllocator 1 0 false = none ∧
    allocBar initBarAllocator 16 0 false = none := by
  decide

theorem witness_bar_alloc_rejects_duplicate_and_upper_slot :
    match allocBar initBarAllocator 0x1000 0 true with
    | some (_, a1) =>
        allocBar a1 0x1000 0 false = none ∧
        allocBar a1 0x1000 1 false = none
    | none => False := by
  simp [allocBar, initBarAllocator, isPow2, minBarSize, barIdxValid, barSlotsDisjoint,
    barSlots, alignUpBv, ecamBarStart, ecamBarEnd]

theorem witness_bar_alloc_sequence :
    match allocBar initBarAllocator 0x1000 0 true with
    | some (b0, a1) =>
      let idx1 := nextBarIndex b0.barIdx b0.is64
      match allocBar a1 0x4000 idx1 false with
      | some (b1, a2) =>
        let idx2 := nextBarIndex b1.barIdx b1.is64
        match allocBar a2 0x10000 idx2 true with
        | some (b2, a3) =>
            b0.base = 0x10000000 ∧ b0.barIdx = 0 ∧
            b1.base = 0x10004000 ∧ b1.barIdx = 2 ∧
            b2.base = 0x10010000 ∧ b2.barIdx = 3 ∧
            barsDisjoint b0 b1 = true ∧
            barsDisjoint b0 b2 = true ∧
            barsDisjoint b1 b2 = true ∧
            a3.cursor = 0x10020000
        | none => False
      | none => False
    | none => False := by
  simp [allocBar, initBarAllocator, nextBarIndex, isPow2, alignUpBv,
    barsDisjoint, barIdxValid, barSlotsDisjoint, barSlots, minBarSize, ecamBarStart, ecamBarEnd]

theorem witness_bar_alloc_overflow_rejected :
    allocBar initBarAllocator 0x40000000 0 true = none := by
  decide

theorem witness_bar_alloc_non_pow2_rejected :
    allocBar initBarAllocator 0x3000 0 false = none := by
  decide

end BraceMobile
