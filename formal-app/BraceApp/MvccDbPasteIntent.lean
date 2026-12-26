set_option autoImplicit false

namespace BraceApp

def dbMagic : BitVec 32 := 0x42524442#32
def maxDbRows : Nat := 64
def maxTxWrites : Nat := 16
def pasteTokenTtlMs : Nat := 1500
def intentFlagImmutable : Nat := 1

structure MvccVersion where
  key : Nat
  val : Int
  createdTs : Nat
  deletedTs : Nat
  committed : Bool
deriving Repr, DecidableEq

def versionVisible (v : MvccVersion) (snapTs : Nat) : Bool :=
  v.committed && v.createdTs <= snapTs && (v.deletedTs == 0 || snapTs < v.deletedTs)

def versionVisibleExact (v : MvccVersion) (snapTs : Nat) : Prop :=
  v.committed = true ∧ v.createdTs ≤ snapTs ∧ (v.deletedTs = 0 ∨ snapTs < v.deletedTs)

def versionValidAt (nextTs : Nat) (v : MvccVersion) : Bool :=
  v.committed &&
  v.createdTs <= nextTs &&
  (v.deletedTs == 0 || (v.createdTs < v.deletedTs && v.deletedTs <= nextTs))

def versionsNonIncreasing : List MvccVersion → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (b.createdTs <= a.createdTs) && versionsNonIncreasing (b :: rest)

def allCreatedAtMost (bound : Nat) (vs : List MvccVersion) : Bool :=
  vs.all (fun v => v.createdTs <= bound)

def hasWriteConflict (baseSnapTs latestCommitTsForKey : Nat) : Bool :=
  latestCommitTsForKey > baseSnapTs

structure DbState where
  magic : BitVec 32
  versions : List MvccVersion
  nextTs : Nat
deriving Repr, DecidableEq

structure TxState where
  baseSnapTs : Nat
  pendingWrites : List MvccVersion
deriving Repr, DecidableEq

def dbWellFormed (db : DbState) : Bool :=
  db.magic == dbMagic &&
  db.versions.length <= maxDbRows &&
  db.versions.all (versionValidAt db.nextTs) &&
  versionsNonIncreasing db.versions

def txWithinBudget (tx : TxState) : Bool :=
  tx.pendingWrites.length <= maxTxWrites

def readKeyBest (vs : List MvccVersion) (key snapTs : Nat) : Option MvccVersion :=
  match vs with
  | [] => none
  | v :: rest =>
    let tailBest := readKeyBest rest key snapTs
    if v.key == key && versionVisible v snapTs then
      match tailBest with
      | none => some v
      | some best => if v.createdTs >= best.createdTs then some v else some best
    else
      tailBest

def readKeyFromList (vs : List MvccVersion) (key snapTs : Nat) : Option Int :=
  match readKeyBest vs key snapTs with
  | none => none
  | some v => some v.val

def readKeyAt (db : DbState) (key snapTs : Nat) : Option Int :=
  readKeyFromList db.versions key snapTs

def readVersionsAt (vs : List MvccVersion) (snapTs : Nat) : List MvccVersion :=
  vs.filter (fun v => versionVisible v snapTs)

def stageWrite (tx : TxState) (key : Nat) (val : Int) : Option TxState :=
  if tx.pendingWrites.length < maxTxWrites then
    let w : MvccVersion := {
      key := key
      val := val
      createdTs := tx.baseSnapTs
      deletedTs := 0
      committed := false
    }
    some { tx with pendingWrites := w :: tx.pendingWrites }
  else
    none

def rollbackTx (db : DbState) (_tx : TxState) : DbState :=
  db

def latestCommitTsFor (vs : List MvccVersion) (key : Nat) : Nat :=
  match vs with
  | [] => 0
  | v :: rest =>
    let tailMax := latestCommitTsFor rest key
    if v.committed && v.key == key then
      Nat.max v.createdTs tailMax
    else
      tailMax

def latestDeletedTsFor (vs : List MvccVersion) (key : Nat) : Nat :=
  match vs with
  | [] => 0
  | v :: rest =>
    let tailMax := latestDeletedTsFor rest key
    if v.committed && v.key == key then
      Nat.max v.deletedTs tailMax
    else
      tailMax

def anyConflictForKey (vs : List MvccVersion) (baseSnapTs key : Nat) : Bool :=
  hasWriteConflict baseSnapTs (latestCommitTsFor vs key) ||
  hasWriteConflict baseSnapTs (latestDeletedTsFor vs key)

def pendingHasConflict (vs : List MvccVersion) (baseSnapTs : Nat) (pending : List MvccVersion) : Bool :=
  match pending with
  | [] => false
  | w :: rest =>
    anyConflictForKey vs baseSnapTs w.key || pendingHasConflict vs baseSnapTs rest

def stampCommitted (commitTs : Nat) (pending : List MvccVersion) : List MvccVersion :=
  pending.map (fun w => { w with createdTs := commitTs, deletedTs := 0, committed := true })

def supersedeOne (commitTs : Nat) (keys : List Nat) (v : MvccVersion) : MvccVersion :=
  if v.committed && v.deletedTs == 0 && keys.contains v.key then
    { v with deletedTs := commitTs }
  else
    v

def supersedeVersions (commitTs : Nat) (keys : List Nat) (vs : List MvccVersion) : List MvccVersion :=
  vs.map (supersedeOne commitTs keys)

def commitTx (db : DbState) (tx : TxState) : Option DbState :=
  if !dbWellFormed db then
    none
  else if tx.pendingWrites.isEmpty then
    none
  else if !txWithinBudget tx then
    none
  else if tx.baseSnapTs > db.nextTs then
    none
  else if pendingHasConflict db.versions tx.baseSnapTs tx.pendingWrites then
    none
  else if db.versions.length + tx.pendingWrites.length > maxDbRows then
    none
  else
    let commitTs := db.nextTs + 1
    let writtenKeys := tx.pendingWrites.map (fun w => w.key)
    let superseded := supersedeVersions commitTs writtenKeys db.versions
    let stamped := stampCommitted commitTs tx.pendingWrites
    some {
      magic := db.magic
      versions := stamped ++ superseded
      nextTs := commitTs
    }

def deleteTx (db : DbState) (baseSnapTs key : Nat) : Option DbState :=
  if !dbWellFormed db then
    none
  else if baseSnapTs > db.nextTs then
    none
  else if anyConflictForKey db.versions baseSnapTs key then
    none
  else
    let commitTs := db.nextTs + 1
    some {
      magic := db.magic
      versions := supersedeVersions commitTs [key] db.versions
      nextTs := commitTs
    }

def firstCommitterOutcome (db : DbState) (tx1 tx2 : TxState) : Option DbState :=
  match commitTx db tx1 with
  | none => none
  | some db1 => commitTx db1 tx2

inductive QueryOp where
  | eqCol
  | gtCol
  | ltCol
deriving Repr, DecidableEq

structure TypedPredicate where
  colVal : Int
  op : QueryOp
  boundParam : Int
deriving Repr, DecidableEq

def evalQueryOp (op : QueryOp) (lhs rhs : Int) : Bool :=
  match op with
  | QueryOp.eqCol => lhs == rhs
  | QueryOp.gtCol => lhs > rhs
  | QueryOp.ltCol => lhs < rhs

def evalPredicate (p : TypedPredicate) : Bool :=
  evalQueryOp p.op p.colVal p.boundParam

def rebindPredicate (p : TypedPredicate) (newParam : Int) : TypedPredicate :=
  { p with boundParam := newParam }

def predicateArity (_p : TypedPredicate) : Nat := 1

structure TypedQuery where
  predicates : List TypedPredicate
deriving Repr, DecidableEq

def queryOps (q : TypedQuery) : List QueryOp :=
  q.predicates.map (fun p => p.op)

def queryCols (q : TypedQuery) : List Int :=
  q.predicates.map (fun p => p.colVal)

def queryArity (q : TypedQuery) : Nat :=
  q.predicates.length

def rebindAll : List TypedPredicate → List Int → Option (List TypedPredicate)
  | [], [] => some []
  | p :: ps, x :: xs =>
    match rebindAll ps xs with
    | none => none
    | some rest => some (rebindPredicate p x :: rest)
  | _, _ => none

def rebindQuery (q : TypedQuery) (params : List Int) : Option TypedQuery :=
  match rebindAll q.predicates params with
  | none => none
  | some ps => some { predicates := ps }

def encodeParamBytesGo (acc : Int) : List UInt8 → Int
  | [] => acc
  | b :: rest => encodeParamBytesGo (acc * 256 + Int.ofNat b.toNat) rest

def encodeParamBytes (bs : List UInt8) : Int :=
  encodeParamBytesGo 1 bs

def rebindQueryPayloads (q : TypedQuery) (payloads : List (List UInt8)) : Option TypedQuery :=
  rebindQuery q (payloads.map encodeParamBytes)

def evalQueryAnd (q : TypedQuery) : Bool :=
  q.predicates.all evalPredicate

def evalQueryOnDb (db : DbState) (key snapTs : Nat) (q : TypedQuery) : Option Bool :=
  match readKeyAt db key snapTs with
  | none => none
  | some rowVal =>
    some (q.predicates.all (fun p => evalQueryOp p.op rowVal p.boundParam))

structure PasteCap where
  tokenId : Nat
  targetDomain : Nat
  issuedMs : Nat
  clipboardGen : Nat
  contentHash : Nat
  compositorAttested : Bool
deriving Repr, DecidableEq

structure ClipboardBroker where
  currentGen : Nat
  currentHash : Nat
  consumedIds : List Nat
deriving Repr, DecidableEq

def readClipboardWithCap (broker : ClipboardBroker) (cap : PasteCap) (callerDomain nowMs : Nat) :
    Option (ClipboardBroker × Nat) :=
  if cap.compositorAttested &&
     cap.tokenId != 0 &&
     !broker.consumedIds.contains cap.tokenId &&
     cap.targetDomain != 0 &&
     cap.targetDomain == callerDomain &&
     cap.clipboardGen == broker.currentGen &&
     cap.contentHash == broker.currentHash &&
     cap.issuedMs <= nowMs &&
     nowMs - cap.issuedMs <= pasteTokenTtlMs then
    some ({ broker with consumedIds := cap.tokenId :: broker.consumedIds }, cap.contentHash)
  else
    none

structure IntentCap where
  tokenId : Nat
  targetDomain : Nat
  flags : Nat
  actionId : Nat
deriving Repr, DecidableEq

structure IntentBroker where
  consumedIds : List Nat
deriving Repr, DecidableEq

def validateIntentCap (ic : IntentCap) : Bool :=
  ic.targetDomain != 0 && ic.flags == intentFlagImmutable && ic.actionId != 0

def dispatchIntent (broker : IntentBroker) (ic : IntentCap) (receiverDomain : Nat) :
    Option (IntentBroker × Nat) :=
  if validateIntentCap ic &&
     ic.targetDomain == receiverDomain &&
     ic.tokenId != 0 &&
     !broker.consumedIds.contains ic.tokenId then
    some ({ consumedIds := ic.tokenId :: broker.consumedIds }, ic.actionId)
  else
    none

theorem mvcc_constants_match_blueprint :
    dbMagic = 0x42524442#32 ∧
    maxDbRows = 64 ∧
    maxTxWrites = 16 ∧
    pasteTokenTtlMs = 1500 ∧
    intentFlagImmutable = 1 := by
  decide

theorem dbMagic_ne_zero : dbMagic ≠ 0#32 := by
  decide

theorem maxTxWrites_le_maxDbRows : maxTxWrites ≤ maxDbRows := by
  decide

theorem pasteTokenTtlMs_pos : 0 < pasteTokenTtlMs := by
  decide

theorem uncommitted_never_visible (v : MvccVersion) (snapTs : Nat)
    (h : v.committed = false) :
    versionVisible v snapTs = false := by
  simp [versionVisible, h]

theorem future_commit_invisible (v : MvccVersion) (snapTs : Nat)
    (h : snapTs < v.createdTs) :
    versionVisible v snapTs = false := by
  unfold versionVisible
  have hle : ¬ (v.createdTs ≤ snapTs) := by omega
  simp [hle]

theorem deleted_at_or_before_snap_invisible (v : MvccVersion) (snapTs : Nat)
    (hDel : v.deletedTs ≠ 0) (hLe : v.deletedTs ≤ snapTs) :
    versionVisible v snapTs = false := by
  unfold versionVisible
  have hlt : ¬ (snapTs < v.deletedTs) := by omega
  simp [hDel, hlt]

theorem versionVisible_iff (v : MvccVersion) (snapTs : Nat) :
    versionVisible v snapTs = true ↔ versionVisibleExact v snapTs := by
  unfold versionVisible versionVisibleExact
  simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem active_committed_version_visible (v : MvccVersion) (snapTs : Nat)
    (hCom : v.committed = true) (hCr : v.createdTs ≤ snapTs) (hDel : v.deletedTs = 0) :
    versionVisible v snapTs = true := by
  rw [versionVisible_iff]
  exact ⟨hCom, hCr, Or.inl hDel⟩

theorem supersedeOne_preserves_visibility_before_commitTs (commitTs snapTs : Nat)
    (keys : List Nat) (v : MvccVersion) (hLt : snapTs < commitTs) :
    versionVisible (supersedeOne commitTs keys v) snapTs = versionVisible v snapTs := by
  unfold supersedeOne
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
    simp [versionVisible, hCond.1.1, hCond.1.2, hLt]
  · rfl

theorem supersedeOne_preserves_createdTs (commitTs : Nat) (keys : List Nat) (v : MvccVersion) :
    (supersedeOne commitTs keys v).createdTs = v.createdTs := by
  unfold supersedeOne
  split <;> rfl

theorem supersedeOne_preserves_key_val (commitTs : Nat) (keys : List Nat) (v : MvccVersion) :
    (supersedeOne commitTs keys v).key = v.key ∧
    (supersedeOne commitTs keys v).val = v.val := by
  unfold supersedeOne
  split <;> exact ⟨rfl, rfl⟩

theorem supersedeOne_preserves_valid (nextTs : Nat) (keys : List Nat) (v : MvccVersion)
    (hValid : versionValidAt nextTs v = true) :
    versionValidAt (nextTs + 1) (supersedeOne (nextTs + 1) keys v) = true := by
  unfold versionValidAt at hValid ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hValid ⊢
  unfold supersedeOne
  split
  · dsimp only
    refine ⟨⟨hValid.1.1, by omega⟩, Or.inr ⟨by omega, Nat.le_refl _⟩⟩
  · refine ⟨⟨hValid.1.1, by omega⟩, ?_⟩
    rcases hValid.2 with h0 | ⟨hLt, hLe⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hLt, by omega⟩

theorem supersedeVersions_preserves_nonIncreasing (commitTs : Nat) (keys : List Nat)
    (vs : List MvccVersion) (hSorted : versionsNonIncreasing vs = true) :
    versionsNonIncreasing (supersedeVersions commitTs keys vs) = true := by
  induction vs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      simp only [versionsNonIncreasing, Bool.and_eq_true, decide_eq_true_eq] at hSorted
      have hTail := ih (by simp [hSorted.2])
      simp only [supersedeVersions, List.map_cons, versionsNonIncreasing,
        Bool.and_eq_true, decide_eq_true_eq, supersedeOne_preserves_createdTs]
      exact ⟨hSorted.1, hTail⟩

theorem supersedeVersions_all_valid (nextTs : Nat) (keys : List Nat) (vs : List MvccVersion)
    (hAll : vs.all (versionValidAt nextTs) = true) :
    (supersedeVersions (nextTs + 1) keys vs).all (versionValidAt (nextTs + 1)) = true := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    simp only [supersedeVersions, List.map_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨supersedeOne_preserves_valid nextTs keys v hAll.1, ih hAll.2⟩

theorem readKeyBest_none_not_mem (vs : List MvccVersion) (key snapTs : Nat) (v : MvccVersion)
    (hNone : readKeyBest vs key snapTs = none)
    (hMem : v ∈ vs) (hKey : v.key = key) (hVis : versionVisible v snapTs = true) :
    False := by
  induction vs with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [readKeyBest] at hNone
    cases hTail : readKeyBest tl key snapTs with
    | none =>
      simp only [hTail] at hNone
      cases List.mem_cons.mp hMem with
      | inl hEq =>
        subst hEq
        simp [hKey, hVis] at hNone
      | inr hInTl => exact ih hTail hInTl
    | some tb =>
      simp only [hTail] at hNone
      by_cases hHd : (hd.key == key && versionVisible hd snapTs) = true
      · simp only [hHd, ↓reduceIte] at hNone
        split at hNone <;> cases hNone
      · simp only [hHd, Bool.false_eq_true, ↓reduceIte] at hNone
        cases hNone

theorem readKeyBest_picks_latest_createdTs (vs : List MvccVersion) (key snapTs : Nat)
    (best v : MvccVersion)
    (hBest : readKeyBest vs key snapTs = some best)
    (hMem : v ∈ vs) (hKey : v.key = key) (hVis : versionVisible v snapTs = true) :
    v.createdTs <= best.createdTs := by
  induction vs generalizing best with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [readKeyBest] at hBest
    cases hTail : readKeyBest tl key snapTs with
    | none =>
      simp only [hTail] at hBest
      cases List.mem_cons.mp hMem with
      | inl hEq =>
        subst hEq
        simp [hKey, hVis] at hBest
        subst hBest
        omega
      | inr hInTl =>
        exact absurd (readKeyBest_none_not_mem tl key snapTs v hTail hInTl hKey hVis) False.elim
    | some tb =>
      simp only [hTail] at hBest
      cases List.mem_cons.mp hMem with
      | inl hEq =>
        subst hEq
        simp only [hKey, hVis, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hBest
        split at hBest
        · injection hBest with hb
          subst hb
          omega
        · injection hBest with hb
          subst hb
          omega
      | inr hInTl =>
        have hLe := ih tb hTail hInTl
        by_cases hHd : (hd.key == key && versionVisible hd snapTs) = true
        · simp only [hHd, ↓reduceIte] at hBest
          split at hBest
          · injection hBest with hb
            subst hb
            omega
          · injection hBest with hb
            subst hb
            exact hLe
        · simp only [hHd, Bool.false_eq_true, ↓reduceIte] at hBest
          injection hBest with hb
          subst hb
          exact hLe

theorem readKeyBest_supersede_before_commitTs (commitTs snapTs key : Nat)
    (keys : List Nat) (vs : List MvccVersion) (hLt : snapTs < commitTs) :
    (readKeyBest (supersedeVersions commitTs keys vs) key snapTs).map (fun v => v.val) =
    (readKeyBest vs key snapTs).map (fun v => v.val) := by
  have hAux : ∀ xs : List MvccVersion,
      readKeyBest (supersedeVersions commitTs keys xs) key snapTs =
      (readKeyBest xs key snapTs).map (supersedeOne commitTs keys) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v rest ih =>
      have hKv := supersedeOne_preserves_key_val commitTs keys v
      have hCr := supersedeOne_preserves_createdTs commitTs keys v
      have hVis := supersedeOne_preserves_visibility_before_commitTs commitTs snapTs keys v hLt
      simp only [supersedeVersions, List.map_cons, readKeyBest]
      rw [hKv.1, hVis]
      rw [show List.map (supersedeOne commitTs keys) rest = supersedeVersions commitTs keys rest from rfl, ih]
      cases hTail : readKeyBest rest key snapTs with
      | none =>
        simp only [Option.map]
        split <;> rfl
      | some tb =>
        have hCrTb := supersedeOne_preserves_createdTs commitTs keys tb
        simp only [Option.map]
        rw [hCr, hCrTb]
        split
        · split <;> rfl
        · rfl
  rw [hAux vs]
  cases readKeyBest vs key snapTs with
  | none => rfl
  | some v =>
    simp only [Option.map_some, (supersedeOne_preserves_key_val commitTs keys v).2]

theorem readKeyFromList_append_invisible (prefixList base : List MvccVersion) (key snapTs : Nat)
    (hInv : ∀ v ∈ prefixList, versionVisible v snapTs = false) :
    readKeyFromList (prefixList ++ base) key snapTs = readKeyFromList base key snapTs := by
  have hBest : readKeyBest (prefixList ++ base) key snapTs = readKeyBest base key snapTs := by
    induction prefixList with
    | nil => rfl
    | cons hd tl ih =>
      have hHd : versionVisible hd snapTs = false := hInv hd (by simp)
      have hTl : ∀ v ∈ tl, versionVisible v snapTs = false := fun v hv => hInv v (by simp [hv])
      simp [readKeyBest, hHd, ih hTl]
  simp [readKeyFromList, hBest]

theorem readVersionsAt_append_invisible (prefixList base : List MvccVersion) (snapTs : Nat)
    (hInv : ∀ v ∈ prefixList, versionVisible v snapTs = false) :
    readVersionsAt (prefixList ++ base) snapTs = readVersionsAt base snapTs := by
  induction prefixList with
  | nil => rfl
  | cons hd tl ih =>
    have hHd : versionVisible hd snapTs = false := hInv hd (by simp)
    have hTl : ∀ v ∈ tl, versionVisible v snapTs = false := fun v hv => hInv v (by simp [hv])
    show List.filter (fun v => versionVisible v snapTs) (hd :: (tl ++ base)) = readVersionsAt base snapTs
    rw [List.filter_cons, hHd]
    exact ih hTl

theorem readVersionsAt_supersede_before_commitTs (commitTs snapTs : Nat)
    (keys : List Nat) (vs : List MvccVersion) (hLt : snapTs < commitTs) :
    (readVersionsAt (supersedeVersions commitTs keys vs) snapTs).map (fun v => (v.key, v.val)) =
    (readVersionsAt vs snapTs).map (fun v => (v.key, v.val)) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    have hVis := supersedeOne_preserves_visibility_before_commitTs commitTs snapTs keys v hLt
    have hKv := supersedeOne_preserves_key_val commitTs keys v
    simp only [supersedeVersions, List.map_cons, readVersionsAt, List.filter_cons, hVis]
    split
    · simp [hKv.1, hKv.2]
      exact ih
    · exact ih

theorem stampCommitted_zeroes_deletedTs (commitTs : Nat) (pending : List MvccVersion) :
    ∀ v ∈ stampCommitted commitTs pending,
      v.committed = true ∧ v.createdTs = commitTs ∧ v.deletedTs = 0 := by
  intro v hv
  unfold stampCommitted at hv
  rw [List.mem_map] at hv
  rcases hv with ⟨w, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

theorem stampCommitted_mem_invisible (commitTs snapTs : Nat) (pending : List MvccVersion)
    (hGt : snapTs < commitTs) :
    ∀ v ∈ stampCommitted commitTs pending, versionVisible v snapTs = false := by
  intro v hv
  have ⟨_, hCr, _⟩ := stampCommitted_zeroes_deletedTs commitTs pending v hv
  exact future_commit_invisible v snapTs (by omega)

theorem stampCommitted_append_nonIncreasing (commitTs : Nat)
    (stamped base : List MvccVersion)
    (hSt : ∀ v ∈ stamped, v.createdTs = commitTs)
    (hBase : base.all (fun v => v.createdTs <= commitTs) = true)
    (hSorted : versionsNonIncreasing base = true) :
    versionsNonIncreasing (stamped ++ base) = true := by
  induction stamped with
  | nil => exact hSorted
  | cons a rest ih =>
    have hA : a.createdTs = commitTs := hSt a List.mem_cons_self
    have hRestSt : ∀ v ∈ rest, v.createdTs = commitTs := fun v hv => hSt v (List.mem_cons_of_mem a hv)
    have hTail := ih hRestSt
    cases rest with
    | nil =>
      cases base with
      | nil => rfl
      | cons b tl =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hBase
        simp only [List.singleton_append, versionsNonIncreasing, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hSorted⟩
    | cons r rs =>
      have hR : r.createdTs = commitTs := hRestSt r List.mem_cons_self
      simp only [List.cons_append, versionsNonIncreasing, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hTail⟩

theorem commitTx_rejects_empty (db : DbState) (tx : TxState)
    (hEmpty : tx.pendingWrites = []) :
    commitTx db tx = none := by
  unfold commitTx
  split
  · rfl
  · simp [hEmpty]

theorem commitTx_rejects_future_snapshot (db : DbState) (tx : TxState)
    (hFuture : db.nextTs < tx.baseSnapTs) :
    commitTx db tx = none := by
  unfold commitTx
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp

theorem commitTx_rejects_bad_magic (db : DbState) (tx : TxState)
    (h : db.magic ≠ dbMagic) :
    commitTx db tx = none := by
  unfold commitTx dbWellFormed
  simp [h]

theorem commitTx_rejects_conflict (db : DbState) (tx : TxState)
    (h : pendingHasConflict db.versions tx.baseSnapTs tx.pendingWrites = true) :
    commitTx db tx = none := by
  unfold commitTx
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp

theorem commitTx_preserves_wellFormed (db db' : DbState) (tx : TxState)
    (hCommit : commitTx db tx = some db') :
    dbWellFormed db' = true := by
  unfold commitTx at hCommit
  split at hCommit
  · cases hCommit
  rename_i hWf
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  rename_i hCap
  simp at hCommit
  subst hCommit
  have hWfTrue : dbWellFormed db = true := by
    cases h : dbWellFormed db with
    | true => rfl
    | false => simp [h] at hWf
  unfold dbWellFormed at hWfTrue ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWfTrue ⊢
  have hMagic := hWfTrue.1.1.1
  have hLen := hWfTrue.1.1.2
  have hAll := hWfTrue.1.2
  have hSorted := hWfTrue.2
  let commitTs := db.nextTs + 1
  let keys := tx.pendingWrites.map (fun w => w.key)
  let sup := supersedeVersions commitTs keys db.versions
  let st := stampCommitted commitTs tx.pendingWrites
  have hSupAll : sup.all (versionValidAt commitTs) = true :=
    supersedeVersions_all_valid db.nextTs keys db.versions hAll
  have hStAll : st.all (versionValidAt commitTs) = true := by
    rw [List.all_eq_true]
    intro v hv
    have ⟨hC, hCr, hDel⟩ := stampCommitted_zeroes_deletedTs commitTs tx.pendingWrites v hv
    simp [versionValidAt, hC, hCr, hDel]
  have hSupCrLe : sup.all (fun v => v.createdTs <= commitTs) = true := by
    rw [List.all_eq_true]
    intro v hv
    have hv' := (List.all_eq_true.mp hSupAll) v hv
    unfold versionValidAt at hv'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
    exact decide_eq_true hv'.1.2
  have hSupSorted : versionsNonIncreasing sup = true :=
    supersedeVersions_preserves_nonIncreasing commitTs keys db.versions hSorted
  have hAllOut : (st ++ sup).all (versionValidAt commitTs) = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨hStAll, hSupAll⟩
  have hSortOut : versionsNonIncreasing (st ++ sup) = true :=
    stampCommitted_append_nonIncreasing commitTs st sup
      (fun v hv => (stampCommitted_zeroes_deletedTs commitTs tx.pendingWrites v hv).2.1)
      hSupCrLe hSupSorted
  have hLenOut : (st ++ sup).length <= maxDbRows := by
    simp only [List.length_append, st, sup, stampCommitted, supersedeVersions, List.length_map]
    omega
  exact ⟨⟨⟨hMagic, hLenOut⟩, hAllOut⟩, hSortOut⟩

theorem deleteTx_preserves_wellFormed (db db' : DbState) (baseSnapTs key : Nat)
    (hDel : deleteTx db baseSnapTs key = some db') :
    dbWellFormed db' = true := by
  unfold deleteTx at hDel
  split at hDel
  · cases hDel
  rename_i hWf
  split at hDel
  · cases hDel
  split at hDel
  · cases hDel
  simp at hDel
  subst hDel
  have hWfTrue : dbWellFormed db = true := by
    cases h : dbWellFormed db with
    | true => rfl
    | false => simp [h] at hWf
  unfold dbWellFormed at hWfTrue ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWfTrue ⊢
  refine ⟨⟨⟨hWfTrue.1.1.1, ?_⟩, ?_⟩, ?_⟩
  · simp only [supersedeVersions, List.length_map]
    omega
  · exact supersedeVersions_all_valid db.nextTs [key] db.versions hWfTrue.1.2
  · exact supersedeVersions_preserves_nonIncreasing (db.nextTs + 1) [key] db.versions hWfTrue.2

theorem commitTx_repeatable_snapshot_key (db db' : DbState) (tx : TxState) (key snapTs : Nat)
    (hCommit : commitTx db tx = some db') (hSnap : snapTs ≤ db.nextTs) :
    readKeyAt db' key snapTs = readKeyAt db key snapTs := by
  unfold commitTx at hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  split at hCommit
  · cases hCommit
  simp at hCommit
  subst hCommit
  unfold readKeyAt
  rw [readKeyFromList_append_invisible _ _ key snapTs (stampCommitted_mem_invisible (db.nextTs + 1) snapTs tx.pendingWrites (by omega))]
  unfold readKeyFromList
  have hMap := readKeyBest_supersede_before_commitTs (db.nextTs + 1) snapTs key
    (tx.pendingWrites.map (fun w => w.key)) db.versions (by omega)
  cases hL : readKeyBest (supersedeVersions (db.nextTs + 1) (tx.pendingWrites.map (fun w => w.key)) db.versions) key snapTs <;>
  cases hR : readKeyBest db.versions key snapTs <;>
  simp [hL, hR] at hMap ⊢
  exact hMap

theorem hasWriteConflict_iff (baseSnapTs latestCommitTs : Nat) :
    hasWriteConflict baseSnapTs latestCommitTs = true ↔ baseSnapTs < latestCommitTs := by
  unfold hasWriteConflict
  simp [decide_eq_true_eq]

theorem latestCommitTsFor_ge_of_mem (vs : List MvccVersion) (v : MvccVersion) (k : Nat)
    (hMem : v ∈ vs) (hCom : v.committed = true) (hKey : v.key = k) :
    v.createdTs ≤ latestCommitTsFor vs k := by
  induction vs with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [latestCommitTsFor]
    rcases List.mem_cons.mp hMem with rfl | hTl
    · simp [hCom, hKey]
      exact Nat.le_max_left _ _
    · have hRec := ih hTl
      split
      · exact Nat.le_trans hRec (Nat.le_max_right _ _)
      · exact hRec

theorem pendingHasConflict_true_of_mem (vs : List MvccVersion) (baseSnapTs : Nat)
    (pending : List MvccVersion) (w : MvccVersion)
    (hMem : w ∈ pending) (hConf : anyConflictForKey vs baseSnapTs w.key = true) :
    pendingHasConflict vs baseSnapTs pending = true := by
  induction pending with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [pendingHasConflict]
    rcases List.mem_cons.mp hMem with rfl | hTl
    · simp [hConf]
    · simp [ih hTl]

theorem first_committer_wins (db db1 : DbState) (tx1 tx2 : TxState)
    (w1 w2 : MvccVersion) (k : Nat)
    (hC1 : commitTx db tx1 = some db1)
    (hMem1 : w1 ∈ tx1.pendingWrites) (hKey1 : w1.key = k)
    (hMem2 : w2 ∈ tx2.pendingWrites) (hKey2 : w2.key = k)
    (hNotSerialAfter : tx2.baseSnapTs ≠ db.nextTs + 1) :
    commitTx db1 tx2 = none := by
  have hDb1 : db1.nextTs = db.nextTs + 1 ∧
      db1.versions = stampCommitted (db.nextTs + 1) tx1.pendingWrites ++
        supersedeVersions (db.nextTs + 1) (tx1.pendingWrites.map (fun w => w.key)) db.versions := by
    unfold commitTx at hC1
    split at hC1
    · cases hC1
    split at hC1
    · cases hC1
    split at hC1
    · cases hC1
    split at hC1
    · cases hC1
    split at hC1
    · cases hC1
    split at hC1
    · cases hC1
    simp at hC1
    subst hC1
    exact ⟨rfl, rfl⟩
  by_cases hFuture : tx2.baseSnapTs > db1.nextTs
  · exact commitTx_rejects_future_snapshot db1 tx2 hFuture
  · have hLe : tx2.baseSnapTs ≤ db.nextTs := by omega
    let stampedW1 : MvccVersion := { w1 with createdTs := db.nextTs + 1, deletedTs := 0, committed := true }
    have hInStamped : stampedW1 ∈ stampCommitted (db.nextTs + 1) tx1.pendingWrites := by
      unfold stampCommitted
      exact List.mem_map_of_mem hMem1
    have hInDb1 : stampedW1 ∈ db1.versions := by
      rw [hDb1.2]
      exact List.mem_append_left _ hInStamped
    have hMaxGe : db.nextTs + 1 ≤ latestCommitTsFor db1.versions k :=
      latestCommitTsFor_ge_of_mem db1.versions stampedW1 k hInDb1 rfl hKey1
    have hConflictWrite : hasWriteConflict tx2.baseSnapTs (latestCommitTsFor db1.versions k) = true := by
      rw [hasWriteConflict_iff]
      omega
    have hAny : anyConflictForKey db1.versions tx2.baseSnapTs w2.key = true := by
      rw [hKey2]
      unfold anyConflictForKey
      simp [hConflictWrite]
    have hPend : pendingHasConflict db1.versions tx2.baseSnapTs tx2.pendingWrites = true :=
      pendingHasConflict_true_of_mem db1.versions tx2.baseSnapTs tx2.pendingWrites w2 hMem2 hAny
    exact commitTx_rejects_conflict db1 tx2 hPend

theorem firstCommitterOutcome_none_on_shared_key (db db1 : DbState) (tx1 tx2 : TxState)
    (w1 w2 : MvccVersion) (k : Nat)
    (hC1 : commitTx db tx1 = some db1)
    (hMem1 : w1 ∈ tx1.pendingWrites) (hKey1 : w1.key = k)
    (hMem2 : w2 ∈ tx2.pendingWrites) (hKey2 : w2.key = k)
    (hNotSerialAfter : tx2.baseSnapTs ≠ db.nextTs + 1) :
    firstCommitterOutcome db tx1 tx2 = none := by
  unfold firstCommitterOutcome
  rw [hC1]
  exact first_committer_wins db db1 tx1 tx2 w1 w2 k hC1 hMem1 hKey1 hMem2 hKey2 hNotSerialAfter

theorem rebindAll_rejects_length_mismatch (preds : List TypedPredicate) (params : List Int)
    (hNe : preds.length ≠ params.length) :
    rebindAll preds params = none := by
  induction preds generalizing params with
  | nil =>
    cases params with
    | nil => exact absurd rfl hNe
    | cons _ _ => rfl
  | cons p ps ih =>
    cases params with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons] at hNe
      have hSub : ps.length ≠ xs.length := by omega
      simp [rebindAll, ih xs hSub]

theorem rebindAll_sound (preds preds' : List TypedPredicate) (params : List Int)
    (h : rebindAll preds params = some preds') :
    preds'.length = preds.length ∧
    preds'.map (fun p => p.op) = preds.map (fun p => p.op) ∧
    preds'.map (fun p => p.colVal) = preds.map (fun p => p.colVal) := by
  induction preds generalizing preds' params with
  | nil =>
    cases params with
    | nil =>
      simp [rebindAll] at h
      subst h
      exact ⟨rfl, rfl, rfl⟩
    | cons _ _ => simp [rebindAll] at h
  | cons p ps ih =>
    cases params with
    | nil => simp [rebindAll] at h
    | cons x xs =>
      simp only [rebindAll] at h
      cases hRest : rebindAll ps xs with
      | none => simp [hRest] at h
      | some rs =>
        simp [hRest] at h
        subst h
        have ⟨hLen, hOps, hCols⟩ := ih rs xs hRest
        exact ⟨by simp [hLen], by simp [rebindPredicate, hOps], by simp [rebindPredicate, hCols]⟩

theorem rebindQuery_sound (q q' : TypedQuery) (params : List Int)
    (h : rebindQuery q params = some q') :
    queryArity q' = queryArity q ∧
    queryOps q' = queryOps q ∧
    queryCols q' = queryCols q := by
  unfold rebindQuery at h
  cases hAll : rebindAll q.predicates params with
  | none => simp [hAll] at h
  | some ps =>
    simp [hAll] at h
    subst h
    exact rebindAll_sound q.predicates ps params hAll

theorem encodeParamBytesGo_bounds (bs : List UInt8) (acc : Int) (hAcc : 0 ≤ acc) :
    acc * (256 ^ bs.length : Nat) ≤ encodeParamBytesGo acc bs ∧
    encodeParamBytesGo acc bs < (acc + 1) * (256 ^ bs.length : Nat) := by
  induction bs generalizing acc with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero, encodeParamBytesGo]
    change acc * 1 ≤ acc ∧ acc < (acc + 1) * 1
    omega
  | cons b rest ih =>
    have hbLo : (0 : Int) ≤ (b.toNat : Int) := Int.natCast_nonneg b.toNat
    have hbHi : (b.toNat : Int) < 256 := Int.ofNat_lt.mpr b.toNat_lt
    have hNext := ih (acc * 256 + (b.toNat : Int)) (by omega)
    have hPowStep : ((256 ^ (b :: rest).length : Nat) : Int) =
        ((256 ^ rest.length : Nat) : Int) * 256 := by
      simp only [List.length_cons, Nat.pow_succ, Int.natCast_mul]
      rfl
    have hEq1 : acc * ((256 ^ (b :: rest).length : Nat) : Int) =
        (acc * 256) * ((256 ^ rest.length : Nat) : Int) := by
      rw [hPowStep, Int.mul_comm ((256 ^ rest.length : Nat) : Int) 256, ← Int.mul_assoc]
    have hEq2 : (acc + 1) * ((256 ^ (b :: rest).length : Nat) : Int) =
        (acc * 256 + 256) * ((256 ^ rest.length : Nat) : Int) := by
      rw [hPowStep, Int.mul_comm ((256 ^ rest.length : Nat) : Int) 256, ← Int.mul_assoc, Int.add_mul, Int.one_mul]
    have hPowNonneg : (0 : Int) ≤ ((256 ^ rest.length : Nat) : Int) := Int.natCast_nonneg _
    change acc * ((256 ^ (b :: rest).length : Nat) : Int) ≤ encodeParamBytesGo (acc * 256 + (b.toNat : Int)) rest ∧
      encodeParamBytesGo (acc * 256 + (b.toNat : Int)) rest < (acc + 1) * ((256 ^ (b :: rest).length : Nat) : Int)
    rw [hEq1, hEq2]
    constructor
    · have hLe : (acc * 256) * ((256 ^ rest.length : Nat) : Int) ≤
          (acc * 256 + (b.toNat : Int)) * ((256 ^ rest.length : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) hPowNonneg
      exact Int.le_trans hLe hNext.1
    · have hLe : (acc * 256 + (b.toNat : Int) + 1) * ((256 ^ rest.length : Nat) : Int) ≤
          (acc * 256 + 256) * ((256 ^ rest.length : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) hPowNonneg
      exact Int.lt_of_lt_of_le hNext.2 hLe

theorem encodeParamBytesGo_inj_same_len (a b : List UInt8) (acc1 acc2 : Int)
    (hLen : a.length = b.length)
    (hAcc1 : 0 ≤ acc1) (hAcc2 : 0 ≤ acc2)
    (hEq : encodeParamBytesGo acc1 a = encodeParamBytesGo acc2 b) :
    acc1 = acc2 ∧ a = b := by
  induction a generalizing b acc1 acc2 with
  | nil =>
    cases b with
    | nil =>
      simp [encodeParamBytesGo] at hEq
      exact ⟨hEq, rfl⟩
    | cons _ _ => simp at hLen
  | cons ha ta ih =>
    cases b with
    | nil => simp at hLen
    | cons hb tb =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [encodeParamBytesGo] at hEq
      have hBaLo : (0 : Int) ≤ (ha.toNat : Int) := Int.natCast_nonneg _
      have hBaHi : (ha.toNat : Int) < 256 := Int.ofNat_lt.mpr ha.toNat_lt
      have hBbLo : (0 : Int) ≤ (hb.toNat : Int) := Int.natCast_nonneg _
      have hBbHi : (hb.toNat : Int) < 256 := Int.ofNat_lt.mpr hb.toNat_lt
      have ⟨hAccNext, hTail⟩ := ih tb (acc1 * 256 + (ha.toNat : Int))
        (acc2 * 256 + (hb.toNat : Int)) hLen (by omega) (by omega) hEq
      have hAccEq : acc1 = acc2 := by omega
      have hByteEq : ha.toNat = hb.toNat := by omega
      have hHaHb : ha = hb := UInt8.toNat_inj.mp hByteEq
      exact ⟨hAccEq, by rw [hHaHb, hTail]⟩

theorem encodeParamBytes_injective (a b : List UInt8)
    (h : encodeParamBytes a = encodeParamBytes b) :
    a = b := by
  unfold encodeParamBytes at h
  have hBa := encodeParamBytesGo_bounds a 1 (by omega)
  have hBb := encodeParamBytesGo_bounds b 1 (by omega)
  have hLen : a.length = b.length := by
    apply Classical.byContradiction
    intro hNe
    rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
    · have hStep : (2 : Int) * ((256 ^ a.length : Nat) : Int) ≤ ((256 ^ b.length : Nat) : Int) := by
        have h1 : 256 ^ (a.length + 1) ≤ 256 ^ b.length := Nat.pow_le_pow_right (by decide : 0 < 256) (by omega)
        have h2 : 2 * 256 ^ a.length ≤ 256 ^ b.length := by
          rw [Nat.pow_succ] at h1
          omega
        exact_mod_cast h2
      rw [h] at hBa
      omega
    · have hStep : (2 : Int) * ((256 ^ b.length : Nat) : Int) ≤ ((256 ^ a.length : Nat) : Int) := by
        have h1 : 256 ^ (b.length + 1) ≤ 256 ^ a.length := Nat.pow_le_pow_right (by decide : 0 < 256) (by omega)
        have h2 : 2 * 256 ^ b.length ≤ 256 ^ a.length := by
          rw [Nat.pow_succ] at h1
          omega
        exact_mod_cast h2
      rw [h] at hBa
      omega
  exact (encodeParamBytesGo_inj_same_len a b 1 1 hLen (by omega) (by omega) h).2

theorem paste_unattested_rejected (broker : ClipboardBroker) (cap : PasteCap) (caller nowMs : Nat)
    (h : cap.compositorAttested = false) :
    readClipboardWithCap broker cap caller nowMs = none := by
  simp [readClipboardWithCap, h]

theorem paste_wildcard_domain_rejected (broker : ClipboardBroker) (cap : PasteCap) (caller nowMs : Nat)
    (h : cap.targetDomain = 0) :
    readClipboardWithCap broker cap caller nowMs = none := by
  simp [readClipboardWithCap, h]

theorem paste_wrong_gen_or_hash_rejected (broker : ClipboardBroker) (cap : PasteCap) (caller nowMs : Nat)
    (h : cap.clipboardGen ≠ broker.currentGen ∨ cap.contentHash ≠ broker.currentHash) :
    readClipboardWithCap broker cap caller nowMs = none := by
  unfold readClipboardWithCap
  rcases h with hGen | hHash
  · simp [hGen]
  · simp [hHash]

theorem paste_expired_rejected (broker : ClipboardBroker) (cap : PasteCap) (caller nowMs : Nat)
    (h : cap.issuedMs + pasteTokenTtlMs < nowMs) :
    readClipboardWithCap broker cap caller nowMs = none := by
  unfold readClipboardWithCap
  have hnot : ¬ (nowMs - cap.issuedMs ≤ pasteTokenTtlMs) := by omega
  simp [hnot]

theorem paste_broker_single_use_no_replay (broker broker' : ClipboardBroker)
    (cap : PasteCap) (caller1 caller2 now1 now2 hval : Nat)
    (h : readClipboardWithCap broker cap caller1 now1 = some (broker', hval)) :
    readClipboardWithCap broker' cap caller2 now2 = none := by
  unfold readClipboardWithCap at h
  split at h
  · simp at h
    rcases h with ⟨rfl, _⟩
    simp [readClipboardWithCap]
  · cases h

theorem intent_only_exact_immutable_flag (ic : IntentCap)
    (h : ic.flags ≠ intentFlagImmutable) :
    validateIntentCap ic = false := by
  simp [validateIntentCap, h]

theorem intent_wildcard_target_rejected (ic : IntentCap)
    (h : ic.targetDomain = 0) :
    validateIntentCap ic = false := by
  simp [validateIntentCap, h]

theorem intent_zero_action_rejected (ic : IntentCap)
    (h : ic.actionId = 0) :
    validateIntentCap ic = false := by
  simp [validateIntentCap, h]

theorem dispatchIntent_single_use_no_replay (broker broker' : IntentBroker)
    (ic : IntentCap) (recv1 recv2 act : Nat)
    (h : dispatchIntent broker ic recv1 = some (broker', act)) :
    dispatchIntent broker' ic recv2 = none := by
  unfold dispatchIntent at h
  split at h
  · simp at h
    rcases h with ⟨rfl, _⟩
    simp [dispatchIntent]
  · cases h

theorem witness_future_baseSnapTs_rejected :
    let v1 : MvccVersion := { key := 1, val := 100, createdTs := 5, deletedTs := 0, committed := true }
    let db : DbState := { magic := dbMagic, versions := [v1], nextTs := 5 }
    let tx1 : TxState := { baseSnapTs := 5, pendingWrites := [{ key := 1, val := 200, createdTs := 5, deletedTs := 0, committed := false }] }
    let tx2Future : TxState := { baseSnapTs := 100, pendingWrites := [{ key := 1, val := 300, createdTs := 100, deletedTs := 0, committed := false }] }
    firstCommitterOutcome db tx1 tx2Future = none := by
  decide

theorem witness_zombie_deletedTs_sanitized :
    let db : DbState := { magic := dbMagic, versions := [], nextTs := 5 }
    let txZombie : TxState := {
      baseSnapTs := 5
      pendingWrites := [{ key := 1, val := 42, createdTs := 5, deletedTs := 1, committed := false }]
    }
    (match commitTx db txZombie with
     | none => false
     | some db' =>
       dbWellFormed db' &&
       readKeyAt db' 1 6 == some 42) = true := by
  decide

theorem witness_unsorted_and_future_db_rejected :
    let unsortedDb : DbState := {
      magic := dbMagic
      versions := [
        { key := 1, val := 100, createdTs := 1, deletedTs := 0, committed := true },
        { key := 1, val := 999, createdTs := 5, deletedTs := 0, committed := true }
      ]
      nextTs := 5
    }
    let futureDb : DbState := {
      magic := dbMagic
      versions := [
        { key := 1, val := 1, createdTs := 50, deletedTs := 0, committed := true }
      ]
      nextTs := 5
    }
    dbWellFormed unsortedDb = false ∧
    readKeyAt unsortedDb 1 5 = some 999 ∧
    dbWellFormed futureDb = false := by
  decide

theorem witness_repeatable_read_and_conflict :
    let baseRow : MvccVersion := { key := 1, val := 100, createdTs := 5, deletedTs := 0, committed := true }
    let db : DbState := { magic := dbMagic, versions := [baseRow], nextTs := 5 }
    let tx1 : TxState := { baseSnapTs := 5, pendingWrites := [{ key := 1, val := 200, createdTs := 5, deletedTs := 0, committed := false }] }
    let tx2 : TxState := { baseSnapTs := 5, pendingWrites := [{ key := 1, val := 300, createdTs := 5, deletedTs := 0, committed := false }] }
    (match commitTx db tx1 with
     | none => false
     | some db1 =>
       dbWellFormed db1 &&
       readKeyAt db1 1 5 == some 100 &&
       readKeyAt db1 1 6 == some 200 &&
       commitTx db1 tx2 == none) = true := by
  decide

theorem witness_rebind_arity_mismatch_and_byte_injectivity :
    let q : TypedQuery := {
      predicates := [
        { colVal := 1, op := QueryOp.eqCol, boundParam := 1 },
        { colVal := 99, op := QueryOp.eqCol, boundParam := 99 }
      ]
    }
    rebindQuery q [1] = none ∧
    encodeParamBytes [] ≠ encodeParamBytes [0] ∧
    encodeParamBytes [1] ≠ encodeParamBytes [0, 1] := by
  decide

theorem witness_paste_broker_blocks_wildcard_toctou_replay :
    let b0 : ClipboardBroker := { currentGen := 1, currentHash := 777, consumedIds := [] }
    let wildcard : PasteCap := { tokenId := 1, targetDomain := 0, issuedMs := 1000, clipboardGen := 1, contentHash := 777, compositorAttested := true }
    let stale : PasteCap := { tokenId := 2, targetDomain := 42, issuedMs := 1000, clipboardGen := 0, contentHash := 777, compositorAttested := true }
    let valid : PasteCap := { tokenId := 3, targetDomain := 42, issuedMs := 1000, clipboardGen := 1, contentHash := 777, compositorAttested := true }
    readClipboardWithCap b0 wildcard 0 1000 = none ∧
    readClipboardWithCap b0 stale 42 1000 = none ∧
    (match readClipboardWithCap b0 valid 42 1000 with
     | none => false
     | some (b1, val) =>
       val == 777 && readClipboardWithCap b1 valid 42 1001 == none) = true := by
  decide

theorem witness_intent_dual_flag_and_replay_blocked :
    let b0 : IntentBroker := { consumedIds := [] }
    let dualFlag : IntentCap := { tokenId := 1, targetDomain := 10, flags := 3, actionId := 5 }
    let maxFlag : IntentCap := { tokenId := 2, targetDomain := 10, flags := 0xFFFFFFFF, actionId := 5 }
    let valid : IntentCap := { tokenId := 3, targetDomain := 10, flags := intentFlagImmutable, actionId := 5 }
    validateIntentCap dualFlag = false ∧
    validateIntentCap maxFlag = false ∧
    (match dispatchIntent b0 valid 10 with
     | none => false
     | some (b1, act) =>
       act == 5 && dispatchIntent b1 valid 10 == none) = true := by
  decide

structure MvccRow64 where
  key : Nat
  val : Nat
  ownerDomain : BitVec 32
  beginTs : Nat
  endTs : Nat
  committed : Bool
  deriving DecidableEq

structure TxState64 where
  txId : Nat
  ownerDomain : BitVec 32
  baseSnapTs : Nat
  writes : List (Nat × Nat)
  active : Bool
  deriving DecidableEq

structure MvccStore64 where
  nextCommitTs : Nat
  activeSnaps : List Nat
  rows : List MvccRow64
  deriving DecidableEq

def txEndInf64 : Nat := 18446744073709551615

def hasWriteConflictDomain64 (store : MvccStore64) (ownerDomain : BitVec 32) (key baseSnapTs : Nat) : Bool :=
  store.rows.any (fun r =>
    r.committed && r.ownerDomain == ownerDomain && r.key == key &&
      (r.beginTs > baseSnapTs || (r.endTs != txEndInf64 && r.endTs > baseSnapTs)))

def supersedeOneDomain64 (r : MvccRow64) (ownerDomain : BitVec 32) (key commitTs : Nat) : MvccRow64 :=
  if r.committed && r.ownerDomain == ownerDomain && r.key == key && r.endTs == txEndInf64 then
    { r with endTs := commitTs }
  else
    r

def commitTxDomain64 (store : MvccStore64) (tx : TxState64) : Option MvccStore64 :=
  if !tx.active || tx.ownerDomain == BitVec.ofNat 32 0 then
    none
  else if tx.writes.any (fun (k, _) => hasWriteConflictDomain64 store tx.ownerDomain k tx.baseSnapTs) then
    none
  else
    let commitTs := store.nextCommitTs
    let superseded := tx.writes.foldl (fun rs (k, _) =>
      rs.map (fun r => supersedeOneDomain64 r tx.ownerDomain k commitTs)) store.rows
    let added := tx.writes.map (fun (k, v) =>
      { key := k, val := v, ownerDomain := tx.ownerDomain, beginTs := commitTs, endTs := txEndInf64, committed := true })
    let nextSnaps := store.activeSnaps.filter (fun s => s != tx.baseSnapTs)
    some { nextCommitTs := commitTs + 1, activeSnaps := nextSnaps, rows := added ++ superseded }

def rollbackTxDomain64 (store : MvccStore64) (tx : TxState64) : MvccStore64 × TxState64 :=
  let nextSnaps := store.activeSnaps.filter (fun s => s != tx.baseSnapTs)
  ({ store with activeSnaps := nextSnaps }, { tx with active := false, ownerDomain := BitVec.ofNat 32 0, writes := [] })

def paramFromUntrustedBytesChecked64 (bytes : List UInt8) : Option (BitVec 64) :=
  if bytes.length > 7 then
    none
  else
    some (BitVec.ofInt 64 (encodeParamBytes bytes))

structure IntentBroker64 where
  minValidCapId : BitVec 64
  consumedIds : List (BitVec 64)
  maxConsumed : Nat
  deriving DecidableEq

def dispatchIntent64 (broker : IntentBroker64) (tokenId : BitVec 64) (targetDomain actionId : Nat) (flags : Nat) :
    Option (IntentBroker64 × Nat) :=
  if flags != intentFlagImmutable || targetDomain == 0 then
    none
  else if tokenId < broker.minValidCapId then
    none
  else if broker.consumedIds.any (fun cid => cid == tokenId) then
    none
  else
    let nextMin :=
      if broker.consumedIds.length ≥ broker.maxConsumed then
        match broker.consumedIds.getLast? with
        | some ev => if ev ≥ broker.minValidCapId then ev + BitVec.ofNat 64 1 else broker.minValidCapId
        | none => broker.minValidCapId
      else
        broker.minValidCapId
    let nextConsumed := (tokenId :: broker.consumedIds).take broker.maxConsumed
    some ({ broker with minValidCapId := nextMin, consumedIds := nextConsumed }, actionId)

theorem supersedeOneDomain64_preserves_other_domain
    (r : MvccRow64) (dom : BitVec 32) (key commitTs : Nat)
    (hNe : r.ownerDomain ≠ dom) :
    supersedeOneDomain64 r dom key commitTs = r := by
  simp [supersedeOneDomain64, hNe]

theorem trackB_db_paste_intent_exploit_rejections :
    let store0 : MvccStore64 :=
      { nextCommitTs := 5
        activeSnaps := [4]
        rows := [{ key := 1, val := 99, ownerDomain := BitVec.ofNat 32 10, beginTs := 4, endTs := txEndInf64, committed := true }] }
    let crossDomainTx : TxState64 :=
      { txId := 1, ownerDomain := BitVec.ofNat 32 20, baseSnapTs := 2, writes := [(1, 777)], active := true }
    let (storeRolled, txRolled) := rollbackTxDomain64 store0 crossDomainTx
    let b0 : IntentBroker64 :=
      { minValidCapId := BitVec.ofNat 64 5, consumedIds := [], maxConsumed := 64 }
    hasWriteConflictDomain64 store0 (BitVec.ofNat 32 20) 1 2 = false ∧
      txRolled.ownerDomain = BitVec.ofNat 32 0 ∧
      storeRolled.activeSnaps = [4] ∧
      paramFromUntrustedBytesChecked64 [1, 2, 3, 4, 5, 6, 7, 8] = none ∧
      (paramFromUntrustedBytesChecked64 [1, 2, 3, 4, 5, 6, 7]).isSome = true ∧
      dispatchIntent64 b0 (BitVec.ofNat 64 4) 10 5 intentFlagImmutable = none := by
  decide

end BraceApp
