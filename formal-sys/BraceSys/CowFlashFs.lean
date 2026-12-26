set_option autoImplicit false

namespace BraceSys

def brfsMagic : BitVec 32 := 0x42524653#32

def computeSbChecksum (magic : BitVec 32) (commitSeq rootInode : BitVec 64) : BitVec 32 :=
  let seqLo : BitVec 32 := BitVec.ofNat 32 commitSeq.toNat
  let seqHi : BitVec 32 := BitVec.ofNat 32 (commitSeq.toNat >>> 32)
  let inoLo : BitVec 32 := BitVec.ofNat 32 rootInode.toNat
  let inoHi : BitVec 32 := BitVec.ofNat 32 (rootInode.toNat >>> 32)
  ((magic ^^^ seqLo) + (seqHi ^^^ inoLo)) ^^^ (inoHi + 0x9E3779B9#32)

inductive FlashWriteOp where
  | clearCommitFlag
  | writePayload (commitSeq rootInode : BitVec 64) (checksum : BitVec 32)
  | flushBarrier
  | setCommitFlag
  deriving DecidableEq, Repr

def traceBarrierOrdered (trace : List FlashWriteOp) : Bool :=
  match trace with
  | .clearCommitFlag :: .flushBarrier :: .writePayload _ _ _ :: .flushBarrier :: .setCommitFlag :: [] => true
  | _ => false

def commitSuperblockTrace (commitSeq rootInode : BitVec 64) : List FlashWriteOp :=
  let csum := computeSbChecksum brfsMagic commitSeq rootInode
  [ .clearCommitFlag
  , .flushBarrier
  , .writePayload commitSeq rootInode csum
  , .flushBarrier
  , .setCommitFlag ]

structure Superblock where
  magic : BitVec 32
  commitSeq : BitVec 64
  rootInode : BitVec 64
  checksum : BitVec 32
  barrierFlushed : Bool
  writeTrace : List FlashWriteOp
  deriving DecidableEq, Repr

def mkValidSuperblock (commitSeq rootInode : BitVec 64) : Superblock :=
  { magic := brfsMagic
    commitSeq := commitSeq
    rootInode := rootInode
    checksum := computeSbChecksum brfsMagic commitSeq rootInode
    barrierFlushed := true
    writeTrace := commitSuperblockTrace commitSeq rootInode }

def sbChecksumOk (sb : Superblock) : Bool :=
  sb.checksum == computeSbChecksum sb.magic sb.commitSeq sb.rootInode

def sbValid (sb : Superblock) : Bool :=
  sb.magic == brfsMagic &&
  sbChecksumOk sb &&
  sb.barrierFlushed &&
  traceBarrierOrdered sb.writeTrace

def recoverSuperblock (sbA sbB : Superblock) : Option Superblock :=
  match sbValid sbA, sbValid sbB with
  | false, false => none
  | true, false => some sbA
  | false, true => some sbB
  | true, true =>
    if sbA.commitSeq.toNat > sbB.commitSeq.toNat then some sbA
    else if sbB.commitSeq.toNat > sbA.commitSeq.toNat then some sbB
    else if sbA == sbB then some sbA
    else none

theorem commitSuperblockTrace_ordered (commitSeq rootInode : BitVec 64) :
    traceBarrierOrdered (commitSuperblockTrace commitSeq rootInode) = true := rfl

theorem mkValidSuperblock_valid (commitSeq rootInode : BitVec 64) :
    sbValid (mkValidSuperblock commitSeq rootInode) = true := by
  simp [sbValid, mkValidSuperblock, sbChecksumOk, commitSuperblockTrace_ordered]

theorem sbValid_true_iff (sb : Superblock) :
    sbValid sb = true ↔
      sb.magic = brfsMagic ∧
      sb.checksum = computeSbChecksum sb.magic sb.commitSeq sb.rootInode ∧
      sb.barrierFlushed = true ∧
      traceBarrierOrdered sb.writeTrace = true := by
  unfold sbValid sbChecksumOk
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem sbValid_false_of_checksum_mismatch (sb : Superblock)
    (h : sb.checksum ≠ computeSbChecksum sb.magic sb.commitSeq sb.rootInode) :
    sbValid sb = false := by
  unfold sbValid sbChecksumOk
  have hbeq : (sb.checksum == computeSbChecksum sb.magic sb.commitSeq sb.rootInode) = false :=
    beq_false_of_ne h
  rw [hbeq]
  simp

theorem sbValid_false_of_barrier_false (sb : Superblock) (h : sb.barrierFlushed = false) :
    sbValid sb = false := by
  unfold sbValid
  rw [h]
  simp

theorem sbValid_false_of_unordered_trace (sb : Superblock)
    (h : traceBarrierOrdered sb.writeTrace = false) :
    sbValid sb = false := by
  unfold sbValid
  rw [h]
  simp

theorem sbValid_false_of_bad_magic (sb : Superblock) (h : sb.magic ≠ brfsMagic) :
    sbValid sb = false := by
  unfold sbValid
  have hbeq : (sb.magic == brfsMagic) = false := beq_false_of_ne h
  rw [hbeq]
  simp

theorem recoverSuperblock_commutative (sbA sbB : Superblock) :
    recoverSuperblock sbA sbB = recoverSuperblock sbB sbA := by
  unfold recoverSuperblock
  cases hA : sbValid sbA <;> cases hB : sbValid sbB <;> simp only
  by_cases h1 : sbA.commitSeq.toNat > sbB.commitSeq.toNat
  · have h2 : ¬ (sbB.commitSeq.toNat > sbA.commitSeq.toNat) := by omega
    simp [h1, h2]
  · by_cases h2 : sbB.commitSeq.toNat > sbA.commitSeq.toNat
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      by_cases heq : sbA = sbB
      · subst heq; simp
      · have hne1 : (sbA == sbB) = false := beq_false_of_ne heq
        have hne2 : (sbB == sbA) = false := beq_false_of_ne (fun h => heq h.symm)
        simp [hne1, hne2]

theorem recoverSuperblock_rejects_conflicting_tie (sbA sbB : Superblock)
    (hA : sbValid sbA = true) (hB : sbValid sbB = true)
    (hseq : sbA.commitSeq = sbB.commitSeq) (hne : sbA ≠ sbB) :
    recoverSuperblock sbA sbB = none := by
  unfold recoverSuperblock
  rw [hA, hB, hseq]
  have hlt : ¬ (sbB.commitSeq.toNat > sbB.commitSeq.toNat) := by omega
  have hbeq : (sbA == sbB) = false := beq_false_of_ne hne
  simp [hlt, hbeq]

theorem recoverSuperblock_rejects_conflicting_rootInode_tie (sbA sbB : Superblock)
    (hA : sbValid sbA = true) (hB : sbValid sbB = true)
    (hseq : sbA.commitSeq = sbB.commitSeq) (hino : sbA.rootInode ≠ sbB.rootInode) :
    recoverSuperblock sbA sbB = none :=
  recoverSuperblock_rejects_conflicting_tie sbA sbB hA hB hseq (fun heq => hino (by rw [heq]))

theorem recoverSuperblock_uncommitted_B_checksum (sbA sbB : Superblock)
    (hA : sbValid sbA = true)
    (hB : sbB.checksum ≠ computeSbChecksum sbB.magic sbB.commitSeq sbB.rootInode) :
    recoverSuperblock sbA sbB = some sbA := by
  unfold recoverSuperblock
  rw [hA, sbValid_false_of_checksum_mismatch sbB hB]

theorem recoverSuperblock_uncommitted_B_barrier (sbA sbB : Superblock)
    (hA : sbValid sbA = true) (hB : sbB.barrierFlushed = false) :
    recoverSuperblock sbA sbB = some sbA := by
  unfold recoverSuperblock
  rw [hA, sbValid_false_of_barrier_false sbB hB]

theorem recoverSuperblock_bad_magic_A (sbA sbB : Superblock)
    (hB : sbValid sbB = true) (hA : sbA.magic ≠ brfsMagic) :
    recoverSuperblock sbA sbB = some sbB := by
  unfold recoverSuperblock
  rw [sbValid_false_of_bad_magic sbA hA, hB]

theorem recoverSuperblock_bad_magic_B (sbA sbB : Superblock)
    (hA : sbValid sbA = true) (hB : sbB.magic ≠ brfsMagic) :
    recoverSuperblock sbA sbB = some sbA := by
  unfold recoverSuperblock
  rw [hA, sbValid_false_of_bad_magic sbB hB]

theorem recoverSuperblock_uncommitted_B (sbA sbB : Superblock)
    (hA : sbValid sbA = true)
    (hB : sbB.checksum ≠ computeSbChecksum sbB.magic sbB.commitSeq sbB.rootInode ∨
          sbB.barrierFlushed = false ∨
          traceBarrierOrdered sbB.writeTrace = false) :
    recoverSuperblock sbA sbB = some sbA := by
  rcases hB with hc | hb | ht
  · exact recoverSuperblock_uncommitted_B_checksum sbA sbB hA hc
  · exact recoverSuperblock_uncommitted_B_barrier sbA sbB hA hb
  · unfold recoverSuperblock; rw [hA, sbValid_false_of_unordered_trace sbB ht]

theorem recoverSuperblock_uncommitted_A (sbA sbB : Superblock)
    (hB : sbValid sbB = true)
    (hA : sbA.checksum ≠ computeSbChecksum sbA.magic sbA.commitSeq sbA.rootInode ∨
          sbA.barrierFlushed = false ∨
          traceBarrierOrdered sbA.writeTrace = false) :
    recoverSuperblock sbA sbB = some sbB := by
  rw [recoverSuperblock_commutative]
  exact recoverSuperblock_uncommitted_B sbB sbA hB hA

theorem recoverSuperblock_committed_B_advances (sbA sbB : Superblock)
    (hA : sbValid sbA = true) (hB : sbValid sbB = true)
    (hseq : sbA.commitSeq.toNat < sbB.commitSeq.toNat) :
    recoverSuperblock sbA sbB = some sbB := by
  unfold recoverSuperblock
  rw [hA, hB]
  have h1 : ¬ (sbA.commitSeq.toNat > sbB.commitSeq.toNat) := by omega
  have h2 : sbB.commitSeq.toNat > sbA.commitSeq.toNat := hseq
  simp [h1, h2]

theorem recoverSuperblock_same_valid (sb : Superblock) (h : sbValid sb = true) :
    recoverSuperblock sb sb = some sb := by
  unfold recoverSuperblock
  rw [h]
  simp

theorem recoverSuperblock_always_valid (sbA sbB sb : Superblock)
    (h : recoverSuperblock sbA sbB = some sb) :
    sbValid sb = true := by
  unfold recoverSuperblock at h
  cases hA : sbValid sbA <;> cases hB : sbValid sbB <;> simp only [hA, hB] at h
  · cases h
  · simp only [Option.some.injEq] at h; rw [← h]; exact hB
  · simp only [Option.some.injEq] at h; rw [← h]; exact hA
  · by_cases h1 : sbA.commitSeq.toNat > sbB.commitSeq.toNat
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact hA
    · by_cases h2 : sbB.commitSeq.toNat > sbA.commitSeq.toNat
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact hB
      · by_cases heq : (sbA == sbB) = true
        · simp only [h1, h2, heq, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact hA
        · simp only [h1, h2, heq, ↓reduceIte, reduceCtorEq] at h

theorem recoverSuperblock_is_A_or_B (sbA sbB sb : Superblock)
    (h : recoverSuperblock sbA sbB = some sb) :
    sb = sbA ∨ sb = sbB := by
  unfold recoverSuperblock at h
  cases hA : sbValid sbA <;> cases hB : sbValid sbB <;> simp only [hA, hB] at h
  · cases h
  · simp only [Option.some.injEq] at h; exact Or.inr h.symm
  · simp only [Option.some.injEq] at h; exact Or.inl h.symm
  · by_cases h1 : sbA.commitSeq.toNat > sbB.commitSeq.toNat
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; exact Or.inl h.symm
    · by_cases h2 : sbB.commitSeq.toNat > sbA.commitSeq.toNat
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h; exact Or.inr h.symm
      · by_cases heq : (sbA == sbB) = true
        · simp only [h1, h2, heq, ↓reduceIte, Option.some.injEq] at h; exact Or.inl h.symm
        · simp only [h1, h2, heq, ↓reduceIte, reduceCtorEq] at h

theorem recoverSuperblock_maximal_seq (sbA sbB sb : Superblock)
    (h : recoverSuperblock sbA sbB = some sb) :
    (sbValid sbA = true → sbA.commitSeq.toNat ≤ sb.commitSeq.toNat) ∧
    (sbValid sbB = true → sbB.commitSeq.toNat ≤ sb.commitSeq.toNat) := by
  unfold recoverSuperblock at h
  cases hA : sbValid sbA <;> cases hB : sbValid sbB <;> simp only [hA, hB] at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h
    exact ⟨fun hf => Bool.noConfusion hf, fun _ => Nat.le_refl _⟩
  · simp only [Option.some.injEq] at h; subst h
    exact ⟨fun _ => Nat.le_refl _, fun hf => Bool.noConfusion hf⟩
  · by_cases h1 : sbA.commitSeq.toNat > sbB.commitSeq.toNat
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_of_lt h1⟩
    · by_cases h2 : sbB.commitSeq.toNat > sbA.commitSeq.toNat
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨fun _ => Nat.le_of_lt h2, fun _ => Nat.le_refl _⟩
      · by_cases heq : (sbA == sbB) = true
        · simp only [h1, h2, heq, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_of_not_gt h2⟩
        · simp only [h1, h2, heq, ↓reduceIte, reduceCtorEq] at h

theorem recoverSuperblock_preserves_rootInode_prev (sbA sbB sb : Superblock)
    (hA : sbValid sbA = true)
    (hB : sbB.checksum ≠ computeSbChecksum sbB.magic sbB.commitSeq sbB.rootInode ∨
          sbB.barrierFlushed = false ∨
          traceBarrierOrdered sbB.writeTrace = false)
    (hrec : recoverSuperblock sbA sbB = some sb) :
    sb.rootInode = sbA.rootInode := by
  rw [recoverSuperblock_uncommitted_B sbA sbB hA hB] at hrec
  injection hrec with hs
  rw [← hs]

def witnessSbASeq41 : Superblock := mkValidSuperblock 41#64 100#64

def witnessSbBSeq42Torn : Superblock :=
  { mkValidSuperblock 42#64 200#64 with checksum := 0xDEADBEEF#32 }

def witnessSbBSeq42PreBarrier : Superblock :=
  { mkValidSuperblock 42#64 200#64 with barrierFlushed := false }

def witnessSbBSeq42UnorderedTrace : Superblock :=
  { mkValidSuperblock 42#64 200#64 with
    writeTrace := [.clearCommitFlag, .writePayload 42#64 200#64 0#32, .flushBarrier, .setCommitFlag] }

def witnessSbBSeq42Committed : Superblock := mkValidSuperblock 42#64 200#64

theorem witness_torn_superblock_recovery :
    recoverSuperblock witnessSbASeq41 witnessSbBSeq42Torn = some witnessSbASeq41 := rfl

theorem witness_pre_barrier_recovery :
    recoverSuperblock witnessSbASeq41 witnessSbBSeq42PreBarrier = some witnessSbASeq41 := rfl

theorem witness_unordered_trace_recovery :
    recoverSuperblock witnessSbASeq41 witnessSbBSeq42UnorderedTrace = some witnessSbASeq41 := rfl

theorem witness_committed_superblock_advances :
    recoverSuperblock witnessSbASeq41 witnessSbBSeq42Committed = some witnessSbBSeq42Committed := rfl

theorem witness_both_invalid_recovery :
    recoverSuperblock witnessSbBSeq42Torn witnessSbBSeq42PreBarrier = none := rfl

theorem witness_conflicting_tie_rejected :
    recoverSuperblock (mkValidSuperblock 42#64 100#64) (mkValidSuperblock 42#64 999#64) = none := rfl

def dirLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, key =>
    if k == key then some v else dirLookup rest key

def dirRemove : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (k, v) :: rest, key =>
    if k == key then dirRemove rest key else (k, v) :: dirRemove rest key

def dirSet (dir : List (Nat × Nat)) (key val : Nat) : List (Nat × Nat) :=
  (key, val) :: dirRemove dir key

def dirKeysNodup (dir : List (Nat × Nat)) : Prop :=
  (dir.map Prod.fst).Nodup

def dirHasNoDupKeys : List (Nat × Nat) → Bool
  | [] => true
  | (k, _) :: rest =>
    !(rest.any (fun p => p.1 == k)) && dirHasNoDupKeys rest

def renameEntry (dir : List (Nat × Nat)) (src dst : Nat) : List (Nat × Nat) :=
  if src == dst then dir
  else
    match dirLookup dir src with
    | none => dir
    | some ino => dirSet (dirRemove dir src) dst ino

def renameEntryChecked (dir : List (Nat × Nat)) (src dst : Nat) : Option (List (Nat × Nat)) :=
  if dirHasNoDupKeys dir then some (renameEntry dir src dst)
  else none

theorem dirHasNoDupKeys_iff_nodup (dir : List (Nat × Nat)) :
    dirHasNoDupKeys dir = true ↔ dirKeysNodup dir := by
  induction dir with
  | nil =>
    simp [dirHasNoDupKeys, dirKeysNodup]
  | cons entry rest ih =>
    cases entry with
    | mk k v =>
      simp only [dirHasNoDupKeys, dirKeysNodup, List.map_cons, List.nodup_cons,
        Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · intro ⟨hnone, hrest⟩
        refine ⟨?_, ih.mp hrest⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨k2, v2⟩, hm, hk⟩
        dsimp only at hk
        have hany : rest.any (fun p => p.1 == k) = true := by
          rw [List.any_eq_true]
          exact ⟨(k2, v2), hm, by simp [hk]⟩
        rw [hnone] at hany
        exact Bool.noConfusion hany
      · intro ⟨hnotmem, hrest⟩
        refine ⟨?_, ih.mpr hrest⟩
        cases hany : rest.any (fun p => p.1 == k)
        · rfl
        · exfalso
          rw [List.any_eq_true] at hany
          rcases hany with ⟨⟨k2, v2⟩, hm, hk⟩
          simp only [beq_iff_eq] at hk
          apply hnotmem
          rw [List.mem_map]
          exact ⟨(k2, v2), hm, hk⟩

theorem dirRemove_mem_imp (dir : List (Nat × Nat)) (key : Nat) (p : Nat × Nat)
    (h : p ∈ dirRemove dir key) : p ∈ dir ∧ p.1 ≠ key := by
  induction dir with
  | nil => cases h
  | cons entry rest ih =>
    cases entry with
    | mk k v =>
      unfold dirRemove at h
      by_cases hk : k == key
      · simp [hk] at h
        have ⟨hm, hne⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, hne⟩
      · simp [hk] at h
        cases h with
        | inl heq =>
          subst heq
          refine ⟨List.mem_cons_self, ?_⟩
          intro hkk
          dsimp only at hkk
          exact hk (by simp [hkk])
        | inr htail =>
          have ⟨hm, hne⟩ := ih htail
          exact ⟨List.mem_cons_of_mem _ hm, hne⟩

theorem dirRemove_not_mem_key (dir : List (Nat × Nat)) (key : Nat) :
    key ∉ (dirRemove dir key).map Prod.fst := by
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨p, hp, hk⟩
  have ⟨_, hne⟩ := dirRemove_mem_imp dir key p hp
  exact hne hk

theorem dirRemove_keys_nodup (dir : List (Nat × Nat)) (key : Nat)
    (h : dirKeysNodup dir) : dirKeysNodup (dirRemove dir key) := by
  induction dir with
  | nil => exact h
  | cons entry rest ih =>
    cases entry with
    | mk k v =>
      unfold dirKeysNodup at h
      rw [List.map_cons, List.nodup_cons] at h
      unfold dirRemove
      by_cases hk : k == key
      · simp [hk]
        exact ih h.2
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, dirKeysNodup, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨p, hp, hpk⟩
        have ⟨hm, _⟩ := dirRemove_mem_imp rest key p hp
        apply h.1
        rw [List.mem_map]
        exact ⟨p, hm, hpk⟩

theorem dirSet_keys_nodup (dir : List (Nat × Nat)) (key val : Nat)
    (h : dirKeysNodup dir) : dirKeysNodup (dirSet dir key val) := by
  unfold dirSet dirKeysNodup
  rw [List.map_cons, List.nodup_cons]
  exact ⟨dirRemove_not_mem_key dir key, dirRemove_keys_nodup dir key h⟩

theorem renameEntry_preserves_nodup (dir : List (Nat × Nat)) (src dst : Nat)
    (h : dirKeysNodup dir) : dirKeysNodup (renameEntry dir src dst) := by
  unfold renameEntry
  by_cases hsd : src == dst
  · simp [hsd, h]
  · simp only [hsd, Bool.false_eq_true, ↓reduceIte]
    cases dirLookup dir src with
    | none => exact h
    | some ino => exact dirSet_keys_nodup (dirRemove dir src) dst ino (dirRemove_keys_nodup dir src h)

theorem renameEntryChecked_output_nodup (dir out : List (Nat × Nat)) (src dst : Nat)
    (h : renameEntryChecked dir src dst = some out) :
    dirKeysNodup out := by
  unfold renameEntryChecked at h
  by_cases hnd : dirHasNoDupKeys dir = true
  · simp [hnd] at h
    rw [← h]
    exact renameEntry_preserves_nodup dir src dst ((dirHasNoDupKeys_iff_nodup dir).mp hnd)
  · simp [hnd] at h

theorem dirLookup_dirRemove_self (dir : List (Nat × Nat)) (key : Nat) :
    dirLookup (dirRemove dir key) key = none := by
  induction dir with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | mk k v =>
      unfold dirRemove
      by_cases h : k == key
      · simp [h, ih]
      · simp [h, dirLookup, ih]

theorem dirLookup_dirRemove_ne (dir : List (Nat × Nat)) (key other : Nat)
    (hne : other ≠ key) :
    dirLookup (dirRemove dir key) other = dirLookup dir other := by
  induction dir with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | mk k v =>
      unfold dirRemove
      by_cases h : k == key
      · have hk : k = key := eq_of_beq h
        have hko : (k == other) = false := beq_false_of_ne (fun heq => hne (heq.symm.trans hk))
        simp [h, dirLookup, hko, ih]
      · simp [h, dirLookup, ih]

theorem dirLookup_dirSet_self (dir : List (Nat × Nat)) (key val : Nat) :
    dirLookup (dirSet dir key val) key = some val := by
  unfold dirSet dirLookup
  simp

theorem dirLookup_dirSet_ne (dir : List (Nat × Nat)) (key val other : Nat)
    (hne : other ≠ key) :
    dirLookup (dirSet dir key val) other = dirLookup dir other := by
  unfold dirSet
  rw [dirLookup]
  have hko : (key == other) = false := beq_false_of_ne (fun heq => hne heq.symm)
  simp [hko, dirLookup_dirRemove_ne dir key other hne]

theorem renameEntry_self (dir : List (Nat × Nat)) (name : Nat) :
    renameEntry dir name name = dir := by
  unfold renameEntry
  simp

theorem renameEntry_missing_src (dir : List (Nat × Nat)) (src dst : Nat)
    (hmiss : dirLookup dir src = none) :
    renameEntry dir src dst = dir := by
  unfold renameEntry
  by_cases h : src == dst
  · simp [h]
  · simp [h, hmiss]

theorem renameEntry_missing_preserves_dst (dir : List (Nat × Nat)) (src dst : Nat)
    (hmiss : dirLookup dir src = none) :
    dirLookup (renameEntry dir src dst) dst = dirLookup dir dst := by
  rw [renameEntry_missing_src dir src dst hmiss]

theorem renameEntry_dst_eq (dir : List (Nat × Nat)) (src dst ino : Nat)
    (hne : src ≠ dst) (hlook : dirLookup dir src = some ino) :
    dirLookup (renameEntry dir src dst) dst = some ino := by
  unfold renameEntry
  have hsd : (src == dst) = false := beq_false_of_ne hne
  simp [hsd, hlook, dirLookup_dirSet_self]

theorem renameEntry_src_eq_none (dir : List (Nat × Nat)) (src dst ino : Nat)
    (hne : src ≠ dst) (hlook : dirLookup dir src = some ino) :
    dirLookup (renameEntry dir src dst) src = none := by
  unfold renameEntry
  have hsd : (src == dst) = false := beq_false_of_ne hne
  simp [hsd, hlook, dirLookup_dirSet_ne _ dst ino src hne, dirLookup_dirRemove_self]

theorem renameEntry_other_eq (dir : List (Nat × Nat)) (src dst ino other : Nat)
    (hne : src ≠ dst) (hlook : dirLookup dir src = some ino)
    (hns : other ≠ src) (hnd : other ≠ dst) :
    dirLookup (renameEntry dir src dst) other = dirLookup dir other := by
  unfold renameEntry
  have hsd : (src == dst) = false := beq_false_of_ne hne
  simp [hsd, hlook, dirLookup_dirSet_ne _ dst ino other hnd, dirLookup_dirRemove_ne dir src other hns]

theorem renameEntry_atomic_post (dir : List (Nat × Nat)) (src dst ino : Nat)
    (hne : src ≠ dst) (hlook : dirLookup dir src = some ino) (hnd : dirKeysNodup dir) :
    dirLookup (renameEntry dir src dst) dst = some ino ∧
    dirLookup (renameEntry dir src dst) src = none ∧
    dirKeysNodup (renameEntry dir src dst) ∧
    ∀ other, other ≠ src → other ≠ dst →
      dirLookup (renameEntry dir src dst) other = dirLookup dir other := by
  refine ⟨renameEntry_dst_eq dir src dst ino hne hlook,
    renameEntry_src_eq_none dir src dst ino hne hlook,
    renameEntry_preserves_nodup dir src dst hnd, ?_⟩
  intro other hns hnd'
  exact renameEntry_other_eq dir src dst ino other hne hlook hns hnd'

theorem witness_rename_overwrite :
    let d := [(1, 10), (2, 20), (3, 30)]
    let d' := renameEntry d 1 2
    dirLookup d' 2 = some 10 ∧ dirLookup d' 1 = none ∧ dirLookup d' 3 = some 30 :=
  ⟨rfl, rfl, rfl⟩

theorem witness_rename_missing_src_preserves_dst :
    dirLookup (renameEntry [(2, 20), (3, 30)] 9 2) 2 = some 20 := rfl

theorem witness_rename_checked_rejects_dup_keys :
    renameEntryChecked [(1, 10), (1, 99)] 1 1 = none := rfl

theorem witness_rename_checked_rejects_unrelated_dup :
    renameEntryChecked [(1, 10), (2, 20), (3, 30), (3, 33)] 1 2 = none := rfl

structure SegmentMeta where
  segId : Nat
  liveBlocks : Nat
  eraseCount : Nat
  epoch : Nat
  deriving DecidableEq, Repr

structure Snapshot where
  snapId : Nat
  pinnedEpoch : Nat
  deriving DecidableEq, Repr

def computeMinPinnedEpoch (snaps : List Snapshot) (currentEpoch : Nat) : Nat :=
  match snaps with
  | [] => currentEpoch
  | s :: rest => Nat.min s.pinnedEpoch (computeMinPinnedEpoch rest currentEpoch)

theorem computeMinPinnedEpoch_le_current (snaps : List Snapshot) (currentEpoch : Nat) :
    computeMinPinnedEpoch snaps currentEpoch ≤ currentEpoch := by
  induction snaps with
  | nil => exact Nat.le_refl _
  | cons s rest ih =>
    unfold computeMinPinnedEpoch
    exact Nat.le_trans (Nat.min_le_right _ _) ih

theorem computeMinPinnedEpoch_le_snap (snaps : List Snapshot) (currentEpoch : Nat)
    (s : Snapshot) (hmem : s ∈ snaps) :
    computeMinPinnedEpoch snaps currentEpoch ≤ s.pinnedEpoch := by
  induction snaps with
  | nil => cases hmem
  | cons hd rest ih =>
    unfold computeMinPinnedEpoch
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      exact Nat.min_le_left _ _
    | inr htail =>
      exact Nat.le_trans (Nat.min_le_right _ _) (ih htail)

def segLiveBlockCount (liveBlocks : List (Nat × Nat)) (segId : Nat) : Nat :=
  (liveBlocks.filter (fun p => p.1 == segId)).length

def segMetaConsistent (segs : List SegmentMeta) (liveBlocks : List (Nat × Nat)) : Prop :=
  ∀ s, s ∈ segs → s.liveBlocks = segLiveBlockCount liveBlocks s.segId

def gcCanReclaim (seg : SegmentMeta) (minPinnedEpoch : Nat) : Bool :=
  seg.liveBlocks == 0 && seg.epoch < minPinnedEpoch

def gcErase (segs : List SegmentMeta) (snaps : List Snapshot)
    (currentEpoch targetSegId : Nat) : List SegmentMeta :=
  let minPinned := computeMinPinnedEpoch snaps currentEpoch
  segs.map (fun s =>
    if s.segId == targetSegId && gcCanReclaim s minPinned then
      { s with liveBlocks := 0, eraseCount := s.eraseCount + 1, epoch := currentEpoch }
    else s)

def gcSelectVictim : List SegmentMeta → Nat → Option SegmentMeta
  | [], _ => none
  | s :: rest, minPinnedEpoch =>
    let tailVictim := gcSelectVictim rest minPinnedEpoch
    if gcCanReclaim s minPinnedEpoch then
      match tailVictim with
      | none => some s
      | some v => if s.eraseCount <= v.eraseCount then some s else some v
    else
      tailVictim

theorem gcCanReclaim_true_iff (seg : SegmentMeta) (minPinnedEpoch : Nat) :
    gcCanReclaim seg minPinnedEpoch = true ↔
      seg.liveBlocks = 0 ∧ seg.epoch < minPinnedEpoch := by
  unfold gcCanReclaim
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem gcCanReclaim_sound_live (seg : SegmentMeta) (minPinnedEpoch : Nat)
    (h : gcCanReclaim seg minPinnedEpoch = true) :
    seg.liveBlocks = 0 :=
  ((gcCanReclaim_true_iff seg minPinnedEpoch).mp h).1

theorem gcCanReclaim_sound_epoch (seg : SegmentMeta) (minPinnedEpoch : Nat)
    (h : gcCanReclaim seg minPinnedEpoch = true) :
    seg.epoch < minPinnedEpoch :=
  ((gcCanReclaim_true_iff seg minPinnedEpoch).mp h).2

theorem gcCanReclaim_rejects_live (seg : SegmentMeta) (minPinnedEpoch : Nat)
    (h : seg.liveBlocks > 0) :
    gcCanReclaim seg minPinnedEpoch = false := by
  unfold gcCanReclaim
  have hne : (seg.liveBlocks == 0) = false := beq_false_of_ne (Nat.ne_of_gt h)
  rw [hne]
  simp

theorem gcCanReclaim_rejects_pinned (seg : SegmentMeta) (minPinnedEpoch : Nat)
    (h : seg.epoch ≥ minPinnedEpoch) :
    gcCanReclaim seg minPinnedEpoch = false := by
  unfold gcCanReclaim
  have hlt : ¬ (seg.epoch < minPinnedEpoch) := Nat.not_lt_of_ge h
  simp [hlt]

theorem gcCanReclaim_monotone_epoch (seg : SegmentMeta) (e1 e2 : Nat)
    (hle : e1 ≤ e2) (h : gcCanReclaim seg e1 = true) :
    gcCanReclaim seg e2 = true := by
  have ⟨hlive, hlt⟩ := (gcCanReclaim_true_iff seg e1).mp h
  exact (gcCanReclaim_true_iff seg e2).mpr ⟨hlive, Nat.lt_of_lt_of_le hlt hle⟩

theorem gcErase_preserves_live_segments (segs : List SegmentMeta) (snaps : List Snapshot)
    (currentEpoch targetSegId : Nat) (s : SegmentMeta)
    (hmem : s ∈ segs) (hlive : s.liveBlocks > 0) :
    s ∈ gcErase segs snaps currentEpoch targetSegId := by
  unfold gcErase
  rw [List.mem_map]
  refine ⟨s, hmem, ?_⟩
  rw [gcCanReclaim_rejects_live s (computeMinPinnedEpoch snaps currentEpoch) hlive]
  simp

theorem gcErase_preserves_pinned_segments (segs : List SegmentMeta) (snaps : List Snapshot)
    (currentEpoch targetSegId : Nat) (s : SegmentMeta) (snap : Snapshot)
    (hmem : s ∈ segs) (hsnap : snap ∈ snaps) (hpinned : s.epoch ≥ snap.pinnedEpoch) :
    s ∈ gcErase segs snaps currentEpoch targetSegId := by
  unfold gcErase
  rw [List.mem_map]
  refine ⟨s, hmem, ?_⟩
  have hmin := computeMinPinnedEpoch_le_snap snaps currentEpoch snap hsnap
  have hge : s.epoch ≥ computeMinPinnedEpoch snaps currentEpoch := Nat.le_trans hmin hpinned
  rw [gcCanReclaim_rejects_pinned s (computeMinPinnedEpoch snaps currentEpoch) hge]
  simp

theorem gcErase_preserves_consistency (segs : List SegmentMeta) (liveBlocks : List (Nat × Nat))
    (snaps : List Snapshot) (currentEpoch targetSegId : Nat)
    (hcons : segMetaConsistent segs liveBlocks) :
    segMetaConsistent (gcErase segs snaps currentEpoch targetSegId) liveBlocks := by
  intro s' hs'
  unfold gcErase at hs'
  rw [List.mem_map] at hs'
  rcases hs' with ⟨s, hmem, heq⟩
  by_cases hcond : s.segId == targetSegId && gcCanReclaim s (computeMinPinnedEpoch snaps currentEpoch)
  · simp [hcond] at heq
    subst heq
    simp only [Bool.and_eq_true] at hcond
    have hlive0 := gcCanReclaim_sound_live s _ hcond.2
    have horig := hcons s hmem
    rw [hlive0] at horig
    exact horig
  · simp [hcond] at heq
    subst heq
    exact hcons s hmem

theorem gcSelectVictim_valid (segs : List SegmentMeta) (minPinnedEpoch : Nat) (v : SegmentMeta)
    (h : gcSelectVictim segs minPinnedEpoch = some v) :
    gcCanReclaim v minPinnedEpoch = true := by
  induction segs generalizing v with
  | nil => simp [gcSelectVictim] at h
  | cons s rest ih =>
    unfold gcSelectVictim at h
    by_cases hs : gcCanReclaim s minPinnedEpoch = true
    · simp [hs] at h
      cases ht : gcSelectVictim rest minPinnedEpoch with
      | none =>
        simp [ht] at h; rw [← h]; exact hs
      | some w =>
        simp [ht] at h
        by_cases he : s.eraseCount ≤ w.eraseCount
        · simp [he] at h; rw [← h]; exact hs
        · simp [he] at h; rw [← h]; exact ih w ht
    · simp [hs] at h
      exact ih v h

theorem gcSelectVictim_mem (segs : List SegmentMeta) (minPinnedEpoch : Nat) (v : SegmentMeta)
    (h : gcSelectVictim segs minPinnedEpoch = some v) :
    v ∈ segs := by
  induction segs generalizing v with
  | nil => simp [gcSelectVictim] at h
  | cons s rest ih =>
    unfold gcSelectVictim at h
    by_cases hs : gcCanReclaim s minPinnedEpoch = true
    · simp [hs] at h
      cases ht : gcSelectVictim rest minPinnedEpoch with
      | none =>
        simp [ht] at h; rw [← h]; exact List.mem_cons_self
      | some w =>
        simp [ht] at h
        by_cases he : s.eraseCount ≤ w.eraseCount
        · simp [he] at h; rw [← h]; exact List.mem_cons_self
        · simp [he] at h; rw [← h]; exact List.mem_cons_of_mem s (ih w ht)
    · simp [hs] at h
      exact List.mem_cons_of_mem s (ih v h)

theorem gcSelectVictim_none_sound (segs : List SegmentMeta) (minPinnedEpoch : Nat)
    (h : gcSelectVictim segs minPinnedEpoch = none) :
    ∀ s, s ∈ segs → gcCanReclaim s minPinnedEpoch = false := by
  induction segs with
  | nil => intro s hs; cases hs
  | cons r rs ih =>
    intro s hs
    unfold gcSelectVictim at h
    by_cases hr : gcCanReclaim r minPinnedEpoch = true
    · simp [hr] at h
      cases hrt : gcSelectVictim rs minPinnedEpoch with
      | none => simp [hrt] at h
      | some w =>
        simp [hrt] at h
        by_cases hle : r.eraseCount ≤ w.eraseCount <;> simp [hle] at h
    · have hrf : gcCanReclaim r minPinnedEpoch = false := Bool.eq_false_iff.mpr hr
      simp [hrf] at h
      cases List.mem_cons.mp hs with
      | inl heq => subst heq; exact hrf
      | inr htail => exact ih h s htail

theorem gcSelectVictim_min_eraseCount (segs : List SegmentMeta) (minPinnedEpoch : Nat)
    (v : SegmentMeta) (h : gcSelectVictim segs minPinnedEpoch = some v) :
    ∀ s, s ∈ segs → gcCanReclaim s minPinnedEpoch = true → v.eraseCount ≤ s.eraseCount := by
  induction segs generalizing v with
  | nil => simp [gcSelectVictim] at h
  | cons hd rest ih =>
    unfold gcSelectVictim at h
    intro s hmem hrec
    by_cases hhd : gcCanReclaim hd minPinnedEpoch = true
    · simp [hhd] at h
      cases ht : gcSelectVictim rest minPinnedEpoch with
      | none =>
        simp [ht] at h; subst h
        cases List.mem_cons.mp hmem with
        | inl heq => subst heq; exact Nat.le_refl _
        | inr htail =>
          have hf := gcSelectVictim_none_sound rest minPinnedEpoch ht s htail
          rw [hf] at hrec
          exact Bool.noConfusion hrec
      | some w =>
        simp [ht] at h
        by_cases he : hd.eraseCount ≤ w.eraseCount
        · simp [he] at h; subst h
          cases List.mem_cons.mp hmem with
          | inl heq => subst heq; exact Nat.le_refl _
          | inr htail => exact Nat.le_trans he (ih w ht s htail hrec)
        · simp [he] at h; subst h
          cases List.mem_cons.mp hmem with
          | inl heq =>
            subst heq
            exact Nat.le_of_lt (Nat.lt_of_not_ge he)
          | inr htail => exact ih w ht s htail hrec
    · simp [hhd] at h
      cases List.mem_cons.mp hmem with
      | inl heq =>
        subst heq
        exact absurd hrec hhd
      | inr htail => exact ih v h s htail hrec

def witnessSegLive : SegmentMeta :=
  { segId := 1, liveBlocks := 1, eraseCount := 0, epoch := 1 }

def witnessSegPinned : SegmentMeta :=
  { segId := 2, liveBlocks := 0, eraseCount := 0, epoch := 10 }

def witnessSegWornDead : SegmentMeta :=
  { segId := 3, liveBlocks := 0, eraseCount := 50, epoch := 4 }

def witnessSegFreshDead : SegmentMeta :=
  { segId := 4, liveBlocks := 0, eraseCount := 12, epoch := 9 }

theorem witness_gc_rejects_live_segment :
    gcCanReclaim witnessSegLive 10 = false := rfl

theorem witness_gc_rejects_pinned_segment :
    gcCanReclaim witnessSegPinned 10 = false := rfl

theorem witness_gc_allows_unpinned_dead :
    gcCanReclaim witnessSegFreshDead 10 = true := rfl

theorem witness_gc_selects_lowest_erase :
    gcSelectVictim [witnessSegLive, witnessSegPinned, witnessSegWornDead, witnessSegFreshDead] 10 =
      some witnessSegFreshDead := rfl

theorem witness_gc_snapshot_protects_epoch_6 :
    let seg6 : SegmentMeta := { segId := 9, liveBlocks := 0, eraseCount := 1, epoch := 6 }
    let snaps : List Snapshot := [{ snapId := 1, pinnedEpoch := 6 }, { snapId := 2, pinnedEpoch := 12 }]
    gcErase [seg6] snaps 20 9 = [seg6] := rfl

structure VfsRights where
  canRead : Bool
  canWrite : Bool
  canAppend : Bool
  canExec : Bool
  canRename : Bool
  canUnlink : Bool
  canDelegate : Bool
  canRevoke : Bool
  deriving DecidableEq, Repr

def rightsWxSafe (r : VfsRights) : Bool :=
  !(r.canWrite && r.canExec)

def rightsSubset (child parent : VfsRights) : Bool :=
  (!child.canRead || parent.canRead) &&
  (!child.canWrite || parent.canWrite) &&
  (!child.canAppend || parent.canAppend) &&
  (!child.canExec || parent.canExec) &&
  (!child.canRename || parent.canRename) &&
  (!child.canUnlink || parent.canUnlink) &&
  (!child.canDelegate || parent.canDelegate) &&
  (!child.canRevoke || parent.canRevoke)

structure FileCap where
  capId : Nat
  inodeId : Nat
  rights : VfsRights
  deriving DecidableEq, Repr

def attenuateCap (parent : FileCap) (req : VfsRights) : Option FileCap :=
  if rightsSubset req parent.rights && rightsWxSafe req then
    some { capId := parent.capId, inodeId := parent.inodeId, rights := req }
  else
    none

def delegateCap (parent : FileCap) (newCapId : Nat) (req : VfsRights) : Option FileCap :=
  if parent.rights.canDelegate then
    match attenuateCap parent req with
    | some c => some { c with capId := newCapId }
    | none => none
  else
    none

def capActive (revoked : List Nat) (cap : FileCap) : Bool :=
  !(revoked.contains cap.capId)

def capAuthorize (revoked : List Nat) (cap : FileCap) (targetInode : Nat)
    (check : VfsRights → Bool) : Bool :=
  capActive revoked cap && cap.inodeId == targetInode && check cap.rights

def capRenameDir (revoked : List Nat) (cap : FileCap) (dirInode : Nat)
    (dir : List (Nat × Nat)) (src dst : Nat) : Option (List (Nat × Nat)) :=
  if capAuthorize revoked cap dirInode (fun r => r.canRename) then
    renameEntryChecked dir src dst
  else
    none

def capUnlinkEntry (revoked : List Nat) (cap : FileCap) (dirInode : Nat)
    (dir : List (Nat × Nat)) (name : Nat) : Option (List (Nat × Nat)) :=
  if capAuthorize revoked cap dirInode (fun r => r.canUnlink) then
    some (dirRemove dir name)
  else
    none

def capRevoke (revoked : List Nat) (cap : FileCap) (targetCapId : Nat) : Option (List Nat) :=
  if capActive revoked cap && cap.rights.canRevoke then
    some (targetCapId :: revoked)
  else
    none

theorem rightsSubset_refl (r : VfsRights) : rightsSubset r r = true := by
  have hb : ∀ x : Bool, (!x || x) = true := by intro x; cases x <;> rfl
  unfold rightsSubset
  simp [hb]

theorem rightsSubset_trans (a b c : VfsRights)
    (hab : rightsSubset a b = true) (hbc : rightsSubset b c = true) :
    rightsSubset a c = true := by
  unfold rightsSubset at hab hbc ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hab hbc ⊢
  rcases hab with ⟨⟨⟨⟨⟨⟨⟨ab1, ab2⟩, ab3⟩, ab4⟩, ab5⟩, ab6⟩, ab7⟩, ab8⟩
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨bc1, bc2⟩, bc3⟩, bc4⟩, bc5⟩, bc6⟩, bc7⟩, bc8⟩
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ab1 with | inl h => exact Or.inl h | inr h => cases bc1 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2
  · cases ab2 with | inl h => exact Or.inl h | inr h => cases bc2 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2
  · cases ab3 with | inl h => exact Or.inl h | inr h => cases bc3 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2
  · cases ab4 with | inl h => exact Or.inl h | inr h => cases bc4 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2
  · cases ab5 with | inl h => exact Or.inl h | inr h => cases bc5 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2
  · cases ab6 with | inl h => exact Or.inl h | inr h => cases bc6 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2
  · cases ab7 with | inl h => exact Or.inl h | inr h => cases bc7 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2
  · cases ab8 with | inl h => exact Or.inl h | inr h => cases bc8 with | inl h2 => rw [h] at h2; exact Bool.noConfusion h2 | inr h2 => exact Or.inr h2

theorem attenuateCap_rejects_escalation (parent : FileCap) (req : VfsRights)
    (h : rightsSubset req parent.rights = false) :
    attenuateCap parent req = none := by
  unfold attenuateCap
  simp [h]

theorem attenuateCap_rejects_wx (parent : FileCap) (req : VfsRights)
    (hw : req.canWrite = true) (hx : req.canExec = true) :
    attenuateCap parent req = none := by
  unfold attenuateCap rightsWxSafe
  simp [hw, hx]

theorem attenuateCap_output_wx_safe (parent child : FileCap) (req : VfsRights)
    (h : attenuateCap parent req = some child) :
    rightsWxSafe child.rights = true := by
  unfold attenuateCap at h
  by_cases hcond : rightsSubset req parent.rights && rightsWxSafe req
  · simp [hcond] at h
    rw [← h]
    exact (Bool.and_eq_true _ _ |>.mp hcond).2
  · simp [hcond] at h

theorem attenuateCap_accepts_subset (parent child : FileCap) (req : VfsRights)
    (h : attenuateCap parent req = some child) :
    rightsSubset child.rights parent.rights = true := by
  unfold attenuateCap at h
  by_cases hcond : rightsSubset req parent.rights && rightsWxSafe req
  · simp [hcond] at h
    rw [← h]
    exact (Bool.and_eq_true _ _ |>.mp hcond).1
  · simp [hcond] at h

theorem attenuateCap_preserves_inode (parent child : FileCap) (req : VfsRights)
    (h : attenuateCap parent req = some child) :
    child.inodeId = parent.inodeId := by
  unfold attenuateCap at h
  by_cases hcond : rightsSubset req parent.rights && rightsWxSafe req
  · simp [hcond] at h
    rw [← h]
  · simp [hcond] at h

theorem attenuateCap_trans (parent mid child : FileCap) (r1 r2 : VfsRights)
    (h1 : attenuateCap parent r1 = some mid)
    (h2 : attenuateCap mid r2 = some child) :
    rightsSubset child.rights parent.rights = true ∧
    child.inodeId = parent.inodeId ∧
    rightsWxSafe child.rights = true := by
  refine ⟨rightsSubset_trans child.rights mid.rights parent.rights
    (attenuateCap_accepts_subset mid child r2 h2)
    (attenuateCap_accepts_subset parent mid r1 h1),
    (attenuateCap_preserves_inode mid child r2 h2).trans
      (attenuateCap_preserves_inode parent mid r1 h1),
    attenuateCap_output_wx_safe mid child r2 h2⟩

theorem delegateCap_rejects_without_right (parent : FileCap) (newCapId : Nat) (req : VfsRights)
    (h : parent.rights.canDelegate = false) :
    delegateCap parent newCapId req = none := by
  unfold delegateCap
  simp [h]

theorem capAuthorize_rejects_revoked (revoked : List Nat) (cap : FileCap)
    (targetInode : Nat) (check : VfsRights → Bool) (h : cap.capId ∈ revoked) :
    capAuthorize revoked cap targetInode check = false := by
  unfold capAuthorize capActive
  simp [h]

theorem capRenameDir_rejected_without_right (revoked : List Nat) (cap : FileCap)
    (dirInode : Nat) (dir : List (Nat × Nat)) (src dst : Nat)
    (h : cap.rights.canRename = false) :
    capRenameDir revoked cap dirInode dir src dst = none := by
  unfold capRenameDir capAuthorize
  simp [h]

theorem capUnlinkEntry_rejected_without_right (revoked : List Nat) (cap : FileCap)
    (dirInode : Nat) (dir : List (Nat × Nat)) (name : Nat)
    (h : cap.rights.canUnlink = false) :
    capUnlinkEntry revoked cap dirInode dir name = none := by
  unfold capUnlinkEntry capAuthorize
  simp [h]

theorem capRevoke_rejected_without_right (revoked : List Nat) (cap : FileCap)
    (targetCapId : Nat) (h : cap.rights.canRevoke = false) :
    capRevoke revoked cap targetCapId = none := by
  unfold capRevoke
  simp [h]

def witnessRightsRO : VfsRights :=
  { canRead := true, canWrite := false, canAppend := false, canExec := false
    canRename := false, canUnlink := false, canDelegate := false, canRevoke := false }

def witnessRightsRW : VfsRights :=
  { canRead := true, canWrite := true, canAppend := false, canExec := false
    canRename := false, canUnlink := false, canDelegate := false, canRevoke := false }

def witnessRightsWX : VfsRights :=
  { canRead := true, canWrite := true, canAppend := false, canExec := true
    canRename := false, canUnlink := false, canDelegate := false, canRevoke := false }

def witnessCapRO : FileCap := { capId := 1, inodeId := 7, rights := witnessRightsRO }
def witnessCapRW : FileCap := { capId := 1, inodeId := 7, rights := witnessRightsRW }
def witnessCapWX : FileCap := { capId := 1, inodeId := 7, rights := witnessRightsWX }

theorem witness_cap_escalation_rejected :
    attenuateCap witnessCapRO witnessRightsRW = none := rfl

theorem witness_cap_wx_rejected :
    attenuateCap witnessCapWX witnessRightsWX = none := rfl

theorem witness_cap_attenuation_ok :
    attenuateCap witnessCapRW witnessRightsRO = some witnessCapRO := rfl

def prepareWriteOffset (inodeSize callerOff : Nat) (oAppend : Bool) : Nat :=
  if oAppend then inodeSize else callerOff

def applyAppend (buf data : List Nat) (oAppend : Bool) (callerOff : Nat) : Option (List Nat) :=
  if oAppend then some (buf ++ data)
  else if callerOff == buf.length then some (buf ++ data)
  else none

def applyConcurrentAppends (buf d1 d2 : List Nat) : List Nat :=
  buf ++ d1 ++ d2

def checkedAppendRangeU64 (inodeSize len : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if len.toNat <= (BitVec.allOnes 64 - inodeSize).toNat then
    some (inodeSize, inodeSize + len)
  else
    none

theorem prepareWriteOffset_append_ignores_caller (inodeSize callerOff : Nat) :
    prepareWriteOffset inodeSize callerOff true = inodeSize := rfl

theorem applyAppend_preserves_existing_bytes (buf data : List Nat) (callerOff i : Nat)
    (hi : i < buf.length) :
    match applyAppend buf data true callerOff with
    | some out => out[i]? = buf[i]?
    | none => False := by
  simp only [applyAppend, ↓reduceIte]
  exact List.getElem?_append_left hi

theorem applyConcurrentAppends_preserves_existing_bytes (buf d1 d2 : List Nat) (i : Nat)
    (hi : i < buf.length) :
    (applyConcurrentAppends buf d1 d2)[i]? = buf[i]? := by
  unfold applyConcurrentAppends
  rw [List.append_assoc]
  exact List.getElem?_append_left hi

theorem checkedAppendRangeU64_no_wrap (inodeSize len off newSize : BitVec 64)
    (h : checkedAppendRangeU64 inodeSize len = some (off, newSize)) :
    off = inodeSize ∧
    newSize = inodeSize + len ∧
    inodeSize.toNat + len.toNat < 2 ^ 64 ∧
    newSize.toNat = inodeSize.toNat + len.toNat := by
  unfold checkedAppendRangeU64 at h
  by_cases hle : len.toNat ≤ (BitVec.allOnes 64 - inodeSize).toNat
  · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨ho, hn⟩
    subst ho
    subst hn
    have hmax : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    have hsub : (BitVec.allOnes 64 - inodeSize).toNat = (2 ^ 64 - 1) - inodeSize.toNat := by
      rw [BitVec.toNat_sub, hmax]
      have hlt : inodeSize.toNat < 2 ^ 64 := inodeSize.isLt
      omega
    have hltSum : inodeSize.toNat + len.toNat < 2 ^ 64 := by
      rw [hsub] at hle
      have hlt : inodeSize.toNat < 2 ^ 64 := inodeSize.isLt
      omega
    have hadd : (inodeSize + len).toNat = inodeSize.toNat + len.toNat := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt hltSum
    exact ⟨rfl, rfl, hltSum, hadd⟩
  · simp only [hle, ↓reduceIte, reduceCtorEq] at h

theorem witness_append_u64_overflow_rejected :
    checkedAppendRangeU64 0xFFFFFFFFFFFFFFF0#64 32#64 = none := rfl

theorem witness_append_ignores_caller_offset :
    applyAppend [1, 2, 3] [4, 5] true 0 = some [1, 2, 3, 4, 5] := rfl

def validateRange (size off len : Nat) : Bool :=
  off <= size && len <= size - off

theorem validateRange_true_iff (size off len : Nat) :
    validateRange size off len = true ↔ off + len ≤ size := by
  unfold validateRange
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem validateRange_sound (size off len : Nat)
    (h : validateRange size off len = true) :
    off + len ≤ size :=
  (validateRange_true_iff size off len).mp h

theorem validateRange_complete (size off len : Nat)
    (h : off + len ≤ size) :
    validateRange size off len = true :=
  (validateRange_true_iff size off len).mpr h

theorem validateRange_index_in_bounds (size off len k : Nat)
    (h : validateRange size off len = true) (hk : k < len) :
    off + k < size := by
  have hb := validateRange_sound size off len h
  omega

def validateRangeU64 (size off len : BitVec 64) : Bool :=
  off.toNat <= size.toNat && len.toNat <= (size - off).toNat

theorem validateRangeU64_true_iff (size off len : BitVec 64) :
    validateRangeU64 size off len = true ↔ off.toNat + len.toNat ≤ size.toNat := by
  unfold validateRangeU64
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hoff, hlen⟩
    have hsub : (size - off).toNat = size.toNat - off.toNat := by
      rw [BitVec.toNat_sub]
      have hlt : size.toNat < 2 ^ 64 := size.isLt
      omega
    rw [hsub] at hlen
    omega
  · intro hsum
    have hoff : off.toNat ≤ size.toNat := by omega
    have hsub : (size - off).toNat = size.toNat - off.toNat := by
      rw [BitVec.toNat_sub]
      have hlt : size.toNat < 2 ^ 64 := size.isLt
      omega
    exact ⟨hoff, by rw [hsub]; omega⟩

theorem validateRangeU64_sound_no_wrap (size off len : BitVec 64)
    (h : validateRangeU64 size off len = true) :
    off.toNat + len.toNat ≤ size.toNat :=
  (validateRangeU64_true_iff size off len).mp h

theorem validateRangeU64_complete (size off len : BitVec 64)
    (h : off.toNat + len.toNat ≤ size.toNat) :
    validateRangeU64 size off len = true :=
  (validateRangeU64_true_iff size off len).mpr h

theorem validateRangeU64_no_overflow (size off len : BitVec 64)
    (h : validateRangeU64 size off len = true) :
    off.toNat + len.toNat < 2 ^ 64 := by
  have hb := validateRangeU64_sound_no_wrap size off len h
  exact Nat.lt_of_le_of_lt hb size.isLt

theorem validateRangeU64_exact_add (size off len : BitVec 64)
    (h : validateRangeU64 size off len = true) :
    (off + len).toNat = off.toNat + len.toNat := by
  have hlt := validateRangeU64_no_overflow size off len h
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hlt

def validateBlockOffsetU64 (totalBytes blockIdx blockSize : BitVec 64) : Bool :=
  blockSize.toNat > 0 && blockIdx.toNat < totalBytes.toNat / blockSize.toNat

theorem validateBlockOffsetU64_true_iff (totalBytes blockIdx blockSize : BitVec 64) :
    validateBlockOffsetU64 totalBytes blockIdx blockSize = true ↔
      blockSize.toNat > 0 ∧ blockIdx.toNat * blockSize.toNat + blockSize.toNat ≤ totalBytes.toNat := by
  unfold validateBlockOffsetU64
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hpos, hlt⟩
    refine ⟨hpos, ?_⟩
    have hmul : (blockIdx.toNat + 1) * blockSize.toNat ≤ totalBytes.toNat :=
      Nat.le_trans (Nat.mul_le_mul_right blockSize.toNat hlt) (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact hmul
  · intro ⟨hpos, hle⟩
    refine ⟨hpos, ?_⟩
    have hmul : (blockIdx.toNat + 1) * blockSize.toNat ≤ totalBytes.toNat := by
      rw [Nat.add_mul, Nat.one_mul]
      exact hle
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hpos).mpr hmul)

theorem validateBlockOffsetU64_no_mul_overflow (totalBytes blockIdx blockSize : BitVec 64)
    (h : validateBlockOffsetU64 totalBytes blockIdx blockSize = true) :
    blockIdx.toNat * blockSize.toNat + blockSize.toNat < 2 ^ 64 := by
  have ⟨_, hle⟩ := (validateBlockOffsetU64_true_iff totalBytes blockIdx blockSize).mp h
  exact Nat.lt_of_le_of_lt hle totalBytes.isLt

theorem witness_range_u64_wraparound_attack :
    let size : BitVec 64 := 100#64
    let off : BitVec 64 := 0xFFFFFFFFFFFFFFF0#64
    let len : BitVec 64 := 32#64
    (off + len).toNat ≤ size.toNat ∧ validateRangeU64 size off len = false :=
  ⟨by decide, rfl⟩

theorem witness_range_u64_tail_wrap_attack :
    let size : BitVec 64 := 100#64
    let off : BitVec 64 := 50#64
    let len : BitVec 64 := 0xFFFFFFFFFFFFFFE0#64
    (off + len).toNat ≤ size.toNat ∧ validateRangeU64 size off len = false :=
  ⟨by decide, rfl⟩

theorem witness_block_offset_mul_overflow_rejected :
    validateBlockOffsetU64 4096#64 0x4000000000000000#64 4#64 = false := rfl

inductive PathSeg where
  | normal (name : Nat)
  | parentDotDot
  | rootSlash
  | curDot
  deriving DecidableEq, Repr

def resolveRelStep (stack : List Nat) : PathSeg → Option (List Nat)
  | .normal name => some (name :: stack)
  | .parentDotDot =>
    match stack with
    | [] => none
    | _ :: rest => some rest
  | .rootSlash => none
  | .curDot => some stack

def resolveRelGo (stack : List Nat) : List PathSeg → Option (List Nat)
  | [] => some stack.reverse
  | seg :: rest =>
    match resolveRelStep stack seg with
    | none => none
    | some next => resolveRelGo next rest

def resolveRelPath (tokens : List PathSeg) : Option (List Nat) :=
  resolveRelGo [] tokens

inductive FsNodeKind where
  | dir
  | file
  | symlink (target : List PathSeg)
  deriving DecidableEq, Repr

def lookupFsNode (tree : List (List Nat × FsNodeKind)) (path : List Nat) : Option FsNodeKind :=
  match tree with
  | [] => none
  | (p, k) :: rest => if p == path then some k else lookupFsNode rest path

def resolveRelGoChecked (tree : List (List Nat × FsNodeKind)) (fuel : Nat)
    (stack : List Nat) (tokens : List PathSeg) : Option (List Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match tokens with
    | [] => some stack.reverse
    | .rootSlash :: _ => none
    | .curDot :: rest => resolveRelGoChecked tree fuel' stack rest
    | .parentDotDot :: rest =>
      match stack with
      | [] => none
      | _ :: parent => resolveRelGoChecked tree fuel' parent rest
    | .normal name :: rest =>
      let nextStack := name :: stack
      match lookupFsNode tree nextStack.reverse with
      | some .dir => resolveRelGoChecked tree fuel' nextStack rest
      | some (.symlink target) =>
        match resolveRelGoChecked tree fuel' stack target with
        | none => none
        | some symPath => resolveRelGoChecked tree fuel' symPath.reverse rest
      | some .file =>
        match rest with
        | [] => some nextStack.reverse
        | _ => none
      | none => none

def resolveRelPathChecked (tree : List (List Nat × FsNodeKind)) (maxSteps : Nat)
    (tokens : List PathSeg) : Option (List Nat) :=
  resolveRelGoChecked tree maxSteps [] tokens

theorem resolveRelGo_rejects_rootSlash (stack : List Nat) (rest : List PathSeg) :
    resolveRelGo stack (.rootSlash :: rest) = none := rfl

theorem resolveRelGo_rejects_escape_at_empty (rest : List PathSeg) :
    resolveRelGo [] (.parentDotDot :: rest) = none := rfl

theorem resolveRelGo_append (stack : List Nat) (p q : List PathSeg) :
    resolveRelGo stack (p ++ q) =
      match resolveRelGo stack p with
      | none => none
      | some mid => resolveRelGo mid.reverse q := by
  induction p generalizing stack with
  | nil =>
    simp [resolveRelGo]
  | cons seg rest ih =>
    simp only [List.cons_append, resolveRelGo]
    cases hstep : resolveRelStep stack seg with
    | none => rfl
    | some next => exact ih next

theorem resolveRelGo_rejects_bad_prefix (stack : List Nat) (p q : List PathSeg)
    (h : resolveRelGo stack p = none) :
    resolveRelGo stack (p ++ q) = none := by
  rw [resolveRelGo_append, h]

theorem resolveRelGo_rootSlash_mem (stack : List Nat) (tokens : List PathSeg)
    (h : PathSeg.rootSlash ∈ tokens) :
    resolveRelGo stack tokens = none := by
  induction tokens generalizing stack with
  | nil => cases h
  | cons seg rest ih =>
    cases List.mem_cons.mp h with
    | inl heq => subst heq; rfl
    | inr htail =>
      unfold resolveRelGo
      cases hstep : resolveRelStep stack seg with
      | none => rfl
      | some next => exact ih next htail

theorem resolveRelPath_rootSlash_mem (tokens : List PathSeg)
    (h : PathSeg.rootSlash ∈ tokens) :
    resolveRelPath tokens = none :=
  resolveRelGo_rootSlash_mem [] tokens h

theorem resolveRelPath_empty : resolveRelPath [] = some [] := rfl

theorem resolveRelGo_curDot_id (stack : List Nat) (rest : List PathSeg) :
    resolveRelGo stack (.curDot :: rest) = resolveRelGo stack rest := rfl

theorem resolveRelGo_normal_parentDotDot (stack : List Nat) (name : Nat) (rest : List PathSeg) :
    resolveRelGo stack (.normal name :: .parentDotDot :: rest) = resolveRelGo stack rest := rfl

theorem resolveRelStep_length_bound (stack next : List Nat) (seg : PathSeg)
    (h : resolveRelStep stack seg = some next) :
    next.length ≤ stack.length + 1 := by
  cases seg with
  | normal name =>
    unfold resolveRelStep at h
    injection h with hn; rw [← hn]; exact Nat.le_refl _
  | parentDotDot =>
    unfold resolveRelStep at h
    cases stack with
    | nil => cases h
    | cons hd tl =>
      injection h with hn; rw [← hn]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  | rootSlash => cases h
  | curDot =>
    unfold resolveRelStep at h
    injection h with hn; rw [← hn]; exact Nat.le_succ _

theorem resolveRelGo_length_bound (stack out : List Nat) (tokens : List PathSeg)
    (h : resolveRelGo stack tokens = some out) :
    out.length ≤ stack.length + tokens.length := by
  induction tokens generalizing stack with
  | nil =>
    unfold resolveRelGo at h
    injection h with ho; rw [← ho, List.length_reverse]; exact Nat.le_refl _
  | cons seg rest ih =>
    unfold resolveRelGo at h
    cases hstep : resolveRelStep stack seg with
    | none => simp [hstep] at h
    | some next =>
      simp [hstep] at h
      have h1 := ih next h
      have h2 := resolveRelStep_length_bound stack next seg hstep
      simp only [List.length_cons]
      omega

theorem resolveRelPath_length_bound (tokens : List PathSeg) (out : List Nat)
    (h : resolveRelPath tokens = some out) :
    out.length ≤ tokens.length := by
  have hb := resolveRelGo_length_bound [] out tokens h
  simpa using hb

theorem witness_path_escape_rejected :
    resolveRelPath [.parentDotDot, .parentDotDot, .normal 1, .normal 2] = none := rfl

theorem witness_path_mid_escape_rejected :
    resolveRelPath [.normal 1, .parentDotDot, .parentDotDot, .normal 2] = none := rfl

theorem witness_path_absolute_rejected :
    resolveRelPath [.rootSlash, .normal 1] = none := rfl

theorem witness_path_mid_root_rejected :
    resolveRelPath [.normal 1, .rootSlash, .normal 2] = none := rfl

theorem witness_path_valid_nested :
    resolveRelPath [.normal 1, .normal 2, .parentDotDot, .normal 3] = some [1, 3] := rfl

theorem witness_path_curDot_valid :
    resolveRelPath [.curDot, .normal 1, .curDot, .normal 2, .parentDotDot, .normal 3] = some [1, 3] := rfl

theorem witness_checked_rejects_dotdot_through_file :
    let tree : List (List Nat × FsNodeKind) := [([1], .file)]
    resolveRelPathChecked tree 16 [.normal 1, .parentDotDot] = none := rfl

theorem witness_checked_rejects_symlink_escape :
    let tree : List (List Nat × FsNodeKind) := [([1], .symlink [.parentDotDot, .normal 9])]
    resolveRelPathChecked tree 16 [.normal 1] = none := rfl

theorem witness_checked_rejects_symlink_root_escape :
    let tree : List (List Nat × FsNodeKind) := [([1], .symlink [.rootSlash, .normal 9])]
    resolveRelPathChecked tree 16 [.normal 1] = none := rfl

theorem witness_checked_rejects_symlink_loop :
    let tree : List (List Nat × FsNodeKind) := [([1], .symlink [.normal 1])]
    resolveRelPathChecked tree 16 [.normal 1] = none := rfl

theorem witness_checked_allows_valid_dir_dotdot :
    let tree : List (List Nat × FsNodeKind) :=
      [([1], .dir), ([1, 2], .dir), ([1, 3], .file)]
    resolveRelPathChecked tree 16 [.normal 1, .normal 2, .parentDotDot, .normal 3] = some [1, 3] := rfl

def brfsVersion : BitVec 32 := 1#32
def brfsBlockBytes : Nat := 4096
def brfsSectorBytes : Nat := 512
def brfsSectorsPerBlock : Nat := 8
def brfsDataStartBlock : Nat := 258
def brfsInodeABlk0 : Nat := 2
def brfsInodeBBlk0 : Nat := 130
def brfsInodeTableBlocks : Nat := 128
def brfsInodeBytes : Nat := 256
def brfsInodesPerBlock : Nat := 16
def brfsMaxInodes : Nat := 2048
def inodeKindFree : Nat := 0
def inodeKindFile : Nat := 1
def inodeKindDir : Nat := 2
def inodeKindSymlink : Nat := 3
def maxSymlinkDepth : Nat := 8
def maxSymlinkTargetBytes : Nat := 256
def brfsMaxExtents : Nat := 12
def brfsDirBlocks : Nat := 4
def brfsDirBytes : Nat := 16384
def brfsMaxDirEntries : Nat := 128
def brfsDirMagic : BitVec 32 := 0x42524449#32
def brfsMaxBlocksU64 : Nat := (2 ^ 64 - 1) / brfsBlockBytes

theorem brfsBlockBytes_eq_sectors :
    brfsBlockBytes = brfsSectorsPerBlock * brfsSectorBytes := rfl

structure BrfsExtent where
  startBlock : BitVec 64
  blockCount : BitVec 64
  deriving DecidableEq, Repr

structure BrfsSectorRange where
  startSector : BitVec 64
  sectorCount : BitVec 64
  deriving DecidableEq, Repr

def validateExtentBoundsU64 (ext : BrfsExtent) (totalBlocks : BitVec 64) : Bool :=
  ext.blockCount.toNat > 0 &&
  totalBlocks.toNat ≤ brfsMaxBlocksU64 &&
  ext.startBlock.toNat < totalBlocks.toNat &&
  ext.blockCount.toNat ≤ totalBlocks.toNat - ext.startBlock.toNat

def blockToSectorU64 (blockIdx totalBlocks : BitVec 64) : Option (BitVec 64) :=
  if totalBlocks.toNat ≤ brfsMaxBlocksU64 && blockIdx.toNat < totalBlocks.toNat then
    some (BitVec.ofNat 64 (blockIdx.toNat * brfsSectorsPerBlock))
  else
    none

def extentToSectorRangeU64 (ext : BrfsExtent) (totalBlocks : BitVec 64) : Option BrfsSectorRange :=
  if validateExtentBoundsU64 ext totalBlocks then
    some
      { startSector := BitVec.ofNat 64 (ext.startBlock.toNat * brfsSectorsPerBlock)
        sectorCount := BitVec.ofNat 64 (ext.blockCount.toNat * brfsSectorsPerBlock) }
  else
    none

theorem validateExtentBoundsU64_true_iff (ext : BrfsExtent) (totalBlocks : BitVec 64) :
    validateExtentBoundsU64 ext totalBlocks = true ↔
      ext.blockCount.toNat > 0 ∧
      totalBlocks.toNat ≤ brfsMaxBlocksU64 ∧
      ext.startBlock.toNat + ext.blockCount.toNat ≤ totalBlocks.toNat := by
  unfold validateExtentBoundsU64
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem validateExtentBoundsU64_no_byte_overflow (ext : BrfsExtent) (totalBlocks : BitVec 64)
    (h : validateExtentBoundsU64 ext totalBlocks = true) :
    (ext.startBlock.toNat + ext.blockCount.toNat) * brfsBlockBytes < 2 ^ 64 := by
  have ⟨_, hmax, hsum⟩ := (validateExtentBoundsU64_true_iff ext totalBlocks).mp h
  have hle : totalBlocks.toNat * brfsBlockBytes ≤ brfsMaxBlocksU64 * brfsBlockBytes :=
    Nat.mul_le_mul_right brfsBlockBytes hmax
  have hdiv : brfsMaxBlocksU64 * brfsBlockBytes ≤ 2 ^ 64 - 1 :=
    Nat.div_mul_le_self (2 ^ 64 - 1) brfsBlockBytes
  have hsumMul : (ext.startBlock.toNat + ext.blockCount.toNat) * brfsBlockBytes ≤ totalBlocks.toNat * brfsBlockBytes :=
    Nat.mul_le_mul_right brfsBlockBytes hsum
  omega

theorem blockToSectorU64_no_overflow (blockIdx totalBlocks sec : BitVec 64)
    (h : blockToSectorU64 blockIdx totalBlocks = some sec) :
    blockIdx.toNat * brfsSectorsPerBlock < 2 ^ 64 ∧
    sec.toNat = blockIdx.toNat * brfsSectorsPerBlock ∧
    sec.toNat * brfsSectorBytes = blockIdx.toNat * brfsBlockBytes := by
  unfold blockToSectorU64 at h
  by_cases hcond : totalBlocks.toNat ≤ brfsMaxBlocksU64 && blockIdx.toNat < totalBlocks.toNat
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
    have ⟨hmax, hlt⟩ : totalBlocks.toNat ≤ brfsMaxBlocksU64 ∧ blockIdx.toNat < totalBlocks.toNat := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
    have hmulBlock : totalBlocks.toNat * brfsBlockBytes ≤ 2 ^ 64 - 1 :=
      Nat.le_trans (Nat.mul_le_mul_right brfsBlockBytes hmax) (Nat.div_mul_le_self (2 ^ 64 - 1) brfsBlockBytes)
    have hltSec : blockIdx.toNat * brfsSectorsPerBlock < 2 ^ 64 := by
      have hb : brfsSectorsPerBlock ≤ brfsBlockBytes := by decide
      have h1 : blockIdx.toNat * brfsSectorsPerBlock ≤ blockIdx.toNat * brfsBlockBytes :=
        Nat.mul_le_mul_left _ hb
      have h2 : blockIdx.toNat * brfsBlockBytes ≤ totalBlocks.toNat * brfsBlockBytes :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
      omega
    have hsec : sec.toNat = blockIdx.toNat * brfsSectorsPerBlock := by
      rw [← h, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hltSec
    have hbytes : sec.toNat * brfsSectorBytes = blockIdx.toNat * brfsBlockBytes := by
      rw [hsec, brfsBlockBytes_eq_sectors, Nat.mul_assoc]
    exact ⟨hltSec, hsec, hbytes⟩
  · simp [hcond] at h

theorem extentToSectorRangeU64_sound (ext : BrfsExtent) (totalBlocks : BitVec 64)
    (sr : BrfsSectorRange) (h : extentToSectorRangeU64 ext totalBlocks = some sr) :
    sr.startSector.toNat = ext.startBlock.toNat * brfsSectorsPerBlock ∧
    sr.sectorCount.toNat = ext.blockCount.toNat * brfsSectorsPerBlock ∧
    sr.startSector.toNat + sr.sectorCount.toNat ≤ totalBlocks.toNat * brfsSectorsPerBlock ∧
    sr.startSector.toNat + sr.sectorCount.toNat < 2 ^ 64 ∧
    sr.sectorCount.toNat * brfsSectorBytes = ext.blockCount.toNat * brfsBlockBytes := by
  unfold extentToSectorRangeU64 at h
  by_cases hv : validateExtentBoundsU64 ext totalBlocks = true
  · simp only [hv, ↓reduceIte, Option.some.injEq] at h
    have ⟨_, hmax, hsum⟩ := (validateExtentBoundsU64_true_iff ext totalBlocks).mp hv
    have hmulBlock : totalBlocks.toNat * brfsBlockBytes ≤ 2 ^ 64 - 1 :=
      Nat.le_trans (Nat.mul_le_mul_right brfsBlockBytes hmax) (Nat.div_mul_le_self (2 ^ 64 - 1) brfsBlockBytes)
    have hsumSec : ext.startBlock.toNat * brfsSectorsPerBlock + ext.blockCount.toNat * brfsSectorsPerBlock ≤
        totalBlocks.toNat * brfsSectorsPerBlock := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right brfsSectorsPerBlock hsum
    have hboundTot : totalBlocks.toNat * brfsSectorsPerBlock < 2 ^ 64 := by
      have hb : brfsSectorsPerBlock ≤ brfsBlockBytes := by decide
      have h1 : totalBlocks.toNat * brfsSectorsPerBlock ≤ totalBlocks.toNat * brfsBlockBytes :=
        Nat.mul_le_mul_left _ hb
      omega
    have hltStart : ext.startBlock.toNat * brfsSectorsPerBlock < 2 ^ 64 := by omega
    have hltCount : ext.blockCount.toNat * brfsSectorsPerBlock < 2 ^ 64 := by omega
    have hss : sr.startSector.toNat = ext.startBlock.toNat * brfsSectorsPerBlock := by
      rw [← h]; dsimp only; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hltStart
    have hsc : sr.sectorCount.toNat = ext.blockCount.toNat * brfsSectorsPerBlock := by
      rw [← h]; dsimp only; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hltCount
    have hbytes : sr.sectorCount.toNat * brfsSectorBytes = ext.blockCount.toNat * brfsBlockBytes := by
      rw [hsc, brfsBlockBytes_eq_sectors, Nat.mul_assoc]
    exact ⟨hss, hsc, by omega, by omega, hbytes⟩
  · simp [hv] at h

theorem extentToSectorRangeU64_rejects_zero (startBlock totalBlocks : BitVec 64) :
    extentToSectorRangeU64 { startBlock := startBlock, blockCount := 0#64 } totalBlocks = none := by
  unfold extentToSectorRangeU64 validateExtentBoundsU64
  simp

theorem extentToSectorRangeU64_rejects_oob (ext : BrfsExtent) (totalBlocks : BitVec 64)
    (h : ext.startBlock.toNat + ext.blockCount.toNat > totalBlocks.toNat) :
    extentToSectorRangeU64 ext totalBlocks = none := by
  unfold extentToSectorRangeU64
  have hf : validateExtentBoundsU64 ext totalBlocks = false := by
    by_cases hv : validateExtentBoundsU64 ext totalBlocks = true
    · have ⟨_, _, hsum⟩ := (validateExtentBoundsU64_true_iff ext totalBlocks).mp hv
      omega
    · exact Bool.eq_false_iff.mpr hv
  simp [hf]

theorem blockToSectorU64_rejects_total_overflow (blockIdx totalBlocks : BitVec 64)
    (h : totalBlocks.toNat > brfsMaxBlocksU64) :
    blockToSectorU64 blockIdx totalBlocks = none := by
  unfold blockToSectorU64
  have hle : ¬ (totalBlocks.toNat ≤ brfsMaxBlocksU64) := Nat.not_le_of_gt h
  simp [hle]

def computeSbTrailer (magic : BitVec 32) (commitSeq rootInode : BitVec 64) (checksum : BitVec 32) : BitVec 32 :=
  (computeSbChecksum magic commitSeq rootInode ^^^ checksum) + 0xA5A5A5A5#32

structure DiskSuperblockBlock where
  magic : BitVec 32
  version : BitVec 32
  commitSeq : BitVec 64
  rootInode : BitVec 64
  sbChecksum : BitVec 32
  barrierWord : BitVec 32
  totalBlocks : BitVec 64
  inodeTableStart : BitVec 64
  inodeTableBlocks : BitVec 64
  dataStartBlock : BitVec 64
  nextFreeBlock : BitVec 64
  inodeTableCrc : BitVec 32
  extHeaderCrc : BitVec 32
  commitTrailer : BitVec 32
  blockCrc : BitVec 32
  actualExtCrc : BitVec 32
  actualBlockCrc : BitVec 32
  blockByteLen : Nat
  deriving DecidableEq, Repr

def diskSbBoundsOk (d : DiskSuperblockBlock) : Bool :=
  d.version == brfsVersion &&
  d.totalBlocks.toNat ≥ brfsDataStartBlock &&
  d.totalBlocks.toNat ≤ brfsMaxBlocksU64 &&
  (d.inodeTableStart.toNat == brfsInodeABlk0 || d.inodeTableStart.toNat == brfsInodeBBlk0) &&
  d.inodeTableBlocks.toNat == brfsInodeTableBlocks &&
  d.dataStartBlock.toNat == brfsDataStartBlock &&
  d.nextFreeBlock.toNat ≥ brfsDataStartBlock &&
  d.nextFreeBlock.toNat ≤ d.totalBlocks.toNat &&
  d.rootInode.toNat ≥ 1 &&
  d.rootInode.toNat ≤ brfsMaxInodes

def diskSbValid (d : DiskSuperblockBlock) : Bool :=
  d.blockByteLen == brfsBlockBytes &&
  d.magic == brfsMagic &&
  d.barrierWord == 1#32 &&
  d.sbChecksum == computeSbChecksum d.magic d.commitSeq d.rootInode &&
  d.commitTrailer == computeSbTrailer d.magic d.commitSeq d.rootInode d.sbChecksum &&
  d.extHeaderCrc == d.actualExtCrc &&
  d.blockCrc == d.actualBlockCrc &&
  diskSbBoundsOk d

def selectDiskSuperblock (slotA slotB : DiskSuperblockBlock) : Option (Nat × DiskSuperblockBlock) :=
  match diskSbValid slotA, diskSbValid slotB with
  | false, false => none
  | true, false => some (0, slotA)
  | false, true => some (1, slotB)
  | true, true =>
    if slotA.commitSeq.toNat > slotB.commitSeq.toNat then some (0, slotA)
    else if slotB.commitSeq.toNat > slotA.commitSeq.toNat then some (1, slotB)
    else if slotA.rootInode != slotB.rootInode then none
    else if slotA == slotB then some (0, slotA)
    else none

theorem diskSbValid_rejects_bad_len (d : DiskSuperblockBlock) (h : d.blockByteLen ≠ brfsBlockBytes) :
    diskSbValid d = false := by
  unfold diskSbValid
  have hb : (d.blockByteLen == brfsBlockBytes) = false := beq_false_of_ne h
  simp [hb]

theorem diskSbValid_rejects_bad_magic (d : DiskSuperblockBlock) (h : d.magic ≠ brfsMagic) :
    diskSbValid d = false := by
  unfold diskSbValid
  have hb : (d.magic == brfsMagic) = false := beq_false_of_ne h
  simp [hb]

theorem diskSbValid_rejects_bad_version (d : DiskSuperblockBlock) (h : d.version ≠ brfsVersion) :
    diskSbValid d = false := by
  unfold diskSbValid diskSbBoundsOk
  have hb : (d.version == brfsVersion) = false := beq_false_of_ne h
  simp [hb]

theorem diskSbValid_rejects_uncommitted_barrier (d : DiskSuperblockBlock) (h : d.barrierWord ≠ 1#32) :
    diskSbValid d = false := by
  unfold diskSbValid
  have hb : (d.barrierWord == 1#32) = false := beq_false_of_ne h
  simp [hb]

theorem diskSbValid_rejects_bad_ext_crc (d : DiskSuperblockBlock) (h : d.extHeaderCrc ≠ d.actualExtCrc) :
    diskSbValid d = false := by
  unfold diskSbValid
  have hb : (d.extHeaderCrc == d.actualExtCrc) = false := beq_false_of_ne h
  simp [hb]

theorem diskSbValid_rejects_bad_block_crc (d : DiskSuperblockBlock) (h : d.blockCrc ≠ d.actualBlockCrc) :
    diskSbValid d = false := by
  unfold diskSbValid
  have hb : (d.blockCrc == d.actualBlockCrc) = false := beq_false_of_ne h
  simp [hb]

theorem diskSbValid_rejects_bad_trailer (d : DiskSuperblockBlock)
    (h : d.commitTrailer ≠ computeSbTrailer d.magic d.commitSeq d.rootInode d.sbChecksum) :
    diskSbValid d = false := by
  unfold diskSbValid
  have hb : (d.commitTrailer == computeSbTrailer d.magic d.commitSeq d.rootInode d.sbChecksum) = false :=
    beq_false_of_ne h
  simp [hb]

theorem diskSbValid_rejects_oob_next_free (d : DiskSuperblockBlock)
    (h : d.nextFreeBlock.toNat > d.totalBlocks.toNat) :
    diskSbValid d = false := by
  unfold diskSbValid diskSbBoundsOk
  have hle : ¬ (d.nextFreeBlock.toNat ≤ d.totalBlocks.toNat) := Nat.not_le_of_gt h
  simp [hle]

theorem selectDiskSuperblock_always_valid (slotA slotB chosen : DiskSuperblockBlock) (slot : Nat)
    (h : selectDiskSuperblock slotA slotB = some (slot, chosen)) :
    diskSbValid chosen = true ∧ (slot = 0 ∨ slot = 1) := by
  unfold selectDiskSuperblock at h
  cases hA : diskSbValid slotA <;> cases hB : diskSbValid slotB <;> simp only [hA, hB] at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hs, hc⟩; subst hs; subst hc; exact ⟨hB, Or.inr rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hs, hc⟩; subst hs; subst hc; exact ⟨hA, Or.inl rfl⟩
  · by_cases h1 : slotA.commitSeq.toNat > slotB.commitSeq.toNat
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hs, hc⟩; subst hs; subst hc; exact ⟨hA, Or.inl rfl⟩
    · by_cases h2 : slotB.commitSeq.toNat > slotA.commitSeq.toNat
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hs, hc⟩; subst hs; subst hc; exact ⟨hB, Or.inr rfl⟩
      · by_cases hroot : (slotA.rootInode != slotB.rootInode) = true
        · simp only [h1, h2, hroot, ↓reduceIte, reduceCtorEq] at h
        · by_cases heq : (slotA == slotB) = true
          · simp only [h1, h2, hroot, Bool.false_eq_true, ↓reduceIte, heq, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hs, hc⟩; subst hs; subst hc; exact ⟨hA, Or.inl rfl⟩
          · simp only [h1, h2, hroot, Bool.false_eq_true, ↓reduceIte, heq, reduceCtorEq] at h

theorem selectDiskSuperblock_rejects_both_invalid (slotA slotB : DiskSuperblockBlock)
    (hA : diskSbValid slotA = false) (hB : diskSbValid slotB = false) :
    selectDiskSuperblock slotA slotB = none := by
  unfold selectDiskSuperblock
  rw [hA, hB]

theorem selectDiskSuperblock_rejects_split_brain (slotA slotB : DiskSuperblockBlock)
    (hA : diskSbValid slotA = true) (hB : diskSbValid slotB = true)
    (hseq : slotA.commitSeq = slotB.commitSeq) (hne : slotA ≠ slotB) :
    selectDiskSuperblock slotA slotB = none := by
  unfold selectDiskSuperblock
  rw [hA, hB, hseq]
  have hlt : ¬ (slotB.commitSeq.toNat > slotB.commitSeq.toNat) := by omega
  have hbeq : (slotA == slotB) = false := beq_false_of_ne hne
  by_cases hroot : (slotA.rootInode != slotB.rootInode) = true
  · simp [hlt, hroot]
  · simp [hlt, hroot, hbeq]

theorem selectDiskSuperblock_falls_back_to_valid_partner (slotA slotB : DiskSuperblockBlock)
    (hA : diskSbValid slotA = true) (hB : slotB.blockCrc ≠ slotB.actualBlockCrc) :
    selectDiskSuperblock slotA slotB = some (0, slotA) := by
  unfold selectDiskSuperblock
  rw [hA, diskSbValid_rejects_bad_block_crc slotB hB]

theorem diskSbValid_rejects_bad_inode_table_start (d : DiskSuperblockBlock)
    (h1 : d.inodeTableStart.toNat ≠ brfsInodeABlk0) (h2 : d.inodeTableStart.toNat ≠ brfsInodeBBlk0) :
    diskSbValid d = false := by
  unfold diskSbValid diskSbBoundsOk
  have hb1 : (d.inodeTableStart.toNat == brfsInodeABlk0) = false := beq_false_of_ne h1
  have hb2 : (d.inodeTableStart.toNat == brfsInodeBBlk0) = false := beq_false_of_ne h2
  simp [hb1, hb2]

theorem selectDiskSuperblock_ab_disjoint_inode_tables (slotA slotB : DiskSuperblockBlock)
    (hA : diskSbValid slotA = true) (hB : diskSbValid slotB = true)
    (hAIno : slotA.inodeTableStart.toNat = brfsInodeABlk0)
    (hBIno : slotB.inodeTableStart.toNat = brfsInodeBBlk0) :
    slotA.inodeTableStart.toNat ≠ slotB.inodeTableStart.toNat ∧
    (∀ slotA' : DiskSuperblockBlock, diskSbValid slotA' = false →
      selectDiskSuperblock slotA' slotB = some (1, slotB)) ∧
    (∀ slotB' : DiskSuperblockBlock, diskSbValid slotB' = false →
      selectDiskSuperblock slotA slotB' = some (0, slotA)) := by
  refine ⟨by rw [hAIno, hBIno]; decide, ?_, ?_⟩
  · intro slotA' hbad
    unfold selectDiskSuperblock
    rw [hbad, hB]
  · intro slotB' hbad
    unfold selectDiskSuperblock
    rw [hA, hbad]

structure BrfsInodeMeta where
  valid : Bool
  isDir : Bool
  readonlyFlag : Bool
  inodeId : Nat
  sizeBytes : Nat
  extents : List BrfsExtent
  deriving DecidableEq, Repr

def extentListBlocks : List BrfsExtent → Nat
  | [] => 0
  | e :: rest => e.blockCount.toNat + extentListBlocks rest

def validExtentList (exts : List BrfsExtent) (totalBlocks dataStart nextFree : BitVec 64) : Bool :=
  match exts with
  | [] => true
  | e :: rest =>
    validateExtentBoundsU64 e totalBlocks &&
    e.startBlock.toNat ≥ dataStart.toNat &&
    e.startBlock.toNat + e.blockCount.toNat ≤ nextFree.toNat &&
    validExtentList rest totalBlocks dataStart nextFree

def validInodeMeta (ino : BrfsInodeMeta) (totalBlocks dataStart nextFree : BitVec 64) : Bool :=
  if !ino.valid then true
  else
    ino.inodeId ≥ 1 &&
    ino.inodeId ≤ brfsMaxInodes &&
    ino.extents.length ≤ brfsMaxExtents &&
    validExtentList ino.extents totalBlocks dataStart nextFree &&
    (if ino.isDir then match ino.extents with | [e] => e.blockCount.toNat == brfsDirBlocks | _ => false
     else ino.sizeBytes ≤ extentListBlocks ino.extents * brfsBlockBytes)

def lookupExtentBlock : List BrfsExtent → Nat → Option (BitVec 64)
  | [], _ => none
  | e :: rest, logicalBlk =>
    if logicalBlk < e.blockCount.toNat then
      some (BitVec.ofNat 64 (e.startBlock.toNat + logicalBlk))
    else
      lookupExtentBlock rest (logicalBlk - e.blockCount.toNat)

theorem lookupExtentBlock_in_bounds (exts : List BrfsExtent)
    (totalBlocks dataStart nextFree : BitVec 64) (logicalBlk : Nat) (physBlk : BitVec 64)
    (hvalid : validExtentList exts totalBlocks dataStart nextFree = true)
    (hlook : lookupExtentBlock exts logicalBlk = some physBlk) :
    dataStart.toNat ≤ physBlk.toNat ∧ physBlk.toNat < totalBlocks.toNat := by
  induction exts generalizing logicalBlk with
  | nil => simp [lookupExtentBlock] at hlook
  | cons e rest ih =>
    unfold validExtentList at hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨⟨⟨he, hds⟩, _hnf⟩, hrest⟩
    have ⟨_, hmax, hsum⟩ := (validateExtentBoundsU64_true_iff e totalBlocks).mp he
    unfold lookupExtentBlock at hlook
    by_cases hlt : logicalBlk < e.blockCount.toNat
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hlook
      have hlt64 : e.startBlock.toNat + logicalBlk < 2 ^ 64 := by
        have htb : totalBlocks.toNat < 2 ^ 64 := totalBlocks.isLt
        omega
      have hp : physBlk.toNat = e.startBlock.toNat + logicalBlk := by
        rw [← hlook, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hlt64
      omega
    · simp only [hlt, ↓reduceIte] at hlook
      exact ih (logicalBlk - e.blockCount.toNat) hrest hlook

theorem validExtentList_false_of_oob (exts : List BrfsExtent) (e : BrfsExtent)
    (totalBlocks dataStart nextFree : BitVec 64)
    (hmem : e ∈ exts) (hoob : e.startBlock.toNat + e.blockCount.toNat > totalBlocks.toNat) :
    validExtentList exts totalBlocks dataStart nextFree = false := by
  induction exts with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold validExtentList
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have hf : validateExtentBoundsU64 e totalBlocks = false := by
        by_cases hbt : validateExtentBoundsU64 e totalBlocks = true
        · have ⟨_, _, hsum⟩ := (validateExtentBoundsU64_true_iff e totalBlocks).mp hbt
          omega
        · exact Bool.eq_false_iff.mpr hbt
      simp [hf]
    | inr htail =>
      simp [ih htail]

theorem validInodeMeta_rejects_oob_extent (ino : BrfsInodeMeta) (e : BrfsExtent)
    (totalBlocks dataStart nextFree : BitVec 64)
    (hv : ino.valid = true) (hmem : e ∈ ino.extents)
    (hoob : e.startBlock.toNat + e.blockCount.toNat > totalBlocks.toNat) :
    validInodeMeta ino totalBlocks dataStart nextFree = false := by
  unfold validInodeMeta
  rw [hv]
  simp [validExtentList_false_of_oob ino.extents e totalBlocks dataStart nextFree hmem hoob]

theorem validExtentList_false_of_metadata_overlap (exts : List BrfsExtent) (e : BrfsExtent)
    (totalBlocks dataStart nextFree : BitVec 64)
    (hmem : e ∈ exts) (hlt : e.startBlock.toNat < dataStart.toNat) :
    validExtentList exts totalBlocks dataStart nextFree = false := by
  induction exts with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold validExtentList
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      have hge : ¬ (e.startBlock.toNat ≥ dataStart.toNat) := Nat.not_le_of_gt hlt
      simp [hge]
    | inr htail =>
      simp [ih htail]

theorem validInodeMeta_rejects_metadata_overlap (ino : BrfsInodeMeta) (e : BrfsExtent)
    (totalBlocks dataStart nextFree : BitVec 64)
    (hv : ino.valid = true) (hmem : e ∈ ino.extents)
    (hlt : e.startBlock.toNat < dataStart.toNat) :
    validInodeMeta ino totalBlocks dataStart nextFree = false := by
  unfold validInodeMeta
  rw [hv]
  simp [validExtentList_false_of_metadata_overlap ino.extents e totalBlocks dataStart nextFree hmem hlt]

theorem validInodeMeta_rejects_oversized_file (ino : BrfsInodeMeta)
    (totalBlocks dataStart nextFree : BitVec 64)
    (hv : ino.valid = true) (hnd : ino.isDir = false)
    (hov : ino.sizeBytes > extentListBlocks ino.extents * brfsBlockBytes) :
    validInodeMeta ino totalBlocks dataStart nextFree = false := by
  unfold validInodeMeta
  rw [hv, hnd]
  have hle : ¬ (ino.sizeBytes ≤ extentListBlocks ino.extents * brfsBlockBytes) := Nat.not_le_of_gt hov
  simp [hle]

def dirCapRightsRoBundle : VfsRights :=
  { canRead := true, canWrite := false, canAppend := false, canExec := true
    canRename := false, canUnlink := false, canDelegate := false, canRevoke := false }

def dirCapRightsRwData : VfsRights :=
  { canRead := true, canWrite := true, canAppend := true, canExec := false
    canRename := true, canUnlink := true, canDelegate := false, canRevoke := false }

def brfsCanMutate (r : VfsRights) (inodeReadonly : Bool) : Bool :=
  r.canWrite && !inodeReadonly

theorem dirCapRightsRoBundle_wx_safe : rightsWxSafe dirCapRightsRoBundle = true := rfl

theorem dirCapRightsRwData_wx_safe : rightsWxSafe dirCapRightsRwData = true := rfl

theorem roBundle_rejects_all_mutations (inodeReadonly : Bool) :
    brfsCanMutate dirCapRightsRoBundle inodeReadonly = false ∧
    dirCapRightsRoBundle.canWrite = false ∧
    dirCapRightsRoBundle.canAppend = false ∧
    dirCapRightsRoBundle.canRename = false ∧
    dirCapRightsRoBundle.canUnlink = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem readonly_inode_blocks_mutation_even_with_rw :
    brfsCanMutate dirCapRightsRwData true = false := rfl

theorem rwData_rejects_exec :
    dirCapRightsRwData.canExec = false := rfl

theorem witness_brfs_sector_mapping_2blocks :
    extentToSectorRangeU64 { startBlock := 258#64, blockCount := 2#64 } 512#64 =
      some { startSector := 2064#64, sectorCount := 16#64 } := rfl

def brfsU64Max : Nat := 0xFFFFFFFFFFFFFFFF

structure BrfsInodeSlotState where
  valid : Bool
  dirGen : BitVec 64
  extents : List BrfsExtent
  deriving DecidableEq, Repr

structure BrfsTxVolumeState where
  activeSlot : Nat
  commitSeq : BitVec 64
  totalBlocks : BitVec 64
  nextFreeBlock : BitVec 64
  inodes : List BrfsInodeSlotState
  deriving DecidableEq, Repr

def brfsNextDirGen64 (cur : BitVec 64) : Option (BitVec 64) :=
  if cur.toNat == brfsU64Max then none
  else some (BitVec.ofNat 64 (cur.toNat + 1))

def brfsAllocBlocks64 (vol : BrfsTxVolumeState) (count : BitVec 64) :
    Option (BitVec 64 × BrfsTxVolumeState) :=
  if count.toNat == 0 then none
  else if vol.nextFreeBlock.toNat > vol.totalBlocks.toNat then none
  else
    let avail := vol.totalBlocks.toNat - vol.nextFreeBlock.toNat
    if count.toNat > avail then none
    else
      let start := vol.nextFreeBlock
      let nxt := BitVec.ofNat 64 (start.toNat + count.toNat)
      some (start, { vol with nextFreeBlock := nxt })

def brfsPwriteBoundsOk64 (vol : BrfsTxVolumeState) (offset dataLen : BitVec 64) : Bool :=
  vol.totalBlocks.toNat ≤ brfsMaxBlocksU64 &&
  let maxFile := vol.totalBlocks.toNat * brfsBlockBytes
  offset.toNat ≤ maxFile && dataLen.toNat ≤ maxFile - offset.toNat

def brfsFlushMetadata64 (vol : BrfsTxVolumeState) : Option BrfsTxVolumeState :=
  if vol.commitSeq.toNat == brfsU64Max then none
  else
    let nextSlot := if vol.activeSlot == 0 then 1 else 0
    some { vol with
      activeSlot := nextSlot
      commitSeq := BitVec.ofNat 64 (vol.commitSeq.toNat + 1) }

def brfsFreeInodePreservesDirGen (ino : BrfsInodeSlotState) : Option BrfsInodeSlotState :=
  match brfsNextDirGen64 ino.dirGen with
  | none => none
  | some ng => some { valid := false, dirGen := ng, extents := [] }

def brfsAtomicCreateCommit (vol : BrfsTxVolumeState) (reqBlocks : BitVec 64) (commitOk : Bool) :
    Except Bool BrfsTxVolumeState :=
  match brfsAllocBlocks64 vol reqBlocks with
  | none => Except.error false
  | some (_, volAlloc) =>
    if !commitOk then
      Except.error false
    else
      match brfsFlushMetadata64 volAlloc with
      | none => Except.error false
      | some volCommitted => Except.ok volCommitted

def extentsDisjoint64 (a b : BrfsExtent) : Bool :=
  let aEnd := a.startBlock.toNat + a.blockCount.toNat
  let bEnd := b.startBlock.toNat + b.blockCount.toNat
  aEnd ≤ b.startBlock.toNat || bEnd ≤ a.startBlock.toNat

def allExtentsPairwiseDisjoint64 : List BrfsExtent → Bool
  | [] => true
  | e :: rest => rest.all (extentsDisjoint64 e) && allExtentsPairwiseDisjoint64 rest

def brfsAtomicCommitResult (vol : BrfsTxVolumeState) (reqBlocks : BitVec 64) (commitOk : Bool) :
    BrfsTxVolumeState :=
  match brfsAtomicCreateCommit vol reqBlocks commitOk with
  | Except.ok v' => v'
  | Except.error _ => vol

theorem brfsPwriteBoundsOk64_rejects_u64_wrap (vol : BrfsTxVolumeState) (off len : BitVec 64)
    (hmax : vol.totalBlocks.toNat ≤ brfsMaxBlocksU64)
    (hwrap : off.toNat + len.toNat > vol.totalBlocks.toNat * brfsBlockBytes) :
    brfsPwriteBoundsOk64 vol off len = false := by
  unfold brfsPwriteBoundsOk64
  have h1 : ¬ (off.toNat ≤ vol.totalBlocks.toNat * brfsBlockBytes ∧
      len.toNat ≤ vol.totalBlocks.toNat * brfsBlockBytes - off.toNat) := by omega
  simp [hmax]
  omega

theorem brfsAtomicCommitResult_rolls_back_on_error
    (vol : BrfsTxVolumeState) (reqBlocks : BitVec 64) :
    brfsAtomicCommitResult vol reqBlocks false = vol := by
  unfold brfsAtomicCommitResult brfsAtomicCreateCommit
  cases brfsAllocBlocks64 vol reqBlocks <;> rfl

theorem brfsFreeInodePreservesDirGen_monotonic (ino ino' : BrfsInodeSlotState)
    (h : brfsFreeInodePreservesDirGen ino = some ino') :
    ino'.valid = false ∧ ino'.dirGen.toNat = ino.dirGen.toNat + 1 := by
  unfold brfsFreeInodePreservesDirGen brfsNextDirGen64 at h
  by_cases hm : ino.dirGen.toNat = brfsU64Max
  · simp [hm] at h
  · simp only [hm, beq_iff_eq, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hlt64 : ino.dirGen.toNat + 1 < 2 ^ 64 := by
      have hle := ino.dirGen.isLt
      unfold brfsU64Max at hm
      omega
    refine ⟨rfl, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

theorem brfsFlushMetadata64_monotonic_and_pingpong (vol vol' : BrfsTxVolumeState)
    (h : brfsFlushMetadata64 vol = some vol') :
    vol'.commitSeq.toNat = vol.commitSeq.toNat + 1 ∧
    vol'.activeSlot ≠ vol.activeSlot := by
  unfold brfsFlushMetadata64 at h
  by_cases hm : vol.commitSeq.toNat = brfsU64Max
  · simp [hm] at h
  · simp only [hm, beq_iff_eq, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hlt64 : vol.commitSeq.toNat + 1 < 2 ^ 64 := by
      have hle := vol.commitSeq.isLt
      unfold brfsU64Max at hm
      omega
    refine ⟨?_, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    · dsimp only
      split <;> omega

def selectDiskSuperblockBound (slotA slotB : DiskSuperblockBlock) :
    Option (Nat × DiskSuperblockBlock) :=
  let validA := diskSbValid slotA && slotA.inodeTableStart.toNat == brfsInodeABlk0
  let validB := diskSbValid slotB && slotB.inodeTableStart.toNat == brfsInodeBBlk0
  match validA, validB with
  | false, false => none
  | true, false => some (0, slotA)
  | false, true => some (1, slotB)
  | true, true =>
    if slotA.commitSeq.toNat > slotB.commitSeq.toNat then some (0, slotA)
    else if slotB.commitSeq.toNat > slotA.commitSeq.toNat then some (1, slotB)
    else if slotA == slotB then some (0, slotA)
    else none

theorem selectDiskSuperblockBound_rejects_swapped_slot_inode_binding
    (slotA slotB : DiskSuperblockBlock)
    (hswapped : slotA.inodeTableStart.toNat ≠ brfsInodeABlk0 ∧
      slotB.inodeTableStart.toNat ≠ brfsInodeBBlk0) :
    selectDiskSuperblockBound slotA slotB = none := by
  unfold selectDiskSuperblockBound
  have ha : (slotA.inodeTableStart.toNat == brfsInodeABlk0) = false := beq_false_of_ne hswapped.1
  have hb : (slotB.inodeTableStart.toNat == brfsInodeBBlk0) = false := beq_false_of_ne hswapped.2
  simp [ha, hb]

theorem allExtentsPairwiseDisjoint64_rejects_overlap (a b : BrfsExtent)
    (hov : a.startBlock.toNat < b.startBlock.toNat + b.blockCount.toNat ∧
      b.startBlock.toNat < a.startBlock.toNat + a.blockCount.toNat) :
    allExtentsPairwiseDisjoint64 [a, b] = false := by
  unfold allExtentsPairwiseDisjoint64 extentsDisjoint64
  have h1 : ¬ (a.startBlock.toNat + a.blockCount.toNat ≤ b.startBlock.toNat) := by omega
  have h2 : ¬ (b.startBlock.toNat + b.blockCount.toNat ≤ a.startBlock.toNat) := by omega
  simp [h1, h2]

def capVfsMaxFileSize64 : BitVec 64 := BitVec.ofNat 64 0xFFFFFFFFFFFFF000

def capVfsWriteBoundsOk64 (fileSize offset len : BitVec 64) : Bool :=
  fileSize ≤ capVfsMaxFileSize64 &&
  offset ≤ fileSize &&
  len ≤ capVfsMaxFileSize64 - offset

def capVfsReadBoundsOk64 (fileSize offset len : BitVec 64) : Bool :=
  fileSize ≤ capVfsMaxFileSize64 &&
  offset ≤ fileSize &&
  len ≤ fileSize - offset

def recoverSuperblockChecked64 (sbA sbB : Superblock) : Option Superblock :=
  match sbValid sbA, sbValid sbB with
  | false, false => none
  | true, false => some sbA
  | false, true => some sbB
  | true, true =>
    if sbA.commitSeq == sbB.commitSeq then
      if sbA.rootInode != sbB.rootInode then none else some sbA
    else if sbA.commitSeq.toNat > sbB.commitSeq.toNat then some sbA
    else some sbB

theorem validInodeMeta_dir_requires_4block_extent
    (ino : BrfsInodeMeta) (totalBlocks dataStart nextFree : BitVec 64) (e : BrfsExtent)
    (hv : ino.valid = true) (hdir : ino.isDir = true)
    (hext : ino.extents = [e]) (hbc : e.blockCount.toNat ≠ brfsDirBlocks) :
    validInodeMeta ino totalBlocks dataStart nextFree = false := by
  unfold validInodeMeta
  simp [hv, hdir, hext, hbc]

theorem capVfsWriteBoundsOk64_rejects_past_eof_or_max
    (fileSize offset len : BitVec 64)
    (hbad : fileSize > capVfsMaxFileSize64 ∨ offset > fileSize) :
    capVfsWriteBoundsOk64 fileSize offset len = false := by
  unfold capVfsWriteBoundsOk64
  rcases hbad with hf | ho
  · have hnot : ¬ (fileSize ≤ capVfsMaxFileSize64) := BitVec.not_le.mpr hf
    simp [hnot]
  · have hnot : ¬ (offset ≤ fileSize) := BitVec.not_le.mpr ho
    simp [hnot]

theorem witness_brfs_trackb_exploits_rejected :
    brfsNextDirGen64 (BitVec.ofNat 64 brfsU64Max) = none ∧
    brfsFlushMetadata64 { activeSlot := 0, commitSeq := BitVec.ofNat 64 brfsU64Max
                          totalBlocks := BitVec.ofNat 64 512, nextFreeBlock := BitVec.ofNat 64 258, inodes := [] } = none ∧
    allExtentsPairwiseDisjoint64
      [{ startBlock := BitVec.ofNat 64 258, blockCount := BitVec.ofNat 64 3 },
       { startBlock := BitVec.ofNat 64 260, blockCount := BitVec.ofNat 64 2 }] = false ∧
    capVfsReadBoundsOk64 (BitVec.ofNat 64 100) (BitVec.ofNat 64 101) (BitVec.ofNat 64 1) = false ∧
    capVfsWriteBoundsOk64 (BitVec.ofNat 64 100) (BitVec.ofNat 64 101) (BitVec.ofNat 64 1) = false := by
  decide

theorem brfs_scaled_layout_exact :
    brfsInodesPerBlock * brfsInodeBytes = brfsBlockBytes ∧
    brfsInodeTableBlocks * brfsInodesPerBlock = brfsMaxInodes ∧
    brfsInodeABlk0 + brfsInodeTableBlocks = brfsInodeBBlk0 ∧
    brfsInodeBBlk0 + brfsInodeTableBlocks = brfsDataStartBlock ∧
    brfsDirBlocks * brfsBlockBytes = brfsDirBytes ∧
    brfsMaxExtents = 12 ∧
    brfsMaxDirEntries = 128 := by
  decide

structure BrfsInodeTableSlotState where
  slotStart : Nat
  blockCount : Nat
  expectedCrc : BitVec 32
  computedCrc : BitVec 32
  barrierWord : BitVec 32
  deriving DecidableEq, Repr

def verifyInodeTable64 (st : BrfsInodeTableSlotState) : Bool :=
  (st.slotStart == brfsInodeABlk0 || st.slotStart == brfsInodeBBlk0) &&
  st.blockCount == brfsInodeTableBlocks &&
  st.barrierWord == 1#32 &&
  st.computedCrc == st.expectedCrc

def recoverInodeTable64Slot (slotA slotB : DiskSuperblockBlock)
    (tblA tblB : BrfsInodeTableSlotState) : Option (Nat × DiskSuperblockBlock) :=
  let okA := diskSbValid slotA &&
    slotA.inodeTableStart.toNat == brfsInodeABlk0 &&
    tblA.slotStart == brfsInodeABlk0 &&
    verifyInodeTable64 tblA &&
    slotA.inodeTableCrc == tblA.expectedCrc
  let okB := diskSbValid slotB &&
    slotB.inodeTableStart.toNat == brfsInodeBBlk0 &&
    tblB.slotStart == brfsInodeBBlk0 &&
    verifyInodeTable64 tblB &&
    slotB.inodeTableCrc == tblB.expectedCrc
  match okA, okB with
  | false, false => none
  | true, false => some (0, slotA)
  | false, true => some (1, slotB)
  | true, true =>
    if slotA.commitSeq.toNat > slotB.commitSeq.toNat then some (0, slotA)
    else if slotB.commitSeq.toNat > slotA.commitSeq.toNat then some (1, slotB)
    else if slotA == slotB then some (0, slotA)
    else none

theorem selectDiskSuperblock_64block_ab_disjoint_tables
    (slotA slotB : DiskSuperblockBlock)
    (tblA tblB : BrfsInodeTableSlotState)
    (hAOk : diskSbValid slotA = true)
    (hAStart : slotA.inodeTableStart.toNat = brfsInodeABlk0)
    (hTblA : tblA.slotStart = brfsInodeABlk0 ∧ verifyInodeTable64 tblA = true ∧ slotA.inodeTableCrc = tblA.expectedCrc)
    (hBadB : tblB.computedCrc ≠ tblB.expectedCrc) :
    brfsInodeABlk0 + brfsInodeTableBlocks ≤ brfsInodeBBlk0 ∧
    brfsInodeBBlk0 + brfsInodeTableBlocks ≤ brfsDataStartBlock ∧
    recoverInodeTable64Slot slotA slotB tblA tblB = some (0, slotA) := by
  have h1 : brfsInodeABlk0 + brfsInodeTableBlocks ≤ brfsInodeBBlk0 := by decide
  have h2 : brfsInodeBBlk0 + brfsInodeTableBlocks ≤ brfsDataStartBlock := by decide
  have hVerifyB : verifyInodeTable64 tblB = false := by
    unfold verifyInodeTable64
    have hneq : (tblB.computedCrc == tblB.expectedCrc) = false := beq_false_of_ne hBadB
    simp [hneq]
  unfold recoverInodeTable64Slot
  refine ⟨h1, h2, ?_⟩
  simp [hAOk, hAStart, hTblA.1, hTblA.2.1, hTblA.2.2, hVerifyB]

theorem recoverInodeTable64Slot_falls_back_on_barrier_abort
    (slotA slotB : DiskSuperblockBlock)
    (tblA tblB : BrfsInodeTableSlotState)
    (hBOk : diskSbValid slotB = true)
    (hBStart : slotB.inodeTableStart.toNat = brfsInodeBBlk0)
    (hTblB : tblB.slotStart = brfsInodeBBlk0 ∧ verifyInodeTable64 tblB = true ∧ slotB.inodeTableCrc = tblB.expectedCrc)
    (hUncommittedA : slotA.barrierWord ≠ 1#32) :
    recoverInodeTable64Slot slotA slotB tblA tblB = some (1, slotB) := by
  unfold recoverInodeTable64Slot
  rw [diskSbValid_rejects_uncommitted_barrier slotA hUncommittedA]
  simp [hBOk, hBStart, hTblB.1, hTblB.2.1, hTblB.2.2]

inductive FlashInodeTableWriteOp where
  | clearCommitFlag
  | flushBarrier
  | writeInodeTable64 (slotStart : Nat) (crc : BitVec 32)
  | writeSuperblock (commitSeq : BitVec 64)
  | setCommitFlag
  deriving DecidableEq, Repr

def traceInodeTableBarrierOrdered (trace : List FlashInodeTableWriteOp) : Bool :=
  match trace with
  | .clearCommitFlag :: .flushBarrier :: .writeInodeTable64 _ _ :: .flushBarrier ::
      .writeSuperblock _ :: .flushBarrier :: .setCommitFlag :: [] => true
  | _ => false

def commitInodeTable64Trace (slotStart : Nat) (crc : BitVec 32) (commitSeq : BitVec 64) :
    List FlashInodeTableWriteOp :=
  [ .clearCommitFlag
  , .flushBarrier
  , .writeInodeTable64 slotStart crc
  , .flushBarrier
  , .writeSuperblock commitSeq
  , .flushBarrier
  , .setCommitFlag ]

theorem commitInodeTable64Trace_barrier_ordered
    (slotStart : Nat) (crc : BitVec 32) (commitSeq : BitVec 64) :
    traceInodeTableBarrierOrdered (commitInodeTable64Trace slotStart crc commitSeq) = true := rfl

def blockToByteOffsetU64 (blockIdx totalBlocks : BitVec 64) : Option (BitVec 64) :=
  if totalBlocks.toNat ≤ brfsMaxBlocksU64 && blockIdx.toNat < totalBlocks.toNat then
    some (BitVec.ofNat 64 (blockIdx.toNat * brfsBlockBytes))
  else
    none

theorem blockToByteOffsetU64_no_overflow (blockIdx totalBlocks byteOff : BitVec 64)
    (h : blockToByteOffsetU64 blockIdx totalBlocks = some byteOff) :
    blockIdx.toNat * brfsBlockBytes < 2 ^ 64 ∧
    byteOff.toNat = blockIdx.toNat * brfsBlockBytes := by
  unfold blockToByteOffsetU64 at h
  by_cases hcond : totalBlocks.toNat ≤ brfsMaxBlocksU64 && blockIdx.toNat < totalBlocks.toNat
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
    have ⟨hmax, hlt⟩ : totalBlocks.toNat ≤ brfsMaxBlocksU64 ∧ blockIdx.toNat < totalBlocks.toNat := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
    have hmulTot : totalBlocks.toNat * brfsBlockBytes ≤ 2 ^ 64 - 1 :=
      Nat.le_trans (Nat.mul_le_mul_right brfsBlockBytes hmax) (Nat.div_mul_le_self (2 ^ 64 - 1) brfsBlockBytes)
    have hltByte : blockIdx.toNat * brfsBlockBytes < 2 ^ 64 := by
      have h1 : blockIdx.toNat * brfsBlockBytes ≤ totalBlocks.toNat * brfsBlockBytes :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
      omega
    have hoff : byteOff.toNat = blockIdx.toNat * brfsBlockBytes := by
      rw [← h, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hltByte
    exact ⟨hltByte, hoff⟩
  · simp [hcond] at h

theorem witness_brfs_multi_gib_4gib_no_truncation :
    let blk4GiB : BitVec 64 := BitVec.ofNat 64 1048576
    let vol8GiB : BitVec 64 := BitVec.ofNat 64 2097152
    blockToByteOffsetU64 blk4GiB vol8GiB = some (BitVec.ofNat 64 0x100000000) ∧
    blockToSectorU64 blk4GiB vol8GiB = some (BitVec.ofNat 64 8388608) := by
  decide

structure BrfsDirBlockMeta where
  magic : BitVec 32
  dirInodeId : Nat
  entryCount : Nat
  generation : Nat
  byteLen : Nat
  crcOk : Bool
  deriving DecidableEq, Repr

def validDirBlockMeta (d : BrfsDirBlockMeta) : Bool :=
  d.magic == brfsDirMagic &&
  d.byteLen == brfsDirBytes &&
  d.dirInodeId ≥ 1 &&
  d.entryCount ≤ brfsMaxDirEntries &&
  d.crcOk

theorem validDirBlockMeta_bounds (d : BrfsDirBlockMeta) (h : validDirBlockMeta d = true) :
    d.magic = brfsDirMagic ∧
    d.byteLen = brfsDirBlocks * brfsBlockBytes ∧
    d.entryCount ≤ brfsMaxDirEntries ∧
    d.crcOk = true := by
  unfold validDirBlockMeta at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hm, hlen⟩, _⟩, hcnt⟩, hcrc⟩
  have hbytes : brfsDirBytes = brfsDirBlocks * brfsBlockBytes := by decide
  exact ⟨hm, hlen.trans hbytes, hcnt, hcrc⟩

theorem validInodeMeta_rejects_13_extents (ino : BrfsInodeMeta)
    (totalBlocks dataStart nextFree : BitVec 64)
    (hv : ino.valid = true) (hlen : ino.extents.length = 13) :
    validInodeMeta ino totalBlocks dataStart nextFree = false := by
  unfold validInodeMeta brfsMaxExtents
  have hle : ¬ (ino.extents.length ≤ 12) := by omega
  simp [hv, hle]

def selectDiskSuperblockWithStandby (slotA slotB : DiskSuperblockBlock) :
    Option (Nat × DiskSuperblockBlock × Option (Nat × DiskSuperblockBlock)) :=
  match selectDiskSuperblockBound slotA slotB with
  | none => none
  | some (pSlot, pSb) =>
    let sSlot := if pSlot == 0 then 1 else 0
    let sSb := if pSlot == 0 then slotB else slotA
    let expStart := if sSlot == 0 then brfsInodeABlk0 else brfsInodeBBlk0
    if diskSbValid sSb && sSb.inodeTableStart.toNat == expStart then
      some (pSlot, pSb, some (sSlot, sSb))
    else
      some (pSlot, pSb, none)

def verifySlotInodeTable64 (sb : DiskSuperblockBlock) (tbl : BrfsInodeTableSlotState) (expStart : Nat) : Bool :=
  diskSbValid sb &&
  sb.inodeTableStart.toNat == expStart &&
  tbl.slotStart == expStart &&
  verifyInodeTable64 tbl &&
  sb.inodeTableCrc == tbl.expectedCrc

def mountWithStandbyFallback (slotA slotB : DiskSuperblockBlock)
    (tblA tblB : BrfsInodeTableSlotState) : Option (Nat × DiskSuperblockBlock) :=
  match selectDiskSuperblockWithStandby slotA slotB with
  | none => none
  | some (pSlot, pSb, standbyOpt) =>
    let pTbl := if pSlot == 0 then tblA else tblB
    let pExp := if pSlot == 0 then brfsInodeABlk0 else brfsInodeBBlk0
    if verifySlotInodeTable64 pSb pTbl pExp then
      some (pSlot, pSb)
    else
      match standbyOpt with
      | none => none
      | some (sSlot, sSb) =>
        let sTbl := if sSlot == 0 then tblA else tblB
        let sExp := if sSlot == 0 then brfsInodeABlk0 else brfsInodeBBlk0
        if verifySlotInodeTable64 sSb sTbl sExp then
          some (sSlot, sSb)
        else
          none

theorem mountWithStandbyFallback_falls_back_to_B_when_newer_A_table_corrupt
    (slotA slotB : DiskSuperblockBlock) (tblA tblB : BrfsInodeTableSlotState)
    (hAOk : diskSbValid slotA = true)
    (hAStart : slotA.inodeTableStart.toNat = brfsInodeABlk0)
    (hBOk : diskSbValid slotB = true)
    (hBStart : slotB.inodeTableStart.toNat = brfsInodeBBlk0)
    (hNewerA : slotA.commitSeq.toNat > slotB.commitSeq.toNat)
    (hBadTblA : tblA.computedCrc ≠ tblA.expectedCrc)
    (hGoodTblB : verifySlotInodeTable64 slotB tblB brfsInodeBBlk0 = true) :
    mountWithStandbyFallback slotA slotB tblA tblB = some (1, slotB) := by
  have hSel : selectDiskSuperblockBound slotA slotB = some (0, slotA) := by
    unfold selectDiskSuperblockBound
    simp [hAOk, hAStart, hBOk, hBStart, hNewerA]
  have hBadA : verifySlotInodeTable64 slotA tblA brfsInodeABlk0 = false := by
    unfold verifySlotInodeTable64 verifyInodeTable64
    have hneq : (tblA.computedCrc == tblA.expectedCrc) = false := beq_false_of_ne hBadTblA
    simp [hneq]
  unfold mountWithStandbyFallback selectDiskSuperblockWithStandby
  simp [hSel, hBOk, hBStart, hBadA, hGoodTblB]

theorem mountWithStandbyFallback_falls_back_to_A_when_newer_B_table_corrupt
    (slotA slotB : DiskSuperblockBlock) (tblA tblB : BrfsInodeTableSlotState)
    (hAOk : diskSbValid slotA = true)
    (hAStart : slotA.inodeTableStart.toNat = brfsInodeABlk0)
    (hBOk : diskSbValid slotB = true)
    (hBStart : slotB.inodeTableStart.toNat = brfsInodeBBlk0)
    (hNewerB : slotB.commitSeq.toNat > slotA.commitSeq.toNat)
    (hBadTblB : tblB.computedCrc ≠ tblB.expectedCrc)
    (hGoodTblA : verifySlotInodeTable64 slotA tblA brfsInodeABlk0 = true) :
    mountWithStandbyFallback slotA slotB tblA tblB = some (0, slotA) := by
  have hNotA : ¬ (slotA.commitSeq.toNat > slotB.commitSeq.toNat) := Nat.not_lt_of_gt hNewerB
  have hSel : selectDiskSuperblockBound slotA slotB = some (1, slotB) := by
    unfold selectDiskSuperblockBound
    simp [hAOk, hAStart, hBOk, hBStart, hNotA, hNewerB]
  have hBadB : verifySlotInodeTable64 slotB tblB brfsInodeBBlk0 = false := by
    unfold verifySlotInodeTable64 verifyInodeTable64
    have hneq : (tblB.computedCrc == tblB.expectedCrc) = false := beq_false_of_ne hBadTblB
    simp [hneq]
  unfold mountWithStandbyFallback selectDiskSuperblockWithStandby
  simp [hSel, hAOk, hAStart, hBadB, hGoodTblA]

theorem selectDiskSuperblockBound_cases (sA sB : DiskSuperblockBlock) (sl : Nat) (ch : DiskSuperblockBlock)
    (hsel : selectDiskSuperblockBound sA sB = some (sl, ch)) :
    (sl = 0 ∧ ch = sA) ∨ (sl = 1 ∧ ch = sB) := by
  unfold selectDiskSuperblockBound at hsel
  by_cases h1 : (diskSbValid sA && sA.inodeTableStart.toNat == brfsInodeABlk0) = true <;>
    by_cases h2 : (diskSbValid sB && sB.inodeTableStart.toNat == brfsInodeBBlk0) = true
  · simp only [h1, h2] at hsel
    by_cases ha : sA.commitSeq.toNat > sB.commitSeq.toNat
    · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
      exact Or.inl ⟨hsel.1.symm, hsel.2.symm⟩
    · by_cases hb : sB.commitSeq.toNat > sA.commitSeq.toNat
      · simp only [ha, hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
        exact Or.inr ⟨hsel.1.symm, hsel.2.symm⟩
      · by_cases heq : (sA == sB) = true
        · simp only [ha, hb, heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsel
          exact Or.inl ⟨hsel.1.symm, hsel.2.symm⟩
        · simp only [ha, hb, heq, ↓reduceIte, reduceCtorEq] at hsel
  · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hsel
    exact Or.inl ⟨hsel.1.symm, hsel.2.symm⟩
  · simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hsel
    exact Or.inr ⟨hsel.1.symm, hsel.2.symm⟩
  · simp only [h1, h2] at hsel
    cases hsel

theorem mountWithStandbyFallback_rejects_when_both_tables_corrupt
    (slotA slotB : DiskSuperblockBlock) (tblA tblB : BrfsInodeTableSlotState)
    (hBadA : tblA.computedCrc ≠ tblA.expectedCrc)
    (hBadB : tblB.computedCrc ≠ tblB.expectedCrc) :
    mountWithStandbyFallback slotA slotB tblA tblB = none := by
  have hVerA : verifySlotInodeTable64 slotA tblA brfsInodeABlk0 = false := by
    unfold verifySlotInodeTable64 verifyInodeTable64
    simp [beq_false_of_ne hBadA]
  have hVerB : verifySlotInodeTable64 slotB tblB brfsInodeBBlk0 = false := by
    unfold verifySlotInodeTable64 verifyInodeTable64
    simp [beq_false_of_ne hBadB]
  unfold mountWithStandbyFallback selectDiskSuperblockWithStandby
  cases hSel : selectDiskSuperblockBound slotA slotB with
  | none => rfl
  | some p =>
    rcases p with ⟨pSlot, pSb⟩
    rcases selectDiskSuperblockBound_cases slotA slotB pSlot pSb hSel with ⟨hp, hsb⟩ | ⟨hp, hsb⟩
    · subst hp; rw [hsb]
      by_cases hb : (diskSbValid slotB && slotB.inodeTableStart.toNat == brfsInodeBBlk0) = true
      · simp [hb, hVerA, hVerB]
      · simp [hb, hVerA]
    · subst hp; rw [hsb]
      by_cases ha : (diskSbValid slotA && slotA.inodeTableStart.toNat == brfsInodeABlk0) = true
      · simp [ha, hVerA, hVerB]
      · simp [ha, hVerB]

theorem mountWithStandbyFallback_always_valid_and_crc_verified
    (slotA slotB chosen : DiskSuperblockBlock) (tblA tblB : BrfsInodeTableSlotState) (slot : Nat)
    (h : mountWithStandbyFallback slotA slotB tblA tblB = some (slot, chosen)) :
    diskSbValid chosen = true ∧
    (slot = 0 ∧ verifySlotInodeTable64 chosen tblA brfsInodeABlk0 = true ∨
     slot = 1 ∧ verifySlotInodeTable64 chosen tblB brfsInodeBBlk0 = true) := by
  unfold mountWithStandbyFallback selectDiskSuperblockWithStandby at h
  cases hSel : selectDiskSuperblockBound slotA slotB with
  | none => simp [hSel] at h
  | some p =>
    rcases p with ⟨pSlot, pSb⟩
    simp only [hSel] at h
    rcases selectDiskSuperblockBound_cases slotA slotB pSlot pSb hSel with ⟨hp, hsb⟩ | ⟨hp, hsb⟩
    · subst hp; rw [hsb] at h
      simp only [beq_self_eq_true, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte] at h
      by_cases hsb2 : (diskSbValid slotB && slotB.inodeTableStart.toNat == brfsInodeBBlk0) = true
      · simp only [hsb2, Nat.one_ne_zero, ↓reduceIte] at h
        by_cases hvp : verifySlotInodeTable64 slotA tblA brfsInodeABlk0 = true
        · simp only [hvp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hs, hc⟩; subst hs; subst hc
          have hd : diskSbValid slotA = true := by
            unfold verifySlotInodeTable64 at hvp
            simp only [Bool.and_eq_true] at hvp
            exact hvp.1.1.1.1
          exact ⟨hd, Or.inl ⟨rfl, hvp⟩⟩
        · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hvs : verifySlotInodeTable64 slotB tblB brfsInodeBBlk0 = true
          · simp only [hvs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hs, hc⟩; subst hs; subst hc
            have hd : diskSbValid slotB = true := by
              unfold verifySlotInodeTable64 at hvs
              simp only [Bool.and_eq_true] at hvs
              exact hvs.1.1.1.1
            exact ⟨hd, Or.inr ⟨rfl, hvs⟩⟩
          · simp only [hvs, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hsb2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hvp : verifySlotInodeTable64 slotA tblA brfsInodeABlk0 = true
        · simp only [hvp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hs, hc⟩; subst hs; subst hc
          have hd : diskSbValid slotA = true := by
            unfold verifySlotInodeTable64 at hvp
            simp only [Bool.and_eq_true] at hvp
            exact hvp.1.1.1.1
          exact ⟨hd, Or.inl ⟨rfl, hvp⟩⟩
        · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · subst hp; rw [hsb] at h
      simp only [beq_self_eq_true, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte] at h
      by_cases hsa : (diskSbValid slotA && slotA.inodeTableStart.toNat == brfsInodeABlk0) = true
      · simp only [hsa, Nat.one_ne_zero, ↓reduceIte] at h
        by_cases hvp : verifySlotInodeTable64 slotB tblB brfsInodeBBlk0 = true
        · simp only [hvp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hs, hc⟩; subst hs; subst hc
          have hd : diskSbValid slotB = true := by
            unfold verifySlotInodeTable64 at hvp
            simp only [Bool.and_eq_true] at hvp
            exact hvp.1.1.1.1
          exact ⟨hd, Or.inr ⟨rfl, hvp⟩⟩
        · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hvs : verifySlotInodeTable64 slotA tblA brfsInodeABlk0 = true
          · simp only [hvs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hs, hc⟩; subst hs; subst hc
            have hd : diskSbValid slotA = true := by
              unfold verifySlotInodeTable64 at hvs
              simp only [Bool.and_eq_true] at hvs
              exact hvs.1.1.1.1
            exact ⟨hd, Or.inl ⟨rfl, hvs⟩⟩
          · simp only [hvs, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hsa, Bool.false_eq_true, Nat.one_ne_zero, ↓reduceIte] at h
        by_cases hvp : verifySlotInodeTable64 slotB tblB brfsInodeBBlk0 = true
        · simp only [hvp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hs, hc⟩; subst hs; subst hc
          have hd : diskSbValid slotB = true := by
            unfold verifySlotInodeTable64 at hvp
            simp only [Bool.and_eq_true] at hvp
            exact hvp.1.1.1.1
          exact ⟨hd, Or.inr ⟨rfl, hvp⟩⟩
        · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at h; cases h

inductive SymlinkStepErr where
  | symlinkLoop
  | pathEscape
  | depthLimitExceeded
  | notFound
  | notDir
  deriving DecidableEq, Repr

def resolveSymlinkTargetBounded
    (tree : List (List Nat × FsNodeKind))
    (symDepth maxSteps : Nat)
    (curStack : List Nat)
    (target : List PathSeg) : Except SymlinkStepErr (List Nat) :=
  if symDepth ≥ maxSymlinkDepth then
    Except.error .symlinkLoop
  else
    match target with
    | [] => Except.error .pathEscape
    | .rootSlash :: _ => Except.error .pathEscape
    | .parentDotDot :: _ =>
      match curStack with
      | [] => Except.error .pathEscape
      | _ =>
        match resolveRelGoChecked tree maxSteps curStack target with
        | some p => Except.ok p
        | none => Except.error .symlinkLoop
    | _ =>
      match resolveRelGoChecked tree maxSteps curStack target with
      | some p => Except.ok p
      | none => Except.error .pathEscape

theorem resolveSymlinkTargetBounded_depth_overflow
    (tree : List (List Nat × FsNodeKind))
    (symDepth maxSteps : Nat)
    (curStack : List Nat)
    (target : List PathSeg)
    (hge : symDepth ≥ maxSymlinkDepth) :
    resolveSymlinkTargetBounded tree symDepth maxSteps curStack target =
      Except.error .symlinkLoop := by
  unfold resolveSymlinkTargetBounded
  simp [hge]

theorem resolveSymlinkTargetBounded_rejects_abs_target
    (tree : List (List Nat × FsNodeKind))
    (symDepth maxSteps : Nat)
    (curStack : List Nat)
    (rest : List PathSeg)
    (hlt : symDepth < maxSymlinkDepth) :
    resolveSymlinkTargetBounded tree symDepth maxSteps curStack (.rootSlash :: rest) =
      Except.error .pathEscape := by
  unfold resolveSymlinkTargetBounded
  have hnot : ¬ (symDepth ≥ maxSymlinkDepth) := Nat.not_le_of_gt hlt
  simp [hnot]

theorem resolveSymlinkTargetBounded_rejects_root_escape
    (tree : List (List Nat × FsNodeKind))
    (symDepth maxSteps : Nat)
    (rest : List PathSeg)
    (hlt : symDepth < maxSymlinkDepth) :
    resolveSymlinkTargetBounded tree symDepth maxSteps [] (.parentDotDot :: rest) =
      Except.error .pathEscape := by
  unfold resolveSymlinkTargetBounded
  have hnot : ¬ (symDepth ≥ maxSymlinkDepth) := Nat.not_le_of_gt hlt
  simp [hnot]

theorem brfs_symlink_constants_exact :
    inodeKindFree = 0 ∧
    inodeKindFile = 1 ∧
    inodeKindDir = 2 ∧
    inodeKindSymlink = 3 ∧
    maxSymlinkDepth = 8 ∧
    maxSymlinkTargetBytes = 256 ∧
    brfsMaxInodes = 2048 ∧
    brfsInodeTableBlocks = 128 ∧
    brfsInodeABlk0 = 2 ∧
    brfsInodeBBlk0 = 130 ∧
    brfsDataStartBlock = 258 := by
  decide

theorem witness_symlink_depth_and_escape_rejected :
    let tree : List (List Nat × FsNodeKind) := [([1], .symlink [.normal 1])]
    resolveSymlinkTargetBounded tree 8 16 [] [.normal 1] = Except.error .symlinkLoop ∧
    resolveSymlinkTargetBounded tree 0 16 [] [.rootSlash, .normal 1] = Except.error .pathEscape ∧
    resolveSymlinkTargetBounded tree 0 16 [] [.parentDotDot, .normal 1] = Except.error .pathEscape :=
  ⟨rfl, rfl, rfl⟩

def resolveSymGo
    (tree : List (List Nat × FsNodeKind))
    (fuel symDepth maxDepth : Nat)
    (stack : List Nat)
    (tokens : List PathSeg)
    (followLast : Bool) : Except SymlinkStepErr (List Nat) :=
  match fuel with
  | 0 => Except.error .symlinkLoop
  | fuel' + 1 =>
    match tokens with
    | [] => Except.ok stack.reverse
    | .rootSlash :: _ => Except.error .pathEscape
    | .curDot :: rest => resolveSymGo tree fuel' symDepth maxDepth stack rest followLast
    | .parentDotDot :: rest =>
      match stack with
      | [] => Except.error .pathEscape
      | _ :: parent => resolveSymGo tree fuel' symDepth maxDepth parent rest followLast
    | .normal name :: rest =>
      let nextStack := name :: stack
      match lookupFsNode tree nextStack.reverse with
      | none => Except.error .notFound
      | some .dir =>
        if nextStack.length > maxDepth then Except.error .depthLimitExceeded
        else resolveSymGo tree fuel' symDepth maxDepth nextStack rest followLast
      | some .file =>
        match rest with
        | [] =>
          if nextStack.length > maxDepth then Except.error .depthLimitExceeded
          else Except.ok nextStack.reverse
        | _ => Except.error .notDir
      | some (.symlink target) =>
        match rest with
        | [] =>
          if !followLast then
            if nextStack.length > maxDepth then Except.error .depthLimitExceeded
            else Except.ok nextStack.reverse
          else if symDepth ≥ maxSymlinkDepth then
            Except.error .symlinkLoop
          else
            match target with
            | [] => Except.error .pathEscape
            | .rootSlash :: _ => Except.error .pathEscape
            | _ => resolveSymGo tree fuel' (symDepth + 1) maxDepth stack (target ++ rest) followLast
        | _ =>
          if symDepth ≥ maxSymlinkDepth then
            Except.error .symlinkLoop
          else
            match target with
            | [] => Except.error .pathEscape
            | .rootSlash :: _ => Except.error .pathEscape
            | _ => resolveSymGo tree fuel' (symDepth + 1) maxDepth stack (target ++ rest) followLast

theorem resolveSymGo_result_depth_bounded
    (tree : List (List Nat × FsNodeKind))
    (fuel symDepth maxDepth : Nat)
    (stack : List Nat)
    (tokens : List PathSeg)
    (followLast : Bool)
    (out : List Nat)
    (hst : stack.length ≤ maxDepth)
    (h : resolveSymGo tree fuel symDepth maxDepth stack tokens followLast = Except.ok out) :
    out.length ≤ maxDepth := by
  induction fuel generalizing symDepth stack tokens with
  | zero => simp [resolveSymGo] at h
  | succ fuel' ih =>
    unfold resolveSymGo at h
    cases tokens with
    | nil =>
      simp only [Except.ok.injEq] at h
      subst h
      rw [List.length_reverse]
      exact hst
    | cons seg rest =>
      cases seg with
      | rootSlash => simp at h
      | curDot =>
        exact ih symDepth stack rest hst h
      | parentDotDot =>
        cases stack with
        | nil => simp at h
        | cons hd tl =>
          have htl : tl.length ≤ maxDepth := by
            simp only [List.length_cons] at hst
            omega
          exact ih symDepth tl rest htl h
      | normal name =>
        simp only [List.reverse_cons] at h
        cases hlk : lookupFsNode tree (stack.reverse ++ [name]) with
        | none => simp [hlk] at h
        | some k =>
          cases k with
          | dir =>
            simp only [hlk] at h
            by_cases hgt : maxDepth < stack.length + 1
            · simp [hgt] at h
            · simp [hgt] at h
              have hnext : (name :: stack).length ≤ maxDepth := by
                simp only [List.length_cons]
                omega
              exact ih symDepth (name :: stack) rest hnext h
          | file =>
            cases rest with
            | nil =>
              simp only [hlk] at h
              by_cases hgt : maxDepth < stack.length + 1
              · simp [hgt] at h
              · simp [hgt] at h
                subst h
                simp only [List.length_append, List.length_reverse, List.length_singleton]
                omega
            | cons _ _ => simp [hlk] at h
          | symlink target =>
            cases rest with
            | nil =>
              simp only [hlk] at h
              by_cases hf : followLast = false
              · subst hf
                simp only [Bool.not_false, ↓reduceIte] at h
                by_cases hgt : maxDepth < stack.length + 1
                · simp [hgt] at h
                · simp [hgt] at h
                  subst h
                  simp only [List.length_append, List.length_reverse, List.length_singleton]
                  omega
              · have hfT : followLast = true := by cases followLast <;> simp_all
                subst hfT
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hd : symDepth ≥ maxSymlinkDepth
                · simp [hd] at h
                · simp [hd] at h
                  cases target with
                  | nil => simp at h
                  | cons th tt =>
                    cases th with
                    | rootSlash => simp at h
                    | curDot => exact ih (symDepth + 1) stack (PathSeg.curDot :: tt) hst h
                    | parentDotDot => exact ih (symDepth + 1) stack (PathSeg.parentDotDot :: tt) hst h
                    | normal tn => exact ih (symDepth + 1) stack (PathSeg.normal tn :: tt) hst h
            | cons rh rt =>
              simp only [hlk] at h
              by_cases hd : symDepth ≥ maxSymlinkDepth
              · simp [hd] at h
              · simp [hd] at h
                cases target with
                | nil => simp at h
                | cons th tt =>
                  cases th with
                  | rootSlash => simp at h
                  | curDot => exact ih (symDepth + 1) stack (PathSeg.curDot :: tt ++ rh :: rt) hst h
                  | parentDotDot => exact ih (symDepth + 1) stack (PathSeg.parentDotDot :: tt ++ rh :: rt) hst h
                  | normal tn => exact ih (symDepth + 1) stack (PathSeg.normal tn :: tt ++ rh :: rt) hst h

theorem witness_resolveSymGo_nofollow_and_loop :
    let tree : List (List Nat × FsNodeKind) :=
      [([1], .dir), ([1, 2], .symlink [.normal 3]), ([1, 3], .file), ([1, 4], .symlink [.normal 4])]
    resolveSymGo tree 32 0 8 [] [.normal 1, .normal 2] false = Except.ok [1, 2] ∧
    resolveSymGo tree 32 0 8 [] [.normal 1, .normal 2] true = Except.ok [1, 3] ∧
    resolveSymGo tree 32 0 8 [] [.normal 1, .normal 4] true = Except.error .symlinkLoop :=
  ⟨rfl, rfl, rfl⟩

end BraceSys
