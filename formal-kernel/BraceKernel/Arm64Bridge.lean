import BraceKernel.FramePtCap
import BraceKernel.SmmuRingLinux
import BraceKernel.FastIpcSmp
import Arm64.Step

set_option autoImplicit false

namespace BraceKernel

private theorem bitvec64_extract_and (a b : BitVec 64) (start len : Nat) :
    BitVec.extractLsb' start len (a &&& b) =
    BitVec.extractLsb' start len a &&& BitVec.extractLsb' start len b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, BitVec.getLsbD_and]

private theorem extract_sanitize_el (raw : BitVec 64) :
    Arm64.ExceptionLevel.fromBits (BitVec.extractLsb' 2 2 (sanitizeUserSpsr raw)) = .el0 := by
  rw [sanitizeUserSpsr, bitvec64_extract_and]
  have hm : BitVec.extractLsb' 2 2 userSpsrSafeMask = 0#2 := by decide
  rw [hm]; simp [Arm64.ExceptionLevel.fromBits]

private theorem extract_sanitize_btype (raw : BitVec 64) :
    BitVec.extractLsb' 10 2 (sanitizeUserSpsr raw) = 0#2 := by
  rw [sanitizeUserSpsr, bitvec64_extract_and]
  have hm : BitVec.extractLsb' 10 2 userSpsrSafeMask = 0#2 := by decide
  rw [hm]; simp

private theorem extract_hardening_el (raw : BitVec 64) :
    Arm64.ExceptionLevel.fromBits (BitVec.extractLsb' 2 2 (sanitizeUserSpsrPreserveHardening raw)) = .el0 := by
  rw [sanitizeUserSpsrPreserveHardening, bitvec64_extract_and]
  have hm : BitVec.extractLsb' 2 2 userSpsrHardeningMask = 0#2 := by decide
  rw [hm]; simp [Arm64.ExceptionLevel.fromBits]

private theorem extract_hardening_btype (raw : BitVec 64) :
    BitVec.extractLsb' 10 2 (sanitizeUserSpsrPreserveHardening raw) = 0#2 := by
  rw [sanitizeUserSpsrPreserveHardening, bitvec64_extract_and]
  have hm : BitVec.extractLsb' 10 2 userSpsrHardeningMask = 0#2 := by decide
  rw [hm]; simp

private theorem extract_asid_shift48 (asid : BitVec 16) :
    BitVec.extractLsb' 48 16 (BitVec.zeroExtend 64 asid <<< 48) = asid := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : ¬(48 + i < 48) := by omega
  have h2 : 48 + i < 64 := by omega
  have h3 : 48 + i - 48 = i := by omega
  simp [hi, h1, h2, h3]

private theorem extract_asid_with_va (asid : BitVec 16) (va : BitVec 64) :
    BitVec.extractLsb' 48 16
      (BitVec.zeroExtend 64 asid <<< 48 ||| ((va >>> 12) &&& 0x00000fffffffffff#64)) = asid := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : ¬(48 + i < 48) := by omega
  have h2 : 48 + i < 64 := by omega
  have h3 : 48 + i - 48 = i := by omega
  have hmask : (0x00000fffffffffff#64 : BitVec 64)[48 + i]'h2 = false := by
    have h44 : 44 ≤ 48 + i := by omega
    have hval : (0x00000fffffffffff#64).toNat < 2 ^ (48 + i) :=
      Nat.lt_of_lt_of_le (by decide : (0x00000fffffffffff#64).toNat < 2 ^ 44)
        (Nat.pow_le_pow_right (by omega) h44)
    rw [BitVec.getElem_eq_testBit_toNat]
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hval]
    rfl
  simp [hi, h1, h2, h3, hmask]

theorem bridge_tlbi_va_roundtrip_page_aligned (asid : BitVec 16) (va : BitVec 64)
    (halign : va &&& 0xfff#64 = 0#64)
    (hcanon : va.getLsbD 55 = false → BitVec.extractLsb' 56 8 va = 0#8)
    (hcanonHi : va.getLsbD 55 = true → BitVec.extractLsb' 56 8 va = 0xff#8) :
    Arm64.tlbiVaFromXt
      (BitVec.zeroExtend 64 asid <<< 48 ||| ((va >>> 12) &&& 0x00000fffffffffff#64)) = va := by
  unfold Arm64.tlbiVaFromXt
  have hlow : ∀ i : Nat, i < 12 → va.getLsbD i = false := by
    intro i hi
    have hb := congrArg (fun x => x.getLsbD i) halign
    have hm : (0xfff#64 : BitVec 64).getLsbD i = true := by
      have : (0xfff#64).toNat = 2 ^ 12 - 1 := by decide
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, this]
      exact Nat.testBit_two_pow_sub_one 12 i |>.trans (by simp [hi])
    simp [BitVec.getLsbD_and, hm] at hb
    exact hb
  have hmid : ∀ i : Nat, 12 ≤ i → i < 56 →
      ((BitVec.zeroExtend 64 (BitVec.extractLsb' 0 44
        (BitVec.zeroExtend 64 asid <<< 48 ||| ((va >>> 12) &&& 0x00000fffffffffff#64)))) <<< 12).getLsbD i =
      va.getLsbD i := by
    intro i hlo hhi
    have hi64 : i < 64 := by omega
    have hsub : i - 12 < 44 := by omega
    have hmask : (0x00000fffffffffff#64 : BitVec 64).getLsbD (i - 12) = true := by
      have : (0x00000fffffffffff#64).toNat = 2 ^ 44 - 1 := by decide
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, this]
      exact Nat.testBit_two_pow_sub_one 44 (i - 12) |>.trans (by simp [hsub])
    have hadd : 12 + (i - 12) = i := by omega
    simp [hi64, show ¬(i < 12) by omega, hsub, show ¬(48 ≤ i - 12) by omega, hmask, hadd]
  have h55 := hmid 55 (by omega) (by omega)
  have hff_lo : ∀ i : Nat, i < 56 → (0xff00000000000000#64 : BitVec 64).getLsbD i = false := by
    intro i hi
    have hdiv : (0xff00000000000000#64 : BitVec 64) = (0xff#64) <<< 56 := by decide
    rw [hdiv, BitVec.getLsbD_shiftLeft]
    simp [hi]
  have hff_hi : ∀ i : Nat, 56 ≤ i → i < 64 → (0xff00000000000000#64 : BitVec 64).getLsbD i = true := by
    intro i hlo hhi
    have hdiv : (0xff00000000000000#64 : BitVec 64) = (0xff#64) <<< 56 := by decide
    have hsub : i - 56 < 8 := by omega
    rw [hdiv, BitVec.getLsbD_shiftLeft]
    simp only [hhi, decide_true, show ¬(i < 56) by omega, Bool.true_and]
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    have : (0xff#64).toNat = 2 ^ 8 - 1 := by decide
    rw [this, Nat.testBit_two_pow_sub_one]
    simp [hsub]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hs : va.getLsbD 55 with
  | false =>
      have hbit55 : ((BitVec.zeroExtend 64 (BitVec.extractLsb' 0 44
        (BitVec.zeroExtend 64 asid <<< 48 ||| ((va >>> 12) &&& 0x00000fffffffffff#64)))) <<< 12).getLsbD 55 = false := by
        rw [h55, hs]
      simp only [hbit55, Bool.false_eq_true, ite_false]
      by_cases hlt12 : i < 12
      · have := hlow i hlt12
        rw [BitVec.getLsbD_eq_getElem hi] at this ⊢
        simp [hi, hlt12, this]
      · by_cases hlt56 : i < 56
        · exact hmid i (by omega) hlt56
        · have hsub : i - 56 < 8 := by omega
          have hv := congrArg (fun x => x.getLsbD (i - 56)) (hcanon hs)
          simp only [BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and,
            show 56 + (i - 56) = i by omega] at hv
          rw [BitVec.getLsbD_eq_getElem hi] at hv ⊢
          simp [hi, hlt12, show ¬(i - 12 < 44) by omega, hv]
  | true =>
      have hbit55 : ((BitVec.zeroExtend 64 (BitVec.extractLsb' 0 44
        (BitVec.zeroExtend 64 asid <<< 48 ||| ((va >>> 12) &&& 0x00000fffffffffff#64)))) <<< 12).getLsbD 55 = true := by
        rw [h55, hs]
      simp only [hbit55, ite_true]
      by_cases hlt12 : i < 12
      · have hlo := hlow i hlt12
        have hfm := hff_lo i (by omega)
        simp only [BitVec.getLsbD_or, hfm, Bool.or_false, hlo]
        simp [hi, hlt12]
      · by_cases hlt56 : i < 56
        · have hfm := hff_lo i hlt56
          simp only [BitVec.getLsbD_or, hfm, Bool.or_false]
          exact hmid i (by omega) hlt56
        · have hsub : i - 56 < 8 := by omega
          have hfm := hff_hi i (by omega) hi
          have hv := congrArg (fun x => x.getLsbD (i - 56)) (hcanonHi hs)
          simp only [BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and,
            show 56 + (i - 56) = i by omega] at hv
          have hff : (0xff#8 : BitVec 8).getLsbD (i - 56) = true := by
            rw [BitVec.getLsbD_eq_getElem hsub, BitVec.getElem_eq_testBit_toNat]
            have : (0xff#8).toNat = 2 ^ 8 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one]
            simp [hsub]
          rw [BitVec.getLsbD_or, hfm, hv, hff]
          simp

theorem bridge_sanitizeUserSpsr_setPStateBits_fields (raw : BitVec 64) :
    let p := Arm64.setPStateBits (sanitizeUserSpsr raw)
    p.el = .el0 ∧
    p.spSel = false ∧
    p.il = false ∧
    p.d = false ∧
    p.a = false ∧
    p.i = false ∧
    p.f = false ∧
    p.btype = 0#2 ∧
    p.pan = false ∧
    p.uao = false ∧
    p.tco = false ∧
    p.ss = false ∧
    p.dit = false ∧
    p.ssbs = false ∧
    p.n = raw.getLsbD 31 ∧
    p.z = raw.getLsbD 30 ∧
    p.c = raw.getLsbD 29 ∧
    p.v = raw.getLsbD 28 := by
  dsimp only [Arm64.setPStateBits]
  refine ⟨extract_sanitize_el raw, ?_, ?_, ?_, ?_, ?_, ?_, extract_sanitize_btype raw,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sanitizeUserSpsr, userSpsrSafeMask]

theorem bridge_sanitizeUserSpsr_execEret_el1 (s : Arm64.ArchState) (raw : BitVec 64)
    (hel : s.pstate.el = .el1)
    (hspsr : Arm64.readSysReg s Arm64.SysRegId.SPSR_EL1 = sanitizeUserSpsr raw) :
    ∃ s' : Arm64.ArchState,
      Arm64.execEret s none = Except.ok (s', none) ∧
      s'.pstate.el = .el0 ∧
      s'.pstate.spSel = false ∧
      s'.pstate.il = false ∧
      s'.pstate.d = false ∧
      s'.pstate.a = false ∧
      s'.pstate.i = false ∧
      s'.pstate.f = false ∧
      s'.pstate.btype = 0#2 ∧
      s'.pstate.pan = false ∧
      s'.pstate.uao = false ∧
      s'.pstate.tco = false ∧
      s'.excl = Arm64.ExclusiveMonitor.clear ∧
      s'.waiting = false ∧
      s'.pc = Arm64.readSysReg s Arm64.SysRegId.ELR_EL1 := by
  have hf := bridge_sanitizeUserSpsr_setPStateBits_fields raw
  obtain ⟨h_el, h_sp, h_il, h_d, h_a, h_i, h_f, h_bt, h_pan, h_uao, h_tco, _, _, _, _, _, _, _⟩ := hf
  have h4 : (sanitizeUserSpsr raw).getLsbD 4 = false := by
    simp [sanitizeUserSpsr, userSpsrSafeMask]
  have h1 : (sanitizeUserSpsr raw).getLsbD 1 = false := by
    simp [sanitizeUserSpsr, userSpsrSafeMask]
  refine ⟨{ s with
      pc := Arm64.readSysReg s Arm64.SysRegId.ELR_EL1
      pstate := Arm64.setPStateBits (sanitizeUserSpsr raw)
      excl := Arm64.ExclusiveMonitor.clear
      waiting := false }, ?_, h_el, h_sp, h_il, h_d, h_a, h_i, h_f, h_bt, h_pan, h_uao, h_tco,
    rfl, rfl, rfl⟩
  simp only [Arm64.execEret, hel, hspsr, h4, h1, h_el, h_sp, Arm64.ExceptionLevel.toNat]
  rfl

theorem bridge_sanitizeUserSpsr_preserves_nzcv_execEret (s : Arm64.ArchState) (raw : BitVec 64)
    (hel : s.pstate.el = .el1)
    (hspsr : Arm64.readSysReg s Arm64.SysRegId.SPSR_EL1 = sanitizeUserSpsr raw) :
    ∃ s' : Arm64.ArchState,
      Arm64.execEret s none = Except.ok (s', none) ∧
      s'.pstate.n = raw.getLsbD 31 ∧
      s'.pstate.z = raw.getLsbD 30 ∧
      s'.pstate.c = raw.getLsbD 29 ∧
      s'.pstate.v = raw.getLsbD 28 := by
  have hf := bridge_sanitizeUserSpsr_setPStateBits_fields raw
  obtain ⟨h_el, h_sp, _, _, _, _, _, _, _, _, _, _, _, _, h_n, h_z, h_c, h_v⟩ := hf
  have h4 : (sanitizeUserSpsr raw).getLsbD 4 = false := by
    simp [sanitizeUserSpsr, userSpsrSafeMask]
  have h1 : (sanitizeUserSpsr raw).getLsbD 1 = false := by
    simp [sanitizeUserSpsr, userSpsrSafeMask]
  refine ⟨{ s with
      pc := Arm64.readSysReg s Arm64.SysRegId.ELR_EL1
      pstate := Arm64.setPStateBits (sanitizeUserSpsr raw)
      excl := Arm64.ExclusiveMonitor.clear
      waiting := false }, ?_, h_n, h_z, h_c, h_v⟩
  simp only [Arm64.execEret, hel, hspsr, h4, h1, h_el, h_sp, Arm64.ExceptionLevel.toNat]
  rfl

theorem bridge_sanitizeUserSpsr_stepPe_eret (st : Arm64.SystemState) (raw : BitVec 64)
    (tr : Arm64.TranslationResult)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : Arm64.isAligned st.pe.pc 4 = true)
    (htr : Arm64.translateVa st st.pe st.pe.pc .exec false = Except.ok tr)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hel : st.pe.pstate.el = .el1)
    (hspsr : Arm64.readSysReg st.pe Arm64.SysRegId.SPSR_EL1 = sanitizeUserSpsr raw)
    (hcode : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId tr.pa = 0xd69f03e0#32) :
    let pe' := (Arm64.stepPe st).pe
    pe'.pstate.el = .el0 ∧
    pe'.pstate.spSel = false ∧
    pe'.pstate.il = false ∧
    pe'.pstate.d = false ∧
    pe'.pstate.a = false ∧
    pe'.pstate.i = false ∧
    pe'.pstate.f = false ∧
    pe'.pstate.btype = 0#2 ∧
    pe'.pstate.pan = false ∧
    pe'.pstate.uao = false ∧
    pe'.pstate.tco = false ∧
    pe'.excl = Arm64.ExclusiveMonitor.clear ∧
    pe'.pc = Arm64.readSysReg st.pe Arm64.SysRegId.ELR_EL1 := by
  have hdec : Arm64.decodeInst 0xd69f03e0#32 = some (.branchSys .eret) := by decide
  let peCleared := { st.pe with pstate := { st.pe.pstate with btype := 0#2 } }
  have helC : peCleared.pstate.el = .el1 := hel
  have hspsrC : Arm64.readSysReg peCleared Arm64.SysRegId.SPSR_EL1 = sanitizeUserSpsr raw := hspsr
  obtain ⟨s', hok, h_el, h_sp, h_il, h_d, h_a, h_i, h_f, h_bt, h_pan, h_uao, h_tco, h_excl, _, h_pc⟩ :=
    bridge_sanitizeUserSpsr_execEret_el1 peCleared raw helC hspsrC
  have hstep : Arm64.stepPe st = { st with pe := s' } := by
    have hpe : ({ st.pe with pstate := { st.pe.pstate with btype := 0#2 } } : Arm64.ArchState) =
        peCleared := rfl
    unfold Arm64.stepPe
    rw [hirq]
    simp only [hil, halign, htr, hcode, hdec, hbtype, Arm64.execBranchSys,
      Arm64.checkIllegalState,
      show ((0#2 : BitVec 2) != 0#2) = false from by decide,
      Bool.false_eq_true, Bool.not_true, Bool.false_and, ↓reduceIte]
    have hok' : Arm64.execEret
        { st.pe with pstate := { st.pe.pstate with il := false, btype := 0#2 } } none =
        Except.ok (s', none) := by
      have heq : ({ st.pe with pstate := { st.pe.pstate with il := false, btype := 0#2 } } : Arm64.ArchState) =
          peCleared := by
        cases hpe' : st.pe with
        | mk gprs sp0 sp1 sp2 sp3 pc ps v z sv pr ff fp fps sr ex m h w =>
            cases ps
            simp_all [peCleared]
      rw [heq]
      exact hok
    rw [hok']
  dsimp only
  rw [hstep]
  exact ⟨h_el, h_sp, h_il, h_d, h_a, h_i, h_f, h_bt, h_pan, h_uao, h_tco, h_excl, h_pc⟩

theorem bridge_sanitizeUserSpsrPreserveHardening_setPStateBits (raw : BitVec 64) :
    let p := Arm64.setPStateBits (sanitizeUserSpsrPreserveHardening raw)
    p.el = .el0 ∧
    p.spSel = false ∧
    p.il = false ∧
    p.d = false ∧
    p.a = false ∧
    p.i = false ∧
    p.f = false ∧
    p.btype = 0#2 ∧
    p.pan = false ∧
    p.uao = false ∧
    p.tco = false ∧
    p.ss = false ∧
    p.dit = raw.getLsbD 24 ∧
    p.ssbs = raw.getLsbD 12 := by
  dsimp only [Arm64.setPStateBits]
  refine ⟨extract_hardening_el raw, ?_, ?_, ?_, ?_, ?_, ?_, extract_hardening_btype raw,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sanitizeUserSpsrPreserveHardening, userSpsrHardeningMask]

theorem bridge_sanitizeUserSpsrPreserveHardening_execEret_el1 (s : Arm64.ArchState) (raw : BitVec 64)
    (hel : s.pstate.el = .el1)
    (hspsr : Arm64.readSysReg s Arm64.SysRegId.SPSR_EL1 = sanitizeUserSpsrPreserveHardening raw) :
    ∃ s' : Arm64.ArchState,
      Arm64.execEret s none = Except.ok (s', none) ∧
      s'.pstate.el = .el0 ∧
      s'.pstate.spSel = false ∧
      s'.pstate.il = false ∧
      s'.pstate.d = false ∧
      s'.pstate.a = false ∧
      s'.pstate.i = false ∧
      s'.pstate.f = false ∧
      s'.pstate.pan = false ∧
      s'.pstate.dit = raw.getLsbD 24 ∧
      s'.pstate.ssbs = raw.getLsbD 12 ∧
      s'.excl = Arm64.ExclusiveMonitor.clear ∧
      s'.pc = Arm64.readSysReg s Arm64.SysRegId.ELR_EL1 := by
  have hf := bridge_sanitizeUserSpsrPreserveHardening_setPStateBits raw
  obtain ⟨h_el, h_sp, h_il, h_d, h_a, h_i, h_f, _, h_pan, _, _, _, h_dit, h_ssbs⟩ := hf
  have h4 : (sanitizeUserSpsrPreserveHardening raw).getLsbD 4 = false := by
    simp [sanitizeUserSpsrPreserveHardening, userSpsrHardeningMask]
  have h1 : (sanitizeUserSpsrPreserveHardening raw).getLsbD 1 = false := by
    simp [sanitizeUserSpsrPreserveHardening, userSpsrHardeningMask]
  refine ⟨{ s with
      pc := Arm64.readSysReg s Arm64.SysRegId.ELR_EL1
      pstate := Arm64.setPStateBits (sanitizeUserSpsrPreserveHardening raw)
      excl := Arm64.ExclusiveMonitor.clear
      waiting := false }, ?_, h_el, h_sp, h_il, h_d, h_a, h_i, h_f, h_pan, h_dit, h_ssbs, rfl, rfl⟩
  simp only [Arm64.execEret, hel, hspsr, h4, h1, h_el, h_sp, Arm64.ExceptionLevel.toNat]
  rfl

theorem bridge_unsanitized_spsr_forged_el2_execEret (s : Arm64.ArchState)
    (hel : s.pstate.el = .el1)
    (hspsr : Arm64.readSysReg s Arm64.SysRegId.SPSR_EL1 = 0x08#64) :
    ∃ s' : Arm64.ArchState,
      Arm64.execEret s none = Except.ok (s', none) ∧
      s'.pstate.il = true ∧
      s'.pstate.el = .el1 ∧
      s'.excl = Arm64.ExclusiveMonitor.clear := by
  refine ⟨{ s with
      pc := Arm64.readSysReg s Arm64.SysRegId.ELR_EL1
      pstate := { Arm64.setPStateBits 0x08#64 with el := s.pstate.el, spSel := s.pstate.spSel, il := true }
      excl := Arm64.ExclusiveMonitor.clear
      waiting := false }, ?_, rfl, hel, rfl⟩
  simp [Arm64.execEret, hel, hspsr, Arm64.setPStateBits, Arm64.ExceptionLevel.fromBits,
    Arm64.ExceptionLevel.toNat]

theorem bridge_unsanitized_spsr_aarch32_m4_sets_il (s : Arm64.ArchState)
    (hel : s.pstate.el = .el1)
    (hspsr : Arm64.readSysReg s Arm64.SysRegId.SPSR_EL1 = 0x10#64) :
    ∃ s' : Arm64.ArchState,
      Arm64.execEret s none = Except.ok (s', none) ∧
      s'.pstate.il = true ∧
      s'.pstate.el = .el1 := by
  refine ⟨{ s with
      pc := Arm64.readSysReg s Arm64.SysRegId.ELR_EL1
      pstate := { Arm64.setPStateBits 0x10#64 with el := s.pstate.el, spSel := s.pstate.spSel, il := true }
      excl := Arm64.ExclusiveMonitor.clear
      waiting := false }, ?_, rfl, hel⟩
  simp [Arm64.execEret, hel, hspsr, Arm64.setPStateBits, Arm64.ExceptionLevel.fromBits,
    Arm64.ExceptionLevel.toNat]

theorem bridge_unsanitized_spsr_el0h_sets_il (s : Arm64.ArchState)
    (hel : s.pstate.el = .el1)
    (hspsr : Arm64.readSysReg s Arm64.SysRegId.SPSR_EL1 = 0x01#64) :
    ∃ s' : Arm64.ArchState,
      Arm64.execEret s none = Except.ok (s', none) ∧
      s'.pstate.il = true ∧
      s'.pstate.el = .el1 := by
  refine ⟨{ s with
      pc := Arm64.readSysReg s Arm64.SysRegId.ELR_EL1
      pstate := { Arm64.setPStateBits 0x01#64 with el := s.pstate.el, spSel := s.pstate.spSel, il := true }
      excl := Arm64.ExclusiveMonitor.clear
      waiting := false }, ?_, rfl, hel⟩
  simp [Arm64.execEret, hel, hspsr, Arm64.setPStateBits, Arm64.ExceptionLevel.fromBits,
    Arm64.ExceptionLevel.toNat]

private def forgedEl2EretState : Arm64.SystemState :=
  let pe0 := Arm64.ArchState.init
  let pe1 := { pe0 with
    pc := 0x1000#64
    pstate := { pe0.pstate with el := .el1, spSel := true, il := false, btype := 0#2, i := true, f := true } }
  let pe2 := Arm64.writeSysReg (Arm64.writeSysReg pe1 Arm64.SysRegId.SPSR_EL1 0x08#64)
    Arm64.SysRegId.ELR_EL1 0x2000#64
  Arm64.SystemState.withCodeWord { pe := pe2 } 0x1000#64 0xd69f03e0#32

theorem bridge_unsanitized_spsr_forged_el2_stepPe_two_steps :
    let st1 := Arm64.stepPe forgedEl2EretState
    let st2 := Arm64.stepPe st1
    st1.pe.pstate.il = true ∧
    st1.pe.pstate.el = .el1 ∧
    st1.pe.pc = 0x2000#64 ∧
    BitVec.extractLsb' 26 6 (Arm64.readSysReg st2.pe Arm64.SysRegId.ESR_EL1) =
      Arm64.ExceptionClass.ecIllegalExec.toBits ∧
    BitVec.extractLsb' 26 6 (Arm64.readSysReg st2.pe Arm64.SysRegId.ESR_EL1) = 0x0e#6 := by
  have hdec : Arm64.decodeInst 0xd69f03e0#32 = some (.branchSys .eret) := by decide
  have hfetch : Arm64.fetchWord32 forgedEl2EretState.caches forgedEl2EretState.vmsaCfg.coreId 0x1000#64 =
      0xd69f03e0#32 := by decide
  have hirq0 : Arm64.pendingIrqFiring forgedEl2EretState = none := rfl
  have halign : Arm64.isAligned 0x1000#64 4 = true := by decide
  have hne_spsr_elr : Arm64.SysRegId.SPSR_EL1 ≠ Arm64.SysRegId.ELR_EL1 := by decide
  have hstep1 : Arm64.stepPe forgedEl2EretState =
      { forgedEl2EretState with
        pe := { forgedEl2EretState.pe with
          pc := 0x2000#64
          pstate := { Arm64.setPStateBits 0x08#64 with el := .el1, spSel := true, il := true }
          excl := Arm64.ExclusiveMonitor.clear
          waiting := false } } := by
    unfold Arm64.stepPe
    rw [hirq0]
    have hpc0 : forgedEl2EretState.pe.pc = 0x1000#64 := rfl
    have hil0 : forgedEl2EretState.pe.pstate.il = false := rfl
    have hbt0 : forgedEl2EretState.pe.pstate.btype = 0#2 := rfl
    have hno_mmu : forgedEl2EretState.vmsaCfg.mmuEnabled = false := rfl
    simp only [hil0, hpc0, halign, hno_mmu, hfetch, hdec, hbt0, Arm64.translateVa,
      Arm64.execBranchSys, Arm64.checkIllegalState, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, ↓reduceIte]
    have hEret : Arm64.execEret
        { forgedEl2EretState.pe with
          pc := 0x1000#64
          pstate := { forgedEl2EretState.pe.pstate with il := false, btype := 0#2 } }
        none =
        Except.ok ({ forgedEl2EretState.pe with
          pc := 0x2000#64
          pstate := { Arm64.setPStateBits 0x08#64 with el := .el1, spSel := true, il := true }
          excl := Arm64.ExclusiveMonitor.clear
          waiting := false }, none) := by
      simp [Arm64.execEret, forgedEl2EretState, Arm64.readSysReg, Arm64.writeSysReg,
        Arm64.SystemState.withCodeWord, hne_spsr_elr, Arm64.setPStateBits,
        Arm64.ExceptionLevel.fromBits, Arm64.ExceptionLevel.toNat]
    simp only [show ((0#2 : BitVec 2) != 0#2) = false from by decide,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun x =>
      match x with
      | Except.ok (pe', none) => { forgedEl2EretState with pe := pe' }
      | Except.ok (pe', some ev) => Arm64.applySysEvent { forgedEl2EretState with pe := pe' } ev
      | Except.error f => { forgedEl2EretState with pe := Arm64.takeException forgedEl2EretState.pe f .sync })
      hEret
  have hil1 : (Arm64.stepPe forgedEl2EretState).pe.pstate.il = true := by rw [hstep1]
  have hel1 : (Arm64.stepPe forgedEl2EretState).pe.pstate.el = .el1 := by rw [hstep1]
  have hpc1 : (Arm64.stepPe forgedEl2EretState).pe.pc = 0x2000#64 := by rw [hstep1]
  have hirq1 : Arm64.pendingIrqFiring (Arm64.stepPe forgedEl2EretState) = none := by
    rw [hstep1]; rfl
  have hec : BitVec.extractLsb' 26 6
      (Arm64.readSysReg (Arm64.stepPe (Arm64.stepPe forgedEl2EretState)).pe Arm64.SysRegId.ESR_EL1) =
      0x0e#6 := Arm64.stepPe_il_sets_ec_0e (Arm64.stepPe forgedEl2EretState) hirq1 hil1 hel1
  refine ⟨hil1, hel1, hpc1, ?_, hec⟩
  simpa [Arm64.ExceptionClass.toBits] using hec

def permsToArm64 (p : PtePerms) : BitVec 2 × Bool × Bool :=
  let ap : BitVec 2 :=
    match p.userAccessible, p.write with
    | false, true  => 0b00#2
    | true,  true  => 0b01#2
    | false, false => 0b10#2
    | true,  false => 0b11#2
  (ap, !p.execEl0, p.userAccessible || !p.execEl1)

theorem bridge_permsToArm64_bits (p : PtePerms) :
    let t := permsToArm64 p
    t.1.getLsbD 0 = p.userAccessible ∧
    t.1.getLsbD 1 = !p.write ∧
    t.2.1 = !p.execEl0 ∧
    t.2.2 = (p.userAccessible || !p.execEl1) := by
  cases hu : p.userAccessible <;> cases hw : p.write <;>
    simp [permsToArm64, hu, hw]

theorem bridge_wxn_checkStage1Permissions_exclusive (ctx : Arm64.AccessCtx)
    (effAp : BitVec 2) (effUxn effPxn : Bool) (level : Nat) (va : BitVec 64)
    (hwxn : ctx.wxn = true) :
    ¬ (Arm64.checkStage1Permissions { ctx with access := .write } effAp effUxn effPxn level va = none ∧
       Arm64.checkStage1Permissions { ctx with access := .exec } effAp effUxn effPxn level va = none) := by
  intro ⟨hw, hx⟩
  unfold Arm64.checkStage1Permissions at hw hx
  dsimp only at hw hx
  by_cases ht : (ctx.el == .el0 || (ctx.el == .el1 && ctx.unprivileged && !ctx.uao)) = true
  · simp only [ht, ↓reduceIte] at hw hx
    cases hel0 : effAp[0] <;> cases hro : effAp[1] <;>
      cases effUxn <;>
      simp [hel0, hro, hwxn] at hw hx
  · simp only [ht, Bool.not_eq_true'] at hw hx
    cases hel23 : (ctx.el == .el2 || ctx.el == .el3) <;>
      cases hro : effAp[1] <;>
      cases effUxn <;> cases effPxn <;>
      simp [hel23, hro, hwxn] at hw hx

theorem bridge_mmu_off_allows_write_and_exec_gap (st : Arm64.SystemState)
    (s : Arm64.ArchState) (va : BitVec 64)
    (hoff : st.vmsaCfg.mmuEnabled = false) :
    (Arm64.translateVa st s va .write false).isOk = true ∧
    (Arm64.translateVa st s va .exec false).isOk = true := by
  simp only [Arm64.translateVa, hoff, Bool.not_false, ↓reduceIte, Except.isOk, Except.toBool]
  exact ⟨trivial, trivial⟩

theorem bridge_wxn_translateVa_tlb_hit_exclusive
    (st : Arm64.SystemState) (s : Arm64.ArchState) (va : BitVec 64) (unpriv : Bool)
    (tcr : Arm64.TcrFields) (e : Arm64.TlbEntry)
    (hmmu : st.vmsaCfg.mmuEnabled = true)
    (hnoconf : st.tlb.conflictFault = false)
    (htcr : Arm64.decodeTcrFields (Arm64.readSysReg s Arm64.SysRegId.TCR_EL1) = some tcr)
    (hwxn : (Arm64.readSysReg s Arm64.SysRegId.SCTLR_EL1).getLsbD 19 = true)
    (hhit : Arm64.tlbLookup st.tlb st.vmsaCfg.vmid
      (if tcr.a1 then BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
       else BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1))
      (Arm64.stripTagIfTbi tcr va) s.pstate.el = some e) :
    ¬ ((∃ trW, Arm64.translateVa st s va .write unpriv = Except.ok trW) ∧
       (∃ trX, Arm64.translateVa st s va .exec unpriv = Except.ok trX)) := by
  intro ⟨⟨trW, hW⟩, ⟨trX, hX⟩⟩
  let curCtxW : Arm64.AccessCtx :=
    { el := s.pstate.el, access := .write, unprivileged := unpriv,
      pan := s.pstate.pan, uao := s.pstate.uao, wxn := true,
      mair := Arm64.readSysReg s Arm64.SysRegId.MAIR_EL1 }
  have hpW : Arm64.checkStage1Permissions curCtxW e.ap e.uxn e.pxn 3 va = none := by
    unfold Arm64.translateVa at hW
    simp only [hmmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoconf, htcr, hwxn, hhit] at hW
    cases hck : Arm64.checkStage1Permissions curCtxW e.ap e.uxn e.pxn 3 va with
    | none => rfl
    | some vf => simp [curCtxW, hck] at hW
  have hpX : Arm64.checkStage1Permissions { curCtxW with access := .exec } e.ap e.uxn e.pxn 3 va = none := by
    unfold Arm64.translateVa at hX
    simp only [hmmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoconf, htcr, hwxn, hhit] at hX
    cases hck : Arm64.checkStage1Permissions { curCtxW with access := .exec } e.ap e.uxn e.pxn 3 va with
    | none => rfl
    | some vf => simp [curCtxW, hck] at hX
  exact bridge_wxn_checkStage1Permissions_exclusive curCtxW e.ap e.uxn e.pxn 3 va rfl ⟨hpW, hpX⟩

theorem bridge_wxn_walkStage1Aux_exclusive
    (readDesc : BitVec 64 → BitVec 64) (g : Arm64.Granule) (maxPaBits : Nat)
    (lpa2 : Bool) (ctx : Arm64.AccessCtx) (va tableBase : BitVec 64)
    (hwxn : ctx.wxn = true) :
    ∀ (fuel level : Nat) (apTbl : BitVec 2) (uxnTbl pxnTbl : Bool) (vaBits : Nat),
      ¬ ((∃ trW, Arm64.walkStage1Aux readDesc g maxPaBits lpa2
            { ctx with access := .write } va tableBase level apTbl uxnTbl pxnTbl vaBits fuel = Except.ok trW) ∧
         (∃ trX, Arm64.walkStage1Aux readDesc g maxPaBits lpa2
            { ctx with access := .exec } va tableBase level apTbl uxnTbl pxnTbl vaBits fuel = Except.ok trX))
  | 0, _, _, _, _, _ => by
      intro ⟨⟨_, hW⟩, _⟩
      simp [Arm64.walkStage1Aux] at hW
  | fuel + 1, level, apTbl, uxnTbl, pxnTbl, vaBits => by
      intro ⟨⟨trW, hW⟩, ⟨trX, hX⟩⟩
      unfold Arm64.walkStage1Aux at hW hX
      dsimp only at hW hX
      split at hW
      · cases hW
      · rename_i hv
        simp only [hv] at hX
        split at hW
        · rename_i htbl
          simp only [htbl, ↓reduceIte] at hX
          split at hW
          · cases hW
          · rename_i hoa
            simp only [hoa] at hX
            exact bridge_wxn_walkStage1Aux_exclusive readDesc g maxPaBits lpa2 ctx va _ hwxn
              fuel (level + 1) _ _ _ vaBits ⟨⟨trW, hW⟩, ⟨trX, hX⟩⟩
        · rename_i hntbl
          simp only [hntbl] at hX
          split at hW
          · rename_i hblk
            simp only [hblk, ↓reduceIte] at hX
            split at hW
            · cases hW
            · rename_i hba
              simp only [hba] at hX
              split at hW
              · cases hW
              · rename_i hoa
                simp only [hoa] at hX
                split at hW
                · cases hW
                · rename_i haf
                  simp only [haf] at hX
                  cases hckW : Arm64.checkStage1Permissions { ctx with access := .write }
                      (Arm64.effectiveAp apTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).ap)
                      (Arm64.effectiveUxn uxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).uxn)
                      (Arm64.effectivePxn pxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).pxn)
                      level va with
                  | some vf => simp [hckW] at hW
                  | none =>
                      cases hckX : Arm64.checkStage1Permissions { ctx with access := .exec }
                          (Arm64.effectiveAp apTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).ap)
                          (Arm64.effectiveUxn uxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).uxn)
                          (Arm64.effectivePxn pxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).pxn)
                          level va with
                      | some vf => simp [hckX] at hX
                      | none =>
                          exact bridge_wxn_checkStage1Permissions_exclusive ctx _ _ _ level va hwxn ⟨hckW, hckX⟩
          · rename_i hnblk
            simp only [hnblk] at hX
            split at hW
            · rename_i hl3
              simp only [hl3, ↓reduceIte] at hX
              split at hW
              · cases hW
              · rename_i hoa
                simp only [hoa] at hX
                split at hW
                · cases hW
                · rename_i haf
                  simp only [haf] at hX
                  cases hckW : Arm64.checkStage1Permissions { ctx with access := .write }
                      (Arm64.effectiveAp apTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).ap)
                      (Arm64.effectiveUxn uxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).uxn)
                      (Arm64.effectivePxn pxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).pxn)
                      3 va with
                  | some vf => simp [hckW] at hW
                  | none =>
                      cases hckX : Arm64.checkStage1Permissions { ctx with access := .exec }
                          (Arm64.effectiveAp apTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).ap)
                          (Arm64.effectiveUxn uxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).uxn)
                          (Arm64.effectivePxn pxnTbl (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).pxn)
                          3 va with
                      | some vf => simp [hckX] at hX
                      | none =>
                          exact bridge_wxn_checkStage1Permissions_exclusive ctx _ _ _ 3 va hwxn ⟨hckW, hckX⟩
            · cases hW

theorem bridge_wxn_walkStage1_exclusive
    (readDesc : BitVec 64 → BitVec 64) (tcr : Arm64.TcrFields)
    (ttbr0 ttbr1 : BitVec 64) (ctx : Arm64.AccessCtx) (va : BitVec 64)
    (hwxn : ctx.wxn = true) :
    ¬ ((∃ trW, Arm64.walkStage1 readDesc tcr ttbr0 ttbr1 { ctx with access := .write } va = Except.ok trW) ∧
       (∃ trX, Arm64.walkStage1 readDesc tcr ttbr0 ttbr1 { ctx with access := .exec } va = Except.ok trX)) := by
  intro ⟨⟨trW, hW⟩, ⟨trX, hX⟩⟩
  unfold Arm64.walkStage1 at hW hX
  dsimp only at hW hX
  by_cases hcan : Arm64.isCanonicalVa tcr va = true
  · simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hW hX
    let upper := Arm64.isUpperVa va
    let epd := if upper then tcr.epd1 else tcr.epd0
    by_cases hepd : epd = true
    · simp [upper, epd, hepd] at hW
    · have hepdf : epd = false := Bool.eq_false_iff.mpr hepd
      simp only [show (if Arm64.isUpperVa va then tcr.epd1 else tcr.epd0) = false from hepdf,
        Bool.false_eq_true, ↓reduceIte] at hW hX
      have hW' : ∃ rW, Arm64.walkStage1Aux readDesc (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0)
          (Arm64.ipsBits tcr.ips) tcr.lpa2 { ctx with access := .write }
          (Arm64.stripTopByte va (if Arm64.isUpperVa va then tcr.tbi1 else tcr.tbi0))
          (Arm64.extractTableBase (if Arm64.isUpperVa va then ttbr1 else ttbr0)
            (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0) (Arm64.ipsBits tcr.ips) tcr.lpa2)
          ((if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
            (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
          0#2 false false (64 - (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
          (4 - (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
            (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) = Except.ok rW := by
        cases hres : Arm64.walkStage1Aux readDesc (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0)
            (Arm64.ipsBits tcr.ips) tcr.lpa2 { ctx with access := .write }
            (Arm64.stripTopByte va (if Arm64.isUpperVa va then tcr.tbi1 else tcr.tbi0))
            (Arm64.extractTableBase (if Arm64.isUpperVa va then ttbr1 else ttbr0)
              (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0) (Arm64.ipsBits tcr.ips) tcr.lpa2)
            ((if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            0#2 false false (64 - (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            (4 - (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) with
        | ok r => exact ⟨r, rfl⟩
        | error f => simp [hres] at hW
      have hX' : ∃ rX, Arm64.walkStage1Aux readDesc (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0)
          (Arm64.ipsBits tcr.ips) tcr.lpa2 { ctx with access := .exec }
          (Arm64.stripTopByte va (if Arm64.isUpperVa va then tcr.tbi1 else tcr.tbi0))
          (Arm64.extractTableBase (if Arm64.isUpperVa va then ttbr1 else ttbr0)
            (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0) (Arm64.ipsBits tcr.ips) tcr.lpa2)
          ((if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
            (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
          0#2 false false (64 - (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
          (4 - (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
            (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) = Except.ok rX := by
        cases hres : Arm64.walkStage1Aux readDesc (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0)
            (Arm64.ipsBits tcr.ips) tcr.lpa2 { ctx with access := .exec }
            (Arm64.stripTopByte va (if Arm64.isUpperVa va then tcr.tbi1 else tcr.tbi0))
            (Arm64.extractTableBase (if Arm64.isUpperVa va then ttbr1 else ttbr0)
              (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0) (Arm64.ipsBits tcr.ips) tcr.lpa2)
            ((if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            0#2 false false (64 - (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat)
            (4 - (if Arm64.isUpperVa va then tcr.tg1 else tcr.tg0).startLevel
              (if Arm64.isUpperVa va then tcr.t1sz else tcr.t0sz).toNat) with
        | ok r => exact ⟨r, rfl⟩
        | error f => simp [hres] at hX
      exact bridge_wxn_walkStage1Aux_exclusive readDesc _ _ _ ctx _ _ hwxn _ _ _ _ _ _
        ⟨hW', hX'⟩
  · have hcanf : Arm64.isCanonicalVa tcr va = false := Bool.eq_false_iff.mpr hcan
    simp [hcanf] at hW

theorem bridge_wxn_translateVa_mmu_on_s1_exclusive
    (st : Arm64.SystemState) (s : Arm64.ArchState) (va : BitVec 64) (unpriv : Bool)
    (hmmu : st.vmsaCfg.mmuEnabled = true)
    (hnoconf : st.tlb.conflictFault = false)
    (hnos2 : st.vmsaCfg.stage2Enabled = false)
    (hwxn : (Arm64.readSysReg s Arm64.SysRegId.SCTLR_EL1).getLsbD 19 = true) :
    ¬ ((∃ trW, Arm64.translateVa st s va .write unpriv = Except.ok trW) ∧
       (∃ trX, Arm64.translateVa st s va .exec unpriv = Except.ok trX)) := by
  intro ⟨⟨trW, hW⟩, ⟨trX, hX⟩⟩
  unfold Arm64.translateVa at hW hX
  simp only [hmmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoconf, hnos2] at hW hX
  cases htcr : Arm64.decodeTcrFields (Arm64.readSysReg s Arm64.SysRegId.TCR_EL1) with
  | none => simp [htcr] at hW
  | some tcr =>
      simp only [htcr, hwxn] at hW hX
      let baseCtx : Arm64.AccessCtx :=
        { el := s.pstate.el, access := .write, unprivileged := unpriv,
          pan := s.pstate.pan, uao := s.pstate.uao, wxn := true,
          mair := Arm64.readSysReg s Arm64.SysRegId.MAIR_EL1 }
      cases hlook : Arm64.tlbLookup st.tlb st.vmsaCfg.vmid
          (if tcr.a1 then BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
           else BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1))
          (Arm64.stripTagIfTbi tcr va) s.pstate.el with
      | some e =>
          simp only [hlook] at hW hX
          cases hckW : Arm64.checkStage1Permissions baseCtx e.ap e.uxn e.pxn 3 va with
          | some vf => simp [baseCtx, hckW] at hW
          | none =>
              cases hckX : Arm64.checkStage1Permissions { baseCtx with access := .exec } e.ap e.uxn e.pxn 3 va with
              | some vf => simp [baseCtx, hckX] at hX
              | none =>
                  exact bridge_wxn_checkStage1Permissions_exclusive baseCtx e.ap e.uxn e.pxn 3 va rfl ⟨hckW, hckX⟩
      | none =>
          simp only [hlook] at hW hX
          have hW' : ∃ rW, Arm64.walkStage1 (st.ptMem 0) tcr
              (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1)
              (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
              { baseCtx with access := .write } va = Except.ok rW := by
            cases hr : Arm64.walkStage1 (st.ptMem 0) tcr
                (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1)
                (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
                { baseCtx with access := .write } va with
            | ok rW => exact ⟨rW, rfl⟩
            | error vf => simp [baseCtx, hr] at hW
          have hX' : ∃ rX, Arm64.walkStage1 (st.ptMem 0) tcr
              (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1)
              (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
              { baseCtx with access := .exec } va = Except.ok rX := by
            cases hr : Arm64.walkStage1 (st.ptMem 0) tcr
                (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1)
                (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
                { baseCtx with access := .exec } va with
            | ok rX => exact ⟨rX, rfl⟩
            | error vf => simp [baseCtx, hr] at hX
          exact bridge_wxn_walkStage1_exclusive (st.ptMem 0) tcr
            (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1)
            (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
            baseCtx va rfl ⟨hW', hX'⟩

theorem bridge_pxn_walkStage1Aux_table_faults
    (readDesc : BitVec 64 → BitVec 64) (g : Arm64.Granule) (maxPaBits : Nat)
    (lpa2 : Bool) (ctx : Arm64.AccessCtx) (va : BitVec 64)
    (hel : ctx.el = .el1) (hunp : ctx.unprivileged = false) (hacc : ctx.access = .exec) :
    ∀ (fuel : Nat) (tableBase : BitVec 64) (level : Nat) (apTbl : BitVec 2)
      (uxnTbl : Bool) (vaBits : Nat),
      ∃ vf : Arm64.VmsaFault,
        Arm64.walkStage1Aux readDesc g maxPaBits lpa2 ctx va tableBase level apTbl uxnTbl true vaBits fuel =
          Except.error vf := by
  intro fuel
  induction fuel with
  | zero =>
      intro tableBase level apTbl uxnTbl vaBits
      exact ⟨_, rfl⟩
  | succ f ih =>
      intro tableBase level apTbl uxnTbl vaBits
      unfold Arm64.walkStage1Aux
      dsimp only
      split
      · exact ⟨_, rfl⟩
      · split
        · split
          · exact ⟨_, rfl⟩
          · have hor : (true || (Arm64.decodeTableAttrs
                (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).pxnTable) = true := rfl
            simp only [hor]
            exact ih _ (level + 1) _ _ vaBits
        · split
          · split
            · exact ⟨_, rfl⟩
            · split
              · exact ⟨_, rfl⟩
              · split
                · exact ⟨_, rfl⟩
                · have heff : Arm64.effectivePxn true
                      (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).pxn = true := by
                    simp [Arm64.effectivePxn]
                  have hck : ∀ ap uxn,
                      Arm64.checkStage1Permissions ctx ap uxn true level va =
                      some { kind := .permission, level := level, stage := 1, isWrite := false, far := va } :=
                    fun ap uxn => by simp [Arm64.checkStage1Permissions, hel, hunp, hacc]
                  simp [heff, hck]
          · split
            · split
              · exact ⟨_, rfl⟩
              · split
                · exact ⟨_, rfl⟩
                · have heff : Arm64.effectivePxn true
                      (Arm64.decodeBlockPageAttrs (readDesc (Arm64.descriptorAddr tableBase va g level vaBits))).pxn = true := by
                    simp [Arm64.effectivePxn]
                  have hck : ∀ ap uxn,
                      Arm64.checkStage1Permissions ctx ap uxn true 3 va =
                      some { kind := .permission, level := 3, stage := 1, isWrite := false, far := va } :=
                    fun ap uxn => by simp [Arm64.checkStage1Permissions, hel, hunp, hacc]
                  simp [heff, hck]
            · exact ⟨_, rfl⟩

theorem bridge_wxnOk_permsToArm64_disjoint (ctx : Arm64.AccessCtx) (p : PtePerms)
    (level : Nat) (va : BitVec 64)
    (hwxn : wxnOk p = true) (hw : p.write = true) (hacc : ctx.access = .exec) :
    let (ap, uxn, pxn) := permsToArm64 p
    (ctx.el = .el0 → Arm64.checkStage1Permissions ctx ap uxn pxn level va ≠ none) ∧
    (ctx.el = .el1 → ctx.unprivileged = false →
      Arm64.checkStage1Permissions ctx ap uxn pxn level va ≠ none) := by
  have ⟨h0, h1⟩ := wxnOk_implies_no_rw_exec p hwxn hw
  have ⟨_, _, huxn, hpxn⟩ := bridge_permsToArm64_bits p
  dsimp only
  refine ⟨fun hel0 => ?_, fun hel1 hunp => ?_⟩
  · simp [Arm64.checkStage1Permissions, hel0, hacc, huxn, h0]
  · simp [Arm64.checkStage1Permissions, hel1, hunp, hacc, hpxn, h1]

theorem bridge_pan_checkStage1Permissions_faults (ctx : Arm64.AccessCtx)
    (effAp : BitVec 2) (effUxn effPxn : Bool) (level : Nat) (va : BitVec 64)
    (hel : ctx.el = .el1)
    (hpan : ctx.pan = true)
    (hunp : ctx.unprivileged = false)
    (huser : effAp.getLsbD 0 = true)
    (hacc : ctx.access = .read ∨ ctx.access = .write) :
    ∃ vf : Arm64.VmsaFault,
      Arm64.checkStage1Permissions ctx effAp effUxn effPxn level va = some vf ∧
      vf.kind = .permission := by
  rcases hacc with hr | hw
  · refine ⟨{ kind := .permission, level := level, stage := 1, isWrite := false, far := va }, ?_, rfl⟩
    simp [Arm64.checkStage1Permissions, hel, hpan, hunp, huser, hr]
  · refine ⟨{ kind := .permission, level := level, stage := 1, isWrite := true, far := va }, ?_, rfl⟩
    simp [Arm64.checkStage1Permissions, hel, hpan, hunp, huser, hw]

theorem bridge_pan_translateVa_tlb_hit_faults
    (st : Arm64.SystemState) (s : Arm64.ArchState) (va : BitVec 64)
    (tcr : Arm64.TcrFields) (e : Arm64.TlbEntry) (access : Arm64.AccessType)
    (hmmu : st.vmsaCfg.mmuEnabled = true)
    (hnoconf : st.tlb.conflictFault = false)
    (htcr : Arm64.decodeTcrFields (Arm64.readSysReg s Arm64.SysRegId.TCR_EL1) = some tcr)
    (hel : s.pstate.el = .el1)
    (hpan : s.pstate.pan = true)
    (huser : e.ap.getLsbD 0 = true)
    (hacc : access = .read ∨ access = .write)
    (hhit : Arm64.tlbLookup st.tlb st.vmsaCfg.vmid
      (if tcr.a1 then BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
       else BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1))
      (Arm64.stripTagIfTbi tcr va) .el1 = some e) :
    ∃ f : Arm64.Fault, Arm64.translateVa st s va access false = Except.error f := by
  let ctx : Arm64.AccessCtx :=
    { el := s.pstate.el, access := access, unprivileged := false,
      pan := s.pstate.pan, uao := s.pstate.uao,
      wxn := (Arm64.readSysReg s Arm64.SysRegId.SCTLR_EL1).getLsbD 19,
      mair := Arm64.readSysReg s Arm64.SysRegId.MAIR_EL1 }
  obtain ⟨vf, hvf, _⟩ := bridge_pan_checkStage1Permissions_faults ctx e.ap e.uxn e.pxn 3 va
    hel hpan rfl huser hacc
  refine ⟨Arm64.vmsaToFault s (access == Arm64.AccessType.exec) vf, ?_⟩
  unfold Arm64.translateVa
  simp only [hmmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoconf, htcr, hel, hhit]
  have hvf' : Arm64.checkStage1Permissions
      { el := Arm64.ExceptionLevel.el1, access := access, unprivileged := false,
        pan := s.pstate.pan, uao := s.pstate.uao,
        wxn := (Arm64.readSysReg s Arm64.SysRegId.SCTLR_EL1).getLsbD 19,
        mair := Arm64.readSysReg s Arm64.SysRegId.MAIR_EL1 } e.ap e.uxn e.pxn 3 va = some vf := by
    simpa [ctx, hel] using hvf
  rw [hvf']

theorem bridge_pxn_checkStage1Permissions_faults (ctx : Arm64.AccessCtx)
    (effAp : BitVec 2) (effUxn : Bool) (level : Nat) (va : BitVec 64)
    (hel : ctx.el = .el1)
    (hunp : ctx.unprivileged = false)
    (hacc : ctx.access = .exec) :
    Arm64.checkStage1Permissions ctx effAp effUxn true level va =
      some { kind := .permission, level := level, stage := 1, isWrite := false, far := va } := by
  simp [Arm64.checkStage1Permissions, hel, hunp, hacc]

theorem bridge_pxn_translateVa_tlb_hit_faults
    (st : Arm64.SystemState) (s : Arm64.ArchState) (va : BitVec 64)
    (tcr : Arm64.TcrFields) (e : Arm64.TlbEntry)
    (hmmu : st.vmsaCfg.mmuEnabled = true)
    (hnoconf : st.tlb.conflictFault = false)
    (htcr : Arm64.decodeTcrFields (Arm64.readSysReg s Arm64.SysRegId.TCR_EL1) = some tcr)
    (hel : s.pstate.el = .el1)
    (hpxn : e.pxn = true)
    (hhit : Arm64.tlbLookup st.tlb st.vmsaCfg.vmid
      (if tcr.a1 then BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR1_EL1)
       else BitVec.extractLsb' 48 16 (Arm64.readSysReg s Arm64.SysRegId.TTBR0_EL1))
      (Arm64.stripTagIfTbi tcr va) .el1 = some e) :
    ∃ f : Arm64.Fault, Arm64.translateVa st s va .exec false = Except.error f := by
  let ctx : Arm64.AccessCtx :=
    { el := s.pstate.el, access := .exec, unprivileged := false,
      pan := s.pstate.pan, uao := s.pstate.uao,
      wxn := (Arm64.readSysReg s Arm64.SysRegId.SCTLR_EL1).getLsbD 19,
      mair := Arm64.readSysReg s Arm64.SysRegId.MAIR_EL1 }
  have hvf : Arm64.checkStage1Permissions ctx e.ap e.uxn e.pxn 3 va =
      some { kind := .permission, level := 3, stage := 1, isWrite := false, far := va } := by
    rw [hpxn]
    exact bridge_pxn_checkStage1Permissions_faults ctx e.ap e.uxn 3 va hel rfl rfl
  refine ⟨Arm64.vmsaToFault s true { kind := .permission, level := 3, stage := 1, isWrite := false, far := va }, ?_⟩
  unfold Arm64.translateVa
  simp only [hmmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoconf, htcr, hel, hhit]
  have hvf' : Arm64.checkStage1Permissions
      { el := Arm64.ExceptionLevel.el1, access := .exec, unprivileged := false,
        pan := s.pstate.pan, uao := s.pstate.uao,
        wxn := (Arm64.readSysReg s Arm64.SysRegId.SCTLR_EL1).getLsbD 19,
        mair := Arm64.readSysReg s Arm64.SysRegId.MAIR_EL1 } e.ap e.uxn e.pxn 3 va =
      some { kind := .permission, level := 3, stage := 1, isWrite := false, far := va } := by
    simpa [ctx, hel] using hvf
  rw [hvf']
  simp

theorem bridge_user_page_pxn_and_pan_combined (wxn : Bool) (p : PtePerms)
    (level : Nat) (va : BitVec 64) (hu : p.userAccessible = true) :
    let (ap, uxn, pxn) := permsToArm64 p
    let baseCtx : Arm64.AccessCtx :=
      { el := .el1, access := Arm64.AccessType.read, unprivileged := false,
        pan := true, uao := false, wxn := wxn, mair := 0#64 }
    permitAccess true wxn p .el1Read = false ∧
    permitAccess true wxn p .el1Write = false ∧
    permitAccess true wxn p .el1Exec = false ∧
    (Arm64.checkStage1Permissions { baseCtx with access := Arm64.AccessType.read } ap uxn pxn level va).isSome = true ∧
    (Arm64.checkStage1Permissions { baseCtx with access := Arm64.AccessType.write } ap uxn pxn level va).isSome = true ∧
    (Arm64.checkStage1Permissions { baseCtx with access := Arm64.AccessType.exec } ap uxn pxn level va).isSome = true := by
  have ⟨hr, hw⟩ := pan_blocks_el1_user_rw wxn p hu
  have hx := pxn_blocks_el1_exec_user_page true wxn p hu
  refine ⟨hr, hw, hx, ?_, ?_, ?_⟩
  · cases hwP : p.write <;> simp [Arm64.checkStage1Permissions, hu]
  · cases hwP : p.write <;> simp [Arm64.checkStage1Permissions, hu]
  · cases hwP : p.write <;> simp [Arm64.checkStage1Permissions, hu]

theorem bridge_pan_wxn_without_pxn_allows_el1_exec_user_ro (level : Nat) (va : BitVec 64) :
    let ctx : Arm64.AccessCtx :=
      { el := .el1, access := .exec, unprivileged := false,
        pan := true, uao := false, wxn := true, mair := 0#64 }
    Arm64.checkStage1Permissions ctx 0b11#2 false false level va = none := by
  simp [Arm64.checkStage1Permissions]

private def sampleWxnPanTlbEntry : Arm64.TlbEntry :=
  { valid := true
    el := .el1
    vmid := 0#16
    asid := 1#16
    global := false
    isLastLevel := true
    vaBase := 0x4000#64
    sizeBytes := 4096
    paBase := 0x80000#64
    ap := 0b01#2
    uxn := false
    pxn := true
    attr := .normalWB }

theorem bridge_wxn_pan_pxn_translateVa_witness :
    let pe0 := Arm64.ArchState.init
    let pe1 := { pe0 with pstate := { pe0.pstate with el := .el1, pan := true } }
    let pe2 := Arm64.writeSysReg pe1 Arm64.SysRegId.SCTLR_EL1 (1#64 <<< 19)
    let pe3 := Arm64.writeSysReg pe2 Arm64.SysRegId.TCR_EL1 (16#64 ||| (16#64 <<< 16))
    let pe4 := Arm64.writeSysReg pe3 Arm64.SysRegId.TTBR0_EL1 (1#64 <<< 48)
    let st : Arm64.SystemState :=
      { pe := pe4
        vmsaCfg := { mmuEnabled := true, stage2Enabled := false, vmid := 0#16, coreId := 0,
                     checkPan := true, isUserPage := fun _ => false, isDevice := fun _ => false }
        tlb := { entries := [sampleWxnPanTlbEntry], conflictFault := false } }
    (Arm64.translateVa st pe4 0x4000#64 .read false).isOk = false ∧
    (Arm64.translateVa st pe4 0x4000#64 .write false).isOk = false ∧
    (Arm64.translateVa st pe4 0x4000#64 .exec false).isOk = false := by
  decide

private theorem tlbLookup_el1_none_of_all_removed (tlb : Arm64.TlbState) (vmid asid : BitVec 16)
    (va : BitVec 64)
    (h : ∀ e ∈ tlb.entries, e.el ≠ .el1 ∨ e.vmid ≠ vmid) :
    Arm64.tlbLookup tlb vmid asid va .el1 = none := by
  unfold Arm64.tlbLookup Arm64.tlbRegimeEl
  rw [List.find?_eq_none]
  intro e he
  rcases h e he with hel | hv
  · have hne : (e.el == .el1) = false := beq_eq_false_iff_ne.mpr hel
    simp [hne]
  · have hne : (e.vmid == vmid) = false := beq_eq_false_iff_ne.mpr hv
    simp [hne]

theorem bridge_dsb_ishst_tlbi_vmalle1is_dsb_ish_drains_and_clears
    (st : Arm64.SystemState) (asid : BitVec 16) (va : BitVec 64) :
    let st1 := Arm64.applySysEvent st (.barrier true .ish .st)
    let st2 := Arm64.applySysEvent st1 (.tlbiOp 0#3 3#4 0#3 0#64)
    let st3 := Arm64.applySysEvent st2 (.barrier true .ish .full)
    let st4 := Arm64.applySysEvent st3 .instSyncBarrier
    st4.caches.storeBuf st.vmsaCfg.coreId = [] ∧
    Arm64.tlbLookup st4.tlb st.vmsaCfg.vmid asid va .el1 = none := by
  have hstep : Arm64.applySysEvent
      (Arm64.applySysEvent
        (Arm64.applySysEvent (Arm64.applySysEvent st (.barrier true .ish .st))
          (.tlbiOp 0#3 3#4 0#3 0#64))
        (.barrier true .ish .full))
      .instSyncBarrier =
      { st with
        tlb := Arm64.tlbiOp st.tlb st.vmsaCfg.vmid .vmalle1is
        caches := Arm64.dmbDrain (Arm64.dmbDrain st.caches st.vmsaCfg.coreId) st.vmsaCfg.coreId } := rfl
  dsimp only
  rw [hstep]
  refine ⟨?_, ?_⟩
  · simp [Arm64.dmbDrain, Arm64.drainStoreBuf]
  · apply tlbLookup_el1_none_of_all_removed
    intro e he
    simp only [Arm64.tlbiOp, List.mem_filter] at he
    have hm := he.2
    unfold Arm64.tlbiMatches at hm
    by_cases hel : e.el = .el1
    · by_cases hv : e.vmid = st.vmsaCfg.vmid
      · simp [hel, hv] at hm
      · exact Or.inr hv
    · exact Or.inl hel

theorem bridge_tlbi_vmalle1is_preserves_el2_el3
    (st : Arm64.SystemState) (e : Arm64.TlbEntry)
    (hmem : e ∈ st.tlb.entries)
    (hhigh : e.el = .el2 ∨ e.el = .el3) :
    let st' := Arm64.applySysEvent st (.tlbiOp 0#3 3#4 0#3 0#64)
    e ∈ st'.tlb.entries := by
  rcases hhigh with h2 | h3
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, Arm64.tlbiMatches, h2, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, Arm64.tlbiMatches, h3, hmem]

theorem bridge_tlbi_vmalle1is_preserves_other_vmid
    (st : Arm64.SystemState) (otherVmid asid : BitVec 16) (va : BitVec 64)
    (hne : otherVmid ≠ st.vmsaCfg.vmid) :
    let st' := Arm64.applySysEvent st (.tlbiOp 0#3 3#4 0#3 0#64)
    Arm64.tlbLookup st'.tlb otherVmid asid va .el1 =
      Arm64.tlbLookup st.tlb otherVmid asid va .el1 := by
  have hfilter : ∀ (xs : List Arm64.TlbEntry),
      (xs.filter (fun e => !Arm64.tlbiMatches st.vmsaCfg.vmid .vmalle1is e)).find?
        (fun e => e.valid && e.el == .el1 && e.vmid == otherVmid && (e.global || e.asid == asid) && Arm64.vaInEntry va e) =
      xs.find?
        (fun e => e.valid && e.el == .el1 && e.vmid == otherVmid && (e.global || e.asid == asid) && Arm64.vaInEntry va e) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons e rest ih =>
      by_cases hmatch : (e.valid && (e.el == .el1) && (e.vmid == otherVmid) && (e.global || e.asid == asid) && Arm64.vaInEntry va e) = true
      · have hvm : e.vmid = otherVmid := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          exact hmatch.1.1.2
        have hkeep : (!Arm64.tlbiMatches st.vmsaCfg.vmid .vmalle1is e) = true := by
          simp [Arm64.tlbiMatches, hvm, hne]
        simp [hkeep, hmatch]
      · by_cases hkeep : (!Arm64.tlbiMatches st.vmsaCfg.vmid .vmalle1is e) = true
        · simp [hkeep, hmatch, ih]
        · simp [hkeep, hmatch, ih]
  simpa [Arm64.applySysEvent, Arm64.tlbLookup, Arm64.tlbRegimeEl, Arm64.tlbiOp] using hfilter st.tlb.entries

theorem bridge_tlbi_aside1is_clears_target_preserves_global_and_other
    (st : Arm64.SystemState) (asid : BitVec 16) (e : Arm64.TlbEntry) :
    let val : BitVec 64 := BitVec.zeroExtend 64 asid <<< 48
    let st' := Arm64.applySysEvent st (.tlbiOp 0#3 3#4 2#3 val)
    (e ∈ st.tlb.entries → e.el = .el1 → e.vmid = st.vmsaCfg.vmid → e.global = false → e.asid = asid →
      e ∉ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.el ≠ .el1 → e ∈ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.global = true → e ∈ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.vmid ≠ st.vmsaCfg.vmid → e ∈ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.asid ≠ asid → e ∈ st'.tlb.entries) := by
  have hext := extract_asid_shift48 asid
  refine ⟨fun _ hel hvm hgl has => ?_, fun hmem hel => ?_, fun hmem hgl => ?_,
    fun hmem hvm => ?_, fun hmem has => ?_⟩
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, Arm64.tlbiMatches, hel, hvm, hgl, has]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, Arm64.tlbiMatches, hel, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, Arm64.tlbiMatches, hgl, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, Arm64.tlbiMatches, hvm, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, Arm64.tlbiMatches, has, hmem]

theorem bridge_tlbi_aside1is_refines_brace_asid
    (s : AsidState) (st : Arm64.SystemState) (a eEpoch : Nat) (e : Arm64.TlbEntry)
    (heEpoch : eEpoch < s.epoch)
    (heEl : e.el = .el1)
    (heVmid : e.vmid = st.vmsaCfg.vmid)
    (heGlobal : e.global = false)
    (heAsid : e.asid = asidToHw a) :
    let val : BitVec 64 := BitVec.zeroExtend 64 (asidToHw a) <<< 48
    let st' := Arm64.applySysEvent st (.tlbiOp 0#3 3#4 2#3 val)
    (tlbiAside1is s a).tlbTags ⟨a, eEpoch⟩ = false ∧
    e ∉ st'.tlb.entries := by
  refine ⟨tlbiAside1is_clears_target_stale s a eEpoch heEpoch, ?_⟩
  have hext := extract_asid_shift48 (asidToHw a)
  simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, Arm64.tlbiMatches, heEl, heVmid, heGlobal, heAsid]

theorem bridge_tlbi_vae1is_clears_matching_non_global
    (st : Arm64.SystemState) (asid : BitVec 16) (va : BitVec 64) (e : Arm64.TlbEntry)
    (hva : Arm64.tlbiVaFromXt (BitVec.zeroExtend 64 asid <<< 48 ||| ((va >>> 12) &&& 0x00000fffffffffff#64)) = va) :
    let val : BitVec 64 := BitVec.zeroExtend 64 asid <<< 48 ||| ((va >>> 12) &&& 0x00000fffffffffff#64)
    let st' := Arm64.applySysEvent st (.tlbiOp 0#3 3#4 1#3 val)
    (e ∈ st.tlb.entries → e.el = .el1 → e.vmid = st.vmsaCfg.vmid → e.global = false → e.asid = asid →
      Arm64.vaInEntry va e = true → e ∉ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.el ≠ .el1 → e ∈ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.global = true → e ∈ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.vmid ≠ st.vmsaCfg.vmid → e ∈ st'.tlb.entries) ∧
    (e ∈ st.tlb.entries → e.asid ≠ asid → e ∈ st'.tlb.entries) := by
  have hext := extract_asid_with_va asid va
  refine ⟨fun _ hel hvm hgl has hvin => ?_, fun hmem hel => ?_, fun hmem hgl => ?_,
    fun hmem hvm => ?_, fun hmem has => ?_⟩
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, hva, Arm64.tlbiMatches, hel, hvm, hgl, has, hvin]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, hva, Arm64.tlbiMatches, hel, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, hva, Arm64.tlbiMatches, hgl, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, hva, Arm64.tlbiMatches, hvm, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, hext, hva, Arm64.tlbiMatches, has, hmem]

theorem bridge_tlbi_vale1is_preserves_global_and_non_last_level
    (st : Arm64.SystemState) (val : BitVec 64) (e : Arm64.TlbEntry)
    (hmem : e ∈ st.tlb.entries)
    (hkeep : e.global = true ∨ e.isLastLevel = false) :
    let st' := Arm64.applySysEvent st (.tlbiOp 0#3 3#4 5#3 val)
    e ∈ st'.tlb.entries := by
  rcases hkeep with hgl | hnl
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, Arm64.tlbiMatches, hgl, hmem]
  · simp [Arm64.applySysEvent, Arm64.tlbiOp, Arm64.tlbiMatches, hnl, hmem]

theorem bridge_tlbi_vmalle1is_asid_rollover_witness :
    let e0 : Arm64.TlbEntry :=
      { valid := true, el := .el1, vmid := 0#16, asid := 1#16, global := false, isLastLevel := true,
        vaBase := 0x4000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB }
    let eEl2 : Arm64.TlbEntry := { e0 with el := .el2 }
    let eOtherVmid : Arm64.TlbEntry := { e0 with vmid := 2#16 }
    let st0 : Arm64.SystemState :=
      { pe := Arm64.ArchState.init
        tlb := { entries := [e0, eEl2, eOtherVmid], conflictFault := false }
        caches := Arm64.cpuWrite Arm64.LineState.empty 0 0x4000#64 0xaa#8 }
    let st1 := Arm64.applySysEvent st0 (.barrier true .ish .st)
    let st2 := Arm64.applySysEvent st1 (.tlbiOp 0#3 3#4 0#3 0#64)
    let st3 := Arm64.applySysEvent st2 (.barrier true .ish .full)
    let st4 := Arm64.applySysEvent st3 .instSyncBarrier
    let asid0 := rolloverEpoch { initAsidState with epoch := initAsidState.maxEpoch - 1 }
    let asid1 := tlbiVmalle1is asid0
    st4.caches.storeBuf 0 = [] ∧
    Arm64.tlbLookup st4.tlb 0#16 1#16 0x4000#64 .el1 = none ∧
    Arm64.tlbLookup st4.tlb 0#16 1#16 0x4000#64 .el2 = some eEl2 ∧
    Arm64.tlbLookup st4.tlb 2#16 1#16 0x4000#64 .el1 = some eOtherVmid ∧
    asid0.flushRequired = true ∧
    asid1.flushRequired = false := by
  decide

def submitSmmuCmds (s : Arm64.SmmuState) (cmds : List Arm64.SmmuCmd) : Arm64.SmmuState :=
  cmds.foldl Arm64.smmuSubmitCmd s

structure SmmuEpochEntry where
  epoch : Nat
  cmd : Arm64.SmmuCmd
deriving DecidableEq, Repr

structure SmmuEpochTracker where
  arm : Arm64.SmmuState
  taggedLog : List SmmuEpochEntry
  cfgiBySid : BitVec 32 → Nat
  tlbiBySid : BitVec 32 → Nat
  atcBySid : BitVec 32 → Nat
  lastSyncEpoch : Nat

def SmmuEpochTracker.init (arm : Arm64.SmmuState) : SmmuEpochTracker :=
  {
    arm := arm
    taggedLog := []
    cfgiBySid := fun _ => 0
    tlbiBySid := fun _ => 0
    atcBySid := fun _ => 0
    lastSyncEpoch := 0
  }

def smmuUpdateSidEpoch (f : BitVec 32 → Nat) (sid : BitVec 32) (ep : Nat) : BitVec 32 → Nat :=
  fun k => if k == sid then ep else f k

def submitSmmuCmdEpoch (t : SmmuEpochTracker) (cmd : Arm64.SmmuCmd) : SmmuEpochTracker :=
  let arm' := Arm64.smmuSubmitCmd t.arm cmd
  let ep := arm'.currentEpoch
  let entry : SmmuEpochEntry := { epoch := ep, cmd := cmd }
  let base := { t with arm := arm', taggedLog := t.taggedLog ++ [entry] }
  match cmd with
  | .cfgiSte sid => { base with cfgiBySid := smmuUpdateSidEpoch t.cfgiBySid sid ep }
  | .tlbiNhVa sid _ => { base with tlbiBySid := smmuUpdateSidEpoch t.tlbiBySid sid ep }
  | .atcInv sid => { base with atcBySid := smmuUpdateSidEpoch t.atcBySid sid ep }
  | .sync => { base with lastSyncEpoch := ep }

def submitSmmuCmdsEpoch (t : SmmuEpochTracker) (cmds : List Arm64.SmmuCmd) : SmmuEpochTracker :=
  cmds.foldl submitSmmuCmdEpoch t

def cmdqScanSidSince (sid : BitVec 32) (hasAts : Bool) (grantEpoch : Nat) :
    List SmmuEpochEntry → Bool → Bool → Bool → Bool
  | [], _, _, _ => false
  | e :: rest, seenCfgi, seenTlbi, seenAtc =>
      if e.epoch < grantEpoch then
        cmdqScanSidSince sid hasAts grantEpoch rest seenCfgi seenTlbi seenAtc
      else
        match e.cmd with
        | .cfgiSte s =>
            cmdqScanSidSince sid hasAts grantEpoch rest (seenCfgi || s == sid) seenTlbi seenAtc
        | .tlbiNhVa s _ =>
            cmdqScanSidSince sid hasAts grantEpoch rest seenCfgi (seenTlbi || s == sid) seenAtc
        | .atcInv s =>
            cmdqScanSidSince sid hasAts grantEpoch rest seenCfgi seenTlbi (seenAtc || s == sid)
        | .sync =>
            if seenCfgi && seenTlbi && (!hasAts || seenAtc) then true
            else cmdqScanSidSince sid hasAts grantEpoch rest seenCfgi seenTlbi seenAtc

def dmaReclaimSafeForSidEpoch (t : SmmuEpochTracker) (sid : BitVec 32) (hasAts : Bool)
    (grantEpoch : Nat) : Bool :=
  let cEp := t.cfgiBySid sid
  let tEp := t.tlbiBySid sid
  let aEp := t.atcBySid sid
  (t.arm.gerror == 0#32) &&
  !t.taggedLog.isEmpty &&
  (cEp ≥ grantEpoch) &&
  (tEp ≥ grantEpoch) &&
  (!hasAts || aEp ≥ grantEpoch) &&
  (t.lastSyncEpoch > max cEp (max tEp (if hasAts then aEp else 0))) &&
  cmdqScanSidSince sid hasAts grantEpoch t.taggedLog false false false

theorem bridge_smmu_epoch_reclaim_rejects_stale_after_regrant
    (t : SmmuEpochTracker) (sid : BitVec 32) (hasAts : Bool) (grantEpoch : Nat)
    (hstale : t.cfgiBySid sid < grantEpoch ∨ t.tlbiBySid sid < grantEpoch ∨
      (hasAts = true ∧ t.atcBySid sid < grantEpoch)) :
    dmaReclaimSafeForSidEpoch t sid hasAts grantEpoch = false := by
  unfold dmaReclaimSafeForSidEpoch
  rcases hstale with hc | ht | ⟨ha, halt⟩
  · have hf : ¬(t.cfgiBySid sid ≥ grantEpoch) := Nat.not_le_of_lt hc
    simp [hf]
  · have hf : ¬(t.tlbiBySid sid ≥ grantEpoch) := Nat.not_le_of_lt ht
    simp [hf]
  · have hf : ¬(t.atcBySid sid ≥ grantEpoch) := Nat.not_le_of_lt halt
    simp [ha, hf]

theorem bridge_smmu_raw_dmaReclaimSafeForSid_stale_cross_grant_vuln :
    let s0 : Arm64.SmmuState :=
      { bypassDisabled := true, gerror := 0#32, steTable := fun _ => none,
        cmdq := [], eventq := [], cfgiEpoch := 0, tlbiEpoch := 0,
        atcInvEpoch := 0, syncEpoch := 0, currentEpoch := 0 }
    let t0 := SmmuEpochTracker.init s0
    let cmds : List Arm64.SmmuCmd := [
      .cfgiSte 7#32, .tlbiNhVa 7#32 0x1000#64, .atcInv 7#32, .sync,
      .cfgiSte 9#32, .tlbiNhVa 9#32 0x2000#64, .atcInv 9#32, .sync
    ]
    let t1 := submitSmmuCmdsEpoch t0 cmds
    let s1 := submitSmmuCmds s0 cmds
    Arm64.dmaReclaimSafeForSid s1 7#32 true 5 = true ∧
    dmaReclaimSafeForSidEpoch t1 7#32 true 5 = false ∧
    dmaReclaimSafeForSidEpoch t1 9#32 true 5 = true := by
  decide

theorem bridge_smmu_epoch_ordered_queue_reclaim_safe
    (t : SmmuEpochTracker) (sid : BitVec 32) (va : BitVec 64) (hasAts : Bool)
    (hge : t.arm.gerror = 0#32)
    (hq : t.taggedLog = [])
    (haq : t.arm.cmdq = [])
    (ht : t.arm.tlbiEpoch = 0)
    (ha : t.arm.atcInvEpoch = 0)
    (hs : t.arm.syncEpoch = 0)
    (hcur : t.arm.currentEpoch = 0) :
    let t' := submitSmmuCmdsEpoch t [.cfgiSte sid, .tlbiNhVa sid va, .atcInv sid, .sync]
    dmaReclaimSafeForSidEpoch t' sid hasAts 1 = true ∧
    Arm64.dmaReclaimSafeForSid t'.arm sid hasAts 1 = true := by
  cases hasAts <;>
    simp [submitSmmuCmdsEpoch, submitSmmuCmdEpoch, Arm64.smmuSubmitCmd,
      smmuUpdateSidEpoch, dmaReclaimSafeForSidEpoch, cmdqScanSidSince,
      Arm64.dmaReclaimSafeForSid, Arm64.cmdqScanSidAccum,
      hge, hq, haq, ht, ha, hs, hcur]

theorem bridge_smmu_epoch_misordered_queue_reclaim_rejected
    (t : SmmuEpochTracker) (sid : BitVec 32) (va : BitVec 64)
    (hge : t.arm.gerror = 0#32)
    (hq : t.taggedLog = [])
    (haq : t.arm.cmdq = [])
    (ht : t.arm.tlbiEpoch = 0)
    (ha : t.arm.atcInvEpoch = 0)
    (hs : t.arm.syncEpoch = 0)
    (hcur : t.arm.currentEpoch = 0) :
    let t' := submitSmmuCmdsEpoch t [.cfgiSte sid, .tlbiNhVa sid va, .sync, .atcInv sid]
    dmaReclaimSafeForSidEpoch t' sid true 1 = false ∧
    Arm64.dmaReclaimSafeForSid t'.arm sid true 1 = false := by
  simp [submitSmmuCmdsEpoch, submitSmmuCmdEpoch, Arm64.smmuSubmitCmd,
    smmuUpdateSidEpoch, dmaReclaimSafeForSidEpoch, cmdqScanSidSince,
    Arm64.dmaReclaimSafeForSid, Arm64.cmdqScanSidAccum,
    hge, hq, haq, ht, ha, hs, hcur]

theorem bridge_smmu_bypass_disabled_missing_ste_rejects
    (s : Arm64.SmmuState) (sid : BitVec 32) (iova : BitVec 64)
    (hbyp : s.bypassDisabled = true)
    (hge : s.gerror = 0#32)
    (hmiss : s.steTable sid = none) :
    Arm64.smmuTranslateDma s sid iova =
      (none, { s with eventq := .cBadSte sid :: s.eventq }) := by
  exact Arm64.smmu_bypass_disabled_blocks_unmapped_dma s sid iova hge hbyp hmiss

theorem bridge_smmu_gerror_rejects_and_matches_brace
    (w : DmaWorld) (s : Arm64.SmmuState) (buf : BufId) (dom : DomainId)
    (sid : BitVec 32) (epoch : Epoch) (gen : Gen) (grantEpoch : Epoch) (iova : BitVec 64)
    (hge : s.gerror = w.smmu.gerror)
    (hnz : w.smmu.gerror ≠ 0#32) :
    dmaAllowed w buf dom sid = false ∧
    submitDma w buf dom sid epoch = none ∧
    dmaReclaimSafe w.smmu sid gen grantEpoch w.quiesced = false ∧
    Arm64.smmuTranslateDma s sid iova =
      (none, { s with eventq := .gerrorHalt sid :: s.eventq }) := by
  have ⟨ha, _, hs, hr⟩ := gerror_halts_dma w buf dom sid epoch gen grantEpoch hnz
  have harm := Arm64.smmu_gerror_halts_dma s sid iova (by rw [hge]; exact hnz)
  exact ⟨ha, hs, hr, harm⟩

theorem bridge_smmu_bypass_disabled_refines_brace_unmapped
    (w : DmaWorld) (s : Arm64.SmmuState) (buf : BufId) (dom : DomainId)
    (sid : BitVec 32) (epoch : Epoch) (iova : BitVec 64)
    (hbypB : w.smmu.bypassDisabled = true)
    (hbypA : s.bypassDisabled = true)
    (hgeA : s.gerror = 0#32)
    (hunmapB : w.smmu.mapped sid = false)
    (hunmapA : s.steTable sid = none) :
    dmaAllowed w buf dom sid = false ∧
    submitDma w buf dom sid epoch = none ∧
    (Arm64.smmuTranslateDma s sid iova).1 = none := by
  have ⟨ha, hs, _⟩ := bypass_disabled_blocks_unmapped w buf dom sid epoch hbypB hunmapB
  have harm := Arm64.smmu_bypass_disabled_blocks_unmapped_dma s sid iova hgeA hbypA hunmapA
  exact ⟨ha, hs, by rw [harm]⟩

theorem bridge_smmu_ordered_queue_reclaim_safe
    (s : Arm64.SmmuState) (sid : BitVec 32) (va : BitVec 64) (hasAts : Bool)
    (hge : s.gerror = 0#32)
    (hq : s.cmdq = [])
    (ht : s.tlbiEpoch = 0)
    (ha : s.atcInvEpoch = 0)
    (hs : s.syncEpoch = 0)
    (hcur : s.currentEpoch = 0) :
    let s' := submitSmmuCmds s [.cfgiSte sid, .tlbiNhVa sid va, .atcInv sid, .sync]
    Arm64.dmaReclaimSafeForSid s' sid hasAts 1 = true := by
  cases hasAts <;>
    simp [submitSmmuCmds, Arm64.smmuSubmitCmd, Arm64.dmaReclaimSafeForSid,
      Arm64.cmdqScanSidAccum, hge, hq, ht, ha, hs, hcur]

theorem bridge_smmu_misordered_queue_reclaim_rejected
    (s : Arm64.SmmuState) (sid : BitVec 32) (va : BitVec 64) (hasAts : Bool)
    (hge : s.gerror = 0#32)
    (hq : s.cmdq = [])
    (ht : s.tlbiEpoch = 0)
    (ha : s.atcInvEpoch = 0)
    (hs : s.syncEpoch = 0)
    (hcur : s.currentEpoch = 0) :
    let s' := submitSmmuCmds s [.cfgiSte sid, .tlbiNhVa sid va, .sync, .atcInv sid]
    Arm64.dmaReclaimSafeForSid s' sid hasAts 1 = false := by
  cases hasAts <;>
    simp [submitSmmuCmds, Arm64.smmuSubmitCmd, Arm64.dmaReclaimSafeForSid,
      Arm64.cmdqScanSidAccum, hge, hq, ht, ha, hs, hcur]

theorem bridge_smmu_ste_config_abort_rejects
    (s : Arm64.SmmuState) (sid : BitVec 32) (iova : BitVec 64) (ste : Arm64.SteEntry)
    (hge : s.gerror = 0#32)
    (hste : s.steTable sid = some ste)
    (hvalid : ste.valid = true)
    (hcfg : ste.config = 0b000#3) :
    Arm64.smmuTranslateDma s sid iova = (none, s) := by
  exact Arm64.smmu_ste_config_abort_blocks_dma s sid iova ste hge hste hvalid hcfg

theorem bridge_smmu_brace_and_arm64_order_agree_witness :
    let s0 : Arm64.SmmuState :=
      { bypassDisabled := true, gerror := 0#32, steTable := fun _ => none,
        cmdq := [], eventq := [], cfgiEpoch := 0, tlbiEpoch := 0,
        atcInvEpoch := 0, syncEpoch := 0, currentEpoch := 0 }
    let tOk := submitSmmuCmdsEpoch (SmmuEpochTracker.init s0)
      [.cfgiSte 7#32, .sync, .tlbiNhVa 7#32 0x1000#64, .atcInv 7#32, .sync]
    let tBad := submitSmmuCmdsEpoch (SmmuEpochTracker.init s0)
      [.cfgiSte 7#32, .tlbiNhVa 7#32 0x1000#64, .sync, .atcInv 7#32]
    let tNoAtc := submitSmmuCmdsEpoch (SmmuEpochTracker.init s0)
      [.cfgiSte 7#32, .sync, .tlbiNhVa 7#32 0x1000#64, .sync]
    dmaReclaimSafeForSidEpoch tOk 7#32 true 1 = true ∧
    dmaReclaimSafeForSidEpoch tBad 7#32 true 1 = false ∧
    dmaReclaimSafeForSidEpoch tNoAtc 7#32 true 1 = false ∧
    dmaReclaimSafeForSidEpoch tOk 9#32 true 1 = false ∧
    atcBeforeSyncInLog [.cfgiSte 1, .tlbiNhAll 1, .atcInv 1, .cmdSync 1] 1 = true ∧
    atcBeforeSyncInLog [.cmdSync 1, .atcInv 1] 1 = false := by
  decide

theorem bridge_smmu_smmuv3_cfgi_sync_tlbi_atc_sync_safe
    (t : SmmuEpochTracker) (sid : BitVec 32) (va : BitVec 64)
    (hge : t.arm.gerror = 0#32)
    (hq : t.taggedLog = [])
    (haq : t.arm.cmdq = [])
    (ht : t.arm.tlbiEpoch = 0)
    (ha : t.arm.atcInvEpoch = 0)
    (hs : t.arm.syncEpoch = 0)
    (hcur : t.arm.currentEpoch = 0) :
    let t' := submitSmmuCmdsEpoch t [.cfgiSte sid, .sync, .tlbiNhVa sid va, .atcInv sid, .sync]
    dmaReclaimSafeForSidEpoch t' sid true 1 = true ∧
    Arm64.dmaReclaimSafeForSid t'.arm sid true 1 = true := by
  simp [submitSmmuCmdsEpoch, submitSmmuCmdEpoch, Arm64.smmuSubmitCmd,
    smmuUpdateSidEpoch, dmaReclaimSafeForSidEpoch, cmdqScanSidSince,
    Arm64.dmaReclaimSafeForSid, Arm64.cmdqScanSidAccum,
    hge, hq, haq, ht, ha, hs, hcur]

theorem bridge_smmu_systemState_bypass_witness :
    let st : Arm64.SystemState := { pe := Arm64.ArchState.init }
    st.smmu.bypassDisabled = true ∧
    (Arm64.smmuTranslateDma st.smmu 7#32 0x2000#64).1 = none ∧
    (Arm64.smmuTranslateDma st.smmu 7#32 0x2000#64).2.eventq = [.cBadSte 7#32] := by
  decide

def guardedGicEoir1 (g : Arm64.GicState) (intId : Nat) : Option Arm64.GicState :=
  if g.rwpPending || decide (intId ≥ 1020) then none
  else some (Arm64.gicWriteEoir1 g intId)

theorem bridge_raw_gicWriteEoir1_ignores_rwpPending_gap :
    let g : Arm64.GicState :=
      { Arm64.GicState.init with
        eoimode := false
        rwpPending := true
        active := fun id => id == 32 }
    (Arm64.gicWriteEoir1 g 32).active 32 = false ∧
    guardedGicEoir1 g 32 = none := by
  decide

theorem bridge_gic_spurious_eoir1_noop (g : Arm64.GicState) (ctx : SupervisorCtx)
    (hid : ctx.intid = 1020 ∨ ctx.intid = 1021 ∨ ctx.intid = 1022 ∨ ctx.intid = 1023) :
    Arm64.gicWriteEoir1 g ctx.intid = g ∧
    Arm64.gicWriteDir g ctx.intid = g ∧
    guardedGicEoir1 g ctx.intid = none ∧
    issueEoi ctx = none := by
  rcases hid with h | h | h | h <;>
    simp [Arm64.gicWriteEoir1, Arm64.gicWriteDir, guardedGicEoir1, issueEoi, eoiAllowed, isSpuriousIntid, h]

theorem bridge_gic_eoir1_rwp_gate_refines_supervisor
    (g : Arm64.GicState) (ctx : SupervisorCtx)
    (hrwp : g.rwpPending = ctx.rwpPending) :
    (g.rwpPending = true → guardedGicEoir1 g ctx.intid = none ∧ issueEoi ctx = none) ∧
    (g.rwpPending = false → ctx.intid < 1020 → g.eoimode = false →
      g.active ctx.intid = true → ctx.state = .irqQuiescedRwpZero →
      (∃ g', guardedGicEoir1 g ctx.intid = some g' ∧ g'.active ctx.intid = false) ∧
      issueEoi ctx = some ctx) := by
  refine ⟨fun h => ?_, fun h0 hlt heoi _ hst => ?_⟩
  · have hb : ctx.rwpPending = true := by rw [← hrwp]; exact h
    exact ⟨by simp [guardedGicEoir1, h], (eoi_rejected_while_rwp_pending ctx hb).2⟩
  · have hb : ctx.rwpPending = false := by rw [← hrwp]; exact h0
    have hns : isSpuriousIntid ctx.intid = false := by
      unfold isSpuriousIntid
      have h1 : ctx.intid ≠ 1020 := by omega
      have h2 : ctx.intid ≠ 1021 := by omega
      have h3 : ctx.intid ≠ 1022 := by omega
      have h4 : ctx.intid ≠ 1023 := by omega
      have h5 : ¬(ctx.intid ≥ 1024) := by omega
      simp [h1, h2, h3, h4, h5]
    have hge : ¬(ctx.intid ≥ 1020) := by omega
    refine ⟨⟨Arm64.gicWriteEoir1 g ctx.intid, ?_, ?_⟩,
      (rwp_zero_enables_eoi ctx hns hb hst).2⟩
    · simp [guardedGicEoir1, h0, hge]
    · simp [Arm64.gicWriteEoir1, hge, heoi]

theorem bridge_gic_dsb_sy_and_rwp_clear_enables_eoi
    (st : Arm64.SystemState) (intId : Nat)
    (hlt : intId < 1020) (heoi : st.gic.eoimode = false)
    (hact : st.gic.active intId = true) :
    let st1 := Arm64.applySysEvent st (.barrier true .sy .full)
    let g2 := Arm64.gicPollRwpClear st1.gic
    st1.caches.storeBuf st.vmsaCfg.coreId = [] ∧
    st1.gic = st.gic ∧
    g2.rwpPending = false ∧
    g2.active intId = true ∧
    ∃ g3, guardedGicEoir1 g2 intId = some g3 ∧ g3.active intId = false := by
  have hge : ¬(intId ≥ 1020) := by omega
  have hstep : Arm64.applySysEvent st (.barrier true .sy .full) =
      { st with
        gic := Arm64.gicDsbSy st.gic
        caches := Arm64.dmbDrain st.caches st.vmsaCfg.coreId } := rfl
  dsimp only
  rw [hstep]
  refine ⟨?_, rfl, rfl, hact,
    Arm64.gicWriteEoir1 (Arm64.gicPollRwpClear (Arm64.gicDsbSy st.gic)) intId, ?_, ?_⟩
  · simp [Arm64.dmbDrain, Arm64.drainStoreBuf]
  · simp [guardedGicEoir1, Arm64.gicPollRwpClear, hge]
  · simp [Arm64.gicWriteEoir1, Arm64.gicPollRwpClear, Arm64.gicDsbSy, hge, heoi]

theorem bridge_gic_split_eoi_requires_dir_for_active_intid
    (g : Arm64.GicState) (intId : Nat)
    (heoi : g.eoimode = true) (hact : g.active intId = true) (hvalid : intId < 1020) :
    (Arm64.gicWriteEoir1 g intId).active intId = true ∧
    (Arm64.gicWriteDir (Arm64.gicWriteEoir1 g intId) intId).active intId = false := by
  exact Arm64.gic_split_eoi_requires_dir g intId heoi hact hvalid

theorem bridge_gic_mask_spi_disables_pendingIrqFiring
    (st : Arm64.SystemState) (spiId : Nat)
    (hpirq : st.pendingIrq = some spiId)
    (hnofiq : st.pendingFiq = none) :
    let st' := { st with gic := Arm64.gicWriteIcenabler st.gic spiId }
    st'.gic.enabled spiId = false ∧
    st'.gic.rwpPending = true ∧
    Arm64.pendingIrqFiring st' = none := by
  dsimp only
  refine ⟨?_, rfl, ?_⟩
  · simp [Arm64.gicWriteIcenabler]
  · simp [Arm64.pendingIrqFiring, hpirq, hnofiq, Arm64.gicCanAck, Arm64.gicWriteIcenabler]

theorem bridge_gic_mask_spi_quiesced_sequence
    (st : Arm64.SystemState) (spiId : Nat)
    (hpirq : st.pendingIrq = some spiId)
    (hnofiq : st.pendingFiq = none) :
    let st1 := { st with gic := Arm64.gicWriteIcenabler st.gic spiId }
    let st2 := Arm64.applySysEvent st1 (.barrier true .sy .full)
    let st3 := { st2 with gic := Arm64.gicPollRwpClear st2.gic }
    let st4 := Arm64.applySysEvent st3 .instSyncBarrier
    st1.gic.rwpPending = true ∧
    st4.caches.storeBuf st.vmsaCfg.coreId = [] ∧
    st4.gic.enabled spiId = false ∧
    st4.gic.rwpPending = false ∧
    Arm64.pendingIrqFiring st4 = none := by
  dsimp only
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · simp [Arm64.applySysEvent, Arm64.dmbDrain, Arm64.drainStoreBuf]
  · simp [Arm64.applySysEvent, Arm64.gicPollRwpClear, Arm64.gicDsbSy, Arm64.gicWriteIcenabler]
  · simp [Arm64.pendingIrqFiring, Arm64.applySysEvent, Arm64.gicPollRwpClear, Arm64.gicDsbSy,
      hpirq, hnofiq, Arm64.gicCanAck, Arm64.gicWriteIcenabler]

theorem bridge_gic_spurious_1023_never_fires
    (st : Arm64.SystemState)
    (hpirq : st.pendingIrq = some 1023)
    (hnofiq : st.pendingFiq = none) :
    Arm64.pendingIrqFiring st = none := by
  simp [Arm64.pendingIrqFiring, hpirq, hnofiq, Arm64.gicCanAck]

theorem bridge_gic_mask_spi_stepPe_executes_instead_of_preempt :
    let g0 : Arm64.GicState :=
      { Arm64.GicState.init with
        enabled := fun id => id == 32
        pending := fun id => id == 32
        priority := fun _ => 0x10#8
        pmr := 0xff#8 }
    let pe0 := { Arm64.ArchState.init with
      pc := 0#64
      pstate := { Arm64.PState.default with el := .el1, i := false, f := true, il := false, btype := 0#2 } }
    let st0 := Arm64.SystemState.withCodeWord
      { pe := pe0, gic := g0, pendingIrq := some 32, pendingFiq := none } 0#64 0xd503201f#32
    let stMasked := { st0 with gic := Arm64.gicWriteIcenabler st0.gic 32 }
    Arm64.pendingIrqFiring st0 = some (.irq, 32) ∧
    Arm64.pendingIrqFiring stMasked = none ∧
    (Arm64.stepPe stMasked).pe.pc = 4#64 ∧
    (Arm64.stepPe st0).gic.active 32 = true := by
  let g0 : Arm64.GicState :=
    { Arm64.GicState.init with
      enabled := fun id => id == 32
      pending := fun id => id == 32
      priority := fun _ => 0x10#8
      pmr := 0xff#8 }
  let pe0 := { Arm64.ArchState.init with
    pc := 0#64
    pstate := { Arm64.PState.default with el := .el1, i := false, f := true, il := false, btype := 0#2 } }
  let st0 := Arm64.SystemState.withCodeWord
    { pe := pe0, gic := g0, pendingIrq := some 32, pendingFiq := none } 0#64 0xd503201f#32
  let stMasked := { st0 with gic := Arm64.gicWriteIcenabler st0.gic 32 }
  have hcan0 : Arm64.gicCanAck g0 32 = true := by decide
  have hfire0 : Arm64.pendingIrqFiring st0 = some (.irq, 32) := by
    simp [st0, pe0, Arm64.pendingIrqFiring, Arm64.SystemState.withCodeWord, hcan0]
  have hmasked : Arm64.pendingIrqFiring stMasked = none := by
    simp [stMasked, st0, Arm64.pendingIrqFiring, Arm64.SystemState.withCodeWord,
      Arm64.gicCanAck, Arm64.gicWriteIcenabler]
  have hdec : Arm64.decodeInst 0xd503201f#32 = some (.branchSys .nop) := by decide
  have hfetch : Arm64.fetchWord32 stMasked.caches stMasked.vmsaCfg.coreId 0#64 = 0xd503201f#32 := by decide
  have hpc : stMasked.pe.pc = 0#64 := rfl
  have hil : stMasked.pe.pstate.il = false := rfl
  have hbt : stMasked.pe.pstate.btype = 0#2 := rfl
  have hno_mmu : stMasked.vmsaCfg.mmuEnabled = false := rfl
  have halign : Arm64.isAligned 0#64 4 = true := by decide
  have hstepMasked : Arm64.stepPe stMasked = { stMasked with pe := { stMasked.pe with pc := 4#64 } } := by
    unfold Arm64.stepPe
    rw [hmasked]
    simp only [hil, hpc, halign, hno_mmu, hfetch, hdec, hbt, Arm64.translateVa,
      Arm64.execBranchSys, Arm64.checkIllegalState, Bool.false_eq_true, Bool.not_true,
      Bool.not_false, show ((0#2 : BitVec 2) != 0#2) = false from by decide,
      Bool.false_and, ↓reduceIte]
    rfl
  refine ⟨hfire0, hmasked, ?_, ?_⟩
  · rw [hstepMasked]
  · unfold Arm64.stepPe
    rw [hfire0]
    have hg0 : st0.gic = g0 := rfl
    rw [hg0]
    simp [Arm64.gicAckIar1, hcan0]

theorem bridge_publishProdHeadFixed_dma_visible
    (s : Arm64.LineState) (core : Nat) (headAddr : BitVec 64) (nextHead : BitVec 8) :
    Arm64.dmaReadDram (Arm64.publishProdHeadFixed s core headAddr nextHead) headAddr = nextHead := by
  exact Arm64.noncoherent_dma_new_head_if_clean_after_store s core headAddr nextHead

theorem bridge_publishProdHeadBuggy_stale_witness :
    let s0 : Arm64.LineState :=
      { Arm64.LineState.empty with
        dram := fun a => if a == 0x3000#64 then 0x05#8 else 0#8
        dcache := fun c a => if c == 0 && a == 0x3000#64 then some (0x07#8, true) else none
        dirtyOwner := fun a => if a == 0x3000#64 then some 0 else none }
    Arm64.dmaReadDram (Arm64.publishProdHeadBuggy s0 0 0x3000#64 0x08#8) 0x3000#64 = 0x07#8 ∧
    Arm64.dmaReadDram (Arm64.publishProdHeadFixed s0 0 0x3000#64 0x08#8) 0x3000#64 = 0x08#8 := by
  decide

private theorem lookupStoreBuf_none_of_forall (addr : BitVec 64) (sb : List (BitVec 64 × BitVec 8))
    (h : ∀ p ∈ sb, p.1 ≠ addr) :
    Arm64.lookupStoreBuf addr sb = none := by
  induction sb with
  | nil => rfl
  | cons p rest ih =>
    have hne : (p.1 == addr) = false := beq_eq_false_iff_ne.mpr (h p (List.mem_cons_self ..))
    simp [Arm64.lookupStoreBuf, hne]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

private theorem drainLineStoreBuf_noop_of_disjoint (s : Arm64.LineState) (core : Nat)
    (addr : BitVec 64)
    (hsb : ∀ p ∈ s.storeBuf core, Arm64.sameCacheLine p.1 addr = false) :
    Arm64.drainLineStoreBuf s core addr = s := by
  have hmatch : (s.storeBuf core).filter (fun p => Arm64.sameCacheLine p.1 addr) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [hsb p hp]
  have hrem : (s.storeBuf core).filter (fun p => !Arm64.sameCacheLine p.1 addr) = s.storeBuf core := by
    rw [List.filter_eq_self]
    intro p hp
    simp [hsb p hp]
  cases s with
  | mk dram pou dcache dirtyOwner icache storeBuf =>
    dsimp [Arm64.drainLineStoreBuf]
    rw [hmatch, hrem]
    simp only [List.reverse_nil, Arm64.applyStoreWrites, Arm64.applyDirtyOwners]
    congr
    funext c
    split <;> simp_all

private theorem aligned4_cache_line_and_distinct (pa : BitVec 64)
    (halign : Arm64.isAligned pa 4 = true) :
    Arm64.sameCacheLine (pa + 1#64) pa = true ∧
    Arm64.sameCacheLine (pa + 2#64) pa = true ∧
    Arm64.sameCacheLine (pa + 3#64) pa = true ∧
    pa ≠ pa + 1#64 ∧ pa ≠ pa + 2#64 ∧ pa ≠ pa + 3#64 ∧
    pa + 1#64 ≠ pa + 2#64 ∧ pa + 1#64 ≠ pa + 3#64 ∧
    pa + 2#64 ≠ pa + 3#64 := by
  unfold Arm64.isAligned at halign
  simp only [show ¬(4 ≤ 1) by omega, ite_false, beq_iff_eq] at halign
  have hlt : pa.toNat < 2 ^ 64 := pa.isLt
  have hmod64 : pa.toNat % 64 ≤ 60 := by omega
  have hadd1 : (pa + 1#64).toNat = pa.toNat + 1 := by
    rw [BitVec.toNat_add]; change (pa.toNat + 1) % 2 ^ 64 = pa.toNat + 1; omega
  have hadd2 : (pa + 2#64).toNat = pa.toNat + 2 := by
    rw [BitVec.toNat_add]; change (pa.toNat + 2) % 2 ^ 64 = pa.toNat + 2; omega
  have hadd3 : (pa + 3#64).toNat = pa.toNat + 3 := by
    rw [BitVec.toNat_add]; change (pa.toNat + 3) % 2 ^ 64 = pa.toNat + 3; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Arm64.sameCacheLine Arm64.cacheLineSize; rw [hadd1]; simp; omega
  · unfold Arm64.sameCacheLine Arm64.cacheLineSize; rw [hadd2]; simp; omega
  · unfold Arm64.sameCacheLine Arm64.cacheLineSize; rw [hadd3]; simp; omega
  · intro heq; have := congrArg BitVec.toNat heq; omega
  · intro heq; have := congrArg BitVec.toNat heq; omega
  · intro heq; have := congrArg BitVec.toNat heq; omega
  · intro heq; have := congrArg BitVec.toNat heq; omega
  · intro heq; have := congrArg BitVec.toNat heq; omega
  · intro heq; have := congrArg BitVec.toNat heq; omega

theorem bridge_dcCivac_after_dmaWriteDram_cpu_visible
    (s : Arm64.LineState) (core : Nat) (addr : BitVec 64) (val : BitVec 8)
    (hsb : ∀ p ∈ s.storeBuf core, Arm64.sameCacheLine p.1 addr = false)
    (hclean : ∀ v, s.dcache ((s.dirtyOwner addr).getD core) addr ≠ some (v, true)) :
    Arm64.cpuRead (Arm64.dcCivac (Arm64.dmaWriteDram s addr val) core addr) core addr = val := by
  let s1 := Arm64.dmaWriteDram s addr val
  have hnoop : Arm64.drainLineStoreBuf s1 core addr = s1 :=
    drainLineStoreBuf_noop_of_disjoint s1 core addr hsb
  have hlook : Arm64.lookupStoreBuf addr (s1.storeBuf core) = none := by
    apply lookupStoreBuf_none_of_forall
    intro p hp heq
    have := hsb p hp
    simp [heq, Arm64.sameCacheLine] at this
  have hdram : Arm64.cleanByteToDram s1 core addr = val := by
    unfold Arm64.cleanByteToDram
    cases hd : s1.dcache ((s1.dirtyOwner addr).getD core) addr with
    | none => simp [s1, Arm64.dmaWriteDram]
    | some pair =>
      cases pair with
      | mk v dirty =>
        cases dirty
        · simp [s1, Arm64.dmaWriteDram]
        · exact absurd hd (hclean v)
  have hsame : Arm64.sameCacheLine addr addr = true := by simp [Arm64.sameCacheLine]
  change Arm64.cpuRead (Arm64.dcCivac s1 core addr) core addr = val
  unfold Arm64.dcCivac Arm64.dcCvac
  rw [hnoop]
  dsimp only
  rw [hnoop]
  simp only [Arm64.cpuRead, hlook, hsame, Bool.true_and, Bool.true_or, beq_self_eq_true, ↓reduceIte]
  exact hdram

theorem bridge_dcCivac_dma_rx_concrete_witness :
    let s0 : Arm64.LineState :=
      { Arm64.LineState.empty with
        dram := fun a => if a == 0x2000#64 then 0x11#8 else 0#8
        dcache := fun c a => if c == 0 && a == 0x2000#64 then some (0x11#8, false) else none }
    let s1 := Arm64.dmaWriteDram s0 0x2000#64 0x99#8
    let s2 := Arm64.dcCivac s1 0 0x2000#64
    Arm64.cpuRead s1 0 0x2000#64 = 0x11#8 ∧
    Arm64.cpuRead s2 0 0x2000#64 = 0x99#8 := by
  exact Arm64.dc_civac_enables_dma_rx_witness

private theorem applyStoreWrites_append (d : Nat → BitVec 64 → Option (BitVec 8 × Bool))
    (core : Nat) (xs ys : List (BitVec 64 × BitVec 8)) :
    ∀ c a, Arm64.applyStoreWrites d core (xs ++ ys) c a =
           Arm64.applyStoreWrites (Arm64.applyStoreWrites d core xs) core ys c a := by
  induction xs generalizing d with
  | nil => intro c a; rfl
  | cons x rest ih =>
    intro c a
    exact ih _ c a

private theorem applyDirtyOwners_append (own : BitVec 64 → Option Nat)
    (core : Nat) (xs ys : List (BitVec 64 × BitVec 8)) :
    ∀ a, Arm64.applyDirtyOwners own core (xs ++ ys) a =
         Arm64.applyDirtyOwners (Arm64.applyDirtyOwners own core xs) core ys a := by
  induction xs generalizing own with
  | nil => intro a; rfl
  | cons x rest ih =>
    intro a
    exact ih _ a

private theorem stlrByte_eq_self_at (s : Arm64.LineState) (core : Nat)
    (addr : BitVec 64) (val : BitVec 8) :
    (Arm64.stlrByte s core addr val).dcache core addr = some (val, true) ∧
    (Arm64.stlrByte s core addr val).dirtyOwner addr = some core ∧
    (Arm64.stlrByte s core addr val).storeBuf core = [] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Arm64.stlrByte Arm64.drainStoreBuf Arm64.cpuWrite
    simp only [beq_self_eq_true, ↓reduceIte, List.reverse_cons]
    rw [applyStoreWrites_append]
    simp [Arm64.applyStoreWrites]
  · unfold Arm64.stlrByte Arm64.drainStoreBuf Arm64.cpuWrite
    simp only [beq_self_eq_true, ↓reduceIte, List.reverse_cons]
    rw [applyDirtyOwners_append]
    simp [Arm64.applyDirtyOwners]
  · simp [Arm64.stlrByte, Arm64.drainStoreBuf, Arm64.cpuWrite]

private theorem stlrByte_preserves_other_addr (s : Arm64.LineState) (core : Nat)
    (a b : BitVec 64) (val : BitVec 8) (hne : a ≠ b)
    (hsb : s.storeBuf core = []) :
    (Arm64.stlrByte s core b val).dcache core a = s.dcache core a ∧
    (Arm64.stlrByte s core b val).dirtyOwner a = s.dirtyOwner a ∧
    (Arm64.stlrByte s core b val).storeBuf core = [] := by
  simp [Arm64.stlrByte, Arm64.drainStoreBuf, Arm64.cpuWrite, hsb,
    Arm64.applyStoreWrites, Arm64.applyDirtyOwners, hne]

private theorem bitvec_concat4_extract (w : BitVec 32) :
    BitVec.extractLsb' 24 8 w ++ BitVec.extractLsb' 16 8 w ++
    BitVec.extractLsb' 8 8 w ++ BitVec.extractLsb' 0 8 w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i < 16
    · have hlt : i - 8 < 8 := by omega
      have heq : 8 + (i - 8) = i := by omega
      simp [h1, hlt, heq]
    · by_cases h3 : i < 24
      · have hlt1 : ¬(i - 8 < 8) := by omega
        have hlt2 : i - 8 - 8 < 8 := by omega
        have heq : 16 + (i - 8 - 8) = i := by omega
        simp [h1, hlt1, hlt2, heq]
      · have hlt1 : ¬(i - 8 < 8) := by omega
        have hlt2 : ¬(i - 8 - 8 < 8) := by omega
        have hlt3 : i - 8 - 8 - 8 < 8 := by omega
        have heq : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [h1, hlt1, hlt2, hlt3, heq]

theorem bridge_dcCvau_icIvau_fetchWord32_visible
    (s : Arm64.LineState) (core : Nat) (pa : BitVec 64) (w : BitVec 32)
    (halign : Arm64.isAligned pa 4 = true) :
    let s1 := Arm64.stlrByte s core pa (BitVec.extractLsb' 0 8 w)
    let s2 := Arm64.stlrByte s1 core (pa + 1#64) (BitVec.extractLsb' 8 8 w)
    let s3 := Arm64.stlrByte s2 core (pa + 2#64) (BitVec.extractLsb' 16 8 w)
    let s4 := Arm64.stlrByte s3 core (pa + 3#64) (BitVec.extractLsb' 24 8 w)
    let sDc := Arm64.dmbDrain (Arm64.dcCvau s4 core pa) core
    let sSync := Arm64.dmbDrain (Arm64.icIvau sDc core pa) core
    Arm64.fetchWord32 sSync core pa = w := by
  obtain ⟨hsame1, hsame2, hsame3, hne01, hne02, hne03, hne12, hne13, hne23⟩ :=
    aligned4_cache_line_and_distinct pa halign
  dsimp only
  let s1 := Arm64.stlrByte s core pa (BitVec.extractLsb' 0 8 w)
  let s2 := Arm64.stlrByte s1 core (pa + 1#64) (BitVec.extractLsb' 8 8 w)
  let s3 := Arm64.stlrByte s2 core (pa + 2#64) (BitVec.extractLsb' 16 8 w)
  let s4 := Arm64.stlrByte s3 core (pa + 3#64) (BitVec.extractLsb' 24 8 w)
  obtain ⟨hd1, ho1, hsb1⟩ := stlrByte_eq_self_at s core pa (BitVec.extractLsb' 0 8 w)
  obtain ⟨hd2, ho2, hsb2⟩ := stlrByte_eq_self_at s1 core (pa + 1#64) (BitVec.extractLsb' 8 8 w)
  obtain ⟨hd3, ho3, hsb3⟩ := stlrByte_eq_self_at s2 core (pa + 2#64) (BitVec.extractLsb' 16 8 w)
  obtain ⟨hd4, ho4, hsb4⟩ := stlrByte_eq_self_at s3 core (pa + 3#64) (BitVec.extractLsb' 24 8 w)
  have h1_2 := stlrByte_preserves_other_addr s1 core pa (pa + 1#64) (BitVec.extractLsb' 8 8 w) hne01 hsb1
  have h1_3 := stlrByte_preserves_other_addr s2 core pa (pa + 2#64) (BitVec.extractLsb' 16 8 w) hne02 hsb2
  have h1_4 := stlrByte_preserves_other_addr s3 core pa (pa + 3#64) (BitVec.extractLsb' 24 8 w) hne03 hsb3
  have h2_3 := stlrByte_preserves_other_addr s2 core (pa + 1#64) (pa + 2#64) (BitVec.extractLsb' 16 8 w) hne12 hsb2
  have h2_4 := stlrByte_preserves_other_addr s3 core (pa + 1#64) (pa + 3#64) (BitVec.extractLsb' 24 8 w) hne13 hsb3
  have h3_4 := stlrByte_preserves_other_addr s3 core (pa + 2#64) (pa + 3#64) (BitVec.extractLsb' 24 8 w) hne23 hsb3
  have hd_p0 : s4.dcache core pa = some (BitVec.extractLsb' 0 8 w, true) := by
    change (Arm64.stlrByte s3 core (pa + 3#64) _).dcache core pa = _
    rw [h1_4.1, h1_3.1, h1_2.1, hd1]
  have ho_p0 : s4.dirtyOwner pa = some core := by
    change (Arm64.stlrByte s3 core (pa + 3#64) _).dirtyOwner pa = _
    rw [h1_4.2.1, h1_3.2.1, h1_2.2.1, ho1]
  have hd_p1 : s4.dcache core (pa + 1#64) = some (BitVec.extractLsb' 8 8 w, true) := by
    change (Arm64.stlrByte s3 core (pa + 3#64) _).dcache core (pa + 1#64) = _
    rw [h2_4.1, h2_3.1, hd2]
  have ho_p1 : s4.dirtyOwner (pa + 1#64) = some core := by
    change (Arm64.stlrByte s3 core (pa + 3#64) _).dirtyOwner (pa + 1#64) = _
    rw [h2_4.2.1, h2_3.2.1, ho2]
  have hd_p2 : s4.dcache core (pa + 2#64) = some (BitVec.extractLsb' 16 8 w, true) := by
    change (Arm64.stlrByte s3 core (pa + 3#64) _).dcache core (pa + 2#64) = _
    rw [h3_4.1, hd3]
  have ho_p2 : s4.dirtyOwner (pa + 2#64) = some core := by
    change (Arm64.stlrByte s3 core (pa + 3#64) _).dirtyOwner (pa + 2#64) = _
    rw [h3_4.2.1, ho3]
  have hnoop : Arm64.drainLineStoreBuf s4 core pa = s4 :=
    drainLineStoreBuf_noop_of_disjoint s4 core pa (by simp [s4, hsb4])
  have hsb_dc : (Arm64.dcCvau s4 core pa).storeBuf core = [] := by
    simp [Arm64.dcCvau, hnoop, s4, hsb4]
  have hdmb_noop : ∀ (x : Arm64.LineState), x.storeBuf core = [] → Arm64.dmbDrain x core = x := by
    intro x hx
    cases x with
    | mk dram pou dcache dirtyOwner icache storeBuf =>
      dsimp only [Arm64.dmbDrain, Arm64.drainStoreBuf]
      have hsc : storeBuf core = [] := hx
      rw [hsc]
      simp only [List.reverse_nil, Arm64.applyStoreWrites, Arm64.applyDirtyOwners]
      congr
      funext c
      by_cases hcc : c = core
      · subst hcc; simp [hsc]
      · simp [hcc]
  have hs1_eq : Arm64.dmbDrain (Arm64.dcCvau s4 core pa) core = Arm64.dcCvau s4 core pa :=
    hdmb_noop _ hsb_dc
  have hs2_eq : Arm64.dmbDrain (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core =
      Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa :=
    hdmb_noop _ (by simp [Arm64.icIvau, hsb_dc])
  rw [hs1_eq, hs2_eq]
  have hf0 : Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core pa =
      BitVec.extractLsb' 0 8 w := by
    have hs : Arm64.sameCacheLine pa pa = true := by simp [Arm64.sameCacheLine]
    simp only [Arm64.cpuFetchIcache, Arm64.icIvau, Arm64.dcCvau, hnoop, hs,
      Arm64.cleanByteToPou, ho_p0, Option.getD_some, hd_p0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hf1 : Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core (pa + 1#64) =
      BitVec.extractLsb' 8 8 w := by
    simp only [Arm64.cpuFetchIcache, Arm64.icIvau, Arm64.dcCvau, hnoop, hsame1,
      Arm64.cleanByteToPou, ho_p1, Option.getD_some, hd_p1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hf2 : Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core (pa + 2#64) =
      BitVec.extractLsb' 16 8 w := by
    simp only [Arm64.cpuFetchIcache, Arm64.icIvau, Arm64.dcCvau, hnoop, hsame2,
      Arm64.cleanByteToPou, ho_p2, Option.getD_some, hd_p2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hf3 : Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core (pa + 3#64) =
      BitVec.extractLsb' 24 8 w := by
    have ho_p3 : s4.dirtyOwner (pa + 3#64) = some core := ho4
    have hd_p3 : s4.dcache core (pa + 3#64) = some (BitVec.extractLsb' 24 8 w, true) := hd4
    simp only [Arm64.cpuFetchIcache, Arm64.icIvau, Arm64.dcCvau, hnoop, hsame3,
      Arm64.cleanByteToPou, ho_p3, Option.getD_some, hd_p3, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  change Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core (pa + 3#64) ++
    Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core (pa + 2#64) ++
    Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core (pa + 1#64) ++
    Arm64.cpuFetchIcache (Arm64.icIvau (Arm64.dcCvau s4 core pa) core pa) core pa = w
  rw [hf3, hf2, hf1, hf0]
  exact bitvec_concat4_extract w

theorem bridge_dcCvau_icIvau_fetchWord32_movz_witness :
    let staleNop : BitVec 32 := 0xd503201f#32
    let newMovz : BitVec 32 := 0xd2800540#32
    let s0 : Arm64.LineState :=
      { Arm64.LineState.empty with
        icache := fun c a =>
          if c == 0 then
            if a == 0#64 then some (BitVec.extractLsb' 0 8 staleNop)
            else if a == 1#64 then some (BitVec.extractLsb' 8 8 staleNop)
            else if a == 2#64 then some (BitVec.extractLsb' 16 8 staleNop)
            else if a == 3#64 then some (BitVec.extractLsb' 24 8 staleNop)
            else none
          else none }
    let s1 := Arm64.stlrByte s0 0 0#64 (BitVec.extractLsb' 0 8 newMovz)
    let s2 := Arm64.stlrByte s1 0 1#64 (BitVec.extractLsb' 8 8 newMovz)
    let s3 := Arm64.stlrByte s2 0 2#64 (BitVec.extractLsb' 16 8 newMovz)
    let s4 := Arm64.stlrByte s3 0 3#64 (BitVec.extractLsb' 24 8 newMovz)
    let sStale := Arm64.dmbDrain (Arm64.dcCvau s4 0 0#64) 0
    let sSynced := Arm64.dmbDrain (Arm64.icIvau sStale 0 0#64) 0
    let pe0 := { Arm64.ArchState.init with
      pc := 0#64
      pstate := { Arm64.PState.default with el := .el1, i := true, f := true, il := false, btype := 0#2 } }
    let stSynced := Arm64.applySysEvent { pe := pe0, caches := sSynced } .instSyncBarrier
    Arm64.fetchWord32 sStale 0 0#64 = staleNop ∧
    Arm64.fetchWord32 stSynced.caches 0 0#64 = newMovz ∧
    Arm64.readGpr64 (Arm64.stepPe stSynced).pe 0#5 = 42#64 ∧
    (Arm64.stepPe stSynced).pe.pc = 4#64 := by
  have hfStale : Arm64.fetchWord32
      (Arm64.dmbDrain
        (Arm64.dcCvau
          (Arm64.stlrByte
            (Arm64.stlrByte
              (Arm64.stlrByte
                (Arm64.stlrByte
                  { Arm64.LineState.empty with
                    icache := fun c a =>
                      if c == 0 then
                        if a == 0#64 then some (BitVec.extractLsb' 0 8 0xd503201f#32)
                        else if a == 1#64 then some (BitVec.extractLsb' 8 8 0xd503201f#32)
                        else if a == 2#64 then some (BitVec.extractLsb' 16 8 0xd503201f#32)
                        else if a == 3#64 then some (BitVec.extractLsb' 24 8 0xd503201f#32)
                        else none
                      else none }
                  0 0#64 (BitVec.extractLsb' 0 8 0xd2800540#32))
                0 1#64 (BitVec.extractLsb' 8 8 0xd2800540#32))
              0 2#64 (BitVec.extractLsb' 16 8 0xd2800540#32))
            0 3#64 (BitVec.extractLsb' 24 8 0xd2800540#32))
          0 0#64) 0) 0 0#64 = 0xd503201f#32 := by decide
  have hfSynced : Arm64.fetchWord32
      (Arm64.dmbDrain
        (Arm64.icIvau
          (Arm64.dmbDrain
            (Arm64.dcCvau
              (Arm64.stlrByte
                (Arm64.stlrByte
                  (Arm64.stlrByte
                    (Arm64.stlrByte
                      { Arm64.LineState.empty with
                        icache := fun c a =>
                          if c == 0 then
                            if a == 0#64 then some (BitVec.extractLsb' 0 8 0xd503201f#32)
                            else if a == 1#64 then some (BitVec.extractLsb' 8 8 0xd503201f#32)
                            else if a == 2#64 then some (BitVec.extractLsb' 16 8 0xd503201f#32)
                            else if a == 3#64 then some (BitVec.extractLsb' 24 8 0xd503201f#32)
                            else none
                          else none }
                      0 0#64 (BitVec.extractLsb' 0 8 0xd2800540#32))
                    0 1#64 (BitVec.extractLsb' 8 8 0xd2800540#32))
                  0 2#64 (BitVec.extractLsb' 16 8 0xd2800540#32))
                0 3#64 (BitVec.extractLsb' 24 8 0xd2800540#32))
              0 0#64) 0)
          0 0#64) 0) 0 0#64 = 0xd2800540#32 := by decide
  have hmov := Arm64.stepPe_movz_x0_42
    (Arm64.applySysEvent
      { pe := { Arm64.ArchState.init with
          pc := 0#64
          pstate := { Arm64.PState.default with el := .el1, i := true, f := true, il := false, btype := 0#2 } }
        caches := Arm64.dmbDrain
          (Arm64.icIvau
            (Arm64.dmbDrain
              (Arm64.dcCvau
                (Arm64.stlrByte
                  (Arm64.stlrByte
                    (Arm64.stlrByte
                      (Arm64.stlrByte
                        { Arm64.LineState.empty with
                          icache := fun c a =>
                            if c == 0 then
                              if a == 0#64 then some (BitVec.extractLsb' 0 8 0xd503201f#32)
                              else if a == 1#64 then some (BitVec.extractLsb' 8 8 0xd503201f#32)
                              else if a == 2#64 then some (BitVec.extractLsb' 16 8 0xd503201f#32)
                              else if a == 3#64 then some (BitVec.extractLsb' 24 8 0xd503201f#32)
                              else none
                            else none }
                        0 0#64 (BitVec.extractLsb' 0 8 0xd2800540#32))
                      0 1#64 (BitVec.extractLsb' 8 8 0xd2800540#32))
                    0 2#64 (BitVec.extractLsb' 16 8 0xd2800540#32))
                  0 3#64 (BitVec.extractLsb' 24 8 0xd2800540#32))
                0 0#64) 0)
            0 0#64) 0 } .instSyncBarrier)
    rfl rfl rfl rfl rfl hfSynced
  exact ⟨hfStale, hfSynced, hmov.1, hmov.2⟩

theorem bridge_applySysEvent_dcCvau_icIvau_eq (st : Arm64.SystemState) (addr : BitVec 64) :
    let st1 := Arm64.applySysEvent st (.dcOp 3#3 11#4 1#3 addr)
    let st2 := Arm64.applySysEvent st1 (.barrier true .ish .full)
    let st3 := Arm64.applySysEvent st2 (.icOp 3#3 5#4 1#3 addr)
    let st4 := Arm64.applySysEvent st3 (.barrier true .ish .full)
    let st5 := Arm64.applySysEvent st4 .instSyncBarrier
    st1 = { st with caches := Arm64.dcCvau st.caches st.vmsaCfg.coreId addr } ∧
    st5 = { st with
      caches := Arm64.dmbDrain
        (Arm64.icIvau
          (Arm64.dmbDrain (Arm64.dcCvau st.caches st.vmsaCfg.coreId addr) st.vmsaCfg.coreId)
          st.vmsaCfg.coreId addr)
        st.vmsaCfg.coreId } := by
  exact ⟨rfl, rfl⟩

theorem bridge_applySysEvent_dcCivac_eq (st : Arm64.SystemState) (addr : BitVec 64) :
    Arm64.applySysEvent st (.dcOp 3#3 14#4 1#3 addr) =
      { st with caches := Arm64.dcCivac st.caches st.vmsaCfg.coreId addr } := by
  rfl

theorem bridge_elf_text_sync_codeSiteLookup_fetchWord32
    (l : ElfLayout) (st : Arm64.SystemState) (pa : BitVec 64) (w : BitVec 32)
    (hlayout : validElfLayout l = true)
    (hlo : l.textStart ≤ pa) (hhi : pa < l.textEnd)
    (halign : Arm64.isAligned pa 4 = true) :
    let c := st.vmsaCfg.coreId
    let s1 := Arm64.stlrByte st.caches c pa (BitVec.extractLsb' 0 8 w)
    let s2 := Arm64.stlrByte s1 c (pa + 1#64) (BitVec.extractLsb' 8 8 w)
    let s3 := Arm64.stlrByte s2 c (pa + 2#64) (BitVec.extractLsb' 16 8 w)
    let s4 := Arm64.stlrByte s3 c (pa + 3#64) (BitVec.extractLsb' 24 8 w)
    let stW := { st with caches := s4 }
    let stDc := Arm64.applySysEvent stW (.dcOp 3#3 11#4 1#3 pa)
    let stB1 := Arm64.applySysEvent stDc (.barrier true .ish .full)
    let stIc := Arm64.applySysEvent stB1 (.icOp 3#3 5#4 1#3 pa)
    let stB2 := Arm64.applySysEvent stIc (.barrier true .ish .full)
    let stSync := Arm64.applySysEvent stB2 .instSyncBarrier
    codeSiteLookup l pa = some pa ∧
    Arm64.fetchWord32 stSync.caches c pa = w := by
  refine ⟨code_site_text_maps_self l pa hlayout hlo hhi, ?_⟩
  exact bridge_dcCvau_icIvau_fetchWord32_visible st.caches st.vmsaCfg.coreId pa w halign

theorem bridge_execEret_el0_rejected (s : Arm64.ArchState) (hel : s.pstate.el = .el0) :
    Arm64.execEret s none =
      Except.error (Arm64.mkFault .ecUnknown 0#25 0#64 s.pc) := by
  simp [Arm64.execEret, hel]

theorem bridge_asid16_injective_tlbi_distinct
    (st : Arm64.SystemState) (a1 a2 : Nat) (e1 e2 : Arm64.TlbEntry)
    (h1 : a1 < asidMax) (h2 : a2 < asidMax) (hne : a1 ≠ a2)
    (hm1 : e1 ∈ st.tlb.entries) (hm2 : e2 ∈ st.tlb.entries)
    (he1 : e1.el = .el1 ∧ e1.vmid = st.vmsaCfg.vmid ∧ e1.global = false ∧ e1.asid = asidToHw a1)
    (he2 : e2.asid = asidToHw a2) :
    let val := BitVec.zeroExtend 64 (asidToHw a1) <<< 48
    let st' := Arm64.applySysEvent st (.tlbiOp 0#3 3#4 2#3 val)
    asidToHw a1 ≠ asidToHw a2 ∧
    e1 ∉ st'.tlb.entries ∧
    e2 ∈ st'.tlb.entries := by
  have hhw_ne : asidToHw a1 ≠ asidToHw a2 := fun heq =>
    hne (asidToHw_inj a1 a2 h1 h2 heq)
  have ht := bridge_tlbi_aside1is_clears_target_preserves_global_and_other st (asidToHw a1)
  refine ⟨hhw_ne, ?_, ?_⟩
  · exact (ht e1).1 hm1 he1.1 he1.2.1 he1.2.2.1 he1.2.2.2
  · exact (ht e2).2.2.2.2 hm2 (by rw [he2]; exact hhw_ne.symm)

theorem bridge_dmb_barrier_drains_storeBuf_systemState (st : Arm64.SystemState)
    (addr : BitVec 64) (val : BitVec 8) :
    let stW := { st with caches := Arm64.cpuWrite st.caches st.vmsaCfg.coreId addr val }
    let stD := Arm64.applySysEvent stW (.barrier true .ish .full)
    stD.caches.storeBuf st.vmsaCfg.coreId = [] ∧
    stD.caches.dcache st.vmsaCfg.coreId addr = some (val, true) := by
  exact Arm64.dmb_drains_store_buffer st.caches st.vmsaCfg.coreId addr val

theorem bridge_sgi_dsb_sy_and_isb_systemState
    (s : SgiRescheduleState) (st : Arm64.SystemState) (observedStale : Bool)
    (hinv : SgiInv s) (hidle : !(s.sgiSent && !s.remoteAcked) = true) :
    let stDsb := Arm64.applySysEvent st (.barrier true .sy .full)
    let stIsb := Arm64.applySysEvent stDsb .instSyncBarrier
    ∃ s1 s3,
      sgiPublishChecked s = some s1 ∧
      sgiSendIpi (sgiDsbSy s1) = some s3 ∧
      stDsb.caches.storeBuf st.vmsaCfg.coreId = [] ∧
      stIsb.caches.storeBuf st.vmsaCfg.coreId = [] ∧
      (sgiRemoteAck (sgiReceiverIsb s3) observedStale).remoteAcked = true ∧
      (sgiRemoteAck (sgiReceiverIsb s3) observedStale).remoteObservedEpoch = s.senderEpoch + 1 := by
  obtain ⟨s1, s3, hpub, hsend, _, hack, hobs⟩ :=
    sgi_safe_protocol_preserves_inv s observedStale hinv hidle
  have hbuf : (Arm64.applySysEvent st (.barrier true .sy .full)).caches.storeBuf st.vmsaCfg.coreId = [] := by
    simp [Arm64.applySysEvent, Arm64.dmbDrain, Arm64.drainStoreBuf]
  exact ⟨s1, s3, hpub, hsend, hbuf, hbuf, hack, hobs⟩

structure SmmuModelsCoupled (bs : BraceKernel.SmmuState) (tr : SmmuEpochTracker)
    (sid : BitVec 32) (grantEpoch : Nat) : Prop where
  gerrorEq : tr.arm.gerror = bs.gerror
  cfgiEq : tr.cfgiBySid sid = tr.arm.cfgiEpoch
  tlbiEq : tr.tlbiBySid sid = tr.arm.tlbiEpoch
  atcEq : tr.atcBySid sid = tr.arm.atcInvEpoch
  syncEq : tr.lastSyncEpoch = tr.arm.syncEpoch
  logAgree : cmdqScanSidSince sid bs.hasAts grantEpoch tr.taggedLog false false false = true →
    Arm64.cmdqScanSidAccum sid bs.hasAts tr.arm.cmdq false false false = true ∧
    !tr.arm.cmdq.isEmpty = true

theorem bridge_smmu_dma_reclaim_requires_atc_both_models
    (bs : BraceKernel.SmmuState) (tr : SmmuEpochTracker)
    (sid : BitVec 32) (gen : Gen) (grantEpoch : Epoch)
    (quiesced : StreamId → Gen → Bool)
    (hcoupled : SmmuModelsCoupled bs tr sid grantEpoch)
    (hb : bs.hasAts = true)
    (hsa : BraceKernel.dmaReclaimSafe bs sid gen grantEpoch quiesced = true)
    (hsaEpoch : dmaReclaimSafeForSidEpoch tr sid bs.hasAts grantEpoch = true) :
    bs.syncSeq > bs.atcInvSeq ∧
    tr.lastSyncEpoch > tr.atcBySid sid ∧
    Arm64.dmaReclaimSafeForSid tr.arm sid bs.hasAts grantEpoch = true := by
  have hbs := (reclaim_requires_atc_before_sync bs sid gen grantEpoch quiesced hb hsa).2.2
  unfold dmaReclaimSafeForSidEpoch at hsaEpoch
  simp only [hb, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    ite_true] at hsaEpoch
  rcases hsaEpoch with ⟨⟨⟨⟨⟨⟨hge, _⟩, hcge⟩, htge⟩, hage⟩, hsyncGt⟩, hscan⟩
  have ⟨hscanArm, hneArm⟩ := hcoupled.logAgree (by rw [hb]; exact hscan)
  have hsyncArm : tr.lastSyncEpoch > tr.atcBySid sid := by omega
  have hneFalse : tr.arm.cmdq.isEmpty = false := by
    cases hq : tr.arm.cmdq.isEmpty <;> simp_all
  have harm : Arm64.dmaReclaimSafeForSid tr.arm sid true grantEpoch = true := by
    unfold Arm64.dmaReclaimSafeForSid
    rw [← hcoupled.cfgiEq, ← hcoupled.tlbiEq, ← hcoupled.atcEq, ← hcoupled.syncEq]
    simp only [hb] at hscanArm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨hge, hneFalse⟩, hcge⟩, htge⟩, hage⟩, ?_⟩, hscanArm⟩
    omega
  exact ⟨hbs, hsyncArm, by rw [hb]; exact harm⟩

end BraceKernel
