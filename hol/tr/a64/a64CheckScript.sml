(* Backend B, NTL to Arm64 (docs/design/translator.md): the code that can leave a block before its end, and the block's own exit.

   The fuel charge, the bounds check, the alignment test and the zero test each compare and branch: to the next instruction when the
   block goes on, and else to an address of its own, where the hand-over of that instruction to vm_step starts. Each lemma says which
   of the two, by the condition nop_eval tests, and that the VM's whole state is in place either way, so the hand-over finds it. The
   charge takes the fuel first and compares after, so its hand-over, and those of checks later in the block, give some back first. *)
Theory a64Check
Ancestors
  machine ntl a64Step a64Lower a64Data
Libs
  wordsLib blastLib

(* ---- The whole state relation ---- *)

(* The register that holds the bounds limit for each width, and the limit: an access of n bytes at x is in bounds when x is less. *)
Definition lim_reg_def:
  lim_reg W8 = 2w : word5 /\ lim_reg W16 = 3w /\ lim_reg W32 = 4w /\ lim_reg W64 = 5w
End

Definition lim_def:
  lim (p : prog) wd = p.mem_size + 1 - width_bytes wd
End

(* What the code keeps in registers for the whole run besides the VM's own state: the control block in x0, the instance's memory in x1,
   the hand-over's address in x7, the stack pointer and the caller's frame pointer, in x29. *)
Datatype:
  a64_ctx = <| cx_k : word64 ; cx_r : word64 ; cx_m : word64 ; cx_stp : word64 ; cx_sp : word64 ; cx_fp : word64 |>
End

(* Everything but the fuel. The instance's memory starts 8-aligned, so a VM address is as aligned as its host address. *)
Definition a64_st_def:
  a64_st cx p (s : state) ms <=>
    a64_regs s ms /\ a64_mem p s ms /\ a64_ok ms /\ aligned 3 (ms.REG 1w) /\ p.mem_size + 1 < dimword (:64) /\
    (!wd. ms.REG (lim_reg wd) = n2w (lim p wd)) /\
    ms.REG 0w = cx.cx_k /\ ms.REG 1w = cx.cx_m /\ ms.REG 7w = cx.cx_stp /\ ms.SP_EL0 = cx.cx_sp /\ ms.REG 29w = cx.cx_fp
End

Definition a64_rel_def:
  a64_rel cx p (s : state) ms <=> a64_st cx p s ms /\ s.fuel < dimword (:64) /\ ms.REG 15w = n2w s.fuel
End

(* Only the pc, the flags and the scratch registers differ. *)
Definition a64_same_def:
  a64_same ms ms' <=> ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\ a64_ok ms' /\ !r. r <> 16w /\ r <> 17w ==> ms'.REG r = ms.REG r
End

Theorem lim_reg_not:
  !wd. lim_reg wd <> 31w /\ lim_reg wd <> 0w /\ lim_reg wd <> 1w /\ lim_reg wd <> 7w /\ lim_reg wd <> 29w /\ lim_reg wd <> 15w /\ lim_reg wd <> 16w /\ lim_reg wd <> 17w /\
       !j. j < 16 ==> lim_reg wd <> vreg j
Proof
  Cases >> rw [lim_reg_def] >> metis_tac [vreg_not]
QED

Theorem same_trans:
  a64_same ms ms1 /\ a64_same ms1 ms2 ==> a64_same ms ms2
Proof
  rw [a64_same_def]
QED

Theorem st_same:
  a64_st cx p s ms /\ a64_same ms ms' ==> a64_st cx p s ms'
Proof
  strip_tac >> fs [a64_st_def, a64_same_def, a64_regs_def, a64_mem_def, lim_reg_not] >>
  rpt strip_tac >> metis_tac [vreg_not]
QED

Theorem rel_same:
  a64_rel cx p s ms /\ a64_same ms ms' ==> a64_rel cx p s ms'
Proof
  strip_tac >> fs [a64_rel_def] >> conj_tac >- metis_tac [st_same] >> fs [a64_same_def]
QED

(* The relation reads the VM state's registers and memory only. *)
Theorem st_vm:
  s'.regs = s.regs /\ s'.mem = s.mem ==> (a64_st cx p s' ms <=> a64_st cx p s ms)
Proof
  strip_tac >> asm_simp_tac std_ss [a64_st_def, a64_regs_def, a64_mem_def]
QED

Theorem same_ok:
  a64_same ms ms' ==> a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0
Proof
  rw [a64_same_def]
QED

(* The relation is about these parts of the Arm state only. *)
Theorem rel_parts:
  a64_rel cx p s ms /\ ms'.REG = ms.REG /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\ a64_ok ms' ==> a64_rel cx p s ms'
Proof
  strip_tac >> qpat_x_assum `a64_rel _ _ _ _` mp_tac >> rewrite_tac [a64_rel_def, a64_st_def, a64_regs_def, a64_mem_def] >>
  asm_rewrite_tac [] >> strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem rtc_trans:
  RTC a64_next x y /\ RTC a64_next y z ==> RTC a64_next x z
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* ---- The pc stays on an instruction ---- *)

Theorem aligned_off:
  aligned 2 (pc : word64) ==>
  aligned 2 (pc + off19 d) /\ aligned 2 (pc + off26 e) /\ aligned 2 (pc + 4w) /\ aligned 2 (pc + 4w + off19 d) /\
  aligned 2 (pc + 4w + off26 e)
Proof
  rw [alignmentTheory.aligned_extract, off19_def, off26_def] >> FULL_BBLAST_TAC
QED

Theorem ok_set_x:
  a64_ok ms ==> a64_ok (set_x ms r v)
Proof
  rw [a64_ok_def, set_x_def] >> metis_tac [aligned_off]
QED

Theorem same_goto:
  a64_ok ms /\ aligned 2 t ==> a64_same ms (goto_pc ms t)
Proof
  rw [a64_same_def, a64_ok_def, goto_pc_def]
QED

Theorem same_next:
  a64_ok ms ==> a64_same ms (next_pc ms)
Proof
  rw [a64_same_def, a64_ok_def, next_pc_def] >> metis_tac [aligned_off]
QED

(* A compare, or any instruction that sets flags only. *)
Theorem same_flags[local]:
  a64_ok ms /\ f.EL = ms.PSTATE.EL ==> a64_same ms (ms with <| PC := ms.PC + 4w ; PSTATE := f ; branch_hint := NONE |>)
Proof
  rw [a64_same_def, a64_ok_def] >> metis_tac [aligned_off]
QED

(* A compare, then a branch on cnd. *)
Theorem flags_bcond:
  NextStateARM8 ms = SOME (ms with <| PC := ms.PC + 4w ; PSTATE := f ; branch_hint := NONE |>) /\ f.EL = ms.PSTATE.EL /\
  a64_ok ms /\ low (ms.PC + 4w + off19 d) /\ word_at ms.MEM (ms.PC + 4w) (enc (Branch (BranchConditional (off19 d, cnd)))) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG = ms.REG /\
        ms'.PC = if ConditionTest (cnd, f.N, f.Z, f.C, f.V) then ms.PC + 4w + off19 d else ms.PC + 8w
Proof
  strip_tac >> qabbrev_tac `ms1 = ms with <| PC := ms.PC + 4w ; PSTATE := f ; branch_hint := NONE |>` >>
  `a64_same ms ms1` by (qunabbrev_tac `ms1` >> irule same_flags >> simp []) >>
  `a64_ok ms1` by fs [a64_same_def] >>
  `ms1.MEM = ms.MEM /\ ms1.PC = ms.PC + 4w /\ ms1.PSTATE = f /\ ms1.REG = ms.REG` by (qunabbrev_tac `ms1` >> simp []) >>
  mp_tac (Q.INST [`ms` |-> `ms1`] step_bcond) >> impl_tac >- asm_rewrite_tac [] >> asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms1)` >> asm_rewrite_tac [optionTheory.THE_DEF] >>
  `aligned 2 ms.PC` by fs [a64_ok_def] >>
  rpt conj_tac
  >- (irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `ms1` >> conj_tac >- simp [a64_next_def] >>
      irule relationTheory.RTC_SINGLE >> simp [a64_next_def])
  >- (irule same_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> COND_CASES_TAC
      >- (irule same_goto >> asm_rewrite_tac [] >> metis_tac [aligned_off])
      >> irule same_next >> asm_rewrite_tac [])
  >> COND_CASES_TAC >> simp [goto_pc_def, next_pc_def]
QED

(* ---- The fuel charge ---- *)

(* NCharge n: subs x15, x15, #n; b.lo to the hand-over. *)
Definition charge_code_def:
  charge_code n d =
    [Data (AddSubImmediate@64 (1w, T, T, w2w (n2w n : word12), 15w, 15w)); Branch (BranchConditional (off19 d, 3w))]
End

(* What a hand-over gives back first: add x15, x15, #n. *)
Definition refund_code_def:
  refund_code n = [Data (AddSubImmediate@64 (1w, F, F, w2w (n2w n : word12), 15w, 15w))]
End

Theorem imm12[local]:
  n < 4096 ==> w2w (n2w n : word12) = n2w n : word64
Proof
  rw [wordsTheory.w2w_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Theorem st_fuel[local]:
  a64_st cx p s ms /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\ (!r. r <> 15w ==> ms'.REG r = ms.REG r) ==> a64_st cx p s ms'
Proof
  strip_tac >> fs [a64_st_def, a64_regs_def, a64_mem_def, lim_reg_not] >> rpt strip_tac >> metis_tac [vreg_not]
QED

(* The branch is taken when the fuel does not cover the charge, with the charge taken off modulo 2^64 either way. *)
Theorem charge_correct:
  n < 4096 /\ a64_rel cx p s ms /\ low (ms.PC + 4w + off19 d) /\ code_at ms.MEM ms.PC (charge_code n d) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_st cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.REG 15w = n2w s.fuel - n2w n /\
        ms'.PC = if s.fuel < n then ms.PC + 4w + off19 d else ms.PC + 8w
Proof
  rewrite_tac [a64_rel_def, charge_code_def, code_at_def] >> strip_tac >> `a64_ok ms` by fs [a64_st_def] >>
  mp_tac (Q.INST [`ra` |-> `15w`, `rb` |-> `15w`, `i` |-> `n2w n`] step_subsi) >>
  impl_tac >- asm_simp_tac (srw_ss()) [] >> asm_simp_tac std_ss [imm12] >> strip_tac >>
  qabbrev_tac `ms1 = ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (n2w s.fuel) (n2w n) ;
                                REG := (15w =+ n2w s.fuel - n2w n) ms.REG ; branch_hint := NONE |>` >>
  `aligned 2 ms.PC` by fs [a64_ok_def] >>
  `ms1.MEM = ms.MEM /\ ms1.SP_EL0 = ms.SP_EL0 /\ ms1.PC = ms.PC + 4w /\ ms1.REG 15w = n2w s.fuel - n2w n /\ (!r. r <> 15w ==> ms1.REG r = ms.REG r) /\
   ms1.PSTATE.C = ((n2w n : word64) <=+ n2w s.fuel)`
    by (qunabbrev_tac `ms1` >> simp [combinTheory.APPLY_UPDATE_THM, sub_flags_def]) >>
  `a64_ok ms1` by (qunabbrev_tac `ms1` >> fs [a64_ok_def, sub_flags_def] >> metis_tac [aligned_off]) >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `cnd` |-> `3w`] step_bcond) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  `ConditionTest (3w, ms1.PSTATE.N, ms1.PSTATE.Z, ms1.PSTATE.C, ms1.PSTATE.V) <=> s.fuel < n`
    by (asm_simp_tac std_ss [arm8_stepTheory.ConditionTest] >> fs [wordsTheory.word_ls_n2w]) >>
  pop_assum (fn th => fs [th]) >>
  qexists_tac `if s.fuel < n then goto_pc ms1 (ms.PC + 4w + off19 d) else next_pc ms1` >>
  rpt conj_tac
  >- (irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `ms1` >> conj_tac >- simp [a64_next_def] >>
      irule relationTheory.RTC_SINGLE >> simp [a64_next_def])
  >- (irule st_same >> qexists_tac `ms1` >> conj_tac
      >- (COND_CASES_TAC >- (irule same_goto >> metis_tac [aligned_off]) >> irule same_next >> simp [])
      >> irule st_fuel >> metis_tac [])
  >> COND_CASES_TAC >> simp [goto_pc_def, next_pc_def]
QED

(* When it does cover it, the state is the one NCharge leaves. *)
Theorem charge_done:
  ~(s.fuel < n) /\ s.fuel < dimword (:64) /\ a64_st cx p s ms /\ ms.REG 15w = n2w s.fuel - n2w n ==>
  a64_rel cx p (s with fuel := s.fuel - n) ms
Proof
  rewrite_tac [a64_rel_def] >> strip_tac >> rpt conj_tac
  >- (mp_tac (Q.INST [`s'` |-> `s with fuel := s.fuel - n`] st_vm) >> simp [])
  >- (simp_tac (srw_ss()) [] >> fs [])
  >> `n <= s.fuel` by decide_tac >> asm_simp_tac std_ss [wordsTheory.n2w_sub, state_accfupds, combinTheory.K_THM]
QED

(* When it does not, or when a later instruction of the block is handed over, the refund gives the hand-over the fuel the machine has
   at that instruction: n is the cost of the instructions from it on, or of the whole block. *)
Theorem refund_correct:
  n < 4096 /\ a64_st cx p s ms /\ code_at ms.MEM ms.PC (refund_code n) /\ s.fuel < dimword (:64) /\
  ms.REG 15w = n2w s.fuel - n2w n ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = ms.PC + 4w
Proof
  rewrite_tac [refund_code_def, code_at_def] >> strip_tac >> `a64_ok ms` by fs [a64_st_def] >>
  mp_tac (Q.INST [`ra` |-> `15w`, `rb` |-> `15w`, `i` |-> `n2w n`] step_addi) >>
  impl_tac >- asm_simp_tac (srw_ss()) [] >> asm_simp_tac std_ss [imm12, wordsTheory.WORD_SUB_ADD] >> strip_tac >>
  qexists_tac `set_x ms 15w (n2w s.fuel)` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (asm_rewrite_tac [a64_rel_def] >> reverse conj_tac >- simp_tac std_ss [set_x_def, arm8Theory.arm8_state_accfupds,
                                                                            combinTheory.K_THM, combinTheory.APPLY_UPDATE_THM] >>
      match_mp_tac (GEN_ALL st_fuel) >> qexists_tac `ms` >> rpt conj_tac
      >- asm_rewrite_tac []
      >- (irule ok_set_x >> asm_rewrite_tac [])
      >- simp [set_x_def]
      >- simp [set_x_def]
      >> rw [set_x_def, combinTheory.APPLY_UPDATE_THM])
  >> simp [set_x_def]
QED

(* ---- The bounds check and the alignment test ---- *)

(* The address is in x16 already. cmp x16, the width's limit; b.hs to the hand-over. *)
Definition check_code_def:
  check_code wd d =
    [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, lim_reg wd, 0w, 16w, 31w)); Branch (BranchConditional (off19 d, 2w))]
End

(* tst x16, #(n - 1); b.ne to the hand-over. A byte is always aligned. *)
Definition align_code_def:
  align_code W8 d = [] /\
  align_code W16 d = [Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 1w, 16w, 31w)); Branch (BranchConditional (off19 d, 1w))] /\
  align_code W32 d = [Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 3w, 16w, 31w)); Branch (BranchConditional (off19 d, 1w))] /\
  align_code W64 d = [Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 7w, 16w, 31w)); Branch (BranchConditional (off19 d, 1w))]
End

Theorem lim_test[local]:
  p.mem_size + 1 < dimword (:64) ==>
  (n2w (lim p wd) <=+ (x : word64) <=> ~(w2n x + width_bytes wd <= p.mem_size))
Proof
  strip_tac >> `lim p wd < dimword (:64)` by (fs [lim_def] >> decide_tac) >>
  `0 < width_bytes wd` by (Cases_on `wd` >> simp [width_bytes_def]) >>
  asm_simp_tac std_ss [wordsTheory.WORD_LS, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  simp_tac std_ss [lim_def] >> decide_tac
QED

Theorem check_correct:
  a64_st cx p s ms /\ low (ms.PC + 4w + off19 d) /\ code_at ms.MEM ms.PC (check_code wd d) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG = ms.REG /\
        ms'.PC = if w2n (ms.REG 16w) + width_bytes wd <= p.mem_size then ms.PC + 8w else ms.PC + 4w + off19 d
Proof
  rewrite_tac [check_code_def, code_at_def] >> strip_tac >> `a64_ok ms` by fs [a64_st_def] >>
  mp_tac (Q.INST [`rb` |-> `16w`, `rc` |-> `lim_reg wd`] step_cmp) >>
  impl_tac >- asm_simp_tac (srw_ss()) [lim_reg_not] >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `sub_flags ms.PSTATE (ms.REG 16w) (ms.REG (lim_reg wd))`, `cnd` |-> `2w`] flags_bcond) >>
  impl_tac >- (asm_rewrite_tac [] >> simp [sub_flags_def]) >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [] >>
  `ms.REG (lim_reg wd) = n2w (lim p wd) /\ p.mem_size + 1 < dimword (:64)` by fs [a64_st_def] >>
  asm_simp_tac (srw_ss()) [arm8_stepTheory.ConditionTest, sub_flags_def] >>
  mp_tac (Q.INST [`x` |-> `ms.REG 16w`] lim_test) >> impl_tac >- asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
  Cases_on `w2n (ms.REG 16w) + width_bytes wd <= p.mem_size` >> asm_rewrite_tac []
QED

Theorem mask_aligned[local]:
  !x : word64. (x && 1w = 0w <=> aligned 1 x) /\ (x && 3w = 0w <=> aligned 2 x) /\ (x && 7w = 0w <=> aligned 3 x)
Proof
  rw [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

fun align_tac step m =
  mp_tac (Q.INST [`rb` |-> `16w`] step) >> impl_tac >- asm_simp_tac (srw_ss()) [] >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `and_flags ms.PSTATE (ms.REG 16w && ^m)`, `cnd` |-> `1w`] flags_bcond) >>
  impl_tac >- (asm_rewrite_tac [] >> simp [and_flags_def]) >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [] >>
  simp_tac (srw_ss()) [arm8_stepTheory.ConditionTest, and_flags_def, mask_aligned] >> rw [] >> fs [];

Theorem align_correct:
  a64_ok ms /\ low (ms.PC + 4w + off19 d) /\ code_at ms.MEM ms.PC (align_code wd d) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG = ms.REG /\
        ms'.PC = if aligned (width_align wd) (ms.REG 16w) then ms.PC + n2w (4 * LENGTH (align_code wd d))
                 else ms.PC + 4w + off19 d
Proof
  Cases_on `wd` >> rewrite_tac [align_code_def, code_at_def, width_align_def] >> strip_tac
  >- (qexists_tac `ms` >> simp [a64_same_def, alignmentTheory.aligned_0, relationTheory.RTC_REFL])
  >- align_tac step_tst1 ``1w:word64``
  >- align_tac step_tst3 ``3w:word64``
  >> align_tac step_tst7 ``7w:word64``
QED

(* ---- The access itself, from the address in x16 ---- *)

Definition load_ins_def:
  load_ins W8 a = LoadStore (LoadStoreRegister@8 (0w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a)) /\
  load_ins W16 a = LoadStore (LoadStoreRegister@16 (1w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a)) /\
  load_ins W32 a = LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a)) /\
  load_ins W64 a = LoadStore (LoadStoreRegister@64 (3w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a))
End

Definition store_ins_def:
  store_ins W8 a = LoadStore (LoadStoreRegister@8 (0w, F, MemOp_STORE, F, 16w, ExtendType_UXTX, 0, 1w, vreg a)) /\
  store_ins W16 a = LoadStore (LoadStoreRegister@16 (1w, F, MemOp_STORE, F, 16w, ExtendType_UXTX, 0, 1w, vreg a)) /\
  store_ins W32 a = LoadStore (LoadStoreRegister@32 (2w, F, MemOp_STORE, F, 16w, ExtendType_UXTX, 0, 1w, vreg a)) /\
  store_ins W64 a = LoadStore (LoadStoreRegister@64 (3w, F, MemOp_STORE, F, 16w, ExtendType_UXTX, 0, 1w, vreg a))
End

Theorem host_aligned[local]:
  aligned 3 (base : word64) ==>
  (aligned 1 x ==> aligned 1 (x + base)) /\ (aligned 2 x ==> aligned 2 (x + base)) /\ (aligned 3 x ==> aligned 3 (x + base))
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

(* A VM register written: the relation holds of the state with that register set. *)
Theorem rel_set_x:
  a64_rel cx p s ms /\ a < 16 ==> a64_rel cx p (set_r s a v) (set_x ms (vreg a) v)
Proof
  strip_tac >> `vreg a <> 0w /\ vreg a <> 1w /\ vreg a <> 7w /\ vreg a <> 29w /\ vreg a <> 15w /\ !wd. vreg a <> lim_reg wd` by metis_tac [vreg_not, lim_reg_not] >>
  `aligned 2 (ms.PC + 4w)` by (fs [a64_rel_def, a64_st_def, a64_ok_def] >> metis_tac [aligned_off]) >>
  fs [a64_rel_def, a64_st_def, a64_ok_def, a64_mem_def, a64_regs_def, set_x_def, set_r_def, set_reg_def,
      combinTheory.APPLY_UPDATE_THM] >>
  rw [] >> gvs [vreg_11]
QED

fun load_tac step at_thm =
  mp_tac (Q.INST [`rt` |-> `vreg a`, `rn` |-> `1w`, `rm` |-> `16w`] step) >>
  impl_tac >- asm_simp_tac (srw_ss()) [host_aligned] >> strip_tac >>
  mp_tac (Q.INST [`x` |-> `ms.REG 16w`] at_thm) >> impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  disch_then (fn th => fs [th, load_le1]);

Theorem load_at_correct:
  a < 16 /\ a64_rel cx p s ms /\ w2n (ms.REG 16w) + width_bytes wd <= p.mem_size /\ aligned (width_align wd) (ms.REG 16w) /\
  word_at ms.MEM ms.PC (enc (load_ins wd a)) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a (load_le s.mem (w2n (ms.REG 16w)) (width_bytes wd))) ms' /\
        ms'.MEM = ms.MEM /\ ms'.PC = ms.PC + 4w
Proof
  strip_tac >> qexists_tac `set_x ms (vreg a) (load_le s.mem (w2n (ms.REG 16w)) (width_bytes wd))` >>
  asm_simp_tac std_ss [rel_set_x] >> reverse conj_tac >- simp [set_x_def] >>
  irule relationTheory.RTC_SINGLE >> rewrite_tac [a64_next_def] >>
  `a64_ok ms /\ a64_mem p s ms /\ aligned 3 (ms.REG 1w)` by fs [a64_rel_def, a64_st_def] >>
  `vreg a <> 31w` by metis_tac [vreg_not] >>
  Cases_on `wd` >> fs [load_ins_def, width_bytes_def, width_align_def]
  >- load_tac step_ldrb mem_at
  >- load_tac step_ldrh mem_half_at
  >- load_tac step_ldrw mem_word_at
  >> load_tac step_ldrx mem_dword_at
QED

(* Whether an address is in the instance's memory. The code is not, so a store leaves it alone. *)
Definition in_mem_def:
  in_mem (p : prog) ms (z : word64) <=> w2n (z - ms.REG 1w) < p.mem_size
End

Theorem not_in_mem[local]:
  ~in_mem p ms z /\ w2n (x : word64) + n <= p.mem_size /\ p.mem_size < dimword (:64) ==>
  (0 < n ==> x + ms.REG 1w <> z) /\ !j. j < n ==> x + ms.REG 1w + n2w j <> z
Proof
  rw [in_mem_def] >> CCONTR_TAC >> gvs [] >>
  `x + n2w j = n2w (w2n x + j)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >>
  `w2n x + j < dimword (:64)` by fs [] >>
  `w2n (x + n2w j) = w2n x + j` by (asm_rewrite_tac [wordsTheory.w2n_n2w] >> irule arithmeticTheory.LESS_MOD >> fs []) >> fs []
QED

Theorem rel_store[local]:
  a64_rel cx p s ms /\ ms'.REG = ms.REG /\ ms'.SP_EL0 = ms.SP_EL0 /\ a64_ok ms' /\ a64_mem p (s with mem := m) ms' ==> a64_rel cx p (s with mem := m) ms'
Proof
  strip_tac >> qpat_x_assum `a64_rel _ _ _ _` mp_tac >>
  `(s with mem := m).regs = s.regs /\ (s with mem := m).fuel = s.fuel` by simp [] >>
  rewrite_tac [a64_rel_def, a64_st_def, a64_regs_def] >> asm_rewrite_tac [] >> strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

fun store_tac step write n =
  mp_tac (Q.INST [`rt` |-> `vreg a`, `rn` |-> `1w`, `rm` |-> `16w`] step) >>
  impl_tac >- asm_simp_tac (srw_ss()) [host_aligned] >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms)` >> asm_rewrite_tac [optionTheory.THE_DEF] >>
  rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (match_mp_tac (GEN_ALL rel_store) >> qexists_tac `ms` >> rpt conj_tac
      >- asm_rewrite_tac []
      >- simp_tac (srw_ss()) []
      >- simp_tac (srw_ss()) []
      >- (fs [a64_ok_def] >> metis_tac [aligned_off])
      >> match_mp_tac (GEN_ALL write) >> qexists_tac `ms` >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
      decide_tac)
  >- (rpt strip_tac >> mp_tac (Q.INST [`x` |-> `ms.REG 16w`, `n` |-> `^(numSyntax.term_of_int n)`] not_in_mem) >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
      MAP_EVERY (fn j => first_assum (mp_tac o Q.SPEC `^(numSyntax.term_of_int j)`)) (List.tabulate (n, I)) >>
      qpat_x_assum `_ ==> _ <> _` mp_tac >> simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM])
  >> simp_tac (srw_ss()) [];

Theorem store_at_correct:
  a < 16 /\ a64_rel cx p s ms /\ w2n (ms.REG 16w) + width_bytes wd <= p.mem_size /\ aligned (width_align wd) (ms.REG 16w) /\
  word_at ms.MEM ms.PC (enc (store_ins wd a)) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (s with mem := mem_write s.mem (w2n (ms.REG 16w)) (width_bytes wd) (s.regs a)) ms' /\
        (!z. ~in_mem p ms z ==> ms'.MEM z = ms.MEM z) /\ ms'.PC = ms.PC + 4w
Proof
  strip_tac >>
  `a64_ok ms /\ a64_mem p s ms /\ aligned 3 (ms.REG 1w) /\ p.mem_size < dimword (:64) /\ ms.REG (vreg a) = s.regs a`
    by (fs [a64_rel_def, a64_st_def, a64_regs_def]) >>
  `vreg a <> 31w` by metis_tac [vreg_not] >>
  Cases_on `wd` >> fs [store_ins_def, width_bytes_def, width_align_def]
  >- store_tac step_strb mem_write1 1
  >- store_tac step_strh mem_write2 2
  >- store_tac step_strw mem_write4 4
  >> store_tac step_strx mem_write8 8
QED

(* ---- A checked access: the address, its check, its alignment, the access ---- *)

Theorem check_len[local]:
  LENGTH (check_code wd d) = 2
Proof
  simp [check_code_def]
QED

Theorem pc_add[local]:
  (pc : word64) + n2w (4 * l) + 4w = pc + n2w (4 * (l + 1))
Proof
  `4 * (l + 1) = 4 * l + 4` by decide_tac >>
  asm_rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* The address into x16: one instruction when the offset fits its 12 bits, either way. *)
Definition addr_code_def:
  addr_code b (imm : word32) =
    if imm <+ 4096w then [Data (AddSubImmediate@64 (1w, F, F, w2w (w2w imm : word12), vreg b, 16w))]
    else if -imm <+ 4096w then [Data (AddSubImmediate@64 (1w, T, F, w2w (w2w (-imm) : word12), vreg b, 16w))]
    else ea_code b imm
End

Definition guard_code_def:
  guard_code wd b imm d1 d2 = addr_code b imm ++ check_code wd d1 ++ align_code wd d2
End

Theorem small_imm[local]:
  (!imm : word32. imm <+ 4096w ==> w2w (w2w imm : word12) = sw2sw imm : word64) /\
  (!(imm : word32) (x : word64). -imm <+ 4096w ==> x - w2w (w2w (-imm) : word12) = x + sw2sw imm)
Proof
  rpt strip_tac >> FULL_BBLAST_TAC
QED

Theorem x16_same[local]:
  NextStateARM8 ms = SOME (set_x ms 16w v) /\ a64_ok ms ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 16w = v /\ ms'.PC = ms.PC + 4w
Proof
  strip_tac >> qexists_tac `set_x ms 16w v` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (rewrite_tac [a64_same_def] >> rpt conj_tac
      >- simp [set_x_def]
      >- simp [set_x_def]
      >- (irule ok_set_x >> asm_rewrite_tac [])
      >> simp [set_x_def, combinTheory.APPLY_UPDATE_THM])
  >> simp [set_x_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem ea_same[local]:
  b < 16 /\ a64_regs s ms /\ a64_ok ms /\ code_at ms.MEM ms.PC (ea_code b imm) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 16w = s.regs b + sw2sw imm /\ ms'.PC = ms.PC + 20w
Proof
  strip_tac >> drule_all ea_code_correct >> strip_tac >> drule arithmeticTheory.NRC_RTC >> strip_tac >>
  goal_assum drule >> fs [a64_same_def, a64_regs_def, combinTheory.APPLY_UPDATE_THM, a64_ok_def] >>
  fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem addr_correct:
  b < 16 /\ a64_regs s ms /\ a64_ok ms /\ code_at ms.MEM ms.PC (addr_code b imm) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 16w = s.regs b + sw2sw imm /\
        ms'.PC = ms.PC + n2w (4 * LENGTH (addr_code b imm))
Proof
  strip_tac >> `vreg b <> 31w /\ ms.REG (vreg b) = s.regs b` by (fs [a64_regs_def] >> metis_tac [vreg_not]) >>
  qpat_x_assum `code_at _ _ _` mp_tac >> rewrite_tac [addr_code_def] >>
  Cases_on `imm <+ 4096w` >> asm_rewrite_tac []
  >- (rewrite_tac [code_at_def] >> strip_tac >>
      mp_tac (Q.INST [`ra` |-> `16w`, `rb` |-> `vreg b`, `i` |-> `w2w (imm : word32)`] step_addi) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> asm_simp_tac std_ss [small_imm] >> strip_tac >>
      drule_all x16_same >> simp_tac (srw_ss()) [])
  >> Cases_on `-imm <+ 4096w` >> asm_rewrite_tac []
  >- (rewrite_tac [code_at_def] >> strip_tac >>
      mp_tac (Q.INST [`ra` |-> `16w`, `rb` |-> `vreg b`, `i` |-> `w2w (-imm : word32)`] step_subi) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> asm_simp_tac std_ss [small_imm] >> strip_tac >>
      drule_all x16_same >> simp_tac (srw_ss()) [])
  >> strip_tac >> drule_all ea_same >> simp_tac std_ss [ea_len]
QED

(* On to the access when it is in bounds and aligned; else to one of the two hand-overs, the VM's state as it was. *)
Theorem guard_correct:
  b < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (guard_code wd b imm d1 d2) /\
  h = ms.PC + n2w (4 * LENGTH (addr_code b imm)) /\ low (h + 4w + off19 d1) /\ low (h + 12w + off19 d2) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ a64_same ms ms' /\ ms'.REG 16w = s.regs b + sw2sw imm /\
        ms'.PC = if ~in_bounds p (ea s b imm) (width_bytes wd) then h + 4w + off19 d1
                 else if ~aligned (width_align wd) (s.regs b + sw2sw imm) then h + 12w + off19 d2
                 else ms.PC + n2w (4 * LENGTH (guard_code wd b imm d1 d2))
Proof
  strip_tac >> qpat_x_assum `h = _` SUBST_ALL_TAC >> qpat_x_assum `code_at _ _ _` mp_tac >>
  simp_tac std_ss [guard_code_def, code_at_append, check_len, listTheory.LENGTH_APPEND] >> strip_tac >>
  `a64_st cx p s ms /\ a64_regs s ms /\ a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  drule_all addr_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qabbrev_tac `h = ms.PC + n2w (4 * LENGTH (addr_code b imm))` >>
  `a64_st cx p s ms1` by metis_tac [st_same] >>
  `ms1.MEM = ms.MEM` by fs [a64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `d` |-> `d1`] check_correct) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `a64_same ms ms2` by (irule same_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  `RTC a64_next ms ms2` by (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  `a64_rel cx p s ms2` by metis_tac [rel_same] >>
  `ms2.PC = if w2n (s.regs b + sw2sw imm) + width_bytes wd <= p.mem_size then h + 8w else h + 4w + off19 d1`
    by (qpat_x_assum `ms2.PC = _` mp_tac >> qpat_assum `ms1.PC = h` (fn th => rewrite_tac [th]) >> asm_rewrite_tac []) >>
  rewrite_tac [in_bounds_def, ea_def] >>
  reverse (Cases_on `w2n (s.regs b + sw2sw imm) + width_bytes wd <= p.mem_size`)
  >- (qexists_tac `ms2` >> asm_rewrite_tac [] >> qpat_x_assum `ms2.PC = if _ then h + 8w else _` mp_tac >>
      asm_rewrite_tac []) >>
  `ms2.PC = h + 8w` by (qpat_x_assum `ms2.PC = if _ then h + 8w else _` mp_tac >> asm_rewrite_tac []) >>
  `ms2.MEM = ms.MEM /\ a64_ok ms2` by (qpat_x_assum `a64_same ms ms2` mp_tac >> simp_tac std_ss [a64_same_def]) >>
  `ms.PC + n2w (4 * (LENGTH (addr_code b imm) + 2)) = h + 8w`
    by (qunabbrev_tac `h` >> rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
        simp_tac std_ss []) >>
  `low (h + 8w + 4w + off19 d2)` by (qpat_x_assum `low (h + 12w + _)` mp_tac >> simp_tac (srw_ss()) []) >>
  mp_tac (Q.INST [`ms` |-> `ms2`, `d` |-> `d2`] align_correct) >>
  impl_tac >- (qpat_x_assum `code_at _ _ (align_code _ _)` mp_tac >> asm_rewrite_tac []) >>
  disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  qexists_tac `ms3` >>
  `a64_same ms ms3` by (irule same_trans >> qexists_tac `ms2` >> asm_rewrite_tac []) >>
  `RTC a64_next ms ms3` by (irule rtc_trans >> qexists_tac `ms2` >> asm_rewrite_tac []) >>
  `a64_rel cx p s ms3` by metis_tac [rel_same] >>
  `ms3.PC = if aligned (width_align wd) (s.regs b + sw2sw imm) then h + 8w + n2w (4 * LENGTH (align_code wd d2))
            else h + 8w + 4w + off19 d2`
    by (qpat_x_assum `ms3.PC = _` mp_tac >> qpat_assum `ms2.PC = h + 8w` (fn th => rewrite_tac [th]) >> asm_rewrite_tac []) >>
  rpt conj_tac
  >- asm_rewrite_tac [] >- asm_rewrite_tac [] >- asm_rewrite_tac [] >- asm_rewrite_tac [] >>
  qpat_x_assum `ms3.PC = if _ then h + 8w + _ else _` (fn th => rewrite_tac [th]) >>
  Cases_on `aligned (width_align wd) (s.regs b + sw2sw imm)` >> asm_rewrite_tac []
  >- (qunabbrev_tac `h` >>
      rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC,
                   EVAL ``4 * 2n``])
  >> simp_tac (srw_ss()) []
QED

Theorem checked_load_correct:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (guard_code wd b imm d1 d2 ++ [load_ins wd a]) /\
  in_bounds p (ea s b imm) (width_bytes wd) /\ aligned (width_align wd) (s.regs b + sw2sw imm) /\
  low (ms.PC + n2w (4 * LENGTH (addr_code b imm)) + 4w + off19 d1) /\
  low (ms.PC + n2w (4 * LENGTH (addr_code b imm)) + 12w + off19 d2) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = ms.PC + n2w (4 * LENGTH (guard_code wd b imm d1 d2 ++ [load_ins wd a]))
Proof
  simp_tac std_ss [code_at_append, code_at_def] >> strip_tac >>
  mp_tac (Q.INST [`h` |-> `ms.PC + n2w (4 * LENGTH (addr_code b imm))`] guard_correct) >>
  asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.MEM = ms.MEM` by fs [a64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`] load_at_correct) >>
  impl_tac >- (fs [in_bounds_def, ea_def]) >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> conj_tac >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  qpat_x_assum `a64_rel _ _ _ ms2` mp_tac >> asm_rewrite_tac [ea_def, pc_add, listTheory.LENGTH_APPEND, listTheory.LENGTH] >>
  simp_tac std_ss [pc_add]
QED

Theorem checked_store_correct:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (guard_code wd b imm d1 d2 ++ [store_ins wd a]) /\
  in_bounds p (ea s b imm) (width_bytes wd) /\ aligned (width_align wd) (s.regs b + sw2sw imm) /\
  low (ms.PC + n2w (4 * LENGTH (addr_code b imm)) + 4w + off19 d1) /\
  low (ms.PC + n2w (4 * LENGTH (addr_code b imm)) + 12w + off19 d2) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)) ms' /\
        (!z. ~in_mem p ms z ==> ms'.MEM z = ms.MEM z) /\
        ms'.PC = ms.PC + n2w (4 * LENGTH (guard_code wd b imm d1 d2 ++ [store_ins wd a]))
Proof
  simp_tac std_ss [code_at_append, code_at_def] >> strip_tac >>
  mp_tac (Q.INST [`h` |-> `ms.PC + n2w (4 * LENGTH (addr_code b imm))`] guard_correct) >>
  asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.MEM = ms.MEM /\ ms1.REG 1w = ms.REG 1w` by fs [a64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`] store_at_correct) >>
  impl_tac >- (fs [in_bounds_def, ea_def]) >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> conj_tac >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  qpat_x_assum `a64_rel _ _ _ ms2` mp_tac >> qpat_x_assum `!z. _` mp_tac >>
  asm_rewrite_tac [ea_def, in_mem_def, pc_add, listTheory.LENGTH_APPEND, listTheory.LENGTH] >> simp_tac std_ss [pc_add]
QED

(* ---- The zero test before a division, and the exits ---- *)

(* NZero c: cbz to the hand-over. *)
Definition zero_code_def:
  zero_code c d = [Branch (CompareAndBranch@64 (1w, T, off19 d, vreg c))]
End

(* XGoto: b. *)
Definition goto_code_def:
  goto_code d = [Branch (BranchImmediate (off26 d, BranchType_JMP))]
End

(* XBranch: cbnz to the first target, then b to the second. *)
Definition branch_code_def:
  branch_code a d1 d2 =
    [Branch (CompareAndBranch@64 (1w, F, off19 d1, vreg a)); Branch (BranchImmediate (off26 d2, BranchType_JMP))]
End

Theorem zero_correct:
  c < 16 /\ a64_rel cx p s ms /\ low (ms.PC + off19 d) /\ code_at ms.MEM ms.PC (zero_code c d) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = if s.regs c = 0w then ms.PC + off19 d else ms.PC + 4w
Proof
  rewrite_tac [zero_code_def, code_at_def] >> strip_tac >> `a64_ok ms /\ ms.REG (vreg c) = s.regs c` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
  `aligned 2 ms.PC /\ vreg c <> 31w` by (fs [a64_ok_def] >> metis_tac [vreg_not]) >>
  mp_tac (Q.INST [`rt` |-> `vreg c`] step_cbz) >> impl_tac >- asm_rewrite_tac [] >> asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms)` >> asm_rewrite_tac [optionTheory.THE_DEF] >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> COND_CASES_TAC
      >- (irule same_goto >> metis_tac [aligned_off]) >> irule same_next >> asm_rewrite_tac [])
  >> COND_CASES_TAC >> simp [goto_pc_def, next_pc_def]
QED

Theorem goto_correct:
  a64_rel cx p s ms /\ low (ms.PC + off26 d) /\ code_at ms.MEM ms.PC (goto_code d) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = ms.PC + off26 d
Proof
  rewrite_tac [goto_code_def, code_at_def] >> strip_tac >> `a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  `aligned 2 ms.PC` by fs [a64_ok_def] >> drule_all step_b >> strip_tac >>
  qexists_tac `goto_pc ms (ms.PC + off26 d)` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> irule same_goto >> metis_tac [aligned_off])
  >> simp [goto_pc_def]
QED

Theorem branch_correct:
  a < 16 /\ a64_rel cx p s ms /\ low (ms.PC + 4w + off26 d2) /\ low (ms.PC + off19 d1) /\ code_at ms.MEM ms.PC (branch_code a d1 d2) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = if s.regs a = 0w then ms.PC + 4w + off26 d2 else ms.PC + off19 d1
Proof
  rewrite_tac [branch_code_def, code_at_def] >> strip_tac >> `a64_ok ms /\ ms.REG (vreg a) = s.regs a` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
  `aligned 2 ms.PC /\ vreg a <> 31w` by (fs [a64_ok_def] >> metis_tac [vreg_not]) >>
  mp_tac (Q.INST [`rt` |-> `vreg a`, `d` |-> `d1`] step_cbnz) >> impl_tac >- asm_rewrite_tac [] >> asm_rewrite_tac [] >>
  Cases_on `s.regs a = 0w` >> asm_rewrite_tac [] >> strip_tac
  >- (`a64_rel cx p s (next_pc ms)` by (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> irule same_next >>
                                     asm_rewrite_tac []) >>
      mp_tac (Q.INST [`ms` |-> `next_pc ms`, `d` |-> `d2`] goto_correct) >>
      impl_tac >- (asm_rewrite_tac [goto_code_def, code_at_def] >> fs [next_pc_def]) >> strip_tac >>
      qexists_tac `ms'` >> fs [next_pc_def] >>
      irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> goal_assum (first_assum o mp_then Any mp_tac) >>
      simp [a64_next_def])
  >> qexists_tac `goto_pc ms (ms.PC + off19 d1)` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> irule same_goto >> metis_tac [aligned_off])
  >> simp [goto_pc_def]
QED
