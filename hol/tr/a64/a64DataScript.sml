(* Backend B, NTL to Arm64 (docs/design/translator.md): the code for moves, constants and memory accesses, and its lemmas.

   A constant is four instructions, movz and three movk, for any 64-bit value into any register. An access computes its address
   into x16, the base register plus the sign-extended offset, which goes through x17 as a constant, and then reads or writes at
   x16 plus x1, where the instance's memory starts. x16 and x17 are scratch: no VM state lives there. *)
Theory a64Data
Ancestors
  machine ntl a64Step a64Lower
Libs
  wordsLib blastLib

(* ---- Composing steps ---- *)

Theorem aligned_add4[local]:
  aligned 2 (pc : word64) ==> aligned 2 (pc + 4w)
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem a64_ok_set_x[local]:
  a64_ok ms ==> a64_ok (set_x ms r v)
Proof
  rw [a64_ok_def, set_x_def, aligned_add4]
QED

Theorem nrc_step[local]:
  NextStateARM8 ms = SOME ms1 /\ NRC a64_next n ms1 ms2 ==> NRC a64_next (SUC n) ms ms2
Proof
  rw [arithmeticTheory.NRC, a64_next_def] >> metis_tac []
QED

(* What an access or a constant leaves alone: the memory, and every register but its target and the scratch registers. *)
Definition a64_frame_def:
  a64_frame ms ms' <=>
    ms'.MEM = ms.MEM /\ a64_ok ms' /\
    (!r. (!j. j < 16 ==> r <> vreg j) /\ r <> 16w /\ r <> 17w ==> ms'.REG r = ms.REG r)
End

(* ---- Constants ---- *)

Definition li_code_def:
  li_code (r : word5) (v : word64) =
    [Data (MoveWide@64 (1w, MoveWideOp_Z, 0w, (15 >< 0) v, r));
     Data (MoveWide@64 (1w, MoveWideOp_K, 1w, (31 >< 16) v, r));
     Data (MoveWide@64 (1w, MoveWideOp_K, 2w, (47 >< 32) v, r));
     Data (MoveWide@64 (1w, MoveWideOp_K, 3w, (63 >< 48) v, r))]
End

Theorem hw_pos[local]:
  w2n ((0w:word2 @@ (0w:word4)) : word6) = 0 /\ w2n ((1w:word2 @@ (0w:word4)) : word6) = 16 /\
  w2n ((2w:word2 @@ (0w:word4)) : word6) = 32 /\ w2n ((3w:word2 @@ (0w:word4)) : word6) = 48
Proof
  EVAL_TAC
QED

Theorem li_value[local]:
  !v : word64.
    bit_field_insert 63 48 ((63 >< 48) v : word16)
      (bit_field_insert 47 32 ((47 >< 32) v : word16)
         (bit_field_insert 31 16 ((31 >< 16) v : word16) (bit_field_insert 15 0 ((15 >< 0) v : word16) (0w : word64)))) = v
Proof
  BBLAST_TAC
QED

Theorem li_code_correct:
  r <> 31w /\ a64_ok ms /\ code_at ms.MEM ms.PC (li_code r v) ==>
  NRC a64_next 4 ms (ms with <| PC := ms.PC + 16w ; REG := (r =+ v) ms.REG ; branch_hint := NONE |>)
Proof
  rw [li_code_def, code_at_def] >>
  `(4:num) = SUC (SUC (SUC (SUC 0)))` by simp [] >> pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`ra` |-> `r`, `hw` |-> `0w`, `i` |-> `(15 >< 0) (v:word64)`] step_movz) >> impl_tac >- simp [] >> strip_tac >>
  irule nrc_step >> first_x_assum (irule_at Any) >>
  qmatch_goalsub_abbrev_tac `NRC _ _ ms1 _` >>
  `a64_ok ms1` by (unabbrev_all_tac >> simp [a64_ok_set_x]) >>
  mp_tac (Q.INST [`ra` |-> `r`, `hw` |-> `1w`, `i` |-> `(31 >< 16) (v:word64)`, `ms` |-> `ms1`] step_movk) >>
  impl_tac >- (unabbrev_all_tac >> fs [set_x_def]) >> strip_tac >>
  irule nrc_step >> first_x_assum (irule_at Any) >>
  qmatch_goalsub_abbrev_tac `NRC _ _ ms2 _` >>
  `a64_ok ms2` by (unabbrev_all_tac >> simp [a64_ok_set_x]) >>
  mp_tac (Q.INST [`ra` |-> `r`, `hw` |-> `2w`, `i` |-> `(47 >< 32) (v:word64)`, `ms` |-> `ms2`] step_movk) >>
  impl_tac >- (unabbrev_all_tac >> fs [set_x_def]) >> strip_tac >>
  irule nrc_step >> first_x_assum (irule_at Any) >>
  qmatch_goalsub_abbrev_tac `NRC _ _ ms3 _` >>
  `a64_ok ms3` by (unabbrev_all_tac >> simp [a64_ok_set_x]) >>
  mp_tac (Q.INST [`ra` |-> `r`, `hw` |-> `3w`, `i` |-> `(63 >< 48) (v:word64)`, `ms` |-> `ms3`] step_movk) >>
  impl_tac >- (unabbrev_all_tac >> fs [set_x_def]) >> strip_tac >>
  irule nrc_step >> first_x_assum (irule_at Any) >>
  unabbrev_all_tac >> simp [arithmeticTheory.NRC, set_x_def, hw_pos, combinTheory.UPDATE_EQ, combinTheory.APPLY_UPDATE_THM,
                            li_value] >>
  simp [arm8Theory.arm8_state_component_equality]
QED

(* NLi a imm: the sign-extended immediate into VM register a. *)
Theorem li_correct:
  a < 16 /\ a64_regs s ms /\ a64_ok ms /\ code_at ms.MEM ms.PC (li_code (vreg a) (sw2sw imm)) ==>
  ?ms'. NRC a64_next 4 ms ms' /\ ms'.PC = ms.PC + 16w /\ a64_keeps ms ms' /\ a64_regs (set_r s a (sw2sw imm)) ms'
Proof
  rpt strip_tac >> `vreg a <> 31w` by metis_tac [vreg_not] >> drule_all li_code_correct >> strip_tac >>
  goal_assum drule >>
  fs [a64_keeps_def, a64_ok_def, aligned_add4, a64_regs_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  `aligned 2 (ms.PC + 16w)` by (fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC) >>
  rw [] >> gvs [vreg_11] >> metis_tac []
QED

(* ---- Moves ---- *)

Definition mov_code_def:
  mov_code a b = [Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, vreg b, 31w, vreg a))]
End

(* NMov a b. *)
Theorem mov_correct:
  a < 16 /\ b < 16 /\ a64_regs s ms /\ a64_ok ms /\ code_at ms.MEM ms.PC (mov_code a b) ==>
  ?ms'. a64_next ms ms' /\ ms'.PC = ms.PC + 4w /\ a64_keeps ms ms' /\ a64_regs (set_r s a (s.regs b)) ms'
Proof
  rw [mov_code_def, code_at_def] >>
  `vreg a <> 31w /\ vreg b <> 31w` by metis_tac [vreg_not] >>
  drule_all step_mov >> strip_tac >> drule_all one_step >> fs [a64_regs_def]
QED

(* ---- The instance's memory ---- *)

(* The instance's memory starts at the address in x1, and lies wholly inside the 64-bit address space. *)
Definition a64_mem_def:
  a64_mem p (s : state) ms <=>
    w2n (ms.REG 1w) + p.mem_size <= dimword (:64) /\ !k. k < p.mem_size ==> ms.MEM (ms.REG 1w + n2w k) = s.mem k
End

(* x16 := xb + the offset, which goes through x17. *)
Definition ea_code_def:
  ea_code b (imm : word32) =
    li_code 17w (sw2sw imm) ++ [Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, 17w, 0w, vreg b, 16w))]
End

Theorem code_at_append[local]:
  !xs a. code_at m a (xs ++ ys) <=> code_at m a xs /\ code_at m (a + n2w (4 * LENGTH xs)) ys
Proof
  Induct >> rw [code_at_def, arithmeticTheory.MULT_SUC] >> eq_tac >> rw [] >> fs [GSYM wordsTheory.word_add_n2w] >>
  fs [wordsTheory.WORD_ADD_ASSOC] >> rfs [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

Theorem li_len[local]:
  LENGTH (li_code r v) = 4
Proof
  simp [li_code_def]
QED

Theorem ea_code_correct:
  b < 16 /\ a64_ok ms /\ code_at ms.MEM ms.PC (ea_code b imm) ==>
  NRC a64_next 5 ms
    (ms with <| PC := ms.PC + 20w ; REG := (16w =+ ms.REG (vreg b) + sw2sw imm) ((17w =+ sw2sw imm) ms.REG) ;
                branch_hint := NONE |>)
Proof
  simp [ea_code_def, code_at_append, li_len] >> strip_tac >>
  `vreg b <> 31w /\ vreg b <> 17w` by metis_tac [vreg_not] >>
  mp_tac (Q.INST [`r` |-> `17w`, `v` |-> `sw2sw (imm:word32) : word64`] li_code_correct) >> impl_tac >- simp [] >> strip_tac >>
  `(5:num) = 4 + 1` by simp [] >> pop_assum SUBST1_TAC >> irule arithmeticTheory.NRC_ADD_I >>
  first_x_assum (irule_at Any) >>
  qmatch_goalsub_abbrev_tac `NRC _ 1 ms1 _` >>
  `a64_ok ms1` by (unabbrev_all_tac >> fs [a64_ok_def] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC) >>
  mp_tac (Q.INST [`ra` |-> `16w`, `rb` |-> `vreg b`, `rc` |-> `17w`, `ms` |-> `ms1`] step_add) >>
  impl_tac >- (unabbrev_all_tac >> fs [code_at_def, li_code_def]) >> strip_tac >>
  simp [arithmeticTheory.NRC_1, a64_next_def] >>
  unabbrev_all_tac >> fs [set_x_def, combinTheory.APPLY_UPDATE_THM] >>
  simp [arm8Theory.arm8_state_component_equality, combinTheory.UPDATE_COMMUTES]
QED

Theorem ea_len[local]:
  LENGTH (ea_code b imm) = 5
Proof
  simp [ea_code_def, li_code_def]
QED

(* ---- Byte accesses ---- *)

Definition load8_code_def:
  load8_code a b imm =
    ea_code b imm ++ [LoadStore (LoadStoreRegister@8 (0w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a))]
End

Definition store8_code_def:
  store8_code a b imm =
    ea_code b imm ++ [LoadStore (LoadStoreRegister@8 (0w, F, MemOp_STORE, F, 16w, ExtendType_UXTX, 0, 1w, vreg a))]
End

Theorem mem_at[local]:
  a64_mem p s ms /\ w2n (x : word64) < p.mem_size ==> ms.MEM (x + ms.REG 1w) = s.mem (w2n x)
Proof
  rw [a64_mem_def] >> first_x_assum (qspec_then `w2n x` mp_tac) >> simp [wordsTheory.n2w_w2n, wordsTheory.WORD_ADD_COMM]
QED

Theorem load_le1[local]:
  load_le m a 1 = w2w (m a)
Proof
  rewrite_tac [arithmeticTheory.ONE, load_le_def] >> simp []
QED

(* NLoad W8 a b imm, once its check has passed. *)
Theorem load8_correct:
  a < 16 /\ b < 16 /\ a64_regs s ms /\ a64_mem p s ms /\ a64_ok ms /\ in_bounds p (ea s b imm) 1 /\
  code_at ms.MEM ms.PC (load8_code a b imm) ==>
  ?ms'. NRC a64_next 6 ms ms' /\ ms'.PC = ms.PC + 24w /\ a64_frame ms ms' /\
        a64_regs (set_r s a (load_le s.mem (ea s b imm) 1)) ms' /\ a64_mem p (set_r s a (load_le s.mem (ea s b imm) 1)) ms'
Proof
  simp [load8_code_def, code_at_append, ea_len] >> strip_tac >>
  `vreg a <> 31w /\ vreg b <> 31w /\ vreg a <> 16w /\ vreg a <> 17w /\ vreg a <> 1w` by metis_tac [vreg_not] >>
  drule_all ea_code_correct >> strip_tac >>
  qmatch_asmsub_abbrev_tac `NRC _ 5 ms ms1` >>
  `a64_ok ms1` by (unabbrev_all_tac >> fs [a64_ok_def] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC) >>
  mp_tac (Q.INST [`rt` |-> `vreg a`, `rn` |-> `1w`, `rm` |-> `16w`, `ms` |-> `ms1`] step_ldrb) >>
  impl_tac >- (unabbrev_all_tac >> fs [code_at_def, ea_code_def, li_code_def]) >> strip_tac >>
  qexists_tac `set_x ms1 (vreg a) (w2w (ms1.MEM (ms1.REG 16w + ms1.REG 1w)) : word64)` >>
  `(6:num) = 5 + 1` by simp [] >> pop_assum SUBST1_TAC >>
  conj_tac >- (irule arithmeticTheory.NRC_ADD_I >> goal_assum drule >> simp [arithmeticTheory.NRC_1, a64_next_def]) >>
  `w2n (s.regs b + sw2sw imm) < p.mem_size` by fs [ea_def, in_bounds_def] >>
  drule_all mem_at >> strip_tac >>
  `vreg a <> 16w /\ vreg a <> 17w` by metis_tac [vreg_not] >>
  rpt conj_tac
  >- (unabbrev_all_tac >> simp [set_x_def])
  >- (rw [a64_frame_def, a64_ok_set_x] >- (unabbrev_all_tac >> simp [set_x_def]) >>
      unabbrev_all_tac >> fs [set_x_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> metis_tac [])
  >- (unabbrev_all_tac >>
      fs [a64_regs_def, set_x_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, load_le1, ea_def] >>
      rw [] >> gvs [vreg_11] >> metis_tac [vreg_not])
  >> unabbrev_all_tac >> fs [a64_mem_def, set_x_def, set_r_def, combinTheory.APPLY_UPDATE_THM]
QED

(* ---- Wider loads, at an aligned address ---- *)

(* The bytes from x on, read through x1, are the instance's bytes from w2n x on. *)
Theorem mem_bytes[local]:
  a64_mem p s ms /\ w2n (x : word64) + n <= p.mem_size /\ k < n ==> ms.MEM (x + ms.REG 1w + n2w k) = s.mem (w2n x + k)
Proof
  rw [a64_mem_def] >> first_x_assum (qspec_then `w2n x + k` mp_tac) >> simp [GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n]
QED

fun bytes_tac n =
  rpt strip_tac >>
  MAP_EVERY (fn k => mp_tac (INST [``k:num`` |-> numSyntax.term_of_int k, ``n:num`` |-> numSyntax.term_of_int n] mem_bytes) >>
                     impl_tac >- simp [] >>
                     disch_then (assume_tac o REWRITE_RULE [wordsTheory.WORD_ADD_0, arithmeticTheory.ADD_0]))
    (List.tabulate (n, I)) >>
  rewrite_tac [arm8_stepTheory.mem_half_def, arm8_stepTheory.mem_word_def, arm8_stepTheory.mem_dword_def] >>
  asm_rewrite_tac [];

(* What the model reads at x through x1 is load_le of the instance's bytes from w2n x. *)
Theorem mem_half_at[local]:
  a64_mem p s ms /\ w2n (x : word64) + 2 <= p.mem_size ==>
  w2w (mem_half ms.MEM (x + ms.REG 1w)) : word64 = load_le s.mem (w2n x) 2
Proof
  bytes_tac 2 >> CONV_TAC (RAND_CONV EVAL) >> simp [] >> BBLAST_TAC
QED

Theorem mem_word_at[local]:
  a64_mem p s ms /\ w2n (x : word64) + 4 <= p.mem_size ==>
  w2w (mem_word ms.MEM (x + ms.REG 1w)) : word64 = load_le s.mem (w2n x) 4
Proof
  bytes_tac 4 >> CONV_TAC (RAND_CONV EVAL) >> simp [] >> BBLAST_TAC
QED

Theorem mem_dword_at[local]:
  a64_mem p s ms /\ w2n (x : word64) + 8 <= p.mem_size ==>
  mem_dword ms.MEM (x + ms.REG 1w) = load_le s.mem (w2n x) 8
Proof
  bytes_tac 8 >> CONV_TAC (RAND_CONV EVAL) >> simp [] >> BBLAST_TAC
QED

Definition load_code_def:
  load_code W8 a b imm = load8_code a b imm /\
  load_code W16 a b imm =
    ea_code b imm ++ [LoadStore (LoadStoreRegister@16 (1w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a))] /\
  load_code W32 a b imm =
    ea_code b imm ++ [LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a))] /\
  load_code W64 a b imm =
    ea_code b imm ++ [LoadStore (LoadStoreRegister@64 (3w, F, MemOp_LOAD, F, 16w, ExtendType_UXTX, 0, 1w, vreg a))]
End

(* How aligned an access of each width must be for the fast path: log2 of its bytes. *)
Definition width_align_def:
  width_align W8 = 0n /\ width_align W16 = 1 /\ width_align W32 = 2 /\ width_align W64 = 3
End

fun wide_tac step mem_at_w =
  fs [load_code_def, code_at_append, ea_len, width_bytes_def, width_align_def] >>
  `vreg a <> 31w /\ vreg b <> 31w /\ vreg a <> 16w /\ vreg a <> 17w /\ vreg a <> 1w` by metis_tac [vreg_not] >>
  drule_all ea_code_correct >> strip_tac >>
  qmatch_asmsub_abbrev_tac `NRC _ 5 ms ms1` >>
  `a64_ok ms1` by (unabbrev_all_tac >> fs [a64_ok_def] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC) >>
  mp_tac (Q.INST [`rt` |-> `vreg a`, `rn` |-> `1w`, `rm` |-> `16w`, `ms` |-> `ms1`] step) >>
  impl_tac >- (`ms1.MEM = ms.MEM /\ ms1.PC = ms.PC + 20w /\ ms1.REG 16w + ms1.REG 1w = s.regs b + sw2sw imm + ms.REG 1w`
                  by (unabbrev_all_tac >> fs [combinTheory.APPLY_UPDATE_THM, a64_regs_def]) >>
                fs [code_at_def, width_align_def]) >>
  strip_tac >> qexists_tac `THE (NextStateARM8 ms1)` >> asm_rewrite_tac [optionTheory.THE_DEF] >>
  qpat_assum `in_bounds _ _ _` (strip_assume_tac o REWRITE_RULE [in_bounds_def, ea_def]) >>
  `vreg a <> 16w /\ vreg a <> 17w` by metis_tac [vreg_not] >>
  rpt conj_tac
  >- (`(6:num) = 5 + 1` by simp [] >> pop_assum SUBST1_TAC >> irule arithmeticTheory.NRC_ADD_I >> goal_assum drule >>
      simp [arithmeticTheory.NRC_1, a64_next_def])
  >- (unabbrev_all_tac >> simp [set_x_def])
  >- (rw [a64_frame_def, a64_ok_set_x] >- (unabbrev_all_tac >> simp [set_x_def]) >>
      unabbrev_all_tac >> fs [set_x_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> metis_tac [])
  >- (unabbrev_all_tac >> fs [width_bytes_def] >> drule_all mem_at_w >> strip_tac >>
      fs [a64_regs_def, set_x_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, ea_def] >>
      rw [] >> gvs [vreg_11] >> metis_tac [vreg_not])
  >> unabbrev_all_tac >> fs [a64_mem_def, set_x_def, set_r_def, combinTheory.APPLY_UPDATE_THM];

(* NLoad wd a b imm for the wider widths, once its check has passed, when the host address is aligned. *)
Theorem load16_correct:
  wd = W16 /\ a < 16 /\ b < 16 /\ a64_regs s ms /\ a64_mem p s ms /\ a64_ok ms /\ in_bounds p (ea s b imm) (width_bytes wd) /\
  aligned (width_align wd) (s.regs b + sw2sw imm + ms.REG 1w) /\ code_at ms.MEM ms.PC (load_code wd a b imm) ==>
  ?ms'. NRC a64_next 6 ms ms' /\ ms'.PC = ms.PC + 24w /\ a64_frame ms ms' /\
        a64_regs (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms' /\
        a64_mem p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms'
Proof
  strip_tac >> gvs [] >> wide_tac step_ldrh mem_half_at
QED

Theorem load32_correct:
  wd = W32 /\ a < 16 /\ b < 16 /\ a64_regs s ms /\ a64_mem p s ms /\ a64_ok ms /\ in_bounds p (ea s b imm) (width_bytes wd) /\
  aligned (width_align wd) (s.regs b + sw2sw imm + ms.REG 1w) /\ code_at ms.MEM ms.PC (load_code wd a b imm) ==>
  ?ms'. NRC a64_next 6 ms ms' /\ ms'.PC = ms.PC + 24w /\ a64_frame ms ms' /\
        a64_regs (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms' /\
        a64_mem p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms'
Proof
  strip_tac >> gvs [] >> wide_tac step_ldrw mem_word_at
QED

Theorem load64_correct:
  wd = W64 /\ a < 16 /\ b < 16 /\ a64_regs s ms /\ a64_mem p s ms /\ a64_ok ms /\ in_bounds p (ea s b imm) (width_bytes wd) /\
  aligned (width_align wd) (s.regs b + sw2sw imm + ms.REG 1w) /\ code_at ms.MEM ms.PC (load_code wd a b imm) ==>
  ?ms'. NRC a64_next 6 ms ms' /\ ms'.PC = ms.PC + 24w /\ a64_frame ms ms' /\
        a64_regs (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms' /\
        a64_mem p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms'
Proof
  strip_tac >> gvs [] >> wide_tac step_ldrx mem_dword_at
QED

(* ---- Byte stores ---- *)

Theorem addr_eq[local]:
  k < dimword (:64) ==> ((base : word64) + n2w k = x + base <=> k = w2n x)
Proof
  strip_tac >> `base + n2w k = x + base <=> n2w k = x` by metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_EQ_ADD_LCANCEL] >>
  simp [] >> Cases_on `x` >> fs [wordsTheory.n2w_11]
QED

(* One byte written at x through x1 is mem_write of the instance's memory at w2n x. *)
Theorem mem_write1[local]:
  a64_mem p s ms /\ w2n (x : word64) < p.mem_size /\ ms'.REG 1w = ms.REG 1w /\
  ms'.MEM = (x + ms.REG 1w =+ w2w v) ms.MEM ==>
  a64_mem p (s with mem := mem_write s.mem (w2n x) 1 v) ms'
Proof
  strip_tac >> fs [a64_mem_def] >> rpt strip_tac >>
  `k < dimword (:64)` by (fs [] >> decide_tac) >>
  `(x + ms.REG 1w = n2w k + ms.REG 1w) <=> (k = w2n x)` by metis_tac [addr_eq, wordsTheory.WORD_ADD_COMM] >>
  `(w2n x <= k /\ k < w2n x + 1) <=> (k = w2n x)` by decide_tac >>
  asm_rewrite_tac [combinTheory.APPLY_UPDATE_THM, mem_write_def, byte_of_def] >> BETA_TAC >>
  asm_rewrite_tac [] >> Cases_on `k = w2n x` >> asm_rewrite_tac [] >> simp []
QED

(* NStore W8 a b imm, once its check has passed: the byte written, the VM's memory with it, and the rest as it was. *)
Theorem store8_correct:
  a < 16 /\ b < 16 /\ a64_regs s ms /\ a64_mem p s ms /\ a64_ok ms /\ in_bounds p (ea s b imm) 1 /\
  code_at ms.MEM ms.PC (store8_code a b imm) ==>
  ?ms'. NRC a64_next 6 ms ms' /\ ms'.PC = ms.PC + 24w /\ a64_ok ms' /\
        ms'.MEM = (s.regs b + sw2sw imm + ms.REG 1w =+ w2w (s.regs a)) ms.MEM /\
        (!r. r <> 16w /\ r <> 17w ==> ms'.REG r = ms.REG r) /\
        a64_regs s ms' /\ a64_mem p (s with mem := mem_write s.mem (ea s b imm) 1 (s.regs a)) ms'
Proof
  simp [store8_code_def, code_at_append, ea_len] >> strip_tac >>
  `vreg a <> 31w /\ vreg b <> 31w /\ vreg a <> 16w /\ vreg a <> 17w /\ vreg a <> 1w` by metis_tac [vreg_not] >>
  drule_all ea_code_correct >> strip_tac >>
  qmatch_asmsub_abbrev_tac `NRC _ 5 ms ms1` >>
  `a64_ok ms1` by (unabbrev_all_tac >> fs [a64_ok_def] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC) >>
  mp_tac (Q.INST [`rt` |-> `vreg a`, `rn` |-> `1w`, `rm` |-> `16w`, `ms` |-> `ms1`] step_strb) >>
  impl_tac >- (unabbrev_all_tac >> fs [code_at_def]) >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms1)` >> asm_rewrite_tac [optionTheory.THE_DEF] >>
  `w2n (s.regs b + sw2sw imm) < p.mem_size` by fs [ea_def, in_bounds_def] >>
  rpt conj_tac
  >- (`(6:num) = 5 + 1` by simp [] >> pop_assum SUBST1_TAC >> irule arithmeticTheory.NRC_ADD_I >> goal_assum drule >>
      simp [arithmeticTheory.NRC_1, a64_next_def])
  >- (unabbrev_all_tac >> simp [])
  >- (unabbrev_all_tac >> fs [a64_ok_def] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC)
  >- (unabbrev_all_tac >> fs [combinTheory.APPLY_UPDATE_THM, a64_regs_def])
  >- (unabbrev_all_tac >> rw [combinTheory.APPLY_UPDATE_THM])
  >- (unabbrev_all_tac >> fs [a64_regs_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> metis_tac [vreg_not])
  >> simp_tac std_ss [ea_def] >> irule mem_write1 >> conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `ms` >>
  unabbrev_all_tac >> fs [combinTheory.APPLY_UPDATE_THM, a64_regs_def]
QED
