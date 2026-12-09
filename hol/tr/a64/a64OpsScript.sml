(* Backend B, NTL to Arm64 (docs/design/translator.md): sign extension, the divisions, and jr.

   jr goes through a table of the code, one 32-bit distance from the table for each pc, after a check that the register holds a pc at
   all. The table is data the code reads, so the lemma asks for it in memory as it asks for the code. Before the table, the code may
   try a few likely targets, each with a compare and a direct branch. *)
Theory a64Ops
Ancestors
  machine ntl a64Step a64Lower a64Data a64Check
Libs
  wordsLib blastLib intLib a64ChainLib

(* ---- One instruction that writes a VM register, or a scratch register ---- *)

Theorem reg_step[local]:
  NextStateARM8 ms = SOME (set_x ms (vreg a) v) /\ a < 16 /\ a64_rel cx p s ms ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a v) ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = ms.PC + 4w
Proof
  strip_tac >> qexists_tac `set_x ms (vreg a) v` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (irule rel_set_x >> asm_rewrite_tac [])
  >> simp [set_x_def]
QED

Theorem scratch_step[local]:
  NextStateARM8 ms = SOME (set_x ms r v) /\ (r = 16w \/ r = 17w) /\ a64_ok ms ==>
  RTC a64_next ms (set_x ms r v) /\ a64_same ms (set_x ms r v) /\ (set_x ms r v).PC = ms.PC + 4w /\
  (set_x ms r v).MEM = ms.MEM /\ (set_x ms r v).REG = (r =+ v) ms.REG
Proof
  strip_tac >> (rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (rewrite_tac [a64_same_def] >> rpt conj_tac
      >- simp [set_x_def]
      >- simp [set_x_def]
      >- (irule ok_set_x >> asm_rewrite_tac [])
      >> gvs [set_x_def, combinTheory.APPLY_UPDATE_THM])
  >> simp [set_x_def])
QED

(* ---- Sign and zero extension ---- *)

Definition ext_ins_def:
  ext_ins Sext8 a b = Data (BitfieldMove@64 (1w, T, T, 0xFFw, 0xFFw, 0, 7, vreg b, vreg a)) /\
  ext_ins Sext16 a b = Data (BitfieldMove@64 (1w, T, T, 0xFFFFw, 0xFFFFw, 0, 15, vreg b, vreg a)) /\
  ext_ins Sext32 a b = Data (BitfieldMove@64 (1w, T, T, 0xFFFFFFFFw, 0xFFFFFFFFw, 0, 31, vreg b, vreg a)) /\
  ext_ins Zext32 a b = Data (LogicalShiftedRegister@32 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, vreg b, 31w, vreg a))
End

Theorem ext_correct:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC [ext_ins f a b] ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a (ext_eval f (s.regs b))) ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = ms.PC + 4w
Proof
  rewrite_tac [code_at_def] >> strip_tac >> irule reg_step >> asm_rewrite_tac [] >>
  `a64_ok ms /\ ms.REG (vreg b) = s.regs b` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
  `vreg a <> 31w /\ vreg b <> 31w` by metis_tac [vreg_not] >>
  Cases_on `f` >> fs [ext_ins_def, ext_eval_def] >> imp_res_tac step_sxtb >> imp_res_tac step_sxth >> imp_res_tac step_sxtw >>
  imp_res_tac step_movw >> fs []
QED

(* ---- The divisions, by a divisor that is not zero ---- *)

(* A quotient is one instruction. A remainder is the quotient in x16, then msub: rb less the quotient times rc. *)
Definition div_code_def:
  div_code u a b c = [Data (Division@64 (1w, u, vreg c, vreg b, vreg a))]
End

Definition rem_code_def:
  rem_code u a b c =
    [Data (Division@64 (1w, u, vreg c, vreg b, 16w)); Data (MultiplyAddSub@64 (1w, T, vreg c, vreg b, 16w, vreg a))]
End

Theorem sub_of_add[local]:
  !a b r : 'a word. a = b + r ==> a - b = r
Proof
  rpt gen_tac >> disch_then SUBST1_TAC >> rewrite_tac [wordsTheory.WORD_ADD_SUB2]
QED

Theorem mod_msub[local]:
  !x y : word64. y <> 0w ==> x - (x // y) * y = word_mod x y
Proof
  rpt strip_tac >> match_mp_tac sub_of_add >>
  `0 < w2n y` by (Cases_on `y` >> fs []) >>
  drule arithmeticTheory.DIVISION >> disch_then (qspec_then `w2n x` (assume_tac o CONJUNCT1)) >>
  `n2w (w2n x DIV w2n y) * y = n2w (w2n x DIV w2n y * w2n y) : word64`
    by rewrite_tac [GSYM wordsTheory.word_mul_n2w, wordsTheory.n2w_w2n] >>
  rewrite_tac [wordsTheory.word_div_def, wordsTheory.word_mod_def] >>
  pop_assum (fn th => rewrite_tac [th, wordsTheory.word_add_n2w]) >>
  pop_assum (fn th => rewrite_tac [GSYM th, wordsTheory.n2w_w2n])
QED

Theorem rem_msub[local]:
  !x y : word64. y <> 0w ==> x - i2w (w2i x quot w2i y) * y = i2w (w2i x rem w2i y)
Proof
  rpt strip_tac >> match_mp_tac sub_of_add >>
  `w2i y <> 0` by simp [integer_wordTheory.w2i_eq_0] >>
  drule integerTheory.INT_REMQUOT >> disch_then (qspec_then `w2i x` (assume_tac o CONJUNCT1)) >>
  `i2w (w2i x quot w2i y) * y = i2w (w2i x quot w2i y * w2i y) : word64`
    by rewrite_tac [GSYM integer_wordTheory.word_i2w_mul, integer_wordTheory.i2w_w2i] >>
  pop_assum (fn th => rewrite_tac [th, integer_wordTheory.word_i2w_add]) >>
  pop_assum (fn th => rewrite_tac [GSYM th, integer_wordTheory.i2w_w2i])
QED

(* The value each division leaves. *)
Definition div_val_def:
  div_val u (x : word64) y = if u then x // y else i2w (w2i x quot w2i y)
End

Definition rem_val_def:
  rem_val u (x : word64) y = if u then word_mod x y else i2w (w2i x rem w2i y)
End

Theorem step_div[local]:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\ ms.REG rc <> 0w /\
  word_at ms.MEM ms.PC (enc (Data (Division@64 (1w, u, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (div_val u (ms.REG rb) (ms.REG rc)))
Proof
  Cases_on `u` >> strip_tac >> simp_tac std_ss [div_val_def]
  >- (mp_tac step_udiv >> asm_rewrite_tac [])
  >> mp_tac step_sdiv >> asm_simp_tac std_ss [integer_wordTheory.word_quot]
QED

Theorem rem_val_msub[local]:
  y <> 0w ==> x - div_val u x y * y = rem_val u x y
Proof
  strip_tac >> Cases_on `u` >> asm_simp_tac std_ss [div_val_def, rem_val_def, mod_msub, rem_msub]
QED

(* NDivu (u true) and NDivs. *)
Theorem div_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ a64_rel cx p s ms /\ s.regs c <> 0w /\ code_at ms.MEM ms.PC (div_code u a b c) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a (div_val u (s.regs b) (s.regs c))) ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = ms.PC + 4w
Proof
  rewrite_tac [div_code_def, code_at_def] >> strip_tac >> irule reg_step >> asm_rewrite_tac [] >>
  `a64_ok ms /\ ms.REG (vreg b) = s.regs b /\ ms.REG (vreg c) = s.regs c` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
  `vreg a <> 31w /\ vreg b <> 31w /\ vreg c <> 31w` by metis_tac [vreg_not] >>
  mp_tac (Q.INST [`ra` |-> `vreg a`, `rb` |-> `vreg b`, `rc` |-> `vreg c`] step_div) >> asm_rewrite_tac []
QED

(* NRemu (u true) and NRems. *)
Theorem rem_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ a64_rel cx p s ms /\ s.regs c <> 0w /\ code_at ms.MEM ms.PC (rem_code u a b c) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a (rem_val u (s.regs b) (s.regs c))) ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = ms.PC + 8w
Proof
  rewrite_tac [rem_code_def, code_at_def] >> strip_tac >>
  `a64_ok ms /\ ms.REG (vreg b) = s.regs b /\ ms.REG (vreg c) = s.regs c` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
  `vreg a <> 31w /\ vreg b <> 31w /\ vreg c <> 31w /\ vreg b <> 16w /\ vreg c <> 16w` by metis_tac [vreg_not] >>
  mp_tac (Q.INST [`ra` |-> `16w`, `rb` |-> `vreg b`, `rc` |-> `vreg c`] step_div) >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac (Q.INST [`r` |-> `16w`, `v` |-> `div_val u (s.regs b) (s.regs c)`] scratch_step) >>
  impl_tac >- asm_rewrite_tac [] >>
  qabbrev_tac `ms1 = set_x ms 16w (div_val u (s.regs b) (s.regs c))` >> strip_tac >>
  `a64_rel cx p s ms1` by metis_tac [rel_same] >>
  `a64_ok ms1` by fs [a64_same_def] >>
  `ms1.REG (vreg b) = s.regs b /\ ms1.REG (vreg c) = s.regs c /\ ms1.REG 16w = div_val u (s.regs b) (s.regs c)`
    by asm_simp_tac std_ss [combinTheory.APPLY_UPDATE_THM] >>
  mp_tac (Q.INST [`ra` |-> `vreg a`, `rb` |-> `16w`, `rc` |-> `vreg c`, `rd` |-> `vreg b`, `ms` |-> `ms1`] step_msub) >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> asm_simp_tac std_ss [rem_val_msub] >> strip_tac >>
  drule_all reg_step >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >> asm_rewrite_tac [] >> simp_tac (srw_ss()) []
QED

(* ---- Constants, shorter ---- *)

(* A constant below 2^32, always in two instructions, so that a pc's length does not depend on its value. *)
Definition li2_code_def:
  li2_code (r : word5) (v : word64) =
    [Data (MoveWide@64 (1w, MoveWideOp_Z, 0w, (15 >< 0) v, r)); Data (MoveWide@64 (1w, MoveWideOp_K, 1w, (31 >< 16) v, r))]
End

Theorem hw01[local]:
  w2n ((0w:word2 @@ (0w:word4)) : word6) = 0 /\ w2n ((1w:word2 @@ (0w:word4)) : word6) = 16
Proof
  EVAL_TAC
QED

Theorem li2_value[local]:
  !v : word64. v <+ 0x100000000w ==>
    bit_field_insert 31 16 ((31 >< 16) v : word16) (bit_field_insert 15 0 ((15 >< 0) v : word16) (0w : word64)) = v
Proof
  rpt strip_tac >> FULL_BBLAST_TAC
QED

Theorem li1_value[local]:
  !v : word64. v <+ 0x10000w ==> bit_field_insert 15 0 ((15 >< 0) v : word16) (0w : word64) = v
Proof
  rpt strip_tac >> FULL_BBLAST_TAC
QED

Theorem li2_correct:
  r <> 31w /\ v <+ 0x100000000w /\ a64_ok ms /\ code_at ms.MEM ms.PC (li2_code r v) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\ ms'.REG = (r =+ v) ms.REG /\
        ms'.PC = ms.PC + 8w
Proof
  rewrite_tac [li2_code_def, code_at_def] >> strip_tac >>
  mp_tac (Q.INST [`ra` |-> `r`, `hw` |-> `0w`, `i` |-> `(15 >< 0) (v:word64)`] step_movz) >>
  impl_tac >- asm_rewrite_tac [] >> rewrite_tac [hw01, arithmeticTheory.ADD_CLAUSES] >> strip_tac >>
  qabbrev_tac `ms1 = set_x ms r (bit_field_insert 15 0 ((15 >< 0) v : word16) 0w)` >>
  `a64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.SP_EL0 = ms.SP_EL0 /\ ms1.PC = ms.PC + 4w /\
   ms1.REG = (r =+ bit_field_insert 15 0 ((15 >< 0) v : word16) 0w) ms.REG`
    by (qunabbrev_tac `ms1` >> conj_tac >- (irule ok_set_x >> asm_rewrite_tac []) >> simp [set_x_def]) >>
  mp_tac (Q.INST [`ra` |-> `r`, `hw` |-> `1w`, `i` |-> `(31 >< 16) (v:word64)`, `ms` |-> `ms1`] step_movk) >>
  impl_tac >- asm_rewrite_tac [] >> rewrite_tac [hw01] >> strip_tac >>
  qexists_tac `set_x ms1 r (bit_field_insert (16 + 15) 16 ((31 >< 16) v : word16) (ms1.REG r))` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> conj_tac >> irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (irule ok_set_x >> asm_rewrite_tac [])
  >- asm_simp_tac (srw_ss()) [set_x_def]
  >- asm_simp_tac (srw_ss()) [set_x_def]
  >- asm_simp_tac (srw_ss()) [set_x_def, combinTheory.APPLY_UPDATE_THM, combinTheory.UPDATE_EQ, li2_value]
  >> asm_simp_tac (srw_ss()) [set_x_def]
QED

(* Any constant: one instruction when it fits 16 bits, else four. *)
Theorem hw_all[local]:
  w2n ((0w:word2 @@ (0w:word4)) : word6) = 0 /\ w2n ((1w:word2 @@ (0w:word4)) : word6) = 16 /\
  w2n ((2w:word2 @@ (0w:word4)) : word6) = 32 /\ w2n ((3w:word2 @@ (0w:word4)) : word6) = 48
Proof
  EVAL_TAC
QED

(* ---- Constants as the prototype writes them ----

   The halves of v that differ from the background, 0 or all ones whichever more halves are: movz or movn for the first, movk for the
   rest. *)
Definition movks_def:
  movks r [] = [] /\
  movks r ((hw, i) :: l) = Data (MoveWide@64 (1w, MoveWideOp_K, hw : word2, i : word16, r)) :: movks r l
End

Theorem movks_len:
  !l. LENGTH (movks r l) = LENGTH l
Proof
  Induct >> simp [movks_def] >> gen_tac >> PairCases_on `h` >> simp [movks_def]
QED

Definition ins_val_def:
  ins_val [] (u : word64) = u /\
  ins_val ((hw, i) :: l) u =
    ins_val l (bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) (i : word16) u)
End

Theorem movks_correct:
  !l ms. r <> 31w /\ a64_ok ms /\ code_at ms.MEM ms.PC (movks r l) ==>
    ?ms'. NRC a64_next (LENGTH l) ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\
          ms'.REG = (r =+ ins_val l (ms.REG r)) ms.REG /\ ms'.PC = ms.PC + n2w (4 * LENGTH l)
Proof
  Induct >- (rw [movks_def, ins_val_def] >> qexists_tac `ms` >> simp [combinTheory.UPDATE_APPLY_ID]) >>
  rpt gen_tac >> PairCases_on `h` >> rewrite_tac [movks_def, ins_val_def, code_at_def, listTheory.LENGTH] >> strip_tac >>
  mp_tac (Q.INST [`ra` |-> `r`, `hw` |-> `h0`, `i` |-> `h1`] step_movk) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `ms1 = set_x ms r (bit_field_insert (w2n ((h0 @@ (0w:word4)) : word6) + 15) (w2n ((h0 @@ (0w:word4)) : word6)) h1 (ms.REG r))` >>
  `a64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.PC = ms.PC + 4w /\ ms1.SP_EL0 = ms.SP_EL0`
    by (qunabbrev_tac `ms1` >> conj_tac >- (irule ok_set_x >> asm_rewrite_tac []) >> simp [set_x_def]) >>
  first_x_assum (qspec_then `ms1` mp_tac) >> impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
  qexists_tac `ms'` >> rpt conj_tac
  >- (rewrite_tac [arithmeticTheory.NRC] >> qexists_tac `ms1` >> asm_rewrite_tac [a64_next_def])
  >- asm_rewrite_tac []
  >- fs []
  >- fs []
  >- (asm_rewrite_tac [] >> qunabbrev_tac `ms1` >> simp [set_x_def, combinTheory.UPDATE_EQ, combinTheory.APPLY_UPDATE_THM])
  >> asm_rewrite_tac [arithmeticTheory.MULT_SUC] >> simp [GSYM wordsTheory.word_add_n2w]
QED

Definition halves_def:
  halves (v : word64) = [(0w : word2, (15 >< 0) v : word16); (1w, (31 >< 16) v); (2w, (47 >< 32) v); (3w, (63 >< 48) v)]
End

Definition lis_neg_def:
  lis_neg v <=> LENGTH (FILTER (\(hw : word2, i : word16). i = 0xFFFFw) (halves v)) > LENGTH (FILTER (\(hw, i). i = 0w) (halves v))
End

Definition lis_code_def:
  lis_code r v =
    let ng = lis_neg v ; l = FILTER (\(hw : word2, i : word16). i <> (if ng then 0xFFFFw else 0w)) (halves v) in
      case l of
      | [] => [Data (MoveWide@64 (1w, if ng then MoveWideOp_N else MoveWideOp_Z, 0w, 0w, r))]
      | (hw, i) :: rest => Data (MoveWide@64 (1w, if ng then MoveWideOp_N else MoveWideOp_Z, hw, if ng then ~i else i, r)) :: movks r rest
End

(* The value, whichever background: the first instruction's, then the rest's. *)
Theorem lis_value[local]:
  !ng v : word64.
    let l = FILTER (\(hw : word2, i : word16). i <> (if ng then 0xFFFFw else 0w)) (halves v) in
      case l of
      | [] => (if ng then ~(0w : word64) else 0w) = v
      | (hw, i) :: rest =>
          ins_val rest (if ng then ~bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) (~i) 0w
                        else bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) i 0w) = v
Proof
  rpt gen_tac >> Cases_on `ng` >> rw [LET_THM, halves_def, listTheory.FILTER, ins_val_def, hw_all] >> FULL_BBLAST_TAC
QED

Theorem lis_correct:
  a < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (lis_code (vreg a) v) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a v) ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = ms.PC + n2w (4 * LENGTH (lis_code (vreg a) v))
Proof
  strip_tac >> `a64_ok ms /\ a64_regs s ms` by fs [a64_rel_def, a64_st_def] >> `vreg a <> 31w` by metis_tac [vreg_not] >>
  mp_tac (Q.SPECL [`lis_neg v`, `v`] lis_value) >> qpat_x_assum `code_at _ _ _` mp_tac >>
  simp_tac std_ss [lis_code_def, LET_THM] >>
  Cases_on `FILTER (\(hw : word2, i : word16). i <> (if lis_neg v then 0xFFFFw else 0w)) (halves v)` >>
  simp_tac std_ss [] >> rpt strip_tac
  >- ((* one instruction *)
      fs [code_at_def] >>
      `NextStateARM8 ms = SOME (set_x ms (vreg a) v)`
        by (Cases_on `lis_neg v` >> fs []
            >- (mp_tac (Q.INST [`ra` |-> `vreg a`, `hw` |-> `0w`, `i` |-> `0w`] step_movn) >> impl_tac >- asm_rewrite_tac [] >>
                simp [hw_all] >> rw [] >> qpat_x_assum `_ = v` (SUBST1_TAC o SYM) >> BBLAST_TAC)
            >> mp_tac (Q.INST [`ra` |-> `vreg a`, `hw` |-> `0w`, `i` |-> `0w`] step_movz) >> impl_tac >- asm_rewrite_tac [] >>
            simp [hw_all] >> rw [] >> qpat_x_assum `_ = v` (SUBST1_TAC o SYM) >> BBLAST_TAC) >>
      drule_all reg_step >> simp_tac (srw_ss()) []) >>
  PairCases_on `h` >> fs [code_at_def] >>
  qabbrev_tac `base = if lis_neg v then ~bit_field_insert (w2n ((h0 @@ (0w:word4)) : word6) + 15) (w2n ((h0 @@ (0w:word4)) : word6)) (~h1) 0w
                       else bit_field_insert (w2n ((h0 @@ (0w:word4)) : word6) + 15) (w2n ((h0 @@ (0w:word4)) : word6)) h1 (0w : word64)` >>
  `NextStateARM8 ms = SOME (set_x ms (vreg a) base)`
    by (qunabbrev_tac `base` >> Cases_on `lis_neg v` >> fs []
        >- (irule step_movn >> asm_rewrite_tac [])
        >> irule step_movz >> asm_rewrite_tac []) >>
  qabbrev_tac `ms1 = set_x ms (vreg a) base` >>
  `a64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.PC = ms.PC + 4w /\ ms1.SP_EL0 = ms.SP_EL0 /\ ms1.REG = (vreg a =+ base) ms.REG`
    by (qunabbrev_tac `ms1` >> conj_tac >- (irule ok_set_x >> asm_rewrite_tac []) >> simp [set_x_def]) >>
  mp_tac (Q.INST [`r` |-> `vreg a`, `l` |-> `t`, `ms` |-> `ms1`] (SPEC_ALL movks_correct)) >>
  impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
  qexists_tac `ms'` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> conj_tac >- (irule relationTheory.RTC_SINGLE >> fs [a64_next_def, Abbr `ms1`]) >>
      irule arithmeticTheory.NRC_RTC >> goal_assum drule)
  >- (match_mp_tac (GEN_ALL rel_parts) >> qexists_tac `set_x ms (vreg a) v` >> rpt conj_tac
      >- (irule rel_set_x >> asm_rewrite_tac [])
      >- (asm_rewrite_tac [] >> simp [set_x_def, combinTheory.UPDATE_EQ, combinTheory.APPLY_UPDATE_THM])
      >- (asm_rewrite_tac [] >> simp [set_x_def])
      >- (asm_rewrite_tac [] >> simp [set_x_def])
      >> asm_rewrite_tac [])
  >- fs []
  >> asm_rewrite_tac [] >> simp [GSYM wordsTheory.word_add_n2w, arithmeticTheory.MULT_SUC, movks_len]
QED

(* The constants li and jal set. *)
Definition liv_code_def:
  liv_code r (v : word64) = lis_code r v
End

Theorem liv_correct:
  a < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (liv_code (vreg a) v) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a v) ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = ms.PC + n2w (4 * LENGTH (liv_code (vreg a) v))
Proof
  rewrite_tac [liv_code_def, lis_correct]
QED

(* ---- A compare with a constant, and a branch ---- *)

(* x16 := v; cmp r, x16; b.cnd. *)
Definition cmpi_code_def:
  cmpi_code (r : word5) (v : word64) cnd d =
    li2_code 16w v ++
    [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, 16w, 0w, r, 31w)); Branch (BranchConditional (off19 d, cnd))]
End

Theorem li2_len:
  LENGTH (li2_code r v) = 2
Proof
  simp [li2_code_def]
QED

Theorem cmpi_len:
  LENGTH (cmpi_code r v cnd d) = 4
Proof
  simp [cmpi_code_def, li2_code_def]
QED

Theorem cmpi_correct:
  r <> 31w /\ r <> 16w /\ v <+ 0x100000000w /\ a64_ok ms /\ low (ms.PC + 12w + off19 d) /\ code_at ms.MEM ms.PC (cmpi_code r v cnd d) ==>
  ?ms' f. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 17w = ms.REG 17w /\ f = sub_flags ms.PSTATE (ms.REG r) v /\
          ms'.PC = if ConditionTest (cnd, f.N, f.Z, f.C, f.V) then ms.PC + 12w + off19 d else ms.PC + 16w
Proof
  strip_tac >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE std_ss [cmpi_code_def, code_at_append, li2_len, code_at_def]) >>
  mp_tac (Q.INST [`r` |-> `16w`] li2_correct) >> impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.REG r = ms.REG r /\ ms1.REG 16w = v /\ ms1.REG 17w = ms.REG 17w`
    by (asm_simp_tac std_ss [combinTheory.APPLY_UPDATE_THM] >> simp_tac (srw_ss()) []) >>
  mp_tac (Q.INST [`rb` |-> `r`, `rc` |-> `16w`, `ms` |-> `ms1`] step_cmp) >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> asm_rewrite_tac [] >> strip_tac >>
  `low (ms.PC + 8w + 4w + off19 d)` by (qpat_x_assum `low _` mp_tac >> simp_tac (srw_ss()) []) >>
  mp_tac (Q.INST [`f` |-> `sub_flags ms1.PSTATE (ms.REG r) v`, `ms` |-> `ms1`] flags_bcond) >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) [sub_flags_def] >>
               qpat_x_assum `word_at _ _ (enc (Branch _))` mp_tac >> simp_tac (srw_ss()) []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `a64_same ms ms1`
    by (rewrite_tac [a64_same_def] >> asm_rewrite_tac [] >> simp_tac std_ss [combinTheory.APPLY_UPDATE_THM]) >>
  `a64_same ms ms2` by (irule same_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  qexistsl_tac [`ms2`, `sub_flags ms.PSTATE (ms.REG r) v`] >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >- asm_simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM]
  >- rewrite_tac []
  >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [sub_flags_def]
QED

(* Whether the register holds a number below n, and whether it holds r itself. *)
Theorem cmpi_lt:
  r <> 31w /\ r <> 16w /\ n < 2 ** 32 /\ a64_ok ms /\ low (ms.PC + 12w + off19 d) /\ code_at ms.MEM ms.PC (cmpi_code r (n2w n) 2w d) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 17w = ms.REG 17w /\
        ms'.PC = if w2n (ms.REG r) < n then ms.PC + 16w else ms.PC + 12w + off19 d
Proof
  strip_tac >> `(n2w n : word64) <+ 0x100000000w` by (fs [wordsTheory.WORD_LO]) >>
  drule_all cmpi_correct >> strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >>
  simp_tac (srw_ss()) [arm8_stepTheory.ConditionTest, sub_flags_def] >>
  `n2w n <=+ ms.REG r <=> ~(w2n (ms.REG r) < n)`
    by (`n < dimword (:64)` by fs [] >>
        asm_simp_tac std_ss [wordsTheory.WORD_LS, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >> decide_tac) >>
  asm_rewrite_tac [] >> Cases_on `w2n (ms.REG r) < n` >> asm_rewrite_tac []
QED

Theorem cmpi_ne:
  r <> 31w /\ r <> 16w /\ n < 2 ** 32 /\ a64_ok ms /\ low (ms.PC + 12w + off19 d) /\ code_at ms.MEM ms.PC (cmpi_code r (n2w n) 1w d) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 17w = ms.REG 17w /\
        ms'.PC = if w2n (ms.REG r) = n then ms.PC + 16w else ms.PC + 12w + off19 d
Proof
  strip_tac >> `(n2w n : word64) <+ 0x100000000w` by (fs [wordsTheory.WORD_LO]) >>
  drule_all cmpi_correct >> strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >>
  simp_tac (srw_ss()) [arm8_stepTheory.ConditionTest, sub_flags_def] >>
  `ms.REG r = n2w n <=> w2n (ms.REG r) = n` by (Cases_on `ms.REG r` >> fs []) >>
  asm_rewrite_tac [] >> Cases_on `w2n (ms.REG r) = n` >> asm_rewrite_tac []
QED

(* ---- A compare with a constant, then a branch on the flags ---- *)

(* cmp xr, #n when n fits 12 bits; else n into x16 and cmp xr, x16. *)
Definition cmpv_code_def:
  cmpv_code (r : word5) (n : num) =
    if n < 4096 then [Data (AddSubImmediate@64 (1w, T, T, w2w (n2w n : word12), r, 31w))]
    else li2_code 16w (n2w n) ++ [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, 16w, 0w, r, 31w))]
End

Theorem cmpv_len:
  LENGTH (cmpv_code r n) = if n < 4096 then 1 else 3
Proof
  rw [cmpv_code_def, li2_len]
QED

Theorem cmpv_correct:
  r <> 31w /\ r <> 16w /\ n < 2 ** 32 /\ a64_ok ms /\ code_at ms.MEM ms.PC (cmpv_code r n) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 17w = ms.REG 17w /\
        (?f. ms'.PSTATE = sub_flags f (ms.REG r) (n2w n)) /\ ms'.PC = ms.PC + n2w (4 * LENGTH (cmpv_code r n))
Proof
  strip_tac >> Cases_on `n < 4096`
  >- (qpat_x_assum `code_at _ _ _` mp_tac >> asm_rewrite_tac [cmpv_code_def, code_at_def] >> strip_tac >>
      mp_tac (Q.INST [`rb` |-> `r`, `i` |-> `n2w n`] step_cmpi) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
      `(w2w (n2w n : word12) : word64) = n2w n` by simp [wordsTheory.w2w_def] >>
      qexists_tac `THE (NextStateARM8 ms)` >> asm_rewrite_tac [optionTheory.THE_DEF] >> rpt conj_tac
      >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
      >- (fs [a64_same_def, a64_ok_def, sub_flags_def] >> metis_tac [aligned_off])
      >- simp []
      >- (qexists_tac `ms.PSTATE` >> simp [])
      >> simp [cmpv_len])
  >> qpat_x_assum `code_at _ _ _` mp_tac >> asm_rewrite_tac [cmpv_code_def] >>
  simp_tac std_ss [code_at_append, li2_len, code_at_def] >> strip_tac >>
  `(n2w n : word64) <+ 0x100000000w` by fs [wordsTheory.WORD_LO] >>
  mp_tac (Q.INST [`r` |-> `16w`, `v` |-> `n2w n`] li2_correct) >> impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.REG r = ms.REG r /\ ms1.REG 16w = n2w n /\ ms1.REG 17w = ms.REG 17w`
    by (asm_simp_tac std_ss [combinTheory.APPLY_UPDATE_THM] >> simp_tac (srw_ss()) []) >>
  mp_tac (Q.INST [`rb` |-> `r`, `rc` |-> `16w`, `ms` |-> `ms1`] step_cmp) >>
  impl_tac >- (asm_rewrite_tac [] >> fs [] >> simp_tac (srw_ss()) []) >> asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms1)` >> asm_rewrite_tac [optionTheory.THE_DEF] >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (`aligned 2 (ms.PC + 8w)` by (qpat_x_assum `a64_ok ms1` mp_tac >> asm_rewrite_tac [a64_ok_def] >> simp []) >>
      `aligned 2 (ms.PC + 12w)` by (`ms.PC + 12w = ms.PC + 8w + 4w` by simp [] >> metis_tac [aligned_off]) >>
      fs [a64_same_def, a64_ok_def, sub_flags_def, combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >> simp [])
  >- simp [combinTheory.APPLY_UPDATE_THM]
  >- (qexists_tac `ms1.PSTATE` >> simp [])
  >> simp [li2_len]
QED

(* A conditional branch, on the flags as they are. *)
Theorem bcond_correct:
  a64_ok ms /\ low (ms.PC + off19 d) /\ word_at ms.MEM ms.PC (enc (Branch (BranchConditional (off19 d, cnd)))) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG = ms.REG /\
        ms'.PC = if ConditionTest (cnd, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V) then ms.PC + off19 d else ms.PC + 4w
Proof
  strip_tac >> drule_all step_bcond >> strip_tac >> `aligned 2 ms.PC` by fs [a64_ok_def] >>
  qexists_tac `THE (NextStateARM8 ms)` >> asm_rewrite_tac [optionTheory.THE_DEF] >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (COND_CASES_TAC >- (irule same_goto >> metis_tac [aligned_off]) >> irule same_next >> asm_rewrite_tac [])
  >- (COND_CASES_TAC >> simp [goto_pc_def, next_pc_def])
  >> COND_CASES_TAC >> simp [goto_pc_def, next_pc_def]
QED

(* What b.hs, b.eq and b.ne test after a compare with n. *)
Theorem cmp_tests:
  n < 2 ** 64 ==>
  (ConditionTest (2w, (sub_flags f x (n2w n)).N, (sub_flags f x (n2w n)).Z, (sub_flags f x (n2w n)).C, (sub_flags f x (n2w n)).V)
     <=> ~(w2n (x : word64) < n)) /\
  (ConditionTest (0w, (sub_flags f x (n2w n)).N, (sub_flags f x (n2w n)).Z, (sub_flags f x (n2w n)).C, (sub_flags f x (n2w n)).V)
     <=> w2n x = n) /\
  (ConditionTest (1w, (sub_flags f x (n2w n)).N, (sub_flags f x (n2w n)).Z, (sub_flags f x (n2w n)).C, (sub_flags f x (n2w n)).V)
     <=> w2n x <> n)
Proof
  strip_tac >> simp [sub_flags_def, arm8_stepTheory.ConditionTest] >> Cases_on `x` >> fs [wordsTheory.WORD_LS] >> decide_tac
QED

(* The compare, then a conditional branch. *)
Theorem cmpvb_correct:
  r <> 31w /\ r <> 16w /\ n < 2 ** 32 /\ a64_ok ms /\ k = LENGTH (cmpv_code r n) /\
  low (ms.PC + n2w (4 * k) + off19 d) /\ code_at ms.MEM ms.PC (cmpv_code r n) /\
  code_at ms.MEM (ms.PC + n2w (4 * k)) [Branch (BranchConditional (off19 d, cnd))] ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 17w = ms.REG 17w /\
        ms'.PC = if ConditionTest (cnd, (sub_flags ms.PSTATE (ms.REG r) (n2w n)).N, (sub_flags ms.PSTATE (ms.REG r) (n2w n)).Z,
                                   (sub_flags ms.PSTATE (ms.REG r) (n2w n)).C, (sub_flags ms.PSTATE (ms.REG r) (n2w n)).V)
                 then ms.PC + n2w (4 * k) + off19 d else ms.PC + n2w (4 * k) + 4w
Proof
  strip_tac >> qpat_x_assum `code_at _ (_ + _) _` (strip_assume_tac o REWRITE_RULE [code_at_def]) >>
  drule_all cmpv_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `a64_ok ms1 /\ ms1.MEM = ms.MEM` by fs [a64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`] bcond_correct) >> impl_tac >- (asm_rewrite_tac [] >> rfs []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- (irule same_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >> asm_rewrite_tac [] >> fs [sub_flags_def]
QED

(* ---- The table of the code ---- *)

(* Entry i is the distance from the table to the code for pc i. *)
Definition table_at_def:
  table_at m (t : word64) (n : num) tab <=> !i. i < n ==> word_at m (t + n2w i << 2) (tab i)
End

(* With a pc below n in x17: adr x16, the table; ldrsw x17, [x16, x17, lsl #2]; add x16, x16, x17; br x16. *)
Definition jump_code_def:
  jump_code (t : 21 word) =
    [Address (F, sw2sw t, 16w);
     LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, T, 17w, ExtendType_UXTX, 2, 16w, 17w));
     Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, 17w, 0w, 16w, 16w));
     Branch (BranchRegister (16w, BranchType_JMP))]
End

Theorem mem_word_at_word[local]:
  word_at m a w ==> mem_word m a = w
Proof
  rw [word_at_def, arm8_stepTheory.mem_word_def] >> BBLAST_TAC
QED

Theorem aligned_entry[local]:
  aligned 2 (t : word64) ==> aligned 2 (t + x << 2)
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem jump_correct:
  a64_ok ms /\ code_at ms.MEM ms.PC (jump_code t) /\ base = ms.PC + sw2sw t /\ aligned 2 base /\
  table_at ms.MEM base n tab /\ i < n /\ ms.REG 17w = n2w i /\ dest = base + sw2sw (tab i) /\ aligned 2 dest /\ low dest ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.PC = dest
Proof
  rewrite_tac [jump_code_def, code_at_def] >> strip_tac >>
  mp_tac (Q.INST [`ra` |-> `16w`, `i` |-> `t`] step_adr) >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >>
  qpat_x_assum `base = _` (assume_tac o SYM) >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac (Q.INST [`r` |-> `16w`, `v` |-> `base`] scratch_step) >> impl_tac >- asm_rewrite_tac [] >>
  qabbrev_tac `ms2 = set_x ms 16w base` >> strip_tac >>
  `a64_ok ms2` by (imp_res_tac same_ok >> first_assum ACCEPT_TAC) >>
  `ms2.REG 17w = n2w i /\ ms2.REG 16w = base`
    by (asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM]) >>
  mp_tac (Q.INST [`rt` |-> `17w`, `rn` |-> `16w`, `rm` |-> `17w`, `ms` |-> `ms2`] step_ldrsw) >>
  impl_tac >- (asm_simp_tac std_ss [aligned_entry] >> simp_tac (srw_ss()) []) >>
  `mem_word ms.MEM (base + n2w i << 2) = tab i`
    by (irule mem_word_at_word >> qpat_x_assum `table_at _ _ _ _` mp_tac >> rewrite_tac [table_at_def] >>
        disch_then drule >> rewrite_tac []) >>
  asm_rewrite_tac [] >> strip_tac >>
  mp_tac (Q.INST [`r` |-> `17w`, `v` |-> `sw2sw ((tab (i:num)) : word32) : word64`, `ms` |-> `ms2`] scratch_step) >>
  impl_tac >- asm_rewrite_tac [] >>
  qabbrev_tac `ms3 = set_x ms2 17w (sw2sw (tab i))` >> strip_tac >>
  `a64_ok ms3` by (imp_res_tac same_ok >> first_assum ACCEPT_TAC) >>
  `ms3.REG 16w = base /\ ms3.REG 17w = sw2sw (tab i)`
    by (asm_rewrite_tac [] >> simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM]) >>
  `ms2.MEM = ms.MEM /\ ms3.MEM = ms.MEM` by asm_rewrite_tac [] >>
  `ms3.PC = ms.PC + 4w + 4w` by asm_rewrite_tac [] >>
  mp_tac (Q.INST [`ra` |-> `16w`, `rb` |-> `16w`, `rc` |-> `17w`, `ms` |-> `ms3`] step_add) >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> qpat_x_assum `word_at _ _ (enc (Data _))` mp_tac >>
               simp_tac (srw_ss()) []) >>
  asm_rewrite_tac [] >> qpat_x_assum `dest = _` (assume_tac o SYM) >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac (Q.INST [`r` |-> `16w`, `v` |-> `dest`, `ms` |-> `ms3`] scratch_step) >>
  impl_tac >- asm_rewrite_tac [] >>
  qabbrev_tac `ms4 = set_x ms3 16w dest` >> strip_tac >>
  `a64_ok ms4` by (imp_res_tac same_ok >> first_assum ACCEPT_TAC) >>
  `ms4.REG 16w = dest` by asm_simp_tac std_ss [combinTheory.APPLY_UPDATE_THM] >>
  `ms4.PC = ms.PC + 4w + 4w + 4w /\ ms4.MEM = ms.MEM` by asm_rewrite_tac [] >>
  mp_tac (Q.INST [`rb` |-> `16w`, `ms` |-> `ms4`] step_br) >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> qpat_x_assum `word_at _ _ (enc (Branch _))` mp_tac >>
               simp_tac (srw_ss()) []) >>
  asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `goto_pc ms4 dest` >>
  `a64_same ms4 (goto_pc ms4 dest)` by (irule same_goto >> asm_rewrite_tac []) >>
  `RTC a64_next ms4 (goto_pc ms4 dest)` by (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def]) >>
  rpt conj_tac
  >- chain_tac rtc_trans []
  >- chain_tac same_trans []
  >> simp_tac (srw_ss()) [goto_pc_def]
QED

(* ---- The earlier lemmas, over the whole relation ---- *)

(* Code that changes the VM's registers alone, as alu_code_correct, li_correct and mov_correct have it, keeps the rest. *)
Theorem rel_keeps:
  a64_rel cx p s ms /\ a64_keeps ms ms' /\ a64_regs (set_r s a v) ms' ==> a64_rel cx p (set_r s a v) ms'
Proof
  strip_tac >>
  `ms'.REG 0w = ms.REG 0w /\ ms'.REG 1w = ms.REG 1w /\ ms'.REG 7w = ms.REG 7w /\ ms'.REG 15w = ms.REG 15w /\
   ms'.REG 29w = ms.REG 29w /\ !wd. ms'.REG (lim_reg wd) = ms.REG (lim_reg wd)`
    by (fs [a64_keeps_def] >> metis_tac [vreg_not, lim_reg_not]) >>
  `ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\ a64_ok ms'` by fs [a64_keeps_def] >>
  `(set_r s a v).mem = s.mem /\ (set_r s a v).fuel = s.fuel` by simp [set_r_def] >>
  qpat_x_assum `a64_rel _ _ _ _` mp_tac >> rewrite_tac [a64_rel_def, a64_st_def, a64_mem_def] >> asm_rewrite_tac [] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
