(* Backend T: NAlu Cmul, the checked product, inline (thumbLower's cmul_ops). The code is mulhu_ops, then cmul_fix_ops, then
   mulc_ops, each proved once as a block (thumbMul's mulhu_block and mul_block) and stepped over here, then cmul_end_ops and the
   stores. The specification is turned into words over the high and low products (cmul_eq, from vm/arithScript.sml's cmul_w, whose
   theory is built on another heap), and BBLAST_TAC compares it with the code. *)
Theory thumbCmul
Ancestors
  machine ntl integer_word thumbStep thumbLower thumbMul
Libs
  wordsLib blastLib intLib thumbLowerLib

(* The specification as words (vm/arithScript.sml's cmul_w; that theory is built on another heap). *)
local
open arithmeticTheory wordsTheory bitTheory integer_wordTheory
in
val fit_iff = prove(``!v. w2i (i2w v : word64) = v <=> INT_MIN (:64) <= v /\ v <= INT_MAX (:64)``,
  gen_tac >> eq_tac >- metis_tac[w2i_le, w2i_ge] >> metis_tac[w2i_i2w]);
val checked_fit = prove(``!x y v. x <> INT_MINw /\ y <> INT_MINw ==>
   checked x y v = if w2i (i2w v : word64) = v then i2w v else INT_MINw``,
  rw[checked_def, undefined_word_def, fit_iff] >> fs[INT_MIN_def, INT_MAX_def, dimindex_64] >> TRY intLib.ARITH_TAC >>
  `v = -9223372036854775808` by intLib.ARITH_TAC >> rw[] >> EVAL_TAC);
val sw_i2w = prove(``!w:word64. sw2sw w : word128 = i2w (w2i w)``,
  gen_tac >> `sw2sw (i2w (w2i w) : word64) : word128 = i2w (w2i w)` by (irule sw2sw_i2w >> simp[w2i_le, w2i_ge]) >> fs[]);
val w2i_sw = prove(``!w:word64. w2i (sw2sw w : word128) = w2i w``,
  gen_tac >> rw[sw_i2w] >> irule w2i_i2w >>
  mp_tac (Q.ISPEC `w:word64` w2i_le) >> mp_tac (Q.ISPEC `w:word64` w2i_ge) >> simp[INT_MIN_def, INT_MAX_def] >> intLib.ARITH_TAC);
val sw_split = prove(``!x:word64. sw2sw x : word128 = w2w x - (if word_msb x then 18446744073709551616w else 0w)``,
  gen_tac >> Cases_on `word_msb x` >> asm_rewrite_tac[] >> rpt (pop_assum mp_tac) >> BBLAST_TAC);
val prod_split = prove(``!(x:word64) (y:word64). sw2sw x * sw2sw y : word128 =
    (w2w x * w2w y : word128) - (((if word_msb x then w2w y else 0w) + (if word_msb y then w2w x else 0w)) << 64)``,
  rpt gen_tac >> rewrite_tac[sw_split, WORD_MUL_LSL] >> rw[] >> srw_tac[WORD_ARITH_ss][WORD_LEFT_ADD_DISTRIB, WORD_RIGHT_ADD_DISTRIB, WORD_LEFT_SUB_DISTRIB, WORD_RIGHT_SUB_DISTRIB]);
val hi_shift = prove(``!Z K:word128. (w2w ((Z - (K << 64)) >>> 64) : word64) = w2w (Z >>> 64) - w2w K``, BBLAST_TAC);
val lo_shift = prove(``!Z K:word128. (w2w (Z - (K << 64)) : word64) = w2w Z``, BBLAST_TAC);
val w2w_K = prove(``!(x:word64) (y:word64). (w2w ((if word_msb x then w2w y else 0w) + (if word_msb y then w2w x else 0w) : word128) : word64) =
     (if word_msb x then y else 0w) + (if word_msb y then x else 0w)``,
  rpt gen_tac >> rw[] >> BBLAST_TAC);
val Z_eq = prove(``!(x:word64) (y:word64). (w2w x * w2w y : word128) = n2w (w2n x * w2n y)``,
  rw[w2w_def, word_mul_n2w]);
val prod_lt = prove(``!(x:word64) (y:word64). w2n x * w2n y < 2 ** 128``,
  rpt gen_tac >> `w2n x <= 18446744073709551615 /\ w2n y <= 18446744073709551615` by (
     mp_tac (Q.ISPEC `x:word64` w2n_lt) >> mp_tac (Q.ISPEC `y:word64` w2n_lt) >> simp[]) >>
  `w2n x * w2n y <= 18446744073709551615 * 18446744073709551615` by (irule LESS_MONO_MULT2 >> simp[]) >> fs[]);
val Z_hi = prove(``!(x:word64) (y:word64). (w2w ((w2w x * w2w y : word128) >>> 64) : word64) = n2w ((w2n x * w2n y) DIV 2 ** 64)``,
  rpt gen_tac >> rewrite_tac[Z_eq] >>
  `w2n ((n2w (w2n x * w2n y) : word128) >>> 64) = (w2n x * w2n y) DIV 2 ** 64` by (
     simp[w2n_lsr] >> mp_tac (SPEC_ALL prod_lt) >> simp[]) >>
  simp[w2w_def]);
val Z_lo = prove(``!(x:word64) (y:word64). (w2w (w2w x * w2w y : word128) : word64) = x * y``,
  rpt gen_tac >> rewrite_tac[Z_eq] >> simp[w2w_n2w] >> Cases_on `x` >> Cases_on `y` >> simp[word_mul_n2w]);
val int_mul_le = prove(``!m n M N. m <= M /\ n <= N ==> &m * &n <= &M * &N : int``,
  rw[integerTheory.INT_MUL] >> irule LESS_MONO_MULT2 >> simp[]);
val prod_val = prove(``!(x:word64) (y:word64). w2i (sw2sw x * sw2sw y : word128) = w2i x * w2i y``,
  rpt gen_tac >> rewrite_tac[sw_i2w] >>
  `i2w (w2i x) * i2w (w2i y) : word128 = i2w (w2i x * w2i y)` by (
     `w2i (i2w (w2i x) : word128) = w2i x /\ w2i (i2w (w2i y) : word128) = w2i y` by metis_tac[w2i_sw, sw_i2w] >>
     metis_tac[word_mul_i2w]) >>
  pop_assum SUBST1_TAC >> irule w2i_i2w >>
  `ABS (w2i x) <= 2 ** 63 /\ ABS (w2i y) <= 2 ** 63` by (
     mp_tac (Q.ISPEC `x:word64` w2i_le) >> mp_tac (Q.ISPEC `x:word64` w2i_ge) >>
     mp_tac (Q.ISPEC `y:word64` w2i_le) >> mp_tac (Q.ISPEC `y:word64` w2i_ge) >>
     simp[INT_MIN_def, INT_MAX_def, integerTheory.INT_ABS] >> rw[] >> intLib.ARITH_TAC) >>
  `ABS (w2i x * w2i y) <= 2 ** 126` by (
     rewrite_tac[GSYM integerTheory.INT_ABS_MUL] >>
     `?m. ABS (w2i x) = &m` by metis_tac[integerTheory.INT_OF_NUM, integerTheory.INT_ABS_POS] >>
     `?n. ABS (w2i y) = &n` by metis_tac[integerTheory.INT_OF_NUM, integerTheory.INT_ABS_POS] >>
     fs[] >> `&m * &n <= &(2 ** 63) * &(2 ** 63) : int` by (irule int_mul_le >> fs[]) >> fs[]) >>
  fs[INT_MIN_def, INT_MAX_def, integerTheory.INT_ABS] >> pop_assum mp_tac >> rw[] >> intLib.ARITH_TAC);
val fit128 = prove(``!P:word128. (w2i (w2w P : word64) = w2i P) <=> (w2w (P >>> 64) : word64) = (w2w P : word64) >> 63``,
  gen_tac >> `w2i (w2w P : word64) = w2i (sw2sw (w2w P : word64) : word128)` by simp[w2i_sw] >>
  pop_assum SUBST1_TAC >> simp[w2i_11] >> BBLAST_TAC);
val msb_shr = prove(``!x:word64. (x >>> 63 <> 0w) <=> word_msb x``, BBLAST_TAC);
val hi_eq = prove(``!(x:word64) (y:word64). (w2w ((sw2sw x * sw2sw y : word128) >>> 64) : word64) =
     n2w ((w2n x * w2n y) DIV 2 ** 64) - (if word_msb x then y else 0w) - (if word_msb y then x else 0w)``,
  rpt gen_tac >> rewrite_tac[prod_split, hi_shift, Z_hi, w2w_K] >> rw[] >> srw_tac[WORD_ARITH_ss][WORD_LEFT_ADD_DISTRIB]);
val lo_eq = prove(``!(x:word64) (y:word64). (w2w (sw2sw x * sw2sw y : word128) : word64) = x * y``,
  rewrite_tac[prod_split, lo_shift, Z_lo]);
val cmul_fit = prove(``!(x:word64) (y:word64). (w2i (x * y) = w2i x * w2i y) <=>
     n2w ((w2n x * w2n y) DIV 2 ** 64) - (if word_msb x then y else 0w) - (if word_msb y then x else 0w) = (x * y) >> 63``,
  rpt gen_tac >> rewrite_tac[GSYM lo_eq, GSYM prod_val, GSYM hi_eq, fit128]);
val COND_SWAP_NOT = prove(``!c a b. (if ~c then a else b) = if c then b else a``, rw[]);
val nest = prove(``!a b (h:word64) x y. (if b then (if a then h - y else h) - x else (if a then h - y else h)) =
     h - (if a then y else 0w) - (if b then x else 0w)``, rw[]);
val cmul_w = prove(``!(x:word64) (y:word64). (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     let hi0 = n2w ((w2n x * w2n y) DIV 2 ** 64) in
     let hi1 = (if x >>> 63 <> 0w then hi0 - y else hi0) in
     let hi2 = (if y >>> 63 <> 0w then hi1 - x else hi1) in
     if hi2 <> (x * y) >> 63 then 1w << 63 else x * y) = checked x y (w2i x * w2i y)``,
  rpt gen_tac >> `1w << 63 = INT_MINw : word64` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x = INT_MINw \/ y = INT_MINw` >- (fs[checked_def, undefined_word_def]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >> asm_simp_tac std_ss [checked_fit, word_mul_i2w, msb_shr, LET_THM, nest, cmul_fit] >> rewrite_tac[COND_SWAP_NOT]);
end

(* With H the high word (alu_eval Mulhu) and P the low one (x * y). *)
Theorem cmul_eq[local]:
  !x y : word64. alu_eval Cmul x y =
    if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
    if alu_eval Mulhu x y - (if word_msb x then y else 0w) - (if word_msb y then x else 0w) <> (x * y) >> 63 then 1w << 63
    else x * y
Proof
  rpt gen_tac >> rewrite_tac [alu_eval_def, GSYM cmul_w] >> simp_tac std_ss [LET_THM] >>
  Q.SPEC_TAC (`n2w ((w2n x * w2n y) DIV 2 ** 64) : word64`, `h`) >> gen_tac >>
  rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

(* What cmul_fix_ops computes, by halves: each masked operand is a half of (if x < 0 then y else 0), and subs then sbcs give the
   halves of a 64-bit difference. *)
Theorem w2n31[local]:
  w2n (31w : word5) = 31
Proof
  EVAL_TAC
QED

Theorem mask_halves[local]:
  !(x : word64) (y : word64).
    (((31 >< 0) y : word32) && word_asr ((63 >< 32) x : word32) 31 = (31 >< 0) (if word_msb x then y else 0w)) /\
    (((63 >< 32) y : word32) && word_asr ((63 >< 32) x : word32) 31 = (63 >< 32) (if word_msb x then y else 0w))
Proof
  rpt gen_tac >> Cases_on `word_msb x` >> asm_rewrite_tac [] >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem sub_halves[local]:
  !(X : word64) (Y : word64).
    (FST (add_with_carry ((31 >< 0) X, ~((31 >< 0) Y), T)) = ((31 >< 0) (X - Y) : word32)) /\
    (FST (add_with_carry ((63 >< 32) X, ~((63 >< 32) Y : word32), FST (SND (add_with_carry ((31 >< 0) X, ~((31 >< 0) Y : word32), T))))) =
      ((63 >< 32) (X - Y) : word32))
Proof
  rewrite_tac [awc_fst, awc_carry] >> rpt gen_tac >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem cmul_lengths[local]:
  LENGTH (mulhu_ops b c) = 112 /\ LENGTH (cmul_fix_ops b c) = 27 /\ LENGTH (mulc_ops b c) = 28 /\
  LENGTH (cmul_end_ops b c) = 31 /\ LENGTH (st2 a) = 2 /\ LENGTH (cmul_ops a b c) = 200
Proof
  simp_tac std_ss [cmul_ops_def, mulhu_ops_def, cmul_fix_ops_def, mulc_ops_def, cmul_end_ops_def, st2_def, ld2_def, mul_ops_def,
                   umull_ops_def, listTheory.LENGTH, listTheory.LENGTH_APPEND, listTheory.APPEND]
QED

(* The value goal: name the 64-bit words the code works on (K, the corrected high half; P, the low product; the operands), then
   split on the specification's tests and bit-blast. *)
val kpat = ``(x:word64) - (if word_msb (y:word64) then (z:word64) else 0w) - (if word_msb z then y else 0w)``;
fun gen_pat pat v (asl, g) = let val k = find_term (can (match_term pat)) g in SPEC_TAC (k, mk_var (v, type_of k)) (asl, g) end;
fun gen_xy (asl, g) =
  let val p = find_term (can (match_term ``(x:word64) * y``)) g; val (x, y) = wordsSyntax.dest_word_mul p
  in (SPEC_TAC (p, ``P:word64``) >> SPEC_TAC (x, ``x:word64``) >> SPEC_TAC (y, ``y:word64``)) (asl, g) end;
val cmul_vtac =
  rewrite_tac [cmul_eq, w2n31, mask_halves] >> rewrite_tac [sub_halves] >> gen_pat kpat "K" >> gen_xy >> rpt gen_tac >>
  simp awc_rws >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC;

Theorem cmul_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (cmul_ops a b c) ==>
  op_post s a (alu_eval Cmul (s.regs b) (s.regs c)) ts (cmul_ops a b c)
Proof
  rpt strip_tac >> full_simp_tac std_ss [op_pre_def] >>
  MAP_EVERY (fn t =>
    `mword ts.mem (ts.r 7w + n2w (8 * ^t)) = (31 >< 0) (s.regs ^t) /\
     mword ts.mem (ts.r 7w + n2w (8 * ^t + 4)) = (63 >< 32) (s.regs ^t) /\
     aligned 2 (ts.r 7w + n2w (8 * ^t)) /\ aligned 2 (ts.r 7w + n2w (8 * ^t + 4))`
      by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]))
    [``a : num``, ``b : num``, ``c : num``] >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE std_ss [cmul_ops_def, code_at_append, cmul_lengths, addr_norm]) >>
  rewrite_tac [op_post_def, cmul_lengths] >>
  (* mulhu_ops *)
  drule_all mulhu_block >>
  rewrite_tac [cmul_ops_def, trun_append, truns_append] >>
  Q.SPEC_TAC (`trun (mulhu_ops b c) ts`, `t1`) >> gen_tac >> strip_tac >> asm_rewrite_tac [] >>
  (* cmul_fix_ops *)
  qpat_x_assum `code_at _ _ (cmul_fix_ops _ _)` (strip_assume_tac o
    SIMP_RULE std_ss [code_at_def, cmul_fix_ops_def, ld2_def, listTheory.APPEND, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [cmul_fix_ops_def, ld2_def, listTheory.APPEND] >> run_tac >>
  (* mulc_ops *)
  qmatch_goalsub_abbrev_tac `trun (mulc_ops b c) t2` >>
  `t2.mem = ts.mem /\ t2.r 7w = ts.r 7w /\ t2.r 6w = ts.r 6w /\ t2.pc = ts.pc + 278w`
    by (qunabbrev_tac `t2` >> asm_simp_tac run_ss [wordsTheory.n2w_11, combinTheory.APPLY_UPDATE_THM]) >>
  `thumb_regs s t2` by metis_tac [thumb_regs_cong] >>
  qpat_x_assum `Abbrev _` (mp_tac o SIMP_RULE run_ss [wordsTheory.n2w_11, combinTheory.APPLY_UPDATE_THM] o
    AP_TERM ``tstate_r12`` o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac (Q.INST [`ts` |-> `t2`] mul_block) >> impl_tac >- asm_rewrite_tac [] >>
  Q.SPEC_TAC (`trun (mulc_ops b c) t2`, `t3`) >> gen_tac >> strip_tac >> asm_rewrite_tac [] >>
  (* cmul_end_ops and the stores *)
  qpat_x_assum `code_at _ _ (cmul_end_ops _ _)` (strip_assume_tac o
    SIMP_RULE std_ss [code_at_def, cmul_end_ops_def, listTheory.APPEND, addr_norm, wordsTheory.word_add_n2w]) >>
  qpat_x_assum `code_at _ _ (st2 _)` (strip_assume_tac o
    SIMP_RULE std_ss [code_at_def, st2_def, listTheory.APPEND, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [GSYM trun_append, GSYM truns_append] >> rewrite_tac [cmul_end_ops_def, st2_def, listTheory.APPEND] >>
  run_tac >> strip_tac >>
  asm_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >> rpt conj_tac >>
  TRY (rpt strip_tac >> drule_at (Pos last) st2_frame >> asm_simp_tac std_ss [] >> NO_TAC) >>
  irule final_regs >> conj_tac >- asm_simp_tac std_ss [] >> qexists_tac `ts` >>
  asm_simp_tac run_ss [wordsTheory.n2w_11, combinTheory.APPLY_UPDATE_THM] >> irule write2_cong >>
  cmul_vtac
QED
