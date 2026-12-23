(* Backend T: the checked operations Cadd and Csub, branch-free (thumbLower's cadd_ops, csub_ops). The specification is turned into
   a word expression (cadd_w, csub_w, as in vm/arithScript.sml, whose theory is built on another heap), which BBLAST_TAC compares
   with what the code computes. *)
Theory thumbChecked
Ancestors
  machine ntl integer_word thumbStep thumbLower
Libs
  wordsLib blastLib intLib thumbLowerLib

local
open wordsTheory integer_wordTheory
in
val fit_iff = prove(``!v. w2i (i2w v : word64) = v <=> INT_MIN (:64) <= v /\ v <= INT_MAX (:64)``,
  gen_tac >> eq_tac >- metis_tac[w2i_le, w2i_ge] >> metis_tac[w2i_i2w]);
val checked_fit = prove(``!x y v. x <> INT_MINw /\ y <> INT_MINw ==>
   checked x y v = if w2i (i2w v : word64) = v then i2w v else INT_MINw``,
  rw[checked_def, undefined_word_def, fit_iff] >> fs[INT_MIN_def, INT_MAX_def, dimindex_64] >> TRY intLib.ARITH_TAC >>
  `v = -9223372036854775808` by intLib.ARITH_TAC >> rw[] >> EVAL_TAC);
val add_bits = prove(``!x s:word64. (((x ?? s) && (y ?? s)) >>> 63 <> 0w) <=> (word_msb x = word_msb y /\ word_msb x <> word_msb s)``,
  BBLAST_TAC);
val sub_bits = prove(``!x y s:word64. (((x ?? y) && (x ?? s)) >>> 63 <> 0w) <=> (word_msb x <> word_msb y /\ word_msb x <> word_msb s)``,
  BBLAST_TAC);
val cadd_w = prove(``!x y:word64. (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     if ((x ?? (x + y)) && (y ?? (x + y))) >>> 63 <> 0w then 1w << 63 else x + y) = checked x y (w2i x + w2i y)``,
  rpt gen_tac >> `1w << 63 = INT_MINw : word64` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x = INT_MINw \/ y = INT_MINw` >- (fs[checked_def, undefined_word_def]) >> fs[checked_fit, word_add_i2w, add_bits, GSYM overflow] >> rw[] >> fs[]);
val csub_w = prove(``!x y:word64. (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     if ((x ?? y) && (x ?? (x - y))) >>> 63 <> 0w then 1w << 63 else x - y) = checked x y (w2i x - w2i y)``,
  rpt gen_tac >> `1w << 63 = INT_MINw : word64` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x = INT_MINw \/ y = INT_MINw` >- (fs[checked_def, undefined_word_def]) >> fs[checked_fit, word_sub_i2w, sub_bits, GSYM sub_overflow] >> rw[] >> fs[]);
end

val checked_vtac =
  rewrite_tac [alu_eval_def, GSYM cadd_w, GSYM csub_w] >> simp awc_rws >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC;

Theorem cadd_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c cadd_ops) ==>
  op_post s a (alu_eval Cadd (s.regs b) (s.regs c)) ts (bin a b c cadd_ops)
Proof
  op_tac_v checked_vtac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem csub_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c csub_ops) ==>
  op_post s a (alu_eval Csub (s.regs b) (s.regs c)) ts (bin a b c csub_ops)
Proof
  op_tac_v checked_vtac [``a : num``, ``b : num``, ``c : num``]
QED
