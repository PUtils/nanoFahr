(* The tactic for the lemmas about an operation's Thumb code (thumbLower): run the code on tsem's abstract state and show each part
   of op_post. *)
structure thumbLowerLib =
struct

open HolKernel boolLib bossLib wordsLib blastLib machineTheory thumbStepTheory thumbLowerTheory

val awc_rws = [awc_fst, awc_carry, pairTheory.FST, pairTheory.SND];

val run_rws = [truns_def, trun_def, tsem_def, tset_def, tadd_def, tcmp_def, tshift_def, tok_def, combinTheory.APPLY_UPDATE_THM,
               LET_THM, ld2_def, st2_def, listTheory.APPEND,
               listTheory.LENGTH, bin_def, ltu_ops_def, shl_ops_def, shr_ops_def, sra_ops_def, mul_ops_def, umull_ops_def, mulhu_ops_def, cadd_ops_def, csub_ops_def, mov_tcode_def, code_at_def,
               addr_norm, wordsTheory.word_add_n2w, reg_off, half_write, op_post_def, op_pre_def];

(* BBLAST_TAC is quick on a goal without if-then-else on words, so each condition is split on first.
   Running the code keeps sums of words in the order the lemmas state them (register file or pc first), so it uses arith_ss and the
   record and instruction rewrites, not srw_ss, which reorders them. *)
val run_ss = arith_ss ++ simpLib.type_ssfrag ``:tstate`` ++ simpLib.type_ssfrag ``:tins`` ++ wordsLib.SIZES_ss;

(* trun and truns on a literal list, one instruction at a time and innermost first: c evaluates each tsem i x on a state x already
   evaluated. simp alone rewrites the outer tsem first, copying the inner one into every field, and the work grows exponentially with
   the length of the code. *)
fun TRUN_CONV c tm =
  (REWR_CONV (CONJUNCT1 trun_def) ORELSEC
   (REWR_CONV (CONJUNCT2 trun_def) THENC RAND_CONV c THENC TRUN_CONV c)) tm;
fun TRUNS_CONV c tm =
  (REWR_CONV (CONJUNCT1 truns_def) ORELSEC
   (REWR_CONV (CONJUNCT2 truns_def) THENC RAND_CONV (RAND_CONV (RAND_CONV c THENC TRUNS_CONV c)))) tm;
fun RUN_CONV c tm =
  case strip_comb tm of
    (f, [_, _]) => if same_const f ``trun`` then TRUN_CONV c tm
                   else if same_const f ``truns`` then TRUNS_CONV c tm else NO_CONV tm
  | _ => NO_CONV tm;
val code_rws = [op_post_def, bin_def, ld2_def, st2_def, listTheory.APPEND, mov_tcode_def, ltu_ops_def, shl_ops_def, shr_ops_def,
                sra_ops_def, mul_ops_def, umull_ops_def, mulhu_ops_def, cadd_ops_def, csub_ops_def];
fun run_tac (asl, w) =
  CONV_TAC (ONCE_DEPTH_CONV (RUN_CONV (SIMP_CONV run_ss (wordsTheory.n2w_11 :: run_rws @ map ASSUME asl)))) (asl, w);

(* For each of the registers regs: the two words it holds, and that their addresses are aligned. Then the code run, and each part of
   op_post. *)
(* The values an operation's code leaves, against the specification: BBLAST_TAC, after the ifs are split. *)
val value_tac =
  simp ([alu_eval_def, ext_eval_def, shift_bv] @ awc_rws) >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC;

fun op_tac_v vtac regs =
  rpt strip_tac >> full_simp_tac std_ss [op_pre_def] >>
  MAP_EVERY (fn t =>
    `mword ts.mem (ts.r 7w + n2w (8 * ^t)) = (31 >< 0) (s.regs ^t) /\
     mword ts.mem (ts.r 7w + n2w (8 * ^t + 4)) = (63 >< 32) (s.regs ^t) /\
     aligned 2 (ts.r 7w + n2w (8 * ^t)) /\ aligned 2 (ts.r 7w + n2w (8 * ^t + 4))`
      by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned])) regs >>
  full_simp_tac std_ss [code_at_def, bin_def, listTheory.APPEND, ld2_def, st2_def, mov_tcode_def, ltu_ops_def, shl_ops_def,
                        shr_ops_def, sra_ops_def, mul_ops_def, umull_ops_def, mulhu_ops_def, cadd_ops_def, csub_ops_def, addr_norm, wordsTheory.word_add_n2w] >>
  rewrite_tac code_rws >> run_tac >>
  full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  rpt conj_tac >>
  TRY (rpt strip_tac >> drule_at (Pos last) st2_frame >> asm_simp_tac std_ss [] >> NO_TAC) >>
  TRY (irule final_regs >> conj_tac >- asm_simp_tac std_ss [] >> qexists_tac `ts` >>
       asm_simp_tac run_ss [wordsTheory.n2w_11, combinTheory.APPLY_UPDATE_THM] >>
       TRY (irule write2_cong >> vtac) >> NO_TAC);


fun op_tac regs = op_tac_v value_tac regs;

(* Every 32-bit product in the goal, made a variable: what is left is additions, shifts and comparisons, for BBLAST_TAC. *)
fun gen_muls (asl, w) =
  let val ms = HOLset.listItems (HOLset.addList (empty_tmset,
                 find_terms (fn t => wordsSyntax.is_word_mul t andalso type_of t = ``:word32``) w))
  in MAP_EVERY (fn m => SPEC_TAC (m, genvar ``:word32``)) ms (asl, w) end;

end
