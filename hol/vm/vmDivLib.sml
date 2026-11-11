(* What divs and rems need beyond op_thm: the VM divides magnitudes and negates, testing signs as x >>> 63; the machine has
   i2w (w2i x quot w2i y) and rem. HOL's word_quot and word_rem are the same sign cases, which joins them.
   The evaluation is told that x >>> 63 is 1w or 0w as word_msb x says, so it splits on the sign itself, and the VM's sign comparison
   is then worked out in each branch rather than split again: no branch has contradicting sign facts. *)
structure vmDivLib =
struct
open HolKernel Parse boolLib bossLib preamble wordsLib blastLib vmTacsLib
     panSemTheory panLangTheory vmProgTheory machineTheory arithTheory helpersTheory callsTheory funsTheory vmStepTheory vmOpsLib;

val lsr63 = prove(``(x : word64) >>> 63 = if word_msb x then 1w else 0w``,
  Cases_on `word_msb x` >> pop_assum mp_tac >> BBLAST_TAC);

val sdiv_setup_tac =
  rpt strip_tac >>
  `!j. j < 8 ==> mem_load_byte t.memory t.memaddrs t.be (c + (n2w s.pc << 3) + n2w j) = SOME (p.code_byte (8 * s.pc + j)) /\
                 ~MEM (byte_align (c + (n2w s.pc << 3) + n2w j)) (ctrl k) /\
                 (!i. i < 16 ==> byte_align (c + (n2w s.pc << 3) + n2w j) <> r + (n2w i << 3))` by metis_tac[code_bytes] >>
  qpat_x_assum `!j. j < 8 ==> _` (fn th =>
    map_every (fn j => mp_tac (Q.SPEC j th) >> simp_tac (srw_ss()) [] >> strip_tac) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  fs[rep_def, layout_def, ctrl_def, stat_code_def] >>
  qpat_assum `!i. i < 16 ==> t.memory (r + (n2w i << 3)) = _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_assum `!i. i < 16 ==> r + (n2w i << 3) IN _ /\ _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  `p.code_len < 2 ** 64` by fs[] >>
  `n2w s.fuel <> (0w : word64) /\ (n2w s.pc : word64) <+ n2w p.code_len` by simp[nums] >>
  simp[vm_step_body_def] >> run_tac call_lems (lsr63 :: mem_ss);

(* Each goal is now one sign case: the VM's result, made of // or word_mod and -1w *, equal to the machine's i2w (w2i x quot w2i y)
   or rem. That is turned into word_quot x y (or word_rem), y <> 0w taken from the assumptions, which is unfolded on the sign facts
   alone. No simp over the assumptions, and -1w * w is rewritten to -w, never the other way: -1w is itself a negation. *)
fun bridge th0 (asl, w) =
  let val pat = rhs (snd (dest_imp (snd (strip_forall (concl th0)))))
      val t = find_term (can (match_term pat)) w
      val th = PART_MATCH (rhs o snd o dest_imp) th0 t
      val nz = fst (dest_imp (concl th))
      val nzth = tryfind (fn a => if aconv a nz then ASSUME a else raise ERR "bridge" "") asl
  in ONCE_REWRITE_TAC [GSYM (MP th nzth)] (asl, w) end;
fun is_sign a = can (match_term ``word_msb (x : word64)``) a orelse can (match_term ``~word_msb (x : word64)``) a;
val sdiv_tac =
  rpt (bridge integer_wordTheory.word_quot ORELSE bridge integer_wordTheory.word_rem) >>
  (fn (asl, w) => rewrite_tac ([wordsTheory.word_quot_def, wordsTheory.word_rem_def] @ map ASSUME (filter is_sign asl)) (asl, w)) >>
  rewrite_tac[GSYM wordsTheory.WORD_NEG_MUL] >> TRY (simp_tac (srw_ss()) [] >> NO_TAC);

fun sdiv_thm n = (``^(op_hyp n) ==> ^vm_concl``, sdiv_setup_tac >> leaf_tac >> sdiv_tac);
end
