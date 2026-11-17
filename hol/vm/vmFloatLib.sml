(* The f64 module's opcodes, which vm_step hands to fop, float.pnk's entry point. The VM is run up to the call; the proof splits on
   whether fop accepts the instruction's registers and immediate, which is exactly whether the machine decodes it, and takes fop's call
   lemma for that case. The value written is fop_val, which vmFloatCalls proves is the machine's float function at ieee_ops. *)
structure vmFloatLib =
struct
open HolKernel Parse boolLib bossLib wordsLib blastLib vmTacsLib vmOpsLib machineTheory vmStepTheory vmFloatProgTheory
     vmFloatCallsTheory;

(* The VM tests the f64 module as mods & 1, the machine as word_bit 0: mods_bit, in either operand order, makes them one fact. *)
val mods_tac = RULE_ASSUM_TAC (REWRITE_RULE [mods_bit, ONCE_REWRITE_RULE [wordsTheory.WORD_AND_COMM] mods_bit]);

(* What the float opcodes assume beyond op_hyp: fop is in the code table, and the machine's float functions are IEEE's. *)
fun float_hyp n = ``^(op_hyp n) /\ float_in t.code /\ fo = ieee_ops``;

(* The call to fop, and a case split on fop_ok of the values its arguments have. *)
fun is_fop t = (let val (f, args) = strip_comb t val (c, _) = pairSyntax.dest_pair (hd args)
                    val (dc, dargs) = strip_comb c
                in fst (dest_const f) = "evaluate" andalso fst (dest_const dc) = "DecCall" andalso List.nth (dargs, 2) ~~ ``«fop»`` end)
               handle _ => false;
fun fop_split_tac (g as (asl, w)) =
  (let val tm = find_term is_fop w
       val (prog, st) = pairSyntax.dest_pair (rand tm)
       val args = fst (listSyntax.dest_list (List.nth (snd (strip_comb prog), 3)))
       val eval_c = prim_mk_const {Name = "eval", Thy = "panSem"}
       fun value a = rand (rand (rand (rhs (concl (SIMP_CONV (srw_ss()) (mem_ss @ run_ss @ map ASSUME asl) (list_mk_icomb (eval_c, [st, a])))))))
   in ASM_CASES_TAC (list_mk_comb (``fop_ok``, tl (map value args))) g end)
  handle HOL_ERR e => raise HOL_ERR e | e => raise ERR "fop_split_tac" (General.exnMessage e);

(* Accepted: the operands are registers, fop computes and writes through next. Refused: either the bytes say otherwise, which closes
   the branch, or fop traps Illegal as the machine's decode does. *)
val ok_tac = qpat_assum `fop_ok _ _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) (fop_ok_def :: mem_ss)) >>
  TRY (fs[] >> NO_TAC) >> run_tac (call_fop_ok :: call_lems) mem_ss;
val bad_tac =
  (qpat_assum `~fop_ok _ _ _ _ _` (mp_tac o SIMP_RULE (srw_ss()) (fop_ok_def :: mem_ss)) >> asm_simp_tac (srw_ss()) [] >> NO_TAC) ORELSE
  (qpat_assum `~fop_ok _ _ _ _ _` (K ALL_TAC) >> run_tac (call_fop_bad :: call_lems) mem_ss);

fun float_thm n = (``^(float_hyp n) ==> ^vm_concl``,
  setup_lems call_lems mem_ss >> mods_tac >> TRY fop_split_tac >> TRY ok_tac >> TRY bad_tac >>
  TRY (qpat_x_assum `fo = _` SUBST_ALL_TAC) >> leaf_tac >> simp[fop_val_ieee, fbin_eval_def, fun1_eval_def]);
end
