(* The method the float opcodes' ports run the VM's code with: run_float, which is vmOpsRunLib's run_op with the call to fop, float.pnk's
   entry point (hol/vm/vmFloatLib.sml's fop_split_tac). At that call the run splits on whether fop accepts the instruction's registers
   and immediate, fop_ok of the values the call's arguments have, and takes vmFloatCalls' lemma for that case; in
   the first, the register numbers are in bounds. It is a structure of its own so that the other opcodes' ports do not depend on the
   floating-point theories. *)
structure vmFloatRunLib =
struct
open HolKernel Parse boolLib bossLib vmTacsLib;

(* What the run needs of fop_ok: the three fields are registers. Its other conditions are equations, on the immediate and for some
   opcodes the third field, and as assumptions they would rewrite the fields in the goal but not in fop_ok's own assumption. *)
val fop_ok_regs = prove(``vmFloatCalls$fop_ok op a b cc imm ==> a <+ 16w /\ b <+ 16w /\ cc <+ 16w``,
  rewrite_tac [vmFloatCallsTheory.fop_ok_def] >> strip_tac >> asm_rewrite_tac [] >> EVAL_TAC);

(* The VM has tested the fields before the call, so in some branches they are known not to be what fop accepted: the assumptions about
   the instruction's bytes alone then contradict th, and the branch is closed. *)
fun refute_tac th (asl, w) =
  let fun has nms a = can (find_term (fn u => is_const u andalso List.exists (fn nm => String.isSubstring nm (fst (dest_const u))) nms)) a
      val small = List.filter (fn a => has ["code_byte"] a andalso
                                       not (has ["mem_load_byte", "byte_align", "fop_ok", "rep", "evaluate", "step"] a)) asl
      val cs = CONJUNCTS th
      val no = TAC_PROOF ((map concl cs @ small, F), fs [])
  in CONTR_TAC (List.foldl (fn (c, n) => PROVE_HYP c n) no cs) (asl, w) end;

fun callee tm = let val (dc, _) = pairSyntax.dest_pair (rand tm) in List.nth (snd (strip_comb dc), 2) end;
fun fop_tac facts (g as (asl, w)) =
  let val fvs = free_varsl (w :: asl)
      fun fop tm = is_dc tm andalso callee tm ~~ ``«fop»`` andalso List.all (fn v => op_mem aconv v fvs) (free_vars tm)
      val (prog, st) = pairSyntax.dest_pair (rand (find_term fop w))
      val (args, _) = listSyntax.dest_list (List.nth (snd (strip_comb prog), 3))
      val eval_c = prim_mk_const {Name = "eval", Thy = "panSem"}
      fun value a = rand (rand (rand (rhs (concl (SIMP_CONV (srw_ss()) (facts @ run_ss @ map ASSUME asl)
                                                    (list_mk_icomb (eval_c, [st, a])))))))
      val ok = list_mk_comb (``vmFloatCalls$fop_ok``, tl (map value args))
  in (ASM_CASES_TAC ok >| [
        first_assum (fn th => let val th' = SIMP_RULE (srw_ss()) facts (MATCH_MP fop_ok_regs th)
                              in refute_tac th' ORELSE (strip_assume_tac th' >> call_tac [vmFloatCallsTheory.call_fop_ok] facts) end),
        call_tac [vmFloatCallsTheory.call_fop_bad] facts]) g
  end handle HOL_ERR e => raise HOL_ERR e | _ => raise mk_HOL_ERR "vmFloatRunLib" "fop_tac" "no call to fop";

(* As run_op, by rounds: a round is one simplification, one call, or one split. A step runs unbounded and records the most rounds any
   branch took; run again without one of its facts, it may take twice that and twenty more. *)
val most_rounds = ref 0
fun run_rounds limit facts : tactic =
  let val fs = facts @ vmOpsRunLib.op_facts
      fun round d g =
        if (case limit of SOME l => d >= l | NONE => false) then ALL_TAC g
        else ((CHANGED_TAC (simp (fs @ run_ss)) ORELSE fop_tac fs ORELSE call_tac vmOpsRunLib.call_lems fs ORELSE IF_CASES_TAC)
              THEN (fn g' => (if Option.isSome limit then () else most_rounds := Int.max (!most_rounds, d + 1); round (d + 1) g'))) g
              handle HOL_ERR _ => ALL_TAC g
  in round 0 end
val _ = fpElab.add_method "run_float" (fn facts => fn g =>
          if !fpElab.rerunning then run_rounds (SOME (2 * !most_rounds + 20)) facts g
          else (most_rounds := 0; run_rounds NONE facts g));

end
