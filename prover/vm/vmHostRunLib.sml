(* The method the host calls' ports run the VM's code with: run_host, which is vmOpsRunLib's run_op with what the two host calls add
   (hol/vm/vmHostLib.sml's host_lems). Those are the call lemmas for has_cap and for a load of the host's answer, and a call tactic
   that takes only calls the evaluation has reached, and tries each lemma in full, side conditions included: several lemmas match a
   call to store_le or load_le, and the first that matches need not hold. A hypothesis the call does not determine is simplified
   before it is matched against a fact, as in vmHostIoFpScript.sml's run_hostio. It is a structure of its own so that the other
   opcodes' ports do not depend on vmHost's and vmHostIo's. *)
structure vmHostRunLib =
struct
open HolKernel Parse boolLib bossLib vmTacsLib callsTheory funsTheory;

val host_lems = [vmHostFpTheory.call_has_cap, call_reg, call_next, call_fits, call_is_op, call_is_alu, call_store_le,
                 vmHostOpsFpTheory.call_load_answer, call_goto];

fun inst_call asl extra tm lem =
  let val lem0 = SPEC_ALL lem
      val (hyp, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = INST s1 (INST_TYPE ty lem0)
      val gvs = free_varsl (tm :: asl)
      fun simp_tm t = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss) t)) handle UNCHANGED => t
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown t = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars t)
            fun try_eq h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss @ map ASSUME asl) (lhs h)))
                           in fst (match_term (rhs h) v) end
            fun try_asm h = let val h' = simp_tm h in tryfind (fn a => fst (match_term h' a)) asl end
            fun resolve h = if is_eq h then (SOME (try_eq h) handle _ => (SOME (try_asm h) handle _ => NONE))
                            else (SOME (try_asm h) handle _ => NONE)
        in case List.mapPartial resolve (filter unknown hs) of
             [] => th
           | (sub :: _) => pass (INST sub th)
        end
  in pass lem1 end;

(* A call under a binder, in code not yet run, has a state that is a bound variable. *)
fun call_tac facts (g as (asl, w)) =
  let val fvs = free_varsl (w :: asl)
      val reached = List.filter (fn tm => List.all (fn v => op_mem aconv v fvs) (free_vars tm)) (find_terms is_dc w)
      fun use th = mp_tac th >>
        impl_tac >- (simp (facts @ run_ss) >> TRY (rpt conj_tac >> (decide_tac ORELSE FIRST_ASSUM MATCH_ACCEPT_TAC)) >> NO_TAC) >>
        disch_then (fn th => once_rewrite_tac [th])
      fun one (tm, lem) g = use (inst_call asl facts tm lem) g
  in FIRST (List.concat (map (fn tm => map (fn lem => one (tm, lem)) host_lems) reached)) g end;

(* A byte call's run is stated as reaching hostio_seg in some state u that the statement describes: when the evaluation is there, u is
   the state it is in. The call's result is then a pair of variables: the code around it takes the result apart once for each of the
   VM's variables, and each would copy the state. *)
fun reached_tac (g as (asl, w)) =
  let val (u, _) = dest_exists w
      val fvs = free_varsl (w :: asl)
      fun there tm = (let val (f, args) = strip_comb tm val (c, _) = pairSyntax.dest_pair (hd args)
                      in fst (dest_const f) = "evaluate" andalso is_const c andalso List.all (fn v => op_mem aconv v fvs) (free_vars tm) end)
                     handle HOL_ERR _ => false | Empty => false
      val ev = find_term there w
      val (_, st) = pairSyntax.dest_pair (rand ev)
  in if type_of u = type_of st
     then (EXISTS_TAC st THEN STRIP_ASSUME_TAC (ISPEC ev pairTheory.pair_CASES) THEN POP_ASSUM (fn th => REWRITE_TAC [th])) g
     else raise mk_HOL_ERR "vmHostRunLib" "reached_tac" "not there" end;

(* The VM tests whether the immediate is zero before it looks at the opcode, and a host call does not use the answer. In a branch of
   that test the immediate stays as the VM assembles it, so that the facts about what the host is given still match. *)
fun imm_zero tm = let val tm' = dest_neg tm handle HOL_ERR _ => tm val (l, r) = dest_eq tm'
                      fun has nm t = can (find_term (fn u => is_const u andalso String.isSubstring nm (fst (dest_const u)))) t
                      fun big t = has "word_or" t andalso has "code_byte" t
                  in type_of l = ``:word64`` andalso (big l orelse big r) end handle HOL_ERR _ => false;
val split_tac = IF_CASES_TAC THEN TRY (POP_ASSUM (fn th => if imm_zero (concl th) then ALL_TAC else NO_TAC));

(* As run_op, by rounds: a round is one simplification, one call, or one split. A step runs unbounded and records the most rounds any
   branch took; run again without one of its facts, it may take twice that and twenty more. *)
val most_rounds = ref 0
fun run_rounds limit facts : tactic =
  let val fs = facts @ vmOpsRunLib.op_facts
      fun round d g =
        if (case limit of SOME l => d >= l | NONE => false) then ALL_TAC g
        else ((CHANGED_TAC (simp (fs @ run_ss)) ORELSE reached_tac ORELSE call_tac fs ORELSE split_tac)
              THEN (fn g' => (if Option.isSome limit then () else most_rounds := Int.max (!most_rounds, d + 1); round (d + 1) g'))) g
              handle HOL_ERR _ => ALL_TAC g
  in round 0 end
(* What is known of the scratch buffers and of the host's answer is put in the simplifier's own order first: the buffers' addresses are
   sums, and the immediate the host is given an or of four bytes, and the evaluation leaves both reordered. *)
fun names nm th = can (find_term (fn u => is_const u andalso String.isSubstring nm (fst (dest_const u)))) (concl th);
val order_tac = RULE_ASSUM_TAC (fn th => if names "hblk" th orelse names "call_FFI" th then SIMP_RULE (srw_ss()) [] th else th);
val _ = fpElab.add_method "run_host" (fn facts =>
          order_tac THEN (fn g => if !fpElab.rerunning then run_rounds (SOME (2 * !most_rounds + 20)) facts g
                                  else (most_rounds := 0; run_rounds NONE facts g)));

end
