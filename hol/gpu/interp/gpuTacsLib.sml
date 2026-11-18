(* Copied from hol/vm/vmTacsLib.sml. The tactics that evaluate the VM's Pancake: evaluate_def without its loop and call rules, the call lemmas applied by call_tac, and
   run_tac, which alternates simp, calls and case splits until nothing changes. *)
structure gpuTacsLib =
struct
open HolKernel Parse boolLib bossLib finite_mapTheory panSemTheory panLangTheory wordsTheory;

(* evaluate_def without its While and DecCall clauses: loops are unfolded by hand, calls through the call lemmas. *)
val has_con = fn c => fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = c)) l end) handle _ => false;
val ev_core = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th)) (CONJUNCTS evaluate_def));
val run_ss = [ev_core, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
              wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, is_valid_value_def,
              lookup_kvar_def, set_kvar_def, set_var_def, res_var_def, empty_locals_def, pan_op_def,
              DOMSUB_FUPDATE_THM, DOMSUB_FEMPTY, DOMSUB_FLOOKUP_THM];


val flag = prove(``((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)``, rw[]);
(* A call: find the first DecCall in the goal, work out its arguments' values, instantiate the call lemma for that callee with them,
   prove the lemma's other hypotheses with simp, and rewrite. *)
fun is_dc t = (let val (f, args) = strip_comb t
                   val (c, _) = pairSyntax.dest_pair (hd args)
               in fst (dest_const f) = "evaluate" andalso fst (dest_const (fst (strip_comb c))) = "DecCall" end) handle _ => false;
fun inst_call asl extra tm lem =
  let val lem0 = SPEC_ALL lem
      val (hyp, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = INST s1 (INST_TYPE ty lem0)
      val gvs = free_varsl (tm :: asl)
      (* A variable the call does not determine, such as a word read from memory, is fixed by working out the left side of the
         hypothesis that names it. Several passes, since one such word can give the address of the next. *)
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown t = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars t)
            fun try_eq h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss @ map ASSUME asl) (lhs h)))
                           in fst (match_term (rhs h) v) end
            (* A hypothesis the arguments do not determine, such as the whole rep fact (fixing mem_size and s.mem), is pinned by
               matching it against an assumption. *)
            fun try_asm h = tryfind (fn a => fst (match_term h a)) asl
            fun resolve h = if is_eq h then (SOME (try_eq h) handle _ => (SOME (try_asm h) handle _ => NONE))
                            else (SOME (try_asm h) handle _ => NONE)
            val cands = filter unknown hs
        in case List.mapPartial resolve cands of
             [] => th
           | (sub :: _) => pass (INST sub th)
        end
  in pass lem1 end;
fun call_tac lems extra (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (inst_call asl extra tm) lems) (find_terms is_dc w)
  in (mp_tac th >> impl_tac >- (simp (extra @ run_ss) >> TRY (rpt conj_tac >> decide_tac)) >> disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val side = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac side >> once_rewrite_tac [eqn] end) th0)) g end;

fun run_tac lems defs = rpt (CHANGED_TAC (simp (defs @ run_ss)) ORELSE call_tac lems defs ORELSE IF_CASES_TAC);


end
