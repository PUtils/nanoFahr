(* Tactics for chan.pnk's proofs, on top of gpuTacsLib. inst_call2 and the call tactic are gpuLoadScript.sml's: a call lemma's free
   variables are renamed apart from the goal's, and its hypotheses simplified once instantiated, so that a state such as
   t with locals := ... matches the assumptions about t. ctac evaluates, calling through the call lemmas among the assumptions and
   those given, each tried on its own, and splitting on ifs. *)
structure chanTacsLib =
struct
open HolKernel Parse boolLib bossLib gpuTacsLib;

fun inst_call2 asl extra tm lem =
  let val lemr = SPEC_ALL lem
      val lem0 = INST (map (fn v => v |-> mk_var (fst (dest_var v) ^ "_l", type_of v)) (op_set_diff aconv (thm_frees lemr) (free_varsl (hyp lemr)))) lemr
      val (_, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = CONV_RULE (LAND_CONV (SIMP_CONV (srw_ss()) [])) (INST s1 (INST_TYPE ty lem0))
      val gvs = free_varsl (tm :: asl)
      (* Only the lemma's own unknowns are instantiated, never a variable of the goal or of the lemma's hypotheses. *)
      val fixed = HOLset.listItems (HOLset.addList (empty_tmset, gvs @ free_varsl (hyp lem)))
      fun mt pat ob = fst (match_terml [] (HOLset.addList (empty_tmset, fixed)) pat ob)
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown t = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars t)
            fun try_eq h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss @ map ASSUME asl) (lhs h)))
                           in mt (rhs h) v end
            fun try_asm h = tryfind (fn a => mt h a) asl
            fun resolve h = if is_eq h then (SOME (try_eq h) handle _ => (SOME (try_asm h) handle _ => NONE))
                            else (SOME (try_asm h) handle _ => NONE)
            val (eqs, others) = List.partition is_eq (filter unknown hs)
        in case List.mapPartial resolve (eqs @ others) of [] => th | (sub :: _) => pass (INST sub th) end
  in pass lem1 end;

(* Each call in the goal in turn, until one has its hypotheses proved by side. *)
fun call2_tac lem extra side (g as (asl, w)) =
  let fun at tm = let val th = inst_call2 asl extra tm lem
                  in mp_tac th >> impl_tac >- side >> disch_then (fn th0 =>
                       REPEAT_TCL CHOOSE_THEN (fn th =>
                         let val cs = CONJUNCTS th
                             val eqn = last cs
                             val sd = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
                         in map_every assume_tac sd >> once_rewrite_tac [eqn] end) th0) end
  in FIRST (map (fn tm => fn g => at tm g) (find_terms is_dc w)) g end;

fun is_call_lem tm = can (find_term (fn x => same_const x ``panLang$DecCall``)) tm;

fun ctac lems ss =
  let val side = simp ss >> TRY (rpt conj_tac >> decide_tac)
  in rpt (CHANGED_TAC (simp ss) ORELSE
          (fn (g as (asl, w)) => FIRST (map (fn l => call2_tac l ss side) (lems @ map ASSUME (filter is_call_lem asl))) g) ORELSE
          IF_CASES_TAC) end;

end
