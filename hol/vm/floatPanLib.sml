(* The path-wise Pancake runner for float.pnk: run_ss without the If clause, so evaluation stops at the next If, which fif_tac opens; the
   next call only (fcall_tac); every value a local is given named (abbrev_vals_tac); the semantics' shift-amount checks proved where they
   arise (shbound_tac); and case splits on the smallest closed condition. Opening every If at once, as run_tac does, gives a term that
   doubles with each one. *)
structure floatPanLib =
struct
open HolKernel Parse boolLib bossLib finite_mapTheory panSemTheory panLangTheory wordsTheory arithmeticTheory vmTacsLib;

(* Split on the smallest condition left in the goal, so that each split simplifies every condition built on it. *)
fun small_if_tac (g as (asl, w)) =
  let val conds = map (fn t => #1 (dest_cond t)) (find_terms is_cond w)
      val conds = filter (fn c => null (free_vars c) orelse List.all (fn v => op_mem aconv v (free_varsl (w :: asl))) (free_vars c)) conds
      val c = case conds of [] => raise ERR "small_if_tac" "no conditions"
                | (c0 :: cs) => foldl (fn (c, b) => if term_size c < term_size b then c else b) c0 cs
  in ASM_CASES_TAC c g end;
fun split_tac defs = rpt (CHANGED_TAC (simp (flag :: defs @ run_ss)) ORELSE (small_if_tac >> simp (flag :: defs @ run_ss)));

val ev_noif = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th orelse has_con "If" th)) (CONJUNCTS evaluate_def));
val if_clause = hd (filter (has_con "If") (CONJUNCTS evaluate_def));
val run_ss_p = ev_noif :: tl run_ss;
(* call_tac, restricted to the call to run next: one whose state is not a bound variable of an evaluation still pending. Each lemma
   whose left side matches is tried until one has its hypotheses proved, since one callee can have several (rnd at 64 and 32 bits). *)
fun fcall_tac lems extra (g as (asl, w)) =
  let val gv = free_varsl (w :: asl)
      val cands = filter (fn tm => List.all (fn v => op_mem aconv v gv) (free_vars tm)) (find_terms is_dc w)
      fun one tm lem g = let val th = inst_call asl extra tm lem in
        (mp_tac th >> impl_tac >- (simp (extra @ run_ss) >> TRY (rpt conj_tac >> decide_tac) >> NO_TAC) >> disch_then (fn th0 =>
          REPEAT_TCL CHOOSE_THEN (fn th =>
            let val cs = CONJUNCTS th
                val eqn = last cs
                val side = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
            in map_every assume_tac side >> once_rewrite_tac [eqn] end) th0)) g end
  in FIRST (List.concat (map (fn tm => map (one tm) lems) cands)) g end;
(* Name each value a local is given: every closed ValWord e in the goal, e not a variable or a literal, becomes a fresh abbreviation,
   so the state and the conditions built on it stay small. *)
val abbr_no = ref 0;
fun is_lit t = wordsSyntax.is_word_literal t handle _ => false;
fun abbrev_vals_tac (g as (asl, w)) =
  let val gv = free_varsl (w :: asl)
      fun is_vw t = (let val (c, a) = dest_comb t val (c2, _) = dest_comb a
                     in fst (dest_const c) = "Val" andalso fst (dest_const c2) = "Word" end) handle _ => false
      val vs = find_terms is_vw w
      val es = map (rand o rand) vs
      val es = filter (fn e => not (is_var e) andalso not (is_lit e) andalso List.all (fn v => op_mem aconv v gv) (free_vars e)) es
  in case es of
       [] => raise ERR "abbrev_vals_tac" "nothing to name"
     | (e :: _) => (abbr_no := !abbr_no + 1;
                    markerLib.ABBREV_TAC (mk_eq (mk_var ("vv" ^ Int.toString (!abbr_no), type_of e), e))) g
  end;
fun expand_tac g = (rpt (qpat_x_assum `Abbrev _` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def])) >> rpt BasicProvers.VAR_EQ_TAC) g;
fun shb_prove facts = expand_tac >> fs (facts @ [GREATER_EQ, WORD_LO, WORD_LS, WORD_NOT_LOWER, WORD_NOT_LOWER_EQUAL]) >> TRY decide_tac;
fun is64 t = (let val (l, r) = numSyntax.dest_geq t in r ~~ ``64:num`` end) handle _ => false;
(* A shift amount the semantics checks, w2n X >= 64: proved false where it arises, by prover, which sees every name expanded. *)
fun shbound_tac prover (g as (asl, w)) =
  let val gv = free_varsl (w :: asl)
      val t = find_term (fn t => is64 t andalso (fst (dest_const (fst (strip_comb (fst (numSyntax.dest_geq t))))) = "w2n" handle _ => false) andalso
                                 List.all (fn v => op_mem aconv v gv) (free_vars t)) w
  in (SUBGOAL_THEN (mk_neg t) (fn th => rewrite_tac[th]) >- (prover >> NO_TAC)) g end;
(* The same check for a shift in an argument of the call to run next, which is only seen by working the arguments out: proved and
   assumed, so that the call lemma's hypotheses on the arguments can be. *)
fun argsh_tac prover (g as (asl, w)) =
  let val gv = free_varsl (w :: asl)
      val dcs = filter (fn tm => List.all (fn v => op_mem aconv v gv) (free_vars tm)) (find_terms is_dc w)
      val tm = case dcs of [] => raise ERR "argsh_tac" "no call" | (c :: _) => c
      val (prog, st) = pairSyntax.dest_pair (rand tm)
      val args = fst (listSyntax.dest_list (List.nth (snd (strip_comb prog), 3)))
      val eval_c = prim_mk_const {Name = "eval", Thy = "panSem"}
      val evs = map (fn a => rhs (concl (SIMP_CONV (srw_ss()) (run_ss @ map ASSUME asl) (list_mk_icomb (eval_c, [st, a]))))) args
      val ts = filter (fn t => not (op_mem aconv (mk_neg t) asl)) (List.concat (map (find_terms is64) evs))
  in case ts of [] => raise ERR "argsh_tac" "no shift"
     | (t :: _) => (SUBGOAL_THEN (mk_neg t) assume_tac >- (prover >> NO_TAC)) g end;
(* Open the If to run next: the one whose state is closed. *)
fun is_evif t = (let val (f, args) = strip_comb t val (p, _) = pairSyntax.dest_pair (hd args)
                 in fst (dest_const f) = "evaluate" andalso fst (dest_const (fst (strip_comb p))) = "If" end) handle _ => false;
fun fif_tac (g as (asl, w)) =
  let val gv = free_varsl (w :: asl)
      val cands = filter (fn tm => List.all (fn v => op_mem aconv v gv) (free_vars tm)) (find_terms is_evif w)
      val target = case cands of [] => raise ERR "fif_tac" "no If" | (c :: _) => c
  in CONV_TAC (ONCE_DEPTH_CONV (fn t => if aconv t target then REWR_CONV (SPEC_ALL if_clause) t else NO_CONV t)) g end;
(* DOMSUB_FUPDATE_THM turns each removal into a chain of key tests that cycles with the map rules; the conditional forms do not. *)
val run_ss_q = filter (fn th => not (aconv (concl th) (concl finite_mapTheory.DOMSUB_FUPDATE_THM))) run_ss_p @
               [finite_mapTheory.DOMSUB_FUPDATE, finite_mapTheory.DOMSUB_FUPDATE_NEQ];
fun asimp defs = asm_simp_tac (srw_ss()) (flag :: LET_THM :: pairTheory.UNCURRY_DEF :: defs @ run_ss_q);
(* The run: name values, take the next call, prove a call argument's shift check, open the next If, simplify, prove a shift check,
   and when nothing else applies split on the smallest condition. *)
fun prun_gen lems defs prover = rpt (abbrev_vals_tac ORELSE (fcall_tac lems (flag :: defs)) ORELSE argsh_tac prover ORELSE
   fif_tac ORELSE (CHANGED_TAC (asimp defs)) ORELSE (shbound_tac prover) ORELSE
   (small_if_tac >> asimp defs));
fun prun_tac lems defs facts = prun_gen lems defs (shb_prove facts);


end
