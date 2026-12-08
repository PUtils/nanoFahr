(* For goals made of runs, one after another: RTC R a c from assumptions RTC R a b, ..., RTC R z c, followed link by link. metis
   searches for such a chain among all the equations about the states, which takes it very long when there are many links. *)
structure arm32ChainLib :> arm32ChainLib =
struct

open HolKernel boolLib bossLib

(* th: RTC R a b /\ RTC R b c ==> RTC R a c. *)
fun link_tac th =
  let val step = REWRITE_RULE [GSYM AND_IMP_INTRO] (GEN_ALL th)
      fun next a =
        let val th = SPEC_ALL (MATCH_MP step a)
        in GENL (op_set_diff aconv (free_vars (concl th)) (free_vars (concl a))) th end
      fun go 0 = NO_TAC
        | go n = first_assum ACCEPT_TAC ORELSE first_assum (fn a => match_mp_tac (next a) >> go (n - 1))
  in go 16 end

(* Each conjunct by its chain, or by metis with ths. *)
fun chain_tac trans ths =
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE link_tac trans ORELSE metis_tac (trans :: ths))

(* mp_tac of th with variables of th instantiated, the terms read in the goal's context. *)
fun inst_mp th insts (g as (asl, w)) =
  let val ctxt = free_varsl (w :: asl)
      val vars = thm_frees th
      fun one {redex, residue} =
        let val s = case redex of [QUOTE q] => q | _ => raise mk_HOL_ERR "arm32ChainLib" "inst_mp" "not a name"
            val words = String.tokens (fn c => Char.isSpace c orelse c = #")") s
            val v = first (fn v => fst (dest_var v) = List.last words) vars
        in v |-> Parse.typed_parse_in_context (type_of v) ctxt residue end
  in mp_tac (INST (map one insts) th) g end

(* match_mp_tac of th, with terms for the variables its conclusion does not have, in the order of their names. Unlike irule it leaves the
   hypotheses as they stand. *)
fun ex_tac th0 tms =
  let val th = REWRITE_RULE [AND_IMP_INTRO] (SPEC_ALL th0)
      val (a, c) = dest_imp (concl th)
      val cv = free_vars c
      val new = Listsort.sort (inv_img_cmp (fst o dest_var) String.compare) (op_set_diff aconv (free_vars a) cv)
  in match_mp_tac (GENL (cv @ new) th) >> map_every qexists_tac tms end

end
