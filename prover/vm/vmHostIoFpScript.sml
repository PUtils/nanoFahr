(* hol/vm/vmHostIoScript.sml, written in the surface language: ../vmHostIo.fp is the source, and this script hands it to the
   elaborator, then renders it as ../../build/prover/vmHostIo.html. It builds on the ports of vmStep and vmHost, as the original
   builds on vmStep and vmHost. vmHostIoFpCheckScript.sml compares what it proves with the original.

   Two things are added here, as the user chose. hostio_seg, the piece of vm_step's body from the byte call's first store to its
   return, is defined as the original defines it: found in vm_step_body by the call that opens it. And one method, run_hostio,
   which runs that code symbolically: it is vmStep's run_vm, with this file's call lemmas for the calls the byte call makes
   (store_le and goto from funs; zero, the two copies and the loads of the answer from this file, looked up by name when the
   method runs, since they are proved in ../vmHostIo.fp before it is used). A call is taken through the first lemma whose other
   hypotheses the simplifier proves with the by's facts; the facts must be needed like any others. *)
Theory vmHostIoFp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs hostFuns vmStepFp vmHostFp
Libs
  fpElab fpRender vmTacsLib

(* The code after the byte call's checks, as the original finds it: the DecCall of z1 that leads to the @hostio. *)
val hostio_seg =
  let fun is_dc_named nm t = (let val (f, args) = strip_comb t
                              in fst (dest_const f) = "DecCall" andalso term_to_string (hd args) = nm end) handle _ => false
  in hd (find_terms (fn t => is_dc_named "«z1»" t andalso can (find_term (fn u => term_to_string u = "«hostio»")) t)
                    (rhs (concl vmProgTheory.vm_step_body_def))) end;
val hostio_seg_def = new_definition ("hostio_seg_def", mk_eq (mk_var ("hostio_seg", type_of hostio_seg), hostio_seg));

fun call_lems () =
  [funsTheory.call_store_le, funsTheory.call_goto] @
  map (fn n => DB.fetch "vmHostIoFp" n) ["call_zero_w", "call_copy_from", "call_copy_list", "call_load_list"];

(* vmTacsLib's inst_call and call_tac, with two changes. A hypothesis the call does not determine is simplified before it is
   matched against a fact, so that the state it reads, set_var of a record update, is the memory it holds: that is how the bytes
   of a copy or a load are found, from a fact that says what they are. And a hypothesis the simplifier leaves may be closed by
   a fact that states it, as well as by arithmetic. *)
fun inst_call asl extra tm lem =
  let val lem0 = SPEC_ALL lem
      val (hyp, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = INST s1 (INST_TYPE ty lem0)
      val gvs = free_varsl (tm :: asl)
      fun simp_tm t = rhs (concl (SIMP_CONV (srw_ss()) (extra @ vmTacsLib.run_ss) t)) handle UNCHANGED => t
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown t = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars t)
            fun try_eq h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ vmTacsLib.run_ss @ map ASSUME asl) (lhs h)))
                           in fst (match_term (rhs h) v) end
            fun try_asm h = let val h' = simp_tm h in tryfind (fn a => fst (match_term h' a)) asl end
            fun resolve h = if is_eq h then (SOME (try_eq h) handle _ => (SOME (try_asm h) handle _ => NONE))
                            else (SOME (try_asm h) handle _ => NONE)
        in case List.mapPartial resolve (filter unknown hs) of
             [] => th
           | (sub :: _) => pass (INST sub th)
        end
  in pass lem1 end;
fun call_tac lem extra (g as (asl, w)) =
  let val th = tryfind (fn tm => inst_call asl extra tm lem) (find_terms vmTacsLib.is_dc w)
  in (mp_tac th >> impl_tac >- (simp (extra @ vmTacsLib.run_ss) >> TRY (rpt conj_tac >> (decide_tac ORELSE FIRST_ASSUM MATCH_ACCEPT_TAC))) >>
      disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val side = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac side >> once_rewrite_tac [eqn] end) th0)) g end;
fun one_call facts = FIRST (map (fn lem => call_tac lem facts) (call_lems ()));

(* As run_vm, by rounds: a round is one simplification, one call, or one split. A step runs unbounded and records the most rounds
   any branch took; run again without one of its facts, it may take twice that and twenty more, and stops there. *)
val most_rounds = ref 0
fun run_rounds limit facts : tactic =
  let fun round d g =
        if (case limit of SOME l => d >= l | NONE => false) then ALL_TAC g
        else ((CHANGED_TAC (simp (facts @ vmTacsLib.run_ss)) ORELSE one_call facts ORELSE IF_CASES_TAC)
              THEN (fn g' => (if Option.isSome limit then () else most_rounds := Int.max (!most_rounds, d + 1); round (d + 1) g'))) g
              handle HOL_ERR _ => ALL_TAC g
  in round 0 end
val _ = fpElab.add_method "run_hostio" (fn facts => fn g =>
          if !fpElab.rerunning then run_rounds (SOME (2 * !most_rounds + 20)) facts g
          else (most_rounds := 0; run_rounds NONE facts g));

val results = fpElab.load_file "../vmHostIo.fp";
val _ = fpRender.write "../vmHostIo.fp" results "../../build/prover/vmHostIo.html";
