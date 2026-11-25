(* hol/vm/vmStepScript.sml, written in the surface language: ../vmStep.fp is the source, and this script only hands it to the
   elaborator, then renders it as ../../build/prover/vmStep.html. vmStepFpCheckScript.sml compares what it proves with the
   original.

   One method is added for this file: run_vm, which runs the VM's Pancake code symbolically. It is vmTacsLib's run_tac, the
   automation the original uses: it evaluates statements by evaluate's equations, takes each call through funs' call lemmas,
   and splits each if, until nothing changes. The facts of a by are its extra simplification facts, and must be needed like any
   others; the rerun without a fact is bounded in rounds, below. And two facts are added, CakeML's lemmas on a byte written into a word, at 64 bits. *)
Theory vmStepFp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs
Libs
  fpElab fpRender vmTacsLib

open funsTheory callsTheory;

val call_lems = [call_reg, call_next, call_sext8, call_sext16, call_sext32, call_is_alu, call_alu_op, call_udiv, call_fits,
                 call_load_mem, call_store_le, call_goto];
(* run_tac, by rounds: a round is one simplification, one call, or one split, and the rounds along each branch are counted. A step
   runs unbounded and records the most rounds any branch took; run again without one of its facts, it may take twice that and
   twenty more, and stops there, which keeps the fact. *)
val most_rounds = ref 0
fun run_rounds limit facts : tactic =
  let fun round d g =
        if (case limit of SOME l => d >= l | NONE => false) then ALL_TAC g
        else ((CHANGED_TAC (simp (facts @ vmTacsLib.run_ss)) ORELSE vmTacsLib.call_tac call_lems facts ORELSE IF_CASES_TAC)
              THEN (fn g' => (if Option.isSome limit then () else most_rounds := Int.max (!most_rounds, d + 1); round (d + 1) g'))) g
              handle HOL_ERR _ => ALL_TAC g
  in round 0 end
val _ = fpElab.add_method "run_vm" (fn facts => fn g =>
          if !fpElab.rerunning then run_rounds (SOME (2 * !most_rounds + 20)) facts g
          else (most_rounds := 0; run_rounds NONE facts g));

(* CakeML's two lemmas on a byte written into a word, at 64 bits, where their side condition good_dimindex (:64) holds by
   evaluation: the byte written reads back, and the word's other bytes are as they were. *)
val good64 = EQT_ELIM (EVAL ``good_dimindex (:64)``);
val _ = fpElab.add_fact "byte_written_reads_back"
          (MATCH_MP (INST_TYPE [alpha |-> ``:64``] miscTheory.good_dimindex_get_byte_set_byte) good64);
val _ = fpElab.add_fact "other_bytes_unchanged"
          (REWRITE_RULE [good64] (INST_TYPE [alpha |-> ``:64``] (SPEC_ALL miscTheory.get_byte_set_byte_diff)));


val results = fpElab.load_file "../vmStep.fp";
val _ = fpRender.write "../vmStep.fp" results "../../build/prover/vmStep.html";
