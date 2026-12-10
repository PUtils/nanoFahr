(* The method the per-instruction ports run the VM's code with: run_op, which is vmStepFpScript.sml's run_vm with what the
   original's opcode tactics use for every opcode (hol/vm/vmOpsLib.sml's call_lems and mem_ss). Those are the call lemmas, funs'
   for the VM's own functions, is_op's among them, vmStep's call_load_rep, and vmOps' call_load_upd and call_store_upd; and
   op_facts below, the facts every opcode's run needs: how the VM reads and writes memory, its tests as words, the bytes it
   loads, and which opcodes it knows. They are fixed here as evaluate's equations are fixed in run_vm, so a by names only what
   its own opcode adds. Loading this structure adds the method, so every port's script loads it. As run_vm, the facts of a by
   are its extra simplification facts and must be needed like any others, and a step run again without one of its facts is
   bounded in rounds. *)
structure vmOpsRunLib =
struct
open HolKernel Parse boolLib bossLib vmTacsLib callsTheory funsTheory;

val op_facts = [panSemTheory.mem_load_def, panSemTheory.mem_stores_def, panSemTheory.mem_store_def, panSemTheory.flatten_def,
                combinTheory.APPLY_UPDATE_THM, vmStepFpTheory.mlb_upd, vmStepFpTheory.stat_code_def, vmStepFpTheory.w2w8,
                vmOpsFpTheory.flag, vmOpsFpTheory.and01, vmOpsFpTheory.one01, vmOpsFpTheory.small8, funsTheory.is_known_def,
                machineTheory.alu_of_opcode_def];

val call_lems = [call_reg, call_next, call_sext8, call_sext16, call_sext32, call_is_op, call_is_alu, call_alu_op, call_udiv,
                 call_fits, vmOpsFpTheory.call_load_upd, vmStepFpTheory.call_load_rep,
                 vmOpsFpTheory.call_store_upd, call_store_le, call_goto];

(* A round is one simplification, one call, or one split, and the rounds along each branch are counted. A step runs unbounded and
   records the most rounds any branch took; run again without one of its facts, it may take twice that and twenty more. *)
val most_rounds = ref 0
fun run_rounds limit facts : tactic =
  let fun round d g =
        if (case limit of SOME l => d >= l | NONE => false) then ALL_TAC g
        else ((CHANGED_TAC (simp (facts @ op_facts @ run_ss)) ORELSE call_tac call_lems (facts @ op_facts) ORELSE IF_CASES_TAC)
              THEN (fn g' => (if Option.isSome limit then () else most_rounds := Int.max (!most_rounds, d + 1); round (d + 1) g'))) g
              handle HOL_ERR _ => ALL_TAC g
  in round 0 end
val _ = fpElab.add_method "run_op" (fn facts => fn g =>
          if !fpElab.rerunning then run_rounds (SOME (2 * !most_rounds + 20)) facts g
          else (most_rounds := 0; run_rounds NONE facts g));

end
