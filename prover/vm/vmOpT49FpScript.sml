(* hol/vm/vmOpT49Script.sml, opcode 49, written in the surface language: ../ops/vmOpT49.fp is the source, rendered as
   ../../build/prover/vmOpT49.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT49Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT49.fp";
val _ = fpRender.write "../ops/vmOpT49.fp" results "../../build/prover/vmOpT49.html";
