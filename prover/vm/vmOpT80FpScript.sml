(* hol/vm/vmOpT80Script.sml, opcode 80, written in the surface language: ../ops/vmOpT80.fp is the source, rendered as
   ../../build/prover/vmOpT80.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT80Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT80.fp";
val _ = fpRender.write "../ops/vmOpT80.fp" results "../../build/prover/vmOpT80.html";
