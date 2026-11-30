(* hol/vm/vmOpT6Script.sml, opcode 6, written in the surface language: ../ops/vmOpT6.fp is the source, rendered as
   ../../build/prover/vmOpT6.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT6Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT6.fp";
val _ = fpRender.write "../ops/vmOpT6.fp" results "../../build/prover/vmOpT6.html";
