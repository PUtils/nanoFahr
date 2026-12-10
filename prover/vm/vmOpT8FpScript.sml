(* hol/vm/vmOpT8Script.sml, opcode 8, written in the surface language: ../ops/vmOpT8.fp is the source, rendered as
   ../../build/prover/vmOpT8.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT8Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT8.fp";
val _ = fpRender.write "../ops/vmOpT8.fp" results "../../build/prover/vmOpT8.html";
