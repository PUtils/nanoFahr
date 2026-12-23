(* hol/vm/vmOpT34Script.sml, opcode 34, written in the surface language: ../ops/vmOpT34.fp is the source, rendered as
   ../../build/prover/vmOpT34.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT34Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT34.fp";
val _ = fpRender.write "../ops/vmOpT34.fp" results "../../build/prover/vmOpT34.html";
