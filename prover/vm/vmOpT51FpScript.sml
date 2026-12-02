(* hol/vm/vmOpT51Script.sml, opcode 51, written in the surface language: ../ops/vmOpT51.fp is the source, rendered as
   ../../build/prover/vmOpT51.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT51Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT51.fp";
val _ = fpRender.write "../ops/vmOpT51.fp" results "../../build/prover/vmOpT51.html";
