(* hol/vm/vmOpT7Script.sml, opcode 7, written in the surface language: ../ops/vmOpT7.fp is the source, rendered as
   ../../build/prover/vmOpT7.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT7Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT7.fp";
val _ = fpRender.write "../ops/vmOpT7.fp" results "../../build/prover/vmOpT7.html";
