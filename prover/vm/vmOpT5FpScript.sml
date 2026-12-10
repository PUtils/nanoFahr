(* hol/vm/vmOpT5Script.sml, opcode 5, written in the surface language: ../ops/vmOpT5.fp is the source, rendered as
   ../../build/prover/vmOpT5.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT5Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT5.fp";
val _ = fpRender.write "../ops/vmOpT5.fp" results "../../build/prover/vmOpT5.html";
