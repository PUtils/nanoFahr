(* hol/vm/vmOpT28Script.sml, opcode 28, written in the surface language: ../ops/vmOpT28.fp is the source, rendered as
   ../../build/prover/vmOpT28.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT28Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT28.fp";
val _ = fpRender.write "../ops/vmOpT28.fp" results "../../build/prover/vmOpT28.html";
