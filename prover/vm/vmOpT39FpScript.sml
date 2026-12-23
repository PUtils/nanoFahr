(* hol/vm/vmOpT39Script.sml, opcode 39, written in the surface language: ../ops/vmOpT39.fp is the source, rendered as
   ../../build/prover/vmOpT39.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT39Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT39.fp";
val _ = fpRender.write "../ops/vmOpT39.fp" results "../../build/prover/vmOpT39.html";
