(* hol/vm/vmOpT2Script.sml, opcode 2, written in the surface language: ../ops/vmOpT2.fp is the source, rendered as
   ../../build/prover/vmOpT2.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT2Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT2.fp";
val _ = fpRender.write "../ops/vmOpT2.fp" results "../../build/prover/vmOpT2.html";
