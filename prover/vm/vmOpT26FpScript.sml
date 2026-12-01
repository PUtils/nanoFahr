(* hol/vm/vmOpT26Script.sml, opcode 26, written in the surface language: ../ops/vmOpT26.fp is the source, rendered as
   ../../build/prover/vmOpT26.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT26Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT26.fp";
val _ = fpRender.write "../ops/vmOpT26.fp" results "../../build/prover/vmOpT26.html";
