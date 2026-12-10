(* hol/vm/vmOpT50Script.sml, opcode 50, written in the surface language: ../ops/vmOpT50.fp is the source, rendered as
   ../../build/prover/vmOpT50.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT50Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT50.fp";
val _ = fpRender.write "../ops/vmOpT50.fp" results "../../build/prover/vmOpT50.html";
