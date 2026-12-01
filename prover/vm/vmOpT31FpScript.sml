(* hol/vm/vmOpT31Script.sml, opcode 31, written in the surface language: ../ops/vmOpT31.fp is the source, rendered as
   ../../build/prover/vmOpT31.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT31Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT31.fp";
val _ = fpRender.write "../ops/vmOpT31.fp" results "../../build/prover/vmOpT31.html";
