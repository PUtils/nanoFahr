(* hol/vm/vmOpT20Script.sml, opcode 20, written in the surface language: ../ops/vmOpT20.fp is the source, rendered as
   ../../build/prover/vmOpT20.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT20Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT20.fp";
val _ = fpRender.write "../ops/vmOpT20.fp" results "../../build/prover/vmOpT20.html";
