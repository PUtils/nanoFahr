(* hol/vm/vmOpT37Script.sml, opcode 37, written in the surface language: ../ops/vmOpT37.fp is the source, rendered as
   ../../build/prover/vmOpT37.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT37Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT37.fp";
val _ = fpRender.write "../ops/vmOpT37.fp" results "../../build/prover/vmOpT37.html";
