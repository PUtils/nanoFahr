(* hol/vm/vmOpT33Script.sml, opcode 33, written in the surface language: ../ops/vmOpT33.fp is the source, rendered as
   ../../build/prover/vmOpT33.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT33Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT33.fp";
val _ = fpRender.write "../ops/vmOpT33.fp" results "../../build/prover/vmOpT33.html";
