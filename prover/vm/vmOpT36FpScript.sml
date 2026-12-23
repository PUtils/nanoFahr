(* hol/vm/vmOpT36Script.sml, opcode 36, written in the surface language: ../ops/vmOpT36.fp is the source, rendered as
   ../../build/prover/vmOpT36.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT36Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT36.fp";
val _ = fpRender.write "../ops/vmOpT36.fp" results "../../build/prover/vmOpT36.html";
