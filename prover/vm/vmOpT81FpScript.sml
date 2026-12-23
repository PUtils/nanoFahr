(* hol/vm/vmOpT81Script.sml, opcode 81, written in the surface language: ../ops/vmOpT81.fp is the source, rendered as
   ../../build/prover/vmOpT81.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT81Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT81.fp";
val _ = fpRender.write "../ops/vmOpT81.fp" results "../../build/prover/vmOpT81.html";
