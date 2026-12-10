(* hol/vm/vmOpT65Script.sml, opcode 65, written in the surface language: ../ops/vmOpT65.fp is the source, rendered as
   ../../build/prover/vmOpT65.html. Its VM run is vmHostRunLib's run_host. *)
Theory vmOpT65Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs hostFuns vmStepFp vmOpsFp vmHostFp vmHostIoFp vmHostOpsFp
Libs
  fpElab fpRender vmHostRunLib

val results = fpElab.load_file "../ops/vmOpT65.fp";
val _ = fpRender.write "../ops/vmOpT65.fp" results "../../build/prover/vmOpT65.html";
