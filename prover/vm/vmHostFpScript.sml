(* hol/vm/vmHostScript.sml, written in the surface language: ../vmHost.fp is the source, and this script only hands it to the
   elaborator, then renders it as ../../build/prover/vmHost.html. It builds on the port of vmStep, vmStepFp, as the original
   builds on vmStep. vmHostFpCheckScript.sml compares what it proves with the original. *)
Theory vmHostFp
Ancestors
  panSem panLang vmProg machine arith helpers calls hostFuns vmStepFp
Libs
  fpElab fpRender

val results = fpElab.load_file "../vmHost.fp";
val _ = fpRender.write "../vmHost.fp" results "../../build/prover/vmHost.html";
