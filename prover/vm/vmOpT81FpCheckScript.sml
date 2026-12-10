(* Fails the build unless vmOpT81.fp states exactly what hol/vm/vmOpT81Script.sml states, with no oracle or axiom. *)
Theory vmOpT81FpCheck
Ancestors
  vmOpT81 vmOpT81Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT81", new = "vmOpT81Fp", renames = [("vmOpT81Fp", "vmOpT81"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT81.fp", source = "vmOpT81Script.sml"};
