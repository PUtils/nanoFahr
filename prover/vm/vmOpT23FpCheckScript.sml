(* Fails the build unless vmOpT23.fp states exactly what hol/vm/vmOpT23Script.sml states, with no oracle or axiom. *)
Theory vmOpT23FpCheck
Ancestors
  vmOpT23 vmOpT23Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT23", new = "vmOpT23Fp", renames = [("vmOpT23Fp", "vmOpT23"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT23.fp", source = "vmOpT23Script.sml"};
