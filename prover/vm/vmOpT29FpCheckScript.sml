(* Fails the build unless vmOpT29.fp states exactly what hol/vm/vmOpT29Script.sml states, with no oracle or axiom. *)
Theory vmOpT29FpCheck
Ancestors
  vmOpT29 vmOpT29Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT29", new = "vmOpT29Fp", renames = [("vmOpT29Fp", "vmOpT29"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT29.fp", source = "vmOpT29Script.sml"};
