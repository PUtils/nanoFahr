(* Fails the build unless vmOpT30.fp states exactly what hol/vm/vmOpT30Script.sml states, with no oracle or axiom. *)
Theory vmOpT30FpCheck
Ancestors
  vmOpT30 vmOpT30Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT30", new = "vmOpT30Fp", renames = [("vmOpT30Fp", "vmOpT30"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT30.fp", source = "vmOpT30Script.sml"};
