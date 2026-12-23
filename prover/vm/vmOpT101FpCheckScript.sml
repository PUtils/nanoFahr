(* Fails the build unless vmOpT101.fp states exactly what hol/vm/vmOpT101Script.sml states, with no oracle or axiom. *)
Theory vmOpT101FpCheck
Ancestors
  vmOpT101 vmOpT101Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT101", new = "vmOpT101Fp", renames = [("vmOpT101Fp", "vmOpT101"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT101.fp", source = "vmOpT101Script.sml"};
