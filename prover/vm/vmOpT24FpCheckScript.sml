(* Fails the build unless vmOpT24.fp states exactly what hol/vm/vmOpT24Script.sml states, with no oracle or axiom. *)
Theory vmOpT24FpCheck
Ancestors
  vmOpT24 vmOpT24Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT24", new = "vmOpT24Fp", renames = [("vmOpT24Fp", "vmOpT24"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT24.fp", source = "vmOpT24Script.sml"};
