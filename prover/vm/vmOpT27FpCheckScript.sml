(* Fails the build unless vmOpT27.fp states exactly what hol/vm/vmOpT27Script.sml states, with no oracle or axiom. *)
Theory vmOpT27FpCheck
Ancestors
  vmOpT27 vmOpT27Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT27", new = "vmOpT27Fp", renames = [("vmOpT27Fp", "vmOpT27"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT27.fp", source = "vmOpT27Script.sml"};
