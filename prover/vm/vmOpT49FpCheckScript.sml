(* Fails the build unless vmOpT49.fp states exactly what hol/vm/vmOpT49Script.sml states, with no oracle or axiom. *)
Theory vmOpT49FpCheck
Ancestors
  vmOpT49 vmOpT49Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT49", new = "vmOpT49Fp", renames = [("vmOpT49Fp", "vmOpT49"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT49.fp", source = "vmOpT49Script.sml"};
