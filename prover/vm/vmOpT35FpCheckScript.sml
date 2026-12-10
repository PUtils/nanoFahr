(* Fails the build unless vmOpT35.fp states exactly what hol/vm/vmOpT35Script.sml states, with no oracle or axiom. *)
Theory vmOpT35FpCheck
Ancestors
  vmOpT35 vmOpT35Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT35", new = "vmOpT35Fp", renames = [("vmOpT35Fp", "vmOpT35"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT35.fp", source = "vmOpT35Script.sml"};
