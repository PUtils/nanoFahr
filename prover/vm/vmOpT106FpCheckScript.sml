(* Fails the build unless vmOpT106.fp states exactly what hol/vm/vmOpT106Script.sml states, with no oracle or axiom. *)
Theory vmOpT106FpCheck
Ancestors
  vmOpT106 vmOpT106Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT106", new = "vmOpT106Fp", renames = [("vmOpT106Fp", "vmOpT106"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT106.fp", source = "vmOpT106Script.sml"};
