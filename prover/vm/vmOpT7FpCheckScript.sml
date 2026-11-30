(* Fails the build unless vmOpT7.fp states exactly what hol/vm/vmOpT7Script.sml states, with no oracle or axiom. *)
Theory vmOpT7FpCheck
Ancestors
  vmOpT7 vmOpT7Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT7", new = "vmOpT7Fp", renames = [("vmOpT7Fp", "vmOpT7"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT7.fp", source = "vmOpT7Script.sml"};
