(* Fails the build unless vmOpT39.fp states exactly what hol/vm/vmOpT39Script.sml states, with no oracle or axiom. *)
Theory vmOpT39FpCheck
Ancestors
  vmOpT39 vmOpT39Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT39", new = "vmOpT39Fp", renames = [("vmOpT39Fp", "vmOpT39"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT39.fp", source = "vmOpT39Script.sml"};
