(* Fails the build unless vmOpT28.fp states exactly what hol/vm/vmOpT28Script.sml states, with no oracle or axiom. *)
Theory vmOpT28FpCheck
Ancestors
  vmOpT28 vmOpT28Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT28", new = "vmOpT28Fp", renames = [("vmOpT28Fp", "vmOpT28"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT28.fp", source = "vmOpT28Script.sml"};
