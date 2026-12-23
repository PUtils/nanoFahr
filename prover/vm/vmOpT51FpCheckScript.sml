(* Fails the build unless vmOpT51.fp states exactly what hol/vm/vmOpT51Script.sml states, with no oracle or axiom. *)
Theory vmOpT51FpCheck
Ancestors
  vmOpT51 vmOpT51Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT51", new = "vmOpT51Fp", renames = [("vmOpT51Fp", "vmOpT51"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT51.fp", source = "vmOpT51Script.sml"};
