(* Fails the build unless vmOpT96.fp states exactly what hol/vm/vmOpT96Script.sml states, with no oracle or axiom. *)
Theory vmOpT96FpCheck
Ancestors
  vmOpT96 vmOpT96Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT96", new = "vmOpT96Fp", renames = [("vmOpT96Fp", "vmOpT96"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT96.fp", source = "vmOpT96Script.sml"};
