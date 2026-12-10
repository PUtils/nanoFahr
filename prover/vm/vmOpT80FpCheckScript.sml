(* Fails the build unless vmOpT80.fp states exactly what hol/vm/vmOpT80Script.sml states, with no oracle or axiom. *)
Theory vmOpT80FpCheck
Ancestors
  vmOpT80 vmOpT80Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT80", new = "vmOpT80Fp", renames = [("vmOpT80Fp", "vmOpT80"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT80.fp", source = "vmOpT80Script.sml"};
