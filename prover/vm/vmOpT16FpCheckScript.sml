(* Fails the build unless vmOpT16.fp states exactly what hol/vm/vmOpT16Script.sml states, with no oracle or axiom. *)
Theory vmOpT16FpCheck
Ancestors
  vmOpT16 vmOpT16Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT16", new = "vmOpT16Fp", renames = [("vmOpT16Fp", "vmOpT16"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT16.fp", source = "vmOpT16Script.sml"};
