(* Fails the build unless vmOpT32.fp states exactly what hol/vm/vmOpT32Script.sml states, with no oracle or axiom. *)
Theory vmOpT32FpCheck
Ancestors
  vmOpT32 vmOpT32Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT32", new = "vmOpT32Fp", renames = [("vmOpT32Fp", "vmOpT32"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT32.fp", source = "vmOpT32Script.sml"};
