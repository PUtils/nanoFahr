(* Fails the build unless vmOpT18.fp states exactly what hol/vm/vmOpT18Script.sml states, with no oracle or axiom. *)
Theory vmOpT18FpCheck
Ancestors
  vmOpT18 vmOpT18Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT18", new = "vmOpT18Fp", renames = [("vmOpT18Fp", "vmOpT18"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT18.fp", source = "vmOpT18Script.sml"};
