(* Fails the build unless vmOpT100.fp states exactly what hol/vm/vmOpT100Script.sml states, with no oracle or axiom. *)
Theory vmOpT100FpCheck
Ancestors
  vmOpT100 vmOpT100Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT100", new = "vmOpT100Fp", renames = [("vmOpT100Fp", "vmOpT100"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT100.fp", source = "vmOpT100Script.sml"};
