(* Fails the build unless vmOpT1.fp states exactly what hol/vm/vmOpT1Script.sml states, with no oracle or axiom. *)
Theory vmOpT1FpCheck
Ancestors
  vmOpT1 vmOpT1Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT1", new = "vmOpT1Fp", renames = [("vmOpT1Fp", "vmOpT1"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT1.fp", source = "vmOpT1Script.sml"};
