(* Fails the build unless vmOpT36.fp states exactly what hol/vm/vmOpT36Script.sml states, with no oracle or axiom. *)
Theory vmOpT36FpCheck
Ancestors
  vmOpT36 vmOpT36Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT36", new = "vmOpT36Fp", renames = [("vmOpT36Fp", "vmOpT36"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT36.fp", source = "vmOpT36Script.sml"};
