(* Fails the build unless vmOpT21.fp states exactly what hol/vm/vmOpT21Script.sml states, with no oracle or axiom. *)
Theory vmOpT21FpCheck
Ancestors
  vmOpT21 vmOpT21Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT21", new = "vmOpT21Fp", renames = [("vmOpT21Fp", "vmOpT21"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT21.fp", source = "vmOpT21Script.sml"};
