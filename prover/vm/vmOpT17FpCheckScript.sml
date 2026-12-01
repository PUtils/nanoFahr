(* Fails the build unless vmOpT17.fp states exactly what hol/vm/vmOpT17Script.sml states, with no oracle or axiom. *)
Theory vmOpT17FpCheck
Ancestors
  vmOpT17 vmOpT17Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT17", new = "vmOpT17Fp", renames = [("vmOpT17Fp", "vmOpT17"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT17.fp", source = "vmOpT17Script.sml"};
