(* Fails the build unless vmOpT82.fp states exactly what hol/vm/vmOpT82Script.sml states, with no oracle or axiom. *)
Theory vmOpT82FpCheck
Ancestors
  vmOpT82 vmOpT82Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT82", new = "vmOpT82Fp", renames = [("vmOpT82Fp", "vmOpT82"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT82.fp", source = "vmOpT82Script.sml"};
