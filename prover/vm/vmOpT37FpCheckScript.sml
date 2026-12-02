(* Fails the build unless vmOpT37.fp states exactly what hol/vm/vmOpT37Script.sml states, with no oracle or axiom. *)
Theory vmOpT37FpCheck
Ancestors
  vmOpT37 vmOpT37Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT37", new = "vmOpT37Fp", renames = [("vmOpT37Fp", "vmOpT37"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT37.fp", source = "vmOpT37Script.sml"};
