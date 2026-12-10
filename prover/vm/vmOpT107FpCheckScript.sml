(* Fails the build unless vmOpT107.fp states exactly what hol/vm/vmOpT107Script.sml states, with no oracle or axiom. *)
Theory vmOpT107FpCheck
Ancestors
  vmOpT107 vmOpT107Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT107", new = "vmOpT107Fp", renames = [("vmOpT107Fp", "vmOpT107"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT107.fp", source = "vmOpT107Script.sml"};
