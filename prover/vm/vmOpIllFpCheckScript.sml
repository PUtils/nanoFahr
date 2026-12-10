(* Fails the build unless vmOpIll.fp states exactly what hol/vm/vmOpIllScript.sml states, with no oracle or axiom. *)
Theory vmOpIllFpCheck
Ancestors
  vmOpIll vmOpIllFp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpIll", new = "vmOpIllFp", renames = [("vmOpIllFp", "vmOpIll"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpIll.fp", source = "vmOpIllScript.sml"};
