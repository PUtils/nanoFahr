(* Extracts the specification to OCaml so the C VM can be tested against it.
   The extracted code is a test oracle only and never ships. *)

From Stdlib Require Extraction ExtrOcamlBasic.
From NanoFahr Require Import Machine Step.

Set Extraction Output Directory "build/ref".
Extraction "nanofahr.ml" step sys_step mkProg mkState.
