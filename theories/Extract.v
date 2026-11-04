(* Extracts the specification to OCaml so the C VM can be tested against it.
   The extracted code is a test oracle only and never ships. *)

From Stdlib Require Extraction ExtrOcamlBasic.
From NanoFahr Require Import Machine Step File FloatSpec.

Set Extraction AccessOpaque.

Set Extraction Output Directory "build/ref".
Extraction "nanofahr.ml" ops step sys_step mkProg mkState parse mkLimits grant_ok requested load_mem code_off data_off.
