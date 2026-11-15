(* Every byte decode does not know, 0 and 103 among them: vm_step traps it as illegal before reading anything else, as the machine does. *)
Theory vmOpIll
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStep
Libs
  preamble vmOpsLib

Theorem vm_step_ill = prove illegal_thm;
