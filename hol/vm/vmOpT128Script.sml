(* Opcode 128, the v128 module's: off, as layout has it, so the VM traps it as illegal. *)
Theory vmOpT128
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStep
Libs
  preamble vmOpsLib

Theorem vm_step_op128 = prove (v128_off_thm 128);
