(* Opcode 64, the word host call, against the machine with the host the FFI oracle gives. *)
Theory vmOpT64
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStep hostFuns vmHost
Libs
  preamble vmOpsLib vmHostLib

Theorem vm_step_op64 = prove host_word_thm;
