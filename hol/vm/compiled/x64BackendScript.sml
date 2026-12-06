(* CakeML's x64 backend, as evaluated, is CakeML's backend: arm8Backend for x64. targetBackendLib proves each function backend_x64
   specialises equal to the original at x64_config, and panBackend takes what from_word_0 gives for a Pancake program to
   compile_prog_max. *)
Theory x64Backend
Ancestors
  backend_x64 backend backend_asm pan_to_targetProof x64_target panBackend
Libs
  preamble targetBackendLib

val _ = targetBackendLib.prove_eqs {target = "x64", conf = ``x64_config``, conf_def = x64_targetTheory.x64_config_def};

val from_word_0_x64_eq = theorem "from_word_0_x64_eq";

Theorem x64_config_ISA[local]:
  x64_config.ISA = x86_64
Proof
  EVAL_TAC
QED

Theorem compile_prog_max_x64:
  from_word_0_x64 (c, pan_to_word$compile_prog x86_64 prog, LN) =
    SOME (bytes,bytes_len,bm,bm_len,ffi_names,shmem_len,syms,conf_str) /\
  mc.target.config = x64_config /\ ~c.stack_conf.perf_calls ==>
  ?c1. FST (compile_prog_max c mc prog) = SOME (bytes, bm, c1) /\
       ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) /\
       LENGTH c1.lab_conf.shmem_extra = shmem_len
Proof
  strip_tac >> irule compile_prog_max_from_word_0 >> gvs[from_word_0_x64_eq, x64_config_ISA]
QED
