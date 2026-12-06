(* CakeML's riscv backend, as evaluated, is CakeML's backend: arm8Backend for riscv. targetBackendLib proves each function backend_riscv
   specialises equal to the original at riscv_config, and panBackend takes what from_word_0 gives for a Pancake program to
   compile_prog_max. *)
Theory riscvBackend
Ancestors
  backend_riscv backend backend_asm pan_to_targetProof riscv_target panBackend
Libs
  preamble targetBackendLib

val _ = targetBackendLib.prove_eqs {target = "riscv", conf = ``riscv_config``, conf_def = riscv_targetTheory.riscv_config_def};

val from_word_0_riscv_eq = theorem "from_word_0_riscv_eq";

Theorem riscv_config_ISA[local]:
  riscv_config.ISA = RISC_V
Proof
  EVAL_TAC
QED

Theorem compile_prog_max_riscv:
  from_word_0_riscv (c, pan_to_word$compile_prog RISC_V prog, LN) =
    SOME (bytes,bytes_len,bm,bm_len,ffi_names,shmem_len,syms,conf_str) /\
  mc.target.config = riscv_config /\ ~c.stack_conf.perf_calls ==>
  ?c1. FST (compile_prog_max c mc prog) = SOME (bytes, bm, c1) /\
       ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) /\
       LENGTH c1.lab_conf.shmem_extra = shmem_len
Proof
  strip_tac >> irule compile_prog_max_from_word_0 >> gvs[from_word_0_riscv_eq, riscv_config_ISA]
QED
