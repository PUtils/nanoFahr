(* trCompiled on RISC-V: the translated file, compiled by CakeML's riscv backend, behaves as nfrun_behaviour says on that file. The proof
   is trCompiled's for any target (tr_compiled_correct_gen, tr_file_correct_gen); what is riscv's is that its configuration meets
   tr_target_ok, from CakeML's riscv_configProof, and that from_word_0_riscv, which panTargetLib evaluates, is compile_prog_max (riscvBackend). *)
Theory trCompiledRiscv
Ancestors
  trCompiled riscvBackend riscv_configProof pan_to_targetProof backendProof
Libs
  preamble

(* CakeML's configuration for riscv, with any register allocation found outside the logic; the compiler checks it. *)
Definition tr_config_riscv_def:
  tr_config_riscv orc = set_oracle riscv_backend_config orc
End

Theorem tr_target_ok_riscv:
  is_riscv_machine_config mc ==> tr_target_ok (tr_config_riscv orc) mc
Proof
  strip_tac >>
  `mc.target.config = riscv_config` by fs[is_riscv_machine_config_def, riscv_targetTheory.riscv_target_def] >>
  simp[tr_target_ok_def, riscv_machine_config_ok, tr_config_riscv_def, backendTheory.set_oracle_def, riscv_backend_config_ok] >>
  rpt conj_tac
  >- (drule riscv_init_ok >> simp[mc_init_ok_def])
  >> fs[is_riscv_machine_config_def] >> EVAL_TAC
QED

(* CakeML's riscv compiler gives these bytes for the file's translation, and they behave as nfrun does on the file. *)
Definition tr_correct_riscv_def:
  tr_correct_riscv (:'ffi) mc orc L fb bytes bitmaps <=> tr_correct_gen (:'ffi) (tr_config_riscv orc) mc L fb bytes bitmaps
End

(* The compiler's result, as panTargetLib computes it, is enough. *)
Theorem tr_file_correct_riscv:
  from_word_0_riscv (tr_config_riscv orc, pan_to_word$compile_prog RISC_V (tr_decls L fb), LN) =
    SOME (bytes,bytes_len,bitmaps,bm_len,ffi_names,shmem_len,syms,conf_str) /\ file_ok fb /\ is_riscv_machine_config mc ==>
  tr_correct_riscv (:'ffi) mc orc L fb bytes bitmaps
Proof
  strip_tac >>
  `mc.target.config = riscv_config` by fs[is_riscv_machine_config_def, riscv_targetTheory.riscv_target_def] >>
  `~(tr_config_riscv orc).stack_conf.perf_calls` by (simp[tr_config_riscv_def] >> EVAL_TAC) >>
  drule_all compile_prog_max_riscv >> strip_tac >>
  drule tr_target_ok_riscv >> disch_then (qspec_then `orc` assume_tac) >>
  rewrite_tac[tr_correct_riscv_def] >>
  qpat_x_assum `tr_target_ok _ _` (fn ok => qpat_x_assum `file_ok _` (fn fo => qpat_x_assum `FST _ = _` (fn th =>
    MATCH_ACCEPT_TAC (MATCH_MP tr_file_correct_gen (LIST_CONJ [th, fo, ok])))))
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("tr_target_ok_riscv", tr_target_ok_riscv), ("tr_file_correct_riscv", tr_file_correct_riscv)];
