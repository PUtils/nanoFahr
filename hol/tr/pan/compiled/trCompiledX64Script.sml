(* trCompiled on x86-64: the translated file, compiled by CakeML's x64 backend, behaves as nfrun_behaviour says on that file. The proof
   is trCompiled's for any target (tr_compiled_correct_gen, tr_file_correct_gen); what is x64's is that its configuration meets
   tr_target_ok, from CakeML's x64_configProof, and that from_word_0_x64, which panTargetLib evaluates, is compile_prog_max (x64Backend). *)
Theory trCompiledX64
Ancestors
  trCompiled x64Backend x64_configProof pan_to_targetProof backendProof
Libs
  preamble

(* CakeML's configuration for x64, with any register allocation found outside the logic; the compiler checks it. *)
Definition tr_config_x64_def:
  tr_config_x64 orc = set_oracle x64_backend_config orc
End

Theorem tr_target_ok_x64:
  is_x64_machine_config mc ==> tr_target_ok (tr_config_x64 orc) mc
Proof
  strip_tac >>
  `mc.target.config = x64_config` by fs[is_x64_machine_config_def, x64_targetTheory.x64_target_def] >>
  simp[tr_target_ok_def, x64_machine_config_ok, tr_config_x64_def, backendTheory.set_oracle_def, x64_backend_config_ok] >>
  rpt conj_tac
  >- (drule x64_init_ok >> simp[mc_init_ok_def])
  >> fs[is_x64_machine_config_def] >> EVAL_TAC
QED

(* CakeML's x64 compiler gives these bytes for the file's translation, and they behave as nfrun does on the file. *)
Definition tr_correct_x64_def:
  tr_correct_x64 (:'ffi) mc orc L fb bytes bitmaps <=> tr_correct_gen (:'ffi) (tr_config_x64 orc) mc L fb bytes bitmaps
End

(* The compiler's result, as panTargetLib computes it, is enough. *)
Theorem tr_file_correct_x64:
  from_word_0_x64 (tr_config_x64 orc, pan_to_word$compile_prog x86_64 (tr_decls L fb), LN) =
    SOME (bytes,bytes_len,bitmaps,bm_len,ffi_names,shmem_len,syms,conf_str) /\ file_ok fb /\ is_x64_machine_config mc ==>
  tr_correct_x64 (:'ffi) mc orc L fb bytes bitmaps
Proof
  strip_tac >>
  `mc.target.config = x64_config` by fs[is_x64_machine_config_def, x64_targetTheory.x64_target_def] >>
  `~(tr_config_x64 orc).stack_conf.perf_calls` by (simp[tr_config_x64_def] >> EVAL_TAC) >>
  drule_all compile_prog_max_x64 >> strip_tac >>
  drule tr_target_ok_x64 >> disch_then (qspec_then `orc` assume_tac) >>
  rewrite_tac[tr_correct_x64_def] >>
  qpat_x_assum `tr_target_ok _ _` (fn ok => qpat_x_assum `file_ok _` (fn fo => qpat_x_assum `FST _ = _` (fn th =>
    MATCH_ACCEPT_TAC (MATCH_MP tr_file_correct_gen (LIST_CONJ [th, fo, ok])))))
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("tr_target_ok_x64", tr_target_ok_x64), ("tr_file_correct_x64", tr_file_correct_x64)];
