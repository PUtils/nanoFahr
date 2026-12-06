(* trFiles on RISC-V: tr_file_correct_riscv at sieve, whose riscv code trSieveCompileRiscv computes in the logic. *)
Theory trFilesRiscv
Ancestors
  trSieveCompileRiscv trCompiledRiscv
Libs
  preamble

Theorem sieve_compiled_correct_riscv:
  is_riscv_machine_config mc ==> tr_correct_riscv (:'ffi) mc sieve_riscv_oracle 63 sieve_riscv_file sieve_riscv_bytes sieve_riscv_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_riscv)
    (REWRITE_RULE [GSYM sieve_riscv_pan_to_word, GSYM tr_config_riscv_def] sieve_riscv_from_word_0)) (EQT_ELIM (EVAL ``file_ok sieve_riscv_file``)))
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("sieve_compiled_correct_riscv", sieve_compiled_correct_riscv)];
