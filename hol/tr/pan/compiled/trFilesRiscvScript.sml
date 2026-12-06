(* trFiles on RISC-V: tr_file_correct_riscv at the four benchmarks, whose riscv code tr<Name>CompileRiscv computes in the logic. *)
Theory trFilesRiscv
Ancestors
  trSieveCompileRiscv trMatmulCompileRiscv trFibCompileRiscv trHashCompileRiscv trCompiledRiscv
Libs
  preamble

Theorem sieve_compiled_correct_riscv:
  is_riscv_machine_config mc ==> tr_correct_riscv (:'ffi) mc sieve_riscv_oracle 63 sieve_riscv_file sieve_riscv_bytes sieve_riscv_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_riscv)
    (REWRITE_RULE [GSYM sieve_riscv_pan_to_word, GSYM tr_config_riscv_def] sieve_riscv_from_word_0)) (EQT_ELIM (EVAL ``file_ok sieve_riscv_file``)))
QED

Theorem matmul_compiled_correct_riscv:
  is_riscv_machine_config mc ==> tr_correct_riscv (:'ffi) mc matmul_riscv_oracle 63 matmul_riscv_file matmul_riscv_bytes matmul_riscv_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_riscv)
    (REWRITE_RULE [GSYM matmul_riscv_pan_to_word, GSYM tr_config_riscv_def] matmul_riscv_from_word_0)) (EQT_ELIM (EVAL ``file_ok matmul_riscv_file``)))
QED

Theorem fib_compiled_correct_riscv:
  is_riscv_machine_config mc ==> tr_correct_riscv (:'ffi) mc fib_riscv_oracle 63 fib_riscv_file fib_riscv_bytes fib_riscv_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_riscv)
    (REWRITE_RULE [GSYM fib_riscv_pan_to_word, GSYM tr_config_riscv_def] fib_riscv_from_word_0)) (EQT_ELIM (EVAL ``file_ok fib_riscv_file``)))
QED

Theorem hash_compiled_correct_riscv:
  is_riscv_machine_config mc ==> tr_correct_riscv (:'ffi) mc hash_riscv_oracle 63 hash_riscv_file hash_riscv_bytes hash_riscv_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_riscv)
    (REWRITE_RULE [GSYM hash_riscv_pan_to_word, GSYM tr_config_riscv_def] hash_riscv_from_word_0)) (EQT_ELIM (EVAL ``file_ok hash_riscv_file``)))
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("sieve_compiled_correct_riscv", sieve_compiled_correct_riscv), ("matmul_compiled_correct_riscv", matmul_compiled_correct_riscv), ("fib_compiled_correct_riscv", fib_compiled_correct_riscv), ("hash_compiled_correct_riscv", hash_compiled_correct_riscv)];
