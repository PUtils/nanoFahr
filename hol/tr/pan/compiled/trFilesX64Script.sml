(* trFiles on x86-64: tr_file_correct_x64 at the four benchmarks, whose x64 code tr<Name>CompileX64 computes in the logic. *)
Theory trFilesX64
Ancestors
  trSieveCompileX64 trMatmulCompileX64 trFibCompileX64 trHashCompileX64 trCompiledX64
Libs
  preamble

Theorem sieve_compiled_correct_x64:
  is_x64_machine_config mc ==> tr_correct_x64 (:'ffi) mc sieve_x64_oracle 63 sieve_x64_file sieve_x64_bytes sieve_x64_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_x64)
    (REWRITE_RULE [GSYM sieve_x64_pan_to_word, GSYM tr_config_x64_def] sieve_x64_from_word_0)) (EQT_ELIM (EVAL ``file_ok sieve_x64_file``)))
QED

Theorem matmul_compiled_correct_x64:
  is_x64_machine_config mc ==> tr_correct_x64 (:'ffi) mc matmul_x64_oracle 63 matmul_x64_file matmul_x64_bytes matmul_x64_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_x64)
    (REWRITE_RULE [GSYM matmul_x64_pan_to_word, GSYM tr_config_x64_def] matmul_x64_from_word_0)) (EQT_ELIM (EVAL ``file_ok matmul_x64_file``)))
QED

Theorem fib_compiled_correct_x64:
  is_x64_machine_config mc ==> tr_correct_x64 (:'ffi) mc fib_x64_oracle 63 fib_x64_file fib_x64_bytes fib_x64_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_x64)
    (REWRITE_RULE [GSYM fib_x64_pan_to_word, GSYM tr_config_x64_def] fib_x64_from_word_0)) (EQT_ELIM (EVAL ``file_ok fib_x64_file``)))
QED

Theorem hash_compiled_correct_x64:
  is_x64_machine_config mc ==> tr_correct_x64 (:'ffi) mc hash_x64_oracle 63 hash_x64_file hash_x64_bytes hash_x64_bitmaps
Proof
  MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct_x64)
    (REWRITE_RULE [GSYM hash_x64_pan_to_word, GSYM tr_config_x64_def] hash_x64_from_word_0)) (EQT_ELIM (EVAL ``file_ok hash_x64_file``)))
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("sieve_compiled_correct_x64", sieve_compiled_correct_x64), ("matmul_compiled_correct_x64", matmul_compiled_correct_x64), ("fib_compiled_correct_x64", fib_compiled_correct_x64), ("hash_compiled_correct_x64", hash_compiled_correct_x64)];
