(* tr_compiled_correct at four files, the benchmarks. For each, CakeML's compiler gives code for its translation, computed in the logic, so
   the theorem's hypothesis on the compiler is met, and that machine code behaves as nfrun does on the file (tr_correct). The heap each asks
   for is a number. *)
Theory trFiles
Ancestors
  trSieveCompile trMatmulCompile trFibCompile trHashCompile trCompiled
Libs
  preamble

(* The compiler's result for the file, as its theory saves it, and the file's sizes, put into tr_file_correct. *)
fun file_tac file pan_to_word from_word_0 =
  let
    val compiled = REWRITE_RULE [GSYM pan_to_word, GSYM tr_config_def] from_word_0
    val ok = EQT_ELIM (EVAL ``file_ok ^file``)
  in MATCH_ACCEPT_TAC (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] tr_file_correct) compiled) ok) end;

Theorem sieve_compiled_correct:
  is_arm8_machine_config mc ==> tr_correct (:'ffi) mc sieve_oracle 63 sieve_file sieve_bytes sieve_bitmaps
Proof
  file_tac ``sieve_file`` sieve_pan_to_word sieve_from_word_0
QED

Theorem matmul_compiled_correct:
  is_arm8_machine_config mc ==> tr_correct (:'ffi) mc matmul_oracle 63 matmul_file matmul_bytes matmul_bitmaps
Proof
  file_tac ``matmul_file`` matmul_pan_to_word matmul_from_word_0
QED

Theorem fib_compiled_correct:
  is_arm8_machine_config mc ==> tr_correct (:'ffi) mc fib_oracle 63 fib_file fib_bytes fib_bitmaps
Proof
  file_tac ``fib_file`` fib_pan_to_word fib_from_word_0
QED

Theorem hash_compiled_correct:
  is_arm8_machine_config mc ==> tr_correct (:'ffi) mc hash_oracle 63 hash_file hash_bytes hash_bitmaps
Proof
  file_tac ``hash_file`` hash_pan_to_word hash_from_word_0
QED

Theorem file_heaps:
  file_heap sieve_file = 66648 /\
  file_heap matmul_file = 241736 /\
  file_heap fib_file = 66552 /\
  file_heap hash_file = 66984
Proof
  EVAL_TAC
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("sieve_compiled_correct", sieve_compiled_correct),
           ("matmul_compiled_correct", matmul_compiled_correct),
           ("fib_compiled_correct", fib_compiled_correct),
           ("hash_compiled_correct", hash_compiled_correct)];
