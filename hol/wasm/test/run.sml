(* Evaluates the programs semantics.py writes to PROGRAMS, and prints one line for each: its number, how it ended, and the stack, the
   globals, the memory and the number of host calls it left. *)
load "wasmEvalTheory"; load "intLib"; load "Timeout";
open HolKernel boolLib bossLib wordsLib wasmEvalTheory wasmSemTheory wasm_sem_commonTheory ancillaryOpsTheory;
val _ = set_grammar_ancestry ["wasmEval"];
val rules = [do_ld_eval, do_st_eval, do_div_eval, do_cmp_eq, do_una_eq, do_cvt_eq, set_byte_8, set_byte_16, exec_def,
             run_wasm_def, val_num_def, res_num_def, test_oracle_def, if_ok_def, sext_def, undefined_div_def] @
            (* The divisions' rules are conditional, and do_div_eval has them. *)
            List.filter (not o is_imp_only o snd o strip_forall o concl) (CONJUNCTS do_bin_eq);
val () = computeLib.add_funs rules;
(* A case's branches wait for its choice: some hold the rest of the run. *)
val () = app (fn t => computeLib.temp_set_EVAL_skip t (SOME 1))
  [“result_CASE”, “num_CASE”, “option_CASE”, “list_CASE”, “pair_CASE”, “value_CASE”, “ffi_result_CASE”];
fun flat t = String.translate (fn #"\n" => "" | #" " => "" | c => String.str c) t;
fun go (n, q) =
  let val th = Timeout.apply (Time.fromSeconds 60) EVAL (Parse.Term q) in print ("\nRESULT " ^ Int.toString n ^ " " ^ flat (term_to_string (rhs (concl th))) ^ "\n") end
  handle Timeout.TIMEOUT _ => print ("\nRESULT " ^ Int.toString n ^ " took too long\n")
       | e => print ("\nRESULT " ^ Int.toString n ^ " failed: " ^ flat (General.exnMessage e) ^ "\n");
val _ = Globals.linewidth := 1000000;
val _ = Globals.max_print_depth := ~1;
