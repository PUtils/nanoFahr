(* The runner, nfrun.pnk with the VM, the f64 module, the prepared interpreter and the v128 module, compiled to WebAssembly in the logic. nw is the number
   of words of memory the module has: it is in the code, as what TopAddr is compiled to. *)
Theory nfrunWasmCode
Ancestors
  panSem panLang panToWasm panToWasmModule wasmLang wasmDecode vmProg vmFloatProg fastProg nfrunProg vmVecProg
Libs
  preamble wordsLib

Definition nfrun_imports_def:
  nfrun_imports = [«args»; «allow»; «file»; «done»; «host»; «hostio»]
End

Definition nfrun_funs_def:
  nfrun_funs = nfrun_code ++ core_code ++ float_code ++ fast_code ++ vec_code
End

val code_defs = [nfrun_funs_def, nfrun_code_def, core_code_def, float_code_def, fast_code_def, vec_code_def];

Theorem nfrun_funs_names:
  ALL_DISTINCT (MAP FST nfrun_funs)
Proof
  rewrite_tac code_defs \\ EVAL_TAC
QED

val names = rhs (concl ((REWRITE_CONV code_defs THENC EVAL) “MAP FST nfrun_funs”));
val _ = print ("functions: " ^ term_to_string names ^ "\n");

(* The module's functions, by evaluation, one at a time. Each becomes a constant, NAME_wasm nw, holding its code. *)
val ctxt = rhs (concl (EVAL “module_ctxt nfrun_imports ^names nb”));
val body_defs = List.concat (map (fn thy => List.mapPartial (fn (n, th) => if String.isSuffix "_body_def" n then SOME th else NONE)
                                              (DB.definitions thy)) ["vmProg", "vmFloatProg", "fastProg", "nfrunProg", "vmVecProg"]);
val ctxt_tm = “module_ctxt nfrun_imports ^names nb”;
val entries = fst (listSyntax.dest_list (rhs (concl (REWRITE_CONV (listTheory.APPEND :: code_defs) “nfrun_funs”))));
fun compile_one e =
  let val n = stringSyntax.fromHOLstring (rhs (concl (EVAL “mlstring$explode ^(fst (pairSyntax.dest_pair e))”)))
      val th = (RAND_CONV (REWRITE_CONV body_defs) THENC EVAL) “compile_decl ^ctxt_tm ^e”
      val code = optionSyntax.dest_some (rhs (concl th)) handle HOL_ERR _ => raise Fail (n ^ " does not compile")
      val v = mk_var (n ^ "_wasm", “:num” --> type_of code)
      val def = new_definition (n ^ "_wasm_def", mk_eq (mk_comb (v, “nb : num”), code))
      val _ = print ("compiled " ^ n ^ "\n")
  in (def, REWRITE_RULE [GSYM def] th) end;
val compiled = map compile_one entries;

val code_list = listSyntax.mk_list (map (lhs o concl o SPEC_ALL o fst) compiled, “:func”);

Definition nfrun_wasm_def:
  nfrun_wasm nb = ^code_list
End

Theorem nfrun_wasm_compiled:
  compile_module nfrun_imports nfrun_funs nb = SOME (nfrun_wasm nb)
Proof
  ‘MAP FST nfrun_funs = ^names’ by (rewrite_tac code_defs \\ EVAL_TAC)
  \\ asm_rewrite_tac [compile_module_def, nfrun_wasm_def]
  \\ rewrite_tac (listTheory.APPEND :: code_defs)
  \\ rewrite_tac (listTheory.OPT_MMAP_def :: map snd compiled) \\ simp []
QED

(* The module has the types of up to 6 parameters; every function's locals are few. *)
Theorem nfrun_wasm_sizes:
  EVERY (λ(f,ps,body,sh). LENGTH ps < 8) nfrun_funs ∧ EVERY (λf. 8 + LENGTH f.locals < dimword (:32)) (nfrun_wasm nb) ∧
  LENGTH nfrun_imports = 6 ∧ LENGTH nfrun_funs + 6 < dimword (:32)
Proof
  rpt conj_tac
  >- (rewrite_tac code_defs \\ EVAL_TAC)
  >- (rewrite_tac (nfrun_wasm_def :: map fst compiled) \\ EVAL_TAC)
  >- EVAL_TAC
  \\ rewrite_tac code_defs \\ EVAL_TAC
QED

(* main is function 4, so 10 after the six imports. *)
Theorem nfrun_funs_main:
  4 < LENGTH nfrun_funs ∧ EL 4 nfrun_funs = («main», [], main_body, One)
Proof
  rewrite_tac code_defs \\ EVAL_TAC
QED

(* The module's types: 0 to 7 words to a word, then the host calls': two arrays, each a pointer and a length. *)
Definition nfrun_types_def:
  nfrun_types = GENLIST word_type 8 ++ [host_type]
End

Theorem nfrun_types_words:
  k < 8 ⇒ oEL k nfrun_types = SOME (word_type k)
Proof
  strip_tac \\ ‘k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7’ by decide_tac
  \\ simp [nfrun_types_def, oEL_THM]
QED

(* The module when a page has instantiated it: nw words of memory, all 0. *)
Definition nfrun_start_def:
  nfrun_start nw ck (ffi : 'ffi ffi_state) = wasm_start nfrun_imports nfrun_types (nfrun_wasm (8 * nw)) (8 * nw) ck ffi
End
