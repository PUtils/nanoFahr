(* main_correct carried to the WebAssembly: the runner's module, instantiated with nw words of zeroed memory and its main called, does
   what main_correct says nfrun.pnk does. This is module_call at the functions compiled in nfrunWasmCode. What is left as hypotheses is
   the host's contract, its hosts and what @args, @allow and @file give, that the file and what it asks for fit in the memory, and a clock
   that covers the run, which is the semantics's and not the engine's. What nfrun_out can be, and that a file that runs does so in its own memory with only its
   granted capabilities, is nfrun_out_safe of nfrunSafe. *)
Theory nfrunWasm
Ancestors
  panSem panLang panToWasmModule nfrunWasmCode nfrunWasmBytes wasmDecode wasmSem wasmLang vmProg vmFloatProg fastProg nfrunProg nfrunMain ffi machine file
  floatSpec vmStep alignment
Libs
  preamble wordsLib intLib

Theorem alookup_append5[local]:
  ALL_DISTINCT (MAP FST (a ++ b ++ c ++ d ++ f)) ∧
  (ALOOKUP a n = SOME e ∨ ALOOKUP b n = SOME e ∨ ALOOKUP c n = SOME e ∨ ALOOKUP d n = SOME e) ⇒
  ALOOKUP (a ++ b ++ c ++ d ++ f) n = SOME e
Proof
  rw [] \\ irule ALOOKUP_ALL_DISTINCT_MEM \\ simp [] \\ imp_res_tac ALOOKUP_MEM \\ simp []
QED

Theorem funs_hold[local]:
  core_in (alist_to_fmap nfrun_funs) ∧ float_in (alist_to_fmap nfrun_funs) ∧ fast_in (alist_to_fmap nfrun_funs) ∧
  nfrun_in (alist_to_fmap nfrun_funs)
Proof
  ‘ALL_DISTINCT (MAP FST (nfrun_code ++ core_code ++ float_code ++ fast_code ++ vec_code))’ by metis_tac [nfrun_funs_names, nfrun_funs_def]
  \\ rw [core_in_def, float_in_def, fast_in_def, nfrun_in_def, nfrun_funs_def] \\ irule alookup_append5 \\ simp []
QED

Theorem nfrun_wasm_correct:
  (* The host: its @host and @hostio return, and what @args, @allow and @file give. *)
  host_ok (ffi : 'ffi ffi_state).oracle ∧ LENGTH ab = 64 ∧
  fills ffi.oracle «args» ab ∧ fills ffi.oracle «allow» allow ∧ fills ffi.oracle «file» fb ∧
  le64 ab 48 = LENGTH fb ∧ le64 ab 56 = LENGTH allow ∧ LENGTH allow < 2 ** 56 ∧ LENGTH fb < 2 ** 56 ∧
  (* The file, and what it asks for, fit in the module's memory. *)
  8 * nw < 2 ** 32 ∧ 320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) ≤ 8 * nw ∧ 3 * LENGTH fb + 100 < ck ∧
  (∀i. parse (args_lims ab) fb = Accepted i ⇒
       ¬word_bit 2 i.i_modules ∧ i.i_io_cap < 2 ** 32 ∧ i.i_mem_size < 2 ** 56 ∧
       320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len ≤ 8 * nw ∧
       (312 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len +
         3 * LENGTH fb + 210 < ck) ⇒
  ∃ffi0 out ffi' r t1.
    ffi0.oracle = ffi.oracle ∧ nfrun_out ieee_ops ab allow fb ffi0 = (out, ffi') ∧
    exec (Call 10w) (nfrun_start nw ck ffi) = (r, t1) ∧
    case done_call ffi' out of
    | FFI_return st' bs => r = RNormal ∧ t1.stack = [I64 0w] ∧ t1.ffi = st'
    | FFI_final e => r = RFinal e ∧ t1.ffi = ffi'
Proof
  strip_tac
  \\ qabbrev_tac ‘s = (ARB : (64, 'ffi) panSem$state) with
       <| locals := FEMPTY; memory := (λa. Word 0w); memaddrs := {a | aligned 3 a ∧ w2n a < 8 * nw}; base_addr := 0w;
          top_addr := n2w (8 * nw); be := F; code := alist_to_fmap nfrun_funs; clock := ck - 1; ffi := ffi |>’
  \\ qspecl_then [‘s’, ‘nw’, ‘ab’, ‘allow’, ‘fb’] mp_tac (Q.GENL [‘t’, ‘nw’, ‘ab’, ‘allow’, ‘fb’] main_correct)
  \\ impl_tac
  >- (simp [Abbr ‘s’, funs_hold] \\ fs [] \\ rpt conj_tac
      >- EVAL_TAC
      >- (rpt strip_tac \\ simp [aligned_w2n])
      \\ rpt strip_tac \\ res_tac \\ simp [])
  \\ strip_tac
  \\ Cases_on ‘nfrun_out ieee_ops ab allow fb ffi0’ \\ rename1 ‘_ = (out, ffi')’
  \\ qexistsl_tac [‘ffi0’, ‘out’, ‘ffi'’]
  \\ ‘ffi0.oracle = ffi.oracle’ by fs [Abbr ‘s’]
  \\ ‘pan_start s (8 * nw)’ by simp [pan_start_def, Abbr ‘s’]
  \\ ‘∀f e. ALOOKUP nfrun_funs f = SOME e ⇒ FLOOKUP s.code f = SOME e’ by simp [Abbr ‘s’]
  \\ ‘s.clock < ck ∧ s.ffi = ffi’ by simp [Abbr ‘s’]
  \\ qpat_x_assum ‘Abbrev _’ kall_tac
  \\ mp_tac (module_call |> Q.INST [‘imports’ |-> ‘nfrun_imports’, ‘fs’ |-> ‘nfrun_funs’, ‘nb’ |-> ‘8 * nw’,
       ‘funcs’ |-> ‘nfrun_wasm (8 * nw)’, ‘types’ |-> ‘nfrun_types’, ‘i’ |-> ‘4’, ‘main’ |-> ‘«main»’, ‘body’ |-> ‘main_body’, ‘s1’ |-> ‘t'’,
       ‘res’ |-> ‘FST (main_end (out : word64 # word64 # word64 # word64, ffi' : 'ffi ffi_state))’] |> Q.GENL [‘nt’, ‘v’, ‘fe’])
  \\ disch_then (qspecl_then [‘8’, ‘ValWord 0w’, ‘case done_call ffi' out of FFI_final e => e | _ => ARB’] mp_tac)
  \\ mp_tac (Q.INST [‘nb’ |-> ‘8 * nw’] nfrun_wasm_sizes)
  \\ simp [nfrun_wasm_compiled, nfrun_funs_names, nfrun_funs_main, nfrun_types_words, SF SFY_ss, nfrun_start_def]
  \\ fs [main_end_def] \\ Cases_on ‘done_call ffi' out’ \\ fs [outcome_def]
  \\ strip_tac \\ strip_tac \\ fs [] \\ qexists_tac ‘t1’ \\ simp []
QED

(* The same of the file: for p pages of memory, its bytes, with any custom sections after them, decode to a module whose exported main,
   called in a fresh instance, does that. *)
Theorem nfrun_file_correct:
  (* The host: its @host and @hostio return, and what @args, @allow and @file give. *)
  host_ok (ffi : 'ffi ffi_state).oracle ∧ LENGTH ab = 64 ∧
  fills ffi.oracle «args» ab ∧ fills ffi.oracle «allow» allow ∧ fills ffi.oracle «file» fb ∧
  le64 ab 48 = LENGTH fb ∧ le64 ab 56 = LENGTH allow ∧ LENGTH allow < 2 ** 56 ∧ LENGTH fb < 2 ** 56 ∧
  (* The file, and what it asks for, fit in p pages of memory. *)
  320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) ≤ 65536 * w2n (p : word16) ∧ 3 * LENGTH fb + 100 < ck ∧
  (∀i. parse (args_lims ab) fb = Accepted i ⇒
       ¬word_bit 2 i.i_modules ∧ i.i_io_cap < 2 ** 32 ∧ i.i_mem_size < 2 ** 56 ∧
       320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len ≤ 65536 * w2n (p : word16) ∧
       (312 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len +
         3 * LENGTH fb + 210 < ck) ∧
  all_custom (LENGTH extra) extra ⇒
  ∃m i. dec_module (nfrun_wasm_bytes p ++ extra) = SOME m ∧ m.m_imports = nfrun_imports ∧ ALOOKUP m.m_exports «main» = SOME (0, i) ∧
    ∃ffi0 out ffi' r t1.
      ffi0.oracle = ffi.oracle ∧ nfrun_out ieee_ops ab allow fb ffi0 = (out, ffi') ∧
      exec (Call (n2w i)) (module_start m ck ffi) = (r, t1) ∧
      case done_call ffi' out of
      | FFI_return st' bs => r = RNormal ∧ t1.stack = [I64 0w] ∧ t1.ffi = st'
      | FFI_final e => r = RFinal e ∧ t1.ffi = ffi'
Proof
  strip_tac
  \\ mp_tac nfrun_wasm_decodes \\ impl_tac >- first_assum ACCEPT_TAC \\ strip_tac
  \\ qexistsl_tac [‘<| m_types := nfrun_types; m_imports := nfrun_imports; m_funcs := nfrun_wasm (65536 * w2n p); m_pages := w2n p;
                       m_exports := [(«main», 0, 10); («memory», 2, 0)] |>’, ‘10’]
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >- simp_tac (srw_ss()) []
  \\ conj_tac >- simp_tac (srw_ss()) [alistTheory.ALOOKUP_def]
  \\ ‘8 * (8192 * w2n p) = 65536 * w2n p’ by simp []
  \\ ‘w2n p < 65536’ by (assume_tac (INST_TYPE [alpha |-> “:16”] wordsTheory.w2n_lt) \\ fs [])
  \\ ‘65536 * w2n p < 2 ** 32’ by simp []
  \\ ‘module_start <| m_types := nfrun_types; m_imports := nfrun_imports; m_funcs := nfrun_wasm (65536 * w2n p); m_pages := w2n p;
                       m_exports := [(«main», 0, 10); («memory», 2, 0)] |> ck ffi = nfrun_start (8192 * w2n p) ck ffi’ by
       (simp_tac (srw_ss()) [module_start_def, nfrun_start_def, wasm_start_def] \\ asm_rewrite_tac [])
  \\ pop_assum SUBST1_TAC
  \\ mp_tac (Q.INST [‘nw’ |-> ‘8192 * w2n (p:word16)’] nfrun_wasm_correct)
  \\ impl_tac >- (asm_rewrite_tac [] \\ fs [])
  \\ disch_then ACCEPT_TAC
QED

(* No cheat, oracle or axiom, in these theorems or anything they use. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then print (n ^ ": no oracle, no axiom\n")
             else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("nfrun_wasm_correct", nfrun_wasm_correct), ("nfrun_file_correct", nfrun_file_correct)];
