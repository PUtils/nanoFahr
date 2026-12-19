(* A whole program compiled by pan_to_wasm, as a WebAssembly module, and the state the module starts in. Its memory is nb bytes, all 0 as
   WebAssembly starts it, and is all of Pancake's: base is 0 and top is nb. Its imports are the program's host calls, its types start with
   0, 1, ... words to a word, and its functions are the program's in order. module_call: calling a function of it does what the Pancake does. *)
Theory panToWasmModule
Ancestors
  panSem panLang panToWasm panToWasmProof panToWasmMem panToWasmStmt wasmSem wasmLang wasm_sem_common ffi finite_map byte alignment
  rich_list misc
Libs
  preamble wordsLib

Definition module_ctxt_def:
  module_ctxt imports fns nb =
    <| vars := FEMPTY; funcs := FEMPTY |++ ZIP (fns, GENLIST (λi. LENGTH imports + i) (LENGTH fns));
       ffis := FEMPTY |++ ZIP (imports, GENLIST I (LENGTH imports)); base := 0w; top := n2w nb |>
End

Definition compile_decl_def:
  compile_decl c (f : mlstring, ps : (mlstring # shape) list, body : 64 panLang$prog, sh) =
    if sh = One ∧ EVERY (λp. SND p = One) ps then compile_func c (MAP FST ps) body else NONE
End

Definition compile_module_def:
  compile_module imports fs nb = OPT_MMAP (compile_decl (module_ctxt imports (MAP FST fs) nb)) fs
End

Definition word_type_def:
  word_type k : functype = (REPLICATE k (Tnum Int W64), [Tnum Int W64])
End

Definition wasm_start_def:
  wasm_start imports types funcs nb ck (ffi : 'ffi ffi_state) =
    <| clock := ck; stack := []; locals := []; globals := []; memory := REPLICATE nb 0w; types := types;
       funcs := funcs; func_table := []; imports := imports; ffi := ffi |> : 'ffi wasmSem$state
End

(* The same start in Pancake: nb bytes of zeroed memory from address 0. *)
Definition pan_start_def:
  pan_start (s : (64, 'ffi) panSem$state) nb ⇔
    s.locals = FEMPTY ∧ s.memory = (λa. Word 0w) ∧ s.memaddrs = {a | aligned 3 a ∧ w2n a < nb} ∧
    s.base_addr = 0w ∧ s.top_addr = n2w nb ∧ ¬s.be
End

Theorem module_ctxt_fields[simp]:
  (module_ctxt imports fns nb).base = 0w ∧ (module_ctxt imports fns nb).top = n2w nb ∧ (module_ctxt imports fns nb).vars = FEMPTY
Proof
  simp [module_ctxt_def]
QED

Theorem flookup_index:
  ∀l n f i. FLOOKUP (FEMPTY |++ ZIP (l, GENLIST (λi. n + i) (LENGTH l))) f = SOME i ⇒
            ∃j. j < LENGTH l ∧ i = n + j ∧ EL j l = f
Proof
  rpt strip_tac \\ fs [flookup_fupdate_list, AllCaseEqs()] \\ imp_res_tac ALOOKUP_MEM \\ fs [MEM_ZIP]
  \\ rename1 ‘j < LENGTH l’ \\ qexists_tac ‘j’ \\ gvs []
QED

Theorem funcs_lookup:
  FLOOKUP (module_ctxt imports fns nb).funcs f = SOME fi ⇒ ∃j. j < LENGTH fns ∧ fi = LENGTH imports + j ∧ EL j fns = f
Proof
  mp_tac (Q.ISPECL [‘fns : mlstring list’, ‘LENGTH (imports : mlstring list)’, ‘f : mlstring’, ‘fi : num’] flookup_index) \\ simp [module_ctxt_def]
QED

Theorem ffis_lookup:
  FLOOKUP (module_ctxt imports fns nb).ffis f = SOME i ⇒ i < LENGTH imports ∧ EL i imports = f
Proof
  mp_tac (Q.ISPECL [‘imports : mlstring list’, ‘0n’, ‘f : mlstring’, ‘i : num’] flookup_index)
  \\ ‘(λi. 0 + i) = I : num -> num’ by simp [FUN_EQ_THM] \\ asm_rewrite_tac [] \\ simp [module_ctxt_def] \\ metis_tac []
QED

Theorem opt_mmap_el:
  ∀l r j. OPT_MMAP f l = SOME r ⇒ LENGTH r = LENGTH l ∧ (j < LENGTH l ⇒ f (EL j l) = SOME (EL j r))
Proof
  Induct \\ rw [] \\ gvs [] \\ res_tac \\ fs [] \\ Cases_on ‘j’ \\ fs []
QED

Theorem one_shapes:
  ∀ps. EVERY (λp. SND p = One) ps ⇒ MAP (λp. (p, One)) (MAP FST ps) = ps
Proof
  Induct \\ simp [] \\ Cases \\ simp []
QED

Theorem module_code_rel:
  compile_module imports fs nb = SOME funcs ∧ ALL_DISTINCT (MAP FST fs) ∧ LENGTH imports + LENGTH fs < dimword (:32) ∧
  EVERY (λ(f,ps,body,sh). LENGTH ps < nt) fs ∧ EVERY (λf. nt + LENGTH f.locals < dimword (:32)) funcs ∧
  (∀f e. ALOOKUP fs f = SOME e ⇒ FLOOKUP (s : (64, 'ffi) panSem$state).code f = SOME e) ∧
  t.imports = imports ∧ t.funcs = funcs ∧ (∀k. k < nt ⇒ oEL k t.types = SOME (word_type k)) ⇒
  code_rel (module_ctxt imports (MAP FST fs) nb) s t
Proof
  strip_tac \\ rw [code_rel_def]
  >- (imp_res_tac funcs_lookup \\ fs [])
  >- (imp_res_tac funcs_lookup \\ fs [])
  >- (drule funcs_lookup \\ strip_tac
      \\ ‘∃g ps body sh. EL j fs = (g, ps, body, sh)’ by metis_tac [PAIR]
      \\ ‘g = f’ by gvs [EL_MAP]
      \\ fs [compile_module_def] \\ drule opt_mmap_el \\ disch_then (qspec_then ‘j’ mp_tac) \\ simp [compile_decl_def]
      \\ strip_tac
      \\ ‘MAP (λp. (p, One)) (MAP FST ps) = ps’ by simp [one_shapes]
      \\ ‘ALOOKUP fs f = SOME (ps, body, One)’ by
           (irule ALOOKUP_ALL_DISTINCT_MEM \\ simp [MEM_EL] \\ qexists_tac ‘j’ \\ simp [])
      \\ ‘LENGTH ps < nt’ by (qpat_x_assum ‘EVERY _ fs’ mp_tac \\ simp [EVERY_EL] \\ disch_then (qspec_then ‘j’ mp_tac) \\ simp [])
      \\ ‘nt + LENGTH (EL j t.funcs).locals < dimword (:32)’ by (fs [EVERY_EL])
      \\ qexistsl_tac [‘MAP FST ps’, ‘body’, ‘EL j t.funcs’]
      \\ asm_rewrite_tac [] \\ gvs [oEL_THM, word_type_def])
  \\ imp_res_tac ffis_lookup \\ fs []
QED

Theorem zero_bytes_rel:
  nb < dimword (:32) ∧ nb MOD 8 = 0 ⇒ bytes_rel 0w {a | aligned 3 a ∧ w2n a < nb} (λa. Word 0w) (REPLICATE nb 0w)
Proof
  strip_tac \\ simp [bytes_rel_def, off_def] \\ gen_tac \\ strip_tac
  \\ ‘w2n a < nb’ by
    (‘w2n (byte_align a) = 8 * (w2n a DIV 8)’ by
       (simp [byte_align_def, align_w2n] \\ ‘w2n a < dimword (:64)’ by simp [w2n_lt] \\ fs []
        \\ irule LESS_EQ_LESS_TRANS \\ qexists_tac ‘w2n a’ \\ simp [] \\ intLib.ARITH_TAC)
     \\ fs [] \\ qpat_x_assum ‘nb MOD 8 = 0’ mp_tac \\ qpat_x_assum ‘_ < nb’ mp_tac \\ rpt (pop_assum kall_tac) \\ intLib.ARITH_TAC)
  \\ simp [EL_REPLICATE, get_byte_def]
QED

(* Calling function main, of no parameters, from the module's starting state: the same result, host state and value as its body's run in
   Pancake, with at least one more clock tick than that run started with. *)
Theorem module_call:
  compile_module imports fs nb = SOME funcs ∧ ALL_DISTINCT (MAP FST fs) ∧ LENGTH imports + LENGTH fs < dimword (:32) ∧
  EVERY (λ(f,ps,body,sh). LENGTH ps < nt) fs ∧ EVERY (λf. nt + LENGTH f.locals < dimword (:32)) funcs ∧
  (∀k. k < nt ⇒ oEL k types = SOME (word_type k)) ∧
  (∀f e. ALOOKUP fs f = SOME e ⇒ FLOOKUP (s : (64, 'ffi) panSem$state).code f = SOME e) ∧
  nb < dimword (:32) ∧ nb MOD 8 = 0 ∧ pan_start s nb ∧ s.clock < ck ∧
  i < LENGTH fs ∧ EL i fs = (main, [], body, One) ∧
  evaluate (body, s) = (res, s1) ∧ (res = SOME (Return v) ∨ res = SOME (FinalFFI fe)) ⇒
  ∃r t1. exec (Call (n2w (LENGTH imports + i))) (wasm_start imports types funcs nb ck s.ffi) = (r, t1) ∧ t1.ffi = s1.ffi ∧
         (res = SOME (Return v) ⇒ ∃w. v = ValWord w ∧ r = RNormal ∧ t1.stack = [I64 w]) ∧
         (res = SOME (FinalFFI fe) ⇒ r = RFinal fe)
Proof
  strip_tac
  \\ (qabbrev_tac ‘c = module_ctxt imports (MAP FST fs) nb’
  \\ qabbrev_tac ‘t = wasm_start imports types funcs nb ck s.ffi’
  \\ qabbrev_tac ‘s0 = s with clock := SUC s.clock’
  \\ ‘code_rel c s0 t’ by
       (qunabbrev_tac ‘c’ \\ mp_tac (Q.INST [‘s’ |-> ‘s0’] module_code_rel) \\ impl_tac \\ simp []
        \\ simp [Abbr ‘s0’, Abbr ‘t’, wasm_start_def])
  \\ ‘c.base = 0w ∧ c.top = n2w nb ∧ c.vars = FEMPTY’ by simp [Abbr ‘c’]
  \\ ‘glob c s0 t’ by
       (fs [glob_def] \\ mp_tac zero_bytes_rel \\ fs [pan_start_def, Abbr ‘s0’, Abbr ‘t’, wasm_start_def, aligned_0])
  \\ ‘locs c 0 s0 t’ by fs [locs_def, locals_rel_def, pan_start_def, Abbr ‘s0’, Abbr ‘t’, wasm_start_def]
  \\ ‘MEM (main, [], body, One) fs’ by metis_tac [MEM_EL]
  \\ ‘ALOOKUP fs main = SOME ([], body, One)’ by (irule ALOOKUP_ALL_DISTINCT_MEM \\ simp [])
  \\ ‘FLOOKUP c.funcs main = SOME (LENGTH imports + i)’ by
       (simp [Abbr ‘c’, module_ctxt_def, flookup_fupdate_list]
        \\ ‘ALOOKUP (REVERSE (ZIP (MAP FST fs, GENLIST (λi. LENGTH imports + i) (LENGTH fs)))) main = SOME (LENGTH imports + i)’
             suffices_by simp []
        \\ irule ALOOKUP_ALL_DISTINCT_MEM \\ simp [MAP_REVERSE, MAP_ZIP, MEM_ZIP] \\ qexists_tac ‘i’ \\ simp [EL_MAP])
  \\ ‘lookup_code s0.code main ([] : 64 v list) = SOME (body, FEMPTY, One)’ by
       (simp [lookup_code_def, Abbr ‘s0’, FUPDATE_LIST_THM] \\ res_tac \\ simp [])
  \\ ‘dec_clock s0 with locals := FEMPTY = s’ by
       fs [dec_clock_def, Abbr ‘s0’, pan_start_def, panSemTheory.state_component_equality]
  \\ ‘call_ok main [] s0’ by simp [call_ok_def, stmt_ok_all]
  \\ ‘s0.clock ≠ 0 ∧ s0.clock ≤ t.clock ∧ t.stack = []’ by simp [Abbr ‘s0’, Abbr ‘t’, wasm_start_def]
  \\ mp_tac (Q.INST [‘f’ |-> ‘main’, ‘args’ |-> ‘[]’, ‘s’ |-> ‘s0’, ‘n’ |-> ‘0’, ‘fi’ |-> ‘LENGTH (imports : mlstring list) + i’,
                     ‘iss’ |-> ‘[]’, ‘vs’ |-> ‘[]’, ‘prog’ |-> ‘body’, ‘pl’ |-> ‘FEMPTY’, ‘sh’ |-> ‘One’, ‘k’ |-> ‘0’]
               (INST_TYPE [alpha |-> “:'ffi”] exec_args_call))
  \\ impl_tac >- (simp [compile_exp_def] \\ fs [])
  \\ rewrite_tac [listTheory.FLAT, listTheory.APPEND, exec_list_single] \\ strip_tac
  \\ qexistsl_tac [‘r’, ‘t1’] \\ fs [glob_def] \\ gvs [])
QED
