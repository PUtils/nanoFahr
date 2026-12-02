(* pan_to_wasm's statements against Pancake's evaluate: where Pancake ends without an error or running out of clock, the compiled code
   ends the same way, with the same memory, host and variables. compile_prog_correct. *)
Theory panToWasmStmt
Ancestors
  panSem panLang panToWasm panToWasmProof panToWasmMem wasmSem wasmLang wasm_sem_common ancillaryOps ffi finite_map rich_list misc
Libs
  preamble wordsLib

(* Every function and host call the context names is where it says: a function's code is its Pancake body compiled, after the imports,
   and type k is k words to one. *)
Definition code_rel_def:
  code_rel c (s : (64, 'ffi) panSem$state) (t : 'ffi wasmSem$state) ⇔
    (∀f fi. FLOOKUP c.funcs f = SOME fi ⇒
       LENGTH t.imports ≤ fi ∧ fi < dimword (:32) ∧
       ∃ps body func.
         FLOOKUP s.code f = SOME (MAP (λp. (p, One)) ps, body, One) ∧
         compile_func c ps body = SOME func ∧
         oEL (fi - LENGTH t.imports) t.funcs = SOME func ∧
         LENGTH ps + LENGTH func.locals < dimword (:32) ∧
         oEL (LENGTH ps) t.types = SOME (REPLICATE (LENGTH ps) (Tnum Int W64), [Tnum Int W64])) ∧
    (∀f i. FLOOKUP c.ffis f = SOME i ⇒ i < LENGTH t.imports ∧ i < dimword (:32) ∧ EL i t.imports = f)
End

(* Everything but the variables. *)
Definition glob_def:
  glob c (s : (64, 'ffi) panSem$state) (t : 'ffi wasmSem$state) ⇔
    bytes_rel c.base s.memaddrs s.memory t.memory ∧ (∀a. a ∈ s.memaddrs ⇒ aligned 3 a) ∧
    s.base_addr = c.base ∧ s.top_addr = c.top ∧ ¬s.be ∧ aligned 3 c.base ∧
    LENGTH t.memory < dimword (:32) ∧ t.ffi = s.ffi ∧ code_rel c s t
End

(* The variables: words, each in the local of its own that the context gives it, all below n. *)
Definition locs_def:
  locs c n (s : (64, 'ffi) panSem$state) (t : 'ffi wasmSem$state) ⇔
    locals_rel c.vars s.locals t.locals ∧
    (∀v x. FLOOKUP s.locals v = SOME x ⇒ ∃w. x = ValWord w) ∧
    (∀v i. FLOOKUP c.vars v = SOME i ⇒ i < n) ∧
    (∀v1 v2 i. FLOOKUP c.vars v1 = SOME i ∧ FLOOKUP c.vars v2 = SOME i ⇒ v1 = v2) ∧
    LENGTH t.locals < dimword (:32)
End

(* The locals below n that are no variable's are untouched. *)
Definition frame_def:
  frame c n (t : 'ffi wasmSem$state) t1 ⇔
    LENGTH t1.locals = LENGTH t.locals ∧
    ∀j. j < n ∧ (∀v. FLOOKUP c.vars v ≠ SOME j) ⇒ EL j t1.locals = EL j t.locals
End

(* How a statement's end in Pancake, and the state it leaves, are WebAssembly's. l is where break and continue branch to. *)
Definition ends_def:
  (ends c l n s1 t (NONE : 64 panSem$result option) r t1 ⇔
     r = RNormal ∧ t1.stack = t.stack ∧ glob c s1 t1 ∧ locs c n s1 t1 ∧ frame c n t t1) ∧
  (ends c l n s1 t (SOME Break) r t1 ⇔
     ∃b k. l = SOME (b, k) ∧ r = RBreak b ∧ glob c s1 t1 ∧ locs c n s1 t1 ∧ frame c n t t1) ∧
  (ends c l n s1 t (SOME Continue) r t1 ⇔
     ∃b k. l = SOME (b, k) ∧ r = RBreak k ∧ glob c s1 t1 ∧ locs c n s1 t1 ∧ frame c n t t1) ∧
  (ends c l n s1 t (SOME (Return v)) r t1 ⇔
     ∃w st. v = ValWord w ∧ r = RReturn ∧ t1.stack = I64 w :: st ∧ glob c s1 t1) ∧
  (ends c l n s1 t (SOME (FinalFFI f)) r t1 ⇔ r = RFinal f ∧ glob c s1 t1) ∧
  (ends c l n s1 t _ r t1 ⇔ F)
End

Theorem code_rel_upd[simp]:
  (code_rel c s (t with memory := bs) ⇔ code_rel c s t) ∧ (code_rel c s (t with ffi := f) ⇔ code_rel c s t) ∧
  (code_rel c (s with memory := m) t ⇔ code_rel c s t) ∧ (code_rel c (s with ffi := f') t ⇔ code_rel c s t) ∧
  (code_rel c (s with <| memory := m; ffi := f' |>) t ⇔ code_rel c s t) ∧
  (code_rel c s (t with <| memory := bs; ffi := f |>) ⇔ code_rel c s t)
Proof
  rw [code_rel_def]
QED

Theorem glob_stack[simp]:
  (glob c s (t with stack := st) ⇔ glob c s t) ∧ (glob c s (t with clock := k) ⇔ glob c s t) ∧
  (glob c s (t with locals := ls) ⇔ glob c s t) ∧
  (glob c (s with locals := pl) t ⇔ glob c s t) ∧ (glob c (s with clock := k) t ⇔ glob c s t)
Proof
  rw [glob_def, code_rel_def]
QED

Theorem locs_stack[simp]:
  (locs c n s (t with stack := st) ⇔ locs c n s t) ∧ (locs c n s (t with clock := k) ⇔ locs c n s t) ∧
  (locs c n s (t with memory := m) ⇔ locs c n s t) ∧ (locs c n s (t with ffi := f) ⇔ locs c n s t) ∧
  (locs c n (s with clock := k) t ⇔ locs c n s t) ∧ (locs c n (s with memory := m') t ⇔ locs c n s t) ∧
  (locs c n (s with ffi := f') t ⇔ locs c n s t)
Proof
  rw [locs_def]
QED

Theorem glob_vars[simp]:
  glob (c with vars := vs) s t ⇔ glob c s t
Proof
  ‘∀ps body. compile_func (c with vars := vs) ps body = compile_func c ps body’ by rw [compile_func_def]
  \\ rw [glob_def, code_rel_def]
QED

Theorem frame_refl[simp]:
  frame c n t t
Proof
  rw [frame_def]
QED

Theorem frame_trans:
  frame c n t t1 ∧ frame c n t1 t2 ⇒ frame c n t t2
Proof
  rw [frame_def]
QED

Theorem rels_exp:
  glob c s t ∧ locs c n s t ⇒ state_rel c s t ∧ words_ok s
Proof
  rw [glob_def, locs_def, state_rel_def, words_ok_def] \\ res_tac \\ simp [mem_rel_bytes]
  \\ Cases_on ‘s.memory a’ \\ simp []
QED

Theorem exp_ok:
  compile_exp c e = SOME is ∧ eval s e = SOME v ∧ glob c s t ∧ locs c n s t ⇒
  ∃w. v = ValWord w ∧ ∀st. exec_list is (t with stack := st) = (RNormal, t with stack := I64 w :: st)
Proof
  strip_tac \\ drule_all rels_exp \\ strip_tac
  \\ drule_all (CONJUNCT1 compile_exp_correct) \\ strip_tac
  \\ qexists_tac ‘w’ \\ rw []
  \\ first_x_assum (qspec_then ‘t with stack := st’ mp_tac) \\ simp []
QED

Theorem exec_flat:
  ∀iss ws (t:'ffi wasmSem$state).
    LIST_REL (λis w. ∀t. state_rel c s t ⇒ exec_list is t = (RNormal, t with stack := I64 w :: t.stack)) iss ws ∧
    state_rel c s t ⇒
    exec_list (FLAT iss) t = (RNormal, t with stack := REVERSE (MAP I64 ws) ++ t.stack)
Proof
  Induct >- (rw [] \\ gvs [] \\ simp [wasmSemTheory.state_component_equality])
  \\ rw [] \\ gvs [] \\ simp [exec_list_append]
  \\ rename1 ‘LIST_REL _ iss ws’
  \\ last_x_assum (qspecl_then [‘ws’, ‘t with stack := I64 w :: t.stack’] mp_tac) \\ simp []
  \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND]
QED

Theorem exps_ok:
  compile_exps c es = SOME iss ∧ OPT_MMAP (eval s) es = SOME vs ∧ glob c s t ∧ locs c n s t ⇒
  ∃ws. vs = MAP ValWord ws ∧ LENGTH iss = LENGTH ws ∧
       ∀st. exec_list (FLAT iss) (t with stack := st) = (RNormal, t with stack := REVERSE (MAP I64 ws) ++ st)
Proof
  strip_tac \\ drule_all rels_exp \\ strip_tac
  \\ drule_all (CONJUNCT2 compile_exp_correct) \\ strip_tac
  \\ qexists_tac ‘ws’ \\ imp_res_tac LIST_REL_LENGTH \\ rw []
  \\ drule exec_flat \\ disch_then (qspec_then ‘t with stack := st’ mp_tac) \\ simp []
QED

(* What compile_prog asks of each statement. *)
Theorem compile_Dec:
  compile_prog c l n (Dec v sh e p) = SOME (is, n') ⇒
  ∃is1 is2. sh = One ∧ compile_exp c e = SOME is1 ∧
    compile_prog (c with vars := c.vars |+ (v, n)) l (n + 1) p = SOME (is2, n') ∧
    is = is1 ++ [Variable (LocalSet (n2w n))] ++ is2
Proof
  Cases_on ‘sh’ \\ rw [compile_prog_def, AllCaseEqs()] \\ simp []
QED

Theorem compile_prog_mono:
  ∀c l n p is n'. compile_prog c l n p = SOME (is, n') ⇒ n ≤ n'
Proof
  ho_match_mp_tac compile_prog_ind \\ rw [compile_prog_def, AllCaseEqs()] \\ res_tac \\ gvs []
QED

(* Setting a variable, old or new. *)
Theorem locs_set_old:
  locs c n s t ∧ FLOOKUP c.vars v = SOME i ∧ n ≤ LENGTH t.locals ⇒
  i < LENGTH t.locals ∧ i < dimword (:32) ∧
  locs c n (s with locals := s.locals |+ (v, ValWord w)) (t with locals := LUPDATE (I64 w) i t.locals) ∧
  frame c n t (t with locals := LUPDATE (I64 w) i t.locals)
Proof
  strip_tac \\ fs [locs_def, locals_rel_def]
  \\ conj_asm1_tac >- (res_tac \\ simp []) \\ conj_tac >- (res_tac \\ simp [])
  \\ rw [frame_def, EL_LUPDATE, FLOOKUP_UPDATE] \\ gvs [AllCaseEqs()] \\ res_tac \\ gvs [] \\ metis_tac []
QED

Theorem locs_set_new:
  locs c n s t ∧ n < LENGTH t.locals ⇒
  locs (c with vars := c.vars |+ (v, n)) (n + 1) (s with locals := s.locals |+ (v, ValWord w))
    (t with locals := LUPDATE (I64 w) n t.locals)
Proof
  strip_tac \\ fs [locs_def, locals_rel_def]
  \\ rw [EL_LUPDATE, FLOOKUP_UPDATE] \\ gvs [AllCaseEqs()] \\ res_tac \\ gvs []
QED

Theorem FLOOKUP_res_var:
  FLOOKUP (res_var l (v, old)) u = if u = v then old else FLOOKUP l u
Proof
  Cases_on ‘old’ \\ rw [res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

Theorem state_stack_id[simp]:
  (t : 'ffi wasmSem$state) with stack := t.stack = t ∧
  t with <| stack := t.stack; locals := ls |> = t with locals := ls ∧
  t with <| stack := t.stack; memory := bs |> = t with memory := bs
Proof
  simp [wasmSemTheory.state_component_equality]
QED

(* Leaving a Dec's scope: the variable it hid, if any, is as it was. *)
Theorem locs_leave:
  locs c n s t ∧ n < LENGTH t.locals ∧
  locs (c with vars := c.vars |+ (v, n)) (n + 1) s1 t1 ∧
  frame (c with vars := c.vars |+ (v, n)) (n + 1) (t with locals := LUPDATE (I64 w) n t.locals) t1 ⇒
  locs c n (s1 with locals := res_var s1.locals (v, FLOOKUP s.locals v)) t1 ∧ frame c n t t1
Proof
  strip_tac
  \\ ‘∀j. j < n ∧ (∀u. u ≠ v ⇒ FLOOKUP c.vars u ≠ SOME j) ⇒ EL j t1.locals = EL j t.locals’
    by (rw [] \\ fs [frame_def, EL_LUPDATE, FLOOKUP_UPDATE]
        \\ first_x_assum (qspec_then ‘j’ mp_tac) \\ impl_tac >- (rw [] \\ simp []) \\ simp [])
  \\ ‘LENGTH t1.locals = LENGTH t.locals’ by fs [frame_def]
  \\ reverse conj_tac >- (rw [frame_def] \\ first_x_assum irule \\ simp [])
  \\ ‘∀u i x. u ≠ v ∧ FLOOKUP c.vars u = SOME i ∧ FLOOKUP s1.locals u = SOME (ValWord x) ⇒ EL i t1.locals = I64 x’
    by (rw [] \\ fs [locs_def, locals_rel_def, FLOOKUP_UPDATE] \\ first_x_assum (qspecl_then [‘u’, ‘i’, ‘x’] mp_tac) \\ simp [])
  \\ ‘∀i x. FLOOKUP c.vars v = SOME i ∧ FLOOKUP s.locals v = SOME (ValWord x) ⇒ EL i t1.locals = I64 x’
    by (rw [] \\ fs [locs_def, locals_rel_def] \\ res_tac \\ ‘i < n’ by res_tac
        \\ last_x_assum (qspec_then ‘i’ mp_tac) \\ impl_tac >- (rw [] \\ metis_tac []) \\ simp [])
  \\ ‘∀u x. FLOOKUP s1.locals u = SOME x ⇒ ∃w. x = ValWord w’ by metis_tac [locs_def]
  \\ ‘∀x. FLOOKUP s.locals v = SOME x ⇒ ∃w. x = ValWord w’ by metis_tac [locs_def]
  \\ qpat_x_assum ‘locs c n s t’ (strip_assume_tac o REWRITE_RULE [locs_def, locals_rel_def])
  \\ qpat_x_assum ‘locs _ _ _ _’ kall_tac \\ qpat_x_assum ‘frame _ _ _ _’ kall_tac
  \\ simp [locs_def, locals_rel_def, FLOOKUP_res_var] \\ rpt conj_tac \\ rpt gen_tac
  >- (strip_tac \\ res_tac \\ fs [])
  >- (strip_tac \\ ‘i < n’ by res_tac \\ Cases_on ‘v' = v’ \\ fs [] \\ res_tac \\ fs [])
  >- (rw [] \\ res_tac \\ fs [])
  >- (strip_tac \\ res_tac \\ fs [])
  \\ fs []
QED

Theorem frame_stack[simp]:
  (frame c n (t with stack := st) t1 ⇔ frame c n t t1) ∧ (frame c n t (t1 with stack := st) ⇔ frame c n t t1) ∧
  (frame c n (t with clock := k) t1 ⇔ frame c n t t1) ∧ (frame c n t (t1 with clock := k) ⇔ frame c n t t1) ∧
  (frame c n t (t1 with memory := m) ⇔ frame c n t t1) ∧ (frame c n t (t1 with ffi := f) ⇔ frame c n t t1)
Proof
  rw [frame_def]
QED

(* A statement does what Pancake's does. WebAssembly's clock keeps k ticks over Pancake's: its loop takes its tick after the body, where
   Pancake's takes it before, so the body runs with one over. *)
Definition stmt_ok_def:
  stmt_ok p (s : (64, 'ffi) panSem$state) ⇔
    ∀res s1 c l n is n' (t : 'ffi wasmSem$state) k.
      evaluate (p, s) = (res, s1) ∧ res ≠ SOME Error ∧ res ≠ SOME TimeOut ∧
      compile_prog c l n p = SOME (is, n') ∧ glob c s t ∧ locs c n s t ∧ n' ≤ LENGTH t.locals ∧ s.clock + k ≤ t.clock ⇒
      ∃r t1. exec_list is t = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧ ends c l n s1 t res r t1
End

(* The bounds are written as negations so that irule_at leaves them to simp. *)
Theorem stmt_ok_use:
  stmt_ok p s ∧ evaluate (p, s) = (res, s1) ∧ res ≠ SOME Error ∧ res ≠ SOME TimeOut ∧
  compile_prog c l n p = SOME (is, n') ∧ glob c s t ∧ locs c n s t ∧ ¬(LENGTH t.locals < n') ∧ ¬(t.clock < s.clock + k) ⇒
  ∃r t1. exec_list is t = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧ ends c l n s1 t res r t1
Proof
  rw [stmt_ok_def, NOT_LESS] \\ first_x_assum irule \\ rpt (first_assum (irule_at Any)) \\ simp []
QED

Theorem locs_mono:
  locs c n s t ∧ n ≤ n1 ⇒ locs c n1 s t
Proof
  rw [locs_def] \\ res_tac \\ simp []
QED

(* What follows a statement that ended normally started from a higher counter: seen from before both, it ends the same way. *)
Theorem ends_after:
  ends c l n1 s2 t1 res r t2 ∧ n ≤ n1 ∧ locs c n s0 t0 ∧ t1.stack = t.stack ∧ frame c n t t1 ⇒
  ends c l n s2 t res r t2
Proof
  strip_tac
  \\ ‘∀u. locs c n1 s2 u ⇒ locs c n s2 u’ by (rw [locs_def] \\ fs [locs_def] \\ res_tac \\ fs [])
  \\ ‘∀u. frame c n1 t1 u ⇒ frame c n t u’ by (rw [] \\ fs [frame_def])
  \\ Cases_on ‘res’ \\ fs [ends_def] \\ Cases_on ‘x’ \\ fs [ends_def] \\ metis_tac []
QED

Theorem exec_set:
  i < LENGTH t.locals ∧ i < dimword (:32) ⇒
  exec (Variable (LocalSet (n2w i))) (t with stack := x :: st) = (RNormal, t with <| stack := st; locals := LUPDATE x i t.locals |>)
Proof
  rw [exec_def, pop_def, set_local_def]
QED

Theorem ok_skip:
  stmt_ok Skip s ∧ stmt_ok (Annot a b) s ∧ stmt_ok Tick s
Proof
  rw [stmt_ok_def, compile_prog_def, evaluate_def] \\ gvs [ends_def, dec_clock_def, AllCaseEqs()]
QED

Theorem ok_assign:
  stmt_ok (Assign vk v e) s
Proof
  Cases_on ‘vk’ \\ rw [stmt_ok_def, compile_prog_def, evaluate_def] \\ gvs [AllCaseEqs(), set_kvar_def, set_var_def]
  \\ drule_all exp_ok \\ strip_tac \\ gvs []
  \\ first_x_assum (qspec_then ‘t.stack’ mp_tac) \\ simp [] \\ strip_tac
  \\ drule_all locs_set_old \\ disch_then (qspec_then ‘w’ strip_assume_tac)
  \\ simp [exec_list_append, exec_list_single, exec_set, ends_def]
QED

Theorem ok_return:
  stmt_ok (Return e) s
Proof
  rw [stmt_ok_def, compile_prog_def, evaluate_def] \\ gvs [AllCaseEqs(), empty_locals_def]
  \\ drule_all exp_ok \\ strip_tac \\ gvs []
  \\ first_x_assum (qspec_then ‘t.stack’ mp_tac) \\ simp [] \\ strip_tac
  \\ simp [exec_list_append, exec_list_single, exec_def, ends_def]
QED

Theorem ok_break:
  stmt_ok Break s ∧ stmt_ok Continue s
Proof
  rw [stmt_ok_def, evaluate_def] \\ Cases_on ‘l’ \\ TRY (Cases_on ‘x’) \\ gvs [compile_prog_def]
  \\ simp [exec_list_single, exec_def, ends_def]
QED

Theorem ok_seq:
  stmt_ok p1 s ∧ (∀s1. evaluate (p1, s) = (NONE, s1) ⇒ stmt_ok p2 s1) ⇒ stmt_ok (Seq p1 p2) s
Proof
  strip_tac \\ simp [stmt_ok_def, compile_prog_def, evaluate_def] \\ rpt gen_tac \\ strip_tac
  \\ pairarg_tac \\ fs [] \\ gvs [AllCaseEqs()] \\ imp_res_tac compile_prog_mono
  >- (rename1 ‘evaluate (p1, s) = (NONE, s2)’
      \\ ‘∃r t1. exec_list is1 t = (r, t1) ∧ s2.clock + k ≤ t1.clock ∧ ends c l n s2 t NONE r t1’
        by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp [])
      \\ fs [ends_def]
      \\ ‘∃r' t2. exec_list is2 t1 = (r', t2) ∧ s1.clock + k ≤ t2.clock ∧ ends c l n1 s1 t1 res r' t2’
        by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp []
            \\ conj_tac >- fs [frame_def] \\ metis_tac [locs_mono])
      \\ simp [exec_list_append] \\ metis_tac [ends_after])
  \\ ‘∃r t1. exec_list is1 t = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧ ends c l n s1 t res r t1’
    by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp [])
  \\ ‘r ≠ RNormal’ by (Cases_on ‘res’ \\ fs [] \\ Cases_on ‘x’ \\ fs [ends_def])
  \\ qexistsl_tac [‘r’, ‘t1’] \\ simp [exec_list_append] \\ Cases_on ‘r’ \\ fs []
QED

Theorem ends_lower:
  ends c l n1 s2 t res r t2 ∧ n ≤ n1 ∧ locs c n s t ⇒ ends c l n s2 t res r t2
Proof
  metis_tac [ends_after, frame_refl]
QED

(* Out of a Dec's scope. *)
Theorem ends_leave:
  ends (c with vars := c.vars |+ (v, n)) l (n + 1) s1 (t with locals := LUPDATE (I64 w) n t.locals) res r t1 ∧
  locs c n s t ∧ n < LENGTH t.locals ⇒
  ends c l n (s1 with locals := res_var s1.locals (v, FLOOKUP s.locals v)) t res r t1
Proof
  strip_tac \\ Cases_on ‘res’ \\ TRY (Cases_on ‘x’) \\ fs [ends_def] \\ metis_tac [locs_leave]
QED

Theorem ok_dec:
  (∀x. eval s e = SOME x ∧ sh = shape_of x ⇒ stmt_ok p (s with locals := s.locals |+ (v, x))) ⇒ stmt_ok (Dec v sh e p) s
Proof
  strip_tac \\ simp [stmt_ok_def, evaluate_def] \\ rpt gen_tac \\ strip_tac
  \\ drule compile_Dec \\ strip_tac \\ gvs [AllCaseEqs()] \\ pairarg_tac \\ gvs []
  \\ drule_all exp_ok \\ strip_tac \\ gvs [shape_of_def] \\ imp_res_tac compile_prog_mono
  \\ first_x_assum (qspec_then ‘t.stack’ mp_tac) \\ simp [] \\ strip_tac
  \\ ‘n < LENGTH t.locals ∧ LENGTH t.locals < dimword (:32)’ by fs [locs_def]
  \\ ‘∃r t1. exec_list is2 (t with locals := LUPDATE (I64 w) n t.locals) = (r, t1) ∧ st.clock + k ≤ t1.clock ∧
              ends (c with vars := c.vars |+ (v, n)) l (n + 1) st (t with locals := LUPDATE (I64 w) n t.locals) res r t1’
    by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp [locs_set_new])
  \\ qexistsl_tac [‘r’, ‘t1’] \\ simp [exec_list_append, exec_list_cons, exec_set]
  \\ ‘n < dimword (:32)’ by fs [] \\ simp [exec_set]
  \\ irule ends_leave \\ simp [] \\ qexists_tac ‘w’ \\ simp []
QED

Theorem exec_if:
  exec_list [Numeric (N_eqz W64); If BlkNil a b] (t with stack := I64 w :: st) =
  exec_list [Block BlkNil (if w ≠ 0w then b else a)] (t with stack := st)
Proof
  simp [exec_list_cons] \\ simp [Once exec_def, num_stk_op_def] \\ simp [Once exec_def, pop_def]
  \\ Cases_on ‘w = 0w’ \\ simp [nonzero_def]
QED

(* A block leaves a branch one level nearer its target, and gives back the stack below it. *)
Theorem block_ends:
  exec_list body (t with stack := []) = (r, t1) ∧ ends c (deeper l) n s1 (t with stack := []) res r t1 ⇒
  ∃r' t2. exec_list [Block BlkNil body] t = (r', t2) ∧ t2.clock = t1.clock ∧ ends c l n s1 t res r' t2
Proof
  strip_tac \\ simp [exec_list_single] \\ simp [Once exec_def]
  \\ Cases_on ‘res’ \\ TRY (Cases_on ‘x’) \\ fs [ends_def] \\ Cases_on ‘l’ \\ TRY (Cases_on ‘x’) \\ fs [deeper_def]
  \\ gvs [GSYM ADD1]
QED

Theorem ok_if:
  (∀w. eval s e = SOME (ValWord w) ⇒ stmt_ok (if w ≠ 0w then p1 else p2) s) ⇒ stmt_ok (If e p1 p2) s
Proof
  strip_tac \\ simp [stmt_ok_def, compile_prog_def, evaluate_def] \\ rpt gen_tac \\ strip_tac
  \\ gvs [AllCaseEqs()] \\ imp_res_tac compile_prog_mono
  \\ drule_all exp_ok \\ strip_tac \\ gvs []
  \\ first_x_assum (qspec_then ‘t.stack’ mp_tac) \\ simp [] \\ strip_tac
  \\ simp [exec_list_append, exec_if]
  \\ ‘∃r t1. exec_list (if w ≠ 0w then is1 else is2) (t with stack := []) = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧
              ends c (deeper l) n s1 (t with stack := []) res r t1’
    by (Cases_on ‘w = 0w’ \\ fs []
        >- (‘∃r t1. exec_list is2 (t with stack := []) = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧
                    ends c (deeper l) n1 s1 (t with stack := []) res r t1’
              by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp [] \\ metis_tac [locs_mono])
            \\ simp [] \\ drule ends_lower \\ disch_then (qspecl_then [‘s’, ‘n’] mp_tac) \\ simp [])
        \\ ‘∃r t1. exec_list is1 (t with stack := []) = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧
                   ends c (deeper l) n s1 (t with stack := []) res r t1’
             by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp [])
        \\ fs [])
  \\ drule_all block_ends \\ strip_tac \\ fs []
QED

(* A while: a block around a loop, whose body ends by branching to the loop again or out of the block. *)
Theorem while_again:
  exec_list body (t with stack := []) = (RBreak 0, t1) ∧ t1.clock ≠ 0 ⇒
  exec_list [Block BlkNil [Loop BlkNil body]] t =
  exec_list [Block BlkNil [Loop BlkNil body]] (t1 with <| clock := t1.clock - 1; stack := t.stack |>)
Proof
  strip_tac \\ simp [exec_list_single]
  \\ CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_def])) \\ CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [exec_def]))
  \\ simp [exec_list_single]
  \\ CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_def])) \\ simp []
QED

Theorem while_out:
  exec_list body (t with stack := []) = (r, t1) ∧ (r = RBreak 1 ∨ r = RReturn ∨ (∃f. r = RFinal f)) ⇒
  exec_list [Block BlkNil [Loop BlkNil body]] t =
  if r = RBreak 1 then (RNormal, t1 with stack := t.stack) else (r, t1)
Proof
  strip_tac \\ gvs [exec_list_single] \\ simp [Once exec_def, exec_list_single] \\ simp [Once exec_def]
QED

Theorem while_body:
  exec_list is (t with stack := []) = (RNormal, t with stack := [I64 w]) ⇒
  exec_list (is ++ [Numeric (N_eqz W64); BrIf 1w] ++ body ++ [Br 0w]) (t with stack := []) =
  if w = 0w then (RBreak 1, t with stack := [])
  else case exec_list body (t with stack := []) of (RNormal, t1) => (RBreak 0, t1) | r => r
Proof
  strip_tac \\ simp [exec_list_append, exec_list_cons] \\ simp [exec_def, num_stk_op_def, pop_def]
  \\ Cases_on ‘w = 0w’ \\ simp [nonzero_def]
  \\ Cases_on ‘exec_list body (t with stack := [])’ \\ Cases_on ‘q’ \\ simp [exec_def]
QED

Theorem ok_while:
  (∀w. eval s e = SOME (ValWord w) ∧ w ≠ 0w ∧ s.clock ≠ 0 ⇒ stmt_ok p (dec_clock s)) ∧
  (∀w res s1. eval s e = SOME (ValWord w) ∧ w ≠ 0w ∧ s.clock ≠ 0 ∧ evaluate (p, dec_clock s) = (res, s1) ∧
              (res = NONE ∨ res = SOME Continue) ⇒ stmt_ok (While e p) s1) ⇒
  stmt_ok (While e p) s
Proof
  strip_tac \\ simp [stmt_ok_def] \\ rpt gen_tac \\ strip_tac
  \\ qpat_assum ‘compile_prog _ _ _ _ = _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [compile_prog_def, AllCaseEqs()])
  \\ reverse (qpat_x_assum ‘evaluate _ = _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [Once evaluate_def, AllCaseEqs()]))
  \\ gvs [] \\ imp_res_tac compile_prog_mono
  \\ drule_all exp_ok \\ strip_tac \\ gvs []
  >- (first_x_assum (qspec_then ‘[]’ assume_tac) \\ drule while_body
      \\ disch_then (qspec_then ‘body’ assume_tac) \\ gvs []
      \\ drule while_out \\ simp [] \\ simp [ends_def])
  \\ pairarg_tac \\ fs [] \\ rename1 ‘evaluate (p, dec_clock s) = (res2, s2)’
  \\ ‘res2 ≠ SOME Error ∧ res2 ≠ SOME TimeOut’ by (rpt strip_tac \\ gvs [])
  \\ ‘∃r t1. exec_list body (t with stack := []) = (r, t1) ∧ s2.clock + (k + 1) ≤ t1.clock ∧
              ends c (SOME (1, 0)) n s2 (t with stack := []) res2 r t1’
    by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp [dec_clock_def])
  \\ first_x_assum (qspec_then ‘[]’ assume_tac) \\ drule while_body
  \\ disch_then (qspec_then ‘body’ assume_tac) \\ gvs []
  \\ Cases_on ‘res2 = NONE ∨ res2 = SOME Continue’
  >- (qabbrev_tac ‘t2 = t1 with <| clock := t1.clock - 1; stack := t.stack |>’
      \\ ‘evaluate (While e p, s2) = (res, s1)’ by gvs []
      \\ ‘stmt_ok (While e p) s2’ by metis_tac []
      \\ ‘glob c s2 t2 ∧ locs c n s2 t2 ∧ frame c n t t2 ∧ LENGTH t2.locals = LENGTH t.locals ∧ t2.stack = t.stack’
        by (gvs [ends_def, Abbr ‘t2’] \\ fs [frame_def])
      \\ ‘∃r' t3. exec_list [Block BlkNil [Loop BlkNil (is' ++ [Numeric (N_eqz W64); BrIf 1w] ++ body ++ [Br 0w])]] t2 = (r', t3) ∧
                   s1.clock + k ≤ t3.clock ∧ ends c l n s1 t2 res r' t3’
        by (irule stmt_ok_use \\ rpt (first_assum (irule_at Any)) \\ simp [Abbr ‘t2’])
      \\ ‘exec_list (is' ++ [Numeric (N_eqz W64); BrIf 1w] ++ body ++ [Br 0w]) (t with stack := []) = (RBreak 0, t1)’
        by gvs [ends_def]
      \\ drule while_again \\ impl_tac >- simp [] \\ strip_tac \\ gvs []
      \\ metis_tac [ends_after, LESS_EQ_REFL])
  \\ Cases_on ‘res2’ \\ fs [] \\ Cases_on ‘x’ \\ fs [ends_def] \\ gvs []
  \\ drule while_out \\ simp [ends_def]
QED

(* Stores. *)
Theorem exec_store64:
  off base a + 8 ≤ LENGTH t.memory ∧ LENGTH t.memory < dimword (:32) ⇒
  exec (MemWrite (Store Int W64 0w 0w)) (t with stack := I64 w :: I32 (w2w (a - base)) :: st) =
  (RNormal, t with <| stack := st;
                      memory := TAKE (off base a) t.memory ++ word_to_bytes w F ++ DROP (off base a + 8) t.memory |>)
Proof
  strip_tac \\ ‘off base a < dimword (:32)’ by fs [] \\ drule off_w32 \\ strip_tac
  \\ simp [exec_def, pop_def, pop_i32_def, dest_i32_def]
  \\ qmatch_goalsub_abbrev_tac ‘do_st _ x _ _’
  \\ ‘w2n x = off base a’ by (unabbrev_all_tac \\ fs [])
  \\ ‘do_st (I64 w) x (Store Int W64 0w 0w) t.memory =
       SOME (TAKE (off base a) t.memory ++ word_to_bytes w F ++ DROP (off base a + 8) t.memory)’
    by simp [do_st_thm, Once store_op_rel_cases, store_def]
  \\ simp []
QED

Theorem exec_store8:
  off base a < LENGTH t.memory ∧ LENGTH t.memory < dimword (:32) ⇒
  exec (MemWrite (StoreNarrow I8x16 W64 0w 0w)) (t with stack := I64 w :: I32 (w2w (a - base)) :: st) =
  (RNormal, t with <| stack := st; memory := LUPDATE (w2w w) (off base a) t.memory |>)
Proof
  strip_tac \\ ‘off base a < dimword (:32)’ by fs [] \\ drule off_w32 \\ strip_tac
  \\ simp [exec_def, pop_def, pop_i32_def, dest_i32_def]
  \\ qmatch_goalsub_abbrev_tac ‘do_st _ x _ _’
  \\ ‘w2n x = off base a’ by (unabbrev_all_tac \\ fs [])
  \\ ‘word_to_bytes (w2w w : word8) F = [w2w w]’
    by (‘dimindex (:8) DIV 8 = SUC 0’ by simp [] \\ asm_rewrite_tac [word_to_bytes_def, word_to_bytes_aux_def]
        \\ simp [get_byte_def, byte_index_def])
  \\ ‘do_st (I64 w) x (StoreNarrow I8x16 W64 0w 0w) t.memory = SOME (LUPDATE (w2w w) (off base a) t.memory)’
    by (simp [do_st_thm, Once store_op_rel_cases, store_def] \\ irule LIST_EQ
        \\ rw [EL_APPEND_EQN, EL_LUPDATE, EL_TAKE, EL_DROP] \\ gvs [NOT_LESS] \\ ‘x' - off base a = 0’ by simp [] \\ simp [])
  \\ simp []
QED

(* An address, its offset, a value, and the store. *)
Theorem exec_store_at:
  exec_list is1 t = (RNormal, t with stack := I64 a :: t.stack) ∧
  (∀st. exec_list is2 (t with stack := st) = (RNormal, t with stack := I64 w :: st)) ∧
  exec ins (t with stack := I64 w :: I32 (w2w (a - base)) :: t.stack) = (RNormal, t1) ⇒
  exec_list (is1 ++ to_addr base ++ is2 ++ [ins]) t = (RNormal, t1)
Proof
  strip_tac \\ asm_rewrite_tac [exec_list_append]
  \\ simp_tac (srw_ss()) [] \\ rewrite_tac [exec_to_addr] \\ simp_tac (srw_ss()) []
  \\ qpat_x_assum ‘exec ins _ = _’ mp_tac \\ asm_simp_tac (srw_ss()) [exec_list_single]
QED

Theorem glob_mem:
  glob c s t ∧ bytes_rel c.base s.memaddrs m bs ∧ LENGTH bs = LENGTH t.memory ⇒
  glob c (s with memory := m) (t with memory := bs)
Proof
  rw [glob_def]
QED

Theorem ok_store:
  stmt_ok (Store dst src) s
Proof
  simp [stmt_ok_def, compile_prog_def, evaluate_def] \\ rpt gen_tac \\ strip_tac \\ gvs [AllCaseEqs()]
  \\ rename1 ‘eval s dst = SOME (Val (Word a))’ \\ rename1 ‘eval s src = SOME x’
  \\ ‘∃w. ValWord a = ValWord w ∧ ∀st. exec_list is1 (t with stack := st) = (RNormal, t with stack := I64 w :: st)’
    by (irule exp_ok \\ rpt (first_assum (irule_at Any)))
  \\ ‘∃w. x = ValWord w ∧ ∀st. exec_list is2 (t with stack := st) = (RNormal, t with stack := I64 w :: st)’
    by (irule exp_ok \\ rpt (first_assum (irule_at Any)))
  \\ gvs [flatten_def, mem_stores_def, mem_store_def, AllCaseEqs()] \\ rename1 ‘eval s src = SOME (ValWord w)’
  \\ qpat_x_assum ‘∀st. exec_list is1 _ = _’ (qspec_then ‘t.stack’ mp_tac) \\ simp [] \\ strip_tac
  \\ ‘bytes_rel c.base s.memaddrs s.memory t.memory ∧ aligned 3 c.base ∧ (∀a. a ∈ s.memaddrs ⇒ aligned 3 a) ∧
       LENGTH t.memory < dimword (:32)’ by fs [glob_def]
  \\ drule_all bytes_rel_store \\ disch_then (qspec_then ‘w’ strip_assume_tac)
  \\ drule_all exec_store64 \\ disch_then (qspecl_then [‘w’, ‘t.stack’] strip_assume_tac)
  \\ drule_all exec_store_at \\ strip_tac \\ asm_rewrite_tac [] \\ simp [ends_def] \\ irule glob_mem \\ fs []
QED

Theorem ok_store_byte:
  stmt_ok (StoreByte dst src) s
Proof
  simp [stmt_ok_def, compile_prog_def, evaluate_def] \\ rpt gen_tac \\ strip_tac \\ gvs [AllCaseEqs()]
  \\ rename1 ‘eval s dst = SOME (Val (Word a))’ \\ rename1 ‘eval s src = SOME (Val (Word w))’
  \\ ‘∃w. ValWord a = ValWord w ∧ ∀st. exec_list is1 (t with stack := st) = (RNormal, t with stack := I64 w :: st)’
    by (irule exp_ok \\ rpt (first_assum (irule_at Any)))
  \\ ‘∃u. ValWord w = ValWord u ∧ ∀st. exec_list is2 (t with stack := st) = (RNormal, t with stack := I64 u :: st)’
    by (irule exp_ok \\ rpt (first_assum (irule_at Any)))
  \\ gvs [] \\ rename1 ‘eval s src = SOME (ValWord w)’
  \\ qpat_x_assum ‘∀st. exec_list is1 _ = _’ (qspec_then ‘t.stack’ mp_tac) \\ simp [] \\ strip_tac
  \\ ‘bytes_rel c.base s.memaddrs s.memory t.memory ∧ LENGTH t.memory < dimword (:32) ∧
       mem_store_byte s.memory s.memaddrs F a (w2w w) = SOME m’ by (fs [glob_def] \\ metis_tac [])
  \\ drule_all bytes_rel_store_byte \\ strip_tac
  \\ drule_all exec_store8 \\ disch_then (qspecl_then [‘w’, ‘t.stack’] strip_assume_tac)
  \\ drule_all exec_store_at \\ strip_tac \\ asm_rewrite_tac [] \\ simp [ends_def] \\ irule glob_mem \\ fs []
QED

(* Calls. A function starts with its arguments in its first locals. *)
Theorem flookup_params:
  ALL_DISTINCT ps ∧ LENGTH xs = LENGTH ps ⇒
  (FLOOKUP (FEMPTY |++ ZIP (ps, xs)) v = SOME x ⇔ ∃i. i < LENGTH ps ∧ EL i ps = v ∧ EL i xs = x)
Proof
  strip_tac
  \\ ‘ALL_DISTINCT (MAP FST (ZIP (ps, xs)))’ by simp [MAP_ZIP]
  \\ ‘ALOOKUP (REVERSE (ZIP (ps, xs))) v = ALOOKUP (ZIP (ps, xs)) v’ by (irule alookup_distinct_reverse \\ simp [])
  \\ ‘FLOOKUP (FEMPTY |++ ZIP (ps, xs)) v = ALOOKUP (ZIP (ps, xs)) v’
    by (simp [flookup_fupdate_list, FLOOKUP_EMPTY] \\ CASE_TAC \\ simp [])
  \\ ‘(ALOOKUP (ZIP (ps, xs)) v = SOME x) ⇔ MEM (v, x) (ZIP (ps, xs))’ by metis_tac [MEM_ALOOKUP]
  \\ asm_rewrite_tac [] \\ simp [MEM_ZIP] \\ metis_tac []
QED

Theorem locs_call:
  ALL_DISTINCT ps ∧ LENGTH ws = LENGTH ps ∧ t.locals = MAP I64 ws ++ ls ∧ LENGTH t.locals < dimword (:32) ⇒
  locs (c with vars := FEMPTY |++ ZIP (ps, GENLIST I (LENGTH ps))) (LENGTH ps)
    (s with locals := FEMPTY |++ ZIP (ps, MAP ValWord ws)) t
Proof
  strip_tac \\ simp [locs_def, locals_rel_def, flookup_params]
  \\ rw [] \\ gvs [EL_MAP, EL_APPEND_EQN, ALL_DISTINCT_EL_IMP]
QED

Theorem pop_n_args:
  LENGTH ws = n ⇒ pop_n n (t with stack := REVERSE (MAP I64 ws) ++ st) = SOME (MAP I64 ws, t with stack := st)
Proof
  rw [pop_n_def] \\ simp [TAKE_APPEND, DROP_APPEND, TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]
QED

Theorem exec_call:
  glob c s t ∧ FLOOKUP c.funcs f = SOME fi ∧ lookup_code s.code f (MAP ValWord ws) = SOME (prog, pl, sh) ∧
  s.clock ≠ 0 ∧ s.clock + k ≤ t.clock ∧ stmt_ok prog (dec_clock s with locals := pl) ∧
  evaluate (prog, dec_clock s with locals := pl) = (res, s1) ∧
  (res = SOME (Return v) ∨ res = SOME (FinalFFI fe) ∨ res = SOME (Exception eid ex)) ⇒
  ∃r t1. exec (Call (n2w fi)) (t with stack := REVERSE (MAP I64 ws) ++ st) = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧
         glob c s1 t1 ∧ res ≠ SOME (Exception eid ex) ∧
         (res = SOME (Return v) ⇒ ∃w. v = ValWord w ∧ sh = One ∧ r = RNormal ∧ t1.stack = I64 w :: st ∧ t1.locals = t.locals) ∧
         (res = SOME (FinalFFI fe) ⇒ r = RFinal fe)
Proof
  strip_tac
  \\ ‘LENGTH t.imports ≤ fi ∧ fi < dimword (:32) ∧
       ∃ps body fn1.
         FLOOKUP s.code f = SOME (MAP (λp. (p, One)) ps, body, One) ∧ compile_func c ps body = SOME fn1 ∧
         oEL (fi - LENGTH t.imports) t.funcs = SOME fn1 ∧ LENGTH ps + LENGTH fn1.locals < dimword (:32) ∧
         oEL (LENGTH ps) t.types = SOME (REPLICATE (LENGTH ps) (Tnum Int W64), [Tnum Int W64])’
    by (qpat_x_assum ‘glob _ _ _’ (strip_assume_tac o REWRITE_RULE [glob_def, code_rel_def])
        \\ first_x_assum drule \\ strip_tac \\ asm_rewrite_tac [] \\ metis_tac [])
  \\ ‘MAP FST (MAP (λp. (p, One)) ps) = ps’ by simp [MAP_MAP_o, combinTheory.o_DEF]
  \\ ‘prog = body ∧ sh = One ∧ ALL_DISTINCT ps ∧ LENGTH ws = LENGTH ps ∧ pl = FEMPTY |++ ZIP (ps, MAP ValWord ws)’
    by (qpat_x_assum ‘lookup_code _ _ _ = _’ mp_tac \\ simp [lookup_code_def] \\ strip_tac \\ gvs []
        \\ imp_res_tac LIST_REL_LENGTH \\ fs [])
  \\ ‘∃is n. compile_prog (c with vars := FEMPTY |++ ZIP (ps, GENLIST I (LENGTH ps))) NONE (LENGTH ps) body = SOME (is, n) ∧
              fn1.ftype = n2w (LENGTH ps) ∧ fn1.locals = REPLICATE (n - LENGTH ps) (Tnum Int W64) ∧
              fn1.body = is ++ [Unreachable]’
    by (qpat_x_assum ‘compile_func _ _ _ = _’ mp_tac \\ simp [compile_func_def, AllCaseEqs()] \\ strip_tac \\ gvs [])
  \\ ‘res ≠ SOME Error ∧ res ≠ SOME TimeOut’ by (rpt strip_tac \\ fs [])
  \\ qpat_x_assum ‘prog = body’ SUBST_ALL_TAC \\ qpat_x_assum ‘sh = One’ SUBST_ALL_TAC
  \\ qpat_x_assum ‘pl = _’ SUBST_ALL_TAC \\ imp_res_tac compile_prog_mono
  \\ qabbrev_tac ‘tc = ((t with clock := t.clock - 1) with stack := []) with locals := MAP I64 ws ++ MAP init_val_of fn1.locals’
  \\ ‘tc.locals = MAP I64 ws ++ MAP init_val_of fn1.locals ∧ tc.clock = t.clock - 1 ∧ tc.stack = []’ by simp [Abbr ‘tc’]
  \\ ‘LENGTH tc.locals = n’ by simp []
  \\ ‘glob (c with vars := FEMPTY |++ ZIP (ps, GENLIST I (LENGTH ps)))
            (dec_clock s with locals := FEMPTY |++ ZIP (ps, MAP ValWord ws)) tc’
    by (qunabbrev_tac ‘tc’ \\ asm_rewrite_tac [glob_vars, glob_stack, dec_clock_def])
  \\ ‘locs (c with vars := FEMPTY |++ ZIP (ps, GENLIST I (LENGTH ps))) (LENGTH ps)
            (dec_clock s with locals := FEMPTY |++ ZIP (ps, MAP ValWord ws)) tc’
    by (irule locs_call \\ fs [])
  \\ ‘∃r t1. exec_list is tc = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧
              ends (c with vars := FEMPTY |++ ZIP (ps, GENLIST I (LENGTH ps))) NONE (LENGTH ps) s1 tc res r t1’
    by (‘¬(LENGTH tc.locals < n) ∧
         ¬(tc.clock < (dec_clock s with locals := FEMPTY |++ ZIP (ps, MAP ValWord ws)).clock + k)’ by fs [dec_clock_def]
        \\ drule_all stmt_ok_use \\ disch_then ACCEPT_TAC)
  \\ ‘w2n (n2w fi : word32) = fi ∧ w2n (n2w (LENGTH ps) : word32) = LENGTH ps’ by fs []
  \\ ‘pop_n (LENGTH ps) (t with stack := REVERSE (MAP I64 ws) ++ st) = SOME (MAP I64 ws, t with stack := st)’
    by (irule pop_n_args \\ asm_rewrite_tac [])
  \\ ‘exec_list fn1.body tc = (r, t1)’
    by (asm_simp_tac std_ss [exec_list_append] \\ Cases_on ‘r’ \\ simp [] \\ gvs [ends_def])
  \\ simp [Once exec_def] \\ fs []
  \\ gvs [ends_def]
QED

(* The three ways a call is used, and the function it runs. *)
Definition call_ok_def:
  call_ok f args s ⇔
    ∀vs prog pl sh. OPT_MMAP (eval s) args = SOME vs ∧ lookup_code s.code f vs = SOME (prog, pl, sh) ∧ s.clock ≠ 0 ⇒
                    stmt_ok prog (dec_clock s with locals := pl)
End

(* Arguments, then the call. *)
Theorem exec_args_call:
  call_ok f args s ∧ glob c s t ∧ locs c n s t ∧ FLOOKUP c.funcs f = SOME fi ∧ compile_exps c args = SOME iss ∧
  OPT_MMAP (eval s) args = SOME vs ∧ lookup_code s.code f vs = SOME (prog, pl, sh) ∧ s.clock ≠ 0 ∧ s.clock + k ≤ t.clock ∧
  evaluate (prog, dec_clock s with locals := pl) = (res, s1) ∧
  (res = SOME (Return v) ∨ res = SOME (FinalFFI fe) ∨ res = SOME (Exception eid ex)) ⇒
  ∃r t1. exec_list (FLAT iss ++ [Call (n2w fi)]) t = (r, t1) ∧ s1.clock + k ≤ t1.clock ∧
         glob c s1 t1 ∧ res ≠ SOME (Exception eid ex) ∧
         (res = SOME (Return v) ⇒ ∃w. v = ValWord w ∧ sh = One ∧ r = RNormal ∧ t1.stack = I64 w :: t.stack ∧ t1.locals = t.locals) ∧
         (res = SOME (FinalFFI fe) ⇒ r = RFinal fe)
Proof
  strip_tac
  \\ (‘∃ws. vs = MAP ValWord ws ∧ LENGTH iss = LENGTH ws ∧
           ∀st. exec_list (FLAT iss) (t with stack := st) = (RNormal, t with stack := REVERSE (MAP I64 ws) ++ st)’
        by (irule exps_ok \\ rpt (first_assum (irule_at Any)))
      \\ qpat_x_assum ‘vs = _’ SUBST_ALL_TAC
      \\ ‘stmt_ok prog (dec_clock s with locals := pl)’ by metis_tac [call_ok_def]
      \\ mp_tac (Q.INST [‘st’ |-> ‘t.stack’] exec_call) \\ impl_tac >- asm_rewrite_tac []
      \\ strip_tac \\ qexistsl_tac [‘r’, ‘t1’]
      \\ first_x_assum (qspec_then ‘t.stack’ (assume_tac o REWRITE_RULE [state_stack_id]))
      \\ asm_rewrite_tac [exec_list_append, exec_list_single] \\ simp_tac (srw_ss()) [] \\ fs [])
QED

Theorem compile_call:
  compile_prog c l n (Call ct f args) = SOME (is, n') ⇒
  ∃fi iss. FLOOKUP c.funcs f = SOME fi ∧ compile_exps c args = SOME iss ∧ n' = n ∧
    ((ct = NONE ∧ is = FLAT iss ++ [Call (n2w fi)] ++ [Return]) ∨
     (ct = SOME (NONE, NONE) ∧ is = FLAT iss ++ [Call (n2w fi)] ++ [Parametric Drop]) ∨
     ∃rt i. ct = SOME (SOME (Local, rt), NONE) ∧ FLOOKUP c.vars rt = SOME i ∧
           is = FLAT iss ++ [Call (n2w fi)] ++ [Variable (LocalSet (n2w i))])
Proof
  Cases_on ‘ct’ \\ TRY (PairCases_on ‘x’ \\ Cases_on ‘x0’ \\ Cases_on ‘x1’)
  \\ TRY (rename1 ‘Call (SOME (SOME q, _))’ \\ PairCases_on ‘q’ \\ Cases_on ‘q0’)
  \\ rw [compile_prog_def, AllCaseEqs()] \\ simp []
QED

Theorem locs_same:
  locs c n s t ∧ t1.locals = t.locals ⇒ locs c n (s2 with locals := s.locals) t1 ∧ frame c n t t1
Proof
  rewrite_tac [locs_def, frame_def] \\ strip_tac \\ simp_tac (srw_ss()) [] \\ asm_rewrite_tac [] \\ rpt strip_tac \\ res_tac \\ fs []
QED

Theorem two_updates[simp]:
  (locs c n s (t with <| stack := st; locals := ls |>) ⇔ locs c n s (t with locals := ls)) ∧
  (locs c n s (t with <| locals := ls; stack := st |>) ⇔ locs c n s (t with locals := ls)) ∧
  (frame c n t0 (t with <| stack := st; locals := ls |>) ⇔ frame c n t0 (t with locals := ls)) ∧
  (frame c n t0 (t with <| locals := ls; stack := st |>) ⇔ frame c n t0 (t with locals := ls)) ∧
  (glob c s (t with <| stack := st; locals := ls |>) ⇔ glob c s t) ∧
  (glob c s (t with <| locals := ls; stack := st |>) ⇔ glob c s t)
Proof
  rpt conj_tac
  >- simp [locs_def] >- simp [locs_def] >- simp [frame_def] >- simp [frame_def]
  >- simp [glob_def, code_rel_def] \\ simp [glob_def, code_rel_def]
QED

Theorem exec_set_top:
  t.stack = x :: st ∧ i < LENGTH t.locals ∧ i < dimword (:32) ⇒
  exec (Variable (LocalSet (n2w i))) t = (RNormal, t with <| stack := st; locals := LUPDATE x i t.locals |>)
Proof
  strip_tac \\ ‘t = t with stack := x :: st’ by simp [wasmSemTheory.state_component_equality]
  \\ pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) \\ simp [exec_set]
QED

Theorem ok_call:
  call_ok f args s ⇒ stmt_ok (Call ct f args) s
Proof
  strip_tac \\ simp [stmt_ok_def] \\ rpt gen_tac \\ strip_tac
  \\ qpat_x_assum ‘evaluate _ = _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [evaluate_def, AllCaseEqs()]) \\ gvs []
  \\ drule compile_call \\ strip_tac
  \\ Cases_on ‘evaluate (prog, dec_clock s with locals := newlocals)’ \\ rename1 ‘_ = (r2, s2)’
  \\ ‘∃v fe eid ex. r2 = SOME (Return v) ∨ r2 = SOME (FinalFFI fe) ∨ r2 = SOME (Exception eid ex)’
    by (fs [] \\ Cases_on ‘r2’ \\ fs [] \\ Cases_on ‘x’ \\ fs [])
  \\ (‘∃r t1. exec_list (FLAT iss ++ [Call (n2w fi)]) t = (r, t1) ∧ s2.clock + k ≤ t1.clock ∧
         glob c s2 t1 ∧ r2 ≠ SOME (Exception eid ex) ∧
         (r2 = SOME (Return v) ⇒ ∃w. v = ValWord w ∧ return_sh = One ∧ r = RNormal ∧ t1.stack = I64 w :: t.stack ∧ t1.locals = t.locals) ∧
         (r2 = SOME (FinalFFI fe) ⇒ r = RFinal fe)’
        by (mp_tac (Q.INST [‘vs’ |-> ‘args'’, ‘pl’ |-> ‘newlocals’, ‘sh’ |-> ‘return_sh’, ‘res’ |-> ‘r2’, ‘s1’ |-> ‘s2’] exec_args_call)
            \\ impl_tac >- (simp []) \\ strip_tac \\ metis_tac [])
      \\ qpat_x_assum ‘is = _’ SUBST_ALL_TAC)
  \\ gvs [empty_locals_def, shape_of_def]
  \\ TRY (simp [Once exec_list_append, ends_def] \\ NO_TAC)
  >- (simp [Once exec_list_append, exec_list_single, ends_def] \\ simp [exec_def])
  >- (simp [Once exec_list_append, exec_list_single, ends_def] \\ simp [exec_def, pop_def] \\ metis_tac [locs_same])
  \\ Cases_on ‘is_valid_value s Local rt (ValWord w)’ \\ gvs [set_kvar_def, set_var_def]
  \\ ‘locs c n (s2 with locals := s.locals) t1 ∧ frame c n t t1’ by (drule_all locs_same \\ simp [])
  \\ ‘n ≤ LENGTH t1.locals’ by fs []
  \\ drule_all locs_set_old \\ disch_then (qspec_then ‘w’ strip_assume_tac)
  \\ drule_all exec_set_top \\ strip_tac
  \\ simp [Once exec_list_append, exec_list_single, ends_def, set_kvar_def, set_var_def]
  \\ qpat_x_assum ‘t1.locals = t.locals’ (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]))
  \\ drule_all frame_trans \\ strip_tac \\ fs []
QED

Theorem ok_deccall:
  call_ok f args s ∧
  (∀vs prog pl sh w s2. OPT_MMAP (eval s) args = SOME vs ∧ lookup_code s.code f vs = SOME (prog, pl, sh) ∧ s.clock ≠ 0 ∧
      evaluate (prog, dec_clock s with locals := pl) = (SOME (Return (ValWord w)), s2) ∧ sh = One ∧ shape = One ⇒
      stmt_ok p (set_var rt (ValWord w) (s2 with locals := s.locals))) ⇒
  stmt_ok (DecCall rt shape f args p) s
Proof
  strip_tac \\ simp [stmt_ok_def] \\ rpt gen_tac \\ strip_tac
  \\ qpat_x_assum ‘evaluate _ = _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [evaluate_def, AllCaseEqs()]) \\ gvs []
  \\ ‘∃fi iss is2. shape = One ∧ FLOOKUP c.funcs f = SOME fi ∧ compile_exps c args = SOME iss ∧
         compile_prog (c with vars := c.vars |+ (rt, n)) l (n + 1) p = SOME (is2, n') ∧
         is = FLAT iss ++ [Call (n2w fi)] ++ [Variable (LocalSet (n2w n))] ++ is2’
    by (qpat_x_assum ‘compile_prog _ _ _ _ = _’ mp_tac \\ Cases_on ‘shape’ \\ simp [compile_prog_def, AllCaseEqs()] \\ strip_tac \\ gvs [])
  \\ Cases_on ‘evaluate (prog, dec_clock s with locals := newlocals)’ \\ rename1 ‘_ = (r2, s2)’
  \\ ‘∃v fe eid ex. r2 = SOME (Return v) ∨ r2 = SOME (FinalFFI fe) ∨ r2 = SOME (Exception eid ex)’
    by (fs [] \\ Cases_on ‘r2’ \\ fs [] \\ Cases_on ‘x’ \\ fs [])
  \\ (‘∃r t1. exec_list (FLAT iss ++ [Call (n2w fi)]) t = (r, t1) ∧ s2.clock + k ≤ t1.clock ∧
         glob c s2 t1 ∧ r2 ≠ SOME (Exception eid ex) ∧
         (r2 = SOME (Return v) ⇒ ∃w. v = ValWord w ∧ return_sh = One ∧ r = RNormal ∧ t1.stack = I64 w :: t.stack ∧ t1.locals = t.locals) ∧
         (r2 = SOME (FinalFFI fe) ⇒ r = RFinal fe)’
        by (mp_tac (Q.INST [‘vs’ |-> ‘args'’, ‘pl’ |-> ‘newlocals’, ‘sh’ |-> ‘return_sh’, ‘res’ |-> ‘r2’, ‘s1’ |-> ‘s2’] exec_args_call)
            \\ impl_tac >- (simp []) \\ strip_tac \\ metis_tac [])
      \\ qpat_x_assum ‘is = _’ SUBST_ALL_TAC)
  \\ gvs [empty_locals_def, shape_of_def]
  \\ TRY (rewrite_tac [GSYM APPEND_ASSOC] \\ rewrite_tac [Once APPEND_ASSOC] \\ simp [Once exec_list_append, ends_def] \\ NO_TAC)
  \\ pairarg_tac \\ gvs [] \\ rename1 ‘evaluate (p, _) = (res, s3)’
  \\ ‘locs c n (s2 with locals := s.locals) t1 ∧ frame c n t t1’ by metis_tac [locs_same]
  \\ imp_res_tac compile_prog_mono \\ ‘LENGTH t.locals < dimword (:32)’ by fs [locs_def]
  \\ ‘n < LENGTH t1.locals ∧ n < dimword (:32)’ by fs []
  \\ drule_all exec_set_top \\ strip_tac
  \\ qabbrev_tac ‘t2 = (t1 with stack := t.stack) with locals := LUPDATE (I64 w) n t1.locals’
  \\ ‘locs c n (s2 with locals := s.locals) (t1 with stack := t.stack)’ by asm_rewrite_tac [locs_stack]
  \\ drule locs_set_new \\ disch_then (qspecl_then [‘w’, ‘rt’] mp_tac) \\ impl_tac >- fs [] \\ strip_tac
  \\ ‘stmt_ok p (s2 with locals := s.locals |+ (rt, ValWord w))’
    by (qpat_x_assum ‘stmt_ok p _’ mp_tac \\ simp_tac (srw_ss()) [set_var_def])
  \\ qpat_x_assum ‘call_ok _ _ _’ kall_tac
  \\ ‘t2.locals = LUPDATE (I64 w) n t1.locals ∧ t2.clock = t1.clock ∧ t2.stack = t.stack’ by simp_tac (srw_ss()) [Abbr ‘t2’]
  \\ ‘glob (c with vars := c.vars |+ (rt, n)) (s2 with locals := s.locals |+ (rt, ValWord w)) t2’
    by (qunabbrev_tac ‘t2’ \\ asm_rewrite_tac [glob_vars, glob_stack])
  \\ ‘locs (c with vars := c.vars |+ (rt, n)) (n + 1) (s2 with locals := s.locals |+ (rt, ValWord w)) t2’
    by (qpat_x_assum ‘locs _ (n + 1) _ _’ mp_tac \\ simp_tac (srw_ss()) [Abbr ‘t2’])
  \\ ‘evaluate (p, s2 with locals := s.locals |+ (rt, ValWord w)) = (res, s3)’
    by (qpat_x_assum ‘evaluate (p, _) = _’ mp_tac \\ simp_tac (srw_ss()) [set_var_def])
  \\ ‘¬(LENGTH t2.locals < n') ∧ ¬(t2.clock < (s2 with locals := s.locals |+ (rt, ValWord w)).clock + k)’
    by (asm_rewrite_tac [LENGTH_LUPDATE] \\ simp_tac (srw_ss()) [] \\ decide_tac)
  \\ drule_all stmt_ok_use \\ disch_then (qx_choosel_then [‘r3’, ‘t3’] strip_assume_tac)
  \\ ‘∀x. exec_list (FLAT iss ++ [Call (n2w fi)] ++ [Variable (LocalSet (n2w n))] ++ x) t = exec_list x t2’
    by (gen_tac \\ rewrite_tac [GSYM APPEND_ASSOC] \\ rewrite_tac [Once APPEND_ASSOC]
        \\ asm_rewrite_tac [Once exec_list_append] \\ simp [exec_list_cons, Abbr ‘t2’])
  \\ qexistsl_tac [‘r3’, ‘t3’] \\ simp []
  \\ ‘ends c l n (s3 with locals := res_var s3.locals (rt, FLOOKUP s.locals rt)) (t1 with stack := t.stack) res r3 t3’
    by (qspecl_then [‘t1 with stack := t.stack’, ‘s2 with locals := s.locals’, ‘rt’, ‘w’, ‘s3’, ‘t3’, ‘r3’] mp_tac
          (Q.GENL [‘t’, ‘s’, ‘v’, ‘w’, ‘s1’, ‘t1’, ‘r’] ends_leave)
        \\ impl_tac
        >- (asm_rewrite_tac [] \\ reverse conj_tac >- (simp_tac (srw_ss()) [] \\ first_assum ACCEPT_TAC)
            \\ qpat_x_assum ‘ends _ _ _ _ t2 _ _ _’ mp_tac \\ asm_simp_tac (srw_ss()) [Abbr ‘t2’])
        \\ simp_tac (srw_ss()) [])
  \\ ‘frame c n t (t1 with stack := t.stack) ∧ (t1 with stack := t.stack).stack = t.stack’ by asm_simp_tac (srw_ss()) []
  \\ metis_tac [ends_after, LESS_EQ_REFL]
QED

(* Host calls. *)
Theorem call_FFI_LENGTH:
  call_FFI st nm conf bytes = FFI_return st' new ⇒ LENGTH new = LENGTH bytes
Proof
  rw [call_FFI_def, AllCaseEqs()] \\ gvs []
QED

(* An array Pancake can read: its length is under 4 GiB, and WebAssembly sees the same bytes. *)
Theorem host_array:
  bytes_rel base dm m bs ∧ LENGTH bs < dimword (:32) ∧ read_bytearray a (w2n n) (mem_load_byte m dm F) = SOME arr ⇒
  w2n (w2w (n:word64) : word32) = w2n n ∧ (w2w n = 0w : word32 ⇔ n = 0w) ∧
  (n ≠ 0w ⇒ w2n (w2w (a - base) : word32) = off base a ∧ off base a + w2n n ≤ LENGTH bs) ∧
  arr = TAKE (w2n n) (DROP (w2n (w2w (a - base) : word32)) bs) ∧ LENGTH arr = w2n n ∧
  ∀k. k < w2n n ⇒ byte_align (a + n2w k) ∈ dm
Proof
  strip_tac \\ drule_all bytes_rel_read \\ strip_tac
  \\ ‘w2n n < dimword (:32)’ by fs []
  \\ ‘w2n (w2w n : word32) = w2n n’ by simp [w2n_w2w_32]
  \\ ‘(w2w n = 0w : word32) ⇔ n = 0w’ by metis_tac [wordsTheory.w2n_eq_0]
  \\ Cases_on ‘n = 0w’ \\ fs []
  \\ ‘off base a < dimword (:32)’ by fs [] \\ drule off_w32 \\ strip_tac \\ fs []
QED

Theorem exec_import:
  i < LENGTH t.imports ∧ i < dimword (:32) ∧
  ((l1 = 0w ∨ w2n x1 + w2n l1 ≤ LENGTH t.memory) ∧ (l2 = 0w ∨ w2n x2 + w2n l2 ≤ LENGTH t.memory)) = T ⇒
  exec (Call (n2w i)) (t with stack := I32 l2 :: I32 x2 :: I32 l1 :: I32 x1 :: st) =
  case call_FFI t.ffi (ExtCall (EL i t.imports)) (TAKE (w2n l1) (DROP (w2n x1) t.memory)) (TAKE (w2n l2) (DROP (w2n x2) t.memory)) of
  | FFI_final outcome => (RFinal outcome, t with stack := st)
  | FFI_return ffi' new =>
      (RNormal, t with <| stack := st; ffi := ffi'; memory := TAKE (w2n x2) t.memory ++ new ++ DROP (w2n x2 + w2n l2) t.memory |>)
Proof
  strip_tac \\ ‘w2n (n2w i : word32) = i’ by simp []
  \\ once_rewrite_tac [exec_def] \\ asm_rewrite_tac [] \\ qpat_x_assum ‘_ = i’ kall_tac \\ fs []
QED

Theorem exec_host:
  glob c s (t : 'ffi wasmSem$state) ∧ FLOOKUP c.ffis name = SOME i ∧
  read_bytearray a1 (w2n (n1:word64)) (mem_load_byte s.memory s.memaddrs s.be) = SOME b1 ∧
  read_bytearray a2 (w2n (n2:word64)) (mem_load_byte s.memory s.memaddrs s.be) = SOME b2 ⇒
  (∀f. call_FFI s.ffi (ExtCall name) b1 b2 = FFI_final f ⇒
     exec (Call (n2w i)) (t with stack := I32 (w2w n2) :: I32 (w2w (a2 - c.base)) :: I32 (w2w n1) :: I32 (w2w (a1 - c.base)) :: st) =
     (RFinal f, t with stack := st)) ∧
  (∀ffi' new. call_FFI s.ffi (ExtCall name) b1 b2 = FFI_return ffi' new ⇒
     ∃bs. exec (Call (n2w i)) (t with stack := I32 (w2w n2) :: I32 (w2w (a2 - c.base)) :: I32 (w2w n1) :: I32 (w2w (a1 - c.base)) :: st) =
          (RNormal, t with <| stack := st; ffi := ffi'; memory := bs |>) ∧
          LENGTH bs = LENGTH t.memory ∧
          bytes_rel c.base s.memaddrs (write_bytearray a2 new s.memory s.memaddrs s.be) bs)
Proof
  strip_tac
  \\ ‘bytes_rel c.base s.memaddrs s.memory t.memory ∧ LENGTH t.memory < dimword (:32) ∧ s.be = F ∧ t.ffi = s.ffi ∧
       i < LENGTH t.imports ∧ i < dimword (:32) ∧ EL i t.imports = name’
    by (qpat_x_assum ‘glob _ _ _’ (strip_assume_tac o REWRITE_RULE [glob_def, code_rel_def])
        \\ first_x_assum drule \\ strip_tac \\ asm_rewrite_tac [])
  \\ qpat_x_assum ‘s.be = F’ (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]))
  \\ qspecl_then [‘a1’, ‘n1’, ‘b1’] mp_tac (Q.GENL [‘a’, ‘n’, ‘arr’, ‘base’, ‘dm’, ‘m’, ‘bs’] host_array)
  \\ disch_then drule_all \\ disch_then (fn th => map_every assume_tac (CONJUNCTS th))
  \\ qspecl_then [‘a2’, ‘n2’, ‘b2’] mp_tac (Q.GENL [‘a’, ‘n’, ‘arr’, ‘base’, ‘dm’, ‘m’, ‘bs’] host_array)
  \\ disch_then drule_all \\ disch_then (fn th => map_every assume_tac (CONJUNCTS th))
  \\ qabbrev_tac ‘x1 = w2w (a1 - c.base) : word32’ \\ qabbrev_tac ‘x2 = w2w (a2 - c.base) : word32’
  \\ qabbrev_tac ‘l1 = w2w n1 : word32’ \\ qabbrev_tac ‘l2 = w2w n2 : word32’
  \\ ‘((l1 = 0w ∨ w2n x1 + w2n l1 ≤ LENGTH t.memory) ∧ (l2 = 0w ∨ w2n x2 + w2n l2 ≤ LENGTH t.memory)) = T’
    by (Cases_on ‘n1 = 0w’ \\ Cases_on ‘n2 = 0w’ \\ fs [])
  \\ drule_all exec_import \\ disch_then (qspec_then ‘st’ assume_tac)
  \\ ‘TAKE (w2n l1) (DROP (w2n x1) t.memory) = b1 ∧ TAKE (w2n l2) (DROP (w2n x2) t.memory) = b2’ by fs []
  \\ qpat_x_assum ‘b1 = _’ kall_tac \\ qpat_x_assum ‘b2 = _’ kall_tac
  \\ conj_tac \\ rpt gen_tac \\ strip_tac
  >- (asm_rewrite_tac [] \\ simp_tac (srw_ss()) [])
  \\ qexists_tac ‘TAKE (w2n x2) t.memory ++ new ++ DROP (w2n x2 + w2n l2) t.memory’
  \\ ‘LENGTH new = w2n n2’ by (drule call_FFI_LENGTH \\ asm_rewrite_tac [])
  \\ conj_tac >- (asm_rewrite_tac [] \\ simp_tac (srw_ss()) [])
  \\ rpt (qpat_x_assum ‘TAKE _ _ = _’ kall_tac) \\ qpat_x_assum ‘exec _ _ = _’ kall_tac
  \\ qpat_x_assum ‘LENGTH b2 = _’ kall_tac \\ qpat_x_assum ‘_ = T’ kall_tac
  \\ Cases_on ‘n2 = 0w’
  >- (‘w2n n2 = 0’ by asm_simp_tac std_ss [wordsTheory.word_0_n2w]
      \\ ‘w2n l2 = 0 ∧ LENGTH new = 0’ by metis_tac []
      \\ ‘new = []’ by metis_tac [LENGTH_NIL]
      \\ asm_rewrite_tac [write_bytearray_def, APPEND_NIL, ADD_0, TAKE_DROP])
  \\ ‘w2n x2 = off c.base a2 ∧ off c.base a2 + w2n n2 ≤ LENGTH t.memory ∧ w2n l2 = LENGTH new’ by metis_tac []
  \\ qpat_x_assum ‘LENGTH new = w2n n2’ (assume_tac o SYM) \\ asm_rewrite_tac []
  \\ conj_tac
  >- (‘LENGTH (TAKE (off c.base a2) t.memory) = off c.base a2’ by (irule LENGTH_TAKE \\ decide_tac)
      \\ asm_rewrite_tac [LENGTH_APPEND, LENGTH_DROP] \\ ‘off c.base a2 + LENGTH new ≤ LENGTH t.memory’ by metis_tac [] \\ pop_assum mp_tac
      \\ rpt (pop_assum kall_tac) \\ decide_tac)
  \\ ‘s.be = F’ by metis_tac [glob_def] \\ pop_assum SUBST1_TAC
  \\ irule bytes_rel_write \\ rpt conj_tac \\ TRY (first_assum ACCEPT_TAC) \\ metis_tac []
QED

Theorem exec_wrap:
  exec (Numeric (N_convert WrapI64)) (t with stack := I64 w :: st) = (RNormal, t with stack := I32 (w2w w) :: st)
Proof
  simp [exec_def, num_stk_op_def]
QED

Theorem exec_host_args:
  (∀st. exec_list ip1 ((t : 'ffi wasmSem$state) with stack := st) = (RNormal, t with stack := I64 a1 :: st)) ∧
  (∀st. exec_list il1 (t with stack := st) = (RNormal, t with stack := I64 n1 :: st)) ∧
  (∀st. exec_list ip2 (t with stack := st) = (RNormal, t with stack := I64 a2 :: st)) ∧
  (∀st. exec_list il2 (t with stack := st) = (RNormal, t with stack := I64 n2 :: st)) ⇒
  exec_list (ip1 ++ to_addr base ++ il1 ++ [Numeric (N_convert WrapI64)] ++
             ip2 ++ to_addr base ++ il2 ++ [Numeric (N_convert WrapI64); ins]) t =
  exec ins (t with stack := I32 (w2w n2) :: I32 (w2w (a2 - base)) :: I32 (w2w n1) :: I32 (w2w (a1 - base)) :: t.stack)
Proof
  strip_tac
  \\ ‘exec_list ip1 t = (RNormal, t with stack := I64 a1 :: t.stack)’ by metis_tac [state_stack_id]
  \\ simp [exec_list_append, exec_to_addr, exec_wrap, exec_list_single, exec_list_cons]
  \\ qmatch_goalsub_abbrev_tac ‘exec ins t9’ \\ Cases_on ‘exec ins t9’ \\ Cases_on ‘q’ \\ simp []
QED

Theorem ok_extcall:
  stmt_ok (ExtCall name p1 l1 p2 l2) (s : (64, 'ffi) panSem$state)
Proof
  simp [stmt_ok_def, evaluate_def] \\ rpt gen_tac \\ strip_tac
  \\ qpat_x_assum ‘compile_prog _ _ _ _ = _’ mp_tac \\ simp [compile_prog_def, compile_exp_def, AllCaseEqs()] \\ strip_tac
  \\ gvs [AllCaseEqs()]
  \\ (‘(∃w. ValWord sz1 = ValWord w ∧ ∀st. exec_list ip1 (t with stack := st) = (RNormal, t with stack := I64 w :: st)) ∧
       (∃w. ValWord ad1 = ValWord w ∧ ∀st. exec_list il1 (t with stack := st) = (RNormal, t with stack := I64 w :: st)) ∧
       (∃w. ValWord sz2 = ValWord w ∧ ∀st. exec_list ip2 (t with stack := st) = (RNormal, t with stack := I64 w :: st)) ∧
       (∃w. ValWord ad2 = ValWord w ∧ ∀st. exec_list il2 (t with stack := st) = (RNormal, t with stack := I64 w :: st))’
        by (rpt conj_tac \\ irule exp_ok \\ rpt (first_assum (irule_at Any)))
      \\ RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) \\ rpt (qpat_x_assum ‘∃w. _’ strip_assume_tac)
      \\ rpt BasicProvers.VAR_EQ_TAC
      \\ qspecl_then [‘sz1’, ‘ad1’, ‘sz2’, ‘ad2’, ‘Call (n2w fi)’, ‘c.base’] mp_tac
           (Q.GENL [‘a1’, ‘n1’, ‘a2’, ‘n2’, ‘ins’, ‘base’, ‘ip1’, ‘il1’, ‘ip2’, ‘il2’, ‘t’] exec_host_args)
      \\ disch_then drule_all \\ disch_then (fn th => rewrite_tac [th])
      \\ qspecl_then [‘sz1’, ‘ad1’, ‘bytes’, ‘sz2’, ‘ad2’, ‘bytes2’, ‘t.stack’] mp_tac
           (Q.GENL [‘a1’, ‘n1’, ‘b1’, ‘a2’, ‘n2’, ‘b2’, ‘st’, ‘c’, ‘s’, ‘t’, ‘name’, ‘i’] exec_host)
      \\ disch_then drule_all \\ strip_tac)
  >- (first_x_assum drule \\ strip_tac \\ asm_rewrite_tac [] \\ simp [ends_def]
      \\ qpat_x_assum ‘glob _ _ _’ mp_tac \\ simp [glob_def] \\ strip_tac \\ fs [])
  \\ first_x_assum drule \\ strip_tac \\ asm_rewrite_tac [] \\ simp [ends_def, empty_locals_def]
QED

(* Every statement. *)
Theorem stmt_ok_all:
  ∀p s. stmt_ok p (s : (64, 'ffi) panSem$state)
Proof
  ‘∀x. stmt_ok (FST x) (SND x : (64, 'ffi) panSem$state)’ suffices_by (rw [] \\ first_x_assum (qspec_then ‘(p, s)’ mp_tac) \\ simp [])
  \\ simp [FORALL_PROD]
  \\ recInduct evaluate_ind \\ rpt conj_tac \\ rpt gen_tac \\ rpt disch_tac
  \\ TRY (simp [ok_skip, ok_assign, ok_return, ok_break, ok_store, ok_store_byte, ok_extcall] \\ NO_TAC)
  \\ TRY (simp [stmt_ok_def, compile_prog_def] \\ NO_TAC)
  >- (irule ok_dec \\ rpt strip_tac \\ first_x_assum irule \\ simp [])
  >- (irule ok_seq \\ fs [])
  >- (irule ok_if \\ rpt strip_tac \\ first_x_assum irule \\ simp [])
  >- (irule ok_while \\ fs [] \\ rpt strip_tac \\ fs [] \\ metis_tac [])
  >- (irule ok_call \\ fs [call_ok_def])
  \\ irule ok_deccall \\ fs [call_ok_def] \\ rpt strip_tac \\ first_x_assum irule \\ simp [shape_of_def]
  \\ rpt (first_assum (irule_at Any))
QED

(* Where a Pancake statement ends without an error and without running out of clock, the code compiled for it ends the same way, with the
   same memory, variables and host, and with at least as much of its clock left. ends_def says what the same way is. *)
Theorem compile_prog_correct:
  evaluate (p, s : (64, 'ffi) panSem$state) = (res, s1) ∧ res ≠ SOME Error ∧ res ≠ SOME TimeOut ∧
  compile_prog c l n p = SOME (is, n') ∧ glob c s t ∧ locs c n s t ∧ n' ≤ LENGTH t.locals ∧ s.clock ≤ t.clock ⇒
  ∃r t1. exec_list is t = (r, t1) ∧ s1.clock ≤ t1.clock ∧ ends c l n s1 t res r t1
Proof
  strip_tac \\ ‘stmt_ok p s’ by simp [stmt_ok_all]
  \\ ‘¬(LENGTH t.locals < n') ∧ ¬(t.clock < s.clock + 0)’ by fs []
  \\ drule_all stmt_ok_use \\ simp []
QED
