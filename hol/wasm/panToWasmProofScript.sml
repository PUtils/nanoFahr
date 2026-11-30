(* pan_to_wasm against Pancake's semantics: where Pancake's eval gives a word, the compiled code pushes that word; where Pancake's
   evaluate ends without error, the compiled code ends the same way, in a related state. The relation, state_rel, is:

   - every local Pancake has, the compiled function's local of the same index holds, as an i64;
   - every word of Pancake's memory, at an address a in memaddrs, is the eight bytes at a - base of WebAssembly's, little endian;
   - WebAssembly's memory is under 4 GiB, so a - base, wrapped to 32 bits, is that address. *)
Theory panToWasmProof
Ancestors
  panSem panLang panToWasm wasmSem wasmLang wasm_sem_common ancillaryOps byte alignment finite_map
Libs
  wordsLib

Definition locals_rel_def:
  locals_rel (vars : mlstring |-> num) (pl : (mlstring, 64 panSem$v) fmap) (wl : value list) ⇔
    ∀v i w. FLOOKUP vars v = SOME i ∧ FLOOKUP pl v = SOME (ValWord w) ⇒ i < LENGTH wl ∧ EL i wl = I64 w
End

Definition mem_rel_def:
  mem_rel (base:word64) (dm : word64 set) (m : word64 -> word64 word_lab) (bs : word8 list) ⇔
    ∀a w. a ∈ dm ∧ m a = Word w ⇒
          aligned 3 a ∧ w2n (a - base) + 8 ≤ LENGTH bs ∧ TAKE 8 (DROP (w2n (a - base)) bs) = word_to_bytes w F
End

Definition state_rel_def:
  state_rel c (s : (64, 'ffi) panSem$state) (t : 'ffi wasmSem$state) ⇔
    locals_rel c.vars s.locals t.locals ∧
    mem_rel c.base s.memaddrs s.memory t.memory ∧
    s.base_addr = c.base ∧ s.top_addr = c.top ∧ ¬s.be ∧ aligned 3 c.base ∧
    LENGTH t.memory < dimword (:32)
End

(* Running code piece by piece. *)
Theorem exec_list_append:
  ∀xs ys s. exec_list (xs ++ ys) s =
            case exec_list xs s of
            | (RNormal, s1) => exec_list ys s1
            | r => r
Proof
  Induct \\ rw [exec_def] \\ rpt (pairarg_tac \\ gvs []) \\ Cases_on ‘res’ \\ gvs []
QED

Theorem exec_list_cons:
  exec_list (x :: xs) s = case exec x s of (RNormal, s1) => exec_list xs s1 | r => r
Proof
  rw [exec_def] \\ pairarg_tac \\ gvs [] \\ Cases_on ‘res’ \\ gvs []
QED

Theorem exec_list_single:
  exec_list [x] s = exec x s
Proof
  rw [exec_list_cons, exec_def] \\ Cases_on ‘exec x s’ \\ Cases_on ‘q’ \\ gvs [exec_def]
QED

Theorem exec_i64c:
  exec (i64c w) s = (RNormal, s with stack := I64 w :: s.stack)
Proof
  rw [i64c_def, exec_def, num_stk_op_def]
QED

Theorem exec_bin64:
  b_op_rel op l r x ⇒
  exec (Numeric (N_binary op)) (s with stack := r :: l :: rest) = (RNormal, s with stack := x :: rest)
Proof
  rw [exec_def, num_stk_op_def] \\ imp_res_tac do_bin_eq \\ simp []
QED

(* The address arithmetic: a Pancake address a, within WebAssembly's memory, is the i32 a - base. *)
Theorem exec_to_addr:
  exec_list (to_addr base) (s with stack := I64 a :: rest) =
  (RNormal, s with stack := I32 (w2w (a - base)) :: rest)
Proof
  rw [to_addr_def, exec_list_cons, exec_i64c, exec_list_single]
  \\ simp [exec_def, num_stk_op_def]
  \\ ‘do_bin (Sub Int W64) (I64 a) (I64 base) = SOME (I64 (a - base))’ by simp [do_bin_eq, b_op_rel_rules]
  \\ simp [exec_list_cons, exec_def, num_stk_op_def]
  \\ ‘do_cvt WrapI64 (I64 (a - base)) = SOME (I32 (w2w (a - base)))’ by simp [do_cvt_eq, convert_op_rel_rules]
  \\ simp [exec_list_def, exec_def]
QED

Theorem compile_exp_correct:
  (∀c e is s t w.
     compile_exp c e = SOME is ∧ eval s e = SOME (ValWord w) ∧ state_rel c s t ⇒
     exec_list is t = (RNormal, t with stack := I64 w :: t.stack)) ∧
  (∀c es iss s t ws.
     compile_exps c es = SOME iss ∧ OPT_MMAP (eval s) es = SOME (MAP ValWord ws) ∧ state_rel c s t ⇒
     LIST_REL (λis w. exec_list is t = (RNormal, t with stack := I64 w :: t.stack)) iss ws)
Proof
  cheat
QED
