(* pan_to_wasm against Pancake's semantics: where Pancake's eval gives a word, the compiled code pushes that word; where Pancake's
   evaluate ends without error, the compiled code ends the same way, in a related state. The relation, state_rel, is:

   - every local Pancake has, the compiled function's local of the same index holds, as an i64;
   - every word of Pancake's memory, at an address a in memaddrs, is the eight bytes at a - base of WebAssembly's, little endian;
   - WebAssembly's memory is under 4 GiB, so a - base, wrapped to 32 bits, is that address. *)
Theory panToWasmProof
Ancestors
  panSem panLang panToWasm wasmSem wasmLang wasm_sem_common ancillaryOps byte alignment finite_map rich_list
Libs
  wordsLib blastLib

Definition locals_rel_def:
  locals_rel (vars : mlstring |-> num) (pl : (mlstring, 64 panSem$v) fmap) (wl : value list) ⇔
    (∀v i. FLOOKUP vars v = SOME i ⇒ i < dimword (:32)) ∧
    ∀v i w. FLOOKUP vars v = SOME i ∧ FLOOKUP pl v = SOME (ValWord w) ⇒ i < LENGTH wl ∧ EL i wl = I64 w
End

Definition mem_rel_def:
  mem_rel (base:word64) (dm : word64 set) (m : word64 -> 64 word_lab) (bs : word8 list) ⇔
    ∀a w. a ∈ dm ∧ m a = Word w ⇒
          w2n (a - base) + 8 ≤ LENGTH bs ∧ TAKE 8 (DROP (w2n (a - base)) bs) = word_to_bytes w F
End

(* Pancake's Op takes any Val, a label too, as an unspecified word, so the theorems need every value the runner can reach to be a
   word: every local, and every word of memory. The runner makes no labels, so this holds throughout its run. *)
Definition words_ok_def:
  words_ok (s : (64, 'ffi) panSem$state) ⇔
    (∀v x. FLOOKUP s.locals v = SOME x ⇒ ∃w. x = ValWord w) ∧
    (∀a. a ∈ s.memaddrs ⇒ ∃w. s.memory a = Word w)
End

Definition state_rel_def:
  state_rel c (s : (64, 'ffi) panSem$state) (t : 'ffi wasmSem$state) ⇔
    locals_rel c.vars s.locals t.locals ∧
    mem_rel c.base s.memaddrs s.memory t.memory ∧
    s.base_addr = c.base ∧ s.top_addr = c.top ∧ ¬s.be ∧ aligned 3 c.base ∧
    LENGTH t.memory < dimword (:32)
End

Theorem state_rel_stack[simp]:
  state_rel c s (t with stack := st) ⇔ state_rel c s t
Proof
  rw [state_rel_def]
QED

(* Running code piece by piece. *)
Theorem exec_list_cons:
  exec_list (x :: xs) s = case exec x s of (RNormal, s1) => exec_list xs s1 | r => r
Proof
  rw [Once exec_def] \\ pairarg_tac \\ gvs [] \\ Cases_on ‘res’ \\ gvs []
QED

Theorem exec_list_nil[simp]:
  exec_list [] s = (RNormal, s)
Proof
  rw [exec_def]
QED

Theorem exec_list_append:
  ∀xs ys s. exec_list (xs ++ ys) s =
            case exec_list xs s of
            | (RNormal, s1) => exec_list ys s1
            | r => r
Proof
  Induct \\ rw [exec_list_cons]
  \\ Cases_on ‘exec h s’ \\ Cases_on ‘q’ \\ gvs []
QED

Theorem exec_list_single:
  exec_list [x] s = exec x s
Proof
  rw [exec_list_cons] \\ Cases_on ‘exec x s’ \\ Cases_on ‘q’ \\ gvs []
QED

Theorem exec_list_normal:
  exec_list xs s = (RNormal, s1) ⇒ exec_list (xs ++ ys) s = exec_list ys s1
Proof
  rw [exec_list_append]
QED

Theorem exec_numeric:
  num_stk_op op s.stack = SOME stk ⇒ exec (Numeric op) s = (RNormal, s with stack := stk)
Proof
  rw [exec_def]
QED

Theorem exec_i64c:
  exec (i64c w) s = (RNormal, s with stack := I64 w :: s.stack)
Proof
  rw [i64c_def, exec_def, num_stk_op_def]
QED

Theorem exec_bin:
  b_op_rel op l r x ⇒
  exec (Numeric (N_binary op)) (s with stack := r :: l :: rest) = (RNormal, s with stack := x :: rest)
Proof
  rw [exec_def, num_stk_op_def] \\ gvs [GSYM do_bin_thm]
QED

Theorem exec_cmp:
  cmp_op_rel op l r x ⇒
  exec (Numeric (N_compare op)) (s with stack := r :: l :: rest) = (RNormal, s with stack := x :: rest)
Proof
  rw [exec_def, num_stk_op_def] \\ gvs [GSYM do_cmp_thm]
QED

Theorem exec_una:
  u_op_rel op v x ⇒
  exec (Numeric (N_unary op)) (s with stack := v :: rest) = (RNormal, s with stack := x :: rest)
Proof
  rw [exec_def, num_stk_op_def] \\ gvs [GSYM do_una_thm]
QED

Theorem do_bin_i64[simp]:
  do_bin (Sub Int W64) (I64 a) (I64 b) = SOME (I64 (a - b)) ∧
  do_bin (Add Int W64) (I64 a) (I64 b) = SOME (I64 (a + b)) ∧
  do_bin (Mul Int W64) (I64 a) (I64 b) = SOME (I64 (a * b)) ∧
  do_bin (And W64) (I64 a) (I64 b) = SOME (I64 (a && b)) ∧
  do_bin (Or W64) (I64 a) (I64 b) = SOME (I64 (a || b)) ∧
  do_bin (Xor W64) (I64 a) (I64 b) = SOME (I64 (a ⊕ b)) ∧
  do_bin (Shl W64) (I64 a) (I64 b) = SOME (I64 (a << w2n (b && 63w))) ∧
  do_bin (Shr_ Unsigned W64) (I64 a) (I64 b) = SOME (I64 (a >>> w2n (b && 63w))) ∧
  do_bin (Shr_ Signed W64) (I64 a) (I64 b) = SOME (I64 (a >> w2n (b && 63w))) ∧
  do_bin (Rotr W64) (I64 a) (I64 b) = SOME (I64 (a ⇄ w2n (b && 63w)))
Proof
  rw [do_bin_thm, b_op_rel_rules]
QED

Theorem do_cvt_wrap[simp]:
  do_cvt WrapI64 (I64 a) = SOME (I32 (w2w a))
Proof
  rw [do_cvt_thm, convert_op_rel_rules]
QED

Theorem exec_to_addr:
  exec_list (to_addr base) ((s:'a state) with stack := I64 a :: rest) =
  (RNormal, s with stack := I32 (w2w (a - base)) :: rest)
Proof
  simp [to_addr_def, exec_list_cons, exec_i64c, exec_def, num_stk_op_def]
QED

Theorem w2n_w2w_32:
  w2n (x:word64) < dimword (:32) ⇒ w2n (w2w x : word32) = w2n x
Proof
  rw [wordsTheory.w2w_def, wordsTheory.w2n_n2w] \\ gvs []
QED

Theorem exec_load64:
  w2n (x:word32) + 8 ≤ LENGTH (s:'a state).memory ⇒
  exec (MemRead (Load Int W64 0w 0w)) (s with stack := I32 x :: rest) =
  (RNormal, s with stack := I64 (word_of_bytes F 0w (TAKE 8 (DROP (w2n x) s.memory))) :: rest)
Proof
  rw [exec_def, pop_i32_def, pop_def, dest_i32_def]
  \\ ‘do_ld x (Load Int W64 0w 0w) s.memory = SOME (I64 (word_of_bytes F 0w (TAKE 8 (DROP (w2n x) s.memory))))’
    by (simp [do_ld_thm] \\ irule (cj 4 load_op_rel_rules) \\ simp [load_def])
  \\ simp []
QED

Theorem load_1:
  w2n (x:word32) < LENGTH (bs:word8 list) ⇒ load 1 x (0w:word32) bs = (EL (w2n x) bs : word8, T)
Proof
  rw [load_def] \\ simp [word_of_bytes_def, set_byte_def, byte_index_def, word_slice_alt_def] \\ BBLAST_TAC
QED

Theorem exec_load8:
  w2n (x:word32) < LENGTH (s:'a state).memory ⇒
  exec (MemRead (LoadNarrow I8x16 Unsigned W64 0w 0w)) (s with stack := I32 x :: rest) =
  (RNormal, s with stack := I64 (w2w (EL (w2n x) s.memory)) :: rest)
Proof
  rw [exec_def, pop_i32_def, pop_def, dest_i32_def]
  \\ ‘do_ld x (LoadNarrow I8x16 Unsigned W64 0w 0w) s.memory = SOME (I64 (w2w (EL (w2n x) s.memory)))’
    by rw [do_ld_thm, Once load_op_rel_cases, sext_def, load_1]
  \\ simp []
QED

Theorem mem_rel_load:
  mem_rel base dm m bs ∧ a ∈ dm ∧ m a = Word w ∧ LENGTH bs < dimword (:32) ⇒
  w2n (w2w (a - base) : word32) + 8 ≤ LENGTH bs ∧
  word_of_bytes F 0w (TAKE 8 (DROP (w2n (w2w (a - base) : word32)) bs)) = (w:word64)
Proof
  rw [mem_rel_def] \\ first_x_assum drule_all \\ strip_tac
  \\ ‘w2n (a - base) < dimword (:32)’ by gvs []
  \\ gvs [w2n_w2w_32, word_to_bytes_word_of_bytes_64]
QED

Theorem byte_offset:
  aligned 3 (base:word64) ⇒ a - base = (byte_align a - base) + n2w (w2n a MOD 8)
Proof
  ‘n2w (w2n a MOD 8) = a && 7w’
    by (‘(8:num) = 2 ** 3’ by simp [] \\ pop_assum SUBST1_TAC \\ simp [GSYM wordsTheory.WORD_AND_EXP_SUB1])
  \\ simp [byte_align_def, align_def, aligned_def] \\ rw [] \\ BBLAST_TAC
QED

Theorem w2n_byte_offset:
  aligned 3 (base:word64) ∧ w2n (byte_align a - base) + 8 ≤ dimword (:64) ⇒
  w2n (a - base) = w2n (byte_align a - base) + w2n a MOD 8
Proof
  strip_tac \\ drule byte_offset \\ disch_then (qspec_then ‘a’ SUBST1_TAC)
  \\ Cases_on ‘byte_align a - base’ \\ gvs [wordsTheory.word_add_n2w]
  \\ ‘w2n a MOD 8 < 8’ by simp [] \\ simp []
QED

Theorem mem_rel_byte:
  mem_rel base dm m bs ∧ aligned 3 (base:word64) ∧ byte_align a ∈ dm ∧ m (byte_align a) = Word v ∧ LENGTH bs < dimword (:32) ⇒
  w2n (w2w (a - base) : word32) < LENGTH bs ∧
  EL (w2n (w2w (a - base) : word32)) bs = get_byte a v F
Proof
  simp_tac std_ss [mem_rel_def] \\ strip_tac \\ first_x_assum drule_all \\ strip_tac
  \\ ‘w2n (byte_align a - base) + 8 ≤ dimword (:64)’
     by (qpat_x_assum ‘LENGTH bs < _’ mp_tac \\ qpat_x_assum ‘_ + 8 ≤ LENGTH bs’ mp_tac \\ simp [])
  \\ drule_all w2n_byte_offset \\ strip_tac
  \\ ‘w2n a MOD 8 < 8’ by simp []
  \\ ‘w2n (a - base) < dimword (:32)’
       by (qpat_x_assum ‘LENGTH bs < _’ mp_tac \\ qpat_x_assum ‘_ + 8 ≤ LENGTH bs’ mp_tac \\ simp [])
  \\ asm_simp_tac std_ss [w2n_w2w_32]
  \\ conj_tac >- (qpat_x_assum ‘_ + 8 ≤ LENGTH bs’ mp_tac \\ simp [])
  \\ qpat_x_assum ‘TAKE 8 _ = _’ (mp_tac o Q.AP_TERM ‘EL (w2n a MOD 8)’)
  \\ simp [EL_TAKE, EL_DROP, word_to_bytes_def, EL_word_to_bytes_aux]
  \\ dep_rewrite.DEP_REWRITE_TAC [EL_DROP] \\ conj_tac >- (qpat_x_assum ‘_ + 8 ≤ LENGTH bs’ mp_tac \\ simp [])
  \\ simp [get_byte_def, byte_index_def] \\ rw [] \\ gvs []
QED

Theorem exec_fold:
  ∀iss ws acc rest (t:'ffi state).
    (∀x y (u:'ffi state) r. exec ins (u with stack := I64 y :: I64 x :: r) = (RNormal, u with stack := I64 (f x y) :: r)) ∧
    LIST_REL (λis w. ∀(t:'ffi state). state_rel c s t ⇒ exec_list is t = (RNormal, t with stack := I64 w :: t.stack)) iss ws ∧
    state_rel c s t ⇒
    exec_list (FLAT (MAP (λis. is ++ [ins]) iss)) (t with stack := I64 acc :: rest) =
    (RNormal, t with stack := I64 (FOLDL f acc ws) :: rest)
Proof
  Induct \\ rw [] \\ gvs [exec_list_append] \\ simp [exec_list_single]
QED

Theorem monoid_and:
  MONOID ($&&) (¬0w : 'a word)
Proof
  rw [combinTheory.MONOID_DEF, combinTheory.ASSOC_DEF, combinTheory.LEFT_ID_DEF, combinTheory.RIGHT_ID_DEF]
  \\ metis_tac [wordsTheory.WORD_AND_ASSOC, wordsTheory.WORD_AND_CLAUSES]
QED

Theorem monoid_or:
  MONOID ($||) (0w : 'a word)
Proof
  rw [combinTheory.MONOID_DEF, combinTheory.ASSOC_DEF, combinTheory.LEFT_ID_DEF, combinTheory.RIGHT_ID_DEF]
  \\ metis_tac [wordsTheory.WORD_OR_ASSOC, wordsTheory.WORD_OR_CLAUSES]
QED

Theorem monoid_xor:
  MONOID ($??) (0w : 'a word)
Proof
  rw [combinTheory.MONOID_DEF, combinTheory.ASSOC_DEF, combinTheory.LEFT_ID_DEF, combinTheory.RIGHT_ID_DEF]
  \\ metis_tac [wordsTheory.WORD_XOR_ASSOC, wordsTheory.WORD_XOR_CLAUSES]
QED

Theorem monoid_add:
  MONOID ($+) (0w : 'a word)
Proof
  rw [combinTheory.MONOID_DEF, combinTheory.ASSOC_DEF, combinTheory.LEFT_ID_DEF, combinTheory.RIGHT_ID_DEF]
  \\ metis_tac [wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_0]
QED

Theorem do_cmp_i64[simp]:
  do_cmp (Eq Int W64) (I64 a) (I64 b) = SOME (b2v (a = b)) ∧
  do_cmp (Ne Int W64) (I64 a) (I64 b) = SOME (b2v (a ≠ b)) ∧
  do_cmp (Lt_ Signed W64) (I64 a) (I64 b) = SOME (b2v (a < b)) ∧
  do_cmp (Ge_ Signed W64) (I64 a) (I64 b) = SOME (b2v (a ≥ b)) ∧
  do_cmp (Lt_ Unsigned W64) (I64 a) (I64 b) = SOME (b2v (a <+ b)) ∧
  do_cmp (Ge_ Unsigned W64) (I64 a) (I64 b) = SOME (b2v (a >=+ b))
Proof
  rw [do_cmp_thm, cmp_op_rel_rules]
QED

Theorem do_una_widen[simp]:
  do_una (ExtendI32_ Unsigned) (I32 a) = SOME (I64 (w2w a))
Proof
  simp [do_una_thm, Once u_op_rel_cases, sext_def]
QED

(* A compare leaves b2v b; widened, it is the word Pancake's Cmp gives. *)
Theorem exec_widen_b2v:
  exec widen (s with stack := b2v b :: rest) = (RNormal, s with stack := I64 (if b then 1w else 0w) :: rest)
Proof
  rw [widen_def, exec_def, num_stk_op_def] \\ simp []
QED

Theorem shift_mask:
  w2n (n:word64) < 64 ⇒ w2n (n && 63w) = w2n n
Proof
  strip_tac \\ ‘n <+ 64w’ by simp [wordsTheory.WORD_LO]
  \\ ‘n && 63w = n’ by (pop_assum mp_tac \\ BBLAST_TAC) \\ asm_rewrite_tac []
QED


(* An Op that folds a list: the code's left fold, with the operator's monoid, is Pancake's right fold. *)
fun fold_with m =
  rpt strip_tac \\ gvs [SF ETA_ss] \\ first_x_assum drule_all \\ strip_tac
  \\ gvs [wordLangTheory.word_op_def, MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss]
  \\ rpt strip_tac \\ simp [exec_list_cons, exec_i64c, FOLDR_FOLDL, m]
  \\ irule exec_fold \\ simp [exec_def, num_stk_op_def] \\ metis_tac [];

Theorem compile_exp_correct:
  (∀c e is s v.
     compile_exp c e = SOME is ∧ eval s e = SOME v ∧ words_ok (s:(64,'ffi) panSem$state) ⇒
     ∃w. v = ValWord w ∧
         ∀(t:'ffi state). state_rel c s t ⇒ exec_list is t = (RNormal, t with stack := I64 w :: t.stack)) ∧
  (∀c es iss s vs.
     compile_exps c es = SOME iss ∧ OPT_MMAP (eval s) es = SOME vs ∧ words_ok (s:(64,'ffi) panSem$state) ⇒
     ∃ws. vs = MAP ValWord ws ∧
          LIST_REL (λis w. ∀(t:'ffi state). state_rel c s t ⇒ exec_list is t = (RNormal, t with stack := I64 w :: t.stack)) iss ws)
Proof
  ho_match_mp_tac compile_exp_ind \\ rpt conj_tac \\ rpt gen_tac \\ rpt disch_tac
  \\ gvs [compile_exp_def, AllCaseEqs(), eval_def, fold_op_def]
  \\ TRY (rw [exec_list_single, exec_i64c, state_rel_def, byteTheory.bytes_in_word_def] \\ NO_TAC)
  (* a local *)
  >- (fs [words_ok_def] \\ res_tac \\ gvs [] \\ rpt strip_tac \\ fs [state_rel_def, locals_rel_def] \\ res_tac
      \\ simp [exec_list_single, exec_def, listTheory.oEL_THM, push_def])
  (* a word load *)
  >- (rpt strip_tac \\ gvs [mem_load_def, AllCaseEqs()]
      \\ first_x_assum drule_all \\ strip_tac \\ gvs []
      \\ ‘∃ww. s.memory w = Word ww’ by metis_tac [words_ok_def]
      \\ simp [] \\ rpt strip_tac \\ first_x_assum drule \\ strip_tac
      \\ simp [exec_list_append, exec_to_addr, exec_list_single] \\ fs [state_rel_def]
      \\ drule mem_rel_load \\ disch_then (qspecl_then [‘ww’, ‘w’] mp_tac) \\ simp [] \\ strip_tac \\ simp [exec_load64])
  (* a byte load *)
  >- (rpt strip_tac \\ gvs [mem_load_byte_def, AllCaseEqs()]
      \\ first_x_assum drule_all \\ strip_tac \\ gvs [] \\ rpt strip_tac \\ first_x_assum drule \\ strip_tac
      \\ simp [exec_list_append, exec_to_addr, exec_list_single] \\ fs [state_rel_def]
      \\ qpat_x_assum ‘s.memory (byte_align _) = Word _’ assume_tac
      \\ drule_at (Pos (el 4)) mem_rel_byte \\ simp [] \\ strip_tac
      \\ first_x_assum (qspecl_then [‘s.memaddrs’, ‘t.memory’, ‘c.base’] mp_tac) \\ simp [] \\ strip_tac \\ simp [exec_load8])
  (* Sub *)
  >- (rpt strip_tac \\ gvs [AllCaseEqs(), wordLangTheory.word_op_def]
      \\ first_x_assum drule_all \\ strip_tac \\ first_x_assum drule_all \\ strip_tac \\ gvs []
      \\ rpt strip_tac \\ simp [exec_list_append, exec_list_single, exec_def, num_stk_op_def])
  (* Add: the code's left fold is Pancake's right fold *)
  >- (rpt strip_tac \\ gvs [SF ETA_ss] \\ first_x_assum drule_all \\ strip_tac
      \\ gvs [wordLangTheory.word_op_def, MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss]
      \\ rpt strip_tac \\ simp [exec_list_cons, exec_i64c]
      \\ ‘FOLDR $+ 0w ws' = FOLDL $+ (0w:word64) ws'’
           by (irule FOLDR_FOLDL \\ simp [combinTheory.MONOID_DEF, combinTheory.ASSOC_DEF, combinTheory.LEFT_ID_DEF,
                                          combinTheory.RIGHT_ID_DEF, wordsTheory.WORD_ADD_ASSOC])
      \\ simp [] \\ irule exec_fold \\ simp [exec_def, num_stk_op_def] \\ metis_tac [])
  (* And: Pancake starts from ¬0w, which simp writes -1w *)
  >- (rpt strip_tac \\ gvs [SF ETA_ss] \\ first_x_assum drule_all \\ strip_tac
      \\ gvs [wordLangTheory.word_op_def, MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss]
      \\ rpt strip_tac \\ simp [exec_list_cons, exec_i64c]
      \\ ‘FOLDR $&& (-1w) ws' = FOLDL $&& (-1w:word64) ws'’
           by (irule FOLDR_FOLDL \\ ‘(-1w:word64) = ¬0w’ by simp [] \\ pop_assum SUBST1_TAC \\ simp [monoid_and])
      \\ simp [] \\ irule exec_fold \\ simp [exec_def, num_stk_op_def] \\ metis_tac [])
  >- fold_with monoid_or
  >- fold_with monoid_xor
  (* Mul *)
  >- (rpt strip_tac \\ gvs [AllCaseEqs(), pan_op_def]
      \\ first_x_assum drule_all \\ strip_tac \\ first_x_assum drule_all \\ strip_tac \\ gvs []
      \\ rpt strip_tac \\ simp [exec_list_append, exec_list_single, exec_def, num_stk_op_def])
  (* Cmp, each comparison *)
  >- (rpt strip_tac \\ gvs [AllCaseEqs()]
      \\ first_x_assum drule_all \\ strip_tac \\ first_x_assum drule_all \\ strip_tac \\ gvs []
      \\ rpt strip_tac \\ simp [exec_list_append]
      \\ qexists_tac ‘if word_cmp cmp w' w then 1w else 0w’ \\ conj_tac >- rw []
      \\ rpt strip_tac \\ Cases_on ‘cmp’
      \\ simp [compile_cmp_def, asmTheory.word_cmp_def, exec_list_cons, exec_list_single, exec_def, num_stk_op_def,
               exec_widen_b2v]
      \\ TRY (simp [wordsTheory.WORD_GREATER_EQ, wordsTheory.WORD_NOT_LESS, wordsTheory.WORD_HIGHER_EQ,
                    wordsTheory.WORD_NOT_LOWER] \\ NO_TAC)
      \\ Cases_on ‘w && w' = 0w’ \\ simp [num_stk_op_def, exec_widen_b2v, widen_def, exec_def])
  (* Shift: Pancake shifts by under 64, which WebAssembly's mask keeps *)
  >- (rpt strip_tac \\ gvs [] \\ first_x_assum drule_all \\ strip_tac \\ first_x_assum drule_all \\ strip_tac \\ gvs []
      \\ ‘w2n w' < 64’ by (qpat_x_assum ‘word_sh _ _ _ = _’ mp_tac \\ rw [wordLangTheory.word_sh_def]
                            \\ Cases_on ‘w2n w' = 0’ \\ gvs [])
      \\ rpt strip_tac \\ simp [exec_list_append, exec_list_single]
      \\ Cases_on ‘sh’ \\ gvs [compile_sh_def, wordLangTheory.word_sh_def, exec_def, num_stk_op_def, shift_mask])
  (* a list *)
  >- (rpt strip_tac \\ gvs [] \\ first_x_assum drule_all \\ strip_tac \\ first_x_assum drule_all \\ strip_tac
      \\ gvs [] \\ qexists_tac ‘w :: ws’ \\ simp [])
QED
