(* The semantics made to run, for semantics.py: its operations are relations and Hilbert choices, and here each is proved equal to a form
   EVAL can compute. run_wasm is exec_list on a whole small module, with a host whose one import, h, is test_oracle. *)
Theory wasmEval
Ancestors
  wasmLang wasm_sem_common ancillaryOps wasmSem ffi byte mlstring
Libs
  preamble wordsLib blastLib

Theorem set_byte_8:
  set_byte a b (w:word8) be = b
Proof
  Cases_on ‘be’ \\ simp [set_byte_def, byte_index_def, word_slice_alt_def] \\ BBLAST_TAC
QED

Theorem set_byte_16:
  set_byte a b (w:word16) F = if w2n a MOD 2 = 0 then (w && 0xFF00w) || w2w b else (w && 0xFFw) || (w2w b << 8)
Proof
  ‘w2n a MOD 2 = 0 ∨ w2n a MOD 2 = 1’ by (‘w2n a MOD 2 < 2’ by simp [] \\ decide_tac)
  \\ simp [set_byte_def, byte_index_def, word_slice_alt_def] \\ BBLAST_TAC
QED

Theorem NONE_iff:
  (x = NONE) ⇔ ∀y. x ≠ SOME y
Proof
  Cases_on ‘x’ \\ simp []
QED

Definition if_ok_def:
  if_ok f (v, b) = if b then SOME (f v) else NONE
End

Theorem do_ld_eval:
  do_ld i (Load Int W32 ofs a) m = if_ok I32 (load 4 i ofs m) ∧
  do_ld i (Load Int W64 ofs a) m = if_ok I64 (load 8 i ofs m) ∧
  do_ld i (LoadNarrow I8x16 s W32 ofs a) m = if_ok (λv:word8. I32 (sext s v)) (load 1 i ofs m) ∧
  do_ld i (LoadNarrow I16x8 s W32 ofs a) m = if_ok (λv:word16. I32 (sext s v)) (load 2 i ofs m) ∧
  do_ld i (LoadNarrow I8x16 s W64 ofs a) m = if_ok (λv:word8. I64 (sext s v)) (load 1 i ofs m) ∧
  do_ld i (LoadNarrow I16x8 s W64 ofs a) m = if_ok (λv:word16. I64 (sext s v)) (load 2 i ofs m) ∧
  do_ld i (LoadNarrow32 s ofs a) m = if_ok (λv:word32. I64 (sext s v)) (load 4 i ofs m)
Proof
  rpt conj_tac \\ qmatch_goalsub_abbrev_tac ‘if_ok _ ld’ \\ Cases_on ‘ld’ \\ rename1 ‘(v, b)’ \\ Cases_on ‘b’
  \\ gvs [if_ok_def, markerTheory.Abbrev_def, NONE_iff, do_ld_thm] \\ simp [Once load_op_rel_cases]
  \\ pop_assum (assume_tac o SYM) \\ simp []
QED

Theorem do_st_eval:
  do_st (I32 x) i (Store Int W32 ofs a) m = if_ok I (store x i ofs m) ∧
  do_st (I64 y) i (Store Int W64 ofs a) m = if_ok I (store y i ofs m) ∧
  do_st (I32 x) i (StoreNarrow I8x16 W32 ofs a) m = if_ok I (store (w2w x : word8) i ofs m) ∧
  do_st (I32 x) i (StoreNarrow I16x8 W32 ofs a) m = if_ok I (store (w2w x : word16) i ofs m) ∧
  do_st (I64 y) i (StoreNarrow I8x16 W64 ofs a) m = if_ok I (store (w2w y : word8) i ofs m) ∧
  do_st (I64 y) i (StoreNarrow I16x8 W64 ofs a) m = if_ok I (store (w2w y : word16) i ofs m) ∧
  do_st (I64 y) i (StoreNarrow32 ofs a) m = if_ok I (store (w2w y : word32) i ofs m)
Proof
  rpt conj_tac \\ qmatch_goalsub_abbrev_tac ‘if_ok _ st’ \\ Cases_on ‘st’ \\ rename1 ‘(v, b)’ \\ Cases_on ‘b’
  \\ gvs [if_ok_def, markerTheory.Abbrev_def, NONE_iff, do_st_thm] \\ simp [Once store_op_rel_cases]
  \\ pop_assum (assume_tac o SYM) \\ simp []
QED

Theorem do_div_eval:
  do_bin (Div_ Unsigned W32) (I32 n) (I32 d) = (if d = 0w then NONE else SOME (I32 (n // d))) ∧
  do_bin (Rem_ Unsigned W32) (I32 n) (I32 d) = (if d = 0w then NONE else SOME (I32 (word_mod n d))) ∧
  do_bin (Div_ Signed W32) (I32 n) (I32 d) = (if d = 0w ∨ n = INT_MINw ∧ d = -1w then NONE else SOME (I32 (n / d))) ∧
  do_bin (Rem_ Signed W32) (I32 n) (I32 d) = (if d = 0w then NONE else SOME (I32 (word_rem n d))) ∧
  do_bin (Div_ Unsigned W64) (I64 p) (I64 q) = (if q = 0w then NONE else SOME (I64 (p // q))) ∧
  do_bin (Rem_ Unsigned W64) (I64 p) (I64 q) = (if q = 0w then NONE else SOME (I64 (word_mod p q))) ∧
  do_bin (Div_ Signed W64) (I64 p) (I64 q) = (if q = 0w ∨ p = INT_MINw ∧ q = -1w then NONE else SOME (I64 (p / q))) ∧
  do_bin (Rem_ Signed W64) (I64 p) (I64 q) = (if q = 0w then NONE else SOME (I64 (word_rem p q)))
Proof
  rpt conj_tac \\ IF_CASES_TAC \\ full_simp_tac std_ss [NONE_iff, do_bin_thm] \\ simp [Once b_op_rel_cases] \\ gvs []
QED

(* The host: it ends the program if its first array starts with 7, and otherwise adds that array's length and sum to each byte of the second. *)
Definition test_oracle_def:
  test_oracle (name:ffiname) (st:num) conf bytes =
    case conf of
    | b::_ => if b = 7w then Oracle_final FFI_failed
              else Oracle_return (st + 1) (MAP (λx. x + n2w (LENGTH conf) + FOLDL $+ 0w conf) bytes)
    | [] => Oracle_return (st + 1) bytes
End

Definition val_num_def:
  val_num (I32 w) = (32n, w2n w) ∧ val_num (I64 w) = (64, w2n w)
End

Definition res_num_def:
  res_num RNormal = 0n ∧ res_num RTrap = 1 ∧ res_num (RFinal _) = 2 ∧ res_num RInvalid = 3 ∧ res_num RTimeout = 4 ∧
  res_num RReturn = 5 ∧ res_num (RBreak _) = 6 ∧ res_num RHalt = 7
End

Definition run_wasm_def:
  run_wasm ts fs gs (mem:num list) prog =
    let (r, s) = exec_list prog
          <| clock := 100000; stack := []; locals := []; globals := gs; memory := MAP n2w mem; types := ts; funcs := fs;
             func_table := []; imports := [«h»]; ffi := <| oracle := test_oracle; ffi_state := 0; io_events := [] |> |>
    in (res_num r, MAP val_num s.stack, MAP val_num s.globals, MAP w2n s.memory, s.ffi.ffi_state)
End
