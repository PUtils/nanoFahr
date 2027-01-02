(* Backend RV32 (docs/design/translator-rv32.md): what nftr-rv32 writes for a .nfb file, as functions for a program to run.

   The file is read as nftr reads it for Arm64. A program rv32_run_correct is not about is refused: one with an instruction the
   backend does not take yet, a memory under 8 bytes, or code too long for its jumps. The resident pairs are std_vp. nftr_thm:
   what it writes is the file's bytecode, then the words of rv32_img for the file's program. *)
Theory rv32Nftr
Ancestors
  list rich_list mlstring mlint regexp_compiler mlvector machine file ntl rv32Spec rv32Ops rv32Ins rv32Block rv32Run rv32Emit
Libs
  wordsLib blastLib intLib

val () = intLib.deprecate_int ();

Overload mfetch = ``machine$fetch``

(* ---- The resident pairs ---- *)

(* s0 and s1, a4 and a5, a6 and a7, then s2 to s11: the registers the code leaves to VM registers 0 to 7. *)
Definition std_vp_def:
  std_vp (j : num) : word5 # word5 =
    if j = 0 then (8w, 9w) else if j = 1 then (14w, 15w) else if j = 2 then (16w, 17w) else if j = 3 then (18w, 19w) else
    if j = 4 then (20w, 21w) else if j = 5 then (22w, 23w) else if j = 6 then (24w, 25w) else (26w, 27w)
End

Theorem std_vp_ok:
  vp_ok std_vp
Proof
  simp [vp_ok_def] >> rpt strip_tac >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7` by decide_tac >>
  TRY (`j' = 0 \/ j' = 1 \/ j' = 2 \/ j' = 3 \/ j' = 4 \/ j' = 5 \/ j' = 6 \/ j' = 7` by decide_tac) >>
  gvs [std_vp_def, pr_ok_def, fixed_def, dis_def]
QED

(* ---- What the backend takes ---- *)

Definition halt_ok_def:
  halt_ok ins <=> case ins of Halt a => a < 16 | _ => F
End

Theorem alu_has[local]:
  alu_body f <> NONE <=> ~(f = Cadd \/ f = Csub \/ f = Cmul)
Proof
  Cases_on `f` >> simp [alu_body_def]
QED

Theorem ok_ins_ml = REWRITE_RULE [alu_has] ok_ins_def;

Definition all_ok_def:
  all_ok ft n 0 = T /\
  all_ok ft n (SUC i) = (all_ok ft n i /\ case ft i of NONE => T | SOME ins => halt_ok ins \/ ok_ins n i ins)
End

Theorem all_ok_thm[local]:
  !k. all_ok ft n k <=> !i ins. i < k /\ ft i = SOME ins ==> halt_ok ins \/ ok_ins n i ins
Proof
  Induct >> simp [all_ok_def] >> eq_tac >> rpt strip_tac
  >- (Cases_on `i = k` >- gvs [] >> `i < k` by decide_tac >> metis_tac [])
  >- (`i < SUC k` by decide_tac >> metis_tac [])
  >> Cases_on `ft k` >> simp [] >> first_x_assum irule >> simp []
QED

Theorem ok_prog[local]:
  all_ok ft p.code_len p.code_len /\ 8 <= p.mem_size /\ (!i. i < p.code_len ==> ft i = mfetch p i) ==> prog_ok p
Proof
  rw [prog_ok_def, all_ok_thm] >> `halt_ok ins \/ ok_ins p.code_len i ins` by metis_tac [] >> simp [] >>
  Cases_on `ins` >> fs [halt_ok_def]
QED

(* ---- The code ---- *)

Definition img_nums_def:
  img_nums ft n = MAP (\i. w2n (rv32_enc i)) (f_img std_vp ft n)
End

Definition code_nums_def:
  code_nums ft n (m : num) =
    if m < 8 then INL (strlit "its memory is under 8 bytes")
    else if ~all_ok ft n n then INL (strlit "it has an instruction the RV32 backend does not take yet")
    else if ~(n < 4294967296) then INL (strlit "its code is too long")
    else let ws = img_nums ft n in
      if LENGTH ws < 262144 then INR ws else INL (strlit "its code is too long for RV32's jumps")
End

Theorem code_nums_thm[local]:
  code_nums ft p.code_len p.mem_size = INR ws /\ (!i. i < p.code_len ==> ft i = mfetch p i) ==>
  prog_ok p /\ p.code_len < 2 ** 32 /\ LENGTH (rv32_img std_vp p) < 2 ** 18 /\ MAP n2w ws = MAP rv32_enc (rv32_img std_vp p)
Proof
  simp [code_nums_def] >> rw [] >>
  `prog_ok p` by (irule ok_prog >> simp [] >> metis_tac []) >>
  `f_img std_vp ft p.code_len = rv32_img std_vp p` by (irule f_img_thm >> simp []) >>
  fs [img_nums_def, MAP_MAP_o, combinTheory.o_DEF] >> rewrite_tac [ETA_AX]
QED

(* ---- The file, as a string ---- *)

Definition bytes_def:
  bytes (s : mlstring) : word8 list = MAP (n2w o ORD) (explode s)
End

Definition b_at_def:
  b_at s i = if i < strlen s then ORD (strsub s i) else 0
End

Definition s32_def:
  s32 s i = b_at s i + 256 * b_at s (i + 1) + 65536 * b_at s (i + 2) + 16777216 * b_at s (i + 3)
End

Definition s64_def:
  s64 s i = s32 s i + 4294967296 * s32 s (i + 4)
End

Definition s_sorted_def:
  s_sorted s (k : num) 0 = T /\
  s_sorted s k (SUC n) = (s32 s (56 + 4 * k) < s32 s (56 + 4 * (k + 1)) /\ s_sorted s (k + 1) n)
End

(* parse, for a host that sets no limit and offers the f64 module: the code's length, its offset, the modules and the memory's
   size; or what is wrong. *)
Definition s_parse_def:
  s_parse s =
    let len = strlen s in
    if len < 56 then INL (strlit "it is too short for a header") else
    if s32 s 0 <> 1212237390 then INL (strlit "it is not an .nfb file") else
    if s32 s 4 <> 1 then INL (strlit "it has another version") else
    let n = s64 s 8 ; m = s64 s 16 ; c = s64 s 32 ; d = s64 s 40 ; ms = s64 s 48 in
    if m < d then INL (strlit "it has more data than memory") else
    if (len - 56) DIV 4 < c then INL (strlit "its length is not what its header says") else
    if (len - 56 - 4 * c) DIV 8 < n then INL (strlit "its length is not what its header says") else
    if d <> len - 56 - 4 * c - 8 * n then INL (strlit "its length is not what its header says") else
    if ~s_sorted s 0 (c - 1) then INL (strlit "its capabilities are not in order") else
    if 2 <= ms then INL (strlit "it needs a module other than f64") else
    INR (n, 56 + 4 * c, ms, m)
End

Definition s_fetch_def:
  s_fetch s (off : num) (ms : num) i =
    let a = off + 8 * i ; op = b_at s a in
      if op < 96 \/ (op < 128 /\ ms = 1) then decode op (b_at s (a + 1)) (b_at s (a + 2)) (b_at s (a + 3)) (n2w (s32 s (a + 4))) else NONE
End

(* The decoded program, kept in a vector. *)
Definition ft_of_def:
  ft_of v i = if i < length v then sub v i else NONE
End

Definition file_nums_def:
  file_nums s =
    case s_parse s of
    | INL e => INL e
    | INR (n, off, ms, m) => code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n m
End

(* The limits s_parse stands for. *)
Definition no_limits_def:
  no_limits = <| max_code := 2 ** 64 ; max_mem := 2 ** 64 ; max_io := 2 ** 64 ; max_caps := 2 ** 64 ; allow_modules := 1w |>
End

Theorem b_at_byte[local]:
  w2n (byte_at (bytes s) i) = b_at s i /\ LENGTH (bytes s) = strlen s /\ b_at s i < 256
Proof
  Cases_on `s` >> rw [b_at_def, byte_at_def, bytes_def, EL_MAP, strlen_def, strsub_def, explode_thm, stringTheory.ORD_BOUND]
QED

Theorem s32_le[local]:
  le32 (bytes s) i = s32 s i /\ s32 s i < 4294967296 /\ imm_of_bytes (byte_at (bytes s) i) (byte_at (bytes s) (i + 1)) (byte_at (bytes s) (i + 2))
     (byte_at (bytes s) (i + 3)) = n2w (s32 s i)
Proof
  `b_at s i < 256 /\ b_at s (i + 1) < 256 /\ b_at s (i + 2) < 256 /\ b_at s (i + 3) < 256` by simp [b_at_byte] >>
  simp [le32_def, imm_of_bytes_def, b_at_byte, s32_def]
QED

Theorem s64_le[local]:
  le64 (bytes s) i = s64 s i /\ s64 s i < 18446744073709551616
Proof
  mp_tac s32_le >> mp_tac (Q.INST [`i` |-> `i + 4`] s32_le) >> simp [le64_def, s64_def]
QED

Theorem s_sorted_thm[local]:
  !n k. sorted_from (bytes s) k n = s_sorted s k n
Proof
  Induct >> simp [sorted_from_def, s_sorted_def, cap_at_def, s32_le, header_bytes_def]
QED

Theorem modules_ok[local]:
  ms < 18446744073709551616 ==> ((n2w ms && 1w) <> (n2w ms : word64) <=> 2 <= ms)
Proof
  strip_tac >> `(n2w ms : word64) <+ 2w <=> ms < 2` by simp [wordsTheory.WORD_LO] >>
  `!x : word64. (x && 1w) = x <=> x <+ 2w` by (gen_tac >> BBLAST_TAC) >> simp []
QED

Theorem no_limits_fields[local]:
  no_limits.max_code = 18446744073709551616 /\ no_limits.max_mem = 18446744073709551616 /\
  no_limits.max_io = 18446744073709551616 /\ no_limits.max_caps = 18446744073709551616 /\ no_limits.allow_modules = 1w
Proof
  simp [no_limits_def]
QED

(* The same files as the machine's parse, and the same errors aside from their names. *)
Theorem s_parse_thm:
  case s_parse s of
  | INL e => ?x. parse no_limits (bytes s) = Rejected x
  | INR (n, off, ms, m) => ?im. parse no_limits (bytes s) = Accepted im /\ im.i_code_len = n /\ code_off im = off /\
                            im.i_modules = n2w ms /\ ms < 2 /\ im.i_mem_size = m
Proof
  `!i. ~(18446744073709551616 < s64 s i)` by (gen_tac >> mp_tac s64_le >> decide_tac) >>
  `(n2w (s64 s 48) && 1w) <> (n2w (s64 s 48) : word64) <=> 2 <= s64 s 48` by (irule modules_ok >> simp [s64_le]) >>
  assume_tac no_limits_fields >>
  rewrite_tac [s_parse_def, parse_def, header_bytes_def, magic_def, version_def, caps_sorted_def] >> simp_tac bool_ss [LET_THM] >>
  asm_rewrite_tac [b_at_byte, s32_le, s64_le, s_sorted_thm] >>
  rpt (IF_CASES_TAC >> asm_rewrite_tac [] >- simp []) >>
  simp [code_off_def, header_bytes_def]
QED

Theorem s_fetch_thm[local]:
  im.i_modules = n2w ms /\ ms < 2 ==> s_fetch s (code_off im) ms i = fetch (loaded_prog (bytes s) im) i
Proof
  strip_tac >>
  `word_bit 0 (n2w ms : word64) <=> ms = 1` by (`ms = 0 \/ ms = 1` by decide_tac >> simp []) >>
  `~word_bit 2 (n2w ms : word64)` by (`ms = 0 \/ ms = 1` by decide_tac >> simp []) >>
  simp [s_fetch_def, fetch_def, loaded_prog_def, module_on_def, b_at_byte] >>
  `!k. code_off im + (k + 8 * i) = code_off im + 8 * i + k` by decide_tac >>
  mp_tac (Q.INST [`i` |-> `code_off im + 8 * i + 4`] s32_le) >> simp [b_at_byte] >> strip_tac >>
  fs [b_at_byte, arithmeticTheory.ADD_CLAUSES]
QED

(* What nftr-rv32's numbers are: the words of rv32_run_correct, for the file's program, which it is about. *)
Theorem file_nums_words:
  file_nums s = INR ws ==>
  ?im. parse no_limits (bytes s) = Accepted im /\
       prog_ok (loaded_prog (bytes s) im) /\ im.i_code_len < 2 ** 32 /\
       LENGTH (rv32_img std_vp (loaded_prog (bytes s) im)) < 2 ** 18 /\
       MAP n2w ws = MAP rv32_enc (rv32_img std_vp (loaded_prog (bytes s) im))
Proof
  rw [file_nums_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >> fs [] >>
  strip_tac >> qexists_tac `im` >> simp [] >>
  `(loaded_prog (bytes s) im).code_len = y0 /\ (loaded_prog (bytes s) im).mem_size = y3` by simp [loaded_prog_def] >>
  mp_tac (Q.INST [`p` |-> `loaded_prog (bytes s) im`, `ft` |-> `ft_of (Vector (GENLIST (s_fetch s y1 y2) y0))`] code_nums_thm) >>
  impl_tac
  >- (asm_rewrite_tac [] >> rw [ft_of_def, length_def, sub_def] >> gvs [] >> irule s_fetch_thm >> simp [])
  >> strip_tac >> gvs []
QED

(* ---- The assembly ---- *)

Definition name_ok_def:
  name_ok (s : mlstring) <=>
    0 < strlen s /\ ~isDigit (strsub s 0) /\ EVERY (\c. isAlphaNum c \/ c = #"_") (explode s)
End

Definition line_def:
  line w = concat [strlit "\t.long "; num_to_str w; strlit "\n"]
End

Definition quad_def:
  quad w = concat [strlit "\t.quad "; num_to_str w; strlit "\n"]
End

Definition head_def:
  head =
    [strlit "/* Written by nftr-rv32: the bytecode, its length, its modules, a mark, and the RV32 function made from it. */\n";
     strlit "\t.section .note.GNU-stack,\"\",%progbits\n\t.text\n\t.p2align 3\n"]
End

(* The file's bytecode, as 32-bit words. *)
Definition code_words_def:
  code_words s (off : num) (n : num) = GENLIST (\i. s32 s (off + 4 * i)) (2 * n)
End

(* Just before the function: the bytecode's length in instructions, its modules, and the mark, which is "nftr-r32" as bytes. *)
Definition marks_def:
  marks name n ms = [quad n; quad ms; quad 3617360465227966062; strlit "\t.globl "; name; strlit "\n"; name; strlit ":\n"]
End

Definition nftr_def:
  nftr name s =
    if ~name_ok name then INL (strlit "nftr-rv32: the name must be a C identifier\n")
    else case s_parse s of
         | INL e => INL (concat [strlit "nftr-rv32: this file cannot be translated: "; e; strlit "\n"])
         | INR (n, off, ms, m) =>
             case code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n m of
             | INL e => INL (concat [strlit "nftr-rv32: this file cannot be translated: "; e; strlit "\n"])
             | INR ws => INR (head ++ MAP line (code_words s off n) ++ marks name n ms ++ MAP line ws)
End

(* What nftr-rv32 writes: the file's bytecode, length and modules, then the words of rv32_run_correct for the file's program. *)
Theorem nftr_thm:
  nftr name s = INR ls ==>
  ?im cs ws.
    parse no_limits (bytes s) = Accepted im /\
    ls = head ++ MAP line cs ++ marks name im.i_code_len (w2n im.i_modules) ++ MAP line ws /\
    LENGTH cs = 2 * im.i_code_len /\ (!i. i < LENGTH cs ==> EL i cs = le32 (bytes s) (code_off im + 4 * i)) /\
    prog_ok (loaded_prog (bytes s) im) /\ im.i_code_len < 2 ** 32 /\
    LENGTH (rv32_img std_vp (loaded_prog (bytes s) im)) < 2 ** 18 /\
    MAP n2w ws = MAP rv32_enc (rv32_img std_vp (loaded_prog (bytes s) im))
Proof
  strip_tac >> fs [nftr_def] >> Cases_on `name_ok name` >> fs [] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >>
  PairCases_on `y` >> rename1 `s_parse s = INR (n, off, ms, m)` >> fs [] >> strip_tac >>
  Cases_on `code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n m` >> fs [] >> rename1 `_ = INR ws` >>
  `file_nums s = INR ws` by simp [file_nums_def] >>
  drule file_nums_words >> strip_tac >> gvs [] >>
  qexistsl_tac [`code_words s (code_off im) im.i_code_len`, `ws`] >>
  simp [code_words_def, s32_le]
QED
