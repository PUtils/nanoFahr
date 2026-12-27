(* Backend MIPS64 (docs/design/translator-mips64.md): what nftr-mips64 writes for a .nfb file, as functions for a program to run.

   The file is read as nftr reads it for Arm64. Every program the file holds is taken: an instruction the blocks do not take
   natively goes to vm_step. nftr_thm: what it writes is the file's bytecode, as bytes, then the words of m64_words for the file's
   program, which m64_run_correct is about. MIPS64 is big-endian: the words are written as .long, and the bytecode and the mark,
   which the runtime compares byte for byte, as bytes. *)
Theory m64Nftr
Ancestors
  list rich_list mlstring mlint regexp_compiler mlvector machine file ntl m64Step m64Ops m64Data m64Ins m64Block m64Code m64Run
  m64Emit
Libs
  wordsLib blastLib intLib

val () = intLib.deprecate_int ();

Overload mfetch = ``machine$fetch``

(* ---- The code ---- *)

Definition img_nums_def:
  img_nums ft n = MAP w2n (f_words ft n)
End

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
    | INR (n, off, ms, m) => INR (img_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n)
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

(* What nftr-mips64's numbers are: the words of m64_run_correct, for the file's program. *)
Theorem file_nums_words:
  file_nums s = INR ws ==>
  ?im. parse no_limits (bytes s) = Accepted im /\ MAP n2w ws = m64_words (loaded_prog (bytes s) im)
Proof
  rw [file_nums_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >> fs [] >>
  strip_tac >> qexists_tac `im` >> simp [] >>
  `(loaded_prog (bytes s) im).code_len = y0` by simp [loaded_prog_def] >>
  `f_words (ft_of (Vector (GENLIST (s_fetch s y1 y2) y0))) y0 = m64_words (loaded_prog (bytes s) im)`
    by (irule f_words_thm >> rw [ft_of_def, length_def, sub_def] >> gvs [] >> irule s_fetch_thm >> simp []) >>
  gvs [img_nums_def, MAP_MAP_o, combinTheory.o_DEF]
QED

(* ---- The assembly ---- *)

Definition name_ok_def:
  name_ok (s : mlstring) <=>
    0 < strlen s /\ ~isDigit (strsub s 0) /\ EVERY (\c. isAlphaNum c \/ c = #"_") (explode s)
End

Definition line_def:
  line w = concat [strlit "\t.long "; num_to_str w; strlit "\n"]
End

Definition bline_def:
  bline b = concat [strlit "\t.byte "; num_to_str b; strlit "\n"]
End

Definition quad_def:
  quad w = concat [strlit "\t.quad "; num_to_str w; strlit "\n"]
End

Definition head_def:
  head =
    [strlit "/* Written by nftr-mips64: the bytecode, its length, its modules, a mark, and the MIPS64 function made from it. */\n";
     strlit "\t.section .note.GNU-stack,\"\",%progbits\n\t.text\n\t.p2align 3\n"]
End

(* The file's bytecode, as bytes. *)
Definition code_bytes_def:
  code_bytes s (off : num) (n : num) = GENLIST (\i. b_at s (off + i)) (8 * n)
End

(* Just before the function: the bytecode's length in instructions and its modules, in the machine's order as the runtime reads
   them, and the mark "nftr-m64", as bytes. *)
Definition marks_def:
  marks name n ms = [quad n; quad ms; strlit "\t.ascii \"nftr-m64\"\n"; strlit "\t.globl "; name; strlit "\n"; name; strlit ":\n"]
End

Definition nftr_def:
  nftr name s =
    if ~name_ok name then INL (strlit "nftr-mips64: the name must be a C identifier\n")
    else case s_parse s of
         | INL e => INL (concat [strlit "nftr-mips64: this file cannot be translated: "; e; strlit "\n"])
         | INR (n, off, ms, m) =>
             INR (head ++ MAP bline (code_bytes s off n) ++ marks name n ms ++
                  MAP line (img_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n))
End

(* What nftr-mips64 writes: the file's bytecode, length and modules, then the words of m64_run_correct for the file's program. *)
Theorem nftr_thm:
  nftr name s = INR ls ==>
  ?im cs ws.
    parse no_limits (bytes s) = Accepted im /\
    ls = head ++ MAP bline cs ++ marks name im.i_code_len (w2n im.i_modules) ++ MAP line ws /\
    LENGTH cs = 8 * im.i_code_len /\ (!i. i < LENGTH cs ==> EL i cs = w2n (byte_at (bytes s) (code_off im + i))) /\
    MAP n2w ws = m64_words (loaded_prog (bytes s) im)
Proof
  strip_tac >> fs [nftr_def] >> Cases_on `name_ok name` >> fs [] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >>
  PairCases_on `y` >> rename1 `s_parse s = INR (n, off, ms, m)` >> fs [] >> strip_tac >>
  qabbrev_tac `ws = img_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n` >>
  `file_nums s = INR ws` by simp [file_nums_def, Abbr `ws`] >>
  drule file_nums_words >> strip_tac >> gvs [] >>
  qexistsl_tac [`code_bytes s (code_off im) im.i_code_len`, `ws`] >>
  simp [code_bytes_def, b_at_byte]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("nftr_thm", nftr_thm)];
