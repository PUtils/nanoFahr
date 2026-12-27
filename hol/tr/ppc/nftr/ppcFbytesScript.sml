(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): what nftr-ppc writes for a .nfb file, as functions of the file.

   The functions take the program as its instructions (ft) and its length, not as a prog, and compute where the blocks start once,
   from their lengths; f_bytes_thm says they give ppc_bytes. s_parse reads the header as the machine's parse does. *)
Theory ppcFbytes
Ancestors
  list rich_list mlstring mlvector machine file ppcEnc ppcBlock ppcCode ppcRun ppcEmit
Libs
  wordsLib blastLib

(* ---- A block, from the instructions ---- *)

Definition f_block_def:
  f_block ft n loc h (i : num) =
    case ft i of
    | SOME ins =>
        if nat_ok n i ins then
          let c = ins_code loc n (h + 6) i ins in fuel_code 1 h (h + 6 + LENGTH c) ++ c ++ stub 28 (h + 6 + LENGTH c) i
        else stub 28 h i
    | NONE => stub 28 h i
End

(* An instruction's code reads where blocks start only at pcs up to the code's length. *)
Theorem ins_cong[local]:
  nat_ok n i ins /\ (!t. t <= n ==> l t = l' t) ==> ins_code l n h i ins = ins_code l' n h i ins
Proof
  Cases_on `ins` >> simp [nat_ok_def, ins_code_def]
QED

Theorem f_block_eq[local]:
  ft i = machine$fetch p i /\ (!t. t <= p.code_len ==> l t = l' t) ==> f_block ft p.code_len l h i = block l' 28 p h i
Proof
  strip_tac >> simp [f_block_def, block_def] >> Cases_on `machine$fetch p i` >> simp [] >>
  rw [] >> `ins_code l p.code_len (h + 6) i x = ins_code l' p.code_len (h + 6) i x` by (irule ins_cong >> simp [] >> metis_tac []) >> simp []
QED

(* ---- The function ---- *)

(* Where each block starts, and where the last ends. *)
Definition loc_list_def:
  loc_list (a : num) [] = [a] /\
  loc_list a (x :: xs) = a :: loc_list (a + x) xs
End

Definition loc_at_def:
  loc_at lv t = if t < length lv then sub lv t else 0n
End

Definition f_words_def:
  f_words ft n =
    let bl = GENLIST (\i. LENGTH (f_block ft n (K 0) 0 i)) n ;
        l = loc_at (Vector (loc_list (37 + n) bl)) in
      if l n < 2 ** 23 then
        MAP enc (shared n (l n)) ++ GENLIST (\i. n2w (4 * (l i - 3))) n ++ FLAT (GENLIST (\i. MAP enc (f_block ft n l (l i) i)) n)
      else MAP enc (shared 0 37)
End

Definition f_bytes_def:
  f_bytes ft n = FLAT (MAP be4 (pro_words ++ f_words ft n ++ epi_words))
End

Theorem loc_list_len[local]:
  !xs a. LENGTH (loc_list a xs) = LENGTH xs + 1
Proof
  Induct >> simp [loc_list_def]
QED

Theorem loc_list_el[local]:
  !xs a i. i <= LENGTH xs ==> EL i (loc_list a xs) = a + SUM (TAKE i xs)
Proof
  Induct >> simp [loc_list_def] >> rpt strip_tac >> Cases_on `i` >> fs []
QED

(* The words are ppc_words, and the bytes ppc_bytes. *)
Theorem f_words_thm:
  n = p.code_len /\ (!i. i < n ==> ft i = machine$fetch p i) ==> f_words ft n = ppc_words p
Proof
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  rewrite_tac [f_words_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `Vector (loc_list _ bl)` >>
  `bl = GENLIST (blen p) p.code_len`
    by (qunabbrev_tac `bl` >> irule GENLIST_CONG >> simp [blen_def] >> rpt strip_tac >>
        AP_TERM_TAC >> irule f_block_eq >> simp []) >>
  `!t. t <= p.code_len ==> loc_at (Vector (loc_list (37 + p.code_len) bl)) t = loc p t`
    by (rpt strip_tac >> asm_simp_tac std_ss [loc_at_def, length_def, sub_def, loc_list_len, LENGTH_GENLIST] >>
        `t < p.code_len + 1` by decide_tac >> asm_simp_tac std_ss [loc_list_el, LENGTH_GENLIST, loc_def] >>
        `MIN t p.code_len = t` by simp [arithmeticTheory.MIN_DEF] >> simp [TAKE_GENLIST]) >>
  qabbrev_tac `l = loc_at (Vector (loc_list (37 + p.code_len) bl))` >>
  `l p.code_len = loc p p.code_len` by simp [] >>
  simp [ppc_words_def, fits_def] >> rw [] >>
  `GENLIST (\i. n2w (4 * (l i - 3))) p.code_len = GENLIST (tab p) p.code_len`
    by (irule GENLIST_CONG >> simp [tab_def]) >>
  `GENLIST (\i. MAP enc (f_block ft p.code_len l (l i) i)) p.code_len = GENLIST (blk_words p) p.code_len`
    by (irule GENLIST_CONG >> simp [blk_words_def] >> rpt strip_tac >> AP_TERM_TAC >> irule f_block_eq >> simp []) >>
  simp []
QED

Theorem f_bytes_thm:
  n = p.code_len /\ (!i. i < n ==> ft i = machine$fetch p i) ==> f_bytes ft n = ppc_bytes p
Proof
  strip_tac >> drule_all f_words_thm >> simp [f_bytes_def, ppc_bytes_def]
QED

(* ---- The file, as a string ---- *)

Definition sbytes_def:
  sbytes (s : mlstring) : word8 list = MAP (n2w o ORD) (explode s)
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

Definition ft_of_def:
  ft_of v i = if i < length v then sub v i else NONE
End

Definition no_limits_def:
  no_limits = <| max_code := 2 ** 64 ; max_mem := 2 ** 64 ; max_io := 2 ** 64 ; max_caps := 2 ** 64 ; allow_modules := 1w |>
End

Theorem b_at_byte[local]:
  w2n (byte_at (sbytes s) i) = b_at s i /\ LENGTH (sbytes s) = strlen s /\ b_at s i < 256
Proof
  Cases_on `s` >> rw [b_at_def, byte_at_def, sbytes_def, EL_MAP, strlen_def, strsub_def, explode_thm, stringTheory.ORD_BOUND]
QED

Theorem s32_le[local]:
  le32 (sbytes s) i = s32 s i /\ s32 s i < 4294967296 /\
  imm_of_bytes (byte_at (sbytes s) i) (byte_at (sbytes s) (i + 1)) (byte_at (sbytes s) (i + 2)) (byte_at (sbytes s) (i + 3)) =
    n2w (s32 s i)
Proof
  `b_at s i < 256 /\ b_at s (i + 1) < 256 /\ b_at s (i + 2) < 256 /\ b_at s (i + 3) < 256` by simp [b_at_byte] >>
  simp [le32_def, imm_of_bytes_def, b_at_byte, s32_def]
QED

Theorem s64_le[local]:
  le64 (sbytes s) i = s64 s i /\ s64 s i < 18446744073709551616
Proof
  mp_tac s32_le >> mp_tac (Q.INST [`i` |-> `i + 4`] s32_le) >> simp [le64_def, s64_def]
QED

Theorem s_sorted_thm[local]:
  !n k. sorted_from (sbytes s) k n = s_sorted s k n
Proof
  Induct >> simp [sorted_from_def, s_sorted_def, cap_at_def, s32_le, header_bytes_def]
QED

Theorem modules_ok[local]:
  ms < 18446744073709551616 ==> ((n2w ms && 1w) <> (n2w ms : word64) <=> 2 <= ms)
Proof
  strip_tac >> `(n2w ms : word64) <+ 2w <=> ms < 2` by simp [wordsTheory.WORD_LO] >>
  `!x : word64. (x && 1w) = x <=> x <+ 2w` by (gen_tac >> BBLAST_TAC) >> simp []
QED

(* The same files as the machine's parse, and the same errors aside from their names. *)
Theorem s_parse_thm:
  case s_parse s of
  | INL e => ?x. parse no_limits (sbytes s) = Rejected x
  | INR (n, off, ms, m) =>
      ?im. parse no_limits (sbytes s) = Accepted im /\ im.i_code_len = n /\ code_off im = off /\ im.i_modules = n2w ms /\ ms < 2 /\
           im.i_mem_size = m
Proof
  `!i. ~(18446744073709551616 < s64 s i)` by (gen_tac >> mp_tac s64_le >> decide_tac) >>
  `(n2w (s64 s 48) && 1w) <> (n2w (s64 s 48) : word64) <=> 2 <= s64 s 48` by (irule modules_ok >> simp [s64_le]) >>
  `no_limits.max_code = 18446744073709551616 /\ no_limits.max_mem = 18446744073709551616 /\ no_limits.max_io = 18446744073709551616 /\
   no_limits.max_caps = 18446744073709551616 /\ no_limits.allow_modules = 1w` by simp [no_limits_def] >>
  rewrite_tac [s_parse_def, parse_def, header_bytes_def, magic_def, version_def, caps_sorted_def] >> simp_tac bool_ss [LET_THM] >>
  asm_rewrite_tac [b_at_byte, s32_le, s64_le, s_sorted_thm] >>
  rpt (IF_CASES_TAC >> asm_rewrite_tac [] >- simp []) >>
  simp [code_off_def, header_bytes_def]
QED

Theorem s_fetch_thm:
  im.i_modules = n2w ms /\ ms < 2 ==> s_fetch s (code_off im) ms i = machine$fetch (loaded_prog (sbytes s) im) i
Proof
  strip_tac >>
  `word_bit 0 (n2w ms : word64) <=> ms = 1` by (`ms = 0 \/ ms = 1` by decide_tac >> simp []) >>
  `~word_bit 2 (n2w ms : word64)` by (`ms = 0 \/ ms = 1` by decide_tac >> simp []) >>
  simp [s_fetch_def, machineTheory.fetch_def, loaded_prog_def, module_on_def, b_at_byte] >>
  `!k. code_off im + (k + 8 * i) = code_off im + 8 * i + k` by decide_tac >>
  mp_tac (Q.INST [`i` |-> `code_off im + 8 * i + 4`] s32_le) >> simp [b_at_byte] >> strip_tac >>
  fs [b_at_byte, arithmeticTheory.ADD_CLAUSES]
QED

(* ---- The output ---- *)

Definition out_bytes_def:
  out_bytes (bs : word8 list) = implode (MAP (\b. CHR (w2n b)) bs)
End

Theorem sbytes_out:
  sbytes (out_bytes bs) = bs
Proof
  simp [sbytes_def, out_bytes_def, MAP_MAP_o, combinTheory.o_DEF] >>
  `!b : word8. w2n b < 256` by (gen_tac >> mp_tac (INST_TYPE [alpha |-> ``:8``] wordsTheory.w2n_lt) >> simp []) >>
  simp [stringTheory.ORD_CHR_RWT] >> Induct_on `bs` >> simp []
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
