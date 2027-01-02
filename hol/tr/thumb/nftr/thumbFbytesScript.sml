(* Backend T (docs/design/translator-thumb.md): what nftr-thumb writes for a .nfb file, as functions of the file.

   The functions take the program as its instructions (ft) and its length, not as a prog, and the block starts as a vector;
   f_bytes_thm says they give thumb_bytes. s_parse reads the header as the machine's parse does. *)
Theory thumbFbytes
Ancestors
  list rich_list mlstring mlvector machine file ntl thumbStep thumbLower thumbJump thumbExit thumbBlock thumbRun thumbStack
  thumbCall thumbEmit
Libs
  wordsLib blastLib

(* ---- A block, from the instructions ---- *)

Definition f_tblock_def:
  f_tblock loc x tb ft n i =
    case ft i of
    | SOME ins => if ok_t n i ins then tblk loc x tb n (loc i) i ins else hand_to (loc i) i x
    | NONE => hand_to (loc i) i x
End

Theorem f_tblock_eq[local]:
  (!j. j < p.code_len ==> ft j = machine$fetch p j) /\ i < p.code_len ==>
  f_tblock loc x tb ft p.code_len i = tblock loc x tb p i
Proof
  rw [f_tblock_def, tblock_def]
QED

(* A block reads where the blocks start only up to the end of the code. *)
Theorem tblock_cong[local]:
  (!t. t <= p.code_len ==> loc t = loc' t) /\ i < p.code_len ==> tblock loc x tb p i = tblock loc' x tb p i
Proof
  strip_tac >> simp_tac std_ss [tblock_def] >> Cases_on `machine$fetch p i` >> asm_simp_tac arith_ss [hand_to_def] >>
  rename1 `SOME ins` >> Cases_on `ok_t p.code_len i ins` >> asm_simp_tac arith_ss [hand_to_def] >>
  Cases_on `ins` >> fs [ok_t_def] >> asm_simp_tac (srw_ss() ++ ARITH_ss) [tblk_def]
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

Definition f_hws_def:
  f_hws ft n =
    let bl = GENLIST (\i. LENGTH (f_tblock (K 0) 0 0 ft n i)) n ;
        lv = Vector (loc_list (54 + 4 * n) bl) in
      shared n ++ FLAT (GENLIST (\j. tab_ent (n2w (2 * loc_at lv j) - n2w (2 * 54 + 8 * j + 6))) n) ++
      FLAT (GENLIST (\i. MAP tenc (f_tblock (loc_at lv) 39 54 ft n i)) n)
End

Definition f_bytes_def:
  f_bytes ft n = FLAT (MAP (\h : word16. [(7 >< 0) h; (15 >< 8) h] : word8 list) (f_hws ft n))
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

(* The bytes are thumb_bytes. *)
Theorem f_bytes_thm:
  n = p.code_len /\ (!i. i < n ==> ft i = machine$fetch p i) ==> f_bytes ft n = thumb_bytes p
Proof
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  rewrite_tac [f_bytes_def, thumb_bytes_def, f_hws_def, thumb_hws_def, tab_hws_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `Vector (loc_list _ bl)` >>
  `bl = GENLIST (blen p) p.code_len`
    by (qunabbrev_tac `bl` >> irule GENLIST_CONG >> simp [blen_def] >> rpt strip_tac >>
        `(\t : num. 0n) = K 0` by simp [FUN_EQ_THM] >> simp [f_tblock_eq]) >>
  `!t. t <= p.code_len ==> loc_at (Vector (loc_list (54 + 4 * p.code_len) bl)) t = tloc p t`
    by (rpt strip_tac >> asm_simp_tac std_ss [loc_at_def, length_def, sub_def, loc_list_len, LENGTH_GENLIST] >>
        `t < p.code_len + 1` by decide_tac >> asm_simp_tac std_ss [loc_list_el, LENGTH_GENLIST, tloc_def] >>
        `MIN t p.code_len = t` by simp [arithmeticTheory.MIN_DEF] >> simp [TAKE_GENLIST]) >>
  qabbrev_tac `l = loc_at (Vector (loc_list (54 + 4 * p.code_len) bl))` >>
  `!j. j < p.code_len ==> l j = tloc p j` by (rpt strip_tac >> qunabbrev_tac `l` >> first_x_assum irule >> decide_tac) >>
  `!i. i < p.code_len ==> f_tblock l 39 54 ft p.code_len i = tblock (tloc p) 39 54 p i`
    by (rpt strip_tac >> `f_tblock l 39 54 ft p.code_len i = tblock l 39 54 p i` by simp [f_tblock_eq] >>
        pop_assum SUBST1_TAC >> irule tblock_cong >> qunabbrev_tac `l` >> simp []) >>
  `GENLIST (\j. tab_ent (n2w (2 * l j) - n2w (2 * 54 + 8 * j + 6))) p.code_len =
   GENLIST (\j. tab_ent (n2w (2 * tloc p j) - n2w (2 * 54 + 8 * j + 6))) p.code_len`
    by (irule GENLIST_CONG >> rpt strip_tac >> simp []) >>
  `GENLIST (\i. MAP tenc (f_tblock l 39 54 ft p.code_len i)) p.code_len =
   GENLIST (\i. MAP tenc (tblock (tloc p) 39 54 p i)) p.code_len`
    by (irule GENLIST_CONG >> rpt strip_tac >> simp []) >>
  asm_rewrite_tac []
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

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("f_bytes_thm", f_bytes_thm), ("s_parse_thm", s_parse_thm)];
