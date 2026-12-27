(* NTL to IA-32 (docs/design/translator-ia32.md): what nftr-ia32 writes for a .nfb file, as functions for a program to run.

   The functions take the program as its instructions (ft) and its length, not as a prog, and the layout as a vector of block starts;
   f_image_thm says they give ia32_image. nftr_thm: for a file the machine's parse accepts, nftr's output is the bytes of ia32_image
   for the file's program, the code ia32_run_correct is about with its jr table after it. *)
Theory ia32Nftr
Ancestors
  list rich_list mlstring mlvector bit_list machine file ntl ia32Ins ia32Ops ia32Data ia32Check ia32Block ia32Func ia32Main ia32Emit
Libs
  wordsLib blastLib

(* ---- Forms for the translator, without sw2sw and word_msb ---- *)

Theorem li_code_asr:
  li_code a imm = [MovI EAX imm; St (lo a) EAX; MovI EAX (imm >> 31); St (hi a) EAX]
Proof
  simp [li_code_def] >> BBLAST_TAC
QED

Theorem sx_asr:
  sx imm = imm >> 31
Proof
  simp [sx_def] >> IF_CASES_TAC >> pop_assum mp_tac >> BBLAST_TAC
QED

(* ---- A block, from the instructions ---- *)

Definition f_exit_def:
  f_exit (i : num) ins =
    case ins of
    | Halt a => XHalt a i
    | Jmp t => XGoto t i
    | Bnz a t => XBranch a t (i + 1) i
    | Jal a t => XGoto t i
    | Jr a => XJump a i
    | _ => XGoto (i + 1) i
End

Theorem f_exit_thm[local]:
  f_exit i ins = SND (tr_instr i ins)
Proof
  Cases_on `ins` >> simp [f_exit_def, tr_instr_def]
QED

(* ins_code, without THE. *)
Definition f_ins_def:
  f_ins h c i ins =
    case ins of
    | Li a imm => li_code a imm
    | Mov a b => mov_code a b
    | Ext f a b => ext_code f a b
    | Alu f a b c' => (case alu_code f a b c' of SOME x => x | NONE => [])
    | Sel a b c' d => sel_code a b c' d
    | Load wd a b imm =>
        check_hi b imm (n2w c - n2w (h + 24)) ++ check_lo wd (n2w c - n2w (h + 24 + LENGTH (bytes (check_lo wd 0w)))) ++
        load_code wd a b imm
    | Store wd a b imm =>
        check_hi b imm (n2w c - n2w (h + 24)) ++ check_lo wd (n2w c - n2w (h + 24 + LENGTH (bytes (check_lo wd 0w)))) ++
        store_code wd a b imm
    | Jal a t => li_code a (n2w (i + 1))
    | _ => []
End

Theorem f_ins_thm[local]:
  ok_ins n i ins ==> !h c. f_ins h c i ins = ins_code h c i ins
Proof
  Cases_on `ins` >> simp [f_ins_def, ins_code_def, ok_ins_def] >> strip_tac >> BasicProvers.EVERY_CASE_TAC >> fs []
QED

Definition f_block_def:
  f_block l hp jp ft n h i =
    case ft i of
    | SOME ins =>
        if ok_ins n i ins then
          let x = f_exit i ins in
          let h2 = h + 22 + LENGTH (bytes (f_ins 0 0 i ins)) in
          let c = h2 + LENGTH (bytes (exit_code l jp n 0 0 x)) in
            charge_code 1 (n2w c - n2w (h + 22)) ++ f_ins (h + 22) c i ins ++ exit_code l jp n h2 c x ++ stub hp c i
        else hand_code hp h i
    | NONE => hand_code hp h i
End

Theorem f_block_eq[local]:
  ft i = machine$fetch p i ==> f_block l hp jp ft p.code_len h i = block l hp jp p h i
Proof
  strip_tac >> simp [f_block_def, block_def] >> Cases_on `machine$fetch p i` >> simp [] >>
  IF_CASES_TAC >> simp [f_exit_thm] >> imp_res_tac f_ins_thm >> simp []
QED

(* A block reads the layout only at pcs below the code's length. *)
Theorem exit_cong[local]:
  ok_ins n i ins /\ (!t. t < n ==> l1 t = l2 t) ==>
  !h c. exit_code l1 jp n h c (SND (tr_instr i ins)) = exit_code l2 jp n h c (SND (tr_instr i ins))
Proof
  strip_tac >> Cases_on `ins` >> fs [ok_ins_def, tr_instr_def, exit_code_def]
QED

Theorem block_cong[local]:
  (!t. t < p.code_len ==> l1 t = l2 t) ==> block l1 hp jp p h i = block l2 hp jp p h i
Proof
  strip_tac >> simp [block_def] >> Cases_on `machine$fetch p i` >> simp [] >> IF_CASES_TAC >> simp [] >>
  drule_all exit_cong >> simp []
QED

(* ---- The image ---- *)

(* Where each block starts, and where the last ends. *)
Definition loc_list_def:
  loc_list (a : num) [] = [a] /\
  loc_list a (x :: xs) = a :: loc_list (a + x) xs
End

Definition loc_at_def:
  loc_at lv t = if t < length lv then sub lv t else 0n
End

Definition f_image_def:
  f_image ft n =
    let bl = GENLIST (\i. LENGTH (bytes (f_block (\t. 0) 0 0 ft n 0 i))) n ;
        lv = Vector (loc_list 92 bl) in
      bytes (entry_code ++ (res_code 0 n (loc_at lv n) 68 ++ jp_code (loc_at lv n + 11) ++ hp_code ++ call_code ++ ret_code 0 81) ++
             FLAT (GENLIST (\i. f_block (loc_at lv) 57 42 ft n (loc_at lv i) i) n) ++ leave_code) ++
      FLAT (GENLIST (\i. imm_bytes (n2w (loc_at lv i))) n)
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

Theorem word2bytes_imm[local]:
  word2bytes 4 (w : word32) = imm_bytes w
Proof
  rewrite_tac [word2bytes_4, imm_bytes_def, listTheory.CONS_11] >> rpt conj_tac >> BBLAST_TAC
QED

(* The bytes are ia32_image. *)
Theorem f_image_thm:
  n = p.code_len /\ (!i. i < n ==> ft i = machine$fetch p i) ==> f_image ft n = ia32_image p
Proof
  strip_tac >> qpat_x_assum `n = _` SUBST_ALL_TAC >>
  rewrite_tac [f_image_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `Vector (loc_list _ bl)` >> qabbrev_tac `lv = Vector (loc_list 92 bl)` >>
  `bl = GENLIST (blen p) p.code_len`
    by (qunabbrev_tac `bl` >> irule GENLIST_CONG >> simp [blen_def] >> rpt strip_tac >>
        `(\t : num. 0n) = K 0` by simp [FUN_EQ_THM] >> pop_assum SUBST1_TAC >> simp [f_block_eq]) >>
  `!t. t <= p.code_len ==> loc_at lv t = loc p t`
    by (rpt strip_tac >> `t < p.code_len + 1` by decide_tac >>
        qunabbrev_tac `lv` >> asm_simp_tac std_ss [loc_at_def, length_def, sub_def, loc_list_len, loc_list_el, LENGTH_GENLIST, loc_def] >>
        `MIN t p.code_len = t` by simp [arithmeticTheory.MIN_DEF] >> simp [TAKE_GENLIST]) >>
  rewrite_tac [ia32_image_def, fcode_def, body_def, shared_def, blocks_def, APPEND_ASSOC] >>
  `loc_at lv p.code_len = loc p p.code_len` by simp [] >> pop_assum SUBST1_TAC >>
  `FLAT (GENLIST (\i. imm_bytes (n2w (loc_at lv i))) p.code_len) = FLAT (GENLIST (\i. word2bytes 4 (n2w (loc p i) : word32)) p.code_len)`
    by (AP_TERM_TAC >> irule GENLIST_CONG >> simp [word2bytes_imm]) >>
  pop_assum SUBST1_TAC >>
  `FLAT (GENLIST (\i. f_block (loc_at lv) 57 42 ft p.code_len (loc_at lv i) i) p.code_len) =
   FLAT (GENLIST (\i. block (loc p) 57 42 p (loc p i) i) p.code_len)`
    by (AP_TERM_TAC >> irule GENLIST_CONG >> rpt strip_tac >> simp [f_block_eq] >> irule block_cong >> simp []) >>
  pop_assum SUBST1_TAC >> rewrite_tac []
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

(* parse, for a host that sets no limit and offers the f64 module: the code's length, its offset, and the modules; or what is wrong. *)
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
    INR (n, 56 + 4 * c, ms)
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
  | INR (n, off, ms) => ?im. parse no_limits (sbytes s) = Accepted im /\ im.i_code_len = n /\ code_off im = off /\ im.i_modules = n2w ms /\ ms < 2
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

Theorem s_fetch_thm[local]:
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

Theorem sbytes_out[local]:
  sbytes (out_bytes bs) = bs
Proof
  simp [sbytes_def, out_bytes_def, MAP_MAP_o, combinTheory.o_DEF] >>
  `!b : word8. w2n b < 256` by (gen_tac >> mp_tac (INST_TYPE [alpha |-> ``:8``] wordsTheory.w2n_lt) >> simp []) >>
  simp [stringTheory.ORD_CHR_RWT] >> Induct_on `bs` >> simp []
QED

Definition nftr_def:
  nftr s =
    case s_parse s of
    | INL e => INL (concat [strlit "nftr-ia32: this file cannot be translated: "; e; strlit "\n"])
    | INR (n, off, ms) => INR (out_bytes (f_image (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n))
End

(* What nftr-ia32 writes, for a file the machine's parse accepts: the bytes of ia32_image for the file's program. *)
Theorem nftr_thm:
  nftr s = INR out ==> ?im. parse no_limits (sbytes s) = Accepted im /\ sbytes out = ia32_image (loaded_prog (sbytes s) im)
Proof
  strip_tac >> fs [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >>
  rename1 `s_parse s = INR (n, off, ms)` >> fs [] >> strip_tac >> fs [] >> rw [sbytes_out] >>
  irule f_image_thm >> simp [loaded_prog_def, ft_of_def, length_def, sub_def] >> rw [] >>
  `s_fetch s (code_off im) ms i = machine$fetch (loaded_prog (sbytes s) im) i` by (irule s_fetch_thm >> simp []) >>
  fs [loaded_prog_def]
QED

(* nftr-ia32 translates every file the machine's parse accepts. *)
Theorem nftr_accepts:
  parse no_limits (sbytes s) = Accepted im ==> ?out. nftr s = INR out
Proof
  strip_tac >> simp [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> simp [] >> PairCases_on `y` >> simp []
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("f_image_thm", f_image_thm), ("nftr_thm", nftr_thm), ("nftr_accepts", nftr_accepts)];
