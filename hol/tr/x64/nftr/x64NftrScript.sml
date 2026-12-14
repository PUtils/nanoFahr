(* Backend B on x86-64 (docs/design/translator.md): what nftr-x64 writes for a .nfb file, as functions for a program to run.

   The functions take the program as its instructions (ft), its length and its memory's size, not as a prog, and the layout as a
   vector of block starts; f_bytes_thm says they give x64_bytes. nftr_thm: for a file the machine's parse accepts, nftr's output is the
   bytes of x64_bytes x64_vloc (K 32) for the file's program, the code x64_run_correct is about. *)
Theory x64Nftr
Ancestors
  list rich_list mlstring mlvector machine file ntl x64Check x64Ins x64Block x64Run x64Emit
Libs
  wordsLib blastLib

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

Definition f_path_def:
  f_path ft n 0 i = [] /\
  f_path ft n (SUC k) i =
    if ~(i < n) then []
    else case ft i of
         | NONE => []
         | SOME ins =>
             if ok_ins n i ins then
               i :: (case f_exit i ins of XGoto t pc => f_path ft n k t | _ => [])
             else []
End

(* The instruction at a pc on a path, which is always there. *)
Definition f_get_def:
  f_get ft i = case ft i of SOME ins => ins | NONE => Jmp 0
End

Definition f_body_def:
  f_body vloc loc ft n h c [] = [] /\
  f_body vloc loc ft n h c (i :: ps) =
    let ins = f_get ft i in
    let ic = ins_code vloc h c i ins in
      ic ++ (if ps = [] then exit_code vloc loc n (h + LENGTH ic) c (f_exit i ins)
             else f_body vloc loc ft n (h + LENGTH ic) (c + LENGTH (stub c (SUC (LENGTH ps)) i)) ps)
End

Definition f_block_def:
  f_block vloc loc cov ft n h i =
    let ps = f_path ft n (MIN (cov i) 4095) i in
      if ps = [] then encode (movi i) ++ goto_at (h + LENGTH (encode (movi i))) p_step
      else let lc = LENGTH (charge_code (LENGTH ps) 0w) in
           let c = h + lc + LENGTH (f_body vloc loc ft n 0 0 ps) in
             charge_code (LENGTH ps) (rel (h + lc) c) ++ f_body vloc loc ft n (h + lc) c ps ++ stubs c ps
End

Theorem f_path_eq[local]:
  (!j. j < p.code_len ==> ft j = machine$fetch p j) ==> !k i. f_path ft p.code_len k i = path p k i
Proof
  strip_tac >> Induct >> simp [f_path_def, path_def] >> rw [] >> Cases_on `machine$fetch p i` >> simp [f_exit_thm]
QED

Theorem path_mem[local]:
  !k i j. MEM j (path p k i) ==> j < p.code_len /\ ?ins. machine$fetch p j = SOME ins
Proof
  Induct >> simp [path_def] >> rpt gen_tac >> rw [] >> BasicProvers.EVERY_CASE_TAC >> fs [] >> metis_tac []
QED

Theorem f_body_eq[local]:
  (!j. j < p.code_len ==> ft j = machine$fetch p j) ==>
  !ps h c. (!j. MEM j ps ==> j < p.code_len /\ ?ins. machine$fetch p j = SOME ins) ==>
           f_body vloc loc ft p.code_len h c ps = body vloc loc p h c ps
Proof
  strip_tac >> Induct >> simp [f_body_def, body_def] >> rpt strip_tac >>
  `ft h = machine$fetch p h` by metis_tac [] >>
  `?x. machine$fetch p h = SOME x` by metis_tac [] >>
  simp [f_get_def, f_exit_thm] >> rw [] >> first_x_assum irule >> metis_tac []
QED

Theorem f_block_eq[local]:
  (!j. j < p.code_len ==> ft j = machine$fetch p j) ==>
  f_block vloc loc cov ft p.code_len h i = block vloc loc cov p h i
Proof
  strip_tac >> simp [f_block_def, block_def, f_path_eq] >>
  `!h c. f_body vloc loc ft p.code_len h c (path p (MIN (cov i) 4095) i) = body vloc loc p h c (path p (MIN (cov i) 4095) i)`
    by (rpt gen_tac >> irule f_body_eq >> metis_tac [path_mem]) >>
  simp []
QED

(* ---- The shared code ---- *)

Definition f_lims_def:
  f_lims (msz : num) =
    FLAT (MAP (\wd. [Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, n2w (msz + 1 - width_bytes wd))); stm RSP (n2w (lim_off wd)) RAX])
              [W8; W16; W32; W64])
End

Definition f_shared_def:
  f_shared vloc msz n bl =
    enc_all (enter_ins ++ f_lims msz ++ status_ins) ++
    jcc Z_NE (rel 127 (l_pos vloc n)) ++ goto_at 127 (r_pos n) ++ goto_at p_step (s_pos vloc n) ++
    enc_all jump_ins ++ FLAT (GENLIST (\i. entry (t_pos + 8 * i) (bl i)) n) ++
    enc_all (reload_ins vloc n) ++ jcc Z_NB (rel (s_pos vloc n - 5) p_step) ++ goto_at (s_pos vloc n - 5) p_jump ++
    enc_all (step_ins vloc) ++ goto_at (l_pos vloc n - 5) p_status ++
    enc_all leave_ins
End

Theorem f_shared_eq[local]:
  f_shared vloc p.mem_size n bl = shared vloc p n bl
Proof
  simp [f_shared_def, shared_def, f_lims_def, lims_ins_def, lim_def]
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

(* Past the code, every block is a hand-over of 15 bytes. *)
Definition f_loc_def:
  f_loc lv (n : num) t = if t <= n then loc_at lv t else loc_at lv n + 15 * (t - n)
End

Definition f_bytes_def:
  f_bytes vloc cov ft n msz =
    let bl = GENLIST (\i. LENGTH (f_block vloc (\t. 0) cov ft n 0 i)) n ;
        l = f_loc (Vector (loc_list (b_pos vloc n) bl)) n in
      if l n < 2 ** 31 then f_shared vloc msz n l ++ FLAT (GENLIST (\i. f_block vloc l cov ft n (l i) i) n)
      else f_shared vloc msz 0 (K 0)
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

Theorem path_past[local]:
  ~(i < p.code_len) ==> path p k i = []
Proof
  Cases_on `k` >> simp [path_def]
QED

Theorem bloc_past[local]:
  !m. bloc vloc cov p (p.code_len + m) = bloc vloc cov p p.code_len + 15 * m
Proof
  Induct >> simp [bloc_def, GENLIST, SUM_SNOC, arithmeticTheory.ADD_CLAUSES] >>
  fs [bloc_def] >> simp [blen_def, block_def, path_past, goto_len, movi_n_len]
QED

(* The bytes are x64_bytes. *)
Theorem f_bytes_thm:
  n = p.code_len /\ msz = p.mem_size /\ (!i. i < n ==> ft i = machine$fetch p i) ==>
  f_bytes vloc cov ft n msz = x64_bytes vloc cov p
Proof
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  rewrite_tac [f_bytes_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `Vector (loc_list _ bl)` >>
  `bl = GENLIST (blen vloc cov p) p.code_len`
    by (qunabbrev_tac `bl` >> irule GENLIST_CONG >> simp [blen_def] >> rpt strip_tac >>
        `(\t : num. 0n) = K 0` by simp [FUN_EQ_THM] >> pop_assum SUBST1_TAC >> simp [f_block_eq]) >>
  `f_loc (Vector (loc_list (b_pos vloc p.code_len) bl)) p.code_len = bloc vloc cov p`
    by (simp [FUN_EQ_THM, f_loc_def] >> gen_tac >>
        `!t. t <= p.code_len ==> loc_at (Vector (loc_list (b_pos vloc p.code_len) bl)) t = bloc vloc cov p t`
          by (rpt strip_tac >> asm_simp_tac std_ss [loc_at_def, length_def, sub_def, loc_list_len, loc_list_el, LENGTH_GENLIST] >>
              `t < p.code_len + 1` by decide_tac >> asm_simp_tac std_ss [loc_list_el, LENGTH_GENLIST, bloc_def] >>
              `MIN t p.code_len = t` by simp [arithmeticTheory.MIN_DEF] >> simp [TAKE_GENLIST]) >>
        rw [] >> `x = p.code_len + (x - p.code_len)` by decide_tac >>
        pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp [bloc_past]) >>
  pop_assum SUBST1_TAC >>
  rewrite_tac [x64_bytes_def, fits_def, f_shared_eq] >>
  `FLAT (GENLIST (\i. f_block vloc (bloc vloc cov p) cov ft p.code_len (bloc vloc cov p i) i) p.code_len) =
   FLAT (GENLIST (blk_bytes vloc cov p) p.code_len)`
    by (AP_TERM_TAC >> irule GENLIST_CONG >> simp [f_block_eq, blk_bytes_def]) >>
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
      if op < 96 \/ ms = 1 then decode op (b_at s (a + 1)) (b_at s (a + 2)) (b_at s (a + 3)) (n2w (s32 s (a + 4))) else NONE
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

Theorem s_fetch_thm[local]:
  im.i_modules = n2w ms /\ ms < 2 ==> s_fetch s (code_off im) ms i = machine$fetch (loaded_prog (sbytes s) im) i
Proof
  strip_tac >>
  `word_bit 0 (n2w ms : word64) <=> ms = 1` by (`ms = 0 \/ ms = 1` by decide_tac >> simp []) >>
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
    | INL e => INL (concat [strlit "nftr-x64: this file cannot be translated: "; e; strlit "\n"])
    | INR (n, off, ms, m) =>
        INR (out_bytes (f_bytes x64_vloc (\i. 32) (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n m))
End

(* What nftr-x64 writes, for a file the machine's parse accepts: the bytes of x64_bytes x64_vloc (K 32) for the file's program. *)
Theorem nftr_thm:
  nftr s = INR res ==>
  ?im. parse no_limits (sbytes s) = Accepted im /\ sbytes res = x64_bytes x64_vloc (K 32) (loaded_prog (sbytes s) im)
Proof
  strip_tac >> fs [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >>
  rename1 `s_parse s = INR (n, off, ms, m)` >> fs [] >> strip_tac >> fs [] >> rw [sbytes_out] >>
  `(\i : num. 32n) = K 32` by simp [FUN_EQ_THM] >> pop_assum SUBST1_TAC >>
  irule f_bytes_thm >> simp [loaded_prog_def, ft_of_def, length_def, sub_def] >> rw [] >>
  `s_fetch s (code_off im) ms i = machine$fetch (loaded_prog (sbytes s) im) i` by (irule s_fetch_thm >> simp []) >>
  fs [loaded_prog_def]
QED

(* nftr-x64 translates every file the machine's parse accepts. *)
Theorem nftr_accepts:
  parse no_limits (sbytes s) = Accepted im ==> ?res. nftr s = INR res
Proof
  strip_tac >> simp [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> simp [] >> PairCases_on `y` >> simp []
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("f_bytes_thm", f_bytes_thm), ("nftr_thm", nftr_thm), ("nftr_accepts", nftr_accepts)];
