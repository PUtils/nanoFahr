(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): what nftr-arm32 writes for a .nfb file, as functions for a program
   to run.

   The functions take the program as its instructions (ft) and its length, not as a prog, and the layout as a vector of block starts;
   f_nums_thm says they give arm32_nums. Which pcs get a block and how long is chosen here (starts, cov_of): the words are
   arm32_words' for any choice, so nothing about these is proved, and they can change. *)
Theory arm32Nftr
Ancestors
  list rich_list sptree mlstring mlint regexp_compiler mlvector machine file ntl arm32Ops arm32Check arm32Mem arm32Exit arm32Ins
  arm32Block arm32Run arm32Emit
Libs
  wordsLib blastLib intLib

val () = intLib.deprecate_int ();

(* ---- The code, from the instructions ---- *)

(* ok_ins and an instruction's exit, without the ARM instructions alu_code builds. *)
Definition alu_ok_def:
  alu_ok f <=> case f of Mulhu => F | Cadd => F | Csub => F | Cmul => F | _ => T
End

Definition f_ok_def:
  f_ok n i ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n /\ alu_ok f
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Load wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n /\ i + 1 < 2147483648
    | Jr a => a < 16
    | _ => F
End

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

Theorem f_ok_thm[local]:
  f_ok n i ins = ok_ins n i ins
Proof
  Cases_on `ins` >> simp [f_ok_def, ok_ins_def] >> TRY (Cases_on `a` >> simp [alu_ok_def, alu_code_def, alu_mid_def])
QED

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
             if f_ok n i ins then
               i :: (case f_exit i ins of XGoto t pc => f_path ft n k t | _ => [])
             else []
End

Definition f_get_def:
  f_get ft i = case ft i of SOME ins => ins | NONE => Halt 0
End

Definition f_body_def:
  f_body lc ft n h c [] = [] /\
  f_body lc ft n h c (i :: ps) =
    let ins = f_get ft i in
    let ic = n_ins h c i ins in
      ic ++ (if ps = [] then n_exit lc n (h + LENGTH ic) c (f_exit i ins)
             else f_body lc ft n (h + LENGTH ic) (c + 7) ps)
End

Definition f_block_def:
  f_block lc ft n cov h i =
    let ps = f_path ft n (MIN (cov i) 255) i in
      if ps = [] then n_bytes 0 i ++ [n_b 14 (h + 4) 14]
      else let c = h + 3 + LENGTH (f_body lc ft n 0 0 ps) in
             [3797311488 + LENGTH ps MOD 256; 3805769728; n_b 3 (h + 2) c] ++
             f_body lc ft n (h + 3) c ps ++ n_stubs c ps
End

Theorem f_block_n[local]:
  n_block lc cov p h i =
    let ps = path p (MIN (cov i) 255) i in
      if ps = [] then n_bytes 0 i ++ [n_b 14 (h + 4) 14]
      else let c = h + 3 + LENGTH (n_body lc p 0 0 ps) in
             [3797311488 + LENGTH ps MOD 256; 3805769728; n_b 3 (h + 2) c] ++
             n_body lc p (h + 3) c ps ++ n_stubs c ps
Proof
  rewrite_tac [n_block_def]
QED

Theorem f_path_eq[local]:
  (!i. i < p.code_len ==> ft i = fetch p i) ==> !k i. f_path ft p.code_len k i = path p k i
Proof
  strip_tac >> Induct >> rw [f_path_def, path_def, f_ok_thm, f_exit_thm]
QED

Theorem f_body_eq[local]:
  (!i. i < p.code_len ==> ft i = fetch p i) ==>
  !ps h c. chain p ps ==> f_body lc ft p.code_len h c ps = n_body lc p h c ps
Proof
  strip_tac >> Induct >> simp [f_body_def, n_body_def, f_exit_thm, chain_def] >> rpt strip_tac >> simp [f_get_def]
QED

Theorem chain_lt[local]:
  !ps. chain p ps ==> EVERY (\i. i < p.code_len) ps
Proof
  Induct >> simp [chain_def]
QED

Theorem f_block_eq[local]:
  (!i. i < p.code_len ==> ft i = fetch p i) ==> f_block lc ft p.code_len cov h i = n_block lc cov p h i
Proof
  strip_tac >> rewrite_tac [f_block_def, f_block_n] >> drule f_path_eq >> strip_tac >> asm_rewrite_tac [] >>
  `chain p (path p (MIN (cov i) 255) i)` by simp [path_chain] >>
  drule f_body_eq >> simp []
QED

(* A block reads the layout only at pcs below the code's length. *)
Theorem exit_cong[local]:
  ok_ins n i ins /\ (!t. t < n ==> l1 t = l2 t) ==> n_exit l1 n h c (SND (tr_instr i ins)) = n_exit l2 n h c (SND (tr_instr i ins))
Proof
  strip_tac >> Cases_on `ins` >> fs [ok_ins_def, tr_instr_def, n_exit_def]
QED

Theorem body_cong[local]:
  !ps h c. chain p ps /\ (!t. t < p.code_len ==> l1 t = l2 t) ==> n_body l1 p h c ps = n_body l2 p h c ps
Proof
  Induct >- simp [n_body_def] >> qx_gen_tac `j` >> rpt strip_tac >> fs [chain_def] >>
  simp [n_body_def, LET_THM] >> rw [] >> metis_tac [exit_cong]
QED

Theorem block_cong[local]:
  (!t. t < p.code_len ==> l1 t = l2 t) ==> n_block l1 cov p h i = n_block l2 cov p h i
Proof
  strip_tac >> rewrite_tac [f_block_n] >> `chain p (path p (MIN (cov i) 255) i)` by simp [path_chain] >>
  simp [LET_THM] >> metis_tac [body_cong]
QED

Theorem tbl_cong[local]:
  !m i. (!t. t < i + m ==> l1 t = l2 t) ==> n_tbl h l1 i m = n_tbl h l2 i m
Proof
  Induct >> simp [n_tbl_def]
QED

(* ---- The layout ---- *)

(* Where each block starts, and where the last ends. *)
Definition loc_list_def:
  loc_list (a : num) [] = [a] /\
  loc_list a (x :: xs) = a :: loc_list (a + x) xs
End

Definition loc_at_def:
  loc_at locs t = if t < length locs then sub locs t else 0n
End

Definition f_nums_def:
  f_nums ft n cov =
    let bl = GENLIST (\i. LENGTH (f_block (\t. 0) ft n cov 0 i)) n ;
        locs = Vector (loc_list (62 + n) bl) in
      if loc_at locs n < 4194304 then
        shared_nums ++ n_dispatch n ++ n_tbl 62 (loc_at locs) 0 n ++
        FLAT (GENLIST (\i. f_block (loc_at locs) ft n cov (loc_at locs i) i) n)
      else shared_nums ++ [n_b 14 53 12]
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

(* The numbers are arm32_nums. *)
Theorem f_nums_thm:
  n = p.code_len /\ (!i. i < n ==> ft i = fetch p i) ==> f_nums ft n cov = arm32_nums cov p
Proof
  strip_tac >> qpat_x_assum `n = _` SUBST_ALL_TAC >>
  rewrite_tac [f_nums_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `Vector (loc_list _ bl)` >> qabbrev_tac `locs = Vector (loc_list (62 + p.code_len) bl)` >>
  `bl = GENLIST (blen cov p) p.code_len`
    by (qunabbrev_tac `bl` >> irule GENLIST_CONG >> simp [blen_def] >> rpt strip_tac >>
        `K 0 = (\t : num. 0n)` by simp [FUN_EQ_THM] >> pop_assum SUBST1_TAC >>
        drule f_block_eq >> simp [] >> metis_tac [block_nums, LENGTH_MAP]) >>
  `!t. t <= p.code_len ==> loc_at locs t = loc cov p t`
    by (rpt strip_tac >> `t < p.code_len + 1` by decide_tac >>
        qunabbrev_tac `locs` >> asm_simp_tac std_ss [loc_at_def, length_def, sub_def, loc_list_len, loc_list_el, LENGTH_GENLIST, loc_def] >>
        `MIN t p.code_len = t` by simp [arithmeticTheory.MIN_DEF] >> simp [TAKE_GENLIST]) >>
  `fits cov p <=> loc_at locs p.code_len < 4194304` by simp [fits_def] >>
  rewrite_tac [arm32_nums_def] >> qpat_x_assum `fits _ _ <=> _` (fn th => rewrite_tac [th]) >>
  IF_CASES_TAC >> rewrite_tac [] >>
  `n_tbl 62 (loc_at locs) 0 p.code_len = n_tbl 62 (loc cov p) 0 p.code_len` by (irule tbl_cong >> simp []) >>
  pop_assum SUBST1_TAC >> AP_TERM_TAC >> AP_TERM_TAC >> irule GENLIST_CONG >> simp [] >> rpt strip_tac >>
  drule f_block_eq >> simp [] >> strip_tac >> irule block_cong >> simp []
QED

(* ---- Where blocks start and how far they go ---- *)

Definition f_next_def:
  f_next i ins = case f_exit i ins of XGoto t pc => SOME t | _ => NONE
End

(* The pcs a block may start at after this instruction: the targets of jumps, and the pc after anything that leaves the path. *)
Definition leads_def:
  leads n (i : num) ins =
    if ~f_ok n i ins then [i + 1]
    else case ins of
         | Jmp t => [t; i + 1]
         | Bnz a t => [t; i + 1]
         | Jal a t => [t; i + 1]
         | Jr a => [i + 1]
         | _ => []
End

Definition add_all_def:
  add_all [] (st : unit num_map) = st /\
  add_all (x :: xs) st = add_all xs (insert x () st)
End

Definition lead_set_def:
  lead_set ft n 0 st = insert 0 () st /\
  lead_set ft n (SUC i) st = lead_set ft n i (case ft i of NONE => insert (i + 1) () st | SOME ins => add_all (leads n i ins) st)
End

Definition mem_num_def:
  mem_num (i : num) [] = F /\
  mem_num i (x :: xs) = (x = i \/ mem_num i xs)
End

(* From i, at most k instructions, stopping at one already on the way: how many, and where the path would go on. *)
Definition walk_def:
  walk ft n 0 seen (i : num) = (0n, SOME i) /\
  walk ft n (SUC k) seen i =
    if ~(i < n) then (0, NONE)
    else if mem_num i seen then (0, SOME i)
    else case ft i of
         | NONE => (0, NONE)
         | SOME ins =>
             if ~f_ok n i ins then (0, NONE)
             else case f_next i ins of
                  | NONE => (1, NONE)
                  | SOME t => let (m, x) = walk ft n k (i :: seen) t in (m + 1, x)
End

(* A path that is cut goes on in a block of its own. *)
Definition close_def:
  close ft n 0 todo (st : unit num_map) = st /\
  close ft n (SUC f) todo st =
    case todo of
    | [] => st
    | i :: rest =>
        case SND (walk ft n 32 [] i) of
        | NONE => close ft n f rest st
        | SOME t => if t < n /\ lookup t st = NONE then close ft n f (t :: rest) (insert t () st) else close ft n f rest st
End

Definition members_def:
  members 0 (st : unit num_map) acc = (acc : num list) /\
  members (SUC i) st acc = members i st (if lookup i st = NONE then acc else i :: acc)
End

Definition starts_def:
  starts ft n = let st = lead_set ft n n LN in close ft n (2 * n + 1) (members n st []) st
End

Definition cov_of_def:
  cov_of ft n st i = if lookup i st = NONE then 0 else FST (walk ft n 32 [] i)
End

Definition code_nums_def:
  code_nums ft n = f_nums ft n (cov_of ft n (starts ft n))
End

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

Definition file_nums_def:
  file_nums s =
    case s_parse s of
    | INL e => INL e
    | INR (n, off, ms) => INR (code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n)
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
  im.i_modules = n2w ms /\ ms < 2 ==> s_fetch s (code_off im) ms i = fetch (loaded_prog (sbytes s) im) i
Proof
  strip_tac >>
  `word_bit 0 (n2w ms : word64) <=> ms = 1` by (`ms = 0 \/ ms = 1` by decide_tac >> simp []) >>
  `~word_bit 2 (n2w ms : word64)` by (`ms = 0 \/ ms = 1` by decide_tac >> simp []) >>
  simp [s_fetch_def, fetch_def, loaded_prog_def, module_on_def, b_at_byte] >>
  `!k. code_off im + (k + 8 * i) = code_off im + 8 * i + k` by decide_tac >>
  mp_tac (Q.INST [`i` |-> `code_off im + 8 * i + 4`] s32_le) >> simp [b_at_byte] >> strip_tac >>
  fs [b_at_byte, arithmeticTheory.ADD_CLAUSES]
QED

(* What nftr-arm32's numbers are: the words of arm32_run_correct, for the file's program. *)
Theorem file_nums_words:
  file_nums s = INR ws ==>
  ?im cov. parse no_limits (sbytes s) = Accepted im /\ MAP n2w ws = arm32_words cov (loaded_prog (sbytes s) im)
Proof
  rw [file_nums_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >> rename1 `INR (n, off, ms)` >> fs [] >>
  strip_tac >> fs [] >> rw [] >> simp [code_nums_def, arm32_nums_thm] >>
  qexists_tac `cov_of (ft_of (Vector (GENLIST (s_fetch s (code_off im) ms) im.i_code_len))) im.i_code_len
                 (starts (ft_of (Vector (GENLIST (s_fetch s (code_off im) ms) im.i_code_len))) im.i_code_len)` >>
  AP_TERM_TAC >> irule f_nums_thm >>
  simp [loaded_prog_def, ft_of_def, length_def, sub_def] >> rw [] >>
  `s_fetch s (code_off im) ms i = fetch (loaded_prog (sbytes s) im) i` by (irule s_fetch_thm >> simp []) >> fs [loaded_prog_def]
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
  head name =
    [strlit "/* Written by nftr-arm32: the bytecode, its length, its modules, a mark, and the ARM-mode function made from it. */\n";
     strlit "\t.section .note.GNU-stack,\"\",%progbits\n\t.text\n\t.arm\n\t.p2align 3\n"]
End

Definition code_words_def:
  code_words s (off : num) (n : num) = GENLIST (\i. s32 s (off + 4 * i)) (2 * n)
End

(* Just before the function: the bytecode's length in instructions, its modules, and the mark, which is "nftr-a32" as bytes. *)
Definition marks_def:
  marks name n ms = [quad n; quad ms; quad 3617341773530293870; strlit "\t.globl "; name; strlit "\n"; name; strlit ":\n"]
End

Definition nftr_def:
  nftr name s =
    if ~name_ok name then INL (strlit "nftr-arm32: the name must be a C identifier\n")
    else case s_parse s of
         | INL e => INL (concat [strlit "nftr-arm32: this file cannot be translated: "; e; strlit "\n"])
         | INR (n, off, ms) =>
             INR (head name ++ MAP line (code_words s off n) ++ marks name n ms ++
                  MAP line (code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n))
End

(* What nftr-arm32 writes: the file's bytecode, length and modules, then the words of arm32_run_correct for the file's program. *)
Theorem nftr_thm:
  nftr name s = INR ls ==>
  ?im cov cs ws.
    parse no_limits (sbytes s) = Accepted im /\
    ls = head name ++ MAP line cs ++ marks name im.i_code_len (w2n im.i_modules) ++ MAP line ws /\
    LENGTH cs = 2 * im.i_code_len /\ (!i. i < LENGTH cs ==> EL i cs = le32 (sbytes s) (code_off im + 4 * i)) /\
    MAP n2w ws = arm32_words cov (loaded_prog (sbytes s) im)
Proof
  strip_tac >> fs [nftr_def] >> Cases_on `name_ok name` >> fs [] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >>
  PairCases_on `y` >> rename1 `s_parse s = INR (n, off, ms)` >> fs [] >> strip_tac >>
  qabbrev_tac `ws = code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n` >>
  `file_nums s = INR ws` by simp [file_nums_def, Abbr `ws`] >>
  drule file_nums_words >> strip_tac >>
  qexistsl_tac [`im`, `cov`, `code_words s off n`, `ws`] >>
  fs [] >> simp [code_words_def, s32_le] >> fs []
QED
