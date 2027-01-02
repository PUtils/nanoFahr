(* Backend B, NTL to Arm64 (docs/design/translator.md): what nftr writes for a .nfb file, as functions for a program to run.

   Which pcs get a block and how long, and which targets a jr tries first, is chosen here (starts, cov_of, rets). The words are
   a64_words' for any choice (a64_nums_words), so nothing about these is proved, and they can change. *)
Theory a64Nftr
Ancestors
  list rich_list sptree mlstring mlint regexp_compiler mlvector machine file ntl a64Ins a64Block a64Run a64Emit
Libs
  wordsLib blastLib intLib

val () = intLib.deprecate_int ();

(* ---- The layout ---- *)

(* Where each block starts, and where the last ends. *)
Definition loc_list_def:
  loc_list (a : num) [] = [a] /\
  loc_list a (x :: xs) = a :: loc_list (a + x) xs
End

Definition loc_at_def:
  loc_at locs t = if t < length locs then sub locs t else 0n
End

(* Near branches when the whole function is under 1 MB with them. *)
Definition n_near_def:
  n_near ft n lk cov <=> 93 + n + SUM (GENLIST (\i. LENGTH (n_block T ft (\t. 0) lk cov n 0 i)) n) < 262144
End

Definition a64_nums_def:
  a64_nums ft n lk cov =
    let nr = n_near ft n lk cov ;
        bl = GENLIST (\i. LENGTH (n_block nr ft (\t. 0) lk cov n 0 i)) n ;
        locs = Vector (loc_list (93 + n) bl) in
      if loc_at locs n < 33554432 /\ EVERY (\l. l < 262144) bl then
        shared_nums ++ n_dispatch n ++ GENLIST (\i. 4 * (loc_at locs i - 93)) n ++
        FLAT (GENLIST (\i. n_block nr ft (loc_at locs) lk cov n (loc_at locs i) i) n)
      else shared_nums ++ n_goto 84 45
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

Theorem jr_cong[local]:
  !qs k. (!t. t < n ==> l1 t = l2 t) /\ EVERY (\r. r < n) qs ==> jr_code nr l1 n k c a qs = jr_code nr l2 n k c a qs
Proof
  Induct >> rw [jr_code_def]
QED

Theorem exit_cong[local]:
  ok_ins n i ins /\ (!t. t < n ==> l1 t = l2 t) ==>
  exit_code nr l1 rs n h c (SND (tr_instr i ins)) = exit_code nr l2 rs n h c (SND (tr_instr i ins))
Proof
  strip_tac >> Cases_on `ins` >> fs [ok_ins_def, tr_instr_def, exit_code_def] >> irule jr_cong >> simp [EVERY_FILTER]
QED

Theorem body_cong[local]:
  !ps h c. chain p ps /\ (!t. t < p.code_len ==> l1 t = l2 t) ==> body nr l1 lk p h c ps = body nr l2 lk p h c ps
Proof
  Induct >- simp [body_def] >> rpt strip_tac >> fs [chain_def] >>
  simp_tac std_ss [body_def, LET_THM] >> asm_simp_tac std_ss [optionTheory.THE_DEF] >>
  Cases_on `ps = []` >> asm_rewrite_tac []
  >- (AP_TERM_TAC >> irule exit_cong >> asm_rewrite_tac []) >>
  Cases_on `fuses nr p ins ps` >> asm_rewrite_tac []
  >- (Cases_on `ps` >> fs [fuses_def, chain_def] >> rename1 `fetch p j = SOME ins2` >> fs [] >>
      qpat_x_assum `IS_SOME _` mp_tac >> Cases_on `ins` >> simp [fuse_def] >> Cases_on `ins2` >> simp [] >> rw [] >>
      fs [ok_ins_def, fused_code_def]) >>
  AP_TERM_TAC >> first_x_assum irule >> asm_rewrite_tac []
QED

Theorem block_cong[local]:
  (!t. t < p.code_len ==> l1 t = l2 t) ==> block nr l1 lk cov p h i = block nr l2 lk cov p h i
Proof
  strip_tac >> rw [block_def] >> metis_tac [body_cong, path_chain]
QED

(* The numbers are the words. *)
Theorem a64_nums_words:
  n = p.code_len /\ (!i. i < n ==> ft i = fetch p i) ==> MAP n2w (a64_nums ft n lk cov) = a64_words lk cov p
Proof
  strip_tac >> qpat_x_assum `n = _` SUBST_ALL_TAC >>
  reverse (Cases_on `p.code_len < 33554432`)
  >- (rewrite_tac [a64_nums_def, LET_THM] >> BETA_TAC >>
      qmatch_goalsub_abbrev_tac `Vector (loc_list _ bl)` >> qabbrev_tac `locs = Vector (loc_list (93 + p.code_len) bl)` >>
      `LENGTH bl = p.code_len` by simp [Abbr `bl`] >>
      `loc_at locs p.code_len = 93 + p.code_len + SUM bl`
        by (simp [loc_at_def, Abbr `locs`, length_def, sub_def, loc_list_len, loc_list_el] >> metis_tac [TAKE_LENGTH_ID]) >>
      rewrite_tac [a64_words_def] >>
      `~fits lk cov p` by simp [fits_def, loc_def] >> `~(loc_at locs p.code_len < 33554432)` by simp [] >>
      asm_rewrite_tac [] >> simp [shared_nums_thm, goto_nums, p_step_def]) >>
  `!nr i. i < p.code_len ==> LENGTH (n_block nr ft (\t. 0) lk cov p.code_len 0 i) = LENGTH (block nr (K 0) lk cov p 0 i)`
    by (rpt strip_tac >>
        `MAP enc (block nr (\t. 0) lk cov p 0 i) = MAP n2w (n_block nr ft (\t. 0) lk cov p.code_len 0 i)` by (irule block_nums >> simp []) >>
        `K 0 = (\t : num. 0n)` by simp [FUN_EQ_THM] >> pop_assum SUBST1_TAC >> metis_tac [LENGTH_MAP]) >>
  `n_near ft p.code_len lk cov = near lk cov p`
    by (`SUM (GENLIST (\i. LENGTH (n_block T ft (\t. 0) lk cov p.code_len 0 i)) p.code_len) =
         SUM (GENLIST (\i. LENGTH (block T (K 0) lk cov p 0 i)) p.code_len)` by (AP_TERM_TAC >> rw [GENLIST_FUN_EQ]) >>
        simp [n_near_def, near_def]) >>
  rewrite_tac [a64_nums_def, LET_THM] >> BETA_TAC >> asm_rewrite_tac [] >>
  qmatch_goalsub_abbrev_tac `Vector (loc_list _ bl)` >> qabbrev_tac `locs = Vector (loc_list (93 + p.code_len) bl)` >>
  `LENGTH bl = p.code_len` by simp [Abbr `bl`] >>
  `loc_at locs p.code_len = 93 + p.code_len + SUM bl`
    by (simp [loc_at_def, Abbr `locs`, length_def, sub_def, loc_list_len, loc_list_el] >> metis_tac [TAKE_LENGTH_ID]) >>
  rewrite_tac [a64_words_def] >>
  `bl = GENLIST (blen lk cov p) p.code_len`
    by (qunabbrev_tac `bl` >> irule GENLIST_CONG >> reverse conj_tac >- simp [] >> qx_gen_tac `j` >> strip_tac >> simp [blen_def] >>
        simp []) >>
  `!t. t <= p.code_len ==> loc_at locs t = loc lk cov p t`
    by (rpt strip_tac >> `t < p.code_len + 1` by decide_tac >>
        qunabbrev_tac `locs` >> asm_simp_tac std_ss [loc_at_def, length_def, sub_def, loc_list_len, loc_list_el, LENGTH_GENLIST, loc_def] >>
        `MIN t p.code_len = t` by simp [arithmeticTheory.MIN_DEF] >> simp [TAKE_GENLIST]) >>
  `fits lk cov p <=> loc_at locs p.code_len < 33554432 /\ EVERY (\l. l < 262144) bl` by (simp [fits_def, EVERY_GENLIST, loc_def]) >>
  `MAP n2w (GENLIST (\i. 4 * (loc_at locs i - 93)) p.code_len) = GENLIST (tab lk cov p) p.code_len`
    by (simp [MAP_GENLIST] >> irule GENLIST_CONG >> reverse conj_tac >- simp [] >> qx_gen_tac `j` >> strip_tac >> simp [tab_def]) >>
  `MAP n2w (FLAT (GENLIST (\i. n_block (near lk cov p) ft (loc_at locs) lk cov p.code_len (loc_at locs i) i) p.code_len)) =
   FLAT (GENLIST (blk_words lk cov p) p.code_len)`
    by (simp [MAP_FLAT, MAP_GENLIST] >> AP_TERM_TAC >> irule GENLIST_CONG >> reverse conj_tac >- simp [] >> qx_gen_tac `j` >> strip_tac >> simp [blk_words_def] >>
        `block (near lk cov p) (loc lk cov p) lk cov p (loc lk cov p j) j =
         block (near lk cov p) (loc_at locs) lk cov p (loc lk cov p j) j`
          by (irule block_cong >> simp []) >>
        simp [block_nums]) >>
  qpat_x_assum `fits _ _ _ <=> _` (fn th => rewrite_tac [th]) >>
  Cases_on `loc_at locs p.code_len < 33554432 /\ EVERY (\l. l < 262144) bl` >> asm_rewrite_tac [MAP_APPEND] >>
  simp [shared_nums_thm, dispatch_nums, goto_nums, p_step_def]
QED

(* ---- Where blocks start and how far they go ---- *)

Definition leads_def:
  leads (i : num) ins =
    case ins of
    | Jmp t => [t; i + 1]
    | Bnz a t => [t; i + 1]
    | Jal a t => [t; i + 1]
    | Jr a => [i + 1]
    | Host c => [i + 1]
    | HostIo c => [i + 1]
    | FBin f a b c => [i + 1]
    | FCmp f a b c => [i + 1]
    | FUn f a b => [i + 1]
    | Alu f a b c => if alu_ok f then [] else [i + 1]
    | _ => []
End

Definition add_all_def:
  add_all [] (st : unit num_map) = st /\
  add_all (x :: xs) st = add_all xs (insert x () st)
End

(* The targets of every jump, the pc after every control transfer and after everything handed over, and pc 0. *)
Definition lead_set_def:
  lead_set ft 0 st = insert 0 () st /\
  lead_set ft (SUC i) st = lead_set ft i (case ft i of NONE => insert (i + 1) () st | SOME ins => add_all (leads i ins) st)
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
             if ~n_ok n i ins then (0, NONE)
             else case n_next i ins of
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
  starts ft n = let st = lead_set ft n LN in close ft n (2 * n + 1) (members n st []) st
End

Definition cov_of_def:
  cov_of ft n st i = if lookup i st = NONE then 0 else FST (walk ft n 32 [] i)
End

(* The return pcs, when there are at most four. *)
Definition rets_def:
  rets ft 0 acc = (acc : num list) /\
  rets ft (SUC i) acc = rets ft i (case ft i of SOME (Jal a t) => (i + 1) :: acc | _ => acc)
End

Definition likely_def:
  likely ft n = let rs = rets ft n [] in if LENGTH rs <= 4 then rs else []
End

Definition code_nums_def:
  code_nums ft n = let st = starts ft n ; rs = likely ft n in a64_nums ft n (\i. rs) (cov_of ft n st)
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

(* The decoded program, kept in a vector. *)
Definition ft_of_def:
  ft_of v i = if i < length v then sub v i else NONE
End

Definition file_nums_def:
  file_nums s =
    case s_parse s of
    | INL e => INL e
    | INR (n, off, ms) => INR (code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n)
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

(* The same files as the machine's parse, and the same errors aside from their names. *)
Theorem s_parse_thm:
  case s_parse s of
  | INL e => ?x. parse no_limits (bytes s) = Rejected x
  | INR (n, off, ms) => ?im. parse no_limits (bytes s) = Accepted im /\ im.i_code_len = n /\ code_off im = off /\ im.i_modules = n2w ms /\ ms < 2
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

(* What nftr's numbers are: the words of a64_run_correct, for the file's program. *)
Theorem file_nums_words:
  file_nums s = INR ws ==>
  ?im lk cov. parse no_limits (bytes s) = Accepted im /\ MAP n2w ws = a64_words lk cov (loaded_prog (bytes s) im)
Proof
  rw [file_nums_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >> rename1 `INR (n, off, ms)` >> fs [] >>
  strip_tac >> fs [] >> rw [] >> simp [code_nums_def] >> irule_at Any a64_nums_words >>
  simp [loaded_prog_def, ft_of_def, length_def, sub_def] >> rw [] >>
  `s_fetch s (code_off im) ms i = fetch (loaded_prog (bytes s) im) i` by (irule s_fetch_thm >> simp []) >> fs [loaded_prog_def]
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
    [strlit "/* Written by nftr, for nf_run_native: the bytecode, its length, its modules, a mark, and the function made from it. */\n";
     strlit "#if defined(__APPLE__)\n#define "; name; strlit " _"; name; strlit "\n#else\n\t.section .note.GNU-stack,\"\",%progbits\n#endif\n";
     strlit "\t.text\n\t.p2align 3\n"]
End

(* The file's bytecode, as 32-bit words. *)
Definition code_words_def:
  code_words s (off : num) (n : num) = GENLIST (\i. s32 s (off + 4 * i)) (2 * n)
End

(* Just before the function: the bytecode's length in instructions, its modules, and the mark, which is "nftr-a64" as bytes. *)
Definition marks_def:
  marks name n ms = [quad n; quad ms; quad 3762301386536281710; strlit "\t.globl "; name; strlit "\n"; name; strlit ":\n"]
End

Definition nftr_def:
  nftr name s =
    if ~name_ok name then INL (strlit "nftr: the name must be a C identifier\n")
    else case s_parse s of
         | INL e => INL (concat [strlit "nftr: this file cannot be translated: "; e; strlit "\n"])
         | INR (n, off, ms) =>
             INR (head name ++ MAP line (code_words s off n) ++ marks name n ms ++
                  MAP line (code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n))
End

(* What nftr writes: the file's bytecode, length and modules, then the words of a64_run_correct for the file's program. *)
Theorem nftr_thm:
  nftr name s = INR ls ==>
  ?im lk cov cs ws.
    parse no_limits (bytes s) = Accepted im /\
    ls = head name ++ MAP line cs ++ marks name im.i_code_len (w2n im.i_modules) ++ MAP line ws /\
    LENGTH cs = 2 * im.i_code_len /\ (!i. i < LENGTH cs ==> EL i cs = le32 (bytes s) (code_off im + 4 * i)) /\
    MAP n2w ws = a64_words lk cov (loaded_prog (bytes s) im)
Proof
  strip_tac >> fs [nftr_def] >> Cases_on `name_ok name` >> fs [] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >>
  PairCases_on `y` >> rename1 `s_parse s = INR (n, off, ms)` >> fs [] >> strip_tac >>
  qabbrev_tac `ws = code_nums (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n` >>
  `file_nums s = INR ws` by simp [file_nums_def, Abbr `ws`] >>
  drule file_nums_words >> strip_tac >>
  qexistsl_tac [`im`, `lk`, `cov`, `code_words s off n`, `ws`] >>
  fs [] >> simp [code_words_def, s32_le] >> fs []
QED
