(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): jr, on tsem's abstract state.

   jr a tests that register a is a pc of the code, branch-free, into the carry: its high word 0 and its low word below code_len.
   A bcc after the test goes to the stop when it is not. Else the code finds the jump table by the pc (mov r2, pc, and the
   table's distance from there), reads the table's word for the target, adds the table's address to it and moves it into the
   pc. The table holds each block's address less the table's own, so the code does not depend on where it is loaded. *)
Theory thumbJump
Ancestors
  machine ntl thumbStep thumbLower thumbMul thumbData
Libs
  wordsLib blastLib thumbLowerLib

(* ---- The code ---- *)

(* The test: the carry is set exactly when register a is below n. *)
Definition jr_chk_ops_def:
  jr_chk_ops a (n : num) =
    ld2 a 0w 1w ++ li_ops 2w (n2w n) ++ [TMovI 4w 0w; TCmp 0w 2w; TAdcs 4w 4w; TOrrs 4w 1w; TRsbs 4w 4w]
End

(* The jump into the table, with the index in r0: add pc lands off bytes after the pc it reads, plus 8 bytes an entry. *)
Definition jr_disp_ops_def:
  jr_disp_ops (off : word32) = [TLslI 0w 0w 3w] ++ li_ops 3w off ++ [TAdds 0w 0w 3w; TAddPc 0w]
End

Definition jr_ops_def:
  jr_ops a n v off = jr_chk_ops a n ++ [TBcc F v] ++ jr_disp_ops off
End

(* A table entry, 8 bytes on a word: the word after the two instructions is the target less the entry's address less 6. *)
Definition entry_ops_def:
  entry_ops = [TLdrLit 1w 0w; TAddPc 1w]
End

Definition table_at_def:
  table_at m (t : word32) (es : word32 list) <=>
    !i. i < LENGTH es ==> code_at m (t + n2w (8 * i)) entry_ops /\ mword m (t + n2w (8 * i) + 4w) = EL i es
End

(* ---- The test ---- *)

Theorem jr_bound[local]:
  n < 2 ** 32 ==> (w2n (X : word64) < n <=> (63 >< 32) X = 0w : word32 /\ (31 >< 0) X <+ (n2w n : word32))
Proof
  strip_tac >> `(((63 >< 32) X : word32) = 0w) <=> X <+ 0x100000000w` by BBLAST_TAC >> pop_assum SUBST1_TAC >>
  `((31 >< 0) X : word32) = w2w X` by BBLAST_TAC >> pop_assum SUBST1_TAC >>
  `n < 4294967296` by full_simp_tac arith_ss [] >>
  Cases_on `X` >>
  full_simp_tac std_ss [wordsTheory.word_lo_n2w, wordsTheory.w2w_n2w, wordsTheory.w2n_n2w,
    wordsTheory.dimword_32, wordsTheory.dimword_64, wordsTheory.dimindex_32, wordsTheory.dimindex_64] >>
  Cases_on `n' < 4294967296` >> asm_simp_tac arith_ss [arithmeticTheory.LESS_MOD] >>
  `BITS 31 0 n' = n'` by asm_simp_tac arith_ss [bitTheory.BITS_ZERO3, arithmeticTheory.LESS_MOD] >>
  asm_simp_tac arith_ss []
QED

Theorem low_n2w[local]:
  w2n (X : word64) < 2 ** 32 ==> (31 >< 0) X = n2w (w2n X) : word32
Proof
  strip_tac >> `(31 >< 0) X = w2w X : word32` by BBLAST_TAC >> asm_rewrite_tac [wordsTheory.w2w_def]
QED

Theorem jr_check:
  a < 16 /\ n < 2 ** 32 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (jr_chk_ops a n) ==>
  truns (jr_chk_ops a n) ts /\
  (trun (jr_chk_ops a n) ts).c = (w2n (s.regs a) < n) /\ (trun (jr_chk_ops a n) ts).c_ok /\
  (trun (jr_chk_ops a n) ts).r 0w = (31 >< 0) (s.regs a) /\
  (trun (jr_chk_ops a n) ts).r 6w = ts.r 6w /\ (trun (jr_chk_ops a n) ts).r 7w = ts.r 7w /\
  (trun (jr_chk_ops a n) ts).h = ts.h /\ (trun (jr_chk_ops a n) ts).r12 = ts.r12 /\
  (trun (jr_chk_ops a n) ts).mem = ts.mem /\
  (trun (jr_chk_ops a n) ts).pc = ts.pc + n2w (2 * LENGTH (jr_chk_ops a n))
Proof
  strip_tac >>
  `mword ts.mem (ts.r 7w + n2w (8 * a)) = (31 >< 0) (s.regs a) /\ mword ts.mem (ts.r 7w + n2w (8 * a + 4)) = (63 >< 32) (s.regs a) /\
   aligned 2 (ts.r 7w + n2w (8 * a)) /\ aligned 2 (ts.r 7w + n2w (8 * a + 4))`
    by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]) >>
  drule_then (qspec_then `s.regs a` SUBST1_TAC) jr_bound >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [jr_chk_ops_def, ld2_def, code_at_append, code_at_def,
    listTheory.LENGTH, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [jr_chk_ops_def, ld2_def, trun_append, truns_append] >>
  `truns [TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ts /\
   (trun [TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ts).r =
     (1w =+ (63 >< 32) (s.regs a)) ((0w =+ (31 >< 0) (s.regs a)) ts.r) /\
   (trun [TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ts).pc = ts.pc + 4w /\
   (trun [TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ts).mem = ts.mem /\
   (trun [TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ts).h = ts.h /\
   (trun [TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ts).r12 = ts.r12`
    by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)) >>
  qabbrev_tac `t0 = trun [TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ts` >>
  mp_tac (Q.INST [`ts` |-> `t0`, `d` |-> `2w`, `v` |-> `n2w n`] li_block) >> impl_tac >- asm_rewrite_tac [] >>
  strip_tac >> qabbrev_tac `t1 = trun (li_ops 2w (n2w n)) t0` >>
  `t1.pc = ts.pc + n2w (2 * LENGTH ([TLdr 0w 7w (n2w (2 * a)); TLdr 1w 7w (n2w (2 * a + 1))] ++ li_ops 2w (n2w n)))`
    by (asm_rewrite_tac [] >> simp_tac arith_ss [listTheory.LENGTH_APPEND, listTheory.LENGTH, GSYM wordsTheory.WORD_ADD_ASSOC,
          wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB]) >>
  qpat_x_assum `t1.pc = t0.pc + _` kall_tac >>
  asm_rewrite_tac [] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp (listTheory.LENGTH_APPEND :: awc_rws) >>
  conj_tac >- (SPEC_TAC (``(31 >< 0) (s.regs a) : word32``, ``L : word32``) >>
               SPEC_TAC (``(63 >< 32) (s.regs a) : word32``, ``H : word32``) >> SPEC_TAC (``n2w n : word32``, ``N : word32``) >>
               rpt gen_tac >> IF_CASES_TAC >> pop_assum mp_tac >> BBLAST_TAC) >>
  simp_tac arith_ss [arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

(* ---- The jump ---- *)

Theorem jr_disp:
  code_at ts.mem ts.pc (jr_disp_ops off) /\ ts.r 0w = n2w i ==>
  truns (jr_disp_ops off) ts /\
  (trun (jr_disp_ops off) ts).pc = (ts.pc + n2w (2 * LENGTH (jr_disp_ops off)) + 2w + off + n2w (8 * i)) && ~1w /\
  (trun (jr_disp_ops off) ts).r 6w = ts.r 6w /\ (trun (jr_disp_ops off) ts).r 7w = ts.r 7w /\
  (trun (jr_disp_ops off) ts).h = ts.h /\ (trun (jr_disp_ops off) ts).r12 = ts.r12 /\
  (trun (jr_disp_ops off) ts).mem = ts.mem
Proof
  strip_tac >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [jr_disp_ops_def, code_at_append, code_at_def,
    listTheory.LENGTH, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [jr_disp_ops_def, trun_append, truns_append] >>
  `truns [TLslI 0w 0w 3w] ts /\ (trun [TLslI 0w 0w 3w] ts).r = (0w =+ n2w (8 * i)) ts.r /\
   (trun [TLslI 0w 0w 3w] ts).pc = ts.pc + 2w /\ (trun [TLslI 0w 0w 3w] ts).mem = ts.mem /\
   (trun [TLslI 0w 0w 3w] ts).h = ts.h /\ (trun [TLslI 0w 0w 3w] ts).r12 = ts.r12`
    by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
        simp_tac (srw_ss()) [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w]) >>
  qabbrev_tac `t0 = trun [TLslI 0w 0w 3w] ts` >>
  mp_tac (Q.INST [`ts` |-> `t0`, `d` |-> `3w`, `v` |-> `off`] li_block) >> impl_tac >- asm_rewrite_tac [] >>
  strip_tac >> qabbrev_tac `t1 = trun (li_ops 3w off) t0` >>
  `t1.pc = ts.pc + n2w (2 * LENGTH ([TLslI 0w 0w 3w] ++ li_ops 3w off))`
    by (asm_rewrite_tac [] >> simp_tac arith_ss [listTheory.LENGTH_APPEND, listTheory.LENGTH, GSYM wordsTheory.WORD_ADD_ASSOC,
          wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB]) >>
  qpat_x_assum `t1.pc = t0.pc + _` kall_tac >>
  asm_rewrite_tac [] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp_tac std_ss awc_rws >>
  simp_tac arith_ss [arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB] >> rewrite_tac [GSYM wordsTheory.word_add_n2w] >>
  simp_tac (srw_ss()) [] >>
  simp_tac arith_ss [arithmeticTheory.LEFT_ADD_DISTRIB] >> rewrite_tac [GSYM wordsTheory.word_add_n2w] >> simp_tac (srw_ss()) []
QED

Theorem jr_entry:
  code_at ts.mem ts.pc entry_ops /\ mword ts.mem (ts.pc + 4w) = e /\ aligned 2 ts.pc ==>
  truns entry_ops ts /\ (trun entry_ops ts).pc = (ts.pc + 6w + e) && ~1w /\
  (trun entry_ops ts).r 6w = ts.r 6w /\ (trun entry_ops ts).r 7w = ts.r 7w /\
  (trun entry_ops ts).h = ts.h /\ (trun entry_ops ts).r12 = ts.r12 /\ (trun entry_ops ts).mem = ts.mem
Proof
  strip_tac >> `(ts.pc + 4w) && ~3w = ts.pc + 4w`
    by (qpat_x_assum `aligned 2 _` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC) >>
  fs [entry_ops_def, code_at_def] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >>
  `0xFFFFFFFCw && ts.pc + 4w = ts.pc + 4w`
    by (qpat_x_assum `aligned 2 _` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC) >>
  asm_rewrite_tac [] >> simp_tac (srw_ss()) []
QED

Theorem entry_aligned[local]:
  aligned 2 (t : word32) ==> (t + n2w (8 * i)) && ~1w = t + n2w (8 * i) /\ aligned 2 (t + n2w (8 * i))
Proof
  rewrite_tac [alignmentTheory.aligned_extract, GSYM wordsTheory.word_mul_n2w] >> BBLAST_TAC
QED

(* ---- The whole of jr ---- *)

(* In bounds, the code and the entry run to the entry's target; else the bcc goes to v's target. *)
Theorem jr_block:
  a < 16 /\ n < 2 ** 32 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (jr_ops a n v off) /\
  table_at ts.mem t es /\ LENGTH es = n /\
  t = ts.pc + n2w (2 * LENGTH (jr_ops a n v off)) + 2w + off /\ aligned 2 t ==>
  if w2n (s.regs a) < n then
    truns (jr_ops a n v off ++ entry_ops) ts /\
    (trun (jr_ops a n v off ++ entry_ops) ts).pc = (t + n2w (8 * w2n (s.regs a)) + 6w + EL (w2n (s.regs a)) es) && ~1w /\
    (trun (jr_ops a n v off ++ entry_ops) ts).r 6w = ts.r 6w /\ (trun (jr_ops a n v off ++ entry_ops) ts).r 7w = ts.r 7w /\
    (trun (jr_ops a n v off ++ entry_ops) ts).h = ts.h /\ (trun (jr_ops a n v off ++ entry_ops) ts).r12 = ts.r12 /\
    (trun (jr_ops a n v off ++ entry_ops) ts).mem = ts.mem
  else
    truns (jr_chk_ops a n ++ [TBcc F v]) ts /\
    (trun (jr_chk_ops a n ++ [TBcc F v]) ts).pc = ts.pc + n2w (2 * LENGTH (jr_chk_ops a n)) + 4w + (sw2sw v << 1) /\
    (trun (jr_chk_ops a n ++ [TBcc F v]) ts).r 6w = ts.r 6w /\ (trun (jr_chk_ops a n ++ [TBcc F v]) ts).r 7w = ts.r 7w /\
    (trun (jr_chk_ops a n ++ [TBcc F v]) ts).h = ts.h /\ (trun (jr_chk_ops a n ++ [TBcc F v]) ts).r12 = ts.r12 /\
    (trun (jr_chk_ops a n ++ [TBcc F v]) ts).mem = ts.mem
Proof
  strip_tac >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o REWRITE_RULE [jr_ops_def, code_at_append]) >>
  drule_all jr_check >> strip_tac >>
  `w2n (s.regs a) < n ==> (31 >< 0) (s.regs a) = n2w (w2n (s.regs a)) : word32`
    by (strip_tac >> irule low_n2w >> full_simp_tac arith_ss []) >>
  rewrite_tac [jr_ops_def, trun_append, truns_append] >>
  qabbrev_tac `t0 = trun (jr_chk_ops a n) ts` >>
  `truns [TBcc F v] t0 /\ (trun [TBcc F v] t0).pc = (if t0.c then t0.pc + 2w else t0.pc + 4w + (sw2sw v << 1)) /\
   (trun [TBcc F v] t0).r = t0.r /\ (trun [TBcc F v] t0).h = t0.h /\ (trun [TBcc F v] t0).r12 = t0.r12 /\
   (trun [TBcc F v] t0).mem = t0.mem`
    by (qpat_x_assum `code_at _ (_ + n2w (2 * LENGTH (jr_chk_ops a n))) _` mp_tac >>
        asm_rewrite_tac [code_at_def, truns_def, trun_def, tok_def] >> rw [tsem_def] >> fs []) >>
  qabbrev_tac `t1 = trun [TBcc F v] t0` >>
  IF_CASES_TAC >> full_simp_tac std_ss [] >>
  `t1.pc = ts.pc + n2w (2 * LENGTH (jr_chk_ops a n ++ [TBcc F v]))`
    by (asm_rewrite_tac [] >> simp_tac arith_ss [listTheory.LENGTH_APPEND, listTheory.LENGTH, GSYM wordsTheory.WORD_ADD_ASSOC,
          wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB]) >>
  mp_tac (Q.INST [`ts` |-> `t1`, `i` |-> `w2n (s.regs a)`] jr_disp) >> impl_tac >- asm_rewrite_tac [] >>
  strip_tac >> qabbrev_tac `t2 = trun (jr_disp_ops off) t1` >>
  `t1.pc + n2w (2 * LENGTH (jr_disp_ops off)) = ts.pc + n2w (2 * LENGTH (jr_ops a n v off))`
    by (asm_rewrite_tac [jr_ops_def, listTheory.LENGTH_APPEND, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w,
          wordsTheory.WORD_ADD_ASSOC]) >>
  `t2.pc = ts.pc + n2w (2 * LENGTH (jr_ops a n v off)) + 2w + off + n2w (8 * w2n (s.regs a))`
    by (asm_rewrite_tac [] >> metis_tac [entry_aligned]) >>
  `aligned 2 t2.pc` by metis_tac [entry_aligned] >>
  qpat_x_assum `table_at _ _ _` (mp_tac o REWRITE_RULE [table_at_def]) >>
  disch_then (qspec_then `w2n (s.regs a)` mp_tac) >> impl_tac >- full_simp_tac std_ss [] >> strip_tac >>
  mp_tac (Q.INST [`ts` |-> `t2`, `e` |-> `EL (w2n (s.regs a)) es`] jr_entry) >> impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >>
  strip_tac >> asm_rewrite_tac []
QED
