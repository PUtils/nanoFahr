(* Backend MIPS64 (docs/design/translator-mips64.md): the whole function for a program, and what a call of it does.

   m64_words is the function: the shared code first, which makes a frame and saves the caller's registers in it, loads the VM's
   registers from the control block, finds the block for the pc, and calls vm_step for a hand-over; then the table for the pc; then a
   block for every pc. A program too large for the branches' reach gets the shared code alone, which then runs every instruction by
   vm_step.

   m64_run_correct: a call of it, with a control block that holds a machine state, returns with one that holds the state the machine
   stops in, the world that leaves, and the caller's sp, gp, s0 to s8 as they were. It is for any program and any fuel. The steps are
   the model's own, NextStateMIPS. The one thing assumed is vm_call_ok: that a call of vm_step runs one machine step on the control
   block, under n64. *)
Theory m64Run
Ancestors
  list rich_list machine theorems ntl integer_word m64Step m64Ops m64Data m64Ins m64Block m64Code
Libs
  wordsLib blastLib intLib

val upd = combinTheory.APPLY_UPDATE_THM;

(* ---- Rows of loads and stores ---- *)

(* The registers rs loaded from b + q on, a doubleword each; and stored. *)
Definition lds_def:
  lds (b : word5) (q : num) (rs : word5 list) = GENLIST (\j. Load (LD (b, EL j rs, n2w (q + 8 * j)))) (LENGTH rs)
End

Definition sds_def:
  sds (b : word5) (q : num) (rs : word5 list) = GENLIST (\j. Store (SD (b, EL j rs, n2w (q + 8 * j)))) (LENGTH rs)
End

Theorem lds_cons:
  lds b q [] = [] /\ lds b q (r :: rs) = Load (LD (b, r, n2w q)) :: lds b (q + 8) rs
Proof
  rewrite_tac [lds_def, LENGTH, GENLIST_CONS] >>
  simp [combinTheory.o_DEF, GENLIST_FUN_EQ, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

Theorem sds_cons:
  sds b q [] = [] /\ sds b q (r :: rs) = Store (SD (b, r, n2w q)) :: sds b (q + 8) rs
Proof
  rewrite_tac [sds_def, LENGTH, GENLIST_CONS] >>
  simp [combinTheory.o_DEF, GENLIST_FUN_EQ, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

Theorem lds_len:
  LENGTH (lds b q rs) = LENGTH rs /\ LENGTH (sds b q rs) = LENGTH rs
Proof
  simp [lds_def, sds_def]
QED

Theorem imm16:
  c < 32768 ==> sw2sw (n2w c : word16) = n2w c : word64
Proof
  strip_tac >>
  `(n2w c : word16 = i2w (&c)) /\ ((n2w c : word64) = i2w (&c))` by (rw [integer_wordTheory.i2w_def] >> simp []) >>
  asm_rewrite_tac [] >> irule integer_wordTheory.sw2sw_i2w >>
  simp [integer_wordTheory.INT_MAX_def, integer_wordTheory.INT_MIN_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def] >>
  full_simp_tac (srw_ss() ++ ARITH_ss) []
QED

Theorem al8_add:
  aligned 3 (a : word64) /\ c MOD 8 = 0 ==> aligned 3 (a + n2w c)
Proof
  strip_tac >> irule (cj 1 alignmentTheory.aligned_add_sub_cor) >> simp [] >>
  irule alignmentTheory.MOD_0_aligned >> simp []
QED

Theorem al4_add:
  aligned 2 (a : word64) /\ c MOD 4 = 0 ==> aligned 2 (a + n2w c)
Proof
  strip_tac >> irule (cj 1 alignmentTheory.aligned_add_sub_cor) >> simp [] >>
  irule alignmentTheory.MOD_0_aligned >> simp []
QED

Theorem ok_ld:
  m64_ok s ==> m64_ok (set_ld s d v) /\ (set_ld s d v).PC = s.PC + 4w /\ (set_ld s d v).MEM = s.MEM /\
               (set_ld s d v).gpr = (d =+ v) s.gpr
Proof
  simp [m64_ok_def, set_ld_def, tick_def] >> strip_tac >> fs [alignmentTheory.aligned_extract] >>
  qpat_x_assum `(1 >< 0) s.PC = _` mp_tac >> BBLAST_TAC
QED

Theorem ok_mem:
  m64_ok s ==> m64_ok (set_mem s m) /\ (set_mem s m).PC = s.PC + 4w /\ (set_mem s m).MEM = m /\
               (set_mem s m).gpr = s.gpr
Proof
  simp [m64_ok_def, set_mem_def, tick_def] >> strip_tac >> fs [alignmentTheory.aligned_extract] >>
  qpat_x_assum `(1 >< 0) s.PC = _` mp_tac >> BBLAST_TAC
QED

Theorem ld_one:
  m64_ok s /\ word_at s.MEM s.PC (enc (Load (LD (b, d, n2w q)))) /\ b <> 0w /\ d <> 0w /\ aligned 3 (s.gpr b) /\
  q MOD 8 = 0 /\ q < 32768 ==>
  NextStateMIPS s = SOME (set_ld s d (rd64 s.MEM (s.gpr b + n2w q)))
Proof
  strip_tac >> `sw2sw (n2w q : word16) = n2w q : word64` by (irule imm16 >> simp []) >>
  `aligned 3 (s.gpr b + n2w q)` by (irule al8_add >> simp []) >>
  mp_tac (Q.INST [`rs` |-> `b`, `rt` |-> `d`, `imm` |-> `n2w q`] ld_step) >> asm_rewrite_tac [] >> qspecl_then [`n2w q`, `s.gpr b`] (fn th => rewrite_tac [th]) wordsTheory.WORD_ADD_COMM >> asm_rewrite_tac []
QED

Theorem lwu_one:
  m64_ok s /\ word_at s.MEM s.PC (enc (Load (LWU (b, d, n2w q)))) /\ b <> 0w /\ d <> 0w /\ aligned 2 (s.gpr b) /\
  q MOD 4 = 0 /\ q < 32768 ==>
  NextStateMIPS s = SOME (set_ld s d (w2w (rd32 s.MEM (s.gpr b + n2w q))))
Proof
  strip_tac >> `sw2sw (n2w q : word16) = n2w q : word64` by (irule imm16 >> simp []) >>
  `aligned 2 (s.gpr b + n2w q)` by (irule al4_add >> simp []) >>
  mp_tac (Q.INST [`rs` |-> `b`, `rt` |-> `d`, `imm` |-> `n2w q`] lwu_step) >> asm_rewrite_tac [] >> qspecl_then [`n2w q`, `s.gpr b`] (fn th => rewrite_tac [th]) wordsTheory.WORD_ADD_COMM >> asm_rewrite_tac []
QED

Theorem sd_one:
  m64_ok s /\ word_at s.MEM s.PC (enc (Store (SD (b, d, n2w q)))) /\ b <> 0w /\ d <> 0w /\ aligned 3 (s.gpr b) /\
  q MOD 8 = 0 /\ q < 32768 ==>
  NextStateMIPS s = SOME (set_mem s (wr64 s.MEM (s.gpr b + n2w q) (s.gpr d)))
Proof
  strip_tac >> `sw2sw (n2w q : word16) = n2w q : word64` by (irule imm16 >> simp []) >>
  `aligned 3 (s.gpr b + n2w q)` by (irule al8_add >> simp []) >>
  mp_tac (Q.INST [`rs` |-> `b`, `rt` |-> `d`, `imm` |-> `n2w q`] sd_step) >> asm_rewrite_tac [] >> qspecl_then [`n2w q`, `s.gpr b`] (fn th => rewrite_tac [th]) wordsTheory.WORD_ADD_COMM >> asm_rewrite_tac []
QED

(* ---- Doublewords in memory ---- *)

Definition in_rng_def:
  in_rng (a : word64) n z <=> w2n (z - a) < n
End

Definition apart_def:
  apart a n b k <=> !z. ~(in_rng a n z /\ in_rng b k z)
End

Theorem add_assoc:
  (a : word64) + n2w x + n2w y = a + n2w (x + y)
Proof
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem in_rng_at:
  q < n /\ n <= dimword (:64) ==> in_rng a n (a + n2w q)
Proof
  rw [in_rng_def] >> `q < dimword (:64)` by decide_tac >> fs []
QED

Theorem rd64_frame:
  (!j. j < 8 ==> m' (a + n2w j) = m (a + n2w j)) ==> rd64 m' a = rd64 m a
Proof
  strip_tac >>
  map_every (fn k => first_assum (qspec_then k (assume_tac o SIMP_RULE (srw_ss()) [])))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`] >>
  asm_simp_tac std_ss [rd64_def]
QED

Theorem rd32_frame:
  (!j. j < 4 ==> m' (a + n2w j) = m (a + n2w j)) ==> rd32 m' a = rd32 m a
Proof
  strip_tac >>
  map_every (fn k => first_assum (qspec_then k (assume_tac o SIMP_RULE (srw_ss()) []))) [`0`, `1`, `2`, `3`] >>
  asm_simp_tac std_ss [rd32_def]
QED

Theorem wr64_out:
  (!j. j < 8 ==> x <> a + n2w j) ==> wr64 m a v x = m x
Proof
  strip_tac >>
  map_every (fn k => first_assum (qspec_then k (assume_tac o SIMP_RULE (srw_ss()) [])))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`] >>
  asm_simp_tac std_ss [wr64_def, upd]
QED

Theorem rd64_wr64:
  rd64 (wr64 m a v) a = v
Proof
  `!b : word64. (a = a + b <=> b = 0w) /\ (a + b = a <=> b = 0w)` by metis_tac [wordsTheory.WORD_ADD_INV_0_EQ] >>
  asm_simp_tac (srw_ss()) [rd64_def, wr64_def, upd, wordsTheory.WORD_EQ_ADD_LCANCEL] >> BBLAST_TAC
QED

(* An address in the range after the first word of one is in that one. *)
Theorem w2n_add4:
  w2n (y + 4w : word64) <= w2n y + 4
Proof
  Cases_on `y` >> rewrite_tac [wordsTheory.word_add_n2w, wordsTheory.w2n_n2w] >> fs [] >>
  irule arithmeticTheory.MOD_LESS_EQ >> simp []
QED

Theorem rng_shift:
  in_rng (p + 4w) n x /\ n < 2 ** 60 ==> in_rng p (n + 4) x
Proof
  rewrite_tac [in_rng_def] >> strip_tac >>
  `x - p = (x - (p + 4w)) + 4w` by rewrite_tac [wordsTheory.WORD_SUB_PLUS, wordsTheory.WORD_SUB_ADD] >>
  pop_assum SUBST1_TAC >> irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `w2n (x - (p + 4w)) + 4` >>
  simp [w2n_add4]
QED

(* A doubleword in a range, kept by a write outside the range. *)
Theorem rd64_keep:
  (!z. in_rng b n z ==> m' z = m z) /\ o' + 8 <= n /\ n <= dimword (:64) ==> rd64 m' (b + n2w o') = rd64 m (b + n2w o')
Proof
  strip_tac >> irule rd64_frame >> rpt strip_tac >> first_x_assum irule >> rewrite_tac [add_assoc] >>
  irule in_rng_at >> simp []
QED

(* A doubleword in a range, kept by a write to a range apart from it. *)
Theorem rd64_apart:
  apart a n b k /\ (!z. ~in_rng a n z ==> m' z = m z) /\ o' + 8 <= k /\ k <= dimword (:64) ==>
  rd64 m' (b + n2w o') = rd64 m (b + n2w o')
Proof
  strip_tac >> irule rd64_keep >> qexists_tac `k` >> simp [] >> rpt strip_tac >> first_x_assum irule >>
  fs [apart_def] >> metis_tac []
QED

Theorem word_rd32:
  word_at m a w ==> rd32 m a = w
Proof
  rw [word_at_def, rd32_def] >> BBLAST_TAC
QED

(* ---- Rows run ---- *)

Theorem lds_run:
  !rs q s. m64_ok s /\ code_at s.MEM s.PC (lds b q rs) /\ ALL_DISTINCT rs /\ ~MEM b rs /\ ~MEM 0w rs /\ b <> 0w /\
           aligned 3 (s.gpr b) /\ q MOD 8 = 0 /\ q + 8 * LENGTH rs <= 32768 ==>
           ?s'. nexts (LENGTH rs) s = SOME s' /\ m64_ok s' /\ s'.MEM = s.MEM /\ s'.PC = s.PC + n2w (4 * LENGTH rs) /\
                (!j. j < LENGTH rs ==> s'.gpr (EL j rs) = rd64 s.MEM (s.gpr b + n2w (q + 8 * j))) /\
                (!r. ~MEM r rs ==> s'.gpr r = s.gpr r)
Proof
  Induct >- (rpt strip_tac >> qexists_tac `s` >> simp [CONJUNCT1 nexts_def]) >>
  rpt gen_tac >> rewrite_tac [lds_cons, code_at_def, LENGTH, ALL_DISTINCT, MEM, DE_MORGAN_THM] >> strip_tac >>
  `h <> 0w /\ q < 32768 /\ q + 8 + 8 * LENGTH rs <= 32768 /\ (q + 8) MOD 8 = 0` by
    (rpt conj_tac >- metis_tac [] >> fs [arithmeticTheory.MULT_SUC, arithmeticTheory.ADD_MODULUS]) >>
  `NextStateMIPS s = SOME (set_ld s h (rd64 s.MEM (s.gpr b + n2w q)))` by (irule ld_one >> asm_rewrite_tac []) >>
  qabbrev_tac `s1 = set_ld s h (rd64 s.MEM (s.gpr b + n2w q))` >>
  `m64_ok s1 /\ s1.PC = s.PC + 4w /\ s1.MEM = s.MEM /\ s1.gpr = (h =+ rd64 s.MEM (s.gpr b + n2w q)) s.gpr`
    by (qunabbrev_tac `s1` >> irule ok_ld >> first_assum ACCEPT_TAC) >>
  `s1.gpr b = s.gpr b` by (asm_rewrite_tac [upd] >> metis_tac []) >>
  first_x_assum (qspecl_then [`q + 8`, `s1`] mp_tac) >> impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  disch_then (qx_choose_then `s2` strip_assume_tac) >> qexists_tac `s2` >> rpt conj_tac
  >- asm_simp_tac (srw_ss()) [CONJUNCT2 nexts_def]
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >>
      metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC])
  >- (Cases >> rpt strip_tac
      >- (`s2.gpr h = s1.gpr h` by (first_x_assum irule >> first_assum ACCEPT_TAC) >> asm_simp_tac std_ss [upd, EL, HD] >>
          simp [])
      >> `n < LENGTH rs` by fs [] >> `q + 8 * SUC n = q + 8 + 8 * n` by decide_tac >>
      asm_simp_tac std_ss [EL, TL])
  >> rpt strip_tac >> `s2.gpr r = s1.gpr r` by (first_x_assum irule >> first_assum ACCEPT_TAC) >> asm_simp_tac std_ss [upd]
QED

Theorem sds_run:
  !rs q s. m64_ok s /\ code_at s.MEM s.PC (sds b q rs) /\ ~MEM 0w rs /\ b <> 0w /\ aligned 3 (s.gpr b) /\ q MOD 8 = 0 /\
           q + 8 * LENGTH rs <= 32768 /\ w2n (s.gpr b) + q + 8 * LENGTH rs <= dimword (:64) /\
           (!c. q <= c /\ c < q + 8 * LENGTH rs ==> ~in_rng s.PC (4 * LENGTH rs) (s.gpr b + n2w c)) ==>
           ?s'. nexts (LENGTH rs) s = SOME s' /\ m64_ok s' /\ s'.gpr = s.gpr /\ s'.PC = s.PC + n2w (4 * LENGTH rs) /\
                (!j. j < LENGTH rs ==> rd64 s'.MEM (s.gpr b + n2w (q + 8 * j)) = s.gpr (EL j rs)) /\
                (!x. (!c. q <= c /\ c < q + 8 * LENGTH rs ==> x <> s.gpr b + n2w c) ==> s'.MEM x = s.MEM x)
Proof
  Induct >- (rpt strip_tac >> qexists_tac `s` >> simp [CONJUNCT1 nexts_def]) >>
  rpt gen_tac >> rewrite_tac [sds_cons, code_at_def, LENGTH, MEM, DE_MORGAN_THM] >> strip_tac >>
  `h <> 0w /\ q < 32768 /\ q + 8 + 8 * LENGTH rs <= 32768 /\ (q + 8) MOD 8 = 0 /\ 4 * LENGTH rs < 2 ** 60 /\
   4 * SUC (LENGTH rs) = 4 * LENGTH rs + 4 /\ w2n (s.gpr b) + (q + 8) + 8 * LENGTH rs <= dimword (:64) /\
   q + 8 * SUC (LENGTH rs) = q + 8 + 8 * LENGTH rs /\ 4 * LENGTH rs <= dimword (:64)` by
    (rpt conj_tac >- metis_tac [] >> fs [arithmeticTheory.MULT_SUC, arithmeticTheory.ADD_MODULUS]) >>
  `NextStateMIPS s = SOME (set_mem s (wr64 s.MEM (s.gpr b + n2w q) (s.gpr h)))` by (irule sd_one >> asm_rewrite_tac []) >>
  qabbrev_tac `s1 = set_mem s (wr64 s.MEM (s.gpr b + n2w q) (s.gpr h))` >>
  `m64_ok s1 /\ s1.PC = s.PC + 4w /\ s1.MEM = wr64 s.MEM (s.gpr b + n2w q) (s.gpr h) /\ s1.gpr = s.gpr`
    by (qunabbrev_tac `s1` >> irule ok_mem >> first_assum ACCEPT_TAC) >>
  `!x. (!j. j < 8 ==> x <> s.gpr b + n2w (q + j)) ==> s1.MEM x = s.MEM x`
    by (rpt strip_tac >> asm_rewrite_tac [] >> irule wr64_out >> rewrite_tac [add_assoc] >> first_assum ACCEPT_TAC) >>
  (* the rest of the code is outside what the first store writes, and outside what the rest store *)
  `!c x. q <= c /\ c < q + 8 + 8 * LENGTH rs /\ in_rng (s.PC + 4w) (4 * LENGTH rs) x ==> x <> s.gpr b + n2w c`
    by (rpt strip_tac >> pop_assum SUBST_ALL_TAC >>
        `in_rng s.PC (4 * LENGTH rs + 4) (s.gpr b + n2w c)` by (irule rng_shift >> asm_rewrite_tac []) >>
        qpat_x_assum `!c. q <= c /\ _ ==> ~in_rng _ _ _` (qspec_then `c` mp_tac) >> asm_rewrite_tac [] >> fs []) >>
  `!x. in_rng (s.PC + 4w) (4 * LENGTH rs) x ==> s1.MEM x = s.MEM x`
    by (rpt strip_tac >> qpat_x_assum `!x. (!j. j < 8 ==> _) ==> _` irule >> rpt strip_tac >> pop_assum SUBST_ALL_TAC >>
        qpat_x_assum `!c x. _ ==> x <> _` (qspecl_then [`q + j`, `s.gpr b + n2w (q + j)`] mp_tac) >> asm_rewrite_tac [] >> fs []) >>
  `code_at s1.MEM s1.PC (sds b (q + 8) rs)`
    by (MATCH_MP_TAC (Q.GENL [`m`, `R`] (SPEC_ALL code_at_agree)) >>
        qexistsl_tac [`s.MEM`, `in_rng (s.PC + 4w) (4 * LENGTH rs)`] >> rpt conj_tac
        >- asm_rewrite_tac []
        >- (asm_rewrite_tac [code_in_def, lds_len] >> rpt strip_tac >> irule in_rng_at >> fs [])
        >> first_assum ACCEPT_TAC) >>
  first_x_assum (qspecl_then [`q + 8`, `s1`] mp_tac) >> impl_tac
  >- (asm_rewrite_tac [] >> rpt strip_tac >>
      qpat_x_assum `!c x. _ ==> x <> _` (qspecl_then [`c`, `s.gpr b + n2w c`] mp_tac) >> asm_rewrite_tac [] >> fs []) >>
  disch_then (qx_choose_then `s2` strip_assume_tac) >>
  `nexts (SUC (LENGTH rs)) s = SOME s2` by asm_simp_tac (srw_ss()) [CONJUNCT2 nexts_def] >>
  `s2.PC = s.PC + n2w (4 * SUC (LENGTH rs))`
    by (asm_rewrite_tac [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >>
        metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]) >>
  `rd64 s2.MEM (s.gpr b + n2w q) = s.gpr h`
    by (`rd64 s2.MEM (s.gpr b + n2w q) = rd64 s1.MEM (s.gpr b + n2w q)`
          by (irule rd64_frame >> rpt strip_tac >>
              qpat_x_assum `!x. (!c. q + 8 <= c /\ _ ==> _) ==> _` irule >> rpt strip_tac >>
              pop_assum mp_tac >> asm_rewrite_tac [add_assoc, wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11] >>
              `q + j < dimword (:64) /\ c < dimword (:64)` by fs [] >> fs []) >>
        asm_rewrite_tac [rd64_wr64]) >>
  `!j. j < SUC (LENGTH rs) ==> rd64 s2.MEM (s.gpr b + n2w (q + 8 * j)) = s.gpr (EL j (h::rs))`
    by (Cases >> rpt strip_tac
        >- (simp_tac std_ss [EL, HD, arithmeticTheory.MULT_CLAUSES, arithmeticTheory.ADD_CLAUSES] >> first_assum ACCEPT_TAC)
        >> `n < LENGTH rs` by fs [] >> `q + 8 * SUC n = q + 8 + 8 * n` by decide_tac >>
        qpat_x_assum `!j. j < LENGTH rs ==> _` (qspec_then `n` mp_tac) >> asm_simp_tac std_ss [EL, TL]) >>
  `!x. (!c. q <= c /\ c < q + 8 * SUC (LENGTH rs) ==> x <> s.gpr b + n2w c) ==> s2.MEM x = s.MEM x`
    by (rpt strip_tac >>
        `s2.MEM x = s1.MEM x`
          by (qpat_x_assum `!x. (!c. q + 8 <= c /\ _ ==> _) ==> _` irule >> rpt strip_tac >>
              qpat_x_assum `!c. q <= c /\ _ ==> x <> _` (qspec_then `c` mp_tac) >> fs []) >>
        `s1.MEM x = s.MEM x`
          by (qpat_x_assum `!x. (!j. j < 8 ==> _) ==> _` irule >> rpt strip_tac >>
              qpat_x_assum `!c. q <= c /\ _ ==> x <> _` (qspec_then `q + j` mp_tac) >> fs []) >>
        asm_rewrite_tac []) >>
  qexists_tac `s2` >> asm_rewrite_tac []
QED

(* ---- The shared code ----

   The frame, 112 bytes at sp: the caller's s0 to s8 and ra at 0 to 72, the control block's address at 80, vm_step's at 88, and the
   function's own at 96. The control block is hol/vm's, each field a doubleword: the pc at 0, the fuel at 8, the status at 16, the
   halt value at 24, and the addresses of the registers, at 32, and of the memory, at 40, and the memory's size, at 48. *)

Definition saved_def:
  saved = [16w; 17w; 18w; 19w; 20w; 21w; 22w; 23w; 30w; 31w] : word5 list
End

(* 0: the frame, and in it the caller's registers, the control block's address (a0), vm_step's (a1) and the function's (t9). *)
Definition enter_code_def:
  enter_code = [ArithI (DADDIU (29w, 29w, -112w))] ++ sds 29w 0 (saved ++ [4w; 5w; 25w])
End

(* 14: out, to 79, when the status is not Running (0). *)
Definition status_code_def:
  status_code = [Load (LD (4w, 13w, 16w)); ArithR (XOR (13w, 13w, 14w)); Branch (BEQ (13w, 14w, boff 16 20)); nop;
                 b_to 18 79; nop]
End

(* 20: the memory's base and size, the fuel, the VM's registers, and the pc in t9. *)
Definition reload_code_def:
  reload_code = [Load (LD (4w, 5w, 40w)); Load (LD (4w, 7w, 48w)); Load (LD (4w, 6w, 8w)); Load (LD (4w, 13w, 32w))] ++
                lds 13w 0 vregs ++ [Load (LD (4w, 25w, 0w))]
End

(* 41: to the block of the pc in t9, through the table at 92, when it is below n; else to the hand-over at 54. *)
Definition dispatch_code_def:
  dispatch_code n =
    li_code 13w (n2w n) ++
    [ArithR (SLTU (25w, 13w, 14w)); ArithR (XOR (13w, 13w, 15w)); Branch (BEQ (14w, 15w, boff 45 54)); nop;
     Shift (DSLL (25w, 14w, 2w)); Load (LD (29w, 13w, 96w)); ArithR (DADDU (14w, 13w, 14w)); Load (LWU (14w, 15w, 368w));
     ArithR (DADDU (15w, 13w, 15w)); Branch (JR 15w); nop]
End

(* 54, the blocks' hand-over, with the pc in t9 and the fuel in a2: both, and the VM's registers, back to the control block; the
   call of vm_step; the control block's address again; and to the status. *)
Definition step_code_def:
  step_code =
    [Store (SD (4w, 25w, 0w)); Store (SD (4w, 6w, 8w)); Load (LD (4w, 13w, 32w))] ++ sds 13w 0 vregs ++
    [Load (LD (29w, 25w, 88w)); Branch (JALR (25w, 31w)); nop; Load (LD (29w, 4w, 80w)); b_to 77 14; nop]
End

(* 79: the caller's registers back, the frame off, and return. *)
Definition leave_code_def:
  leave_code = lds 29w 0 saved ++ [ArithI (DADDIU (29w, 29w, 112w)); Branch (JR 31w); nop]
End

Definition shared_def:
  shared n = enter_code ++ status_code ++ reload_code ++ dispatch_code n ++ step_code ++ leave_code
End

(* ---- The function ---- *)

Definition blen_def:
  blen p i = LENGTH (block (K 0) 54 p 0 i)
End

(* Where the block for pc i starts: after the shared code and the table. *)
Definition loc_def:
  loc p i = 92 + p.code_len + SUM (GENLIST (blen p) i)
End

(* Whether every branch reaches. *)
Definition fits_def:
  fits p <=> loc p p.code_len < 16384
End

(* Entry i of the table: block i's offset from the function's start. *)
Definition tab_def:
  tab p i : word32 = n2w (4 * loc p i)
End

Definition blk_words_def:
  blk_words p i = MAP enc (block (loc p) 54 p (loc p i) i)
End

Definition m64_words_def:
  m64_words p =
    if fits p then MAP enc (shared p.code_len) ++ GENLIST (tab p) p.code_len ++ FLAT (GENLIST (blk_words p) p.code_len)
    else MAP enc (shared 0)
End

(* The pcs the shared code dispatches to a block. *)
Definition dn_def:
  dn p = if fits p then p.code_len else 0
End

(* ---- Memory ---- *)

Definition words_at_def:
  (words_at m a [] <=> T) /\
  (words_at m a (w :: ws) <=> word_at m a w /\ words_at m (a + 4w) ws)
End

(* Where things are: the control block, the register block, the VM's memory, vm_step, and the frame. *)
Datatype:
  mcx = <| ck : word64 ; cr : word64 ; cm : word64 ; cfn : word64 ; csp : word64 |>
End

(* The machine state s, as hol/vm's rep has it, with the status by its code sc. *)
Definition cb_def:
  cb sc cx p (s : state) M <=>
    rd64 M cx.ck = n2w s.pc /\ rd64 M (cx.ck + 8w) = n2w s.fuel /\ rd64 M (cx.ck + 16w) = sc s.stat /\
    (!v. s.stat = Halted v ==> rd64 M (cx.ck + 24w) = v) /\
    rd64 M (cx.ck + 32w) = cx.cr /\ rd64 M (cx.ck + 40w) = cx.cm /\ rd64 M (cx.ck + 48w) = n2w p.mem_size /\
    (!j. j < 16 ==> rd64 M (cx.cr + n2w (8 * j)) = s.regs j) /\
    (!j. j < p.mem_size ==> M (cx.cm + n2w j) = s.mem j) /\
    s.pc < dimword (:64) /\ s.fuel < dimword (:64)
End

(* Addresses are aligned, nothing wraps, and nothing overlaps: the control block, the registers, the memory, the frame (sp after
   the function makes it) and the code. *)
Definition lay_ok_def:
  lay_ok cx p base (ws : word32 list) <=>
    aligned 3 cx.ck /\ aligned 3 cx.cr /\ aligned 3 cx.csp /\ aligned 3 base /\ aligned 2 cx.cfn /\
    w2n base + 4 * LENGTH ws < dimword (:64) /\ w2n cx.ck + 56 < dimword (:64) /\ w2n cx.cr + 128 < dimword (:64) /\
    w2n cx.csp + 112 < dimword (:64) /\ w2n cx.cm + p.mem_size <= dimword (:64) /\
    apart cx.ck 56 cx.cr 128 /\ apart cx.ck 56 cx.cm p.mem_size /\ apart cx.ck 56 cx.csp 112 /\
    apart cx.ck 56 base (4 * LENGTH ws) /\ apart cx.cr 128 cx.cm p.mem_size /\ apart cx.cr 128 cx.csp 112 /\
    apart cx.cr 128 base (4 * LENGTH ws) /\ apart cx.cm p.mem_size cx.csp 112 /\ apart cx.cm p.mem_size base (4 * LENGTH ws) /\
    apart cx.csp 112 base (4 * LENGTH ws)
End

(* What the function writes: the pc and fuel, the registers, and its frame. Inv is whatever else vm_step needs of memory, and it
   holds of any memory that differs only there. *)
Definition own_def:
  own cx z <=> in_rng cx.ck 16 z \/ in_rng cx.cr 128 z \/ in_rng cx.csp 112 z
End

Definition inv_ok_def:
  inv_ok cx Inv <=> !M M'. Inv M /\ (!z. ~own cx z ==> M' z = M z) ==> Inv M'
End

(* ---- Steps of the processor and of the host's world ---- *)

Definition m64_next_def:
  m64_next s s' <=> NextStateMIPS s = SOME s'
End

Definition sys_def:
  sys ext (a : mips_state # 'w) (b : mips_state # 'w) <=> (m64_next (FST a) (FST b) /\ SND b = SND a) \/ ext a b
End

Theorem sys_nexts:
  !k s s' w. nexts k s = SOME s' ==> RTC (sys ext) (s, w) (s', w)
Proof
  Induct >- simp [nexts_def, relationTheory.RTC_REFL] >>
  rw [nexts_def] >> Cases_on `NextStateMIPS s` >> fs [] >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(x, w)` >> simp [sys_def, m64_next_def]
QED

Theorem sys_reach:
  reach s s' ==> RTC (sys ext) (s, w) (s', w)
Proof
  rw [reach_def] >> metis_tac [sys_nexts]
QED

Theorem sys_trans:
  RTC (sys ext) a b /\ RTC (sys ext) b c ==> RTC (sys ext) a c
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* The registers a call keeps under n64: s0 to s7, gp, sp and s8. *)
Definition callee_def:
  callee (r : word5) <=> r = 16w \/ r = 17w \/ r = 18w \/ r = 19w \/ r = 20w \/ r = 21w \/ r = 22w \/ r = 23w \/ r = 28w \/
                         r = 29w \/ r = 30w
End

(* The assumption. From a call of vm_step, at its address with it in t9 too, the control block's address in a0 and the control
   block holding a running state s, the processor and the world reach the return address with the control block holding the state
   one step leaves, and the world that step leaves; the registers n64 keeps are kept, and so are the frame and the code. *)
Definition vm_call_ok_def:
  vm_call_ok ext sc fo host cx p base ws Inv <=>
    !ms s (w : 'w).
      cb sc cx p s ms.MEM /\ s.stat = Running /\ Inv ms.MEM /\ m64_ok ms /\ ms.PC = cx.cfn /\ ms.gpr 25w = cx.cfn /\
      ms.gpr 4w = cx.ck /\ ms.gpr 29w = cx.csp /\ aligned 2 (ms.gpr 31w) ==>
      ?ms'. RTC (sys ext) (ms, w) (ms', SND (step fo host p s w)) /\ m64_ok ms' /\ ms'.PC = ms.gpr 31w /\
            (!r. callee r ==> ms'.gpr r = ms.gpr r) /\ cb sc cx p (FST (step fo host p s w)) ms'.MEM /\ Inv ms'.MEM /\
            !z. in_rng cx.csp 112 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
End

(* ---- The layout ---- *)

Theorem code_words:
  !is a. code_at m a is <=> words_at m a (MAP enc is)
Proof
  Induct >> simp [code_at_def, words_at_def]
QED

Theorem words_append:
  !xs a. words_at m a (xs ++ ys) <=> words_at m a xs /\ words_at m (a + n2w (4 * LENGTH xs)) ys
Proof
  Induct >> asm_simp_tac (srw_ss()) [words_at_def, arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, CONJ_ASSOC]
QED

Theorem words_el:
  !ws a j. words_at m a ws /\ j < LENGTH ws ==> word_at m (a + n2w (4 * j)) (EL j ws)
Proof
  Induct >> simp [words_at_def] >> rpt strip_tac >> Cases_on `j` >> fs [] >>
  first_x_assum drule_all >>
  `a + 4w + n2w (4 * n) = a + n2w (4 * SUC n)`
    by simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> simp []
QED

Theorem words_code:
  words_at m base (a ++ MAP enc is ++ rest) ==> code_at m (at base (LENGTH a)) is
Proof
  rw [words_append, code_words, at_def]
QED

(* Code kept by any write outside it. *)
Theorem words_keep:
  !ws a. words_at m a ws /\ (!j. j < 4 * LENGTH ws ==> m' (a + n2w j) = m (a + n2w j)) ==> words_at m' a ws
Proof
  Induct >- simp [words_at_def] >> rewrite_tac [words_at_def, LENGTH] >> rpt gen_tac >> strip_tac >>
  `!j. j < 4 * LENGTH ws ==> m' (a + 4w + n2w j) = m (a + 4w + n2w j)`
    by (rpt strip_tac >> rewrite_tac [add_assoc] >> first_x_assum irule >> fs [arithmeticTheory.MULT_SUC]) >>
  `!j. j < 4 ==> m' (a + n2w j) = m (a + n2w j)` by (rpt strip_tac >> first_x_assum irule >> fs []) >>
  conj_tac
  >- (qpat_x_assum `word_at m a h` mp_tac >> rewrite_tac [word_at_def] >>
      map_every (fn k => qpat_assum `!j. j < 4 ==> _` (qspec_then k (assume_tac o SIMP_RULE (srw_ss()) [])))
        [`0`, `1`, `2`, `3`] >> strip_tac >> asm_rewrite_tac [])
  >> first_x_assum irule >> asm_rewrite_tac []
QED

Theorem words_out:
  words_at m base ws /\ w2n base + 4 * LENGTH ws < dimword (:64) /\
  (!z. in_rng base (4 * LENGTH ws) z ==> m' z = m z) ==> words_at m' base ws
Proof
  strip_tac >> irule words_keep >> qexists_tac `m` >> asm_rewrite_tac [] >> rpt strip_tac >> first_x_assum irule >>
  irule in_rng_at >> fs []
QED

Theorem block_len:
  LENGTH (block lc hs p h i) = LENGTH (block lc' hs' p h' i)
Proof
  simp [block_def] >> Cases_on `fetch p i` >> simp [stub_def, li_code_def] >> rw [fuel_code_def] >> metis_tac [ins_len]
QED

Theorem flat_split[local]:
  !n i. i < n ==> ?rest. FLAT (GENLIST f n) = FLAT (GENLIST f i) ++ f i ++ rest
Proof
  Induct >> rw [GENLIST, SNOC_APPEND, FLAT_APPEND] >> Cases_on `i = n` >> fs [] >>
  `i < n` by decide_tac >> res_tac >> qexists_tac `rest ++ f n` >> simp []
QED

Theorem flat_len[local]:
  !n. LENGTH (FLAT (GENLIST f n)) = SUM (GENLIST (\i. LENGTH (f i)) n)
Proof
  Induct >> simp [GENLIST, SNOC_APPEND, FLAT_APPEND, SUM_APPEND]
QED

Theorem sum_mono[local]:
  !n i. i < n ==> SUM (GENLIST f i) + f i <= SUM (GENLIST f n)
Proof
  Induct >> rw [GENLIST, SUM_SNOC] >> Cases_on `i = n` >> fs [] >> `i < n` by decide_tac >> res_tac >> decide_tac
QED

Theorem blk_len[local]:
  (\i. LENGTH (blk_words p i)) = blen p
Proof
  rw [FUN_EQ_THM, blk_words_def, blen_def] >> metis_tac [block_len]
QED

Theorem part_lens:
  LENGTH enter_code = 14 /\ LENGTH status_code = 6 /\ LENGTH reload_code = 21 /\ LENGTH (dispatch_code n) = 13 /\
  LENGTH step_code = 25 /\ LENGTH leave_code = 13 /\ LENGTH (shared n) = 92 /\ LENGTH saved = 10 /\ LENGTH vregs = 16
Proof
  simp [shared_def, enter_code_def, status_code_def, reload_code_def, dispatch_code_def, step_code_def, leave_code_def,
        lds_len, saved_def, vregs_def, li_code_def]
QED

Theorem words_len:
  LENGTH (m64_words p) = if fits p then loc p p.code_len else 92
Proof
  rw [m64_words_def, part_lens, loc_def, flat_len, blk_len]
QED

Theorem words_small:
  LENGTH (m64_words p) < 16384
Proof
  rw [words_len] >> fs [fits_def]
QED

Theorem words_shared:
  ?rest. m64_words p = MAP enc (shared (dn p)) ++ rest
Proof
  Cases_on `fits p` >> simp [dn_def, m64_words_def]
QED

Theorem loc_bounds:
  fits p /\ i < p.code_len ==>
  92 + p.code_len <= loc p i /\ loc p i + blen p i <= loc p p.code_len /\ loc p p.code_len < 16384
Proof
  strip_tac >> fs [fits_def, loc_def] >> `SUM (GENLIST (blen p) i) + blen p i <= SUM (GENLIST (blen p) p.code_len)`
    by metis_tac [sum_mono] >> decide_tac
QED

Theorem words_tab:
  fits p /\ i < p.code_len ==> EL (92 + i) (m64_words p) = tab p i
Proof
  rw [m64_words_def, EL_APPEND_EQN, part_lens]
QED

Theorem words_block:
  fits p /\ i < p.code_len ==>
  ?a rest. m64_words p = a ++ MAP enc (block (loc p) 54 p (loc p i) i) ++ rest /\ LENGTH a = loc p i
Proof
  rw [m64_words_def] >>
  `?rest. FLAT (GENLIST (blk_words p) p.code_len) = FLAT (GENLIST (blk_words p) i) ++ blk_words p i ++ rest`
    by metis_tac [flat_split] >>
  qexistsl_tac [`MAP enc (shared p.code_len) ++ GENLIST (tab p) p.code_len ++ FLAT (GENLIST (blk_words p) i)`, `rest`] >>
  asm_rewrite_tac [GSYM blk_words_def] >> simp [part_lens, flat_len, blk_len, loc_def]
QED

(* ---- Runs of the machine ---- *)

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  Induct >> simp [run_def, arithmeticTheory.ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp []
QED

Theorem run_1r:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem run_long:
  s.fuel < n ==> run fo host n p s w = run fo host (SUC s.fuel) p s w
Proof
  strip_tac >> `?d. n = SUC s.fuel + d` by (qexists_tac `n - SUC s.fuel` >> decide_tac) >> asm_rewrite_tac [run_add] >>
  Cases_on `run fo host (SUC s.fuel) p s w` >> simp [] >>
  `q.stat <> Running` by metis_tac [termination, pairTheory.FST] >> simp [run_stopped]
QED

Theorem run_fuel:
  !j s w s' w'. run fo host j p s w = (s', w') /\ s'.stat = Running ==> s'.fuel + j <= s.fuel
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s.stat = Running` by (CCONTR_TAC >> fs [step_stopped] >> gvs [run_stopped]) >>
  `s''.stat = Running` by (CCONTR_TAC >> fs [run_stopped] >> gvs []) >>
  res_tac >>
  `0 < step_cost p s.pc` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  `step_cost p s.pc <= s.fuel` by (CCONTR_TAC >> fs [step_def, arithmeticTheory.NOT_LESS_EQUAL] >> gvs []) >>
  `s''.fuel = s.fuel - step_cost p s.pc` by metis_tac [fuel_decreases, pairTheory.FST] >> decide_tac
QED

(* ---- Ranges ---- *)

Theorem w2n_add_le:
  o' < dimword (:64) ==> w2n (y + n2w o' : word64) <= w2n y + o'
Proof
  Cases_on `y` >> rewrite_tac [wordsTheory.word_add_n2w, wordsTheory.w2n_n2w] >> rpt strip_tac >> fs [] >>
  irule arithmeticTheory.MOD_LESS_EQ >> simp []
QED

Theorem rng_sub:
  in_rng (a + n2w o') k z /\ o' + k <= n /\ n < dimword (:64) ==> in_rng a n z
Proof
  rewrite_tac [in_rng_def] >> strip_tac >>
  `z - a = (z - (a + n2w o')) + n2w o'` by rewrite_tac [wordsTheory.WORD_SUB_PLUS, wordsTheory.WORD_SUB_ADD] >>
  pop_assum SUBST1_TAC >>
  `w2n ((z - (a + n2w o')) + n2w o') <= w2n (z - (a + n2w o')) + o'` by (irule w2n_add_le >> decide_tac) >> decide_tac
QED

(* An address of a range apart from the code is not in a piece of the code. *)
Theorem code_apart:
  apart a n base (4 * L) /\ 4 * h + m <= 4 * L /\ 4 * L < dimword (:64) /\ c < n /\ n <= dimword (:64) ==>
  ~in_rng (at base h) m (a + n2w c)
Proof
  rpt strip_tac >> `in_rng base (4 * L) (a + n2w c)`
    by (MATCH_MP_TAC (Q.GENL [`k`, `o'`] rng_sub) >> qexistsl_tac [`m`, `4 * h`] >> fs [at_def]) >>
  `in_rng a n (a + n2w c)` by (irule in_rng_at >> simp []) >> fs [apart_def] >> metis_tac []
QED

Theorem apart_sym:
  apart a n b k ==> apart b k a n
Proof
  rw [apart_def] >> metis_tac []
QED

(* ---- One instruction ---- *)

Theorem setr_reach:
  m64_ok s /\ code_at s.MEM s.PC (i :: rest) /\ nz i /\ ex i s = SOME (set_r s d v) ==>
  ?s1. reach s s1 /\ m64_ok s1 /\ s1.MEM = s.MEM /\ s1.PC = s.PC + 4w /\ s1.gpr = (d =+ v) s.gpr /\
       code_at s1.MEM s1.PC rest
Proof
  strip_tac >> drule_all one_reach >> strip_tac >> qexists_tac `set_r s d v` >> asm_rewrite_tac [] >>
  simp [set_r_def, tick_def]
QED

Theorem ld_reach:
  m64_ok s /\ code_at s.MEM s.PC (Load (LD (b, d, n2w q)) :: rest) /\ b <> 0w /\ d <> 0w /\ aligned 3 (s.gpr b) /\
  q MOD 8 = 0 /\ q < 32768 ==>
  ?s1. reach s s1 /\ m64_ok s1 /\ s1.MEM = s.MEM /\ s1.PC = s.PC + 4w /\
       s1.gpr = (d =+ rd64 s.MEM (s.gpr b + n2w q)) s.gpr /\ code_at s1.MEM s1.PC rest
Proof
  rewrite_tac [code_at_def] >> strip_tac >>
  `NextStateMIPS s = SOME (set_ld s d (rd64 s.MEM (s.gpr b + n2w q)))` by (irule ld_one >> asm_rewrite_tac []) >>
  qabbrev_tac `s1 = set_ld s d (rd64 s.MEM (s.gpr b + n2w q))` >>
  `m64_ok s1 /\ s1.PC = s.PC + 4w /\ s1.MEM = s.MEM` by (qunabbrev_tac `s1` >> metis_tac [ok_ld]) >>
  `reach s s1` by (rewrite_tac [reach_def] >> qexists_tac `SUC 0` >>
                   asm_rewrite_tac [nexts_def, optionTheory.option_case_def] >> BETA_TAC >> REFL_TAC) >>
  qexists_tac `s1` >> asm_rewrite_tac [] >> qunabbrev_tac `s1` >> simp [ok_ld]
QED

Theorem lwu_reach:
  m64_ok s /\ code_at s.MEM s.PC (Load (LWU (b, d, n2w q)) :: rest) /\ b <> 0w /\ d <> 0w /\ aligned 2 (s.gpr b) /\
  q MOD 4 = 0 /\ q < 32768 ==>
  ?s1. reach s s1 /\ m64_ok s1 /\ s1.MEM = s.MEM /\ s1.PC = s.PC + 4w /\
       s1.gpr = (d =+ w2w (rd32 s.MEM (s.gpr b + n2w q))) s.gpr /\ code_at s1.MEM s1.PC rest
Proof
  rewrite_tac [code_at_def] >> strip_tac >>
  `NextStateMIPS s = SOME (set_ld s d (w2w (rd32 s.MEM (s.gpr b + n2w q))))` by (irule lwu_one >> asm_rewrite_tac []) >>
  qabbrev_tac `s1 = set_ld s d (w2w (rd32 s.MEM (s.gpr b + n2w q)))` >>
  `m64_ok s1 /\ s1.PC = s.PC + 4w /\ s1.MEM = s.MEM` by (qunabbrev_tac `s1` >> metis_tac [ok_ld]) >>
  `reach s s1` by (rewrite_tac [reach_def] >> qexists_tac `SUC 0` >>
                   asm_rewrite_tac [nexts_def, optionTheory.option_case_def] >> BETA_TAC >> REFL_TAC) >>
  qexists_tac `s1` >> asm_rewrite_tac [] >> qunabbrev_tac `s1` >> simp [ok_ld]
QED

Theorem sd_reach:
  m64_ok s /\ code_at s.MEM s.PC (Store (SD (b, d, n2w q)) :: rest) /\ b <> 0w /\ d <> 0w /\ aligned 3 (s.gpr b) /\
  q MOD 8 = 0 /\ q < 32768 /\ (!j. j < 8 ==> ~in_rng (s.PC + 4w) (4 * LENGTH rest) (s.gpr b + n2w (q + j))) ==>
  ?s1. reach s s1 /\ m64_ok s1 /\ s1.MEM = wr64 s.MEM (s.gpr b + n2w q) (s.gpr d) /\ s1.PC = s.PC + 4w /\
       s1.gpr = s.gpr /\ code_at s1.MEM s1.PC rest
Proof
  rewrite_tac [code_at_def] >> strip_tac >>
  `NextStateMIPS s = SOME (set_mem s (wr64 s.MEM (s.gpr b + n2w q) (s.gpr d)))` by (irule sd_one >> asm_rewrite_tac []) >>
  qabbrev_tac `s1 = set_mem s (wr64 s.MEM (s.gpr b + n2w q) (s.gpr d))` >>
  `m64_ok s1 /\ s1.PC = s.PC + 4w /\ s1.MEM = wr64 s.MEM (s.gpr b + n2w q) (s.gpr d) /\ s1.gpr = s.gpr`
    by (qunabbrev_tac `s1` >> irule ok_mem >> first_assum ACCEPT_TAC) >>
  qexists_tac `s1` >> asm_rewrite_tac [] >> conj_tac
  >- (rewrite_tac [reach_def] >> qexists_tac `SUC 0` >> asm_rewrite_tac [nexts_def, optionTheory.option_case_def] >>
      BETA_TAC >> REFL_TAC) >>
  MATCH_MP_TAC (Q.GENL [`m`, `R`] (SPEC_ALL code_at_agree)) >>
  qexistsl_tac [`s.MEM`, `in_rng (s.PC + 4w) (4 * LENGTH rest)`] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rewrite_tac [code_in_def] >> rpt strip_tac >> irule in_rng_at >> simp [] >>
      `LENGTH rest < 2 ** 62` suffices_by simp [] >> CCONTR_TAC >> fs [] >>
      qpat_x_assum `!j. j < 8 ==> _` (qspec_then `0` mp_tac) >> simp [in_rng_def] >>
      irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac `dimword (:64)` >> simp [wordsTheory.w2n_lt])
  >> rpt strip_tac >> asm_rewrite_tac [] >> irule wr64_out >> rpt strip_tac >> fs [add_assoc] >> metis_tac []
QED

Theorem al3_al2:
  aligned 3 (x : word64) ==> aligned 2 x
Proof
  simp [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

(* The pc after straight-line steps from at base h, as at base h'. *)
fun pc_tac extra = asm_rewrite_tac [at_two, GSYM at_add] >> simp extra;

(* ---- The parts of the shared code ---- *)

Definition parts_def:
  parts M base n <=>
    code_at M (at base 0) enter_code /\ code_at M (at base 14) status_code /\ code_at M (at base 20) reload_code /\
    code_at M (at base 41) (dispatch_code n) /\ code_at M (at base 54) step_code /\ code_at M (at base 79) leave_code
End

Theorem code_app:
  (code_at m (at base h) (l1 ++ l2) <=> code_at m (at base h) l1 /\ code_at m (at base (h + LENGTH l1)) l2) /\
  (code_at m (at base h) (i :: is) <=> word_at m (at base h) (enc i) /\ code_at m (at base (h + 1)) is)
Proof
  simp [code_at_append, code_at_def, at_add]
QED

Theorem words_parts:
  words_at M base (m64_words p) ==> parts M base (dn p)
Proof
  strip_tac >> strip_assume_tac words_shared >>
  `code_at M (at base 0) (shared (dn p))` by (fs [] >> fs [words_append, GSYM code_words, at_def]) >>
  pop_assum mp_tac >> rewrite_tac [shared_def, CONJUNCT1 code_app, parts_def, part_lens, LENGTH_APPEND] >>
  simp_tac std_ss []
QED

(* ---- 0: in ---- *)

Theorem enter_correct:
  m64_ok ms /\ ms.PC = at base 0 /\ code_at ms.MEM (at base 0) enter_code /\ ms.gpr 29w = cx.csp + 112w /\
  aligned 3 cx.csp /\ w2n cx.csp + 112 < dimword (:64) /\ apart cx.csp 112 base (4 * L) /\ 92 <= L /\
  4 * L < dimword (:64) ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.PC = at base 14 /\ ms'.gpr = (29w =+ cx.csp) ms.gpr /\
        (!j. j < 13 ==> rd64 ms'.MEM (cx.csp + n2w (8 * j)) = ms.gpr (EL j (saved ++ [4w; 5w; 25w]))) /\
        (!z. ~in_rng cx.csp 112 z ==> ms'.MEM z = ms.MEM z)
Proof
  rewrite_tac [enter_code_def, APPEND] >> strip_tac >>
  `sw2sw (-112w : word16) = -112w : word64` by EVAL_TAC >>
  `code_at ms.MEM ms.PC (ArithI (DADDIU (29w, 29w, -112w)) :: sds 29w 0 (saved ++ [4w; 5w; 25w]))` by asm_rewrite_tac [] >>
  `ex (ArithI (DADDIU (29w, 29w, -112w))) ms = SOME (set_r ms 29w cx.csp)` by simp [ex_def] >>
  `nz (ArithI (DADDIU (29w, 29w, -112w)))` by simp [nz_def] >>
  drule_all setr_reach >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.gpr 29w = cx.csp` by asm_simp_tac std_ss [upd] >>
  `ms1.PC = at base 1` by pc_tac [] >>
  `~MEM 29w (saved ++ [4w; 5w; 25w]) /\ ~MEM 0w (saved ++ [4w; 5w; 25w]) /\ LENGTH (saved ++ [4w; 5w; 25w]) = 13`
    by simp [saved_def] >>
  `!c. c < 104 ==> ~in_rng (at base 1) 52 (n2w c + cx.csp)`
    by (rpt gen_tac >> strip_tac >> once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >>
        MATCH_MP_TAC (Q.GENL [`L`, `n`] code_apart) >> qexistsl_tac [`L`, `112`] >> simp []) >>
  `w2n cx.csp + 104 <= 18446744073709551616` by fs [] >>
  mp_tac (Q.SPECL [`saved ++ [4w; 5w; 25w]`, `0`, `ms1`] (Q.INST [`b` |-> `29w`] sds_run)) >>
  impl_tac >- simp [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `reach ms1 ms2` by (rewrite_tac [reach_def] >> qexists_tac `LENGTH (saved ++ [4w; 5w; 25w])` >> first_assum ACCEPT_TAC) >>
  `reach ms ms2` by metis_tac [reach_trans] >>
  `ms2.PC = at base 14` by pc_tac [] >>
  qexists_tac `ms2` >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- (rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> simp [] >>
      `MEM (EL j (saved ++ [4w; 5w; 25w])) (saved ++ [4w; 5w; 25w])` by (irule EL_MEM >> simp []) >>
      `EL j (saved ++ [4w; 5w; 25w]) <> 29w` by (strip_tac >> fs []) >> asm_simp_tac std_ss [upd])
  >> rpt strip_tac >> `ms2.MEM z = ms1.MEM z` suffices_by simp [] >>
  first_x_assum irule >> rpt strip_tac >> qpat_x_assum `~in_rng _ _ _` mp_tac >> simp [] >>
  once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >> irule in_rng_at >> simp []
QED

(* ---- 14: the status ---- *)

Theorem status_correct:
  m64_ok ms /\ ms.PC = at base 14 /\ code_at ms.MEM (at base 14) status_code /\ aligned 3 base /\ ms.gpr 4w = k /\
  aligned 3 k /\ rd64 ms.MEM (k + 16w) = v ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\ (!r. r <> 13w /\ r <> 14w ==> ms'.gpr r = ms.gpr r) /\
        ms'.PC = if v = 0w then at base 20 else at base 79
Proof
  rewrite_tac [status_code_def] >> strip_tac >>
  `aligned 2 base` by metis_tac [al3_al2] >>
  `code_at ms.MEM ms.PC (Load (LD (4w, 13w, n2w 16)) ::
     [ArithR (XOR (13w, 13w, 14w)); Branch (BEQ (13w, 14w, boff 16 20)); nop; b_to 18 79; nop])` by fs [] >>
  mp_tac (Q.INST [`s` |-> `ms`, `b` |-> `4w`, `d` |-> `13w`, `q` |-> `16`,
                  `rest` |-> `[ArithR (XOR (13w, 13w, 14w)); Branch (BEQ (13w, 14w, boff 16 20)); nop; b_to 18 79; nop]`]
            ld_reach) >>
  impl_tac >- simp [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.gpr 13w = v` by simp [upd] >>
  `ex (ArithR (XOR (13w, 13w, 14w))) ms1 = SOME (set_r ms1 14w 0w)` by simp [ex_def] >>
  `nz (ArithR (XOR (13w, 13w, 14w)))` by simp [nz_def] >>
  drule_all setr_reach >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms2.PC = at base 16` by pc_tac [] >>
  `ms2.gpr 13w = v /\ ms2.gpr 14w = 0w` by simp [upd] >>
  `!r. r <> 13w /\ r <> 14w ==> ms2.gpr r = ms.gpr r` by simp [upd] >>
  `reach ms ms2` by metis_tac [reach_trans] >>
  `code_at ms2.MEM (at base 16) (Branch (BEQ (13w, 14w, boff 16 20)) :: nop :: [b_to 18 79; nop])` by fs [] >>
  mp_tac (Q.INST [`s` |-> `ms2`, `rs` |-> `13w`, `rt` |-> `14w`, `h` |-> `16`, `t` |-> `20`,
                  `rest` |-> `[b_to 18 79; nop]`] beq_reach) >>
  impl_tac >- simp [] >> strip_tac >>
  Cases_on `v = 0w` >> fs []
  >- (qexists_tac `tock ms2 (at base 20)` >> simp [tock_fields] >> metis_tac [reach_trans]) >>
  mp_tac (Q.INST [`s` |-> `tock ms2 (at base 18)`, `h` |-> `18`, `t` |-> `79`] b_to_reach) >>
  `code_at ms.MEM (at base 18) [b_to 18 79; nop]` by (qpat_x_assum `code_at ms.MEM (at base 14) _` mp_tac >> simp [code_app]) >>
  impl_tac >- fs [tock_fields] >> strip_tac >>
  qexists_tac `tock (tock ms2 (at base 18)) (at base 79)` >> simp [tock_fields] >> metis_tac [reach_trans]
QED

(* ---- 79: out ---- *)

Theorem leave_correct:
  m64_ok ms /\ ms.PC = at base 79 /\ code_at ms.MEM (at base 79) leave_code /\ ms.gpr 29w = sp /\ aligned 3 sp /\
  aligned 2 (rd64 ms.MEM (sp + 72w)) ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = rd64 ms.MEM (sp + 72w) /\ ms'.gpr 29w = sp + 112w /\
        (!j. j < 10 ==> ms'.gpr (EL j saved) = rd64 ms.MEM (sp + n2w (8 * j))) /\
        (!r. ~MEM r saved /\ r <> 29w ==> ms'.gpr r = ms.gpr r)
Proof
  rewrite_tac [leave_code_def, code_at_append] >> strip_tac >>
  `ALL_DISTINCT saved /\ ~MEM 29w saved /\ ~MEM 0w saved /\ LENGTH saved = 10 /\ EL 9 saved = 31w` by simp [saved_def] >>
  mp_tac (Q.SPECL [`saved`, `0`, `ms`] (Q.INST [`b` |-> `29w`] lds_run)) >> impl_tac >- simp [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.PC = at base 89` by pc_tac [] >>
  `ms1.gpr 29w = sp` by simp [] >>
  `code_at ms1.MEM ms1.PC (ArithI (DADDIU (29w, 29w, 112w)) :: [Branch (JR 31w); nop])`
    by (qpat_x_assum `code_at _ (_ + _) _` mp_tac >> simp [GSYM at_add, lds_len]) >>
  `sw2sw (112w : word16) = 112w : word64` by EVAL_TAC >>
  `ex (ArithI (DADDIU (29w, 29w, 112w))) ms1 = SOME (set_r ms1 29w (sp + 112w))` by simp [ex_def] >>
  `nz (ArithI (DADDIU (29w, 29w, 112w)))` by simp [nz_def] >>
  drule_all setr_reach >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms1.gpr 31w = rd64 ms.MEM (sp + 72w)` by (first_x_assum (qspec_then `9` mp_tac) >> simp []) >>
  `ms2.gpr 31w = rd64 ms.MEM (sp + 72w)` by simp [upd] >>
  `nexts 2 ms2 = SOME (tock ms2 (ms2.gpr 31w))` by (irule jr_step >> fs [code_at_def]) >>
  `reach ms ms1` by (rewrite_tac [reach_def] >> qexists_tac `LENGTH saved` >> first_assum ACCEPT_TAC) >>
  `reach ms2 (tock ms2 (ms2.gpr 31w))` by (rewrite_tac [reach_def] >> qexists_tac `2` >> first_assum ACCEPT_TAC) >>
  `reach ms (tock ms2 (ms2.gpr 31w))` by metis_tac [reach_trans] >>
  `m64_ok (tock ms2 (ms2.gpr 31w))` by (irule (cj 1 tock_ok) >> asm_rewrite_tac []) >>
  `!j. j < 10 ==> ms2.gpr (EL j saved) = rd64 ms.MEM (sp + n2w (8 * j))`
    by (rpt strip_tac >> `MEM (EL j saved) saved` by (irule EL_MEM >> simp []) >>
        `EL j saved <> 29w /\ 29w <> EL j saved` by (conj_tac >> strip_tac >> fs []) >> simp [upd]) >>
  `!r. ~MEM r saved /\ r <> 29w ==> ms2.gpr r = ms.gpr r` by (rpt strip_tac >> simp [upd]) >>
  `ms2.gpr 29w = sp + 112w /\ ms2.MEM = ms.MEM` by simp [upd] >>
  qpat_x_assum `ms2.gpr = _` kall_tac >>
  qexists_tac `tock ms2 (ms2.gpr 31w)` >> asm_rewrite_tac [tock_fields]
QED

(* ---- Steps found by their code ---- *)

Theorem ld_reachc:
  code_at s.MEM s.PC (Load (LD (b, d, n2w q)) :: rest) ==>
  m64_ok s /\ b <> 0w /\ d <> 0w /\ aligned 3 (s.gpr b) /\ q MOD 8 = 0 /\ q < 32768 ==>
  ?s1. reach s s1 /\ m64_ok s1 /\ s1.MEM = s.MEM /\ s1.PC = s.PC + 4w /\
       s1.gpr = (d =+ rd64 s.MEM (s.gpr b + n2w q)) s.gpr /\ code_at s1.MEM s1.PC rest
Proof
  metis_tac [ld_reach]
QED

Theorem lwu_reachc:
  code_at s.MEM s.PC (Load (LWU (b, d, n2w q)) :: rest) ==>
  m64_ok s /\ b <> 0w /\ d <> 0w /\ aligned 2 (s.gpr b) /\ q MOD 4 = 0 /\ q < 32768 ==>
  ?s1. reach s s1 /\ m64_ok s1 /\ s1.MEM = s.MEM /\ s1.PC = s.PC + 4w /\
       s1.gpr = (d =+ w2w (rd32 s.MEM (s.gpr b + n2w q))) s.gpr /\ code_at s1.MEM s1.PC rest
Proof
  metis_tac [lwu_reach]
QED

fun ld_tac nm = qpat_x_assum `code_at _ _ (Load (LD _) :: _)` (fn th => mp_tac (MATCH_MP ld_reachc th)) >>
                impl_tac >- simp [] >> disch_then (qx_choose_then nm strip_assume_tac);

fun ac_tac t = rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> t;
fun rt m = irule reach_trans >> qexists_tac m >> conj_tac >> first_assum ACCEPT_TAC;

(* The instruction i, which writes d, from the code at the newest state. *)
fun sr_tac nm = drule_all setr_reach >> disch_then (qx_choose_then nm strip_assume_tac);

(* ---- 20: the VM's state into registers ---- *)

Theorem vregs_facts:
  ALL_DISTINCT vregs /\ ~MEM 13w vregs /\ ~MEM 0w vregs /\ LENGTH vregs = 16 /\ (!j. j < 16 ==> EL j vregs = vreg j) /\
  (!r. MEM r vregs <=> ?j. j < 16 /\ r = vreg j)
Proof
  rpt conj_tac >- simp [vregs_def] >- simp [vregs_def] >- simp [vregs_def] >- simp [vregs_def] >- simp [vreg_def] >>
  simp [MEM_EL, vreg_def, vregs_def] >> metis_tac []
QED

Theorem reload_correct:
  m64_ok ms /\ ms.PC = at base 20 /\ code_at ms.MEM (at base 20) reload_code /\ ms.gpr 4w = cx.ck /\
  aligned 3 cx.ck /\ aligned 3 cx.cr /\ cb sc cx p s ms.MEM ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base 41 /\ m64_regs s ms' /\
        ms'.gpr 5w = cx.cm /\ ms'.gpr 7w = n2w p.mem_size /\ ms'.gpr 6w = n2w s.fuel /\ ms'.gpr 25w = n2w s.pc /\
        (!r. r <> 5w /\ r <> 6w /\ r <> 7w /\ r <> 13w /\ r <> 25w /\ (!j. j < 16 ==> r <> vreg j) ==>
             ms'.gpr r = ms.gpr r)
Proof
  rewrite_tac [reload_code_def, APPEND] >> strip_tac >>
  qpat_x_assum `cb _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [cb_def]) >>
  `code_at ms.MEM ms.PC (Load (LD (4w, 5w, n2w 40)) :: Load (LD (4w, 7w, n2w 48)) :: Load (LD (4w, 6w, n2w 8)) ::
                         Load (LD (4w, 13w, n2w 32)) :: (lds 13w 0 vregs ++ [Load (LD (4w, 25w, n2w 0))]))`
    by asm_rewrite_tac [] >>
  ld_tac `ms1` >> `ms1.gpr 5w = cx.cm /\ ms1.gpr 4w = cx.ck` by simp [upd] >>
  ld_tac `ms2` >> `ms2.gpr 7w = n2w p.mem_size /\ ms2.gpr 4w = cx.ck` by simp [upd] >>
  ld_tac `ms3` >> `ms3.gpr 6w = n2w s.fuel /\ ms3.gpr 4w = cx.ck` by simp [upd] >>
  ld_tac `ms4` >> `ms4.gpr 13w = cx.cr /\ ms4.gpr 4w = cx.ck /\ ms4.gpr 5w = cx.cm /\ ms4.gpr 7w = n2w p.mem_size /\
                   ms4.gpr 6w = n2w s.fuel` by simp [upd] >>
  `ms4.MEM = ms.MEM /\ ms4.PC = at base 24` by pc_tac [] >>
  `!r. r <> 5w /\ r <> 6w /\ r <> 7w /\ r <> 13w ==> ms4.gpr r = ms.gpr r` by simp [upd] >>
  `reach ms ms2` by rt `ms1` >> `reach ms ms3` by rt `ms2` >> `reach ms ms4` by rt `ms3` >>
  rpt (qpat_x_assum `_.gpr = _` kall_tac) >>
  qpat_x_assum `code_at ms4.MEM ms4.PC _` (strip_assume_tac o REWRITE_RULE [code_at_append]) >>
  `~MEM 4w vregs /\ ~MEM 5w vregs /\ ~MEM 6w vregs /\ ~MEM 7w vregs` by (rewrite_tac [vregs_def] >> EVAL_TAC) >>
  `ALL_DISTINCT vregs /\ ~MEM 13w vregs /\ ~MEM 0w vregs /\ LENGTH vregs = 16` by simp [vregs_facts] >>
  mp_tac (Q.SPECL [`vregs`, `0`, `ms4`] (Q.INST [`b` |-> `13w`] lds_run)) >> impl_tac >- simp [] >>
  disch_then (qx_choose_then `ms5` strip_assume_tac) >>
  `ms5.PC = at base 40` by pc_tac [] >>
  `ms5.gpr 4w = cx.ck` by simp [] >>
  `code_at ms5.MEM ms5.PC (Load (LD (4w, 25w, n2w 0)) :: [])`
    by (qpat_x_assum `code_at _ (ms4.PC + _) _` mp_tac >>
        qpat_x_assum `ms5.PC = ms4.PC + _` (fn th => rewrite_tac [th, lds_len]) >>
        qpat_x_assum `ms5.MEM = _` (fn th => rewrite_tac [th])) >>
  ld_tac `ms6` >>
  `reach ms4 ms5` by (rewrite_tac [reach_def] >> qexists_tac `LENGTH vregs` >> first_assum ACCEPT_TAC) >>
  `reach ms ms5` by rt `ms4` >> `reach ms ms6` by rt `ms5` >>
  `ms6.gpr 25w = n2w s.pc` by simp [upd] >>
  `!r. r <> 25w ==> ms6.gpr r = ms5.gpr r` by simp [upd] >>
  qpat_x_assum `ms6.gpr = _` kall_tac >>
  `ms6.MEM = ms.MEM` by asm_rewrite_tac [] >>
  `ms6.PC = at base 41` by pc_tac [] >>
  `m64_regs s ms6`
    by (rw [m64_regs_def] >> `vreg j <> 25w` by (strip_tac >> imp_res_tac vreg_not >> fs [scratch_def]) >>
        `EL j vregs = vreg j` by simp [vregs_facts] >>
        qpat_x_assum `!r. r <> 25w ==> _` (qspec_then `vreg j` mp_tac) >> asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
        qpat_x_assum `!j. j < LENGTH vregs ==> _` (qspec_then `j` mp_tac) >>
        asm_rewrite_tac [arithmeticTheory.ADD_CLAUSES] >> disch_then SUBST1_TAC >>
        qpat_x_assum `!j. j < 16 ==> rd64 ms.MEM _ = _` (qspec_then `j` mp_tac) >> asm_rewrite_tac []) >>
  `ms6.gpr 5w = cx.cm /\ ms6.gpr 7w = n2w p.mem_size /\ ms6.gpr 6w = n2w s.fuel` by simp [] >>
  `!r. r <> 5w /\ r <> 6w /\ r <> 7w /\ r <> 13w /\ r <> 25w /\ (!j. j < 16 ==> r <> vreg j) ==> ms6.gpr r = ms.gpr r`
    by (rpt strip_tac >> `~MEM r vregs` by (simp [vregs_facts] >> metis_tac []) >> simp []) >>
  qexists_tac `ms6` >> asm_rewrite_tac []
QED

Theorem code_at_cons2:
  code_at m a (i :: j :: rest) <=> word_at m a (enc i) /\ word_at m (a + 4w) (enc j) /\ code_at m (a + 8w) rest
Proof
  simp [code_at_def, GSYM wordsTheory.WORD_ADD_ASSOC]
QED

(* ---- 41: to the block ---- *)

Theorem imm32:
  n < 2 ** 31 ==> sw2sw (n2w n : word32) = n2w n : word64
Proof
  strip_tac >>
  `(n2w n : word32 = i2w (&n)) /\ ((n2w n : word64) = i2w (&n))` by (rw [integer_wordTheory.i2w_def] >> simp []) >>
  asm_rewrite_tac [] >> irule integer_wordTheory.sw2sw_i2w >>
  simp [integer_wordTheory.INT_MAX_def, integer_wordTheory.INT_MIN_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def] >>
  full_simp_tac (srw_ss() ++ ARITH_ss) []
QED

Theorem li_bits:
  !v : word32. (sw2sw ((((31 >< 16) v : word16) @@ (0w : word16)) : word32) : word64) || w2w ((15 >< 0) v : word16) = sw2sw v
Proof
  BBLAST_TAC
QED

Theorem lo_n2w:
  pc < dimword (:64) /\ n < dimword (:64) ==> ((n2w pc : word64) <+ n2w n <=> pc < n)
Proof
  simp [wordsTheory.WORD_LO]
QED

Theorem v2w1:
  (v2w [b] : word64) = 0w <=> ~b
Proof
  Cases_on `b` >> EVAL_TAC
QED

Theorem lsl2:
  (n2w pc : word64) << 2 = n2w (4 * pc)
Proof
  simp [wordsTheory.word_lsl_n2w]
QED

Theorem w2w_tab:
  4 * d < 2 ** 32 ==> w2w (n2w (4 * d) : word32) = n2w (4 * d) : word64
Proof
  strip_tac >> `4 * d < 4294967296` by fs [] >> simp [wordsTheory.w2w_def, arithmeticTheory.LESS_MOD]
QED

Theorem dispatch_correct:
  m64_ok ms /\ ms.PC = at base 41 /\ code_at ms.MEM (at base 41) (dispatch_code n) /\ aligned 3 base /\
  ms.gpr 25w = n2w pc /\ pc < dimword (:64) /\ n < 2 ** 31 /\ ms.gpr 29w = sp /\ aligned 3 sp /\
  rd64 ms.MEM (sp + 96w) = base /\ (pc < n ==> word_at ms.MEM (at base (92 + pc)) (n2w (4 * d)) /\ d < 2 ** 30) ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\ (!r. ~scratch r ==> ms'.gpr r = ms.gpr r) /\
        (if pc < n then ms'.PC = at base d else ms'.PC = at base 54 /\ ms'.gpr 25w = n2w pc)
Proof
  rewrite_tac [dispatch_code_def, li_code_def, APPEND] >> strip_tac >>
  `aligned 2 base` by metis_tac [al3_al2] >>
  `n < dimword (:64)` by fs [] >>
  `code_at ms.MEM ms.PC (ArithI (LUI (13w, (31 >< 16) (n2w n : word32))) ::
     ArithI (ORI (13w, 13w, (15 >< 0) (n2w n : word32))) :: ArithR (SLTU (25w, 13w, 14w)) ::
     ArithR (XOR (13w, 13w, 15w)) :: Branch (BEQ (14w, 15w, boff 45 54)) :: nop ::
     [Shift (DSLL (25w, 14w, 2w)); Load (LD (29w, 13w, 96w)); ArithR (DADDU (14w, 13w, 14w)); Load (LWU (14w, 15w, 368w));
      ArithR (DADDU (15w, 13w, 15w)); Branch (JR 15w); nop])` by asm_rewrite_tac [] >>
  `ex (ArithI (LUI (13w, (31 >< 16) (n2w n : word32)))) ms =
   SOME (set_r ms 13w (sw2sw ((((31 >< 16) (n2w n : word32) : word16) @@ (0w : word16)) : word32) : word64))`
    by simp [ex_def] >>
  `nz (ArithI (LUI (13w, (31 >< 16) (n2w n : word32))))` by simp [nz_def] >>
  sr_tac `ms1` >>
  `ex (ArithI (ORI (13w, 13w, (15 >< 0) (n2w n : word32)))) ms1 = SOME (set_r ms1 13w (n2w n))`
    by simp [ex_def, upd, li_bits, imm32] >>
  `nz (ArithI (ORI (13w, 13w, (15 >< 0) (n2w n : word32))))` by simp [nz_def] >>
  sr_tac `ms2` >>
  `ms2.gpr 25w = n2w pc /\ ms2.gpr 13w = n2w n` by simp [upd] >>
  `ex (ArithR (SLTU (25w, 13w, 14w))) ms2 = SOME (set_r ms2 14w (v2w [pc < n]))` by simp [ex_def, lo_n2w] >>
  `nz (ArithR (SLTU (25w, 13w, 14w)))` by simp [nz_def] >>
  sr_tac `ms3` >>
  `ex (ArithR (XOR (13w, 13w, 15w))) ms3 = SOME (set_r ms3 15w 0w)` by simp [ex_def] >>
  `nz (ArithR (XOR (13w, 13w, 15w)))` by simp [nz_def] >>
  sr_tac `ms4` >>
  `ms4.PC = at base 45 /\ ms4.MEM = ms.MEM` by pc_tac [] >>
  `ms4.gpr 14w = v2w [pc < n] /\ ms4.gpr 15w = 0w /\ ms4.gpr 25w = n2w pc` by simp [upd] >>
  `!r. ~scratch r ==> ms4.gpr r = ms.gpr r` by (rw [scratch_def] >> simp [upd]) >>
  `reach ms ms2` by rt `ms1` >> `reach ms ms3` by rt `ms2` >> `reach ms ms4` by rt `ms3` >>
  rpt (qpat_x_assum `_.gpr = _` kall_tac) >>
  `code_at ms4.MEM (at base 45) (Branch (BEQ (14w, 15w, boff 45 54)) :: nop ::
     [Shift (DSLL (25w, 14w, 2w)); Load (LD (29w, 13w, 96w)); ArithR (DADDU (14w, 13w, 14w)); Load (LWU (14w, 15w, 368w));
      ArithR (DADDU (15w, 13w, 15w)); Branch (JR 15w); nop])`
    by (qpat_x_assum `code_at ms4.MEM ms4.PC _` mp_tac >> qpat_x_assum `ms4.PC = at base 45` (fn th => rewrite_tac [th])) >>
  mp_tac (Q.INST [`s` |-> `ms4`, `rs` |-> `14w`, `rt` |-> `15w`, `h` |-> `45`, `t` |-> `54`,
                  `rest` |-> `[Shift (DSLL (25w, 14w, 2w)); Load (LD (29w, 13w, 96w)); ArithR (DADDU (14w, 13w, 14w));
                               Load (LWU (14w, 15w, 368w)); ArithR (DADDU (15w, 13w, 15w)); Branch (JR 15w); nop]`]
            beq_reach) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp []) >>
  `45 + 2 = 47n` by simp [] >> pop_assum (fn th => rewrite_tac [th]) >> strip_tac >>
  `(ms4.gpr 14w = ms4.gpr 15w) <=> ~(pc < n)`
    by (qpat_x_assum `ms4.gpr 14w = _` SUBST1_TAC >> qpat_x_assum `ms4.gpr 15w = _` SUBST1_TAC >> simp [v2w1]) >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  reverse (Cases_on `pc < n`) >> pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  rpt (qpat_x_assum `reach ms4 _ /\ _` strip_assume_tac) >> rpt (qpat_x_assum `word_at _ _ _ /\ _` strip_assume_tac) 
  >- (`reach ms (tock ms4 (at base 54))` by rt `ms4` >> qexists_tac `tock ms4 (at base 54)` >> simp [tock_fields]) >>
  (* the table *)
  qabbrev_tac `ms5 = tock ms4 (at base 47)` >>
  `ms5.MEM = ms.MEM /\ ms5.PC = at base 47 /\ ms5.gpr = ms4.gpr` by simp [Abbr `ms5`, tock_fields] >>
  `code_at ms5.MEM ms5.PC (Shift (DSLL (25w, 14w, 2w)) :: [Load (LD (29w, 13w, 96w)); ArithR (DADDU (14w, 13w, 14w));
     Load (LWU (14w, 15w, 368w)); ArithR (DADDU (15w, 13w, 15w)); Branch (JR 15w); nop])` by (qpat_x_assum `code_at ms4.MEM (at base 47) _` mp_tac >> asm_rewrite_tac []) >>
  `ex (Shift (DSLL (25w, 14w, 2w))) ms5 = SOME (set_r ms5 14w (n2w (4 * pc)))` by simp [ex_def, lsl2] >>
  `nz (Shift (DSLL (25w, 14w, 2w)))` by simp [nz_def] >>
  sr_tac `ms6` >>
  `ms6.gpr 29w = sp` by simp [upd, scratch_def] >>
  ld_tac `ms7` >>
  `ms7.gpr 13w = base /\ ms7.gpr 14w = n2w (4 * pc)` by simp [upd] >>
  `ex (ArithR (DADDU (14w, 13w, 14w))) ms7 = SOME (set_r ms7 14w (at base pc))` by simp [ex_def, at_def] >>
  `nz (ArithR (DADDU (14w, 13w, 14w)))` by simp [nz_def] >>
  sr_tac `ms8` >>
  `ms8.gpr 14w = at base pc /\ aligned 2 (at base pc)` by simp [upd, at_aligned] >>
  qpat_x_assum `code_at ms8.MEM ms8.PC _` (fn th => mp_tac (MATCH_MP lwu_reachc th)) >> impl_tac >- simp [] >>
  disch_then (qx_choose_then `ms9` strip_assume_tac) >>
  `at base pc + n2w 368 = at base (92 + pc)`
    by (rewrite_tac [at_def, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> simp []) >>
  `ms8.MEM = ms.MEM` by simp [] >>
  `rd32 ms.MEM (at base (92 + pc)) = n2w (4 * d)` by (irule word_rd32 >> first_assum ACCEPT_TAC) >>
  `w2w (n2w (4 * d) : word32) = n2w (4 * d) : word64` by (irule w2w_tab >> fs []) >>
  `ms9.gpr 15w = n2w (4 * d)`
    by (qpat_x_assum `ms9.gpr = _` SUBST1_TAC >> asm_rewrite_tac [combinTheory.APPLY_UPDATE_THM]) >>
  `ms9.gpr 13w = base` by (qpat_x_assum `ms9.gpr = _` SUBST1_TAC >> simp [combinTheory.APPLY_UPDATE_THM]) >>
  `ex (ArithR (DADDU (15w, 13w, 15w))) ms9 = SOME (set_r ms9 15w (at base d))` by simp [ex_def, at_def] >>
  `nz (ArithR (DADDU (15w, 13w, 15w)))` by simp [nz_def] >>
  sr_tac `ms10` >>
  qpat_x_assum `code_at ms10.MEM ms10.PC _` (strip_assume_tac o ONCE_REWRITE_RULE [code_at_cons2]) >>
  `nexts 2 ms10 = SOME (tock ms10 (ms10.gpr 15w))`
    by (irule jr_step >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> EVAL_TAC) >>
  `ms10.gpr 15w = at base d`
    by (qpat_x_assum `ms10.gpr = _` SUBST1_TAC >> rewrite_tac [combinTheory.APPLY_UPDATE_THM]) >>
  `aligned 2 (at base d)` by (irule at_aligned >> first_assum ACCEPT_TAC) >>
  `reach ms10 (tock ms10 (at base d))`
    by (rewrite_tac [reach_def] >> qexists_tac `2` >> qpat_x_assum `nexts 2 ms10 = _` mp_tac >> asm_rewrite_tac []) >>
  `reach ms ms5` by rt `ms4` >> `reach ms ms6` by rt `ms5` >> `reach ms ms7` by rt `ms6` >> `reach ms ms8` by rt `ms7` >>
  `reach ms ms9` by rt `ms8` >> `reach ms ms10` by rt `ms9` >> `reach ms (tock ms10 (at base d))` by rt `ms10` >>
  `!r. ~scratch r ==> ms10.gpr r = ms4.gpr r` by (rpt strip_tac >> fs [scratch_def] >> simp [upd]) >>
  qexists_tac `tock ms10 (at base d)` >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (irule (cj 1 tock_ok) >> conj_tac >> first_assum ACCEPT_TAC)
  >- (rewrite_tac [tock_fields] >> asm_rewrite_tac [])
  >- (rewrite_tac [tock_fields] >> rpt strip_tac >>
      qpat_x_assum `!r. ~scratch r ==> ms10.gpr r = _` (qspec_then `r` mp_tac) >>
      qpat_x_assum `!r. ~scratch r ==> ms4.gpr r = _` (qspec_then `r` mp_tac) >> asm_rewrite_tac [] >>
      rpt (disch_then SUBST1_TAC) >> rewrite_tac [])
  >> asm_rewrite_tac [tock_fields]
QED

(* ---- Writes and what they leave ---- *)

Theorem not_rng_hi:
  n <= o' /\ o' < dimword (:64) ==> ~in_rng a n (a + n2w o')
Proof
  rw [in_rng_def] >> `a + n2w o' - a = n2w o'` by simp [] >> asm_rewrite_tac [] >> simp []
QED

Theorem rd64_hi:
  (!z. ~in_rng a n z ==> m' z = m z) /\ n <= o' /\ o' + 8 < dimword (:64) ==> rd64 m' (a + n2w o') = rd64 m (a + n2w o')
Proof
  rpt strip_tac >> irule rd64_frame >> rpt strip_tac >> first_x_assum irule >> rewrite_tac [add_assoc] >>
  irule not_rng_hi >> fs []
QED

Theorem wr64_rng:
  ~in_rng a n z /\ o' + 8 <= n /\ n <= dimword (:64) ==> wr64 m (a + n2w o') v z = m z
Proof
  rpt strip_tac >> irule wr64_out >> rpt strip_tac >> qpat_x_assum `~in_rng _ _ _` mp_tac >>
  asm_rewrite_tac [add_assoc] >> simp [] >> irule in_rng_at >> simp []
QED

Theorem wr64_rng0:
  ~in_rng a n z /\ 8 <= n /\ n <= dimword (:64) ==> wr64 m a v z = m z
Proof
  rpt strip_tac >> irule wr64_out >> rpt strip_tac >> qpat_x_assum `~in_rng _ _ _` mp_tac >>
  asm_rewrite_tac [] >> simp [] >> irule in_rng_at >> simp []
QED

Theorem rd64_wr_off:
  !m a v o1 o2. (o1 + 8 <= o2 \/ o2 + 8 <= o1) /\ o1 + 8 < dimword (:64) /\ o2 + 8 < dimword (:64) ==>
                rd64 (wr64 m (a + n2w o1) v) (a + n2w o2) = rd64 m (a + n2w o2)
Proof
  rpt strip_tac >> irule rd64_frame >> rpt strip_tac >> irule wr64_out >> rpt strip_tac >>
  fs [add_assoc, wordsTheory.WORD_EQ_ADD_LCANCEL] >>
  `j + o2 < 18446744073709551616 /\ j' + o1 < 18446744073709551616` by decide_tac >> fs [arithmeticTheory.LESS_MOD]
QED

Theorem rng_mono:
  in_rng a k z /\ k <= n ==> in_rng a n z
Proof
  rw [in_rng_def]
QED

Theorem out_apart:
  apart a n b k /\ in_rng b k z ==> ~in_rng a n z
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem code_in_at:
  4 * h + 4 * n <= 4 * L /\ 4 * L < dimword (:64) ==> code_in (in_rng base (4 * L)) (at base h) n
Proof
  rw [code_in_def, at_def] >> rewrite_tac [add_assoc] >> irule in_rng_at >> simp []
QED

(* The control block's fixed fields, while the machine runs. *)
Definition ctl_def:
  ctl cx p M <=>
    rd64 M (cx.ck + 16w) = 0w /\ rd64 M (cx.ck + 32w) = cx.cr /\ rd64 M (cx.ck + 40w) = cx.cm /\
    rd64 M (cx.ck + 48w) = n2w p.mem_size
End

(* ---- 54: the hand-over's writes ---- *)

Theorem flush_correct:
  m64_ok ms /\ ms.PC = at base 54 /\ code_at ms.MEM (at base 54) step_code /\ aligned 3 base /\
  lay_ok cx p base ws /\ 92 <= LENGTH ws /\ ms.gpr 4w = cx.ck /\ ms.gpr 25w = n2w s.pc /\ ms.gpr 6w = n2w s.fuel /\
  m64_regs s ms /\ m64_mem p s ms /\ ms.gpr 5w = cx.cm /\ ctl cx p ms.MEM /\ s.stat = Running /\ sc Running = 0w /\
  s.pc < dimword (:64) /\ s.fuel < dimword (:64) ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.PC = at base 73 /\ cb sc cx p s ms'.MEM /\
        (!z. ~in_rng cx.ck 16 z /\ ~in_rng cx.cr 128 z ==> ms'.MEM z = ms.MEM z) /\
        (!r. r <> 13w ==> ms'.gpr r = ms.gpr r) /\
        code_at ms'.MEM ms'.PC [Load (LD (29w, 25w, 88w)); Branch (JALR (25w, 31w)); nop; Load (LD (29w, 4w, 80w));
                                b_to 77 14; nop]
Proof
  rewrite_tac [step_code_def, APPEND] >> strip_tac >>
  qpat_x_assum `lay_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [lay_ok_def]) >>
  qpat_x_assum `ctl _ _ _` (strip_assume_tac o REWRITE_RULE [ctl_def]) >>
  `ALL_DISTINCT vregs /\ ~MEM 13w vregs /\ ~MEM 0w vregs /\ LENGTH vregs = 16` by simp [vregs_facts] >>
  `4 * LENGTH ws < dimword (:64)` by (qpat_x_assum `w2n base + _ < _` mp_tac >> simp []) >>
  `w2n cx.cr + 128 < 18446744073709551616 /\ w2n cx.ck + 56 < 18446744073709551616`
    by (qpat_x_assum `w2n cx.cr + _ < _` mp_tac >> qpat_x_assum `w2n cx.ck + _ < _` mp_tac >> simp []) >>
  qabbrev_tac `tl = [Load (LD (29w, 25w, 88w)); Branch (JALR (25w, 31w)); nop; Load (LD (29w, 4w, 80w)); b_to 77 14; nop]` >>
  `LENGTH (sds 13w 0 vregs ++ tl) = 22` by simp [Abbr `tl`, lds_len] >>
  `code_at ms.MEM ms.PC (Store (SD (4w, 25w, n2w 0)) :: Store (SD (4w, 6w, n2w 8)) :: Load (LD (4w, 13w, n2w 32)) ::
                         (sds 13w 0 vregs ++ tl))` by asm_rewrite_tac [] >>
  (* the pc *)
  `!c. c < 56 ==> ~in_rng (at base 55) 96 (n2w c + cx.ck)`
    by (rpt gen_tac >> strip_tac >> once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >>
        MATCH_MP_TAC (Q.GENL [`L`, `n`] code_apart) >> qexistsl_tac [`LENGTH ws`, `56`] >> simp []) >>
  mp_tac (Q.INST [`s` |-> `ms`, `b` |-> `4w`, `d` |-> `25w`, `q` |-> `0`,
                  `rest` |-> `Store (SD (4w, 6w, n2w 8)) :: Load (LD (4w, 13w, n2w 32)) :: (sds 13w 0 vregs ++ tl)`] sd_reach) >>
  impl_tac >- (asm_rewrite_tac [at_two, LENGTH] >> simp []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.PC = at base 55` by pc_tac [] >>
  `ms1.MEM = wr64 ms.MEM cx.ck (n2w s.pc)` by (asm_rewrite_tac [] >> simp []) >>
  (* the fuel *)
  `!c. c < 56 ==> ~in_rng (at base 56) 92 (n2w c + cx.ck)`
    by (rpt gen_tac >> strip_tac >> once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >>
        MATCH_MP_TAC (Q.GENL [`L`, `n`] code_apart) >> qexistsl_tac [`LENGTH ws`, `56`] >> simp []) >>
  mp_tac (Q.INST [`s` |-> `ms1`, `b` |-> `4w`, `d` |-> `6w`, `q` |-> `8`,
                  `rest` |-> `Load (LD (4w, 13w, n2w 32)) :: (sds 13w 0 vregs ++ tl)`] sd_reach) >>
  impl_tac >- (asm_rewrite_tac [at_two, LENGTH] >> simp []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms2.PC = at base 56` by pc_tac [] >>
  `ms2.MEM = wr64 ms1.MEM (cx.ck + 8w) (n2w s.fuel)` by (asm_rewrite_tac [] >> simp []) >>
  `ms2.gpr = ms.gpr` by asm_rewrite_tac [] >>
  `rd64 ms2.MEM cx.ck = n2w s.pc`
    by (mp_tac (Q.SPECL [`ms1.MEM`, `cx.ck`, `n2w s.fuel`, `8`, `0`] rd64_wr_off) >> simp [rd64_wr64]) >>
  `rd64 ms2.MEM (cx.ck + 8w) = n2w s.fuel` by simp [rd64_wr64] >>
  `!z. ~in_rng cx.ck 16 z ==> ms2.MEM z = ms.MEM z`
    by (rpt strip_tac >> qpat_x_assum `ms2.MEM = _` SUBST1_TAC >> irule EQ_TRANS >> qexists_tac `ms1.MEM z` >>
        conj_tac >- (MATCH_MP_TAC (Q.GEN `n` (SPEC_ALL wr64_rng)) >> qexists_tac `16` >> simp []) >>
        qpat_x_assum `ms1.MEM = _` SUBST1_TAC >> MATCH_MP_TAC (Q.GEN `n` (SPEC_ALL wr64_rng0)) >> qexists_tac `16` >> simp []) >>
  `!o'. 16 <= o' /\ o' <= 48 ==> rd64 ms2.MEM (cx.ck + n2w o') = rd64 ms.MEM (cx.ck + n2w o')`
    by (rpt strip_tac >> MATCH_MP_TAC (Q.GEN `n` (SPEC_ALL rd64_hi)) >> qexists_tac `16` >> ac_tac (simp [])) >>
  `rd64 ms2.MEM (cx.ck + 32w) = cx.cr` by (qpat_x_assum `!o'. 16 <= o' /\ _ ==> _` (qspec_then `32` mp_tac) >> simp []) >>
  (* the registers' address *)
  rpt (qpat_x_assum `_.MEM = wr64 _ _ _` kall_tac) >>
  ld_tac `ms3` >>
  `ms3.gpr 13w = cx.cr`
    by (qpat_x_assum `ms3.gpr = _` SUBST1_TAC >> asm_rewrite_tac [combinTheory.APPLY_UPDATE_THM]) >>
  `!r. r <> 13w ==> ms3.gpr r = ms.gpr r`
    by (rpt strip_tac >> qpat_x_assum `ms3.gpr = _` SUBST1_TAC >> simp [combinTheory.APPLY_UPDATE_THM]) >>
  `ms3.PC = at base 57 /\ ms3.MEM = ms2.MEM` by pc_tac [] >>
  `reach ms ms2` by rt `ms1` >> `reach ms ms3` by rt `ms2` >>
  rpt (qpat_x_assum `_.gpr = _` kall_tac) >>
  qpat_x_assum `code_at ms3.MEM ms3.PC _` (strip_assume_tac o REWRITE_RULE [code_at_append]) >>
  (* the registers *)
  `!c. c < 128 ==> ~in_rng (at base 57) 64 (n2w c + cx.cr)`
    by (rpt gen_tac >> strip_tac >> once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >>
        MATCH_MP_TAC (Q.GENL [`L`, `n`] code_apart) >> qexistsl_tac [`LENGTH ws`, `128`] >> simp []) >>
  mp_tac (Q.SPECL [`vregs`, `0`, `ms3`] (Q.INST [`b` |-> `13w`] sds_run)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp [] >> NO_TAC)) >>
  disch_then (qx_choose_then `ms4` strip_assume_tac) >>
  `ms4.PC = at base 73` by pc_tac [] >>
  `reach ms3 ms4` by (rewrite_tac [reach_def] >> qexists_tac `LENGTH vregs` >> first_assum ACCEPT_TAC) >>
  `reach ms ms4` by rt `ms3` >>
  `!z. ~in_rng cx.cr 128 z ==> ms4.MEM z = ms3.MEM z`
    by (rpt strip_tac >> qpat_x_assum `!x. (!c. _) ==> _` irule >> rpt strip_tac >>
        qpat_x_assum `~in_rng _ _ _` mp_tac >> asm_rewrite_tac [] >> irule in_rng_at >> simp []) >>
  `!z. ~in_rng cx.ck 16 z /\ ~in_rng cx.cr 128 z ==> ms4.MEM z = ms.MEM z` by simp [] >>
  `!x. in_rng base (4 * LENGTH ws) x ==> ms4.MEM x = ms3.MEM x`
    by (rpt strip_tac >> qpat_x_assum `!z. ~in_rng cx.cr 128 z ==> _` irule >>
        MATCH_MP_TAC (Q.GENL [`b`, `k`] out_apart) >> qexistsl_tac [`base`, `4 * LENGTH ws`] >> conj_tac >>
        first_assum ACCEPT_TAC) >>
  `code_at ms4.MEM ms4.PC tl`
    by (MATCH_MP_TAC (Q.GENL [`m`, `R`] (SPEC_ALL code_at_agree)) >> qexistsl_tac [`ms3.MEM`, `in_rng base (4 * LENGTH ws)`] >>
        conj_tac >- (qpat_x_assum `code_at ms3.MEM (_ + _) tl` mp_tac >> asm_rewrite_tac [lds_len] >> simp [GSYM at_add]) >>
        conj_tac >- (asm_rewrite_tac [] >> irule code_in_at >> simp [Abbr `tl`]) >>
        first_assum ACCEPT_TAC) >>
  (* the control block *)
  `!o'. o' + 8 <= 56 ==> rd64 ms4.MEM (cx.ck + n2w o') = rd64 ms2.MEM (cx.ck + n2w o')`
    by (rpt strip_tac >> qpat_x_assum `ms3.MEM = ms2.MEM` (SUBST1_TAC o SYM) >>
        MATCH_MP_TAC (Q.GENL [`a`, `n`, `k`] rd64_apart) >> qexistsl_tac [`cx.cr`, `128`, `56`] >>
        simp [] >> metis_tac [apart_sym]) >>
  `rd64 ms4.MEM cx.ck = n2w s.pc`
    by (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `0` mp_tac) >> impl_tac >- simp [] >>
        rewrite_tac [wordsTheory.WORD_ADD_0] >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `rd64 ms4.MEM (cx.ck + 8w) = n2w s.fuel`
    by (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `8` mp_tac) >> impl_tac >- simp [] >>
        disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `!o'. 16 <= o' /\ o' <= 48 ==> rd64 ms4.MEM (cx.ck + n2w o') = rd64 ms.MEM (cx.ck + n2w o')`
    by (rpt strip_tac >>
        qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `o'` mp_tac) >> impl_tac >- decide_tac >> disch_then SUBST1_TAC >>
        qpat_assum `!o'. 16 <= o' /\ _ ==> rd64 ms2.MEM _ = _` (qspec_then `o'` mp_tac) >>
        impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >> rewrite_tac []) >>
  `rd64 ms4.MEM (cx.ck + 16w) = 0w`
    by (qpat_assum `!o'. 16 <= o' /\ _ ==> rd64 ms4.MEM _ = _` (qspec_then `16` mp_tac) >> impl_tac >- simp [] >>
        disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `rd64 ms4.MEM (cx.ck + 32w) = cx.cr`
    by (qpat_assum `!o'. 16 <= o' /\ _ ==> rd64 ms4.MEM _ = _` (qspec_then `32` mp_tac) >> impl_tac >- simp [] >>
        disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `rd64 ms4.MEM (cx.ck + 40w) = cx.cm`
    by (qpat_assum `!o'. 16 <= o' /\ _ ==> rd64 ms4.MEM _ = _` (qspec_then `40` mp_tac) >> impl_tac >- simp [] >>
        disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `rd64 ms4.MEM (cx.ck + 48w) = n2w p.mem_size`
    by (qpat_assum `!o'. 16 <= o' /\ _ ==> rd64 ms4.MEM _ = _` (qspec_then `48` mp_tac) >> impl_tac >- simp [] >>
        disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `!j. j < 16 ==> rd64 ms4.MEM (cx.cr + n2w (8 * j)) = s.regs j`
    by (rpt strip_tac >> `EL j vregs = vreg j` by simp [vregs_facts] >>
        `vreg j <> 13w` by (imp_res_tac vreg_not >> asm_rewrite_tac []) >>
        qpat_assum `!j. j < LENGTH vregs ==> rd64 _ _ = _` (qspec_then `j` mp_tac) >>
        qpat_assum `LENGTH vregs = 16` (fn th => rewrite_tac [th]) >>
        qpat_assum `j < 16` (fn th => rewrite_tac [th, arithmeticTheory.ADD_CLAUSES]) >>
        qpat_assum `EL j vregs = vreg j` (fn th => rewrite_tac [th]) >>
        qpat_assum `ms3.gpr 13w = cx.cr` (fn th => rewrite_tac [th]) >> disch_then SUBST1_TAC >>
        qpat_assum `!r. r <> 13w ==> ms3.gpr r = _` (qspec_then `vreg j` mp_tac) >>
        qpat_assum `vreg j <> 13w` (fn th => rewrite_tac [th]) >> disch_then SUBST1_TAC >>
        qpat_assum `m64_regs _ _` (mp_tac o REWRITE_RULE [m64_regs_def]) >> disch_then (qspec_then `j` mp_tac) >>
        qpat_assum `j < 16` (fn th => rewrite_tac [th])) >>
  `p.mem_size <= dimword (:64)` by decide_tac >>
  `!j. j < p.mem_size ==> ms4.MEM (cx.cm + n2w j) = s.mem j`
    by (rpt strip_tac >>
        `in_rng cx.cm p.mem_size (cx.cm + n2w j)` by (irule in_rng_at >> conj_tac >> first_assum ACCEPT_TAC) >>
        `~in_rng cx.cr 128 (cx.cm + n2w j)`
          by (MATCH_MP_TAC (Q.GENL [`b`, `k`] out_apart) >> qexistsl_tac [`cx.cm`, `p.mem_size`] >> conj_tac >>
              first_assum ACCEPT_TAC) >>
        `~in_rng cx.ck 56 (cx.cm + n2w j)`
          by (MATCH_MP_TAC (Q.GENL [`b`, `k`] out_apart) >> qexistsl_tac [`cx.cm`, `p.mem_size`] >> conj_tac >>
              first_assum ACCEPT_TAC) >>
        `~in_rng cx.ck 16 (cx.cm + n2w j)`
          by (strip_tac >> qpat_x_assum `~in_rng cx.ck 56 _` mp_tac >> rewrite_tac [] >>
              MATCH_MP_TAC (Q.GEN `k` (SPEC_ALL rng_mono)) >> qexists_tac `16` >> conj_tac >- first_assum ACCEPT_TAC >>
              simp []) >>
        qpat_assum `!z. ~in_rng cx.ck 16 z /\ _ ==> ms4.MEM z = _` (qspec_then `cx.cm + n2w j` mp_tac) >>
        impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
        qpat_assum `m64_mem _ _ _` (mp_tac o REWRITE_RULE [m64_mem_def]) >> strip_tac >>
        first_x_assum (qspec_then `j` mp_tac) >> asm_rewrite_tac []) >>
  `cb sc cx p s ms4.MEM` by (rewrite_tac [cb_def] >> asm_rewrite_tac [] >> simp []) >>
  qexists_tac `ms4` >> asm_rewrite_tac [] >> simp []
QED

(* ---- The loop's states ---- *)

(* What stays put while the function runs: its code, Inv, and its frame, which holds the caller's registers, the control block's
   address, vm_step's and the function's own. *)
Definition keep_def:
  keep cx base ws Inv sav M <=>
    words_at M base ws /\ Inv M /\ !j. j < 13 ==> rd64 M (cx.csp + n2w (8 * j)) = EL j sav
End

Definition at_status_def:
  at_status sc cx p base ws Inv sav s ms <=>
    cb sc cx p s ms.MEM /\ keep cx base ws Inv sav ms.MEM /\ m64_ok ms /\ ms.PC = at base 14 /\ ms.gpr 4w = cx.ck /\
    ms.gpr 29w = cx.csp
End

(* ---- 73: the call of vm_step, and back to the status ---- *)


Theorem call_correct:
  m64_ok ms /\ ms.PC = at base 73 /\
  code_at ms.MEM ms.PC [Load (LD (29w, 25w, 88w)); Branch (JALR (25w, 31w)); nop; Load (LD (29w, 4w, 80w)); b_to 77 14; nop] /\
  ms.gpr 4w = cx.ck /\ ms.gpr 29w = cx.csp /\ cb sc cx p s ms.MEM /\ keep cx base ws Inv sav ms.MEM /\ s.stat = Running /\
  EL 10 sav = cx.ck /\ EL 11 sav = cx.cfn /\ lay_ok cx p base ws /\ 92 <= LENGTH ws /\
  vm_call_ok ext sc fo host cx p base ws Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (step fo host p s w)) /\
        at_status sc cx p base ws Inv sav (FST (step fo host p s w)) ms'
Proof
  strip_tac >>
  qpat_x_assum `lay_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [lay_ok_def]) >>
  qpat_x_assum `keep _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep_def]) >>
  `aligned 2 base` by (irule al3_al2 >> first_assum ACCEPT_TAC) >>
  `4 * LENGTH ws < dimword (:64)` by (qpat_x_assum `w2n base + _ < _` mp_tac >> simp []) >>
  `rd64 ms.MEM (cx.csp + 88w) = cx.cfn` by (qpat_x_assum `!j. j < 13 ==> _` (qspec_then `11` mp_tac) >> simp []) >>
  `rd64 ms.MEM (cx.csp + 80w) = cx.ck` by (qpat_x_assum `!j. j < 13 ==> _` (qspec_then `10` mp_tac) >> simp []) >>
  `code_at ms.MEM ms.PC (Load (LD (29w, 25w, n2w 88)) ::
                         [Branch (JALR (25w, 31w)); nop; Load (LD (29w, 4w, 80w)); b_to 77 14; nop])` by asm_rewrite_tac [] >>
  ld_tac `ms1` >>
  `ms1.gpr 25w = cx.cfn /\ ms1.gpr 4w = cx.ck /\ ms1.gpr 29w = cx.csp` by simp [upd] >>
  `ms1.PC = at base 74 /\ ms1.MEM = ms.MEM` by pc_tac [] >>
  qpat_x_assum `ms1.PC = ms.PC + 4w` kall_tac >> rpt (qpat_x_assum `_.gpr = _` kall_tac) >>
  qpat_x_assum `code_at ms1.MEM ms1.PC _` (strip_assume_tac o ONCE_REWRITE_RULE [code_at_cons2]) >>
  `code_at ms1.MEM (at base 76) [Load (LD (29w, 4w, 80w)); b_to 77 14; nop]`
    by (qpat_x_assum `code_at ms1.MEM (ms1.PC + 8w) _` mp_tac >>
        qpat_x_assum `ms1.PC = at base 74` (fn th => rewrite_tac [th, at_two]) >> simp []) >>
  `nexts 2 ms1 = SOME (tock ms1 (ms1.gpr 25w) with gpr := (31w =+ ms1.PC + 8w) ms1.gpr)`
    by (irule jalr_step >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp []) >>
  qabbrev_tac `ms2 = tock ms1 (ms1.gpr 25w) with gpr := (31w =+ ms1.PC + 8w) ms1.gpr` >>
  `ms2.PC = cx.cfn /\ ms2.MEM = ms.MEM /\ ms2.gpr 25w = cx.cfn /\ ms2.gpr 4w = cx.ck /\ ms2.gpr 29w = cx.csp /\
   ms2.gpr 31w = at base 76` by simp [Abbr `ms2`, tock_def, upd, at_two] >>
  `m64_ok ms2` by (qpat_x_assum `m64_ok ms1` mp_tac >> simp [Abbr `ms2`, m64_ok_def, tock_def]) >>
  `reach ms1 ms2` by (rewrite_tac [reach_def] >> qexists_tac `2` >> first_assum ACCEPT_TAC) >>
  `reach ms ms2` by rt `ms1` >>
  qpat_x_assum `vm_call_ok _ _ _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [vm_call_ok_def]) >>
  disch_then (qspecl_then [`ms2`, `s`, `w`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac [] >> irule at_aligned >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  `ms3.gpr 29w = cx.csp` by (qpat_x_assum `!r. callee r ==> _` (qspec_then `29w` mp_tac) >> simp [callee_def]) >>
  `ms3.PC = at base 76` by asm_rewrite_tac [] >>
  `!z. in_rng cx.csp 112 z ==> ms3.MEM z = ms.MEM z` by (rpt strip_tac >> res_tac >> fs []) >>
  `!z. in_rng base (4 * LENGTH ws) z ==> ms3.MEM z = ms.MEM z` by (rpt strip_tac >> res_tac >> fs []) >>
  `code_at ms3.MEM ms3.PC (Load (LD (29w, 4w, n2w 80)) :: [b_to 77 14; nop])`
    by (asm_rewrite_tac [] >>
        MATCH_MP_TAC (Q.GENL [`m`, `R`] (SPEC_ALL code_at_agree)) >> qexistsl_tac [`ms1.MEM`, `in_rng base (4 * LENGTH ws)`] >>
        conj_tac >- asm_rewrite_tac [] >>
        conj_tac >- (irule code_in_at >> simp []) >>
        asm_rewrite_tac []) >>
  `rd64 ms3.MEM (cx.csp + n2w 80) = cx.ck`
    by (irule EQ_TRANS >> qexists_tac `rd64 ms.MEM (cx.csp + n2w 80)` >>
        conj_tac >- (MATCH_MP_TAC (Q.GEN `n` (SPEC_ALL rd64_keep)) >> qexists_tac `112` >> ac_tac (simp [])) >> asm_rewrite_tac []) >>
  ld_tac `ms4` >>
  `ms4.gpr 4w = cx.ck /\ ms4.gpr 29w = cx.csp` by simp [upd] >>
  `ms4.PC = at base 77 /\ ms4.MEM = ms3.MEM` by pc_tac [] >>
  mp_tac (Q.INST [`s` |-> `ms4`, `h` |-> `77`, `t` |-> `14`] b_to_reach) >> impl_tac >- simp [] >> strip_tac >>
  qexists_tac `tock ms4 (at base 14)` >> rewrite_tac [at_status_def, keep_def, tock_fields] >> rpt conj_tac
  >- (MATCH_MP_TAC (Q.GEN `b` (SPEC_ALL sys_trans)) >> qexists_tac `(ms2, w)` >> conj_tac >- (irule sys_reach >> first_assum ACCEPT_TAC) >>
      MATCH_MP_TAC (Q.GEN `b` (SPEC_ALL sys_trans)) >> qexists_tac `(ms3, SND (step fo host p s w))` >> asm_rewrite_tac [] >>
      irule sys_reach >> rt `ms4`)
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [] >> MATCH_MP_TAC (Q.GEN `m` (SPEC_ALL words_out)) >> qexists_tac `ms.MEM` >> asm_rewrite_tac [] >> fs [])
  >- asm_rewrite_tac []
  >- (rpt strip_tac >> asm_rewrite_tac [] >> irule EQ_TRANS >> qexists_tac `rd64 ms.MEM (cx.csp + n2w (8 * j))` >>
      conj_tac >- (MATCH_MP_TAC (Q.GEN `n` (SPEC_ALL rd64_keep)) >> qexists_tac `112` >> ac_tac (simp [])) >> simp [])
  >- first_assum ACCEPT_TAC
  >- simp []
  >> asm_rewrite_tac []
QED

(* ---- The blocks, one after another, to a hand-over ---- *)

Theorem blocks_correct:
  !f s ms (w : 'w).
    s.fuel = f /\ s.stat = Running /\ s.pc < p.code_len /\ m64_ok ms /\ m64_regs s ms /\ m64_mem p s ms /\
    ms.gpr 6w = n2w s.fuel /\ s.fuel < dimword (:64) /\ aligned 2 base /\ ms.PC = at base (loc p s.pc) /\
    words_at ms.MEM base (m64_words p) /\ fits p ==>
    ?j s' ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\
               (!r. ~scratch r /\ r <> 6w /\ (!j. j < 16 ==> r <> vreg j) ==> ms'.gpr r = ms.gpr r) /\
               run fo host j p s w = (s', w) /\ s'.stat = Running /\ s'.pc < p.code_len /\ s'.fuel < dimword (:64) /\
               ms'.PC = at base 54 /\ ms'.gpr 25w = n2w s'.pc /\ ms'.gpr 6w = n2w s'.fuel /\ m64_regs s' ms' /\
               m64_mem p s' ms'
Proof
  completeInduct_on `f` >> rpt strip_tac >>
  `92 + p.code_len <= loc p s.pc /\ loc p s.pc + blen p s.pc <= loc p p.code_len /\ loc p p.code_len < 16384`
    by (irule loc_bounds >> asm_rewrite_tac []) >>
  `s.pc < 16384` by decide_tac >> `s.pc < 2 ** 31` by simp [] >>
  `!i. i < p.code_len ==> loc p i < 16384`
    by (rpt strip_tac >> `loc p i + blen p i <= loc p p.code_len` by metis_tac [loc_bounds] >> decide_tac) >>
  `LENGTH (block (loc p) 54 p (loc p s.pc) s.pc) = blen p s.pc` by simp [blen_def, block_len] >>
  `code_at ms.MEM ms.PC (block (loc p) 54 p (loc p s.pc) s.pc)`
    by (mp_tac (Q.INST [`i` |-> `s.pc`] words_block) >> asm_rewrite_tac [] >> strip_tac >>
        qpat_x_assum `words_at _ _ (m64_words p)` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
        drule words_code >> asm_rewrite_tac []) >>
  mp_tac (INST_TYPE [alpha |-> ``:'w``]
            (INST [mk_var ("loc", ``:num -> num``) |-> ``loc p``] (Q.INST [`hs` |-> `54`, `h` |-> `loc p s.pc`] block_correct))) >>
  impl_tac >- (asm_rewrite_tac [] >> simp []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac)
  >- (qexistsl_tac [`0`, `s`, `ms1`] >> asm_rewrite_tac [run_def] >> simp []) >>
  qabbrev_tac `s1 = FST (step fo host p s w)` >>
  `step fo host p s w = (s1, w)` by (simp [Abbr `s1`] >> metis_tac [pairTheory.PAIR]) >>
  `s1.fuel + 1 <= s.fuel`
    by (`run fo host 1 p s w = (s1, w)` by asm_rewrite_tac [run_1r] >> drule_all run_fuel >> simp []) >>
  qpat_x_assum `!m. m < f ==> _` (qspec_then `s1.fuel` mp_tac) >> impl_tac >- decide_tac >>
  disch_then (qspecl_then [`s1`, `ms1`, `w`] mp_tac) >>
  `s1.fuel < dimword (:64)` by decide_tac >>
  `ms1.gpr 6w = n2w s1.fuel` by asm_rewrite_tac [] >>
  `words_at ms1.MEM base (m64_words p)` by asm_rewrite_tac [] >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp [] >> NO_TAC)) >>
  disch_then (qx_choosel_then [`j`, `s2`, `ms2`] strip_assume_tac) >>
  qexistsl_tac [`1 + j`, `s2`, `ms2`] >> rpt conj_tac
  >- rt `ms1`
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- (rpt strip_tac >> res_tac >> asm_rewrite_tac [])
  >- asm_simp_tac std_ss [run_add, run_1r, LET_THM]
  >> asm_rewrite_tac []
QED

(* ---- The loop ---- *)

Theorem ws_92:
  92 <= LENGTH (m64_words p)
Proof
  rw [words_len, loc_def]
QED

Theorem dn_facts:
  dn p < 2 ** 31 /\ (i < dn p <=> fits p /\ i < p.code_len)
Proof
  rw [dn_def] >> fs [fits_def, loc_def]
QED

Theorem tab_word:
  words_at M base (m64_words p) /\ fits p /\ i < p.code_len ==> word_at M (at base (92 + i)) (n2w (4 * loc p i))
Proof
  strip_tac >> `92 + i < LENGTH (m64_words p)`
    by (`92 + p.code_len <= loc p i /\ loc p i + blen p i <= loc p p.code_len` by metis_tac [loc_bounds] >>
        simp [words_len]) >>
  drule_all words_el >> simp [words_tab, tab_def, at_def]
QED

(* At the end of a call: the state the machine stopped in, and everything of the caller's back. *)
Definition at_end_def:
  at_end sc cx p Inv sav s ms <=>
    cb sc cx p s ms.MEM /\ Inv ms.MEM /\ m64_ok ms /\ ms.PC = EL 9 sav /\ ms.gpr 29w = cx.csp + 112w /\
    !j. j < 10 ==> ms.gpr (EL j saved) = EL j sav
End

Theorem stopped_correct:
  at_status sc cx p base ws Inv sav s ms /\ sc s.stat <> 0w /\ lay_ok cx p base ws /\ parts ms.MEM base n /\
  aligned 2 (EL 9 sav) ==>
  ?ms'. reach ms ms' /\ at_end sc cx p Inv sav s ms'
Proof
  rewrite_tac [at_status_def, keep_def, lay_ok_def, parts_def] >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `cx.ck`, `v` |-> `sc s.stat`] status_correct) >>
  impl_tac >- (ac_tac (fs [cb_def])) >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qpat_x_assum `ms1.PC = _` (assume_tac o REWRITE_RULE [ASSUME ``sc s.stat <> 0w``]) >>
  `ms1.gpr 29w = cx.csp` by (qpat_x_assum `!r. r <> 13w /\ r <> 14w ==> _` (qspec_then `29w` mp_tac) >> simp []) >>
  `rd64 ms1.MEM (cx.csp + 72w) = EL 9 sav` by (qpat_x_assum `!j. j < 13 ==> _` (qspec_then `9` mp_tac) >> simp []) >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `sp` |-> `cx.csp`] leave_correct) >> impl_tac >- ac_tac (simp []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rewrite_tac [at_end_def] >> rpt conj_tac
  >- rt `ms1`
  >- simp []
  >- simp []
  >- first_assum ACCEPT_TAC
  >- simp []
  >- simp []
  >> rpt strip_tac >> qpat_x_assum `!j. j < 10 ==> ms2.gpr _ = _` (qspec_then `j` mp_tac) >>
  qpat_x_assum `!j. j < 13 ==> _` (qspec_then `j` mp_tac) >> simp []
QED

Theorem apart_sub:
  apart a n b k /\ m <= n /\ in_rng b k z ==> ~in_rng a m z
Proof
  rw [apart_def, in_rng_def] >> first_x_assum (qspec_then `z` mp_tac) >> rw [] >> fs []
QED

Theorem vreg_ne:
  !j. j < 16 ==> 4w <> vreg j /\ 29w <> vreg j /\ 5w <> vreg j /\ 6w <> vreg j
Proof
  rpt strip_tac >> imp_res_tac vreg_not >> fs []
QED

(* From the status, with a state that runs: to the next status, through the blocks, the hand-over and the call. *)
Theorem round_correct:
  at_status sc cx p base ws Inv sav s ms /\ s.stat = Running /\ ws = m64_words p /\ lay_ok cx p base ws /\
  inv_ok cx Inv /\ sc Running = 0w /\ EL 10 sav = cx.ck /\ EL 11 sav = cx.cfn /\ EL 12 sav = base /\
  vm_call_ok ext sc fo host cx p base ws Inv ==>
  ?j s1 ms'. run fo host j p s (w : 'w) = (s1, w) /\ s1.stat = Running /\
             RTC (sys ext) (ms, w : 'w) (ms', SND (step fo host p s1 w)) /\
             at_status sc cx p base ws Inv sav (FST (step fo host p s1 w)) ms'
Proof
  strip_tac >>
  qpat_assum `at_status _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_status_def, keep_def]) >>
  qpat_assum `lay_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [lay_ok_def]) >>
  qpat_assum `cb _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [cb_def]) >>
  `92 <= LENGTH ws` by simp [ws_92] >>
  `aligned 2 base` by (irule al3_al2 >> first_assum ACCEPT_TAC) >>
  `parts ms.MEM base (dn p)` by (irule words_parts >> rfs []) >>
  qpat_assum `parts _ _ _` (strip_assume_tac o REWRITE_RULE [parts_def]) >>
  (* the status *)
  mp_tac (Q.INST [`k` |-> `cx.ck`, `v` |-> `sc s.stat`] status_correct) >> impl_tac >- ac_tac (simp []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.PC = at base 20` by rfs [] >>
  `ms1.gpr 4w = cx.ck /\ ms1.gpr 29w = cx.csp`
    by (conj_tac >| [qpat_assum `!r. r <> 13w /\ r <> 14w ==> _` (qspec_then `4w` mp_tac),
                     qpat_assum `!r. r <> 13w /\ r <> 14w ==> _` (qspec_then `29w` mp_tac)] >> simp []) >>
  (* the state into registers *)
  `cb sc cx p s ms1.MEM` by (qpat_assum `ms1.MEM = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  `code_at ms1.MEM (at base 20) reload_code` by (qpat_assum `ms1.MEM = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ms` |-> `ms1`] reload_correct) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (asm_rewrite_tac [] >> NO_TAC)) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms2.gpr 4w = cx.ck /\ ms2.gpr 29w = cx.csp`
    by (conj_tac >| [qpat_assum `!r. r <> 5w /\ _ ==> ms2.gpr r = _` (qspec_then `4w` mp_tac),
                     qpat_assum `!r. r <> 5w /\ _ ==> ms2.gpr r = _` (qspec_then `29w` mp_tac)] >>
        (impl_tac >- (rpt conj_tac >> TRY (EVAL_TAC >> NO_TAC) >> simp [vreg_ne])) >>
        disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  (* to the block *)
  `rd64 ms2.MEM (cx.csp + 96w) = base` by (qpat_x_assum `!j. j < 13 ==> _` (qspec_then `12` mp_tac) >> simp []) >>
  mp_tac (Q.INST [`ms` |-> `ms2`, `n` |-> `dn p`, `pc` |-> `s.pc`, `sp` |-> `cx.csp`, `d` |-> `loc p s.pc`]
            dispatch_correct) >>
  `words_at ms.MEM base (m64_words p)` by (qpat_assum `ws = _` (fn th => rewrite_tac [GSYM th]) >> first_assum ACCEPT_TAC) >>
  `ms2.MEM = ms.MEM`
    by (qpat_assum `ms2.MEM = _` (fn th => rewrite_tac [th]) >> qpat_assum `ms1.MEM = _` (fn th => rewrite_tac [th])) >>
  `code_at ms2.MEM (at base 41) (dispatch_code (dn p))`
    by (qpat_assum `ms2.MEM = ms.MEM` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  `dn p < 2 ** 31` by simp [dn_facts] >>
  `s.pc < dn p ==> word_at ms2.MEM (at base (92 + s.pc)) (n2w (4 * loc p s.pc)) /\ loc p s.pc < 2 ** 30`
    by (rewrite_tac [dn_facts] >> strip_tac >> conj_tac
        >- (qpat_assum `ms2.MEM = ms.MEM` (fn th => rewrite_tac [th]) >> irule tab_word >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
        `loc p s.pc + blen p s.pc <= loc p p.code_len /\ loc p p.code_len < 16384` by metis_tac [loc_bounds] >> simp []) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp [] >> NO_TAC)) >>
  disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  `!r. ~scratch r ==> ms3.gpr r = ms2.gpr r` by first_assum ACCEPT_TAC >>
  `ms3.gpr 4w = cx.ck /\ ms3.gpr 29w = cx.csp /\ ms3.gpr 5w = cx.cm /\ ms3.gpr 6w = n2w s.fuel`
    by simp [scratch_def] >>
  `m64_regs s ms3` by (fs [m64_regs_def] >> rpt strip_tac >> imp_res_tac vreg_not >> metis_tac []) >>
  `m64_mem p s ms3` by (simp [m64_mem_def] >> rfs []) >>
  (* to the hand-over *)
  `?j s1 ms4. reach ms ms4 /\ ms4.MEM = ms.MEM /\ ms4.gpr 4w = cx.ck /\ ms4.gpr 29w = cx.csp /\ ms4.gpr 5w = cx.cm /\
              run fo host j p s w = (s1, w) /\ s1.stat = Running /\ s1.pc < dimword (:64) /\ s1.fuel < dimword (:64) /\
              m64_ok ms4 /\ ms4.PC = at base 54 /\ ms4.gpr 25w = n2w s1.pc /\ ms4.gpr 6w = n2w s1.fuel /\
              m64_regs s1 ms4 /\ m64_mem p s1 ms4`
    by (`reach ms1 ms3` by rt `ms2` >> `reach ms ms3` by rt `ms1` >>
        `ms3.MEM = ms.MEM` by (qpat_assum `ms3.MEM = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
        Cases_on `s.pc < dn p`
        >- (`ms3.PC = at base (loc p s.pc)` by (qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
            `fits p /\ s.pc < p.code_len` by (qpat_x_assum `s.pc < dn p` mp_tac >> rewrite_tac [dn_facts]) >>
            `p.code_len < 16384` by (drule_all loc_bounds >> decide_tac) >>
            `words_at ms3.MEM base (m64_words p)`
              by (qpat_assum `ms3.MEM = ms.MEM` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
            mp_tac (Q.SPECL [`s.fuel`, `s`, `ms3`, `w`] blocks_correct) >>
            impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rewrite_tac []) >>
            disch_then (qx_choosel_then [`j`, `s1`, `ms4`] strip_assume_tac) >>
            qexistsl_tac [`j`, `s1`, `ms4`] >>
            `!r. r = 4w \/ r = 29w \/ r = 5w ==> ms4.gpr r = ms3.gpr r`
              by (rpt strip_tac >> qpat_assum `!r. ~scratch r /\ r <> 6w /\ _ ==> ms4.gpr r = _` irule >>
                  asm_rewrite_tac [scratch_def] >> simp [vreg_ne]) >>
            rpt conj_tac >>
            FIRST [first_assum ACCEPT_TAC, rt `ms3`,
                   qpat_assum `ms4.MEM = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC,
                   simp [] >> NO_TAC, decide_tac]) >>
        `ms3.PC = at base 54 /\ ms3.gpr 25w = n2w s.pc` by (qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
        qexistsl_tac [`0`, `s`, `ms3`] >> rewrite_tac [run_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >>
  (* the hand-over's writes *)
  `rd64 ms.MEM (cx.ck + 16w) = 0w`
    by (qpat_assum `rd64 ms.MEM (cx.ck + 16w) = _` (fn th => rewrite_tac [th]) >> asm_rewrite_tac []) >>
  `ctl cx p ms4.MEM`
    by (qpat_assum `ms4.MEM = ms.MEM` (fn th => rewrite_tac [ctl_def, th]) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `code_at ms4.MEM (at base 54) step_code`
    by (qpat_assum `ms4.MEM = ms.MEM` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ms` |-> `ms4`, `s` |-> `s1`] flush_correct) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp [] >> NO_TAC]) >>
  disch_then (qx_choose_then `ms5` strip_assume_tac) >>
  (* the call *)
  `!z. in_rng base (4 * LENGTH ws) z \/ in_rng cx.csp 112 z ==> ms5.MEM z = ms.MEM z`
    by (rpt gen_tac >> strip_tac >>
        qpat_assum `!z. ~in_rng cx.ck 16 z /\ _ ==> ms5.MEM z = _` (qspec_then `z` mp_tac) >>
        qpat_assum `ms4.MEM = ms.MEM` (fn th => rewrite_tac [th]) >> disch_then MATCH_MP_TAC >> conj_tac >>
        FIRST (map (fn (n, b, k) =>
                 MATCH_MP_TAC (Q.GENL [`n`, `b`, `k`] (SPEC_ALL apart_sub)) >> qexistsl_tac [n, b, k] >>
                 rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp [] >> NO_TAC])
               [(`56`, `base`, `4 * LENGTH ws`), (`56`, `cx.csp`, `112`),
                (`128`, `base`, `4 * LENGTH ws`), (`128`, `cx.csp`, `112`)])) >>
  `!z. in_rng cx.csp 112 z ==> ms5.MEM z = ms.MEM z`
    by (rpt strip_tac >> qpat_assum `!z. in_rng base _ z \/ _ ==> _` irule >> disj2_tac >> first_assum ACCEPT_TAC) >>
  `keep cx base ws Inv sav ms5.MEM`
    by (rewrite_tac [keep_def] >> rpt conj_tac
        >- (MATCH_MP_TAC (Q.GEN `m` (SPEC_ALL words_out)) >> qexists_tac `ms.MEM` >> rpt conj_tac
            >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
            rpt strip_tac >> qpat_assum `!z. in_rng base _ z \/ _ ==> _` irule >> disj1_tac >> first_assum ACCEPT_TAC)
        >- (qpat_assum `inv_ok _ _` (fn th => MATCH_MP_TAC (Q.GEN `M` (SPEC_ALL (REWRITE_RULE [inv_ok_def] th)))) >>
            qexists_tac `ms.MEM` >> conj_tac >- first_assum ACCEPT_TAC >>
            rewrite_tac [own_def, DE_MORGAN_THM] >> rpt strip_tac >>
            qpat_assum `!z. ~in_rng cx.ck 16 z /\ _ ==> ms5.MEM z = _` (qspec_then `z` mp_tac) >>
            qpat_assum `ms4.MEM = ms.MEM` (fn th => rewrite_tac [th]) >> disch_then MATCH_MP_TAC >>
            conj_tac >> first_assum ACCEPT_TAC)
        >> qx_gen_tac `i` >> strip_tac >>
        `rd64 ms5.MEM (cx.csp + n2w (8 * i)) = rd64 ms.MEM (cx.csp + n2w (8 * i))`
          by (irule rd64_keep >> qexists_tac `112` >> rpt conj_tac >>
              FIRST [first_assum ACCEPT_TAC, simp [] >> NO_TAC, decide_tac]) >>
        pop_assum SUBST1_TAC >> qpat_assum `!j. j < 13 ==> rd64 ms.MEM _ = _` irule >> first_assum ACCEPT_TAC) >>
  `ms5.gpr 4w = cx.ck /\ ms5.gpr 29w = cx.csp`
    by (conj_tac >| [qpat_assum `!r. r <> 13w ==> ms5.gpr r = _` (qspec_then `4w` mp_tac),
                     qpat_assum `!r. r <> 13w ==> ms5.gpr r = _` (qspec_then `29w` mp_tac)] >>
        (impl_tac >- EVAL_TAC) >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ms` |-> `ms5`, `s` |-> `s1`] (INST_TYPE [alpha |-> ``:'w``] call_correct)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp [] >> NO_TAC]) >>
  disch_then (qx_choose_then `ms6` strip_assume_tac) >>
  `reach ms ms5` by rt `ms4` >>
  qexistsl_tac [`j`, `s1`, `ms6`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  irule sys_trans >> qexists_tac `(ms5, w)` >> conj_tac >- (irule sys_reach >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

(* Any number of rounds, by induction on the fuel: the machine stops, and the function leaves. *)
Theorem loop_correct:
  !f s ms (w : 'w).
    s.fuel = f /\ at_status sc cx p base ws Inv sav s ms /\ ws = m64_words p /\ lay_ok cx p base ws /\
    inv_ok cx Inv /\ sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
    EL 10 sav = cx.ck /\ EL 11 sav = cx.cfn /\ EL 12 sav = base /\ aligned 2 (EL 9 sav) /\
    vm_call_ok ext sc fo host cx p base ws Inv ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
          at_end sc cx p Inv sav (FST (run fo host (SUC s.fuel) p s w)) ms'
Proof
  completeInduct_on `f` >> rpt gen_tac >> strip_tac >>
  `!s2 ms2 (w2 : 'w). at_status sc cx p base ws Inv sav s2 ms2 /\ s2.stat <> Running ==>
                      ?ms'. RTC (sys ext) (ms2, w2) (ms', w2) /\ at_end sc cx p Inv sav s2 ms'`
    by (rpt gen_tac >> strip_tac >>
        `sc s2.stat <> 0w` by (qpat_assum `!st. st <> Running ==> _` irule >> first_assum ACCEPT_TAC) >>
        `words_at ms2.MEM base (m64_words p)`
          by (qpat_assum `at_status _ _ _ _ _ _ _ s2 ms2` (mp_tac o REWRITE_RULE [at_status_def, keep_def]) >>
              qpat_assum `ws = _` (fn th => rewrite_tac [th]) >> strip_tac >> first_assum ACCEPT_TAC) >>
        `parts ms2.MEM base (dn p)` by (irule words_parts >> first_assum ACCEPT_TAC) >>
        mp_tac (Q.INST [`s` |-> `s2`, `ms` |-> `ms2`, `n` |-> `dn p`] stopped_correct) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then (qx_choose_then `ms3` strip_assume_tac) >> qexists_tac `ms3` >>
        conj_tac >- (irule sys_reach >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  Cases_on `s.stat = Running`
  >- (mp_tac round_correct >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`j`, `s1`, `ms1`] strip_assume_tac) >>
      Cases_on `step fo host p s1 w` >> rename1 `step _ _ _ s1 _ = (s2, w2)` >>
      qpat_assum `step _ _ _ _ _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th, pairTheory.FST, pairTheory.SND]) >>
                                                assume_tac th) >>
      `s1.fuel + j <= s.fuel`
        by (qpat_assum `run _ _ j _ s _ = (s1, _)` (fn th => qpat_assum `s1.stat = Running` (fn th2 =>
              ACCEPT_TAC (MATCH_MP run_fuel (CONJ th th2))))) >>
      qpat_assum `step _ _ _ s1 _ = (s2, _)` (fn th => assume_tac (REWRITE_RULE [GSYM run_1r] th)) >>
      `s.fuel < j + (1 + SUC s.fuel)` by decide_tac >>
      qpat_assum `s.fuel < j + _` (fn th => once_rewrite_tac [GSYM (MATCH_MP run_long th)]) >>
      rewrite_tac [run_add] >>
      qpat_assum `run _ _ j _ s _ = (s1, _)` (fn th => rewrite_tac [th]) >> simp_tac std_ss [LET_THM] >>
      qpat_assum `run _ _ 1 _ s1 _ = (s2, _)` (fn th => rewrite_tac [th]) >> simp_tac std_ss [LET_THM] >>
      Cases_on `s2.stat = Running`
      >- (`s2.fuel + 1 <= s1.fuel`
            by (qpat_assum `run _ _ 1 _ s1 _ = (s2, _)` (fn th => qpat_assum `s2.stat = Running` (fn th2 =>
                  ACCEPT_TAC (MATCH_MP run_fuel (CONJ th th2))))) >>
          `s2.fuel < SUC s.fuel` by decide_tac >>
          qpat_assum `s2.fuel < SUC s.fuel` (fn th => rewrite_tac [MATCH_MP run_long th]) >>
          qpat_x_assum `!m. m < f ==> _` (qspec_then `s2.fuel` mp_tac) >> impl_tac >- decide_tac >>
          disch_then (qspecl_then [`s2`, `ms1`, `w2`] mp_tac) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rewrite_tac []) >>
          disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >>
          conj_tac >- (irule sys_trans >> qexists_tac `(ms1, w2)` >> conj_tac >> first_assum ACCEPT_TAC) >>
          first_assum ACCEPT_TAC) >>
      qpat_assum `~(s2.stat = Running)` (fn th => rewrite_tac [MATCH_MP run_stopped th, pairTheory.FST, pairTheory.SND]) >>
      qpat_x_assum `!s2 ms2 w2. _` (qspecl_then [`s2`, `ms1`, `w2`] mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >>
      conj_tac >- (irule sys_trans >> qexists_tac `(ms1, w2)` >> conj_tac >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  qpat_assum `~(s.stat = Running)` (fn th => rewrite_tac [MATCH_MP run_stopped th, pairTheory.FST, pairTheory.SND]) >>
  qpat_x_assum `!s2 ms2 w2. _` irule >> conj_tac >> first_assum ACCEPT_TAC
QED

(* ---- The function ---- *)

(* A call: at the function's start, with t9 at it too, a0 the control block, a1 vm_step, and sp 112 bytes above the frame. *)
Definition at_entry_def:
  at_entry sc cx p base ws Inv s ms <=>
    cb sc cx p s ms.MEM /\ words_at ms.MEM base ws /\ Inv ms.MEM /\ m64_ok ms /\ ms.PC = base /\ ms.gpr 25w = base /\
    ms.gpr 4w = cx.ck /\ ms.gpr 5w = cx.cfn /\ ms.gpr 29w = cx.csp + 112w /\ aligned 2 (ms.gpr 31w)
End

Theorem cb_out:
  cb sc cx p s M /\ w2n cx.ck + 56 < dimword (:64) /\ w2n cx.cr + 128 < dimword (:64) /\
  w2n cx.cm + p.mem_size <= dimword (:64) /\
  (!z. in_rng cx.ck 56 z \/ in_rng cx.cr 128 z \/ in_rng cx.cm p.mem_size z ==> M' z = M z) ==>
  cb sc cx p s M'
Proof
  rewrite_tac [cb_def] >> strip_tac >>
  `!o'. o' + 8 <= 56 ==> rd64 M' (cx.ck + n2w o') = rd64 M (cx.ck + n2w o')`
    by (rpt strip_tac >> irule rd64_keep >> qexists_tac `56` >> rpt conj_tac >>
        FIRST [decide_tac, simp [] >> NO_TAC,
               rpt strip_tac >> qpat_assum `!z. _ \/ _ ==> _` irule >> asm_rewrite_tac []]) >>
  `!o'. o' + 8 <= 128 ==> rd64 M' (cx.cr + n2w o') = rd64 M (cx.cr + n2w o')`
    by (rpt strip_tac >> irule rd64_keep >> qexists_tac `128` >> rpt conj_tac >>
        FIRST [decide_tac, simp [] >> NO_TAC,
               rpt strip_tac >> qpat_assum `!z. _ \/ _ ==> _` irule >> asm_rewrite_tac []]) >>
  `!o'. o' + 8 <= 56 ==> rd64 M' (cx.ck + n2w o') = rd64 M (cx.ck + n2w o')` by first_assum ACCEPT_TAC >>
  rpt conj_tac
  >- (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `0` mp_tac) >> impl_tac >- decide_tac >> rewrite_tac [wordsTheory.WORD_ADD_0] >>
      disch_then SUBST1_TAC >> first_assum ACCEPT_TAC)
  >- (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `8` mp_tac) >> impl_tac >- decide_tac >> rewrite_tac [wordsTheory.WORD_ADD_0] >>
      disch_then SUBST1_TAC >> first_assum ACCEPT_TAC)
  >- (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `16` mp_tac) >> impl_tac >- decide_tac >> rewrite_tac [wordsTheory.WORD_ADD_0] >>
      disch_then SUBST1_TAC >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> qpat_assum `!v. _ ==> rd64 M _ = v` (qspec_then `v` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => rewrite_tac [GSYM th]) >>
      qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `24` mp_tac) >> impl_tac >- decide_tac >> disch_then ACCEPT_TAC)
  >- (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `32` mp_tac) >> impl_tac >- decide_tac >> rewrite_tac [wordsTheory.WORD_ADD_0] >>
      disch_then SUBST1_TAC >> first_assum ACCEPT_TAC)
  >- (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `40` mp_tac) >> impl_tac >- decide_tac >> rewrite_tac [wordsTheory.WORD_ADD_0] >>
      disch_then SUBST1_TAC >> first_assum ACCEPT_TAC)
  >- (qpat_assum `!o'. o' + 8 <= 56 ==> _` (qspec_then `48` mp_tac) >> impl_tac >- decide_tac >> rewrite_tac [wordsTheory.WORD_ADD_0] >>
      disch_then SUBST1_TAC >> first_assum ACCEPT_TAC)
  >- (qx_gen_tac `i` >> strip_tac >> qpat_assum `!o'. o' + 8 <= 128 ==> _` (qspec_then `8 * i` mp_tac) >>
      impl_tac >- decide_tac >> disch_then SUBST1_TAC >>
      qpat_assum `!j. j < 16 ==> rd64 M _ = _` irule >> first_assum ACCEPT_TAC)
  >- (qx_gen_tac `i` >> strip_tac >>
      `p.mem_size <= dimword (:64)` by decide_tac >>
      qpat_assum `!z. _ \/ _ ==> _` (qspec_then `cx.cm + n2w i` mp_tac) >> impl_tac
      >- (disj2_tac >> disj2_tac >> irule in_rng_at >> conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then SUBST1_TAC >> qpat_assum `!j. j < p.mem_size ==> M _ = _` irule >> first_assum ACCEPT_TAC)
  >> first_assum ACCEPT_TAC
QED

Theorem saved_len:
  LENGTH saved = 10 /\ LENGTH (saved ++ [4w; 5w; 25w]) = 13
Proof
  EVAL_TAC
QED

(* A call of the function, on a control block that holds any machine state, for any program and fuel, returns: the control block
   holds the state the machine stops in, the world is the one it leaves, and the caller has its registers and stack pointer back. *)
Theorem m64_run_correct:
  at_entry sc cx p base (m64_words p) Inv s ms /\ lay_ok cx p base (m64_words p) /\ inv_ok cx Inv /\
  sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
  vm_call_ok ext sc fo host cx p base (m64_words p) Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
        cb sc cx p (FST (run fo host (SUC s.fuel) p s w)) ms'.MEM /\ Inv ms'.MEM /\ m64_ok ms' /\
        ms'.PC = ms.gpr 31w /\ ms'.gpr 29w = ms.gpr 29w /\ !r. MEM r saved ==> ms'.gpr r = ms.gpr r
Proof
  strip_tac >>
  qpat_assum `at_entry _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_entry_def]) >>
  qpat_assum `lay_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [lay_ok_def]) >>
  qabbrev_tac `ws = m64_words p` >>
  `92 <= LENGTH ws` by simp [Abbr `ws`, ws_92] >>
  `parts ms.MEM base (dn p)` by (irule words_parts >> fs [Abbr `ws`]) >>
  qpat_assum `parts _ _ _` (strip_assume_tac o REWRITE_RULE [parts_def]) >>
  `at base 0 = base` by simp [at_def] >>
  `4 * LENGTH ws < dimword (:64)` by decide_tac >>
  mp_tac (Q.INST [`L` |-> `LENGTH (ws : word32 list)`] enter_correct) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_rewrite_tac [] >> NO_TAC,
                                      irule apart_sym >> first_assum ACCEPT_TAC]) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qabbrev_tac `sav = MAP ms.gpr (saved ++ [4w; 5w; 25w])` >>
  `!j. j < 13 ==> EL j sav = ms.gpr (EL j (saved ++ [4w; 5w; 25w]))`
    by (rpt strip_tac >> qunabbrev_tac `sav` >> irule listTheory.EL_MAP >> simp [saved_len]) >>
  `EL 9 sav = ms.gpr 31w /\ EL 10 sav = cx.ck /\ EL 11 sav = cx.cfn /\ EL 12 sav = base`
    by (rpt conj_tac >| [qpat_assum `!j. j < 13 ==> EL j sav = _` (qspec_then `9` mp_tac),
                         qpat_assum `!j. j < 13 ==> EL j sav = _` (qspec_then `10` mp_tac),
                         qpat_assum `!j. j < 13 ==> EL j sav = _` (qspec_then `11` mp_tac),
                         qpat_assum `!j. j < 13 ==> EL j sav = _` (qspec_then `12` mp_tac)] >>
        (impl_tac >- decide_tac) >> disch_then SUBST1_TAC >> CONV_TAC (LAND_CONV (RAND_CONV EVAL)) >>
        FIRST [REFL_TAC, first_assum ACCEPT_TAC]) >>
  (* the frame and the rest of memory *)
  `!z. in_rng cx.ck 56 z \/ in_rng cx.cr 128 z \/ in_rng cx.cm p.mem_size z \/ in_rng base (4 * LENGTH ws) z ==>
       ms1.MEM z = ms.MEM z`
    by (rpt gen_tac >> strip_tac >> qpat_assum `!z. ~in_rng cx.csp 112 z ==> _` irule >>
        FIRST (map (fn (b, k) =>
                 MATCH_MP_TAC (Q.GENL [`n`, `b`, `k`] (SPEC_ALL apart_sub)) >> qexistsl_tac [`112`, b, k] >>
                 rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp [] >> NO_TAC,
                                        irule apart_sym >> first_assum ACCEPT_TAC])
               [(`cx.ck`, `56`), (`cx.cr`, `128`), (`cx.cm`, `p.mem_size`), (`base`, `4 * LENGTH ws`)])) >>
  `cb sc cx p s ms1.MEM`
    by (MATCH_MP_TAC (Q.GEN `M` (SPEC_ALL cb_out)) >> qexists_tac `ms.MEM` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        rpt strip_tac >> qpat_assum `!z. _ \/ _ \/ _ \/ _ ==> _` irule >> asm_rewrite_tac []) >>
  `keep cx base ws Inv sav ms1.MEM`
    by (rewrite_tac [keep_def] >> rpt conj_tac
        >- (MATCH_MP_TAC (Q.GEN `m` (SPEC_ALL words_out)) >> qexists_tac `ms.MEM` >> rpt conj_tac
            >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
            rpt strip_tac >> qpat_assum `!z. _ \/ _ \/ _ \/ _ ==> _` irule >> asm_rewrite_tac [])
        >- (qpat_assum `inv_ok _ _` (fn th => MATCH_MP_TAC (Q.GEN `M` (SPEC_ALL (REWRITE_RULE [inv_ok_def] th)))) >>
            qexists_tac `ms.MEM` >> conj_tac >- first_assum ACCEPT_TAC >>
            rewrite_tac [own_def, DE_MORGAN_THM] >> rpt strip_tac >>
            qpat_assum `!z. ~in_rng cx.csp 112 z ==> _` irule >> first_assum ACCEPT_TAC)
        >> qx_gen_tac `i` >> strip_tac >>
        qpat_assum `!j. j < 13 ==> rd64 ms1.MEM _ = _` (qspec_then `i` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        disch_then SUBST1_TAC >> qpat_assum `!j. j < 13 ==> EL j sav = _` (qspec_then `i` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => rewrite_tac [th])) >>
  `ms1.gpr 4w = cx.ck /\ ms1.gpr 29w = cx.csp`
    by (qpat_assum `ms1.gpr = _` (fn th => rewrite_tac [th, combinTheory.APPLY_UPDATE_THM]) >> EVAL_TAC >>
        first_assum ACCEPT_TAC) >>
  `at_status sc cx p base ws Inv sav s ms1` by (rewrite_tac [at_status_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `ms1`, `w`] loop_correct) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, rewrite_tac [] >> NO_TAC,
                                      qunabbrev_tac `ws` >> rewrite_tac [] >> NO_TAC,
                                      qpat_assum `EL 9 sav = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC]) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qpat_x_assum `at_end _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_end_def]) >>
  qexists_tac `ms2` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule sys_trans >> qexists_tac `(ms1, w)` >> conj_tac >- (irule sys_reach >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC)
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >> rewrite_tac [listTheory.MEM_EL, saved_len] >> rpt strip_tac >> qpat_x_assum `r = _` SUBST1_TAC >>
  qpat_assum `!j. j < 10 ==> ms2.gpr _ = _` (qspec_then `n` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then SUBST1_TAC >> qpat_assum `!j. j < 13 ==> EL j sav = _` (qspec_then `n` mp_tac) >>
  impl_tac >- decide_tac >> disch_then SUBST1_TAC >> asm_rewrite_tac [] >>
  `EL n (saved ++ [4w; 5w; 25w]) = EL n saved` by (irule rich_listTheory.EL_APPEND1 >> simp [saved_len]) >>
  asm_rewrite_tac []
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("m64_run_correct", m64_run_correct)];
