(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): a block's exit. The code sits at word positions from a base,
   at base h; the block for pc t at position loc t. XGoto is a b; XBranch tests the register's two words with orrs, then bne and b;
   XJump compares the register with the code's length, hands over at or above it, and else goes through a table of b, one per pc. *)
Theory arm32Exit
Ancestors
  machine ntl arm32Step arm32Ops arm32Check
Libs
  wordsLib blastLib

val _ = augment_srw_ss [rewrites [combinTheory.APPLY_UPDATE_THM]];

(* ---- Positions ---- *)

Definition at_def:
  at (base : word32) (h : num) = base + n2w (4 * h)
End

(* The offset field of a branch at position h to position t: the pc reads 8 bytes, two words, ahead. *)
Definition rel24_def:
  rel24 h t = (n2w t - n2w (h + 2)) : word24
End

Definition br_at_def:
  br_at (c : word4) h t = (c, Branch (BranchTarget ((sw2sw (rel24 h t) : word32) << 2)))
End

Theorem rel_bits[local]:
  !(H : word32) (T : word32) (b : word32) (K : word32). H <+ 0x400000w /\ T <+ 0x400000w /\ K <+ 0x400000w ==>
     b + H << 2 + (sw2sw (w2w T - w2w (H + K + 2w) : word24) : word32) << 2 + K << 2 + 8w = b + T << 2
Proof
  BBLAST_TAC
QED

(* A branch at h + k, reached from position h as the step lemmas leave it: pc + offset + (4k + 8). *)
Theorem at_rel:
  !k. h + k < 4194304 /\ t < 4194304 ==> at base h + (sw2sw (rel24 (h + k) t) : word32) << 2 + n2w (4 * k + 8) = at base t
Proof
  rpt strip_tac >> rewrite_tac [at_def, rel24_def] >>
  `(n2w t : word24) = w2w (n2w t : word32) /\ (n2w (h + k + 2) : word24) = w2w (n2w h + n2w k + 2w : word32)`
    by simp [wordsTheory.w2w_n2w, wordsTheory.word_add_n2w] >>
  `(n2w (4 * h) : word32) = n2w h << 2 /\ (n2w (4 * t) : word32) = n2w t << 2 /\
   (n2w (4 * k + 8) : word32) = n2w k << 2 + 8w`
    by simp [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >>
  `(n2w h : word32) <+ 0x400000w /\ (n2w t : word32) <+ 0x400000w /\ (n2w k : word32) <+ 0x400000w`
    by simp [wordsTheory.word_lo_n2w] >>
  asm_rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC] >> rewrite_tac [wordsTheory.WORD_ADD_ASSOC] >>
  irule rel_bits >> asm_rewrite_tac []
QED

fun at_rel_k k = SIMP_RULE std_ss [] (Q.SPEC [QUOTE (Int.toString k)] at_rel);
fun rel_by k tq = mp_tac (Q.INST [`t` |-> tq] (at_rel_k k)) >> impl_tac >- decide_tac >> simp [];

Theorem at_add:
  at base h + n2w (4 * k) = at base (h + k)
Proof
  simp [at_def, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w]
QED

Theorem at_al:
  aligned 2 (at base h) ==> aligned 2 (at base t)
Proof
  rewrite_tac [at_def] >>
  `!k. (n2w (4 * k) : word32) = n2w k << 2` by simp [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >>
  asm_rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

Theorem code_at_append:
  !xs a. code_at m a (xs ++ ys) <=> code_at m a xs /\ code_at m (a + n2w (4 * LENGTH xs)) ys
Proof
  Induct >- simp_tac std_ss [code_at_def, listTheory.APPEND, listTheory.LENGTH, wordsTheory.WORD_ADD_0] >>
  rpt gen_tac >> asm_simp_tac std_ss [code_at_def, listTheory.APPEND, listTheory.LENGTH, GSYM CONJ_ASSOC] >>
  `a + 4w + n2w (4 * LENGTH xs) = a + n2w (4 * SUC (LENGTH xs))`
    by rewrite_tac [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  asm_rewrite_tac []
QED

(* ---- One step at a time ---- *)

val upd = SIMP_TAC (std_ss ++ simpLib.type_ssfrag ``:RName``)
  [armTheory.arm_state_accfupds, armTheory.PSR_accfupds, combinTheory.K_THM, combinTheory.APPLY_UPDATE_THM];

(* Step the instruction at the current state X of an NRC goal with lem X, after the side conditions. *)
fun step lem (asl, g) =
  let val count_conv = QUANT_CONV (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV))))
      val al = [arm32_ok_def, aligned4, aligned_add, aligned_lits]
      fun go (asl, g) =
        let val X = rand (find_term (fn t => is_comb t andalso is_const (rator t) andalso
                                             fst (dest_const (rator t)) = "NextStateARM") g) in
          (mp_tac (lem X) >> impl_tac
           >- (rpt conj_tac >> ((fs al >> NO_TAC) ORELSE (fs (COND_RAND :: al) >> NO_TAC))) >>
           strip_tac >> asm_simp_tac (srw_ss()) []) (asl, g)
        end
  in (TRY (CONV_TAC count_conv) >>
      rewrite_tac [arithmeticTheory.NRC, arm32_next_def] >> simp_tac bool_ss [PULL_EXISTS] >> go) (asl, g) end;

fun at th = fn X => SPEC X th;
fun bw q th = at (Q.INST [`w` |-> q] th);
val pc_al = `aligned 2 (at base h)` by (qpat_assum `arm32_ok ms` mp_tac >>
  qpat_assum `ms.REG RName_PC = _` (fn th => rewrite_tac [arm32_ok_def, th]) >> rw []) >>
  qpat_x_assum `ms.REG RName_PC = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th);

val frame_tac = qpat_x_assum `arm32_st _ _ _ _` (fn th => match_mp_tac (MATCH_MP st_frame' th)) >> upd >>
  fs [arm32_ok_def, scratch_def] >> rw [] >> metis_tac [at_al];

(* ---- XGoto ---- *)

Definition goto_code_def:
  goto_code h t = [br_at 14w h t]
End

Theorem goto_correct:
  arm32_st cx p s ms /\ ms.REG RName_PC = at base h /\ h < 4194304 /\ t < 4194304 /\
  code_at ms.MEM (ms.REG RName_PC) (goto_code h t) ==>
  ?ms'. NRC arm32_next 1 ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
        ms'.REG RName_0usr = ms.REG RName_0usr /\ ms'.REG RName_PC = at base t
Proof
  rewrite_tac [goto_code_def, br_at_def, code_at_def] >> strip_tac >> `arm32_ok ms` by fs [arm32_st_def] >>
  `at base h + (sw2sw (rel24 h t) : word32) << 2 + 8w = at base t` by rel_by 0 `t` >>
  map_every step [bw `rel24 h t` step_b] >> rpt conj_tac >> upd
  >- frame_tac
  >> rewrite_tac [fuel_of_def] >> upd
QED

(* ---- XBranch ---- *)

Definition branch_code_def:
  branch_code a h t1 t2 = [ldrd0 a; (14w, Data (Register (12w, T, 0w, 0w, 1w, SRType_LSL, 0))); br_at 1w (h + 2) t1; br_at 14w (h + 3) t2]
End

Theorem halves_or[local]:
  (((31 >< 0) (v : word64) : word32) || (63 >< 32) v = 0w) <=> v = 0w
Proof
  BBLAST_TAC
QED

Theorem branch_correct:
  a < 16 /\ arm32_st cx p s ms /\ ms.REG RName_PC = at base h /\ h + 3 < 4194304 /\ t1 < 4194304 /\ t2 < 4194304 /\
  code_at ms.MEM (ms.REG RName_PC) (branch_code a h t1 t2) ==>
  ?ms'. RTC arm32_next ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
        ms'.REG RName_PC = at base (if s.regs a = 0w then t2 else t1)
Proof
  rewrite_tac [branch_code_def, br_at_def, code_at_def] >> strip_tac >>
  `arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr)` by fs [arm32_st_def] >> pc_al >>
  `at base h + (sw2sw (rel24 (h + 2) t1) : word32) << 2 + 16w = at base t1 /\
   at base h + (sw2sw (rel24 (h + 3) t2) : word32) << 2 + 20w = at base t2`
    by (conj_tac >| [rel_by 2 `t1`, rel_by 3 `t2`]) >>
  Cases_on `s.regs a = 0w`
  >- (`?ms'. NRC arm32_next 4 ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
             ms'.REG RName_PC = at base t2` suffices_by metis_tac [arithmeticTheory.NRC_RTC] >>
      map_every step [at (Q.INST [`r` |-> `s.regs`, `b` |-> `a`] ldrd0_pair), at step_orrs0_1, bw `rel24 (h + 2) t1` step_bne, bw `rel24 (h + 3) t2` step_b] >>
      rpt conj_tac >> upd
      >- frame_tac
      >> rewrite_tac [fuel_of_def] >> upd)
  >> `?ms'. NRC arm32_next 3 ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
            ms'.REG RName_PC = at base t1` suffices_by (strip_tac >> qexists_tac `ms'` >> fs [] >> metis_tac [arithmeticTheory.NRC_RTC]) >>
  map_every step [at (Q.INST [`r` |-> `s.regs`, `b` |-> `a`] ldrd0_pair), at step_orrs0_1, bw `rel24 (h + 2) t1` step_bne] >>
  asm_simp_tac std_ss [halves_or] >> rpt conj_tac >> upd
  >- frame_tac
  >> rewrite_tac [fuel_of_def] >> upd
QED

(* ---- XJump ---- *)

(* The code's length n into r12, a byte at a time; then cmp r1, #0; cmpeq r0, r12; bhs to the hand-over at c. *)
Definition jtest_code_def:
  jtest_code a n h c =
    [ldrd0 a; (14w, Data (Move (F, F, 12w, w2w ((7 >< 0) (n2w n : word32) : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0xC00w || w2w ((15 >< 8) (n2w n : word32) : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0x800w || w2w ((23 >< 16) (n2w n : word32) : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0x400w || w2w ((31 >< 24) (n2w n : word32) : word8))));
     (14w, Data (TestCompareImmediate (2w, 1w, 0w)));
     (0w, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)));
     br_at 2w (h + 7) c]
End

(* The table: add r12, pc, r0, lsl #2; bx r12; then b to each pc's block. *)
Definition tbl_def:
  tbl h loc i 0 = [] /\
  tbl h loc i (SUC m) = br_at 14w (h + i) (loc i) :: tbl h loc (i + 1) m
End

Definition jump_code_def:
  jump_code a n h c loc =
    jtest_code a n h c ++
    [(14w, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2))); (14w, Branch (BranchExchange 12w))] ++
    tbl (h + 10) loc 0 n
End

Theorem imm_not[local]:
  !imm : word32. (((~w2w ((7 >< 0) imm : word8) && ~(w2w ((15 >< 8) imm : word8) #>> 24)) &&
    ~(w2w ((31 >< 24) imm : word8) #>> 8)) && ~(w2w ((23 >< 16) imm : word8) #>> 16)) = ~imm
Proof
  BBLAST_TAC
QED

Theorem cond_C[local]:
  !c (a : PSR) b. (if c then a else b).C = if c then a.C else b.C
Proof
  rw []
QED

Theorem carry_m1[local]:
  !a : word32. CARRY_OUT a (-1w) T
Proof
  gen_tac >> `(-1w : word32) = ~0w` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac [carry_sub] >> BBLAST_TAC
QED

Theorem jump_lt[local]:
  n < dimword (:32) ==>
  (w2n (v : word64) < n <=> ((63 >< 32) v : word32) = 0w /\ ((31 >< 0) v : word32) <+ n2w n)
Proof
  strip_tac >> `?m : word32. n = w2n m` by (qexists_tac `n2w n` >> simp []) >>
  pop_assum SUBST_ALL_TAC >> rewrite_tac [wordsTheory.n2w_w2n] >>
  `w2n m = w2n (w2w m : word64)` by simp [wordsTheory.w2n_w2w] >> pop_assum SUBST1_TAC >>
  rewrite_tac [GSYM wordsTheory.WORD_LO] >> BBLAST_TAC
QED

fun bn k th = Q.INST [`b` |-> [QUOTE ("(" ^ Int.toString (k+7) ^ " >< " ^ Int.toString k ^ ") (n2w n : word32)")]] th;

Theorem jtest_correct:
  a < 16 /\ arm32_st cx p s ms /\ ms.REG RName_PC = at base h /\ h + 7 < 4194304 /\ c < 4194304 /\ n < dimword (:32) /\
  code_at ms.MEM (ms.REG RName_PC) (jtest_code a n h c) ==>
  ?ms'. NRC arm32_next 8 ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
        ms'.REG RName_0usr = (31 >< 0) (s.regs a) /\
        ms'.REG RName_PC = if w2n (s.regs a) < n then at base (h + 8) else at base c
Proof
  rewrite_tac [jtest_code_def, br_at_def, code_at_def] >> strip_tac >>
  `arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr)` by fs [arm32_st_def] >> pc_al >>
  `at base h + (sw2sw (rel24 (h + 7) c) : word32) << 2 + 36w = at base c` by rel_by 7 `c` >>
  `at base h + 32w = at base (h + 8)` by (mp_tac (Q.INST [`k` |-> `8`] at_add) >> simp []) >>
  map_every step [at (Q.INST [`r` |-> `s.regs`, `b` |-> `a`] ldrd0_pair), at (bn 0 step_mov12_b), at (bn 8 step_orr12_b8),
                  at (bn 16 step_orr12_b16), at (bn 24 step_orr12_b24), at step_cmp1_0, at step_cmpeq0_12, bw `rel24 (h + 7) c` step_bcs] >>
  rpt conj_tac >> upd
  >- frame_tac
  >- (rewrite_tac [fuel_of_def] >> upd)
  >> simp_tac std_ss [cond_C, armTheory.PSR_accfupds, combinTheory.K_THM] >>
  rewrite_tac [imm_not, carry_sub, carry_m1, GSYM wordsTheory.WORD_NOT_LOWER] >> asm_simp_tac std_ss [jump_lt] >>
  Cases_on `((63 >< 32) (s.regs a) : word32) = 0w` >> Cases_on `((31 >< 0) (s.regs a) : word32) <+ n2w n` >> asm_rewrite_tac []
QED

Theorem tbl_at:
  !m i. code_at mm (at base (h + i)) (tbl h loc i m) /\ i <= j /\ j < i + m ==>
        word_at mm (at base (h + j)) (enc (br_at 14w (h + j) (loc j)))
Proof
  Induct >> rw [tbl_def, code_at_def] >> Cases_on `i = j` >- fs [] >>
  first_x_assum (qspecl_then [`i + 1`] mp_tac) >> impl_tac >- (fs [] >> fs [GSYM at_add, wordsTheory.word_add_n2w] >>
    qpat_x_assum `code_at _ (_ + 4w) _` mp_tac >> simp [at_def, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w]) >>
  simp []
QED

Theorem lo_shift[local]:
  ((63 >< 32) (v : word64) : word32) = 0w ==> ((31 >< 0) v : word32) << 2 = n2w (4 * w2n v) /\ w2n v < 4294967296
Proof
  strip_tac >> `v <+ 0x100000000w` by (pop_assum mp_tac >> BBLAST_TAC) >>
  `w2n v < 4294967296` by fs [wordsTheory.WORD_LO] >> simp [] >>
  `((31 >< 0) v : word32) = n2w (w2n v)` by (simp [wordsTheory.word_extract_n2w] >> rw [] >>
     Cases_on `v` >> fs [wordsTheory.word_extract_n2w, bitTheory.BITS_THM] >> fs []) >>
  asm_rewrite_tac [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >> simp []
QED

Theorem al_bits[local]:
  !x : word32. aligned 2 x ==> ~word_bit 0 x /\ ~word_bit 1 x
Proof
  simp [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

(* XJump a: the block of the pc in the register, or the hand-over at c when it is no pc of the code. *)
Theorem jump_correct:
  a < 16 /\ arm32_st cx p s ms /\ ms.REG RName_PC = at base h /\ h + 10 + n < 4194304 /\ c < 4194304 /\
  (!i. i < n ==> loc i < 4194304) /\ code_at ms.MEM (ms.REG RName_PC) (jump_code a n h c loc) ==>
  ?ms'. RTC arm32_next ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
        ms'.REG RName_PC = if w2n (s.regs a) < n then at base (loc (w2n (s.regs a))) else at base c
Proof
  rewrite_tac [jump_code_def, code_at_append] >> strip_tac >>
  `aligned 2 (at base h)` by (`arm32_ok ms` by fs [arm32_st_def] >> qpat_assum `arm32_ok ms` mp_tac >>
    qpat_assum `ms.REG RName_PC = _` (fn th => rewrite_tac [arm32_ok_def, th]) >> rw []) >>
  `n < dimword (:32)` by simp [] >>
  `h + 7 < 4194304` by decide_tac >>
  drule_all jtest_correct >> strip_tac >>
  reverse (Cases_on `w2n (s.regs a) < n`) >- (qexists_tac `ms'` >> fs [] >> metis_tac [arithmeticTheory.NRC_RTC]) >>
  `LENGTH (jtest_code a n h c) = 8` by simp [jtest_code_def] >>
  fs [] >> qabbrev_tac `j = w2n (s.regs a)` >>
  `((63 >< 32) (s.regs a) : word32) = 0w` by (qpat_x_assum `j < n` mp_tac >> simp [Abbr `j`, jump_lt]) >>
  drule lo_shift >> strip_tac >>
  `arm32_ok ms'` by fs [arm32_st_def] >>
  `align 2 (at base (h + 8) + 8w) = at base (h + 10)`
    by (`at base (h + 8) + 8w = at base (h + 10)` by (mp_tac (Q.INST [`h` |-> `h + 8`, `k` |-> `2`] at_add) >> simp []) >>
        asm_rewrite_tac [] >> metis_tac [alignmentTheory.aligned_def, at_al]) >>
  `at base (h + 10) + n2w (4 * j) = at base (h + 10 + j)` by rewrite_tac [at_add] >>
  `at base h + 40w = at base (h + 10) /\ at base h + 32w = at base (h + 8)`
    by (conj_tac >| [mp_tac (Q.INST [`k` |-> `10`] at_add), mp_tac (Q.INST [`k` |-> `8`] at_add)] >> simp []) >>
  `word_at ms.MEM (at base (h + 10 + j)) (enc (br_at 14w (h + 10 + j) (loc j)))`
    by (mp_tac (Q.INST [`h` |-> `h + 10`, `mm` |-> `ms.MEM`] (Q.SPECL [`n`, `0`] tbl_at)) >> impl_tac
        >- (qpat_x_assum `code_at _ (_ + 40w) _` mp_tac >> asm_rewrite_tac [] >> simp []) >>
        rewrite_tac []) >>
  `at base (h + 10 + j) + (sw2sw (rel24 (h + 10 + j) (loc j)) : word32) << 2 + 8w = at base (loc j)`
    by (mp_tac (Q.INST [`h` |-> `h + 10 + j`, `t` |-> `(loc : num -> num) (j : num)`] (at_rel_k 0)) >> impl_tac >- (res_tac >> decide_tac) >> simp []) >>
  qpat_x_assum `code_at _ (_ + 32w) _` mp_tac >> asm_rewrite_tac [code_at_def] >> strip_tac >>
  `?ms2. NRC arm32_next 3 ms' ms2 /\ arm32_st cx p s ms2 /\ ms2.MEM = ms.MEM /\ fuel_of ms2 = fuel_of ms /\
         ms2.REG RName_PC = at base (loc j)` suffices_by
    (strip_tac >> qexists_tac `ms2` >> asm_rewrite_tac [] >>
     metis_tac [arithmeticTheory.NRC_RTC, relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]) >>
  qpat_x_assum `ms'.REG RName_PC = _` (fn th => assume_tac th) >>
  `aligned 2 (at base (h + 8)) /\ aligned 2 (at base (h + 10 + j))` by metis_tac [at_al] >>
  `~word_bit 0 (at base (h + 10 + j)) /\ ~word_bit 1 (at base (h + 10 + j))` by metis_tac [al_bits] >>
  RULE_ASSUM_TAC (REWRITE_RULE [br_at_def]) >>
  map_every step [at step_add12pc, at step_bx12, bw `rel24 (h + 10 + j) (loc j)` step_b] >>
  rpt conj_tac >> upd
  >- frame_tac
  >> qpat_x_assum `fuel_of ms' = _` (fn th => rewrite_tac [GSYM th]) >> rewrite_tac [fuel_of_def] >> upd
QED
