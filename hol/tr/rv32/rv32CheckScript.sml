(* Backend RV32 (docs/design/translator-rv32.md): the code that can leave a block before its end, and the block's own exits.

   RV32 branches reach 4 KiB, so a test that leaves the block branches over a jal (skip_jal), which reaches 1 MiB. Code here runs
   through internal branches, so it is run by xrun, which fetches each instruction from the code list by its address and checks L3's
   side conditions on the way; xrun_crun turns such a run into rv32_cstep steps. The pc conditions are stated through side: code
   that lies on one side of 2^31, and targets on the same side, are all that L3 needs of the pc (side_nov, side_pc4).

   The fuel is a pair: its low word in a2 and its high word at k + 12, k in a0. The charge borrows 2^32 from the high word when the
   low word is short, and leaves for the hand-over when the pair does not cover it (charge_correct). A VM address is a pair too: the
   bounds check leaves when its high word is not 0, or when the low word is above the memory's size, in a3, less the width
   (bounds_correct). The zero test, a goto and a two-way branch on a pair follow (zero_correct, goto_correct, branch_correct). *)
Theory rv32Check
Ancestors
  machine integer_word rv32Spec rv32Ops rv32L3 rv32Data
Libs
  wordsLib blastLib

val _ = List.app (fn n => (Parse.temp_clear_overloads_on n; Parse.temp_overload_on (n, prim_mk_const {Thy = "rv32Spec", Name = n})))
  ["XORI", "XOR", "Store", "Shift", "SW", "SUB", "SRLI", "SRL", "SRAI", "SRA", "SLTU", "SLTIU", "SLTI", "SLT", "SLLI", "SLL", "SH",
   "SB", "REMU", "REM", "ORI", "OR", "MULHU", "MULHSU", "MULH", "MUL", "Load", "LW", "LHU", "LH", "LBU", "LB", "Jal", "DIVU",
   "Branch", "BNE", "BLTU", "BLT", "BGEU", "BGE", "BEQ", "ANDI", "AND", "ADDI", "ADD"];

val run_rw = [lseq_def, lseq_append, l3_ok_def, wr_out_def, l3_upd_def, canon_out_def, wreg_def, rv32_exec_def, wx_def, rx_def,
              iop_eval_def, rop_eval_def, shop_eval_def, combinTheory.APPLY_UPDATE_THM, scratch_def, mv_def, LET_THM];

Overload crun = ``RTC rv32_cstep``

Theorem lseq_crun:
  EVERY flows is /\ code_at t.mem t.pc is /\ code_in R t.pc (LENGTH is) /\ pc_ok t.pc (LENGTH is) /\ lseq R C is t = SOME t' ==>
  crun (C, t) (FOLDL l3_upd C is, t') /\ t'.pc = t.pc + n2w (4 * LENGTH is) /\ !a. R a ==> t'.mem a = t.mem a
Proof
  strip_tac >> drule_all lseq_run >> metis_tac [arithmeticTheory.NRC_RTC]
QED

Definition jal_tgt_def:
  jal_tgt (pc : word32) (d : word20) = pc + sw2sw ((w2w d : 21 word) << 1)
End

Definition skip_jal_def:
  skip_jal f a b (d : word20) = [Branch f a b 4w; Jal 0w d]
End

val pc0_tac = qpat_x_assum `!j. j < 2 ==> _` (fn th => map_every (fn q => mp_tac (Q.SPEC q th)) [`0`, `1`]) >> simp [];

Theorem skip_jal_correct:
  code_at t.mem t.pc (skip_jal f a b d) /\ pc_ok t.pc 2 /\ nov t.pc 8w /\ nov (t.pc + 4w) (sw2sw ((w2w d : 21 word) << 1)) /\
  (1 >< 0) t.pc = (0w : word2) /\ (1 >< 0) (jal_tgt (t.pc + 4w) d) = (0w : word2) ==>
  crun (C, t) (C DELETE 0w, t with pc := if bop_eval f (rx t a) (rx t b) then t.pc + 8w else jal_tgt (t.pc + 4w) d)
Proof
  rw [skip_jal_def, code_at_def, pc_ok_def, jal_tgt_def]
  >- (irule relationTheory.RTC_SINGLE >> simp [rv32_cstep_def] >> qexists_tac `Branch f a b 4w` >>
      simp [l3_ok_def, rv32_exec_def, jump_to_def, l3_upd_def, canon_out_def, wreg_def] >>
      conj_tac >- pc0_tac >> qpat_x_assum `(1 >< 0) t.pc = _` mp_tac >> BBLAST_TAC)
  >> irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(C DELETE 0w, t with pc := t.pc + 4w)` >> conj_tac
  >- (simp [rv32_cstep_def] >> qexists_tac `Branch f a b 4w` >>
      simp [l3_ok_def, rv32_exec_def, jump_to_def, l3_upd_def, canon_out_def, wreg_def] >> pc0_tac)
  >> irule relationTheory.RTC_SINGLE >> simp [rv32_cstep_def] >> qexists_tac `Jal 0w d` >>
  simp [l3_ok_def, rv32_exec_def, jump_to_def, l3_upd_def, canon_out_def, wreg_def, wx_def] >>
  pc0_tac >> simp [rv32_component_equality]
QED
Definition side_def:
  side (a : word32) (b : word32) <=> (a <+ 0x80000000w <=> b <+ 0x80000000w)
End

Theorem nov_side[local]:
  !a d. side a (a + d) ==> nov a d
Proof
  rewrite_tac [side_def, nov_def] >> BBLAST_TAC
QED

Theorem pc_side[local]:
  !a. side a (a + 4w) ==> a <> 0x7FFFFFFCw
Proof
  rewrite_tac [side_def] >> BBLAST_TAC
QED
Theorem br_step:
  word_at t.mem t.pc (rv32_enc (Branch f a b off)) /\ side t.pc (t.pc + 4w) /\ side t.pc (t.pc + sw2sw ((w2w off : 13 word) << 1)) /\
  (1 >< 0) (t.pc + sw2sw ((w2w off : 13 word) << 1)) = (0w : word2) ==>
  rv32_cstep (C, t) (C DELETE 0w, t with pc := if bop_eval f (rx t a) (rx t b) then t.pc + sw2sw ((w2w off : 13 word) << 1) else t.pc + 4w)
Proof
  strip_tac >> simp [rv32_cstep_def] >> qexists_tac `Branch f a b off` >>
  simp [l3_ok_def, rv32_exec_def, jump_to_def, l3_upd_def, canon_out_def, wreg_def, nov_side, pc_side] >> rw []
QED

Theorem fuel_lt[local]:
  n < 2048 ==> (w2n (lo : word32) + 2 ** 32 * w2n (hi : word32) < n <=> hi = 0w /\ w2n lo < n)
Proof
  strip_tac >> Cases_on `hi = 0w` >> simp [] >> `0 < w2n hi` by (Cases_on `hi` >> fs []) >> simp []
QED

Theorem fuel_plain[local]:
  n <= w2n (lo : word32) ==> w2n (lo - n2w n) + 2 ** 32 * w2n (hi : word32) = w2n lo + 2 ** 32 * w2n hi - n
Proof
  strip_tac >> `n < 2 ** 32` by (assume_tac (Q.ISPEC `lo : word32` wordsTheory.w2n_lt) >> fs []) >>
  `n2w n <=+ lo` by (rw [wordsTheory.WORD_LS] >> fs []) >> simp [wordsTheory.word_sub_w2n] >> fs []
QED

Theorem sub_borrow[local]:
  w2n (lo : word32) < n /\ n < 2048 ==> w2n (lo - n2w n) = w2n lo + 4294967296 - n
Proof
  strip_tac >> `-(n2w n : word32) = n2w (4294967296 - n)` by (rewrite_tac [wordsTheory.word_2comp_n2w, wordsTheory.dimword_32] >> simp []) >>
  asm_rewrite_tac [wordsTheory.word_sub_def] >> rewrite_tac [wordsTheory.word_add_def, wordsTheory.w2n_n2w, wordsTheory.dimword_32] >>
  simp []
QED

Theorem fuel_borrow[local]:
  w2n (lo : word32) < n /\ n < 2048 /\ hi <> (0w : word32) ==>
  w2n (lo - n2w n) + 2 ** 32 * w2n (hi - 1w) = w2n lo + 2 ** 32 * w2n hi - n
Proof
  strip_tac >> `1w <=+ hi` by (simp [wordsTheory.WORD_LS] >> Cases_on `hi` >> fs []) >>
  `0 < w2n hi` by (Cases_on `hi` >> fs []) >> simp [wordsTheory.word_sub_w2n, sub_borrow, arithmeticTheory.LEFT_SUB_DISTRIB]
QED
Definition fetch_def:
  fetch (a : word32) [] pc = NONE /\
  fetch a (i :: is) pc = if pc = a then SOME i else fetch (a + 4w) is pc
End

Definition xrun_def:
  xrun R base code 0 C t = SOME (C, t) /\
  xrun R base code (SUC k) C t =
    case fetch base code t.pc of
    | NONE => SOME (C, t)
    | SOME i => if l3_ok C i t /\ wr_out R i t /\ t.pc <> 0x7FFFFFFCw then
                  (case rv32_exec i t of NONE => NONE | SOME t1 => xrun R base code k (l3_upd C i) t1)
                else NONE
End

Theorem xrun_eq:
  xrun R base code k C t =
    if k = 0 then SOME (C, t) else
    case fetch base code t.pc of
    | NONE => SOME (C, t)
    | SOME i => if l3_ok C i t /\ wr_out R i t /\ t.pc <> 0x7FFFFFFCw then
                  (case rv32_exec i t of NONE => NONE | SOME t1 => xrun R base code (k - 1) (l3_upd C i) t1)
                else NONE
Proof
  Cases_on `k` >> simp [xrun_def]
QED

Theorem pc_arith[local]:
  (a : word32) + n2w (SUC j) = a + 1w + n2w j /\ a + 4w + n2w k = a + n2w (k + 4) /\
  a + n2w (4 * (j + 1)) = a + 4w + n2w (4 * j) /\ a + 4w + n2w (4 * n) = a + n2w (4 * SUC n)
Proof
  rewrite_tac [arithmeticTheory.ADD1, arithmeticTheory.MULT_SUC, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w] >>
  rpt conj_tac >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

Theorem fetch_at[local]:
  !code base. code_at m base code /\ fetch base code pc = SOME i ==> word_at m pc (rv32_enc i)
Proof
  Induct >> simp [fetch_def, code_at_def] >> rpt gen_tac >> strip_tac >> Cases_on `pc = base` >> gvs [] >> metis_tac []
QED

Theorem exec_out[local]:
  rv32_exec i t = SOME t1 /\ wr_out R i t ==> !a. R a ==> t1.mem a = t.mem a
Proof
  Cases_on `i` >> simp [rv32_exec_def, wx_def, jump_to_def, wr_out_def] >> rw [] >> gvs [] >>
  irule wr_mem_out >> rw [] >> metis_tac []
QED

(* A straight run leaves R as it was, and a run that keeps out of a larger region keeps out of R. *)
Theorem lseq_out:
  !is C t t'. lseq R C is t = SOME t' ==> !a. R a ==> t'.mem a = t.mem a
Proof
  Induct >> simp [lseq_def] >> rpt gen_tac >> rw [] >> Cases_on `rv32_exec h t` >> fs [] >> metis_tac [exec_out]
QED

Theorem lseq_mono:
  !is C t. (!a. R a ==> R' a) /\ lseq R' C is t = SOME t' ==> lseq R C is t = SOME t'
Proof
  Induct >> simp [lseq_def] >> rpt gen_tac >> strip_tac >> qpat_x_assum `_ = SOME _` mp_tac >>
  Cases_on `l3_ok C h t /\ wr_out R' h t` >> asm_rewrite_tac [] >>
  `wr_out R h t` by (Cases_on `h` >> fs [wr_out_def] >> metis_tac []) >> asm_rewrite_tac [] >>
  Cases_on `rv32_exec h t` >> simp [] >> metis_tac []
QED

(* A run of xrun over code in R is a run of rv32_cstep. *)
Theorem xrun_crun:
  !k C t C' t'. xrun R base code k C t = SOME (C', t') /\ code_at t.mem base code /\ code_in R base (LENGTH code) ==>
    crun (C, t) (C', t') /\ !a. R a ==> t'.mem a = t.mem a
Proof
  Induct >> simp [xrun_def] >> rpt gen_tac >> Cases_on `fetch base code t.pc` >> simp [] >> strip_tac >>
  Cases_on `rv32_exec x t` >> gvs [] >> rename1 `rv32_exec i t = SOME t1` >>
  `!a. R a ==> t1.mem a = t.mem a` by (mp_tac exec_out >> simp []) >>
  `word_at t.mem t.pc (rv32_enc i)` by (mp_tac (Q.INST [`m` |-> `t.mem`, `pc` |-> `t.pc`] fetch_at) >> metis_tac []) >>
  `code_at t1.mem base code` by (mp_tac (Q.INST [`m` |-> `t.mem`, `m'` |-> `t1.mem`] code_at_agree) >> metis_tac []) >>
  first_x_assum (qspecl_then [`l3_upd C i`, `t1`, `C'`, `t'`] mp_tac) >> simp [] >> strip_tac >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(l3_upd C i, t1)` >> simp [rv32_cstep_def] >> metis_tac []
QED

Overload A2 = ``12w : word5``
Overload A3 = ``13w : word5``

(* The fuel's low word is in a2 and its high word at k + 12. sltiu S1, a2, n; when a2 >= n, on to the subtraction; else, when the high
   word is not 0, borrow 2^32 from it; else to the slow path at d. *)
Definition charge_code_def:
  charge_code n d =
    [OpImm SLTIU S1 A2 (n2w n); Branch BEQ S1 0w 12w; Load LW S2 A0 12w] ++ skip_jal BNE S2 0w d ++
    [OpImm ADDI S2 S2 (-1w); Store SW A0 S2 12w; OpImm ADDI A2 A2 (-n2w n)]
End



Theorem side_nov:
  side x (a : word32) /\ side x (a + d) ==> nov a d
Proof
  rw [] >> irule nov_side >> fs [side_def]
QED

Theorem side_pc4:
  side x (a : word32) /\ side x (a + 4w) ==> a <> 0x7FFFFFFCw
Proof
  rw [] >> irule pc_side >> fs [side_def]
QED

Theorem imm11[local]:
  n < 2048 ==> sw2sw (n2w n : word12) = n2w n : word32 /\ sw2sw (-n2w n : word12) = -n2w n : word32
Proof
  strip_tac >>
  `(n2w n : word12 = i2w (&n)) /\ ((n2w n : word32) = i2w (&n)) /\ (-n2w n : word12 = i2w (-&n)) /\ (-n2w n : word32 = i2w (-&n))`
    by (rw [integer_wordTheory.i2w_def] >> simp []) >>
  asm_rewrite_tac [] >> conj_tac >> irule integer_wordTheory.sw2sw_i2w >>
  simp [integer_wordTheory.INT_MAX_def, integer_wordTheory.INT_MIN_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def] >>
  intLib.ARITH_TAC
QED

(* The pc facts the evaluation needs, from the side hypothesis: each of the first m instructions is not at 0x7FFFFFFC. *)
fun pcs_tac m =
  map_every (fn j => sg `t.pc + n2w ^(numSyntax.term_of_int (4 * j)) <> 0x7FFFFFFCw` >-
                       (irule side_pc4 >> qexists_tac `t.pc` >> simp [] >>
                        rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> simp []))
            (List.tabulate (m, I)) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []);

(* side t.pc (t.pc + i) for the listed i, in the simplifier's form. *)
fun sides_tac is =
  qpat_x_assum `!i. i <= _ ==> side _ _` (fn th => map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC [QUOTE (Int.toString i)] th))) is >>
                                                   assume_tac th);



Theorem rd_wr4[local]:
  rd_mem (wr_mem m a 4 v) a 4 = v
Proof
  rewrite_tac [EVAL ``rd_mem m a 4``, EVAL ``wr_mem m a 4 v``] >>
  simp [combinTheory.APPLY_UPDATE_THM, GSYM wordsTheory.WORD_ADD_ASSOC] >> BBLAST_TAC
QED

Theorem lo_n[local]:
  n < 2048 ==> ((x : word32) <+ n2w n <=> w2n x < n)
Proof
  rw [wordsTheory.WORD_LO]
QED


val ev = [xrun_def, fetch_def, charge_code_def, skip_jal_def, jump_to_def, bop_eval_def, lop_ext_def, lop_bytes_def, sop_bytes_def,
          jal_tgt_def] @ run_rw;

Theorem charge_correct:
  0 < n /\ n < 2048 /\ (!i. i <= 32 ==> side t.pc (t.pc + n2w i)) /\ side t.pc (jal_tgt (t.pc + 16w) d) /\ (1 >< 0) t.pc = (0w : word2) /\
  (1 >< 0) (jal_tgt (t.pc + 16w) d) = (0w : word2) /\ A0 IN C /\ naturally_aligned (rx t A0 + 12w) 4 /\ nov (rx t A0) 12w /\
  (!j. j < 4 ==> ~R (rx t A0 + 12w + n2w j)) ==>
  ?k C' t'. xrun R t.pc (charge_code n d) k C t = SOME (C', t') /\
            (!r. r IN C /\ r <> S1 /\ r <> S2 /\ r <> A2 /\ r <> 0w ==> r IN C') /\
            (!r. r <> S1 /\ r <> S2 /\ r <> A2 ==> rx t' r = rx t r) /\
            if w2n (rx t A2) + 2 ** 32 * w2n (rd_mem t.mem (rx t A0 + 12w) 4) < n then
              t'.pc = jal_tgt (t.pc + 16w) d /\ rx t' A2 = rx t A2 /\ t'.mem = t.mem
            else
              t'.pc = t.pc + 32w /\
              w2n (rx t' A2) + 2 ** 32 * w2n (rd_mem t'.mem (rx t A0 + 12w) 4) =
                w2n (rx t A2) + 2 ** 32 * w2n (rd_mem t.mem (rx t A0 + 12w) 4) - n /\
              !a. (!j. j < 4 ==> a <> rx t A0 + 12w + n2w j) ==> t'.mem a = t.mem a
Proof
  strip_tac >> pcs_tac 8 >> imp_res_tac imm11 >> sides_tac [4, 12, 16, 20, 28, 32] >>
  `nov (t.pc + 4w) 24w /\ nov (t.pc + 12w) 8w /\ nov (t.pc + 16w) (sw2sw ((w2w d : 21 word) << 1))` by
     (rpt conj_tac >> irule side_nov >> qexists_tac `t.pc` >> fs [jal_tgt_def]) >>
  `(1 >< 0) (t.pc + 28w) = (0w : word2) /\ (1 >< 0) (t.pc + 20w) = (0w : word2)` by
     (qpat_x_assum `(1 >< 0) t.pc = _` mp_tac >> BBLAST_TAC) >>
  `(4096 - n) MOD 4096 = 4096 - n /\ (4294967296 - n) MOD 4294967296 = 4294967296 - n /\ n MOD 4096 = n /\
   n MOD 4294967296 = n` by simp [] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [rx_def, jal_tgt_def]) >> imp_res_tac lo_n >> fs [rx_def, jal_tgt_def] >>
  qabbrev_tac `lo = t.x A2` >> qabbrev_tac `hi = rd_mem t.mem (t.x A0 + 12w) 4` >>
  Cases_on `w2n lo < n`
  >- (Cases_on `hi = 0w`
      >- (qexists_tac `SUC (SUC (SUC (SUC (SUC 0))))` >> simp ev >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM])
      >> `~(w2n lo + 4294967296 * w2n hi < n)` by (mp_tac (Q.INST [`lo` |-> `lo`, `hi` |-> `hi`] fuel_lt) >> simp []) >>
      mp_tac (Q.INST [`lo` |-> `lo`, `hi` |-> `hi`] fuel_borrow) >> impl_tac >- simp [] >> simp [] >> strip_tac >>
      qexists_tac `SUC (SUC (SUC (SUC (SUC (SUC (SUC 0))))))` >> simp ev >> simp [rd_wr4] >>
      rw [] >> gvs [combinTheory.APPLY_UPDATE_THM] >> irule wr_mem_out >> rpt strip_tac >> first_x_assum drule >> simp [])
  >> `~(w2n lo + 4294967296 * w2n hi < n)` by simp [] >>
  mp_tac (Q.INST [`lo` |-> `lo`, `hi` |-> `hi`] fuel_plain) >> impl_tac >- simp [] >> simp [] >> strip_tac >>
  qexists_tac `SUC (SUC (SUC 0))` >> simp ev >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM]
QED

Theorem bounds_pair[local]:
  n <= msz /\ msz < 2 ** 32 ==>
  ((y = (0w : word32) /\ ~(n2w (msz - n) <+ (x : word32))) <=> w2n x + 2 ** 32 * w2n y + n <= msz)
Proof
  strip_tac >> Cases_on `y = 0w` >> fs [wordsTheory.WORD_LO]
  >- (Cases_on `x = 0w` >> fs []) >>
  `0 < w2n y` by (CCONTR_TAC >> fs [wordsTheory.w2n_eq_0]) >>
  `4294967296 <= 4294967296 * w2n y` by simp [] >> fs []
QED

Definition bounds_code_def:
  bounds_code hi lo n d1 d2 = skip_jal BEQ hi 0w d1 ++ [OpImm ADDI S1 A3 (-n2w n)] ++ skip_jal BGEU S1 lo d2
End

val evb = [xrun_def, fetch_def, bounds_code_def, skip_jal_def, jump_to_def, bop_eval_def, jal_tgt_def] @ run_rw;


Theorem addneg[local]:
  n <= msz /\ n < 2048 ==> n2w msz + n2w (4294967296 - n) = (n2w (msz - n) : word32)
Proof
  strip_tac >> rewrite_tac [wordsTheory.word_add_n2w] >>
  `msz + (4294967296 - n) = (msz - n) + 4294967296` by DECIDE_TAC >> pop_assum SUBST1_TAC >>
  once_rewrite_tac [GSYM wordsTheory.n2w_mod] >> simp_tac (srw_ss()) [arithmeticTheory.ADD_MODULUS_LEFT]
QED

val ls_nlo = GSYM wordsTheory.WORD_NOT_LOWER;

Theorem bounds_correct:
  0 < n /\ n <= msz /\ msz < 2 ** 32 /\ n < 2048 /\ lo <> S1 /\ rx t A3 = n2w msz /\
  (!i. i <= 20 ==> side t.pc (t.pc + n2w i)) /\ side t.pc (jal_tgt (t.pc + 4w) d1) /\ side t.pc (jal_tgt (t.pc + 16w) d2) /\
  (1 >< 0) t.pc = (0w : word2) /\ (1 >< 0) (jal_tgt (t.pc + 4w) d1) = (0w : word2) /\ (1 >< 0) (jal_tgt (t.pc + 16w) d2) = (0w : word2) ==>
  ?k C' t'. xrun R t.pc (bounds_code hi lo n d1 d2) k C t = SOME (C', t') /\
            (!r. r IN C /\ r <> S1 /\ r <> 0w ==> r IN C') /\ (!r. r <> S1 ==> rx t' r = rx t r) /\ t'.mem = t.mem /\
            t'.pc = if w2n (rx t lo) + 2 ** 32 * w2n (rx t hi) + n <= msz then t.pc + 20w
                    else if rx t hi = 0w then jal_tgt (t.pc + 16w) d2 else jal_tgt (t.pc + 4w) d1
Proof
  strip_tac >> pcs_tac 5 >> imp_res_tac imm11 >> sides_tac [4, 8, 12, 16, 20] >>
  `nov (t.pc + 4w) (sw2sw ((w2w d1 : 21 word) << 1)) /\ nov (t.pc + 16w) (sw2sw ((w2w d2 : 21 word) << 1)) /\ nov t.pc 8w /\ nov (t.pc + 12w) 8w` by
     (rpt conj_tac >> irule side_nov >> qexists_tac `t.pc` >> fs [jal_tgt_def, side_def]) >>
  `(1 >< 0) (t.pc + 8w) = (0w : word2) /\ (1 >< 0) (t.pc + 20w) = (0w : word2)` by
     (qpat_x_assum `(1 >< 0) t.pc = _` mp_tac >> BBLAST_TAC) >>
  `(4096 - n) MOD 4096 = 4096 - n /\ (4294967296 - n) MOD 4294967296 = 4294967296 - n /\ n MOD 4096 = n` by simp [] >>
  mp_tac (Q.INST [`x` |-> `rx t lo`, `y` |-> `rx t hi`] bounds_pair) >> impl_tac >- simp [] >> disch_then (SUBST1_TAC o GSYM) >>
  imp_res_tac addneg >>
  Cases_on `rx t hi = 0w` >> Cases_on `n2w (msz - n) <+ rx t lo` >> asm_rewrite_tac [] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [rx_def, jal_tgt_def]) >> fs [rx_def, jal_tgt_def]
  >- (qexists_tac `SUC (SUC (SUC (SUC 0)))` >> simp (ls_nlo :: evb) >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM, wordsTheory.WORD_NOT_LOWER_EQUAL])
  >- (qexists_tac `SUC (SUC (SUC 0))` >> simp (ls_nlo :: evb) >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM, wordsTheory.WORD_NOT_LOWER_EQUAL])
  >> qexists_tac `SUC (SUC 0)` >> simp (ls_nlo :: evb) >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM]
QED

Theorem or_zero[local]:
  ((a : word32) || b = 0w) <=> a = 0w /\ b = 0w
Proof
  BBLAST_TAC
QED

Definition zero_code_def:
  zero_code (h : word5, l : word5) d = [Op OR S1 l h] ++ skip_jal BNE S1 0w d
End

Definition goto_code_def:
  goto_code d = [Jal 0w d]
End

Definition branch_code_def:
  branch_code (h : word5, l : word5) d1 d2 = [Op OR S1 l h] ++ skip_jal BEQ S1 0w d1 ++ [Jal 0w d2]
End

val evz = [xrun_def, fetch_def, zero_code_def, goto_code_def, branch_code_def, skip_jal_def, jump_to_def, bop_eval_def, jal_tgt_def, or_zero] @ run_rw;

Theorem zero_correct:
  (!i. i <= 12 ==> side t.pc (t.pc + n2w i)) /\ side t.pc (jal_tgt (t.pc + 8w) d) /\
  (1 >< 0) t.pc = (0w : word2) /\ (1 >< 0) (jal_tgt (t.pc + 8w) d) = (0w : word2) ==>
  ?k C' t'. xrun R t.pc (zero_code c d) k C t = SOME (C', t') /\
            (!r. r IN C /\ r <> S1 /\ r <> 0w ==> r IN C') /\ (!r. r <> S1 ==> rx t' r = rx t r) /\ t'.mem = t.mem /\
            t'.pc = if rx t (FST c) = 0w /\ rx t (SND c) = 0w then jal_tgt (t.pc + 8w) d else t.pc + 12w
Proof
  PairCases_on `c` >> rewrite_tac [pairTheory.FST, pairTheory.SND] >> strip_tac >> pcs_tac 3 >> sides_tac [4, 8, 12] >>
  `nov (t.pc + 8w) (sw2sw ((w2w d : 21 word) << 1)) /\ nov (t.pc + 4w) 8w` by
     (rpt conj_tac >> irule side_nov >> qexists_tac `t.pc` >> fs [jal_tgt_def, side_def]) >>
  `(1 >< 0) (t.pc + 12w) = (0w : word2)` by (qpat_x_assum `(1 >< 0) t.pc = _` mp_tac >> BBLAST_TAC) >>
  Cases_on `rx t c0 = 0w /\ rx t c1 = 0w` >> asm_rewrite_tac [] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [rx_def, jal_tgt_def]) >> fs [rx_def, jal_tgt_def]
  >- (qexists_tac `SUC (SUC (SUC 0))` >> simp evz >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM])
  >> qexists_tac `SUC (SUC 0)` >> simp evz >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM]
QED

Theorem goto_correct:
  (!i. i <= 4 ==> side t.pc (t.pc + n2w i)) /\ side t.pc (jal_tgt t.pc d) /\ (1 >< 0) (jal_tgt t.pc d) = (0w : word2) ==>
  ?k C' t'. xrun R t.pc (goto_code d) k C t = SOME (C', t') /\
            (!r. r IN C /\ r <> 0w ==> r IN C') /\ (!r. rx t' r = rx t r) /\ t'.mem = t.mem /\ t'.pc = jal_tgt t.pc d
Proof
  strip_tac >> pcs_tac 1 >>
  `nov t.pc (sw2sw ((w2w d : 21 word) << 1))` by (irule side_nov >> qexists_tac `t.pc` >> fs [jal_tgt_def, side_def]) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [rx_def, jal_tgt_def]) >> fs [rx_def, jal_tgt_def] >>
  qexists_tac `SUC 0` >> simp evz >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM]
QED

Theorem branch_correct:
  (!i. i <= 16 ==> side t.pc (t.pc + n2w i)) /\ side t.pc (jal_tgt (t.pc + 8w) d1) /\ side t.pc (jal_tgt (t.pc + 12w) d2) /\
  (1 >< 0) t.pc = (0w : word2) /\ (1 >< 0) (jal_tgt (t.pc + 8w) d1) = (0w : word2) /\ (1 >< 0) (jal_tgt (t.pc + 12w) d2) = (0w : word2) ==>
  ?k C' t'. xrun R t.pc (branch_code c d1 d2) k C t = SOME (C', t') /\
            (!r. r IN C /\ r <> S1 /\ r <> 0w ==> r IN C') /\ (!r. r <> S1 ==> rx t' r = rx t r) /\ t'.mem = t.mem /\
            t'.pc = if rx t (FST c) = 0w /\ rx t (SND c) = 0w then jal_tgt (t.pc + 12w) d2 else jal_tgt (t.pc + 8w) d1
Proof
  PairCases_on `c` >> rewrite_tac [pairTheory.FST, pairTheory.SND] >> strip_tac >> pcs_tac 4 >> sides_tac [4, 8, 12, 16] >>
  `nov (t.pc + 8w) (sw2sw ((w2w d1 : 21 word) << 1)) /\ nov (t.pc + 12w) (sw2sw ((w2w d2 : 21 word) << 1)) /\ nov (t.pc + 4w) 8w` by
     (rpt conj_tac >> irule side_nov >> qexists_tac `t.pc` >> fs [jal_tgt_def, side_def]) >>
  `(1 >< 0) (t.pc + 12w) = (0w : word2)` by (qpat_x_assum `(1 >< 0) t.pc = _` mp_tac >> BBLAST_TAC) >>
  Cases_on `rx t c0 = 0w /\ rx t c1 = 0w` >> asm_rewrite_tac [] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [rx_def, jal_tgt_def]) >> fs [rx_def, jal_tgt_def]
  >- (qexists_tac `SUC (SUC (SUC 0))` >> simp evz >> rw [] >> gvs (combinTheory.APPLY_UPDATE_THM :: evz))
  >> qexists_tac `SUC (SUC (SUC 0))` >> simp evz >> rw [] >> gvs (combinTheory.APPLY_UPDATE_THM :: evz)
QED
