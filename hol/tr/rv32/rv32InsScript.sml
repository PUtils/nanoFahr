(* Backend RV32 (docs/design/translator-rv32.md): where the VM's state lives in an RV32 state, and the code of an instruction's
   operations.

   vrel: VM registers 0 to 7 are resident in the pairs vp j, registers 8 to 15 are in the register block, whose address is the word at
   k + 32 (blk), the instance's memory is at a1 (rv32_mem), a3 holds its size, and the fuel is the pair of a2 and the word at k + 12.
   The control block, the register block, the instance's memory and the code (R) do not overlap. a0 is canonical for L3.

   An operation's sources are read from their pairs, or loaded from their slots into the operand pairs t3, t4 and t5, t6 first; its
   result is built in its pair, or in t3, t4 and then stored to its slot (alu_ins). alu_ins_correct: from a state in vrel, the code
   runs as lseq and ends in vrel with the register set as nop_eval sets it. *)
Theory rv32Ins
Ancestors
  machine ntl rv32Spec rv32Ops rv32L3 rv32Data rv32Check
Libs
  wordsLib blastLib

val _ = List.app (fn n => (Parse.temp_clear_overloads_on n; Parse.temp_overload_on (n, prim_mk_const {Thy = "rv32Spec", Name = n})))
  ["XORI", "XOR", "Store", "Shift", "SW", "SUB", "SRLI", "SRL", "SRAI", "SRA", "SLTU", "SLTIU", "SLTI", "SLT", "SLLI", "SLL", "SH",
   "SB", "REMU", "REM", "ORI", "OR", "MULHU", "MULHSU", "MULH", "MUL", "Load", "LW", "LHU", "LH", "LBU", "LB", "Jal", "DIVU",
   "Branch", "BNE", "BLTU", "BLT", "BGEU", "BGE", "BEQ", "ANDI", "AND", "ADDI", "ADD"];

Overload T3 = ``28w : word5``
Overload T4 = ``29w : word5``
Overload T5 = ``30w : word5``
Overload T6 = ``31w : word5``


Definition in_rng_def:
  in_rng (a : word32) n x <=> w2n (x - a) < n
End

Definition dis_def:
  dis ((l1 : word5), (h1 : word5)) (l2, h2) <=> l1 <> l2 /\ l1 <> h2 /\ h1 <> l2 /\ h1 <> h2
End

Definition fixed_def:
  fixed (r : word5) <=> r = 2w \/ r = 3w \/ r = 4w \/ r = 10w \/ r = 11w \/ r = 12w \/ r = 13w \/ r = 28w \/ r = 29w \/ r = 30w \/ r = 31w
End

Definition vp_ok_def:
  vp_ok (vp : num -> word5 # word5) <=>
    !j. j < 8 ==> pr_ok (vp j) /\ ~fixed (FST (vp j)) /\ ~fixed (SND (vp j)) /\ !j'. j' < 8 /\ j' <> j ==> dis (vp j) (vp j')
End

(* What the run keeps: sp, gp, tp, k and the memory's base, and the words of the control block but the fuel's high word, at k + 12. *)
Definition kr_def:
  kr (r : word5) <=> r = 2w \/ r = 3w \/ r = 4w \/ r = 10w \/ r = 11w
End

Definition kc_def:
  kc (c : num) <=> c + 4 <= 56 /\ ~(8 < c /\ c < 16)
End

Definition vrel_def:
  vrel vp kp R (p : prog) (s : state) (C, t) <=>
    vp_ok vp /\ A0 IN C /\ blk_ok t /\ (!r. kr r ==> rx t r = FST kp r) /\ (!c. kc c ==> rd_mem t.mem (rx t A0 + n2w c) 4 = SND kp c) /\
    (!j. j < 8 ==> holds t (vp j) (s.regs j)) /\
    (!j. 8 <= j /\ j < 16 ==> rd_mem t.mem (blk t + n2w (8 * j)) 4 = (31 >< 0) (s.regs j) /\
                              rd_mem t.mem (blk t + n2w (8 * j + 4)) 4 = (63 >< 32) (s.regs j)) /\
    rv32_mem p.mem_size s.mem t /\ rx t A3 = n2w p.mem_size /\ p.mem_size < 2 ** 31 /\
    w2n (rx t A2) + 2 ** 32 * w2n (rd_mem t.mem (rx t A0 + 12w) 4) = s.fuel /\
    !x. (in_rng (rx t A0) 56 x ==> ~R x /\ ~in_rng (rx t A1) p.mem_size x /\ ~in_rng (blk t) 128 x) /\
        (in_rng (blk t) 128 x ==> ~R x /\ ~in_rng (rx t A1) p.mem_size x) /\
        (in_rng (rx t A1) p.mem_size x ==> ~R x)
End

Theorem rd_mem_frame[local]:
  !n a. (!k. k < n ==> m' (a + n2w k) = m (a + n2w k)) ==> rd_mem m' a n = rd_mem m a n
Proof
  Induct >> rpt strip_tac >> rewrite_tac [rd_mem_def] >>
  `m' a = m a` by (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
  `rd_mem m' (a + 1w) n = rd_mem m (a + 1w) n` suffices_by simp [] >>
  first_x_assum irule >> rpt strip_tac >> first_x_assum (qspec_then `SUC k` mp_tac) >>
  `a + n2w (SUC k) = a + 1w + n2w k` suffices_by simp [] >>
  simp [arithmeticTheory.ADD1, GSYM wordsTheory.word_add_n2w] >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

Theorem rd_wr4[local]:
  rd_mem (wr_mem m a 4 v) a 4 = v
Proof
  rewrite_tac [EVAL ``rd_mem m a 4``, EVAL ``wr_mem m a 4 v``] >>
  simp [combinTheory.APPLY_UPDATE_THM, GSYM wordsTheory.WORD_ADD_ASSOC] >> BBLAST_TAC
QED

Theorem in_rng_add[local]:
  k < n /\ n <= 2 ** 32 ==> in_rng a n (a + n2w k)
Proof
  rw [in_rng_def] >> `k < 4294967296` by simp [] >> simp []
QED

Definition alu_body_def:
  alu_body Add = SOME add_code /\ alu_body Sub = SOME sub_code /\ alu_body Mul = SOME mul_code /\
  alu_body And = SOME (logic_code AND) /\ alu_body Or = SOME (logic_code OR) /\ alu_body Xor = SOME (logic_code XOR) /\
  alu_body Shl = SOME shl_code /\ alu_body Shr = SOME shr_code /\ alu_body Sra = SOME sra_code /\
  alu_body Ltu = SOME (cmp_code SLTU) /\ alu_body Slt = SOME (cmp_code SLT) /\ alu_body Eq = SOME eq_code /\
  alu_body Mulhu = SOME mulhu_code /\ alu_body Cadd = NONE /\ alu_body Csub = NONE /\ alu_body Cmul = NONE
End

Theorem alu_body_correct[local]:
  alu_body f = SOME body /\
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (body d a b) t = SOME t' /\ holds t' d (alu_eval f x y) /\ kept t t' d
Proof
  Cases_on `f` >> rw [alu_body_def] >>
  metis_tac [add_correct, sub_correct, mul_correct, mulhu_correct, shl_correct, shr_correct, sra_correct, eq_correct,
             SIMP_RULE (srw_ss()) [logic_op_def] (Q.INST [`f` |-> `And`, `g` |-> `AND`] logic_correct),
             SIMP_RULE (srw_ss()) [logic_op_def] (Q.INST [`f` |-> `Or`, `g` |-> `OR`] logic_correct),
             SIMP_RULE (srw_ss()) [logic_op_def] (Q.INST [`f` |-> `Xor`, `g` |-> `XOR`] logic_correct),
             SIMP_RULE (srw_ss()) [] (Q.INST [`f` |-> `Ltu`, `g` |-> `SLTU`] cmp_correct),
             SIMP_RULE (srw_ss()) [] (Q.INST [`f` |-> `Slt`, `g` |-> `SLT`] cmp_correct)]
QED

Theorem alu_body_simple[local]:
  alu_body f = SOME body /\ pr_ok d ==> EVERY simple (body d a b) /\ EVERY (\i. wreg i = FST d \/ wreg i = SND d \/ scratch (wreg i)) (body d a b)
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> Cases_on `f` >> rw [alu_body_def] >>
  fs [add_code_def, sub_code_def, logic_code_def, mul_code_def, mulhu_code_def, cmp_code_def, eq_code_def, shl_code_def, shr_code_def,
        sra_code_def, mask5_code_def, mv_def, simple_def, wreg_def, scratch_def, pr_ok_def]
QED

(* A body for alu_ins: on any pairs that keep the aliasing rule it computes g, writing only d and the scratch registers. *)
Definition body_ok_def:
  body_ok body g <=>
    (!d a b t x y. pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
                   ?t'. rv32_seq (body d a b) t = SOME t' /\ holds t' d (g x y) /\ kept t t' d) /\
    (!d a b. pr_ok d ==> EVERY simple (body d a b) /\
                         EVERY (\i. wreg i = FST d \/ wreg i = SND d \/ scratch (wreg i)) (body d a b))
End

Theorem alu_body_ok:
  alu_body f = SOME body ==> body_ok body (alu_eval f)
Proof
  rw [body_ok_def] >> metis_tac [alu_body_correct, alu_body_simple]
QED

Theorem fcmp_body_ok:
  body_ok (fcmp_code f) (fcmp_eval f)
Proof
  rw [body_ok_def] >- metis_tac [fcmp_correct] >>
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> Cases_on `f` >>
  fs [fcmp_code_def, tlt_code_def, nz_code_def, nan_code_def, mv_def, simple_def, wreg_def, scratch_def, pr_ok_def]
QED

Definition same_vm_def:
  same_vm t t1 <=> t1.mem = t.mem /\ !r. ~scratch r /\ r <> T3 /\ r <> T4 /\ r <> T5 /\ r <> T6 ==> rx t1 r = rx t r
End

Theorem blk_same[local]:
  same_vm t t1 ==> blk t1 = blk t /\ (blk_ok t1 <=> blk_ok t)
Proof
  rw [same_vm_def, blk_def, blk_ok_def] >>
  `rx t1 A0 = rx t A0` by (first_x_assum irule >> simp [scratch_def]) >> simp []
QED

Theorem vrel_same:
  vrel vp kp R p s (C, t) /\ same_vm t t1 /\ A0 IN C1 ==> vrel vp kp R p s (C1, t1)
Proof
  strip_tac >> imp_res_tac blk_same >>
  `t1.mem = t.mem /\ !r. ~scratch r /\ r <> T3 /\ r <> T4 /\ r <> T5 /\ r <> T6 ==> rx t1 r = rx t r` by fs [same_vm_def] >>
  `rx t1 A0 = rx t A0 /\ rx t1 A1 = rx t A1 /\ rx t1 A2 = rx t A2 /\ rx t1 A3 = rx t A3 /\ !r. kr r ==> rx t1 r = rx t r` by
     (rpt conj_tac >> TRY (rpt strip_tac >> qpat_x_assum `kr _` (strip_assume_tac o REWRITE_RULE [kr_def])) >>
      qpat_x_assum `!r. ~scratch r /\ _ ==> _` irule >> simp [scratch_def]) >>
  fs [vrel_def, rv32_mem_def] >> rw [] >>
  qpat_x_assum `vp_ok vp` mp_tac >> rewrite_tac [vp_ok_def] >> disch_then (qspec_then `j` mp_tac) >>
  qpat_x_assum `!j. j < 8 ==> holds t _ _` (qspec_then `j` mp_tac) >>
  Cases_on `vp j` >> simp [holds_def, pr_ok_def, fixed_def] >> rpt strip_tac >>
  `rx t1 q = rx t q /\ rx t1 r = rx t r` by (conj_tac >> qpat_x_assum `!r. ~scratch r /\ _ ==> _` irule >> simp [scratch_def]) >>
  simp []
QED

Theorem a0_upd:
  !is C. A0 IN C /\ EVERY (\i. wreg i <> A0) is ==> A0 IN FOLDL l3_upd C is
Proof
  Induct >> rw [] >> first_x_assum irule >> rw [l3_upd_def]
QED

Definition opr_def:
  opr vp (q : word5 # word5) (j : num) = if j < 8 then vp j else q
End

Definition ld_def:
  ld vp q (j : num) = if j < 8 then [] else spill_ld_code q j
End

Definition opq_def:
  opq (r : word5) <=> r = 28w \/ r = 29w \/ r = 30w \/ r = 31w
End

Theorem ld_correct:
  vrel vp kp R p s (C, t) /\ j < 16 /\ pr_ok q /\ opq (FST q) /\ opq (SND q) ==>
  ?t1. lseq R C (ld vp q j) t = SOME t1 /\ holds t1 (opr vp q j) (s.regs j) /\ same_vm t t1 /\
       (!r. r <> FST q /\ r <> SND q /\ ~scratch r ==> rx t1 r = rx t r) /\ EVERY (\i. wreg i <> A0) (ld vp q j) /\
       (!r. r <> FST q /\ r <> SND q /\ r <> S1 ==> rx t1 r = rx t r)
Proof
  strip_tac >> `FST q <> A0 /\ SND q <> A0` by (fs [opq_def]) >>
  rewrite_tac [ld_def, opr_def] >> Cases_on `j < 8` >> asm_rewrite_tac [lseq_def]
  >- (fs [vrel_def, same_vm_def] >> simp []) >>
  qpat_x_assum `vrel _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [vrel_def]) >>
  qpat_x_assum `!j. 8 <= j /\ _ ==> _` (qspec_then `j` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  mp_tac (Q.INST [`d` |-> `q`] spill_ld_correct) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `t'` >> Cases_on `q` >> fs [holds_def, kept_def, same_vm_def, opq_def] >> rw [] >>
  simp [spill_ld_code_def, wreg_def]
QED

Theorem vrel_res:
  vrel vp kp R p s (C, t) /\ a < 8 /\ A0 IN C' /\ t'.mem = t.mem /\ holds t' (vp a) v /\
  (!r. r <> FST (vp a) /\ r <> SND (vp a) /\ ~scratch r /\ ~opq r ==> rx t' r = rx t r) ==>
  vrel vp kp R p (set_r s a v) (C', t')
Proof
  strip_tac >> `vp_ok vp` by fs [vrel_def] >>
  `~fixed (FST (vp a)) /\ ~fixed (SND (vp a)) /\ pr_ok (vp a)` by fs [vp_ok_def] >>
  `rx t' A0 = rx t A0 /\ rx t' A1 = rx t A1 /\ rx t' A2 = rx t A2 /\ rx t' A3 = rx t A3` by
     (rpt conj_tac >> qpat_x_assum `!r. _ ==> rx t' r = rx t r` irule >> rpt conj_tac >> CCONTR_TAC >> gvs [] >>
      gvs [fixed_def, opq_def, scratch_def]) >>
  `!r. kr r ==> rx t' r = rx t r` by
     (rpt strip_tac >> qpat_x_assum `kr _` (strip_assume_tac o REWRITE_RULE [kr_def]) >>
      qpat_x_assum `!r. _ ==> rx t' r = rx t r` irule >> rpt conj_tac >>
      TRY (CCONTR_TAC >> gvs [] >> gvs [fixed_def, opq_def, scratch_def] >> NO_TAC)) >>
  `blk t' = blk t /\ (blk_ok t' <=> blk_ok t)` by simp [blk_def, blk_ok_def] >>
  `!j. j < 8 /\ j <> a ==> holds t' (vp j) (s.regs j)` by
     (rpt strip_tac >>
      `pr_ok (vp j) /\ ~fixed (FST (vp j)) /\ ~fixed (SND (vp j)) /\ dis (vp j) (vp a) /\ holds t (vp j) (s.regs j)` by fs [vp_ok_def, vrel_def] >>
      Cases_on `vp j` >> Cases_on `vp a` >> fs [holds_def, dis_def] >>
      `rx t' q = rx t q /\ rx t' r = rx t r` by
        (conj_tac >> qpat_x_assum `!r. r <> _ /\ _ ==> rx t' r = rx t r` irule >> fs [opq_def, scratch_def, pr_ok_def, fixed_def]) >>
      simp []) >>
  fs [vrel_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, rv32_mem_def] >> rw [] >> fs []
QED

Theorem add_n2w_assoc[local]:
  (b : word32) + n2w x + n2w y = b + n2w (x + y)
Proof
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem wr2_out[local]:
  (!i. i < 8 ==> x <> b + n2w (8 * a + i)) ==>
  wr_mem (wr_mem m (b + n2w (8 * a)) 4 u) (b + n2w (8 * a + 4)) 4 w x = m x
Proof
  strip_tac >>
  `wr_mem (wr_mem m (b + n2w (8 * a)) 4 u) (b + n2w (8 * a + 4)) 4 w x = wr_mem m (b + n2w (8 * a)) 4 u x` by
     (irule wr_mem_out >> rpt strip_tac >> first_x_assum (qspec_then `4 + j` mp_tac) >> simp [add_n2w_assoc]) >>
  pop_assum SUBST1_TAC >> irule wr_mem_out >> rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> simp [add_n2w_assoc]
QED

Theorem slot_in[local]:
  i < 8 /\ a < 16 ==> in_rng b 128 (b + n2w (8 * a + i))
Proof
  strip_tac >> irule in_rng_add >> simp []
QED

Theorem slot_ne[local]:
  i < 8 /\ k < 8 /\ a < 16 /\ j < 16 /\ j <> a ==> (b : word32) + n2w (8 * j + k) <> b + n2w (8 * a + i)
Proof
  rw [] >> `8 * j + k < 4294967296 /\ 8 * a + i < 4294967296 /\ 8 * j + k <> 8 * a + i` by simp [] >> simp []
QED

Theorem cb_byte[local]:
  k < 4 /\ c + 4 <= 56 ==> in_rng a 56 (a + n2w c + n2w k)
Proof
  strip_tac >> rewrite_tac [add_n2w_assoc] >> irule in_rng_add >> simp []
QED

Theorem vrel_spill:
  vrel vp kp R p s (C, t) /\ 8 <= a /\ a < 16 /\ A0 IN C' /\
  t'.mem = wr_mem (wr_mem t.mem (blk t + n2w (8 * a)) 4 ((31 >< 0) v)) (blk t + n2w (8 * a + 4)) 4 ((63 >< 32) v) /\
  (!r. ~scratch r /\ ~opq r ==> rx t' r = rx t r) ==>
  vrel vp kp R p (set_r s a v) (C', t')
Proof
  strip_tac >> qpat_x_assum `vrel _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [vrel_def] th)) >>
  `rx t' A0 = rx t A0 /\ rx t' A1 = rx t A1 /\ rx t' A2 = rx t A2 /\ rx t' A3 = rx t A3` by
     (rpt conj_tac >> first_x_assum irule >> simp [opq_def, scratch_def]) >>
  `!x. ~in_rng (blk t) 128 x ==> t'.mem x = t.mem x` by
     (rpt strip_tac >> asm_rewrite_tac [] >> irule wr2_out >> rpt strip_tac >> gvs [] >> metis_tac [slot_in]) >>
  `!j i. j < 16 /\ j <> a /\ i < 8 ==> t'.mem (blk t + n2w (8 * j + i)) = t.mem (blk t + n2w (8 * j + i))` by
     (rpt strip_tac >> asm_rewrite_tac [] >> irule wr2_out >> rpt strip_tac >> metis_tac [slot_ne]) >>
  `rd_mem t'.mem (blk t + n2w (8 * a)) 4 = (31 >< 0) v /\ rd_mem t'.mem (blk t + n2w (8 * a + 4)) 4 = (63 >< 32) v` by
     (`rd_mem t'.mem (blk t + n2w (8 * a)) 4 = rd_mem (wr_mem t.mem (blk t + n2w (8 * a)) 4 ((31 >< 0) v)) (blk t + n2w (8 * a)) 4` by
         (qpat_assum `t'.mem = _` SUBST1_TAC >> irule rd_mem_frame >> rpt strip_tac >> irule wr_mem_out >> rpt strip_tac >>
          fs [add_n2w_assoc] >> `8 * a + k < 4294967296 /\ 8 * a + (j + 4) < 4294967296` by simp [] >> rfs [arithmeticTheory.LESS_MOD]) >>
      asm_rewrite_tac [rd_wr4]) >>
  qpat_x_assum `t'.mem = _` kall_tac >>
  `!c. c + 4 <= 56 ==> rd_mem t'.mem (rx t A0 + n2w c) 4 = rd_mem t.mem (rx t A0 + n2w c) 4` by
     (rpt strip_tac >> irule rd_mem_frame >> rpt strip_tac >> first_x_assum irule >>
      `in_rng (rx t A0) 56 (rx t A0 + n2w c + n2w k)` by (irule cb_byte >> simp []) >> metis_tac []) >>
  `blk t' = blk t` by (rewrite_tac [blk_def] >> qpat_assum `rx t' A0 = _` (fn th => rewrite_tac [th]) >> qpat_assum `!c. _` (qspec_then `32` mp_tac) >> simp_tac (srw_ss()) []) >>
  `rd_mem t'.mem (rx t A0 + 12w) 4 = rd_mem t.mem (rx t A0 + 12w) 4` by (qpat_assum `!c. _` (qspec_then `12` mp_tac) >> simp_tac (srw_ss()) []) >>
  `blk_ok t'` by fs [blk_ok_def] >>
  `!r. kr r ==> rx t' r = FST kp r` by
     (rpt strip_tac >> `rx t' r = rx t r` by (qpat_x_assum `!r. ~scratch r /\ ~opq r ==> _` irule >>
        qpat_x_assum `kr _` (strip_assume_tac o REWRITE_RULE [kr_def]) >> simp [scratch_def, opq_def]) >> simp []) >>
  `!c. kc c ==> rd_mem t'.mem (rx t' A0 + n2w c) 4 = SND kp c` by
     (rpt strip_tac >> `c + 4 <= 56` by fs [kc_def] >> metis_tac []) >>
  rewrite_tac [vrel_def] >> asm_rewrite_tac [] >> rpt conj_tac
  >- (rw [set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
      `pr_ok (vp j) /\ ~fixed (FST (vp j)) /\ ~fixed (SND (vp j))` by fs [vp_ok_def] >>
      qpat_x_assum `!j. j < 8 ==> holds _ _ _` (qspec_then `j` mp_tac) >> Cases_on `vp j` >> simp [holds_def] >> strip_tac >>
      `rx t' q = rx t q /\ rx t' r = rx t r` by
        (conj_tac >> qpat_x_assum `!r. _ ==> rx t' r = rx t r` irule >> fs [opq_def, scratch_def, pr_ok_def, fixed_def]) >>
      simp [])
  >- (rpt gen_tac >> strip_tac >> simp [set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >> Cases_on `j = a` >> simp [] >>
      qpat_x_assum `!j. 8 <= j /\ _ ==> _` (qspec_then `j` mp_tac) >> simp [] >> strip_tac >>
      `rd_mem t'.mem (blk t + n2w (8 * j)) 4 = rd_mem t.mem (blk t + n2w (8 * j)) 4 /\
       rd_mem t'.mem (blk t + n2w (8 * j + 4)) 4 = rd_mem t.mem (blk t + n2w (8 * j + 4)) 4` by
        (conj_tac >> irule rd_mem_frame >> rpt strip_tac >> rewrite_tac [add_n2w_assoc]
         >- (qpat_x_assum `!j i. _` (qspecl_then [`j`, `k`] mp_tac) >> simp [])
         >> qpat_x_assum `!j i. _` (qspecl_then [`j`, `4 + k`] mp_tac) >> simp []) >>
      fs [])
  >- (fs [rv32_mem_def, set_r_def] >> rpt strip_tac >>
      `in_rng (rx t A1) p.mem_size (n2w k + rx t A1)` by (simp [in_rng_def] >> `k < 4294967296` by simp [] >> simp []) >>
      `~in_rng (blk t) 128 (n2w k + rx t A1)` by metis_tac [] >>
      qpat_x_assum `!x. ~in_rng _ _ _ ==> _` (qspec_then `n2w k + rx t A1` mp_tac) >> simp [])
  >> simp [set_r_def]
QED

Definition st_def:
  st vp (j : num) = if j < 8 then [] else spill_st_code (28w : word5, 29w : word5) j
End

Definition alu_ins_def:
  alu_ins body vp a b c =
    ld vp (28w, 29w) b ++ ld vp (30w, 31w) c ++ body (opr vp (28w, 29w) a) (opr vp (28w, 29w) b) (opr vp (30w, 31w) c) ++ st vp a
End

Theorem opr_ok[local]:
  vp_ok vp /\ j < 16 /\ (q = (28w, 29w) \/ q = (30w, 31w)) ==>
  pr_ok (opr vp q j) /\ FST (opr vp q j) <> A0 /\ SND (opr vp q j) <> A0 /\ ~scratch (FST (opr vp q j)) /\ ~scratch (SND (opr vp q j))
Proof
  rw [opr_def] >> fs [vp_ok_def, pr_ok_def, scratch_def] >> res_tac >> Cases_on `vp j` >> fs [pr_ok_def, fixed_def]
QED

Theorem holds_keep[local]:
  holds t d x /\ (!r. r <> FST e /\ r <> SND e /\ ~scratch r ==> rx t' r = rx t r) /\ dis d e /\
  ~scratch (FST d) /\ ~scratch (SND d) ==> holds t' d x
Proof
  Cases_on `d` >> Cases_on `e` >> rw [holds_def, dis_def] >> metis_tac []
QED

Theorem opr_apart[local]:
  vp_ok vp /\ j < 16 /\ k < 16 /\ (q = (28w, 29w) \/ q = (30w, 31w)) /\ (q' = (28w, 29w) \/ q' = (30w, 31w)) ==>
  apart (opr vp q j) (opr vp q' k) /\ ((j < 8 \/ k < 8) /\ j <> k ==> dis (opr vp q j) (opr vp q' k))
Proof
  rw [opr_def] >> fs [vp_ok_def] >> TRY (simp [apart_def] >> NO_TAC) >> Cases_on `j = k` >> gvs []
  >- (Cases_on `vp j` >> simp [apart_def])
  >> res_tac >> Cases_on `vp j` >> Cases_on `vp k` >> fs [apart_def, dis_def, fixed_def] >> rw [] >> fs []
QED

Theorem opr_dis[local]:
  vp_ok vp /\ j < 16 ==> dis (opr vp (28w, 29w) j) (30w, 31w)
Proof
  rw [opr_def] >- (fs [vp_ok_def] >> res_tac >> Cases_on `vp j` >> fs [fixed_def, dis_def]) >> simp [dis_def]
QED

Theorem alu_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 /\ c < 16 /\ body_ok body g ==>
  ?t'. lseq R C (alu_ins body vp a b c) t = SOME t' /\
       vrel vp kp R p (set_r s a (g (s.regs b) (s.regs c))) (FOLDL l3_upd C (alu_ins body vp a b c), t')
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  rename1 `lseq R C (ld vp (28w,29w) b) t = SOME t1` >>
  qabbrev_tac `C1 = FOLDL l3_upd C (ld vp (28w,29w) b)` >>
  `A0 IN C1` by (qunabbrev_tac `C1` >> irule a0_upd >> simp []) >>
  `vrel vp kp R p s (C1, t1)` by (irule vrel_same >> metis_tac []) >>
  mp_tac (Q.INST [`j` |-> `c`, `q` |-> `(30w, 31w)`, `C` |-> `C1`, `t` |-> `t1`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  rename1 `lseq R C1 (ld vp (30w,31w) c) t1 = SOME t2` >>
  qabbrev_tac `C2 = FOLDL l3_upd C1 (ld vp (30w,31w) c)` >>
  `A0 IN C2` by (qunabbrev_tac `C2` >> irule a0_upd >> simp []) >>
  `vrel vp kp R p s (C2, t2)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C1`, `t1`] >> simp []) >>
  `holds t2 (opr vp (28w,29w) b) (s.regs b)` by
     (mp_tac (Q.INST [`d` |-> `opr vp (28w, 29w) b`, `e` |-> `(30w : word5, 31w : word5)`, `t` |-> `t1`, `t'` |-> `t2`, `x` |-> `s.regs b`] holds_keep) >>
      impl_tac >- (simp [opr_dis] >> mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(28w : word5, 29w : word5)`] opr_ok) >> simp []) >> simp []) >>
  qabbrev_tac `D = opr vp (28w, 29w) a` >> qabbrev_tac `B = opr vp (28w, 29w) b` >> qabbrev_tac `E = opr vp (30w, 31w) c` >>
  `pr_ok D /\ pr_ok B /\ pr_ok E /\ FST D <> A0 /\ SND D <> A0 /\ ~scratch (FST D) /\ ~scratch (SND D)` by
     (unabbrev_all_tac >> metis_tac [opr_ok]) >>
  `apart D B /\ apart D E /\ apart B E` by (unabbrev_all_tac >> metis_tac [opr_apart]) >>
  qpat_x_assum `body_ok _ _` (fn th => assume_tac th >> mp_tac (CONJUNCT1 (REWRITE_RULE [body_ok_def] th))) >>
  disch_then (qspecl_then [`D`, `B`, `E`, `t2`, `s.regs b`, `s.regs c`] mp_tac) >>
  impl_tac >- simp [] >> strip_tac >> rename1 `rv32_seq (body D B E) t2 = SOME t3` >>
  `EVERY simple (body D B E) /\ EVERY (\i. wreg i = FST D \/ wreg i = SND D \/ scratch (wreg i)) (body D B E)` by
     (qpat_x_assum `body_ok _ _` (mp_tac o CONJUNCT2 o REWRITE_RULE [body_ok_def]) >>
      disch_then (qspecl_then [`D`, `B`, `E`] mp_tac) >> simp []) >>
  `lseq R C2 (body D B E) t2 = SOME t3` by simp [lseq_simple] >>
  qabbrev_tac `C3 = FOLDL l3_upd C2 (body D B E)` >>
  `A0 IN C3` by (qunabbrev_tac `C3` >> irule a0_upd >> simp [] >> irule listTheory.EVERY_MONOTONIC >>
                 goal_assum (first_assum o mp_then Any mp_tac) >> rw [] >> fs [scratch_def]) >>
  `FOLDL l3_upd C (alu_ins body vp a b c) = FOLDL l3_upd C3 (st vp a)` by
     (unabbrev_all_tac >> simp [alu_ins_def, rich_listTheory.FOLDL_APPEND]) >>
  `!t4. lseq R C3 (st vp a) t3 = SOME t4 ==> lseq R C (alu_ins body vp a b c) t = SOME t4` by
     (rpt strip_tac >> qpat_x_assum `lseq R C2 _ _ = _` mp_tac >> qpat_x_assum `lseq R C1 _ _ = _` mp_tac >>
      qpat_x_assum `lseq R C _ _ = _` mp_tac >> unabbrev_all_tac >> simp [alu_ins_def, lseq_append] >>
      simp [rich_listTheory.FOLDL_APPEND]) >>
  asm_rewrite_tac [] >>
  `~(a < 8) ==> same_vm t2 t3` by (rpt strip_tac >> unabbrev_all_tac >> fs [kept_def, opr_def, same_vm_def] >>
                                   rw [] >> first_x_assum irule >> simp []) >>
  Cases_on `a < 8`
  >- (`st vp a = []` by simp [st_def] >> qexists_tac `t3` >> simp [lseq_def] >> irule vrel_res >>
      `holds t3 (vp a) (g (s.regs b) (s.regs c))` by (unabbrev_all_tac >> fs [opr_def]) >>
      asm_rewrite_tac [] >> qexistsl_tac [`C2`, `t2`] >> asm_rewrite_tac [] >>
      qpat_x_assum `kept t2 t3 _` mp_tac >> unabbrev_all_tac >> simp [opr_def] >> Cases_on `vp a` >> simp [kept_def]) >>
  `vrel vp kp R p s (C3, t3)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C2`, `t2`] >> simp []) >>
  `D = (28w, 29w)` by (unabbrev_all_tac >> simp [opr_def]) >>
  `st vp a = spill_st_code (28w, 29w) a` by simp [st_def] >>
  `blk_ok t3 /\ !x. in_rng (blk t3) 128 x ==> ~R x` by fs [vrel_def] >>
  mp_tac (Q.INST [`d` |-> `(28w : word5, 29w : word5)`, `j` |-> `a`, `t` |-> `t3`, `C` |-> `C3`] spill_st_correct) >>
  impl_tac >- (simp [pr_ok_def] >> gen_tac >> strip_tac >> conj_tac >> qpat_x_assum `!x. in_rng (blk t3) 128 x ==> ~R x` irule >>
               rewrite_tac [add_n2w_assoc] >> irule in_rng_add >> simp []) >>
  strip_tac >> qexists_tac `t'` >> conj_tac >- (qpat_x_assum `!t4. _` irule >> fs []) >>
  `A0 IN FOLDL l3_upd C3 (st vp a)` by (irule a0_upd >> simp [spill_st_code_def, wreg_def]) >>
  irule vrel_spill >> simp [] >> qexistsl_tac [`C3`, `t3`] >> asm_rewrite_tac [] >> qpat_x_assum `holds t3 D _` mp_tac >>
  asm_rewrite_tac [holds_def] >> rpt strip_tac >> fs [] >> qpat_x_assum `!r. r <> S1 ==> _` irule >> fs [scratch_def]
QED

Theorem wb_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ holds t' (opr vp (28w, 29w) a) v /\ kept t t' (opr vp (28w, 29w) a) /\ A0 IN C' ==>
  ?t''. lseq R C' (st vp a) t' = SOME t'' /\ vrel vp kp R p (set_r s a v) (FOLDL l3_upd C' (st vp a), t'')
Proof
  strip_tac >> `vp_ok vp` by fs [vrel_def] >> Cases_on `a < 8`
  >- (`st vp a = []` by simp [st_def] >> simp [lseq_def] >> irule vrel_res >> fs [opr_def] >>
      qexistsl_tac [`C`, `t`] >> asm_rewrite_tac [] >> qpat_x_assum `kept t t' _` mp_tac >> Cases_on `vp a` >> simp [kept_def]) >>
  `opr vp (28w, 29w) a = (28w, 29w)` by simp [opr_def] >> fs [] >>
  `vrel vp kp R p s (C', t')` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C`, `t`] >>
                               fs [kept_def, same_vm_def] >> rw [] >> first_x_assum irule >> simp []) >>
  `st vp a = spill_st_code (28w, 29w) a` by simp [st_def] >>
  `blk_ok t' /\ !x. in_rng (blk t') 128 x ==> ~R x` by fs [vrel_def] >>
  mp_tac (Q.INST [`d` |-> `(28w : word5, 29w : word5)`, `j` |-> `a`, `t` |-> `t'`, `C` |-> `C'`] spill_st_correct) >>
  impl_tac >- (simp [pr_ok_def] >> gen_tac >> strip_tac >> conj_tac >> qpat_x_assum `!x. in_rng (blk t') 128 x ==> ~R x` irule >>
               rewrite_tac [add_n2w_assoc] >> irule in_rng_add >> simp []) >>
  strip_tac >> qexists_tac `t''` >> asm_rewrite_tac [] >>
  `A0 IN FOLDL l3_upd C' (spill_st_code (28w, 29w) a)` by (irule a0_upd >> simp [spill_st_code_def, wreg_def]) >>
  irule vrel_spill >> simp [] >> qexistsl_tac [`C'`, `t'`] >> asm_rewrite_tac [] >> qpat_x_assum `holds t' _ _` mp_tac >>
  asm_rewrite_tac [holds_def] >> rpt strip_tac >> fs [] >> qpat_x_assum `!r. r <> S1 ==> _` irule >> fs [scratch_def]
QED

Definition un_ins_def:
  un_ins body vp a b = ld vp (28w, 29w) b ++ body (opr vp (28w, 29w) a) (opr vp (28w, 29w) b) ++ st vp a
End

Definition li_ins_def:
  li_ins vp a imm = li_code (opr vp (28w, 29w) a) imm ++ st vp a
End

Theorem un_ins_correct:
  (!t d b x. pr_ok d /\ pr_ok b /\ apart d b /\ holds t b x ==> ?t'. rv32_seq (body d b) t = SOME t' /\ holds t' d (g x) /\ kept t t' d) /\
  (!d b. pr_ok d ==> EVERY simple (body d b) /\ EVERY (\i. wreg i = FST d \/ wreg i = SND d \/ scratch (wreg i)) (body d b)) /\
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t'. lseq R C (un_ins body vp a b) t = SOME t' /\ vrel vp kp R p (set_r s a (g (s.regs b))) (FOLDL l3_upd C (un_ins body vp a b), t')
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  rename1 `lseq R C (ld vp (28w,29w) b) t = SOME t1` >>
  qabbrev_tac `C1 = FOLDL l3_upd C (ld vp (28w,29w) b)` >>
  `A0 IN C1` by (qunabbrev_tac `C1` >> irule a0_upd >> simp []) >>
  `vrel vp kp R p s (C1, t1)` by (irule vrel_same >> metis_tac []) >>
  qabbrev_tac `D = opr vp (28w, 29w) a` >> qabbrev_tac `B = opr vp (28w, 29w) b` >>
  `pr_ok D /\ pr_ok B /\ FST D <> A0 /\ SND D <> A0` by (unabbrev_all_tac >> metis_tac [opr_ok]) >>
  `apart D B` by (unabbrev_all_tac >> metis_tac [opr_apart]) >>
  qpat_x_assum `!t d b x. _` (qspecl_then [`t1`, `D`, `B`, `s.regs b`] mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  rename1 `rv32_seq (body D B) t1 = SOME t2` >>
  qpat_x_assum `!d b. _` (qspecl_then [`D`, `B`] mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  `lseq R C1 (body D B) t1 = SOME t2` by simp [lseq_simple] >>
  qabbrev_tac `C2 = FOLDL l3_upd C1 (body D B)` >>
  `A0 IN C2` by (qunabbrev_tac `C2` >> irule a0_upd >> simp [] >> irule listTheory.EVERY_MONOTONIC >>
                 goal_assum (first_assum o mp_then Any mp_tac) >> rw [] >> fs [scratch_def]) >>
  mp_tac (Q.INST [`C` |-> `C1`, `t` |-> `t1`, `t'` |-> `t2`, `C'` |-> `C2`, `v` |-> `g (s.regs b)`] wb_correct) >>
  impl_tac >- (unabbrev_all_tac >> simp []) >> strip_tac >> qexists_tac `t''` >>
  `FOLDL l3_upd C (un_ins body vp a b) = FOLDL l3_upd C2 (st vp a)` by
     (unabbrev_all_tac >> simp [un_ins_def, rich_listTheory.FOLDL_APPEND]) >>
  asm_rewrite_tac [] >>
  qpat_x_assum `lseq R C1 _ _ = _` mp_tac >> qpat_x_assum `lseq R C _ _ = _` mp_tac >> qpat_x_assum `lseq R C2 _ _ = _` mp_tac >>
  unabbrev_all_tac >> simp [un_ins_def, lseq_append, rich_listTheory.FOLDL_APPEND]
QED

Theorem mov_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t'. lseq R C (un_ins mov_code vp a b) t = SOME t' /\ vrel vp kp R p (set_r s a (s.regs b)) (FOLDL l3_upd C (un_ins mov_code vp a b), t')
Proof
  strip_tac >> mp_tac (Q.INST [`body` |-> `mov_code`, `g` |-> `\x. x`] un_ins_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> BETA_TAC >> conj_tac
      >- (rpt strip_tac >> drule_all mov_correct >> simp [])
      >> rpt gen_tac >> PairCases_on `d` >> PairCases_on `b'` >> simp [mov_code_def, mv_def, simple_def, wreg_def, pr_ok_def])
  >> simp []
QED

Theorem ext_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t'. lseq R C (un_ins (ext_code f) vp a b) t = SOME t' /\
       vrel vp kp R p (set_r s a (ext_eval f (s.regs b))) (FOLDL l3_upd C (un_ins (ext_code f) vp a b), t')
Proof
  strip_tac >> mp_tac (Q.INST [`body` |-> `ext_code f`, `g` |-> `ext_eval f`] un_ins_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> conj_tac
      >- (rpt strip_tac >> drule_all ext_correct >> simp [])
      >> rpt gen_tac >> PairCases_on `d` >> PairCases_on `b'` >> Cases_on `f` >> simp [ext_code_def, mv_def, simple_def, wreg_def, pr_ok_def])
  >> simp []
QED

(* sel: the condition's mask into s4, then the two values into the two pairs, then the choice. The loads keep s4. *)
Definition sel_ins_def:
  sel_ins vp a b c e =
    ld vp (28w, 29w) b ++ mask_code (opr vp (28w, 29w) b) ++ ld vp (28w, 29w) c ++ ld vp (30w, 31w) e ++
    sel_code (opr vp (28w, 29w) a) (opr vp (28w, 29w) c) (opr vp (30w, 31w) e) ++ st vp a
End

Theorem mask_simple[local]:
  pr_ok b ==> EVERY simple (mask_code b) /\ EVERY (\i. wreg i = S4) (mask_code b)
Proof
  PairCases_on `b` >> rw [mask_code_def, simple_def, wreg_def] >> fs [pr_ok_def]
QED

Theorem sel_simple[local]:
  pr_ok d ==> EVERY simple (sel_code d c e) /\ EVERY (\i. wreg i = FST d \/ wreg i = SND d \/ scratch (wreg i)) (sel_code d c e)
Proof
  PairCases_on `c` >> PairCases_on `d` >> PairCases_on `e` >> rw [sel_code_def, simple_def, wreg_def, scratch_def] >> fs [pr_ok_def]
QED

Theorem sel_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 /\ c < 16 /\ e < 16 ==>
  ?t'. lseq R C (sel_ins vp a b c e) t = SOME t' /\
       vrel vp kp R p (set_r s a (if s.regs b <> 0w then s.regs c else s.regs e)) (FOLDL l3_upd C (sel_ins vp a b c e), t')
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  (* the condition *)
  mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  rename1 `lseq R C (ld vp (28w,29w) b) t = SOME t1` >>
  qabbrev_tac `C1 = FOLDL l3_upd C (ld vp (28w,29w) b)` >>
  `A0 IN C1` by (qunabbrev_tac `C1` >> irule a0_upd >> simp []) >>
  `vrel vp kp R p s (C1, t1)` by (irule vrel_same >> metis_tac []) >>
  qabbrev_tac `B = opr vp (28w, 29w) b` >>
  `pr_ok B` by (unabbrev_all_tac >> metis_tac [opr_ok]) >>
  (* the mask *)
  qspecl_then [`B`, `t1`, `s.regs b`] mp_tac (Q.GENL [`b`, `t`, `x`] mask_correct) >> impl_tac >- simp [] >> strip_tac >>
  rename1 `rv32_seq (mask_code B) t1 = SOME t2` >>
  `EVERY simple (mask_code B) /\ EVERY (\i. wreg i = S4) (mask_code B)` by metis_tac [mask_simple] >>
  `lseq R C1 (mask_code B) t1 = SOME t2` by simp [lseq_simple] >>
  qabbrev_tac `C2 = FOLDL l3_upd C1 (mask_code B)` >>
  `A0 IN C2` by (qunabbrev_tac `C2` >> irule a0_upd >> simp [] >> irule listTheory.EVERY_MONOTONIC >>
                 goal_assum (first_assum o mp_then Any mp_tac) >> rw [] >> fs []) >>
  `vrel vp kp R p s (C2, t2)` by
     (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C1`, `t1`] >> asm_rewrite_tac [same_vm_def] >> rpt strip_tac >>
      qpat_x_assum `!r. r <> S4 ==> rx t2 r = _` irule >> CCONTR_TAC >> fs [scratch_def]) >>
  (* the two values *)
  mp_tac (Q.INST [`j` |-> `c`, `q` |-> `(28w, 29w)`, `C` |-> `C2`, `t` |-> `t2`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >>
  strip_tac >> rename1 `lseq R C2 (ld vp (28w,29w) c) t2 = SOME t3` >>
  qabbrev_tac `C3 = FOLDL l3_upd C2 (ld vp (28w,29w) c)` >>
  `A0 IN C3` by (qunabbrev_tac `C3` >> irule a0_upd >> simp []) >>
  `vrel vp kp R p s (C3, t3)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C2`, `t2`] >> simp []) >>
  mp_tac (Q.INST [`j` |-> `e`, `q` |-> `(30w, 31w)`, `C` |-> `C3`, `t` |-> `t3`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >>
  strip_tac >> rename1 `lseq R C3 (ld vp (30w,31w) e) t3 = SOME t4` >>
  qabbrev_tac `C4 = FOLDL l3_upd C3 (ld vp (30w,31w) e)` >>
  `A0 IN C4` by (qunabbrev_tac `C4` >> irule a0_upd >> simp []) >>
  `vrel vp kp R p s (C4, t4)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C3`, `t3`] >> simp []) >>
  `rx t4 S4 = rx t2 S4` by
     (`rx t4 S4 = rx t3 S4` by (qpat_x_assum `!r. _ /\ _ /\ r <> S1 ==> rx t4 r = rx t3 r` irule >> simp []) >>
      `rx t3 S4 = rx t2 S4` by (qpat_x_assum `!r. _ /\ _ /\ r <> S1 ==> rx t3 r = rx t2 r` irule >> simp []) >>
      simp []) >>
  `holds t4 (opr vp (28w,29w) c) (s.regs c)` by
     (mp_tac (Q.INST [`d` |-> `opr vp (28w, 29w) c`, `e` |-> `(30w : word5, 31w : word5)`, `t` |-> `t3`, `t'` |-> `t4`, `x` |-> `s.regs c`] holds_keep) >>
      impl_tac >- (simp [opr_dis] >> mp_tac (Q.INST [`j` |-> `c`, `q` |-> `(28w : word5, 29w : word5)`] opr_ok) >> simp []) >> simp []) >>
  (* the choice *)
  qabbrev_tac `D = opr vp (28w, 29w) a` >> qabbrev_tac `Cv = opr vp (28w, 29w) c` >> qabbrev_tac `E = opr vp (30w, 31w) e` >>
  `pr_ok D /\ pr_ok Cv /\ pr_ok E /\ FST D <> A0 /\ SND D <> A0` by (unabbrev_all_tac >> metis_tac [opr_ok]) >>
  `apart D Cv /\ apart D E` by (unabbrev_all_tac >> metis_tac [opr_apart]) >>
  qspecl_then [`D`, `Cv`, `E`, `t4`, `s.regs c`, `s.regs e`] mp_tac (Q.GENL [`d`, `c`, `e`, `t`, `y`, `z`] sel_correct) >>
  impl_tac >- (asm_rewrite_tac [] >> rw []) >> strip_tac >> rename1 `rv32_seq (sel_code D Cv E) t4 = SOME t5` >>
  `EVERY simple (sel_code D Cv E) /\ EVERY (\i. wreg i = FST D \/ wreg i = SND D \/ scratch (wreg i)) (sel_code D Cv E)` by
     metis_tac [sel_simple] >>
  `lseq R C4 (sel_code D Cv E) t4 = SOME t5` by simp [lseq_simple] >>
  qabbrev_tac `C5 = FOLDL l3_upd C4 (sel_code D Cv E)` >>
  `A0 IN C5` by (qunabbrev_tac `C5` >> irule a0_upd >> simp [] >> irule listTheory.EVERY_MONOTONIC >>
                 goal_assum (first_assum o mp_then Any mp_tac) >> rw [] >> fs [scratch_def]) >>
  `(if rx t4 S4 = 0w then s.regs e else s.regs c) = (if s.regs b <> 0w then s.regs c else s.regs e)` by (rw [] >> fs []) >>
  qspecl_then [`C4`, `t4`, `t5`, `C5`, `if s.regs b <> 0w then s.regs c else s.regs e`] mp_tac
    (Q.GENL [`C`, `t`, `t'`, `C'`, `v`] wb_correct) >>
  impl_tac >- (unabbrev_all_tac >> fs []) >> strip_tac >> qexists_tac `t''` >>
  `FOLDL l3_upd C (sel_ins vp a b c e) = FOLDL l3_upd C5 (st vp a)` by
     (unabbrev_all_tac >> simp [sel_ins_def, rich_listTheory.FOLDL_APPEND]) >>
  asm_rewrite_tac [] >>
  qpat_x_assum `lseq R C4 _ _ = _` mp_tac >> qpat_x_assum `lseq R C3 _ _ = _` mp_tac >> qpat_x_assum `lseq R C2 _ _ = _` mp_tac >>
  qpat_x_assum `lseq R C1 _ _ = _` mp_tac >> qpat_x_assum `lseq R C _ _ = _` mp_tac >> qpat_x_assum `lseq R C5 _ _ = _` mp_tac >>
  unabbrev_all_tac >> simp [sel_ins_def, lseq_append, rich_listTheory.FOLDL_APPEND]
QED

Theorem li_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 ==>
  ?t'. lseq R C (li_ins vp a (iv : word32)) t = SOME t' /\ vrel vp kp R p (set_r s a (sw2sw iv)) (FOLDL l3_upd C (li_ins vp a iv), t')
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  qabbrev_tac `D = opr vp (28w, 29w) a` >>
  `pr_ok D /\ FST D <> A0 /\ SND D <> A0` by (unabbrev_all_tac >> metis_tac [opr_ok]) >>
  mp_tac (INST [mk_var ("imm", ``:word32``) |-> ``iv : word32``] (Q.INST [`d` |-> `D`] li_correct)) >> impl_tac >- simp [] >> strip_tac >>
  `EVERY simple (li_code D iv) /\ EVERY (\i. wreg i <> A0) (li_code D iv)` by
     (PairCases_on `D` >> fs [li_code_def, simple_def, wreg_def, pr_ok_def]) >>
  `lseq R C (li_code D iv) t = SOME t'` by simp [lseq_simple] >>
  `A0 IN FOLDL l3_upd C (li_code D iv)` by (irule a0_upd >> simp []) >>
  mp_tac (Q.INST [`t'` |-> `t'`, `C'` |-> `FOLDL l3_upd C (li_code D iv)`, `v` |-> `sw2sw (iv : word32)`] wb_correct) >>
  impl_tac >- (unabbrev_all_tac >> simp []) >> strip_tac >> qexists_tac `t''` >>
  unabbrev_all_tac >> simp [li_ins_def, lseq_append, rich_listTheory.FOLDL_APPEND]
QED

Theorem add_4n[local]:
  (a : word32) + n2w (4 * m) + n2w k = a + n2w (4 * m + k)
Proof
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem code_at_append:
  !xs a. code_at m a (xs ++ ys) <=> code_at m a xs /\ code_at m (a + n2w (4 * LENGTH xs)) ys
Proof
  Induct >> simp [code_at_def] >> rpt gen_tac >>
  `a + n2w (4 * LENGTH xs) + 4w = a + n2w (4 * SUC (LENGTH xs))` by
    (simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >> metis_tac [wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM]) >>
  asm_rewrite_tac [CONJ_ASSOC]
QED

Theorem code_in_append:
  code_in R a (m + n) ==> code_in R a m /\ code_in R (a + n2w (4 * m)) n
Proof
  rw [code_in_def, add_4n]
QED

(* ---- Checked loads and stores ---- *)

(* zone a n: the code from a over n bytes is word-aligned at a, on one side of 2^31 with a, and never at 0x7FFFFFFC, where L3's pc
   would leave 32 bits. *)
Definition zone_def:
  zone (a : word32) n <=> (1 >< 0) a = (0w : word2) /\ !i. i <= n ==> side a (a + n2w i) /\ a + n2w i <> 0x7FFFFFFCw
End

Theorem al_4n[local]:
  (1 >< 0) (a : word32) = (0w : word2) ==> (1 >< 0) (a + n2w (4 * q)) = (0w : word2)
Proof
  strip_tac >> `n2w (4 * q) = 4w * (n2w q : word32)` by simp [wordsTheory.word_mul_n2w] >> pop_assum SUBST1_TAC >>
  pop_assum mp_tac >> BBLAST_TAC
QED

Theorem zone_sub:
  zone a n /\ 4 * q + m <= n ==> zone (a + n2w (4 * q)) m
Proof
  rw [zone_def, add_4n, al_4n] >>
  first_assum (qspec_then `4 * q + i` mp_tac) >> first_x_assum (qspec_then `4 * q` mp_tac) >> simp [side_def]
QED

Theorem zone_pc_ok:
  zone a (4 * n) ==> pc_ok a n
Proof
  rw [zone_def, pc_ok_def] >> first_x_assum (qspec_then `4 * j` mp_tac) >> simp []
QED

Theorem zone_side:
  zone a n /\ side a c /\ i <= n ==> side (a + n2w i) c
Proof
  rw [zone_def] >> first_x_assum (qspec_then `i` mp_tac) >> fs [side_def]
QED

(* An access's address, in t5, t6: the base, from its pair or its slot, plus the offset. *)
Definition acc_pre_def:
  acc_pre vp b ofs = ld vp (30w : word5, 31w : word5) b ++ ea_code (30w, 31w) (opr vp (30w, 31w) b) ofs
End

Theorem ea_simple[local]:
  FST d <> 0w /\ SND d <> 0w /\ FST d <> A0 /\ SND d <> A0 ==>
  EVERY simple (ea_code d b ofs) /\ EVERY (\i. wreg i <> A0) (ea_code d b ofs) /\ EVERY flows (ea_code d b ofs)
Proof
  PairCases_on `d` >> PairCases_on `b` >> simp [ea_code_def, li_code_def, add_code_def, mv_def, simple_def, wreg_def, flows_def, plain_def]
QED

Theorem ld_flows[local]:
  EVERY flows (ld vp q j)
Proof
  rw [ld_def, ub_flows]
QED

Theorem apart_hi[local]:
  vp_ok vp /\ b < 16 ==> apart (30w, 31w) (opr vp (30w, 31w) b)
Proof
  rw [opr_def, apart_def] >> `~fixed (FST (vp b)) /\ ~fixed (SND (vp b))` by fs [vp_ok_def] >>
  Cases_on `vp b` >> fs [fixed_def, apart_def]
QED

Theorem acc_pre_correct:
  vrel vp kp R p s (C, t) /\ b < 16 ==>
  ?t1. lseq R C (acc_pre vp b ofs) t = SOME t1 /\ holds t1 (30w, 31w) (s.regs b + sw2sw ofs) /\ t1.mem = t.mem /\
       vrel vp kp R p s (FOLDL l3_upd C (acc_pre vp b ofs), t1) /\ EVERY flows (acc_pre vp b ofs) /\
       !r. r <> 30w /\ r <> 31w /\ ~scratch r ==> rx t1 r = rx t r
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(30w, 31w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  `pr_ok (opr vp (30w, 31w) b)` by metis_tac [opr_ok] >>
  `apart (30w, 31w) (opr vp (30w, 31w) b)` by metis_tac [apart_hi] >>
  mp_tac (INST [mk_var ("d", ``:word5 # word5``) |-> ``(30w : word5, 31w : word5)``, mk_var ("b", ``:word5 # word5``) |-> ``opr vp (30w : word5, 31w : word5) b``,
                mk_var ("t", ``:rv32``) |-> ``t1 : rv32``, mk_var ("x", ``:word64``) |-> ``(s : state).regs b``, mk_var ("imm", ``:word32``) |-> ``ofs : word32``] ea_correct) >>
  impl_tac >- simp [pr_ok_def] >> strip_tac >>
  `EVERY simple (ea_code (30w, 31w) (opr vp (30w, 31w) b) ofs) /\ EVERY (\i. wreg i <> A0) (ea_code (30w, 31w) (opr vp (30w, 31w) b) ofs) /\
   EVERY flows (ea_code (30w, 31w) (opr vp (30w, 31w) b) ofs)` by (irule ea_simple >> simp []) >>
  `same_vm t t'` by fs [same_vm_def, kept_def] >>
  `A0 IN FOLDL l3_upd C (acc_pre vp b ofs)` by (irule a0_upd >> simp [acc_pre_def]) >>
  qexists_tac `t'` >> rpt conj_tac
  >- simp [acc_pre_def, lseq_append, lseq_simple]
  >- simp []
  >- fs [same_vm_def]
  >- (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C`, `t`] >> simp [])
  >- simp [acc_pre_def, ld_flows]
  >> rpt strip_tac >> fs [kept_def]
QED

Theorem zone_mono:
  zone a n /\ m <= n ==> zone a m
Proof
  rw [zone_def]
QED

Theorem opr_a1[local]:
  vp_ok vp /\ j < 16 ==> FST (opr vp (28w, 29w) j) <> A1 /\ SND (opr vp (28w, 29w) j) <> A1
Proof
  rw [opr_def] >> `~fixed (FST (vp j)) /\ ~fixed (SND (vp j))` by fs [vp_ok_def] >> fs [fixed_def] >> metis_tac []
QED

Theorem ub_a0[local]:
  FST d <> A0 /\ SND d <> A0 ==>
  EVERY (\i. wreg i <> A0) (load_ub_code wd d bl off) /\ EVERY (\i. wreg i <> A0) (store_ub_code wd d bl off)
Proof
  PairCases_on `d` >> Cases_on `wd` >>
  simp [load_ub_code_def, store_ub_code_def, load_code_def, store_code_def, addr_code_def, li32_code_def, ld2_code_def, ld4_code_def,
        ldb_def, st2_code_def, st4_code_def, stb_def, mv_def, wreg_def]
QED

Theorem st_a0[local]:
  EVERY (\i. wreg i <> A0) (st vp a) /\ EVERY flows (st vp a)
Proof
  rw [st_def, spill_st_code_def, wreg_def, flows_def, plain_def]
QED

(* NCheck then NLoad: the address, the bounds check, whose two exits go to hc, the load a byte at a time, the result's write-back. *)
Definition load_ins_def:
  load_ins vp wd a b imm d1 d2 =
    acc_pre vp b imm ++ bounds_code 31w 30w (width_bytes wd) d1 d2 ++ load_ub_code wd (opr vp (28w, 29w) a) 30w 0w ++ st vp a
End

Theorem wb_pos[local]:
  0 < width_bytes wd /\ width_bytes wd <= 8
Proof
  Cases_on `wd` >> simp [width_bytes_def]
QED

Theorem vrel_mem:
  vrel vp kp R p s (C, t) /\ A0 IN C' /\ rv32_mem p.mem_size m t' /\
  (!x. ~in_rng (rx t A1) p.mem_size x ==> t'.mem x = t.mem x) /\ (!r. ~scratch r ==> rx t' r = rx t r) ==>
  vrel vp kp R p (s with mem := m) (C', t')
Proof
  strip_tac >> qpat_x_assum `vrel _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [vrel_def] th)) >>
  `rx t' A0 = rx t A0 /\ rx t' A1 = rx t A1 /\ rx t' A2 = rx t A2 /\ rx t' A3 = rx t A3` by
     (rpt conj_tac >> qpat_x_assum `!r. ~scratch r ==> _` irule >> simp [scratch_def]) >>
  `!c. c + 4 <= 56 ==> rd_mem t'.mem (rx t A0 + n2w c) 4 = rd_mem t.mem (rx t A0 + n2w c) 4` by
     (rpt strip_tac >> irule rd_mem_frame >> rpt strip_tac >> qpat_x_assum `!x. ~in_rng _ _ x ==> _` irule >>
      `in_rng (rx t A0) 56 (rx t A0 + n2w c + n2w k)` by (irule cb_byte >> simp []) >> metis_tac []) >>
  `blk t' = blk t` by (rewrite_tac [blk_def] >> qpat_assum `rx t' A0 = _` (fn th => rewrite_tac [th]) >> qpat_assum `!c. _` (qspec_then `32` mp_tac) >> simp_tac (srw_ss()) []) >>
  `rd_mem t'.mem (rx t A0 + 12w) 4 = rd_mem t.mem (rx t A0 + 12w) 4` by (qpat_assum `!c. _` (qspec_then `12` mp_tac) >> simp_tac (srw_ss()) []) >>
  `blk_ok t'` by fs [blk_ok_def] >>
  `!j i. j < 16 /\ i < 8 ==> t'.mem (blk t + n2w (8 * j + i)) = t.mem (blk t + n2w (8 * j + i))` by
     (rpt strip_tac >> qpat_x_assum `!x. ~in_rng _ _ x ==> _` irule >> `in_rng (blk t) 128 (blk t + n2w (8 * j + i))` by (irule slot_in >> simp []) >> metis_tac []) >>
  `!r. kr r ==> rx t' r = FST kp r` by
     (rpt strip_tac >> `rx t' r = rx t r` by (qpat_x_assum `!r. ~scratch r ==> _` irule >>
        qpat_x_assum `kr _` (strip_assume_tac o REWRITE_RULE [kr_def]) >> simp [scratch_def]) >> simp []) >>
  `!c. kc c ==> rd_mem t'.mem (rx t' A0 + n2w c) 4 = SND kp c` by
     (rpt strip_tac >> `c + 4 <= 56` by fs [kc_def] >> metis_tac []) >>
  rewrite_tac [vrel_def] >> asm_rewrite_tac [] >> rpt conj_tac
  >- (rpt strip_tac >> `pr_ok (vp j)` by fs [vp_ok_def] >>
      qpat_x_assum `!j. j < 8 ==> holds _ _ _` (qspec_then `j` mp_tac) >> Cases_on `vp j` >> simp [holds_def] >> strip_tac >>
      `rx t' q = rx t q /\ rx t' r = rx t r` by (conj_tac >> qpat_x_assum `!r. ~scratch r ==> _` irule >> fs [scratch_def, pr_ok_def]) >>
      simp [])
  >- (rpt gen_tac >> strip_tac >> qpat_x_assum `!j. 8 <= j /\ _ ==> _` (qspec_then `j` mp_tac) >> simp [] >> strip_tac >>
      `rd_mem t'.mem (blk t + n2w (8 * j)) 4 = rd_mem t.mem (blk t + n2w (8 * j)) 4 /\
       rd_mem t'.mem (blk t + n2w (8 * j + 4)) 4 = rd_mem t.mem (blk t + n2w (8 * j + 4)) 4` by
        (conj_tac >> irule rd_mem_frame >> rpt strip_tac >> rewrite_tac [add_n2w_assoc]
         >- (qpat_x_assum `!j i. _` (qspecl_then [`j`, `k`] mp_tac) >> simp [])
         >> qpat_x_assum `!j i. _` (qspecl_then [`j`, `4 + k`] mp_tac) >> simp []) >>
      fs [])
  >> simp []
QED

Theorem pos5[local]:
  (a : word32) + n2w (4 * m) + n2w (4 * 5) = a + n2w (4 * (m + 5)) /\ a + n2w (4 * m) + 20w = a + n2w (4 * (m + 5))
Proof
  simp [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem load_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 /\ 8 <= p.mem_size /\
  code_at t.mem t.pc (load_ins vp wd a b ofs d1 d2) /\ code_in R t.pc (LENGTH (load_ins vp wd a b ofs d1 d2)) /\
  zone t.pc (4 * LENGTH (load_ins vp wd a b ofs d1 d2)) /\ side t.pc hc /\ (1 >< 0) hc = (0w : word2) /\
  jal_tgt (t.pc + n2w (4 * LENGTH (acc_pre vp b ofs)) + 4w) d1 = hc /\
  jal_tgt (t.pc + n2w (4 * LENGTH (acc_pre vp b ofs)) + 16w) d2 = hc ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\
    if in_bounds p (ea s b ofs) (width_bytes wd) then
      vrel vp kp R p (set_r s a (load_le s.mem (ea s b ofs) (width_bytes wd))) (C', t') /\
      t'.pc = t.pc + n2w (4 * LENGTH (load_ins vp wd a b ofs d1 d2))
    else vrel vp kp R p s (C', t') /\ t'.pc = hc
Proof
  rewrite_tac [load_ins_def, GSYM listTheory.APPEND_ASSOC] >> strip_tac >>
  `vp_ok vp /\ A0 IN C /\ p.mem_size < 2 ** 31` by fs [vrel_def] >>
  mp_tac acc_pre_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `t1` strip_assume_tac) >>
  qabbrev_tac `P = acc_pre vp b ofs` >> qabbrev_tac `Bc = bounds_code 31w 30w (width_bytes wd) d1 d2` >>
  qabbrev_tac `D = opr vp (28w, 29w) a` >> qabbrev_tac `Lc = load_ub_code wd D 30w 0w ++ st vp a` >>
  `LENGTH Bc = 5` by simp [Abbr `Bc`, bounds_code_def, skip_jal_def] >>
  `code_at t.mem t.pc P /\ code_at t.mem (t.pc + n2w (4 * LENGTH P)) Bc /\ code_at t.mem (t.pc + n2w (4 * (LENGTH P + 5))) Lc` by
    (qpat_x_assum `code_at _ _ _` mp_tac >> asm_rewrite_tac [code_at_append, listTheory.LENGTH_APPEND, pos5]) >>
  `code_in R t.pc (LENGTH P) /\ code_in R (t.pc + n2w (4 * LENGTH P)) 5 /\ code_in R (t.pc + n2w (4 * (LENGTH P + 5))) (LENGTH Lc)` by
    (qpat_x_assum `code_in _ _ _` mp_tac >> asm_rewrite_tac [listTheory.LENGTH_APPEND] >> strip_tac >>
     drule code_in_append >> strip_tac >> drule code_in_append >> asm_rewrite_tac [pos5]) >>
  qpat_x_assum `zone _ _` mp_tac >> asm_rewrite_tac [listTheory.LENGTH_APPEND] >> strip_tac >>
  `zone t.pc (4 * LENGTH P) /\ zone (t.pc + n2w (4 * LENGTH P)) (4 * (5 + LENGTH Lc)) /\ zone (t.pc + n2w (4 * (LENGTH P + 5))) (4 * LENGTH Lc)` by
    (rpt conj_tac >- (irule zone_mono >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp [])
     >- (irule zone_sub >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp [])
     >> irule zone_sub >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp []) >>
  `side (t.pc + n2w (4 * LENGTH P)) hc` by (irule zone_side >> asm_rewrite_tac [] >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp []) >>
  `pc_ok t.pc (LENGTH P)` by (irule zone_pc_ok >> asm_rewrite_tac []) >>
  `crun (C, t) (FOLDL l3_upd C P, t1) /\ t1.pc = t.pc + n2w (4 * LENGTH P) /\ !a. R a ==> t1.mem a = t.mem a` by
    (irule lseq_crun >> asm_rewrite_tac []) >>
  `vp_ok vp /\ A0 IN FOLDL l3_upd C P /\ rx t1 A3 = n2w p.mem_size /\ rv32_mem p.mem_size s.mem t1` by fs [vrel_def] >>
  mp_tac (Q.INST [`n` |-> `width_bytes wd`, `msz` |-> `p.mem_size`, `lo` |-> `30w`, `hi` |-> `31w`, `t` |-> `t1`,
                  `C` |-> `FOLDL l3_upd C P`] bounds_correct) >>
  impl_tac
  >- (strip_assume_tac wb_pos >> `p.mem_size < 2 ** 32` by (qpat_x_assum `p.mem_size < _` mp_tac >> simp []) >> qpat_assum `zone (t.pc + n2w (4 * LENGTH P)) _` (strip_assume_tac o REWRITE_RULE [zone_def]) >>
  qpat_assum `t1.pc = _` (fn th => rewrite_tac [th]) >> asm_rewrite_tac [] >> rpt conj_tac >> TRY (simp [] >> NO_TAC) >>
  rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp [])
  >> disch_then (qx_choosel_then [`k`, `C2`, `t2`] strip_assume_tac) >>
  qpat_x_assum `xrun _ _ _ _ _ _ = _` mp_tac >>
  qpat_assum `Abbrev (Bc = _)` (fn th => rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> strip_tac >>
  `code_at t1.mem t1.pc Bc /\ code_in R t1.pc (LENGTH Bc)` by asm_rewrite_tac [] >>
  `crun (FOLDL l3_upd C P, t1) (C2, t2) /\ (!x. R x ==> t2.mem x = t1.mem x)` by metis_tac [xrun_crun] >>
  `crun (C, t) (C2, t2)` by metis_tac [relationTheory.RTC_RTC] >>
  qabbrev_tac `X = s.regs b + sw2sw ofs` >>
  `rx t1 30w = (31 >< 0) X /\ rx t1 31w = (63 >< 32) X` by fs [holds_def] >>
  `w2n (rx t1 30w) + 2 ** 32 * w2n (rx t1 31w) = w2n X` by (asm_rewrite_tac [] >> mp_tac (Q.SPEC `X` half_split) >> simp []) >>
  `in_bounds p (ea s b ofs) (width_bytes wd) <=> w2n X + width_bytes wd <= p.mem_size` by simp [in_bounds_def, ea_def, Abbr `X`] >>
  `A0 IN C2` by (first_x_assum irule >> simp []) >>
  `vrel vp kp R p s (C2, t2)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`FOLDL l3_upd C P`, `t1`] >>
                               asm_rewrite_tac [same_vm_def] >> rw [] >> fs [scratch_def]) >>
  reverse (Cases_on `in_bounds p (ea s b ofs) (width_bytes wd)`) >> asm_rewrite_tac []
  >- (qexistsl_tac [`C2`, `t2`] >> asm_rewrite_tac [] >> fs [] >> rw [])
  >> `w2n X + width_bytes wd <= p.mem_size` by metis_tac [] >>
  `t2.pc = t.pc + n2w (4 * (LENGTH P + 5))` by
    (qpat_x_assum `t2.pc = _` mp_tac >> qpat_assum `w2n _ + _ = w2n X` (fn th => rewrite_tac [th]) >>
     asm_rewrite_tac [pos5]) >>
  `rx t2 30w = (31 >< 0) X /\ t2.mem = t.mem` by (qpat_assum `!r. r <> 1w ==> _` (qspec_then `30w` mp_tac) >> asm_rewrite_tac [] >> simp []) >>
  `rv32_mem p.mem_size s.mem t2` by fs [vrel_def] >>
  qunabbrev_tac `D` >> qunabbrev_tac `Lc` >>
  mp_tac (Q.INST [`j` |-> `a`, `q` |-> `(28w : word5, 29w : word5)`] opr_ok) >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac (Q.INST [`j` |-> `a`] opr_a1) >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac (Q.INST [`d` |-> `opr vp (28w : word5, 29w : word5) a`, `bl` |-> `30w : word5`, `t` |-> `t2`, `x` |-> `X`, `m` |-> `s.mem`,
                  `n` |-> `p.mem_size`, `off` |-> `0w : word32`, `C` |-> `C2`] load_ub_correct) >>
  impl_tac >- (asm_rewrite_tac [] >> simp [scratch_def]) >> disch_then (qx_choose_then `t3` strip_assume_tac) >>
  `A0 IN FOLDL l3_upd C2 (load_ub_code wd (opr vp (28w, 29w) a) 30w 0w)` by (irule a0_upd >> simp [ub_a0]) >>
  mp_tac (Q.INST [`C` |-> `C2`, `t` |-> `t2`, `t'` |-> `t3`, `C'` |-> `FOLDL l3_upd C2 (load_ub_code wd (opr vp (28w, 29w) a) 30w 0w)`,
                  `v` |-> `load_le s.mem (w2n ((X : word64) + sw2sw (0w : word32))) (width_bytes wd)`]
            wb_correct) >> asm_rewrite_tac [] >> disch_then (qx_choose_then `t4` strip_assume_tac) >>
  qabbrev_tac `Lc = load_ub_code wd (opr vp (28w, 29w) a) 30w 0w ++ st vp a` >>
  `lseq R C2 Lc t2 = SOME t4` by simp [Abbr `Lc`, lseq_append] >>
  `EVERY flows Lc` by simp [Abbr `Lc`, ub_flows, st_a0] >>
  `pc_ok t2.pc (LENGTH Lc)` by (asm_rewrite_tac [] >> irule zone_pc_ok >> asm_rewrite_tac []) >>
  `crun (C2, t2) (FOLDL l3_upd C2 Lc, t4) /\ t4.pc = t2.pc + n2w (4 * LENGTH Lc) /\ !x. R x ==> t4.mem x = t2.mem x` by
    (irule lseq_crun >> asm_rewrite_tac []) >>
  qexistsl_tac [`FOLDL l3_upd C2 Lc`, `t4`] >> rpt conj_tac
  >- metis_tac [relationTheory.RTC_RTC]
  >- simp []
  >- (`ea s b ofs = w2n (X + sw2sw 0w)` by simp [ea_def, Abbr `X`] >> fs [Abbr `Lc`, rich_listTheory.FOLDL_APPEND])
  >> asm_rewrite_tac [] >> simp [GSYM wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem st_pre_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t1. lseq R C (ld vp (28w, 29w) a ++ acc_pre vp b ofs) t = SOME t1 /\ holds t1 (30w, 31w) (s.regs b + sw2sw ofs) /\
       holds t1 (opr vp (28w, 29w) a) (s.regs a) /\ t1.mem = t.mem /\
       vrel vp kp R p s (FOLDL l3_upd C (ld vp (28w, 29w) a ++ acc_pre vp b ofs), t1) /\ EVERY flows (ld vp (28w, 29w) a ++ acc_pre vp b ofs)
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `a`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >>
  disch_then (qx_choose_then `t0` strip_assume_tac) >>
  `A0 IN FOLDL l3_upd C (ld vp (28w, 29w) a)` by (irule a0_upd >> simp []) >>
  `vrel vp kp R p s (FOLDL l3_upd C (ld vp (28w, 29w) a), t0)` by
     (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C`, `t`] >> simp []) >>
  mp_tac (Q.INST [`C` |-> `FOLDL l3_upd C (ld vp (28w, 29w) a)`, `t` |-> `t0`] acc_pre_correct) >> asm_rewrite_tac [] >>
  disch_then (qx_choose_then `t1` strip_assume_tac) >>
  mp_tac (Q.INST [`j` |-> `a`, `q` |-> `(28w : word5, 29w : word5)`] opr_ok) >> asm_rewrite_tac [] >> strip_tac >>
  `dis (opr vp (28w, 29w) a) (30w, 31w)` by metis_tac [opr_dis] >>
  qexists_tac `t1` >> rpt conj_tac
  >- simp [lseq_append]
  >- simp []
  >- (mp_tac (Q.INST [`t` |-> `t0`, `t'` |-> `t1`, `d` |-> `opr vp (28w : word5, 29w : word5) a`, `e` |-> `(30w : word5, 31w : word5)`,
                      `x` |-> `(s : state).regs a`] holds_keep) >> simp [])
  >- fs [same_vm_def]
  >- fs [rich_listTheory.FOLDL_APPEND]
  >> simp [ld_flows]
QED

(* NCheck then NStore: the value into t3, t4 first. The store runs as if everything outside the instance's memory were code, which
   gives the frame vrel_mem needs. *)
Definition store_ins_def:
  store_ins vp wd a b ofs d1 d2 =
    (ld vp (28w : word5, 29w : word5) a ++ acc_pre vp b ofs) ++
    (bounds_code 31w 30w (width_bytes wd) d1 d2 ++ store_ub_code wd (opr vp (28w, 29w) a) 30w 0w)
End

Theorem store_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 /\ 8 <= p.mem_size /\
  code_at t.mem t.pc (store_ins vp wd a b ofs d1 d2) /\ code_in R t.pc (LENGTH (store_ins vp wd a b ofs d1 d2)) /\
  zone t.pc (4 * LENGTH (store_ins vp wd a b ofs d1 d2)) /\ side t.pc hc /\ (1 >< 0) hc = (0w : word2) /\
  jal_tgt (t.pc + n2w (4 * LENGTH (ld vp (28w, 29w) a ++ acc_pre vp b ofs)) + 4w) d1 = hc /\
  jal_tgt (t.pc + n2w (4 * LENGTH (ld vp (28w, 29w) a ++ acc_pre vp b ofs)) + 16w) d2 = hc ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\
    if in_bounds p (ea s b ofs) (width_bytes wd) then
      vrel vp kp R p (s with mem := mem_write s.mem (ea s b ofs) (width_bytes wd) (s.regs a)) (C', t') /\
      t'.pc = t.pc + n2w (4 * LENGTH (store_ins vp wd a b ofs d1 d2))
    else vrel vp kp R p s (C', t') /\ t'.pc = hc
Proof
  rewrite_tac [store_ins_def] >> strip_tac >>
  `vp_ok vp /\ A0 IN C /\ p.mem_size < 2 ** 31` by fs [vrel_def] >>
  mp_tac st_pre_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `t1` strip_assume_tac) >>
  qabbrev_tac `P = ld vp (28w, 29w) a ++ acc_pre vp b ofs` >> qabbrev_tac `Bc = bounds_code 31w 30w (width_bytes wd) d1 d2` >>
  qabbrev_tac `D = opr vp (28w, 29w) a` >> qabbrev_tac `Lc = store_ub_code wd D 30w 0w` >>
  `LENGTH Bc = 5` by simp [Abbr `Bc`, bounds_code_def, skip_jal_def] >>
  `code_at t.mem t.pc P /\ code_at t.mem (t.pc + n2w (4 * LENGTH P)) Bc /\ code_at t.mem (t.pc + n2w (4 * (LENGTH P + 5))) Lc` by
    (qpat_x_assum `code_at _ _ _` mp_tac >> asm_rewrite_tac [code_at_append, listTheory.LENGTH_APPEND, pos5]) >>
  `code_in R t.pc (LENGTH P) /\ code_in R (t.pc + n2w (4 * LENGTH P)) 5 /\ code_in R (t.pc + n2w (4 * (LENGTH P + 5))) (LENGTH Lc)` by
    (qpat_x_assum `code_in _ _ _` mp_tac >> asm_rewrite_tac [listTheory.LENGTH_APPEND] >> strip_tac >>
     drule code_in_append >> strip_tac >> drule code_in_append >> asm_rewrite_tac [pos5]) >>
  qpat_x_assum `zone _ _` mp_tac >> asm_rewrite_tac [listTheory.LENGTH_APPEND] >> strip_tac >>
  `zone t.pc (4 * LENGTH P) /\ zone (t.pc + n2w (4 * LENGTH P)) (4 * (5 + LENGTH Lc)) /\ zone (t.pc + n2w (4 * (LENGTH P + 5))) (4 * LENGTH Lc)` by
    (rpt conj_tac >- (irule zone_mono >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp [])
     >- (irule zone_sub >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp [])
     >> irule zone_sub >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp []) >>
  `side (t.pc + n2w (4 * LENGTH P)) hc` by (irule zone_side >> asm_rewrite_tac [] >> qexists_tac `4 * (LENGTH P + (5 + LENGTH Lc))` >> simp []) >>
  `pc_ok t.pc (LENGTH P)` by (irule zone_pc_ok >> asm_rewrite_tac []) >>
  `crun (C, t) (FOLDL l3_upd C P, t1) /\ t1.pc = t.pc + n2w (4 * LENGTH P) /\ !a. R a ==> t1.mem a = t.mem a` by
    (irule lseq_crun >> asm_rewrite_tac []) >>
  `vp_ok vp /\ A0 IN FOLDL l3_upd C P /\ rx t1 A3 = n2w p.mem_size /\ rv32_mem p.mem_size s.mem t1` by fs [vrel_def] >>
  mp_tac (Q.INST [`n` |-> `width_bytes wd`, `msz` |-> `p.mem_size`, `lo` |-> `30w`, `hi` |-> `31w`, `t` |-> `t1`,
                  `C` |-> `FOLDL l3_upd C P`] bounds_correct) >>
  impl_tac
  >- (strip_assume_tac wb_pos >> `p.mem_size < 2 ** 32` by (qpat_x_assum `p.mem_size < _` mp_tac >> simp []) >> qpat_assum `zone (t.pc + n2w (4 * LENGTH P)) _` (strip_assume_tac o REWRITE_RULE [zone_def]) >>
  qpat_assum `t1.pc = _` (fn th => rewrite_tac [th]) >> asm_rewrite_tac [] >> rpt conj_tac >> TRY (simp [] >> NO_TAC) >>
  rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp [])
  >> disch_then (qx_choosel_then [`k`, `C2`, `t2`] strip_assume_tac) >>
  qpat_x_assum `xrun _ _ _ _ _ _ = _` mp_tac >>
  qpat_assum `Abbrev (Bc = _)` (fn th => rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> strip_tac >>
  `code_at t1.mem t1.pc Bc /\ code_in R t1.pc (LENGTH Bc)` by asm_rewrite_tac [] >>
  `crun (FOLDL l3_upd C P, t1) (C2, t2) /\ (!x. R x ==> t2.mem x = t1.mem x)` by metis_tac [xrun_crun] >>
  `crun (C, t) (C2, t2)` by metis_tac [relationTheory.RTC_RTC] >>
  qabbrev_tac `X = s.regs b + sw2sw ofs` >>
  `rx t1 30w = (31 >< 0) X /\ rx t1 31w = (63 >< 32) X` by fs [holds_def] >>
  `w2n (rx t1 30w) + 2 ** 32 * w2n (rx t1 31w) = w2n X` by (asm_rewrite_tac [] >> mp_tac (Q.SPEC `X` half_split) >> simp []) >>
  `in_bounds p (ea s b ofs) (width_bytes wd) <=> w2n X + width_bytes wd <= p.mem_size` by simp [in_bounds_def, ea_def, Abbr `X`] >>
  `A0 IN C2` by (first_x_assum irule >> simp []) >>
  `vrel vp kp R p s (C2, t2)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`FOLDL l3_upd C P`, `t1`] >>
                               asm_rewrite_tac [same_vm_def] >> rw [] >> fs [scratch_def]) >>
  reverse (Cases_on `in_bounds p (ea s b ofs) (width_bytes wd)`) >> asm_rewrite_tac []
  >- (qexistsl_tac [`C2`, `t2`] >> asm_rewrite_tac [] >> fs [] >> rw [])
  >> `w2n X + width_bytes wd <= p.mem_size` by metis_tac [] >>
  `t2.pc = t.pc + n2w (4 * (LENGTH P + 5))` by
    (qpat_x_assum `t2.pc = _` mp_tac >> qpat_assum `w2n _ + _ = w2n X` (fn th => rewrite_tac [th]) >>
     asm_rewrite_tac [pos5]) >>
  `rx t2 30w = (31 >< 0) X /\ t2.mem = t.mem` by (qpat_assum `!r. r <> 1w ==> _` (qspec_then `30w` mp_tac) >> asm_rewrite_tac [] >> simp []) >>
  `rv32_mem p.mem_size s.mem t2` by fs [vrel_def] >>
  qunabbrev_tac `D` >> qunabbrev_tac `Lc` >>
  mp_tac (Q.INST [`j` |-> `a`, `q` |-> `(28w : word5, 29w : word5)`] opr_ok) >> asm_rewrite_tac [] >> strip_tac >>
  `dis (opr vp (28w, 29w) a) (30w, 31w)` by metis_tac [opr_dis] >>
  `holds t2 (opr vp (28w, 29w) a) (s.regs a)` by
    (mp_tac (Q.INST [`t` |-> `t1`, `t'` |-> `t2`, `d` |-> `opr vp (28w : word5, 29w : word5) a`, `e` |-> `(30w : word5, 31w : word5)`,
                     `x` |-> `(s : state).regs a`] holds_keep) >>
     impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> qpat_assum `!r. r <> 1w ==> _` irule >> fs [scratch_def]) >> simp []) >>
  `p.mem_size <= 2 ** 32` by (qpat_x_assum `p.mem_size < 2 ** 31` mp_tac >> simp []) >>
  `!kk. kk < p.mem_size ==> ~R (rx t2 A1 + n2w kk) /\ in_rng (rx t2 A1) p.mem_size (rx t2 A1 + n2w kk)` by
    (rpt gen_tac >> strip_tac >> `in_rng (rx t2 A1) p.mem_size (rx t2 A1 + n2w kk)` by (irule in_rng_add >> simp []) >>
     qpat_assum `vrel _ _ _ _ _ (C2, t2)` mp_tac >> rewrite_tac [vrel_def] >> metis_tac []) >>
  mp_tac (Q.INST [`d` |-> `opr vp (28w : word5, 29w : word5) a`, `bl` |-> `30w : word5`, `t` |-> `t2`, `x` |-> `X`, `m` |-> `s.mem`,
                  `n` |-> `p.mem_size`, `off` |-> `0w : word32`, `C` |-> `C2`, `v` |-> `(s : state).regs a`,
                  `R` |-> `\y. R y \/ ~in_rng (rx t2 A1) p.mem_size y`] store_ub_correct) >>
  impl_tac >- (asm_rewrite_tac [] >> simp [scratch_def]) >> disch_then (qx_choose_then `t3` strip_assume_tac) >>
  `lseq R C2 (store_ub_code wd (opr vp (28w, 29w) a) 30w 0w) t2 = SOME t3` by
    (irule lseq_mono >> qexists_tac `\y. R y \/ ~in_rng (rx t2 A1) p.mem_size y` >> simp []) >>
  `!y. R y \/ ~in_rng (rx t2 A1) p.mem_size y ==> t3.mem y = t2.mem y` by
    (qpat_x_assum `lseq (\y. _) _ _ _ = _` mp_tac >> disch_then (assume_tac o MATCH_MP lseq_out) >> rpt strip_tac >>
     first_x_assum irule >> simp []) >>
  `A0 IN FOLDL l3_upd C2 (store_ub_code wd (opr vp (28w, 29w) a) 30w 0w)` by (irule a0_upd >> simp [ub_a0]) >>
  mp_tac (Q.INST [`C` |-> `C2`, `t` |-> `t2`, `t'` |-> `t3`, `C'` |-> `FOLDL l3_upd C2 (store_ub_code wd (opr vp (28w, 29w) a) 30w 0w)`,
                  `m` |-> `mem_write s.mem (w2n ((X : word64) + sw2sw (0w : word32))) (width_bytes wd) ((s : state).regs a)`] vrel_mem) >>
  impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >> strip_tac >>
  qabbrev_tac `Lc = store_ub_code wd (opr vp (28w, 29w) a) 30w 0w` >>
  `EVERY flows Lc` by simp [Abbr `Lc`, ub_flows] >>
  `pc_ok t2.pc (LENGTH Lc)` by (asm_rewrite_tac [] >> irule zone_pc_ok >> asm_rewrite_tac []) >>
  `crun (C2, t2) (FOLDL l3_upd C2 Lc, t3) /\ t3.pc = t2.pc + n2w (4 * LENGTH Lc) /\ !x. R x ==> t3.mem x = t2.mem x` by
    (irule lseq_crun >> asm_rewrite_tac []) >>
  qexistsl_tac [`FOLDL l3_upd C2 Lc`, `t3`] >> rpt conj_tac
  >- metis_tac [relationTheory.RTC_RTC]
  >- simp []
  >- (`ea s b ofs = w2n (X + sw2sw 0w)` by simp [ea_def, Abbr `X`] >> fs [])
  >> asm_rewrite_tac [] >> simp [GSYM wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem sw2sw_small[local]:
  n < 2 ** 31 ==> sw2sw (n2w n : word32) = n2w n : word64
Proof
  strip_tac >> qpat_assum `n < _` (assume_tac o CONV_RULE (RAND_CONV EVAL)) >>
  `n < 4294967296 /\ n < 18446744073709551616` by decide_tac >>
  simp [wordsTheory.sw2sw_w2w_add, wordsTheory.word_msb_n2w, bitTheory.NOT_BIT_GT_TWOEXP, wordsTheory.w2w_def, wordsTheory.w2n_n2w,
        arithmeticTheory.LESS_MOD]
QED

(* Jal's NSetReg: li of the return pc. *)
Theorem setreg_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ n < 2 ** 31 ==>
  ?t'. lseq R C (li_ins vp a (n2w n)) t = SOME t' /\ vrel vp kp R p (set_r s a (n2w n)) (FOLDL l3_upd C (li_ins vp a (n2w n)), t')
Proof
  strip_tac >> drule_all sw2sw_small >> strip_tac >>
  mp_tac (INST [mk_var ("iv", ``:word32``) |-> ``n2w n : word32``] li_ins_correct) >> asm_rewrite_tac []
QED


(* ---- The charge ---- *)

(* The charge leaves vrel to hold with the fuel it leaves: it changes only s1, s2, a2 and the fuel word in the control block. *)
Theorem vrel_fuel:
  vrel vp kp R p s (C, t) /\ A0 IN C' /\ (!r. r <> S1 /\ r <> S2 /\ r <> A2 ==> rx t' r = rx t r) /\
  (!x. (!j. j < 4 ==> x <> rx t A0 + 12w + n2w j) ==> t'.mem x = t.mem x) /\
  w2n (rx t' A2) + 2 ** 32 * w2n (rd_mem t'.mem (rx t A0 + 12w) 4) = f ==>
  vrel vp kp R p (s with fuel := f) (C', t')
Proof
  strip_tac >> qpat_x_assum `vrel _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [vrel_def] th)) >>
  `rx t' A0 = rx t A0 /\ rx t' A1 = rx t A1 /\ rx t' A3 = rx t A3` by (rpt conj_tac >> qpat_x_assum `!r. r <> S1 /\ _ ==> _` irule >> simp []) >>
  `!x. ~in_rng (rx t A0) 56 x ==> t'.mem x = t.mem x` by
     (rpt strip_tac >> qpat_x_assum `!x. (!j. _) ==> _` irule >> rpt strip_tac >>
      `in_rng (rx t A0) 56 (rx t A0 + 12w + n2w j)` by (irule cb_byte >> simp []) >> metis_tac []) >>
  `!k. k < 4 ==> t'.mem (rx t A0 + 32w + n2w k) = t.mem (rx t A0 + 32w + n2w k)` by
     (rpt strip_tac >> qpat_x_assum `!x. (!j. _) ==> _` irule >> rpt strip_tac >>
      `32 + k < 4294967296 /\ 12 + j < 4294967296` by simp [] >>
      fs [add_n2w_assoc, wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11]) >>
  `blk t' = blk t` by (rewrite_tac [blk_def] >> asm_rewrite_tac [] >> irule rd_mem_frame >> asm_rewrite_tac []) >>
  `blk_ok t'` by fs [blk_ok_def] >>
  `!j i. j < 16 /\ i < 8 ==> t'.mem (blk t + n2w (8 * j + i)) = t.mem (blk t + n2w (8 * j + i))` by
     (rpt strip_tac >> qpat_x_assum `!x. ~in_rng _ 56 x ==> _` irule >>
      `in_rng (blk t) 128 (blk t + n2w (8 * j + i))` by (irule slot_in >> simp []) >> metis_tac []) >>
  `!r. kr r ==> rx t' r = FST kp r` by
     (rpt strip_tac >> `rx t' r = rx t r` by (qpat_x_assum `!r. r <> S1 /\ _ ==> _` irule >>
        qpat_x_assum `kr _` (strip_assume_tac o REWRITE_RULE [kr_def]) >> simp []) >> simp []) >>
  `!c. kc c ==> rd_mem t'.mem (rx t' A0 + n2w c) 4 = SND kp c` by
     (rpt strip_tac >>
      `rd_mem t.mem (rx t A0 + n2w c) 4 = SND kp c` by (qpat_x_assum `!c. kc c ==> _` irule >> asm_rewrite_tac []) >>
      `c + 4 <= 56 /\ (c <= 8 \/ 16 <= c)` by (fs [kc_def] >> decide_tac) >>
      qpat_x_assum `_ = SND kp c` (SUBST1_TAC o SYM) >> qpat_x_assum `rx t' A0 = _` SUBST1_TAC >>
      irule rd_mem_frame >> rpt strip_tac >> qpat_x_assum `!x. (!j. _) ==> _` irule >> rpt strip_tac >>
      `c + k < 4294967296 /\ 12 + j < 4294967296` by simp [] >>
      fs [add_n2w_assoc, wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11]) >>
  rewrite_tac [vrel_def] >> asm_rewrite_tac [] >> simp [] >> rpt conj_tac
  >- (rpt strip_tac >> `pr_ok (vp j) /\ ~fixed (FST (vp j)) /\ ~fixed (SND (vp j))` by fs [vp_ok_def] >>
      qpat_x_assum `!j. j < 8 ==> holds _ _ _` (qspec_then `j` mp_tac) >> Cases_on `vp j` >> fs [holds_def, pr_ok_def, fixed_def])
  >- (rpt gen_tac >> strip_tac >> qpat_x_assum `!j. 8 <= j /\ _ ==> _` (qspec_then `j` mp_tac) >> simp [] >> strip_tac >>
      `rd_mem t'.mem (blk t + n2w (8 * j)) 4 = rd_mem t.mem (blk t + n2w (8 * j)) 4 /\
       rd_mem t'.mem (blk t + n2w (8 * j + 4)) 4 = rd_mem t.mem (blk t + n2w (8 * j + 4)) 4` by
        (conj_tac >> irule rd_mem_frame >> rpt strip_tac >> rewrite_tac [add_n2w_assoc]
         >- (qpat_x_assum `!j i. _` (qspecl_then [`j`, `k`] mp_tac) >> simp [])
         >> qpat_x_assum `!j i. _` (qspecl_then [`j`, `4 + k`] mp_tac) >> simp []) >>
      fs [])
  >> fs [rv32_mem_def] >> rpt strip_tac >>
  `in_rng (rx t A1) p.mem_size (rx t A1 + n2w k)` by (irule in_rng_add >> simp []) >>
  `~in_rng (rx t A0) 56 (rx t A1 + n2w k)` by metis_tac [] >>
  qpat_x_assum `!x. ~in_rng (rx t A0) 56 x ==> _` (qspec_then `rx t A1 + n2w k` mp_tac) >> simp []
QED

Theorem al_bits4[local]:
  !a : word32. naturally_aligned a 4 <=> (1 >< 0) a = (0w : word2)
Proof
  Cases >> simp [naturally_aligned_def, wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

Theorem cb_fuel_ok[local]:
  !a : word32. naturally_aligned a 4 /\ nov a 32w ==> naturally_aligned (a + 12w) 4 /\ nov a 12w
Proof
  rewrite_tac [al_bits4, nov_def] >> BBLAST_TAC
QED

(* NCharge: the fuel the block needs, from a2 and the word at a0 + 12. Out of fuel, the code leaves at the jal's target with the state
   as it was. *)
Theorem charge_ins_correct:
  vrel vp kp R p s (C, t) /\ 0 < n /\ n < 2048 /\ code_at t.mem t.pc (charge_code n d) /\ code_in R t.pc 8 /\ zone t.pc 32 /\
  side t.pc (jal_tgt (t.pc + 16w) d) /\ (1 >< 0) (jal_tgt (t.pc + 16w) d) = (0w : word2) ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\
    if s.fuel < n then vrel vp kp R p s (C', t') /\ t'.pc = jal_tgt (t.pc + 16w) d
    else vrel vp kp R p (s with fuel := s.fuel - n) (C', t') /\ t'.pc = t.pc + 32w
Proof
  strip_tac >> qpat_assum `vrel _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [vrel_def]) >>
  `naturally_aligned (rx t A0 + 12w) 4 /\ nov (rx t A0) 12w` by (irule cb_fuel_ok >> fs [blk_ok_def]) >>
  `!j. j < 4 ==> ~R (rx t A0 + 12w + n2w j)` by
     (rpt strip_tac >> `in_rng (rx t A0) 56 (rx t A0 + n2w 12 + n2w j)` by (irule cb_byte >> simp []) >> metis_tac []) >>
  `!i. i <= 32 ==> side t.pc (t.pc + n2w i)` by fs [zone_def] >>
  `(1 >< 0) t.pc = (0w : word2)` by fs [zone_def] >>
  mp_tac (Q.INST [`R` |-> `R`] charge_correct) >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`k`, `C1`, `t1`] strip_assume_tac) >>
  `LENGTH (charge_code n d) = 8` by simp [charge_code_def, skip_jal_def] >>
  `crun (C, t) (C1, t1) /\ !x. R x ==> t1.mem x = t.mem x` by (irule xrun_crun >> metis_tac []) >>
  qexistsl_tac [`C1`, `t1`] >> asm_rewrite_tac [] >>
  `A0 IN C1` by (first_x_assum irule >> simp []) >>
  Cases_on `s.fuel < n` >> fs []
  >- (mp_tac (Q.INST [`C'` |-> `C1`, `t'` |-> `t1`, `f` |-> `s.fuel`] vrel_fuel) >> impl_tac >- simp [] >>
      `s with fuel := s.fuel = s` by simp [state_component_equality] >> simp [])
  >> irule vrel_fuel >> simp [] >> qexistsl_tac [`C`, `t`] >> simp []
QED

(* ---- One theorem for every instruction ---- *)

Theorem jal_fwd[local]:
  k < 2 ** 19 ==> jal_tgt a (n2w k) = a + n2w (2 * k)
Proof
  strip_tac >> qpat_x_assum `k < _` (assume_tac o CONV_RULE (RAND_CONV EVAL)) >>
  `k < 1048576 /\ 2 * k < 1048576 /\ 2 * k < 2097152 /\ 2 * k < 4294967296` by decide_tac >>
  simp [jal_tgt_def, wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.word_lsl_n2w, wordsTheory.sw2sw_w2w_add,
        wordsTheory.word_msb_n2w, bitTheory.NOT_BIT_GT_TWOEXP]
QED

(* ---- Which instructions, and their code ---- *)

(* As in B, less the divisions and the checked cadd, csub and cmul, which are handed over. *)
Definition ok_ins_def:
  ok_ins n i ins <=>
    case ins of
    | Li a iv => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n /\ alu_body f <> NONE
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | FCmp f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | FUn f a b => f = FToI /\ a < 16 /\ b < 16 /\ i + 1 < n
    | Load wd a b iv => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b iv => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n /\ i + 1 < 2 ** 31
    | Jr a => a < 16
    | _ => F
End

(* A jal at instruction m of the code to instruction g. *)
Definition jd_def:
  jd (g : num) m = (n2w (2 * (g - m)) : word20)
End

(* g: how many instructions from the code's start to its hand-over. *)
Definition ins_code_def:
  ins_code vp g (i : num) ins =
    case ins of
    | Li a iv => li_ins vp a iv
    | Mov a b => un_ins mov_code vp a b
    | Ext f a b => un_ins (ext_code f) vp a b
    | Alu f a b c => alu_ins (THE (alu_body f)) vp a b c
    | Sel a b c d => sel_ins vp a b c d
    | FCmp f a b c => alu_ins (fcmp_code f) vp a b c
    | FUn f a b => un_ins ftoi_code vp a b
    | Load wd a b iv =>
        let m = LENGTH (acc_pre vp b iv) in load_ins vp wd a b iv (jd g (m + 1)) (jd g (m + 4))
    | Store wd a b iv =>
        let m = LENGTH (ld vp (28w, 29w) a ++ acc_pre vp b iv) in store_ins vp wd a b iv (jd g (m + 1)) (jd g (m + 4))
    | Jal a t => li_ins vp a (n2w (i + 1))
    | _ => []
End

Definition ins_post_def:
  ins_post fo host R vp kp p s w ops i C t e hc <=>
    ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\
      ((?s1. nops_eval fo host p ops s (w : 'w) = (INL s1, w) /\ vrel vp kp R p s1 (C', t') /\ t'.pc = e) \/
       (nops_eval fo host p ops s w = (INR (stop s i (Trapped MemFault)), w) /\ vrel vp kp R p s (C', t') /\ t'.pc = hc))
End

Theorem straight_post[local]:
  lseq R C is t = SOME t' /\ EVERY flows is /\ code_at t.mem t.pc is /\ code_in R t.pc (LENGTH is) /\ zone t.pc (4 * LENGTH is) /\
  vrel vp kp R p s1 (FOLDL l3_upd C is, t') /\ nops_eval fo host p ops s w = (INL s1, w) ==>
  ins_post fo host R vp kp p s w ops i C t (t.pc + n2w (4 * LENGTH is)) hc
Proof
  strip_tac >> `pc_ok t.pc (LENGTH is)` by (irule zone_pc_ok >> simp []) >>
  `crun (C, t) (FOLDL l3_upd C is, t') /\ t'.pc = t.pc + n2w (4 * LENGTH is) /\ !a. R a ==> t'.mem a = t.mem a` by
     (irule lseq_crun >> asm_rewrite_tac []) >>
  rewrite_tac [ins_post_def] >> qexistsl_tac [`FOLDL l3_upd C is`, `t'`] >> asm_rewrite_tac [] >> disj1_tac >> qexists_tac `s1` >>
  asm_rewrite_tac []
QED

Theorem plain_flows[local]:
  EVERY plain is ==> EVERY flows is
Proof
  rw [listTheory.EVERY_MEM] >> res_tac >> simp [flows_def]
QED

Theorem ftoi_ins_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t'. lseq R C (un_ins ftoi_code vp a b) t = SOME t' /\
       vrel vp kp R p (set_r s a (f_to_long (s.regs b))) (FOLDL l3_upd C (un_ins ftoi_code vp a b), t')
Proof
  strip_tac >> mp_tac (Q.INST [`body` |-> `ftoi_code`, `g` |-> `f_to_long`] un_ins_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> conj_tac
      >- (rpt strip_tac >> drule_all ftoi_correct >> simp [])
      >> rpt gen_tac >> PairCases_on `d` >> PairCases_on `b'` >> simp [ftoi_code_def, ftoi_a_def, ftoi_b_def, ftoi_c_def, simple_def, wreg_def, pr_ok_def, scratch_def])
  >> simp []
QED

Theorem ins_flows[local]:
  EVERY flows (li_ins vp a iv) /\ EVERY flows (un_ins mov_code vp a b) /\ EVERY flows (un_ins (ext_code f) vp a b) /\ EVERY flows (un_ins ftoi_code vp a b) /\
  (body_ok body g /\ vp_ok vp /\ a < 16 ==> EVERY flows (alu_ins body vp a b c))
Proof
  rw [li_ins_def, un_ins_def, alu_ins_def, st_a0, ld_flows, plain_flows, codes_plain, ftoi_plain] >>
  irule simple_flows >> `pr_ok (opr vp (28w, 29w) a)` by metis_tac [opr_ok] >> metis_tac [body_ok_def]
QED

Theorem sel_flows[local]:
  vp_ok vp /\ a < 16 /\ b < 16 ==> EVERY flows (sel_ins vp a b c e)
Proof
  rw [sel_ins_def, st_a0, ld_flows] >> irule simple_flows
  >- (`pr_ok (opr vp (28w, 29w) b)` by metis_tac [opr_ok] >> metis_tac [mask_simple])
  >> `pr_ok (opr vp (28w, 29w) a)` by metis_tac [opr_ok] >> metis_tac [sel_simple]
QED

Theorem jal_at[local]:
  m + 4 <= g /\ g < 2 ** 18 ==>
  jal_tgt ((pc0 : word32) + n2w (4 * m) + 4w) (jd g (m + 1)) = pc0 + n2w (4 * g) /\
  jal_tgt (pc0 + n2w (4 * m) + 16w) (jd g (m + 4)) = pc0 + n2w (4 * g)
Proof
  strip_tac >> qpat_x_assum `g < _` (assume_tac o CONV_RULE (RAND_CONV EVAL)) >>
  `2 * (g - (m + 1)) < 524288 /\ 2 * (g - (m + 4)) < 524288` by decide_tac >>
  `2 * (g - (m + 1)) < 2 ** 19 /\ 2 * (g - (m + 4)) < 2 ** 19` by simp [] >>
  simp [jd_def, jal_fwd] >>
  `4 * m + 4 * (g - (m + 1)) + 4 = 4 * g /\ 4 * m + 4 * (g - (m + 4)) + 16 = 4 * g` by decide_tac >>
  rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> asm_rewrite_tac [arithmeticTheory.ADD_ASSOC]
QED

Theorem load_post[local]:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 /\ 8 <= p.mem_size /\ code_at t.mem t.pc (ins_code vp g i (Load wd a b iv)) /\
  code_in R t.pc (LENGTH (ins_code vp g i (Load wd a b iv))) /\ zone t.pc (4 * g) /\ LENGTH (ins_code vp g i (Load wd a b iv)) <= g /\
  g < 2 ** 18 ==>
  ins_post fo host R vp kp p s w [NCheck b iv (width_bytes wd) i; NLoad wd a b iv] i C t
    (t.pc + n2w (4 * LENGTH (ins_code vp g i (Load wd a b iv)))) (t.pc + n2w (4 * g))
Proof
  simp_tac (srw_ss()) [ins_code_def, LET_THM] >> strip_tac >>
  `LENGTH (acc_pre vp b iv) + 4 <= g` by (qpat_x_assum `LENGTH _ <= g` mp_tac >> simp [load_ins_def, bounds_code_def, skip_jal_def]) >>
  mp_tac (Q.INST [`pc0` |-> `t.pc`, `m` |-> `LENGTH (acc_pre vp b iv)`] jal_at) >> impl_tac >- simp [] >> strip_tac >>
  `side t.pc (t.pc + n2w (4 * g)) /\ (1 >< 0) (t.pc + n2w (4 * g)) = (0w : word2)` by
    (qpat_x_assum `zone _ (4 * g)` (fn th => assume_tac th >> mp_tac (REWRITE_RULE [zone_def] th)) >> strip_tac >>
     conj_tac >- (first_x_assum (qspec_then `4 * g` mp_tac) >> simp []) >> irule al_4n >> asm_rewrite_tac []) >>
  `zone t.pc (4 * LENGTH (load_ins vp wd a b iv (jd g (LENGTH (acc_pre vp b iv) + 1)) (jd g (LENGTH (acc_pre vp b iv) + 4))))` by
    (irule zone_mono >> qexists_tac `4 * g` >> fs []) >>
  mp_tac (INST [mk_var ("ofs", ``:word32``) |-> ``iv : word32``]
            (Q.INST [`hc` |-> `t.pc + n2w (4 * g)`, `d1` |-> `jd g (LENGTH (acc_pre vp b iv) + 1)`,
                     `d2` |-> `jd g (LENGTH (acc_pre vp b iv) + 4)`] load_ins_correct)) >>
  asm_rewrite_tac [] >> strip_tac >> rewrite_tac [ins_post_def] >> qexistsl_tac [`C'`, `t'`] >> asm_rewrite_tac [] >>
  Cases_on `in_bounds p (ea s b iv) (width_bytes wd)` >> fs [nops_eval_def, nop_eval_def]
QED

Theorem store_post[local]:
  vrel vp kp R p s (C, t) /\ a < 16 /\ b < 16 /\ 8 <= p.mem_size /\ code_at t.mem t.pc (ins_code vp g i (Store wd a b iv)) /\
  code_in R t.pc (LENGTH (ins_code vp g i (Store wd a b iv))) /\ zone t.pc (4 * g) /\ LENGTH (ins_code vp g i (Store wd a b iv)) <= g /\
  g < 2 ** 18 ==>
  ins_post fo host R vp kp p s w [NCheck b iv (width_bytes wd) i; NStore wd a b iv] i C t
    (t.pc + n2w (4 * LENGTH (ins_code vp g i (Store wd a b iv)))) (t.pc + n2w (4 * g))
Proof
  simp_tac (srw_ss()) [ins_code_def, LET_THM] >> strip_tac >>
  `(LENGTH (ld vp (28w, 29w) a) + LENGTH (acc_pre vp b iv)) + 4 <= g` by (qpat_x_assum `LENGTH _ <= g` mp_tac >> simp [store_ins_def, bounds_code_def, skip_jal_def]) >>
  mp_tac (Q.INST [`pc0` |-> `t.pc`, `m` |-> `(LENGTH (ld vp (28w : word5, 29w : word5) a) + LENGTH (acc_pre vp b iv))`] jal_at) >> impl_tac >- simp [] >> strip_tac >>
  `side t.pc (t.pc + n2w (4 * g)) /\ (1 >< 0) (t.pc + n2w (4 * g)) = (0w : word2)` by
    (qpat_x_assum `zone _ (4 * g)` (fn th => assume_tac th >> mp_tac (REWRITE_RULE [zone_def] th)) >> strip_tac >>
     conj_tac >- (first_x_assum (qspec_then `4 * g` mp_tac) >> simp []) >> irule al_4n >> asm_rewrite_tac []) >>
  `zone t.pc (4 * LENGTH (store_ins vp wd a b iv (jd g ((LENGTH (ld vp (28w, 29w) a) + LENGTH (acc_pre vp b iv)) + 1)) (jd g ((LENGTH (ld vp (28w, 29w) a) + LENGTH (acc_pre vp b iv)) + 4))))` by
    (irule zone_mono >> qexists_tac `4 * g` >> fs []) >>
  mp_tac (INST [mk_var ("ofs", ``:word32``) |-> ``iv : word32``]
            (Q.INST [`hc` |-> `t.pc + n2w (4 * g)`, `d1` |-> `jd g ((LENGTH (ld vp (28w : word5, 29w : word5) a) + LENGTH (acc_pre vp b iv)) + 1)`,
                     `d2` |-> `jd g ((LENGTH (ld vp (28w : word5, 29w : word5) a) + LENGTH (acc_pre vp b iv)) + 4)`] store_ins_correct)) >>
  asm_rewrite_tac [listTheory.LENGTH_APPEND] >> strip_tac >> rewrite_tac [ins_post_def] >> qexistsl_tac [`C'`, `t'`] >> asm_rewrite_tac [] >>
  Cases_on `in_bounds p (ea s b iv) (width_bytes wd)` >> fs [nops_eval_def, nop_eval_def]
QED

Theorem lseq_post[local]:
  !is s1. (?t'. lseq R C is t = SOME t' /\ vrel vp kp R p s1 (FOLDL l3_upd C is, t')) /\ EVERY flows is /\ code_at t.mem t.pc is /\
  code_in R t.pc (LENGTH is) /\ zone t.pc (4 * LENGTH is) /\ nops_eval fo host p ops s w = (INL s1, w) ==>
  ins_post fo host R vp kp p s w ops i C t (t.pc + n2w (4 * LENGTH is)) hc
Proof
  rpt strip_tac >> irule straight_post >> asm_rewrite_tac [] >> qexistsl_tac [`s1`, `t'`] >> asm_rewrite_tac []
QED

Theorem nil_post[local]:
  vrel vp kp R p s (C, t) /\ is = [] ==> ins_post fo host R vp kp p s w [] i C t (t.pc + n2w (4 * LENGTH is)) hc
Proof
  rw [ins_post_def, nops_eval_def] >> qexistsl_tac [`C`, `t`] >> simp []
QED

Theorem tr_ops_thm[local]:
  FST (tr_instr i (Li a iv)) = [NLi a iv] /\ FST (tr_instr i (Mov a b)) = [NMov a b] /\
  FST (tr_instr i (Ext f a b)) = [NExt f a b] /\ FST (tr_instr i (Alu g a b d)) = [NAlu g a b d] /\
  FST (tr_instr i (Sel a b c d)) = [NSel a b c d] /\ FST (tr_instr i (FCmp ff a b d)) = [NFCmp ff a b d] /\
  FST (tr_instr i (FUn fu a b)) = [NFUn fu a b] /\
  FST (tr_instr i (Load wd a b iv)) = [NCheck b iv (width_bytes wd) i; NLoad wd a b iv] /\
  FST (tr_instr i (Store wd a b iv)) = [NCheck b iv (width_bytes wd) i; NStore wd a b iv] /\
  FST (tr_instr i (Jal a u)) = [NSetReg a (n2w (i + 1))] /\
  FST (tr_instr i (Jmp u)) = [] /\ FST (tr_instr i (Bnz a u)) = [] /\ FST (tr_instr i (Jr a)) = []
Proof
  simp [tr_instr_def]
QED

Theorem nil_code[local]:
  ins_code vp g i (Jmp u) = [] /\ ins_code vp g i (Bnz a u) = [] /\ ins_code vp g i (Jr a) = []
Proof
  simp [ins_code_def]
QED

(* Every instruction the backend translates, less its charge and its exit. g: the hand-over, g instructions from the code's start. *)
Theorem ins_correct:
  ok_ins n i ins /\ vrel vp kp R p s (C, t) /\ 8 <= p.mem_size /\ code_at t.mem t.pc (ins_code vp g i ins) /\
  code_in R t.pc (LENGTH (ins_code vp g i ins)) /\ zone t.pc (4 * g) /\ LENGTH (ins_code vp g i ins) <= g /\ g < 2 ** 18 ==>
  ins_post fo host R vp kp p s w (FST (tr_instr i ins)) i C t (t.pc + n2w (4 * LENGTH (ins_code vp g i ins))) (t.pc + n2w (4 * g))
Proof
  strip_tac >> `zone t.pc (4 * LENGTH (ins_code vp g i ins))` by (irule zone_mono >> qexists_tac `4 * g` >> simp []) >>
  `vp_ok vp` by fs [vrel_def] >>
  qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> rewrite_tac [tr_ops_thm] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [ok_ins_def])
  >~ [`Load wd a b iv`] >- (irule load_post >> asm_rewrite_tac [])
  >~ [`Store wd a b iv`] >- (irule store_post >> asm_rewrite_tac [])
  >~ [`Li a iv`]
  >- (irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def, ins_flows] >>
      irule li_ins_correct >> asm_rewrite_tac [])
  >~ [`Mov a b`]
  >- (irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def, ins_flows] >>
      irule mov_ins_correct >> asm_rewrite_tac [])
  >~ [`Ext f a b`]
  >- (irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def, ins_flows] >>
      irule ext_ins_correct >> asm_rewrite_tac [])
  >~ [`Alu f a b c`]
  >- (rename1 `NAlu ff aa bb cc` >> Cases_on `alu_body ff` >- fs [] >> rename1 `alu_body ff = SOME body` >>
      `body_ok body (alu_eval ff)` by metis_tac [alu_body_ok] >>
      `EVERY flows (alu_ins body vp aa bb cc)` by metis_tac [ins_flows] >>
      irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def] >>
      irule alu_ins_correct >> asm_rewrite_tac [])
  >~ [`FCmp f a b c`]
  >- (`EVERY flows (alu_ins (fcmp_code f) vp a b c)` by metis_tac [ins_flows, fcmp_body_ok] >>
      irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def] >>
      irule alu_ins_correct >> simp [fcmp_body_ok])
  >~ [`FUn f a b`]
  >- (irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def, ins_flows, fun1_eval_def] >>
      irule ftoi_ins_correct >> asm_rewrite_tac [])
  >~ [`Sel a b c d`]
  >- (`EVERY flows (sel_ins vp a b c d)` by metis_tac [sel_flows] >>
      irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def] >>
      irule sel_ins_correct >> asm_rewrite_tac [])
  >~ [`Jal a u`]
  >- (irule lseq_post >> fs [ins_code_def, nops_eval_def, nop_eval_def, ins_flows] >>
      irule setreg_ins_correct >> fs [])
  >> irule nil_post >> asm_rewrite_tac [nil_code]
QED
