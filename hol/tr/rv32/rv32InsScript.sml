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
  fixed (r : word5) <=> r = 10w \/ r = 11w \/ r = 12w \/ r = 13w \/ r = 28w \/ r = 29w \/ r = 30w \/ r = 31w
End

Definition vp_ok_def:
  vp_ok (vp : num -> word5 # word5) <=>
    !j. j < 8 ==> pr_ok (vp j) /\ ~fixed (FST (vp j)) /\ ~fixed (SND (vp j)) /\ !j'. j' < 8 /\ j' <> j ==> dis (vp j) (vp j')
End

Definition vrel_def:
  vrel vp R (p : prog) (s : state) (C, t) <=>
    vp_ok vp /\ A0 IN C /\ blk_ok t /\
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
  alu_body Mulhu = NONE /\ alu_body Cadd = NONE /\ alu_body Csub = NONE /\ alu_body Cmul = NONE
End

Theorem alu_body_correct[local]:
  alu_body f = SOME body /\
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (body d a b) t = SOME t' /\ holds t' d (alu_eval f x y) /\ kept t t' d
Proof
  Cases_on `f` >> rw [alu_body_def] >>
  metis_tac [add_correct, sub_correct, mul_correct, shl_correct, shr_correct, sra_correct, eq_correct,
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
  fs [add_code_def, sub_code_def, logic_code_def, mul_code_def, cmp_code_def, eq_code_def, shl_code_def, shr_code_def,
        sra_code_def, mask5_code_def, mv_def, simple_def, wreg_def, scratch_def, pr_ok_def]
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
  vrel vp R p s (C, t) /\ same_vm t t1 /\ A0 IN C1 ==> vrel vp R p s (C1, t1)
Proof
  rw [vrel_def] >> imp_res_tac blk_same >> fs [same_vm_def] >>
  `rx t1 A0 = rx t A0 /\ rx t1 A1 = rx t A1 /\ rx t1 A2 = rx t A2 /\ rx t1 A3 = rx t A3` by
     (rpt conj_tac >> qpat_x_assum `!r. ~scratch r /\ _ ==> _` irule >> simp [scratch_def]) >>
  fs [rv32_mem_def] >>
  qpat_x_assum `vp_ok vp` mp_tac >> rewrite_tac [vp_ok_def] >> disch_then (qspec_then `j` mp_tac) >>
  qpat_x_assum `!j. j < 8 ==> holds _ _ _` (qspec_then `j` mp_tac) >>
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
  vrel vp R p s (C, t) /\ j < 16 /\ pr_ok q /\ opq (FST q) /\ opq (SND q) ==>
  ?t1. lseq R C (ld vp q j) t = SOME t1 /\ holds t1 (opr vp q j) (s.regs j) /\ same_vm t t1 /\
       (!r. r <> FST q /\ r <> SND q /\ ~scratch r ==> rx t1 r = rx t r) /\ EVERY (\i. wreg i <> A0) (ld vp q j)
Proof
  strip_tac >> `FST q <> A0 /\ SND q <> A0` by (fs [opq_def]) >>
  rewrite_tac [ld_def, opr_def] >> Cases_on `j < 8` >> asm_rewrite_tac [lseq_def]
  >- (fs [vrel_def, same_vm_def] >> simp []) >>
  qpat_x_assum `vrel _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [vrel_def]) >>
  qpat_x_assum `!j. 8 <= j /\ _ ==> _` (qspec_then `j` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  mp_tac (Q.INST [`d` |-> `q`] spill_ld_correct) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `t'` >> Cases_on `q` >> fs [holds_def, kept_def, same_vm_def, opq_def] >> rw [] >>
  simp [spill_ld_code_def, wreg_def]
QED

Theorem vrel_res:
  vrel vp R p s (C, t) /\ a < 8 /\ A0 IN C' /\ t'.mem = t.mem /\ holds t' (vp a) v /\
  (!r. r <> FST (vp a) /\ r <> SND (vp a) /\ ~scratch r /\ ~opq r ==> rx t' r = rx t r) ==>
  vrel vp R p (set_r s a v) (C', t')
Proof
  strip_tac >> `vp_ok vp` by fs [vrel_def] >>
  `~fixed (FST (vp a)) /\ ~fixed (SND (vp a)) /\ pr_ok (vp a)` by fs [vp_ok_def] >>
  `rx t' A0 = rx t A0 /\ rx t' A1 = rx t A1 /\ rx t' A2 = rx t A2 /\ rx t' A3 = rx t A3` by
     (rpt conj_tac >> qpat_x_assum `!r. _ ==> rx t' r = rx t r` irule >> rpt conj_tac >> CCONTR_TAC >> gvs [] >>
      gvs [fixed_def, opq_def, scratch_def]) >>
  `blk t' = blk t /\ (blk_ok t' <=> blk_ok t)` by simp [blk_def, blk_ok_def] >>
  `!j. j < 8 /\ j <> a ==> holds t' (vp j) (s.regs j)` by
     (rpt strip_tac >>
      `pr_ok (vp j) /\ ~fixed (FST (vp j)) /\ ~fixed (SND (vp j)) /\ dis (vp j) (vp a) /\ holds t (vp j) (s.regs j)` by fs [vp_ok_def, vrel_def] >>
      Cases_on `vp j` >> Cases_on `vp a` >> fs [holds_def, dis_def] >>
      `rx t' q = rx t q /\ rx t' r = rx t r` by
        (conj_tac >> qpat_x_assum `!r. _ ==> rx t' r = rx t r` irule >> fs [opq_def, scratch_def, pr_ok_def, fixed_def]) >>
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
  vrel vp R p s (C, t) /\ 8 <= a /\ a < 16 /\ A0 IN C' /\
  t'.mem = wr_mem (wr_mem t.mem (blk t + n2w (8 * a)) 4 ((31 >< 0) v)) (blk t + n2w (8 * a + 4)) 4 ((63 >< 32) v) /\
  (!r. ~scratch r /\ ~opq r ==> rx t' r = rx t r) ==>
  vrel vp R p (set_r s a v) (C', t')
Proof
  strip_tac >> qpat_x_assum `vrel _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [vrel_def] th)) >>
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
  vrel vp R p s (C, t) /\ a < 16 /\ b < 16 /\ c < 16 /\ alu_body f = SOME body ==>
  ?t'. lseq R C (alu_ins body vp a b c) t = SOME t' /\
       vrel vp R p (set_r s a (alu_eval f (s.regs b) (s.regs c))) (FOLDL l3_upd C (alu_ins body vp a b c), t')
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  rename1 `lseq R C (ld vp (28w,29w) b) t = SOME t1` >>
  qabbrev_tac `C1 = FOLDL l3_upd C (ld vp (28w,29w) b)` >>
  `A0 IN C1` by (qunabbrev_tac `C1` >> irule a0_upd >> simp []) >>
  `vrel vp R p s (C1, t1)` by (irule vrel_same >> metis_tac []) >>
  mp_tac (Q.INST [`j` |-> `c`, `q` |-> `(30w, 31w)`, `C` |-> `C1`, `t` |-> `t1`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  rename1 `lseq R C1 (ld vp (30w,31w) c) t1 = SOME t2` >>
  qabbrev_tac `C2 = FOLDL l3_upd C1 (ld vp (30w,31w) c)` >>
  `A0 IN C2` by (qunabbrev_tac `C2` >> irule a0_upd >> simp []) >>
  `vrel vp R p s (C2, t2)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C1`, `t1`] >> simp []) >>
  `holds t2 (opr vp (28w,29w) b) (s.regs b)` by
     (mp_tac (Q.INST [`d` |-> `opr vp (28w, 29w) b`, `e` |-> `(30w : word5, 31w : word5)`, `t` |-> `t1`, `t'` |-> `t2`, `x` |-> `s.regs b`] holds_keep) >>
      impl_tac >- (simp [opr_dis] >> mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(28w : word5, 29w : word5)`] opr_ok) >> simp []) >> simp []) >>
  qabbrev_tac `D = opr vp (28w, 29w) a` >> qabbrev_tac `B = opr vp (28w, 29w) b` >> qabbrev_tac `E = opr vp (30w, 31w) c` >>
  `pr_ok D /\ pr_ok B /\ pr_ok E /\ FST D <> A0 /\ SND D <> A0 /\ ~scratch (FST D) /\ ~scratch (SND D)` by
     (unabbrev_all_tac >> metis_tac [opr_ok]) >>
  `apart D B /\ apart D E /\ apart B E` by (unabbrev_all_tac >> metis_tac [opr_apart]) >>
  qspecl_then [`D`, `B`, `E`, `t2`, `s.regs b`, `s.regs c`] mp_tac (Q.GENL [`d`, `a`, `b`, `t`, `x`, `y`] alu_body_correct) >>
  impl_tac >- simp [] >> strip_tac >> rename1 `rv32_seq (body D B E) t2 = SOME t3` >>
  `EVERY simple (body D B E) /\ EVERY (\i. wreg i = FST D \/ wreg i = SND D \/ scratch (wreg i)) (body D B E)` by
     (qspecl_then [`D`, `B`, `E`] mp_tac (Q.GENL [`d`, `a`, `b`] alu_body_simple) >> simp []) >>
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
      `holds t3 (vp a) (alu_eval f (s.regs b) (s.regs c))` by (unabbrev_all_tac >> fs [opr_def]) >>
      asm_rewrite_tac [] >> qexistsl_tac [`C2`, `t2`] >> asm_rewrite_tac [] >>
      qpat_x_assum `kept t2 t3 _` mp_tac >> unabbrev_all_tac >> simp [opr_def] >> Cases_on `vp a` >> simp [kept_def]) >>
  `vrel vp R p s (C3, t3)` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C2`, `t2`] >> simp []) >>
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
  vrel vp R p s (C, t) /\ a < 16 /\ holds t' (opr vp (28w, 29w) a) v /\ kept t t' (opr vp (28w, 29w) a) /\ A0 IN C' ==>
  ?t''. lseq R C' (st vp a) t' = SOME t'' /\ vrel vp R p (set_r s a v) (FOLDL l3_upd C' (st vp a), t'')
Proof
  strip_tac >> `vp_ok vp` by fs [vrel_def] >> Cases_on `a < 8`
  >- (`st vp a = []` by simp [st_def] >> simp [lseq_def] >> irule vrel_res >> fs [opr_def] >>
      qexistsl_tac [`C`, `t`] >> asm_rewrite_tac [] >> qpat_x_assum `kept t t' _` mp_tac >> Cases_on `vp a` >> simp [kept_def]) >>
  `opr vp (28w, 29w) a = (28w, 29w)` by simp [opr_def] >> fs [] >>
  `vrel vp R p s (C', t')` by (irule vrel_same >> conj_tac >- simp [] >> qexistsl_tac [`C`, `t`] >>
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
  vrel vp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t'. lseq R C (un_ins body vp a b) t = SOME t' /\ vrel vp R p (set_r s a (g (s.regs b))) (FOLDL l3_upd C (un_ins body vp a b), t')
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `b`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  rename1 `lseq R C (ld vp (28w,29w) b) t = SOME t1` >>
  qabbrev_tac `C1 = FOLDL l3_upd C (ld vp (28w,29w) b)` >>
  `A0 IN C1` by (qunabbrev_tac `C1` >> irule a0_upd >> simp []) >>
  `vrel vp R p s (C1, t1)` by (irule vrel_same >> metis_tac []) >>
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
  vrel vp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t'. lseq R C (un_ins mov_code vp a b) t = SOME t' /\ vrel vp R p (set_r s a (s.regs b)) (FOLDL l3_upd C (un_ins mov_code vp a b), t')
Proof
  strip_tac >> mp_tac (Q.INST [`body` |-> `mov_code`, `g` |-> `\x. x`] un_ins_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> BETA_TAC >> conj_tac
      >- (rpt strip_tac >> drule_all mov_correct >> simp [])
      >> rpt gen_tac >> PairCases_on `d` >> PairCases_on `b'` >> simp [mov_code_def, mv_def, simple_def, wreg_def, pr_ok_def])
  >> simp []
QED

Theorem ext_ins_correct:
  vrel vp R p s (C, t) /\ a < 16 /\ b < 16 ==>
  ?t'. lseq R C (un_ins (ext_code f) vp a b) t = SOME t' /\
       vrel vp R p (set_r s a (ext_eval f (s.regs b))) (FOLDL l3_upd C (un_ins (ext_code f) vp a b), t')
Proof
  strip_tac >> mp_tac (Q.INST [`body` |-> `ext_code f`, `g` |-> `ext_eval f`] un_ins_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> conj_tac
      >- (rpt strip_tac >> drule_all ext_correct >> simp [])
      >> rpt gen_tac >> PairCases_on `d` >> PairCases_on `b'` >> Cases_on `f` >> simp [ext_code_def, mv_def, simple_def, wreg_def, pr_ok_def])
  >> simp []
QED

Theorem li_ins_correct:
  vrel vp R p s (C, t) /\ a < 16 ==>
  ?t'. lseq R C (li_ins vp a (iv : word32)) t = SOME t' /\ vrel vp R p (set_r s a (sw2sw iv)) (FOLDL l3_upd C (li_ins vp a iv), t')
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
