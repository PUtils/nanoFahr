(* Backend RV32 (docs/design/translator-rv32.md): a block of code for each pc, and what it does.

   The code is one list of instructions, img, at base. Block i is at loc i: the charge, then the instruction's code and its exit, then
   two stops, out of fuel and out of bounds. An instruction the backend does not take is refused for the whole program (prog_ok), so
   every block's instruction is one ok_ins takes, a halt, or none (Illegal). A stop puts the status's number in s1 and the pc in s2,
   and a halt's value in t3, t4, and jumps to the code that leaves, at L. A jr goes through the shared code at J, which checks the
   value and jumps through a table of jal instructions, one for each pc.

   block_correct: from vrel at block s.pc, the run reaches the block of nstep's pc in vrel, running, or L in vrel for nstep's state,
   stopped, with its stop in s1, s2 (t3, t4). *)
Theory rv32Block
Ancestors
  list rich_list machine ntl rv32Spec rv32Ops rv32L3 rv32Data rv32Check rv32Ins
Libs
  wordsLib blastLib

val _ = List.app (fn n => (Parse.temp_clear_overloads_on n; Parse.temp_overload_on (n, prim_mk_const {Thy = "rv32Spec", Name = n})))
  ["XORI", "XOR", "Store", "Shift", "SW", "SUB", "SRLI", "SRL", "SRAI", "SRA", "SLTU", "SLTIU", "SLTI", "SLT", "SLLI", "SLL", "SH",
   "SB", "REMU", "REM", "ORI", "OR", "MULHU", "MULHSU", "MULH", "MUL", "Load", "LW", "LHU", "LH", "LBU", "LB", "Jal", "DIVU",
   "Branch", "BNE", "BLTU", "BLT", "BGEU", "BGE", "BEQ", "ANDI", "AND", "ADDI", "ADD"];

Overload crun = ``RTC rv32_cstep``
Overload mfetch = ``machine$fetch``

(* ---- Positions in the code ---- *)

Definition at_def:
  at (base : word32) (h : num) = base + n2w (4 * h)
End

Theorem at_add:
  at base h + n2w (4 * k) = at base (h + k) /\ at base h + 4w = at base (h + 1)
Proof
  rewrite_tac [at_def, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB] >> simp []
QED

(* A jal at h to k. *)
Definition jrel_def:
  jrel (h : num) (k : num) : word20 = n2w (2 * k) - n2w (2 * h)
End

Theorem jal_jrel:
  h < 2 ** 18 /\ k < 2 ** 18 ==> jal_tgt (at base h) (jrel h k) = at base k
Proof
  strip_tac >>
  `!x y : word32. x <+ 0x80000w /\ y <+ 0x80000w ==> sw2sw ((w2w (w2w x - w2w y : word20) : 21 word) << 1) = 2w * x - 2w * y`
    by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspecl_then [`n2w (2 * k)`, `n2w (2 * h)`] mp_tac) >> impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w (2 * k) : word32) = n2w (2 * k) : word20 /\ w2w (n2w (2 * h) : word32) = n2w (2 * h) : word20`
    by (rewrite_tac [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >> fs []) >>
  asm_rewrite_tac [jal_tgt_def, jrel_def, at_def] >> disch_then SUBST1_TAC >>
  rewrite_tac [wordsTheory.word_mul_n2w, arithmeticTheory.MULT_ASSOC] >> simp_tac arith_ss [] >>
  rewrite_tac [wordsTheory.word_sub_def] >>
  `!a b c : word32. a + b + (c + -b) = a + c` by BBLAST_TAC >> asm_rewrite_tac []
QED

(* ---- The code as one list ---- *)

Definition sub_at_def:
  sub_at img (h : num) xs <=> ?u v. img = u ++ xs ++ v /\ LENGTH u = h
End

Theorem sub_split:
  sub_at img h (xs ++ ys) ==> sub_at img h xs /\ sub_at img (h + LENGTH xs) ys
Proof
  rw [sub_at_def]
  >- (qexistsl_tac [`u`, `ys ++ v`] >> simp [])
  >> qexistsl_tac [`u ++ xs`, `v`] >> simp []
QED

Theorem sub_len:
  sub_at img h xs ==> h + LENGTH xs <= LENGTH img
Proof
  rw [sub_at_def] >> simp []
QED

Theorem sub_piece:
  sub_at img h xs /\ TAKE (LENGTH ys) (DROP k xs) = ys /\ k + LENGTH ys <= LENGTH xs ==> sub_at img (h + k) ys
Proof
  rw [sub_at_def] >> qabbrev_tac `m = LENGTH ys` >> qpat_x_assum `TAKE _ _ = _` (SUBST_ALL_TAC o SYM) >>
  qexistsl_tac [`u ++ TAKE k xs`, `DROP m (DROP k xs) ++ v`] >>
  `!n l r. TAKE n l ++ (DROP n l ++ r) = l ++ r` by rewrite_tac [listTheory.APPEND_ASSOC, listTheory.TAKE_DROP] >>
  simp [] >> unabbrev_all_tac >> simp [] >> rewrite_tac [GSYM listTheory.APPEND_ASSOC, listTheory.TAKE_DROP]
QED

Theorem sub_piece0:
  sub_at img h xs /\ TAKE (LENGTH ys) xs = ys /\ LENGTH ys <= LENGTH xs ==> sub_at img h ys
Proof
  strip_tac >> mp_tac (Q.INST [`k` |-> `0`] sub_piece) >> simp []
QED

Theorem sub_el:
  sub_at img h xs /\ k < LENGTH xs ==> sub_at img (h + k) [EL k xs]
Proof
  strip_tac >> irule sub_piece >> qexists_tac `xs` >> simp [] >> drule rich_listTheory.DROP_EL_CONS >> simp []
QED

Definition img_ok_def:
  img_ok R m base img <=> code_at m base img /\ code_in R base (LENGTH img) /\ zone base (4 * LENGTH img) /\ LENGTH img < 2 ** 18
End

Theorem sub_code:
  img_ok R m base img /\ sub_at img h xs ==> code_at m (at base h) xs /\ code_in R (at base h) (LENGTH xs)
Proof
  rw [img_ok_def, sub_at_def] >> fs [code_at_append, at_def] >>
  qpat_x_assum `code_in _ _ _` mp_tac >> rewrite_tac [code_in_def, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  rpt strip_tac >> first_x_assum irule >> simp []
QED

Theorem sub_word:
  img_ok R m base img /\ sub_at img h [i] ==> word_at m (at base h) (rv32_enc i) /\ h < LENGTH img
Proof
  strip_tac >> drule_all sub_code >> drule sub_len >> simp [code_at_def]
QED

Theorem sub_zone:
  img_ok R m base img /\ sub_at img h xs ==> zone (at base h) (4 * LENGTH xs)
Proof
  rw [img_ok_def] >> imp_res_tac sub_len >> rewrite_tac [at_def] >> irule zone_sub >>
  qexists_tac `4 * LENGTH img` >> simp []
QED

Theorem img_at:
  img_ok R m base img /\ h <= LENGTH img ==>
  side base (at base h) /\ (1 >< 0) (at base h) = (0w : word2) /\ at base h <> 0x7FFFFFFCw /\ h < 2 ** 18 + 1
Proof
  rw [img_ok_def, zone_def, at_def] >> TRY (first_x_assum (qspec_then `4 * h` mp_tac) >> simp [] >> NO_TAC) >>
  `(1 >< 0) (base + n2w (4 * h)) = (0w : word2)` suffices_by simp [] >>
  `n2w (4 * h) = 4w * (n2w h : word32)` by simp [wordsTheory.word_mul_n2w] >> pop_assum SUBST1_TAC >>
  qpat_x_assum `(1 >< 0) base = _` mp_tac >> BBLAST_TAC
QED

(* ---- One step at a time ---- *)

Theorem jal_step:
  img_ok R t.mem base img /\ h < LENGTH img /\ k < LENGTH img /\ t.pc = at base h /\
  word_at t.mem t.pc (rv32_enc (Jal rd (jrel h k))) ==>
  rv32_cstep (C, t) (l3_upd C (Jal rd (jrel h k)), t with <| x := (wx t rd (t.pc + 4w)).x ; pc := at base k |>)
Proof
  strip_tac >> `LENGTH img < 2 ** 18` by fs [img_ok_def] >>
  `jal_tgt (at base h) (jrel h k) = at base k` by (irule jal_jrel >> fs []) >>
  `!j. j <= LENGTH img ==> side base (at base j) /\ (1 >< 0) (at base j) = (0w : word2) /\ at base j <> 0x7FFFFFFCw` by
    (rpt strip_tac >> drule img_at >> disch_then drule >> simp []) >>
  `side base (at base h) /\ at base h <> 0x7FFFFFFCw /\ side base (at base k) /\ (1 >< 0) (at base k) = (0w : word2)` by
    simp [] >>
  fs [jal_tgt_def] >> simp [rv32_cstep_def] >> qexists_tac `Jal rd (jrel h k)` >>
  simp [l3_ok_def, rv32_exec_def, jump_to_def] >>
  conj_tac >- (qpat_x_assum `word_at _ _ _` mp_tac >> asm_rewrite_tac []) >>
  irule side_nov >> qexists_tac `base` >> asm_rewrite_tac [] >> ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >> asm_rewrite_tac []
QED

Theorem img_agree:
  img_ok R m base img /\ (!x. R x ==> m' x = m x) ==> img_ok R m' base img
Proof
  rw [img_ok_def] >> irule code_at_agree >> metis_tac []
QED

(* Straight code, then a jal to k. *)
Theorem lseq_jal:
  img_ok R t.mem base img /\ sub_at img h (is ++ [Jal 0w (jrel (h + LENGTH is) k)]) /\ k < LENGTH img /\ t.pc = at base h /\
  EVERY flows is /\ lseq R C is t = SOME t1 ==>
  crun (C, t) (FOLDL l3_upd C is DELETE 0w, t1 with pc := at base k) /\ (!x. R x ==> t1.mem x = t.mem x)
Proof
  strip_tac >> drule_all sub_code >> drule_all sub_zone >> drule sub_len >>
  rewrite_tac [code_at_append, listTheory.LENGTH_APPEND, listTheory.LENGTH] >> rpt (disch_then strip_assume_tac) >>
  `!x. R x ==> t1.mem x = t.mem x` by metis_tac [lseq_out] >> asm_rewrite_tac [] >>
  `code_in R t.pc (LENGTH is)` by (fs [code_in_def] >> rpt strip_tac >> first_x_assum irule >> simp []) >>
  `pc_ok t.pc (LENGTH is)` by (irule zone_pc_ok >> irule zone_mono >> qexists_tac `4 * (LENGTH is + SUC 0)` >> fs []) >>
  `crun (C, t) (FOLDL l3_upd C is, t1) /\ t1.pc = t.pc + n2w (4 * LENGTH is)` by
    (mp_tac (Q.INST [`t'` |-> `t1`] lseq_crun) >> fs []) >>
  irule relationTheory.RTC_RTC >> qexists_tac `(FOLDL l3_upd C is, t1)` >> asm_rewrite_tac [] >> irule relationTheory.RTC_SINGLE >>
  `img_ok R t1.mem base img` by (irule img_agree >> qexists_tac `t.mem` >> simp []) >>
  `t1.pc = at base (h + LENGTH is)` by asm_rewrite_tac [at_add] >>
  `code_at t1.mem (at base h + n2w (4 * LENGTH is)) [Jal 0w (jrel (h + LENGTH is) k)]` by
    (irule code_at_agree >> qexistsl_tac [`R`, `t.mem`] >> asm_rewrite_tac [] >>
     qpat_x_assum `code_in R (at base h) _` (strip_assume_tac o MATCH_MP code_in_append) >> fs []) >>
  `word_at t1.mem t1.pc (rv32_enc (Jal 0w (jrel (h + LENGTH is) k)))` by
    (qpat_x_assum `code_at t1.mem _ _` mp_tac >> qpat_x_assum `t1.pc = at _ _` SUBST1_TAC >> rewrite_tac [code_at_def, at_add]) >>
  `FOLDL l3_upd C is DELETE 0w = l3_upd (FOLDL l3_upd C is) (Jal 0w (jrel (h + LENGTH is) k))` by
    simp [l3_upd_def, canon_out_def, wreg_def] >>
  `t1 with pc := at base k = t1 with <|x := (wx t1 0w (t1.pc + 4w)).x; pc := at base k|>` by simp [wx_def, rv32_component_equality] >>
  ONCE_ASM_REWRITE_TAC [] >> irule jal_step >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`R`, `img`] >> asm_rewrite_tac [] >>
  qpat_x_assum `h + _ <= _` mp_tac >> simp_tac arith_ss []
QED

(* ---- Stops ---- *)

(* The status's number, as vm.pnk's stat_code. *)
Definition st_num_def:
  st_num Running = 0n /\ st_num (Halted v) = 1 /\ st_num (Trapped BadPc) = 2 /\ st_num (Trapped Illegal) = 3 /\
  st_num (Trapped MemFault) = 4 /\ st_num (Trapped DivZero) = 5 /\ st_num (Trapped BadCap) = 6 /\ st_num OutOfFuel = 7 /\
  st_num (Trapped IoTooLarge) = 8 /\ st_num (Trapped HostFault) = 9
End

Definition stop_pre_def:
  stop_pre (c : num) (i : num) = OpImm ADDI S1 0w (n2w c) :: li32_code S2 (n2w i)
End

(* At h: the status's number c in s1, the pc i in s2, and on to L. *)
Definition stop_code_def:
  stop_code c i h L = stop_pre c i ++ [Jal 0w (jrel (h + 3) L)]
End

Theorem imm_small[local]:
  c < 2048 ==> sw2sw (n2w c : word12) = n2w c : word32
Proof
  strip_tac >>
  `(n2w c : word12 = i2w (&c)) /\ ((n2w c : word32) = i2w (&c))` by (rw [integer_wordTheory.i2w_def] >> simp []) >>
  asm_rewrite_tac [] >> irule integer_wordTheory.sw2sw_i2w >>
  simp [integer_wordTheory.INT_MAX_def, integer_wordTheory.INT_MIN_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def] >>
  intLib.ARITH_TAC
QED

Theorem stop_pre_run[local]:
  c < 2048 ==> ?t1. rv32_seq (stop_pre c i) t = SOME t1 /\ rx t1 S1 = n2w c /\ rx t1 S2 = n2w i /\ t1.mem = t.mem /\
    !r. r <> S1 /\ r <> S2 ==> rx t1 r = rx t r
Proof
  strip_tac >>
  simp [stop_pre_def, li32_code_def, rv32_seq_def, rv32_exec_def, wx_def, rx_def, iop_eval_def, combinTheory.APPLY_UPDATE_THM,
        imm_small] >>
  qspec_tac (`n2w i : word32`, `w`) >> BBLAST_TAC
QED

Theorem stop_correct:
  vrel vp kp R p s (C, t) /\ c < 2048 /\ img_ok R t.mem base img /\ sub_at img h (stop_code c i h L) /\ L < LENGTH img /\
  t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ vrel vp kp R p s (C', t') /\ t'.pc = at base L /\
          rx t' S1 = n2w c /\ rx t' S2 = n2w i /\ rx t' T3 = rx t T3 /\ rx t' T4 = rx t T4
Proof
  strip_tac >> drule stop_pre_run >> disch_then (qspecl_then [`t`, `i`] (qx_choose_then `t1` strip_assume_tac)) >>
  `EVERY simple (stop_pre c i) /\ EVERY (\i. wreg i <> A0) (stop_pre c i) /\ LENGTH (stop_pre c i) = 3` by
    simp [stop_pre_def, li32_code_def, simple_def, wreg_def] >>
  `lseq R C (stop_pre c i) t = SOME t1` by simp [lseq_simple] >>
  mp_tac (Q.INST [`is` |-> `stop_pre c i`, `k` |-> `L`] lseq_jal) >> impl_tac
  >- (asm_rewrite_tac [GSYM stop_code_def] >> irule simple_flows >> asm_rewrite_tac []) >>
  strip_tac >> qexistsl_tac [`FOLDL l3_upd C (stop_pre c i) DELETE 0w`, `t1 with pc := at base L`] >> asm_rewrite_tac [] >>
  simp [rx_def] >> conj_tac
  >- (irule vrel_same >> conj_tac >- (simp [] >> irule a0_upd >> fs [vrel_def]) >> qexistsl_tac [`C`, `t`] >>
      asm_rewrite_tac [] >> simp [same_vm_def, rx_def] >> rpt strip_tac >> first_x_assum (qspec_then `r` mp_tac) >>
      fs [scratch_def, rx_def]) >>
  rpt conj_tac
  >- (qpat_x_assum `rx t1 1w = _` mp_tac >> simp [rx_def])
  >- (qpat_x_assum `rx t1 5w = _` mp_tac >> simp [rx_def])
  >- (qpat_x_assum `!r. r <> _ /\ _ ==> _` (qspec_then `28w` mp_tac) >> simp [rx_def])
  >> qpat_x_assum `!r. r <> _ /\ _ ==> _` (qspec_then `29w` mp_tac) >> simp [rx_def]
QED

(* ---- A VM register's value in t3, t4 ---- *)

Definition pick_def:
  pick vp a = ld vp (T3, T4) a ++ [mv T3 (FST (opr vp (T3, T4) a)); mv T4 (SND (opr vp (T3, T4) a))]
End

Theorem ld_flows4[local]:
  EVERY flows (ld vp (T3, T4) j) /\ EVERY (\i. wreg i <> A0) (ld vp (T3, T4) j)
Proof
  rw [ld_def] >> simp [spill_ld_code_def, flows_def, plain_def, wreg_def]
QED

Theorem pick_correct:
  vrel vp kp R p s (C, t) /\ a < 16 ==>
  ?t1. lseq R C (pick vp a) t = SOME t1 /\ vrel vp kp R p s (FOLDL l3_upd C (pick vp a), t1) /\
       rx t1 T3 = (31 >< 0) (s.regs a) /\ rx t1 T4 = (63 >< 32) (s.regs a) /\
       EVERY flows (pick vp a) /\ EVERY (\i. wreg i <> A0) (pick vp a)
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `a`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  `pr_ok (opr vp (28w, 29w) a) /\ SND (opr vp (28w, 29w) a) <> 28w` by
    (rw [opr_def] >> fs [vp_ok_def] >> TRY (simp [pr_ok_def] >> NO_TAC) >> first_x_assum (qspec_then `a` mp_tac) >>
     Cases_on `vp a` >> simp [fixed_def]) >>
  Cases_on `opr vp (28w, 29w) a` >> fs [holds_def, pr_ok_def] >>
  qexists_tac `wx (wx t1 28w (rx t1 q)) 29w (rx t1 r)` >>
  simp [pick_def, lseq_append, ld_flows4, lseq_def, mv_def, l3_ok_def, wr_out_def, rv32_exec_def, iop_eval_def, flows_def,
        plain_def, wreg_def] >>
  simp [wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >> fs [rx_def] >>
  irule vrel_same >> conj_tac
  >- (rewrite_tac [rich_listTheory.FOLDL_APPEND] >> simp [l3_upd_def, canon_out_def, wreg_def] >> irule a0_upd >>
      simp [ld_flows4])
  >> qexistsl_tac [`C`, `t`] >> fs [same_vm_def, rx_def, combinTheory.APPLY_UPDATE_THM]
QED

(* Straight code anywhere in the image. *)
Theorem lseq_at:
  img_ok R t.mem base img /\ sub_at img h is /\ t.pc = at base h /\ EVERY flows is /\ lseq R C is t = SOME t1 ==>
  crun (C, t) (FOLDL l3_upd C is, t1) /\ t1.pc = at base (h + LENGTH is) /\ (!x. R x ==> t1.mem x = t.mem x) /\
  img_ok R t1.mem base img
Proof
  strip_tac >> drule_all sub_code >> drule_all sub_zone >> rpt (disch_then strip_assume_tac) >>
  `pc_ok t.pc (LENGTH is)` by (irule zone_pc_ok >> fs []) >>
  `crun (C, t) (FOLDL l3_upd C is, t1) /\ t1.pc = t.pc + n2w (4 * LENGTH is) /\ !x. R x ==> t1.mem x = t.mem x` by
    (mp_tac (Q.INST [`t'` |-> `t1`] lseq_crun) >> fs []) >>
  asm_rewrite_tac [at_add] >> irule img_agree >> qexists_tac `t.mem` >> simp []
QED

Definition halt_code_def:
  halt_code vp a i h L = pick vp a ++ stop_code 1 i (h + LENGTH (pick vp a)) L
End

Theorem halt_correct:
  vrel vp kp R p s (C, t) /\ a < 16 /\ img_ok R t.mem base img /\ sub_at img h (halt_code vp a i h L) /\ L < LENGTH img /\
  t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ vrel vp kp R p s (C', t') /\ t'.pc = at base L /\
          rx t' S1 = 1w /\ rx t' S2 = n2w i /\ rx t' T3 = (31 >< 0) (s.regs a) /\ rx t' T4 = (63 >< 32) (s.regs a)
Proof
  rewrite_tac [halt_code_def] >> strip_tac >> drule_all pick_correct >> strip_tac >> drule sub_split >> strip_tac >>
  mp_tac (Q.INST [`is` |-> `pick vp a`] lseq_at) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  mp_tac (Q.INST [`C` |-> `FOLDL l3_upd C (pick vp a)`, `t` |-> `t1`, `c` |-> `1`, `h` |-> `h + LENGTH (pick vp a)`] stop_correct) >>
  impl_tac >- simp [] >> strip_tac >>
  qexistsl_tac [`C'`, `t'`] >> asm_rewrite_tac [] >> conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(FOLDL l3_upd C (pick vp a), t1)` >> asm_rewrite_tac [])
  >> rpt strip_tac >> res_tac >> asm_rewrite_tac []
QED

(* A conditional branch over a jal to k. *)
Theorem skip_at:
  img_ok R t.mem base img /\ sub_at img h (skip_jal f a b (jrel (h + 1) k)) /\ k < LENGTH img /\ t.pc = at base h ==>
  crun (C, t) (C DELETE 0w, t with pc := if bop_eval f (rx t a) (rx t b) then at base (h + 2) else at base k)
Proof
  strip_tac >> drule_all sub_code >> drule_all sub_zone >> drule sub_len >> simp [skip_jal_def] >>
  rpt (disch_then strip_assume_tac) >>
  `LENGTH img < 2 ** 18` by fs [img_ok_def] >>
  `!j. j <= LENGTH img ==> side base (at base j) /\ (1 >< 0) (at base j) = (0w : word2)` by
    (rpt strip_tac >> drule img_at >> disch_then drule >> simp []) >>
  `jal_tgt (at base (h + 1)) (jrel (h + 1) k) = at base k` by (irule jal_jrel >> fs []) >>
  `t.pc + 8w = at base (h + 2) /\ t.pc + 4w = at base (h + 1)` by
    (asm_rewrite_tac [GSYM at_add] >> rewrite_tac [at_def, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> simp []) >>
  mp_tac (Q.INST [`d` |-> `jrel (h + 1) k`] skip_jal_correct) >> impl_tac
  >- (asm_rewrite_tac [skip_jal_def] >> rpt conj_tac
      >- (irule zone_pc_ok >> fs [])
      >- (irule side_nov >> qexists_tac `base` >> `at base h + 8w = at base (h + 2)` by metis_tac [] >> asm_rewrite_tac [] >> fs [])
      >- (irule side_nov >> qexists_tac `base` >>
          `at base (h + 1) + sw2sw ((w2w (jrel (h + 1) k) : 21 word) << 1) = at base k` by fs [jal_tgt_def] >>
          asm_rewrite_tac [] >> fs [])
      >- fs []
      >> fs []) >>
  qpat_x_assum `t.pc + 8w = _` (fn th => rewrite_tac [th]) >> qpat_x_assum `t.pc + 4w = _` (fn th => rewrite_tac [th]) >>
  asm_rewrite_tac []
QED

(* ---- jr ---- *)

(* The shared code at J: the value in t3, t4 and the pc in s2. A high word that is not 0, or a low word at or above n, is the BadPc
   stop at J + 12; else the jal at J + 7 puts J + 8's address in s3, and the jalr goes to the table's jal for the low word, at
   J + 14 on. *)
Definition jump_code_def:
  jump_code n loc J L =
    skip_jal BEQ T4 0w (jrel (J + 1) (J + 12)) ++ (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]) ++
    skip_jal BNE S1 0w (jrel (J + 6) (J + 12)) ++ [Jal S3 (jrel (J + 7) (J + 8))] ++
    [Shift SLLI S4 T3 2w; Op ADD S4 S4 S3; Shift SRAI S4 S4 0w] ++ [Jalr 0w S4 24w] ++
    ([OpImm ADDI S1 0w 2w] ++ [Jal 0w (jrel (J + 13) L)]) ++
    GENLIST (\j. Jal 0w (jrel (J + 14 + j) (loc j))) n
End


Theorem jalr_step:
  img_ok R t.mem base img /\ h < LENGTH img /\ k < LENGTH img /\ m <= LENGTH img /\ t.pc = at base h /\
  word_at t.mem t.pc (rv32_enc (Jalr 0w r off)) /\ r IN C /\ rx t r = at base m /\ at base m + sw2sw off = at base k ==>
  rv32_cstep (C, t) (C DELETE 0w, t with pc := at base k)
Proof
  strip_tac >> `LENGTH img < 2 ** 18` by fs [img_ok_def] >>
  `!j. j <= LENGTH img ==> side base (at base j) /\ (1 >< 0) (at base j) = (0w : word2) /\ at base j <> 0x7FFFFFFCw` by
    (rpt strip_tac >> drule img_at >> disch_then drule >> simp []) >>
  `at base k && ~1w = at base k` by
    (`(1 >< 0) (at base k) = (0w : word2)` by fs [] >> pop_assum mp_tac >> BBLAST_TAC) >>
  simp [rv32_cstep_def] >> qexists_tac `Jalr 0w r off` >>
  simp [l3_ok_def, rv32_exec_def, jump_to_def, l3_upd_def, canon_out_def, wreg_def, wx_def] >> rpt conj_tac
  >- (qpat_x_assum `word_at _ _ _` mp_tac >> asm_rewrite_tac [])
  >- (irule side_nov >> qexists_tac `base` >> fs [])
  >> fs [rv32_component_equality]
QED

Theorem same_jal:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\ sub_at img h (is ++ [Jal 0w (jrel (h + LENGTH is) k)]) /\ k < LENGTH img /\
  t.pc = at base h /\ EVERY simple is /\ EVERY (\i. wreg i <> A0) is /\ rv32_seq is t = SOME t1 /\ same_vm t t1 ==>
  crun (C, t) (FOLDL l3_upd C is DELETE 0w, t1 with pc := at base k) /\ (!x. R x ==> t1.mem x = t.mem x) /\
  vrel vp kp R p s (FOLDL l3_upd C is DELETE 0w, t1 with pc := at base k)
Proof
  strip_tac >> `lseq R C is t = SOME t1` by simp [lseq_simple] >>
  mp_tac lseq_jal >> impl_tac >- (simp [] >> irule simple_flows >> simp []) >> strip_tac >> asm_rewrite_tac [] >>
  irule vrel_same >> conj_tac >- (simp [] >> irule a0_upd >> fs [vrel_def]) >>
  qexistsl_tac [`C`, `t`] >> fs [same_vm_def, rx_def]
QED

Theorem bad_correct:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\
  sub_at img h ([OpImm ADDI S1 0w 2w] ++ [Jal 0w (jrel (h + LENGTH [OpImm ADDI S1 0w 2w]) L)]) /\ L < LENGTH img /\
  t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ vrel vp kp R p s (C', t') /\ t'.pc = at base L /\
          rx t' S1 = 2w /\ rx t' S2 = rx t S2
Proof
  strip_tac >> mp_tac (Q.INST [`is` |-> `[OpImm ADDI S1 0w 2w]`, `k` |-> `L`, `t1` |-> `wx t S1 2w`] same_jal) >>
  impl_tac >- (simp [simple_def, wreg_def, rv32_seq_def, rv32_exec_def, iop_eval_def, rx_def] >>
               simp [same_vm_def, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM, scratch_def] >> rw [] >> fs []) >>
  strip_tac >> qexistsl_tac [`FOLDL l3_upd C [OpImm ADDI S1 0w 2w] DELETE 0w`, `wx t S1 2w with pc := at base L`] >>
  asm_rewrite_tac [] >> simp [wx_def, rx_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem lsl2[local]:
  !w : word32. w << 2 = n2w (4 * w2n w)
Proof
  Cases >> simp [wordsTheory.word_lsl_n2w]
QED

Theorem li32_eq[local]:
  !w : word32. sw2sw ((11 >< 0) w : word12) + w2w ((31 >< 12) (w + -1w * sw2sw ((11 >< 0) w : word12)) : word20) << 12 = w
Proof
  BBLAST_TAC
QED

val piece_tac = irule sub_piece >> qexists_tac `jump_code n loc J L` >> simp [jump_code_def, skip_jal_def, li32_code_def];

Theorem jump_correct:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\ sub_at img J (jump_code n loc J L) /\ L < LENGTH img /\
  (!j. j < n ==> loc j < LENGTH img) /\ t.pc = at base J ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ vrel vp kp R p s (C', t') /\ rx t' S2 = rx t S2 /\
    if rx t T4 = 0w /\ w2n (rx t T3) < n then t'.pc = at base (loc (w2n (rx t T3)))
    else t'.pc = at base L /\ rx t' S1 = 2w
Proof
  strip_tac >>
  `J + (14 + n) <= LENGTH img` by (imp_res_tac sub_len >> fs [jump_code_def, skip_jal_def, li32_code_def, arithmeticTheory.ADD1]) >>
  `sub_at img J (skip_jal BEQ T4 0w (jrel (J + 1) (J + 12)))` by
    (irule sub_piece0 >> qexists_tac `jump_code n loc J L` >> simp [jump_code_def, skip_jal_def, li32_code_def]) >>
  `sub_at img (J + 2) (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1])` by piece_tac >>
  `sub_at img (J + 5) (skip_jal BNE S1 0w (jrel (J + 5 + 1) (J + 12)))` by piece_tac >>
  `sub_at img (J + 7) [Jal S3 (jrel (J + 7) (J + 8))]` by piece_tac >>
  `sub_at img (J + 8) [Shift SLLI S4 T3 2w; Op ADD S4 S4 S3; Shift SRAI S4 S4 0w]` by piece_tac >>
  `sub_at img (J + 11) [Jalr 0w S4 24w]` by piece_tac >>
  `sub_at img (J + 12) ([OpImm ADDI S1 0w 2w] ++ [Jal 0w (jrel (J + 12 + LENGTH [OpImm ADDI S1 0w 2w]) L)])` by piece_tac >>
  `!j. j < n ==> sub_at img (J + 14 + j) [Jal 0w (jrel (J + 14 + j) (loc j))]` by
    (rpt strip_tac >>
     `sub_at img (J + 14) (GENLIST (\j. Jal 0w (jrel (J + 14 + j) (loc j))) n)` by piece_tac >>
     drule sub_el >> disch_then (qspec_then `j` mp_tac) >> simp []) >>
  (* the high word *)
  mp_tac (Q.INST [`h` |-> `J`, `f` |-> `BEQ`, `a` |-> `T4`, `b` |-> `0w`, `k` |-> `J + 12`] skip_at) >> impl_tac >- fs [] >>
  simp [bop_eval_def] >> `rx t 0w = 0w` by simp [rx_def] >> asm_rewrite_tac [] >> strip_tac >>
  `!t1 C1. same_vm t t1 /\ A0 IN C1 ==> vrel vp kp R p s (C1, t1)` by (rpt strip_tac >> irule vrel_same >> metis_tac []) >>
  `A0 IN C DELETE 0w` by fs [vrel_def] >>
  reverse (Cases_on `rx t T4 = 0w`) >> fs []
  >- (mp_tac (Q.INST [`C` |-> `C DELETE 0w`, `t` |-> `t with pc := at base (J + 12)`, `h` |-> `J + 12`] bad_correct) >>
      impl_tac >- (simp [same_vm_def, rx_def] >> irule img_agree >> qexists_tac `t.mem` >> simp []) >>
      strip_tac >> qexistsl_tac [`C'`, `t'`] >> fs [rx_def] >> irule relationTheory.RTC_RTC >> metis_tac []) >>
  (* the low word against n *)
  qabbrev_tac `t2 = t with pc := at base (J + 2)` >>
  `?t3. rv32_seq (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]) t2 = SOME t3 /\ t3.mem = t.mem /\
        rx t3 S1 = (if rx t T3 <+ n2w n then 1w else 0w) /\ !r. r <> S1 ==> rx t3 r = rx t r` by
    (unabbrev_all_tac >> simp [li32_code_def, rv32_seq_def, rv32_exec_def, iop_eval_def, rop_eval_def, wx_def, rx_def,
                               combinTheory.APPLY_UPDATE_THM, li32_eq]) >>
  `LENGTH img < 2 ** 18` by fs [img_ok_def] >>
  `(rx t T3 <+ n2w n <=> w2n (rx t T3) < n)` by (simp [wordsTheory.WORD_LO] >> fs []) >>
  `img_ok R t2.mem base img /\ t2.pc = at base (J + 2)` by simp [Abbr `t2`] >>
  qabbrev_tac `is3 = li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]` >>
  `EVERY simple is3 /\ EVERY (\i. wreg i <> A0) is3 /\ LENGTH is3 = 3` by simp [Abbr `is3`, li32_code_def, simple_def, wreg_def] >>
  `lseq R (C DELETE 0w) is3 t2 = SOME t3` by simp [lseq_simple] >>
  mp_tac (Q.INST [`C` |-> `C DELETE 0w`, `t` |-> `t2`, `t1` |-> `t3`, `is` |-> `is3`, `h` |-> `J + 2`] lseq_at) >>
  impl_tac >- (simp [] >> irule simple_flows >> simp []) >> strip_tac >>
  qabbrev_tac `C3 = FOLDL l3_upd (C DELETE 0w) is3` >>
  `A0 IN C3` by (simp [Abbr `C3`] >> irule a0_upd >> simp []) >>
  mp_tac (Q.INST [`C` |-> `C3`, `t` |-> `t3`, `h` |-> `J + 5`, `f` |-> `BNE`, `a` |-> `S1`, `b` |-> `0w`, `k` |-> `J + 12`] skip_at) >>
  impl_tac >- fs [] >> simp [bop_eval_def] >> `rx t3 0w = 0w` by simp [rx_def] >> asm_rewrite_tac [] >> strip_tac >>
  `same_vm t t3` by (fs [same_vm_def] >> rpt strip_tac >> first_x_assum irule >> fs [scratch_def]) >>
  `crun (C, t) (C3, t3)` by (irule relationTheory.RTC_RTC >> qexists_tac `(C DELETE 0w, t2)` >> fs [Abbr `t2`]) >>
  reverse (Cases_on `w2n (rx t T3) < n`) >> fs []
  >- (mp_tac (Q.INST [`C` |-> `C3 DELETE 0w`, `t` |-> `t3 with pc := at base (J + 12)`, `h` |-> `J + 12`] bad_correct) >>
      impl_tac >- (simp [] >> qpat_x_assum `!t1 C1. _` irule >> fs [same_vm_def, rx_def]) >>
      strip_tac >> qexistsl_tac [`C'`, `t'`] >> asm_rewrite_tac [] >> rpt conj_tac
      >- (irule relationTheory.RTC_RTC >> qexists_tac `(C3, t3)` >> asm_rewrite_tac [] >>
          irule relationTheory.RTC_RTC >> qexists_tac `(C3 DELETE 0w, t3 with pc := at base (J + 12))` >> asm_rewrite_tac [])
      >- (rpt strip_tac >> res_tac >> fs [] >> simp [Abbr `t2`])
      >> fs [rx_def] >> qpat_x_assum `!r. r <> 1w ==> _` (qspec_then `5w` mp_tac) >> simp [rx_def]) >>
  (* the jal that links: s3 := J + 8 *)
  qabbrev_tac `t4 = t3 with pc := at base (J + 7)` >> qabbrev_tac `C4 = C3 DELETE 0w` >>
  `img_ok R t4.mem base img /\ t4.pc = at base (J + 7)` by fs [Abbr `t4`] >>
  `word_at t4.mem (at base (J + 7)) (rv32_enc (Jal S3 (jrel (J + 7) (J + 8)))) /\ J + 7 < LENGTH img` by
    (irule sub_word >> asm_rewrite_tac [] >> qexists_tac `R` >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`C` |-> `C4`, `t` |-> `t4`, `h` |-> `J + 7`, `k` |-> `J + 8`, `rd` |-> `S3`] jal_step) >>
  impl_tac >- fs [] >> strip_tac >>
  qabbrev_tac `t5 = t4 with <|x := (wx t4 S3 (t4.pc + 4w)).x; pc := at base (J + 8)|>` >>
  `rx t5 S3 = at base (J + 8) /\ (!r. r <> S3 ==> rx t5 r = rx t4 r) /\ t5.mem = t4.mem /\ t5.pc = at base (J + 8)` by
    simp [Abbr `t5`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM, at_add] >>
  (* s4 := J + 8 + the low word *)
  qabbrev_tac `C5 = l3_upd C4 (Jal S3 (jrel (J + 7) (J + 8)))` >>
  qabbrev_tac `is8 = [Shift SLLI S4 T3 2w; Op ADD S4 S4 S3; Shift SRAI S4 S4 0w]` >>
  `EVERY simple is8 /\ EVERY (\i. wreg i <> A0) is8 /\ LENGTH is8 = 3` by simp [Abbr `is8`, simple_def, wreg_def] >>
  `?t6. rv32_seq is8 t5 = SOME t6 /\ t6.mem = t5.mem /\ rx t6 S4 = at base (J + 8 + w2n (rx t T3)) /\
        !r. r <> S4 ==> rx t6 r = rx t5 r` by
    (simp [Abbr `is8`, rv32_seq_def, rv32_exec_def, shop_eval_def, rop_eval_def, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >>
     `t5.x 6w = at base (J + 8)` by (qpat_x_assum `rx t5 6w = _` mp_tac >> simp [rx_def]) >>
     `t4.x 28w = t.x 28w` by (simp [Abbr `t4`] >> qpat_x_assum `!r. r <> 1w ==> _` (qspec_then `28w` mp_tac) >> simp [rx_def]) >>
     asm_rewrite_tac [lsl2, at_add] >> simp []) >>
  `lseq R C5 is8 t5 = SOME t6` by simp [lseq_simple] >>
  `img_ok R t5.mem base img` by fs [] >>
  mp_tac (Q.INST [`C` |-> `C5`, `t` |-> `t5`, `t1` |-> `t6`, `is` |-> `is8`, `h` |-> `J + 8`] lseq_at) >>
  impl_tac >- (fs [] >> simp [Abbr `is8`, flows_def, plain_def]) >> strip_tac >>
  qabbrev_tac `C6 = FOLDL l3_upd C5 is8` >>
  `S4 IN C6 /\ A0 IN C6` by simp [Abbr `C6`, Abbr `is8`, Abbr `C5`, Abbr `C4`, l3_upd_def, canon_out_def, wreg_def] >>
  (* the jalr to the table *)
  qabbrev_tac `lo = w2n (rx t T3)` >>
  `word_at t6.mem (at base (J + 11)) (rv32_enc (Jalr 0w S4 24w)) /\ J + 11 < LENGTH img` by
    (irule sub_word >> asm_rewrite_tac [] >> qexists_tac `R` >> asm_rewrite_tac []) >>
  `at base (J + 8 + lo) + sw2sw (24w : word12) = at base (J + 14 + lo)` by
    (`sw2sw (24w : word12) = 24w : word32` by EVAL_TAC >> asm_rewrite_tac [] >>
     `(24w : word32) = n2w (4 * 6)` by simp [] >> asm_rewrite_tac [at_add] >> simp []) >>
  mp_tac (Q.INST [`C` |-> `C6`, `t` |-> `t6`, `h` |-> `J + 11`, `k` |-> `J + 14 + lo`, `m` |-> `J + 8 + lo`, `r` |-> `S4`,
                  `off` |-> `24w`] jalr_step) >>
  impl_tac
  >- (`t6.pc = at base (J + 11)` by
        (qpat_x_assum `t6.pc = _` mp_tac >> qpat_x_assum `LENGTH is8 = 3` (fn th => rewrite_tac [th]) >> simp_tac arith_ss []) >>
      `J + 14 + lo < LENGTH img /\ J + 8 + lo <= LENGTH img` by
        (qpat_x_assum `lo < n` mp_tac >> qpat_x_assum `J + (n + 14) <= LENGTH img` mp_tac >> simp_tac arith_ss []) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_x_assum `t6.pc = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  (* the table's jal *)
  qabbrev_tac `t7 = t6 with pc := at base (J + 14 + lo)` >>
  `J + 14 + lo = J + (lo + 14)` by simp [] >>
  `sub_at img (J + (lo + 14)) [Jal 0w (jrel (J + (lo + 14)) (loc lo))]` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `loc lo < LENGTH img` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `img_ok R t7.mem base img /\ t7.pc = at base (J + (lo + 14))` by (qunabbrev_tac `t7` >> asm_rewrite_tac [] >> simp []) >>
  `word_at t7.mem (at base (J + (lo + 14))) (rv32_enc (Jal 0w (jrel (J + (lo + 14)) (loc lo)))) /\ J + (lo + 14) < LENGTH img` by
    (irule sub_word >> asm_rewrite_tac [] >> qexists_tac `R` >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`C` |-> `C6 DELETE (0w : word5)`, `t` |-> `t7`, `h` |-> `J + (lo + 14)`, `k` |-> `(loc : num -> num) lo`,
                  `rd` |-> `0w : word5`] jal_step) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_x_assum `t7.pc = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qabbrev_tac `t8 = t7 with <|x := (wx t7 0w (t7.pc + 4w)).x; pc := at base (loc lo)|>` >>
  `t8.mem = t.mem` by (qunabbrev_tac `t8` >> qunabbrev_tac `t7` >> simp [] >> qunabbrev_tac `t4` >> simp [] >> first_assum ACCEPT_TAC) >>
  `!r. r <> 1w /\ r <> 6w /\ r <> 7w ==> rx t8 r = rx t r` by
    (rpt strip_tac >>
     `rx t8 r = rx t6 r` by
       (simp [Abbr `t8`, Abbr `t7`, rx_def, wx_def] >> qpat_x_assum `!r. r <> 7w ==> _` (qspec_then `r` mp_tac) >>
        qpat_x_assum `!r. r <> 6w ==> _` (qspec_then `r` mp_tac) >> simp [rx_def]) >>
     `rx t4 r = rx t3 r` by (simp [Abbr `t4`, rx_def] >> qpat_x_assum `!r. r <> 1w ==> _` (qspec_then `r` mp_tac) >> simp [rx_def]) >>
     qpat_x_assum `!r. r <> 7w ==> _` (qspec_then `r` mp_tac) >> qpat_x_assum `!r. r <> 6w ==> _` (qspec_then `r` mp_tac) >>
     qpat_x_assum `!r. r <> 1w ==> _` (qspec_then `r` mp_tac) >> asm_rewrite_tac [] >> rpt strip_tac >> asm_rewrite_tac []) >>
  qexistsl_tac [`l3_upd (C6 DELETE 0w) (Jal 0w (jrel (J + (lo + 14)) (loc lo)))`, `t8`] >> rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(C3,t3)` >> conj_tac >- first_assum ACCEPT_TAC >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C4,t4)` >> conj_tac >- first_assum ACCEPT_TAC >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C5,t5)` >> conj_tac >- (irule relationTheory.RTC_SINGLE >> first_assum ACCEPT_TAC) >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C6,t6)` >> conj_tac >- first_assum ACCEPT_TAC >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C6 DELETE 0w,t7)` >> conj_tac >- (irule relationTheory.RTC_SINGLE >> first_assum ACCEPT_TAC) >>
      irule relationTheory.RTC_SINGLE >> first_assum ACCEPT_TAC)
  >- asm_rewrite_tac []
  >- (qpat_x_assum `!t1 C1. _` irule >> conj_tac >- simp [l3_upd_def, canon_out_def, wreg_def] >>
      rw [same_vm_def] >> first_x_assum irule >> fs [scratch_def])
  >- (first_x_assum irule >> simp [])
  >> simp [Abbr `t8`]
QED

(* ---- Where a block's run ends ---- *)

(* At the block of the state's pc, running; or at L, stopped, with the stop in s1, s2 (and t3, t4). *)
Definition arrive_def:
  arrive vp kp R p base loc L s (C, t) <=>
    vrel vp kp R p s (C, t) /\
    if s.stat = Running then s.pc < p.code_len /\ t.pc = at base (loc s.pc)
    else t.pc = at base L /\ rx t S1 = n2w (st_num s.stat) /\ rx t S2 = n2w s.pc /\
         !v. s.stat = Halted v ==> rx t T3 = (31 >< 0) v /\ rx t T4 = (63 >< 32) v
End

Theorem vrel_ps:
  vrel vp kp R p (s with <| pc := a ; stat := b |>) (C, t) <=> vrel vp kp R p s (C, t)
Proof
  simp [vrel_def]
QED

Theorem vrel_frame:
  vrel vp kp R p s (C, t) /\ A0 IN C' /\ t'.mem = t.mem /\ (!r. ~scratch r /\ r <> T3 /\ r <> T4 /\ r <> T5 /\ r <> T6 ==> rx t' r = rx t r) ==>
  vrel vp kp R p s (C', t')
Proof
  strip_tac >> irule vrel_same >> asm_rewrite_tac [] >> qexistsl_tac [`C`, `t`] >> asm_rewrite_tac [same_vm_def] >>
  rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac []
QED

Theorem pair_zero:
  ((31 >< 0) (v : word64) = (0w : word32) /\ (63 >< 32) v = (0w : word32)) <=> v = 0w
Proof
  BBLAST_TAC
QED

Theorem pair_lo:
  (63 >< 32) (v : word64) = (0w : word32) ==> w2n ((31 >< 0) v : word32) = w2n v
Proof
  strip_tac >> `v = w2w ((31 >< 0) v : word32)` by (pop_assum mp_tac >> BBLAST_TAC) >>
  qpat_x_assum `v = _` (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th)))) >> simp [wordsTheory.w2n_w2w]
QED

Theorem pair_lt:
  n < 2 ** 32 ==> (w2n (v : word64) < n <=> (63 >< 32) v = (0w : word32) /\ w2n ((31 >< 0) v : word32) < n)
Proof
  strip_tac >> Cases_on `(63 >< 32) v = (0w : word32)` >> simp [pair_lo] >>
  `~(v <+ 0x100000000w)` by (pop_assum mp_tac >> BBLAST_TAC) >> fs [wordsTheory.WORD_LO]
QED

(* ---- The exits ---- *)

Theorem goto_exit:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\ sub_at img h [Jal 0w (jrel h k)] /\ k < LENGTH img /\ t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ vrel vp kp R p s (C', t') /\ t'.pc = at base k
Proof
  strip_tac >> mp_tac (Q.INST [`is` |-> `[]`, `t1` |-> `t`] same_jal) >> impl_tac >- fs [rv32_seq_def, same_vm_def] >>
  strip_tac >> qexistsl_tac [`FOLDL l3_upd C [] DELETE 0w`, `t with pc := at base k`] >> fs []
QED

(* ld, then the or of the two halves in s1. *)
Theorem or_pair[local]:
  vrel vp kp R p s (C, t) /\ a < 16 ==>
  ?t1. lseq R C (ld vp (T3, T4) a ++ [Op OR S1 (SND (opr vp (T3, T4) a)) (FST (opr vp (T3, T4) a))]) t = SOME t1 /\
       (rx t1 S1 = 0w <=> s.regs a = 0w) /\ same_vm t t1 /\
       EVERY flows (ld vp (T3, T4) a ++ [Op OR S1 (SND (opr vp (T3, T4) a)) (FST (opr vp (T3, T4) a))]) /\
       EVERY (\i. wreg i <> A0) (ld vp (T3, T4) a ++ [Op OR S1 (SND (opr vp (T3, T4) a)) (FST (opr vp (T3, T4) a))])
Proof
  strip_tac >> `vp_ok vp /\ A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`j` |-> `a`, `q` |-> `(28w, 29w)`] ld_correct) >> impl_tac >- simp [pr_ok_def, opq_def] >> strip_tac >>
  `pr_ok (opr vp (28w, 29w) a)` by
    (rw [opr_def] >> fs [vp_ok_def] >> TRY (simp [pr_ok_def] >> NO_TAC) >> first_x_assum (qspec_then `a` mp_tac) >>
     Cases_on `vp a` >> simp [fixed_def]) >>
  Cases_on `opr vp (28w, 29w) a` >> fs [holds_def, pr_ok_def] >>
  qexists_tac `wx t1 1w (rx t1 r || rx t1 q)` >>
  simp [lseq_append, ld_flows4, lseq_def, l3_ok_def, wr_out_def, rv32_exec_def, rop_eval_def, flows_def, plain_def, wreg_def] >>
  simp [wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >> fs [rx_def] >> rpt conj_tac
  >- (simp [GSYM pair_zero] >> BBLAST_TAC)
  >> fs [same_vm_def, rx_def, combinTheory.APPLY_UPDATE_THM, scratch_def] >> rw [] >> fs []
QED

(* The bnz: the register's value is 0, or not. *)
Theorem branch_exit:
  vrel vp kp R p s (C, t) /\ a < 16 /\ img_ok R t.mem base img /\
  sub_at img h (ld vp (T3, T4) a ++ branch_code (opr vp (T3, T4) a) (jrel (h + LENGTH (ld vp (T3, T4) a) + 2) k1)
                                                                    (jrel (h + LENGTH (ld vp (T3, T4) a) + 3) k2)) /\
  k1 < LENGTH img /\ k2 < LENGTH img /\ t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ vrel vp kp R p s (C', t') /\
          t'.pc = at base (if s.regs a = 0w then k2 else k1)
Proof
  strip_tac >> drule_all or_pair >> strip_tac >>
  qabbrev_tac `m = LENGTH (ld vp (T3, T4) a)` >>
  qabbrev_tac `is1 = ld vp (T3, T4) a ++ [Op OR S1 (SND (opr vp (T3, T4) a)) (FST (opr vp (T3, T4) a))]` >>
  `LENGTH is1 = m + 1` by simp [Abbr `is1`, Abbr `m`] >>
  `sub_at img h (is1 ++ (skip_jal BEQ S1 0w (jrel (h + (m + 1) + 1) k1) ++ [Jal 0w (jrel (h + (m + 3)) k2)]))` by
    (`h + (m + 1) + 1 = h + m + 2 /\ h + (m + 3) = h + m + 3` by simp [] >> asm_rewrite_tac [] >>
     qunabbrev_tac `is1` >> Cases_on `opr vp (T3, T4) a` >> qpat_x_assum `sub_at img h (ld _ _ _ ++ branch_code _ _ _)` mp_tac >>
     asm_rewrite_tac [branch_code_def, skip_jal_def, GSYM listTheory.APPEND_ASSOC, listTheory.APPEND, pairTheory.FST, pairTheory.SND]) >>
  drule sub_split >> asm_rewrite_tac [] >> strip_tac >> drule sub_split >> rewrite_tac [skip_jal_def, listTheory.LENGTH] >> strip_tac >>
  `sub_at img (h + (m + 1)) (skip_jal BEQ S1 0w (jrel (h + (m + 1) + 1) k1))` by asm_rewrite_tac [skip_jal_def] >>
  `sub_at img (h + (m + 3)) [Jal 0w (jrel (h + (m + 3)) k2)]` by
    (qpat_x_assum `sub_at img (h + (m + 1) + _) _` mp_tac >> simp_tac arith_ss []) >>
  `A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`is` |-> `is1`] lseq_at) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `C1 = FOLDL l3_upd C is1` >> `A0 IN C1` by (qunabbrev_tac `C1` >> irule a0_upd >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`C` |-> `C1`, `t` |-> `t1`, `h` |-> `h + (m + 1)`, `f` |-> `BEQ`, `a` |-> `S1`, `b` |-> `0w`, `k` |-> `k1`] skip_at) >>
  impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  `rx t1 0w = 0w` by simp [rx_def] >> `h + (m + 1) + 2 = h + (m + 3)` by simp [] >> asm_rewrite_tac [bop_eval_def] >> strip_tac >>
  `t1.mem = t.mem` by fs [same_vm_def] >>
  reverse (Cases_on `s.regs a = 0w`) >> fs []
  >- (qexistsl_tac [`C1 DELETE 0w`, `t1 with pc := at base k1`] >> rpt conj_tac
      >- (irule relationTheory.RTC_RTC >> qexists_tac `(C1, t1)` >> asm_rewrite_tac [])
      >- simp []
      >- (irule vrel_same >> simp [] >> qexistsl_tac [`C`, `t`] >> fs [same_vm_def, rx_def])
      >> simp []) >>
  qabbrev_tac `t2 = t1 with pc := at base (h + (m + 3))` >>
  `img_ok R t2.mem base img /\ t2.pc = at base (h + (m + 3))` by simp [Abbr `t2`] >>
  `word_at t2.mem (at base (h + (m + 3))) (rv32_enc (Jal 0w (jrel (h + (m + 3)) k2))) /\ h + (m + 3) < LENGTH img` by
    (irule sub_word >> asm_rewrite_tac [] >> qexists_tac `R` >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`C` |-> `C1 DELETE (0w : word5)`, `t` |-> `t2`, `h` |-> `h + (m + 3)`, `k` |-> `k2`, `rd` |-> `0w : word5`] jal_step) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_x_assum `t2.pc = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qexistsl_tac [`l3_upd (C1 DELETE 0w) (Jal 0w (jrel (h + (m + 3)) k2))`,
                `t2 with <|x := (wx t2 0w (t2.pc + 4w)).x; pc := at base k2|>`] >> rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(C1, t1)` >> conj_tac >- first_assum ACCEPT_TAC >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C1 DELETE 0w, t2)` >> conj_tac >- first_assum ACCEPT_TAC >>
      irule relationTheory.RTC_SINGLE >> first_assum ACCEPT_TAC)
  >- simp [Abbr `t2`]
  >- (irule vrel_same >> simp [l3_upd_def, canon_out_def, wreg_def] >> qexistsl_tac [`C`, `t`] >>
      fs [Abbr `t2`, same_vm_def, rx_def, wx_def, combinTheory.APPLY_UPDATE_THM])
  >> simp []
QED

(* The jr: the register's halves in t3, t4, the pc in s2, and on to the jump table. *)
Definition jr_code_def:
  jr_code vp a i h J = pick vp a ++ li32_code S2 (n2w i) ++ [Jal 0w (jrel (h + (LENGTH (pick vp a) + 2)) J)]
End

Theorem li32_run[local]:
  ?t1. rv32_seq (li32_code r w) t = SOME t1 /\ rx t1 r = (if r = 0w then 0w else w) /\ t1.mem = t.mem /\
       !q. q <> r ==> rx t1 q = rx t q
Proof
  simp [li32_code_def, rv32_seq_def, rv32_exec_def, iop_eval_def, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM, li32_eq] >>
  rw [] >> gs [combinTheory.APPLY_UPDATE_THM] >> BBLAST_TAC
QED

Theorem jr_exit:
  vrel vp kp R p s (C, t) /\ a < 16 /\ img_ok R t.mem base img /\ sub_at img h (jr_code vp a i h J) /\
  sub_at img J (jump_code n loc J L) /\ L < LENGTH img /\ (!j. j < n ==> loc j < LENGTH img) /\ t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ vrel vp kp R p s (C', t') /\ rx t' S2 = n2w i /\
    if w2n (s.regs a) < n then t'.pc = at base (loc (w2n (s.regs a)))
    else t'.pc = at base L /\ rx t' S1 = 2w
Proof
  strip_tac >> drule_all pick_correct >> strip_tac >>
  qspecl_then [`S2`, `n2w i`, `t1`] strip_assume_tac (Q.GENL [`r`, `w`, `t`] li32_run) >> rename1 `rv32_seq _ t1 = SOME t2` >>
  fs [] >>
  `J + (14 + n) <= LENGTH img /\ LENGTH img < 2 ** 18` by
    (fs [img_ok_def] >> qpat_x_assum `sub_at img J _` mp_tac >> rpt (pop_assum kall_tac) >> strip_tac >> imp_res_tac sub_len >>
     fs [jump_code_def, skip_jal_def, li32_code_def, arithmeticTheory.ADD1]) >>
  `n < 2 ** 32` by fs [] >>
  qabbrev_tac `is = pick vp a ++ li32_code S2 (n2w i)` >>
  `LENGTH is = LENGTH (pick vp a) + 2` by simp [Abbr `is`, li32_code_def] >>
  `EVERY flows is /\ EVERY (\i. wreg i <> A0) is` by
    (simp [Abbr `is`, li32_code_def, flows_def, plain_def, wreg_def] >> fs []) >>
  `lseq R C is t = SOME t2` by
    (simp [Abbr `is`, lseq_append] >> qpat_x_assum `rv32_seq _ t1 = _` (SUBST1_TAC o SYM) >> irule lseq_simple >>
     simp [li32_code_def, simple_def]) >>
  mp_tac (Q.INST [`k` |-> `J`, `t1` |-> `t2`] lseq_jal) >> impl_tac
  >- (asm_rewrite_tac [] >> rpt conj_tac
      >- (qpat_x_assum `sub_at img h (jr_code _ _ _ _ _)` mp_tac >> simp [jr_code_def, Abbr `is`])
      >> fs []) >>
  strip_tac >> `A0 IN C` by fs [vrel_def] >>
  `vrel vp kp R p s (FOLDL l3_upd C is DELETE 0w, t2 with pc := at base J)` by
    (irule vrel_same >> simp [] >> conj_tac >- (irule a0_upd >> asm_rewrite_tac []) >>
     qexistsl_tac [`FOLDL l3_upd C (pick vp a)`, `t1`] >> fs [same_vm_def, rx_def, scratch_def] >> rw [] >>
     first_x_assum (qspec_then `r` mp_tac) >> simp [rx_def]) >>
  `!x. R x ==> t2.mem x = t.mem x` by first_assum ACCEPT_TAC >>
  `img_ok R (t2 with pc := at base J).mem base img` by
    (simp [] >> irule img_agree >> qexists_tac `t.mem` >> conj_tac
     >- (rpt strip_tac >> qpat_x_assum `t2.mem = t1.mem` (SUBST_ALL_TAC o SYM) >> res_tac)
     >> first_assum ACCEPT_TAC) >>
  `rx t2 T3 = (31 >< 0) (s.regs a) /\ rx t2 T4 = (63 >< 32) (s.regs a)` by
    (qpat_x_assum `!q. q <> 5w ==> _` (fn th => simp [th])) >>
  mp_tac (Q.INST [`C` |-> `FOLDL l3_upd C is DELETE 0w`, `t` |-> `t2 with pc := at base J`] jump_correct) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp []) >>
  disch_then (qx_choosel_then [`C3`, `t3`] strip_assume_tac) >>
  qexistsl_tac [`C3`, `t3`] >> rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(FOLDL l3_upd C is DELETE 0w, t2 with pc := at base J)` >> asm_rewrite_tac [])
  >- (rpt strip_tac >> res_tac >> fs [])
  >- asm_rewrite_tac []
  >- fs [rx_def]
  >> qspecl_then [`n`, `s.regs a`] mp_tac (Q.GENL [`n`, `v`] pair_lt) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [rx_def]) >> qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >>
  simp [rx_def] >> Cases_on `(63 >< 32) (s.regs a) = (0w : word32) /\ w2n ((31 >< 0) (s.regs a) : word32) < n` >>
  asm_rewrite_tac [] >> simp [pair_lo, rx_def]
QED

(* Each exit, at h; the jr through the table at J, every stop on to L. *)
Definition exit_code_def:
  exit_code vp loc J L h x =
    case x of
    | XGoto u _ => [Jal 0w (jrel h (loc u))]
    | XBranch a u1 u2 _ =>
        ld vp (T3, T4) a ++ branch_code (opr vp (T3, T4) a) (jrel (h + LENGTH (ld vp (T3, T4) a) + 2) (loc u1))
                                                            (jrel (h + LENGTH (ld vp (T3, T4) a) + 3) (loc u2))
    | XJump a i => jr_code vp a i h J
    | XHalt a i => halt_code vp a i h L
    | XTrap tr i => stop_code (st_num (Trapped tr)) i h L
End

Definition exit_ok_def:
  exit_ok n x <=>
    case x of
    | XGoto u _ => u < n
    | XBranch a u1 u2 _ => a < 16 /\ u1 < n /\ u2 < n
    | XJump a _ => a < 16
    | XHalt a _ => a < 16
    | XTrap _ _ => T
End

Theorem st_num_lt[local]:
  st_num (Trapped tr) < 2048
Proof
  Cases_on `tr` >> simp [st_num_def]
QED

Theorem exit_correct:
  vrel vp kp R p s (C, t) /\ exit_ok p.code_len xt /\ img_ok R t.mem base img /\ sub_at img h (exit_code vp loc J L h xt) /\
  sub_at img J (jump_code p.code_len loc J L) /\ L < LENGTH img /\ (!j. j < p.code_len ==> loc j < LENGTH img) /\
  t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\ arrive vp kp R p base loc L (nexit_eval p s xt) (C', t')
Proof
  Cases_on `xt` >> simp [exit_ok_def, exit_code_def, nexit_eval_def, jump_def, stop_def] >> strip_tac
  >- (mp_tac (Q.INST [`k` |-> `(loc : num -> num) n`] goto_exit) >> impl_tac >- fs [] >> strip_tac >>
      qexistsl_tac [`C'`, `t'`] >> simp [arrive_def, vrel_ps])
  >- (mp_tac (Q.INST [`a` |-> `n`, `k1` |-> `(loc : num -> num) n0`, `k2` |-> `(loc : num -> num) n1`] branch_exit) >> impl_tac >- fs [] >> strip_tac >>
      qexistsl_tac [`C'`, `t'`] >> Cases_on `s.regs n = 0w` >> fs [arrive_def, vrel_ps])
  >- (mp_tac (Q.INST [`a` |-> `n`, `i` |-> `n0`, `n` |-> `p.code_len`] jr_exit) >> impl_tac >- fs [] >> strip_tac >>
      qexistsl_tac [`C'`, `t'`] >> Cases_on `w2n (s.regs n) < p.code_len` >> fs [arrive_def, vrel_ps, st_num_def])
  >- (mp_tac (Q.INST [`a` |-> `n`, `i` |-> `n0`] halt_correct) >> impl_tac >- fs [] >> strip_tac >>
      qexistsl_tac [`C'`, `t'`] >> fs [arrive_def, vrel_ps, st_num_def])
  >> mp_tac (Q.INST [`c` |-> `st_num (Trapped t')`, `i` |-> `n`] stop_correct) >> impl_tac >- fs [st_num_lt] >> strip_tac >>
  qexistsl_tac [`C'`, `t''`] >> fs [arrive_def, vrel_ps]
QED

(* ---- One block ---- *)

(* The body at h: the instruction's code, then its exit; the memory fault stop is g instructions from the instruction's code. *)
Definition body_def:
  body vp loc J L p i h =
    case mfetch p i of
    | NONE => exit_code vp loc J L h (XTrap Illegal i)
    | SOME ins =>
        let m = LENGTH (ins_code vp 0 i ins) ; x = SND (tr_instr i ins) in
        ins_code vp (m + LENGTH (exit_code vp loc J L (h + m) x) + 4) i ins ++ exit_code vp loc J L (h + m) x
End

(* Block i at h: the charge, the body, the out of fuel stop, the memory fault stop. *)
Definition block_code_def:
  block_code vp loc J L p i h =
    let b = body vp loc J L p i (h + 8) in
    charge_code 1 (jrel (h + 4) (h + 8 + LENGTH b)) ++ b ++
    stop_code 7 i (h + 8 + LENGTH b) L ++ stop_code 4 i (h + 8 + LENGTH b + 4) L
End

Definition prog_ok_def:
  prog_ok p <=>
    8 <= p.mem_size /\
    !i ins. i < p.code_len /\ mfetch p i = SOME ins ==> (?a. ins = Halt a /\ a < 16) \/ ok_ins p.code_len i ins
End

(* Every block at its place, the jump table at J, the stop's hand-over at L. *)
Definition laid_def:
  laid vp p img loc J L <=>
    (!i. i < p.code_len ==> sub_at img (loc i) (block_code vp loc J L p i (loc i))) /\
    sub_at img J (jump_code p.code_len loc J L) /\ L < LENGTH img
End

Theorem side_tr:
  side x a /\ side x b ==> side a b
Proof
  rw [side_def] >> metis_tac []
QED

Theorem ins_len:
  LENGTH (ins_code vp g i ins) = LENGTH (ins_code vp 0 i ins)
Proof
  Cases_on `ins` >> simp [ins_code_def, load_ins_def, store_ins_def, bounds_code_def, skip_jal_def]
QED

Theorem ok_exit:
  ok_ins n i ins ==> exit_ok n (SND (tr_instr i ins))
Proof
  Cases_on `ins` >> simp [ok_ins_def, tr_instr_def, exit_ok_def]
QED

Theorem laid_loc:
  laid vp p img loc J L /\ j < p.code_len ==> loc j < LENGTH img
Proof
  rw [laid_def] >> res_tac >> imp_res_tac sub_len >> fs [block_code_def, charge_code_def, skip_jal_def]
QED

(* The charge of 1 at h: out of fuel, on to k. *)
Theorem charge_at:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\ sub_at img h (charge_code 1 (jrel (h + 4) k)) /\ k < LENGTH img /\
  t.pc = at base h ==>
  ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\
    if s.fuel < 1 then vrel vp kp R p s (C', t') /\ t'.pc = at base k
    else vrel vp kp R p (s with fuel := s.fuel - 1) (C', t') /\ t'.pc = at base (h + 8)
Proof
  strip_tac >> drule_all sub_code >> drule_all sub_zone >> drule sub_len >>
  `LENGTH (charge_code 1 (jrel (h + 4) k)) = 8` by simp [charge_code_def, skip_jal_def] >>
  asm_rewrite_tac [] >> rpt (disch_then strip_assume_tac) >>
  `LENGTH img < 2 ** 18` by fs [img_ok_def] >>
  `at base h + 16w = at base (h + 4) /\ at base h + 32w = at base (h + 8)` by
    (`(16w : word32) = n2w (4 * 4) /\ (32w : word32) = n2w (4 * 8)` by simp [] >> asm_rewrite_tac [at_add]) >>
  `jal_tgt (at base (h + 4)) (jrel (h + 4) k) = at base k` by (irule jal_jrel >> fs []) >>
  `side base (at base h) /\ side base (at base k) /\ (1 >< 0) (at base k) = (0w : word2)` by
    (rpt conj_tac >> TRY (drule img_at >> disch_then (qspec_then `h` mp_tac) >> simp [] >> NO_TAC) >>
     drule img_at >> disch_then (qspec_then `k` mp_tac) >> simp []) >>
  mp_tac (Q.INST [`n` |-> `1`, `d` |-> `jrel (h + 4) k`] charge_ins_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> fs [] >> irule side_tr >> qexists_tac `base` >> asm_rewrite_tac []) >>
  strip_tac >> qexistsl_tac [`C'`, `t'`] >> Cases_on `s.fuel < 1` >> fs []
QED

Theorem tr_block_eq[local]:
  tr_block p i = (NCharge 1 i :: (case mfetch p i of NONE => [] | SOME ins => FST (tr_instr i ins)),
                  case mfetch p i of NONE => XTrap Illegal i | SOME ins => SND (tr_instr i ins))
Proof
  rw [tr_block_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def] >> Cases_on `tr_instr i x` >> simp []
QED

Theorem nstep_run[local]:
  s.stat = Running /\ s.pc < p.code_len /\ tr_block p s.pc = (NCharge 1 s.pc :: ops, x) ==>
  nstep fo host p (translate p) s w =
    if s.fuel < 1 then (stop s s.pc OutOfFuel, w)
    else case nops_eval fo host p ops (s with fuel := s.fuel - 1) w of
         | (INL s', w') => (nexit_eval p s' x, w')
         | (INR s', w') => (s', w')
Proof
  rw [nstep_def, translate_def, nops_eval_def, nop_eval_def]
QED

Theorem nstep_blk[local]:
  s.stat = Running /\ s.pc < p.code_len ==>
  nstep fo host p (translate p) s (w : 'w) =
    if s.fuel < 1 then (stop s s.pc OutOfFuel, w)
    else case nops_eval fo host p (case mfetch p s.pc of NONE => [] | SOME ins => FST (tr_instr s.pc ins))
                        (s with fuel := s.fuel - 1) w of
         | (INL s', w') => (nexit_eval p s' (case mfetch p s.pc of NONE => XTrap Illegal s.pc | SOME ins => SND (tr_instr s.pc ins)), w')
         | (INR s', w') => (s', w')
Proof
  strip_tac >> irule nstep_run >> simp [tr_block_eq]
QED

(* One block: from its place, to the next block's place, or to L with the stop. *)
Theorem block_correct:
  vrel vp kp R p s (C, t) /\ s.stat = Running /\ s.pc < p.code_len /\ prog_ok p /\ img_ok R t.mem base img /\
  laid vp p img loc J L /\ t.pc = at base (loc s.pc) ==>
  ?C' t' s'. nstep fo host p (translate p) s (w : 'w) = (s', w) /\ crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\
             arrive vp kp R p base loc L s' (C', t')
Proof
  strip_tac >> drule_all nstep_blk >> disch_then assume_tac >>
  `(!j. j < p.code_len ==> loc j < LENGTH img) /\ sub_at img (loc s.pc) (block_code vp loc J L p s.pc (loc s.pc)) /\
   sub_at img J (jump_code p.code_len loc J L) /\ L < LENGTH img` by
    (conj_tac >- metis_tac [laid_loc] >> fs [laid_def]) >>
  qabbrev_tac `i = s.pc` >> qabbrev_tac `h = loc i` >>
  qpat_x_assum `sub_at img h (block_code _ _ _ _ _ _ _)` (mp_tac o SIMP_RULE std_ss [block_code_def, LET_THM]) >>
  qabbrev_tac `b = body vp loc J L p i (h + 8)` >>
  `LENGTH (charge_code 1 (jrel (h + 4) (h + 8 + LENGTH b))) = 8 /\ !c j h' L'. LENGTH (stop_code c j h' L') = 4` by
    simp [charge_code_def, skip_jal_def, stop_code_def, stop_pre_def, li32_code_def] >>
  rewrite_tac [GSYM listTheory.APPEND_ASSOC] >> strip_tac >>
  drule sub_split >> asm_rewrite_tac [] >> strip_tac >>
  drule sub_split >> strip_tac >> drule sub_split >> asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `nb = LENGTH b` >>
  `LENGTH img < 2 ** 18` by fs [img_ok_def] >>
  `h + 8 + nb + 8 <= LENGTH img` by
    (qpat_x_assum `sub_at img (h + 8 + nb + 4) _` (mp_tac o MATCH_MP sub_len) >> asm_rewrite_tac [] >> simp []) >>
  mp_tac (Q.INST [`k` |-> `h + 8 + nb`] charge_at) >> impl_tac >- fs [] >>
  disch_then (qx_choosel_then [`C1`, `t1`] strip_assume_tac) >>
  `img_ok R t1.mem base img` by (irule img_agree >> qexists_tac `t.mem` >> asm_rewrite_tac []) >>
  Cases_on `s.fuel < 1` >> fs []
  >- (mp_tac (Q.INST [`C` |-> `C1`, `t` |-> `t1`, `c` |-> `7`, `h` |-> `h + 8 + nb`] stop_correct) >> impl_tac >- fs [] >>
      strip_tac >> qexistsl_tac [`C'`, `t'`] >> rpt conj_tac
      >- (irule relationTheory.RTC_RTC >> metis_tac [])
      >- (rpt strip_tac >> res_tac >> fs [])
      >> fs [arrive_def, stop_def, vrel_ps, st_num_def]) >>
  qabbrev_tac `s1 = s with fuel := s.fuel - 1` >>
  `8 <= p.mem_size` by fs [prog_ok_def] >>
  `!C2 t2. crun (C1, t1) (C2, t2) /\ (!x. R x ==> t2.mem x = t1.mem x) ==>
           crun (C, t) (C2, t2) /\ !x. R x ==> t2.mem x = t.mem x` by
    (rpt gen_tac >> strip_tac >> conj_tac >- (irule relationTheory.RTC_RTC >> metis_tac []) >> rpt strip_tac >> res_tac >> fs []) >>
  Cases_on `mfetch p i` >> simp []
  >- (`b = exit_code vp loc J L (h + 8) (XTrap Illegal i)` by (unabbrev_all_tac >> simp [body_def]) >>
      mp_tac (Q.INST [`C` |-> `C1`, `t` |-> `t1`, `s` |-> `s1`, `h` |-> `h + 8`, `xt` |-> `XTrap Illegal i`] exit_correct) >>
      impl_tac >- fs [exit_ok_def] >> strip_tac >>
      qexistsl_tac [`C'`, `t'`, `nexit_eval p s1 (XTrap Illegal i)`] >> simp [nops_eval_def] >> metis_tac []) >>
  rename1 `mfetch p i = SOME ins` >>
  `(?a. ins = Halt a /\ a < 16) \/ ok_ins p.code_len i ins` by (fs [prog_ok_def] >> first_x_assum irule >> fs []) >>
  pop_assum strip_assume_tac
  >- (`b = exit_code vp loc J L (h + 8) (XHalt a i)` by (unabbrev_all_tac >> simp [body_def, ins_code_def, tr_instr_def]) >>
      mp_tac (Q.INST [`C` |-> `C1`, `t` |-> `t1`, `s` |-> `s1`, `h` |-> `h + 8`, `xt` |-> `XHalt a i`] exit_correct) >>
      impl_tac >- fs [exit_ok_def] >> strip_tac >>
      qexistsl_tac [`C'`, `t'`, `nexit_eval p s1 (XHalt a i)`] >> simp [nops_eval_def, tr_instr_def] >> metis_tac []) >>
  qabbrev_tac `m = LENGTH (ins_code vp 0 i ins)` >> qabbrev_tac `xt = SND (tr_instr i ins)` >>
  qabbrev_tac `g = m + LENGTH (exit_code vp loc J L (h + 8 + m) xt) + 4` >>
  `b = ins_code vp g i ins ++ exit_code vp loc J L (h + 8 + m) xt` by (unabbrev_all_tac >> simp [body_def]) >>
  `LENGTH (ins_code vp g i ins) = m` by simp [Abbr `m`, Once ins_len] >>
  `nb = m + LENGTH (exit_code vp loc J L (h + 8 + m) xt) /\ g = nb + 4` by
    (qunabbrev_tac `nb` >> qunabbrev_tac `g` >> asm_rewrite_tac [listTheory.LENGTH_APPEND] >> simp []) >>
  `sub_at img (h + 8) (ins_code vp g i ins) /\ sub_at img (h + 8 + m) (exit_code vp loc J L (h + 8 + m) xt)` by
    (qpat_x_assum `sub_at img (h + 8) b` mp_tac >> qpat_x_assum `b = _` (fn th => rewrite_tac [th]) >> strip_tac >>
     drule sub_split >> qpat_x_assum `LENGTH (ins_code _ _ _ _) = m` (fn th => rewrite_tac [th]) >> simp []) >>
  `zone (at base (h + 8)) (4 * g)` by
    (qpat_x_assum `sub_at img (h + 8) (_ ++ _ ++ _)`
       (fn th => qpat_assum `img_ok R t.mem base img` (fn ith => mp_tac (MATCH_MP sub_zone (CONJ ith th)))) >>
     rewrite_tac [listTheory.LENGTH_APPEND] >> qpat_assum `!c j h' L'. _` (fn th => rewrite_tac [th]) >>
     strip_tac >> irule zone_mono >> qexists_tac `4 * (LENGTH b + 4 + 4)` >> asm_rewrite_tac [] >>
     qpat_x_assum `g = nb + 4` (fn th => rewrite_tac [th]) >> simp [Abbr `nb`]) >>
  `code_at t1.mem (at base (h + 8)) (ins_code vp g i ins) /\ code_in R (at base (h + 8)) (LENGTH (ins_code vp g i ins))` by
    (irule sub_code >> qexists_tac `img` >> asm_rewrite_tac []) >>
  mp_tac (INST_TYPE [alpha |-> ``:'w``] (Q.INST [`C` |-> `C1`, `t` |-> `t1`, `s` |-> `s1`, `n` |-> `p.code_len`] ins_correct)) >>
  impl_tac
  >- (qpat_assum `t1.pc = _` (fn th => rewrite_tac [th]) >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qpat_assum `LENGTH (ins_code _ _ _ _) = m` (fn th => rewrite_tac [th]) >> qpat_assum `g = _` (fn th => rewrite_tac [th]) >>
          qpat_assum `nb = _` (fn th => rewrite_tac [th]) >> simp_tac arith_ss [])
      >> qpat_assum `g = _` (fn th => rewrite_tac [th]) >> qpat_assum `h + (nb + 16) <= _` mp_tac >>
      qpat_assum `LENGTH img < _` mp_tac >> simp_tac arith_ss []) >>
  strip_tac >>
  qpat_x_assum `ins_post _ _ _ _ _ _ _ _ _ _ _ _ _ _` (qx_choosel_then [`C2`, `t2`] strip_assume_tac o REWRITE_RULE [ins_post_def]) >>
  `crun (C, t) (C2, t2) /\ !x. R x ==> t2.mem x = t.mem x` by (first_x_assum irule >> asm_rewrite_tac []) >>
  `img_ok R t2.mem base img` by (irule img_agree >> qexists_tac `t.mem` >> asm_rewrite_tac [])
  >- (`t2.pc = at base (h + 8 + m)` by
        (qpat_x_assum `t2.pc = _` (fn th => rewrite_tac [th]) >> qpat_assum `t1.pc = _` (fn th => rewrite_tac [th]) >>
         qpat_assum `LENGTH (ins_code _ _ _ _) = m` (fn th => rewrite_tac [th]) >> rewrite_tac [at_add]) >>
      `exit_ok p.code_len xt` by (qunabbrev_tac `xt` >> irule ok_exit >> first_assum ACCEPT_TAC) >>
      mp_tac (Q.INST [`C` |-> `C2`, `t` |-> `t2`, `s` |-> `s1'`, `h` |-> `h + 8 + m`] exit_correct) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >> strip_tac >>
      qexistsl_tac [`C'`, `t'`, `nexit_eval p s1' xt`] >> asm_rewrite_tac [] >> simp [] >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C2, t2)` >> asm_rewrite_tac [])
  >> `t2.pc = at base (h + (nb + 12))` by
       (qpat_x_assum `t2.pc = _` (fn th => rewrite_tac [th]) >> qpat_assum `t1.pc = _` (fn th => rewrite_tac [th]) >>
        qpat_assum `g = _` (fn th => rewrite_tac [th]) >> rewrite_tac [at_add] >> simp_tac arith_ss []) >>
  mp_tac (Q.INST [`C` |-> `C2`, `t` |-> `t2`, `s` |-> `s1`, `c` |-> `4`, `h` |-> `h + (nb + 12)`] stop_correct) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp []) >> strip_tac >>
  qexistsl_tac [`C'`, `t'`, `stop s1 i (Trapped MemFault)`] >> asm_rewrite_tac [] >> simp [arrive_def, stop_def, vrel_ps, st_num_def] >>
  irule relationTheory.RTC_RTC >> qexists_tac `(C2, t2)` >> asm_rewrite_tac []
QED
