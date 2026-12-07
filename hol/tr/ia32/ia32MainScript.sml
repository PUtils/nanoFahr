(* NTL to IA-32 (docs/design/translator-ia32.md): the whole function, and what a call of it does.

   body p is the code after the entry: the shared code at 0 (res, the jr table's jump jp at 42, the hand-over hp at 57 and its call
   at 68, the return at 81), then the block of every pc from 92, laid end to end (loc). The jr table follows the leave code.

   inv_at is what holds at res, on the abstract state: the VM's registers, memory, pc and fuel where the control block at k says
   (vm_at), the limits, code base and step address on the stack at sp, the jr table, and the layout (lay): the control block, the
   instance, the stack and the table apart. body_run: from res, with the machine running, the code runs one or more NTL steps
   to the call of the step, with inv_at kept and nothing written but the control block's pc and fuel and the instance. *)
Theory ia32Main
Ancestors
  words list rich_list machine theorems ntl ia32Ins ia32Ops ia32Data ia32Check ia32Block ia32Func ia32Step ia32Run
Libs
  wordsLib blastLib

val len_rw = [bytes_def, enc_length, listTheory.FLAT, listTheory.MAP, listTheory.LENGTH_APPEND, jmp_to_def, jcc_to_def];

Theorem block_len:
  LENGTH (bytes (block loc hp jp p h i)) = LENGTH (bytes (block (K 0) 0 0 p 0 i))
Proof
  simp [block_def] >> BasicProvers.EVERY_CASE_TAC >> simp [LET_THM, bytes_append] >>
  once_rewrite_tac [ins_len] >> once_rewrite_tac [exit_len] >>
  simp [stub_def, hand_code_def, refund_code_def, charge_code_def, bytes_append] >>
  Cases_on `SND (tr_instr i x)` >> simp (exit_code_def :: len_rw)
QED

Definition blen_def:
  blen p i = LENGTH (bytes (block (K 0) 0 0 p 0 i))
End
Definition loc_def:
  loc p i = 92 + SUM (GENLIST (blen p) i)
End
Definition blocks_def:
  blocks p = FLAT (GENLIST (\i. block (loc p) 57 42 p (loc p i) i) p.code_len)
End
Definition shared_def:
  shared p = res_code 0 p.code_len (loc p p.code_len) 68 ++ jp_code (loc p p.code_len + 11) ++ hp_code ++ call_code ++
             ret_code 0 81
End
Definition body_def:
  body p = shared p ++ blocks p
End

Theorem bytes_flat:
  !l. bytes (FLAT l) = FLAT (MAP bytes l)
Proof
  Induct >> fs [bytes_append] >> simp [bytes_def]
QED

Theorem gen_bytes:
  !n. LENGTH (bytes (FLAT (GENLIST (\i. block (loc p) 57 42 p (loc p i) i) n))) = SUM (GENLIST (blen p) n)
Proof
  Induct >> simp [listTheory.GENLIST, bytes_flat, listTheory.MAP_SNOC, rich_listTheory.FLAT_SNOC, listTheory.SUM_SNOC] >>
  fs [bytes_flat] >> simp [blen_def, Once block_len]
QED
Theorem shared_len:
  LENGTH (bytes (shared p)) = 92
Proof
  simp [shared_def, res_code_def, jp_code_def, hp_code_def, call_code_def, ret_code_def, bytes_def, enc_length, jmp_to_def,
        jcc_to_def]
QED

Theorem body_len:
  LENGTH (bytes (body p)) = loc p p.code_len
Proof
  simp [body_def, bytes_append, shared_len, blocks_def, gen_bytes] >> simp [loc_def]
QED

Theorem block_at:
  i < p.code_len ==> code_has (body p) (loc p i) (block (loc p) 57 42 p (loc p i) i)
Proof
  strip_tac >> `?r. p.code_len = SUC r + i` by (qexists_tac `p.code_len - (i + 1)` >> decide_tac) >>
  rewrite_tac [code_has_def, body_def, blocks_def] >> asm_rewrite_tac [] >>
  rewrite_tac [listTheory.GENLIST_APPEND, rich_listTheory.FLAT_APPEND, listTheory.GENLIST_CONS, listTheory.FLAT] >>
  qexistsl_tac [`shared p ++ FLAT (GENLIST (\i. block (loc p) 57 42 p (loc p i) i) i)`,
                `FLAT (GENLIST ((\t. block (loc p) 57 42 p (loc p (t + i)) (t + i)) o SUC) r)`] >>
  conj_tac >- simp [] >>
  simp_tac std_ss [bytes_append, listTheory.LENGTH_APPEND, shared_len, gen_bytes] >> simp [loc_def]
QED

val sh_rw = [res_code_def, jp_code_def, hp_code_def, call_code_def, ret_code_def, bytes_def, enc_length, jmp_to_def, jcc_to_def];

Theorem shared_at:
  code_has (body p) 0 (res_code 0 p.code_len (loc p p.code_len) 68) /\
  code_has (body p) 42 (jp_code (loc p p.code_len + 11)) /\ code_has (body p) 57 hp_code /\
  code_has (body p) 68 call_code /\ code_has (body p) 81 (ret_code 0 81)
Proof
  qabbrev_tac `R = res_code 0 p.code_len (loc p p.code_len) 68` >> qabbrev_tac `J = jp_code (loc p p.code_len + 11)` >>
  `LENGTH (bytes R) = 42 /\ LENGTH (bytes J) = 15 /\ LENGTH (bytes hp_code) = 11 /\ LENGTH (bytes call_code) = 13`
    by simp ([Abbr `R`, Abbr `J`] @ sh_rw) >>
  rewrite_tac [code_has_def, body_def, shared_def] >> asm_rewrite_tac [] >> rpt conj_tac
  >- (qexistsl_tac [`[]`, `J ++ hp_code ++ call_code ++ ret_code 0 81 ++ blocks p`] >> simp [bytes_def])
  >- (qexistsl_tac [`R`, `hp_code ++ call_code ++ ret_code 0 81 ++ blocks p`] >> simp [])
  >- (qexistsl_tac [`R ++ J`, `call_code ++ ret_code 0 81 ++ blocks p`] >> simp [bytes_append])
  >- (qexistsl_tac [`R ++ J ++ hp_code`, `ret_code 0 81 ++ blocks p`] >> simp [bytes_append])
  >> qexistsl_tac [`R ++ J ++ hp_code ++ call_code`, `blocks p`] >> simp [bytes_append]
QED

val ke_rw = [keeps_ebp_def, two_code_def, bit_out_def, ltu_code_def, slt_code_def, eq_code_def, mul_code_def, mulhu_code_def,
             stage_def, shl_step_def, shr_step_def, sra_step_def, ladder_def, shift_code_def, ext_code_def, li_code_def,
             mov_code_def, load_code_def, store_code_def, ld_acc_def, st_acc_def, check_hi_def, check_lo_def, jmp_to_def,
             jcc_to_def, listTheory.EVERY_APPEND];

Theorem ins_ebp:
  ok_ins n i ins ==> EVERY keeps_ebp (ins_code h c i ins)
Proof
  Cases_on `ins` >> simp [ok_ins_def, ins_code_def] >> rpt strip_tac >> TRY (simp ke_rw >> NO_TAC)
  >- (rename1 `ext_code f` >> Cases_on `f` >> simp ke_rw)
  >- (rename1 `alu_code f` >> Cases_on `f` >> fs [alu_code_def] >> simp ke_rw >> rw [] >> simp ke_rw)
  >> rename1 `_ wd _ _ _` >> Cases_on `wd` >> simp ke_rw
QED

Theorem exit_ebp:
  EVERY keeps_ebp (exit_code lc jp n h c x)
Proof
  Cases_on `x` >> simp (exit_code_def :: ke_rw)
QED

Theorem body_ebp:
  EVERY keeps_ebp (body p)
Proof
  simp [body_def, shared_def, blocks_def, listTheory.EVERY_FLAT, listTheory.EVERY_GENLIST] >> conj_tac
  >- simp ([keeps_ebp_def] @ sh_rw) >>
  rw [block_def] >> BasicProvers.EVERY_CASE_TAC >>
  simp ([stub_def, hand_code_def, refund_code_def, charge_code_def, LET_THM, exit_ebp] @ ke_rw) >>
  imp_res_tac ins_ebp >> simp []
QED

Definition rgn_def:
  rgn (a : word32) n z <=> ?j. j < n /\ z = a + n2w j
End
Definition apart_def:
  apart a n b m <=> !z. rgn a n z ==> ~rgn b m z
End
Theorem add_n2w:
  !a : word32 i j. a + n2w i + n2w j = a + n2w (i + j)
Proof
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w]
QED
Theorem apart_ne:
  apart a n b m /\ i < n /\ j < m ==> a + n2w i <> b + n2w j
Proof
  rw [apart_def, rgn_def] >> metis_tac []
QED
Theorem apart_sym:
  apart a n b m <=> apart b m a n
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem apart4_rgn:
  apart a n b m /\ i + 4 <= n /\ j + 4 <= m ==> apart4 (a + n2w i) (b + n2w j)
Proof
  rw [apart4_def, add_n2w] >> irule apart_ne >> first_assum (irule_at Any) >> simp []
QED
Theorem wr4_out:
  (!k. k < 4 ==> c <> a + n2w k) ==> (wr4 A a w).M c = A.M c
Proof
  rw [wr4_def, combinTheory.APPLY_UPDATE_THM] >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >> first_assum (qspec_then `2` mp_tac) >>
  first_x_assum (qspec_then `3` mp_tac) >> simp []
QED
Theorem wr4_fields:
  (wr4 A a w).R = A.R /\ (wr4 A a w).B = A.B /\ (wr4 A a w).RD = A.RD /\ (wr4 A a w).WR = A.WR /\ (wr4 A a w).E = A.E /\
  (wr4 A a w).F = A.F
Proof
  simp [wr4_def]
QED
Theorem rd_ok4_same:
  A'.RD = A.RD ==> (rd_ok4 A' a <=> rd_ok4 A a)
Proof
  simp [rd_ok4_def]
QED
Theorem wr_ok4_same:
  A'.WR = A.WR ==> (wr_ok4 A' a <=> wr_ok4 A a)
Proof
  simp [wr_ok4_def]
QED

(* The run *)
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
Theorem run_pc:
  !n s w. (FST (run fo host n p s w)).pc = s.pc \/ (FST (run fo host n p s w)).pc < p.code_len
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s'.pc = s.pc \/ s'.pc < p.code_len` by metis_tac [step_pc_fuel, pairTheory.FST] >>
  first_x_assum (qspecl_then [`s'`, `w'`] mp_tac) >> strip_tac >> fs []
QED

Definition w64_at_def:
  w64_at A a (v : word64) <=> rd_ok4 A a /\ rd_ok4 A (a + 4w) /\ rd4 A a = w2w v /\ rd4 A (a + 4w) = w2w (v >>> 32)
End
Definition vmv_def:
  vmv p k m (s : state) A <=>
    vm_blk s.regs A /\ (!x. x < p.mem_size ==> A.RD (m + n2w x) /\ A.WR (m + n2w x) /\ A.M (m + n2w x) = s.mem x) /\
    s.pc < dimword (:64) /\ s.fuel < dimword (:64) /\ w64_at A k (n2w s.pc) /\ w64_at A (k + 8w) (n2w s.fuel)
End

Definition ctl_at_def:
  ctl_at sc p k (ebp : word32) m st A <=>
    w64_at A (k + 16w) (sc st) /\ (!v. st = Halted v ==> w64_at A (k + 24w) v) /\
    w64_at A (k + 32w) (w2w ebp) /\ w64_at A (k + 40w) (w2w m) /\ w64_at A (k + 48w) (n2w p.mem_size) /\
    wr_ok4 A k /\ wr_ok4 A (k + 4w) /\ wr_ok4 A (k + 8w) /\ wr_ok4 A (k + 12w) /\ p.mem_size + 8 < dimword (:32)
End

Definition vm_at_def:
  vm_at sc p k ebp m (s : state) A <=> vmv p k m s A /\ ctl_at sc p k ebp m s.stat A
End

Definition lay_def:
  lay p k m sp tb <=>
    apart k 56 m p.mem_size /\ apart k 56 (sp - 12w) 56 /\ apart m p.mem_size (sp - 12w) 56 /\
    apart tb (4 * p.code_len) k 56 /\ apart tb (4 * p.code_len) m p.mem_size /\ apart tb (4 * p.code_len) (sp - 12w) 56
End
Definition tb_def:
  tb p base = base + n2w (loc p p.code_len + 11)
End
Definition fixed_def:
  fixed sc p k ebp m sp base stp st A <=>
    ctl_at sc p k ebp m st A /\ A.R EDI = k /\ A.R ESI = m /\ A.R ESP = sp /\ A.R EBP = ebp /\
    lims_at p A /\ fr_at p A base stp /\ tab_at p A base (loc p p.code_len + 11) (loc p) /\
    wr_ok4 A (sp - 4w) /\ wr_ok4 A (sp - 8w) /\ wr_ok4 A (sp - 12w) /\ lay p k m sp (tb p base)
End

Definition inv_at_def:
  inv_at sc p k ebp m sp base stp s A <=> vmv p k m s A /\ fixed sc p k ebp m sp base stp s.stat A
End

Theorem sp_off:
  !sp : word32 j. sp + n2w j = sp - 12w + n2w (12 + j)
Proof
  rewrite_tac [GSYM word_add_n2w, WORD_ADD_ASSOC, WORD_SUB_ADD]
QED

Theorem lay_ne:
  lay p k m sp t0 ==>
  (!j y. j < 8 /\ y < p.mem_size ==> k + n2w (8 + j) <> m + n2w y) /\
  (!j y. j < 16 /\ y < p.mem_size ==> m + n2w y <> sp + n2w j) /\
  (!i j. i < 8 /\ j < 16 ==> k + n2w (8 + i) <> sp + n2w j)
Proof
  rewrite_tac [lay_def] >> strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (irule apart_ne >> qexistsl_tac [`p.mem_size`, `56`] >> asm_rewrite_tac [] >> decide_tac) >>
  qspecl_then [`sp`, `j`] SUBST1_TAC sp_off >> irule apart_ne
  >- (qexistsl_tac [`56`, `p.mem_size`] >> asm_rewrite_tac [] >> decide_tac)
  >> qexistsl_tac [`56`, `56`] >> asm_rewrite_tac [] >> decide_tac
QED
Theorem inv_rel:
  inv_at sc p k ebp m sp base stp s A ==> ia_rel p s A
Proof
  rewrite_tac [inv_at_def, fixed_def] >> strip_tac >> drule lay_ne >> strip_tac >>
  rpt (qpat_x_assum `A.R _ = _` (SUBST_ALL_TAC o SYM)) >>
  qpat_x_assum `vmv _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [vmv_def, w64_at_def]) >>
  qpat_x_assum `ctl_at _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ctl_at_def]) >>
  `A.R EDI + 8w + 4w = A.R EDI + 12w` by simp_tac (srw_ss ()) [GSYM WORD_ADD_ASSOC] >>
  asm_rewrite_tac [ia_rel_def, ia_st_def, vm_mem_def, fuel_at_def] >> pop_assum (SUBST_ALL_TAC o SYM) >>
  asm_rewrite_tac [] >> rewrite_tac [fuel_byte_def, lim_byte_def] >> rpt strip_tac >> metis_tac []
QED

Theorem rd4_wr4_same:
  rd4 (wr4 A a w) a = w
Proof
  `a + 1w <> a /\ a + 2w <> a /\ a + 3w <> a /\ a + 2w <> a + 1w /\ a + 3w <> a + 1w /\ a + 3w <> a + 2w` by
    simp_tac (srw_ss () ++ wordsLib.WORD_ARITH_EQ_ss) [] >>
  asm_simp_tac (srw_ss ()) [rd4_def, wr4_def, combinTheory.APPLY_UPDATE_THM, ia32DataTheory.word2bytes_4] >>
  simp [bit_listTheory.bytes2word_def] >> BBLAST_TAC
QED
Theorem rgn_self:
  n <= i /\ i < dimword (:32) ==> ~rgn a n (a + n2w i)
Proof
  rw [rgn_def] >> strip_tac >> fs [WORD_EQ_ADD_LCANCEL] >>
  `j MOD 4294967296 <= j` by simp [arithmeticTheory.MOD_LESS_EQ] >> decide_tac
QED
Theorem out_rgn:
  apart a n b m /\ i < n /\ m' <= m ==> ~rgn b m' (a + n2w i)
Proof
  rw [apart_def] >> strip_tac >> first_x_assum (qspec_then `a + n2w i` mp_tac) >> fs [rgn_def] >>
  conj_tac >- (qexists_tac `i` >> simp []) >> qexists_tac `j` >> simp []
QED
Theorem w64_keep:
  w64_at A a v /\ A'.RD = A.RD /\ (!j. j < 8 ==> A'.M (a + n2w j) = A.M (a + n2w j)) ==> w64_at A' a v
Proof
  strip_tac >>
  `rd4 A' a = rd4 A a /\ rd4 A' (a + 4w) = rd4 A (a + 4w)` by
    (conj_tac >> irule rd4_same >> rpt strip_tac >> rewrite_tac [add_n2w] >> first_x_assum irule >> decide_tac) >>
  fs [w64_at_def, rd_ok4_def]
QED
Theorem ctl_out:
  lay p k m sp t0 /\ 16 <= d /\ d < 56 ==> ~rgn k 16 (k + n2w d) /\ ~rgn m p.mem_size (k + n2w d)
Proof
  rw [lay_def] >- (irule rgn_self >> simp []) >> irule out_rgn >> qexistsl_tac [`p.mem_size`, `56`] >> simp []
QED
Theorem stk_out:
  lay p k m sp t0 /\ d < 44 ==> ~rgn k 16 (sp + n2w d) /\ ~rgn m p.mem_size (sp + n2w d)
Proof
  rw [lay_def] >> once_rewrite_tac [sp_off] >> irule out_rgn
  >- (qexistsl_tac [`56`, `56`] >> simp [] >> metis_tac [apart_sym])
  >> qexistsl_tac [`p.mem_size`, `56`] >> simp [] >> metis_tac [apart_sym]
QED
Theorem tab_out:
  lay p k m sp t0 /\ d < 4 * p.code_len ==> ~rgn k 16 (t0 + n2w d) /\ ~rgn m p.mem_size (t0 + n2w d)
Proof
  rw [lay_def] >> irule out_rgn
  >- (qexistsl_tac [`56`, `4 * p.code_len`] >> simp [])
  >> qexistsl_tac [`p.mem_size`, `4 * p.code_len`] >> simp []
QED

Theorem lim_d_le:
  lim_d wd <= 12
Proof
  Cases_on `wd` >> simp [lim_d_def]
QED
Theorem fixed_keep:
  fixed sc p k ebp m sp base stp st A /\ keeps A A' /\ A'.RD = A.RD /\ A'.WR = A.WR /\
  (!c. ~rgn k 16 c /\ ~rgn m p.mem_size c ==> A'.M c = A.M c) ==> fixed sc p k ebp m sp base stp st A'
Proof
  rewrite_tac [fixed_def] >> strip_tac >>
  `A'.R EDI = k /\ A'.R ESI = m /\ A'.R ESP = sp /\ A'.R EBP = ebp` by fs [keeps_def] >>
  `!d. 16 <= d /\ d < 56 ==> A'.M (k + n2w d) = A.M (k + n2w d)` by metis_tac [ctl_out] >>
  `!d. d < 44 ==> A'.M (sp + n2w d) = A.M (sp + n2w d)` by metis_tac [stk_out] >>
  `!d. d < 4 * p.code_len ==> A'.M (tb p base + n2w d) = A.M (tb p base + n2w d)` by metis_tac [tab_out] >>
  `!a. word_out p A' a <=> word_out p A a` by asm_simp_tac std_ss [word_out_def, outside_def, fuel_byte_def] >>
  `(!x. wr_ok4 A' x <=> wr_ok4 A x) /\ (!x. rd_ok4 A' x <=> rd_ok4 A x)` by asm_simp_tac std_ss [wr_ok4_def, rd_ok4_def] >>
  `!d. 16 <= d /\ d + 8 <= 56 ==> !v. w64_at A (k + n2w d) v ==> w64_at A' (k + n2w d) v` by
    (rpt strip_tac >> irule w64_keep >> qexists_tac `A` >> asm_rewrite_tac [add_n2w] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac) >>
  `!d. d + 4 <= 44 ==> rd4 A' (sp + n2w d) = rd4 A (sp + n2w d)` by
    (rpt strip_tac >> irule rd4_same >> rewrite_tac [add_n2w] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  qpat_x_assum `ctl_at _ _ _ _ _ _ _` mp_tac >> rewrite_tac [ctl_at_def] >> strip_tac >>
  asm_rewrite_tac [ctl_at_def] >> rpt conj_tac
  >- (qpat_assum `!d. 16 <= d /\ _ ==> _` (qspec_then `16` mp_tac) >> simp [])
  >- (rpt strip_tac >> qpat_assum `!d. 16 <= d /\ _ ==> _` (qspec_then `24` mp_tac) >> simp [])
  >- (qpat_assum `!d. 16 <= d /\ _ ==> _` (qspec_then `32` mp_tac) >> simp [])
  >- (qpat_assum `!d. 16 <= d /\ _ ==> _` (qspec_then `40` mp_tac) >> simp [])
  >- (qpat_assum `!d. 16 <= d /\ _ ==> _` (qspec_then `48` mp_tac) >> simp [])
  >- (qpat_x_assum `lims_at p A` mp_tac >> rewrite_tac [lims_at_def] >> asm_rewrite_tac [] >> rpt strip_tac
      >- metis_tac [] >>
      qpat_assum `!d. d + 4 <= 44 ==> _` (qspec_then `lim_d wd` mp_tac) >>
      impl_tac >- (`lim_d wd <= 12` by simp [lim_d_le] >> decide_tac) >> disch_then SUBST1_TAC >> metis_tac [])
  >- (qpat_x_assum `fr_at p A base stp` mp_tac >> asm_rewrite_tac [fr_at_def] >> strip_tac >>
      qpat_assum `!d. d + 4 <= 44 ==> _` (qspec_then `16` mp_tac) >>
      qpat_assum `!d. d + 4 <= 44 ==> _` (qspec_then `20` mp_tac) >> simp []) >>
  qpat_x_assum `tab_at p A base _ _` mp_tac >> asm_rewrite_tac [tab_at_def] >> rpt strip_tac >> res_tac >>
  `rd4 A' (tb p base + n2w (4 * i)) = rd4 A (tb p base + n2w (4 * i))` by
    (irule rd4_same >> rewrite_tac [add_n2w] >> rpt strip_tac >> qpat_assum `!d. d < 4 * _ ==> _` irule >> decide_tac) >>
  fs [tb_def]
QED
Theorem blen_pos:
  0 < blen p i
Proof
  simp [blen_def, block_def] >> BasicProvers.EVERY_CASE_TAC >>
  simp [LET_THM, bytes_append, hand_code_def, charge_code_def, bytes_def, enc_length]
QED
Theorem len_loc:
  !n. n <= SUM (GENLIST (blen p) n)
Proof
  Induct >> simp [listTheory.GENLIST, listTheory.SUM_SNOC] >> `0 < blen p n` by simp [blen_pos] >> decide_tac
QED
Theorem codes_body:
  LENGTH (bytes (body p)) < 4294967296 ==> codes (body p) (loc p) 57 42 p /\ p.code_len < 4294967296
Proof
  strip_tac >>
  `p.code_len < 4294967296` by (fs [body_len, loc_def] >> qspec_then `p.code_len` assume_tac len_loc >> decide_tac) >>
  simp [codes_def, block_at]
QED
Theorem inv_same:
  inv_at sc p k ebp m sp base stp s A /\ keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR ==>
  inv_at sc p k ebp m sp base stp s A'
Proof
  rewrite_tac [inv_at_def] >> strip_tac >> conj_tac
  >- (fs [vmv_def, vm_blk_def, w64_at_def, rd_ok4_def, rd4_def]) >>
  irule fixed_keep >> qexists_tac `A` >> asm_rewrite_tac []
QED
Theorem frame_out_rgn:
  ia32Block$frame p A1 A2 /\ A1.R EDI = k /\ A1.R ESI = m /\ ~rgn k 16 c /\ ~rgn m p.mem_size c ==> A2.M c = A1.M c
Proof
  rewrite_tac [ia32BlockTheory.frame_def] >> strip_tac >>
  `!j. j < 8 ==> rgn k 16 (k + n2w (8 + j))` by (rw [rgn_def] >> qexists_tac `8 + j` >> simp []) >>
  `!y. y < p.mem_size ==> rgn m p.mem_size (m + n2w y)` by (rw [rgn_def] >> metis_tac []) >>
  first_x_assum irule >> asm_rewrite_tac [fuel_byte_def] >> metis_tac []
QED

val apart_tac =
  rw [apart4_def] >> simp_tac (srw_ss () ++ wordsLib.WORD_ARITH_EQ_ss) [] >>
  `(k = 0 \/ k = 1 \/ k = 2 \/ k = 3) /\ (j = 0 \/ j = 1 \/ j = 2 \/ j = 3)` by decide_tac >> rw [] >> EVAL_TAC;
Theorem apart_ctl:
  apart4 (a + 4w) a /\ apart4 a (a + 8w) /\ apart4 (a + 4w) (a + 8w) /\ apart4 a (a + 12w) /\ apart4 (a + 4w) (a + 12w)
Proof
  rpt conj_tac >> apart_tac
QED
Theorem small_halves:
  n < 4294967296 ==> w2w (n2w n : word64) = (n2w n : word32) /\ w2w ((n2w n : word64) >>> 32) = (0w : word32)
Proof
  strip_tac >> `n < 18446744073709551616` by decide_tac >>
  simp [w2w_def, w2n_n2w, word_lsr_n2w] >>
  simp [word_bits_n2w, bitTheory.BITS_THM, arithmeticTheory.LESS_DIV_EQ_ZERO]
QED

Theorem rgn_in:
  i < n ==> rgn a n (a + n2w i)
Proof
  rw [rgn_def] >> metis_tac []
QED
Theorem hp_inv:
  fixed sc p k ebp m sp base stp s'.stat A /\ keeps A A2 /\ A2.RD = A.RD /\ A2.WR = A.WR /\
  (!c. ~rgn k 16 c /\ ~rgn m p.mem_size c ==> A2.M c = A.M c) /\ ia_rel p s' A2 /\
  rd_ok4 A k /\ rd_ok4 A (k + 4w) /\ s'.pc < 4294967296 /\ A2.R EAX = n2w s'.pc ==>
  inv_at sc p k ebp m sp base stp s' (wr4 (wr4 A2 k (A2.R EAX)) (k + 4w) 0w with <| R := (EAX =+ 0w) A2.R; E := e |>) /\
  !c. ~rgn k 16 c /\ ~rgn m p.mem_size c ==> (wr4 (wr4 A2 k (A2.R EAX)) (k + 4w) 0w).M c = A.M c
Proof
  strip_tac >> qabbrev_tac `A3 = wr4 (wr4 A2 k (A2.R EAX)) (k + 4w) 0w` >>
  `A.R EDI = k /\ A.R ESI = m /\ lay p k m sp (tb p base)` by fs [fixed_def] >>
  `A2.R EDI = k /\ A2.R ESI = m` by fs [keeps_def] >>
  `A3.R = A2.R /\ A3.B = A2.B /\ A3.RD = A2.RD /\ A3.WR = A2.WR` by simp [Abbr `A3`, wr4_fields] >>
  `!c. ~rgn k 16 c ==> A3.M c = A2.M c` by
    (rpt strip_tac >> qunabbrev_tac `A3` >>
     `!j. j < 4 ==> c <> k + 4w + n2w j /\ c <> k + n2w j` by
       (rpt strip_tac >> fs [add_n2w] >> qpat_x_assum `~rgn _ _ _` mp_tac >> simp [rgn_in]) >>
     simp [wr4_out]) >>
  `!c. ~rgn k 16 c /\ ~rgn m p.mem_size c ==> A3.M c = A.M c` by metis_tac [] >>
  asm_rewrite_tac [inv_at_def] >> conj_tac >- (
    `ia_st p s' A2 (n2w s'.fuel) /\ s'.fuel < dimword (:64)` by fs [ia_rel_def] >>
    `vm_blk s'.regs A2 /\ vm_mem p s'.mem A2 /\ fuel_at A2 (n2w s'.fuel)` by fs [ia_st_def] >>
    `rd_ok4 A2 (k + 8w) /\ rd_ok4 A2 (k + 12w) /\ rd4 A2 (k + 8w) = w2w (n2w s'.fuel : word64) /\
     rd4 A2 (k + 12w) = w2w ((n2w s'.fuel : word64) >>> 32)` by
      (qpat_x_assum `fuel_at _ _` mp_tac >> asm_rewrite_tac [fuel_at_def] >> simp []) >>
    rewrite_tac [vmv_def, w64_at_def] >> simp_tac (srw_ss ()) [rd_upd] >> rpt conj_tac
    >- fs [vm_blk_def]
    >- (rpt strip_tac >> qpat_x_assum `vm_mem _ _ _` mp_tac >> simp [vm_mem_def] >> strip_tac >> res_tac >>
        `~rgn k 16 (m + n2w x)` by (fs [lay_def] >> metis_tac [out_rgn, apart_sym, DECIDE ``16n <= 56``]) >>
        metis_tac [])
    >- simp []
    >- fs []
    >- fs [rd_ok4_def]
    >- fs [rd_ok4_def]
    >- (qunabbrev_tac `A3` >> simp [rd4_wr4_apart, apart_ctl, rd4_wr4_same, small_halves])
    >- (qunabbrev_tac `A3` >> rewrite_tac [rd4_wr4_same] >>
        qpat_assum `s'.pc < 4294967296` (strip_assume_tac o MATCH_MP small_halves) >> asm_rewrite_tac [])
    >- metis_tac [rd_ok4_same]
    >- metis_tac [rd_ok4_same]
    >> qunabbrev_tac `A3` >> asm_simp_tac std_ss [rd4_wr4_apart, apart_ctl]) >>
  irule fixed_keep >> qexists_tac `A` >> simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >> fs [keeps_def]
QED
Theorem body_run:
  inv_at sc p k ebp m sp base stp s A /\ A.E = base /\ s.stat = Running /\ sc Running = 0w /\
  LENGTH (bytes (body p)) < 4294967296 ==>
  ?n j s' A'. arun n base (body p) A = SOME A' /\ A'.E = base + n2w 68 /\ run fo host j p s (w : 'w) = (s', w) /\
              s'.stat = Running /\ inv_at sc p k ebp m sp base stp s' A' /\ A'.RD = A.RD /\ A'.WR = A.WR /\
              (!c. ~rgn k 16 c /\ ~rgn m p.mem_size c ==> A'.M c = A.M c)
Proof
  strip_tac >> drule_then strip_assume_tac codes_body >>
  `ia_rel p s A` by metis_tac [inv_rel] >>
  `vmv p k m s A /\ fixed sc p k ebp m sp base stp s.stat A` by fs [inv_at_def] >>
  `A.R EDI = k /\ A.R ESI = m /\ A.R ESP = sp /\ A.R EBP = ebp` by fs [fixed_def] >>
  `w64_at A k (n2w s.pc) /\ w64_at A (k + 16w) (sc s.stat) /\ s.pc < dimword (:64)` by fs [vmv_def, fixed_def, ctl_at_def] >>
  `wr_ok4 A k /\ wr_ok4 A (k + 4w)` by fs [fixed_def, ctl_at_def] >>
  `k + 16w + 4w = k + 20w` by simp_tac (srw_ss ()) [GSYM WORD_ADD_ASSOC] >>
  mp_tac (Q.INST [`cs` |-> `body p`, `h` |-> `0`, `n` |-> `p.code_len`, `ex` |-> `loc p p.code_len`, `hp0` |-> `68`,
                  `pc` |-> `n2w s.pc`, `st` |-> `sc s.stat`] res_in) >>
  impl_tac >- (fs [w64_at_def, shared_at] >> rfs []) >>
  `sc s.stat = 0w /\ w2n (n2w s.pc : word64) = s.pc` by fs [] >> asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`m1`, `A1`] strip_assume_tac) >>
  `inv_at sc p k ebp m sp base stp s A1` by (irule inv_same >> qexists_tac `A` >> asm_rewrite_tac []) >>
  reverse (Cases_on `s.pc < p.code_len`)
  >- (qexistsl_tac [`SUC m1`, `0`, `s`, `A1`] >> fs [run_def]) >>
  `A1.E = base + n2w 42 /\ A1.R EAX = n2w s.pc` by fs [] >>
  `arrive p base (loc p) 42 s A1` by (simp [arrive_def] >> metis_tac [inv_rel]) >>
  `fr_at p A1 base stp /\ tab_at p A1 base (loc p p.code_len + 11) (loc p)` by fs [inv_at_def, fixed_def] >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `A1`, `w`]
            (INST [mk_var ("loc", ``:num -> num``) |-> ``loc p``]
               (Q.INST [`cs` |-> `body p`, `hp` |-> `57`, `jp` |-> `42`, `t` |-> `loc p p.code_len + 11`] blocks_correct))) >>
  impl_tac >- asm_rewrite_tac [shared_at] >>
  disch_then (qx_choosel_then [`n2`, `j`, `s'`, `A2`] strip_assume_tac) >>
  `s'.pc < p.code_len` by
    (`(FST (run fo host j p s w)).pc = s.pc \/ (FST (run fo host j p s w)).pc < p.code_len` by metis_tac [run_pc] >>
     rfs []) >>
  `keeps A A2 /\ A2.RD = A.RD /\ A2.WR = A.WR` by fs [keeps_def, ia32BlockTheory.frame_def] >>
  `A1.R EDI = k /\ A1.R ESI = m /\ A2.R EDI = k` by fs [keeps_def] >>
  `!c. ~rgn k 16 c /\ ~rgn m p.mem_size c ==> A2.M c = A.M c` by
    (rpt strip_tac >> `A2.M c = A1.M c` by (irule frame_out_rgn >> metis_tac []) >> fs []) >>
  `ia_rel p s' A2 /\ s'.stat = Running /\ A2.E = base + n2w 57 /\ A2.R EAX = n2w s'.pc` by fs [hand_def] >>
  mp_tac (Q.INST [`cs` |-> `body p`, `h` |-> `57`, `A` |-> `A2`] hp_in) >>
  impl_tac >- (asm_rewrite_tac [shared_at] >> metis_tac [wr_ok4_same]) >>
  disch_then assume_tac >>
  mp_tac (Q.INST [`A2` |-> `A2`, `e` |-> `base + n2w (57 + 11)`] hp_inv) >>
  `s'.pc < 4294967296` by decide_tac >>
  `fixed sc p k ebp m sp base stp s'.stat A` by metis_tac [] >> impl_tac >- fs [w64_at_def] >> strip_tac >>
  qexistsl_tac [`SUC m1 + n2 + 3`, `j`, `s'`,
                `wr4 (wr4 A2 k (A2.R EAX)) (k + 4w) 0w with <| R := (EAX =+ 0w) A2.R; E := base + n2w (57 + 11) |>`] >>
  rpt conj_tac
  >- (irule arun_chain >> qexists_tac `A2` >> asm_rewrite_tac [] >> irule arun_chain >> qexists_tac `A1` >> rfs [])
  >- simp []
  >> TRY (first_assum ACCEPT_TAC) >> fs [wr4_fields] >> metis_tac []
QED
Definition lim_code_def:
  lim_code (d : word32) = [MovR EAX ECX; OpI BSub EAX d; OpR BSbb EDX EDX; OpI BXor EDX 0xFFFFFFFFw; OpR BAnd EAX EDX; Push EAX]
End
Definition entry1_def:
  entry1 = [Push EBP; Push EBX; Push ESI; Push EDI; LdD EDI ESP 20; LdD EAX ESP 24; Push EAX]
End
Definition entry2_def:
  entry2 = [LdD EBP EDI 32; LdD ESI EDI 40; LdD ECX EDI 48; Pop EAX; OpI BAdd EAX 75w; Push EAX] ++
           lim_code 7w ++ lim_code 3w ++ lim_code 1w ++ [Push ECX]
End
Definition entry_code_def:
  entry_code = entry1 ++ [Call 0w] ++ entry2
End
Definition leave_code_def:
  leave_code = [SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP; Ret]
End
Theorem entry_lens:
  LENGTH (bytes entry1) = 13 /\ LENGTH (bytes entry2) = 75 /\ LENGTH (bytes entry_code) = 93 /\
  LENGTH (bytes leave_code) = 11
Proof
  EVAL_TAC
QED
val flag_rw2 = [aseq_def, aexec_def, put_def, next_def, scratch_def, dbase_def, baddr_def, enc_length, bop_do_def, bop_ok_def,
                bop_res_def, bop_flags_def, arith_flags_def, logic_flags_def, pzs_def, cf_def,
                x86_opsemTheory.sub_with_borrow_out_def, combinTheory.APPLY_UPDATE_THM, ia32InsTheory.ast_component_equality];
Theorem mask_bit:
  !(y : word32) b z. ~(y + -1w * (n2w (bool2num b) + y)) && z = if b then 0w else z
Proof
  Cases_on `b` >> simp [] >> rewrite_tac [EVAL ``bool2num T``, EVAL ``bool2num F``] >> BBLAST_TAC
QED
Theorem lim_seq:
  wr_ok4 A (A.R ESP - 4w) ==>
  ?A'. aseq (lim_code d) A = SOME A' /\ A'.M = (wr4 A (A.R ESP - 4w) (if A.R ECX <+ d then 0w else A.R ECX - d)).M /\
       A'.RD = A.RD /\ A'.WR = A.WR /\ A'.B = A.B /\ A'.E = A.E + 19w /\ A'.R ESP = A.R ESP - 4w /\
       !r. r <> EAX /\ r <> EDX /\ r <> ESP ==> A'.R r = A.R r
Proof
  strip_tac >>
  `case aseq (lim_code d) A of NONE => F | SOME A' =>
     A'.M = (wr4 A (A.R ESP - 4w) (if A.R ECX <+ d then 0w else A.R ECX - d)).M /\
     A'.RD = A.RD /\ A'.WR = A.WR /\ A'.B = A.B /\ A'.E = A.E + 19w /\ A'.R ESP = A.R ESP - 4w /\
     !r. r <> EAX /\ r <> EDX /\ r <> ESP ==> A'.R r = A.R r` by
    (fs (lim_code_def :: ia32FuncTheory.wr_upd :: flag_rw2) >> simp [wr4_def, mask_bit, combinTheory.APPLY_UPDATE_THM]) >>
  Cases_on `aseq (lim_code d) A` >> fs []
QED

Theorem apart4_lt:
  i + 4 <= j /\ j < 4294967292 ==> apart4 (a + n2w i) (a + n2w j) /\ apart4 (a + n2w j) (a + n2w i)
Proof
  rw [apart4_def] >> simp [WORD_EQ_ADD_LCANCEL, add_n2w] >> strip_tac >> fs [n2w_11] >> rfs []
QED
Theorem wr4_ok:
  (wr_ok4 (wr4 A a w) x <=> wr_ok4 A x) /\ (rd_ok4 (wr4 A a w) x <=> rd_ok4 A x)
Proof
  simp [wr_ok4_def, rd_ok4_def, wr4_fields]
QED
Theorem seg1:
  A.R ESP = sp + 40w /\ wr_ok4 A (sp + 36w) /\ wr_ok4 A (sp + 32w) /\ wr_ok4 A (sp + 28w) /\ wr_ok4 A (sp + 24w) /\
  wr_ok4 A (sp + 20w) /\ rd_ok4 A (sp + 44w) /\ rd4 A (sp + 44w) = k /\ rd_ok4 A (sp + 48w) /\ rd4 A (sp + 48w) = stp ==>
  aseq entry1 A =
    SOME (wr4 (wr4 (wr4 (wr4 (wr4 A (sp + 36w) (A.R EBP)) (sp + 32w) (A.R EBX)) (sp + 28w) (A.R ESI)) (sp + 24w) (A.R EDI))
              (sp + 20w) stp with
          <| R := (ESP =+ sp + 20w) ((EAX =+ stp) ((EDI =+ k) A.R)); E := A.E + 13w |>)
Proof
  strip_tac >>
  simp ([entry1_def, apart4_lt, rd4_wr4_apart, wr4_ok, rd4_wr4_same, ia32FuncTheory.wr_upd, rd_upd, wr4_upd, wr4_fields] @ flag_rw2) >>
  simp [ia32InsTheory.ast_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []
QED
Theorem wr4_rgn:
  ~rgn a n c /\ d + 4 <= n ==> (wr4 A (a + n2w d) w).M c = A.M c
Proof
  strip_tac >> irule wr4_out >> rpt strip_tac >> fs [add_n2w] >> qpat_x_assum `~rgn _ _ _` mp_tac >> simp [rgn_in]
QED
Theorem ctl_not_stk:
  lay p k m sp t0 /\ d < 56 ==> ~rgn sp 40 (k + n2w d)
Proof
  rewrite_tac [lay_def] >> rpt strip_tac >> qpat_x_assum `rgn sp 40 _` mp_tac >> rewrite_tac [rgn_def] >> strip_tac >>
  `rgn (sp - 12w) 56 (k + n2w d)` by
    (rewrite_tac [rgn_def] >> qexists_tac `12 + j` >> asm_rewrite_tac [GSYM sp_off] >> decide_tac) >>
  `rgn k 56 (k + n2w d)` by (irule rgn_in >> asm_rewrite_tac []) >>
  metis_tac [apart_def]
QED
Definition e2a_def:
  e2a = [LdD EBP EDI 32; LdD ESI EDI 40; LdD ECX EDI 48; Pop EAX; OpI BAdd EAX 75w; Push EAX]
End
Theorem entry2_split:
  entry2 = e2a ++ lim_code 7w ++ lim_code 3w ++ lim_code 1w ++ [Push ECX]
Proof
  simp [entry2_def, e2a_def]
QED
Theorem seg2a:
  A.R ESP = sp + 16w /\ A.R EDI = k /\ rd_ok4 A (k + 32w) /\ rd_ok4 A (k + 40w) /\ rd_ok4 A (k + 48w) /\
  rd_ok4 A (sp + 16w) /\ wr_ok4 A (sp + 16w) ==>
  case aseq e2a A of NONE => F | SOME A' =>
    A' = wr4 A (sp + 16w) (rd4 A (sp + 16w) + 75w) with
         <| R := (ESP =+ sp + 16w) ((EAX =+ rd4 A (sp + 16w) + 75w) ((ECX =+ rd4 A (k + 48w))
                   ((ESI =+ rd4 A (k + 40w)) ((EBP =+ rd4 A (k + 32w)) A.R)))); F := A'.F; E := A.E + 17w |>
Proof
  strip_tac >>
  simp ([e2a_def, apart4_lt, rd4_wr4_apart, wr4_ok, rd4_wr4_same, ia32FuncTheory.wr_upd, rd_upd, wr4_upd, wr4_fields] @ flag_rw2) >>
  simp [ia32InsTheory.ast_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []
QED

Theorem lim_word:
  z < 4294967296 /\ d < 4294967296 ==>
  (if (n2w z : word32) <+ n2w d then 0w else n2w z - n2w d) = (n2w (z - d) : word32)
Proof
  rw [WORD_LO] >> fs [] >> simp [n2w_sub]
QED
Theorem rd4_M:
  A'.M = A.M ==> rd4 A' a = rd4 A a
Proof
  simp [rd4_def]
QED
Theorem apart4_0:
  4 <= j /\ j < 4294967292 ==> apart4 a (a + n2w j) /\ apart4 (a + n2w j) a
Proof
  strip_tac >> mp_tac (Q.INST [`i` |-> `0`] apart4_lt) >> asm_simp_tac std_ss [WORD_ADD_0]
QED
Theorem lims_run:
  A.R ESP = sp + 16w /\ A.R ECX = n2w z /\ z < 4294967296 /\
  wr_ok4 A (sp + 12w) /\ wr_ok4 A (sp + 8w) /\ wr_ok4 A (sp + 4w) /\ wr_ok4 A sp ==>
  ?A'. aseq (lim_code 7w ++ lim_code 3w ++ lim_code 1w ++ [Push ECX]) A = SOME A' /\
       A'.RD = A.RD /\ A'.WR = A.WR /\ A'.B = A.B /\ A'.E = A.E + 58w /\ A'.R ESP = sp /\
       (!r. r <> EAX /\ r <> EDX /\ r <> ESP ==> A'.R r = A.R r) /\
       (!c. ~rgn sp 16 c ==> A'.M c = A.M c) /\
       rd4 A' sp = n2w z /\ rd4 A' (sp + 4w) = n2w (z - 1) /\ rd4 A' (sp + 8w) = n2w (z - 3) /\
       rd4 A' (sp + 12w) = n2w (z - 7)
Proof
  strip_tac >>
  `sp + 16w - 4w = sp + 12w /\ sp + 12w - 4w = sp + 8w /\ sp + 8w - 4w = sp + 4w /\ sp + 4w - 4w = sp` by
    simp_tac (srw_ss ()) [] >>
  mp_tac (Q.INST [`d` |-> `7w`] lim_seq) >> asm_rewrite_tac [] >> disch_then (qx_choose_then `A1` strip_assume_tac) >>
  mp_tac (Q.INST [`d` |-> `3w`, `A` |-> `A1`] lim_seq) >> impl_tac >- metis_tac [wr_ok4_same] >>
  disch_then (qx_choose_then `A2` strip_assume_tac) >>
  mp_tac (Q.INST [`d` |-> `1w`, `A` |-> `A2`] lim_seq) >> impl_tac >- metis_tac [wr_ok4_same] >>
  disch_then (qx_choose_then `A3` strip_assume_tac) >>
  `A1.R ECX = n2w z /\ A2.R ECX = n2w z /\ A3.R ECX = n2w z` by metis_tac [EVAL ``ECX = EAX``, EVAL ``ECX = EDX``, EVAL ``ECX = ESP``] >>
  `A1.R ESP = sp + 12w /\ A2.R ESP = sp + 8w /\ A3.R ESP = sp + 4w` by metis_tac [] >>
  `wr_ok4 A3 sp` by metis_tac [wr_ok4_same] >>
  qabbrev_tac `A4 = wr4 A3 sp (n2w z) with <| R := (ESP =+ sp) A3.R; E := A3.E + 1w |>` >>
  `aexec (Push ECX) A3 = SOME A4` by simp [Abbr `A4`, aexec_def, put_def, next_def, enc_length, wr4_fields] >>
  `A1.M = (wr4 A (sp + 12w) (n2w (z - 7))).M /\ A2.M = (wr4 A1 (sp + 8w) (n2w (z - 3))).M /\
   A3.M = (wr4 A2 (sp + 4w) (n2w (z - 1))).M` by
    (rpt conj_tac >> qpat_x_assum `A1.M = _` mp_tac >> qpat_x_assum `A2.M = _` mp_tac >> qpat_x_assum `A3.M = _` mp_tac >>
     asm_rewrite_tac [] >> rpt strip_tac >> asm_rewrite_tac [] >>
     `(7:num) < 4294967296 /\ (3:num) < 4294967296 /\ (1:num) < 4294967296` by simp [] >> metis_tac [lim_word]) >>
  `(!a. rd4 A3 a = rd4 (wr4 A2 (sp + 4w) (n2w (z - 1))) a) /\ (!a. rd4 A2 a = rd4 (wr4 A1 (sp + 8w) (n2w (z - 3))) a) /\
   (!a. rd4 A1 a = rd4 (wr4 A (sp + 12w) (n2w (z - 7))) a)` by (rpt conj_tac >> gen_tac >> irule rd4_M >> asm_rewrite_tac []) >>
  qexists_tac `A4` >> rpt conj_tac
  >- simp [aseq_append, aseq_def]
  >- simp [Abbr `A4`, wr4_fields]
  >- simp [Abbr `A4`, wr4_fields]
  >- simp [Abbr `A4`, wr4_fields]
  >- simp [Abbr `A4`, wr4_fields]
  >- simp [Abbr `A4`, wr4_fields]
  >- (simp [Abbr `A4`, wr4_fields, combinTheory.APPLY_UPDATE_THM] >> metis_tac [])
  >- (rpt strip_tac >> qunabbrev_tac `A4` >> simp_tac (srw_ss ()) [wr4_fields] >>
      `!j. j < 4 ==> c <> sp + n2w j` by (rpt strip_tac >> `j < 16` by decide_tac >> metis_tac [rgn_in]) >>
      `(wr4 A3 sp (n2w z)).M c = A3.M c` by (irule wr4_out >> metis_tac []) >>
      `A3.M c = A2.M c /\ A2.M c = A1.M c /\ A1.M c = A.M c` by (rpt conj_tac
        >- (qpat_assum `A3.M = (wr4 A2 (sp + 4w) _).M` (fn th => rewrite_tac [th]) >> irule wr4_rgn >> qexists_tac `16` >> simp [])
        >- (qpat_assum `A2.M = (wr4 A1 (sp + 8w) _).M` (fn th => rewrite_tac [th]) >> irule wr4_rgn >> qexists_tac `16` >> simp [])
        >> qpat_assum `A1.M = (wr4 A (sp + 12w) _).M` (fn th => rewrite_tac [th]) >> irule wr4_rgn >> qexists_tac `16` >>
           simp []) >>
      asm_rewrite_tac [])
  >> qunabbrev_tac `A4` >> asm_simp_tac std_ss [rd_upd, rd4_wr4_same, rd4_wr4_apart, apart4_0, apart4_lt]
QED
Definition stk_ok_def:
  stk_ok A sp <=>
    EVERY (\d. rd_ok4 A (sp + n2w d) /\ wr_ok4 A (sp + n2w d)) [0; 4; 8; 12; 16; 20; 24; 28; 32; 36] /\
    rd_ok4 A (sp - 4w) /\ wr_ok4 A (sp - 4w) /\ rd_ok4 A (sp - 8w) /\ wr_ok4 A (sp - 8w) /\
    rd_ok4 A (sp - 12w) /\ wr_ok4 A (sp - 12w) /\ rd_ok4 A (sp + 40w) /\ rd_ok4 A (sp + 44w) /\ rd_ok4 A (sp + 48w)
End
Theorem code_entry:
  code_has entry_code 0 entry1 /\ code_has entry_code 13 [Call 0w] /\ code_has entry_code 18 entry2
Proof
  rw [code_has_def, entry_code_def] >- (qexistsl_tac [`[]`, `[Call 0w] ++ entry2`] >> simp [bytes_def])
  >- (qexistsl_tac [`entry1`, `entry2`] >> simp [entry_lens])
  >> qexistsl_tac [`entry1 ++ [Call 0w]`, `[]`] >> simp [bytes_append, entry_lens] >> EVAL_TAC
QED
Theorem rd4_keep:
  (!j. j < 4 ==> A'.M (a + n2w j) = A.M (a + n2w j)) ==> rd4 A' a = rd4 A a
Proof
  strip_tac >> rewrite_tac [rd4_def] >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >> first_assum (qspec_then `2` mp_tac) >>
  first_x_assum (qspec_then `3` mp_tac) >> simp_tac std_ss [WORD_ADD_0] >> rpt strip_tac >> fs []
QED
Theorem ctl_rd:
  lay p k m sp t0 /\ (!c. ~rgn sp 40 c ==> A'.M c = A.M c) /\ d + 4 <= 56 ==> rd4 A' (k + n2w d) = rd4 A (k + n2w d)
Proof
  strip_tac >> irule rd4_keep >> rpt strip_tac >>
  `k + n2w d + n2w j = k + n2w (d + j)` by rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  pop_assum SUBST1_TAC >> qpat_x_assum `!c. _` irule >>
  mp_tac (Q.INST [`d` |-> `d + j`] ctl_not_stk) >> impl_tac >- (asm_rewrite_tac [] >> decide_tac) >> simp_tac std_ss []
QED
Theorem rd4_above:
  (!c. ~rgn a n c ==> A'.M c = A.M c) /\ n <= i /\ i < 4294967292 ==> rd4 A' (a + n2w i) = rd4 A (a + n2w i)
Proof
  strip_tac >> irule rd4_keep >> rpt strip_tac >> qpat_x_assum `!c. _` irule >>
  rewrite_tac [rgn_def, GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_EQ_ADD_LCANCEL] >> rpt strip_tac >>
  `i + j < 4294967296 /\ j' < 4294967296` by decide_tac >> fs [n2w_11]
QED
Theorem rd4_with:
  rd4 (A with R := r) a = rd4 A a /\ rd4 (A with E := e) a = rd4 A a /\ rd4 (A with F := f) a = rd4 A a
Proof
  simp [rd4_def]
QED
Theorem entry_e1:
  A.E = fb /\ A.R ESP = sp + 40w /\ stk_ok A sp /\ rd4 A (sp + 44w) = k /\ rd4 A (sp + 48w) = stp ==>
  ?A1. arun 7 fb entry_code A = SOME A1 /\ A1.E = fb + 13w /\ A1.RD = A.RD /\ A1.WR = A.WR /\ A1.B = A.B /\
       A1.R ESP = sp + 20w /\ A1.R EDI = k /\ (!r. r <> ESP /\ r <> EAX /\ r <> EDI ==> A1.R r = A.R r) /\
       (!c. ~rgn sp 40 c ==> A1.M c = A.M c) /\
       rd4 A1 (sp + 20w) = stp /\ rd4 A1 (sp + 24w) = A.R EDI /\ rd4 A1 (sp + 28w) = A.R ESI /\
       rd4 A1 (sp + 32w) = A.R EBX /\ rd4 A1 (sp + 36w) = A.R EBP
Proof
  rewrite_tac [stk_ok_def, listTheory.EVERY_DEF] >> BETA_TAC >> strip_tac >>
  mp_tac seg1 >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `aseq entry1 A = SOME A1` >>
  mp_tac (Q.INST [`is` |-> `entry1`, `cs` |-> `entry_code`, `h` |-> `0`, `base` |-> `fb`, `A'` |-> `A1`] seq_straight) >>
  impl_tac >- (asm_rewrite_tac [code_entry, WORD_ADD_0, entry_lens] >> rewrite_tac [entry1_def] >> EVAL_TAC) >>
  rewrite_tac [entry_lens, EVAL ``LENGTH entry1``] >> strip_tac >> qexists_tac `A1` >> asm_rewrite_tac [] >>
  simp_tac (srw_ss ()) [Abbr `A1`, wr4_fields, combinTheory.APPLY_UPDATE_THM] >> rpt conj_tac
  >- (rpt strip_tac >> simp [Q.INST [`n` |-> `40`] wr4_rgn])
  >> simp [rd4_with, rd4_wr4_same, rd4_wr4_apart, apart4_lt]
QED
Theorem entry_e2:
  A1.E = fb + 13w /\ A1.R ESP = sp + 20w /\ A1.R EDI = k /\ stk_ok A1 sp /\ lay p k m sp t0 /\
  rd_ok4 A1 (k + 32w) /\ rd_ok4 A1 (k + 40w) /\ rd_ok4 A1 (k + 48w) /\
  rd4 A1 (k + 32w) = ebp /\ rd4 A1 (k + 40w) = m /\ rd4 A1 (k + 48w) = n2w z /\ z < 4294967296 ==>
  ?n A4. arun n fb entry_code A1 = SOME A4 /\ A4.E = fb + 93w /\ A4.RD = A1.RD /\ A4.WR = A1.WR /\ A4.B = A1.B /\
         A4.R EDI = k /\ A4.R ESI = m /\ A4.R EBP = ebp /\ A4.R ESP = sp /\ A4.R EBX = A1.R EBX /\
         (!c. ~rgn sp 20 c ==> A4.M c = A1.M c) /\ rd4 A4 (sp + 16w) = fb + 93w /\
         rd4 A4 sp = n2w z /\ rd4 A4 (sp + 4w) = n2w (z - 1) /\ rd4 A4 (sp + 8w) = n2w (z - 3) /\
         rd4 A4 (sp + 12w) = n2w (z - 7)
Proof
  rewrite_tac [stk_ok_def, listTheory.EVERY_DEF] >> BETA_TAC >> rewrite_tac [WORD_ADD_0] >> strip_tac >>
  qabbrev_tac `A2 = wr4 A1 (sp + 16w) (fb + 18w) with <| R := (ESP =+ sp + 16w) A1.R; E := fb + 18w |>` >>
  `aexec (Call 0w) A1 = SOME A2` by
    (`sp + 20w - 4w = sp + 16w /\ fb + 13w + 5w = fb + 18w` by simp_tac (srw_ss ()) [] >>
     asm_simp_tac (srw_ss ()) [Abbr `A2`, aexec_def, put_def, next_def, enc_length, wr4_fields]) >>
  `arun 1 fb entry_code A1 = SOME A2` by
    (irule one_in >> rewrite_tac [entry_lens] >> simp_tac std_ss [] >> qexistsl_tac [`13`, `Call 0w`] >> asm_rewrite_tac [code_entry]) >>
  `A2.R ESP = sp + 16w /\ A2.R EDI = k /\ A2.RD = A1.RD /\ A2.WR = A1.WR /\ A2.B = A1.B /\ A2.E = fb + 18w /\
   (!r. r <> ESP ==> A2.R r = A1.R r) /\ rd4 A2 (sp + 16w) = fb + 18w /\ (!c. ~rgn sp 20 c ==> A2.M c = A1.M c)` by
    (simp_tac (srw_ss ()) [Abbr `A2`, wr4_fields, combinTheory.APPLY_UPDATE_THM, rd4_with, rd4_wr4_same] >>
     asm_rewrite_tac [] >> rpt strip_tac >> irule wr4_rgn >> qexists_tac `20` >> asm_rewrite_tac [] >> decide_tac) >>
  `!d. d + 4 <= 56 ==> rd4 A2 (k + n2w d) = rd4 A1 (k + n2w d)` by
    (rpt strip_tac >> mp_tac (Q.INST [`A'` |-> `A2`, `A` |-> `A1`] ctl_rd) >> impl_tac
     >- (asm_rewrite_tac [] >> rpt strip_tac >> qpat_x_assum `!c. ~rgn sp 20 c ==> _` irule >> fs [rgn_def] >>
         rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> simp []) >>
     simp_tac std_ss []) >>
  mp_tac (Q.INST [`A` |-> `A2`] seg2a) >> impl_tac >- (qpat_assum `A2.WR = _` (fn th => rewrite_tac [GEN_ALL (MATCH_MP wr_ok4_same th)]) >>
                qpat_assum `A2.RD = _` (fn th => rewrite_tac [GEN_ALL (MATCH_MP rd_ok4_same th)]) >> asm_rewrite_tac []) >>
  Cases_on `aseq e2a A2` >- rewrite_tac [optionTheory.option_case_def] >> rewrite_tac [optionTheory.option_case_def] >> BETA_TAC >> rename1 `aseq e2a A2 = SOME A3` >> strip_tac >>
  `A3.R ESP = sp + 16w /\ A3.R ECX = n2w z /\ A3.R ESI = m /\ A3.R EBP = ebp /\ A3.R EDI = k /\ A3.R EBX = A1.R EBX /\
   A3.RD = A1.RD /\ A3.WR = A1.WR /\ A3.B = A1.B /\ A3.E = fb + 35w /\ rd4 A3 (sp + 16w) = fb + 93w /\
   (!c. ~rgn sp 20 c ==> A3.M c = A1.M c)` by
    (qpat_x_assum `A3 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss ()) [wr4_fields, combinTheory.APPLY_UPDATE_THM, rd4_with, rd4_wr4_same] >> rpt conj_tac
     >- (first_x_assum (qspec_then `48` mp_tac) >> simp_tac std_ss [] >> asm_rewrite_tac [])
     >- (first_x_assum (qspec_then `40` mp_tac) >> simp_tac std_ss [] >> asm_rewrite_tac [])
     >- (first_x_assum (qspec_then `32` mp_tac) >> simp_tac std_ss [] >> asm_rewrite_tac [])
     >- asm_rewrite_tac []
     >- (first_x_assum (qspec_then `EBX` mp_tac) >> simp_tac (srw_ss ()) [])
     >- asm_rewrite_tac []
     >- asm_rewrite_tac []
     >- asm_rewrite_tac []
     >- (asm_rewrite_tac [] >> simp_tac (srw_ss ()) [])
     >- (asm_rewrite_tac [] >> simp_tac (srw_ss ()) [])
     >> rpt strip_tac >> `(wr4 A2 (sp + 16w) (fb + 93w)).M c = A2.M c` by (irule wr4_rgn >> qexists_tac `20` >> simp []) >>
     simp []) >>
  qpat_x_assum `A3 = _` kall_tac >>
  mp_tac (Q.INST [`A` |-> `A3`] lims_run) >> impl_tac >- (qpat_assum `A3.WR = _` (fn th => rewrite_tac [GEN_ALL (MATCH_MP wr_ok4_same th)]) >> asm_rewrite_tac []) >>
  disch_then (qx_choose_then `A4` strip_assume_tac) >>
  `aseq entry2 A2 = SOME A4` by
    (`entry2 = e2a ++ (lim_code 7w ++ lim_code 3w ++ lim_code 1w ++ [Push ECX])` by
       rewrite_tac [entry2_split, listTheory.APPEND_ASSOC] >>
     pop_assum SUBST1_TAC >> once_rewrite_tac [aseq_append] >> qpat_assum `aseq e2a A2 = _` SUBST1_TAC >>
     simp_tac std_ss [optionTheory.option_case_def] >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`is` |-> `entry2`, `cs` |-> `entry_code`, `h` |-> `18`, `base` |-> `fb`, `A` |-> `A2`, `A'` |-> `A4`]
            seq_straight) >>
  impl_tac >- (asm_rewrite_tac [code_entry, entry_lens] >> rewrite_tac [entry2_def, lim_code_def] >> EVAL_TAC) >>
  rewrite_tac [entry_lens] >> strip_tac >>
  qexistsl_tac [`1 + LENGTH entry2`, `A4`] >> rpt conj_tac
  >- (irule arun_chain >> qexists_tac `A2` >> asm_rewrite_tac [])
  >- (asm_rewrite_tac [] >> simp_tac (srw_ss ()) [])
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- (`A4.R EDI = A3.R EDI` by (qpat_assum `!r. r <> EAX /\ _ ==> _` (qspec_then `EDI` mp_tac) >> simp_tac (srw_ss ()) []) >> metis_tac [])
  >- (`A4.R ESI = A3.R ESI` by (qpat_assum `!r. r <> EAX /\ _ ==> _` (qspec_then `ESI` mp_tac) >> simp_tac (srw_ss ()) []) >> metis_tac [])
  >- (`A4.R EBP = A3.R EBP` by (qpat_assum `!r. r <> EAX /\ _ ==> _` (qspec_then `EBP` mp_tac) >> simp_tac (srw_ss ()) []) >> metis_tac [])
  >- asm_rewrite_tac []
  >- (`A4.R EBX = A3.R EBX` by (qpat_assum `!r. r <> EAX /\ _ ==> _` (qspec_then `EBX` mp_tac) >> simp_tac (srw_ss ()) []) >> metis_tac [])
  >- (rpt strip_tac >> `~rgn sp 16 c` by (fs [rgn_def] >> rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> simp []) >>
      metis_tac [])
  >- (mp_tac (Q.INST [`A'` |-> `A4`, `A` |-> `A3`, `a` |-> `sp`, `n` |-> `16`, `i` |-> `16`] rd4_above) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then SUBST1_TAC >> asm_rewrite_tac [])
  >> asm_rewrite_tac []
QED
Theorem stk_ok_same:
  A'.RD = A.RD /\ A'.WR = A.WR ==> (stk_ok A' sp <=> stk_ok A sp)
Proof
  strip_tac >> `(!a. rd_ok4 A' a <=> rd_ok4 A a) /\ (!a. wr_ok4 A' a <=> wr_ok4 A a)` by metis_tac [rd_ok4_same, wr_ok4_same] >>
  asm_rewrite_tac [stk_ok_def]
QED
Theorem rgn_mono:
  ~rgn a n c /\ m <= n ==> ~rgn a m c
Proof
  rw [rgn_def] >> rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> simp []
QED
Theorem entry_run:
  A.E = fb /\ A.R ESP = sp + 40w /\ stk_ok A sp /\ rd4 A (sp + 44w) = k /\ rd4 A (sp + 48w) = stp /\
  lay p k m sp t0 /\ rd_ok4 A (k + 32w) /\ rd_ok4 A (k + 40w) /\ rd_ok4 A (k + 48w) /\
  rd4 A (k + 32w) = ebp /\ rd4 A (k + 40w) = m /\ rd4 A (k + 48w) = n2w p.mem_size /\ p.mem_size < 4294967296 ==>
  ?n A'. arun n fb entry_code A = SOME A' /\ A'.E = fb + 93w /\ A'.RD = A.RD /\ A'.WR = A.WR /\ A'.B = A.B /\
         A'.R EDI = k /\ A'.R ESI = m /\ A'.R EBP = ebp /\ A'.R ESP = sp /\
         (!c. ~rgn sp 40 c ==> A'.M c = A.M c) /\
         rd4 A' (sp + 16w) = fb + 93w /\ rd4 A' (sp + 20w) = stp /\ rd4 A' (sp + 24w) = A.R EDI /\
         rd4 A' (sp + 28w) = A.R ESI /\ rd4 A' (sp + 32w) = A.R EBX /\ rd4 A' (sp + 36w) = A.R EBP /\ lims_at p A'
Proof
  strip_tac >>
  qpat_assum `stk_ok A sp` (strip_assume_tac o REWRITE_RULE [WORD_ADD_0] o BETA_RULE o
                            REWRITE_RULE [stk_ok_def, listTheory.EVERY_DEF]) >>
  mp_tac entry_e1 >> impl_tac >- asm_rewrite_tac [] >> disch_then (qx_choose_then `A1` strip_assume_tac) >>
  `!d. d + 4 <= 56 ==> rd4 A1 (k + n2w d) = rd4 A (k + n2w d)` by
    (rpt strip_tac >> mp_tac (Q.INST [`A'` |-> `A1`] ctl_rd) >> asm_rewrite_tac [] >> simp_tac std_ss []) >>
  `rd4 A1 (k + 32w) = ebp /\ rd4 A1 (k + 40w) = m /\ rd4 A1 (k + 48w) = n2w p.mem_size` by
    (qpat_assum `!d. _` (qspec_then `32` mp_tac) >> qpat_assum `!d. _` (qspec_then `40` mp_tac) >>
     qpat_assum `!d. _` (qspec_then `48` mp_tac) >> simp_tac std_ss [] >> rpt strip_tac >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`z` |-> `p.mem_size`] entry_e2) >>
  impl_tac
  >- (qpat_assum `A1.WR = _` (fn th => qpat_assum `A1.RD = _` (fn th2 =>
        rewrite_tac [MATCH_MP stk_ok_same (CONJ th2 th), GEN_ALL (MATCH_MP rd_ok4_same th2)])) >>
      asm_rewrite_tac []) >>
  disch_then (qx_choosel_then [`n`, `A4`] strip_assume_tac) >>
  qexistsl_tac [`7 + n`, `A4`] >> rpt conj_tac
  >- (irule arun_chain >> qexists_tac `A1` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- (rpt strip_tac >> `~rgn sp 20 c` by (irule rgn_mono >> qexists_tac `40` >> asm_rewrite_tac [] >> decide_tac) >>
      metis_tac [])
  >- asm_rewrite_tac []
  >- (mp_tac (Q.INST [`A'` |-> `A4`, `A` |-> `A1`, `a` |-> `sp`, `n` |-> `20`, `i` |-> `20`] rd4_above) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then SUBST1_TAC >> asm_rewrite_tac [])
  >- (mp_tac (Q.INST [`A'` |-> `A4`, `A` |-> `A1`, `a` |-> `sp`, `n` |-> `20`, `i` |-> `24`] rd4_above) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then SUBST1_TAC >> asm_rewrite_tac [])
  >- (mp_tac (Q.INST [`A'` |-> `A4`, `A` |-> `A1`, `a` |-> `sp`, `n` |-> `20`, `i` |-> `28`] rd4_above) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then SUBST1_TAC >> asm_rewrite_tac [])
  >- (mp_tac (Q.INST [`A'` |-> `A4`, `A` |-> `A1`, `a` |-> `sp`, `n` |-> `20`, `i` |-> `32`] rd4_above) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then SUBST1_TAC >> asm_rewrite_tac [])
  >- (mp_tac (Q.INST [`A'` |-> `A4`, `A` |-> `A1`, `a` |-> `sp`, `n` |-> `20`, `i` |-> `36`] rd4_above) >>
      impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then SUBST1_TAC >> asm_rewrite_tac [])
  >> rewrite_tac [lims_at_def] >> `A4.RD = A.RD` by asm_rewrite_tac [] >>
  qpat_x_assum `A4.RD = A.RD` (fn th => rewrite_tac [GEN_ALL (MATCH_MP rd_ok4_same th)]) >>
  asm_rewrite_tac [] >> Cases >> rewrite_tac [lim_d_def, lim_def, width_bytes_def, WORD_ADD_0] >> asm_rewrite_tac [] >>
  simp_tac arith_ss []
QED
Theorem code_leave:
  code_has leave_code 0 [SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP] /\ code_has leave_code 10 [Ret]
Proof
  rw [code_has_def, leave_code_def] >- (qexistsl_tac [`[]`, `[Ret]`] >> simp [bytes_def])
  >> qexistsl_tac [`[SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP]`, `[]`] >> EVAL_TAC
QED
Theorem leave_run:
  A.E = lb /\ A.R ESP = sp /\ rd_ok4 A (sp + 24w) /\ rd_ok4 A (sp + 28w) /\ rd_ok4 A (sp + 32w) /\
  rd_ok4 A (sp + 36w) /\ rd_ok4 A (sp + 40w) ==>
  ?A'. arun 6 lb leave_code A = SOME A' /\ A'.E = rd4 A (sp + 40w) /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR /\
       A'.B = A.B /\ A'.R ESP = sp + 44w /\ A'.R EDI = rd4 A (sp + 24w) /\ A'.R ESI = rd4 A (sp + 28w) /\
       A'.R EBX = rd4 A (sp + 32w) /\ A'.R EBP = rd4 A (sp + 36w) /\
       !r. r <> ESP /\ r <> EDI /\ r <> ESI /\ r <> EBX /\ r <> EBP ==> A'.R r = A.R r
Proof
  strip_tac >>
  `case aseq [SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP] A of NONE => F | SOME A5 =>
     A5.E = lb + 10w /\ A5.M = A.M /\ A5.RD = A.RD /\ A5.WR = A.WR /\ A5.B = A.B /\ A5.R ESP = sp + 40w /\
     A5.R EDI = rd4 A (sp + 24w) /\ A5.R ESI = rd4 A (sp + 28w) /\ A5.R EBX = rd4 A (sp + 32w) /\
     A5.R EBP = rd4 A (sp + 36w) /\
     !r. r <> ESP /\ r <> EDI /\ r <> ESI /\ r <> EBX /\ r <> EBP ==> A5.R r = A.R r` by
    (`sp + 24w + 4w = sp + 28w /\ sp + 28w + 4w = sp + 32w /\ sp + 32w + 4w = sp + 36w /\ sp + 36w + 4w = sp + 40w` by
       simp_tac (srw_ss ()) [] >>
     asm_simp_tac (srw_ss ()) ([combinTheory.APPLY_UPDATE_THM, rd_upd, ia32FuncTheory.wr_upd, rd4_with] @ flag_rw2) >> rw [] >> simp []) >>
  Cases_on `aseq [SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP] A` >- fs [] >>
  fs [] >> rename1 `aseq _ A = SOME A5` >>
  mp_tac (Q.INST [`is` |-> `[SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP]`, `cs` |-> `leave_code`, `h` |-> `0`,
                  `base` |-> `lb`, `A'` |-> `A5`] seq_straight) >>
  impl_tac >- (asm_rewrite_tac [code_leave, WORD_ADD_0, entry_lens] >> EVAL_TAC) >>
  rewrite_tac [EVAL ``LENGTH [SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP]``,
               EVAL ``LENGTH (bytes [SpOp BAdd 24w; Pop EDI; Pop ESI; Pop EBX; Pop EBP])``] >> strip_tac >>
  qexists_tac `put A5 ESP (A5.R ESP + 4w) with E := rd4 A5 (A5.R ESP)` >>
  `rd4 A5 = rd4 A` by simp [FUN_EQ_THM, rd4_def] >>
  `rd_ok4 A5 (sp + 40w)` by metis_tac [rd_ok4_same] >>
  conj_tac
  >- (`(6:num) = 5 + 1` by decide_tac >> pop_assum SUBST1_TAC >>
      irule arun_chain >> qexists_tac `A5` >> asm_rewrite_tac [] >> irule one_in >> rewrite_tac [entry_lens] >>
      simp_tac std_ss [] >> qexistsl_tac [`10`, `Ret`] >> asm_rewrite_tac [code_leave] >>
      simp [aexec_def])
  >> simp [put_def, combinTheory.APPLY_UPDATE_THM]
QED
