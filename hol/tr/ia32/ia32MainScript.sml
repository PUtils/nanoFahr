(* NTL to IA-32 (docs/design/translator-ia32.md): the whole function, and what a call of it does.

   body p is the code after the entry: the shared code at 0 (res, the jr table's jump jp at 42, the hand-over hp at 57 and its call
   at 68, the return at 81), then the block of every pc from 92, laid end to end (loc). The jr table follows the leave code.

   inv_at is what holds at res, on the abstract state: the VM's registers, memory, pc and fuel where the control block at k says
   (vm_at), the limits, code base and step address on the stack at sp, the jr table, and the layout (lay): the control block, the
   instance, the stack and the table apart. body_run: from res, with the machine running, the code runs one or more NTL steps
   to the call of the step, with inv_at kept and nothing written but the control block's pc and fuel and the instance.

   On the model: entry_model runs the entry from a call (at_entry) to res (at_res); stop_run, from res with the machine stopped, runs
   to the return; to_call and from_call take one trip through the step, whose effect vm_call_ok asks for, as backend B's does;
   loop_run is the loop to the end. ia32_run_correct: a call of the function, from at_entry, ends where the step's run with the
   fuel it had ends, returned to the caller with ESP 4 above and EBX, ESI, EDI and EBP as they were. sys ext is the machine's step
   (ia32_next) or the host's (ext); Inv is any property of memory that writes to the control block, the instance and the frame keep. *)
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
             mov_code_def, sel_code_def, load_code_def, store_code_def, ld_acc_def, st_acc_def, check_hi_def, check_lo_def, jmp_to_def,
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
Theorem run_nb:
  !n s A'. arun n base is (abs ebp cr s) = SOME A' /\ EVERY (\i. ~blk_ins i) is /\ blk_ok ebp s /\
           code_ok ebp cr base (bytes is) s ==>
           ?t. NRC ia32_next n s t /\ abs ebp cr t = A' /\ blk_ok ebp t /\ code_ok ebp cr base (bytes is) t /\
               ia32Step$frame ebp cr s t
Proof
  Induct
  >- rw [arun_def, ia32StepTheory.frame_refl] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `arun _ _ _ _ = _` mp_tac >> rewrite_tac [arun_def] >>
  `(abs ebp cr s).E = XREAD_EIP s` by simp [abs_proj] >> pop_assum SUBST1_TAC >>
  Cases_on `fetch is (w2n (XREAD_EIP s - base))` >>
  asm_rewrite_tac [optionTheory.option_case_def, optionTheory.NOT_NONE_SOME] >>
  BETA_TAC >> rename1 `fetch _ _ = SOME i` >>
  Cases_on `aexec i (abs ebp cr s)` >> asm_rewrite_tac [optionTheory.option_case_def, optionTheory.NOT_NONE_SOME] >>
  BETA_TAC >> rename1 `aexec i _ = SOME A1` >> strip_tac >>
  drule_all code_fetch >> strip_tac >>
  `~blk_ins i` by (imp_res_tac ia32RunTheory.fetch_mem >> fs [listTheory.EVERY_MEM]) >>
  `?t. X86_NEXT s = SOME t /\ abs ebp cr t = A1 /\ blk_ok ebp t /\ ia32Step$frame ebp cr s t` by metis_tac [ins_step] >>
  `code_ok ebp cr base (bytes is) t` by metis_tac [code_frame] >>
  first_x_assum (qspecl_then [`t`, `A'`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  qexists_tac `t'` >> rw [arithmeticTheory.NRC]
  >- (qexists_tac `t` >> simp [ia32_next_def])
  >> metis_tac [ia32StepTheory.frame_trans]
QED
Theorem code_ok_app:
  code_ok ebp cr base (xs ++ ys) t <=>
  code_ok ebp cr base xs t /\ code_ok ebp cr (base + n2w (LENGTH xs)) ys t
Proof
  rewrite_tac [code_ok_def, listTheory.LENGTH_APPEND, GSYM WORD_ADD_ASSOC, word_add_n2w] >> eq_tac >> rpt strip_tac >>
  TRY ((`EL k (xs ++ ys) = EL k xs` by simp [rich_listTheory.EL_APPEND1]) >>
       qpat_assum `!k. k < LENGTH xs + LENGTH ys ==> _` (qspec_then `k` mp_tac) >> impl_tac >- decide_tac >>
       asm_rewrite_tac [] >> metis_tac [] >> NO_TAC) >>
  TRY ((`EL (LENGTH xs + k) (xs ++ ys) = EL k ys` by simp [rich_listTheory.EL_APPEND2]) >>
       qpat_assum `!k. k < LENGTH xs + LENGTH ys ==> _` (qspec_then `LENGTH xs + k` mp_tac) >> impl_tac >- decide_tac >>
       asm_rewrite_tac [] >> metis_tac [] >> NO_TAC) >>
  (Cases_on `k < LENGTH xs`
  >- ((`EL k (xs ++ ys) = EL k xs` by simp [rich_listTheory.EL_APPEND1]) >>
      qpat_assum `!k. k < LENGTH xs ==> _` (qspec_then `k` mp_tac) >> asm_rewrite_tac [] >> metis_tac [])
  >> (`EL k (xs ++ ys) = EL (k - LENGTH xs) ys /\ LENGTH xs + (k - LENGTH xs) = k /\ k - LENGTH xs < LENGTH ys` by
        simp [rich_listTheory.EL_APPEND2]) >>
     qpat_assum `!k. k < LENGTH ys ==> _` (qspec_then `k - LENGTH xs` mp_tac) >> asm_rewrite_tac [] >> metis_tac [])
QED
Definition sys_def:
  sys ext (a : x86_state # 'w) (b : x86_state # 'w) <=> (ia32_next (FST a) (FST b) /\ SND b = SND a) \/ ext a b
End
Theorem sys_lift:
  RTC ia32_next t t' ==> !w. RTC (sys ext) (t, w) (t', w)
Proof
  qid_spec_tac `t'` >> qid_spec_tac `t` >> ho_match_mp_tac relationTheory.RTC_INDUCT >> rw [relationTheory.RTC_REFL] >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(t', w)` >> simp [sys_def]
QED
Theorem sys_trans:
  RTC (sys ext) a b /\ RTC (sys ext) b c ==> RTC (sys ext) a c
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED
Theorem nrc_rtc:
  NRC R n x y ==> RTC R x y
Proof
  metis_tac [arithmeticTheory.RTC_eq_NRC]
QED
Theorem frame_M:
  ia32Step$frame ebp cr t t' /\ cr a /\ ~inblk ebp a ==> (abs ebp cr t').M a = (abs ebp cr t).M a
Proof
  PairCases_on `t` >> PairCases_on `t'` >>
  rw [ia32StepTheory.frame_def, abs_mrw, xm_def, x86_seq_monadTheory.XREAD_MEM2_def] >> res_tac >> fs []
QED
Theorem vm_at_same:
  A'.B = A.B /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR ==> (vm_at sc p k ebp m s A' <=> vm_at sc p k ebp m s A)
Proof
  rw [vm_at_def, vmv_def, ctl_at_def, w64_at_def, vm_blk_def, rd_ok4_def, wr_ok4_def, rd4_def]
QED
Definition fcode_def:
  fcode p = entry_code ++ body p ++ leave_code
End
Theorem fcode_len:
  LENGTH (bytes (fcode p)) = 93 + loc p p.code_len + 11
Proof
  rewrite_tac [fcode_def, bytes_append, listTheory.LENGTH_APPEND, entry_lens, body_len]
QED
Theorem fcode_ok:
  code_ok ebp cr fb (bytes (fcode p)) t ==>
  code_ok ebp cr fb (bytes entry_code) t /\ code_ok ebp cr (fb + 93w) (bytes (body p)) t /\
  code_ok ebp cr (fb + 93w + n2w (loc p p.code_len)) (bytes leave_code) t
Proof
  rewrite_tac [fcode_def, bytes_append, code_ok_app, listTheory.LENGTH_APPEND, entry_lens, body_len] >>
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> strip_tac >> asm_rewrite_tac []
QED
Theorem abs_regs:
  (abs ebp cr t).R r = XREAD_REG r t /\ (abs ebp cr t).E = XREAD_EIP t
Proof
  simp [abs_proj]
QED
Definition sav_at_def:
  sav_at A sp (sav : word32 list) <=>
    !j. j < 5 ==> rd_ok4 A (sp + n2w (24 + 4 * j)) /\ rd4 A (sp + n2w (24 + 4 * j)) = EL j sav
End
Theorem sav_at_rw:
  sav_at A sp sav <=>
    rd_ok4 A (sp + 24w) /\ rd4 A (sp + 24w) = EL 0 sav /\ rd_ok4 A (sp + 28w) /\ rd4 A (sp + 28w) = EL 1 sav /\
    rd_ok4 A (sp + 32w) /\ rd4 A (sp + 32w) = EL 2 sav /\ rd_ok4 A (sp + 36w) /\ rd4 A (sp + 36w) = EL 3 sav /\
    rd_ok4 A (sp + 40w) /\ rd4 A (sp + 40w) = EL 4 sav
Proof
  rewrite_tac [sav_at_def] >> eq_tac >> rpt strip_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp_tac arith_ss [] >> strip_tac >> asm_rewrite_tac []) >>
  TRY (first_x_assum (qspec_then `0` mp_tac) >> simp_tac arith_ss [] >> strip_tac >> asm_rewrite_tac [] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `1` mp_tac) >> simp_tac arith_ss [] >> strip_tac >> asm_rewrite_tac [] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `2` mp_tac) >> simp_tac arith_ss [] >> strip_tac >> asm_rewrite_tac [] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `3` mp_tac) >> simp_tac arith_ss [] >> strip_tac >> asm_rewrite_tac [] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `4` mp_tac) >> simp_tac arith_ss [] >> strip_tac >> asm_rewrite_tac [] >> NO_TAC) >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4` by decide_tac >> asm_simp_tac arith_ss []
QED
Definition at_res_def:
  at_res sc p k ebp m sp fb stp cr Inv sav s t <=>
    inv_at sc p k ebp m sp (fb + 93w) stp s (abs ebp cr t) /\ XREAD_EIP t = fb + 93w /\ blk_ok ebp t /\
    code_ok ebp cr fb (bytes (fcode p)) t /\ Inv (abs ebp cr t).M /\ sav_at (abs ebp cr t) sp sav /\
    !d. d < 4 * p.code_len ==> cr (tb p (fb + 93w) + n2w d) /\ ~inblk ebp (tb p (fb + 93w) + n2w d)
End
Definition at_end_def:
  at_end sc p k ebp m sp cr Inv sav s t <=>
    vm_at sc p k ebp m s (abs ebp cr t) /\ Inv (abs ebp cr t).M /\ blk_ok ebp t /\
    XREAD_EIP t = EL 4 sav /\ XREAD_REG ESP t = sp + 44w /\ XREAD_REG EDI t = EL 0 sav /\
    XREAD_REG ESI t = EL 1 sav /\ XREAD_REG EBX t = EL 2 sav /\ XREAD_REG EBP t = EL 3 sav
End
Theorem w64_halves:
  w64_at A a v ==> rd_ok4 A a /\ rd_ok4 A (a + 4w) /\ rd4 A a = w2w v /\ rd4 A (a + 4w) = w2w (v >>> 32)
Proof
  rewrite_tac [w64_at_def]
QED
Theorem stop_run:
  at_res sc p k ebp m sp fb stp cr Inv sav s t /\ sc s.stat <> 0w /\ LENGTH (bytes (fcode p)) < 4294967296 ==>
  ?t'. RTC ia32_next t t' /\ at_end sc p k ebp m sp cr Inv sav s t'
Proof
  rewrite_tac [at_res_def] >> strip_tac >>
  `vmv p k m s (abs ebp cr t) /\ ctl_at sc p k ebp m s.stat (abs ebp cr t) /\ (abs ebp cr t).R EDI = k /\ (abs ebp cr t).R ESP = sp /\ (abs ebp cr t).R EBP = ebp /\
   lay p k m sp (tb p (fb + 93w))` by fs [inv_at_def, fixed_def] >>
  `w64_at (abs ebp cr t) k (n2w s.pc) /\ w64_at (abs ebp cr t) (k + 16w) (sc s.stat)` by fs [vmv_def, ctl_at_def] >>
  `k + 16w + 4w = k + 20w` by simp_tac (srw_ss ()) [] >>
  imp_res_tac w64_halves >>
  `LENGTH (bytes (body p)) < 4294967296` by fs [fcode_len, body_len] >>
  `p.code_len < 4294967296` by metis_tac [codes_body] >>
  drule fcode_ok >> strip_tac >>
  mp_tac (Q.INST [`cs` |-> `body p`, `h` |-> `0`, `n` |-> `p.code_len`, `ex` |-> `loc p p.code_len`, `hp0` |-> `68`,
                  `base` |-> `fb + 93w`, `pc` |-> `n2w s.pc`, `st` |-> `sc s.stat`, `A` |-> `abs ebp cr t`] res_in) >>
  impl_tac >- (fs [shared_at, WORD_ADD_0, abs_regs]) >>
  asm_rewrite_tac [] >> disch_then (qx_choosel_then [`n1`, `A1`] strip_assume_tac) >>
  mp_tac (Q.SPECL [`SUC n1`, `t`, `A1`] (Q.INST [`is` |-> `body p`, `base` |-> `fb + 93w`] run_correct)) >>
  impl_tac >- (asm_rewrite_tac [body_ebp] >> fs [abs_regs]) >>
  disch_then (qx_choose_then `t1` strip_assume_tac) >>
  `code_ok ebp cr fb (bytes (fcode p)) t1` by metis_tac [code_frame] >>
  drule fcode_ok >> strip_tac >>
  `A1.R ESP = sp` by fs [keeps_def] >>
  `rd_ok4 A1 (sp + 24w) /\ rd_ok4 A1 (sp + 28w) /\ rd_ok4 A1 (sp + 32w) /\ rd_ok4 A1 (sp + 36w) /\
   rd_ok4 A1 (sp + 40w)` by (fs [sav_at_rw] >> metis_tac [rd_ok4_same]) >>
  mp_tac (Q.INST [`A` |-> `A1`, `lb` |-> `fb + 93w + n2w (loc p p.code_len)`] leave_run) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `A2` strip_assume_tac) >>
  mp_tac (Q.SPECL [`6`, `t1`, `A2`] (Q.INST [`is` |-> `leave_code`, `base` |-> `fb + 93w + n2w (loc p p.code_len)`] run_nb)) >>
  impl_tac >- (asm_rewrite_tac [] >> rewrite_tac [leave_code_def] >> EVAL_TAC) >>
  disch_then (qx_choose_then `t2` strip_assume_tac) >>
  qexists_tac `t2` >> conj_tac
  >- (irule nrc_rtc >> qexists_tac `SUC n1 + 6` >> irule arithmeticTheory.NRC_ADD_I >> metis_tac []) >>
  `rd4 A1 = rd4 (abs ebp cr t)` by simp [FUN_EQ_THM, rd4_def] >>
  `vm_at sc p k ebp m s (abs ebp cr t)` by fs [vm_at_def] >>
  rewrite_tac [at_end_def, GSYM abs_regs] >> asm_rewrite_tac [] >>
  qpat_x_assum `sav_at _ _ _` (strip_assume_tac o REWRITE_RULE [sav_at_rw]) >> asm_rewrite_tac [] >>
  metis_tac [vm_at_same]
QED
Theorem fixed_move:
  fixed sc p k ebp m sp base stp st A /\ ctl_at sc p k ebp m st' A' /\ A'.R EDI = A.R EDI /\ A'.R ESI = A.R ESI /\
  A'.R ESP = A.R ESP /\ A'.R EBP = A.R EBP /\ A'.RD = A.RD /\ A'.WR = A.WR /\
  (!d. d < 24 ==> A'.M (sp + n2w d) = A.M (sp + n2w d)) /\
  (!d. d < 4 * p.code_len ==> A'.M (tb p base + n2w d) = A.M (tb p base + n2w d)) ==>
  fixed sc p k ebp m sp base stp st' A'
Proof
  rewrite_tac [fixed_def] >> strip_tac >>
  `!a. word_out p A' a <=> word_out p A a` by asm_simp_tac std_ss [word_out_def, outside_def, fuel_byte_def] >>
  `(!x. wr_ok4 A' x <=> wr_ok4 A x) /\ (!x. rd_ok4 A' x <=> rd_ok4 A x)` by asm_simp_tac std_ss [wr_ok4_def, rd_ok4_def] >>
  `!d. d + 4 <= 24 ==> rd4 A' (sp + n2w d) = rd4 A (sp + n2w d)` by
    (rpt strip_tac >> irule rd4_same >> rewrite_tac [add_n2w] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  asm_rewrite_tac [] >> rpt conj_tac
  >- (qpat_x_assum `lims_at p A` mp_tac >> rewrite_tac [lims_at_def] >> asm_rewrite_tac [] >> rpt strip_tac
      >- metis_tac [] >>
      qpat_assum `!d. d + 4 <= 24 ==> _` (qspec_then `lim_d wd` mp_tac) >>
      impl_tac >- (`lim_d wd <= 12` by simp [lim_d_le] >> decide_tac) >> disch_then SUBST1_TAC >> metis_tac [])
  >- (qpat_x_assum `fr_at p A base stp` mp_tac >> asm_rewrite_tac [fr_at_def] >> strip_tac >>
      qpat_assum `!d. d + 4 <= 24 ==> _` (qspec_then `16` mp_tac) >>
      qpat_assum `!d. d + 4 <= 24 ==> _` (qspec_then `20` mp_tac) >> simp []) >>
  qpat_x_assum `tab_at p A base _ _` mp_tac >> asm_rewrite_tac [tab_at_def] >> rpt strip_tac >> res_tac >>
  `rd4 A' (tb p base + n2w (4 * i)) = rd4 A (tb p base + n2w (4 * i))` by
    (irule rd4_same >> rewrite_tac [add_n2w] >> rpt strip_tac >> qpat_assum `!d. d < 4 * _ ==> _` irule >> decide_tac) >>
  fs [tb_def]
QED
Definition own_def:
  own p k m sp c <=> rgn k 16 c \/ rgn m p.mem_size c \/ rgn (sp - 12w) 52 c
End
Definition inv_ok_def:
  inv_ok p k m sp Inv <=> !M M'. Inv M /\ (!c. ~own p k m sp c ==> M' c = M c) ==> Inv M'
End
Definition vm_call_ok_def:
  vm_call_ok ext sc fo host p k ebp m stp cr Inv <=>
    !t s (w : 'w).
      vm_at sc p k ebp m s (abs ebp cr t) /\ s.stat = Running /\ Inv (abs ebp cr t).M /\ blk_ok ebp t /\
      XREAD_EIP t = stp /\ rd4 (abs ebp cr t) (XREAD_REG ESP t + 4w) = k /\ rd4 (abs ebp cr t) (XREAD_REG ESP t + 8w) = 0w ==>
      ?t'. RTC (sys ext) (t, w) (t', SND (step fo host p s w)) /\
           vm_at sc p k ebp m (FST (step fo host p s w)) (abs ebp cr t') /\ Inv (abs ebp cr t').M /\ blk_ok ebp t' /\
           ia32Step$frame ebp cr t t' /\ (abs ebp cr t').RD = (abs ebp cr t).RD /\
           (abs ebp cr t').WR = (abs ebp cr t).WR /\
           XREAD_EIP t' = rd4 (abs ebp cr t) (XREAD_REG ESP t) /\ XREAD_REG ESP t' = XREAD_REG ESP t + 4w /\
           XREAD_REG EBX t' = XREAD_REG EBX t /\ XREAD_REG ESI t' = XREAD_REG ESI t /\
           XREAD_REG EDI t' = XREAD_REG EDI t /\ XREAD_REG EBP t' = XREAD_REG EBP t /\
           !c. rgn (XREAD_REG ESP t + 12w) 44 c ==> (abs ebp cr t').M c = (abs ebp cr t).M c
End
Theorem sp_up:
  !sp : word32 d. sp + n2w d = sp - 12w + n2w (12 + d)
Proof
  rewrite_tac [GSYM word_add_n2w, WORD_ADD_ASSOC, WORD_SUB_ADD]
QED
Theorem called_M:
  ~rgn (sp - 12w) 12 c ==> (wr4 (wr4 (wr4 X (sp - 4w) a) (sp - 8w) b) (sp - 12w) d).M c = X.M c
Proof
  strip_tac >>
  `sp - 4w = sp - 12w + n2w 8 /\ sp - 8w = sp - 12w + n2w 4` by simp_tac (srw_ss ()) [] >>
  `!Y. (wr4 Y (sp - 12w) d).M c = Y.M c` by
    (gen_tac >> irule wr4_out >> rpt strip_tac >> qpat_x_assum `~rgn _ _ _` mp_tac >> asm_rewrite_tac [] >>
     irule rgn_in >> decide_tac) >>
  asm_rewrite_tac [] >>
  `!Y w j. j + 4 <= 12 ==> (wr4 Y (sp - 12w + n2w j) w).M c = Y.M c` by
    (rpt strip_tac >> irule wr4_rgn >> qexists_tac `12` >> asm_rewrite_tac []) >>
  asm_simp_tac arith_ss []
QED
Theorem vm_at_keep:
  vm_at sc p k ebp m s A /\ A'.B = A.B /\ A'.RD = A.RD /\ A'.WR = A.WR /\
  (!d. d < 56 ==> A'.M (k + n2w d) = A.M (k + n2w d)) /\
  (!x. x < p.mem_size ==> A'.M (m + n2w x) = A.M (m + n2w x)) ==> vm_at sc p k ebp m s A'
Proof
  rewrite_tac [vm_at_def, vmv_def, ctl_at_def] >> strip_tac >>
  `(!x. wr_ok4 A' x <=> wr_ok4 A x)` by asm_simp_tac std_ss [wr_ok4_def] >>
  `!d. d + 8 <= 56 ==> !v. w64_at A (k + n2w d) v ==> w64_at A' (k + n2w d) v` by
    (rpt strip_tac >> irule w64_keep >> qexists_tac `A` >> asm_rewrite_tac [add_n2w] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac) >>
  `!v. w64_at A k v ==> w64_at A' k v` by
    (qpat_assum `!d. d + 8 <= 56 ==> _` (qspec_then `0` mp_tac) >> simp_tac std_ss [WORD_ADD_0]) >>
  `vm_blk s.regs A'` by fs [vm_blk_def] >>
  asm_rewrite_tac [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (rpt strip_tac >> res_tac >> fs [] >> NO_TAC) >>
  TRY (qpat_assum `!d. d + 8 <= 56 ==> _` (qspec_then `8` mp_tac) >> simp_tac std_ss [] >> disch_then irule >>
       first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (qpat_assum `!d. d + 8 <= 56 ==> _` (qspec_then `16` mp_tac) >> simp_tac std_ss [] >> disch_then irule >>
       first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (rpt strip_tac >> qpat_assum `!d. d + 8 <= 56 ==> _` (qspec_then `24` mp_tac) >> simp_tac std_ss [] >>
       disch_then irule >> res_tac >> NO_TAC) >>
  TRY (qpat_assum `!d. d + 8 <= 56 ==> _` (qspec_then `32` mp_tac) >> simp_tac std_ss [] >> disch_then irule >>
       first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (qpat_assum `!d. d + 8 <= 56 ==> _` (qspec_then `40` mp_tac) >> simp_tac std_ss [] >> disch_then irule >>
       first_assum ACCEPT_TAC >> NO_TAC) >>
  qpat_assum `!d. d + 8 <= 56 ==> _` (qspec_then `48` mp_tac) >> simp_tac std_ss [] >> disch_then irule >>
  first_assum ACCEPT_TAC
QED
Theorem sav_keep:
  sav_at A sp sav /\ A'.RD = A.RD /\ (!d. 24 <= d /\ d < 44 ==> A'.M (sp + n2w d) = A.M (sp + n2w d)) ==>
  sav_at A' sp sav
Proof
  rewrite_tac [sav_at_def] >> rpt strip_tac >> res_tac
  >- metis_tac [rd_ok4_same] >>
  `rd4 A' (sp + n2w (24 + 4 * j)) = rd4 A (sp + n2w (24 + 4 * j))` suffices_by metis_tac [] >>
  irule rd4_keep >> rewrite_tac [add_n2w] >> rpt strip_tac >> first_x_assum irule >> decide_tac
QED
Theorem sp_above:
  d < 4294967272 ==> ~rgn (sp - 12w) 12 (sp + n2w d)
Proof
  strip_tac >> qspecl_then [`sp`, `d`] SUBST1_TAC sp_up >> irule rgn_self >> simp []
QED
Definition at_call_def:
  at_call sc p k ebp m sp fb stp cr Inv sav s t <=>
    vm_at sc p k ebp m s (abs ebp cr t) /\ s.stat = Running /\ Inv (abs ebp cr t).M /\ blk_ok ebp t /\
    XREAD_EIP t = stp /\ XREAD_REG ESP t = sp - 12w /\ rd4 (abs ebp cr t) (sp - 12w) = fb + 93w + 81w /\
    rd4 (abs ebp cr t) (sp - 8w) = k /\ rd4 (abs ebp cr t) (sp - 4w) = 0w /\
    XREAD_REG EDI t = k /\ XREAD_REG ESI t = m /\ XREAD_REG EBP t = ebp /\
    fixed sc p k ebp m sp (fb + 93w) stp s.stat ((abs ebp cr t) with R := (ESP =+ sp) (abs ebp cr t).R) /\
    sav_at (abs ebp cr t) sp sav /\ code_ok ebp cr fb (bytes (fcode p)) t /\
    !d. d < 4 * p.code_len ==> cr (tb p (fb + 93w) + n2w d) /\ ~inblk ebp (tb p (fb + 93w) + n2w d)
End
Theorem to_call:
  at_res sc p k ebp m sp fb stp cr Inv sav s t /\ s.stat = Running /\ sc Running = 0w /\
  LENGTH (bytes (fcode p)) < 4294967296 /\ inv_ok p k m sp Inv ==>
  ?j s1 t2. run fo host j p s (w : 'w) = (s1, w) /\ RTC ia32_next t t2 /\ at_call sc p k ebp m sp fb stp cr Inv sav s1 t2
Proof
  rewrite_tac [at_res_def] >> strip_tac >>
  `LENGTH (bytes (body p)) < 4294967296` by fs [fcode_len, body_len] >>
  drule fcode_ok >> strip_tac >>
  mp_tac (Q.INST [`base` |-> `fb + 93w`, `A` |-> `abs ebp cr t`] body_run) >>
  impl_tac >- asm_rewrite_tac [abs_regs] >>
  disch_then (qx_choosel_then [`n`, `j`, `s1`, `A1`] strip_assume_tac) >>
  `(abs ebp cr t).R EBP = ebp` by fs [inv_at_def, fixed_def] >>
  mp_tac (Q.SPECL [`n`, `t`, `A1`] (Q.INST [`is` |-> `body p`, `base` |-> `fb + 93w`] run_correct)) >>
  impl_tac >- (asm_rewrite_tac [body_ebp] >> fs [abs_regs]) >>
  disch_then (qx_choose_then `t1` strip_assume_tac) >>
  `A1.R ESP = sp /\ A1.R EDI = k /\ A1.R ESI = m /\ A1.R EBP = ebp /\ wr_ok4 A1 (sp - 4w) /\ wr_ok4 A1 (sp - 8w) /\
   wr_ok4 A1 (sp - 12w) /\ rd_ok4 A1 (sp + 20w) /\ rd4 A1 (sp + 20w) = stp /\ lay p k m sp (tb p (fb + 93w)) /\
   vm_at sc p k ebp m s1 A1 /\ fixed sc p k ebp m sp (fb + 93w) stp s1.stat A1` by
    (fs [inv_at_def, fixed_def, vm_at_def] >> qpat_x_assum `fr_at _ A1 _ _` mp_tac >> rewrite_tac [fr_at_def] >>
     asm_rewrite_tac [] >> simp_tac std_ss []) >>
  mp_tac (Q.INST [`cs` |-> `body p`, `h` |-> `68`, `base` |-> `fb + 93w`, `A` |-> `A1`] call_in) >>
  impl_tac >- asm_rewrite_tac [shared_at] >>
  `fb + 93w + n2w (68 + 13) = fb + 93w + 81w` by simp_tac std_ss [] >> asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `A2 = called A1 (fb + 93w) (68 + 13) stp` >>
  `code_ok ebp cr fb (bytes (fcode p)) t1` by metis_tac [code_frame] >>
  mp_tac (Q.SPECL [`5`, `t1`, `A2`] (Q.INST [`is` |-> `body p`, `base` |-> `fb + 93w`] run_correct)) >>
  `XREAD_REG EBP t1 = ebp` by
    (qpat_assum `abs ebp cr t1 = A1` (fn th => mp_tac (AP_THM (AP_TERM ``ast_R`` th) ``EBP``)) >>
     rewrite_tac [abs_regs] >> asm_rewrite_tac []) >>
  impl_tac >- asm_rewrite_tac [body_ebp] >>
  disch_then (qx_choose_then `t2` strip_assume_tac) >>
  qexistsl_tac [`j`, `s1`, `t2`] >> asm_rewrite_tac [] >> conj_tac
  >- (irule nrc_rtc >> qexists_tac `n + 5` >> irule arithmeticTheory.NRC_ADD_I >> metis_tac []) >>
  `A2 = wr4 (wr4 (wr4 A1 (sp - 4w) 0w) (sp - 8w) k) (sp - 12w) (fb + 93w + 81w) with
          <| R := (ESP =+ sp - 12w) ((EAX =+ stp) A1.R); E := stp |>` by
    (qunabbrev_tac `A2` >> asm_rewrite_tac [called_def] >> simp_tac std_ss []) >>
  `!c. ~rgn (sp - 12w) 12 c ==> A2.M c = A1.M c` by
    (rpt strip_tac >> asm_rewrite_tac [ia32InsTheory.ast_accfupds] >> irule called_M >> asm_rewrite_tac []) >>
  `A2.RD = A1.RD /\ A2.WR = A1.WR /\ A2.B = A1.B /\ A2.E = stp /\ A2.R ESP = sp - 12w /\ A2.R EDI = k /\
   A2.R ESI = m /\ A2.R EBP = ebp` by (asm_rewrite_tac [] >> simp_tac (srw_ss ()) [wr4_fields, combinTheory.APPLY_UPDATE_THM] >>
                                       asm_rewrite_tac []) >>
  `rd4 A2 (sp - 12w) = fb + 93w + 81w /\ rd4 A2 (sp - 8w) = k /\ rd4 A2 (sp - 4w) = 0w` by
    (`sp - 8w = sp - 12w + n2w 4 /\ sp - 4w = sp - 12w + n2w 8` by simp_tac (srw_ss ()) [] >>
     qpat_x_assum `A2 = _` SUBST1_TAC >> asm_rewrite_tac [rd4_with] >>
     simp_tac std_ss [rd4_wr4_same, rd4_wr4_apart, apart4_0, apart4_lt]) >>
  qpat_x_assum `A2 = _` kall_tac >>
  `!d. d < 56 ==> ~rgn (sp - 12w) 12 (k + n2w d)` by
    (rpt gen_tac >> disch_tac >> irule out_rgn >> qexistsl_tac [`56`, `56`] >> fs [lay_def]) >>
  `!x. x < p.mem_size ==> ~rgn (sp - 12w) 12 (m + n2w x)` by
    (rpt gen_tac >> disch_tac >> irule out_rgn >> qexistsl_tac [`56`, `p.mem_size`] >> fs [lay_def]) >>
  `vm_at sc p k ebp m s1 A2` by
    (irule vm_at_keep >> qexists_tac `A1` >> asm_rewrite_tac [] >> rpt strip_tac
     >- (qpat_assum `!c. ~rgn (sp - 12w) 12 c ==> _` irule >> qpat_assum `!d. d < 56 ==> _` irule >> asm_rewrite_tac [])
     >> qpat_assum `!c. ~rgn (sp - 12w) 12 c ==> _` irule >> qpat_assum `!x. x < p.mem_size ==> _` irule >>
        asm_rewrite_tac []) >>
  `abs ebp cr t2 = A2` by asm_rewrite_tac [] >>
  `code_ok ebp cr fb (bytes (fcode p)) t2` by metis_tac [code_frame] >>
  rewrite_tac [at_call_def, GSYM abs_regs] >> asm_rewrite_tac [] >> rpt conj_tac
  >- (qpat_x_assum `inv_ok _ _ _ _ _` (fn th => irule (REWRITE_RULE [inv_ok_def] th)) >>
      qexists_tac `(abs ebp cr t).M` >> asm_rewrite_tac [own_def, DE_MORGAN_THM] >> rpt strip_tac >>
      `~rgn (sp - 12w) 12 c` by (irule rgn_mono >> qexists_tac `52` >> asm_rewrite_tac [] >> decide_tac) >>
      (`A2.M c = A1.M c /\ A1.M c = (abs ebp cr t).M c` suffices_by simp []) >> conj_tac
      >- (qpat_x_assum `!c. ~rgn (sp - 12w) 12 c ==> _` irule >> asm_rewrite_tac [])
      >> qpat_x_assum `!c. ~rgn k 16 c /\ _ ==> _` irule >> asm_rewrite_tac [])
  >- (irule fixed_move >> conj_tac
      >- (`vm_at sc p k ebp m s1 (A2 with R := (ESP =+ sp) A2.R)` by
            (mp_tac (Q.INST [`A'` |-> `A2 with R := (ESP =+ sp) A2.R`, `A` |-> `A2`, `s` |-> `s1`] vm_at_same) >>
             simp_tac (srw_ss ()) [] >> asm_rewrite_tac []) >>
          fs [vm_at_def] >> qpat_x_assum `s1.stat = Running` (fn th => rewrite_tac [SYM th]) >> asm_rewrite_tac []) >>
      qexistsl_tac [`A1`, `s1.stat`] >> asm_rewrite_tac [] >>
      simp_tac (srw_ss ()) [combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac [] >> rpt conj_tac
      >- (rpt strip_tac >> qpat_assum `!c. ~rgn (sp - 12w) 12 c ==> _` irule >> irule sp_above >> decide_tac)
      >> rpt strip_tac >> qpat_assum `!c. ~rgn (sp - 12w) 12 c ==> _` irule >> once_rewrite_tac [WORD_ADD_COMM] >>
         irule out_rgn >> qexistsl_tac [`56`, `4 * p.code_len`] >> fs [lay_def])
  >> irule sav_keep >> qexists_tac `abs ebp cr t` >> asm_rewrite_tac [] >> rpt strip_tac >>
     `~rgn (sp - 12w) 12 (sp + n2w d)` by (irule sp_above >> decide_tac) >>
     `~rgn k 16 (sp + n2w d) /\ ~rgn m p.mem_size (sp + n2w d)` by (irule stk_out >> metis_tac []) >>
     metis_tac []
QED
Theorem from_call:
  at_call sc p k ebp m sp fb stp cr Inv sav s1 t2 /\ vm_call_ok ext sc fo host p k ebp m stp cr Inv /\
  LENGTH (bytes (fcode p)) < 4294967296 ==>
  ?t4. RTC (sys ext) (t2, w) (t4, SND (step fo host p s1 w)) /\
       at_res sc p k ebp m sp fb stp cr Inv sav (FST (step fo host p s1 w)) t4
Proof
  rewrite_tac [at_call_def] >> strip_tac >>
  `LENGTH (bytes (body p)) < 4294967296` by fs [fcode_len, body_len] >>
  qpat_x_assum `vm_call_ok _ _ _ _ _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [vm_call_ok_def]) >>
  disch_then (qspecl_then [`t2`, `s1`, `w`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac [] >> `sp - 12w + 4w = sp - 8w /\ sp - 12w + 8w = sp - 4w` by simp_tac (srw_ss ()) [] >>
      asm_rewrite_tac []) >>
  disch_then (qx_choose_then `t3` strip_assume_tac) >>
  qabbrev_tac `s2 = FST (step fo host p s1 w)` >>
  `(abs ebp cr t3).E = fb + 93w + n2w 81` by asm_rewrite_tac [abs_regs] >>
  mp_tac (Q.INST [`cs` |-> `body p`, `h` |-> `81`, `r` |-> `0`, `base` |-> `fb + 93w`, `A` |-> `abs ebp cr t3`] ret_in) >>
  impl_tac >- asm_rewrite_tac [shared_at] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `arun 2 _ _ _ = SOME A4` >>
  `code_ok ebp cr fb (bytes (fcode p)) t3` by metis_tac [code_frame] >>
  `XREAD_REG EBP t3 = ebp` by asm_rewrite_tac [] >>
  mp_tac (Q.SPECL [`2`, `t3`, `A4`] (Q.INST [`is` |-> `body p`, `base` |-> `fb + 93w`] run_correct)) >>
  impl_tac >- (asm_rewrite_tac [body_ebp] >> metis_tac [fcode_ok]) >>
  disch_then (qx_choose_then `t4` strip_assume_tac) >>
  qexists_tac `t4` >> conj_tac
  >- (irule sys_trans >> qexists_tac `(t3, SND (step fo host p s1 w))` >> asm_rewrite_tac [] >>
      irule sys_lift >> irule nrc_rtc >> metis_tac []) >>
  `code_ok ebp cr fb (bytes (fcode p)) t4` by metis_tac [code_frame] >>
  `A4.B = (abs ebp cr t3).B /\ A4.M = (abs ebp cr t3).M /\ A4.RD = (abs ebp cr t3).RD /\ A4.WR = (abs ebp cr t3).WR /\
   A4.E = fb + 93w /\ A4.R ESP = sp /\ A4.R EDI = k /\ A4.R ESI = m /\ A4.R EBP = ebp` by
    (qunabbrev_tac `A4` >> simp_tac (srw_ss ()) [combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac [abs_regs] >>
     simp_tac (srw_ss ()) []) >>
  `vm_at sc p k ebp m s2 A4` by metis_tac [vm_at_same] >>
  `!d. d < 44 ==> (abs ebp cr t3).M (sp + n2w d) = (abs ebp cr t2).M (sp + n2w d)` by
    (rpt strip_tac >> qpat_x_assum `!c. rgn _ 44 c ==> _` irule >>
     `XREAD_REG ESP t2 + 12w = sp` by (asm_rewrite_tac [] >> simp_tac (srw_ss ()) []) >>
     asm_rewrite_tac [] >> irule rgn_in >> asm_rewrite_tac []) >>
  rewrite_tac [at_res_def, GSYM abs_regs] >> asm_rewrite_tac [] >> rpt conj_tac
  >- (rewrite_tac [inv_at_def] >> conj_tac >- fs [vm_at_def] >>
      irule fixed_move >> conj_tac >- fs [vm_at_def] >>
      qexistsl_tac [`abs ebp cr t2 with R := (ESP =+ sp) (abs ebp cr t2).R`, `s1.stat`] >> asm_rewrite_tac [] >>
      simp_tac (srw_ss ()) [combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac [abs_regs] >> rpt conj_tac
      >- (rpt strip_tac >> first_x_assum irule >> decide_tac)
      >> rpt strip_tac >> once_rewrite_tac [WORD_ADD_COMM] >> irule frame_M >> metis_tac [])
  >> irule sav_keep >> qexists_tac `abs ebp cr t2` >> asm_rewrite_tac [] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac
QED
Theorem loop_run:
  !f s t (w : 'w).
    s.fuel = f /\ at_res sc p k ebp m sp fb stp cr Inv sav s t /\ sc Running = 0w /\
    (!st. st <> Running ==> sc st <> 0w) /\ LENGTH (bytes (fcode p)) < 4294967296 /\ inv_ok p k m sp Inv /\
    vm_call_ok ext sc fo host p k ebp m stp cr Inv ==>
    ?t'. RTC (sys ext) (t, w) (t', SND (run fo host (SUC s.fuel) p s w)) /\
         at_end sc p k ebp m sp cr Inv sav (FST (run fo host (SUC s.fuel) p s w)) t'
Proof
  completeInduct_on `f` >> rpt strip_tac >> qpat_x_assum `s.fuel = f` (SUBST_ALL_TAC o SYM) >>
  reverse (Cases_on `s.stat = Running`)
  >- (`sc s.stat <> 0w` by metis_tac [] >>
      mp_tac stop_run >> impl_tac >- asm_rewrite_tac [] >> strip_tac >> qexists_tac `t'` >>
      asm_simp_tac std_ss [run_stopped] >> irule sys_lift >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`w` |-> `w`] to_call) >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`j`, `s1`, `t2`] strip_assume_tac) >>
  mp_tac (INST_TYPE [alpha |-> ``:'w``] from_call) >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `t4` strip_assume_tac) >>
  `s1.stat = Running` by fs [at_call_def] >>
  `?s2 w2. step fo host p s1 w = (s2, w2)` by metis_tac [pairTheory.pair_CASES] >>
  qpat_x_assum `step _ _ _ _ _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  imp_res_tac run_fuel >>
  `run fo host (SUC s.fuel) p s w = run fo host (SUC s.fuel) p s2 w2`
    by (`s.fuel < j + (1 + SUC s.fuel)` by decide_tac >>
        `run fo host (SUC s.fuel) p s w = run fo host (j + (1 + SUC s.fuel)) p s w` by metis_tac [run_long] >>
        pop_assum SUBST1_TAC >> once_rewrite_tac [run_add] >> asm_simp_tac std_ss [LET_THM] >>
        once_rewrite_tac [run_add] >> asm_simp_tac std_ss [run_1r, LET_THM]) >>
  `RTC (sys ext) (t, w) (t4, w2)`
    by (irule sys_trans >> qexists_tac `(t2, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  reverse (Cases_on `s2.stat = Running`)
  >- (`run fo host (SUC s.fuel) p s2 w2 = (s2, w2)` by metis_tac [run_stopped] >>
      `sc s2.stat <> 0w` by metis_tac [] >>
      mp_tac (Q.INST [`s` |-> `s2`, `t` |-> `t4`] stop_run) >> impl_tac >- asm_rewrite_tac [] >>
      disch_then (qx_choose_then `t5` strip_assume_tac) >> qexists_tac `t5` >> asm_simp_tac std_ss [] >>
      irule sys_trans >> qexists_tac `(t4, w2)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  `s2.fuel + 1 <= s1.fuel` by metis_tac [run_fuel, run_1r] >>
  `s2.fuel < s.fuel /\ s2.fuel < SUC s.fuel` by decide_tac >>
  `run fo host (SUC s.fuel) p s2 w2 = run fo host (SUC s2.fuel) p s2 w2` by metis_tac [run_long] >>
  first_x_assum (qspec_then `s2.fuel` mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`s2`, `t4`, `w2`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `t6` strip_assume_tac) >> qexists_tac `t6` >> asm_rewrite_tac [] >>
  irule sys_trans >> qexists_tac `(t4, w2)` >> asm_rewrite_tac []
QED
Theorem rgn_shift:
  rgn sp n c ==> rgn (sp - 12w) (n + 12) c
Proof
  rewrite_tac [rgn_def] >> strip_tac >> qexists_tac `12 + j` >> conj_tac >- decide_tac >>
  asm_rewrite_tac [] >> MATCH_ACCEPT_TAC sp_off
QED
Theorem mem_not_stk:
  lay p k m sp t0 /\ x < p.mem_size ==> ~rgn sp 40 (m + n2w x)
Proof
  strip_tac >> `~rgn (sp - 12w) 56 (m + n2w x)` by (irule out_rgn >> qexistsl_tac [`56`, `p.mem_size`] >> fs [lay_def]) >>
  `~rgn (sp - 12w) (40 + 12) (m + n2w x)` by (irule rgn_mono >> qexists_tac `56` >> asm_rewrite_tac [] >> decide_tac) >>
  metis_tac [rgn_shift]
QED
Theorem tab_not_stk:
  lay p k m sp t0 /\ d < 4 * p.code_len ==> ~rgn sp 40 (t0 + n2w d)
Proof
  strip_tac >> `~rgn (sp - 12w) 56 (t0 + n2w d)` by (irule out_rgn >> qexistsl_tac [`56`, `4 * p.code_len`] >> fs [lay_def]) >>
  `~rgn (sp - 12w) (40 + 12) (t0 + n2w d)` by (irule rgn_mono >> qexists_tac `56` >> asm_rewrite_tac [] >> decide_tac) >>
  metis_tac [rgn_shift]
QED
Theorem out_word:
  A.R EDI = k /\ A.R ESI = m /\ (!j. j < 4 ==> ~rgn k 16 (x + n2w j) /\ ~rgn m p.mem_size (x + n2w j)) ==>
  word_out p A x
Proof
  rw [word_out_def, outside_def, fuel_byte_def] >> res_tac >> fs [rgn_def] >> rpt strip_tac >>
  res_tac >> fs []
QED
Theorem w2w32:
  !x : word32. (w2w (w2w x : word64) : word32) = x
Proof
  BBLAST_TAC
QED
Theorem ctl_vals:
  ctl_at sc p k ebp m st A ==>
  rd_ok4 A (k + 32w) /\ rd_ok4 A (k + 40w) /\ rd_ok4 A (k + 48w) /\ rd4 A (k + 32w) = ebp /\ rd4 A (k + 40w) = m /\
  rd4 A (k + 48w) = n2w p.mem_size /\ p.mem_size < 4294967296
Proof
  rewrite_tac [ctl_at_def, w64_at_def, w2w32] >> strip_tac >> asm_rewrite_tac [] >>
  fs [w2w_n2w, bitTheory.BITS_ZERO3]
QED
Theorem stk_word:
  lay p k m sp t0 /\ A.R EDI = k /\ A.R ESI = m /\ d + 4 <= 44 ==> word_out p A (sp + n2w d)
Proof
  strip_tac >> mp_tac (Q.INST [`x` |-> `sp + n2w d`] out_word) >> asm_rewrite_tac [] >> disch_then irule >>
  rpt gen_tac >> strip_tac >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  mp_tac (Q.INST [`d` |-> `d + j`] stk_out) >> impl_tac >- (asm_rewrite_tac [] >> decide_tac) >> simp_tac std_ss []
QED
Theorem tab_word:
  lay p k m sp t0 /\ A.R EDI = k /\ A.R ESI = m /\ i < p.code_len ==> word_out p A (t0 + n2w (4 * i))
Proof
  strip_tac >> mp_tac (Q.INST [`x` |-> `t0 + n2w (4 * i)`] out_word) >> asm_rewrite_tac [] >> disch_then irule >>
  rpt gen_tac >> strip_tac >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  mp_tac (Q.INST [`d` |-> `4 * i + j`] tab_out) >> impl_tac >- (asm_rewrite_tac [] >> decide_tac) >> simp_tac std_ss []
QED
Theorem entry_code_nb:
  EVERY (\i. ~blk_ins i) entry_code
Proof
  rewrite_tac [entry_code_def, entry1_def, entry2_def] >> EVAL_TAC
QED
Definition at_entry_def:
  at_entry sc p k ebp m sp fb stp cr Inv s t <=>
    vm_at sc p k ebp m s (abs ebp cr t) /\ Inv (abs ebp cr t).M /\ blk_ok ebp t /\
    XREAD_EIP t = fb /\ XREAD_REG ESP t = sp + 40w /\ stk_ok (abs ebp cr t) sp /\
    rd4 (abs ebp cr t) (sp + 44w) = k /\ rd4 (abs ebp cr t) (sp + 48w) = stp /\
    lay p k m sp (tb p (fb + 93w)) /\ code_ok ebp cr fb (bytes (fcode p)) t /\
    (!i. i < p.code_len ==> rd_ok4 (abs ebp cr t) (tb p (fb + 93w) + n2w (4 * i)) /\
                            rd4 (abs ebp cr t) (tb p (fb + 93w) + n2w (4 * i)) = n2w (loc p i)) /\
    !d. d < 4 * p.code_len ==> cr (tb p (fb + 93w) + n2w d) /\ ~inblk ebp (tb p (fb + 93w) + n2w d)
End
Theorem entry_model:
  at_entry sc p k ebp m sp fb stp cr Inv s t /\ inv_ok p k m sp Inv ==>
  ?t1. RTC ia32_next t t1 /\
       at_res sc p k ebp m sp fb stp cr Inv
         [XREAD_REG EDI t; XREAD_REG ESI t; XREAD_REG EBX t; XREAD_REG EBP t; rd4 (abs ebp cr t) (sp + 40w)] s t1
Proof
  rewrite_tac [at_entry_def] >> strip_tac >>
  `ctl_at sc p k ebp m s.stat (abs ebp cr t)` by fs [vm_at_def] >>
  drule ctl_vals >> strip_tac >>
  mp_tac (Q.INST [`A` |-> `abs ebp cr t`, `t0` |-> `tb p (fb + 93w)`] entry_run) >>
  impl_tac >- asm_rewrite_tac [abs_regs] >>
  disch_then (qx_choosel_then [`n`, `A1`] strip_assume_tac) >>
  drule fcode_ok >> strip_tac >>
  mp_tac (Q.SPECL [`n`, `t`, `A1`] (Q.INST [`is` |-> `entry_code`, `base` |-> `fb`] run_nb)) >>
  impl_tac >- asm_rewrite_tac [entry_code_nb] >>
  disch_then (qx_choose_then `t1` strip_assume_tac) >>
  qexists_tac `t1` >> conj_tac >- (irule nrc_rtc >> metis_tac []) >>
  `code_ok ebp cr fb (bytes (fcode p)) t1` by metis_tac [code_frame] >>
  `(!a. rd_ok4 A1 a <=> rd_ok4 (abs ebp cr t) a) /\ (!a. wr_ok4 A1 a <=> wr_ok4 (abs ebp cr t) a)` by
    metis_tac [rd_ok4_same, wr_ok4_same] >>
  `vm_at sc p k ebp m s A1` by
    (irule vm_at_keep >> qexists_tac `abs ebp cr t` >> asm_rewrite_tac [] >> rpt strip_tac >>
     qpat_assum `!c. ~rgn sp 40 c ==> _` irule >> metis_tac [ctl_not_stk, mem_not_stk]) >>
  `!d. d + 4 <= 44 ==> word_out p A1 (sp + n2w d)` by (rpt strip_tac >> irule stk_word >> metis_tac []) >>
  rewrite_tac [at_res_def, GSYM abs_regs] >> asm_rewrite_tac [] >>
  qpat_assum `stk_ok _ sp` (strip_assume_tac o REWRITE_RULE [WORD_ADD_0] o BETA_RULE o
                            REWRITE_RULE [stk_ok_def, listTheory.EVERY_DEF]) >>
  rpt conj_tac
  >- (rewrite_tac [inv_at_def, fixed_def] >> conj_tac >- fs [vm_at_def] >>
      `ctl_at sc p k ebp m s.stat A1` by fs [vm_at_def] >> asm_rewrite_tac [] >> rpt conj_tac
      >- (rewrite_tac [fr_at_def] >> asm_rewrite_tac [] >>
          qpat_assum `!d. d + 4 <= 44 ==> _` (qspec_then `16` mp_tac) >>
          qpat_assum `!d. d + 4 <= 44 ==> _` (qspec_then `20` mp_tac) >> simp_tac std_ss [])
      >> rewrite_tac [tab_at_def, GSYM tb_def] >> asm_rewrite_tac [] >> gen_tac >> strip_tac >>
         res_tac >> asm_rewrite_tac [] >> conj_tac >- (irule tab_word >> metis_tac []) >>
         `rd4 A1 (tb p (fb + 93w) + n2w (4 * i)) = rd4 (abs ebp cr t) (tb p (fb + 93w) + n2w (4 * i))`
           suffices_by (disch_then SUBST1_TAC >> asm_rewrite_tac []) >>
         irule rd4_keep >> rpt strip_tac >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
         `4 * i + j < 4 * p.code_len` by decide_tac >>
         qpat_assum `!c. ~rgn sp 40 c ==> _` irule >> metis_tac [tab_not_stk])
  >- (qpat_x_assum `inv_ok _ _ _ _ _` (fn th => irule (REWRITE_RULE [inv_ok_def] th)) >>
      qexists_tac `(abs ebp cr t).M` >> asm_rewrite_tac [own_def, DE_MORGAN_THM] >> rpt strip_tac >>
      qpat_assum `!c. ~rgn sp 40 c ==> _` irule >> strip_tac >> imp_res_tac rgn_shift >> fs [])
  >> rewrite_tac [sav_at_rw] >> simp_tac (srw_ss ()) [] >> asm_rewrite_tac [] >>
     mp_tac (Q.INST [`A'` |-> `A1`, `A` |-> `abs ebp cr t`, `a` |-> `sp`, `n` |-> `40`, `i` |-> `40`] rd4_above) >>
     impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> simp_tac std_ss []
QED
Theorem ia32_run_correct:
  !s t (w : 'w).
    at_entry sc p k ebp m sp fb stp cr Inv s t /\ sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
    LENGTH (bytes (fcode p)) < 4294967296 /\ inv_ok p k m sp Inv /\ vm_call_ok ext sc fo host p k ebp m stp cr Inv ==>
    ?t'. RTC (sys ext) (t, w) (t', SND (run fo host (SUC s.fuel) p s w)) /\
         vm_at sc p k ebp m (FST (run fo host (SUC s.fuel) p s w)) (abs ebp cr t') /\
         Inv (abs ebp cr t').M /\ blk_ok ebp t' /\
         XREAD_EIP t' = rd4 (abs ebp cr t) (XREAD_REG ESP t) /\ XREAD_REG ESP t' = XREAD_REG ESP t + 4w /\
         XREAD_REG EDI t' = XREAD_REG EDI t /\ XREAD_REG ESI t' = XREAD_REG ESI t /\
         XREAD_REG EBX t' = XREAD_REG EBX t /\ XREAD_REG EBP t' = XREAD_REG EBP t
Proof
  rpt strip_tac >> mp_tac entry_model >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `t1` strip_assume_tac) >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `t1`, `w`]
           (Q.INST [`sav` |-> `[XREAD_REG EDI t; XREAD_REG ESI t; XREAD_REG EBX t; XREAD_REG EBP t;
                                rd4 (abs ebp cr t) (sp + 40w)]`] loop_run)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `t2` strip_assume_tac) >> qexists_tac `t2` >> conj_tac
  >- (irule sys_trans >> qexists_tac `(t1, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  `XREAD_REG ESP t = sp + 40w` by fs [at_entry_def] >>
  `sp + 40w + 4w = sp + 44w` by simp_tac (srw_ss ()) [GSYM WORD_ADD_ASSOC] >>
  qpat_x_assum `at_end _ _ _ _ _ _ _ _ _ _ _` mp_tac >> rewrite_tac [at_end_def] >> strip_tac >>
  asm_rewrite_tac [] >> simp_tac (srw_ss ()) []
QED
