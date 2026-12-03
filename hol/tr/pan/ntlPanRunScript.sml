(* Backend A's function, proved: a segment is one machine step or leaves the blocks' loop; a block is as many steps as it covers; the
   tree finds the block for the pc; the blocks' loop and the hand-over behind it run the machine until it stops; and tr_body leaves the control block as run leaves the machine. *)
Theory ntlPanRun
Ancestors
  panSem panLang vmProg machine theorems vmStep vmLoop ntl ntlMerge ntlPan ntlPanOps ntlPanStep ntlPanHand
Libs
  preamble wordsLib vmTacsLib

(* ---- Machine facts ---- *)

Theorem tr_block_charge:
  ?rest. FST (tr_block p i) = NCharge 1 i :: rest
Proof
  rw[tr_block_def] >> CASE_TAC >> simp[] >> pairarg_tac >> simp[cost_def, opcode_cost_def]
QED

Theorem step_inline:
  s.stat = Running /\ s.pc < p.code_len /\ tr_block p s.pc = (ops, x) /\ nops_eval fo host p ops s w = (INL s1, w1) ==>
  step fo host p s w = (nexit_eval p s1 x, w1)
Proof
  rw[GSYM translate_step] >> simp[nstep_def, translate_def]
QED

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  rewrite_tac[GSYM translate_run, nrun_add]
QED

Theorem run_long:
  SUC s.fuel <= N ==> run fo host N p s w = run fo host (SUC s.fuel) p s w
Proof
  rpt strip_tac >> `?d. N = SUC s.fuel + d` by (qexists_tac `N - SUC s.fuel` >> decide_tac) >> rw[run_add] >>
  Cases_on `run fo host (SUC s.fuel) p s w` >> simp[] >>
  `q.stat <> Running` by metis_tac[termination_le, pairTheory.FST, LESS_EQ_REFL] >> simp[run_stopped]
QED

Theorem run_oracle:
  !n s w. (SND (run fo ffi_hosts n p s w)).oracle = w.oracle
Proof
  Induct >> simp[run_def] >> rpt gen_tac >> Cases_on `step fo ffi_hosts p s w` >> simp[] >> metis_tac[step_oracle, pairTheory.SND]
QED

Theorem blk_len_pos:
  !L i. 0 < blk_len es L p i
Proof
  Induct >> rw[blk_len_def] >> CASE_TAC >> rw[]
QED

Theorem blk_len_chain:
  !L i l. blk_len es L p i = SUC l ==> !d. d < l ==> ?pc. SND (tr_block p (i + d)) = XGoto (i + d + 1) pc /\ i + d + 1 < p.code_len
Proof
  Induct >- simp[blk_len_def] >> rpt gen_tac >> simp[blk_len_def] >>
  Cases_on `SND (tr_block p i)` >> simp[] >> rw[] >>
  `?l'. blk_len es L p (i + 1) = l'` by simp[] >> `0 < l'` by metis_tac[blk_len_pos] >>
  `?l0. l' = SUC l0` by (qexists_tac `l' - 1` >> decide_tac) >> gvs[] >>
  first_x_assum (qspecl_then [`i + 1`, `l0`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `d` >> simp[] >> first_x_assum (qspec_then `n` mp_tac) >> simp[ADD1]
QED

Theorem starts_bound:
  MEM e (starts p) ==> e < p.code_len
Proof
  simp[starts_def, starts_in_def, MEM_FILTER, MEM_COUNT_LIST]
QED

(* ---- Pancake facts ---- *)

Theorem trel_clock:
  trel k r m c h p s (t with clock := x) <=> trel k r m c h p s t
Proof
  simp[trel_def]
QED

Theorem trel_ffi:
  trel k r m c h p s (t with ffi := x) <=> trel k r m c h p s t
Proof
  simp[trel_def]
QED

(* ---- A segment's body, when its guard is 0 ---- *)

(* What a segment's body leaves when it runs inline: the machine after the segment's operations, nothing written outside the VM's
   words, one tick at most. *)
Definition inl_ok_def:
  inl_ok fo host k r m c h p ops s wd (t : (64, 'ffi) panSem$state) res <=>
    ?s1 L M ck. nops_eval fo host p ops s wd = (INL s1, wd) /\ res = (NONE, t with <| locals := L; memory := M; clock := ck |>) /\
      ck <= t.clock /\ t.clock <= ck + 1 /\ frame k r m h p M t.memory /\
      s1.fuel + 1 = s.fuel /\ s1.pc = s.pc /\ (LENGTH ops = 1 ==> s1.regs = s.regs) /\
      trel k r m c h p s1 (t with <| locals := L; memory := M; clock := ck |>)
End

Theorem op_fuel_pc:
  op_code op = SOME b /\ nop_eval fo host p op s w = (INL s', w') ==> s'.fuel = s.fuel /\ s'.pc = s.pc
Proof
  Cases_on `op` >> rw[op_code_def, nop_eval_def, set_r_def] >> gvs[AllCaseEqs()]
QED

Theorem seg_a:
  trel k r m c h p s t /\ 1 <= s.fuel ==> inl_ok fo host k r m c h p [NCharge 1 j] s wd t (evaluate (charge 1, t))
Proof
  rpt strip_tac >> drule_all charge_correct >> strip_tac >>
  simp[inl_ok_def, nops_eval_def, nop_eval_def, panSemTheory.state_component_equality] >>
  `t with <|locals := t.locals |+ («fuel», ValWord (n2w (s.fuel - 1))); memory := t.memory; clock := t.clock|> =
   t with locals := t.locals |+ («fuel», ValWord (n2w (s.fuel - 1)))` by simp[panSemTheory.state_component_equality] >>
  simp[]
QED

Theorem seg_b:
  trel k r m c h p s t /\ 1 <= s.fuel /\ op_code op = SOME b ==>
  inl_ok fo host k r m c h p [NCharge 1 j; op] s wd t (evaluate (Seq (charge 1) b, t))
Proof
  rpt strip_tac >> drule_all charge_correct >> strip_tac >>
  `nop_eval fo host p (NCharge 1 j) s wd = (INL (s with fuel := s.fuel - 1), wd)` by simp[nop_eval_def] >>
  Cases_on `nop_eval fo host p op (s with fuel := s.fuel - 1) wd` >>
  qmatch_asmsub_abbrev_tac `trel _ _ _ _ _ _ _ T1` >>
  qpat_x_assum `trel _ _ _ _ _ _ s t` kall_tac >> drule_all op_code_correct >> strip_tac >> gvs[] >>
  drule_all op_fuel_pc >> strip_tac >>
  asm_simp_tac (srw_ss()) [inl_ok_def, nops_eval_def, seq_eval] >>
  qexistsl_tac [`(SND (evaluate (b, T1))).locals`, `t.memory`, `t.clock`] >>
  `T1 with locals := (SND (evaluate (b, T1))).locals = t with <|locals := (SND (evaluate (b, T1))).locals; memory := t.memory; clock := t.clock|>`
    by simp[Abbr `T1`, panSemTheory.state_component_equality] >>
  fs[]
QED

Theorem seg_c:
  trel k r m c h p s t /\ 1 <= s.fuel /\ mem_code bb imm nb mop = SOME a /\ in_bounds p (ntl$ea s bb imm) nb /\ core_in t.code /\
  t.clock <> 0 ==>
  inl_ok fo host k r m c h p [NCharge 1 j; NCheck bb imm nb j'; mop] s wd t (evaluate (Seq (charge 1) a, t))
Proof
  rpt strip_tac >> drule_all charge_correct >> strip_tac >>
  qmatch_asmsub_abbrev_tac `trel _ _ _ _ _ _ _ T1` >>
  `T1.clock = t.clock /\ core_in T1.code /\ T1.memory = t.memory` by simp[Abbr `T1`] >>
  `in_bounds p (ntl$ea (s with fuel := s.fuel - 1) bb imm) nb` by fs[ntlTheory.ea_def] >> qpat_x_assum `trel _ _ _ _ _ _ s t` kall_tac >>
  gvs[mem_code_def, AllCaseEqs()] >> `T1.clock <> 0` by simp[]
  >- (qpat_x_assum `a' < 16` assume_tac >> drule_all load_correct >> strip_tac >>
      asm_simp_tac (srw_ss()) [inl_ok_def, nops_eval_def, nop_eval_def, seq_eval, set_r_def] >>
      fs[ntlTheory.ea_def, set_r_def] >>
      qexistsl_tac [`L`, `t.memory`, `t.clock - 1`] >>
      `T1 with <|locals := L; clock := T1.clock - 1|> = t with <|locals := L; memory := t.memory; clock := t.clock - 1|>`
        by simp[Abbr `T1`, panSemTheory.state_component_equality] >>
      fs[] >> simp[Abbr `T1`, panSemTheory.state_component_equality]) >>
  qpat_x_assum `a'' < 16` assume_tac >> drule_all store_correct >> strip_tac >>
  `frame k r m h p M t.memory` by metis_tac[] >>
  asm_simp_tac (srw_ss()) [inl_ok_def, nops_eval_def, nop_eval_def, seq_eval] >>
  fs[ntlTheory.ea_def] >>
  qexistsl_tac [`L`, `M`, `t.clock - 1`] >>
  `T1 with <|locals := L; memory := M; clock := T1.clock - 1|> = t with <|locals := L; memory := M; clock := t.clock - 1|>`
    by simp[Abbr `T1`, panSemTheory.state_component_equality] >>
  fs[] >> simp[Abbr `T1`, panSemTheory.state_component_equality]
QED

(* A segment: its guard, and when the guard is 0, its body inline. *)
Theorem seg_correct:
  trel k r m c h p s t /\ seg_body (NCharge 1 j :: rest) = SOME (g, b) /\ core_in t.code /\ s.fuel <= t.clock ==>
  ?w. eval t g = SOME (ValWord w) /\ (w = 0w ==> inl_ok fo ffi_hosts k r m c h p (NCharge 1 j :: rest) s t.ffi t (evaluate (b, t)))
Proof
  rpt strip_tac >> `s.fuel < 2 ** 64` by fs[trel_def] >>
  `eval t (fuel_low 1) = SOME (ValWord (if s.fuel < 1 then 1w else 0w))` by (irule fuel_low_eval >> simp[] >> metis_tac[]) >>
  gvs[seg_body_def, AllCaseEqs()]
  >- (Cases_on `s.fuel = 0` >> simp[] >> irule seg_a >> simp[])
  >- (Cases_on `s.fuel = 0` >> simp[] >> irule seg_b >> simp[]) >>
  rename1 `mem_code bb imm nb mop` >> `bb < 16 /\ nb < 2 ** 64` by (gvs[mem_code_def, AllCaseEqs(), wb_facts]) >>
  drule_all oob_eval >> disch_then (qspec_then `imm` strip_assume_tac) >>
  rename1 `eval t (oob bb imm nb) = SOME (ValWord w2)` >>
  qexists_tac `(if s.fuel = 0 then 1w else 0w) || w2` >> simp[or_eval, or_zero] >> rw[] >>
  `s.fuel <> 0` by (strip_tac >> fs[]) >> `t.clock <> 0` by decide_tac >> irule seg_c >> fs[]
QED

(* ---- Segments, blocks ---- *)

(* What a block leaves: the machine some steps on, all of them inline, so nothing of the host and at most a tick a step, with its
   registers, pc and fuel in the locals; and it goes round the blocks' loop, having taken a step, or leaves it. *)
Definition blk_ok_def:
  blk_ok fo k r m c h p s (t : (64, 'ffi) panSem$state) (res : 64 result option # (64, 'ffi) panSem$state) <=>
    ?lc M ck n s'. SND res = t with <| locals := lc; memory := M; clock := ck |> /\
      ck <= t.clock /\ t.clock <= ck + n /\ frame k r m h p M t.memory /\
      run fo ffi_hosts n p s t.ffi = (s', t.ffi) /\ n + s'.fuel = s.fuel /\ s'.pc < 2 ** 64 /\
      trel k r m c h p s' (SND res) /\ FLOOKUP lc «pc» = SOME (ValWord (n2w s'.pc)) /\
      (FST res = SOME Continue /\ 0 < n \/ FST res = SOME Break)
End

Theorem blk_ok_cons:
  step fo ffi_hosts p s t.ffi = (s1, t.ffi) /\ s1.fuel + 1 = s.fuel /\ ck1 <= t.clock /\ t.clock <= ck1 + 1 /\
  frame k r m h p M1 t.memory /\ blk_ok fo k r m c h p s1 (t with <| locals := L1; memory := M1; clock := ck1 |>) res ==>
  blk_ok fo k r m c h p s t res
Proof
  rw[blk_ok_def] >> qexistsl_tac [`lc`, `M`, `ck`, `SUC n`, `s'`] >> fs[run_def] >>
  `frame k r m h p M t.memory` by metis_tac[frame_trans] >> simp[]
QED

Theorem pc_bound[local]:
  trel k r m c h p s t /\ s.pc < p.code_len ==> s.pc < 2 ** 64 /\ p.code_len < 2 ** 64 /\ s.stat = Running
Proof
  rw[trel_def, layout_def] >> decide_tac
QED

(* Leaving takes no step: the machine is as it was, at the pc given. *)
Theorem leave_correct:
  trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ s.pc < 2 ** 64 ==>
  FST (evaluate (leave s.pc, t)) = SOME Break /\ blk_ok fo k r m c h p s t (evaluate (leave s.pc, t))
Proof
  strip_tac >> `?v. FLOOKUP t.locals «pc» = SOME (ValWord v)` by fs[trel_def] >>
  `evaluate (leave s.pc, t) = (SOME Break, t with locals := t.locals |+ («pc», ValWord (n2w s.pc)))`
    by (simp[leave_def, seq_eval] >> simp run_ss) >>
  simp[blk_ok_def] >>
  qexistsl_tac [`t.locals |+ («pc», ValWord (n2w s.pc))`, `t.memory`, `t.clock`, `0`, `s`] >>
  simp[run_def, FLOOKUP_UPDATE, trel_set_pc_local, frame_def] >> simp[panSemTheory.state_component_equality] >> fs[]
QED

Theorem mid_correct:
  trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ s.pc = i /\ i < p.code_len /\ i + 1 < p.code_len /\
  SND (tr_block p i) = XGoto (i + 1) pc0 /\ core_in t.code /\ s.fuel <= t.clock ==>
  (FST (evaluate (mid_code i (FST (tr_block p i)), t)) <> NONE /\
   blk_ok fo k r m c h p s t (evaluate (mid_code i (FST (tr_block p i)), t))) \/
  (?s1 lc M ck. evaluate (mid_code i (FST (tr_block p i)), t) = (NONE, t with <| locals := lc; memory := M; clock := ck |>) /\
     ck <= t.clock /\ t.clock <= ck + 1 /\ frame k r m h p M t.memory /\
     step fo ffi_hosts p s t.ffi = (s1, t.ffi) /\ s1.pc = i + 1 /\ s1.fuel + 1 = s.fuel /\
     trel k r m c h p s1 (t with <| locals := lc; memory := M; clock := ck |>))
Proof
  rpt strip_tac >> `s.pc < p.code_len` by simp[] >> drule_all pc_bound >> strip_tac >>
  `?rest. FST (tr_block p i) = NCharge 1 i :: rest` by metis_tac[tr_block_charge] >>
  `tr_block p s.pc = (NCharge 1 i :: rest, XGoto (i + 1) pc0)` by metis_tac[pairTheory.PAIR] >>
  `FST (evaluate (leave i, t)) = SOME Break /\ blk_ok fo k r m c h p s t (evaluate (leave i, t))` by metis_tac[leave_correct] >>
  simp[mid_code_def] >> Cases_on `seg_body (NCharge 1 i :: rest)` >> simp[] >>
  rename1 `seg_body _ = SOME gb` >> Cases_on `gb` >> rename1 `seg_body _ = SOME (g, b)` >> simp[] >>
  drule_all seg_correct >> disch_then (qspec_then `fo` strip_assume_tac) >>
  `evaluate (If g (leave i) b, t) = if w = 0w then evaluate (b, t) else evaluate (leave i, t)`
    by (simp[Once evaluate_def] >> rw[]) >> pop_assum SUBST1_TAC >> Cases_on `w = 0w` >> fs[] >>
  fs[inl_ok_def] >> rpt disj2_tac >>
  qexistsl_tac [`s1 with pc := i + 1`, `L`, `M`, `ck`] >> simp[] >>
  drule_all step_inline >> simp[nexit_eval_def, jump_def] >> strip_tac >>
  `s1.stat = Running` by fs[trel_def] >> simp[machineTheory.state_component_equality] >> irule trel_pc >> simp[]
QED

Theorem last_correct:
  trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ s.pc = i /\ i < p.code_len /\ core_in t.code /\ s.fuel <= t.clock ==>
  blk_ok fo k r m c h p s t (evaluate (last_code p.code_len i (tr_block p i), t))
Proof
  rpt strip_tac >> `s.pc < p.code_len` by simp[] >> drule_all pc_bound >> strip_tac >>
  `?rest. FST (tr_block p i) = NCharge 1 i :: rest` by metis_tac[tr_block_charge] >>
  `?x. tr_block p s.pc = (NCharge 1 i :: rest, x)` by metis_tac[pairTheory.PAIR] >>
  `blk_ok fo k r m c h p s t (evaluate (leave i, t))` by metis_tac[leave_correct] >>
  `tr_block p i = (NCharge 1 i :: rest, x)` by metis_tac[] >> pop_assum SUBST1_TAC >> simp[last_code_def] >>
  Cases_on `seg_body (NCharge 1 i :: rest)` >> fs[] >> rename1 `seg_body _ = SOME gb` >> Cases_on `gb` >>
  rename1 `seg_body _ = SOME (g, b)` >>
  Cases_on `exit_code p.code_len x` >> fs[] >> rename1 `exit_code _ _ = SOME ge` >> Cases_on `ge` >>
  rename1 `exit_code _ _ = SOME (g', e)` >> simp[] >>
  IF_CASES_TAC >> fs[] >>
  drule_all seg_correct >> disch_then (qspec_then `fo` strip_assume_tac) >>
  drule_all exit_guard >> strip_tac >> rename1 `eval t g' = SOME (ValWord w')` >>
  `eval t (Op Or [g; g']) = SOME (ValWord (w || w'))` by metis_tac[or_eval] >>
  qpat_assum `eval t (Op Or _) = _` (fn th => simp[Once evaluate_def, th]) >>
  Cases_on `w || w' = 0w` >> fs[or_zero] >>
  fs[inl_ok_def] >> simp[seq_eval] >>
  `!a pc. x = XJump a pc ==> w2n (s1.regs a) < p.code_len` by (rw[] >> fs[]) >>
  drule_all exit_body >> strip_tac >> simp[] >>
  `s.pc < p.code_len` by simp[] >> drule_all step_inline >> strip_tac >>
  simp[blk_ok_def, panSemTheory.state_component_equality] >>
  qexistsl_tac [`1`, `nexit_eval p s1 x`] >> simp[run_one] >>
  qabbrev_tac `pc' = (nexit_eval p s1 x).pc` >> fs[FLOOKUP_UPDATE] >>
  irule trel_pc >> qpat_x_assum `trel _ _ _ _ _ _ s1 _` (mp_tac o Q.SPEC `n2w pc'` o GEN_ALL o MATCH_MP trel_set_pc_local) >> simp[]
QED

Theorem blk_correct:
  !l i s t. trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ s.pc = i /\ i < p.code_len /\ core_in t.code /\ s.fuel <= t.clock /\
    (!d. d < l ==> ?pc. SND (tr_block p (i + d)) = XGoto (i + d + 1) pc /\ i + d + 1 < p.code_len) ==>
    blk_ok fo k r m c h p s t (evaluate (blk_code p i (SUC l), t))
Proof
  Induct >- (rpt strip_tac >> simp[blk_code_def] >> irule last_correct >> simp[]) >>
  rpt strip_tac >> simp[blk_code_def, seq_eval] >>
  first_assum (qspec_then `0` mp_tac) >> impl_tac >- simp[] >> strip_tac >> fs[] >>
  mp_tac (Q.INST [`pc0` |-> `pc`] (SPEC_ALL mid_correct)) >> impl_tac >- fs[] >> strip_tac
  >- (Cases_on `evaluate (mid_code i (FST (tr_block p i)), t)` >> Cases_on `q` >> fs[]) >>
  fs[] >>
  `blk_ok fo k r m c h p s1 (t with <|locals := lc; memory := M; clock := ck|>)
     (evaluate (blk_code p s1.pc (SUC l), t with <|locals := lc; memory := M; clock := ck|>))`
    by (first_x_assum irule >> fs[] >> rpt strip_tac >>
        first_x_assum (qspec_then `SUC d` mp_tac) >> simp[ADD1]) >>
  `i + 1 = s1.pc` by simp[] >> pop_assum SUBST1_TAC >>
  irule blk_ok_cons >> metis_tac[]
QED

(* ---- The tree, the loop's body, the loop ---- *)

(* The tree runs the block for the pc, or leaves with nothing done. *)
Theorem tree_correct:
  !f es. v < 2 ** 64 /\ (!e. MEM e es ==> e < 2 ** 64) /\ FLOOKUP t.locals «pc» = SOME (ValWord (n2w v)) ==>
    evaluate (tree f es, t) = evaluate (f v, t) \/ evaluate (tree f es, t) = (SOME Break, t)
Proof
  ho_match_mp_tac tree_ind >> rpt gen_tac >> strip_tac >> strip_tac >> ONCE_REWRITE_TAC [tree_def] >> Cases_on `LENGTH es <= 1` >> simp[]
  >- (Cases_on `es` >> simp[evaluate_def] >>
      `h < 18446744073709551616 /\ v < 18446744073709551616` by fs[] >>
      simp ([lv_def] @ run_ss) >> Cases_on `v = h` >> simp[evaluate_def]) >>
  `?w. eval t (Cmp Lower (lv «pc») (Const (n2w (EL (LENGTH es DIV 2) es)))) = SOME (ValWord w)` by simp ([lv_def] @ run_ss) >>
  `!c1 c2. evaluate (If (Cmp Lower (lv «pc») (Const (n2w (EL (LENGTH es DIV 2) es)))) c1 c2, t) =
           if w = 0w then evaluate (c2, t) else evaluate (c1, t)` by (rpt gen_tac >> simp[Once evaluate_def] >> rw[]) >>
  simp[] >>
  `(!e. MEM e (TAKE (LENGTH es DIV 2) es) ==> e < 2 ** 64) /\ (!e. MEM e (DROP (LENGTH es DIV 2) es) ==> e < 2 ** 64)`
    by metis_tac[MEM_TAKE, MEM_DROP_IMP] >>
  Cases_on `w = 0w` >> fs[]
QED

(* One pass of the blocks' loop: the pc's block, or nothing. *)
Theorem blk_tree_correct:
  trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ FLOOKUP t.locals «pc» = SOME (ValWord (n2w s.pc)) /\ s.pc < p.code_len /\
  core_in t.code /\ s.fuel <= t.clock ==>
  blk_ok fo k r m c h p s t (evaluate (blk_tree L p (starts p), t))
Proof
  strip_tac >> drule_all pc_bound >> strip_tac >>
  `!e. MEM e (starts p) ==> e < 2 ** 64` by metis_tac[starts_bound, LESS_TRANS] >>
  qspecl_then [`\i. blk_code p i (blk_len (starts p) L p i)`, `starts p`] mp_tac
    (Q.INST [`v` |-> `s.pc`] (INST_TYPE [alpha |-> ``:'ffi``] tree_correct)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> rewrite_tac[GSYM blk_tree_def] >> BETA_TAC >> strip_tac >>
  pop_assum SUBST1_TAC
  >- (`?l. blk_len (starts p) L p s.pc = SUC l`
        by (qexists_tac `blk_len (starts p) L p s.pc - 1` >> `0 < blk_len (starts p) L p s.pc` by simp[blk_len_pos] >> decide_tac) >>
      drule blk_len_chain >> strip_tac >> asm_rewrite_tac[] >> irule blk_correct >> simp[]) >>
  simp[blk_ok_def] >> qexistsl_tac [`t.locals`, `t.memory`, `t.clock`, `0`, `s`] >>
  `t with <|locals := t.locals; memory := t.memory; clock := t.clock|> = t` by simp[panSemTheory.state_component_equality] >>
  fs[run_def, frame_def]
QED

(* The blocks' loop: it ends with the machine some steps on, n of them, still running, and its registers, pc and fuel in the locals. *)
Theorem blocks_correct:
  !f s t. s.fuel = f /\ trel k r m c h p s (t : (64, 'ffi) panSem$state) /\
    FLOOKUP t.locals «pc» = SOME (ValWord (n2w s.pc)) /\ s.pc < 2 ** 64 /\ core_in t.code /\ 2 * f + 1 <= t.clock ==>
    ?lc M ck n s'. evaluate (blocks L p, t) = (NONE, t with <| locals := lc; memory := M; clock := ck |>) /\
      ck <= t.clock /\ t.clock <= ck + 2 * n + 1 /\ frame k r m h p M t.memory /\
      run fo ffi_hosts n p s t.ffi = (s', t.ffi) /\ n + s'.fuel = s.fuel /\ s'.pc < 2 ** 64 /\
      trel k r m c h p s' (t with <| locals := lc; memory := M; clock := ck |>) /\ FLOOKUP lc «pc» = SOME (ValWord (n2w s'.pc))
Proof
  completeInduct_on `f` >> rpt strip_tac >>
  `p.code_len < 2 ** 64` by (fs[trel_def, layout_def] >> decide_tac) >>
  `s.pc MOD 18446744073709551616 = s.pc /\ p.code_len MOD 18446744073709551616 = p.code_len` by fs[] >>
  `eval t (Cmp Lower (lv «pc») (Const (n2w p.code_len))) = SOME (ValWord (if s.pc < p.code_len then 1w else 0w))`
    by simp ([lv_def, word_lo_n2w] @ run_ss) >>
  rewrite_tac[blocks_def] >> ONCE_REWRITE_TAC [evaluate_def] >> asm_rewrite_tac[] >>
  reverse (Cases_on `s.pc < p.code_len`) >> simp[]
  >- (qexistsl_tac [`t.locals`, `t.memory`, `t.clock`, `0`, `s`] >>
      `t with <|locals := t.locals; memory := t.memory; clock := t.clock|> = t` by simp[panSemTheory.state_component_equality] >>
      simp[run_def, frame_def] >> fs[]) >>
  `t.clock <> 0` by decide_tac >> simp[] >>
  `blk_ok fo k r m c h p s (dec_clock t) (evaluate (blk_tree L p (starts p), dec_clock t))`
    by (irule blk_tree_correct >> simp[dec_clock_def, trel_clock]) >>
  rewrite_tac[fix_clock_eval] >>
  Cases_on `evaluate (blk_tree L p (starts p), dec_clock t)` >>
  qpat_x_assum `blk_ok _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [blk_ok_def]) >>
  fs[] >> gvs[dec_clock_def]
  >- (rewrite_tac[GSYM blocks_def] >>
      qpat_x_assum `!m'. m' < s.fuel ==> _` (qspec_then `s'.fuel` mp_tac) >> impl_tac >- decide_tac >>
      disch_then (qspecl_then [`s'`, `t with <|locals := lc; memory := M; clock := ck|>`] mp_tac) >>
      impl_tac >- (fs[] >> decide_tac) >> simp[] >> strip_tac >>
      rename1 `run fo ffi_hosts n2 p s' t.ffi = (s2, t.ffi)` >>
      `frame k r m h p M' t.memory` by (irule frame_trans >> qexists_tac `M` >> fs[]) >>
      qexistsl_tac [`lc'`, `M'`, `ck'`, `n + n2`, `s2`] >> fs[run_add]) >>
  qexistsl_tac [`lc`, `M`, `ck`, `n`, `s'`] >> fs[]
QED

Theorem body_correct:
  vm_step_ok fo (:'ffi) /\ trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ FLOOKUP t.locals «pc» = SOME (ValWord (n2w s.pc)) /\
  s.pc < 2 ** 64 /\ core_in t.code /\ float_in t.code /\ host_ok t.ffi.oracle /\ step_clock h p + 2 * s.fuel + 2 <= t.clock ==>
  iter_ok fo k r m c h p (step_clock h p + 2) s t (evaluate (loop_body L p, t))
Proof
  rpt strip_tac >> mp_tac (Q.SPECL [`s.fuel`, `s`, `t`] blocks_correct) >> impl_tac >- (fs[] >> decide_tac) >> strip_tac >>
  simp[loop_body_def, seq_eval] >>
  qabbrev_tac `t1 = t with <|locals := lc; memory := M; clock := ck|>` >>
  `iter_ok fo k r m c h p (step_clock h p + 1) s' t1 (evaluate (handover (lv «pc»), t1))`
    by (irule handover_correct >> simp[Abbr `t1`, lv_def, eval_def] >> fs[] >> decide_tac) >>
  Cases_on `evaluate (handover (lv «pc»), t1)` >>
  qpat_x_assum `iter_ok _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [iter_ok_def]) >>
  `frame k r m h p M' t.memory` by (irule frame_trans >> qexists_tac `M` >> fs[Abbr `t1`]) >>
  `run fo ffi_hosts (n + n') p s t.ffi = (s'', w')` by fs[run_add, Abbr `t1`] >>
  `t.clock <= ck' + (step_clock h p + 2) * (n + n')`
    by (`t.clock <= ck' + (step_clock h p + 1) * n' + 2 * n + 1` by (fs[Abbr `t1`] >> decide_tac) >>
        `(step_clock h p + 2) * (n + n') = (step_clock h p + 1) * n' + n' + (step_clock h p * n + 2 * n)`
          by simp[LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >>
        decide_tac) >>
  rewrite_tac[iter_ok_def] >> qexistsl_tac [`L'`, `M'`, `ck'`, `n + n'`, `s''`, `w'`] >> fs[Abbr `t1`]
QED

Theorem loop_correct:
  !f s t. vm_step_ok fo (:'ffi) /\ s.fuel = f /\ trel k r m c h p s (t : (64, 'ffi) panSem$state) /\
    FLOOKUP t.locals «pc» = SOME (ValWord (n2w s.pc)) /\ s.pc < 2 ** 64 /\
    core_in t.code /\ float_in t.code /\ host_ok t.ffi.oracle /\ (step_clock h p + 3) * (f + 1) <= t.clock ==>
    ?lc M ck. evaluate (While (Const 1w) (loop_body L p), t) =
        (NONE, t with <| locals := lc; memory := M; clock := ck; ffi := SND (run fo ffi_hosts (SUC f) p s t.ffi) |>) /\
      frame k r m h p M t.memory /\ rep k r m c h M t.memaddrs t.be p (FST (run fo ffi_hosts (SUC f) p s t.ffi))
Proof
  completeInduct_on `f` >> rpt strip_tac >>
  `(step_clock h p + 3) * (f + 1) = step_clock h p * f + 3 * f + step_clock h p + 3` by simp[LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >>
  `step_clock h p + 2 * f + 2 <= t.clock - 1 /\ t.clock <> 0` by decide_tac >>
  `iter_ok fo k r m c h p (step_clock h p + 2) s (dec_clock t) (evaluate (loop_body L p, dec_clock t))`
    by (irule body_correct >> fs[dec_clock_def, trel_clock]) >>
  ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def] >>
  qpat_x_assum `iter_ok _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [iter_ok_def]) >>
  Cases_on `evaluate (loop_body L p, dec_clock t)` >> fs[] >> gvs[dec_clock_def] >>
  simp[fix_clock_def] >>
  `SUC s.fuel = n + (SUC s.fuel - n)` by decide_tac
  >- (`s'.fuel < s.fuel` by decide_tac >>
      `(step_clock h p + 3) * (s'.fuel + 1) <= ck`
        by (`(step_clock h p + 3) * (n + (s'.fuel + 1)) <= (step_clock h p + 3) * (s.fuel + 1)` by (simp[LE_MULT_LCANCEL] >> decide_tac) >>
            `(step_clock h p + 3) * (n + (s'.fuel + 1)) = (step_clock h p + 2) * n + n + (step_clock h p + 3) * (s'.fuel + 1)`
              by simp[LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >>
            decide_tac) >>
      first_x_assum (qspec_then `s'.fuel` mp_tac) >> simp[] >>
      disch_then (qspecl_then [`s'`, `t with <|locals := L'; memory := M; clock := ck; ffi := w'|>`] mp_tac) >>
      impl_tac >- (fs[] >> metis_tac[run_oracle, pairTheory.SND]) >>
      strip_tac >> simp[] >>
      `run fo ffi_hosts (SUC s.fuel) p s t.ffi = run fo ffi_hosts (SUC s'.fuel) p s' w'`
        by (qpat_x_assum `SUC s.fuel = _` SUBST1_TAC >> simp[run_add] >> irule run_long >> decide_tac) >>
      qexistsl_tac [`lc`, `M'`, `ck'`] >> fs[] >> irule frame_trans >> qexists_tac `M` >> fs[]) >>
  `run fo ffi_hosts (SUC s.fuel) p s t.ffi = (s', w')`
    by (qpat_x_assum `SUC s.fuel = _` SUBST1_TAC >> simp[run_add, run_stopped]) >>
  simp[panSemTheory.state_component_equality]
QED

(* ---- The function ---- *)

(* After the declarations: the loop if the machine runs, then the return. *)
Theorem main_correct:
  vm_step_ok fo (:'ffi) /\ trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ FLOOKUP t.locals «pc» = SOME (ValWord (n2w s.pc)) /\
  s.pc < 2 ** 64 /\ t.memory (k + 16w) = Word 0w /\ k + 16w IN t.memaddrs /\
  core_in t.code /\ float_in t.code /\ host_ok t.ffi.oracle /\ (step_clock h p + 3) * (s.fuel + 1) <= t.clock ==>
  ?ck M. evaluate (Seq (If (Cmp Equal (kw 16w) (Const 0w)) (While (Const 1w) (loop_body L p)) panLang$Skip) (Return (Const 0w)), t) =
      (SOME (Return (ValWord 0w)),
       t with <| locals := FEMPTY; memory := M; clock := ck; ffi := SND (run fo ffi_hosts (SUC s.fuel) p s t.ffi) |>) /\
    frame k r m h p M t.memory /\ rep k r m c h M t.memaddrs t.be p (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi))
Proof
  rpt strip_tac >> imp_res_tac trel_locals >>
  mp_tac (Q.INST [`f` |-> `s.fuel`] (SPEC_ALL loop_correct)) >> simp[] >> strip_tac >>
  simp[seq_eval] >> simp ([kw_def, lv_def, mem_load_def] @ run_ss) >>
  simp[seq_eval] >> simp run_ss >> simp[panSemTheory.state_component_equality]
QED

val inst16 = fn th => MAP_EVERY (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) th))) (List.tabulate (16, I));

(* tr_body, from a running machine the control block represents, with clock for every step: it returns, with memory representing
   the machine run leaves, and the host's world after it. *)
(* A declaration around a body that returns: the name is fresh, so returning restores the locals as they were, empty. *)
Theorem dec_ex:
  eval s e = SOME v /\ shape_of v = sh /\ FLOOKUP s.locals x = NONE /\
  (?ck M. evaluate (c, s with locals := s.locals |+ (x, v)) =
     (SOME (Return w), s0 with <| locals := FEMPTY; memory := M; clock := ck; ffi := fi |>) /\
     frame k r m h p M mm /\ rep k r m cc hh M ma be p q) ==>
  ?ck M. evaluate (Dec x sh e c, s) = (SOME (Return w), s0 with <| locals := FEMPTY; memory := M; clock := ck; ffi := fi |>) /\
     frame k r m h p M mm /\ rep k r m cc hh M ma be p q
Proof
  rpt strip_tac >> qexistsl_tac [`ck`, `M`] >> ONCE_REWRITE_TAC [evaluate_def] >>
  asm_simp_tac (srw_ss()) [res_var_def, DOMSUB_FEMPTY, LET_THM]
QED

Theorem tr_body_correct:
  vm_step_ok fo (:'ffi) /\ rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  s.stat = Running /\ core_in t.code /\ float_in t.code /\ t.locals = FEMPTY |+ («k», ValWord k) /\ host_ok t.ffi.oracle /\
  (step_clock h p + 3) * (s.fuel + 1) <= t.clock ==>
  ?ck M. evaluate (tr_body L p, t) =
      (SOME (Return (ValWord 0w)),
       t with <| locals := FEMPTY; memory := M; clock := ck; ffi := SND (run fo ffi_hosts (SUC s.fuel) p s t.ffi) |>) /\
    frame k r m h p M t.memory /\ rep k r m c h M t.memaddrs t.be p (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi))
Proof
  rpt strip_tac >>
  qpat_assum `rep _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [rep_def, shl3]) >>
  qpat_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o BETA_RULE o REWRITE_RULE [layout_def, shl3, ctrl_def, EVERY_DEF]) >>
  qpat_assum `!i. i < 16 ==> t.memory (r + _) = _` inst16 >>
  qpat_assum `!i. i < 16 ==> r + _ IN _ /\ _` inst16 >>
  simp[tr_body_def, EVAL ``COUNT_LIST 16``, decs_def, kw_def, ra_def, lv_def] >>
  rpt (irule dec_ex >> asm_simp_tac (srw_ss()) (tl run_ss @ [mem_load_def, reg_nm_def, reg_names_def])) >>
  qmatch_goalsub_abbrev_tac `evaluate (Seq _ (Return _), T0)` >>
  mp_tac (Q.INST [`t` |-> `T0`] (SPEC_ALL main_correct)) >> impl_tac
  >- (simp[Abbr `T0`, stat_code_def] >> simp[trel_def, FLOOKUP_UPDATE] >> rpt conj_tac
      >- (qexistsl_tac [`s.regs`, `s.pc`, `s.fuel`] >>
          `s with <|regs := s.regs; pc := s.pc; fuel := s.fuel|> = s` by simp[machineTheory.state_component_equality] >> simp[]) >>
      gen_tac >> strip_tac >> `a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7 \/ a = 8 \/ a = 9 \/ a = 10 \/
                  a = 11 \/ a = 12 \/ a = 13 \/ a = 14 \/ a = 15` by decide_tac >> gvs[reg_nm_def, reg_names_def]) >>
  strip_tac >> qexistsl_tac [`ck`, `M`] >> qunabbrev_tac `T0` >> fs[kw_def, lv_def]
QED

(* ---- The end of the code ---- *)

(* An instruction whose next pc is outside the code is never run inline: its block leaves it to vm_step, which runs it once. *)
Theorem last_falls_off:
  SND (tr_block p i) = XGoto t pc /\ p.code_len <= t ==> last_code p.code_len i (tr_block p i) = leave i
Proof
  Cases_on `tr_block p i` >> rw[] >> simp[last_code_def, exit_code_def] >> every_case_tac >> fs[]
QED

(* And the machine runs it once: its effects, its charge, then BadPc on itself. *)
Theorem falls_off_step:
  s.stat = Running /\ s.pc + 1 = p.code_len /\ tr_block p s.pc = (ops, XGoto (s.pc + 1) s.pc) /\
  nops_eval fo host p ops s w = (INL s1, w1) ==>
  step fo host p s w = (s1 with <| pc := s.pc; stat := Trapped BadPc |>, w1)
Proof
  rpt strip_tac >> `s.pc < p.code_len` by decide_tac >> drule_all step_inline >> simp[nexit_eval_def, jump_def, stop_def]
QED

(* tr_body and vm_run, from the same state with the same fuel, any fuel and any program, the end of the code included: both return,
   with the same world, and memory representing the same machine, registers, memory, pc, fuel and status alike. *)
Theorem tr_body_vm_run:
  vm_step_ok fo (:'ffi) /\ rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  s.stat = Running /\ core_in t.code /\ float_in t.code /\ t.locals = FEMPTY |+ («k», ValWord k) /\ host_ok t.ffi.oracle /\
  (step_clock h p + 3) * (s.fuel + 1) <= t.clock ==>
  ?ck M ck' M'.
    evaluate (tr_body L p, t) =
      (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; memory := M; clock := ck; ffi := SND (run fo ffi_hosts (SUC s.fuel) p s t.ffi) |>) /\
    evaluate (vm_run_body, t) =
      (SOME (Return (ValWord (stat_code (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat))),
       t with <| locals := FEMPTY; clock := ck'; memory := M'; ffi := SND (run fo ffi_hosts (SUC s.fuel) p s t.ffi) |>) /\
    rep k r m c h M t.memaddrs t.be p (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi))
Proof
  rpt strip_tac >> drule_all tr_body_correct >> strip_tac >>
  drule_all vm_run_correct >> strip_tac >> metis_tac[]
QED
