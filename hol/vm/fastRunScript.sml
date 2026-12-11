(* fast.pnk's fast_loop, the whole loop: one pass of its body for any opcode, from the per-opcode passes of fastLoop and the pass that
   breaks for every opcode left to vm_step; then the loop, by induction on the fuel. *)
Theory fastRun
Ancestors
  panSem panLang vmProg fastProg machine theorems arith helpers calls funs vmStep vmSys fastSpec fastPrep fastLoop
Libs
  preamble wordsLib blastLib vmTacsLib vmOpsLib

(* fastLoop's setup, the same tactic pieces its per-opcode passes were proved with. *)
val is_con = fn c => fn t => (fst (dest_const (fst (strip_comb t))) = c) handle _ => false;
val LW = find_term (is_con "While") (rhs (concl fast_loop_body_def));
val LB = rand LW;

val loop_hyp = ``rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\
  core_in t.code /\ 3 <= t.clock /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) |+ («r», ValWord r) |+ («m», ValWord m) |+
             («msz», ValWord (n2w p.mem_size)) |+ («clen», ValWord (n2w p.code_len)) |+
             («pc», ValWord (n2w s.pc)) |+ («fuel», ValWord (n2w s.fuel))``;
val loop_concl = ``body_ok fo host p s w k r m c h (t : (64, 'ffi) panSem$state) (evaluate (^LB, t))``;
fun op_lgoal n = ``^loop_hyp /\ p.code_byte (8 * s.pc) = n2w ^(numSyntax.term_of_int n) ==> ^loop_concl``;

(* Word facts for the shifts, the bounds compares and the jr target; the register slots never meet the table's address. *)
val and63 = prove(``w2n (y && 63w : word64) = w2n y MOD 64``,
  `63w = n2w (2 ** 6 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >> Cases_on `y` >> simp[WORD_AND_EXP_SUB1] >>
  `n MOD 64 < 64` by simp[] >> `n MOD 64 < dimword (:64)` by (irule LESS_TRANS >> qexists_tac `64` >> simp[]) >> fs[]);
val and63c = prove(``w2n (63w && y : word64) = w2n y MOD 64 /\ w2n (63w && y : word64) < 64 /\
                     ((63w && y : word64) = 0w <=> w2n y MOD 64 = 0)``,
  `63w && y = y && 63w` by MATCH_ACCEPT_TAC WORD_AND_COMM >> pop_assum SUBST1_TAC >>
  rewrite_tac[GSYM w2n_eq_0, and63] >> simp[]);
val mod64 = prove(``n MOD 64 < 64 /\ ~(64 <= n MOD 64) /\ ~(n MOD 64 >= 64)``, `n MOD 64 < 64` by simp[] >> decide_tac);
val lo_w2n = prove(``n < 2 ** 64 ==> ((x <+ (n2w n : word64)) <=> w2n x < n)``, Cases_on `x` >> simp[word_lo_n2w]);
val ls_w2n = prove(``n < 2 ** 64 ==> (((n2w n : word64) <=+ x) <=> n <= w2n x)``, Cases_on `x` >> simp[word_ls_n2w]);
val ea_comm = prove(``!x (y:word32). (x : word64) + sw2sw y = sw2sw y + x``, rw[WORD_ADD_COMM]);
val reg_tbl = prove(``~rd k r m c h p a ==> !i. i < 16 ==> r + (n2w i << 3) <> a /\ a <> r + (n2w i << 3)``,
  rw[rd_def] >> metis_tac[]);
val bnd_lem = prove(``layout k r m c h dm p ==> p.mem_size < 2 ** 64 /\ p.code_len < 2 ** 64``, rw[layout_def] >> decide_tac);

(* The entry at the pc, worked out from the opcode and the fields as prep_entry gives it; rep and layout unfolded for the loads; the
   pass run; then the machine's step, rep after it, and the frame. *)
val lsetup = rpt strip_tac >>
   `16 * p.code_len < 2 ** 64` by fs[tbl_ok_def] >>
   `(n2w s.pc : word64) <+ n2w p.code_len /\ p.code_len < 2 ** 64` by fs[word_lo_n2w] >>
   qpat_assum `s.pc < p.code_len` (fn lt =>
     qpat_assum `tbl_ok _ _ _ _ _ _ _ _` (fn th => strip_assume_tac (MP (Q.SPEC `s.pc` (CONJUNCT2 (REWRITE_RULE [tbl_ok_def] th))) lt)) >>
     qpat_assum `tbl _ _ _` (fn th => mp_tac (MP (Q.SPEC `s.pc` (REWRITE_RULE [tbl_def] th)) lt))) >>
   imp_res_tac reg_tbl >>
   simp[prep_entry_def, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def, entry_of_def, alu_kind_def,
        ld_kind_def, st_kind_def] >>
   rpt (IF_CASES_TAC >> simp[alu_kind_def]) >> rw[] >> fs[alu_kind_def];
val rep_unfold = qpat_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP bnd_lem) >>
  qpat_assum `rep _ _ _ _ _ _ _ _ _ _` mp_tac >> qpat_assum `layout _ _ _ _ _ _ _` mp_tac >>
  simp_tac std_ss [rep_def, layout_def, ctrl_def] >> rpt strip_tac >> fs[stat_code_def] >>
  qpat_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP bnd_lem);
val lss = mod64 :: ld_kind_def :: st_kind_def :: and63 :: and63c :: fl_fields :: fl_fields2 :: shl4 :: mem_ss;
val rep_leaf = rw[rep_def] >>
  simp[combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq, n2w_w2n] >> rw[] >> fs[n2w_w2n] >>
  rpt (first_x_assum (drule_then strip_assume_tac)) >> fs[combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, reg_eq, n2w_w2n];
val mach_leaf = simp[step_def, step_cost_1, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def] >>
  simp[exec_def, goto_def, set_reg_def, alu_eval_def, in_bounds_def, width_bytes_def, ea_comm] >> `s.pc + 1 < 2 ** 64` by fs[] >>
  fs[word_add_n2w, WORD_NOT_LOWER_EQUAL, WORD_NOT_LOWER, WORD_HIGHER_EQ, lo_w2n, ls_w2n, n2w_w2n, and63, and63c, mod64, ea_comm];
val jr_bound = TRY (`w2n (s.regs (w2n (p.code_byte (8 * s.pc + 1)))) < p.code_len` by
                      (qpat_x_assum `_ <+ n2w p.code_len` mp_tac >> simp[lo_w2n]));
val fast_leaf = simp[body_ok_def, panSemTheory.state_component_equality] >>
  TRY (jr_bound >> mach_leaf >> conj_tac >- rep_leaf >> frame_tac);

(* The memory kinds call fits, load_le and store_le, met with the machine's memory; the call to store_le is met with the control
   block's fuel word as it was. *)
val call_load_m = prove(``
  FLOOKUP t.locals «m» = SOME (ValWord mb) /\
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!j. j < msz ==> mem_load_byte t.memory t.memaddrs t.be (mb + n2w j) = SOME (sm j)) /\ w2n (a - mb) + w2n n <= msz ==>
  evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
    (\(res',st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (load_le sm (w2n (a - mb)) (w2n n))) (t with clock := t.clock - 1)))``,
  rpt strip_tac >> mp_tac (Q.INST [`ea` |-> `a - mb`] (SPEC_ALL call_load_rep)) >> simp[]);
val call_store_rep = call_store_upd |> Q.INST [`M0` |-> `t.memory`, `ka` |-> `kk + 8w`, `wv` |-> `t.memory (kk + 8w)`]
  |> SIMP_RULE std_ss [combinTheory.APPLY_UPDATE_ID];
val call_load_mm = Q.INST [`mb` |-> `m`, `msz` |-> `p.mem_size`, `sm` |-> `s.mem`] call_load_m;
val call_store_mm = Q.INST [`mb` |-> `m`, `msz` |-> `p.mem_size`, `sm` |-> `s.mem`, `kk` |-> `k`, `rr` |-> `r`, `cc` |-> `c`,
                            `cl` |-> `p.code_len`] call_store_rep;
val llems = [call_fits, call_load_mm, call_store_mm];
(* A branch the pass decides on a fact already assumed leaves its negation doubled; it is cleaned so the fact rewrites. *)
fun lrun_tac lems defs = rpt (CHANGED_TAC (simp (defs @ run_ss)) ORELSE call_tac lems defs ORELSE
                              (IF_CASES_TAC >> RULE_ASSUM_TAC (REWRITE_RULE [])));

(* One pass of the loop body, for every opcode, as the induction on the loop uses it. *)
Definition fast_body_ok_def:
  fast_body_ok fo host (:'ffi) <=>
  !k r m c h pt p s w (t : (64, 'ffi) panSem$state).
    rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
    tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\
    core_in t.code /\ 3 <= t.clock /\
    t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) |+ («r», ValWord r) |+ («m», ValWord m) |+
               («msz», ValWord (n2w p.mem_size)) |+ («clen», ValWord (n2w p.code_len)) |+
               («pc», ValWord (n2w s.pc)) |+ («fuel», ValWord (n2w s.fuel)) ==>
    body_ok fo host p s w k r m c h t (evaluate (^LB, t))
End

(* Every opcode outside fast_ops has entry (0, 0): kind 0, and the pass breaks at once. *)
val slow_goal = ``^loop_hyp /\ ~MEM (w2n (p.code_byte (8 * s.pc))) fast_ops ==> ^loop_concl``;
val body_slow = save_thm ("body_slow", prove (slow_goal,
  rpt strip_tac >>
   `16 * p.code_len < 2 ** 64` by fs[tbl_ok_def] >>
   `(n2w s.pc : word64) <+ n2w p.code_len /\ p.code_len < 2 ** 64` by fs[word_lo_n2w] >>
   imp_res_tac prep_entry_slow >>
   qpat_assum `s.pc < p.code_len` (fn lt =>
     qpat_assum `tbl_ok _ _ _ _ _ _ _ _` (fn th => strip_assume_tac (MP (Q.SPEC `s.pc` (CONJUNCT2 (REWRITE_RULE [tbl_ok_def] th))) lt)) >>
     qpat_assum `tbl _ _ _` (fn th => mp_tac (MP (Q.SPEC `s.pc` (REWRITE_RULE [tbl_def] th)) lt))) >>
   simp[] >> strip_tac >> rep_unfold >> lrun_tac llems lss >>
   simp[body_ok_def, panSemTheory.state_component_equality]));

val byte_eq = prove(``w2n (b : word8) = n ==> b = n2w n``, rw[] >> simp[]);
val body_thms = map (fn n => DB.fetch "fastLoop" ("fast_body_op" ^ Int.toString n))
  [2, 3, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 48, 49, 50, 51];
(* pt is in the hypotheses only, so irule leaves it to be given. *)
val ftac = fn th => irule th >> fs[] >> TRY (qexists_tac `pt` >> fs[]);

Theorem fast_body_thm:
  fast_body_ok fo host (:'ffi)
Proof
  rw[fast_body_ok_def] >> Cases_on `MEM (w2n (p.code_byte (8 * s.pc))) fast_ops`
  >- (pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fast_ops_def]) >> imp_res_tac byte_eq >>
      FIRST (map (fn th => ftac th >> NO_TAC) body_thms))
  >> ftac body_slow
QED

(* The loop, by induction on the fuel: it ends having taken some n steps of the machine, each a pass that continued, with the pc and
   the fuel in the locals, rep and the table kept, and at most four clock ticks a pass, the pass that ends it included. *)
val wr_rd = prove(``wr k r m h p a ==> rd k r m c h p a``, rw[wr_def, rd_def] >> metis_tac[]);
val tbl_frame = prove(``tbl pt p M /\ tbl_ok k r m c h pt dm p /\ frame k r m h p M' M ==> tbl pt p M'``,
  rw[tbl_def, tbl_ok_def, frame_def] >> metis_tac[wr_rd]);
val locs = ``(FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) |+ («r», ValWord r) |+ («m», ValWord m) |+
               («msz», ValWord (n2w p.mem_size)) |+ («clen», ValWord (n2w p.code_len))) : mlstring |-> 64 v``;
val upd2 = prove(``(L : mlstring |-> 64 v) |+ («pc», a) |+ («fuel», b) |+ («pc», a') |+ («fuel», b') = L |+ («pc», a') |+ («fuel», b')``,
  rw[fmap_eq_flookup, FLOOKUP_UPDATE] >> rw[]);
val wcon = ``evaluate (^LW, (t : (64, 'ffi) panSem$state))``;
val while_goal = ``fast_body_ok fo host (:'ffi) ==>
  !f s (t : (64, 'ffi) panSem$state). s.fuel = f /\
    rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
    tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ s.pc < p.code_len /\ core_in t.code /\
    t.locals = ^locs |+ («pc», ValWord (n2w s.pc)) |+ («fuel», ValWord (n2w s.fuel)) /\ 4 * (f + 1) <= t.clock ==>
    ?n M' ck. ^wcon = (NONE, t with <| locals := ^locs |+ («pc», ValWord (n2w (FST (run fo host n p s w)).pc))
                                                       |+ («fuel», ValWord (n2w (FST (run fo host n p s w)).fuel));
                                       memory := M'; clock := ck |>) /\
      rep k r m c h M' t.memaddrs t.be p (FST (run fo host n p s w)) /\ frame k r m h p M' t.memory /\ tbl pt p M' /\
      (FST (run fo host n p s w)).stat = Running /\ (FST (run fo host n p s w)).pc < p.code_len /\
      SND (run fo host n p s w) = w /\ (FST (run fo host n p s w)).fuel + n = f /\ ck <= t.clock /\ t.clock <= ck + 4 * (n + 1)``;
val fuel1 = prove(``s.stat = Running /\ s.fuel <> 0 ==> (FST (step fo host p s w)).fuel = s.fuel - 1``,
  rw[] >> qspecl_then [`fo`, `host`, `p`, `s`, `w`] mp_tac fuel_decreases >> simp[step_cost_1]);
val run_step2 = prove(``SND (step fo host p s w) = w ==> run fo host (SUC n) p s w = run fo host n p (FST (step fo host p s w)) w``,
  Cases_on `step fo host p s w` >> rw[run_def]);
val while_tac = strip_tac >> completeInduct_on `f` >> rpt strip_tac >>
  ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, FLOOKUP_UPDATE, asmTheory.word_cmp_def, wordLangTheory.word_op_def] >>
  `s.fuel < 2 ** 64` by fs[rep_def] >> Cases_on `s.fuel = 0`
  >- (simp[] >> qexistsl_tac [`0`, `t.memory`, `t.clock`] >> simp[run_def, panSemTheory.state_component_equality]) >>
  `t.clock <> 0` by decide_tac >> simp[] >>
  qpat_assum `fast_body_ok _ _ _` (mp_tac o REWRITE_RULE [fast_body_ok_def]) >>
  disch_then (qspecl_then [`k`, `r`, `m`, `c`, `h`, `pt`, `p`, `s`, `w`, `dec_clock t`] mp_tac) >>
  impl_tac >- simp[dec_clock_def] >>
  simp[body_ok_def] >> strip_tac >> simp[fix_clock_def, dec_clock_def]
  >- (qexistsl_tac [`0`, `t.memory`, `ck`] >> fs[run_def, panSemTheory.state_component_equality, dec_clock_def]) >>
  `f MOD 18446744073709551616 = f` by (irule LESS_MOD >> fs[]) >> pop_assum SUBST1_TAC >>
  `f <> 0` by fs[] >> simp[] >> qmatch_goalsub_abbrev_tac `evaluate (_, tt)` >>
  qpat_x_assum `!m. m < f ==> _` (qspec_then `f - 1` mp_tac) >> impl_tac >- decide_tac >>
  disch_then (qspecl_then [`FST (step fo host p s w)`, `tt`] mp_tac) >>
  impl_tac >- (unabbrev_all_tac >> fs[dec_clock_def, fuel1, upd2] >> metis_tac[tbl_frame]) >>
  disch_then (qx_choosel_then [`n1`, `M2`, `ck2`] strip_assume_tac) >> qexistsl_tac [`SUC n1`, `M2`, `ck2`] >>
  unabbrev_all_tac >> fs[dec_clock_def, run_step2, panSemTheory.state_component_equality] >> metis_tac[frame_trans];

val fast_loop_while = save_thm ("fast_loop_while", prove (while_goal, while_tac));

(* fast_loop, called with the control block and the table: reads the machine's fields from the control block, runs the loop, and
   returns 0, having taken n steps of the machine. *)
Theorem fast_loop_correct:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ s.pc < p.code_len /\ core_in t.code /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) /\ 4 * (s.fuel + 1) <= t.clock ==>
  ?n M' ck. evaluate (fast_loop_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run fo host n p s w)) /\ frame k r m h p M' t.memory /\ tbl pt p M' /\
    (FST (run fo host n p s w)).stat = Running /\ (FST (run fo host n p s w)).pc < p.code_len /\
    SND (run fo host n p s w) = w /\ (FST (run fo host n p s w)).fuel + n = s.fuel /\ ck <= t.clock /\ t.clock <= ck + 4 * (n + 1)
Proof
  rpt strip_tac >>
  `EVERY (\a. a IN t.memaddrs) (ctrl k)` by fs[layout_def] >> fs[ctrl_def] >>
  `t.memory (k + 32w) = Word r /\ t.memory (k + 40w) = Word m /\ t.memory (k + 48w) = Word (n2w p.mem_size) /\
   t.memory (k + 64w) = Word (n2w p.code_len) /\ t.memory k = Word (n2w s.pc) /\ t.memory (k + 8w) = Word (n2w s.fuel)` by fs[rep_def] >>
  simp (fast_loop_body_def :: mem_ss @ run_ss) >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, tt)` >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `tt`] (MATCH_MP fast_loop_while fast_body_thm)) >> impl_tac >- (unabbrev_all_tac >> simp[]) >>
  disch_then (qx_choosel_then [`n1`, `M2`, `ck2`] strip_assume_tac) >> qexistsl_tac [`n1`, `M2`, `ck2`] >>
  unabbrev_all_tac >> fs[panSemTheory.state_component_equality]
QED
