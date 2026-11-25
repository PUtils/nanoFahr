(* fast.pnk's vm_fast against the machine's run: each pass of its loop runs fast_loop when the pc is inside the code, then vm_step, so
   with vm_step_ok and the table in place it ends where vm_run ends, with the same status, memory and world. *)
Theory fastVm
Ancestors
  panSem panLang vmProg vmFloatProg fastProg machine theorems arith helpers calls funs vmStep vmSys vmLoop fastSpec fastPrep fastLoop
  fastRun
Libs
  preamble wordsLib vmTacsLib vmOpsLib vmLookupLib

val lookup_fast_loop = save_thm ("lookup_fast_loop", lookup_from fast_in_def fast_code_def "fast_loop");

(* A call of fast_loop, from a state rep relates to a running machine with its pc inside the code. *)
val cfl_goal = ``fast_in (t : (64, 'ffi) panSem$state).code /\ core_in t.code /\ FLOOKUP t.locals «k» = SOME (ValWord k) /\
  FLOOKUP t.locals «pt» = SOME (ValWord pt) /\
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ tbl pt p t.memory /\
  tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ s.pc < p.code_len /\ 4 * (s.fuel + 1) + 1 <= t.clock ==>
  ?n M' ck. evaluate (DecCall rt One «fast_loop» [Var Local «k»; Var Local «pt»] p1, t) =
      (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := ck; memory := M' |>))) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run fo host n p s w)) /\ frame k r m h p M' t.memory /\ tbl pt p M' /\
    (FST (run fo host n p s w)).stat = Running /\ SND (run fo host n p s w) = w /\
    (FST (run fo host n p s w)).fuel + n = s.fuel /\ ck < t.clock /\ t.clock <= ck + (4 * (n + 1) + 1)``;
val cfl_tac = rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt)`] fast_loop_correct) >>
  simp[dec_clock_def] >> strip_tac >> qexistsl_tac [`n`, `M'`, `ck`] >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >>
  simp[OPT_MMAP_def, eval_def, lookup_fast_loop, dec_clock_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck|> = t with <|memory := M'; clock := ck|>`
     by simp[panSemTheory.state_component_equality] >> simp[];
val call_fast_loop = save_thm ("call_fast_loop", prove (cfl_goal, cfl_tac));

Theorem res_var_upd[local]:
  res_var (l |+ (x, v)) (x, FLOOKUP l x) = l
Proof
  Cases_on `FLOOKUP l x` >> rw[res_var_def, fmap_eq_flookup, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >> rw[] >> fs[FLOOKUP_DEF]
QED

Theorem res_var_other[local]:
  x <> y ==> FLOOKUP (res_var l (x, v)) y = FLOOKUP l y
Proof
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

Theorem wr_rd[local]:
  wr k r m h p a ==> rd k r m c h p a
Proof
  rw[wr_def, rd_def] >> metis_tac[]
QED

Theorem tbl_frame[local]:
  tbl pt p M /\ tbl_ok k r m c h pt dm p /\ frame k r m h p M' M ==> tbl pt p M'
Proof
  rw[tbl_def, tbl_ok_def, frame_def] >> metis_tac[wr_rd]
QED

Theorem run_n1[local]:
  SND (run fo host n p s w) = w ==> run fo host (n + 1) p s w = step fo host p (FST (run fo host n p s w)) w
Proof
  rw[run_add] >> Cases_on `run fo host n p s w` >> fs[] >> rewrite_tac[ONE, run_def] >> Cases_on `step fo host p q w` >> simp[run_def]
QED

Theorem budget[local]:
  ((a:num) + 12) * ((f:num) + 1) = a * f + a + 12 * f + 12
Proof
  simp[RIGHT_ADD_DISTRIB, LEFT_ADD_DISTRIB]
QED

val is_con = fn c => fn t => (fst (dest_const (fst (strip_comb t))) = c) handle _ => false;
val W = find_term (is_con "While") (rhs (concl vm_fast_body_def));
val IFT = find_term (is_con "If") W;
val CONT = rand (find_term (fn x => is_con "DecCall" x andalso can (find_term (fn y => y ~~ ``«vm_step»``)) x) W);

(* A status other than 0 ends the loop at once. *)
Theorem loop_exit[local]:
  FLOOKUP t.locals «s» = SOME (ValWord (stat_code st)) /\ st <> Running ==> evaluate (^W, t) = (NONE, t)
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_0]
QED

(* The first half of a pass: fast_loop's n steps when the pc is inside the code, none when it is not. *)
val CFLI = Q.INST [`rt` |-> `«y»`, `p1` |-> `Seq (Annot «location» «(UNKNOWN UNKNOWN)») Skip`] call_fast_loop;
val goalA = ``fast_in (t : (64, 'ffi) panSem$state).code /\ core_in t.code /\ FLOOKUP t.locals «k» = SOME (ValWord k) /\
  FLOOKUP t.locals «pt» = SOME (ValWord pt) /\ rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ 4 * (s.fuel + 1) + 1 <= t.clock ==>
  ?n M1 ck1. evaluate (^IFT, t) = (NONE, t with <|memory := M1; clock := ck1|>) /\
    rep k r m c h M1 t.memaddrs t.be p (FST (run fo host n p s w)) /\ frame k r m h p M1 t.memory /\ tbl pt p M1 /\
    (FST (run fo host n p s w)).stat = Running /\ SND (run fo host n p s w) = w /\
    (FST (run fo host n p s w)).fuel + n = s.fuel /\ ck1 <= t.clock /\ t.clock <= ck1 + (4 * (n + 1) + 1)``;
val tacA = rpt strip_tac >> `EVERY (\a. a IN t.memaddrs) (ctrl k)` by fs[layout_def] >> fs[ctrl_def] >>
  `t.memory k = Word (n2w s.pc) /\ t.memory (k + 64w) = Word (n2w p.code_len) /\ s.pc < 2 ** 64` by fs[rep_def] >>
  `p.code_len < 2 ** 64` by fs[layout_def] >>
  `((n2w s.pc : word64) <+ n2w p.code_len) <=> s.pc < p.code_len` by (rewrite_tac[word_lo_n2w] >> fs[]) >>
  ONCE_REWRITE_TAC [evaluate_def] >> simp (eval_def :: asmTheory.word_cmp_def :: mem_ss @ run_ss) >>
  Cases_on `s.pc < p.code_len` >> simp[]
  >- (mp_tac CFLI >> impl_tac >- fs[] >> strip_tac >> simp (evaluate_def :: run_ss) >>
      qexistsl_tac [`n`, `M'`, `ck`] >> simp[res_var_upd, set_var_def, panSemTheory.state_component_equality] >> fs[]) >>
  qexistsl_tac [`0`, `t.memory`, `t.clock`] >> simp (run_def :: evaluate_def :: panSemTheory.state_component_equality :: run_ss);
val fast_half = save_thm ("fast_half", prove (goalA, tacA));
val wv = valOf (List.find (fn v => fst (dest_var v) = "w") (free_vars (concl fast_half)));
val SA = fast_half |> INST_TYPE (match_type (type_of wv) ``:'ffi ffi_state``) |> Q.INST [`host` |-> `ffi_hosts`, `w` |-> `t.ffi`];
val p1v = valOf (List.find (fn v => fst (dest_var v) = "p1") (free_vars (concl call_vm_step)));
val CVS = Q.INST [`t` |-> `dec_clock t with <|memory := M1; clock := ck1|>`, `rt` |-> `«z»`, `s` |-> `FST (run fo ffi_hosts n p s t.ffi)`]
            (INST [p1v |-> CONT] (SPEC_ALL call_vm_step));

(* The loop, by induction on the fuel: it ends with the machine stopped after some j steps, j at most the fuel and one more. *)
val goalO = ``!f s (t : (64, 'ffi) panSem$state). vm_step_ok fo (:'ffi) /\ s.fuel = f /\
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\
  core_in t.code /\ float_in t.code /\ fast_in t.code /\ host_ok t.ffi.oracle /\
  FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «pt» = SOME (ValWord pt) /\
  FLOOKUP t.locals «s» = SOME (ValWord (stat_code s.stat)) /\ (step_clock h p + 12) * (f + 1) <= t.clock ==>
  ?j ck M' lc. evaluate (^W, t) = (NONE, t with <|locals := lc; clock := ck; memory := M'; ffi := SND (run fo ffi_hosts j p s t.ffi)|>) /\
    FLOOKUP lc «s» = SOME (ValWord (stat_code (FST (run fo ffi_hosts j p s t.ffi)).stat)) /\
    (FST (run fo ffi_hosts j p s t.ffi)).stat <> Running /\ frame k r m h p M' t.memory /\
    rep k r m c h M' t.memaddrs t.be p (FST (run fo ffi_hosts j p s t.ffi)) /\ j <= SUC f``;
val tacO = completeInduct_on `f` >> rpt strip_tac >> reverse (Cases_on `s.stat = Running`)
  >- (ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_0] >>
      qexistsl_tac [`0`, `t.clock`, `t.memory`, `t.locals`] >> simp[run_def, panSemTheory.state_component_equality]) >>
  fs[budget] >> ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_def] >>
  `t.clock <> 0` by decide_tac >> simp[] >>
  mp_tac (Q.INST [`t` |-> `dec_clock t`] SA) >> impl_tac >- (simp[dec_clock_def] >> decide_tac) >> strip_tac >>
  simp (run_ss) >>
  fs[dec_clock_def] >> mp_tac CVS >> impl_tac >- (simp[dec_clock_def] >> fs[] >> decide_tac) >>
  disch_then (qx_choosel_then [`ck2`, `M2`] strip_assume_tac) >> fs[dec_clock_def] >> simp (mem_ss @ run_ss) >>
  `k + 16w IN t.memaddrs /\ M2 (k + 16w) = Word (stat_code (FST (step fo ffi_hosts p (FST (run fo ffi_hosts n p s t.ffi)) t.ffi)).stat)`
     by fs[layout_def, ctrl_def, rep_def] >>
  simp (mem_ss @ run_ss @ [is_valid_value_def, lookup_kvar_def, shape_of_def]) >>
  qmatch_goalsub_abbrev_tac `evaluate (_, t with <|locals := L; memory := _; clock := _; ffi := _|>)` >>
  `FLOOKUP L «s» = SOME (ValWord (stat_code (FST (step fo ffi_hosts p (FST (run fo ffi_hosts n p s t.ffi)) t.ffi)).stat)) /\
   FLOOKUP L «k» = SOME (ValWord k) /\ FLOOKUP L «pt» = SOME (ValWord pt)` by simp[Abbr `L`, res_var_other, FLOOKUP_UPDATE] >>
  `run fo ffi_hosts (n + 1) p s t.ffi = step fo ffi_hosts p (FST (run fo ffi_hosts n p s t.ffi)) t.ffi` by (irule run_n1 >> fs[]) >>
  `(SND (step fo ffi_hosts p (FST (run fo ffi_hosts n p s t.ffi)) t.ffi)).oracle = t.ffi.oracle` by simp[step_oracle] >>
  qabbrev_tac `s1 = FST (run fo ffi_hosts n p s t.ffi)` >>
  Cases_on `step fo ffi_hosts p s1 t.ffi` >> rename1 `step fo ffi_hosts p s1 t.ffi = (s2, w2)` >> fs[] >>
  reverse (Cases_on `s2.stat = Running`)
  >- (`evaluate (^W, t with <|locals := L; memory := M2; clock := ck2; ffi := w2|>) = (NONE, t with <|locals := L; memory := M2; clock := ck2; ffi := w2|>)`
        by (irule loop_exit >> simp[] >> qexists_tac `s2.stat` >> simp[]) >>
      simp[] >> qexistsl_tac [`n + 1`, `ck2`, `M2`, `L`] >> simp[panSemTheory.state_component_equality] >>
      rpt conj_tac >> TRY (fs[] >> decide_tac) >> metis_tac[frame_trans]) >>
  `s2.fuel < s1.fuel` by (qspecl_then [`fo`, `ffi_hosts`, `p`, `s1`, `t.ffi`] mp_tac step_progress >> fs[]) >>
  `s2.fuel + n + 1 <= f` by fs[] >>
  qpat_x_assum `!m. m < f ==> _` (qspec_then `s2.fuel` mp_tac) >> impl_tac >- decide_tac >>
  disch_then (qspecl_then [`s2`, `t with <|locals := L; memory := M2; clock := ck2; ffi := w2|>`] mp_tac) >>
  impl_tac
  >- (simp[budget] >> fs[] >> rpt conj_tac >> TRY decide_tac >> TRY (irule tbl_frame >> metis_tac[frame_trans]) >>
      `(s2.fuel + n + 1) * step_clock h p <= f * step_clock h p` by (irule LESS_MONO_MULT >> decide_tac) >>
      qpat_x_assum `(_ + _ + 1) * _ <= _` (assume_tac o REWRITE_RULE [RIGHT_ADD_DISTRIB, MULT_LEFT_1]) >> decide_tac) >>
  disch_then (qx_choosel_then [`j1`, `ck3`, `M3`, `lc3`] strip_assume_tac) >>
  qexistsl_tac [`n + 1 + j1`, `ck3`, `M3`, `lc3`] >>
  `run fo ffi_hosts (n + 1 + j1) p s t.ffi = run fo ffi_hosts j1 p s2 w2` by fs[run_add] >>
  fs[panSemTheory.state_component_equality] >> rpt conj_tac >> TRY decide_tac >> metis_tac[frame_trans];
val fast_outer = save_thm ("fast_outer", prove (goalO, tacO));

(* vm_fast, from the table vm_prep writes: what vm_run gives, the status of the stopped machine, its memory and the host's world. *)
val goalV = ``vm_step_ok fo (:'ffi) /\ rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\
  layout k r m c h t.memaddrs p /\ tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\
  core_in t.code /\ float_in t.code /\ fast_in t.code /\ t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) /\
  host_ok t.ffi.oracle /\ (step_clock h p + 12) * (s.fuel + 1) <= t.clock ==>
  ?ck M'. evaluate (vm_fast_body, t) =
      (SOME (Return (ValWord (stat_code (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat))),
       t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := SND (run fo ffi_hosts (SUC s.fuel) p s t.ffi)|>) /\
    frame k r m h p M' t.memory /\ rep k r m c h M' t.memaddrs t.be p (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running``;
val tacV = rpt strip_tac >> `EVERY (\a. a IN t.memaddrs) (ctrl k)` by fs[layout_def] >> fs[ctrl_def] >>
  `t.memory (k + 16w) = Word (stat_code s.stat)` by fs[rep_def] >>
  simp (vm_fast_body_def :: mem_ss @ run_ss) >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, tt)` >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `tt`] fast_outer) >> impl_tac >- (unabbrev_all_tac >> simp[FLOOKUP_UPDATE] >> fs[]) >>
  disch_then (qx_choosel_then [`j`, `ck`, `M'`, `lc`] strip_assume_tac) >>
  `(FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running` by simp[termination] >>
  unabbrev_all_tac >> fs[] >>
  `run fo ffi_hosts (SUC s.fuel) p s t.ffi = run fo ffi_hosts j p s t.ffi` by (irule run_settled >> fs[]) >>
  simp (run_ss @ [size_of_shape_def]) >> qexistsl_tac [`ck`, `M'`] >> fs[panSemTheory.state_component_equality];
val vm_fast_correct = save_thm ("vm_fast_correct", prove (goalV, tacV));
