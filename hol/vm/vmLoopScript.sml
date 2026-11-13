(* The VM's main loop, vm_run, against the machine's run: by induction on fuel, from one property of vm_step. That property, vm_step_ok,
   is what the per-opcode theorems prove together; until every opcode is proved it stays a hypothesis here. *)
Theory vmLoop
Ancestors
  panSem panLang vmProg machine theorems calls vmStep
Libs
  preamble vmTacsLib

(* What one pass may cost: vm_step's 200 for most instructions, and for a host call the scan of the capability table and the byte loops,
   each at most the io limit. *)
Definition step_clock_def:
  step_clock (h : hblk) p = 300 + LENGTH h.caps + 3 * p.io_cap
End

(* One pass of vm_step, from any state rep relates to the machine, ends in a state related to what step gives, the host's world being
   the FFI state and the hosts what the oracle answers. It is vm_step_stopped, vm_step_no_fuel, vm_step_bad_pc and the opcode theorems,
   stated once. *)
Definition vm_step_ok_def:
  vm_step_ok fo (ffity : 'ffi itself) <=>
    !k r m c h (t : (64, 'ffi) panSem$state) p s.
      rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
      t.locals = FEMPTY |+ («k», ValWord k) /\ t.code = vm_code /\ step_clock h p <= t.clock /\ host_ok t.ffi.oracle /\
      (!i. fetch p s.pc = SOME i ==> implemented i) ==>
      ?ck M'. evaluate (vm_step_body, t) =
          (SOME (Return (ValWord 0w)),
           t with <| locals := FEMPTY; clock := ck; memory := M'; ffi := SND (step fo ffi_hosts p s t.ffi) |>) /\
        t.clock <= ck + step_clock h p /\ ck <= t.clock /\
        rep k r m c h M' t.memaddrs t.be p (FST (step fo ffi_hosts p s t.ffi))
End

(* The hosts never change the oracle, so host_ok holds from one step to the next. *)
Theorem h_word_oracle[local]:
  (SND (ffi_hosts.h_word cap x y st)).oracle = st.oracle
Proof
  rw[ffi_hosts_def] >> CASE_TAC >> fs[ffiTheory.call_FFI_def] >> every_case_tac >> fs[] >> rw[]
QED

Theorem h_bytes_oracle[local]:
  (SND (ffi_hosts.h_bytes cap x inb lim st)).oracle = st.oracle
Proof
  rw[ffi_hosts_def] >> CASE_TAC >> fs[ffiTheory.call_FFI_def] >> every_case_tac >> fs[] >> rw[]
QED

Theorem step_oracle:
  (SND (step fo ffi_hosts p s w)).oracle = w.oracle
Proof
  rw[step_def] >> CASE_TAC >> simp[] >> Cases_on `x` >> simp[exec_def] >> rw[] >>
  rpt (pairarg_tac >> fs[]) >> rw[] >> metis_tac[h_word_oracle, h_bytes_oracle, pairTheory.SND]
QED

val lookup_vm_step = save_thm ("lookup_vm_step",
  SIMP_CONV (srw_ss()) [lookup_code_def, vm_code_def, FLOOKUP_FUPDATE_LIST, ALOOKUP_def, shape_of_def]
    ``lookup_code vm_code «vm_step» [ValWord a0]`` |> SIMP_RULE (srw_ss()) [FUPDATE_LIST_THM] |> GEN_ALL);

Theorem call_vm_step:
  vm_step_ok fo (:'ffi) /\ (t : (64, 'ffi) panSem$state).code = vm_code /\ FLOOKUP t.locals «k» = SOME (ValWord k) /\
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ (!i. fetch p s.pc = SOME i ==> implemented i) /\
  host_ok t.ffi.oracle /\ step_clock h p + 1 <= t.clock ==>
  ?ck M'. evaluate (DecCall rt One «vm_step» [Var Local «k»] p1, t) =
      (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := ck; memory := M'; ffi := SND (step fo ffi_hosts p s t.ffi) |>))) /\
      t.clock <= ck + (step_clock h p + 1) /\ ck < t.clock /\
      rep k r m c h M' t.memaddrs t.be p (FST (step fo ffi_hosts p s t.ffi))
Proof
  rw[vm_step_ok_def] >>
  first_x_assum (qspecl_then [`k`, `r`, `m`, `c`, `h`, `dec_clock t with locals := FEMPTY |+ («k», ValWord k)`, `p`, `s`] mp_tac) >>
  simp[dec_clock_def] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`] >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >>
  simp[OPT_MMAP_def, eval_def, lookup_vm_step, dec_clock_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck; ffi := SND (step fo ffi_hosts p s t.ffi)|> =
   t with <|memory := M'; clock := ck; ffi := SND (step fo ffi_hosts p s t.ffi)|>`
     by simp[panSemTheory.state_component_equality] >> simp[]
QED

Theorem res_var_other[local]:
  x <> y ==> FLOOKUP (res_var l (x, v)) y = FLOOKUP l y
Proof
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

(* The while loop inside vm_run, and the call to vm_step inside that. *)
val is_con = fn c => fn t => (fst (dest_const (fst (strip_comb t))) = c) handle _ => false;
val W = find_term (is_con "While") (rhs (concl vm_run_body_def));
val CONT = rand (find_term (is_con "DecCall") W);

(* A status that is not 0 ends the loop at once. *)
Theorem loop_exit[local]:
  FLOOKUP t.locals «s» = SOME (ValWord (stat_code st)) /\ st <> Running ==> evaluate (^W, t) = (NONE, t)
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_0]
QED

val mem_ss = [mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM, mlb_upd, flag];

val cvs = Q.INST [`t` |-> `dec_clock t`, `rt` |-> `«z»`] (SPEC_ALL call_vm_step)
  |> (fn th => INST [valOf (List.find (fn v => fst (dest_var v) = "p1") (free_vars (concl th))) |-> CONT] th);

(* A machine already stopped: the loop is left with nothing changed. *)
val stop_case = ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_0] >>
  qexistsl_tac [`t.clock`, `t.memory`, `t.locals`] >> simp[run_stopped, panSemTheory.state_component_equality];

(* A running machine: one pass calls vm_step and reads the status it left. *)
val pass = ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_0] >>
  mp_tac cvs >> impl_tac >- (simp[dec_clock_def] >> metis_tac[]) >> strip_tac >>
  fs[dec_clock_def] >> simp (mem_ss @ run_ss) >>
  `k + 16w IN t.memaddrs /\ M' (k + 16w) = Word (stat_code (FST (step fo ffi_hosts p s t.ffi)).stat)` by fs[layout_def, ctrl_def, rep_def] >>
  simp (mem_ss @ run_ss @ [is_valid_value_def, lookup_kvar_def, shape_of_def]) >>
  qmatch_goalsub_abbrev_tac `evaluate (_, t with <|locals := L; memory := _; clock := _; ffi := _|>)` >>
  `FLOOKUP L «s» = SOME (ValWord (stat_code (FST (step fo ffi_hosts p s t.ffi)).stat)) /\ FLOOKUP L «k» = SOME (ValWord k)`
     by simp[Abbr `L`, res_var_other, FLOOKUP_UPDATE] >>
  `(SND (step fo ffi_hosts p s t.ffi)).oracle = t.ffi.oracle` by simp[step_oracle] >>
  Cases_on `step fo ffi_hosts p s t.ffi` >> rename1 `step fo ffi_hosts p s t.ffi = (s1, w1)` >> fs[] >> rveq >>
  simp[run_def] >> reverse (Cases_on `s1.stat = Running`);

(* The step stopped the machine: the loop ends after this pass. *)
val stopped_after =
  `evaluate (^W, t with <|locals := L; memory := M'; clock := ck; ffi := w1|>) = (NONE, t with <|locals := L; memory := M'; clock := ck; ffi := w1|>)`
    by (irule loop_exit >> simp[] >> qexists_tac `s1.stat` >> simp[]) >>
  simp[] >> qexistsl_tac [`ck`, `M'`, `L`] >> simp[run_stopped, panSemTheory.state_component_equality];

(* The rest of the clock covers the rest of the fuel: (s1.fuel + 1) passes fit in what s.fuel + 1 passes left after one. *)
val clk_tac = conj_tac >- fs[] >>
  irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `s.fuel * (step_clock h p + 3)` >>
  conj_tac >- simp[arithmeticTheory.LE_MULT_RCANCEL] >>
  `(s.fuel + 1) * (step_clock h p + 3) = s.fuel * (step_clock h p + 3) + (step_clock h p + 3)` by simp[RIGHT_ADD_DISTRIB] >>
  decide_tac;

(* Still running: the step spent fuel, so the induction hypothesis covers the rest. *)
val running_after = `s1.fuel < s.fuel` by (qspecl_then [`fo`, `ffi_hosts`, `p`, `s`, `t.ffi`] mp_tac step_progress >> simp[]) >>
  `?n'. n = SUC n'` by (Cases_on `n` >> fs[]) >> rveq >>
  qpat_x_assum `!m'. m' < _ ==> _` (qspec_then `s1.fuel` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`s1`, `t with <|locals := L; memory := M'; clock := ck; ffi := w1|>`, `n'`] mp_tac) >>
  impl_tac >- (simp[] >> clk_tac) >>
  strip_tac >> fs[] >> qexistsl_tac [`ck'`, `M''`, `lc`] >> simp[panSemTheory.state_component_equality];

(* Each pass costs at most step_clock + 3 ticks: the loop's, the call's, and vm_step's. *)
Theorem loop_correct:
  !f s (t : (64, 'ffi) panSem$state) n. vm_step_ok fo (:'ffi) /\
    s.fuel = f /\ f <= n /\ rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ t.code = vm_code /\
    host_ok t.ffi.oracle /\
    (!pc i. fetch p pc = SOME i ==> implemented i) /\ FLOOKUP t.locals «k» = SOME (ValWord k) /\
    FLOOKUP t.locals «s» = SOME (ValWord (stat_code s.stat)) /\ (step_clock h p + 3) * (f + 1) <= t.clock ==>
    ?ck M' lc. evaluate (^W, t) =
        (NONE, t with <|locals := lc; clock := ck; memory := M'; ffi := SND (run fo ffi_hosts (SUC n) p s t.ffi)|>) /\
      FLOOKUP lc «k» = SOME (ValWord k) /\
      FLOOKUP lc «s» = SOME (ValWord (stat_code (FST (run fo ffi_hosts (SUC n) p s t.ffi)).stat)) /\
      rep k r m c h M' t.memaddrs t.be p (FST (run fo ffi_hosts (SUC n) p s t.ffi))
Proof
  completeInduct_on `f` >> rpt strip_tac >> reverse (Cases_on `s.stat = Running`) >- stop_case >>
  pass >- stopped_after >> running_after
QED

(* vm_run, from a running machine with clock for every step it can take, returns the status of the stopped machine run gives, with
   memory representing that machine and the FFI state the host's world after it. *)
Theorem vm_run_correct:
  vm_step_ok fo (:'ffi) /\ rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\
  layout k r m c h t.memaddrs p /\ s.stat = Running /\ t.code = vm_code /\ t.locals = FEMPTY |+ («k», ValWord k) /\
  host_ok t.ffi.oracle /\
  (!pc i. fetch p pc = SOME i ==> implemented i) /\ (step_clock h p + 3) * (s.fuel + 1) <= t.clock ==>
  ?ck M'. evaluate (vm_run_body, t) =
      (SOME (Return (ValWord (stat_code (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat))),
       t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := SND (run fo ffi_hosts (SUC s.fuel) p s t.ffi)|>) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running
Proof
  rpt strip_tac >> simp (vm_run_body_def :: run_ss) >>
  qspecl_then [`s.fuel`, `s`, `t with locals := FEMPTY |+ («k», ValWord k) |+ («s», ValWord 0w)`, `s.fuel`] mp_tac loop_correct >>
  simp[FLOOKUP_UPDATE, stat_code_def] >> impl_tac >- (rpt strip_tac >> first_assum irule >> metis_tac[]) >>
  strip_tac >> simp (run_ss @ [size_of_shape_def]) >> qexistsl_tac [`ck`, `M'`] >> simp[termination]
QED
