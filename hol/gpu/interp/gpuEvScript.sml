(* ev, the interpreter's expression evaluator, proved to compute eval: by induction on the expression, each call of ev to itself through
   the induction hypothesis, and each operation through ops_ok. *)
Theory gpuEv
Ancestors
  panSem panLang gpuProg gpuMachine gpuRep
Libs
  preamble wordsLib gpuTacsLib dep_rewrite

Theorem lookup_ev:
  gpu_in c ==> FLOOKUP c «ev» = SOME ([(«k», One); («e», One)], ev_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

(* A call of ev: one clock tick, then the body, then the rest with the result bound. *)
Theorem call_ev:
  gpu_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord b) /\
  evaluate (ev_body, dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («e», ValWord b)) =
    (SOME (Return (ValWord v)), (dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («e», ValWord b))
                                  with <|locals := FEMPTY; clock := ck|>) /\ ck < t.clock ==>
  evaluate (DecCall rt One «ev» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord v) (t with clock := ck)))
Proof
  strip_tac >> drule lookup_ev >> strip_tac >> fs[dec_clock_def] >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `t with <|locals := t.locals; clock := ck|> = t with clock := ck` by simp[state_component_equality] >> simp[]
QED

Theorem shl3:
  (n2w p << 3) = (n2w (8 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

(* An expression with no subexpression: one load of its tag, one of its value. *)
val leaf_tac = fs[exp_at_def, cell_def, SUBSET_DEF, ctx_at_def, regs_at_def, exp_regs_def, gpuMachineTheory.eval_def] >>
  qexists_tac `t.clock` >> fs ([ev_body_def, panSemTheory.eval_def, mem_load_def, shl3] @ run_ss) >>
  simp[state_component_equality];

(* ev computes eval, for a thread whose context the control block holds, on an expression whose registers it has, with clock for it. *)
Theorem ev_correct:
  !e (t : (64, 'ffi) panSem$state) a.
    exp_at t.memory ro a e /\ ro SUBSET t.memaddrs /\ ctx_at t.memory t.memaddrs k nr env th /\ exp_regs nr e /\
    gpu_in t.code /\ ops_ok t.code (:'ffi) /\ t.locals = FEMPTY |+ («k», ValWord k) |+ («e», ValWord a) /\
    ecost e <= t.clock ==>
    ?ck. t.clock - ecost e <= ck /\ ck <= t.clock /\
         evaluate (ev_body, t) = (SOME (Return (ValWord (w2w (eval env th e)))), t with <|locals := FEMPTY; clock := ck|>)
Proof
  Induct >> rpt strip_tac >> TRY (leaf_tac >> NO_TAC)
  >- (* Un: ev on the operand, then un. *)
     (fs[exp_at_def, cell_def, SUBSET_DEF, exp_regs_def, ecost_def] >>
      simp[ev_body_def] >> fs ([panSemTheory.eval_def, mem_load_def] @ run_ss) >>
      qmatch_goalsub_abbrev_tac `evaluate (DecCall «x» One «ev» _ _, tt)` >>
      first_x_assum (qspecl_then [`dec_clock tt with locals := FEMPTY |+ («k», ValWord k) |+ («e», ValWord b)`, `b`] mp_tac) >>
      impl_tac >- (simp[Abbr `tt`, dec_clock_def, SUBSET_DEF] >> fs[]) >>
      disch_then (qx_choose_then `c1` strip_assume_tac) >>
      drule_at (Pos (el 5)) call_ev >> disch_then (fn th => DEP_ONCE_REWRITE_TAC [th]) >>
      conj_tac >- (fs[Abbr `tt`, dec_clock_def, panSemTheory.eval_def, mem_load_def, FLOOKUP_UPDATE] >> fs run_ss) >>
      simp run_ss >>
      qmatch_goalsub_abbrev_tac `evaluate (DecCall «u» One «un» _ p1u, t2)` >>
      qpat_assum `ops_ok _ _` (strip_assume_tac o REWRITE_RULE [ops_ok_def]) >>
      first_x_assum (qspecl_then [`t2`, `«u»`, `p1u`, `Load One (Op Add [Var Local «e»; Const 8w])`, `Var Local «x»`, `u`,
                                  `eval env th e`] mp_tac) >>
      impl_tac
      >- (fs[Abbr `t2`, Abbr `tt`, set_var_def, dec_clock_def, panSemTheory.eval_def, mem_load_def, FLOOKUP_UPDATE] >> fs run_ss) >>
      disch_then (qx_choose_then `c2` strip_assume_tac) >> pop_assum (fn th => REWRITE_TAC [th]) >> simp run_ss >>
      simp[Abbr `p1u`, Abbr `t2`, Abbr `tt`] >>
      simp (run_ss @ [panSemTheory.eval_def, FLOOKUP_UPDATE, set_var_def, gpuMachineTheory.eval_def]) >>
      qexists_tac `c2` >> fs[dec_clock_def] >> simp[state_component_equality]) >>
  (* Bin: ev on each operand, then bin. *)
  fs[exp_at_def, cell_def, SUBSET_DEF, exp_regs_def, ecost_def] >>
  simp[ev_body_def] >> fs ([panSemTheory.eval_def, mem_load_def] @ run_ss) >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «a» One «ev» _ _, tt)` >>
  qpat_x_assum `!t' a'. exp_at t'.memory ro a' e /\ _ ==> _`
    (qspecl_then [`dec_clock tt with locals := FEMPTY |+ («k», ValWord k) |+ («e», ValWord b')`, `b'`] mp_tac) >>
  impl_tac >- (simp[Abbr `tt`, dec_clock_def] >> fs[]) >> disch_then (qx_choose_then `c1` strip_assume_tac) >>
  drule_at (Pos (el 5)) call_ev >> disch_then (fn th => DEP_ONCE_REWRITE_TAC [th]) >>
  conj_tac >- (fs[Abbr `tt`, dec_clock_def, panSemTheory.eval_def, mem_load_def, FLOOKUP_UPDATE] >> fs run_ss) >>
  simp run_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «b» One «ev» _ _, t2)` >>
  qpat_x_assum `!t' a'. exp_at t'.memory ro a' e' /\ _ ==> _`
    (qspecl_then [`dec_clock t2 with locals := FEMPTY |+ («k», ValWord k) |+ («e», ValWord c)`, `c`] mp_tac) >>
  impl_tac >- (simp[Abbr `t2`, Abbr `tt`, dec_clock_def, set_var_def] >> fs[dec_clock_def]) >>
  disch_then (qx_choose_then `c2` strip_assume_tac) >>
  drule_at (Pos (el 5)) call_ev >> disch_then (fn th => DEP_ONCE_REWRITE_TAC [th]) >>
  conj_tac
  >- (fs[Abbr `t2`, Abbr `tt`, set_var_def, dec_clock_def, panSemTheory.eval_def, mem_load_def, FLOOKUP_UPDATE] >> fs run_ss) >>
  simp run_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «c» One «bin» _ p1c, t3)` >>
  qpat_assum `ops_ok _ _` (strip_assume_tac o REWRITE_RULE [ops_ok_def]) >>
  qpat_x_assum `!t rt p1 e1 e2 e3 (op:binop) x y. _`
    (qspecl_then [`t3`, `«c»`, `p1c`, `Load One (Op Add [Var Local «e»; Const 8w])`, `Var Local «a»`, `Var Local «b»`, `b`,
                  `eval env th e`, `eval env th e'`] mp_tac) >>
  impl_tac
  >- (fs[Abbr `t3`, Abbr `t2`, Abbr `tt`, set_var_def, dec_clock_def, panSemTheory.eval_def, mem_load_def, FLOOKUP_UPDATE] >>
      fs run_ss) >>
  disch_then (qx_choose_then `c3` strip_assume_tac) >> pop_assum (fn th => REWRITE_TAC [th]) >>
  simp[Abbr `p1c`, Abbr `t3`, Abbr `t2`, Abbr `tt`] >>
  simp (run_ss @ [panSemTheory.eval_def, FLOOKUP_UPDATE, set_var_def, gpuMachineTheory.eval_def]) >>
  qexists_tac `c3` >> fs[dec_clock_def] >> simp[state_component_equality]
QED

(* A call of ev, from a caller whose context the control block holds: it gives eval, using at most ecost e + 1 of the clock. *)
Theorem call_ev_ok:
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ exp_at t.memory ro x e /\ ro SUBSET t.memaddrs /\
  ctx_at t.memory t.memaddrs k nr env th /\ exp_regs nr e /\
  eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord x) /\ ecost e + 1 <= (t : (64, 'ffi) panSem$state).clock ==>
  ?ck. t.clock - (ecost e + 1) <= ck /\ ck < t.clock /\
       !rt p1. evaluate (DecCall rt One «ev» [e1; e2] p1, t) =
                 (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                   (evaluate (p1, set_var rt (ValWord (w2w (eval env th e))) (t with clock := ck)))
Proof
  strip_tac >>
  qspecl_then [`e`, `dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («e», ValWord x)`, `x`] mp_tac ev_correct >>
  impl_tac >- fs[dec_clock_def] >> disch_then (qx_choose_then `c1` strip_assume_tac) >>
  qexists_tac `c1` >> fs[dec_clock_def] >> rpt gen_tac >> irule call_ev >> fs[dec_clock_def]
QED
