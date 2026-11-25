(* Calls of fast.pnk's vm_prep and vm_fast, as a caller such as nfrun.pnk's main makes them, each with x ticks left over for what
   follows: vm_prep_correct and vm_fast_correct, the latter with the machine's float functions IEEE's (vm_step_correct). *)
Theory fastGo
Ancestors
  panSem panLang panProps vmProg vmFloatProg fastProg machine vmStep vmSys vmLoop vmStepAll fastSpec fastLoop fastVm fastPrepRun
Libs
  preamble vmLookupLib

val lookup_vm_prep = save_thm ("lookup_vm_prep", lookup_from fast_in_def fast_code_def "vm_prep");
val lookup_vm_fast = save_thm ("lookup_vm_fast", lookup_from fast_in_def fast_code_def "vm_fast");

val eqs_tac = rpt AP_TERM_TAC >> simp[state_component_equality];
fun dc_tac lk = ONCE_REWRITE_TAC[evaluate_def] >> simp[OPT_MMAP_def, FUPDATE_LIST_THM] >>
   drule_then (fn th => simp[th]) lk >> simp[dec_clock_def, fix_clock_def, shape_of_def, empty_locals_def];

Theorem vm_prep_spare:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  tbl_ok k r m c h pt t.memaddrs p /\ core_in t.code /\ fast_in t.code /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) /\ 3 * p.code_len + x <= t.clock ==>
  ?ck M'. x <= ck /\
    evaluate (vm_prep_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
    tbl pt p M' /\ rep k r m c h M' t.memaddrs t.be p s /\
    (!a. (!j. j < p.code_len ==> a <> pt + n2w (16 * j) /\ a <> pt + n2w (16 * j) + 8w) ==> M' a = t.memory a)
Proof
  strip_tac >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `pt`, `t with clock := t.clock - x`, `p`, `s`] mp_tac
    (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`] vm_prep_correct) >>
  impl_tac >- fs[] >> simp[] >> strip_tac >>
  drule (INST_TYPE [alpha |-> ``:64``] panPropsTheory.evaluate_add_clock_eq) >> simp[] >>
  disch_then (qspec_then `x` mp_tac) >>
  `(t with clock := t.clock - x + x) = t` by simp[state_component_equality] >> simp[] >> strip_tac >>
  qexistsl_tac [`ck + x`, `M'`] >> simp[] >>
  `(t with clock := t.clock) = t` by simp[state_component_equality] >> fs[]
QED

Theorem call_vm_prep:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ tbl_ok k r m c h pt t.memaddrs p /\
  core_in t.code /\ fast_in t.code /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord pt) /\ t.clock <> 0 /\
  3 * p.code_len + x <= t.clock - 1 ==>
  ?ck M'. x <= ck /\ tbl pt p M' /\ rep k r m c h M' t.memaddrs t.be p s /\
    (!a. (!j. j < p.code_len ==> a <> pt + n2w (16 * j) /\ a <> pt + n2w (16 * j) + 8w) ==> M' a = t.memory a) /\
    evaluate (DecCall rt One «vm_prep» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := ck; memory := M' |>)))
Proof
  strip_tac >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `pt`, `dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt)`,
               `p`, `s`, `x`] mp_tac (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`] vm_prep_spare) >>
  impl_tac >- fs[dec_clock_def] >>
  PURE_REWRITE_TAC[dec_clock_def] >> SIMP_TAC (srw_ss()) [] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`] >> simp[] >> dc_tac lookup_vm_prep >>
  `ck <= t.clock - 1` by (imp_res_tac evaluate_clock >> fs[]) >> TRY eqs_tac
QED

val vm_fast_ieee = MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (Q.INST [`fo` |-> `ieee_ops`] vm_fast_correct)) vm_step_correct;

Theorem vm_fast_spare:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ tbl pt p t.memory /\
  tbl_ok k r m c h pt t.memaddrs p /\ core_in t.code /\ float_in t.code /\ fast_in t.code /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) /\ host_ok t.ffi.oracle /\
  (step_clock h p + 12) * (s.fuel + 1) + x <= t.clock ==>
  ?ck M'. x <= ck /\ evaluate (vm_fast_body, t) =
      (SOME (Return (ValWord (stat_code (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat))),
       t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := SND (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)|>) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running
Proof
  strip_tac >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `pt`, `t with clock := t.clock - x`, `p`, `s`] mp_tac
    (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`] vm_fast_ieee) >>
  impl_tac >- fs[] >> simp[] >> strip_tac >>
  drule (INST_TYPE [alpha |-> ``:64``] panPropsTheory.evaluate_add_clock_eq) >> simp[] >>
  disch_then (qspec_then `x` mp_tac) >>
  `(t with clock := t.clock - x + x) = t` by simp[state_component_equality] >> simp[] >> strip_tac >>
  qexistsl_tac [`ck + x`, `M'`] >> simp[] >>
  `(t with clock := t.clock) = t` by simp[state_component_equality] >> fs[]
QED

Theorem call_vm_fast:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ tbl pt p t.memory /\
  tbl_ok k r m c h pt t.memaddrs p /\ core_in t.code /\ float_in t.code /\ fast_in t.code /\
  eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord pt) /\ t.clock <> 0 /\
  host_ok t.ffi.oracle /\ (step_clock h p + 12) * (s.fuel + 1) + x <= t.clock - 1 ==>
  ?ck M'. x <= ck /\ rep k r m c h M' t.memaddrs t.be p (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running /\
    evaluate (DecCall rt One «vm_fast» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (stat_code (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat))
                       (t with <| clock := ck; memory := M'; ffi := SND (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi) |>)))
Proof
  strip_tac >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `pt`, `dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt)`,
               `p`, `s`, `x`] mp_tac (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`] vm_fast_spare) >>
  impl_tac >- fs[dec_clock_def] >>
  PURE_REWRITE_TAC[dec_clock_def] >> SIMP_TAC (srw_ss()) [] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`] >> simp[] >> dc_tac lookup_vm_fast >>
  `ck <= t.clock - 1` by (imp_res_tac evaluate_clock >> fs[]) >> TRY eqs_tac
QED
