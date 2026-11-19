(* seg, the interpreter's loop that runs one thread until it waits at a barrier or finishes, proved against tseg: kstep applied to the
   thread and the memory until it stops. *)
Theory gpuSeg
Ancestors
  panSem panLang gpuProg gpuMachine gpuSched gpuSweep gpuRep gpuEv gpuThr gpuStep
Libs
  preamble wordsLib gpuTacsLib

Theorem lookup_step:
  gpu_in c ==> FLOOKUP c «step» = SOME ([(«k», One)], step_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

(* A call of step: what step_correct says, as a call. *)
Theorem call_step:
  thr_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k nr d env rg fb spa th /\
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ bounds_at t.memory t.memaddrs k env bd /\
  layout rd k ro env bt bd baddr w g rg nr fb d spa /\ th.tid DIV env.gs = g /\ ro SUBSET t.memaddrs /\
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ eval t e1 = SOME (ValWord k) /\ step_clock th + 1 <= t.clock ==>
  ?ck M'. t.clock - (step_clock th + 1) <= ck /\ ck < t.clock /\
          (!x. ~tcell rg nr fb d spa x /\ (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = t.memory x) /\
          (case after (kstep env th) m of
             NONE => M' = t.memory
           | SOME (th', m') => thr_at M' t.memaddrs ro k nr d env rg fb spa th' /\ mem_at M' t.memaddrs k env bt baddr w g m') /\
          !rt p1. evaluate (DecCall rt One «step» [e1] p1, t) =
                    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                      (evaluate (p1, set_var rt (ValWord (scode (kstep env th))) (t with <|clock := ck; memory := M'|>)))
Proof
  strip_tac >> qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k)`] mp_tac (Q.GEN `t` step_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> fs[dec_clock_def] >> rpt gen_tac >>
  drule lookup_step >> strip_tac >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck|> = t with <|memory := M'; clock := ck|>`
    by simp[state_component_equality] >> simp[]
QED

(* ---- seg against tseg ---- *)

(* A thread and the memory, stepped by kstep until it waits at a barrier or finishes, for at most n steps. *)
Definition tseg_def:
  tseg env 0 th (m : aloc -> word32) = (th, m) /\
  tseg env (SUC n) th m = case after (kstep env th) m of NONE => (th, m) | SOME (th', m') => tseg env n th' m'
End

(* The clock that takes. *)
Definition segclk_def:
  segclk env 0 th (m : aloc -> word32) = 0 /\
  segclk env (SUC n) th m =
    step_clock th + 3 + (case after (kstep env th) m of NONE => 0 | SOME (th', m') => segclk env n th' m')
End

Theorem after_scode:
  (after (kstep env th) m = NONE <=> scode (kstep env th) <> 2w)
Proof
  Cases_on `kstep env th` >> simp[after_def, scode_def]
QED

Theorem after_rank:
  after (kstep env th) m = SOME (th', m') ==> trank env th' < trank env th
Proof
  `ranked (kstep env) (trank env)` by rw[gpuSchedTheory.kstep_ranked] >>
  Cases_on `kstep env th` >> rw[after_def] >> fs[gpuSchedTheory.ranked_def] >> metis_tac[]
QED

(* The bounds are read only, so a step's stores leave them. *)
Theorem bounds_at_same:
  bounds_at M dm k env bd /\ layout rd k ro env bt bd baddr w g rg nr fb d spa /\
  (!x. ~tcell rg nr fb d spa x /\ (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = M x) ==>
  bounds_at M' dm k env bd
Proof
  rw[layout_def] >> `!x. x IN rd ==> M' x = M x` by metis_tac[] >>
  `M' (k + 80w) = M (k + 80w) /\ M' (k + 88w) = M (k + 88w)`
    by (rpt conj_tac >| map (fn c => qpat_assum `!x. x IN rd ==> _` irule >>
                                     qpat_assum `!c. c < 25 ==> _` (qspec_then c mp_tac) >> simp_tac (srw_ss()) []) [`10`, `11`]) >>
  fs[bounds_at_def] >> metis_tac[]
QED

Theorem after_tid:
  after (kstep env th) m = SOME (th', m') ==> th'.tid = th.tid
Proof
  simp[kstep_def] >> Cases_on `th.cont` >> simp[after_def] >> Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[after_def] >> rpt CASE_TAC >> rw[after_def, setreg_def] >> simp[]) >>
  rw[after_def, setreg_def] >> simp[]
QED

val ss = [panSemTheory.eval_def, mem_load_def] @ run_ss;

(* seg's loop, as parsed. *)
val seg_while = find_term (fn t => is_comb t andalso (fst (dest_const (fst (strip_comb t))) = "While" handle _ => false))
                          (rhs (concl seg_body_def));

(* The loop steps the thread until step says it has finished or waits: what tseg gives, with enough fuel and clock. *)
Theorem seg_loop:
  !n th m (t : (64, 'ffi) panSem$state).
    thr_at t.memory t.memaddrs ro k nr d env rg fb spa th /\ mem_at t.memory t.memaddrs k env bt baddr w g m /\
    bounds_at t.memory t.memaddrs k env bd /\ layout rd k ro env bt bd baddr w g rg nr fb d spa /\ th.tid DIV env.gs = g /\
    ro SUBSET t.memaddrs /\ gpu_in t.code /\ ops_ok t.code (:'ffi) /\
    FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «r» = SOME (ValWord 2w) /\ FLOOKUP t.locals «x» = NONE /\
    trank env th < n /\ segclk env n th m <= t.clock ==>
    ?ck M'. evaluate (^seg_while, t) =
              (NONE, t with <|locals := t.locals |+ («r», ValWord (scode (kstep env (FST (tseg env n th m)))));
                              clock := ck; memory := M'|>) /\
            t.clock - segclk env n th m <= ck /\ ck <= t.clock /\
            (!x. ~tcell rg nr fb d spa x /\ (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = t.memory x) /\
            thr_at M' t.memaddrs ro k nr d env rg fb spa (FST (tseg env n th m)) /\
            mem_at M' t.memaddrs k env bt baddr w g (SND (tseg env n th m)) /\
            after (kstep env (FST (tseg env n th m))) (SND (tseg env n th m)) = NONE
Proof
  Induct >> rpt strip_tac >- fs[] >>
  simp[Once evaluate_def] >> fs ss >>
  qspecl_then [`dec_clock t`, `Var Local «k»`] mp_tac (Q.GENL [`t`, `e1`] call_step) >>
  impl_tac >- fs ([dec_clock_def, segclk_def] @ ss) >>
  strip_tac >> qpat_x_assum `!rt p1. _` (fn th => ONCE_REWRITE_TAC [th]) >>
  fs (ss @ [dec_clock_def, set_var_def, is_valid_value_def, shape_of_def]) >>
  `t.locals |+ («r», ValWord (scode (kstep env th))) |+ («x», ValWord (scode (kstep env th))) \\ «x» =
   t.locals |+ («r», ValWord (scode (kstep env th)))`
    by (simp[DOMSUB_FUPDATE_THM] >> simp[fmap_EXT, DOMSUB_FAPPLY_THM, FAPPLY_FUPDATE_THM] >> rw[] >>
        fs[FLOOKUP_DEF, EXTENSION] >> metis_tac[]) >>
  fs[res_var_def] >> `t.locals \\ «x» = t.locals` by fs[DOMSUB_NOT_IN_DOM, FLOOKUP_DEF] >> fs[] >>
  Cases_on `after (kstep env th) m`
  >- (* the step was not taken: the loop ends *)
     (`scode (kstep env th) <> 2w` by metis_tac[after_scode] >> fs[] >>
      simp[Once evaluate_def] >> fs (ss @ [tseg_def, segclk_def]) >>
      qexistsl_tac [`ck`, `t.memory`] >> fs[state_component_equality, after_scode]) >>
  (* the step was taken: the loop goes on *)
  PairCases_on `x` >> `scode (kstep env th) = 2w` by metis_tac[after_scode, optionTheory.NOT_SOME_NONE] >> fs[] >>
  first_x_assum (qspecl_then [`x0`, `x1`, `t with <|locals := t.locals |+ («r», ValWord 2w); memory := M'; clock := ck|>`]
                   mp_tac) >>
  impl_tac >- (fs[FLOOKUP_UPDATE, segclk_def] >> rpt conj_tac
               >- metis_tac[bounds_at_same]
               >- metis_tac[after_tid]
               >- metis_tac[after_rank, DECIDE ``a < b /\ b < SUC n ==> a < n``]
               >> decide_tac) >>
  strip_tac >> qexistsl_tac [`ck'`, `M''`] >> fs[tseg_def, segclk_def, FUPDATE_EQ]
QED

(* seg: the thread stepped until it waits or finishes, returning 0 if it finished and 1 if it waits. *)
Theorem seg_correct:
  thr_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k nr d env rg fb spa th /\
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ bounds_at t.memory t.memaddrs k env bd /\
  layout rd k ro env bt bd baddr w g rg nr fb d spa /\ th.tid DIV env.gs = g /\ ro SUBSET t.memaddrs /\
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ t.locals = FEMPTY |+ («k», ValWord k) /\
  trank env th < n /\ segclk env n th m <= t.clock ==>
  ?ck M'. evaluate (seg_body, t) =
            (SOME (Return (ValWord (scode (kstep env (FST (tseg env n th m)))))),
             t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
          t.clock - segclk env n th m <= ck /\ ck <= t.clock /\
          (!x. ~tcell rg nr fb d spa x /\ (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = t.memory x) /\
          thr_at M' t.memaddrs ro k nr d env rg fb spa (FST (tseg env n th m)) /\
          mem_at M' t.memaddrs k env bt baddr w g (SND (tseg env n th m)) /\
          after (kstep env (FST (tseg env n th m))) (SND (tseg env n th m)) = NONE
Proof
  strip_tac >> simp[seg_body_def] >> fs ss >>
  qspecl_then [`n`, `th`, `m`, `t with locals := FEMPTY |+ («k», ValWord k) |+ («r», ValWord 2w)`] mp_tac seg_loop >>
  impl_tac >- fs[FLOOKUP_UPDATE] >> strip_tac >> fs[] >>
  fs (ss @ [FLOOKUP_UPDATE, size_of_shape_def]) >> qexistsl_tac [`ck`, `M'`] >> fs[state_component_equality]
QED

Theorem lookup_seg:
  gpu_in c ==> FLOOKUP c «seg» = SOME ([(«k», One)], seg_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

(* A call of seg. *)
Theorem call_seg:
  thr_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k nr d env rg fb spa th /\
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ bounds_at t.memory t.memaddrs k env bd /\
  layout rd k ro env bt bd baddr w g rg nr fb d spa /\ th.tid DIV env.gs = g /\ ro SUBSET t.memaddrs /\
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ eval t e1 = SOME (ValWord k) /\
  trank env th < n /\ segclk env n th m + 1 <= t.clock ==>
  ?ck M'. t.clock - (segclk env n th m + 1) <= ck /\ ck < t.clock /\
          (!x. ~tcell rg nr fb d spa x /\ (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = t.memory x) /\
          thr_at M' t.memaddrs ro k nr d env rg fb spa (FST (tseg env n th m)) /\
          mem_at M' t.memaddrs k env bt baddr w g (SND (tseg env n th m)) /\
          after (kstep env (FST (tseg env n th m))) (SND (tseg env n th m)) = NONE /\
          !rt p1. evaluate (DecCall rt One «seg» [e1] p1, t) =
                    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                      (evaluate (p1, set_var rt (ValWord (scode (kstep env (FST (tseg env n th m)))))
                                       (t with <|clock := ck; memory := M'|>)))
Proof
  strip_tac >> qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k)`] mp_tac (Q.GEN `t` seg_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> fs[dec_clock_def] >> rpt gen_tac >>
  drule lookup_seg >> strip_tac >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck|> = t with <|memory := M'; clock := ck|>`
    by simp[state_component_equality] >> simp[]
QED
