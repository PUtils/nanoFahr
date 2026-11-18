(* sweep, every thread of the workgroup taking its turn in order, proved against tsweep: tvisit applied to each thread in turn. *)
Theory gpuSwp
Ancestors
  panSem panLang gpuProg gpuMachine gpuSched gpuSweep gpuRep gpuEv gpuThr gpuStep gpuSeg gpuGrp
Libs
  preamble wordsLib gpuTacsLib

Theorem lookup_visit:
  gpu_in c ==> FLOOKUP c «visit» = SOME ([(«k», One); («j», One)], visit_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

(* A call of visit, as call_seg is a call of seg. *)
Theorem call_visit:
  grp_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k env nr d RB FB SB g ls /\
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ bounds_at t.memory t.memaddrs k env bd /\
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ ro SUBSET t.memaddrs /\
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ j < env.gs /\
  eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord (n2w j)) /\
  trank env (ls (g * env.gs + j)) < n /\ vclk env n (ls (g * env.gs + j)) m + 1 <= t.clock ==>
  ?ck M'. t.clock - (vclk env n (ls (g * env.gs + j)) m + 1) <= ck /\ ck < t.clock /\
          (!x. ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x /\ (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==>
               M' x = t.memory x) /\
          grp_at M' t.memaddrs ro k env nr d RB FB SB g
            ((g * env.gs + j =+ FST (tvisit env n (ls (g * env.gs + j)) m)) ls) /\
          mem_at M' t.memaddrs k env bt baddr w g (SND (tvisit env n (ls (g * env.gs + j)) m)) /\
          !rt p1. evaluate (DecCall rt One «visit» [e1; e2] p1, t) =
                    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                      (evaluate (p1, set_var rt (ValWord 0w) (t with <|clock := ck; memory := M'|>)))
Proof
  strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («j», ValWord (n2w j))`] mp_tac
    (Q.GEN `t` visit_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> fs[dec_clock_def] >> rpt gen_tac >>
  drule lookup_visit >> strip_tac >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck|> = t with <|memory := M'; clock := ck|>`
    by simp[state_component_equality] >> simp[]
QED

(* A thread's turn leaves the loop bounds where they were. *)
Theorem visit_bounds:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ j < env.gs /\ bounds_at M dm k env bd /\
  (!x. ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x /\ (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==>
       M' x = M x) ==>
  bounds_at M' dm k env bd
Proof
  strip_tac >> `layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by fs[glayout_def] >>
  `!x. x IN rd /\ ~vcell k x ==> M' x = M x` by (rw[] >> first_x_assum irule >> fs[layout_def] >> metis_tac[]) >>
  `k + 80w IN rd /\ k + 88w IN rd`
    by (fs[layout_def] >> conj_tac >| map (fn c => qpat_assum `!c. c < 25 ==> _` (qspec_then c mp_tac) >> simp_tac (srw_ss()) [])
                                          [`10`, `11`]) >>
  `~vcell k (k + 80w) /\ ~vcell k (k + 88w)` by rw[vcell_def, WORD_EQ_ADD_LCANCEL] >>
  `!b. b < LENGTH env.bounds ==> M' (bd + n2w (8 * b)) = M (bd + n2w (8 * b))`
    by (rpt strip_tac >> qpat_x_assum `!x. x IN rd /\ _ ==> _` irule >> reverse conj_tac >- fs[layout_def] >>
        strip_tac >> qpat_x_assum `glayout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [glayout_def]) >>
        first_x_assum drule >> strip_tac >> res_tac >> fs[]) >>
  fs[bounds_at_def]
QED

(* ---- sweep against tsweep ---- *)

(* Threads j, j + 1, ... of workgroup g, i of them, take their turns in order. *)
Definition tsweep_def:
  tsweep env n g j 0 ls m = (ls, m) /\
  tsweep env n g j (SUC i) ls m =
    tsweep env n g (j + 1) i ((g * env.gs + j =+ FST (tvisit env n (ls (g * env.gs + j)) m)) ls)
           (SND (tvisit env n (ls (g * env.gs + j)) m))
End

(* The clock those turns take. *)
Definition swclk_def:
  swclk env n g j 0 ls m = 0 /\
  swclk env n g j (SUC i) ls m =
    vclk env n (ls (g * env.gs + j)) m + 2 +
    swclk env n g (j + 1) i ((g * env.gs + j =+ FST (tvisit env n (ls (g * env.gs + j)) m)) ls)
          (SND (tvisit env n (ls (g * env.gs + j)) m))
End

val sweep_while = find_term (fn t => is_comb t andalso (fst (dest_const (fst (strip_comb t))) = "While" handle _ => false))
                            (rhs (concl sweep_body_def));

val ss = [panSemTheory.eval_def, mem_load_def, set_var_def, word_add_n2w] @ run_ss;

Theorem sweep_loop:
  !i j ls m (t : (64, 'ffi) panSem$state).
    j + i = env.gs /\ env.gs < dimword (:64) /\
    grp_at t.memory t.memaddrs ro k env nr d RB FB SB g ls /\ mem_at t.memory t.memaddrs k env bt baddr w g m /\
    bounds_at t.memory t.memaddrs k env bd /\ glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ ro SUBSET t.memaddrs /\
    gpu_in t.code /\ ops_ok t.code (:'ffi) /\
    FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «gs» = SOME (ValWord (n2w env.gs)) /\
    FLOOKUP t.locals «j» = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals «z» = NONE /\
    (!j'. j <= j' /\ j' < env.gs ==> trank env (ls (g * env.gs + j')) < n) /\ swclk env n g j i ls m <= t.clock ==>
    ?ck M'. evaluate (^sweep_while, t) =
              (NONE, t with <|locals := t.locals |+ («j», ValWord (n2w env.gs)); clock := ck; memory := M'|>) /\
            t.clock - swclk env n g j i ls m <= ck /\ ck <= t.clock /\
            (!x. (!j'. j' < env.gs ==> ~tcell (trg RB nr j') nr (tfb FB d j') d (tsp SB j') x) /\
                 (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==> M' x = t.memory x) /\
            grp_at M' t.memaddrs ro k env nr d RB FB SB g (FST (tsweep env n g j i ls m)) /\
            mem_at M' t.memaddrs k env bt baddr w g (SND (tsweep env n g j i ls m)) /\
            bounds_at M' t.memaddrs k env bd
Proof
  Induct >> rpt strip_tac
  >- (simp[Once evaluate_def] >> fs ss >> simp[tsweep_def, swclk_def] >>
      qexistsl_tac [`t.clock`, `t.memory`] >> simp[state_component_equality] >> fs[FLOOKUP_DEF] >> metis_tac[FUPDATE_ELIM]) >>
  `j < env.gs` by decide_tac >>
  `n2w j <+ (n2w env.gs : word64)` by (`j < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  simp[Once evaluate_def] >> fs ss >>
  `t.clock <> 0` by fs[swclk_def] >> simp[] >>
  qspecl_then [`dec_clock t`, `Var Local «k»`, `Var Local «j»`] mp_tac (Q.GENL [`t`, `e1`, `e2`] call_visit) >>
  impl_tac >- (fs ([swclk_def, dec_clock_def] @ ss) >> fs[]) >>
  strip_tac >> qpat_x_assum `!rt p1. _` (fn th => ONCE_REWRITE_TAC [th]) >>
  fs (ss @ [is_valid_value_def, shape_of_def, res_var_def, dec_clock_def]) >>
  `t.locals \\ «z» = t.locals` by fs[DOMSUB_NOT_IN_DOM, FLOOKUP_DEF] >> pop_assum SUBST1_TAC >>
  `bounds_at M' t.memaddrs k env bd` by (irule visit_bounds >> metis_tac[]) >>
  first_x_assum (qspecl_then [`j + 1`, `(j + g * env.gs =+ FST (tvisit env n (ls (j + g * env.gs)) m)) ls`,
                              `SND (tvisit env n (ls (j + g * env.gs)) m)`,
                              `t with <|locals := t.locals |+ («j», ValWord (n2w (j + 1))); memory := M'; clock := ck|>`]
                  mp_tac) >>
  impl_tac >- (fs[FLOOKUP_UPDATE, swclk_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[]) >>
  strip_tac >> qexistsl_tac [`ck'`, `M''`] >> fs[tsweep_def, swclk_def, FUPDATE_EQ] >> rpt strip_tac >> fs[]
QED

(* sweep: every thread of workgroup g takes its turn, in order, as tsweep says. *)
Theorem sweep_correct:
  grp_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k env nr d RB FB SB g ls /\
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ bounds_at t.memory t.memaddrs k env bd /\
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ ro SUBSET t.memaddrs /\
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ env.gs < dimword (:64) /\ t.locals = FEMPTY |+ («k», ValWord k) /\
  (!j. j < env.gs ==> trank env (ls (g * env.gs + j)) < n) /\ swclk env n g 0 env.gs ls m <= t.clock ==>
  ?ck M'. evaluate (sweep_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
          t.clock - swclk env n g 0 env.gs ls m <= ck /\ ck <= t.clock /\
          (!x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
               (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==> M' x = t.memory x) /\
          grp_at M' t.memaddrs ro k env nr d RB FB SB g (FST (tsweep env n g 0 env.gs ls m)) /\
          mem_at M' t.memaddrs k env bt baddr w g (SND (tsweep env n g 0 env.gs ls m)) /\
          bounds_at M' t.memaddrs k env bd
Proof
  strip_tac >> qpat_assum `grp_at _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [grp_at_def]) >>
  qpat_assum `!c. c < 25 ==> _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC `12`) >>
  simp[sweep_body_def] >> fs ss >>
  qspecl_then [`env.gs`, `0`, `ls`, `m`, `t with locals := FEMPTY |+ («k», ValWord k) |+ («gs», ValWord (n2w env.gs)) |+
                                                         («j», ValWord 0w)`] mp_tac sweep_loop >>
  impl_tac >- (fs[FLOOKUP_UPDATE] >> fs[grp_at_def]) >>
  strip_tac >> fs[] >> simp ss >> qexistsl_tac [`ck`, `M'`] >> simp[state_component_equality]
QED

(* ---- live ---- *)

(* Some thread of workgroup g below j has not finished. *)
Definition glive_def:
  glive env g (ls : num -> thread) j <=> ?j'. j' < j /\ (ls (g * env.gs + j')).cont <> []
End

Theorem glive_suc:
  glive env g ls (SUC j) <=> glive env g ls j \/ (ls (g * env.gs + j)).cont <> []
Proof
  simp[glive_def, prim_recTheory.LESS_THM, LEFT_AND_OVER_OR, EXISTS_OR_THM] >> metis_tac[]
QED

(* Thread j's stack count is 0 just when it has finished. *)
Theorem grp_count:
  grp_at M dm ro k env nr d RB FB SB g ls /\ j < env.gs ==>
  SB + n2w (8 * j) IN dm /\ M (SB + n2w (8 * j)) = Word (n2w (LENGTH (ls (g * env.gs + j)).cont)) /\
  (n2w (LENGTH (ls (g * env.gs + j)).cont) = (0w : word64) <=> (ls (g * env.gs + j)).cont = [])
Proof
  strip_tac >> `tst_at M dm ro nr d (trg RB nr j) (tfb FB d j) (tsp SB j) (ls (g * env.gs + j))` by fs[grp_at_def] >>
  fs[tst_at_def, tsp_def] >>
  `LENGTH (ls (g * env.gs + j)).cont < dimword (:64)`
    by (qspec_then `(ls (g * env.gs + j)).cont` mp_tac length_cdepth >> fs[]) >>
  simp[n2w_11] >> fs[]
QED

val live_while = find_term (fn t => is_comb t andalso (fst (dest_const (fst (strip_comb t))) = "While" handle _ => false))
                           (rhs (concl live_body_def));

Theorem live_loop:
  !i j (t : (64, 'ffi) panSem$state).
    j + i = env.gs /\ env.gs < dimword (:64) /\ grp_at t.memory t.memaddrs ro k env nr d RB FB SB g ls /\
    FLOOKUP t.locals «gs» = SOME (ValWord (n2w env.gs)) /\ FLOOKUP t.locals «sc» = SOME (ValWord SB) /\
    FLOOKUP t.locals «j» = SOME (ValWord (n2w j)) /\
    FLOOKUP t.locals «l» = SOME (ValWord (if glive env g ls j then 1w else 0w)) /\ i <= t.clock ==>
    ?lc. evaluate (^live_while, t) = (NONE, t with <|locals := lc; clock := t.clock - i|>) /\
         FLOOKUP lc «l» = SOME (ValWord (if glive env g ls env.gs then 1w else 0w))
Proof
  Induct >> rpt strip_tac
  >- (simp[Once evaluate_def] >> fs ss >> qexists_tac `t.locals` >> simp[state_component_equality]) >>
  `j < env.gs` by decide_tac >>
  `n2w j <+ (n2w env.gs : word64)` by (`j < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  drule_all grp_count >> strip_tac >>
  simp[Once evaluate_def] >> fs (ss @ [shl3, word_mul_n2w, dec_clock_def]) >>
  `t.clock <> 0` by decide_tac >> simp[] >>
  Cases_on `(ls (g * env.gs + j)).cont = []` >> fs (ss @ [shl3, word_mul_n2w]) >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, t2)` >>
  first_x_assum (qspecl_then [`j + 1`, `t2`] mp_tac) >>
  (impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE, GSYM ADD1, glive_suc] >> fs[])) >>
  strip_tac >> qexists_tac `lc` >> fs[Abbr `t2`] >> simp[state_component_equality]
QED

(* live: 1 if some thread of the workgroup has not finished, else 0. *)
Theorem live_correct:
  grp_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k env nr d RB FB SB g ls /\ env.gs < dimword (:64) /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ env.gs <= t.clock ==>
  evaluate (live_body, t) =
    (SOME (Return (ValWord (if glive env g ls env.gs then 1w else 0w))), t with <|locals := FEMPTY; clock := t.clock - env.gs|>)
Proof
  strip_tac >> qpat_assum `grp_at _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [grp_at_def]) >>
  map_every (fn c => qpat_assum `!c. c < 25 ==> _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c)) [`3`, `12`] >>
  simp[live_body_def] >> fs ss >>
  qspecl_then [`env.gs`, `0`, `t with locals := FEMPTY |+ («k», ValWord k) |+ («gs», ValWord (n2w env.gs)) |+
                                   («sc», ValWord SB) |+ («j», ValWord 0w) |+ («l», ValWord 0w)`] mp_tac live_loop >>
  impl_tac >- (fs[FLOOKUP_UPDATE, glive_def] >> fs[grp_at_def]) >>
  strip_tac >> fs[] >> simp ss >> simp[state_component_equality]
QED

Theorem lookup_live:
  gpu_in c ==> FLOOKUP c «live» = SOME ([(«k», One)], live_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

Theorem call_live:
  grp_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k env nr d RB FB SB g ls /\ env.gs < dimword (:64) /\
  gpu_in t.code /\ eval t e1 = SOME (ValWord k) /\ env.gs + 1 <= t.clock ==>
  !rt p1. evaluate (DecCall rt One «live» [e1] p1, t) =
            (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
              (evaluate (p1, set_var rt (ValWord (if glive env g ls env.gs then 1w else 0w))
                               (t with clock := t.clock - (env.gs + 1))))
Proof
  strip_tac >> qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k)`] mp_tac (Q.GEN `t` live_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> rpt gen_tac >>
  drule lookup_live >> strip_tac >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `t with <|locals := t.locals; clock := t.clock - (env.gs + 1)|> = t with clock := t.clock - (env.gs + 1)`
    by simp[state_component_equality] >> simp[]
QED
