(* sweep, every thread of the workgroup taking its turn in order, proved against tsweep: tvisit applied to each thread in turn. *)
Theory gpuSwp
Ancestors
  panSem panLang gpuProg gpuMachine gpuSched gpuSweep gpuRep gpuEv gpuThr gpuStep gpuSeg gpuGrp
Libs
  preamble wordsLib gpuTacsLib dep_rewrite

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

(* ---- start ---- *)

(* Words j, j + 1, ... from b, i of them, set to 0. *)
Definition fill_def:
  fill b j 0 (M : word64 -> 64 word_lab) = M /\
  fill b j (SUC i) M = fill b (j + 1) i ((b + n2w (8 * j) =+ Word 0w) M)
End

Theorem fill_apply:
  !i j M x. fill b j i M x = if (?c. j <= c /\ c < j + i /\ x = b + n2w (8 * c)) then Word 0w else M x
Proof
  Induct >> simp[fill_def] >> rpt gen_tac >> simp[combinTheory.APPLY_UPDATE_THM] >> rw[] >>
  TRY (`F` by decide_tac >> fs[] >> NO_TAC) >> qpat_x_assum `!j M x. _` kall_tac >> fs[] >>
  TRY (first_x_assum (qspec_then `c` mp_tac) >> simp[] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `j` mp_tac) >> simp[] >> NO_TAC) >>
  Cases_on `c = j` >> fs[] >> first_x_assum (qspec_then `c` mp_tac) >> simp[]
QED

val ss2 = ss @ [mem_store_def, mem_stores_def, flatten_def, shl3, word_mul_n2w];

Theorem fill_loop:
  !i j (t : (64, 'ffi) panSem$state).
    FLOOKUP t.locals «i» = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals nv = SOME (ValWord (n2w (j + i))) /\
    FLOOKUP t.locals bv = SOME (ValWord b) /\ j + i < dimword (:64) /\ bv <> «i» /\ nv <> «i» /\
    (!c. j <= c /\ c < j + i ==> b + n2w (8 * c) IN t.memaddrs) /\ i <= t.clock ==>
    evaluate (While (Cmp Lower (Var Local «i») (Var Local nv))
                (Seq (Seq (Annot «location» l1) (Store (Op Add [Var Local bv; Shift Lsl (Var Local «i») (Const 3w)]) (Const 0w)))
                     (Seq (Annot «location» l2) (Assign Local «i» (Op Add [Var Local «i»; Const 1w])))), t) =
      (NONE, t with <|locals := t.locals |+ («i», ValWord (n2w (j + i))); clock := t.clock - i;
                      memory := fill b j i t.memory|>)
Proof
  Induct >> rpt strip_tac
  >- (simp[Once evaluate_def] >> fs ss2 >> simp[state_component_equality, fill_def] >> fs[FLOOKUP_DEF] >>
      metis_tac[FUPDATE_ELIM]) >>
  `n2w j <+ (n2w (j + SUC i) : word64)` by (`j < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  `t.clock <> 0` by decide_tac >>
  simp[Once evaluate_def] >> fs (ss2 @ [dec_clock_def, is_valid_value_def, shape_of_def]) >>
  `b + n2w (8 * j) IN t.memaddrs` by (first_x_assum irule >> simp[]) >> fs ss2 >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, t2)` >>
  first_x_assum (qspecl_then [`j + 1`, `t2`] mp_tac) >>
  impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE] >> fs[ADD1] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  simp[Abbr `t2`, fill_def, ADD1, FUPDATE_EQ, state_component_equality]
QED

(* Threads j, j + 1, ... , i of them, each at one frame Run (the statement at a): thread c's first frame at fb c, its count at sc c. *)
Definition finit_def:
  finit (fb : num -> word64) (sc : num -> word64) (a : word64) (j : num) 0 (M : word64 -> 64 word_lab) = M /\
  finit fb sc a j (SUC i) M =
    finit fb sc a (j + 1) i ((sc j =+ Word 1w) ((fb j + 8w =+ Word a) ((fb j =+ Word 0w) M)))
End

Theorem finit_apply:
  !(i : num) (j : num) M x.
    (!(c : num) (c' : num). j <= c /\ c < j + i /\ j <= c' /\ c' < j + i ==>
            fb c <> fb c' + 8w /\ fb c <> sc c' /\ fb c + 8w <> sc c' /\ (c <> c' ==> fb c <> fb c' /\ sc c <> sc c')) ==>
    finit fb sc a j i M x =
      if ?c. j <= c /\ c < j + i /\ x = sc c then Word 1w
      else if ?c. j <= c /\ c < j + i /\ x = fb c + 8w then Word a
      else if ?c. j <= c /\ c < j + i /\ x = fb c then Word 0w
      else M x
Proof
  Induct >> simp[finit_def] >> rpt strip_tac >- (rw[] >> fs[]) >>
  `!c. j <= c /\ c < j + SUC i <=> c = j \/ (j + 1 <= c /\ c < i + (j + 1))` by decide_tac >>
  asm_rewrite_tac[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >> simp_tac std_ss [] >>
  simp[combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[] >> qpat_x_assum `!j M x. _` kall_tac >>
  `(j:num) <= j /\ j < j + SUC i` by decide_tac >>
  `!c:num. (j + 1 <= c ==> j <= c) /\ (c < i + (j + 1) ==> c < j + SUC i) /\ (j <= c /\ c <> j ==> j + 1 <= c) /\
           (c < j + SUC i ==> c < i + (j + 1))` by decide_tac >>
  metis_tac[]
QED

val frames_while = find_term (fn t => (case strip_comb t of
                                         (c, [g, _]) => fst (dest_const c) = "While" andalso
                                                        String.isSubstring "«j»" (term_to_string g)
                                       | _ => false) handle _ => false)
                             (rhs (concl start_body_def));

Theorem frames_loop:
  !i j (t : (64, 'ffi) panSem$state).
    FLOOKUP t.locals «j» = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals «gs» = SOME (ValWord (n2w (j + i))) /\
    FLOOKUP t.locals «fr» = SOME (ValWord FB) /\ FLOOKUP t.locals «d» = SOME (ValWord (n2w d)) /\
    FLOOKUP t.locals «sc» = SOME (ValWord SB) /\ FLOOKUP t.locals «body» = SOME (ValWord a) /\
    FLOOKUP t.locals «f» = NONE /\ j + i < dimword (:64) /\
    (!c. j <= c /\ c < j + i ==> tfb FB d c IN t.memaddrs /\ tfb FB d c + 8w IN t.memaddrs /\ tsp SB c IN t.memaddrs) /\
    i <= t.clock ==>
    evaluate (^frames_while, t) =
      (NONE, t with <|locals := t.locals |+ («j», ValWord (n2w (j + i))); clock := t.clock - i;
                      memory := finit (tfb FB d) (tsp SB) a j i t.memory|>)
Proof
  Induct >> rpt strip_tac
  >- (simp[Once evaluate_def] >> fs ss2 >> simp[state_component_equality, finit_def] >> fs[FLOOKUP_DEF] >>
      metis_tac[FUPDATE_ELIM]) >>
  `n2w j <+ (n2w (j + SUC i) : word64)` by (`j < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  `t.clock <> 0` by decide_tac >>
  `tfb FB d j IN t.memaddrs /\ tfb FB d j + 8w IN t.memaddrs /\ tsp SB j IN t.memaddrs` by (first_x_assum irule >> simp[]) >>
  `j * d * 40 = 40 * (d * j)` by simp[] >>
  fs[tfb_def, tsp_def] >>
  simp[Once evaluate_def] >> fs (ss2 @ [dec_clock_def, is_valid_value_def, shape_of_def, FLOOKUP_UPDATE, res_var_def]) >>
  `t.locals \\ «f» = t.locals` by fs[DOMSUB_NOT_IN_DOM, FLOOKUP_DEF] >>
  simp[DOMSUB_FUPDATE_THM] >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, t2)` >>
  first_x_assum (qspecl_then [`j + 1`, `t2`] mp_tac) >>
  impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE] >> fs[ADD1, tfb_def, tsp_def] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  simp[Abbr `t2`, finit_def, ADD1, FUPDATE_EQ, state_component_equality, tfb_def, tsp_def]
QED

(* The workgroup's registers, word c of them, are thread c DIV nr's register c MOD nr. *)
Theorem reg_split:
  0 < nr /\ c < gs * nr ==> c DIV nr < gs /\ c MOD nr < nr /\ RB + n2w (8 * c) = rcell (trg RB nr (c DIV nr)) (c MOD nr)
Proof
  strip_tac >> `c = c DIV nr * nr + c MOD nr /\ c MOD nr < nr` by metis_tac[DIVISION] >>
  `8 * c = 8 * (nr * (c DIV nr)) + 8 * (c MOD nr)`
    by (qpat_x_assum `c = _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp[]) >>
  rpt conj_tac >- fs[DIV_LT_X] >- fs[] >>
  rewrite_tac[rcell_def, trg_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> pop_assum (fn th => rewrite_tac [th])
QED

Theorem reg_join:
  j < gs /\ r < nr ==> nr * j + r < gs * nr /\ rcell (trg RB nr j) r = RB + n2w (8 * (nr * j + r))
Proof
  strip_tac >> conj_tac
  >- (`j + 1 <= gs` by decide_tac >> `(j + 1) * nr <= gs * nr` by metis_tac[LESS_MONO_MULT] >>
      `(j + 1) * nr = nr * j + nr` by rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1, Once MULT_COMM] >> decide_tac) >>
  rewrite_tac[rcell_def, trg_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB]
QED

(* A thread's first frame and its count are its own cells. *)
Theorem first_cells:
  0 < d ==> tcell rg nr fb d spa fb /\ tcell rg nr fb d spa (fb + 8w) /\ tcell rg nr fb d spa spa
Proof
  rw[tcell_def] >> disj2_tac >> disj1_tac >| [qexistsl_tac [`0`, `0`], qexistsl_tac [`0`, `1`]] >> simp[]
QED

Theorem start_cells:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ 0 < d ==>
  !c c'. c < env.gs /\ c' < env.gs ==>
         tfb FB d c <> tfb FB d c' + 8w /\ tfb FB d c <> tsp SB c' /\ tfb FB d c + 8w <> tsp SB c' /\
         (c <> c' ==> tfb FB d c <> tfb FB d c' /\ tsp SB c <> tsp SB c')
Proof
  strip_tac >> fs[glayout_def] >>
  `!j. j < env.gs ==> tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) (tfb FB d j) /\
                      tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) (tfb FB d j + 8w) /\
                      tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) (tsp SB j)` by metis_tac[first_cells] >>
  rpt gen_tac >> strip_tac >> Cases_on `c = c'`
  >- (rw[] >> `layout rd k ro env bt bd baddr w g (trg RB nr c) nr (tfb FB d c) d (tsp SB c)` by fs[] >>
      drule layout_apart >> rw[fcell_def] >>
      TRY (ONCE_REWRITE_TAC [EQ_SYM_EQ] >> simp[WORD_ADD_INV_0_EQ] >> NO_TAC) >>
      qpat_x_assum `!i j. i < d /\ j < 5 ==> _ <> tsp SB c /\ _` (fn th =>
        (mp_tac (Q.SPECL [`0`, `0`] th) >> simp[] >> NO_TAC) ORELSE
        (mp_tac (Q.SPECL [`0`, `1`] th) >> simp[] >> metis_tac[WORD_ADD_COMM]))) >>
  qpat_x_assum `!j. j < env.gs ==> layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `!x. vcell k x ==> _` kall_tac >> rpt strip_tac >> metis_tac[]
QED

(* The memory start leaves, cell by cell. The proof is replayed through the goalstack. *)
open proofManagerLib;
val _ = g `glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ 0 < d /\
  M3 = finit (tfb FB d) (tsp SB) ba 0 env.gs (fill RB 0 (nr * env.gs) (fill w 0 env.wsize M)) ==>
  (!x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
       (!i. i < env.wsize ==> x <> w + n2w (8 * i)) ==> M3 x = M x) /\
  (!j. j < env.gs ==> M3 (tfb FB d j) = Word 0w /\ M3 (tfb FB d j + 8w) = Word ba /\ M3 (tsp SB j) = Word 1w) /\
  (!j r. j < env.gs /\ r < nr ==> M3 (rcell (trg RB nr j) r) = Word 0w) /\
  (!i. i < env.wsize ==> M3 (w + n2w (8 * i)) = Word 0w)`;
val _ = e (strip_tac);
val _ = e (`!c c'. c < env.gs /\ c' < env.gs ==>
         tfb FB d c <> tfb FB d c' + 8w /\ tfb FB d c <> tsp SB c' /\ tfb FB d c + 8w <> tsp SB c' /\
         (c <> c' ==> tfb FB d c <> tfb FB d c' /\ tsp SB c <> tsp SB c')` by (mp_tac start_cells >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp_tac std_ss []));
val _ = e (sg `!x. M3 x = if ?c. c < env.gs /\ x = tsp SB c then Word 1w
               else if ?c. c < env.gs /\ x = tfb FB d c + 8w then Word ba
               else if ?c. c < env.gs /\ x = tfb FB d c then Word 0w
               else fill RB 0 (nr * env.gs) (fill w 0 env.wsize M) x`);
val _ = e (gen_tac >> qpat_x_assum `M3 = _` SUBST1_TAC >>
         qspecl_then [`env.gs`, `0`, `fill RB 0 (nr * env.gs) (fill w 0 env.wsize M)`, `x`] mp_tac
           (INST [``fb : num -> word64`` |-> ``tfb FB d``, ``sc : num -> word64`` |-> ``tsp SB``, ``a : word64`` |-> ``ba : word64``] finit_apply) >>
         impl_tac);
val _ = e (rpt gen_tac >> strip_tac >> qpat_x_assum `!c c'. _` (qspecl_then [`c`, `c'`] mp_tac) >>
   (impl_tac >- decide_tac) >> simp_tac std_ss []);
val _ = e (simp_tac (srw_ss()) []);
val _ = e (`!j. j < env.gs ==> layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by fs[glayout_def] >>
   `!i j x. i < env.gs /\ j < env.gs /\ i <> j /\ tcell (trg RB nr i) nr (tfb FB d i) d (tsp SB i) x ==>
            ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x` by fs[glayout_def] >>
   `!c. c < env.gs ==> tcell (trg RB nr c) nr (tfb FB d c) d (tsp SB c) (tfb FB d c) /\
                       tcell (trg RB nr c) nr (tfb FB d c) d (tsp SB c) (tfb FB d c + 8w) /\
                       tcell (trg RB nr c) nr (tfb FB d c) d (tsp SB c) (tsp SB c)` by metis_tac[first_cells] >>
   `!c. c < nr * env.gs ==> ?j. j < env.gs /\ tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) (RB + n2w (8 * c))`
     by (rpt strip_tac >> `0 < nr /\ c < env.gs * nr` by (Cases_on `nr` >> fs[]) >> drule_all reg_split >> strip_tac >>
         qexists_tac `c DIV nr` >> simp[] >> metis_tac[tcell_cells]) >>
   `!j x i. j < env.gs /\ tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x /\ i < env.wsize ==> x <> w + n2w (8 * i)`
     by (rpt gen_tac >> strip_tac >>
         `layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by res_tac >>
         pop_assum (strip_assume_tac o REWRITE_RULE [layout_def]) >>
         qpat_x_assum `!x. tcell _ _ _ _ _ x ==> _` (drule_then strip_assume_tac) >>
         pop_assum (qspec_then `S g i` mp_tac) >> simp[vloc_def, addr_def]) >>
   rpt conj_tac);
val _ = e (rpt strip_tac >> qpat_x_assum `!x. M3 x = _` (fn th => rewrite_tac[th]) >> rewrite_tac[fill_apply] >>
   rw[] >> qpat_x_assum `!j. j < env.gs ==> layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
   qpat_x_assum `glayout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >> metis_tac[]);
val _ = e (rpt strip_tac >> qpat_x_assum `!x. M3 x = _` (fn th => rewrite_tac[th]) >>
   rw[] >> qpat_x_assum `!j. j < env.gs ==> layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
   qpat_x_assum `glayout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >> metis_tac[]);
val _ = e (rpt strip_tac >>
   `tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) (rcell (trg RB nr j) r)` by metis_tac[tcell_cells] >>
   `layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by res_tac >>
   drule layout_apart >> strip_tac >>
   `rcell (trg RB nr j) r <> tfb FB d j /\ rcell (trg RB nr j) r <> tfb FB d j + 8w /\ rcell (trg RB nr j) r <> tsp SB j`
     by (qpat_x_assum `!r i j. r < nr /\ i < d /\ j < 5 ==> _` (fn th => mp_tac (Q.SPECL [`r`, `0`, `0`] th) >>
                                                                       mp_tac (Q.SPECL [`r`, `0`, `1`] th)) >>
         simp[fcell_def] >> rpt strip_tac >> fs[]) >>
   `nr * j + r < nr * env.gs /\ rcell (trg RB nr j) r = RB + n2w (8 * (nr * j + r))`
     by (mp_tac (Q.INST [`gs` |-> `env.gs`] reg_join) >> (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
         simp_tac (srw_ss()) [] >> strip_tac >> fs[]) >>
   qpat_x_assum `!j. j < env.gs ==> layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
   qpat_x_assum `glayout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
   qpat_x_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
   `(?c. c < nr * env.gs /\ rcell (trg RB nr j) r = RB + n2w (8 * c)) <=> T`
     by (simp_tac std_ss [] >> qexists_tac `nr * j + r` >> conj_tac >> first_assum ACCEPT_TAC) >>
   qpat_x_assum `rcell _ _ = RB + _` kall_tac >>
   qabbrev_tac `x0 = rcell (trg RB nr j) r` >>
   `((?c. c < env.gs /\ x0 = tsp SB c) <=> F) /\ ((?c. c < env.gs /\ x0 = tfb FB d c + 8w) <=> F) /\
    ((?c. c < env.gs /\ x0 = tfb FB d c) <=> F)`
     by (rpt conj_tac >> simp_tac std_ss [] >> rpt strip_tac >> Cases_on `c = j` >- (rw[] >> fs[]) >> metis_tac[]) >>
   qpat_x_assum `!x. M3 x = _` (fn th => rewrite_tac[th]) >> rewrite_tac[fill_apply, ZERO_LESS_EQ, ADD_CLAUSES] >> asm_rewrite_tac[]);
val _ = e (rpt strip_tac >>
   qpat_x_assum `!j. j < env.gs ==> layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
   qpat_x_assum `glayout _ _ _ _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
   `(?c. c < env.wsize /\ w + n2w (8 * i) = w + n2w (8 * c)) <=> T`
     by (simp_tac std_ss [] >> qexists_tac `i` >> asm_rewrite_tac[]) >>
   qabbrev_tac `y0 = w + n2w (8 * i)` >>
   `((?c. c < env.gs /\ y0 = tsp SB c) <=> F) /\ ((?c. c < env.gs /\ y0 = tfb FB d c + 8w) <=> F) /\
    ((?c. c < env.gs /\ y0 = tfb FB d c) <=> F) /\ ((?c. c < nr * env.gs /\ y0 = RB + n2w (8 * c)) <=> F)`
     by (rpt conj_tac >> simp_tac std_ss [] >> rpt strip_tac >> metis_tac[]) >>
   qpat_x_assum `!x. M3 x = _` (fn th => rewrite_tac[th]) >> rewrite_tac[fill_apply, ZERO_LESS_EQ, ADD_CLAUSES] >>
   asm_rewrite_tac[]);
val start_mem = save_thm ("start_mem", top_thm ());
val _ = drop ();

(* start: workgroup g's memory 0, and its threads at the body with registers 0. Replayed through the goalstack. *)
(* mem_at without what workgroup memory holds: start zeroes it before any thread reads it. *)
Definition gmem_at_def:
  gmem_at (M : word64 -> 64 word_lab) dm k env bt baddr w g (m : aloc -> word32) <=>
    k + 48w IN dm /\ M (k + 48w) = Word bt /\ k + 56w IN dm /\ M (k + 56w) = Word (n2w (LENGTH env.handles)) /\
      k + 64w IN dm /\ M (k + 64w) = Word w /\ k + 72w IN dm /\ M (k + 72w) = Word (n2w env.wsize) /\
      LENGTH env.handles < 2 ** 32 /\ env.wsize < 2 ** 32 /\
      (!b. b < LENGTH env.handles ==>
           bt + n2w (16 * b) IN dm /\ M (bt + n2w (16 * b)) = Word (baddr (EL b env.handles)) /\
           bt + n2w (16 * b + 8) IN dm /\ M (bt + n2w (16 * b + 8)) = Word (n2w (env.sizes (EL b env.handles))) /\
           env.sizes (EL b env.handles) < 2 ** 32) /\
      (!a. vloc env g a ==> addr baddr w a IN dm /\ addr baddr w a <> 0w /\
                            ((?h i. a = G h i) ==> M (addr baddr w a) = Word (w2w (m a))))
End

Theorem mem_gmem:
  mem_at M dm k env bt baddr w g m ==> gmem_at M dm k env bt baddr w g m
Proof
  simp[mem_at_def, gmem_at_def] >> metis_tac[]
QED

val _ = g `(!c. c < 25 ==> k + n2w (8 * c) IN (t : (64, 'ffi) panSem$state).memaddrs) /\
  t.memory k = Word RB /\ t.memory (k + 8w) = Word (n2w nr) /\ t.memory (k + 16w) = Word FB /\
  t.memory (k + 24w) = Word SB /\ t.memory (k + 32w) = Word (n2w d) /\ t.memory (k + 40w) = Word ba /\
  t.memory (k + 96w) = Word (n2w env.gs) /\ t.memory (k + 104w) = Word (n2w env.ngroups) /\
  t.memory (k + 144w) = Word (w2w (n2w env.gs : word32)) /\ t.memory (k + 152w) = Word (w2w (n2w env.ngroups : word32)) /\
  t.memory (k + 176w) = Word (n2w g) /\ 0 < env.gs /\ env.gs < dimword (:64) /\ env.gs * nr < dimword (:64) /\ 8 * nr < 2 ** 64 /\ 40 * d < 2 ** 64 /\
  (!c. c < env.gs * nr ==> RB + n2w (8 * c) IN t.memaddrs) /\ (!j. j < env.gs ==> tsp SB j IN t.memaddrs) /\
  (!j i c. j < env.gs /\ i < d /\ c < 5 ==> tfb FB d j + n2w (40 * i + 8 * c) IN t.memaddrs) /\
  stmt_at t.memory ro ba kern.body /\ sdepth kern.body <= d /\ stmt_ok nr kern.body /\
  gmem_at t.memory t.memaddrs k env bt baddr w g' m0 /\ bounds_at t.memory t.memaddrs k env bd /\
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\
  (!h i. m (G h i) = m0 (G h i)) /\ (!i. m (S g i) = 0w) /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ env.wsize + env.gs * nr + env.gs <= t.clock ==>
  ?M'. evaluate (start_body, t) =
         (SOME (Return (ValWord 0w)),
          t with <|locals := FEMPTY; clock := t.clock - (env.wsize + env.gs * nr + env.gs); memory := M'|>) /\
       grp_at M' t.memaddrs ro k env nr d RB FB SB g (init_thread kern) /\ mem_at M' t.memaddrs k env bt baddr w g m /\
       bounds_at M' t.memaddrs k env bd /\
       (!x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
            (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = t.memory x)`;
val _ = e (strip_tac >> qpat_assum `gmem_at _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [gmem_at_def]) >>
   `!i. i < env.wsize ==> w + n2w (8 * i) IN t.memaddrs`
     by (rpt strip_tac >> first_x_assum (qspec_then `S g' i` mp_tac) >> simp[vloc_def, addr_def]) >>
   map_every (fn c => qpat_assum `!c. c < 25 ==> _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c))
     [`0`, `1`, `2`, `3`, `4`, `5`, `12`] >>
   simp[start_body_def] >> fs ss2);
val fill_loop' = Q.GENL [`nv`, `bv`, `b`, `l1`, `l2`] fill_loop;
val _ = e (`layout rd k ro env bt bd baddr w g (trg RB nr 0) nr (tfb FB d 0) d (tsp SB 0)` by fs[glayout_def] >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
   `!c. c < env.wsize ==> ~(w + n2w (8 * c) IN rd)`
     by (rpt strip_tac >> qpat_x_assum `!a. vloc env g a ==> ~(addr baddr w a IN rd)` (qspec_then `S g c` mp_tac) >>
         simp[vloc_def, addr_def]) >>
   `!x. x IN rd ==> fill w 0 env.wsize t.memory x = t.memory x` by (rw[fill_apply] >> metis_tac[]) >>
   qmatch_goalsub_abbrev_tac `evaluate (While _ _, t1)` >>
   qspecl_then [`«wsz»`, `«w»`, `w`, `«(235:7 235:17)»`, `«(236:4 236:11)»`, `env.wsize`, `0`, `t1`] mp_tac fill_loop' >>
   impl_tac >- (simp[Abbr `t1`, FLOOKUP_UPDATE] >> fs[]) >>
   disch_then (fn th => REWRITE_TAC [th]) >> simp[Abbr `t1`] >> fs ss2);
val _ = e (`!c. c < 25 ==> fill w 0 env.wsize t.memory (k + n2w (8 * c)) = t.memory (k + n2w (8 * c))` by (rpt strip_tac >> first_x_assum irule >> fs[]) >>
   map_every (fn c => qpat_assum `!c. c < 25 ==> fill _ _ _ _ _ = _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c))
     [`0`, `1`, `2`, `3`, `4`, `5`, `12`] >> fs ss2);
val _ = e (`!j. j < env.gs ==> layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by fs[glayout_def] >>
   `!c. c < nr * env.gs ==> ~(RB + n2w (8 * c) IN rd)`
     by (rpt strip_tac >> `0 < nr` by (CCONTR_TAC >> fs[]) >>
         `c < env.gs * nr` by fs[] >> drule_all reg_split >> strip_tac >>
         `tcell (trg RB nr (c DIV nr)) nr (tfb FB d (c DIV nr)) d (tsp SB (c DIV nr)) (RB + n2w (8 * c))`
           by metis_tac[tcell_cells] >>
         `layout rd k ro env bt bd baddr w g (trg RB nr (c DIV nr)) nr (tfb FB d (c DIV nr)) d (tsp SB (c DIV nr))` by fs[] >>
         fs[layout_def] >> metis_tac[]) >>
   `!M x. x IN rd ==> fill RB 0 (nr * env.gs) M x = M x` by (rw[fill_apply] >> metis_tac[]) >>
   qmatch_goalsub_abbrev_tac `evaluate (While _ _, t2)` >>
   qspecl_then [`«n»`, `«rg»`, `RB`, `«(244:7 244:18)»`, `«(245:4 245:11)»`, `nr * env.gs`, `0`, `t2`] mp_tac fill_loop' >>
   impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE] >> fs[]) >>
   disch_then (fn th => REWRITE_TAC [th]) >> simp[Abbr `t2`] >> fs ss2);
val _ = e (`!c. c < 25 ==> fill RB 0 (nr * env.gs) (fill w 0 env.wsize t.memory) (k + n2w (8 * c)) = t.memory (k + n2w (8 * c))`
     by (rpt strip_tac >> `k + n2w (8 * c) IN rd` by fs[] >> fs[]) >>
   map_every (fn c => qpat_assum `!c. c < 25 ==> fill _ _ _ (fill _ _ _ _) _ = _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c))
     [`2`, `3`, `4`, `5`] >> fs ss2);
val _ = e (`0 < d` by (qspec_then `kern.body` mp_tac sdepth_pos >> decide_tac) >>
   `!j. j < env.gs ==> tfb FB d j IN t.memaddrs /\ tfb FB d j + 8w IN t.memaddrs`
     by (rpt strip_tac >|
         [qpat_assum `!j i c. j < env.gs /\ i < d /\ c < 5 ==> _` (qspecl_then [`j`, `0`, `0`] mp_tac),
          qpat_assum `!j i c. j < env.gs /\ i < d /\ c < 5 ==> _` (qspecl_then [`j`, `0`, `1`] mp_tac)] >>
         simp_tac (srw_ss()) [] >> disch_then match_mp_tac >> conj_tac >> first_assum ACCEPT_TAC));
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (While _ _, t3)` >>
   qspecl_then [`FB`, `d`, `SB`, `ba`, `env.gs`, `0`, `t3`] mp_tac (Q.GENL [`FB`, `d`, `SB`, `a`] frames_loop) >>
   impl_tac);
val _ = e (simp_tac (srw_ss()) [Abbr `t3`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
   >- (rpt strip_tac >> res_tac) >> decide_tac);
val _ = e (disch_then (fn th => REWRITE_TAC [th]) >> simp_tac (srw_ss()) [Abbr `t3`] >> simp_tac (srw_ss()) ss2 >>
   qexists_tac `finit (tfb FB d) (tsp SB) ba 0 env.gs (fill RB 0 (nr * env.gs) (fill w 0 env.wsize t.memory))` >>
   simp_tac (srw_ss()) [state_component_equality]);
val _ = e (mp_tac (Q.INST [`M` |-> `(t : (64, 'ffi) panSem$state).memory`, `M3` |-> `finit (tfb FB d) (tsp SB) ba 0 env.gs (fill RB 0 (nr * env.gs) (fill w 0 env.wsize (t : (64, 'ffi) panSem$state).memory))`] start_mem) >>
   impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> REFL_TAC) >> strip_tac >>
   qabbrev_tac `M3 = finit (tfb FB d) (tsp SB) ba 0 env.gs (fill RB 0 (nr * env.gs) (fill w 0 env.wsize t.memory))`);
val _ = e (`!x. x IN rd ==> M3 x = t.memory x`
     by (rpt strip_tac >> first_x_assum irule >> rpt strip_tac
         >- (`layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by res_tac >>
             qpat_x_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ (tsp SB j)` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
             qpat_x_assum `!x. tcell (trg RB nr j) _ _ _ _ x ==> _` (qspec_then `x` mp_tac) >> asm_rewrite_tac[])
         >> qpat_x_assum `!a. vloc env g a ==> ~(addr baddr w a IN rd)` (qspec_then `S g i` mp_tac) >>
            simp_tac (srw_ss()) [vloc_def, addr_def] >> conj_tac >- first_assum ACCEPT_TAC >>
            qpat_x_assum `x = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC));
val _ = e (sg `!x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
        (!a. vloc env g a ==> x <> addr baddr w a) ==> M3 x = t.memory x`);
val _ = e (rpt strip_tac >> qpat_x_assum `!x. (!j. _) /\ (!i. _) ==> M3 x = _` irule >> rpt strip_tac >- res_tac >>
   qpat_x_assum `!a. vloc env g a ==> x <> _` (qspec_then `S g i` mp_tac) >>
   simp_tac (srw_ss()) [vloc_def, addr_def] >> conj_tac >> first_assum ACCEPT_TAC);
val _ = e (rpt conj_tac);
val _ = e (decide_tac);
val _ = rotate 2;
val _ = e (`M3 (k + 80w) = t.memory (k + 80w) /\ M3 (k + 88w) = t.memory (k + 88w) /\
    (!b. b < LENGTH env.bounds ==> M3 (bd + n2w (8 * b)) = t.memory (bd + n2w (8 * b)))`
     by (rpt strip_tac >> qpat_x_assum `!x. x IN rd ==> M3 x = _` irule >>
         TRY (qpat_x_assum `!b. b < LENGTH env.bounds ==> bd + _ IN rd` irule >> first_assum ACCEPT_TAC) >>
         qpat_x_assum `!c. c < 25 ==> k + n2w (8 * c) IN rd` (fn th => mp_tac (Q.SPEC `10` th) >> mp_tac (Q.SPEC `11` th)) >>
         simp_tac (srw_ss()) []) >>
   qpat_x_assum `bounds_at _ _ _ _ _` mp_tac >> rewrite_tac[bounds_at_def] >> strip_tac >> asm_rewrite_tac[] >>
   rpt strip_tac >> res_tac >> asm_rewrite_tac[]);
val _ = e (first_assum ACCEPT_TAC);
val _ = rotate 1;
val _ = e (rewrite_tac[mem_at_def] >>
   `M3 (k + 48w) = t.memory (k + 48w) /\ M3 (k + 56w) = t.memory (k + 56w) /\ M3 (k + 64w) = t.memory (k + 64w) /\
    M3 (k + 72w) = t.memory (k + 72w)`
     by (rpt conj_tac >> qpat_x_assum `!x. x IN rd ==> M3 x = _` irule >>
         qpat_x_assum `!c. c < 25 ==> k + n2w (8 * c) IN rd` (fn th => map_every (fn c => mp_tac (Q.SPEC c th)) [`6`, `7`, `8`, `9`]) >>
         simp_tac (srw_ss()) []) >>
   `!b. b < LENGTH env.handles ==> M3 (bt + n2w (16 * b)) = t.memory (bt + n2w (16 * b)) /\
                                   M3 (bt + n2w (16 * b + 8)) = t.memory (bt + n2w (16 * b + 8))`
     by (rpt strip_tac >> qpat_x_assum `!x. x IN rd ==> M3 x = _` irule >> res_tac) >>
   asm_rewrite_tac[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
   TRY (qpat_x_assum `LENGTH env.handles < _` mp_tac >> simp_tac (srw_ss()) [] >> NO_TAC) >>
   TRY (qpat_x_assum `env.wsize < _` mp_tac >> simp_tac (srw_ss()) [] >> NO_TAC));
val _ = e ((rpt gen_tac >> strip_tac >>
       qpat_x_assum `!b. b < LENGTH env.handles ==> M3 _ = _ /\ _` (drule_then strip_assume_tac) >>
       qpat_x_assum `!b. b < LENGTH env.handles ==> bt + _ IN t.memaddrs /\ _` (drule_then strip_assume_tac) >>
       asm_rewrite_tac[] >> qpat_x_assum `env.sizes _ < _` mp_tac >> simp_tac (srw_ss()) []));
val _ = e (gen_tac >> rewrite_tac[vloc_def] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
   >- (qpat_x_assum `!a. vloc env g' a ==> _` (qspec_then `G h i` mp_tac) >> rewrite_tac[vloc_def] >>
       (impl_tac >- (disj1_tac >> qexistsl_tac [`h`, `i`] >> asm_rewrite_tac[])) >> strip_tac >>
       qpat_x_assum `(?h' i'. _) ==> _` (assume_tac o SIMP_RULE (srw_ss()) []) >> asm_rewrite_tac[] >>
       `M3 (addr baddr w (G h i)) = t.memory (addr baddr w (G h i))` suffices_by
         (disch_then SUBST1_TAC >> asm_rewrite_tac[]) >>
       `vloc env g (G h i)` by (rewrite_tac[vloc_def] >> disj1_tac >> qexistsl_tac [`h`, `i`] >> asm_rewrite_tac[]) >>
       qpat_x_assum `!x. (!j. _) /\ (!i. i < env.wsize ==> _) ==> M3 x = _` irule >> rpt strip_tac
       >- (`layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by res_tac >>
           qpat_x_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ (tsp SB j)` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
           qpat_x_assum `!x. tcell (trg RB nr j) _ _ _ _ x ==> _` drule >> strip_tac >>
           pop_assum (qspec_then `G h i` mp_tac) >> asm_rewrite_tac[]) >>
       `vloc env g (S g i')` by (simp_tac (srw_ss()) [vloc_def] >> first_assum ACCEPT_TAC) >>
       qpat_x_assum `!a b. vloc env g a /\ vloc env g b /\ _ ==> a = b` (qspecl_then [`G h i`, `S g i'`] mp_tac) >>
       asm_rewrite_tac[addr_def] >> simp_tac (srw_ss()) [] >> qpat_x_assum `_ = w + _` mp_tac >> rewrite_tac[addr_def]) >>
   qpat_x_assum `!a. vloc env g' a ==> _` (qspec_then `S g' i` mp_tac) >> simp_tac (srw_ss()) [vloc_def, addr_def] >>
   (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> asm_rewrite_tac[] >> res_tac >> asm_rewrite_tac[] >>
   qpat_x_assum `!i. m (S g i) = 0w` (fn th => rewrite_tac[th]) >> simp_tac (srw_ss()) []);
val _ = e (rewrite_tac[grp_at_def] >>
   `!c. c < 25 ==> M3 (k + n2w (8 * c)) = t.memory (k + n2w (8 * c))`
     by (rpt strip_tac >> qpat_x_assum `!x. x IN rd ==> M3 x = _` irule >> res_tac) >>
   map_every (fn c => qpat_assum `!c. c < 25 ==> M3 _ = _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c))
     [`0`, `1`, `2`, `3`, `4`, `12`, `13`, `18`, `19`, `22`] >>
   asm_rewrite_tac[]);
val _ = e (gen_tac >> strip_tac >>
   simp_tac (srw_ss()) [init_thread_def, tst_at_def, regs_at_def, cdepth_def, fdepth_def] >> rpt conj_tac);
val _ = e (first_assum ACCEPT_TAC);
val _ = e (gen_tac >> strip_tac >> `n2w (8 * r) + trg RB nr j = rcell (trg RB nr j) r` by (rewrite_tac[rcell_def] >> MATCH_ACCEPT_TAC WORD_ADD_COMM) >>
   pop_assum SUBST1_TAC >> conj_tac
   >- (mp_tac (Q.INST [`gs` |-> `env.gs`] reg_join) >> (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
       pop_assum SUBST1_TAC >> qpat_x_assum `!c. c < nr * env.gs ==> RB + _ IN _` irule >>
       `nr * env.gs = env.gs * nr` by MATCH_ACCEPT_TAC MULT_COMM >> pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC)
   >> qpat_x_assum `!j r. j < env.gs /\ r < nr ==> M3 _ = _` irule >> conj_tac >> first_assum ACCEPT_TAC);
val _ = e (qpat_x_assum `!j. j < env.gs ==> tsp SB j IN _` irule >> first_assum ACCEPT_TAC);
val _ = e (res_tac);
val _ = e (first_assum ACCEPT_TAC);
val _ = e (first_assum ACCEPT_TAC);
val _ = e (rpt strip_tac >> qpat_x_assum `!j i c. j < env.gs /\ i < d /\ c < 5 ==> _` (qspecl_then [`j`, `i`, `j'`] mp_tac) >>
   simp_tac (srw_ss()) [] >> `40 * i + 8 * j' = 8 * j' + 40 * i` by decide_tac >> pop_assum SUBST1_TAC >>
   disch_then match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC);
val _ = e (rewrite_tac[frame_at_def] >> conj_tac >- (qpat_x_assum `!j. j < env.gs ==> M3 (tfb _ _ _) = _ /\ _` drule >> strip_tac) >>
   qexists_tac `ba` >> conj_tac >- (qpat_x_assum `!j. j < env.gs ==> M3 (tfb _ _ _) = _ /\ _` drule >> strip_tac) >>
   `stmt_at M3 ro ba kern.body <=> stmt_at t.memory ro ba kern.body`
     by (irule stmt_at_same >> rpt strip_tac >> qpat_x_assum `!x. x IN rd ==> M3 x = _` irule >>
         qpat_x_assum `ro SUBSET rd` (fn th => irule (REWRITE_RULE [SUBSET_DEF] th)) >> first_assum ACCEPT_TAC) >>
   pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC);
val _ = e (rewrite_tac[frame_ok_def] >> first_assum ACCEPT_TAC);
val start_correct = save_thm ("start_correct", top_thm ());
val _ = drop ();
