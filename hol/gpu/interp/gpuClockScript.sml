(* The clock a dispatch takes, in closed form: grclk, the clock interp_dispatch asks for, is at most dclk, a function of the kernel and
   the dispatch's shape alone. Every step lowers its thread's rank (trank) and costs at most the kernel's statements' clock (kclk), and
   every sweep of a live workgroup lowers the workgroup's rank, so the steps, the turns and the sweeps are all paid for by the ranks
   the threads start with. *)
Theory gpuClock
Ancestors
  gpuMachine gpuSched gpuRep gpuStep gpuSeg gpuGrp gpuSwp gpuSim gpuDisp gpuLoad gpuLayout
Libs
  preamble

(* ---- The statements a thread can be running ---- *)

(* Every statement of s, s first. *)
Definition stmts_def:
  stmts (Seq s1 s2) = Seq s1 s2 :: stmts s1 ++ stmts s2 /\
  stmts (If e s1 s2) = If e s1 s2 :: stmts s1 ++ stmts s2 /\
  stmts (Loop r k s) = Loop r k s :: stmts s /\
  stmts s = [s]
End

Theorem stmts_self:
  MEM s (stmts s)
Proof
  Cases_on `s` >> simp[stmts_def]
QED

Theorem stmts_trans:
  !b s x. MEM s (stmts b) /\ MEM x (stmts s) ==> MEM x (stmts b)
Proof
  Induct >> rw[stmts_def] >> fs[stmts_def] >> metis_tac[]
QED

Theorem stmts_child:
  (MEM (Seq s1 s2) (stmts b) ==> MEM s1 (stmts b) /\ MEM s2 (stmts b)) /\
  (MEM (If e s1 s2) (stmts b) ==> MEM s1 (stmts b) /\ MEM s2 (stmts b)) /\
  (MEM (Loop r k s) (stmts b) ==> MEM s (stmts b))
Proof
  rpt strip_tac >> irule stmts_trans >> first_assum (irule_at Any) >> simp[stmts_def, stmts_self]
QED

Definition fstmt_def:
  fstmt (Run s) = s /\ fstmt (Iter r i n s) = s
End

(* Every frame of the thread runs a statement of the body b. *)
Definition tok_def:
  tok b th <=> EVERY (\f. MEM (fstmt f) (stmts b)) th.cont
End

Theorem kstep_tok:
  tok b th ==>
  (!y. kstep env th = ALocal y ==> tok b y) /\ (!a k v. kstep env th = ARead a k ==> tok b (k v)) /\
  (!a f y. kstep env th = AUpdate a f y ==> tok b y) /\ (!y. kstep env th = ABar y ==> tok b y)
Proof
  simp[kstep_def, tok_def] >> Cases_on `th.cont` >> simp[] >> Cases_on `h` >> simp[] >> strip_tac >> fs[fstmt_def]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> rw[] >> fs[fstmt_def, setreg_def] >> imp_res_tac stmts_child >> rw[]) >>
  rw[] >> fs[fstmt_def, setreg_def]
QED

Theorem after_tok:
  tok b th /\ after (kstep env th) m = SOME (th', m') ==> tok b th'
Proof
  strip_tac >> drule kstep_tok >> Cases_on `kstep env th` >> fs[after_def] >> rw[] >> metis_tac[]
QED

Theorem tseg_tok:
  !n th m. tok b th ==> tok b (FST (tseg env n th m))
Proof
  Induct >> rw[tseg_def] >> CASE_TAC >> simp[] >> PairCases_on `x` >> simp[] >> metis_tac[after_tok]
QED

Theorem tvisit_tok:
  tok b th ==> tok b (FST (tvisit env n th m))
Proof
  strip_tac >> drule kstep_tok >> simp[tvisit_def] >> Cases_on `kstep env th` >> simp[after_def] >> rw[] >>
  irule tseg_tok >> metis_tac[]
QED

Theorem tsweep_tok:
  !i j ls m. (!u. tok b (ls u)) ==> !u. tok b (FST (tsweep env n g j i ls m) u)
Proof
  Induct >> simp[tsweep_def] >> rpt gen_tac >> strip_tac >> first_x_assum irule >>
  rw[combinTheory.APPLY_UPDATE_THM] >> irule tvisit_tok >> simp[]
QED

Theorem tphases_tok:
  !p ls m. (!u. tok b (ls u)) ==> !u. tok b (FST (tphases env n g p ls m) u)
Proof
  Induct >> simp[tphases_def] >> rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  first_x_assum irule >> irule tsweep_tok >> simp[]
QED

(* ---- What one step costs ---- *)

(* The clock every statement of the kernel may take, added up: more than any one step of it takes. *)
Definition kclk_def:
  kclk b = SUM (MAP sclock (stmts b))
End

Theorem mem_le_sum:
  !l x. MEM x l ==> f x <= SUM (MAP f l)
Proof
  Induct >> rw[] >> res_tac >> decide_tac
QED

Theorem step_clock_le:
  tok b th ==> step_clock th <= kclk b + 8
Proof
  rw[step_clock_def, kclk_def, tok_def] >> Cases_on `th.cont` >> simp[] >> Cases_on `h` >> fs[fstmt_def] >>
  irule mem_le_sum >> simp[]
QED

(* ---- What a thread's turn costs, against its rank ---- *)

(* Linear arithmetic over products, without the simplifier cancelling factors the step needs. *)
val arith = RULE_ASSUM_TAC (REWRITE_RULE [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, MULT_CLAUSES]) >>
            rewrite_tac [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, MULT_CLAUSES] >> decide_tac;

(* Running a thread to its next barrier: each step paid for by the rank it lowers, the last by one more. *)
Theorem segclk_le:
  !n th m. tok b th /\ kclk b + 11 <= C ==>
           segclk env n th m + C * trank env (FST (tseg env n th m)) <= C * (trank env th + 1)
Proof
  Induct >> rw[segclk_def, tseg_def] >> drule step_clock_le >> strip_tac >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[] >>
  `trank env x0 < trank env th` by metis_tac[after_rank] >> `tok b x0` by metis_tac[after_tok] >>
  first_x_assum (qspecl_then [`x0`, `x1`] mp_tac) >> simp[] >> strip_tac >>
  `C * (trank env x0 + 1) <= C * trank env th` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  arith
QED

Theorem seg_lt:
  tok b x /\ kclk b + 11 <= C /\ trank env x < trank env th ==>
  segclk env n x m + C * trank env (FST (tseg env n x m)) <= C * trank env th
Proof
  strip_tac >> qspecl_then [`n`, `x`, `m`] mp_tac segclk_le >> (impl_tac >- fs[]) >> strip_tac >>
  `C * (trank env x + 1) <= C * trank env th` by (irule LESS_MONO_MULT2 >> decide_tac) >> arith
QED

Theorem vclk_le:
  tok b th /\ kclk b + 11 <= C /\ kclk b + 48 + C <= V ==>
  vclk env n th m + C * trank env (FST (tvisit env n th m)) <= C * trank env th + V
Proof
  strip_tac >> drule step_clock_le >> strip_tac >> drule kstep_tok >> strip_tac >>
  assume_tac (kstep_ranked |> REWRITE_RULE [ranked_def] |> Q.SPEC `th`) >>
  simp[tvisit_def, vclk_def] >> Cases_on `kstep env th` >> fs[after_def] >>
  TRY (qspecl_then [`a`, `m`] mp_tac (Q.GENL [`x`, `m`] seg_lt) >> (impl_tac >- metis_tac[]) >> arith) >>
  TRY (qspecl_then [`f (m a)`, `m`] mp_tac (Q.GENL [`x`, `m`] seg_lt) >> (impl_tac >- metis_tac[]) >> arith) >>
  TRY (qspecl_then [`a0`, `(a =+ f (m a)) m`] mp_tac (Q.GENL [`x`, `m`] seg_lt) >> (impl_tac >- metis_tac[]) >> arith) >>
  arith
QED

(* A thread that has not finished takes at least one step in its turn. *)
Theorem tvisit_lt:
  th.cont <> [] ==> trank env (FST (tvisit env n th m)) < trank env th
Proof
  strip_tac >> `kstep env th <> ADone` by simp[kstep_done] >>
  assume_tac (kstep_ranked |> REWRITE_RULE [ranked_def] |> Q.SPEC `th`) >>
  simp[tvisit_def] >> Cases_on `kstep env th` >> fs[after_def] >>
  TRY (qspecl_then [`n`, `a`, `m`] mp_tac tseg_rank >> simp[] >> decide_tac) >>
  TRY (qspecl_then [`n`, `f (m a)`, `m`] mp_tac tseg_rank >> simp[] >> first_x_assum (qspec_then `m a` mp_tac) >> decide_tac) >>
  qspecl_then [`n`, `a0`, `(a =+ f (m a)) m`] mp_tac tseg_rank >> simp[] >> decide_tac
QED

(* ---- A sweep ---- *)

(* The ranks of threads j, j + 1, ... of workgroup g, i of them. *)
Definition rsum_def:
  rsum env g ls j 0 = 0 /\
  rsum env g ls j (SUC i) = trank env (ls (g * env.gs + j)) + rsum env g ls (j + 1) i
End

Theorem rsum_upd:
  !i j ls. u < g * env.gs + j ==> rsum env g ((u =+ x) ls) j i = rsum env g ls j i
Proof
  Induct >> rw[rsum_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem rsum_le:
  !i j. (!u. trank env (ls u) <= R) ==> rsum env g ls j i <= i * R
Proof
  Induct >> rpt strip_tac >> rewrite_tac[rsum_def, MULT_CLAUSES] >- decide_tac >>
  `rsum env g ls (j + 1) i <= i * R` by metis_tac[] >> `trank env (ls (g * env.gs + j)) <= R` by metis_tac[] >> decide_tac
QED

Theorem tsweep_low:
  !i j ls m u. u < g * env.gs + j ==> FST (tsweep env n g j i ls m) u = ls u
Proof
  Induct >> rw[tsweep_def] >> simp[combinTheory.APPLY_UPDATE_THM]
QED

Theorem swclk_le:
  !i j ls m. (!u. tok b (ls u)) /\ kclk b + 11 <= C /\ kclk b + 48 + C <= V ==>
             swclk env n g j i ls m + C * rsum env g (FST (tsweep env n g j i ls m)) j i <= C * rsum env g ls j i + i * (V + 2)
Proof
  Induct >- simp[swclk_def, tsweep_def, rsum_def] >> rpt gen_tac >> strip_tac >>
  rewrite_tac[swclk_def, tsweep_def, rsum_def] >>
  qabbrev_tac `th = ls (g * env.gs + j)` >>
  qabbrev_tac `ls' = (g * env.gs + j =+ FST (tvisit env n th m)) ls` >>
  first_x_assum (qspecl_then [`j + 1`, `ls'`, `SND (tvisit env n th m)`] mp_tac) >>
  impl_tac >- (rw[Abbr `ls'`, combinTheory.APPLY_UPDATE_THM] >> irule tvisit_tok >> simp[Abbr `th`]) >> strip_tac >>
  `rsum env g ls' (j + 1) i = rsum env g ls (j + 1) i` by (simp[Abbr `ls'`] >> irule rsum_upd >> decide_tac) >>
  `FST (tsweep env n g (j + 1) i ls' (SND (tvisit env n th m))) (g * env.gs + j) = FST (tvisit env n th m)`
    by (simp[tsweep_low] >> simp[Abbr `ls'`]) >>
  `tok b th` by simp[Abbr `th`] >>
  qspecl_then [`th`, `m`, `n`] mp_tac (Q.GENL [`th`, `m`, `n`] vclk_le) >> (impl_tac >- fs[]) >> strip_tac >>
  qpat_x_assum `rsum _ _ ls' _ _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  qpat_x_assum `FST (tsweep _ _ _ _ _ _ _) _ = _` (fn th => rewrite_tac [th]) >> arith
QED

Theorem rsum_tsweep:
  !i j ls m. rsum env g (FST (tsweep env n g j i ls m)) j i <= rsum env g ls j i /\
             ((?x. x < i /\ (ls (g * env.gs + j + x)).cont <> []) ==>
              rsum env g (FST (tsweep env n g j i ls m)) j i < rsum env g ls j i)
Proof
  Induct >- simp[tsweep_def, rsum_def] >> rpt gen_tac >> rewrite_tac[tsweep_def, rsum_def] >>
  qabbrev_tac `th = ls (g * env.gs + j)` >>
  qabbrev_tac `ls' = (g * env.gs + j =+ FST (tvisit env n th m)) ls` >>
  first_x_assum (qspecl_then [`j + 1`, `ls'`, `SND (tvisit env n th m)`] strip_assume_tac) >>
  `rsum env g ls' (j + 1) i = rsum env g ls (j + 1) i` by (simp[Abbr `ls'`] >> irule rsum_upd >> decide_tac) >>
  `FST (tsweep env n g (j + 1) i ls' (SND (tvisit env n th m))) (g * env.gs + j) = FST (tvisit env n th m)`
    by (simp[tsweep_low] >> simp[Abbr `ls'`]) >>
  `trank env (FST (tvisit env n th m)) <= trank env th` by simp[tvisit_inv] >>
  qpat_x_assum `FST (tsweep _ _ _ _ _ _ _) _ = _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `rsum _ _ ls' _ _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  conj_tac >- decide_tac >>
  strip_tac >> Cases_on `x`
  >- (`trank env (FST (tvisit env n th m)) < trank env th` by (irule tvisit_lt >> fs[Abbr `th`]) >> decide_tac) >>
  `(ls' (g * env.gs + (j + 1) + n')).cont <> []` by (simp[Abbr `ls'`, combinTheory.APPLY_UPDATE_THM] >> fs[ADD1]) >>
  `n' < i` by decide_tac >>
  `rsum env g (FST (tsweep env n g (j + 1) i ls' (SND (tvisit env n th m)))) (j + 1) i < rsum env g ls (j + 1) i`
    by metis_tac[] >> decide_tac
QED

(* ---- The sweeps of a workgroup, and the workgroups ---- *)

(* Each sweep while the workgroup is live lowers its rank, so the rank pays for the sweeps too. *)
Theorem phclk_le:
  !p ls m. (!u. tok b (ls u)) /\ kclk b + 11 <= C /\ kclk b + 48 + C <= V /\ env.gs * (V + 2) + env.gs + 3 <= X ==>
           phclk env n g p ls m + (C + X) * rsum env g (FST (tphases env n g p ls m)) 0 env.gs <=
           (C + X) * rsum env g ls 0 env.gs
Proof
  Induct >> rw[phclk_def, tphases_def] >>
  qspecl_then [`env.gs`, `0`, `ls`, `m`] mp_tac swclk_le >> (impl_tac >- fs[]) >> strip_tac >>
  qspecl_then [`env.gs`, `0`, `ls`, `m`] mp_tac rsum_tsweep >> strip_tac >>
  `rsum env g (FST (tsweep env n g 0 env.gs ls m)) 0 env.gs < rsum env g ls 0 env.gs`
    by (first_x_assum irule >> fs[glive_def] >> metis_tac[]) >>
  qabbrev_tac `ls1 = FST (tsweep env n g 0 env.gs ls m)` >>
  first_x_assum (qspecl_then [`ls1`, `SND (tsweep env n g 0 env.gs ls m)`] mp_tac) >>
  impl_tac >- (simp[Abbr `ls1`] >> irule tsweep_tok >> simp[]) >> strip_tac >>
  qabbrev_tac `r0 = rsum env g ls 0 env.gs` >> qabbrev_tac `r1 = rsum env g ls1 0 env.gs` >>
  `?D. r0 = r1 + D /\ 1 <= D` by (qexists_tac `r0 - r1` >> decide_tac) >>
  `X * 1 <= X * D` by (irule LESS_MONO_MULT2 >> simp[]) >>
  qpat_x_assum `r0 = _` SUBST_ALL_TAC >> arith
QED

Theorem grclk_le:
  !r g ls m. (!u. tok b (ls u) /\ trank env (ls u) <= R /\ (ls u).tid = u) /\
             kclk b + 11 <= C /\ kclk b + 48 + C <= V /\ env.gs * (V + 2) + env.gs + 3 <= X ==>
             grclk env n fk nr g r ls m <= r * (env.wsize + env.gs * nr + 2 * env.gs + 4 + (C + X) * (env.gs * R))
Proof
  Induct >> rw[grclk_def] >>
  qabbrev_tac `ls1 = FST (tphases env n g fk ls m)` >>
  first_x_assum (qspecl_then [`g + 1`, `ls1`, `SND (tphases env n g fk ls m)`] mp_tac) >>
  impl_tac >- (simp[Abbr `ls1`] >> gen_tac >> conj_tac >- (irule tphases_tok >> simp[]) >>
               qspecl_then [`fk`, `ls`, `m`] mp_tac (Q.INST [`k` |-> `R`] tphases_inv) >> simp[]) >> strip_tac >>
  qspecl_then [`fk`, `ls`, `m`] mp_tac phclk_le >> simp[] >> strip_tac >>
  `rsum env g ls 0 env.gs <= env.gs * R` by (irule rsum_le >> simp[]) >>
  `(C + X) * rsum env g ls 0 env.gs <= (C + X) * (env.gs * R)` by (irule LESS_MONO_MULT2 >> simp[]) >>
  arith
QED

(* ---- The clock in closed form ---- *)

(* The clock a dispatch of a kernel with body b and nr registers takes at most: per workgroup, its start and, for every step its
   threads' ranks allow, a step, a turn and a sweep. *)
Definition dclk_def:
  dclk env b nr =
    env.ngroups * (env.wsize + env.gs * nr + 2 * env.gs + 4 +
                   (kclk b + 11 + (env.gs * (2 * kclk b + 61) + env.gs + 3)) * (env.gs * srank env b))
End

Theorem grclk_dclk:
  grclk env n fk nr 0 env.ngroups (init_thread kern) m0 <= dclk env kern.body nr
Proof
  simp[dclk_def] >>
  qspecl_then [`env.ngroups`, `0`, `init_thread kern`, `m0`] mp_tac
    (Q.INST [`b` |-> `kern.body`, `R` |-> `srank env kern.body`, `C` |-> `kclk kern.body + 11`,
             `V` |-> `2 * kclk kern.body + 59`, `X` |-> `env.gs * (2 * kclk kern.body + 61) + env.gs + 3`] grclk_le) >>
  impl_tac >- simp[init_thread_def, tok_def, fstmt_def, stmts_self, trank_def, frank_def] >>
  simp[]
QED

(* ---- The interpreter with the clock in closed form ---- *)

(* interp_dispatch, given dclk of clock. *)
Theorem interp_dispatch_dclk:
  env = denv kern bufs handles bounds ngroups gs /\ 0 < ngroups /\ ngroups < dimword (:64) /\ 0 < gs /\ gs < dimword (:64) /\
   t.locals = FEMPTY |+ («k», ValWord k) /\ (!c. c < 25 ==> k + n2w (8 * c) IN (t : (64, 'ffi) panSem$state).memaddrs) /\
   t.memory k = Word RB /\ t.memory (k + 8w) = Word (n2w nr) /\ t.memory (k + 16w) = Word FB /\ t.memory (k + 24w) = Word SB /\
   t.memory (k + 32w) = Word (n2w d) /\ t.memory (k + 40w) = Word ba /\ t.memory (k + 96w) = Word (n2w gs) /\
   t.memory (k + 104w) = Word (n2w ngroups) /\
   taddrs t.memaddrs env RB nr FB d SB /\ stmt_at t.memory ro ba kern.body /\ sdepth kern.body <= d /\ stmt_ok nr kern.body /\
   gmem_at t.memory t.memaddrs k env bt baddr w 0 mi /\ (!h i. mi (G h i) = buf_mem bufs (G h i)) /\
   bounds_at t.memory t.memaddrs k env bd /\ dlayout rd k ro env bt bd baddr w RB nr FB d SB /\ ro SUBSET t.memaddrs /\
   gpu_in t.code /\ ops_in t.code /\
   dclk env kern.body nr <= t.clock ==>
   ?ck M'. evaluate (dispatch_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
           (!b i. b < LENGTH handles /\ i < buf_size bufs (EL b handles) ==>
                  M' (baddr (EL b handles) + n2w (8 * i)) =
                  Word (w2w (EL i (EL (EL b handles) (dispatch kern bufs handles bounds ngroups gs))))) /\
           !x. (!j. j < gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
               (!g a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x /\ ~wcell k x ==> M' x = t.memory x
Proof
  strip_tac >> mp_tac interp_dispatch >> impl_tac >> TRY (simp[] >> NO_TAC) >>
  `env.ngroups = ngroups` by simp[denv_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> irule LESS_EQ_TRANS >> first_assum (irule_at Any) >>
  qpat_x_assum `env.ngroups = _` (SUBST1_TAC o SYM) >> simp[grclk_dclk]
QED

(* loaded_dispatch, given dclk of clock. *)
Theorem loaded_dispatch_dclk:
  dkernel WS = SOME kern /\ scells kern.body + 8 <= cap /\ load_at t.memory L kern /\
   prep_at t.memory k ar (snr kern.body) (sdepth kern.body) (ix L 8) kern.shared gs ngroups /\
   0 < gs /\ gs < 2 ** 24 /\ 0 < ngroups /\ ngroups < 2 ** 64 /\ snr kern.body < 2 ** 24 /\ sdepth kern.body < 2 ** 24 /\
   gs * snr kern.body + gs * sdepth kern.body * 5 + gs + kern.shared <= asz /\
   env = denv kern bufs handles bounds ngroups gs /\
   dgeom t.memaddrs k L cap ar asz bt bd baddr env /\ (!c. c < 25 ==> ix k c IN t.memaddrs) /\ (!i. i < cap ==> ix L i IN t.memaddrs) /\
   t.locals = FEMPTY |+ («k», ValWord k) /\
   gmem_at t.memory t.memaddrs k env bt baddr (ix ar (gs * snr kern.body + gs * sdepth kern.body * 5 + gs)) 0 mi /\
   (!h i. mi (G h i) = buf_mem bufs (G h i)) /\ bounds_at t.memory t.memaddrs k env bd /\
   gpu_in t.code /\ ops_in t.code /\
   dclk env kern.body (snr kern.body) <= (t : (64, 'ffi) panSem$state).clock ==>
   ?ck M'. evaluate (dispatch_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
           (!b i. b < LENGTH handles /\ i < buf_size bufs (EL b handles) ==>
                  M' (baddr (EL b handles) + n2w (8 * i)) =
                  Word (w2w (EL i (EL (EL b handles) (dispatch kern bufs handles bounds ngroups gs))))) /\
           !x. ~ac ar asz x /\ ~kc k x /\ ~wc baddr env x ==> M' x = t.memory x
Proof
  strip_tac >> mp_tac loaded_dispatch >> impl_tac >> TRY (simp[] >> NO_TAC) >>
  `env.ngroups = ngroups` by simp[denv_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> irule LESS_EQ_TRANS >> first_assum (irule_at Any) >>
  qpat_x_assum `env.ngroups = _` (SUBST1_TAC o SYM) >> simp[grclk_dclk]
QED
