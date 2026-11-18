(* loc and step, the interpreter's address calculation and thread step, proved against resolve and kstep. *)
Theory gpuStep
Ancestors
  panSem panLang gpuProg gpuMachine gpuRep gpuEv gpuThr
Libs
  preamble wordsLib gpuTacsLib dep_rewrite

Theorem shl4[local]:
  (n2w p << 4) = (n2w (16 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem lt32[local]:
  w2n (x : word32) < 2 ** 32
Proof
  ASSUME_TAC (INST_TYPE [alpha |-> ``:32``] w2n_lt) >> fs[]
QED

Theorem lo_n2w[local]:
  a < 2 ** 64 /\ b < 2 ** 64 ==> ((n2w a : word64) <+ n2w b <=> a < b)
Proof
  rw[WORD_LO]
QED

Theorem w2w_lo[local]:
  sz < 2 ** 64 ==> ((w2w (iv : word32) : word64) <+ n2w sz <=> w2n iv < sz)
Proof
  simp[WORD_LO, w2n_w2w]
QED

Theorem sub1[local]:
  n2w (n + 1) + -1w = (n2w n : word64)
Proof
  REWRITE_TAC[GSYM word_add_n2w, GSYM WORD_ADD_ASSOC, WORD_ADD_RINV, WORD_ADD_0]
QED

Theorem w2w_shl3[local]:
  (w2w (iv : word32) << 3) = (n2w (8 * w2n iv) : word64)
Proof
  rw[w2w_def, shl3]
QED

val loc_ss = [panSemTheory.eval_def, mem_load_def, shl4, sub1, w2w_shl3, lo_n2w, w2w_lo, addr_def, add_assoc] @ run_ss;

(* loc gives the cell of the word an access names, or 0 if it names none. *)
Theorem loc_correct:
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ th.tid DIV env.gs = g /\ sp_ok sp /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («sp», ValWord (spc sp)) |+ («i», ValWord (w2w (iv : word32))) ==>
  evaluate (loc_body, t) =
    (SOME (Return (ValWord (case resolve env th sp (w2n iv) of NONE => 0w | SOME a => addr baddr w a))),
     t with locals := FEMPTY)
Proof
  Cases_on `sp` >> fs[mem_at_def, spc_def, sp_ok_def, resolve_def] >> strip_tac >> simp[loc_body_def]
  >- (Cases_on `n < LENGTH env.handles` >> TRY (Cases_on `w2n iv < env.sizes (EL n env.handles)`) >>
      `n + 1 <> 0 /\ n < 2 ** 64 /\ LENGTH env.handles < 2 ** 64` by fs[] >> fs loc_ss >> res_tac >> fs loc_ss) >>
  Cases_on `w2n iv < env.wsize` >> `env.wsize < 2 ** 64` by fs[] >> fs loc_ss
QED

Theorem lookup_loc:
  gpu_in c ==> FLOOKUP c «loc» = SOME ([(«k», One); («sp», One); («i», One)], loc_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

(* A call of loc: one clock tick, and the cell of the word the access names, or 0. *)
Theorem call_loc:
  gpu_in t.code /\ mem_at t.memory t.memaddrs k env bt baddr w g m /\ th.tid DIV env.gs = g /\ sp_ok sp /\ t.clock <> 0 /\
  eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord (spc sp)) /\ eval t e3 = SOME (ValWord (w2w (iv : word32))) ==>
  evaluate (DecCall rt One «loc» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (case resolve env th sp (w2n iv) of NONE => 0w | SOME a => addr baddr w a))
                       (t with clock := t.clock - 1)))
Proof
  strip_tac >> drule lookup_loc >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («sp», ValWord (spc sp)) |+ («i», ValWord (w2w iv))`]
    mp_tac (Q.GEN `t` loc_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `t with <|locals := t.locals; clock := t.clock - 1|> = t with clock := t.clock - 1` by simp[state_component_equality] >>
  simp[]
QED

(* ---- step ---- *)

(* How much clock a step may use: the expressions of the statement it runs, and its calls. *)
Definition sclock_def:
  sclock (Set r e) = ecost e /\ sclock (Load r sp e) = ecost e /\ sclock (Store sp e1 e2) = ecost e1 + ecost e2 /\
  sclock (Atomic op sp e1 e2) = ecost e1 + ecost e2 + op_clock /\ sclock (If e s1 s2) = ecost e /\ sclock _ = 0
End

Definition step_clock_def:
  step_clock th = (case th.cont of Run s :: _ => sclock s | _ => 0) + 8
End

(* What step returns: 0 finished, 1 at a barrier, 2 stepped. *)
Definition scode_def:
  scode ADone = (0w : word64) /\ scode (ABar x) = 1w /\ scode _ = 2w
End

(* The thread and memory after a step that is taken. *)
Definition after_def:
  after (ALocal th') (m : aloc -> word32) = SOME (th', m) /\ after (ARead a f) m = SOME (f (m a), m) /\
  after (AUpdate a f th') m = SOME (th', (a =+ f (m a)) m) /\ after _ m = NONE
End

Theorem top_frame:
  thr_at M dm ro k nr d env rg fb spa th /\ th.cont = fr :: c ==>
  frame_at M ro (fb + n2w (40 * LENGTH c)) fr /\ M spa = Word (n2w (LENGTH c + 1)) /\ LENGTH c + 1 <= d /\ frame_ok nr fr
Proof
  rw[thr_at_def] >> fs[] >>
  `LENGTH (fr :: c) <= cdepth (fr :: c)` by rw[length_cdepth] >> fs[ADD1] >>
  first_x_assum (qspec_then `LENGTH c` mp_tac) >> simp[EL_APPEND2]
QED

Theorem top_addr:
  (n2w (l + 1) + -1w) * 40w = (n2w (40 * l) : word64)
Proof
  rewrite_tac[sub1, word_mul_n2w] >> simp[]
QED

(* One step of the thread being run, against kstep: it returns what kstep does, and leaves memory representing the thread and the
   memory kstep gives, having changed nothing but the thread's cells and the words it can name.

   The proof was developed in the proof manager and is replayed here as it was written: one tactic per subgoal, the subgoals in the
   order the case splits leave them. The cases are kstep's: no frame, a loop frame running or done, and a statement frame for each
   kind of statement, those that read or write memory split again on whether the word they name exists. *)
open proofManagerLib;
val _ = g `thr_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k nr d env rg fb spa th /\ mem_at t.memory t.memaddrs k env bt baddr w g m /\
  bounds_at t.memory t.memaddrs k env bd /\ layout rd k ro env bt bd baddr w g rg nr fb d spa /\ th.tid DIV env.gs = g /\
  ro SUBSET t.memaddrs /\ gpu_in t.code /\ ops_ok t.code (:'ffi) /\ t.locals = FEMPTY |+ («k», ValWord k) /\
  step_clock th <= t.clock ==>
  ?ck M'. evaluate (step_body, t) =
            (SOME (Return (ValWord (scode (kstep env th)))), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
          t.clock - step_clock th <= ck /\ ck <= t.clock /\
          (!x. ~tcell rg nr fb d spa x /\ (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = t.memory x) /\
          (case after (kstep env th) m of
             NONE => M' = t.memory
           | SOME (th', m') => thr_at M' t.memaddrs ro k nr d env rg fb spa th' /\ mem_at M' t.memaddrs k env bt baddr w g m')`;
val top2 = prove(``40w * (n2w (SUC l) + -1w) = (n2w (40 * l) : word64)``, rewrite_tac[ADD1, sub1, word_mul_n2w] >> simp[]);
val iter_room = prove(``cdepth (Iter r i n s :: c) <= d ==> LENGTH c + 2 <= d``,
  rw[cdepth_def, fdepth_def, MAX_DEF] >> `1 <= sdepth s` by rw[sdepth_pos] >> rw[] >> fs[]);
val fc11 = Q.GENL [`d`, `i`, `i'`, `j`, `j'`, `fb`] fcell_11;
(* fne a b c e: cell (a, b) of the frames is not cell (c, e), by fcell_11. *)
fun fne a b c e = mp_tac (Q.SPECL [`d`, a, c, b, e, `fb`] fc11) >> impl_tac >- (rpt conj_tac >> TRY decide_tac >> fs[]) >> strip_tac;
(* After a step that only pops: the kstep fact, then the post-state through thr_pop. *)
fun pop_post kfact =
  qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM|>` >> qexistsl_tac [`t.clock`, `MM`] >>
  kfact >> simp[scode_def, after_def, step_clock_def] >>
  `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x` by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[tcell_cells]) >>
  rpt conj_tac >- simp[state_component_equality] >- metis_tac[] >| [ALL_TAC, irule mem_at_tcells >> metis_tac[]] >>
  `th with cont := t' = th with <|cont := t'; regs := th.regs|>` by simp[gpuMachineTheory.thread_component_equality] >>
  pop_assum SUBST1_TAC >> irule thr_pop >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
  `tcell rg nr fb d spa spa` by rw[tcell_cells] >> qunabbrev_tac `MM` >> rpt conj_tac
  >- fs[combinTheory.APPLY_UPDATE_THM, regs_at_def, GSYM rcell_def]
  >- fs[]
  >- simp[combinTheory.APPLY_UPDATE_THM, sub1, ADD1] >>
  qexistsl_tac [`t.memory`, `rd`] >> fs[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[];
(* After a step that writes register n with v and pops: the kstep fact, then the post-state through thr_pop. *)
fun popreg_post kfact v =
  qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM; clock := CK|>` >> qexistsl_tac [`CK`, `MM`] >>
  kfact >> simp[scode_def, after_def, step_clock_def, sclock_def] >>
  `rg + n2w (8 * n) = rcell rg n` by simp[rcell_def] >> fs[] >>
  `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x`
    by (`tcell rg nr fb d spa spa /\ tcell rg nr fb d spa (rcell rg n)` by rw[tcell_cells] >>
        rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  rpt conj_tac >> TRY (simp[state_component_equality] >> NO_TAC) >> TRY (fs[Abbr `CK`] >> NO_TAC) >>
  TRY (metis_tac[] >> NO_TAC) >| [ALL_TAC, irule mem_at_tcells >> metis_tac[]] >>
  `setreg n ^(Term v) (th with cont := t') = th with <|cont := t'; regs := (n =+ ^(Term v)) th.regs|>`
    by simp[setreg_def, gpuMachineTheory.thread_component_equality] >>
  pop_assum SUBST1_TAC >> irule thr_pop >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
  `tcell rg nr fb d spa spa /\ tcell rg nr fb d spa (rcell rg n)` by rw[tcell_cells] >>
  qunabbrev_tac `MM` >> rpt conj_tac
  >- (rw[combinTheory.APPLY_UPDATE_THM] >> fs[regs_at_def, GSYM rcell_def] >>
      mp_tac (INST [``r:num`` |-> ``n:num``, ``r':num`` |-> ``r:num``] rcell_11) >> fs[])
  >- fs[]
  >- simp[combinTheory.APPLY_UPDATE_THM, sub1, ADD1] >>
  qexistsl_tac [`t.memory`, `rd`] >> fs[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[];
val resolve_vloc = prove(``resolve env th sp i = SOME a ==> vloc env (th.tid DIV env.gs) a``,
  Cases_on `sp` >> rw[resolve_def, vloc_def] >> metis_tac[EL_MEM]);
val ss_full = ref [] : thm list ref;
val mem_at_store = prove(``mem_at M dm k env bt baddr w g m /\ layout rd k ro env bt bd baddr w g rg nr fb d spa /\ vloc env g a /\
   (!x. x <> addr baddr w a /\ ~tcell rg nr fb d spa x ==> M' x = M x) /\ M' (addr baddr w a) = Word (w2w v) ==>
   mem_at M' dm k env bt baddr w g ((a =+ v) m)``,
  strip_tac >> qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
  `!x. x IN rd ==> M' x = M x` by metis_tac[] >>
  `M' (k + 48w) = M (k + 48w) /\ M' (k + 56w) = M (k + 56w) /\ M' (k + 64w) = M (k + 64w) /\ M' (k + 72w) = M (k + 72w)`
    by (rpt conj_tac >| map (fn c => qpat_assum `!x. x IN rd ==> _` irule >>
                                    qpat_assum `!c. c < 25 ==> _` (qspec_then c mp_tac) >> simp_tac (srw_ss()) [])
                           [`6`, `7`, `8`, `9`]) >>
  fs[mem_at_def] >> rw[combinTheory.APPLY_UPDATE_THM] >> TRY (metis_tac[]) >>
  `addr baddr w a' <> addr baddr w a` by metis_tac[] >> metis_tac[]);
(* After a step that pops, the clock having been used. *)
fun popck_post kfact =
  qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM; clock := CK|>` >> qexistsl_tac [`CK`, `MM`] >>
  kfact >> simp[scode_def, after_def, step_clock_def, sclock_def] >>
  `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x` by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[tcell_cells]) >>
  rpt conj_tac >> TRY (simp[state_component_equality] >> NO_TAC) >> TRY (fs[Abbr `CK`] >> NO_TAC) >>
  TRY (metis_tac[] >> NO_TAC) >| [ALL_TAC, irule mem_at_tcells >> metis_tac[]] >>
  `th with cont := t' = th with <|cont := t'; regs := th.regs|>` by simp[gpuMachineTheory.thread_component_equality] >>
  pop_assum SUBST1_TAC >> irule thr_pop >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
  `tcell rg nr fb d spa spa` by rw[tcell_cells] >> qunabbrev_tac `MM` >> rpt conj_tac
  >- fs[combinTheory.APPLY_UPDATE_THM, regs_at_def, GSYM rcell_def]
  >- fs[]
  >- simp[combinTheory.APPLY_UPDATE_THM, sub1, ADD1] >>
  qexistsl_tac [`t.memory`, `rd`] >> fs[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[];
(* After a step that stores v to the word aa and pops. *)
fun store_post kfact =
  qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM; clock := CK|>` >> qexistsl_tac [`CK`, `MM`] >>
  kfact >> simp[scode_def, after_def, step_clock_def, sclock_def] >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
  `tcell rg nr fb d spa spa` by rw[tcell_cells] >> `spa <> addr baddr w aa` by metis_tac[] >>
  `!x. x <> addr baddr w aa /\ ~tcell rg nr fb d spa x ==> MM x = t.memory x`
    by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  rpt conj_tac >> TRY (simp[state_component_equality] >> NO_TAC) >> TRY (fs[Abbr `CK`] >> NO_TAC) >|
  [`!r. r < nr ==> addr baddr w aa <> rcell rg r` by metis_tac[tcell_cells] >>
   `!i j. i < d /\ j < 5 ==> addr baddr w aa <> fcell fb i j` by metis_tac[tcell_cells] >>
   `th with cont := t' = th with <|cont := t'; regs := th.regs|>` by simp[gpuMachineTheory.thread_component_equality] >>
   pop_assum SUBST1_TAC >> irule thr_pop >> qunabbrev_tac `MM` >> rpt conj_tac
   >- fs[combinTheory.APPLY_UPDATE_THM, regs_at_def, GSYM rcell_def]
   >- fs[]
   >- simp[combinTheory.APPLY_UPDATE_THM, sub1, ADD1] >>
   qexistsl_tac [`t.memory`, `rd`] >> fs[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[],
   irule mem_at_store >> rpt conj_tac >- (qunabbrev_tac `MM` >> simp[combinTheory.APPLY_UPDATE_THM]) >- fs[] >>
   qexistsl_tac [`t.memory`, `bd`, `d`, `fb`, `nr`, `rd`, `rg`, `ro`, `spa`] >> fs[]];
val seq_room = prove(``cdepth (Run (Seq s1 s2) :: c) <= d ==> LENGTH c + 2 <= d``,
  rw[cdepth_def, fdepth_def, sdepth_def, MAX_DEF] >> `1 <= sdepth s1` by rw[sdepth_pos] >> rw[] >> fs[]);
val w2w_0 = prove(``!x : word32. (w2w x : word64) = 0w <=> x = 0w``, Cases >> simp[w2w_def] >> fs[]);
(* After a step that only replaces the top frame's statement by sn, whose node is at na. *)
fun repl_post kfact sn na =
  qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM; clock := CK|>` >> qexistsl_tac [`CK`, `MM`] >>
  kfact >> simp[scode_def, after_def, step_clock_def, sclock_def] >>
  `fb + n2w (40 * L + 8) = fcell fb L 1` by simp[fcell_def] >> fs[] >>
  `tcell rg nr fb d spa (fcell fb L 1)` by rw[tcell_cells] >>
  `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x` by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  rpt conj_tac >> TRY (simp[state_component_equality] >> NO_TAC) >> TRY (fs[Abbr `CK`] >> NO_TAC) >>
  TRY (metis_tac[] >> NO_TAC) >| [ALL_TAC, irule mem_at_tcells >> metis_tac[]] >>
  irule thr_at_new >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
  `L < d /\ 8 * nr < 2 ** 64 /\ 40 * d < 2 ** 64` by fs[regs_at_def] >>
  `!x. x IN ro ==> MM x = t.memory x`
    by (rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >> strip_tac >>
        qpat_x_assum `ro SUBSET rd` mp_tac >> rw[SUBSET_DEF] >> metis_tac[]) >>
  `stmt_at MM ro ^(Term na) ^(Term sn)` by metis_tac[stmt_at_same] >>
  rpt conj_tac
  >- (rpt strip_tac >> qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, GSYM rcell_def, regs_at_def])
  >- (rpt strip_tac >> fs[] >> qunabbrev_tac `L` >> `i < LENGTH t' \/ i = LENGTH t'` by decide_tac
      >- (`frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
            by (qpat_x_assum `!i. i < LENGTH th.cont ==> _` (qspec_then `i` mp_tac) >> simp[EL_APPEND1]) >>
          simp[EL_APPEND1] >>
          `frame_at MM ro (fb + n2w (40 * i)) (EL i (REVERSE t')) <=> frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
            suffices_by simp[] >>
          irule frame_at_same >> simp[] >> rpt strip_tac >>
          `fb + n2w (40 * i + 8 * j) = fcell fb i j` by simp[fcell_def] >> pop_assum SUBST1_TAC >> `i < d` by decide_tac >>
          qunabbrev_tac `MM` >> fne `LENGTH (t' : frame list)` `1` `i` `j` >> fs[combinTheory.APPLY_UPDATE_THM]) >>
      rw[] >> simp[EL_APPEND2] >> rw[frame_at_cells] >>
      `t.memory (fcell fb (LENGTH t') 0) = Word 0w` by fs[fcell_def] >>
      fne `LENGTH (t' : frame list)` `1` `LENGTH (t' : frame list)` `0` >>
      qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM] >> qexists_tac na >> fs[])
  >- (qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (CONJUNCT1 kstep_cdepth)) >>
      `cdepth th.cont <= d` by metis_tac[thr_at_def] >> rfs[])
  >- (qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, ADD1])
  >- (`EVERY (frame_ok nr) th.cont` by metis_tac[thr_at_def] >>
      qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (el 1 (CONJUNCTS (UNDISCH kstep_frame_ok)))) >> simp[]) >>
  qexistsl_tac [`t.memory`, `rd`, `th`] >> simp[] >> rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >>
  strip_tac >> qpat_assum `!x. tcell rg nr fb d spa x ==> _` drule >> fs[];
val ss = [panSemTheory.eval_def, mem_load_def] @ gpuTacsLib.run_ss;
val _ = e (strip_tac >> Cases_on `th.cont`);
val _ = e (qexists_tac `t.clock` >> qexists_tac `t.memory` >> fs[thr_at_def, kstep_def, scode_def, after_def] >>
   simp[step_body_def] >> fs ss >> simp[state_component_equality]);
val _ = e (drule_all top_frame >> strip_tac >> qabbrev_tac `L = LENGTH t'` >>
   `L + 1 < 2 ** 64 /\ L + 1 <> 0 /\ L < d` by (fs[thr_at_def] >> decide_tac) >>
   Cases_on `h`);
val _ = r 1;
val _ = e (fs[frame_at_def] >> Cases_on `n0 < n1`);
val _ = e (qpat_assum `thr_at _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [thr_at_def, ctx_at_def]));
val _ = e (`rg' = rg` by (qpat_x_assum `t.memory (k + 112w) = Word rg'` mp_tac >> fs[]));
val _ = e (pop_assum SUBST_ALL_TAC >> `L + 2 <= d` by (fs[markerTheory.Abbrev_def] >> irule iter_room >> metis_tac[]));
val _ = e (`!j. j < 5 ==> fb + n2w (40 * L + 8 * j) IN t.memaddrs /\ fb + n2w (40 * L + 40 + 8 * j) IN t.memaddrs`
     by (rw[] >> qpat_assum `!i j. i < d /\ j < 5 ==> _` (fn th => map_every (fn i => qspecl_then [i, `j`] mp_tac th) [`L`, `L + 1`]) >>
         simp_tac arith_ss [LEFT_ADD_DISTRIB] >> rw[]));
val _ = e (`fb + n2w (40 * L) IN t.memaddrs /\ fb + n2w (40 * L + 8) IN t.memaddrs /\ fb + n2w (40 * L + 16) IN t.memaddrs /\
    fb + n2w (40 * L + 24) IN t.memaddrs /\ fb + n2w (40 * L + 32) IN t.memaddrs /\
    fb + n2w (40 * L + 40) IN t.memaddrs /\ fb + n2w (40 * L + 48) IN t.memaddrs`
     by (rpt conj_tac >| map (fn j => first_x_assum (qspec_then j mp_tac) >> simp_tac arith_ss [] >> rw[])
                              [`0`, `1`, `2`, `3`, `4`, `0`, `1`]));
val _ = e (`rg + n2w (8 * n) IN t.memaddrs` by fs[regs_at_def, frame_ok_def]);
val _ = e (simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]));
val _ = e (qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM|>` >> qexistsl_tac [`t.clock`, `MM`]);
val _ = e (`kstep env th = ALocal (setreg n (n2w n0) (th with cont := Run s :: Iter n (n0 + 1) n1 s :: t'))` by simp[kstep_def]);
val _ = e (simp[scode_def, after_def, step_clock_def] >>
   `fb + n2w (40 * L + 48) = fcell fb (L + 1) 1 /\ fb + n2w (40 * L + 40) = fcell fb (L + 1) 0 /\
    fb + n2w (40 * L + 24) = fcell fb L 3 /\ rg + n2w (8 * n) = rcell rg n` by simp[fcell_def, rcell_def, LEFT_ADD_DISTRIB] >>
   fs[] >> `L + 1 < d /\ n < nr` by fs[frame_ok_def]);
val _ = e (sg `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x`);
val _ = e (`tcell rg nr fb d spa spa /\ tcell rg nr fb d spa (fcell fb (L + 1) 1) /\ tcell rg nr fb d spa (fcell fb (L + 1) 0) /\
    tcell rg nr fb d spa (fcell fb L 3) /\ tcell rg nr fb d spa (rcell rg n)` by rw[tcell_cells] >>
   rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> rfs[] >> metis_tac[]);
val _ = e (rpt conj_tac >- simp[state_component_equality] >- metis_tac[]);
val _ = e (irule thr_at_new);
val _ = e (qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
   `L < d /\ 1 < 5 /\ 0 < 5 /\ 3 < 5 /\ 8 * nr < 2 ** 64` by fs[regs_at_def] >>
   rpt conj_tac);
val mask_n2w = prove(``0xFFFFFFFFw && (n2w x : word64) = w2w (n2w x : word32)``,
  simp[w2w_n2w, bitTheory.BITS_ZERO3] >>
  `(0xFFFFFFFFw : word64) = n2w (2 ** 32 - 1)` by simp[] >> pop_assum SUBST1_TAC >>
  once_rewrite_tac [WORD_AND_COMM] >> rewrite_tac[WORD_AND_EXP_SUB1] >> simp[]);
val _ = e (rpt strip_tac >> fs[Abbr `MM`, combinTheory.APPLY_UPDATE_THM, GSYM rcell_def, rcell_11, setreg_def, mask_n2w, regs_at_def] >>
   rw[] >> fs[] >> mp_tac (INST [``r:num`` |-> ``n:num``, ``r':num`` |-> ``r:num``] rcell_11) >> fs[]);
val _ = e (rpt strip_tac >> fs[setreg_def]);
val _ = e (sg `!x. x IN ro ==> MM x = t.memory x`);
val _ = e (rw[] >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule);
val _ = e (strip_tac >> qpat_x_assum `ro SUBSET rd` mp_tac >> rw[SUBSET_DEF] >> metis_tac[]);
val _ = e (qunabbrev_tac `L` >> `i < LENGTH t' \/ i = LENGTH t' \/ i = LENGTH t' + 1` by decide_tac);
val _ = e (`frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
     by (qpat_x_assum `!i. i < LENGTH th.cont ==> _` (qspec_then `i` mp_tac) >> simp[EL_APPEND1]) >>
   simp[EL_APPEND1] >>
   `frame_at MM ro (fb + n2w (40 * i)) (EL i (REVERSE t')) <=> frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
     suffices_by simp[] >>
   irule frame_at_same >> simp[] >> rpt strip_tac >>
   `fb + n2w (40 * i + 8 * j) = fcell fb i j` by simp[fcell_def] >> pop_assum SUBST1_TAC >>
   `i < d` by decide_tac >>
   qpat_x_assum `Abbrev (MM = _)` (fn th => REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]));
val _ = e (`40 * d < 2 ** 64` by fs[] >>
   fne `LENGTH (t' : frame list) + 1` `1` `i` `j` >> fne `LENGTH (t' : frame list) + 1` `0` `i` `j` >> fne `LENGTH (t' : frame list)` `3` `i` `j` >>
   fs[combinTheory.APPLY_UPDATE_THM]);
val _ = e (rw[] >> `EL (LENGTH t') (REVERSE t' ++ [Iter n (n0 + 1) n1 s] ++ [Run s]) = Iter n (n0 + 1) n1 s` by simp[EL_APPEND1, EL_APPEND2] >>
   pop_assum SUBST1_TAC >> rw[frame_at_cells] >>
   `t.memory (fcell fb (LENGTH t') 0) = Word 1w /\ t.memory (fcell fb (LENGTH t') 1) = Word a /\
    t.memory (fcell fb (LENGTH t') 2) = Word (n2w n) /\ t.memory (fcell fb (LENGTH t') 4) = Word (n2w n1)`
     by fs[fcell_def, add_assoc] >>
   `40 * d < 2 ** 64 /\ LENGTH t' + 1 < d` by fs[] >>
   map_every (fn (a, b) => map_every (fn c => fne a b `LENGTH (t' : frame list)` c) [`0`, `1`, `2`, `3`, `4`])
     [(`LENGTH (t' : frame list) + 1`, `1`), (`LENGTH (t' : frame list) + 1`, `0`), (`LENGTH (t' : frame list)`, `3`)] >>
   `stmt_at MM ro a s` by metis_tac[stmt_at_same] >> qunabbrev_tac `MM` >>
   fs[combinTheory.APPLY_UPDATE_THM, word_add_n2w]);
val _ = e (rw[] >> `EL (LENGTH t' + 1) (REVERSE t' ++ [Iter n (n0 + 1) n1 s] ++ [Run s]) = Run s` by simp[EL_APPEND2] >>
   pop_assum SUBST1_TAC >> rw[frame_at_cells] >>
   `40 * d < 2 ** 64 /\ LENGTH t' + 1 < d` by fs[] >>
   map_every (fn (a, b) => map_every (fn c => fne a b `LENGTH (t' : frame list) + 1` c) [`0`, `1`])
     [(`LENGTH (t' : frame list) + 1`, `1`), (`LENGTH (t' : frame list) + 1`, `0`), (`LENGTH (t' : frame list)`, `3`)] >>
   `stmt_at MM ro a s` by metis_tac[stmt_at_same] >> qunabbrev_tac `MM` >>
   fs[combinTheory.APPLY_UPDATE_THM, word_add_n2w]);
val _ = e (irule LESS_EQ_TRANS >> qexists_tac `cdepth th.cont` >> fs[] >> metis_tac[kstep_cdepth]);
val _ = e (qunabbrev_tac `MM` >> simp[combinTheory.APPLY_UPDATE_THM, setreg_def, word_add_n2w, ADD1]);
val _ = e (metis_tac[kstep_frame_ok]);
val _ = e (qexistsl_tac [`t.memory`, `rd`, `th`] >> simp[setreg_def] >> rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >>
   strip_tac >> qpat_assum `!x. tcell rg nr fb d spa x ==> _` drule >> fs[]);
val _ = e (irule mem_at_tcells >> metis_tac[]);
(* ---- Iter, the loop done: pop ---- *)
val _ = e (qpat_assum `thr_at _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [thr_at_def, ctx_at_def]) >>
   `rg' = rg` by (qpat_x_assum `t.memory (k + 112w) = Word rg'` mp_tac >> fs[]) >> pop_assum SUBST_ALL_TAC >>
   `!j. j < 5 ==> fb + n2w (40 * L + 8 * j) IN t.memaddrs`
     by (rw[] >> qpat_assum `!i j. i < d /\ j < 5 ==> _` (qspecl_then [`L`, `j`] mp_tac) >> simp_tac arith_ss [] >> rw[]) >>
   `fb + n2w (40 * L) IN t.memaddrs /\ fb + n2w (40 * L + 8) IN t.memaddrs /\ fb + n2w (40 * L + 16) IN t.memaddrs /\
    fb + n2w (40 * L + 24) IN t.memaddrs /\ fb + n2w (40 * L + 32) IN t.memaddrs`
     by (rpt conj_tac >| map (fn j => first_x_assum (qspec_then j mp_tac) >> simp_tac arith_ss [] >> rw[]) [`0`, `1`, `2`, `3`, `4`]) >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]));
val _ = e (qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM|>` >> qexistsl_tac [`t.clock`, `MM`] >>
   `kstep env th = ALocal (th with cont := t')` by simp[kstep_def] >>
   simp[scode_def, after_def, step_clock_def] >>
   `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x` by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[tcell_cells]) >>
   rpt conj_tac >- simp[state_component_equality] >- metis_tac[] >| [ALL_TAC, irule mem_at_tcells >> metis_tac[]]);
val _ = e (`th with cont := t' = th with <|cont := t'; regs := th.regs|>` by simp[gpuMachineTheory.thread_component_equality] >>
   pop_assum SUBST1_TAC >> irule thr_pop);
val _ = e (qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
   `tcell rg nr fb d spa spa` by rw[tcell_cells] >> qunabbrev_tac `MM` >> rpt conj_tac
   >- fs[combinTheory.APPLY_UPDATE_THM, regs_at_def, GSYM rcell_def]
   >- fs[]
   >- simp[combinTheory.APPLY_UPDATE_THM, sub1, ADD1] >>
   qexistsl_tac [`t.memory`, `rd`] >> fs[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[]);
(* ---- Run s ---- *)
val _ = e (fs[frame_at_def] >>
   qpat_assum `thr_at _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [thr_at_def, ctx_at_def]) >>
   `rg' = rg` by (qpat_x_assum `t.memory (k + 112w) = Word rg'` mp_tac >> fs[]) >> pop_assum SUBST_ALL_TAC >>
   `!j. j < 5 ==> fb + n2w (40 * L + 8 * j) IN t.memaddrs`
     by (rw[] >> qpat_assum `!i j. i < d /\ j < 5 ==> _` (qspecl_then [`L`, `j`] mp_tac) >> simp_tac arith_ss [] >> rw[]) >>
   `fb + n2w (40 * L) IN t.memaddrs /\ fb + n2w (40 * L + 8) IN t.memaddrs /\ fb + n2w (40 * L + 16) IN t.memaddrs /\
    fb + n2w (40 * L + 24) IN t.memaddrs /\ fb + n2w (40 * L + 32) IN t.memaddrs`
     by (rpt conj_tac >| map (fn j => first_x_assum (qspec_then j mp_tac) >> simp_tac arith_ss [] >> rw[]) [`0`, `1`, `2`, `3`, `4`]) >>
   Cases_on `s`);
(* Skip *)
val _ = e (fs[stmt_at_def, cell_def] >> `a IN t.memaddrs` by fs[SUBSET_DEF] >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]));
val _ = e (pop_post (`kstep env th = ALocal (th with cont := t')` by simp[kstep_def]));
(* Set n e *)
val _ = e (fs[stmt_at_def, cell_def] >> `a IN t.memaddrs /\ a + 8w IN t.memaddrs /\ a + 16w IN t.memaddrs` by fs[SUBSET_DEF] >>
   `ctx_at t.memory t.memaddrs k nr env th` by fs[thr_at_def] >>
   `n < nr /\ rg + n2w (8 * n) IN t.memaddrs` by fs[regs_at_def, frame_ok_def, stmt_ok_def] >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «v» One «ev» _ _, tt)` >>
   qspecl_then [`tt`, `x`, `e`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 16w])`] mp_tac
     (Q.GENL [`t`, `x`, `e`, `e1`, `e2`] gpuEvTheory.call_ev_ok) >>
   impl_tac);
val _ = e (simp[Abbr `tt`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def] @ ss));
val _ = e (disch_then (qx_choose_then `c1` strip_assume_tac) >> pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `tt`] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def]));
val _ = e (qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM; clock := c1|>` >> qexistsl_tac [`c1`, `MM`] >>
   `kstep env th = ALocal (setreg n (eval env th e) (th with cont := t'))` by simp[kstep_def] >>
   simp[scode_def, after_def, step_clock_def, sclock_def] >>
   `rg + n2w (8 * n) = rcell rg n` by simp[rcell_def] >> fs[] >>
   `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x`
     by (`tcell rg nr fb d spa spa /\ tcell rg nr fb d spa (rcell rg n)` by rw[tcell_cells] >>
         rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
   rpt conj_tac >- metis_tac[] >| [ALL_TAC, irule mem_at_tcells >> metis_tac[]] >>
   `setreg n (eval env th e) (th with cont := t') = th with <|cont := t'; regs := (n =+ eval env th e) th.regs|>`
     by simp[setreg_def, gpuMachineTheory.thread_component_equality] >>
   pop_assum SUBST1_TAC >> irule thr_pop >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
   `tcell rg nr fb d spa spa /\ tcell rg nr fb d spa (rcell rg n)` by rw[tcell_cells] >>
   qunabbrev_tac `MM` >> rpt conj_tac);
val _ = e (rw[combinTheory.APPLY_UPDATE_THM] >> fs[regs_at_def, GSYM rcell_def] >>
   mp_tac (INST [``r:num`` |-> ``n:num``, ``r':num`` |-> ``r:num``] rcell_11) >> fs[]);
val _ = e (fs[]);
val _ = e (simp[combinTheory.APPLY_UPDATE_THM, sub1, ADD1]);
val _ = e (qexistsl_tac [`t.memory`, `rd`] >> fs[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[]);
(* Load n sp e *)
val _ = e (fs[stmt_at_def, cell_def] >> `a IN t.memaddrs /\ a + 8w IN t.memaddrs /\ a + 16w IN t.memaddrs /\ a + 24w IN t.memaddrs` by fs[SUBSET_DEF] >>
   `ctx_at t.memory t.memaddrs k nr env th` by fs[thr_at_def] >>
   `n < nr /\ rg + n2w (8 * n) IN t.memaddrs` by fs[regs_at_def, frame_ok_def, stmt_ok_def]);
val _ = e (simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «i» One «ev» _ _, tt)` >>
   qspecl_then [`tt`, `x`, `e`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 24w])`] mp_tac
     (Q.GENL [`t`, `x`, `e`, `e1`, `e2`] gpuEvTheory.call_ev_ok) >>
   impl_tac);
val _ = e (simp[Abbr `tt`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def] @ ss));
val _ = e (disch_then (qx_choose_then `c1` strip_assume_tac) >> pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `tt`] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «a» One «loc» _ _, t2)` >>
   qspecl_then [`t2`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 16w])`, `Var Local «i»`, `eval env th e`, `s'`]
     mp_tac (Q.GENL [`t`, `e1`, `e2`, `e3`, `iv`, `sp`] (Q.GENL [`rt`, `p1`] call_loc)) >>
   impl_tac);
val _ = e (simp[Abbr `t2`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def, set_var_def, FLOOKUP_UPDATE] @ ss));
val _ = e (disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `t2`] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def]) >>
   Cases_on `resolve env th s' (w2n (eval env th e))` >>
   fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def]) >>
   TRY (rename1 `resolve _ _ _ _ = SOME aa` >> `vloc env g aa` by metis_tac[resolve_vloc] >>
        `addr baddr w aa IN t.memaddrs /\ addr baddr w aa <> 0w /\ t.memory (addr baddr w aa) = Word (w2w (m aa))`
          by metis_tac[mem_at_def] >>
        fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def])));
val _ = e (popreg_post (`kstep env th = ALocal (setreg n 0w (th with cont := t'))` by simp[kstep_def]) `0w : word32`);
val _ = e (popreg_post (`kstep env th = ARead aa (\v. setreg n v (th with cont := t'))` by simp[kstep_def]) `(m : aloc -> word32) aa`);
(* Store sp e1 e2 *)
val _ = e (fs[stmt_at_def, cell_def] >> `a IN t.memaddrs /\ a + 8w IN t.memaddrs /\ a + 16w IN t.memaddrs /\ a + 24w IN t.memaddrs` by fs[SUBSET_DEF] >>
   `ctx_at t.memory t.memaddrs k nr env th` by fs[thr_at_def] >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «i» One «ev» _ _, tt)` >>
   qspecl_then [`tt`, `x`, `e`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 16w])`] mp_tac
     (Q.GENL [`t`, `x`, `e`, `e1`, `e2`] gpuEvTheory.call_ev_ok) >>
   impl_tac >- (simp[Abbr `tt`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def] @ ss)) >>
   disch_then (qx_choose_then `c1` strip_assume_tac) >> pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `tt`] >> fs (ss @ [set_var_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «v» One «ev» _ _, t2)` >>
   qspecl_then [`t2`, `y`, `e0`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 24w])`] mp_tac
     (Q.GENL [`t`, `x`, `e`, `e1`, `e2`] gpuEvTheory.call_ev_ok) >>
   impl_tac >- (simp[Abbr `t2`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def, set_var_def, FLOOKUP_UPDATE] @ ss)) >>
   disch_then (qx_choose_then `c2` strip_assume_tac) >> pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `t2`] >> fs (ss @ [set_var_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «a» One «loc» _ _, t3)` >>
   qspecl_then [`t3`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 8w])`, `Var Local «i»`, `eval env th e`, `s'`]
     mp_tac (Q.GENL [`t`, `e1`, `e2`, `e3`, `iv`, `sp`] (Q.GENL [`rt`, `p1`] call_loc)) >>
   impl_tac >- (simp[Abbr `t3`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def, set_var_def, FLOOKUP_UPDATE] @ ss)) >>
   disch_then (fn th => ONCE_REWRITE_TAC [th]) >> simp[Abbr `t3`] >>
   Cases_on `resolve env th s' (w2n (eval env th e))` >>
   fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def]) >>
   TRY (rename1 `resolve _ _ _ _ = SOME aa` >> `vloc env g aa` by metis_tac[resolve_vloc] >>
        `addr baddr w aa IN t.memaddrs /\ addr baddr w aa <> 0w /\ t.memory (addr baddr w aa) = Word (w2w (m aa))`
          by metis_tac[mem_at_def] >>
        fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def])));
val _ = e (popck_post (`kstep env th = ALocal (th with cont := t')` by simp[kstep_def]));
val _ = e (qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM; clock := CK|>` >> qexistsl_tac [`CK`, `MM`] >>
  (`kstep env th = AUpdate aa (K (eval env th e0)) (th with cont := t')` by simp[kstep_def]) >> simp[scode_def, after_def, step_clock_def, sclock_def] >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
  qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
  `tcell rg nr fb d spa spa` by rw[tcell_cells]);
val _ = e (`spa <> addr baddr w aa` by metis_tac[]);
val _ = e (`!x. x <> addr baddr w aa /\ ~tcell rg nr fb d spa x ==> MM x = t.memory x`
    by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]));
val _ = e (rpt conj_tac >> TRY (simp[state_component_equality] >> NO_TAC) >> TRY (fs[Abbr `CK`] >> NO_TAC));
val _ = e (`!r. r < nr ==> addr baddr w aa <> rcell rg r` by metis_tac[tcell_cells] >>
   `!i j. i < d /\ j < 5 ==> addr baddr w aa <> fcell fb i j` by metis_tac[tcell_cells] >>
   `th with cont := t' = th with <|cont := t'; regs := th.regs|>` by simp[gpuMachineTheory.thread_component_equality] >>
   pop_assum SUBST1_TAC >> irule thr_pop >> qunabbrev_tac `MM` >> rpt conj_tac
   >- fs[combinTheory.APPLY_UPDATE_THM, regs_at_def, GSYM rcell_def]
   >- fs[]
   >- simp[combinTheory.APPLY_UPDATE_THM, sub1, ADD1] >>
   qexistsl_tac [`t.memory`, `rd`] >> fs[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[]);
val _ = e (irule mem_at_store);
val _ = e (rpt conj_tac >- (qunabbrev_tac `MM` >> simp[combinTheory.APPLY_UPDATE_THM]) >- fs[] >>
   qexistsl_tac [`t.memory`, `bd`, `d`, `fb`, `nr`, `rd`, `rg`, `ro`, `spa`] >> fs[]);
(* Atomic op sp e1 e2 *)
val _ = e (fs[stmt_at_def, cell_def] >>
   `a IN t.memaddrs /\ a + 8w IN t.memaddrs /\ a + 16w IN t.memaddrs /\ a + 24w IN t.memaddrs /\ a + 32w IN t.memaddrs` by fs[SUBSET_DEF] >>
   `ctx_at t.memory t.memaddrs k nr env th` by fs[thr_at_def] >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «i» One «ev» _ _, tt)` >>
   qspecl_then [`tt`, `x`, `e`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 24w])`] mp_tac
     (Q.GENL [`t`, `x`, `e`, `e1`, `e2`] gpuEvTheory.call_ev_ok) >>
   impl_tac >- (simp[Abbr `tt`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def] @ ss)) >>
   disch_then (qx_choose_then `c1` strip_assume_tac) >> pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `tt`] >> fs (ss @ [set_var_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «v» One «ev» _ _, t2)` >>
   qspecl_then [`t2`, `y`, `e0`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 32w])`] mp_tac
     (Q.GENL [`t`, `x`, `e`, `e1`, `e2`] gpuEvTheory.call_ev_ok) >>
   impl_tac >- (simp[Abbr `t2`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def, set_var_def, FLOOKUP_UPDATE] @ ss)) >>
   disch_then (qx_choose_then `c2` strip_assume_tac) >> pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `t2`] >> fs (ss @ [set_var_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «a» One «loc» _ _, t3)` >>
   qspecl_then [`t3`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 16w])`, `Var Local «i»`, `eval env th e`, `s'`]
     mp_tac (Q.GENL [`t`, `e1`, `e2`, `e3`, `iv`, `sp`] (Q.GENL [`rt`, `p1`] call_loc)) >>
   impl_tac >- (simp[Abbr `t3`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def, set_var_def, FLOOKUP_UPDATE] @ ss)) >>
   disch_then (fn th => ONCE_REWRITE_TAC [th]) >> simp[Abbr `t3`] >>
   Cases_on `resolve env th s' (w2n (eval env th e))` >>
   fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def]) >>
   TRY (rename1 `resolve _ _ _ _ = SOME aa` >> `vloc env g aa` by metis_tac[resolve_vloc] >>
        `addr baddr w aa IN t.memaddrs /\ addr baddr w aa <> 0w /\ t.memory (addr baddr w aa) = Word (w2w (m aa))`
          by metis_tac[mem_at_def] >>
        fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def])));
val _ = e (popck_post (`kstep env th = ALocal (th with cont := t')` by simp[kstep_def]));
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (DecCall «w» One «atom» _ p1w, t4)` >>
   qpat_assum `ops_ok _ _` (strip_assume_tac o REWRITE_RULE [ops_ok_def]) >>
   qpat_x_assum `!t rt p1 e1 e2 e3 (op:aop) v x. _`
     (qspecl_then [`t4`, `«w»`, `p1w`, `Load One (Op Add [Var Local «s»; Const 8w])`, `Var Local «v»`, `Load One (Var Local «a»)`,
                   `a'`, `eval env th e0`, `m aa`] mp_tac) >>
   impl_tac >- (simp[Abbr `t4`] >> fs ([step_clock_def, sclock_def, set_var_def, FLOOKUP_UPDATE] @ ss)) >>
   disch_then (qx_choose_then `c3` strip_assume_tac) >> pop_assum (fn th => REWRITE_TAC [th]) >>
   simp[Abbr `p1w`, Abbr `t4`] >>
   fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def]));
val _ = e (store_post (`kstep env th = AUpdate aa (aop a' (eval env th e0)) (th with cont := t')` by simp[kstep_def]));
(* Barrier *)
val _ = e (fs[stmt_at_def, cell_def] >> `a IN t.memaddrs` by fs[SUBSET_DEF] >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc]) >>
   qexistsl_tac [`t.clock`, `t.memory`] >> simp[kstep_def, scode_def, after_def, state_component_equality]);
(* Seq s1 s2 *)
val _ = e (fs[stmt_at_def, cell_def] >> `a IN t.memaddrs /\ a + 8w IN t.memaddrs /\ a + 16w IN t.memaddrs` by fs[SUBSET_DEF] >>
   `L + 2 <= d` by (fs[markerTheory.Abbrev_def] >> irule seq_room >> metis_tac[]) >>
   `!j. j < 5 ==> fb + n2w (40 * L + 40 + 8 * j) IN t.memaddrs`
     by (rw[] >> qpat_assum `!i j. i < d /\ j < 5 ==> _` (qspecl_then [`L + 1`, `j`] mp_tac) >>
         simp_tac arith_ss [LEFT_ADD_DISTRIB] >> rw[]) >>
   `fb + n2w (40 * L + 40) IN t.memaddrs /\ fb + n2w (40 * L + 48) IN t.memaddrs`
     by (rpt conj_tac >| map (fn j => first_x_assum (qspec_then j mp_tac) >> simp_tac arith_ss [] >> rw[]) [`0`, `1`]) >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]));
val _ = e (qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM|>` >> qexistsl_tac [`t.clock`, `MM`] >>
   `kstep env th = ALocal (th with cont := Run s' :: Run s0 :: t')` by simp[kstep_def] >>
   simp[scode_def, after_def, step_clock_def] >>
   `fb + n2w (40 * L + 48) = fcell fb (L + 1) 1 /\ fb + n2w (40 * L + 40) = fcell fb (L + 1) 0 /\
    fb + n2w (40 * L + 8) = fcell fb L 1` by simp[fcell_def, LEFT_ADD_DISTRIB] >>
   fs[] >> `L + 1 < d` by decide_tac >>
   `!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x`
     by (`tcell rg nr fb d spa spa /\ tcell rg nr fb d spa (fcell fb (L + 1) 1) /\ tcell rg nr fb d spa (fcell fb (L + 1) 0) /\
          tcell rg nr fb d spa (fcell fb L 1)` by rw[tcell_cells] >>
         rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> rfs[] >> metis_tac[]) >>
   rpt conj_tac >- simp[state_component_equality] >- metis_tac[] >| [ALL_TAC, irule mem_at_tcells >> metis_tac[]] >>
   irule thr_at_new >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
   `L < d /\ 8 * nr < 2 ** 64` by fs[regs_at_def] >> rpt conj_tac);
val _ = e (rpt strip_tac >> qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, GSYM rcell_def, regs_at_def]);
val _ = e (rpt strip_tac >> fs[] >>
   `!x. x IN ro ==> MM x = t.memory x`
     by (rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >> strip_tac >>
         qpat_x_assum `ro SUBSET rd` mp_tac >> rw[SUBSET_DEF] >> metis_tac[]));
val _ = e (`stmt_at MM ro x s' /\ stmt_at MM ro y s0` by metis_tac[stmt_at_same]);
val _ = e (qunabbrev_tac `L` >> `40 * d < 2 ** 64` by fs[] >> `i < LENGTH t' \/ i = LENGTH t' \/ i = LENGTH t' + 1` by decide_tac);
val _ = e (`frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
         by (qpat_x_assum `!i. i < LENGTH th.cont ==> _` (qspec_then `i` mp_tac) >> simp[EL_APPEND1]) >>
       simp[EL_APPEND1] >>
       `frame_at MM ro (fb + n2w (40 * i)) (EL i (REVERSE t')) <=> frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
         suffices_by simp[] >>
       irule frame_at_same >> simp[] >> rpt strip_tac >>
       `fb + n2w (40 * i + 8 * j) = fcell fb i j` by simp[fcell_def] >> pop_assum SUBST1_TAC >> `i < d` by decide_tac >>
       qunabbrev_tac `MM` >>
       fne `LENGTH (t' : frame list) + 1` `1` `i` `j` >> fne `LENGTH (t' : frame list) + 1` `0` `i` `j` >>
       fne `LENGTH (t' : frame list)` `1` `i` `j` >> fs[combinTheory.APPLY_UPDATE_THM]);
val _ = e (rw[] >> `EL (LENGTH t') (REVERSE t' ++ [Run s0] ++ [Run s']) = Run s0` by simp[EL_APPEND1, EL_APPEND2] >>
   pop_assum SUBST1_TAC >> rw[frame_at_cells] >>
   `t.memory (fcell fb (LENGTH t') 0) = Word 0w` by fs[fcell_def] >>
   map_every (fn (a, b) => map_every (fn c => fne a b `LENGTH (t' : frame list)` c) [`0`, `1`])
     [(`LENGTH (t' : frame list) + 1`, `1`), (`LENGTH (t' : frame list) + 1`, `0`), (`LENGTH (t' : frame list)`, `1`)] >>
   qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM] >> qexists_tac `y` >> fs[]);
val _ = e (rw[] >> `EL (LENGTH t' + 1) (REVERSE t' ++ [Run s0] ++ [Run s']) = Run s'` by simp[EL_APPEND2] >>
   pop_assum SUBST1_TAC >> rw[frame_at_cells] >>
   map_every (fn (a, b) => map_every (fn c => fne a b `LENGTH (t' : frame list) + 1` c) [`0`, `1`])
     [(`LENGTH (t' : frame list) + 1`, `1`), (`LENGTH (t' : frame list) + 1`, `0`), (`LENGTH (t' : frame list)`, `1`)] >>
   qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM] >> qexists_tac `x` >> fs[]);
val _ = e (qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (CONJUNCT1 kstep_cdepth)) >>
   `cdepth (Run (Seq s' s0) :: t') <= d` by metis_tac[thr_at_def] >> simp[] >> decide_tac);
val _ = e (qunabbrev_tac `MM` >> simp[combinTheory.APPLY_UPDATE_THM, word_add_n2w, ADD1]);
val _ = e (`EVERY (frame_ok nr) th.cont` by metis_tac[thr_at_def] >>
   qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (el 1 (CONJUNCTS (UNDISCH kstep_frame_ok)))) >> simp[]);
val _ = e (qexistsl_tac [`t.memory`, `rd`, `th`] >> simp[] >> rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >>
   strip_tac >> qpat_assum `!x. tcell rg nr fb d spa x ==> _` drule >> fs[]);
(* If e s1 s2 *)
val _ = e (fs[stmt_at_def, cell_def] >>
   `a IN t.memaddrs /\ a + 8w IN t.memaddrs /\ a + 16w IN t.memaddrs /\ a + 24w IN t.memaddrs` by fs[SUBSET_DEF] >>
   `ctx_at t.memory t.memaddrs k nr env th` by fs[thr_at_def] >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «c» One «ev» _ _, tt)` >>
   qspecl_then [`tt`, `x`, `e`, `Var Local «k»`, `Load One (Op Add [Var Local «s»; Const 8w])`] mp_tac
     (Q.GENL [`t`, `x`, `e`, `e1`, `e2`] gpuEvTheory.call_ev_ok) >>
   impl_tac >- (simp[Abbr `tt`] >> fs ([step_clock_def, sclock_def, frame_ok_def, stmt_ok_def] @ ss)) >>
   disch_then (qx_choose_then `c1` strip_assume_tac) >> pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
   simp[Abbr `tt`] >>
   fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def, w2w_0]));
val _ = e (Cases_on `eval env th e = 0w` >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def, set_var_def, w2w_0]));
val _ = e (repl_post (`kstep env th = ALocal (th with cont := Run s0 :: t')` by simp[kstep_def]) `s0 : stmt` `z : word64`);
val _ = e (repl_post (`kstep env th = ALocal (th with cont := Run s' :: t')` by simp[kstep_def]) `s' : stmt` `y : word64`);
(* Loop r b s *)
val _ = e (fs[stmt_at_def, cell_def] >>
   `a IN t.memaddrs /\ a + 8w IN t.memaddrs /\ a + 16w IN t.memaddrs /\ a + 24w IN t.memaddrs` by fs[SUBSET_DEF] >>
   qpat_assum `bounds_at _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [bounds_at_def]) >>
   `n < 2 ** 32 /\ n0 < nr` by fs[frame_ok_def, stmt_ok_def] >>
   `n < 2 ** 64 /\ LENGTH env.bounds < 2 ** 64` by fs[] >>
   `(n2w n << 3) = (n2w (8 * n) : word64)` by simp[shl3] >>
   Cases_on `n < LENGTH env.bounds` >> res_tac >>
   simp[step_body_def] >> fs (ss @ [top_addr, top2, lo_n2w, add_assoc, shl3, mem_store_def, mem_stores_def, flatten_def]));
val _ = e (qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM|>` >> qexistsl_tac [`t.clock`, `MM`] >>
   `kstep env th = ALocal (th with cont := Iter n0 0 (bound env n) s' :: t')` by simp[kstep_def] >>
   simp[scode_def, after_def, step_clock_def] >>
   `fb + n2w (40 * L) = fcell fb L 0 /\ fb + n2w (40 * L + 8) = fcell fb L 1 /\ fb + n2w (40 * L + 16) = fcell fb L 2 /\
    fb + n2w (40 * L + 24) = fcell fb L 3 /\ fb + n2w (40 * L + 32) = fcell fb L 4` by simp[fcell_def] >> fs[] >>
   `tcell rg nr fb d spa (fcell fb L 0) /\ tcell rg nr fb d spa (fcell fb L 1) /\ tcell rg nr fb d spa (fcell fb L 2) /\
    tcell rg nr fb d spa (fcell fb L 3) /\ tcell rg nr fb d spa (fcell fb L 4)` by rw[tcell_cells]);
val _ = e (`!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x` by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> rfs[] >> metis_tac[]));
val _ = e (rpt conj_tac >> TRY (simp[state_component_equality] >> NO_TAC) >>
   TRY (metis_tac[] >> NO_TAC));
val _ = e (irule thr_at_new >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
   `8 * nr < 2 ** 64 /\ 40 * d < 2 ** 64` by fs[regs_at_def] >>
   `!x. x IN ro ==> MM x = t.memory x`
     by (rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >> strip_tac >>
         qpat_x_assum `ro SUBSET rd` mp_tac >> rw[SUBSET_DEF] >> metis_tac[]) >>
   `stmt_at MM ro x s'` by metis_tac[stmt_at_same] >> rpt conj_tac);
val _ = e (rpt strip_tac >> qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, GSYM rcell_def, regs_at_def]);
val _ = e (rpt strip_tac >> fs[] >> qunabbrev_tac `L` >> `i < LENGTH t' \/ i = LENGTH t'` by decide_tac);
val _ = e (`frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
     by (qpat_x_assum `!i. i < LENGTH th.cont ==> _` (qspec_then `i` mp_tac) >> simp[EL_APPEND1]) >>
   simp[EL_APPEND1] >>
   `frame_at MM ro (fb + n2w (40 * i)) (EL i (REVERSE t')) <=> frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
     suffices_by simp[] >>
   irule frame_at_same >> simp[] >> rpt strip_tac >>
   `fb + n2w (40 * i + 8 * j) = fcell fb i j` by simp[fcell_def] >> pop_assum SUBST1_TAC >> `i < d` by decide_tac >>
   qunabbrev_tac `MM` >>
   map_every (fn c => fne `LENGTH (t' : frame list)` c `i` `j`) [`0`, `1`, `2`, `3`, `4`] >>
   fs[combinTheory.APPLY_UPDATE_THM]);
val _ = e (rw[] >> simp[EL_APPEND2] >> rw[frame_at_cells] >>
   map_every (fn a => map_every (fn c => fne `LENGTH (t' : frame list)` a `LENGTH (t' : frame list)` c) [`0`, `1`, `2`, `3`, `4`])
     [`0`, `1`, `2`, `3`, `4`] >>
   qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, bound_def]);
val _ = e (`fcell fb (LENGTH t') 0 + 8w = fcell fb (LENGTH t') 1 /\ fcell fb (LENGTH t') 0 + 16w = fcell fb (LENGTH t') 2 /\
    fcell fb (LENGTH t') 0 + 24w = fcell fb (LENGTH t') 3 /\ fcell fb (LENGTH t') 0 + 32w = fcell fb (LENGTH t') 4`
     by (REWRITE_TAC [fcell_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss []));
val _ = e (simp[frame_at_def] >> fs[combinTheory.APPLY_UPDATE_THM]);
val _ = e (qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (CONJUNCT1 kstep_cdepth)) >>
   `cdepth th.cont <= d` by metis_tac[thr_at_def] >> rfs[]);
val _ = e (qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, ADD1]);
val _ = e (`EVERY (frame_ok nr) th.cont` by metis_tac[thr_at_def] >>
   qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (el 1 (CONJUNCTS (UNDISCH kstep_frame_ok)))) >> simp[]);
val _ = e (qexistsl_tac [`t.memory`, `rd`, `th`] >> simp[] >> rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >>
   strip_tac >> qpat_assum `!x. tcell rg nr fb d spa x ==> _` drule >> fs[]);
val _ = e (irule mem_at_tcells >> metis_tac[]);
val _ = e (qmatch_goalsub_abbrev_tac `t with <|locals := FEMPTY; memory := MM|>` >> qexistsl_tac [`t.clock`, `MM`] >>
   `kstep env th = ALocal (th with cont := Iter n0 0 (bound env n) s' :: t')` by simp[kstep_def] >>
   simp[scode_def, after_def, step_clock_def] >>
   `fb + n2w (40 * L) = fcell fb L 0 /\ fb + n2w (40 * L + 8) = fcell fb L 1 /\ fb + n2w (40 * L + 16) = fcell fb L 2 /\
    fb + n2w (40 * L + 24) = fcell fb L 3 /\ fb + n2w (40 * L + 32) = fcell fb L 4` by simp[fcell_def] >> fs[] >>
   `tcell rg nr fb d spa (fcell fb L 0) /\ tcell rg nr fb d spa (fcell fb L 1) /\ tcell rg nr fb d spa (fcell fb L 2) /\
    tcell rg nr fb d spa (fcell fb L 3) /\ tcell rg nr fb d spa (fcell fb L 4)` by rw[tcell_cells]);
val _ = e (`!x. ~tcell rg nr fb d spa x ==> MM x = t.memory x` by (rw[Abbr `MM`, combinTheory.APPLY_UPDATE_THM] >> rfs[] >> metis_tac[]));
val _ = e (rpt conj_tac >> TRY (simp[state_component_equality] >> NO_TAC) >>
   TRY (metis_tac[] >> NO_TAC));
val _ = e (irule thr_at_new >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart) >>
   qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
   `8 * nr < 2 ** 64 /\ 40 * d < 2 ** 64` by fs[regs_at_def] >>
   `!x. x IN ro ==> MM x = t.memory x`
     by (rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >> strip_tac >>
         qpat_x_assum `ro SUBSET rd` mp_tac >> rw[SUBSET_DEF] >> metis_tac[]) >>
   `stmt_at MM ro x s'` by metis_tac[stmt_at_same] >> rpt conj_tac);
val _ = e (rpt strip_tac >> qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, GSYM rcell_def, regs_at_def]);
val _ = e (rpt strip_tac >> fs[] >> qunabbrev_tac `L` >> `i < LENGTH t' \/ i = LENGTH t'` by decide_tac);
val _ = e (`frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
     by (qpat_x_assum `!i. i < LENGTH th.cont ==> _` (qspec_then `i` mp_tac) >> simp[EL_APPEND1]) >>
   simp[EL_APPEND1] >>
   `frame_at MM ro (fb + n2w (40 * i)) (EL i (REVERSE t')) <=> frame_at t.memory ro (fb + n2w (40 * i)) (EL i (REVERSE t'))`
     suffices_by simp[] >>
   irule frame_at_same >> simp[] >> rpt strip_tac >>
   `fb + n2w (40 * i + 8 * j) = fcell fb i j` by simp[fcell_def] >> pop_assum SUBST1_TAC >> `i < d` by decide_tac >>
   qunabbrev_tac `MM` >>
   map_every (fn c => fne `LENGTH (t' : frame list)` c `i` `j`) [`0`, `1`, `2`, `3`, `4`] >>
   fs[combinTheory.APPLY_UPDATE_THM]);
val _ = e (rw[] >> simp[EL_APPEND2] >> rw[frame_at_cells] >>
   map_every (fn a => map_every (fn c => fne `LENGTH (t' : frame list)` a `LENGTH (t' : frame list)` c) [`0`, `1`, `2`, `3`, `4`])
     [`0`, `1`, `2`, `3`, `4`] >>
   qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, bound_def]);
val _ = e (`fcell fb (LENGTH t') 0 + 8w = fcell fb (LENGTH t') 1 /\ fcell fb (LENGTH t') 0 + 16w = fcell fb (LENGTH t') 2 /\
    fcell fb (LENGTH t') 0 + 24w = fcell fb (LENGTH t') 3 /\ fcell fb (LENGTH t') 0 + 32w = fcell fb (LENGTH t') 4`
     by (REWRITE_TAC [fcell_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss []));
val _ = e (simp[frame_at_def] >> fs[combinTheory.APPLY_UPDATE_THM]);
val _ = e (qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (CONJUNCT1 kstep_cdepth)) >>
   `cdepth th.cont <= d` by metis_tac[thr_at_def] >> rfs[]);
val _ = e (qunabbrev_tac `MM` >> fs[combinTheory.APPLY_UPDATE_THM, ADD1]);
val _ = e (`EVERY (frame_ok nr) th.cont` by metis_tac[thr_at_def] >>
   qpat_assum `kstep env th = ALocal _` (mp_tac o MATCH_MP (el 1 (CONJUNCTS (UNDISCH kstep_frame_ok)))) >> simp[]);
val _ = e (qexistsl_tac [`t.memory`, `rd`, `th`] >> simp[] >> rpt strip_tac >> qpat_assum `!x. ~tcell rg nr fb d spa x ==> _` irule >>
   strip_tac >> qpat_assum `!x. tcell rg nr fb d spa x ==> _` drule >> fs[]);
val _ = e (irule mem_at_tcells >> metis_tac[]);

val step_correct = save_thm ("step_correct", top_thm ());
val _ = drop ();

