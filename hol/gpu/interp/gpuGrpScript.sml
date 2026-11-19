(* A workgroup in the interpreter's memory: every thread's registers, frames and count at its place, the control block saying which
   workgroup is being run, and where everything is. visit is proved against tvisit: one thread's turn in a sweep. *)
Theory gpuGrp
Ancestors
  panSem panLang gpuProg gpuMachine gpuSched gpuSweep gpuRep gpuEv gpuThr gpuStep gpuSeg
Libs
  preamble wordsLib gpuTacsLib

(* A thread's own cells hold th: registers from rg, the d-frame stack from fb, its count at spa. *)
Definition tst_at_def:
  tst_at (M : word64 -> 64 word_lab) dm ro nr d rg fb spa th <=>
    regs_at M dm rg nr th.regs /\ spa IN dm /\ M spa = Word (n2w (LENGTH th.cont)) /\ cdepth th.cont <= d /\ 40 * d < 2 ** 64 /\
    (!i j. i < d /\ j < 5 ==> fb + n2w (40 * i + 8 * j) IN dm) /\
    (!i. i < LENGTH th.cont ==> frame_at M ro (fb + n2w (40 * i)) (EL i (REVERSE th.cont))) /\
    EVERY (frame_ok nr) th.cont
End

(* Where thread j of the workgroup keeps its registers, frames and count. *)
Definition trg_def:
  trg RB nr j = RB + n2w (8 * (nr * j)) : word64
End

Definition tfb_def:
  tfb FB d j = FB + n2w (40 * (d * j)) : word64
End

Definition tsp_def:
  tsp SB j = SB + n2w (8 * j) : word64
End

(* Workgroup g being run: the control block's shape and bases, and every thread of it at its place. *)
Definition grp_at_def:
  grp_at (M : word64 -> 64 word_lab) dm ro k env nr d RB FB SB g (ls : num -> thread) <=>
    (!c. c < 25 ==> k + n2w (8 * c) IN dm) /\
    M k = Word RB /\ M (k + 8w) = Word (n2w nr) /\ M (k + 16w) = Word FB /\ M (k + 24w) = Word SB /\
    M (k + 32w) = Word (n2w d) /\ M (k + 96w) = Word (n2w env.gs) /\ M (k + 104w) = Word (n2w env.ngroups) /\
    M (k + 144w) = Word (w2w (n2w env.gs : word32)) /\ M (k + 152w) = Word (w2w (n2w env.ngroups : word32)) /\
    M (k + 176w) = Word (n2w g) /\ 0 < env.gs /\
    !j. j < env.gs ==> tst_at M dm ro nr d (trg RB nr j) (tfb FB d j) (tsp SB j) (ls (g * env.gs + j)) /\
                       (ls (g * env.gs + j)).tid = g * env.gs + j
End

(* The control cells visit writes: the thread's registers, ids, frames and count. *)
Definition vcell_def:
  vcell k x <=> x = k + 112w \/ x = k + 120w \/ x = k + 128w \/ x = k + 136w \/ x = k + 160w \/ x = k + 168w
End

(* Every thread of the workgroup laid out as a step needs, the threads' cells apart from each other, and the cells visit writes apart
   from the kernel, the buffer table and the bounds. *)
Definition glayout_def:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB <=>
    (!j. j < env.gs ==> layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)) /\
    (!i j x. i < env.gs /\ j < env.gs /\ i <> j /\ tcell (trg RB nr i) nr (tfb FB d i) d (tsp SB i) x ==>
             ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
    (!x. vcell k x ==> ~(x IN ro) /\ (!b. b < LENGTH env.handles ==> x <> bt + n2w (16 * b) /\ x <> bt + n2w (16 * b + 8)) /\
                       (!b. b < LENGTH env.bounds ==> x <> bd + n2w (8 * b)))
End

(* ---- One thread's turn ---- *)

(* Thread th's turn, on its own with the memory: pass the barrier it waits at, if any, and step until it waits or finishes. *)
Definition tvisit_def:
  tvisit env n th m =
    case kstep env th of
      ABar x => tseg env n x m
    | _ => (case after (kstep env th) m of NONE => (th, m) | SOME (th', m') => tseg env n th' m')
End

Definition vclk_def:
  vclk env n th m =
    step_clock th + 40 +
    (case kstep env th of
       ABar x => segclk env n x m
     | _ => (case after (kstep env th) m of NONE => 0 | SOME (th', m') => segclk env n th' m'))
End

(* ---- From the workgroup to the thread being run, and back ---- *)

Theorem ctrl_rd:
  layout rd k ro env bt bd baddr w g rg nr fb d spa ==> !c. c < 25 ==> k + n2w (8 * c) IN rd
Proof
  rw[layout_def]
QED

Theorem vcell_rd:
  layout rd k ro env bt bd baddr w g rg nr fb d spa /\ vcell k x ==> x IN rd
Proof
  rw[vcell_def] >> drule ctrl_rd >> disch_then (fn th => map_every (fn c => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC c th)))
    [`14`, `15`, `16`, `17`, `20`, `21`]) >> fs[]
QED

(* A thread's own cells, the kernel aside, are all it reads. *)
Theorem tst_at_same:
  tst_at M dm ro nr d rg fb spa th /\ (!x. tcell rg nr fb d spa x ==> M' x = M x) /\ (!x. x IN ro ==> M' x = M x) ==>
  tst_at M' dm ro nr d rg fb spa th
Proof
  strip_tac >>
  `!r. r < nr ==> M' (rg + n2w (8 * r)) = M (rg + n2w (8 * r))`
    by (rw[] >> qpat_assum `!x. tcell _ _ _ _ _ x ==> _` irule >> fs[GSYM rcell_def, tcell_cells]) >>
  `!i j. i < d /\ j < 5 ==> M' (fb + n2w (40 * i + 8 * j)) = M (fb + n2w (40 * i + 8 * j))`
    by (rw[] >> qpat_assum `!x. tcell _ _ _ _ _ x ==> _` irule >> fs[GSYM fcell_def, tcell_cells]) >>
  `M' spa = M spa` by metis_tac[tcell_cells] >>
  fs[tst_at_def, regs_at_def] >> rpt strip_tac >> TRY (metis_tac[]) >>
  `i < d` by (`LENGTH th.cont <= cdepth th.cont` by rw[length_cdepth] >> decide_tac) >>
  `frame_at M' ro (fb + n2w (40 * i)) (EL i (REVERSE th.cont)) <=> frame_at M ro (fb + n2w (40 * i)) (EL i (REVERSE th.cont))`
    suffices_by metis_tac[] >>
  irule frame_at_same >> rw[]
QED

Theorem tid_ids:
  0 < gs /\ j < gs ==> (g * gs + j) MOD gs = j /\ (g * gs + j) DIV gs = g
Proof
  strip_tac >> conj_tac >- simp[MOD_MULT] >> irule DIV_UNIQUE >> qexists_tac `j` >> simp[]
QED

(* ---- What visit's stores to the control block leave ---- *)

Theorem vcell_tst:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ i < env.gs /\ (!x. ~vcell k x ==> M' x = M x) /\
  tst_at M dm ro nr d (trg RB nr i) (tfb FB d i) (tsp SB i) th ==>
  tst_at M' dm ro nr d (trg RB nr i) (tfb FB d i) (tsp SB i) th
Proof
  rw[glayout_def] >> irule tst_at_same >> qexists_tac `M` >> rw[] >> first_x_assum irule
  >- (strip_tac >> res_tac >> metis_tac[]) >>
  strip_tac >> `layout rd k ro env bt bd baddr w g (trg RB nr i) nr (tfb FB d i) d (tsp SB i)` by metis_tac[] >>
  metis_tac[vcell_rd, layout_def]
QED

Theorem vcell_mem:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ 0 < env.gs /\ (!x. ~vcell k x ==> M' x = M x) /\
  mem_at M dm k env bt baddr w g m ==> mem_at M' dm k env bt baddr w g m
Proof
  strip_tac >> `layout rd k ro env bt bd baddr w g (trg RB nr 0) nr (tfb FB d 0) d (tsp SB 0)` by fs[glayout_def] >>
  `M' (k + 48w) = M (k + 48w) /\ M' (k + 56w) = M (k + 56w) /\ M' (k + 64w) = M (k + 64w) /\ M' (k + 72w) = M (k + 72w)`
    by (rpt conj_tac >> first_x_assum irule >> rw[vcell_def, WORD_EQ_ADD_LCANCEL]) >>
  `!b. b < LENGTH env.handles ==> M' (bt + n2w (16 * b)) = M (bt + n2w (16 * b)) /\
                                  M' (bt + n2w (16 * b + 8)) = M (bt + n2w (16 * b + 8))`
    by (rw[] >> qpat_assum `!x. ~vcell k x ==> _` irule >> strip_tac >> fs[glayout_def] >> res_tac >> fs[]) >>
  `!a. vloc env g a ==> M' (addr baddr w a) = M (addr baddr w a)`
    by (rw[] >> qpat_assum `!x. ~vcell k x ==> _` irule >> strip_tac >> drule_all vcell_rd >> fs[layout_def]) >>
  fs[mem_at_def] >> rw[] >> metis_tac[]
QED

Theorem vcell_bounds:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ (!x. ~vcell k x ==> M' x = M x) /\
  bounds_at M dm k env bd ==> bounds_at M' dm k env bd
Proof
  rw[glayout_def, bounds_at_def] >>
  `~vcell k (k + 80w) /\ ~vcell k (k + 88w)` by rw[vcell_def, WORD_EQ_ADD_LCANCEL] >> fs[] >> rpt strip_tac >>
  metis_tac[]
QED

Theorem thr_tst:
  thr_at M dm ro k nr d env rg fb spa th ==> tst_at M dm ro nr d rg fb spa th
Proof
  rw[thr_at_def, ctx_at_def, tst_at_def] >> `rg' = rg` by (qpat_x_assum `M (k + 112w) = Word rg'` mp_tac >> fs[]) >> fs[]
QED

(* After thread j's turn: the workgroup, with thread j's new state, the rest as it was. *)
Theorem grp_update:
  grp_at M dm ro k env nr d RB FB SB g ls /\ glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ j < env.gs /\
  (!x. ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x /\ (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==>
       M' x = M x) /\
  tst_at M' dm ro nr d (trg RB nr j) (tfb FB d j) (tsp SB j) th' /\ th'.tid = g * env.gs + j ==>
  grp_at M' dm ro k env nr d RB FB SB g ((g * env.gs + j =+ th') ls)
Proof
  strip_tac >> `layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by fs[glayout_def] >>
  `!x. x IN rd /\ ~vcell k x ==> M' x = M x` by (rw[] >> first_x_assum irule >> fs[layout_def] >> metis_tac[]) >>
  `!c. c < 25 /\ ~vcell k (k + n2w (8 * c)) ==> M' (k + n2w (8 * c)) = M (k + n2w (8 * c))` by metis_tac[layout_def] >>
  `M' k = M k /\ M' (k + 8w) = M (k + 8w) /\ M' (k + 16w) = M (k + 16w) /\ M' (k + 24w) = M (k + 24w) /\
   M' (k + 32w) = M (k + 32w) /\ M' (k + 96w) = M (k + 96w) /\ M' (k + 104w) = M (k + 104w) /\
   M' (k + 144w) = M (k + 144w) /\ M' (k + 152w) = M (k + 152w) /\ M' (k + 176w) = M (k + 176w)`
    by (rpt conj_tac >| map (fn c => qpat_x_assum `!c. c < 25 /\ _ ==> _` (qspec_then c mp_tac) >>
                                    simp[vcell_def, WORD_EQ_ADD_LCANCEL])
                           [`0`, `1`, `2`, `3`, `4`, `12`, `13`, `18`, `19`, `22`]) >>
  fs[grp_at_def] >> rpt strip_tac >> Cases_on `j' = j` >> fs[combinTheory.APPLY_UPDATE_THM] >>
  irule tst_at_same >> qexists_tac `M` >> rw[]
  >- (qpat_x_assum `!x. ~tcell _ _ _ _ _ x /\ _ ==> _` irule >>
      `x IN rd` by fs[layout_def, SUBSET_DEF] >>
      qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def]) >>
      qpat_assum `glayout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [glayout_def]) >>
      rpt conj_tac >> rpt strip_tac >> rw[] >> res_tac >> fs[]) >>
  qpat_x_assum `!x. ~tcell _ _ _ _ _ x /\ _ ==> _` irule >>
  qpat_assum `glayout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [glayout_def]) >>
  `layout rd k ro env bt bd baddr w g (trg RB nr j') nr (tfb FB d j') d (tsp SB j')` by res_tac >>
  `x NOTIN rd /\ !a. vloc env g a ==> x <> addr baddr w a` by metis_tac[layout_def] >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> TRY (res_tac >> fs[] >> NO_TAC) >> imp_res_tac vcell_rd >> fs[]
QED

(* Stores to the cells visit writes leave the workgroup as it is. *)
Theorem grp_vcells:
  grp_at M dm ro k env nr d RB FB SB g ls /\ glayout rd k ro env bt bd baddr w g RB nr FB d SB /\
  (!x. ~vcell k x ==> M' x = M x) ==> grp_at M' dm ro k env nr d RB FB SB g ls
Proof
  strip_tac >>
  `M' k = M k /\ M' (k + 8w) = M (k + 8w) /\ M' (k + 16w) = M (k + 16w) /\ M' (k + 24w) = M (k + 24w) /\
   M' (k + 32w) = M (k + 32w) /\ M' (k + 96w) = M (k + 96w) /\ M' (k + 104w) = M (k + 104w) /\
   M' (k + 144w) = M (k + 144w) /\ M' (k + 152w) = M (k + 152w) /\ M' (k + 176w) = M (k + 176w)`
    by (rpt conj_tac >> first_x_assum irule >> simp[vcell_def, WORD_EQ_ADD_LCANCEL] >>
        once_rewrite_tac [EQ_SYM_EQ] >> simp[WORD_ADD_INV_0_EQ]) >>
  fs[grp_at_def] >> rpt strip_tac >> irule vcell_tst >> metis_tac[]
QED

Theorem mask_n2w:
  0xFFFFFFFFw && (n2w x : word64) = w2w (n2w x : word32)
Proof
  simp[w2w_n2w, bitTheory.BITS_ZERO3] >>
  `(0xFFFFFFFFw : word64) = n2w (2 ** 32 - 1)` by simp[] >> pop_assum SUBST1_TAC >>
  once_rewrite_tac [WORD_AND_COMM] >> rewrite_tac[WORD_AND_EXP_SUB1] >> simp[]
QED

val ss = [panSemTheory.eval_def, mem_load_def, mem_store_def, mem_stores_def, flatten_def, set_var_def, shl3,
          word_mul_n2w, word_add_n2w, mask_n2w] @ run_ss;

(* visit: thread j of the workgroup takes its turn, as tvisit says, and the rest of the workgroup is as it was.
   The proof is replayed through the goalstack, as step_correct's is. *)
open proofManagerLib;
val _ = g `grp_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k env nr d RB FB SB g ls /\
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ bounds_at t.memory t.memaddrs k env bd /\
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ ro SUBSET t.memaddrs /\
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ j < env.gs /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («j», ValWord (n2w j)) /\
  trank env (ls (g * env.gs + j)) < n /\ vclk env n (ls (g * env.gs + j)) m <= t.clock ==>
  ?ck M'. evaluate (visit_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
          t.clock - vclk env n (ls (g * env.gs + j)) m <= ck /\ ck <= t.clock /\
          (!x. ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x /\ (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==>
               M' x = t.memory x) /\
          grp_at M' t.memaddrs ro k env nr d RB FB SB g
            ((g * env.gs + j =+ FST (tvisit env n (ls (g * env.gs + j)) m)) ls) /\
          mem_at M' t.memaddrs k env bt baddr w g (SND (tvisit env n (ls (g * env.gs + j)) m)) /\
          after (kstep env (FST (tvisit env n (ls (g * env.gs + j)) m))) (SND (tvisit env n (ls (g * env.gs + j)) m)) = NONE`;
val _ = e (strip_tac >> qpat_assum `grp_at _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [grp_at_def]) >>
   map_every (fn c => qpat_assum `!c. c < 25 ==> _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c))
     [`0`, `1`, `2`, `3`, `4`, `12`, `13`, `14`, `15`, `16`, `17`, `18`, `19`, `20`, `21`, `22`] >>
   simp[visit_body_def] >> fs (ss @ [combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL]));
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (DecCall «r» One «step» _ _, t1)` >>
   `!x. ~vcell k x ==> t1.memory x = t.memory x` by (simp[Abbr `t1`, vcell_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[]) >>
   `layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by fs[glayout_def] >>
   `tst_at t1.memory t.memaddrs ro nr d (trg RB nr j) (tfb FB d j) (tsp SB j) (ls (j + g * env.gs))`
     by (irule vcell_tst >> metis_tac[]) >>
   `mem_at t1.memory t.memaddrs k env bt baddr w g m` by (irule vcell_mem >> metis_tac[]) >>
   `bounds_at t1.memory t.memaddrs k env bd` by (irule vcell_bounds >> metis_tac[]));
val _ = e (`(ls (j + g * env.gs)).tid = j + g * env.gs` by (first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
   `(j + g * env.gs) MOD env.gs = j /\ (j + g * env.gs) DIV env.gs = g` by metis_tac[tid_ids, ADD_COMM]);
val _ = e (sg `thr_at t1.memory t.memaddrs ro k nr d env (trg RB nr j) (tfb FB d j) (tsp SB j) (ls (j + g * env.gs))`);
val _ = e (fs[thr_at_def, ctx_at_def, tst_at_def] >> qunabbrev_tac `t1` >>
   simp[combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL, trg_def, tfb_def, tsp_def]);
val _ = e (fs[trg_def, tst_at_def] >> `8 * (nr * j) = 8 * (j * nr)` by simp[] >> fs[]);
val tseg_tid = prove(``!n th m. (FST (tseg env n th m)).tid = th.tid``,
  Induct >> rw[tseg_def] >> CASE_TAC >> fs[] >> PairCases_on `x` >> fs[] >> metis_tac[after_tid]);
val _ = e (qspecl_then [`t1`, `Var Local «k»`, `trg RB nr j`, `tfb FB d j`, `tsp SB j`, `ls (j + g * env.gs)`] mp_tac
     (Q.GENL [`t`, `e1`, `rg`, `fb`, `spa`, `th`] call_step) >>
   impl_tac >- (simp[Abbr `t1`] >> fs (ss @ [vclk_def])) >>
   strip_tac >> qpat_x_assum `!rt p1. _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[Abbr `t1`] >> fs ss >>
   Cases_on `after (kstep env (ls (j + g * env.gs))) m`);
val _ = e (Cases_on `kstep env (ls (j + g * env.gs))` >> fs[after_def, scode_def]);
val _ = e (fs (ss @ [combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL]));
val _ = e (qexistsl_tac [`ck`, `M'`] >> `tvisit env n (ls (j + g * env.gs)) m = (ls (j + g * env.gs), m)` by simp[tvisit_def, after_def] >>
   fs[vclk_def, after_def] >> rpt conj_tac);
val _ = e (rw[combinTheory.APPLY_UPDATE_THM] >> fs[vcell_def]);
val _ = e (`ls⦇j + g * env.gs ↦ ls (j + g * env.gs)⦈ = ls` by simp[combinTheory.UPDATE_APPLY_IMP_ID] >> fs[] >>
   irule grp_vcells);
val _ = e (conj_tac >- (qexists_tac `t.memory` >> fs[combinTheory.UPDATE_APPLY_IMP_ID] >> rw[combinTheory.APPLY_UPDATE_THM] >> fs[vcell_def]) >>
   metis_tac[]);
val kbar = prove(``kstep env th = ABar x ==> ?c. th.cont = Run Barrier :: c /\ x = th with cont := c``,
  simp[kstep_def] >> Cases_on `th.cont` >> simp[] >> Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> simp[]) >> rw[]);
val _ = e (drule kbar >> strip_tac >> fs[] >> qpat_x_assum `M' = _` SUBST_ALL_TAC >>
   `tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) (tsp SB j)` by rw[tcell_cells] >>
   `tsp SB j NOTIN rd` by metis_tac[layout_def] >>
   `!x. vcell k x ==> x <> tsp SB j` by (rpt strip_tac >> imp_res_tac vcell_rd >> rw[] >> fs[]) >>
   `k + 112w <> tsp SB j /\ k + 120w <> tsp SB j /\ k + 128w <> tsp SB j /\ k + 136w <> tsp SB j /\
    k + 160w <> tsp SB j /\ k + 168w <> tsp SB j` by (rpt conj_tac >> first_x_assum irule >> simp[vcell_def]) >>
   `tsp SB j IN t.memaddrs` by fs[tst_at_def] >> fs[tsp_def] >>
   fs (ss @ [combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL, tst_at_def]));
val dec1 = prove(``!x. n2w (SUC x) + -1w = (n2w x : word64)``, rw[ADD1, GSYM word_add_n2w] >> simp[WORD_ADD_ASSOC]);
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (DecCall «z» One «seg» _ _, t3)` >>
   qmatch_asmsub_abbrev_tac `thr_at M1 t.memaddrs ro k nr d env (trg RB nr j) _ _ (ls (j + g * env.gs))` >>
   `t3.memory = (SB + n2w (8 * j) =+ Word (n2w (LENGTH c))) M1` by simp[Abbr `t3`, Abbr `M1`, dec1]);
val _ = e (qpat_assum `layout _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP layout_apart));
val _ = e (sg `thr_at t3.memory t.memaddrs ro k nr d env (trg RB nr j) (tfb FB d j) (SB + n2w (8 * j))
      ((ls (j + g * env.gs)) with <|cont := c; regs := (ls (j + g * env.gs)).regs|>)`);
val _ = e (irule thr_pop);
val _ = e (`!c. c < 25 ==> k + n2w (8 * c) IN rd` by metis_tac[ctrl_rd] >>
   `ro SUBSET rd` by fs[layout_def] >>
   asm_rewrite_tac[] >> simp[combinTheory.APPLY_UPDATE_THM] >> rpt conj_tac);
val _ = e (rpt strip_tac >> qpat_assum `regs_at M1 _ (trg RB nr j) _ _` (mp_tac o REWRITE_RULE[regs_at_def]) >>
   strip_tac >> pop_assum (qspec_then `r` mp_tac) >> REWRITE_TAC[rcell_def] >> asm_rewrite_tac[] >> strip_tac);
val _ = e (qexistsl_tac [`M1`, `rd`] >> asm_rewrite_tac[] >> rpt conj_tac >> rpt strip_tac
   >- (`SB + n2w (8 * j) <> x` by (strip_tac >> fs[]) >> asm_rewrite_tac[])
   >- (`LENGTH c <= d` by (qspec_then `c` mp_tac length_cdepth >> fs[cdepth_def]) >>
       `i < d` by decide_tac >> res_tac >> asm_rewrite_tac[]));
val _ = e (`ls (j + g * env.gs) with <|cont := c; regs := (ls (j + g * env.gs)).regs|> = a`
     by simp[gpuMachineTheory.thread_component_equality] >>
   pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
   `!x. ~tcell (trg RB nr j) nr (tfb FB d j) d (SB + n2w (8 * j)) x ==> t3.memory x = M1 x`
     by (rw[combinTheory.APPLY_UPDATE_THM] >> fs[]) >>
   `mem_at t3.memory t.memaddrs k env bt baddr w g m` by (irule mem_at_tcells >> metis_tac[]) >>
   `bounds_at t3.memory t.memaddrs k env bd` by (irule bounds_at_same >> metis_tac[]));
val _ = e (`trank env a < trank env (ls (j + g * env.gs))` by metis_tac[gpuSchedTheory.kstep_ranked, gpuSchedTheory.ranked_def] >>
   `a.tid = (ls (j + g * env.gs)).tid` by simp[] >>
   qspecl_then [`t3`, `Var Local «k»`, `trg RB nr j`, `tfb FB d j`, `SB + n2w (8 * j)`, `a`, `m`, `n`] mp_tac
     (Q.GENL [`t`, `e1`, `rg`, `fb`, `spa`, `th`, `m`, `n`] call_seg) >>
   `t3.memaddrs = t.memaddrs /\ t3.code = t.code /\ t3.clock = ck /\ FLOOKUP t3.locals «k» = SOME (ValWord k)`
     by simp[Abbr `t3`, FLOOKUP_UPDATE] >>
   impl_tac);
val _ = e (qpat_assum `t3.memaddrs = _` (fn a => qpat_assum `t3.code = _` (fn b => qpat_assum `t3.clock = _` (fn c =>
     qpat_assum `FLOOKUP t3.locals _ = _` (fn d => REWRITE_TAC [a, b, c, d, panSemTheory.eval_def])))) >>
   rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
   >- fs[]
   >- decide_tac
   >- (qpat_x_assum `vclk _ _ _ _ <= _` mp_tac >> asm_simp_tac std_ss [vclk_def] >> fs[]));
val _ = e (strip_tac);
val _ = e (pop_assum (fn th => REWRITE_TAC [th]) >>
   `tvisit env n (ls (j + g * env.gs)) m = tseg env n a m` by simp[tvisit_def] >>
   `vclk env n (ls (j + g * env.gs)) m = step_clock (ls (j + g * env.gs)) + 40 + segclk env n a m`
     by simp[vclk_def] >>
   asm_rewrite_tac[] >>
   simp ([Abbr `t3`, set_var_def, res_var_def, FLOOKUP_UPDATE] @ gpuTacsLib.run_ss) >>
   qexistsl_tac [`ck'`, `M'`] >> simp[state_component_equality]);
val _ = e (qpat_x_assum `a = _` SUBST_ALL_TAC >> rpt conj_tac);
val _ = e (fs[] >> decide_tac);
val _ = e (rpt strip_tac >> qpat_x_assum `!x. ~vcell k x ==> _` (qspec_then `x` mp_tac) >>
   simp[Abbr `M1`, combinTheory.APPLY_UPDATE_THM]);
val _ = e (`j + g * env.gs = g * env.gs + j` by decide_tac >> pop_assum SUBST1_TAC >>
   qpat_x_assum `thr_at M' _ _ _ _ _ _ _ _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   irule grp_update >> simp[tsp_def]);
val _ = e (conj_tac >- simp[tseg_tid] >>
   conj_tac >- (irule thr_tst >> metis_tac[]) >>
   qexistsl_tac [`t.memory`, `baddr`, `bd`, `bt`, `rd`, `w`] >> asm_rewrite_tac[] >>
   rpt strip_tac >> qpat_x_assum `!x. ~vcell k x ==> _` (qspec_then `x` mp_tac) >>
   qpat_x_assum `!x. _ /\ _ ==> M' x = _` (qspec_then `x` mp_tac) >>
   simp[Abbr `M1`, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[]);
val _ = e (qpat_x_assum `mem_at M' _ _ _ _ _ _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >> first_assum ACCEPT_TAC);
val _ = e (first_assum ACCEPT_TAC);
val _ = e (`scode (kstep env (ls (j + g * env.gs))) = 2w` by metis_tac[after_scode, optionTheory.NOT_SOME_NONE] >>
   PairCases_on `x` >> fs[] >>
   fs (ss @ [combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL]));
val vclk_some = prove(``after (kstep env th) m = SOME (th', m') ==>
    vclk env n th m = step_clock th + 40 + segclk env n th' m' /\ tvisit env n th m = tseg env n th' m'``,
  rw[vclk_def, tvisit_def] >> Cases_on `kstep env th` >> fs[after_def]);
val _ = e (drule_then (qspec_then `n` strip_assume_tac) vclk_some >>
   drule after_rank >> drule after_tid >> rpt strip_tac >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «z» One «seg» _ _, t3)` >>
   `t3.memaddrs = t.memaddrs /\ t3.code = t.code /\ t3.clock = ck /\ t3.memory = M' /\ FLOOKUP t3.locals «k» = SOME (ValWord k)`
     by simp[Abbr `t3`, FLOOKUP_UPDATE] >>
   sg `bounds_at M' t.memaddrs k env bd`);
val _ = e (qmatch_asmsub_abbrev_tac `thr_at M1 _ _ _ _ _ _ (trg RB nr j) _ _ (ls _)` >>
   irule bounds_at_same >>
   qexistsl_tac [`M1`, `baddr`, `bt`, `d`, `tfb FB d j`, `g`, `nr`, `rd`, `trg RB nr j`, `ro`, `tsp SB j`, `w`] >>
   asm_rewrite_tac[] >> rpt strip_tac >> res_tac >> asm_rewrite_tac[] >> simp[Abbr `M1`, combinTheory.APPLY_UPDATE_THM]);
val _ = e (qspecl_then [`t3`, `Var Local «k»`, `trg RB nr j`, `tfb FB d j`, `tsp SB j`, `x0`, `x1`, `n`] mp_tac
     (Q.GENL [`t`, `e1`, `rg`, `fb`, `spa`, `th`, `m`, `n`] call_seg) >>
   impl_tac
   >- (qpat_assum `t3.memaddrs = _` (fn a => qpat_assum `t3.code = _` (fn b => qpat_assum `t3.clock = _` (fn c =>
         qpat_assum `t3.memory = _` (fn e => qpat_assum `FLOOKUP t3.locals _ = _` (fn d =>
         REWRITE_TAC [a, b, c, d, e, panSemTheory.eval_def]))))) >>
       rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[]) >>
   strip_tac >> pop_assum (fn th => REWRITE_TAC [th]));
val _ = e (asm_rewrite_tac[] >>
   simp ([Abbr `t3`, set_var_def, res_var_def, FLOOKUP_UPDATE] @ gpuTacsLib.run_ss) >>
   qexistsl_tac [`ck'`, `M''`] >> simp[state_component_equality] >> rpt conj_tac);
val _ = e (`j + g * env.gs = g * env.gs + j` by decide_tac >> pop_assum SUBST1_TAC);
val _ = e (qpat_x_assum `thr_at M'' _ _ _ _ _ _ _ _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >> irule grp_update);
val _ = e (conj_tac >- first_assum ACCEPT_TAC >>
   conj_tac >- (`x0.tid = (ls (j + g * env.gs)).tid` by simp[] >> simp[tseg_tid]) >>
   conj_tac >- (irule thr_tst >> metis_tac[]) >>
   qexistsl_tac [`t.memory`, `baddr`, `bd`, `bt`, `rd`, `w`] >> asm_rewrite_tac[] >>
   rpt strip_tac >> qpat_x_assum `!x. ~vcell k x ==> _` (qspec_then `x` mp_tac) >>
   qpat_x_assum `!x. _ /\ _ ==> M' x = _` (qspec_then `x` mp_tac) >>
   qpat_x_assum `!x. _ /\ _ ==> M'' x = _` (qspec_then `x` mp_tac) >> simp[]);
val _ = e (qpat_x_assum `mem_at M'' _ _ _ _ _ _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >> first_assum ACCEPT_TAC);
val visit_correct = save_thm ("visit_correct", top_thm ());
val _ = drop ();
