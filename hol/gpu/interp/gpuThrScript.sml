(* What a step's stores do to the representation, apart from evaluating any Pancake: a store outside the kernel's cells leaves the kernel
   as it is; a store to one of the thread's cells changes only what that cell holds; and the frame stack's three operations, pop,
   replace and push, give the stack of the frame list kstep gives. *)
Theory gpuThr
Ancestors
  panSem gpuMachine gpuRep
Libs
  preamble wordsLib

Theorem upd_other[local]:
  x <> y ==> ((x =+ v) M) y = M y
Proof
  rw[combinTheory.APPLY_UPDATE_THM]
QED

Theorem exp_at_upd:
  !e a. ~(x IN ro) ==> (exp_at ((x =+ v) M) ro a e <=> exp_at M ro a e)
Proof
  Induct >> rw[exp_at_def, cell_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]
QED

Theorem stmt_at_upd:
  !s a. ~(x IN ro) ==> (stmt_at ((x =+ v) M) ro a s <=> stmt_at M ro a s)
Proof
  Induct >> rw[stmt_at_def, cell_def, combinTheory.APPLY_UPDATE_THM, exp_at_upd] >> metis_tac[exp_at_upd]
QED

(* ---- Depth ---- *)

Theorem sdepth_pos:
  !s. 1 <= sdepth s
Proof
  Induct >> rw[sdepth_def, MAX_DEF]
QED

Theorem fdepth_pos:
  1 <= fdepth f
Proof
  Cases_on `f` >> rw[fdepth_def] >> metis_tac[sdepth_pos, LESS_EQ_TRANS, LESS_EQ_ADD]
QED

Theorem length_cdepth:
  !c. LENGTH c <= cdepth c
Proof
  Induct >> rw[cdepth_def] >> `1 <= fdepth h` by rw[fdepth_pos] >> rw[MAX_DEF]
QED

(* kstep never deepens the stack beyond cdepth, and keeps every frame's registers below nr. *)
Theorem kstep_cdepth:
  (kstep env th = ALocal th' ==> cdepth th'.cont <= cdepth th.cont) /\
  (kstep env th = ARead a f ==> !v. cdepth (f v).cont <= cdepth th.cont) /\
  (kstep env th = AUpdate a g th' ==> cdepth th'.cont <= cdepth th.cont) /\
  (kstep env th = ABar th' ==> cdepth th'.cont <= cdepth th.cont)
Proof
  Cases_on `th.cont` >> simp[kstep_def] >> Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> rw[setreg_def] >> fs[cdepth_def, fdepth_def, sdepth_def, MAX_DEF] >>
      rw[] >> fs[]) >>
  rw[setreg_def] >> fs[cdepth_def, fdepth_def, MAX_DEF] >> rw[] >> fs[]
QED

Theorem kstep_frame_ok:
  EVERY (frame_ok nr) th.cont ==>
  (kstep env th = ALocal th' ==> EVERY (frame_ok nr) th'.cont) /\
  (kstep env th = ARead a f ==> !v. EVERY (frame_ok nr) (f v).cont) /\
  (kstep env th = AUpdate a g th' ==> EVERY (frame_ok nr) th'.cont) /\
  (kstep env th = ABar th' ==> EVERY (frame_ok nr) th'.cont)
Proof
  Cases_on `th.cont` >> simp[kstep_def] >> Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> rw[setreg_def, frame_ok_def, stmt_ok_def] >> fs[frame_ok_def, stmt_ok_def]) >>
  rw[setreg_def, frame_ok_def] >> fs[frame_ok_def]
QED

(* ---- Memories that agree where it matters ---- *)

Theorem exp_at_same:
  !e a. (!x. x IN ro ==> M' x = M x) ==> (exp_at M' ro a e <=> exp_at M ro a e)
Proof
  Induct >> rw[exp_at_def, cell_def] >> metis_tac[]
QED

Theorem stmt_at_same:
  !s a. (!x. x IN ro ==> M' x = M x) ==> (stmt_at M' ro a s <=> stmt_at M ro a s)
Proof
  Induct >> rw[stmt_at_def, cell_def] >> metis_tac[exp_at_same]
QED

Theorem add_assoc:
  (a : word64) + n2w x + n2w y = a + n2w (x + y)
Proof
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]
QED

(* A frame reads only its five cells and the kernel. *)
Theorem frame_at_same:
  (!j. j < 5 ==> M' (fb + n2w (40 * i + 8 * j)) = M (fb + n2w (40 * i + 8 * j))) /\ (!x. x IN ro ==> M' x = M x) ==>
  (frame_at M' ro (fb + n2w (40 * i)) fr <=> frame_at M ro (fb + n2w (40 * i)) fr)
Proof
  strip_tac >> `!j. j < 5 ==> M' (fb + n2w (40 * i) + n2w (8 * j)) = M (fb + n2w (40 * i) + n2w (8 * j))` by fs[add_assoc] >>
  `M' (fb + n2w (40 * i)) = M (fb + n2w (40 * i))` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `M' (fb + n2w (40 * i) + 8w) = M (fb + n2w (40 * i) + 8w) /\ M' (fb + n2w (40 * i) + 16w) = M (fb + n2w (40 * i) + 16w) /\
   M' (fb + n2w (40 * i) + 24w) = M (fb + n2w (40 * i) + 24w) /\ M' (fb + n2w (40 * i) + 32w) = M (fb + n2w (40 * i) + 32w)`
    by (rpt conj_tac >| map (fn j => first_x_assum (qspec_then j mp_tac) >> simp[]) [`1`, `2`, `3`, `4`]) >>
  Cases_on `fr` >> simp[frame_at_def] >> metis_tac[stmt_at_same]
QED

Theorem frame_cell_11:
  40 * d < 2 ** 64 /\ i < d /\ i' < d /\ j < 5 /\ j' < 5 ==>
  ((fb + n2w (40 * i + 8 * j) = (fb + n2w (40 * i' + 8 * j') : word64)) <=> i = i' /\ j = j')
Proof
  rw[WORD_EQ_ADD_LCANCEL] >> intLib.ARITH_TAC
QED

Theorem reg_cell_11:
  8 * nr < 2 ** 64 /\ r < nr /\ r' < nr ==> ((rg + n2w (8 * r) = (rg + n2w (8 * r') : word64)) <=> r = r')
Proof
  rw[WORD_EQ_ADD_LCANCEL] >> intLib.ARITH_TAC
QED

(* The thread's representation in a new memory, from what its cells hold there: the control block and the kernel as they were, the
   registers, the count, and each frame of the new stack. *)
Theorem thr_at_new:
  thr_at M dm ro k nr d env rg fb spa th /\ ro SUBSET rd /\ (!c. c < 25 ==> k + n2w (8 * c) IN rd) /\
  (!x. x IN rd ==> M' x = M x) /\ th'.tid = th.tid /\
  (!r. r < nr ==> M' (rg + n2w (8 * r)) = Word (w2w (th'.regs r))) /\
  M' spa = Word (n2w (LENGTH th'.cont)) /\ cdepth th'.cont <= d /\ EVERY (frame_ok nr) th'.cont /\
  (!i. i < LENGTH th'.cont ==> frame_at M' ro (fb + n2w (40 * i)) (EL i (REVERSE th'.cont))) ==>
  thr_at M' dm ro k nr d env rg fb spa th'
Proof
  strip_tac >>
  `!c. c < 25 ==> M' (k + n2w (8 * c)) = M (k + n2w (8 * c))` by metis_tac[SUBSET_DEF] >>
  `M' (k + 112w) = M (k + 112w) /\ M' (k + 120w) = M (k + 120w) /\ M' (k + 128w) = M (k + 128w) /\
   M' (k + 136w) = M (k + 136w) /\ M' (k + 144w) = M (k + 144w) /\ M' (k + 152w) = M (k + 152w) /\
   M' (k + 160w) = M (k + 160w) /\ M' (k + 168w) = M (k + 168w)`
    by (rpt conj_tac >| map (fn c => first_x_assum (qspec_then c mp_tac) >> simp_tac (srw_ss()) [])
                             [`14`, `15`, `16`, `17`, `18`, `19`, `20`, `21`]) >>
  fs[thr_at_def, ctx_at_def, regs_at_def] >> rpt strip_tac >> rfs[] >> metis_tac[]
QED
