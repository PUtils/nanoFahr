(* Loops whose fuel and bounds can be settled on entry (docs/design/translator.md, "Optimisations, NTL to NTL", items 3 and 4).

   A loop here is a chain of pcs from its head h: straight-line instructions (li, mov, ext, the ALU, loads and stores), each falling
   through to the next pc, or jmps, and at the end a bnz c back to h, which falls through to the exit. Run instruction by instruction it
   charges each instruction's fuel and checks each access. When on entry the fuel covers T whole trips and every access of every trip is
   in bounds, the T trips are the instructions' effects alone, T times, with the fuel less T times the trip's cost: loop_run. So a
   backend may test that once at the head and run the loop with no charge and no check inside, keeping the instruction-by-instruction
   loop as the fallback, and the state a run stops in, out of fuel or trapped, is still the one run gives.

   Everything is stated against run and the program p, with no backend in it, so any backend can use it. *)
Theory ntlLoop
Ancestors
  arithmetic list rich_list alist pair words machine
Libs
  wordsLib

(* ---- The effect of one instruction, with no fuel, pc or check ---- *)

Definition straight_def:
  straight (Li _ _) = T /\ straight (Mov _ _) = T /\ straight (Ext _ _ _) = T /\ straight (Alu _ _ _ _) = T /\
  straight (Load _ _ _ _) = T /\ straight (Store _ _ _ _) = T /\ straight _ = F
End

Definition eff_def:
  eff (r : num -> word64, m : num -> word8) ins =
    case ins of
    | Li a imm => (set_reg r a (sw2sw imm), m)
    | Mov a b => (set_reg r a (r b), m)
    | Ext f a b => (set_reg r a (ext_eval f (r b)), m)
    | Alu f a b c => (set_reg r a (alu_eval f (r b) (r c)), m)
    | Load wd a b imm => (set_reg r a (load_le m (w2n (r b + sw2sw imm)) (width_bytes wd)), m)
    | Store wd a b imm => (r, mem_write m (w2n (r b + sw2sw imm)) (width_bytes wd) (r a))
    | _ => (r, m)
End

(* Whether its access, if it has one, is in bounds. *)
Definition acc_ok_def:
  acc_ok p (r : num -> word64, m : num -> word8) ins =
    case ins of
    | Load wd a b imm => in_bounds p (w2n (r b + sw2sw imm)) (width_bytes wd)
    | Store wd a b imm => in_bounds p (w2n (r b + sw2sw imm)) (width_bytes wd)
    | _ => T
End

(* ---- A trip ---- *)

(* The pcs of a trip from its head h, each to the next, the last a bnz c to h with the exit after it inside the code. *)
Definition chain_def:
  chain p [] h c = F /\
  chain p [q] h c = (q < p.code_len /\ fetch p q = SOME (Bnz c h) /\ q + 1 < p.code_len /\ h < p.code_len) /\
  chain p (q :: q' :: qs) h c =
    (q < p.code_len /\
     ?ins. fetch p q = SOME ins /\ ((straight ins /\ q' = q + 1) \/ ins = Jmp q') /\ chain p (q' :: qs) h c)
End

Definition ins_at_def:
  ins_at p q = case fetch p q of SOME ins => ins | NONE => Halt 0
End

(* The trip's effect, and whether all its accesses are in bounds, from registers and memory rm. *)
Definition trip_def:
  trip p [] rm = rm /\
  trip p (q :: qs) rm = trip p qs (eff rm (ins_at p q))
End

Definition trip_ok_def:
  trip_ok p [] rm = T /\
  trip_ok p (q :: qs) rm = (acc_ok p rm (ins_at p q) /\ trip_ok p qs (eff rm (ins_at p q)))
End

Definition trip_cost_def:
  trip_cost p qs = SUM (MAP (step_cost p) qs)
End

(* ---- One trip is the run of its instructions ---- *)

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  Induct >> simp [run_def, ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp []
QED

Theorem run_one[local]:
  run fo host (SUC n) p s w = let (s', w') = step fo host p s w in run fo host n p s' w'
Proof
  simp [run_def]
QED

Theorem chain_hd:
  !qs. chain p qs h c ==> qs <> [] /\ HD qs < p.code_len
Proof
  Cases >> simp [chain_def] >> Cases_on `t` >> simp [chain_def] >> rw []
QED

(* One step of a trip, before its last. *)
Theorem chain_step:
  chain p (q :: q' :: qs) h c /\ s.stat = Running /\ s.pc = q /\ step_cost p q <= s.fuel /\
  acc_ok p (s.regs, s.mem) (ins_at p q) ==>
  step fo host p s w =
    (s with <| regs := FST (eff (s.regs, s.mem) (ins_at p q)) ; mem := SND (eff (s.regs, s.mem) (ins_at p q)) ;
               fuel := s.fuel - step_cost p q ; pc := q' |>, w)
Proof
  simp [Once chain_def] >> strip_tac >>
  `q' < p.code_len` by metis_tac [chain_hd, HD] >>
  gvs [ins_at_def, step_def, step_cost_def]
  >- (Cases_on `ins` >> gvs [straight_def, exec_def, eff_def, acc_ok_def, goto_def, LET_THM, state_component_equality]) >>
  simp [exec_def, eff_def, goto_def, state_component_equality]
QED

(* The last: the bnz. *)
Theorem chain_last_step:
  chain p [q] h c /\ s.stat = Running /\ s.pc = q /\ step_cost p q <= s.fuel ==>
  step fo host p s w = (s with <| fuel := s.fuel - step_cost p q ; pc := if s.regs c = 0w then q + 1 else h |>, w)
Proof
  simp [chain_def] >> strip_tac >> gvs [step_def, step_cost_def, exec_def] >>
  Cases_on `s.regs c = 0w` >> gvs [goto_def, state_component_equality]
QED

(* A trip from its first pc, run step by step, when the fuel covers it and every access is in bounds. *)
Theorem run_1[local]:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem chain_run:
  !qs s w. chain p qs h c /\ s.stat = Running /\ s.pc = HD qs /\ trip_cost p qs <= s.fuel /\ trip_ok p qs (s.regs, s.mem) ==>
    run fo host (LENGTH qs) p s w =
      (s with <| regs := FST (trip p qs (s.regs, s.mem)) ; mem := SND (trip p qs (s.regs, s.mem)) ;
                 fuel := s.fuel - trip_cost p qs ;
                 pc := if FST (trip p qs (s.regs, s.mem)) c = 0w then LAST qs + 1 else h |>, w)
Proof
  Induct >- simp [chain_def] >> qx_gen_tac `q` >> strip_tac >> Cases_on `qs`
  >- (rpt strip_tac >> fs [] >>
      `ins_at p q = Bnz c h` by fs [chain_def, ins_at_def] >>
      `step fo host p s w = (s with <| fuel := s.fuel - step_cost p q ; pc := if s.regs c = 0w then q + 1 else h |>, w)`
        by (irule chain_last_step >> fs [trip_cost_def]) >>
      simp [run_1, trip_def, eff_def, trip_cost_def, state_component_equality]) >>
  rpt strip_tac >> rename1 `chain p (q :: q' :: t) h c` >> fs [] >>
  `chain p (q' :: t) h c` by fs [Once chain_def] >>
  fs [trip_ok_def] >>
  `step_cost p q <= s.fuel` by fs [trip_cost_def] >>
  `step fo host p s w =
     (s with <| regs := FST (eff (s.regs, s.mem) (ins_at p q)) ; mem := SND (eff (s.regs, s.mem) (ins_at p q)) ;
                fuel := s.fuel - step_cost p q ; pc := q' |>, w)` by (drule_then irule chain_step >> fs []) >>
  once_rewrite_tac [LENGTH] >> once_rewrite_tac [run_def] >>
  qpat_x_assum `step _ _ _ _ _ = _` (fn th => rewrite_tac [th]) >> simp [] >>
  qmatch_goalsub_abbrev_tac `run fo host _ p s1 w` >>
  first_x_assum (qspecl_then [`s1`, `w`] mp_tac) >>
  impl_tac >- (unabbrev_all_tac >> fs [trip_cost_def]) >>
  disch_then (fn th => rewrite_tac [th]) >>
  unabbrev_all_tac >> simp [state_component_equality, trip_def, trip_cost_def, LAST_DEF]
QED

(* ---- T trips ---- *)

Definition trips_def:
  trips p qs 0 rm = rm /\
  trips p qs (SUC k) rm = trips p qs k (trip p qs rm)
End

(* When the fuel covers T trips, every access of each is in bounds, and the bnz goes back after each but the last: the T trips are
   T times the trip's effect, and the loop is left after the last. *)
Theorem trips_one[local]:
  trips p qs 1 rm = trip p qs rm
Proof
  rewrite_tac [ONE, trips_def]
QED

Theorem loop_run:
  !n s w. chain p qs h c /\ HD qs = h /\ s.stat = Running /\ s.pc = h /\ 0 < n /\ n * trip_cost p qs <= s.fuel /\
    (!k. k < n ==> trip_ok p qs (trips p qs k (s.regs, s.mem))) /\
    (!k. 0 < k /\ k < n ==> FST (trips p qs k (s.regs, s.mem)) c <> 0w) /\ FST (trips p qs n (s.regs, s.mem)) c = 0w ==>
    run fo host (n * LENGTH qs) p s w =
      (s with <| regs := FST (trips p qs n (s.regs, s.mem)) ; mem := SND (trips p qs n (s.regs, s.mem)) ;
                 fuel := s.fuel - n * trip_cost p qs ; pc := LAST qs + 1 |>, w)
Proof
  Induct >- simp [] >> rpt strip_tac >>
  `trip_ok p qs (s.regs, s.mem)` by (`0 < SUC n` by simp [] >> res_tac >> fs [trips_def]) >>
  `trip_cost p qs <= s.fuel` by fs [MULT_CLAUSES] >>
  `SUC n * LENGTH qs = LENGTH qs + n * LENGTH qs` by simp [MULT_CLAUSES] >>
  pop_assum SUBST1_TAC >> rewrite_tac [run_add] >>
  qspecl_then [`qs`, `s`, `w`] mp_tac chain_run >> impl_tac >- fs [] >>
  disch_then SUBST1_TAC >> simp [] >>
  Cases_on `n = 0`
  >- (fs [trips_one] >> simp [run_def, state_component_equality]) >>
  `FST (trip p qs (s.regs, s.mem)) c <> 0w` by (`0 < 1 /\ 1 < SUC n` by simp [] >> res_tac >> fs [trips_one]) >>
  simp [] >> qmatch_goalsub_abbrev_tac `run fo host _ p s1 w` >>
  first_x_assum (qspecl_then [`s1`, `w`] mp_tac) >>
  impl_tac
  >- (unabbrev_all_tac >> simp [] >> rpt conj_tac
      >- fs [MULT_CLAUSES]
      >- (rpt strip_tac >> `SUC k < SUC n` by simp [] >> res_tac >> fs [trips_def])
      >- (rpt strip_tac >> `0 < SUC k /\ SUC k < SUC n` by simp [] >> res_tac >> fs [trips_def])
      >> fs [trips_def]) >>
  disch_then (fn th => rewrite_tac [th]) >>
  unabbrev_all_tac >> simp [state_component_equality, trips_def, MULT_CLAUSES]
QED

(* ---- The guard: what the registers on entry settle ----

   The loops taken here count: a register i goes up by a step register d, 1 on entry, once a trip, and the bnz tests ltu c, i, n with n
   untouched by the loop. Then from i < n on entry the loop makes n - i trips. Every access has its base either untouched by the loop or
   moved by one add of a register the loop leaves alone, and an immediate below 2^31, so each access's highest address over all the trips
   is known on entry: range_ok. loop_ok is the static half, checked on the trip's instructions once, when the loop is lowered. *)

Definition wr_def:
  wr (Li a _) = SOME a /\ wr (Mov a _) = SOME a /\ wr (Ext _ a _) = SOME a /\ wr (Alu _ a _ _) = SOME a /\
  wr (Load _ a _ _) = SOME (a:num) /\ wr _ = NONE
End

Definition acc_of_def:
  acc_of (Load wd a b imm) = SOME (b, imm, width_bytes wd) /\
  acc_of (Store wd a b imm) = SOME (b, imm, width_bytes wd) /\
  acc_of _ = NONE
End

(* x goes up by e once a trip, and e is left alone. *)
Definition ind_ok_def:
  ind_ok is x e <=> FILTER (\i. wr i = SOME x) is = [Alu Add x x e] /\ EVERY (\i. wr i <> SOME e) is
End

Datatype:
  lp = <| li : num ; ls : num ; ln : num ; lc : num ; lk : num ; lind : (num # num) list |>
End

Definition loop_ok_def:
  loop_ok is l <=>
    EVERY (\xe. ind_ok is (FST xe) (SND xe)) l.lind /\
    ALOOKUP l.lind l.li = SOME l.ls /\
    EVERY (\i. wr i <> SOME l.ln) is /\
    l.lk < LENGTH is /\ EL l.lk is = Alu Ltu l.lc l.li l.ln /\
    FILTER (\i. wr i = SOME l.li) (TAKE l.lk is) <> [] /\
    FILTER (\i. wr i = SOME l.lc) (DROP (l.lk + 1) is) = [] /\
    EVERY (\i. case acc_of i of
                 NONE => T
               | SOME (b, imm, n) => ~word_msb imm /\ (IS_SOME (ALOOKUP l.lind b) \/ EVERY (\j. wr j <> SOME b) is)) is
End

(* One entry per access: its base, the base's step register if it moves, whether the base has moved before the access in the trip,
   the immediate and the width. *)
Definition checks_def:
  checks ind A [] = [] /\
  checks ind A (i :: is) =
    (case acc_of i of
       NONE => []
     | SOME (b, imm, n) => [(b, ALOOKUP ind b, FILTER (\j. wr j = SOME b) A <> [], w2n (imm:word32), n)]) ++
    checks ind (A ++ [i]) is
End

(* The highest byte past an access over nt trips. *)
Definition top_def:
  top (r : num -> word64) nt (b, e, d, imm, n) =
    w2n (r b) + (nt - 1 + (if d then 1 else 0)) * (case e of NONE => 0 | SOME e => w2n (r e)) + imm + n
End

Definition range_ok_def:
  range_ok p r nt cs <=> EVERY (\ck. top r nt ck <= p.mem_size /\ top r nt ck < dimword (:64)) cs
End

(* ---- Its soundness ---- *)

Definition okl_def:
  okl p [] rm = T /\
  okl p (i :: is) rm = (acc_ok p rm i /\ okl p is (eff rm i))
End

Theorem trip_foldl:
  !qs rm. trip p qs rm = FOLDL eff rm (MAP (ins_at p) qs)
Proof
  Induct >> simp [trip_def]
QED

Theorem trip_ok_okl:
  !qs rm. trip_ok p qs rm = okl p (MAP (ins_at p) qs) rm
Proof
  Induct >> simp [trip_ok_def, okl_def]
QED

Theorem okl_split:
  !is rm. (!A i B. is = A ++ i :: B ==> acc_ok p (FOLDL eff rm A) i) ==> okl p is rm
Proof
  Induct >> simp [okl_def] >> rpt strip_tac
  >- (first_x_assum (qspecl_then [`[]`, `h`, `is`] mp_tac) >> simp []) >>
  first_x_assum irule >> rpt strip_tac >>
  first_x_assum (qspecl_then [`h :: A`, `i`, `B`] mp_tac) >> simp []
QED

Theorem eff_other:
  wr i <> SOME x ==> FST (eff rm i) x = FST rm x
Proof
  Cases_on `rm` >> Cases_on `i` >> simp [eff_def, wr_def, set_reg_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem eff_add:
  FST (eff rm (Alu Add x x e)) x = FST rm x + FST rm e
Proof
  Cases_on `rm` >> simp [eff_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, alu_eval_def]
QED

Theorem foldl_inv:
  !L rm. EVERY (\i. wr i <> SOME x) L ==> FST (FOLDL eff rm L) x = FST rm x
Proof
  Induct >> simp [] >> rpt strip_tac >> simp [eff_other]
QED

Theorem foldl_once:
  !L rm. (FILTER (\i. wr i = SOME x) L = [] \/ FILTER (\i. wr i = SOME x) L = [Alu Add x x e]) /\
         EVERY (\i. wr i <> SOME e) L ==>
         FST (FOLDL eff rm L) x = FST rm x + (if FILTER (\i. wr i = SOME x) L = [] then 0w else FST rm e)
Proof
  Induct >> simp [] >> rpt gen_tac >> Cases_on `wr h = SOME x` >> simp []
  >- (strip_tac >> gvs [] >>
      `x <> e` by (strip_tac >> gvs [wr_def]) >>
      `FILTER (\i. wr i = SOME x) L = []` by gvs [] >>
      first_x_assum (qspec_then `eff rm h` mp_tac) >> simp [] >> strip_tac >>
      gvs [eff_add, eff_other, wr_def]) >>
  strip_tac >> first_x_assum (qspec_then `eff rm h` mp_tac) >> simp [eff_other]
QED

Theorem filter_prefix:
  FILTER P (A ++ B) = [a] ==> FILTER P A = [] \/ FILTER P A = [a]
Proof
  simp [FILTER_APPEND_DISTRIB, APPEND_EQ_SING] >> metis_tac []
QED

Theorem trips_snoc:
  !k rm. trips p qs (SUC k) rm = trip p qs (trips p qs k rm)
Proof
  Induct >- simp [trips_def] >> rpt strip_tac >> once_rewrite_tac [trips_def] >> simp []
QED

Theorem trips_inv:
  !k rm. EVERY (\i. wr i <> SOME x) (MAP (ins_at p) qs) ==> FST (trips p qs k rm) x = FST rm x
Proof
  Induct >> simp [trips_def, trip_foldl, foldl_inv] >> rpt strip_tac >> simp [GSYM trip_foldl] >>
  simp [trip_foldl, foldl_inv]
QED

Theorem trips_ind:
  !k rm. ind_ok (MAP (ins_at p) qs) x e ==> FST (trips p qs k rm) x = FST rm x + n2w k * FST rm e
Proof
  Induct >> simp [trips_def] >> rpt strip_tac >>
  `FST (trip p qs rm) e = FST rm e` by (gvs [ind_ok_def, trip_foldl, foldl_inv]) >>
  `FST (trip p qs rm) x = FST rm x + FST rm e` by
    (gvs [ind_ok_def, trip_foldl] >> drule_at (Pos last) foldl_once >> simp []) >>
  simp [ADD1, GSYM word_add_n2w, WORD_RIGHT_ADD_DISTRIB] >> simp [WORD_ADD_ASSOC] >>
  metis_tac [WORD_ADD_COMM, WORD_ADD_ASSOC]
QED

Theorem acc_ok_of:
  (acc_of i = NONE ==> acc_ok p rm i) /\
  (acc_of i = SOME (b, imm, n) ==> acc_ok p rm i = in_bounds p (w2n (FST rm b + sw2sw imm)) n)
Proof
  Cases_on `rm` >> Cases_on `i` >> simp [acc_of_def, acc_ok_def] >> rw [] >> simp []
QED

Theorem checks_mem:
  !A A0 i B b imm n. acc_of i = SOME (b, imm, n) ==>
    MEM (b, ALOOKUP ind b, FILTER (\j. wr j = SOME b) (A0 ++ A) <> [], w2n imm, n) (checks ind A0 (A ++ i :: B))
Proof
  Induct >> simp [checks_def] >> rpt strip_tac >> disj2_tac >>
  first_x_assum (qspecl_then [`A0 ++ [h]`, `i`, `B`] mp_tac) >> simp []
QED

Theorem addr_num:
  ~word_msb (imm:word32) /\ w2n (rb:word64) + j * w2n re + w2n imm < dimword (:64) ==>
  w2n (rb + n2w j * re + sw2sw imm) = w2n rb + j * w2n re + w2n imm
Proof
  Cases_on `rb` >> Cases_on `re` >> rw [sw2sw_w2w, w2w_def, word_add_n2w, word_mul_n2w] >> fs []
QED

(* The c test after k + 1 trips. *)
Theorem trips_test:
  !k rm. loop_ok (MAP (ins_at p) qs) l ==>
    FST (trips p qs (SUC k) rm) l.lc =
      if FST rm l.li + n2w (SUC k) * FST rm l.ls <+ FST rm l.ln then 1w else 0w
Proof
  rpt strip_tac >> qabbrev_tac `is = MAP (ins_at p) qs` >>
  `MEM (l.li, l.ls) l.lind` by metis_tac [ALOOKUP_MEM, loop_ok_def] >>
  `ind_ok is l.li l.ls` by gvs [loop_ok_def, EVERY_MEM, FORALL_PROD] >>
  rewrite_tac [trips_snoc] >> qabbrev_tac `rk = trips p qs k rm` >>
  `FST rk l.li = FST rm l.li + n2w k * FST rm l.ls /\ FST rk l.ls = FST rm l.ls /\ FST rk l.ln = FST rm l.ln` by
    (unabbrev_all_tac >> rpt conj_tac
     >- (irule trips_ind >> simp [])
     >- (irule trips_inv >> gvs [ind_ok_def])
     >> irule trips_inv >> gvs [loop_ok_def]) >>
  `is = TAKE l.lk is ++ [Alu Ltu l.lc l.li l.ln] ++ DROP (l.lk + 1) is` by
    (gvs [loop_ok_def] >> metis_tac [TAKE_DROP, DROP_EL_CONS, APPEND_ASSOC, APPEND, ADD1]) >>
  simp [trip_foldl] >> qpat_x_assum `is = _` (fn th => once_rewrite_tac [th]) >> simp [FOLDL_APPEND] >>
  `EVERY (\i. wr i <> SOME l.lc) (DROP (l.lk + 1) is)` by gvs [loop_ok_def, FILTER_EQ_NIL] >>
  simp [foldl_inv] >>
  `FILTER (\i. wr i = SOME l.li) (TAKE l.lk is) = [Alu Add l.li l.li l.ls]` by
    (`FILTER (\i. wr i = SOME l.li) (TAKE l.lk is ++ DROP l.lk is) = [Alu Add l.li l.li l.ls]` by gvs [ind_ok_def] >>
     drule filter_prefix >> gvs [loop_ok_def]) >>
  `EVERY (\i. wr i <> SOME l.ls) (TAKE l.lk is) /\ EVERY (\i. wr i <> SOME l.ln) (TAKE l.lk is)` by
    (gvs [ind_ok_def, loop_ok_def, EVERY_MEM] >> metis_tac [MEM_TAKE]) >>
  `FST (FOLDL eff rk (TAKE l.lk is)) l.li = FST rk l.li + FST rk l.ls` by
    (mp_tac (Q.SPECL [`TAKE l.lk is`, `rk`] (Q.INST [`x` |-> `l.li`, `e` |-> `l.ls`] foldl_once)) >> simp []) >>
  `FST (FOLDL eff rk (TAKE l.lk is)) l.ln = FST rk l.ln` by (irule foldl_inv >> simp []) >>
  `FST rm l.li + n2w k * FST rm l.ls + FST rm l.ls = FST rm l.li + n2w (SUC k) * FST rm l.ls` by
    simp [ADD1, GSYM word_add_n2w, WORD_RIGHT_ADD_DISTRIB, WORD_ADD_ASSOC] >>
  Cases_on `FOLDL eff rk (TAKE l.lk is)` >> gvs [eff_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, alu_eval_def]
QED

Theorem w2n_add_n2w[local]:
  w2n (x : word64) + j < dimword (:64) ==> w2n (x + n2w j) = w2n x + j
Proof
  Cases_on `x` >> simp [word_add_n2w]
QED

(* Each access of trip k < nt, from the registers and memory on entry rm, is in bounds. *)
Theorem guard_access[local]:
  loop_ok is l /\ MAP (ins_at p) qs = is /\ range_ok p (FST rm) nt (checks l.lind [] is) /\ k < nt /\ is = A ++ i :: B ==>
  acc_ok p (FOLDL eff (trips p qs k rm) A) i
Proof
  (rpt strip_tac >> qpat_x_assum `is = A ++ _` (assume_tac o SYM) >> Cases_on `acc_of i` >- simp [acc_ok_of]) >>
  (PairCases_on `x` >> rename1 `acc_of i = SOME (b, imm, n)` >>
   drule (CONJUNCT2 acc_ok_of) >> disch_then (fn th => rewrite_tac [th]) >> rewrite_tac [in_bounds_def]) >>
  (qabbrev_tac `rk = trips p qs k rm` >> `MEM i is` by (qpat_x_assum `_ = is` (rewrite_tac o single o GSYM) >> simp [])) >>
  (`~word_msb imm /\ (~IS_SOME (ALOOKUP l.lind b) ==> EVERY (\j. wr j <> SOME b) is)` by
     (qpat_x_assum `loop_ok _ _` mp_tac >> rewrite_tac [loop_ok_def, EVERY_MEM] >> BETA_TAC >> strip_tac >>
      qpat_x_assum `!e. MEM e is ==> option_CASE _ _ _` (qspec_then `i` mp_tac) >> asm_rewrite_tac [] >> Cases_on `ALOOKUP l.lind b` >> simp [])) >>
  (`MEM (b, ALOOKUP l.lind b, FILTER (\j. wr j = SOME b) A <> [], w2n imm, n) (checks l.lind [] is)` by
     (qpat_x_assum `_ = is` (rewrite_tac o single o GSYM) >>
      mp_tac (Q.SPECL [`A`, `[]`, `i`, `B`, `b`, `imm`, `n`] (Q.INST [`ind` |-> `l.lind`] (INST_TYPE [alpha |-> ``:num``] checks_mem))) >> simp [])) >>
  (qabbrev_tac `tp = top (FST rm) nt (b, ALOOKUP l.lind b, FILTER (\j. wr j = SOME b) A <> [], w2n imm, n)`) >>
  (`tp <= p.mem_size /\ tp < dimword (:64)` by
     (qpat_x_assum `range_ok _ _ _ _` mp_tac >> rewrite_tac [range_ok_def, EVERY_MEM] >>
      disch_then drule >> simp [Abbr `tp`])) >>
  (`k <= nt - 1` by decide_tac >> Cases_on `ALOOKUP l.lind b`)
  >- ((`EVERY (\j. wr j <> SOME b) is` by fs []) >>
      (`EVERY (\j. wr j <> SOME b) A` by
        (qpat_x_assum `EVERY _ is` mp_tac >> qpat_x_assum `_ = is` (rewrite_tac o single o GSYM) >> simp [EVERY_APPEND])) >>
      (`FST rk b = FST rm b` by (qunabbrev_tac `rk` >> irule trips_inv >> simp [])) >>
      (`FST (FOLDL eff rk A) b = FST rm b` by simp [foldl_inv]) >>
      (`w2n (FST rm b + n2w 0 * FST rm b + sw2sw imm) = w2n (FST rm b) + 0 * w2n (FST rm b) + w2n imm` by
        (irule addr_num >> fs [Abbr `tp`, top_def])) >>
      (fs [Abbr `tp`, top_def])) >>
  (rename1 `ALOOKUP l.lind b = SOME e`) >>
  (`ind_ok is b e` by
    (`MEM (b, e) l.lind` by metis_tac [ALOOKUP_MEM] >>
     qpat_x_assum `loop_ok _ _` mp_tac >> rewrite_tac [loop_ok_def, EVERY_MEM] >> BETA_TAC >> strip_tac >> qpat_x_assum `!e. MEM e l.lind ==> _` drule >> simp [])) >>
  (`FST rk b = FST rm b + n2w k * FST rm e /\ FST rk e = FST rm e` by
    (qunabbrev_tac `rk` >> conj_tac >- (irule trips_ind >> simp []) >> irule trips_inv >> fs [ind_ok_def])) >>
  (`EVERY (\j. wr j <> SOME e) A` by
    (fs [ind_ok_def] >> qpat_x_assum `EVERY _ is` mp_tac >> qpat_x_assum `_ = is` (rewrite_tac o single o GSYM) >>
     simp [EVERY_APPEND])) >>
  (`k * w2n (FST rm e) <= (nt - 1) * w2n (FST rm e)` by (irule LESS_MONO_MULT >> simp [])) >>
  (`(k + 1) * w2n (FST rm e) <= (nt - 1 + 1) * w2n (FST rm e)` by (irule LESS_MONO_MULT >> simp [])) >>
  (`FILTER (\j. wr j = SOME b) A = [] \/ FILTER (\j. wr j = SOME b) A = [Alu Add b b e]` by
    (irule filter_prefix >> qexists_tac `i :: B` >> fs [ind_ok_def]))
  >- ((`FST (FOLDL eff rk A) b = FST rk b` by
    (mp_tac (Q.SPECL [`A`, `rk`] (Q.INST [`x` |-> `b`] foldl_once)) >> simp [])) >>
      (`tp = w2n (FST rm b) + (nt - 1) * w2n (FST rm e) + w2n imm + n` by simp [Abbr `tp`, top_def]) >>
      (`w2n (FST rm b) + k * w2n (FST rm e) + w2n imm <= tp /\ w2n (FST rm b) + k * w2n (FST rm e) + w2n imm + n <= tp` by
    (pop_assum SUBST1_TAC >> conj_tac >>
     FIRST [irule (DECIDE ``!a x y c n:num. x <= y ==> a + x + c <= a + y + c + n``), irule (DECIDE ``!a x y c n:num. x <= y ==> a + x + c + n <= a + y + c + n``)] >> simp [])) >>
      (`w2n (FST rm b + n2w k * FST rm e + sw2sw imm) = w2n (FST rm b) + k * w2n (FST rm e) + w2n imm` by
    (irule addr_num >> conj_tac >- simp [] >> metis_tac [LESS_EQ_LESS_TRANS])) >>
      (qpat_x_assum `FST (FOLDL _ _ _) _ = _` SUBST1_TAC >> qpat_x_assum `FST rk b = _` SUBST1_TAC >>
   qpat_x_assum `w2n _ = _` SUBST1_TAC >> metis_tac [LESS_EQ_TRANS])) >>
  (`FST (FOLDL eff rk A) b = FST rk b + FST rk e` by
    (mp_tac (Q.SPECL [`A`, `rk`] (Q.INST [`x` |-> `b`] foldl_once)) >> simp [])) >>
  (`tp = w2n (FST rm b) + (nt - 1 + 1) * w2n (FST rm e) + w2n imm + n` by simp [Abbr `tp`, top_def]) >>
  (`w2n (FST rm b) + (k + 1) * w2n (FST rm e) + w2n imm <= tp /\
    w2n (FST rm b) + (k + 1) * w2n (FST rm e) + w2n imm + n <= tp` by
    (pop_assum SUBST1_TAC >> conj_tac >>
     FIRST [irule (DECIDE ``!a x y c n:num. x <= y ==> a + x + c <= a + y + c + n``), irule (DECIDE ``!a x y c n:num. x <= y ==> a + x + c + n <= a + y + c + n``)] >> simp [])) >>
  (`FST rm b + n2w k * FST rm e + FST rm e = FST rm b + n2w (k + 1) * FST rm e` by
    simp [GSYM word_add_n2w, WORD_RIGHT_ADD_DISTRIB, WORD_ADD_ASSOC]) >>
  (`w2n (FST rm b + n2w (k + 1) * FST rm e + sw2sw imm) = w2n (FST rm b) + (k + 1) * w2n (FST rm e) + w2n imm` by
    (irule addr_num >> conj_tac >- simp [] >> metis_tac [LESS_EQ_LESS_TRANS])) >>
  (qpat_x_assum `FST (FOLDL _ _ _) _ = _` SUBST1_TAC >> qpat_x_assum `FST rk b = _` SUBST1_TAC >>
   qpat_x_assum `FST rk e = _` SUBST1_TAC >> qpat_x_assum `_ + _ + FST rm e = _` SUBST1_TAC >>
   qpat_x_assum `w2n _ = _` SUBST1_TAC >> metis_tac [LESS_EQ_TRANS])
QED

(* What the guard settles, from the registers r and memory m on entry: with the step 1 and i below n, the loop makes nt = n - i trips,
   every access of each in bounds, and the bnz goes back after each but the last. *)
Theorem guard_ok:
  loop_ok (MAP (ins_at p) qs) l /\ r l.ls = 1w /\ r l.li <+ r l.ln /\ nt = w2n (r l.ln) - w2n (r l.li) /\
  range_ok p r nt (checks l.lind [] (MAP (ins_at p) qs)) ==>
  0 < nt /\ (!k. k < nt ==> trip_ok p qs (trips p qs k (r, m))) /\
  (!k. 0 < k /\ k < nt ==> FST (trips p qs k (r, m)) l.lc <> 0w) /\ FST (trips p qs nt (r, m)) l.lc = 0w
Proof
  strip_tac >>
  `w2n (r l.li) < w2n (r l.ln)` by fs [WORD_LO] >>
  `!j. j <= nt ==> (r l.li + n2w j <+ r l.ln <=> j < nt)` by
    (rpt strip_tac >> `w2n (r l.ln) < dimword (:64)` by simp [w2n_lt] >>
     `w2n (r l.li + n2w j) = w2n (r l.li) + j` by
       (irule w2n_add_n2w >> qpat_x_assum `w2n _ < dimword _` mp_tac >> qpat_x_assum `j <= nt` mp_tac >>
        qpat_x_assum `nt = _` SUBST1_TAC >> simp []) >>
     simp [WORD_LO]) >>
  `!k. FST (trips p qs (SUC k) (r, m)) l.lc = if r l.li + n2w (SUC k) <+ r l.ln then 1w else 0w` by
    (gen_tac >> drule trips_test >> disch_then (qspecl_then [`k`, `(r, m)`] mp_tac) >> simp []) >>
  rpt conj_tac
  >- simp []
  >- (rpt strip_tac >> rewrite_tac [trip_ok_okl] >> irule okl_split >> rpt strip_tac >>
      irule guard_access >> simp [] >> metis_tac [])
  >- (rpt strip_tac >> Cases_on `k` >- fs [] >> rename1 `SUC j < nt` >>
      `r l.li + n2w (SUC j) <+ r l.ln` by (qpat_x_assum `!j. j <= nt ==> _` (qspec_then `SUC j` mp_tac) >> simp []) >>
      qpat_x_assum `!k. FST _ l.lc = _` (qspec_then `j` mp_tac) >> fs [])
  >> `~(r l.li + n2w nt <+ r l.ln)` by (qpat_x_assum `!j. j <= nt ==> _` (qspec_then `nt` mp_tac) >> simp []) >>
     `SUC (nt - 1) = nt` by simp [] >>
     qpat_x_assum `!k. FST _ l.lc = _` (qspec_then `nt - 1` mp_tac) >> asm_rewrite_tac [] >> fs []
QED

(* The guard: with the step 1, i below n, the fuel for the n - i trips, and every access in bounds over them, the loop's
   n - i trips are their effects alone. *)
Theorem guard_run:
  chain p qs h c /\ HD qs = h /\ loop_ok (MAP (ins_at p) qs) l /\ l.lc = c /\ s.stat = Running /\ s.pc = h /\
  s.regs l.ls = 1w /\ s.regs l.li <+ s.regs l.ln /\ nt = w2n (s.regs l.ln) - w2n (s.regs l.li) /\
  nt * trip_cost p qs <= s.fuel /\ range_ok p s.regs nt (checks l.lind [] (MAP (ins_at p) qs)) ==>
  run fo host (nt * LENGTH qs) p s w =
    (s with <| regs := FST (trips p qs nt (s.regs, s.mem)) ; mem := SND (trips p qs nt (s.regs, s.mem)) ;
               fuel := s.fuel - nt * trip_cost p qs ; pc := LAST qs + 1 |>, w)
Proof
  strip_tac >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `m` |-> `s.mem`] guard_ok) >> impl_tac >- simp [] >> strip_tac >>
  irule loop_run >> rfs [] >> metis_tac []
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("run_add", run_add), ("run_one", run_one), ("chain_hd", chain_hd), ("chain_step", chain_step),
           ("chain_last_step", chain_last_step), ("run_1", run_1), ("chain_run", chain_run), ("trips_one", trips_one),
           ("loop_run", loop_run), ("trip_foldl", trip_foldl), ("trip_ok_okl", trip_ok_okl), ("okl_split", okl_split),
           ("eff_other", eff_other), ("eff_add", eff_add), ("foldl_inv", foldl_inv), ("foldl_once", foldl_once),
           ("filter_prefix", filter_prefix), ("trips_snoc", trips_snoc), ("trips_inv", trips_inv),
           ("trips_ind", trips_ind), ("acc_ok_of", acc_ok_of), ("checks_mem", checks_mem), ("addr_num", addr_num),
           ("trips_test", trips_test), ("w2n_add_n2w", w2n_add_n2w), ("guard_access", guard_access),
           ("guard_ok", guard_ok), ("guard_run", guard_run)];
