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
  arithmetic list machine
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
