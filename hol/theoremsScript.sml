(* The security theorems of nanoFahr, about the machine in machineScript.sml. Each holds for every program, including malformed ones, with no
   well-formedness assumption on the code, for any float functions and any host. They restate theories/Theorems.v. *)
Theory theorems
Ancestors
  machine
Libs
  wordsLib

(* ---- What goto and the trapping branches leave alone ---- *)

Theorem goto_fields[simp]:
  (goto p r m s t).mem = m /\ (goto p r m s t).fuel = s.fuel /\ (goto p r m s t).regs = r
Proof
  rw[goto_def]
QED

Theorem goto_running:
  (goto p r m s t).stat = Running <=> t < p.code_len
Proof
  rw[goto_def]
QED

Theorem goto_pc:
  (goto p r m s t).stat = Running ==> (goto p r m s t).pc < p.code_len
Proof
  rw[goto_def]
QED

(* ---- Memory confinement ---- *)

Theorem mem_write_outside:
  ~(a <= x /\ x < a + n) ==> mem_write m a n v x = m x
Proof
  rw[mem_write_def]
QED

Theorem write_bytes_outside:
  ~(a <= x /\ x < a + LENGTH bs) ==> write_bytes m a bs x = m x
Proof
  rw[write_bytes_def]
QED

Theorem exec_mem_outside:
  p.mem_size <= x ==> (FST (exec fo host p s w i)).mem x = s.mem x
Proof
  strip_tac >> Cases_on `i` >> simp[exec_def] >> rw[] >> gvs[in_bounds_def] >>
  TRY (rw[mem_write_def] >> NO_TAC) >>
  TRY (pairarg_tac >> gvs[] >> rw[] >> gvs[]) >>
  TRY (irule mem_write_outside >> simp[]) >>
  TRY (pairarg_tac >> gvs[]) >> rw[] >> TRY (irule write_bytes_outside >> simp[])
QED

(* A step never changes memory outside the instance's block. *)
Theorem memory_confinement:
  p.mem_size <= x ==> (FST (step fo host p s w)).mem x = s.mem x
Proof
  rw[step_def] >> rw[] >> CASE_TAC >> simp[] >> irule EQ_TRANS >> irule_at Any exec_mem_outside >> simp[]
QED

(* ---- Out-of-bounds accesses trap and change nothing else ---- *)

Theorem out_of_bounds_traps:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
  (fetch p s.pc = SOME (Load wd a b imm) \/ fetch p s.pc = SOME (Store wd a b imm)) /\
  ~in_bounds p (w2n (s.regs b + sw2sw imm)) (width_bytes wd) ==>
  (FST (step fo host p s w)).stat = Trapped MemFault /\ (FST (step fo host p s w)).mem = s.mem /\
  (FST (step fo host p s w)).regs = s.regs /\ SND (step fo host p s w) = w
Proof
  rw[step_def] >> gvs[exec_def]
QED

(* ---- The pc stays in the code ---- *)

Theorem exec_pc:
  (FST (exec fo host p s w i)).stat = Running ==> (FST (exec fo host p s w i)).pc < p.code_len
Proof
  Cases_on `i` >> simp[exec_def] >> rw[goto_pc] >> rpt (pairarg_tac >> gvs[]) >> rw[] >> gvs[goto_pc]
QED

Theorem pc_stays_in_code:
  (FST (step fo host p s w)).stat = Running ==> s.stat = Running /\ (FST (step fo host p s w)).pc < p.code_len
Proof
  rw[step_def] >> gvs[] >> Cases_on `fetch p s.pc` >> gvs[] >> metis_tac[exec_pc]
QED

(* ---- Capability safety: the world changes only through a granted host call ---- *)

Theorem exec_world:
  SND (exec fo host p s w i) = w \/ ?cap. (i = Host cap \/ i = HostIo cap) /\ p.granted cap
Proof
  Cases_on `i` >> simp[exec_def] >> rw[] >> rpt (pairarg_tac >> gvs[]) >> rw[]
QED

Theorem capability_safety:
  SND (step fo host p s w) = w \/
  (s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
   ?cap. (fetch p s.pc = SOME (Host cap) \/ fetch p s.pc = SOME (HostIo cap)) /\ p.granted cap)
Proof
  rw[step_def] >> Cases_on `fetch p s.pc` >> simp[] >> metis_tac[exec_world]
QED

(* ---- Fuel ---- *)

Theorem exec_fuel:
  (FST (exec fo host p s w i)).fuel = s.fuel
Proof
  Cases_on `i` >> simp[exec_def] >> rw[] >> rpt (pairarg_tac >> gvs[]) >> rw[]
QED

Theorem step_cost_pos:
  1 <= step_cost p i
Proof
  rw[step_cost_def] >> CASE_TAC >> simp[cost_def, opcode_cost_def]
QED

(* An executed step costs exactly what its instruction costs, including one that traps. *)
Theorem fuel_decreases:
  !fo host p s w. s.stat = Running /\ step_cost p s.pc <= s.fuel ==>
  (FST (step fo host p s w)).fuel = s.fuel - step_cost p s.pc
Proof
  rw[step_def] >> CASE_TAC >> simp[exec_fuel]
QED

Theorem step_stopped:
  s.stat <> Running ==> step fo host p s w = (s, w)
Proof
  rw[step_def]
QED

Theorem run_stopped:
  !n s w. s.stat <> Running ==> run fo host n p s w = (s, w)
Proof
  Induct >> rw[run_def, step_stopped]
QED

(* A running step either stops the machine or spends at least one unit of fuel. *)
Theorem step_progress:
  !fo host p s w. s.stat = Running ==> (FST (step fo host p s w)).stat <> Running \/ (FST (step fo host p s w)).fuel < s.fuel
Proof
  rpt strip_tac >> Cases_on `s.fuel < step_cost p s.pc` >- simp[step_def] >>
  disj2_tac >> `1 <= step_cost p s.pc` by simp[step_cost_pos] >> simp[fuel_decreases]
QED

(* Every run ends: with fuel n, at most n + 1 steps leave the machine stopped. *)
Theorem termination_le:
  !n s w. s.fuel <= n ==> (FST (run fo host (SUC n) p s w)).stat <> Running
Proof
  Induct >> rpt gen_tac >> disch_tac >> simp[Once run_def] >> pairarg_tac >> simp[] >>
  (reverse (Cases_on `s.stat = Running`) >- gvs[step_stopped, run_stopped]) >>
  qspecl_then [`fo`, `host`, `p`, `s`, `w`] mp_tac step_progress >> asm_rewrite_tac[] >> simp[] >> strip_tac >>
  Cases_on `s'.stat = Running` >> gvs[run_stopped, CONJUNCT1 run_def] >>
  first_x_assum irule >> simp[]
QED

Theorem termination:
  s.fuel = n ==> (FST (run fo host (SUC n) p s w)).stat <> Running
Proof
  rw[] >> irule termination_le >> simp[]
QED

(* What a run of n steps spends, step by step. *)
Definition spent_def:
  spent fo host 0 p s (w:'w) = 0n /\
  spent fo host (SUC k) p s w =
    if s.stat <> Running then 0
    else if s.fuel < step_cost p s.pc then 0
    else let (s', w') = step fo host p s w in step_cost p s.pc + spent fo host k p s' w'
End

Theorem spent_stopped:
  s.stat <> Running ==> spent fo host n p s w = 0
Proof
  Cases_on `n` >> rw[spent_def]
QED

Theorem fuel_is_the_sum_of_costs:
  !n s w. (FST (run fo host n p s w)).fuel = s.fuel - spent fo host n p s w
Proof
  Induct >- simp[run_def, spent_def] >>
  rpt gen_tac >> simp[Once run_def, spent_def] >> pairarg_tac >> simp[] >>
  (reverse (Cases_on `s.stat = Running`) >- gvs[step_stopped, spent_stopped]) >>
  Cases_on `s.fuel < step_cost p s.pc` >- gvs[step_def, spent_stopped] >>
  `s'.fuel = s.fuel - step_cost p s.pc` by (qspecl_then [`fo`, `host`, `p`, `s`, `w`] mp_tac fuel_decreases >> simp[]) >>
  simp[]
QED

(* ---- Several instances ---- *)

Theorem instance_frame:
  j <> i ==> FST (sys_step fo host progs ss w i) j = ss j
Proof
  rw[sys_step_def] >> pairarg_tac >> simp[combinTheory.APPLY_UPDATE_THM]
QED

Theorem no_caps_keeps_world:
  (!c. ~p.granted c) ==> SND (step fo host p s w) = w
Proof
  metis_tac[capability_safety]
QED

(* If no other instance holds a capability, nothing they hold or do can affect instance i. Two systems that agree only on instance i, run
   under any schedule, leave instance i, and the world, the same in both. *)
Theorem non_interference:
  !sched progs1 progs2 ss1 ss2 w.
    progs1 i = progs2 i /\ ss1 i = ss2 i /\
    (!j c. j <> i ==> ~(progs1 j).granted c) /\ (!j c. j <> i ==> ~(progs2 j).granted c) ==>
    FST (sys_run fo host progs1 sched ss1 w) i = FST (sys_run fo host progs2 sched ss2 w) i /\
    SND (sys_run fo host progs1 sched ss1 w) = SND (sys_run fo host progs2 sched ss2 w)
Proof
  Induct >> simp[sys_run_def] >> rpt gen_tac >> strip_tac >> simp[sys_step_def] >>
  Cases_on `step fo host (progs1 h) (ss1 h) w` >> Cases_on `step fo host (progs2 h) (ss2 h) w` >> simp[] >>
  Cases_on `h = i`
  >- (gvs[] >> first_x_assum irule >> simp[combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  `r = w /\ r' = w` by metis_tac[no_caps_keeps_world, pairTheory.SND] >>
  gvs[] >> first_x_assum irule >> simp[combinTheory.APPLY_UPDATE_THM] >> metis_tac[]
QED

(* ---- Invariants ---- *)

(* Registers holding 64 bits and memory holding bytes, which theories/Invariants.v proves, are the types here. What remains: a step moves
   the pc only to somewhere inside the code, and never adds fuel, so a host's bookkeeping about either stays true over a whole run. *)
Theorem exec_pc_fuel:
  ((FST (exec fo host p s w i)).pc = s.pc \/ (FST (exec fo host p s w i)).pc < p.code_len) /\
  (FST (exec fo host p s w i)).fuel = s.fuel
Proof
  Cases_on `i` >> simp[exec_def] >> rw[] >> rpt (pairarg_tac >> gvs[]) >> rw[goto_def]
QED

Theorem step_pc_fuel:
  ((FST (step fo host p s w)).pc = s.pc \/ (FST (step fo host p s w)).pc < p.code_len) /\
  (FST (step fo host p s w)).fuel <= s.fuel
Proof
  rw[step_def] >> CASE_TAC >> simp[] >>
  qmatch_goalsub_abbrev_tac `exec fo host p s1 w x` >>
  `s1.pc = s.pc /\ s1.fuel = s.fuel - step_cost p s.pc` by simp[Abbr `s1`] >>
  metis_tac[exec_pc_fuel, arithmeticTheory.SUB_LESS_EQ]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("memory_confinement", memory_confinement), ("out_of_bounds_traps", out_of_bounds_traps),
           ("pc_stays_in_code", pc_stays_in_code), ("capability_safety", capability_safety),
           ("fuel_decreases", fuel_decreases), ("termination", termination),
           ("fuel_is_the_sum_of_costs", fuel_is_the_sum_of_costs), ("instance_frame", instance_frame),
           ("no_caps_keeps_world", no_caps_keeps_world), ("non_interference", non_interference),
           ("step_pc_fuel", step_pc_fuel)];
