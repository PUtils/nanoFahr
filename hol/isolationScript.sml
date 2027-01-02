(* What a program can learn: the host, and memory. theoremsScript.sml bounds what a program can change; these bound what it can read,
   which is a separate claim. They restate theories/Isolation.v. *)
Theory isolation
Ancestors
  machine theorems encoding
Libs
  wordsLib

(* The state an instruction runs in: its fuel paid. *)
Definition charged_def:
  charged p s = s with <| fuel := s.fuel - step_cost p s.pc ; stat := Running |>
End

Theorem step_running:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len ==>
  step fo host p s w = case fetch p s.pc of
                       | NONE => (charged p s with stat := Trapped Illegal, w)
                       | SOME i => exec fo host p (charged p s) w i
Proof
  rw[step_def, charged_def] >> `s with stat := Running = s` by simp[state_component_equality] >>
  CASE_TAC >> gvs[]
QED

(* ---- The host ---- *)

Definition granted_host_call_def:
  granted_host_call p s <=> ?cap. (fetch p s.pc = SOME (Host cap) \/ fetch p s.pc = SOME (HostIo cap)) /\ p.granted cap
End

Theorem exec_host_free:
  (!cap. (i = Host cap \/ i = HostIo cap) ==> ~p.granted cap) ==> exec fo h1 p s w i = exec fo h2 p s w i
Proof
  Cases_on `i` >> rw[exec_def]
QED

(* Unless the current instruction is a granted host call, the result does not depend on the host at all: swap in a different host and
   nothing changes. This is what rules out a program reading the host without a capability. *)
Theorem host_unreachable_without_capability:
  ~granted_host_call p s ==> step fo h1 p s w = step fo h2 p s w
Proof
  rw[step_def, granted_host_call_def] >> CASE_TAC >> irule exec_host_free >> metis_tac[]
QED

Theorem run_host_independent:
  !n s w. (!c. ~p.granted c) ==> run fo h1 n p s w = run fo h2 n p s w
Proof
  Induct >> rw[run_def] >>
  `step fo h1 p s w = step fo h2 p s w` by (irule host_unreachable_without_capability >> simp[granted_host_call_def]) >>
  simp[] >> pairarg_tac >> simp[]
QED

(* A granted word call gives the host exactly r1 and r2, and its only effects are r0, the pc and the world. *)
Theorem granted_call_is_exact:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (Host cap) /\ p.granted cap ==>
  step fo host p s w =
    let (ret, w') = host.h_word cap (s.regs 1) (s.regs 2) w in
    (goto p (set_reg s.regs 0 ret) s.mem (charged p s) (s.pc + 1), w')
Proof
  rw[step_running] >> simp[exec_def, charged_def] >> pairarg_tac >> simp[]
QED

Theorem ungranted_call_traps:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (Host cap) /\ ~p.granted cap ==>
  step fo host p s w = (charged p s with stat := Trapped BadCap, w)
Proof
  rw[step_running] >> simp[exec_def]
QED

(* The conditions under which hostio reaches the host. *)
Definition hostio_ok_def:
  hostio_ok p s <=>
    in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\ in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\
    w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap
End

(* A granted byte call that passes every check gives the host exactly the input range, and if the answer fits, its only effects are r0,
   r1, the output range and the world. *)
Theorem hostio_exact:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo cap) /\ p.granted cap /\
  hostio_ok p s ==>
  step fo host p s w =
    let ((ret, out), w') = host.h_bytes cap (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w in
    if w2n (s.regs 4) < LENGTH out then (charged p s with stat := Trapped HostFault, w')
    else (goto p (set_reg (set_reg s.regs 0 ret) 1 (n2w (LENGTH out))) (write_bytes s.mem (w2n (s.regs 3)) out) (charged p s) (s.pc + 1), w')
Proof
  rw[step_running, hostio_ok_def] >> simp[exec_def, charged_def] >> rpt (pairarg_tac >> gvs[])
QED

Theorem hostio_denied:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo cap) /\ ~p.granted cap ==>
  step fo host p s w = (charged p s with stat := Trapped BadCap, w)
Proof
  rw[step_running] >> simp[exec_def]
QED

Theorem hostio_out_of_bounds:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo cap) /\ p.granted cap /\
  ~(in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\ in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4))) ==>
  step fo host p s w = (charged p s with stat := Trapped MemFault, w)
Proof
  rw[step_running] >> simp[exec_def, charged_def]
QED

Theorem hostio_too_large:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo cap) /\ p.granted cap /\
  in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\ in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\
  (p.io_cap < w2n (s.regs 2) \/ p.io_cap < w2n (s.regs 4)) ==>
  step fo host p s w = (charged p s with stat := Trapped IoTooLarge, w)
Proof
  rw[step_running] >> simp[exec_def, charged_def]
QED

(* A host that answers more than it was allowed writes nothing at all. *)
Theorem hostio_bad_host_writes_nothing:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo cap) /\ p.granted cap /\
  hostio_ok p s /\
  host.h_bytes cap (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w = ((ret, out), w') /\
  w2n (s.regs 4) < LENGTH out ==>
  step fo host p s w = (charged p s with stat := Trapped HostFault, w')
Proof
  strip_tac >> drule_all hostio_exact >> simp[]
QED

Theorem hostio_write_confined:
  ~(a <= x /\ x < a + LENGTH bs) ==> write_bytes m a bs x = m x
Proof
  rw[write_bytes_def]
QED

Theorem read_bytes_exact:
  !n m a i. i < n ==> EL i (read_bytes m a n) = m (a + i)
Proof
  Induct >> rw[read_bytes_def] >> Cases_on `i` >> gvs[arithmeticTheory.ADD1] >> simp[]
QED

Theorem read_bytes_length:
  !n m a. LENGTH (read_bytes m a n) = n
Proof
  Induct >> rw[read_bytes_def]
QED

(* ---- Memory outside the block ---- *)

(* Two states the program cannot tell apart: they can differ only outside the memory block. *)
Definition agree_def:
  agree p s1 s2 <=>
    s1.regs = s2.regs /\ (!x. x < p.mem_size ==> s1.mem x = s2.mem x) /\ s1.pc = s2.pc /\ s1.fuel = s2.fuel /\ s1.stat = s2.stat
End

Theorem load_le_agree:
  !n m1 m2 a. (!k. a <= k /\ k < a + n ==> m1 k = m2 k) ==> load_le m1 a n = load_le m2 a n
Proof
  Induct >> rw[load_le_def] >> first_x_assum (qspecl_then [`m1`, `m2`, `a + 1`] mp_tac) >> simp[]
QED

Theorem read_bytes_agree:
  !n m1 m2 a. (!k. a <= k /\ k < a + n ==> m1 k = m2 k) ==> read_bytes m1 a n = read_bytes m2 a n
Proof
  Induct >> rw[read_bytes_def] >> first_x_assum (qspecl_then [`m1`, `m2`, `a + 1`] mp_tac) >> simp[]
QED

Theorem goto_agree:
  (!x. x < p.mem_size ==> m1 x = m2 x) /\ s1.pc = s2.pc /\ s1.fuel = s2.fuel ==>
  agree p (goto p r m1 s1 t) (goto p r m2 s2 t)
Proof
  rw[goto_def, agree_def]
QED

Theorem exec_agree:
  agree p s1 s2 ==>
  agree p (FST (exec fo host p s1 w i)) (FST (exec fo host p s2 w i)) /\
  SND (exec fo host p s1 w i) = SND (exec fo host p s2 w i)
Proof
  rw[agree_def] >> Cases_on `i` >> simp[exec_def] >> rw[] >> gvs[in_bounds_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  TRY (`load_le s1.mem (w2n (s2.regs n0 + sw2sw c)) (width_bytes w') = load_le s2.mem (w2n (s2.regs n0 + sw2sw c)) (width_bytes w')`
         by (irule load_le_agree >> rw[])) >>
  TRY (`read_bytes s1.mem (w2n (s2.regs 1)) (w2n (s2.regs 2)) = read_bytes s2.mem (w2n (s2.regs 1)) (w2n (s2.regs 2))`
         by (irule read_bytes_agree >> rw[])) >>
  gvs[goto_def, mem_write_def, write_bytes_def] >> rw[] >> gvs[]
QED

(* Memory outside the block cannot influence the program at all, not even through what it reads: start two states that differ only out
   there, and each step leaves them indistinguishable, with the same world. *)
Theorem read_confinement:
  agree p s1 s2 ==>
  agree p (FST (step fo host p s1 w)) (FST (step fo host p s2 w)) /\ SND (step fo host p s1 w) = SND (step fo host p s2 w)
Proof
  strip_tac >> `s1.stat = s2.stat /\ s1.pc = s2.pc /\ s1.fuel = s2.fuel` by fs[agree_def] >>
  rw[step_def] >> TRY (gvs[agree_def] >> NO_TAC) >>
  CASE_TAC >> TRY (gvs[agree_def] >> NO_TAC) >>
  `agree p (s1 with fuel := s2.fuel - step_cost p s2.pc) (s2 with fuel := s2.fuel - step_cost p s2.pc)` by gvs[agree_def] >>
  metis_tac[exec_agree]
QED

Theorem run_read_confinement:
  !n s1 s2 w. agree p s1 s2 ==>
    agree p (FST (run fo host n p s1 w)) (FST (run fo host n p s2 w)) /\ SND (run fo host n p s1 w) = SND (run fo host n p s2 w)
Proof
  Induct >- rw[run_def] >> rpt gen_tac >> strip_tac >> simp[run_def] >>
  drule read_confinement >> disch_then (qspecl_then [`w`, `host`, `fo`] strip_assume_tac) >>
  Cases_on `step fo host p s1 w` >> Cases_on `step fo host p s2 w` >> gvs[] >> first_x_assum irule >> simp[]
QED

(* ---- Floats ---- *)

(* Without the f64 module, an opcode in 96-111 traps Illegal, whatever its operands. *)
Theorem module_off_traps:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ ~word_bit 0 p.modules /\
  96 <= w2n (p.code_byte (s.pc * 8 + 0)) /\ w2n (p.code_byte (s.pc * 8 + 0)) < 112 ==>
  (FST (step fo host p s w)).stat = Trapped Illegal
Proof
  rw[step_running] >> simp[fetch_def, module_on_def, charged_def]
QED

(* Without the q64 module, an opcode of 112 or above traps Illegal, whatever its operands. *)
Theorem q64_module_off_traps:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ ~word_bit 1 p.modules /\
  112 <= w2n (p.code_byte (s.pc * 8 + 0)) ==>
  (FST (step fo host p s w)).stat = Trapped Illegal
Proof
  rw[step_running] >> simp[fetch_def, module_on_def, charged_def]
QED

Definition is_float_def:
  is_float (FBin _ _ _ _) = T /\ is_float (FCmp _ _ _ _) = T /\ is_float (FUn _ _ _) = T /\ is_float _ = F
End

(* The q64 instructions. Like floats, they are the only thing a module bit gates, so isolating them needs the same two facts: they
   come only from opcodes 112 and up, and without the bit none of their opcodes decode. *)
Definition is_q64_def:
  is_q64 (QBin _ _ _ _) = T /\ is_q64 (QCmp _ _ _ _) = T /\ is_q64 (QNorm _ _) = T /\ is_q64 (QRound _ _ _) = T /\ is_q64 _ = F
End

(* Every float instruction is decoded from an opcode in 96-111; every q64 instruction from one of 112 and up. *)
Theorem decode_float_op:
  decode op a b c imm = SOME x /\ is_float x ==> 96 <= op /\ op < 112
Proof
  strip_tac >> drule decode_op >> Cases_on `x` >> gvs[is_float_def] >> TRY (Cases_on `f`) >> rw[encode_op_def]
QED

Theorem decode_q64_op:
  decode op a b c imm = SOME x /\ is_q64 x ==> 112 <= op
Proof
  strip_tac >> drule decode_op >> Cases_on `x` >> gvs[is_q64_def] >> TRY (Cases_on `q`) >> rw[encode_op_def]
QED

Theorem fetch_module_off:
  ~word_bit 0 p.modules /\ fetch p i = SOME x ==> ~is_float x
Proof
  rw[fetch_def, module_on_def] >> CCONTR_TAC >> gvs[] >> drule_all decode_float_op >> simp[]
QED

Theorem fetch_module_off_q64:
  ~word_bit 1 p.modules /\ fetch p i = SOME x ==> ~is_q64 x
Proof
  rw[fetch_def, module_on_def] >> CCONTR_TAC >> gvs[] >> drule_all decode_q64_op >> simp[]
QED

(* So without the f64 module no float function can affect anything. Without q64, step is already independent of the float functions on
   q64 opcodes, so the interesting direction is that the q64 opcodes simply never decode: fetch_module_off_q64. *)
Theorem step_floats_unreachable:
  ~word_bit 0 p.modules ==> step f1 host p s w = step f2 host p s w
Proof
  rw[step_def] >> CASE_TAC >> drule_all fetch_module_off >> Cases_on `x` >> rw[exec_def, is_float_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("host_unreachable_without_capability", host_unreachable_without_capability), ("run_host_independent", run_host_independent), ("granted_call_is_exact", granted_call_is_exact), ("ungranted_call_traps", ungranted_call_traps), ("hostio_exact", hostio_exact), ("hostio_denied", hostio_denied), ("hostio_out_of_bounds", hostio_out_of_bounds), ("hostio_too_large", hostio_too_large), ("hostio_bad_host_writes_nothing", hostio_bad_host_writes_nothing), ("hostio_write_confined", hostio_write_confined), ("read_bytes_exact", read_bytes_exact), ("read_confinement", read_confinement), ("run_read_confinement", run_read_confinement), ("module_off_traps", module_off_traps), ("step_floats_unreachable", step_floats_unreachable), ("q64_module_off_traps", q64_module_off_traps), ("decode_q64_op", decode_q64_op), ("fetch_module_off_q64", fetch_module_off_q64)];
