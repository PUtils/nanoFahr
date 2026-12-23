(* Stage 8 of docs/design/homomorphic.md (SPEED), lever 1: static carries.

   A programmable bootstrap dominates every encrypted op; the measured cliff is the 64-bit multiply at 1772 PBS
   (hol/fhe/host/RESULTS.md). One lever against it is to place the carry-cleaning bootstraps *statically*: a radix value
   accumulates in its carry space under additions and must be normalised (one bootstrap) before the accumulation would
   overflow, but a naive lowering normalises after every op. frc's proved static ranges (fheCircuit's bound accounting,
   eval_in_bounds) say exactly where a normalisation is forced and where it is not, so the schedule can drop the ones the
   bound makes unnecessary.

   Per the settled decision 7, this lever is a *conservative, semantics-preserving extension of the scalar circuit*, added
   as a lemma rather than a rewrite of the landed stage-1..6 theorems. A carry-clean / normalisation is modelled as the
   value-preserving programmable bootstrap GPbs (\x. x) a ob: it copies handle a's value (so it changes no plaintext), it
   resets the noise to fresh (fheNoise), and it is a bootstrap (is_boot). Placement is then a pure cost/noise decision:

   - eval_norm_snoc: appending a normalisation of handle a to any circuit leaves the circuit's own handle values unchanged
     and appends a copy of handle a's value. So a carry-clean is a value-preserving extension of the circuit, wherever it
     is placed -- the formal licence that the scheduler may insert or drop carries without changing the result, which is
     what the lever needs. run_norm_snoc / run_append are the underlying run-level facts.
   - lower_cblock lowers a straight-line ALU block exactly as stage 4's lower_block does, but after each op may (by an
     arbitrary placement policy pol) append one normalisation and rebind the destination register to it.
   - lower_cblock_oblivious / norm_oblivious: the two cheap "from the start" obligations of decision 7, discharged for this
     lever. The operation trace of a carry-aware run (and of any circuit with a normalisation inserted) is a function of
     the public program only (the lowering takes no input), so an observer of the trace learns nothing about the secret
     values -- an instance of fheHost's lower_oblivious. The noise side is per-ciphertext already (fheNoise), and a
     normalisation resets it to fresh (norm_gate_noise).

   What is deliberately *not* yet claimed here: (a) that the recursive carry-aware lowering computes exactly the original
   block's registers for every policy -- the gate-level value preservation is eval_norm_snoc, and lifting it through
   lower_cblock's register->handle bookkeeping is the next step (the agree_append / agree_rebind helpers below are for it);
   (b) that a given sparse policy keeps the whole run under the noise threshold -- the paired noise-soundness obligation,
   which needs a combined value+bound+noise invariant (the bound half is fheCircuit's, the noise half fheNoise's). The
   headline measured win -- fewer bootstraps than the dense baseline -- is a count, settled in the stage-8 harness. *)

Theory fheCarry
Ancestors
  fheHost fheLower fheNoise fheCircuit ntl machine words arithmetic list
Libs
  wordsLib

(* ---- A carry-clean / normalisation gate ---- *)

(* The value-preserving programmable bootstrap: copies handle a, declared to land below ob. In TFHE this is the carry
   propagation that cleans a block; here it is the identity table, so it resets noise without changing the value. *)
Definition norm_gate_def:
  norm_gate (a:num) (ob:num) = GPbs (\x. x) a ob
End

(* It copies the value of the handle it reads. *)
Theorem norm_gate_val:
  !inp env a ob. gate_val inp env (norm_gate a ob) = FST (EL a env)
Proof
  simp [norm_gate_def, gate_val_def]
QED

(* Its declared bound is ob; choosing ob = the input's bound preserves the bound exactly. *)
Theorem norm_gate_bound:
  !env a ob. gate_bound env (norm_gate a ob) = ob
Proof
  simp [norm_gate_def, gate_bound_def]
QED

(* It is well formed whenever its handle is in range and ob is at least the handle's bound. *)
Theorem norm_gate_ok:
  !inp env a ob.
    a < LENGTH env /\ SND (EL a env) <= ob ==> ok_gate inp env (norm_gate a ob)
Proof
  rw [norm_gate_def, ok_gate_def] \\ decide_tac
QED

(* It resets the noise to fresh, as any bootstrap does. *)
Theorem norm_gate_noise:
  !p nenv a ob. ngate p nenv (norm_gate a ob) = p.fresh
Proof
  simp [norm_gate_def, ngate_def]
QED

(* It is a bootstrap: it is what carries the per-bootstrap failure probability and what the static placement is counting. *)
Theorem norm_gate_is_boot:
  !a ob. is_boot (norm_gate a ob)
Proof
  simp [norm_gate_def, is_boot_def]
QED

(* ---- Carry placement is a value-preserving extension of the circuit ---- *)

(* Running a prefix then a suffix is running the suffix from the prefix's result. *)
Theorem run_append:
  !prog gs inp env. run inp env (prog ++ gs) = run inp (run inp env prog) gs
Proof
  Induct \\ rw [fheCircuitTheory.run_def]
QED

(* A single normalisation appends a handle holding a copy of the handle it reads, with bound ob. *)
Theorem run_norm_snoc:
  !inp env a ob. run inp env [norm_gate a ob] = env ++ [(FST (EL a env), ob)]
Proof
  rw [fheCircuitTheory.run_def, fheCircuitTheory.step_def, norm_gate_val, norm_gate_bound]
QED

(* Appending a normalisation of handle a to any circuit leaves that circuit's handle values unchanged and appends a copy of
   handle a's value. A carry-clean is thus a value-preserving extension: where carries sit never changes the result. *)
Theorem eval_norm_snoc:
  !inp prog a ob.
    eval inp (prog ++ [norm_gate a ob]) =
    eval inp prog ++ [FST (EL a (run inp [] prog))]
Proof
  rw [eval_def, run_append, run_norm_snoc, MAP_APPEND]
QED

(* Obliviousness preserved: inserting a normalisation keeps the operation trace a function of the public program only. *)
Theorem norm_oblivious:
  !prog a ob inp1 env1 inp2 env2.
    run_trace inp1 env1 (prog ++ [norm_gate a ob]) =
    run_trace inp2 env2 (prog ++ [norm_gate a ob])
Proof
  rw [fheHostTheory.run_trace_const]
QED

(* ---- agree helpers: appending a handle, and rebinding a register to a handle (for the recursive lowering, next step) ---- *)

(* Appending a handle at the end of the environment disturbs no existing register->handle mapping, because every mapped
   handle index is already in range. *)
Theorem agree_append:
  !rmap env regs p. agree rmap env regs ==> agree rmap (env ++ [p]) regs
Proof
  rw [agree_def]
  \\ ‘rmap k < LENGTH env /\ FST (EL (rmap k) env) = regs k’ by fs [agree_def]
  \\ fs [EL_APPEND_EQN]
QED

(* Rebinding register d to a handle idx that holds value v, and setting d's register value to v, preserves agreement. *)
Theorem agree_rebind:
  !rmap env regs d idx v.
    agree rmap env regs /\ idx < LENGTH env /\ FST (EL idx env) = v ==>
    agree ((d =+ idx) rmap) env ((d =+ v) regs)
Proof
  rw [agree_def, combinTheory.APPLY_UPDATE_THM]
  \\ Cases_on ‘k = d’ \\ fs [agree_def]
QED

(* ---- Carry-aware lowering of a straight-line ALU block ---- *)

(* As stage 4's lower_block, but after each ALU op the policy pol may append one normalisation of the destination and rebind
   the destination register to the normalised handle. pol is an arbitrary function of the destination register (in a real
   compiler it is driven by the static bound: normalise when the accumulated range would overflow the block). Its
   obliviousness is proved below; its functional correctness against alu_block (lifting eval_norm_snoc through the
   register->handle bookkeeping, for every pol) is the next step. *)
Definition lower_cblock_def:
  lower_cblock cert pol rmap len [] = ([], rmap) /\
  lower_cblock cert pol rmap len (op::ops) =
    case op of
    | NAlu f a b c =>
        (if pol a then
           (let (gs, rmap') = lower_cblock cert pol ((a =+ (len + 1)) rmap) (len + 2) ops in
              (lower_alu f (rmap b) (rmap c) (cert a) :: norm_gate len (cert a) :: gs, rmap'))
         else
           (let (gs, rmap') = lower_cblock cert pol ((a =+ len) rmap) (len + 1) ops in
              (lower_alu f (rmap b) (rmap c) (cert a) :: gs, rmap')))
    | _ => lower_cblock cert pol rmap len ops
End

(* ---- Obliviousness of the carry-aware lowering: a cheap "from the start" obligation of decision 7 ---- *)

(* The operation trace of the carry-aware run is the emitted gate list itself, so it is a function of the public program
   only (lower_cblock takes no input): it is identical for every pair of inputs and starting environments. An observer of
   which operations the run performs, in what order, learns nothing about the secret values. An instance of fheHost's
   lower_oblivious; stated here so each lever discharges the side-condition explicitly. *)
Theorem lower_cblock_oblivious:
  !cert pol rmap len ops inp1 env1 inp2 env2.
    run_trace inp1 env1 (FST (lower_cblock cert pol rmap len ops)) =
    run_trace inp2 env2 (FST (lower_cblock cert pol rmap len ops))
Proof
  rw [fheHostTheory.run_trace_const]
QED
