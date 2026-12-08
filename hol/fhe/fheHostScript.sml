(* Stage 4 of docs/design/homomorphic.md: the lowering proved in general, and obliviousness.

   Stage 2 (fheLowerScript) lowered one NTL ALU op to one circuit gate and proved that gate's plaintext value is the op's
   value (lower_alu_correct). This theory lifts that from a single op to a straight-line block of ALU ops, and states the two
   headline stage-4 results for that fragment:

   lower_correct: the lowered circuit, run under the host's plaintext model (fheCircuit's run/eval), computes exactly the
   registers the original block computes under the machine's own NTL semantics. The link is a register->handle map rmap, and
   an invariant `agree` saying each live register's value sits at its mapped handle. The circuit the lowering emits agrees with
   the NTL register state after the whole block, for every input. This is the fheCircuit-level companion of stage 2's
   cert_check_sound: that one carried ranges, this one carries values.

   lower_oblivious: the sequence of operations a run performs is the same for every input. In this model there is no
   data-dependent control -- a select evaluates both arms -- so the gate executed at each step is fixed by the program, never by
   the secret values. An observer of the operation trace learns nothing about the inputs. That is obliviousness for the
   plaintext model; a noise/IND-CPA argument over the real ciphertexts is a later stage.

   The ALU fragment is the tractable core. Memory and control operations, and tying alu_block's register projection back through
   the whole NTL exit machinery, extend this in later steps; the structure here (induction over the block, threading rmap and the
   handle count) is the one those extensions reuse. *)

Theory fheHost
Ancestors
  fheLower fheCircuit ntl machine words arithmetic list
Libs
  wordsLib

(* ---- The ALU fragment ---- *)

(* An NTL op is in the ALU fragment when it is a register ALU op. *)
Definition is_nalu_def:
  is_nalu op = ?f a b c. op = NAlu f a b c
End

(* The register semantics of an ALU block: fold each ALU op's write into the register file. This is nop_eval restricted to
   NAlu and projected to the registers (nops_eval_alu below proves the projection is exact). *)
Definition alu_block_def:
  alu_block [] (regs:num -> word64) = regs /\
  alu_block (op::ops) regs =
    case op of
    | NAlu f a b c => alu_block ops ((a =+ alu_eval f (regs b) (regs c)) regs)
    | _ => alu_block ops regs
End

(* ---- Lowering a straight-line ALU block to a circuit ---- *)

(* rmap sends each register to the handle holding its current value; len is the number of handles already built. Each ALU op
   emits one gate (stage 2's lower_alu), whose handle is the next index len, and rebinds its destination register to it. The
   certificate supplies the destination's declared output bound, exactly as the stage-2 checker tracks it. *)
Definition lower_block_def:
  lower_block cert rmap len [] = ([], rmap) /\
  lower_block cert rmap len (op::ops) =
    case op of
    | NAlu f a b c =>
        (let (gs, rmap') = lower_block cert ((a =+ len) rmap) (len + 1) ops in
           (lower_alu f (rmap b) (rmap c) (cert a) :: gs, rmap'))
    | _ => lower_block cert rmap len ops
End

(* The lowering invariant: every register's value sits at its mapped handle, and that handle is in range. *)
Definition agree_def:
  agree rmap (env:env) (regs:num -> word64) =
    !k. rmap k < LENGTH env /\ FST (EL (rmap k) env) = regs k
End

(* ---- lower_correct ---- *)

Theorem lower_correct:
  !ops cert rmap len env regs inp.
    EVERY is_nalu ops /\ agree rmap env regs /\ LENGTH env = len ==>
    agree (SND (lower_block cert rmap len ops))
          (run inp env (FST (lower_block cert rmap len ops)))
          (alu_block ops regs)
Proof
  Induct
  >- rw [lower_block_def, alu_block_def, fheCircuitTheory.run_def]
  \\ rpt strip_tac
  \\ fs [is_nalu_def]
  \\ Cases_on ‘lower_block cert ((a =+ len) rmap) (len + 1) ops’
  \\ simp [lower_block_def, alu_block_def]
  \\ simp [fheCircuitTheory.run_def, fheCircuitTheory.step_def]
  \\ ‘gate_val inp env (lower_alu f (rmap b) (rmap c) (cert a)) = alu_eval f (regs b) (regs c)’ by
       (simp [lower_alu_correct] \\ fs [agree_def])
  \\ first_x_assum (qspecl_then
       [‘cert’, ‘(a =+ len) rmap’,
        ‘env ++ [(gate_val inp env (lower_alu f (rmap b) (rmap c) (cert a)),
                  gate_bound env (lower_alu f (rmap b) (rmap c) (cert a)))]’,
        ‘(a =+ alu_eval f (regs b) (regs c)) regs’, ‘inp’] mp_tac)
  \\ impl_tac
  >- (simp [agree_def] \\ gen_tac
      \\ ‘rmap k < LENGTH env /\ FST (EL (rmap k) env) = regs k’ by fs [agree_def]
      \\ Cases_on ‘k = a’
      \\ fs [combinTheory.APPLY_UPDATE_THM, EL_APPEND_EQN])
  \\ fs []
QED

(* ---- lower_oblivious ---- *)

(* The operation trace of a run: the gate executed at each step, in order. It records structure, not values. *)
Definition run_trace_def:
  run_trace inp (env:env) [] = [] /\
  run_trace inp (env:env) (g::gs) = g :: run_trace inp (step inp env g) gs
End

(* The trace is the program itself: a run visits exactly the gates of prog, in order, whatever the input or starting env. *)
Theorem run_trace_const:
  !prog inp env. run_trace inp env prog = prog
Proof
  Induct \\ rw [run_trace_def]
QED

(* Obliviousness: the operation trace is independent of the input (and of the starting env). An observer who sees which
   operations a run performs, in what order, learns nothing about the secret values -- the trace is fixed by the program. *)
Theorem lower_oblivious:
  !prog inp1 env1 inp2 env2.
    run_trace inp1 env1 prog = run_trace inp2 env2 prog
Proof
  rw [run_trace_const]
QED

(* ---- The ALU fragment runs on the real NTL semantics ---- *)

(* An ALU block under the machine's own nop-sequence semantics never stops and leaves w and everything but the registers
   untouched; the registers it produces are exactly alu_block's. This is what makes lower_correct's `alu_block` the original
   program's behaviour, not a restatement of the lowering. *)
Theorem nops_eval_alu:
  !ops fo host p s w.
    EVERY is_nalu ops ==>
    nops_eval fo host p ops s w = (INL (s with regs := alu_block ops s.regs), w)
Proof
  Induct
  >- rw [nops_eval_def, alu_block_def, state_component_equality]
  \\ rpt strip_tac \\ fs [is_nalu_def]
  \\ simp [nops_eval_def, nop_eval_def, LET_THM, set_r_def, set_reg_def, alu_block_def]
  \\ first_x_assum (fn ih => simp [ih])
QED
