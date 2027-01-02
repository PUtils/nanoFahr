(* NTL, the nanoFahr translation layer: what the translator writes and every backend reads (docs/design/translator.md).

   An NTL program is a block for every pc. A block is a list of operations and one exit. It runs on the machine's own state, so nothing
   a program can observe is new here. What NTL makes explicit is what a translation can later move or remove with a proof: the fuel
   charge, the bounds check before an access, and the zero check before a division. Each of them, and each exit, names the pc it stands
   for, so a stop reports the pc the machine would.

   translate gives one block per instruction, and translate_step says one block is one step of the machine. *)
Theory ntl
Ancestors
  machine isolation
Libs
  wordsLib intLib

(* ---- Syntax ---- *)

Datatype:
  nop = NCharge num num                    (* cost, pc: OutOfFuel at pc unless the fuel covers it, else the fuel less the cost *)
      | NLi num word32
      | NMov num num
      | NExt ext num num
      | NAlu alu num num num
      | NSel num num num num                (* dest, condition, then, else: dest := if cond <> 0 then then else else *)
      | NZero num num                      (* register, pc: DivZero at pc if the register is 0 *)
      | NDivu num num num
      | NRemu num num num
      | NDivs num num num
      | NRems num num num
      | NFBin fbin num num num
      | NFCmp fcmp num num num
      | NFUn fun1 num num
      | NCheck num word32 num num          (* base register, offset, bytes, pc: MemFault at pc unless the access is in bounds *)
      | NLoad width num num word32         (* the access, already checked *)
      | NStore width num num word32
      | NSetReg num word64
      | NHost num num                      (* capability, pc: the word call, with its own check *)
      | NHostIo num num                    (* capability, pc: the byte call, with its own checks *)
End

Datatype:
  nexit = XGoto num num                    (* target, pc: the target if inside the code, else BadPc at pc *)
        | XBranch num num num num          (* register, target if it is not 0, target if it is, pc *)
        | XJump num num                    (* register, pc: jr *)
        | XHalt num num                    (* register, pc *)
        | XTrap trap num                   (* trap, pc *)
End

(* ---- Semantics ---- *)

(* A stop: the status, and the pc it stands for. *)
Definition stop_def:
  stop (s : state) pc st = s with <| pc := pc ; stat := st |>
End

Definition set_r_def:
  set_r (s : state) a v = s with regs := set_reg s.regs a v
End

Definition ea_def:
  ea (s : state) b (imm : word32) = w2n (s.regs b + sw2sw imm)
End

(* One operation: INL the state to go on from, or INR the state the run stops in. *)
Definition nop_eval_def:
  nop_eval fo (host : 'w hosts) p op (s : state) (w : 'w) =
    let r = s.regs in
    case op of
    | NCharge n pc => if s.fuel < n then (INR (stop s pc OutOfFuel), w) else (INL (s with fuel := s.fuel - n), w)
    | NLi a imm => (INL (set_r s a (sw2sw imm)), w)
    | NMov a b => (INL (set_r s a (r b)), w)
    | NExt f a b => (INL (set_r s a (ext_eval f (r b))), w)
    | NAlu f a b c => (INL (set_r s a (alu_eval f (r b) (r c))), w)
    | NSel a b c d => (INL (set_r s a (if r b <> 0w then r c else r d)), w)
    | NZero c pc => if r c = 0w then (INR (stop s pc (Trapped DivZero)), w) else (INL s, w)
    | NDivu a b c => (INL (set_r s a (r b // r c)), w)
    | NRemu a b c => (INL (set_r s a (word_mod (r b) (r c))), w)
    | NDivs a b c => (INL (set_r s a (i2w (w2i (r b) quot w2i (r c)))), w)
    | NRems a b c => (INL (set_r s a (i2w (w2i (r b) rem w2i (r c)))), w)
    | NFBin f a b c => (INL (set_r s a (fbin_eval fo f (r b) (r c))), w)
    | NFCmp f a b c => (INL (set_r s a (fcmp_eval f (r b) (r c))), w)
    | NFUn f a b => (INL (set_r s a (fun1_eval fo f (r b))), w)
    | NCheck b imm n pc => if in_bounds p (ea s b imm) n then (INL s, w) else (INR (stop s pc (Trapped MemFault)), w)
    | NLoad wd a b imm => (INL (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))), w)
    | NStore wd a b imm => (INL (s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (r a)), w)
    | NSetReg a v => (INL (set_r s a v), w)
    | NHost cap pc =>
        if p.granted cap then
          let (ret, w') = host.h_word cap (r 1) (r 2) w in (INL (set_r s 0 ret), w')
        else (INR (stop s pc (Trapped BadCap)), w)
    | NHostIo cap pc =>
        if ~p.granted cap then (INR (stop s pc (Trapped BadCap)), w)
        else if ~(in_bounds p (w2n (r 1)) (w2n (r 2)) /\ in_bounds p (w2n (r 3)) (w2n (r 4))) then
          (INR (stop s pc (Trapped MemFault)), w)
        else if ~(w2n (r 2) <= p.io_cap /\ w2n (r 4) <= p.io_cap) then (INR (stop s pc (Trapped IoTooLarge)), w)
        else
          let ((ret, out), w') = host.h_bytes cap (r 5) (read_bytes s.mem (w2n (r 1)) (w2n (r 2))) (w2n (r 4)) w in
          if w2n (r 4) < LENGTH out then (INR (stop s pc (Trapped HostFault)), w')
          else (INL (s with <| regs := set_reg (set_reg r 0 ret) 1 (n2w (LENGTH out)) ;
                               mem := write_bytes s.mem (w2n (r 3)) out |>), w')
End

Definition nops_eval_def:
  nops_eval fo host p [] (s : state) (w : 'w) = (INL s, w) /\
  nops_eval fo host p (op :: ops) s w =
    case nop_eval fo host p op s w of
    | (INL s', w') => nops_eval fo host p ops s' w'
    | (INR s', w') => (INR s', w')
End

(* A jump to t from the instruction at pc: as goto, which keeps the pc on itself when t is outside the code. *)
Definition jump_def:
  jump p (s : state) t pc = if t < p.code_len then s with <| pc := t ; stat := Running |> else stop s pc (Trapped BadPc)
End

Definition nexit_eval_def:
  nexit_eval p (s : state) x =
    case x of
    | XGoto t pc => jump p s t pc
    | XBranch a t1 t2 pc => jump p s (if s.regs a = 0w then t2 else t1) pc
    | XJump a pc => jump p s (w2n (s.regs a)) pc
    | XHalt a pc => stop s pc (Halted (s.regs a))
    | XTrap t pc => stop s pc (Trapped t)
End

(* One block, from a running state at the block's pc; a pc with no block is outside the code. *)
Definition nstep_def:
  nstep fo host p (blocks : num -> (nop list # nexit) option) (s : state) (w : 'w) =
    if s.stat <> Running then (s, w)
    else case blocks s.pc of
         | NONE => if s.fuel < 1 then (s with stat := OutOfFuel, w) else (s with <| fuel := s.fuel - 1 ; stat := Trapped BadPc |>, w)
         | SOME (ops, x) =>
             case nops_eval fo host p ops s w of
             | (INR s', w') => (s', w')
             | (INL s', w') => (nexit_eval p s' x, w')
End

Definition nrun_def:
  nrun fo host p blocks 0 (s : state) (w : 'w) = (s, w) /\
  nrun fo host p blocks (SUC n) s w = let (s', w') = nstep fo host p blocks s w in nrun fo host p blocks n s' w'
End

(* ---- The translation, one block per instruction ---- *)

(* The operations and the exit of instruction i, after its charge. *)
Definition tr_instr_def:
  tr_instr (i : num) ins =
    case ins of
    | Halt a => ([], XHalt a i)
    | Li a imm => ([NLi a imm], XGoto (i + 1) i)
    | Mov a b => ([NMov a b], XGoto (i + 1) i)
    | Ext f a b => ([NExt f a b], XGoto (i + 1) i)
    | Alu f a b c => ([NAlu f a b c], XGoto (i + 1) i)
    | Sel a b c d => ([NSel a b c d], XGoto (i + 1) i)
    | Divu a b c => ([NZero c i; NDivu a b c], XGoto (i + 1) i)
    | Remu a b c => ([NZero c i; NRemu a b c], XGoto (i + 1) i)
    | Divs a b c => ([NZero c i; NDivs a b c], XGoto (i + 1) i)
    | Rems a b c => ([NZero c i; NRems a b c], XGoto (i + 1) i)
    | FBin f a b c => ([NFBin f a b c], XGoto (i + 1) i)
    | FCmp f a b c => ([NFCmp f a b c], XGoto (i + 1) i)
    | FUn f a b => ([NFUn f a b], XGoto (i + 1) i)
    | Load wd a b imm => ([NCheck b imm (width_bytes wd) i; NLoad wd a b imm], XGoto (i + 1) i)
    | Store wd a b imm => ([NCheck b imm (width_bytes wd) i; NStore wd a b imm], XGoto (i + 1) i)
    | Jmp t => ([], XGoto t i)
    | Bnz a t => ([], XBranch a t (i + 1) i)
    | Jal a t => ([NSetReg a (n2w (i + 1))], XGoto t i)
    | Jr a => ([], XJump a i)
    | Host cap => ([NHost cap i], XGoto (i + 1) i)
    | HostIo cap => ([NHostIo cap i], XGoto (i + 1) i)
    | QBin f a b c => ([], XTrap Illegal i)
    | QCmp f a b c => ([], XTrap Illegal i)
    | QNorm a b => ([], XTrap Illegal i)
    | QRound a b c => ([], XTrap Illegal i)
End

Definition tr_block_def:
  tr_block p i =
    case fetch p i of
    | NONE => ([NCharge 1 i], XTrap Illegal i)
    | SOME ins => let (ops, x) = tr_instr i ins in (NCharge (cost ins) i :: ops, x)
End

Definition translate_def:
  translate p = \i. if i < p.code_len then SOME (tr_block p i) else NONE
End

(* ---- One block is one step ---- *)

Theorem stop_here[local]:
  stop s s.pc st = s with stat := st
Proof
  simp[stop_def, state_component_equality]
QED

Theorem goto_jump[local]:
  goto p r m s t = jump p (s with <| regs := r ; mem := m |>) t s.pc
Proof
  rw[goto_def, jump_def, stop_def, state_component_equality]
QED

val ev_ss = [nops_eval_def, nop_eval_def, nexit_eval_def, exec_def, goto_jump, set_r_def, ea_def, stop_here, LET_THM];

(* Every case comes down to the fuel test, which the block makes as its first operation, then the instruction's own effect. *)
val fuel_split = TRY (qmatch_goalsub_rename_tac `if s.fuel < cc then _ else _` >> Cases_on `s.fuel < cc`) >>
  asm_simp_tac (srw_ss()) ev_ss >> TRY (pairarg_tac >> asm_simp_tac (srw_ss()) ev_ss) >>
  simp[jump_def] >> rw[] >> gvs[stop_def, state_component_equality];

Theorem translate_step:
  ~word_bit 1 p.modules ==>
  nstep fo host p (translate p) s w = step fo host p s w
Proof
  strip_tac >>
  simp[nstep_def, step_def, translate_def, step_cost_def] >> Cases_on `s.stat = Running` >> simp[] >>
  reverse (Cases_on `s.pc < p.code_len`) >> simp[] >>
  simp[tr_block_def] >> Cases_on `fetch p s.pc` >> simp ev_ss >- (rw[] >> simp[stop_def, state_component_equality]) >>
  rename1 `fetch p s.pc = SOME ins` >>
  `~is_q64 ins` by metis_tac[fetch_module_off_q64] >>
  Cases_on `ins` >> gvs[is_q64_def] >> simp (tr_instr_def :: ev_ss) >> fuel_split
QED

(* One step, for a single instruction the fetch gives that is not a q64 op: the translated block steps the machine the same, with
   no module hypothesis, because a q64 op cannot arise here (every native backend's ok_ins rejects it, so callers discharge
   ~is_q64 from ok_ins). This is what the per-backend step_ins lemmas use in place of the module-guarded translate_step. *)
Theorem nstep_step_fetch:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ ~is_q64 ins ==>
  nstep fo host p (translate p) s w = step fo host p s w
Proof
  strip_tac >>
  asm_simp_tac (srw_ss()) [nstep_def, step_def, translate_def, step_cost_def, tr_block_def] >>
  Cases_on `ins` >> gvs[is_q64_def] >> simp (tr_instr_def :: ev_ss) >> fuel_split
QED

(* One step, general: the translated blocks step the machine the same whenever every fetched instruction is non-q64, with no
   module hypothesis.  Unlike nstep_step_fetch this does not require the fetch to succeed (a missing fetch traps identically on
   both sides), so loop_correct-style callers discharge the ~is_q64 side from prog_ok over the whole code. *)
Theorem nstep_step:
  (!ins. fetch p s.pc = SOME ins ==> ~is_q64 ins) ==>
  nstep fo host p (translate p) s w = step fo host p s w
Proof
  strip_tac >>
  simp[nstep_def, step_def, translate_def, step_cost_def] >> Cases_on `s.stat = Running` >> simp[] >>
  reverse (Cases_on `s.pc < p.code_len`) >> simp[] >>
  simp[tr_block_def] >> Cases_on `fetch p s.pc` >> simp ev_ss >- (rw[] >> simp[stop_def, state_component_equality]) >>
  rename1 `fetch p s.pc = SOME ins` >>
  `~is_q64 ins` by (first_x_assum irule >> simp[]) >>
  Cases_on `ins` >> gvs[is_q64_def] >> simp (tr_instr_def :: ev_ss) >> fuel_split
QED

(* A block whose exit is a plain goto came from a fetched, non-q64 instruction: a missing fetch or a q64 op both translate to an
   XTrap Illegal exit, so a goto rules them out. The fall-off lemmas use this to reach nstep_step_fetch. *)
Theorem tr_block_goto_fetch:
  SND (tr_block p i) = XGoto t pc ==> ?ins. fetch p i = SOME ins /\ ~is_q64 ins
Proof
  strip_tac >> Cases_on `fetch p i` >> gvs[tr_block_def] >>
  rename1 `fetch p i = SOME ins` >> Cases_on `ins` >> gvs[tr_instr_def, is_q64_def]
QED

(* So a run of the translated blocks is a run of the machine, state and world alike. *)
Theorem translate_run:
  ~word_bit 1 p.modules ==> !n s w. nrun fo host p (translate p) n s w = run fo host n p s w
Proof
  strip_tac >> Induct >> asm_simp_tac (srw_ss()) [nrun_def, run_def, translate_step]
QED
