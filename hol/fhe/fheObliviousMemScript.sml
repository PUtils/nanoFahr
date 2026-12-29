(* Stage 7 of docs/design/homomorphic.md, memory operations: the full secrecy non-interference, with a register labelling.

   fheObliviousScript proved the control trace oblivious for the fragment with no memory and no data-dependent control. This theory
   adds the register secrecy labelling the design's point 1 calls for, and with it admits what that fragment refused: loads and stores
   whose address is public, bounds and zero checks on public registers, and branches and jumps on public registers -- while the data
   they move may be secret. It then proves the real non-interference: the control trace, and the memory-access trace (the addresses
   and sizes touched, in order), are functions of the public state only, not of the secret values.

   sec : num -> bool labels each register secret or public. A program is well-labelled (wl_prog) when every write to a public register
   reads only public registers (no secret flows to a public one), every memory address and every control decision reads only public
   registers, and no host is called. frc produces exactly this: a `secret u64` (decision 5) taints a register, if-conversion keeps
   branches on public registers (decision 6's sel carries the secret choice instead), loops run to a public bound, and secret indexing
   becomes a scan over a public address range -- so the address pattern is public even when the index is secret.

   view sec s is the low view of a state: its public control (pc, fuel, whether running) and its public registers, the secret ones
   erased. Two states are low-equivalent (low) when their views are equal -- they may differ arbitrarily in the secret registers and in
   memory. secrecy_non_interference: for a well-labelled program, two low-equivalent states produce the same control trace, the same
   memory-access trace, and end low-equivalent. The secret data never reaches the control the machine performs nor the addresses it
   touches; an attacker who single-steps it, watching control and memory, learns nothing of the secrets.

   Scope: the loaded datum of a public-addressed load is treated as secret (the labelling requires the destination secret), which is the
   crypt-region case -- memory holds the secrets. Admitting public memory read into public registers needs public-memory agreement in
   low, a conservative extension of this. *)

Theory fheObliviousMem
Ancestors
  fheOblivious ntl machine list arithmetic
Libs
  wordsLib

(* ---- The register labelling and the low view ---- *)

(* The low view of a state: public control, and the registers with the secret ones erased. Two states with equal views agree on all
   public data and differ only in secrets. *)
Definition view_def:
  view (sec:num->bool) (s:state) =
    (s.pc, s.fuel, s.stat = Running, (\k. if sec k then (0w:word64) else s.regs k))
End

Definition low_def:
  low sec s1 s2 = (view sec s1 = view sec s2)
End

(* ---- Well-labelledness ---- *)

(* An operation is well-labelled when a public destination is written only from public sources, every address register is public, and
   no host is called and no v128 instruction is run. A load's destination is required secret (memory holds the region's secrets); a store's value may be secret. *)
Definition wl_nop_def:
  wl_nop sec op =
    case op of
    | NCharge n pc => T
    | NLi a imm => T
    | NSetReg a v => T
    | NMov a b => (~sec a ==> ~sec b)
    | NExt f a b => (~sec a ==> ~sec b)
    | NFUn f a b => (~sec a ==> ~sec b)
    | NAlu f a b c => (~sec a ==> ~sec b /\ ~sec c)
    | NSel a b c d => (~sec a ==> ~sec b /\ ~sec c /\ ~sec d)
    | NDivu a b c => (~sec a ==> ~sec b /\ ~sec c)
    | NRemu a b c => (~sec a ==> ~sec b /\ ~sec c)
    | NDivs a b c => (~sec a ==> ~sec b /\ ~sec c)
    | NRems a b c => (~sec a ==> ~sec b /\ ~sec c)
    | NFBin f a b c => (~sec a ==> ~sec b /\ ~sec c)
    | NFCmp f a b c => (~sec a ==> ~sec b /\ ~sec c)
    | NZero c pc => ~sec c
    | NCheck b imm n pc => ~sec b
    | NLoad wd a b imm => (~sec b /\ sec a)
    | NStore wd a b imm => ~sec b
    | NHost cap pc => F
    | NHostIo cap pc => F
    | NVec ins => F
End

Definition wl_exit_def:
  wl_exit sec x =
    case x of
    | XGoto t pc => T
    | XBranch a t1 t2 pc => ~sec a
    | XJump a pc => ~sec a
    | XHalt a pc => T
    | XTrap t pc => T
End

Definition wl_block_def:
  wl_block sec (ops, x) = (EVERY (wl_nop sec) ops /\ wl_exit sec x)
End

Definition wl_prog_def:
  wl_prog sec (blocks : num -> (nop list # nexit) option) =
    !pc ops x. blocks pc = SOME (ops, x) ==> wl_block sec (ops, x)
End

(* ---- The memory-access trace ---- *)

(* The memory a single operation touches: a load or a store at its effective address, of its width; everything else touches none. The
   address is read from registers, so it is observable; the datum is not. *)
Definition acc_def:
  acc (s:state) op =
    case op of
    | NLoad wd a b imm => [(ea s b imm, width_bytes wd, F)]
    | NStore wd a b imm => [(ea s b imm, width_bytes wd, T)]
    | _ => ([] : (num # num # bool) list)
End

(* The accesses a block's operations make, in order, up to the first that stops. *)
Definition nops_acc_def:
  nops_acc fo host p [] (s:state) (w:'w) = ([] : (num # num # bool) list) /\
  nops_acc fo host p (op :: ops) s w =
    acc s op ++
    (case nop_eval fo host p op s w of
     | (INL s', w') => nops_acc fo host p ops s' w'
     | (INR s', w') => [])
End

(* The accesses one block makes from a running state: none if it is stopped or its pc has no block. *)
Definition step_acc_def:
  step_acc fo host p blocks (s:state) (w:'w) =
    if s.stat <> Running then ([] : (num # num # bool) list)
    else case blocks s.pc of NONE => [] | SOME (ops, x) => nops_acc fo host p ops s w
End

(* ---- One operation respects the low view ---- *)

(* The low view's register part, read off: public registers agree. *)
Theorem view_regs:
  low sec s1 s2 ==> !k. ~sec k ==> s1.regs k = s2.regs k
Proof
  rw [low_def, view_def, FUN_EQ_THM]
  \\ first_x_assum (qspec_then ‘k’ mp_tac) \\ rw []
QED

Theorem view_pub:
  low sec s1 s2 ==> s1.pc = s2.pc /\ s1.fuel = s2.fuel /\ (s1.stat = Running <=> s2.stat = Running)
Proof
  rw [low_def, view_def]
QED

(* The access an operation makes, whether it stops, and the low view it leaves, are all functions of the operation and the low view it
   ran from -- not of the secret registers or the memory. *)
Theorem wl_nop_low:
  !sec op s1 w1 s2 w2.
    wl_nop sec op /\ low sec s1 s2 ==>
    acc s1 op = acc s2 op /\
    ISL (FST (nop_eval fo host p op s1 w1)) = ISL (FST (nop_eval fo host p op s2 w2)) /\
    low sec (res_state (FST (nop_eval fo host p op s1 w1)))
            (res_state (FST (nop_eval fo host p op s2 w2)))
Proof
  rpt gen_tac \\ strip_tac
  \\ imp_res_tac view_pub \\ imp_res_tac view_regs
  \\ Cases_on ‘op’ \\ fs [wl_nop_def]
  \\ gvs [nop_eval_def, acc_def, res_state_def, low_def, view_def, set_r_def, set_reg_def,
          stop_def, ea_def, combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM]
  \\ rw [] \\ gvs [combinTheory.APPLY_UPDATE_THM]
  \\ metis_tac []
QED

(* Lifted to a block's operation list: the access list, whether it stops, and the low view it leaves. *)
Theorem wl_nops_low:
  !ops s1 w1 s2 w2.
    EVERY (wl_nop sec) ops /\ low sec s1 s2 ==>
    nops_acc fo host p ops s1 w1 = nops_acc fo host p ops s2 w2 /\
    ISL (FST (nops_eval fo host p ops s1 w1)) = ISL (FST (nops_eval fo host p ops s2 w2)) /\
    low sec (res_state (FST (nops_eval fo host p ops s1 w1)))
            (res_state (FST (nops_eval fo host p ops s2 w2)))
Proof
  Induct
  >- (rw [nops_acc_def, nops_eval_def, res_state_def])
  \\ rpt gen_tac \\ strip_tac \\ fs []
  \\ ‘acc s1 h = acc s2 h /\
      ISL (FST (nop_eval fo host p h s1 w1)) = ISL (FST (nop_eval fo host p h s2 w2)) /\
      low sec (res_state (FST (nop_eval fo host p h s1 w1)))
              (res_state (FST (nop_eval fo host p h s2 w2)))’
       by (irule wl_nop_low \\ fs [])
  \\ simp [nops_acc_def, nops_eval_def]
  \\ Cases_on ‘nop_eval fo host p h s1 w1’ \\ Cases_on ‘nop_eval fo host p h s2 w2’
  \\ gvs [res_state_def]
  \\ Cases_on ‘q’ \\ Cases_on ‘q'’ \\ gvs [res_state_def]
  \\ first_x_assum irule \\ fs []
QED

(* An oblivious exit leaves the low view a function of the exit and the low view. *)
Theorem wl_exit_low:
  !x s1 s2. wl_exit sec x /\ low sec s1 s2 ==> low sec (nexit_eval p s1 x) (nexit_eval p s2 x)
Proof
  rpt gen_tac \\ strip_tac
  \\ imp_res_tac view_pub \\ imp_res_tac view_regs
  \\ Cases_on ‘x’ \\ fs [wl_exit_def]
  \\ gvs [nexit_eval_def, jump_def, stop_def, low_def, view_def, FUN_EQ_THM]
  \\ rw [] \\ gvs []
  \\ metis_tac []
QED

(* ---- One block respects the low view, and makes the same accesses ---- *)

Theorem wl_nstep_low:
  wl_prog sec blocks /\ low sec s1 s2 ==>
  low sec (FST (nstep fo host p blocks s1 w1)) (FST (nstep fo host p blocks s2 w2))
Proof
  strip_tac
  \\ ‘(s1.stat = Running) = (s2.stat = Running) /\ s1.pc = s2.pc /\ s1.fuel = s2.fuel’ by fs [low_def, view_def]
  \\ simp [nstep_def]
  \\ Cases_on ‘s1.stat = Running’ \\ gvs []
  >- (Cases_on ‘blocks s2.pc’ \\ gvs []
      >- (rw [low_def, view_def] \\ gvs [low_def, view_def])
      \\ rename1 ‘SOME bx’ \\ Cases_on ‘bx’
      \\ ‘wl_block sec (q, r)’ by (fs [wl_prog_def] \\ first_x_assum irule \\ metis_tac [])
      \\ fs [wl_block_def]
      \\ ‘nops_acc fo host p q s1 w1 = nops_acc fo host p q s2 w2 /\
          ISL (FST (nops_eval fo host p q s1 w1)) = ISL (FST (nops_eval fo host p q s2 w2)) /\
          low sec (res_state (FST (nops_eval fo host p q s1 w1)))
                  (res_state (FST (nops_eval fo host p q s2 w2)))’
           by (irule wl_nops_low \\ fs [])
      \\ Cases_on ‘nops_eval fo host p q s1 w1’ \\ Cases_on ‘nops_eval fo host p q s2 w2’
      \\ gvs [res_state_def]
      \\ Cases_on ‘q'’ \\ Cases_on ‘q''’ \\ gvs [res_state_def]
      \\ irule wl_exit_low \\ fs [])
  \\ gvs [low_def, view_def]
QED

(* And one block makes the same memory accesses from low-equivalent states: the addresses come from public registers. *)
Theorem wl_step_acc:
  wl_prog sec blocks /\ low sec s1 s2 ==>
  step_acc fo host p blocks s1 w1 = step_acc fo host p blocks s2 w2
Proof
  strip_tac
  \\ ‘(s1.stat = Running) = (s2.stat = Running) /\ s1.pc = s2.pc /\ s1.fuel = s2.fuel’ by fs [low_def, view_def]
  \\ simp [step_acc_def]
  \\ Cases_on ‘s1.stat = Running’ \\ gvs []
  \\ Cases_on ‘blocks s2.pc’ \\ gvs []
  \\ rename1 ‘SOME bx’ \\ Cases_on ‘bx’
  \\ ‘wl_block sec (q, r)’ by (fs [wl_prog_def] \\ first_x_assum irule \\ metis_tac [])
  \\ fs [wl_block_def]
  \\ ‘nops_acc fo host p q s1 w1 = nops_acc fo host p q s2 w2 /\
      ISL (FST (nops_eval fo host p q s1 w1)) = ISL (FST (nops_eval fo host p q s2 w2)) /\
      low sec (res_state (FST (nops_eval fo host p q s1 w1)))
              (res_state (FST (nops_eval fo host p q s2 w2)))’
       by (irule wl_nops_low \\ fs [])
  \\ fs []
QED

(* ---- Non-interference over a whole run ---- *)

(* The memory-access trace of an n-step run: the accesses each step makes, concatenated. *)
Definition mem_trace_def:
  mem_trace fo host p blocks 0 (s:state) (w:'w) = ([] : (num # num # bool) list) /\
  mem_trace fo host p blocks (SUC n) s w =
    step_acc fo host p blocks s w ++
    (let (s', w') = nstep fo host p blocks s w in mem_trace fo host p blocks n s' w')
End

(* The headline: for a well-labelled program, two low-equivalent states run to low-equivalent states and make the same memory-access
   trace. The secret data reaches neither the control the machine performs (the low view is preserved) nor the addresses it touches. *)
Theorem secrecy_non_interference:
  !n s1 w1 s2 w2.
    wl_prog sec blocks /\ low sec s1 s2 ==>
    mem_trace fo host p blocks n s1 w1 = mem_trace fo host p blocks n s2 w2 /\
    low sec (FST (nrun fo host p blocks n s1 w1)) (FST (nrun fo host p blocks n s2 w2))
Proof
  Induct
  >- (rw [mem_trace_def, nrun_def] \\ fs [])
  \\ rpt gen_tac \\ strip_tac
  \\ ‘low sec (FST (nstep fo host p blocks s1 w1)) (FST (nstep fo host p blocks s2 w2))’
       by (irule wl_nstep_low \\ fs [])
  \\ ‘step_acc fo host p blocks s1 w1 = step_acc fo host p blocks s2 w2’
       by (match_mp_tac wl_step_acc \\ fs [])
  \\ simp [mem_trace_def, nrun_def]
  \\ Cases_on ‘nstep fo host p blocks s1 w1’ \\ Cases_on ‘nstep fo host p blocks s2 w2’
  \\ gvs [listTheory.APPEND_11]
  \\ first_x_assum irule \\ fs []
QED
