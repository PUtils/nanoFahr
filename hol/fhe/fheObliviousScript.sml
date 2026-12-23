(* Stage 7 of docs/design/homomorphic.md: obliviousness of a protected region, over NTL.

   The design's security-relevant theorem (point 1 of "What can be proved in HOL4"): for a program the secrecy checker accepts, the
   public trace -- control flow, and nothing of the secret values -- is a function of the public state only. An attacker who owns the
   machine and single-steps it then learns nothing about the secrets from watching the run; only the one result the decrypter reveals
   (stage 6) is ever plaintext.

   This theory is that non-interference for the register-ALU and unconditional-control fragment -- the same fragment stages 4 and 6
   lower and reveal. The public state of a run is (pc, fuel, whether it is still running): pub. The obliviousness checker (ob_prog)
   accepts a block list whose operations are the register ALU/arithmetic/float ops and the fuel charge -- which read and write
   registers but never branch, stop on, address memory by, or call a host with a secret -- and whose exits are unconditional (XGoto)
   or terminal (XHalt, XTrap), never a data-dependent XBranch or XJump. frc produces exactly such a region: if-conversion turns
   branches into selects (decision 6's sel), loops run to their bound, secret memory indexing becomes a public-pattern scan, so
   nothing secret reaches the control state.

   oblivious_non_interference: for a checked program, two runs from states with the same pub -- differing arbitrarily in the register
   and memory contents, i.e. in the secret data -- produce the same public trace and end in states with the same pub. The control the
   machine performs is a function of the public state alone.

   Scope: the public trace modelled here is the control trace (pc, fuel, running). Memory addresses and host calls are part of the
   public trace too; this fragment contains neither (the checker forbids loads, stores and host calls), so they are trivially
   oblivious. Admitting them with secret-dependent addresses needs the register-level secrecy labelling (a taint analysis over
   nop_eval) and the range-bounded scan; that extends ob_prog and pub, and is the next step. *)

Theory fheOblivious
Ancestors
  ntl machine list arithmetic
Libs
  wordsLib

(* ---- The public state and the public trace ---- *)

(* The public control state: where the run is, how much fuel is left, and whether it is still running. It holds nothing of the
   registers or memory -- the secret data. A halt's value and a trap's status payload are not here (the result is revealed only
   through the decrypter), only whether the run still runs. *)
Definition pub_def:
  pub (s:state) = (s.pc, s.fuel, s.stat = Running)
End

(* The public trace of an n-step run: the public state at each step. *)
Definition pub_trace_def:
  pub_trace fo host p blocks 0 (s:state) (w:'w) = [] /\
  pub_trace fo host p blocks (SUC n) s w =
    pub s :: (let (s', w') = nstep fo host p blocks s w in pub_trace fo host p blocks n s' w')
End

(* ---- The obliviousness checker ---- *)

(* An operation is oblivious when it is a register ALU/arithmetic/float op, a conditional select, a move/load-immediate/set-register, or the fuel charge:
   it reads and writes registers and the fuel, but never branches on, stops on (bar fuel, which is public), addresses memory by, or
   calls a host with a value. The data-stopping and data-addressing ops -- NZero, NCheck, NLoad, NStore, NHost, NHostIo -- are
   refused, so no secret reaches the control state or a memory address or the world. *)
Definition ob_nop_def:
  ob_nop op =
    case op of
    | NCharge n pc => T
    | NLi a imm => T
    | NMov a b => T
    | NExt f a b => T
    | NAlu f a b c => T
    | NSel a b c d => T
    | NDivu a b c => T
    | NRemu a b c => T
    | NDivs a b c => T
    | NRems a b c => T
    | NFBin f a b c => T
    | NFCmp f a b c => T
    | NFUn f a b => T
    | NSetReg a v => T
    | _ => F
End

(* An exit is oblivious when the control it transfers is fixed by the program, not by a secret register: an unconditional goto, or a
   terminal halt or trap. A conditional XBranch or an indirect XJump reads a register to decide where to go, so it is refused -- frc
   if-converts such branches away before the region is this fragment. *)
Definition ob_exit_def:
  ob_exit x =
    case x of
    | XGoto t pc => T
    | XHalt a pc => T
    | XTrap t pc => T
    | _ => F
End

Definition ob_block_def:
  ob_block (ops, x) = (EVERY ob_nop ops /\ ob_exit x)
End

Definition ob_prog_def:
  ob_prog (blocks : num -> (nop list # nexit) option) =
    !pc ops x. blocks pc = SOME (ops, x) ==> ob_block (ops, x)
End

(* ---- The public view of one operation's result ---- *)

(* The state inside a nop result, stop or go. *)
Definition res_state_def:
  res_state (r : state + state) = case r of INL s => s | INR s => s
End

(* The public view of a nop result: whether it went on (ISL), and the public state it left. *)
Definition pub_res_def:
  pub_res (r : (state + state) # 'w) = (ISL (FST r), pub (res_state (FST r)))
End

(* An oblivious operation's public result is a function of the operation and the public state it ran from, not of the registers. *)
Theorem ob_nop_pub:
  !op s1 w1 s2 w2.
    ob_nop op /\ pub s1 = pub s2 ==>
    pub_res (nop_eval fo host p op s1 w1) = pub_res (nop_eval fo host p op s2 w2)
Proof
  rpt strip_tac
  \\ Cases_on ‘op’ \\ gvs [ob_nop_def, nop_eval_def, pub_res_def, res_state_def, pub_def, set_r_def, stop_def]
  \\ rw []
QED

(* The same lifted to a block's operation list. *)
Theorem ob_nops_pub:
  !ops s1 w1 s2 w2.
    EVERY ob_nop ops /\ pub s1 = pub s2 ==>
    pub_res (nops_eval fo host p ops s1 w1) = pub_res (nops_eval fo host p ops s2 w2)
Proof
  Induct
  >- rw [nops_eval_def, pub_res_def, res_state_def]
  \\ rpt gen_tac \\ strip_tac \\ fs []
  \\ ‘pub_res (nop_eval fo host p h s1 w1) = pub_res (nop_eval fo host p h s2 w2)’
       by (irule ob_nop_pub \\ fs [])
  \\ simp [nops_eval_def]
  \\ Cases_on ‘nop_eval fo host p h s1 w1’ \\ Cases_on ‘nop_eval fo host p h s2 w2’
  \\ gvs [pub_res_def, res_state_def]
  \\ Cases_on ‘q’ \\ Cases_on ‘q'’ \\ gvs [res_state_def]
  \\ first_x_assum irule \\ fs []
QED

(* An oblivious exit's public result is a function of the exit and the public state. *)
Theorem ob_exit_pub:
  !x s1 s2. ob_exit x /\ pub s1 = pub s2 ==> pub (nexit_eval p s1 x) = pub (nexit_eval p s2 x)
Proof
  rpt strip_tac
  \\ Cases_on ‘x’ \\ gvs [ob_exit_def, nexit_eval_def, jump_def, stop_def, pub_def]
  \\ rw []
QED

(* ---- One block preserves the public state ---- *)

Theorem ob_nstep_pub:
  ob_prog blocks /\ pub s1 = pub s2 ==>
  pub (FST (nstep fo host p blocks s1 w1)) = pub (FST (nstep fo host p blocks s2 w2))
Proof
  strip_tac
  \\ ‘(s1.stat = Running) = (s2.stat = Running) /\ s1.pc = s2.pc /\ s1.fuel = s2.fuel’ by fs [pub_def]
  \\ simp [nstep_def]
  \\ Cases_on ‘s1.stat = Running’ \\ gvs []
  >- (Cases_on ‘blocks s2.pc’ \\ gvs []
      >- (rw [pub_def])
      \\ rename1 ‘SOME bx’ \\ Cases_on ‘bx’
      \\ ‘ob_block (q, r)’ by (fs [ob_prog_def] \\ first_x_assum irule \\ metis_tac [])
      \\ fs [ob_block_def]
      \\ ‘pub_res (nops_eval fo host p q s1 w1) = pub_res (nops_eval fo host p q s2 w2)’
           by (irule ob_nops_pub \\ fs [])
      \\ Cases_on ‘nops_eval fo host p q s1 w1’ \\ Cases_on ‘nops_eval fo host p q s2 w2’
      \\ gvs [pub_res_def, res_state_def]
      \\ Cases_on ‘q'’ \\ Cases_on ‘q''’ \\ gvs [res_state_def]
      \\ irule ob_exit_pub \\ fs [])
  \\ rw [pub_def]
QED

(* ---- Non-interference over a whole run ---- *)

Theorem oblivious_non_interference:
  !n s1 w1 s2 w2.
    ob_prog blocks /\ pub s1 = pub s2 ==>
    pub_trace fo host p blocks n s1 w1 = pub_trace fo host p blocks n s2 w2 /\
    pub (FST (nrun fo host p blocks n s1 w1)) = pub (FST (nrun fo host p blocks n s2 w2))
Proof
  Induct
  >- rw [pub_trace_def, nrun_def]
  \\ rpt gen_tac \\ strip_tac
  \\ ‘pub (FST (nstep fo host p blocks s1 w1)) = pub (FST (nstep fo host p blocks s2 w2))’
       by (irule ob_nstep_pub \\ fs [])
  \\ simp [pub_trace_def, nrun_def]
  \\ Cases_on ‘nstep fo host p blocks s1 w1’ \\ Cases_on ‘nstep fo host p blocks s2 w2’
  \\ gvs []
  \\ first_x_assum irule \\ fs []
QED
