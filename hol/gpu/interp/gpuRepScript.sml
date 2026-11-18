(* How the interpreter's Pancake memory holds a dispatch: the kernel as a tree of nodes, a thread's context and registers, and what the
   value operations of gpuops.pnk must do. These are the definitions to read first when judging the interpreter's proofs. *)
Theory gpuRep
Ancestors
  panSem panLang gpuProg gpuMachine
Libs
  preamble wordsLib

(* A cell read only: in the readable set ro, holding v. *)
Definition cell_def:
  cell (M : word64 -> 64 word_lab) ro a v <=> a IN ro /\ M a = Word v
End

(* The expression node at a. A child is the address of its node; operations are their numbers. *)
Definition exp_at_def:
  exp_at M ro a (Const w) = (cell M ro a 0w /\ cell M ro (a + 8w) (w2w w)) /\
  exp_at M ro a (Reg r) = (cell M ro a 1w /\ cell M ro (a + 8w) (n2w r)) /\
  exp_at M ro a GlobalId = cell M ro a 2w /\
  exp_at M ro a LocalId = cell M ro a 3w /\
  exp_at M ro a GroupId = cell M ro a 4w /\
  exp_at M ro a GroupSize = cell M ro a 5w /\
  exp_at M ro a NumGroups = cell M ro a 6w /\
  exp_at M ro a (Un op e) =
    (cell M ro a 7w /\ cell M ro (a + 8w) (n2w (unop2num op)) /\ ?b. cell M ro (a + 16w) b /\ exp_at M ro b e) /\
  exp_at M ro a (Bin op e1 e2) =
    (cell M ro a 8w /\ cell M ro (a + 8w) (n2w (binop2num op)) /\
     ?b c. cell M ro (a + 16w) b /\ exp_at M ro b e1 /\ cell M ro (a + 24w) c /\ exp_at M ro c e2)
End

(* Every register an expression names is below nr. *)
Definition exp_regs_def:
  exp_regs nr (Reg r) = (r < nr) /\
  exp_regs nr (Un op e) = exp_regs nr e /\
  exp_regs nr (Bin op e1 e2) = (exp_regs nr e1 /\ exp_regs nr e2) /\
  exp_regs nr _ = T
End

(* A thread's nr registers, zero-extended, one cell each from rg. *)
Definition regs_at_def:
  regs_at (M : word64 -> 64 word_lab) dm rg nr (regs : num -> word32) <=>
    8 * nr < 2 ** 64 /\
    !r. r < nr ==> rg + n2w (8 * r) IN dm /\ M (rg + n2w (8 * r)) = Word (w2w (regs r))
End

(* The control block's cells for the thread being run: its registers, and its ids and the shape, as 32-bit values. *)
Definition ctx_at_def:
  ctx_at (M : word64 -> 64 word_lab) dm k nr env th <=>
    ?rg. k + 112w IN dm /\ M (k + 112w) = Word rg /\ regs_at M dm rg nr th.regs /\
         k + 120w IN dm /\ M (k + 120w) = Word (w2w (n2w th.tid : word32)) /\
         k + 128w IN dm /\ M (k + 128w) = Word (w2w (n2w (th.tid MOD env.gs) : word32)) /\
         k + 136w IN dm /\ M (k + 136w) = Word (w2w (n2w (th.tid DIV env.gs) : word32)) /\
         k + 144w IN dm /\ M (k + 144w) = Word (w2w (n2w env.gs : word32)) /\
         k + 152w IN dm /\ M (k + 152w) = Word (w2w (n2w env.ngroups : word32))
End

(* What a value operation may cost in clock. *)
Definition op_clock_def:
  op_clock = 4096n
End

(* The value operations, as calls: un, bin and atom take an operation's number and 32-bit values zero-extended, give the result the
   definition does, zero-extended, change nothing else, and use at most op_clock. gpuops.pnk's are proved to; the interpreter's proofs
   assume only this of them. *)
Definition ops_ok_def:
  ops_ok (code : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) (:'ffi) <=>
    (!(t : (64, 'ffi) panSem$state) rt p1 e1 e2 op x.
       t.code = code /\ op_clock <= t.clock /\
       eval t e1 = SOME (ValWord (n2w (unop2num op))) /\ eval t e2 = SOME (ValWord (w2w x)) ==>
       ?ck. t.clock - op_clock <= ck /\ ck < t.clock /\
            evaluate (DecCall rt One «un» [e1; e2] p1, t) =
              (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                (evaluate (p1, set_var rt (ValWord (w2w (unop op x))) (t with clock := ck)))) /\
    (!(t : (64, 'ffi) panSem$state) rt p1 e1 e2 e3 op x y.
       t.code = code /\ op_clock <= t.clock /\
       eval t e1 = SOME (ValWord (n2w (binop2num op))) /\ eval t e2 = SOME (ValWord (w2w x)) /\
       eval t e3 = SOME (ValWord (w2w y)) ==>
       ?ck. t.clock - op_clock <= ck /\ ck < t.clock /\
            evaluate (DecCall rt One «bin» [e1; e2; e3] p1, t) =
              (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                (evaluate (p1, set_var rt (ValWord (w2w (binop op x y))) (t with clock := ck)))) /\
    (!(t : (64, 'ffi) panSem$state) rt p1 e1 e2 e3 op (v : word32) (x : word32).
       t.code = code /\ op_clock <= t.clock /\
       eval t e1 = SOME (ValWord (n2w (aop2num op))) /\ eval t e2 = SOME (ValWord (w2w v)) /\
       eval t e3 = SOME (ValWord (w2w x)) ==>
       ?ck. t.clock - op_clock <= ck /\ ck < t.clock /\
            evaluate (DecCall rt One «atom» [e1; e2; e3] p1, t) =
              (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                (evaluate (p1, set_var rt (ValWord (w2w (aop op v x))) (t with clock := ck))))
End

(* How much clock evaluating an expression may use. *)
Definition ecost_def:
  ecost (Un op e) = ecost e + op_clock + 2 /\
  ecost (Bin op e1 e2) = ecost e1 + ecost e2 + op_clock + 3 /\
  ecost _ = 0
End
