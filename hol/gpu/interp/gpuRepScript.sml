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

(* The operations gpuops.pnk has: every integer one, and float negation and absolute value. The other float operations wait for
   binary32 in software. *)
Definition un_impl_def:
  un_impl op <=> unop2num op < 4
End

Definition bin_impl_def:
  bin_impl op <=> binop2num op < 19
End

(* Every register an expression names is below nr, and every operation it uses is one gpuops.pnk has. *)
Definition exp_regs_def:
  exp_regs nr (Reg r) = (r < nr) /\
  exp_regs nr (Un op e) = (un_impl op /\ exp_regs nr e) /\
  exp_regs nr (Bin op e1 e2) = (bin_impl op /\ exp_regs nr e1 /\ exp_regs nr e2) /\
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
   definition does, zero-extended, change nothing else, and use at most op_clock, for every operation gpuops.pnk has. gpuOps proves
   gpuops.pnk's do; the interpreter's proofs assume only this of them. *)
Definition ops_ok_def:
  ops_ok (code : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) (:'ffi) <=>
    (!(t : (64, 'ffi) panSem$state) rt p1 e1 e2 op x.
       t.code = code /\ op_clock <= t.clock /\ un_impl op /\
       eval t e1 = SOME (ValWord (n2w (unop2num op))) /\ eval t e2 = SOME (ValWord (w2w x)) ==>
       ?ck. t.clock - op_clock <= ck /\ ck < t.clock /\
            evaluate (DecCall rt One «un» [e1; e2] p1, t) =
              (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                (evaluate (p1, set_var rt (ValWord (w2w (unop op x))) (t with clock := ck)))) /\
    (!(t : (64, 'ffi) panSem$state) rt p1 e1 e2 e3 op x y.
       t.code = code /\ op_clock <= t.clock /\ bin_impl op /\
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

(* ---- Statements, frames and the thread being run ---- *)

Definition spc_def:
  spc Shared = (0w : word64) /\ spc (Buf b) = n2w (b + 1)
End

(* The statement node at a. *)
Definition stmt_at_def:
  stmt_at M ro a Skip = cell M ro a 0w /\
  stmt_at M ro a (Set r e) =
    (cell M ro a 1w /\ cell M ro (a + 8w) (n2w r) /\ ?x. cell M ro (a + 16w) x /\ exp_at M ro x e) /\
  stmt_at M ro a (Load r sp e) =
    (cell M ro a 2w /\ cell M ro (a + 8w) (n2w r) /\ cell M ro (a + 16w) (spc sp) /\
     ?x. cell M ro (a + 24w) x /\ exp_at M ro x e) /\
  stmt_at M ro a (Store sp e1 e2) =
    (cell M ro a 3w /\ cell M ro (a + 8w) (spc sp) /\
     ?x y. cell M ro (a + 16w) x /\ exp_at M ro x e1 /\ cell M ro (a + 24w) y /\ exp_at M ro y e2) /\
  stmt_at M ro a (Atomic op sp e1 e2) =
    (cell M ro a 4w /\ cell M ro (a + 8w) (n2w (aop2num op)) /\ cell M ro (a + 16w) (spc sp) /\
     ?x y. cell M ro (a + 24w) x /\ exp_at M ro x e1 /\ cell M ro (a + 32w) y /\ exp_at M ro y e2) /\
  stmt_at M ro a Barrier = cell M ro a 5w /\
  stmt_at M ro a (Seq s1 s2) =
    (cell M ro a 6w /\ ?x y. cell M ro (a + 8w) x /\ stmt_at M ro x s1 /\ cell M ro (a + 16w) y /\ stmt_at M ro y s2) /\
  stmt_at M ro a (If e s1 s2) =
    (cell M ro a 7w /\
     ?x y z. cell M ro (a + 8w) x /\ exp_at M ro x e /\ cell M ro (a + 16w) y /\ stmt_at M ro y s1 /\
             cell M ro (a + 24w) z /\ stmt_at M ro z s2) /\
  stmt_at M ro a (Loop r b s) =
    (cell M ro a 8w /\ cell M ro (a + 8w) (n2w r) /\ cell M ro (a + 16w) (n2w b) /\
     ?x. cell M ro (a + 24w) x /\ stmt_at M ro x s)
End

(* What the loader guarantees of a kernel: its registers are below nr, it uses only operations gpuops.pnk has, and the numbers it
   holds fit in a cell. *)
Definition sp_ok_def:
  sp_ok (Buf b) = (b < 2 ** 32) /\ sp_ok Shared = T
End

Definition stmt_ok_def:
  stmt_ok nr (Set r e) = (r < nr /\ exp_regs nr e) /\
  stmt_ok nr (Load r sp e) = (r < nr /\ sp_ok sp /\ exp_regs nr e) /\
  stmt_ok nr (Store sp e1 e2) = (sp_ok sp /\ exp_regs nr e1 /\ exp_regs nr e2) /\
  stmt_ok nr (Atomic op sp e1 e2) = (sp_ok sp /\ exp_regs nr e1 /\ exp_regs nr e2) /\
  stmt_ok nr (Seq s1 s2) = (stmt_ok nr s1 /\ stmt_ok nr s2) /\
  stmt_ok nr (If e s1 s2) = (exp_regs nr e /\ stmt_ok nr s1 /\ stmt_ok nr s2) /\
  stmt_ok nr (Loop r b s) = (r < nr /\ b < 2 ** 32 /\ stmt_ok nr s) /\
  stmt_ok nr _ = T
End

(* How many frames running a statement can need, and a frame list: the loader sizes each thread's stack by the body's. *)
Definition sdepth_def:
  sdepth (Seq s1 s2) = MAX (sdepth s1 + 1) (sdepth s2) /\
  sdepth (If e s1 s2) = MAX (sdepth s1) (sdepth s2) /\
  sdepth (Loop r b s) = sdepth s + 1 /\
  sdepth _ = 1
End

Definition fdepth_def:
  fdepth (Run s) = sdepth s /\ fdepth (Iter r i n s) = sdepth s + 1
End

Definition cdepth_def:
  cdepth [] = 0 /\ cdepth (f :: c) = MAX (fdepth f + LENGTH c) (cdepth c)
End

(* A frame: 0 and its statement, or 1, the body, the register, the count and the bound. *)
Definition frame_at_def:
  frame_at M ro f (Run s) = (M f = Word 0w /\ ?a. M (f + 8w) = Word a /\ stmt_at M ro a s) /\
  frame_at M ro f (Iter r i n s) =
    (M f = Word 1w /\ (?a. M (f + 8w) = Word a /\ stmt_at M ro a s) /\ M (f + 16w) = Word (n2w r) /\
     M (f + 24w) = Word (n2w i) /\ M (f + 32w) = Word (n2w n) /\ i <= n /\ n < 2 ** 32)
End

Definition frame_ok_def:
  frame_ok nr (Run s) = stmt_ok nr s /\ frame_ok nr (Iter r i n s) = (r < nr /\ stmt_ok nr s)
End

(* The thread being run: its context and registers from rg, and its d-frame stack from fb, bottom first, its count at spa. *)
Definition thr_at_def:
  thr_at (M : word64 -> 64 word_lab) dm ro k nr d env rg fb spa th <=>
    ctx_at M dm k nr env th /\ M (k + 112w) = Word rg /\
    k + 160w IN dm /\ M (k + 160w) = Word fb /\ k + 168w IN dm /\ M (k + 168w) = Word spa /\
    spa IN dm /\ M spa = Word (n2w (LENGTH th.cont)) /\ cdepth th.cont <= d /\ 40 * d < 2 ** 64 /\
    (!i j. i < d /\ j < 5 ==> fb + n2w (40 * i + 8 * j) IN dm) /\
    (!i. i < LENGTH th.cont ==> frame_at M ro (fb + n2w (40 * i)) (EL i (REVERSE th.cont))) /\
    EVERY (frame_ok nr) th.cont
End

(* ---- Memory ---- *)

(* Where a word of memory is: buffer h's from baddr h, the workgroup memory's from w. *)
Definition addr_def:
  addr baddr w (G h i) = baddr h + n2w (8 * i) : word64 /\ addr baddr w (S g i) = w + n2w (8 * i)
End

(* The words a thread of workgroup g can name. *)
Definition vloc_def:
  vloc env g a <=> (?h i. a = G h i /\ MEM h env.handles /\ i < env.sizes h) \/ (?i. a = S g i /\ i < env.wsize)
End

(* The buffer table, the workgroup memory, and every word a thread of workgroup g can name, holding m. *)
Definition mem_at_def:
  mem_at (M : word64 -> 64 word_lab) dm k env bt baddr w g (m : aloc -> word32) <=>
    k + 48w IN dm /\ M (k + 48w) = Word bt /\ k + 56w IN dm /\ M (k + 56w) = Word (n2w (LENGTH env.handles)) /\
      k + 64w IN dm /\ M (k + 64w) = Word w /\ k + 72w IN dm /\ M (k + 72w) = Word (n2w env.wsize) /\
      LENGTH env.handles < 2 ** 32 /\ env.wsize < 2 ** 32 /\
      (!b. b < LENGTH env.handles ==>
           bt + n2w (16 * b) IN dm /\ M (bt + n2w (16 * b)) = Word (baddr (EL b env.handles)) /\
           bt + n2w (16 * b + 8) IN dm /\ M (bt + n2w (16 * b + 8)) = Word (n2w (env.sizes (EL b env.handles))) /\
           env.sizes (EL b env.handles) < 2 ** 32) /\
      (!a. vloc env g a ==> addr baddr w a IN dm /\ addr baddr w a <> 0w /\ M (addr baddr w a) = Word (w2w (m a)))
End

(* The loop bounds, one cell each from bd. *)
Definition bounds_at_def:
  bounds_at (M : word64 -> 64 word_lab) dm k env bd <=>
    k + 80w IN dm /\ M (k + 80w) = Word bd /\ k + 88w IN dm /\ M (k + 88w) = Word (n2w (LENGTH env.bounds)) /\
    LENGTH env.bounds < 2 ** 32 /\
    !b. b < LENGTH env.bounds ==> bd + n2w (8 * b) IN dm /\ M (bd + n2w (8 * b)) = Word (n2w (EL b env.bounds)) /\
                                  EL b env.bounds < 2 ** 32
End

(* ---- Where things are ---- *)

(* The cells a step of the thread may write: its registers, its frames, its count. *)
Definition tcell_def:
  tcell rg nr fb d spa x <=>
    (?r. r < nr /\ x = rg + n2w (8 * r)) \/ (?i j. i < d /\ j < 5 /\ x = fb + n2w (40 * i + 8 * j)) \/ x = spa
End

(* rd holds every cell a step only reads: the kernel, the control block, the buffer table and the bounds. A step's writes, to the
   thread's cells and to the words it can name, are outside rd and apart from each other, and no two words share a cell. *)
Definition layout_def:
  layout rd k ro env bt bd baddr w g rg nr fb d spa <=>
    ro SUBSET rd /\ (!c. c < 25 ==> k + n2w (8 * c) IN rd) /\
    (!b. b < LENGTH env.handles ==> bt + n2w (16 * b) IN rd /\ bt + n2w (16 * b + 8) IN rd) /\
    (!b. b < LENGTH env.bounds ==> bd + n2w (8 * b) IN rd) /\
    (!x. tcell rg nr fb d spa x ==> ~(x IN rd) /\ !a. vloc env g a ==> x <> addr baddr w a) /\
    (!a. vloc env g a ==> ~(addr baddr w a IN rd)) /\
    (!a b. vloc env g a /\ vloc env g b /\ addr baddr w a = addr baddr w b ==> a = b) /\
    (!r i j. r < nr /\ i < d /\ j < 5 ==> rg + n2w (8 * r) <> fb + n2w (40 * i + 8 * j)) /\
    (!r. r < nr ==> rg + n2w (8 * r) <> spa) /\ (!i j. i < d /\ j < 5 ==> fb + n2w (40 * i + 8 * j) <> spa)
End
