(* FahrGPU: the machine, written for HOL4 (docs/design/graphics.md).

   A second machine beside nanoFahr: buffers of 32-bit words, structured kernels, and dispatches that run a grid of workgroups of
   threads. Everything is total: a load outside a buffer gives 0, a store outside one is dropped, every operation has a defined result,
   and every loop has a bound given at dispatch, so a dispatch always finishes and needs no fuel.

   The file has three parts. The execution model is generic in what a thread is: a thread is anything with a `next` function saying
   what its next action is, and a dispatch is a system of such threads with a memory, barriers, and one fixed order to run them in.
   Then the values and their exact arithmetic. Then the kernels: a structured instruction set whose threads are given a `next`. *)
Theory gpuMachine
Ancestors
  words integer_word list rich_list machine_ieee binary_ieee
Libs
  wordsLib intLib

(* ---- The execution model ---- *)

(* A word of memory a thread can name: word i of buffer h, or word i of workgroup g's workgroup memory. Workgroup memories are kept
   apart by the workgroup's number, so threads of different workgroups can never name the same word of one. *)
Datatype: aloc = G num num | S num num
End

(* What a thread does next. A read is given the word's value and continues with what the thread becomes; an update replaces a word by a
   function of its old value, which is how stores (a constant function) and atomics (add, min, ...) are both written; nothing returns
   the old value of an atomic, so no thread can see the order atomics ran in. *)
Datatype: act = ADone | ALocal 'a | ARead aloc (word32 -> 'a) | AUpdate aloc (word32 -> word32) 'a | ABar 'a
End

(* A dispatch in progress: each thread's own state, how many barriers it has passed, and the memory. *)
Datatype: sys = <| ls : num -> 'a ; nb : num -> num ; m : aloc -> word32 |>
End

Definition is_bar_def:
  is_bar (ABar x) = T /\ is_bar _ = F
End

(* There are n threads, numbered from 0, in workgroups of gs: thread t is in workgroup t DIV gs. A thread at a barrier may pass it once
   every thread of its workgroup has finished, has passed this barrier already, or is waiting at it too. *)
Definition can_pass_def:
  can_pass next n gs s t <=>
    !u. u < n /\ u DIV gs = t DIV gs ==>
        next (s.ls u) = ADone \/ s.nb t < s.nb u \/ (s.nb u = s.nb t /\ is_bar (next (s.ls u)))
End

(* A thread can take a step unless it has finished or is held at a barrier. *)
Definition enabled_def:
  enabled next n gs s t <=>
    t < n /\
    case next (s.ls t) of
      ADone => F
    | ABar x => can_pass next n gs s t
    | _ => T
End

(* Thread t's step, whether or not it is enabled; it is only ever taken when it is. *)
Definition tstep_def:
  tstep next t s =
    case next (s.ls t) of
      ADone => s
    | ALocal x => s with ls := (t =+ x) s.ls
    | ARead a k => s with ls := (t =+ k (s.m a)) s.ls
    | AUpdate a f x => s with <| ls := (t =+ x) s.ls ; m := (a =+ f (s.m a)) s.m |>
    | ABar x => s with <| ls := (t =+ x) s.ls ; nb := (t =+ s.nb t + 1) s.nb |>
End

(* The first of k threads from i that P holds of. *)
Definition first_from_def:
  first_from P (i:num) 0 = NONE /\
  first_from P i (SUC k) = if P i then SOME i else first_from P (i + 1) k
End

(* The fixed order: always step the lowest-numbered thread that can step. So thread 0 runs until it finishes or waits at a barrier,
   then thread 1, and so on; when the whole workgroup waits, thread 0 passes first. Workgroup 0 finishes before workgroup 1 starts,
   since a thread of workgroup 0 can always step until all of them are done. *)
Definition fixed_step_def:
  fixed_step next n gs s =
    case first_from (enabled next n gs s) 0 n of
      NONE => s
    | SOME t => tstep next t s
End

Definition fixed_run_def:
  fixed_run next n gs k s = FUNPOW (fixed_step next n gs) k s
End

(* ---- Values ----

   A value is a 32-bit word; each operation says whether it reads it as i32, u32 or f32. *)

(* One canonical NaN: every float result that is a NaN is this one, so no result depends on which NaN hardware would produce. *)
Definition canon32_def:
  canon32 (r:word32) = if fp32_isNan r then 0x7FC00000w else r
End

Definition b2w_def:
  b2w b = if b then 1w else 0w : word32
End

Definition int_min_def:
  int_min = 0x80000000w : word32
End

(* Integer division and remainder as WGSL defines them, so that a translation to a shader language is one instruction for one:
   dividing by zero, and the one signed overflow, int_min / -1, give the dividend, and their remainders give 0. *)
Definition udiv_def:
  udiv (x:word32) y = if y = 0w then x else x // y
End

Definition urem_def:
  urem (x:word32) y = if y = 0w then 0w else word_mod x y
End

Definition sdiv_def:
  sdiv (x:word32) y = if y = 0w \/ (x = int_min /\ y = -1w) then x else word_quot x y
End

Definition srem_def:
  srem (x:word32) y = if y = 0w \/ (x = int_min /\ y = -1w) then 0w else word_rem x y
End

(* Float to integer rounds toward zero and saturates, and NaN gives 0. *)
Definition sat_def:
  sat lo hi (i:int) = if i < lo then lo else if hi < i then hi else i
End

Definition f2i_def:
  f2i (x:word32) : word32 =
    if fp32_isNan x then 0w
    else case fp32_to_int roundTowardZero x of
           SOME i => i2w (sat (-2147483648) 2147483647 i)
         | NONE => if word_msb x then int_min else 0x7FFFFFFFw
End

Definition f2u_def:
  f2u (x:word32) : word32 =
    if fp32_isNan x then 0w
    else case fp32_to_int roundTowardZero x of
           SOME i => i2w (sat 0 4294967295 i)
         | NONE => if word_msb x then 0w else 0xFFFFFFFFw
End

Datatype: unop = INeg | INot | FNeg | FAbs | FSqrt | FToI | FToU | IToF | UToF
End

Datatype:
  binop = IAdd | ISub | IMul | UDiv | SDiv | URem | SRem | IAnd | IOr | IXor | IShl | UShr | SShr
        | IEq | INe | ULt | SLt | ULe | SLe
        | FAdd | FSub | FMul | FDiv | FEq | FLt | FLe
End

(* Float operations are IEEE 754 binary32 with round to nearest even, as binary_ieee defines them, which keeps subnormals. There is no
   fused multiply-add, so nothing is contracted, and only the correctly rounded operations are here; sin, exp and the like are library
   code over these. Negation and absolute value change only the sign, then the NaN is made canonical. Comparisons give 1 or 0, and are
   false on a NaN. *)
Definition unop_def:
  unop INeg x = - x /\
  unop INot x = ~ x /\
  unop FNeg x = canon32 (fp32_negate x) /\
  unop FAbs x = canon32 (fp32_abs x) /\
  unop FSqrt x = canon32 (fp32_sqrt roundTiesToEven x) /\
  unop FToI x = f2i x /\
  unop FToU x = f2u x /\
  unop IToF x = int_to_fp32 roundTiesToEven (w2i x) /\
  unop UToF x = int_to_fp32 roundTiesToEven (&w2n x)
End

(* Shifts take the amount modulo 32, as WGSL and SPIR-V do. *)
Definition binop_def:
  binop IAdd x y = x + y /\
  binop ISub x y = x - y /\
  binop IMul x y = x * y /\
  binop UDiv x y = udiv x y /\
  binop SDiv x y = sdiv x y /\
  binop URem x y = urem x y /\
  binop SRem x y = srem x y /\
  binop IAnd x y = (x && y) /\
  binop IOr x y = (x || y) /\
  binop IXor x y = (x ?? y) /\
  binop IShl x y = (x << w2n (y && 31w)) /\
  binop UShr x y = (x >>> w2n (y && 31w)) /\
  binop SShr x y = (x >> w2n (y && 31w)) /\
  binop IEq x y = b2w (x = y) /\
  binop INe x y = b2w (x <> y) /\
  binop ULt x y = b2w (x <+ y) /\
  binop SLt x y = b2w (x < y) /\
  binop ULe x y = b2w (x <=+ y) /\
  binop SLe x y = b2w (x <= y) /\
  binop FAdd x y = canon32 (fp32_add roundTiesToEven x y) /\
  binop FSub x y = canon32 (fp32_sub roundTiesToEven x y) /\
  binop FMul x y = canon32 (fp32_mul roundTiesToEven x y) /\
  binop FDiv x y = canon32 (fp32_div roundTiesToEven x y) /\
  binop FEq x y = b2w (fp32_equal x y) /\
  binop FLt x y = b2w (fp32_lessThan x y) /\
  binop FLe x y = b2w (fp32_lessEqual x y)
End

(* The atomics. Each is an update whose result on a word does not depend on the order of several of the same kind. *)
Datatype: aop = AAdd | AUMin | AUMax | ASMin | ASMax | AAnd | AOr | AXor
End

Definition aop_def:
  aop AAdd v x = x + v /\
  aop AUMin v x = (if v <+ x then v else x) /\
  aop AUMax v x = (if x <+ v then v else x) /\
  aop ASMin v x = (if v < x then v else x) /\
  aop ASMax v x = (if x < v then v else x) /\
  aop AAnd v x = (x && v) /\
  aop AOr v x = (x || v) /\
  aop AXor v x = (x ?? v)
End

(* ---- Kernels ---- *)

(* Where a load or store goes: the dispatch's b-th buffer, or the workgroup memory. *)
Datatype: space = Buf num | Shared
End

Datatype:
  exp = Const word32 | Reg num
      | GlobalId | LocalId | GroupId | GroupSize | NumGroups
      | Un unop exp | Bin binop exp exp
End

(* Structured control flow only: blocks, ifs, and loops `Loop r k body`, which run body once for each r from 0 below the dispatch's
   k-th bound. There are no jumps and no calls. A load sets a register; a store and an atomic set a word; Barrier waits for the
   workgroup. *)
Datatype:
  stmt = Skip
       | Set num exp
       | Load num space exp
       | Store space exp exp
       | Atomic aop space exp exp
       | Barrier
       | Seq stmt stmt
       | If exp stmt stmt
       | Loop num num stmt
End

Datatype: kernel = <| body : stmt ; shared : num |>     (* shared: the workgroup memory's size in words *)
End

(* What a dispatch gives every thread: the buffers it names, in order, the size of every buffer, the loop bounds, and the shape. *)
Datatype:
  denv = <| handles : num list ; sizes : num -> num ; bounds : num list ; wsize : num ; gs : num ; ngroups : num |>
End

(* A thread runs a list of frames: statements still to run, and loops in progress with their register, next count and bound. *)
Datatype: frame = Run stmt | Iter num num num stmt
End

Datatype: thread = <| cont : frame list ; regs : num -> word32 ; tid : num |>
End

Definition eval_def:
  eval env th (Const w) = w /\
  eval env th (Reg r) = th.regs r /\
  eval env th GlobalId = n2w th.tid /\
  eval env th LocalId = n2w (th.tid MOD env.gs) /\
  eval env th GroupId = n2w (th.tid DIV env.gs) /\
  eval env th GroupSize = n2w env.gs /\
  eval env th NumGroups = n2w env.ngroups /\
  eval env th (Un op e) = unop op (eval env th e) /\
  eval env th (Bin op e1 e2) = binop op (eval env th e1) (eval env th e2)
End

(* The word an access names, or NONE when it is outside the buffer or the workgroup memory, or names no buffer. *)
Definition resolve_def:
  resolve env th (Buf b) i =
    (if b < LENGTH env.handles /\ i < env.sizes (EL b env.handles) then SOME (G (EL b env.handles) i) else NONE) /\
  resolve env th Shared i =
    (if i < env.wsize then SOME (S (th.tid DIV env.gs) i) else NONE)
End

Definition bound_def:
  bound env k = if k < LENGTH env.bounds then EL k env.bounds else 0
End

Definition setreg_def:
  setreg r v th = th with regs := (r =+ v) th.regs
End

(* A thread's next action. Accesses outside are decided here, before memory is touched: a load outside reads 0 and a store or atomic
   outside does nothing, so the execution model only ever sees words that exist. *)
Definition kstep_def:
  kstep env th =
    case th.cont of
      [] => ADone
    | Run Skip :: c => ALocal (th with cont := c)
    | Run (Set r e) :: c => ALocal (setreg r (eval env th e) (th with cont := c))
    | Run (Load r sp e) :: c =>
        (case resolve env th sp (w2n (eval env th e)) of
           NONE => ALocal (setreg r 0w (th with cont := c))
         | SOME a => ARead a (\v. setreg r v (th with cont := c)))
    | Run (Store sp e1 e2) :: c =>
        (case resolve env th sp (w2n (eval env th e1)) of
           NONE => ALocal (th with cont := c)
         | SOME a => AUpdate a (K (eval env th e2)) (th with cont := c))
    | Run (Atomic op sp e1 e2) :: c =>
        (case resolve env th sp (w2n (eval env th e1)) of
           NONE => ALocal (th with cont := c)
         | SOME a => AUpdate a (aop op (eval env th e2)) (th with cont := c))
    | Run Barrier :: c => ABar (th with cont := c)
    | Run (Seq s1 s2) :: c => ALocal (th with cont := Run s1 :: Run s2 :: c)
    | Run (If e s1 s2) :: c => ALocal (th with cont := Run (if eval env th e <> 0w then s1 else s2) :: c)
    | Run (Loop r k s) :: c => ALocal (th with cont := Iter r 0 (bound env k) s :: c)
    | Iter r i n s :: c =>
        if i < n then ALocal (setreg r (n2w i) (th with cont := Run s :: Iter r (i + 1) n s :: c))
        else ALocal (th with cont := c)
End

(* A bound on how many more steps a thread can take: every step lowers it. It is what the fixed order is run for, so the definition
   needs no fuel of its own. *)
Definition srank_def:
  srank env (Seq s1 s2) = srank env s1 + srank env s2 + 1 /\
  srank env (If e s1 s2) = srank env s1 + srank env s2 + 1 /\
  srank env (Loop r k s) = bound env k * (srank env s + 2) + 2 /\
  srank env _ = 1
End

Definition frank_def:
  frank env (Run s) = srank env s /\
  frank env (Iter r i n s) = (n - i) * (srank env s + 2) + 1
End

Definition trank_def:
  trank env th = SUM (MAP (frank env) th.cont)
End

(* ---- Dispatch ---- *)

(* The GPU's buffers: buffer h is the h-th list, its words in order. *)
Definition buf_mem_def:
  buf_mem (bufs : word32 list list) (G h i) =
    (if h < LENGTH bufs /\ i < LENGTH (EL h bufs) then EL i (EL h bufs) else 0w) /\
  buf_mem bufs (S g i) = 0w
End

Definition buf_size_def:
  buf_size (bufs : word32 list list) h = if h < LENGTH bufs then LENGTH (EL h bufs) else 0
End

Definition denv_def:
  denv k bufs handles bounds ngroups gs =
    <| handles := handles ; sizes := buf_size bufs ; bounds := bounds ; wsize := k.shared ; gs := gs ; ngroups := ngroups |>
End

Definition init_thread_def:
  init_thread k t = <| cont := [Run k.body] ; regs := K 0w ; tid := t |>
End

(* A dispatch starts with every thread at the start of the body, its registers 0, no barrier passed, and every workgroup memory 0. *)
Definition init_sys_def:
  init_sys k bufs = <| ls := init_thread k ; nb := K 0 ; m := buf_mem bufs |>
End

(* How many steps the fixed order is run for: the threads' ranks at the start, which bound every run. *)
Definition dispatch_fuel_def:
  dispatch_fuel env k = env.ngroups * env.gs * srank env k.body
End

Definition write_back_def:
  write_back (m : aloc -> word32) (bufs : word32 list list) = MAPi (\h b. GENLIST (\i. m (G h i)) (LENGTH b)) bufs
End

(* Run kernel k over ngroups workgroups of gs threads, on the buffers named by handles, with the loop bounds given, in the fixed order,
   and give the buffers it leaves. *)
Definition dispatch_def:
  dispatch k bufs handles bounds ngroups gs =
    let env = denv k bufs handles bounds ngroups gs in
    let s = fixed_run (kstep env) (ngroups * gs) gs (dispatch_fuel env k) (init_sys k bufs) in
      write_back s.m bufs
End

(* ---- What the loader checks ---- *)

Definition barrier_free_def:
  barrier_free Barrier = F /\
  barrier_free (Seq s1 s2) = (barrier_free s1 /\ barrier_free s2) /\
  barrier_free (If e s1 s2) = (barrier_free s1 /\ barrier_free s2) /\
  barrier_free (Loop r k s) = barrier_free s /\
  barrier_free _ = T
End

(* Barriers only where control flow is the same for the whole workgroup: never inside an if. Loops are uniform already, their bounds
   being the dispatch's, so every thread of a workgroup meets the same barriers in the same order, as shader languages require of a
   barrier. Schedule independence does not need this: a thread that has finished never holds a barrier up. *)
Definition kernel_ok_stmt_def:
  kernel_ok_stmt (If e s1 s2) = (barrier_free s1 /\ barrier_free s2) /\
  kernel_ok_stmt (Seq s1 s2) = (kernel_ok_stmt s1 /\ kernel_ok_stmt s2) /\
  kernel_ok_stmt (Loop r k s) = kernel_ok_stmt s /\
  kernel_ok_stmt _ = T
End

Definition kernel_ok_def:
  kernel_ok k = kernel_ok_stmt k.body
End
