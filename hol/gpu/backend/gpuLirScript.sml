(* The lowered IR every backend starts from (docs/design/graphics.md, "Backends").

   Structured as FahrGPU is, but with the shader languages' partial operations: a shift by 32 or more, a division by zero or of
   int_min by -1, and a load or store outside a buffer or the workgroup memory are undefined here, as they are in SPIR-V, WGSL and MSL.
   The lowering from FahrGPU writes out the guards that make each of them defined, so every row of "What exactness costs on a GPU" is
   code in the IR, proved once, and each language's translation is one construct for one. An undefined step sends the thread to `ub`,
   and the proofs show no run reaches it.

   A kernel's registers are variables, its loops counted loops over a variable of their own, its bounds and buffer lengths values the
   dispatch binds. The threads run in FahrGPU's execution model, with the same memory words, so the IR is a target like any other. *)
Theory gpuLir
Ancestors
  gpuMachine gpuHw machine_ieee words
Libs
  wordsLib

(* A float operation is integer code by the time it is here (gpuSoft), but for the three a target may run as its own instruction
   where its specification promises the result: LFAdd, LFSub and LFMul are binary32's, rounded to nearest even, on normal operands
   with a normal result, and undefined otherwise (gpuHw's rte). The lowering uses them only behind a test that keeps them defined, and
   only for a target that asks for them. *)
Datatype: lun = LNeg | LNot
End

(* The raw operations, as the languages give them. *)
Datatype:
  lbin = LAdd | LSub | LMul | LAnd | LOr | LXor
       | LShl | LShrU | LShrS                  (* undefined for an amount of 32 or more *)
       | LDivU | LDivS | LRemU | LRemS         (* undefined by 0, and signed int_min by -1 *)
       | LEq | LNe | LLtU | LLtS | LLeU | LLeS
       | LFAdd | LFSub | LFMul                 (* undefined unless the operands and the result are normal *)
End

Datatype:
  lexp = LConst word32 | LVar num
       | LLocalId | LGroupId | LGroupSize | LNumGroups
       | LBound num                            (* the dispatch's k-th bound *)
       | LLen num                              (* the length in words of the b-th buffer *)
       | LUn lun lexp | LBin lbin lexp lexp
       | LSel lexp lexp lexp                   (* every operand evaluated, as OpSelect, select() and ?: do *)
End

Datatype: lspace = LBuf num | LShared
End

Datatype:
  lstmt = LSkip
        | LSet num lexp
        | LLoad num lspace lexp                (* undefined outside *)
        | LStore lspace lexp lexp
        | LAtomic aop lspace lexp lexp
        | LBarrier
        | LSeq lstmt lstmt
        | LIf lexp lstmt lstmt
        | LFor num lexp lstmt                  (* for (c = 0; c < e; c++) body; the body never sets c *)
End

Datatype: lkernel = <| lbody : lstmt ; lshared : num |>
End

(* What the dispatch binds: the buffers' handles in binding order, their lengths, the bounds, the workgroup memory's size and the
   shape. *)
Datatype:
  lenv = <| lhandles : num list ; llens : num -> word32 ; lbounds : num -> word32 ; lwsize : num ; lgs : num ; lngroups : num |>
End

(* A counted loop is a test, LIter, and an increment after the body, LNext, both on its counter variable. *)
Datatype: lframe = LRun lstmt | LIter num word32 lstmt | LNext num word32 lstmt
End

Datatype: lthread = <| lcont : lframe list ; vars : num -> word32 ; ltid : num ; ub : bool |>
End

Definition lun_def:
  lun LNeg (x : word32) = word_2comp x /\
  lun LNot (x : word32) = word_1comp x
End

Definition lbin_def:
  lbin LAdd x y = SOME (x + y) /\
  lbin LSub x y = SOME (x - y) /\
  lbin LMul x y = SOME (x * y) /\
  lbin LAnd x y = SOME (x && y) /\
  lbin LOr x y = SOME (x || y) /\
  lbin LXor x y = SOME (x ?? y) /\
  lbin LShl x y = (if w2n y < 32 then SOME (x << w2n y) else NONE) /\
  lbin LShrU x y = (if w2n y < 32 then SOME (x >>> w2n y) else NONE) /\
  lbin LShrS x y = (if w2n y < 32 then SOME (x >> w2n y) else NONE) /\
  lbin LDivU x y = (if y = 0w then NONE else SOME (word_div x y)) /\
  lbin LRemU x y = (if y = 0w then NONE else SOME (word_mod x y)) /\
  lbin LDivS x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_quot x y)) /\
  lbin LRemS x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_rem x y)) /\
  lbin LEq x y = SOME (b2w (x = y)) /\
  lbin LNe x y = SOME (b2w (x <> y)) /\
  lbin LLtU x y = SOME (b2w (x <+ y)) /\
  lbin LLtS x y = SOME (b2w (x < y)) /\
  lbin LLeU x y = SOME (b2w (x <=+ y)) /\
  lbin LLeS x y = SOME (b2w (x <= y)) /\
  lbin LFAdd x y = rte fp32_add x y /\
  lbin LFSub x y = rte fp32_sub x y /\
  lbin LFMul x y = rte fp32_mul x y
End

Definition leval_def:
  leval env th (LConst w) = SOME w /\
  leval env th (LVar r) = SOME (th.vars r) /\
  leval env th LLocalId = SOME (n2w (th.ltid MOD env.lgs)) /\
  leval env th LGroupId = SOME (n2w (th.ltid DIV env.lgs)) /\
  leval env th LGroupSize = SOME (n2w env.lgs) /\
  leval env th LNumGroups = SOME (n2w env.lngroups) /\
  leval env th (LBound k) = SOME (env.lbounds k) /\
  leval env th (LLen b) = SOME (env.llens b) /\
  leval env th (LUn op e) = OPTION_MAP (lun op) (leval env th e) /\
  leval env th (LBin op e1 e2) =
    (case (leval env th e1, leval env th e2) of
       (SOME x, SOME y) => lbin op x y
     | _ => NONE) /\
  leval env th (LSel c e1 e2) =
    (case (leval env th c, leval env th e1, leval env th e2) of
       (SOME v, SOME x, SOME y) => SOME (if v <> 0w then x else y)
     | _ => NONE)
End

(* The word an access names, or NONE when it is outside: then the access is undefined. *)
Definition lres_def:
  lres env th (LBuf b) i =
    (if b < LENGTH env.lhandles /\ i < w2n (env.llens b) then SOME (G (EL b env.lhandles) i) else NONE) /\
  lres env th LShared i =
    (if i < env.lwsize then SOME (S (th.ltid DIV env.lgs) i) else NONE)
End

Definition setvar_def:
  setvar r v th = th with vars := (r =+ v) th.vars
End

Definition lub_def:
  lub th = th with ub := T
End

Definition lstep_def:
  lstep env th =
    if th.ub then ADone else
    case th.lcont of
      [] => ADone
    | LRun LSkip :: c => ALocal (th with lcont := c)
    | LRun (LSet r e) :: c =>
        (case leval env th e of NONE => ALocal (lub th) | SOME v => ALocal (setvar r v (th with lcont := c)))
    | LRun (LLoad r sp e) :: c =>
        (case OPTION_BIND (leval env th e) (\i. lres env th sp (w2n i)) of
           NONE => ALocal (lub th)
         | SOME a => ARead a (\v. setvar r v (th with lcont := c)))
    | LRun (LStore sp e1 e2) :: c =>
        (case (OPTION_BIND (leval env th e1) (\i. lres env th sp (w2n i)), leval env th e2) of
           (SOME a, SOME v) => AUpdate a (K v) (th with lcont := c)
         | _ => ALocal (lub th))
    | LRun (LAtomic op sp e1 e2) :: c =>
        (case (OPTION_BIND (leval env th e1) (\i. lres env th sp (w2n i)), leval env th e2) of
           (SOME a, SOME v) => AUpdate a (aop op v) (th with lcont := c)
         | _ => ALocal (lub th))
    | LRun LBarrier :: c => ABar (th with lcont := c)
    | LRun (LSeq s1 s2) :: c => ALocal (th with lcont := LRun s1 :: LRun s2 :: c)
    | LRun (LIf e s1 s2) :: c =>
        (case leval env th e of
           NONE => ALocal (lub th)
         | SOME v => ALocal (th with lcont := LRun (if v <> 0w then s1 else s2) :: c))
    | LRun (LFor cv e s) :: c =>
        (case leval env th e of
           NONE => ALocal (lub th)
         | SOME n => ALocal (setvar cv 0w (th with lcont := LIter cv n s :: c)))
    | LIter cv n s :: c =>
        if th.vars cv <+ n then ALocal (th with lcont := LRun s :: LNext cv n s :: c)
        else ALocal (th with lcont := c)
    | LNext cv n s :: c => ALocal (setvar cv (th.vars cv + 1w) (th with lcont := LIter cv n s :: c))
End

Definition linit_def:
  linit lk t = <| lcont := [LRun lk.lbody] ; vars := K 0w ; ltid := t ; ub := F |>
End
