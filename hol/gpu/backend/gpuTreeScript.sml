(* A structured shader: what the WGSL and HLSL backends print (docs/design/graphics.md, "Backends").

   DRAFT for review. gpuTreeProof proves the translation from the IR against it.

   WGSL and HLSL are, for the IR's purposes, one language with two spellings: u32 locals set to 0, statements, `if`, a counted `for`,
   read-write buffers of words, a read-only info buffer, a workgroup array, a workgroup barrier, and atomics. This is that language's
   model; gpuWgsl and gpuHlsl print it and say how each construct reads in theirs.

   Undefined here is everything either language leaves open or defines differently: a shift by 32 or more (WGSL takes the amount
   modulo 32, HLSL too, though not for a constant), division or remainder by 0 or of INT_MIN by -1 (WGSL gives the dividend or 0, HLSL
   does not say), and an access outside a buffer or the workgroup array (WGSL may do any access within the binding; HLSL's is undefined
   for the workgroup array). Workgroup memory is undefined at entry: WGSL promises zeros, but not every implementation gives them, and
   HLSL promises nothing. The proof shows no run reaches any of these, so what a language does there does not matter.

   What the proofs assume below this: that the compiler, driver and GPU do what this reading says, and that for dispatches that keep
   FahrGPU's rules, the language's memory model gives the results of interleaving these steps. The self-tests check those.

   The float operations TFAdd, TFSub and TFMul are HLSL's alone: Direct3D requires addition, subtraction and multiplication of
   32-bit floats to be within 0.5 ULP of the exact result, that is rounded to nearest even (the D3D11.3 functional specification,
   3.1, which shader model 6 keeps), and the printer writes each into a `precise` variable, which the compiler may not fuse with
   another operation. Denormals are flushed on input and output, so the model leaves the step undefined unless the operands and the
   result are normal (gpuHw's rte), and the lowering reaches one only behind a test that keeps it defined. WGSL rounds either way and
   may fuse, so the WGSL printer refuses a kernel that has one.

   The info buffer holds the workgroup size, the number of workgroups, the buffers' lengths, then the bounds. *)
Theory gpuTree
Ancestors
  gpuMachine gpuLir gpuHw machine_ieee words
Libs
  wordsLib

(* ---- Syntax ---- *)

(* u32 operators *)
Datatype: top = TPlus | TMinus | TTimes | TAnd | TOr | TXor | TShl | TShr | TDiv | TMod
End

(* On the operands read as i32, the result read as u32. A shift's amount stays u32. *)
Datatype: tsop = TSShr | TSDiv | TSMod
End

Datatype: tcmp = TEq | TNe | TLt | TLe
End

(* On the operands' bits read as f32, the result's bits read back as u32: HLSL's alone. *)
Datatype: tfop = TFAdd | TFSub | TFMul
End

Datatype:
  texp = TLit word32
       | TVar num
       | TLid | TGid                          (* the thread's place in its workgroup, the workgroup's number *)
       | TInfo num
       | TNot texp
       | TBin top texp texp
       | TSBin tsop texp texp
       | TCmp tcmp texp texp                  (* u32 of the comparison: 1 or 0 *)
       | TSCmp tcmp texp texp                 (* the same on the operands read as i32 *)
       | TFBin tfop texp texp
End

Datatype: tplace = TBuf num | TSh
End

Datatype:
  tstmt = TNop
        | TSet num texp
        | TRead num tplace texp
        | TWrite tplace texp texp
        | TAtomic aop tplace texp texp
        | TBarrier
        | TSeq tstmt tstmt
        | TJust tstmt                         (* { s } *)
        | TIf texp tstmt tstmt                (* if (e != 0u) { s1 } else { s2 } *)
        | TFor num texp tstmt                 (* { let nc = e; for (vc = 0u; vc < nc; vc = vc + 1u) { s } } *)
End

(* How many buffers before info, the workgroup array's length (0: none), and the body, run after the prologue that zeroes the array:
   for (z = lid; z < n; z = z + gsz) sh[z] = 0u; then a barrier. *)
Datatype: tkernel = <| tbufs : num ; tsh : num ; tbody : tstmt |>
End

(* ---- Semantics ---- *)

Datatype: tenv = <| thandles : num list ; tinfo : num -> word32 ; tlens : num -> num ; tgs : num |>
End

Datatype: tframe = TRun tstmt | TTest num word32 tstmt | TIncr num word32 tstmt | TZero num
End

Datatype: tthread = <| tcont : tframe list ; tv : num -> word32 ; ttid : num ; tub : bool |>
End

Definition topv_def:
  topv TPlus x y = SOME (x + y) /\
  topv TMinus x y = SOME (x - y) /\
  topv TTimes x y = SOME (x * y) /\
  topv TAnd x y = SOME (x && y) /\
  topv TOr x y = SOME (x || y) /\
  topv TXor x y = SOME (x ?? y) /\
  topv TShl x y = (if w2n y < 32 then SOME (x << w2n y) else NONE) /\
  topv TShr x y = (if w2n y < 32 then SOME (x >>> w2n y) else NONE) /\
  topv TDiv x y = (if y = 0w then NONE else SOME (word_div x y)) /\
  topv TMod x y = (if y = 0w then NONE else SOME (word_mod x y : word32))
End

Definition tsopv_def:
  tsopv TSShr x y = (if w2n y < 32 then SOME (x >> w2n y) else NONE) /\
  tsopv TSDiv x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_quot x y)) /\
  tsopv TSMod x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_rem x y))
End

Definition tcmpv_def:
  tcmpv TEq x y = (x = y) /\
  tcmpv TNe x y = (x <> y) /\
  tcmpv TLt x y = (x <+ y) /\
  tcmpv TLe x y = ((x : word32) <=+ y)
End

Definition tscmpv_def:
  tscmpv TEq x y = (x = y) /\
  tscmpv TNe x y = (x <> y) /\
  tscmpv TLt x y = (x < y) /\
  tscmpv TLe x y = ((x : word32) <= y)
End

Definition tfopv_def:
  tfopv TFAdd x y = rte fp32_add x y /\
  tfopv TFSub x y = rte fp32_sub x y /\
  tfopv TFMul x y = rte fp32_mul x y
End

Definition teval_def:
  teval env th (TLit w) = SOME w /\
  teval env th (TVar v) = SOME (th.tv v) /\
  teval env th TLid = SOME (n2w (th.ttid MOD env.tgs)) /\
  teval env th TGid = SOME (n2w (th.ttid DIV env.tgs)) /\
  teval env th (TInfo i) = SOME (env.tinfo i) /\
  teval env th (TNot e) = OPTION_MAP word_1comp (teval env th e) /\
  teval env th (TBin op a b) =
    (case (teval env th a, teval env th b) of (SOME x, SOME y) => topv op x y | _ => NONE) /\
  teval env th (TSBin op a b) =
    (case (teval env th a, teval env th b) of (SOME x, SOME y) => tsopv op x y | _ => NONE) /\
  teval env th (TCmp op a b) =
    (case (teval env th a, teval env th b) of (SOME x, SOME y) => SOME (if tcmpv op x y then 1w else 0w) | _ => NONE) /\
  teval env th (TSCmp op a b) =
    (case (teval env th a, teval env th b) of (SOME x, SOME y) => SOME (if tscmpv op x y then 1w else 0w) | _ => NONE) /\
  teval env th (TFBin op a b) =
    (case (teval env th a, teval env th b) of (SOME x, SOME y) => tfopv op x y | _ => NONE)
End

Definition tres_def:
  tres env ws th (TBuf b) i =
    (if b < LENGTH env.thandles /\ i < env.tlens b then SOME (G (EL b env.thandles) i) else NONE) /\
  tres env ws th TSh i = (if i < ws then SOME (S (th.ttid DIV env.tgs) i) else NONE)
End

Definition tsetv_def:
  tsetv v x th = th with tv := (v =+ x) th.tv
End

Definition tbad_def:
  tbad th = th with tub := T
End

Definition treestep_def:
  treestep env ws th =
    if th.tub then ADone else
    case th.tcont of
      [] => ADone
    | TZero z :: c =>
        if z < ws then AUpdate (S (th.ttid DIV env.tgs) z) (K 0w) (th with tcont := TZero (z + env.tgs) :: c)
        else ABar (th with tcont := c)
    | TRun TNop :: c => ALocal (th with tcont := c)
    | TRun (TSet v e) :: c =>
        (case teval env th e of NONE => ALocal (tbad th) | SOME x => ALocal (tsetv v x (th with tcont := c)))
    | TRun (TRead v p e) :: c =>
        (case OPTION_BIND (teval env th e) (\i. tres env ws th p (w2n i)) of
           NONE => ALocal (tbad th)
         | SOME a => ARead a (\x. tsetv v x (th with tcont := c)))
    | TRun (TWrite p e1 e2) :: c =>
        (case (OPTION_BIND (teval env th e1) (\i. tres env ws th p (w2n i)), teval env th e2) of
           (SOME a, SOME x) => AUpdate a (K x) (th with tcont := c)
         | _ => ALocal (tbad th))
    | TRun (TAtomic op p e1 e2) :: c =>
        (case (OPTION_BIND (teval env th e1) (\i. tres env ws th p (w2n i)), teval env th e2) of
           (SOME a, SOME x) => AUpdate a (aop op x) (th with tcont := c)
         | _ => ALocal (tbad th))
    | TRun TBarrier :: c => ABar (th with tcont := c)
    | TRun (TSeq s1 s2) :: c => ALocal (th with tcont := TRun s1 :: TRun s2 :: c)
    | TRun (TJust s) :: c => ALocal (th with tcont := TRun s :: c)
    | TRun (TIf e s1 s2) :: c =>
        (case teval env th e of
           NONE => ALocal (tbad th)
         | SOME x => ALocal (th with tcont := TRun (if x <> 0w then s1 else s2) :: c))
    | TRun (TFor v e s) :: c =>
        (case teval env th e of
           NONE => ALocal (tbad th)
         | SOME n => ALocal (tsetv v 0w (th with tcont := TTest v n s :: c)))
    | TTest v n s :: c =>
        if th.tv v <+ n then ALocal (th with tcont := TRun s :: TIncr v n s :: c) else ALocal (th with tcont := c)
    | TIncr v n s :: c => ALocal (tsetv v (th.tv v + 1w) (th with tcont := TTest v n s :: c))
End

(* A thread starts with its locals 0 and the prologue first. *)
Definition tinit_def:
  tinit tk env t = <| tcont := [TZero (t MOD env.tgs); TRun tk.tbody] ; tv := K 0w ; ttid := t ; tub := F |>
End

(* ---- From the IR ----

   Both languages' compilers evaluate an operation on constants, and refuse the program when it overflows or an index it gives is
   outside a fixed array, even where a guard makes it dead. So operations on constants are folded, with the IR's own meaning, and an
   `if` on a constant becomes the branch it takes. A guard k < len(b) with k at least 2^30 is false, as a binding of either API is
   under 2^30 words (tree_correct's hypothesis), and is folded too: an index of 2^31 or more is refused whatever the buffer.

   A select is a mask: ?: and select() are miscompiled in some kernels by Apple's compiler, which WGSL reaches. *)

Definition fold_def:
  fold (LUn op e) = (case fold e of LConst w => LConst (lun op w) | x => LUn op x) /\
  fold (LBin op a b) =
    (case (fold a, fold b) of
       (LConst x, LConst y) => (case lbin op x y of SOME v => LConst v | NONE => LBin op (LConst x) (LConst y))
     | (x, y) => LBin op x y) /\
  fold (LSel c a b) =
    (case (fold c, fold a, fold b) of
       (LConst z, LConst x, LConst y) => LConst (if z <> 0w then x else y)
     | (z, x, y) => LSel z x y) /\
  fold e = e
End

Definition tree_bin_def:
  tree_bin op x y =
    case op of
      LAdd => TBin TPlus x y | LSub => TBin TMinus x y | LMul => TBin TTimes x y
    | LAnd => TBin TAnd x y | LOr => TBin TOr x y | LXor => TBin TXor x y
    | LShl => TBin TShl x y | LShrU => TBin TShr x y | LShrS => TSBin TSShr x y
    | LDivU => TBin TDiv x y | LRemU => TBin TMod x y | LDivS => TSBin TSDiv x y | LRemS => TSBin TSMod x y
    | LEq => TCmp TEq x y | LNe => TCmp TNe x y | LLtU => TCmp TLt x y | LLeU => TCmp TLe x y
    | LLtS => TSCmp TLt x y | LLeS => TSCmp TLe x y
    | LFAdd => TFBin TFAdd x y | LFSub => TFBin TFSub x y | LFMul => TFBin TFMul x y
End

Definition tree_e_def:
  tree_e nh (LConst w) = TLit w /\
  tree_e nh (LVar v) = TVar v /\
  tree_e nh LLocalId = TLid /\
  tree_e nh LGroupId = TGid /\
  tree_e nh LGroupSize = TInfo 0 /\
  tree_e nh LNumGroups = TInfo 1 /\
  tree_e nh (LLen b) = TInfo (2 + b) /\
  tree_e nh (LBound k) = TInfo (2 + nh + k) /\
  tree_e nh (LUn LNeg e) = TBin TMinus (TLit 0w) (tree_e nh e) /\
  tree_e nh (LUn LNot e) = TNot (tree_e nh e) /\
  tree_e nh (LBin op a b) = tree_bin op (tree_e nh a) (tree_e nh b) /\
  tree_e nh (LSel c a b) =
    (let m = (case c of
                LConst w => TLit (if w <> 0w then -1w else 0w)
              | _ => TBin TMinus (TLit 0w) (TCmp TNe (tree_e nh c) (TLit 0w))) in
       TBin TOr (TBin TAnd (tree_e nh a) m) (TBin TAnd (tree_e nh b) (TNot m)))
End

Definition tree_p_def:
  tree_p (LBuf b) = TBuf b /\ tree_p LShared = TSh
End

(* What a folded condition is known to be. *)
Definition known_def:
  known (LConst w) = SOME (w <> 0w) /\
  known (LBin LLtU (LConst k) (LLen b)) = (if k <+ 0x40000000w then NONE else SOME F) /\
  known _ = NONE
End

Definition tree_s_def:
  tree_s nh LSkip = TNop /\
  tree_s nh (LSet v e) = TSet v (tree_e nh (fold e)) /\
  tree_s nh (LLoad v p e) = TRead v (tree_p p) (tree_e nh (fold e)) /\
  tree_s nh (LStore p e1 e2) = TWrite (tree_p p) (tree_e nh (fold e1)) (tree_e nh (fold e2)) /\
  tree_s nh (LAtomic op p e1 e2) = TAtomic op (tree_p p) (tree_e nh (fold e1)) (tree_e nh (fold e2)) /\
  tree_s nh LBarrier = TBarrier /\
  tree_s nh (LSeq s1 s2) = TSeq (tree_s nh s1) (tree_s nh s2) /\
  tree_s nh (LIf e s1 s2) =
    (case known (fold e) of
       SOME T => TJust (tree_s nh s1)
     | SOME F => TJust (tree_s nh s2)
     | NONE => TIf (tree_e nh (fold e)) (tree_s nh s1) (tree_s nh s2)) /\
  tree_s nh (LFor v e s) = TFor v (tree_e nh (fold e)) (tree_s nh s)
End

Definition tree_k_def:
  tree_k (lk : lkernel) nh = <| tbufs := nh ; tsh := lk.lshared ; tbody := tree_s nh lk.lbody |>
End

(* ---- For the printers: the type of each buffer's words ----

   In both languages an atomic's signedness is its word's type. A buffer a signed min or max applies to holds i32, any other u32, and
   one needing both is refused; add, and, or and xor are the same bits for either. A workgroup array of 2^30 words is refused too: the
   prologue's counter, a number in TZero, is then below 2^32 in the u32 it is printed as, for any workgroup under 2^30 threads. *)

Definition tatoms_def:
  tatoms p (TAtomic op q e1 e2) = (if p = q then [op] else []) /\
  tatoms p (TSeq s1 s2) = tatoms p s1 ++ tatoms p s2 /\
  tatoms p (TJust s) = tatoms p s /\
  tatoms p (TIf e s1 s2) = tatoms p s1 ++ tatoms p s2 /\
  tatoms p (TFor v e s) = tatoms p s /\
  tatoms p _ = []
End

Definition tint_def:
  tint s p = EXISTS (\op. op = ASMin \/ op = ASMax) (tatoms p s)
End

Definition ttyped_def:
  ttyped tk <=> tk.tsh < 1073741824 /\
    EVERY (\p. ~(tint tk.tbody p /\ EXISTS (\op. op = AUMin \/ op = AUMax) (tatoms p tk.tbody))) (TSh :: GENLIST TBuf tk.tbufs)
End

(* The locals the body names, to declare. *)
Definition tevars_def:
  tevars (TVar v) = [v] /\
  tevars (TNot e) = tevars e /\
  tevars (TBin op a b) = tevars a ++ tevars b /\
  tevars (TSBin op a b) = tevars a ++ tevars b /\
  tevars (TCmp op a b) = tevars a ++ tevars b /\
  tevars (TSCmp op a b) = tevars a ++ tevars b /\
  tevars (TFBin op a b) = tevars a ++ tevars b /\
  tevars _ = []
End

Definition tsvars_def:
  tsvars (TSet v e) = v :: tevars e /\
  tsvars (TRead v p e) = v :: tevars e /\
  tsvars (TWrite p e1 e2) = tevars e1 ++ tevars e2 /\
  tsvars (TAtomic op p e1 e2) = tevars e1 ++ tevars e2 /\
  tsvars (TSeq s1 s2) = tsvars s1 ++ tsvars s2 /\
  tsvars (TJust s) = tsvars s /\
  tsvars (TIf e s1 s2) = tevars e ++ tsvars s1 ++ tsvars s2 /\
  tsvars (TFor v e s) = v :: tevars e ++ tsvars s /\
  tsvars _ = []
End

(* Whether the body has a float operation: the WGSL printer refuses one. *)
Definition tefl_def:
  tefl (TFBin op a b) = T /\
  tefl (TNot e) = tefl e /\
  tefl (TBin op a b) = (tefl a \/ tefl b) /\
  tefl (TSBin op a b) = (tefl a \/ tefl b) /\
  tefl (TCmp op a b) = (tefl a \/ tefl b) /\
  tefl (TSCmp op a b) = (tefl a \/ tefl b) /\
  tefl _ = F
End

Definition tsfl_def:
  tsfl (TSet v e) = tefl e /\
  tsfl (TRead v p e) = tefl e /\
  tsfl (TWrite p e1 e2) = (tefl e1 \/ tefl e2) /\
  tsfl (TAtomic op p e1 e2) = (tefl e1 \/ tefl e2) /\
  tsfl (TSeq s1 s2) = (tsfl s1 \/ tsfl s2) /\
  tsfl (TJust s) = tsfl s /\
  tsfl (TIf e s1 s2) = (tefl e \/ tsfl s1 \/ tsfl s2) /\
  tsfl (TFor v e s) = (tefl e \/ tsfl s) /\
  tsfl _ = F
End
