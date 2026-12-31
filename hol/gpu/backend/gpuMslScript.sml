(* A model of the Metal Shading Language subset the MSL backend emits, and the printer (docs/design/graphics.md, "Backends").

   DRAFT for review (G1 model fidelity). gpuMslProof proves the translation from the IR against it.

   The fragment: one `kernel void` function; uint locals, all set to 0 when declared; `device uint*` buffers at [[buffer(b)]] and one
   `constant uint*` info buffer after them, holding the buffers' lengths and then the bounds; one `threadgroup uint` array; the
   builtins thread_position_in_threadgroup, threadgroup_position_in_grid, threads_per_threadgroup and threadgroups_per_grid; uint
   arithmetic, `as_type<int>` for the signed operations, `select`, `if`, `for` over a uint counter, `threadgroup_barrier`, and
   `atomic_fetch_*_explicit` with memory_order_relaxed through a cast to `device` or `threadgroup` `atomic_uint*` or `atomic_int*`.

   ---- Specifications transcribed, and how this file cites them ----

   [MSL]   Metal Shading Language Specification (Apple), version 4.1. Cited by its section numbers (it is a versioned PDF with no
           stable web anchors): 1.6.3 (the fp math_mode / contract pragmas), 8.1 (denormals may be flushed), 8.2 (the device's
           rounding mode, round to nearest even OR toward zero, with no way to query or set it), 8.4 and Table 8.2 (add/sub/mul
           correctly rounded). Section numbers are as read for MSL 4.1; a reader on another version should match by heading.
   [C++14] ISO/IEC 14882:2014, the base language for MSL's integer and expression semantics. Cited by stable clause name:
           [basic.fundamental] (unsigned arithmetic is modular), [expr.shift] (shift >= width is undefined; `>>` of a negative
           signed value is implementation-defined), [expr.mul] (division/remainder by zero, and the INT_MIN / -1 overflow, are
           undefined; signed division truncates toward zero).

   ---- Clause by clause, what this model reads each construct as ----

   Integer arithmetic (mopv MPlus/MMinus/MTimes; MUn MNeg; comparisons): uint wraps modulo 2^32 ([C++14 basic.fundamental]);
     comparisons give bool and uint(bool) is 1 or 0.
   Bitwise (mopv MBitAnd/MBitOr/MBitXor; MUn MCompl): bitwise and/or/xor and complement.
   Shifts (mopv MShl/MShr logical, msop MSShr arithmetic): a shift by 32 or more is undefined ([C++14 expr.shift]: shift count >=
     the operand width is undefined). `>>` on a signed (int) value is arithmetic; [C++14 expr.shift] makes that implementation-
     defined for negative values, so it is ASSUMED (not pinned by a spec). topv/msopv give NONE at a shift of 32 or more.
   Division and remainder (mopv MDiv/MMod unsigned, msop MSDiv/MSMod signed): unsigned /,% by 0 undefined; signed /,% by 0, and the
     INT_MIN / -1 case, undefined ([C++14 expr.mul]); signed division truncates toward zero and the remainder takes the dividend's
     sign. mopv/msopv give NONE in each undefined case.
   select (MSelect a b c): [MSL] select(a, b, c) evaluates all three and gives c ? b : a (used as select(else, then, c != 0u)).
   Floating point (mfopv MFAdd/MFSub/MFMul):
   - [MSL 8.4, Table 8.2] binary32 add/sub/mul are correctly rounded, [MSL 8.2] in the device's rounding mode -- round to nearest
     even OR toward zero, with no way to query or set it -- and [MSL 8.1] a denormal operand or result may be flushed to zero. The
     printed source carries `#pragma METAL fp math_mode(safe)` (forbids any result-changing transform) and `#pragma METAL fp
     contract(off)` (forbids fusing) ([MSL 1.6.3]). MFAdd/MFSub/MFMul are an `as_type<float>` of both operands, the operation, and
     an `as_type<uint>` back (fadd/fsub/fmul). The model reads them as rounded to nearest even where operands and result are normal,
     undefined otherwise (gpuHw's `rte`). ** Nearest even is a DEVICE fact, not [MSL]'s ** (8.2 also allows toward zero): the host
     uses this module only on a device whose rounding probe (test/metal_run.swift) finds nearest even, and the integer-only module
     elsewhere. This is item 4 of the trust table (graphics.md), permanent.
   Memory (mplace MDev/MTg; MRead/MWrite/MAtomic):
   - An access through a device pointer outside its buffer, or outside the threadgroup array, is undefined.
   - Threadgroup memory is undefined until written; the prologue (the MZero loop then a barrier) zeroes it (gpuPrologue).
   - threadgroup_barrier(mem_threadgroup) must be reached by every thread of the threadgroup (true under kernel_ok: no barrier in an
     `if`, uniform loop bounds) and orders threadgroup memory among them.
   - Relaxed atomics (atomic_fetch_*_explicit, memory_order_relaxed) through a cast to a device/threadgroup atomic pointer: the cast
     is the one SPIRV-Cross also emits; it is ASSUMED to be the atomic operation on that word. Each is indivisible.

   ---- What stays assumed, and the exit from DRAFT ----
   Undefined is a step to `mub`. What the model does not establish, and the proofs assume: that the Metal compiler, driver and GPU
   do what this reading says; the implementation-defined `>>` and the atomic-pointer-cast noted above; and that for dispatches that
   keep FahrGPU's rules, Metal's memory model gives the results of interleaving these steps. Metal specifies its memory model in
   prose only, so unlike SPIR-V and WGSL this LAST assumption stays even after G2 -- it is item 2 of the trust table for MSL,
   permanent. The self-tests check these against the interpreter, not prove them. This model leaves DRAFT when its clauses are cited
   [done] and the MSL printer round-trip proof (G3/gpu-backends) has landed; the memory-model and device-rounding items stay as
   documented trust-table assumptions. *)
Theory gpuMsl
Ancestors
  gpuMachine gpuLir gpuHw machine_ieee words string
Libs
  wordsLib

(* ---- Syntax ---- *)

Datatype: mbuiltin = MLid | MGid | MGsz | MNgr
End

Datatype: mun = MNeg | MCompl
End

(* uint operators *)
Datatype: mop = MPlus | MMinus | MTimes | MBitAnd | MBitOr | MBitXor | MShl | MShr | MDiv | MMod
End

(* as_type<uint>(as_type<int>(a) op as_type<int>(b)) *)
Datatype: msop = MSShr | MSDiv | MSMod
End

Datatype: mcmp = MEq | MNe | MLt | MLe
End

(* fadd(a, b), fsub(a, b), fmul(a, b): as_type<uint>(as_type<float>(a) op as_type<float>(b)) *)
Datatype: mfop = MFAdd | MFSub | MFMul
End

Datatype:
  mexp = MLit word32                     (* 5u *)
       | MVar num                        (* v3 *)
       | MBuiltin mbuiltin               (* lid, gid, gsz, ngr *)
       | MInfo num                       (* info[i] *)
       | MUn mun mexp                    (* (-a), (~a) *)
       | MBin mop mexp mexp              (* (a op b) on uint *)
       | MSBin msop mexp mexp            (* as_type<uint>(as_type<int>(a) op as_type<int>(b)) *)
       | MCmp mcmp mexp mexp             (* uint(a op b) *)
       | MSCmp mcmp mexp mexp            (* uint(as_type<int>(a) op as_type<int>(b)) *)
       | MSelect mexp mexp mexp          (* select(a, b, c != 0u) *)
       | MFBin mfop mexp mexp            (* fadd(a, b), fsub(a, b), fmul(a, b) *)
End

Datatype: mplace = MDev num | MTg
End

Datatype:
  mstmt = MNop
        | MAssign num mexp               (* v = e; *)
        | MRead num mplace mexp          (* v = p[i]; *)
        | MWrite mplace mexp mexp        (* p[i] = e; *)
        | MAtomic aop mplace mexp mexp   (* atomic_fetch_op_explicit(&p[i] cast to a device or threadgroup atomic, e, memory_order_relaxed); *)
        | MBarrier                       (* threadgroup_barrier(mem_flags::mem_threadgroup); *)
        | MBlock mstmt mstmt             (* s1 s2 *)
        | MIf mexp mstmt mstmt           (* if (c != 0u) { s1 } else { s2 } *)
        | MFor num mexp mstmt            (* { uint nc = e; for (vc = 0u; vc < nc; vc = vc + 1u) { s } } *)
End

(* A kernel: how many device buffers, the threadgroup array's length (0: none), and its body, run after the prologue
   that zeroes the threadgroup array: for (z = lid; z < n; z = z + gsz) sh[z] = 0u; then a barrier. *)
Datatype: mkernel = <| mbufs : num ; mtg : num ; mbody : mstmt |>
End

(* ---- What a dispatch binds ---- *)

(* The buffers' handles in binding order, the info buffer's words, and the shape. *)
Datatype: menv = <| mhandles : num list ; minfo : num -> word32 ; mlens : num -> num ; mgs : num ; mngroups : num |>
End

(* ---- Semantics ---- *)

Datatype: mframe = MRun mstmt | MTest num word32 mstmt | MIncr num word32 mstmt | MZero num
End

Datatype: mthread = <| mcont : mframe list ; mv : num -> word32 ; mtid : num ; mub : bool |>
End

Definition mbuiltin_def:
  mbuiltin env th MLid = n2w (th.mtid MOD env.mgs) /\
  mbuiltin env th MGid = n2w (th.mtid DIV env.mgs) /\
  mbuiltin env th MGsz = n2w env.mgs /\
  mbuiltin env th MNgr = n2w env.mngroups
End

(* Integer ops; see the header's "Clause by clause" for the [MSL]/[C++14] citations. NONE marks the undefined cases (shift >= 32;
   unsigned /,% by 0) so the model reads them undefined; mstep turns NONE into a step to `mub`. msopv's INT_MIN / -1 cases (and
   signed /,% by 0) are NONE likewise ([C++14 expr.mul]). *)
Definition mopv_def:
  mopv MPlus x y = SOME (x + y) /\
  mopv MMinus x y = SOME (x - y) /\
  mopv MTimes x y = SOME (x * y) /\
  mopv MBitAnd x y = SOME (x && y) /\
  mopv MBitOr x y = SOME (x || y) /\
  mopv MBitXor x y = SOME (x ?? y) /\
  mopv MShl x y = (if w2n y < 32 then SOME (x << w2n y) else NONE) /\
  mopv MShr x y = (if w2n y < 32 then SOME (x >>> w2n y) else NONE) /\
  mopv MDiv x y = (if y = 0w then NONE else SOME (word_div x y)) /\
  mopv MMod x y = (if y = 0w then NONE else SOME (word_mod x y))
End

(* int is the same 32 bits read as two's complement: as_type is a reinterpretation. *)
Definition msopv_def:
  msopv MSShr x y = (if w2n y < 32 then SOME (x >> w2n y) else NONE) /\
  msopv MSDiv x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_quot x y)) /\
  msopv MSMod x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_rem x y))
End

Definition mcmpv_def:
  mcmpv MEq x y = (x = y) /\
  mcmpv MNe x y = (x <> y) /\
  mcmpv MLt x y = (x <+ y) /\
  mcmpv MLe x y = (x <=+ y)
End

Definition mscmpv_def:
  mscmpv MLt x y = ((x : word32) < y) /\
  mscmpv MLe x y = (x <= y) /\
  mscmpv MEq x y = (x = y) /\
  mscmpv MNe x y = (x <> y)
End

(* Float ops ([MSL 8.4/Table 8.2/8.2/8.1], header). `rte` is defined only on normal operands and result (gpuHw); nearest even is
   the device's rounding (probe-gated), not pinned by [MSL] 8.2. *)
Definition mfopv_def:
  mfopv MFAdd x y = rte fp32_add x y /\
  mfopv MFSub x y = rte fp32_sub x y /\
  mfopv MFMul x y = rte fp32_mul x y
End

Definition meval_def:
  meval env th (MLit w) = SOME w /\
  meval env th (MVar v) = SOME (th.mv v) /\
  meval env th (MBuiltin b) = SOME (mbuiltin env th b) /\
  meval env th (MInfo i) = SOME (env.minfo i) /\
  meval env th (MUn MNeg e) = OPTION_MAP word_2comp (meval env th e) /\
  meval env th (MUn MCompl e) = OPTION_MAP word_1comp (meval env th e) /\
  meval env th (MBin op a b) =
    (case (meval env th a, meval env th b) of (SOME x, SOME y) => mopv op x y | _ => NONE) /\
  meval env th (MSBin op a b) =
    (case (meval env th a, meval env th b) of (SOME x, SOME y) => msopv op x y | _ => NONE) /\
  meval env th (MCmp op a b) =
    (case (meval env th a, meval env th b) of (SOME x, SOME y) => SOME (if mcmpv op x y then 1w else 0w) | _ => NONE) /\
  meval env th (MSCmp op a b) =
    (case (meval env th a, meval env th b) of (SOME x, SOME y) => SOME (if mscmpv op x y then 1w else 0w) | _ => NONE) /\
  meval env th (MSelect a b c) =
    (case (meval env th a, meval env th b, meval env th c) of
       (SOME x, SOME y, SOME z) => SOME (if z <> 0w then y else x)
     | _ => NONE) /\
  meval env th (MFBin op a b) =
    (case (meval env th a, meval env th b) of (SOME x, SOME y) => mfopv op x y | _ => NONE)
End

(* Element i of a place: buffer b is the handles' b-th, of mlens words; the threadgroup array is the workgroup's, of tg words. *)
Definition mres_def:
  mres env tg th (MDev b) i =
    (if b < LENGTH env.mhandles /\ i < env.mlens b then SOME (G (EL b env.mhandles) i) else NONE) /\
  mres env tg th MTg i = (if i < tg then SOME (S (th.mtid DIV env.mgs) i) else NONE)
End

Definition msetv_def:
  msetv v x th = th with mv := (v =+ x) th.mv
End

Definition mstep_def:
  mstep env tg th =
    if th.mub then ADone else
    case th.mcont of
      [] => ADone
    | MZero z :: c =>
        (* the prologue: for (z = lid; z < tg; z = z + gsz) sh[z] = 0u; then the barrier *)
        if z < tg then AUpdate (S (th.mtid DIV env.mgs) z) (K 0w) (th with mcont := MZero (z + env.mgs) :: c)
        else ABar (th with mcont := c)
    | MRun MNop :: c => ALocal (th with mcont := c)
    | MRun (MAssign v e) :: c =>
        (case meval env th e of NONE => ALocal (th with mub := T) | SOME x => ALocal (msetv v x (th with mcont := c)))
    | MRun (MRead v p e) :: c =>
        (case OPTION_BIND (meval env th e) (\i. mres env tg th p (w2n i)) of
           NONE => ALocal (th with mub := T)
         | SOME a => ARead a (\x. msetv v x (th with mcont := c)))
    | MRun (MWrite p e1 e2) :: c =>
        (case (OPTION_BIND (meval env th e1) (\i. mres env tg th p (w2n i)), meval env th e2) of
           (SOME a, SOME x) => AUpdate a (K x) (th with mcont := c)
         | _ => ALocal (th with mub := T))
    | MRun (MAtomic op p e1 e2) :: c =>
        (case (OPTION_BIND (meval env th e1) (\i. mres env tg th p (w2n i)), meval env th e2) of
           (SOME a, SOME x) => AUpdate a (aop op x) (th with mcont := c)
         | _ => ALocal (th with mub := T))
    | MRun MBarrier :: c => ABar (th with mcont := c)
    | MRun (MBlock s1 s2) :: c => ALocal (th with mcont := MRun s1 :: MRun s2 :: c)
    | MRun (MIf e s1 s2) :: c =>
        (case meval env th e of
           NONE => ALocal (th with mub := T)
         | SOME x => ALocal (th with mcont := MRun (if x <> 0w then s1 else s2) :: c))
    | MRun (MFor v e s) :: c =>
        (case meval env th e of
           NONE => ALocal (th with mub := T)
         | SOME n => ALocal (msetv v 0w (th with mcont := MTest v n s :: c)))
    | MTest v n s :: c =>
        if th.mv v <+ n then ALocal (th with mcont := MRun s :: MIncr v n s :: c) else ALocal (th with mcont := c)
    | MIncr v n s :: c => ALocal (msetv v (th.mv v + 1w) (th with mcont := MTest v n s :: c))
End

(* A thread starts with its locals 0 and the prologue first (with no threadgroup array it is only the barrier). *)
Definition minit_def:
  minit mk env t =
    <| mcont := [MZero (t MOD env.mgs); MRun mk.mbody] ;
       mv := K 0w ; mtid := t ; mub := F |>
End

(* ---- From the IR ---- *)

Definition msl_e_def:
  msl_e nh (LConst w) = MLit w /\
  msl_e nh (LVar v) = MVar v /\
  msl_e nh LLocalId = MBuiltin MLid /\
  msl_e nh LGroupId = MBuiltin MGid /\
  msl_e nh LGroupSize = MBuiltin MGsz /\
  msl_e nh LNumGroups = MBuiltin MNgr /\
  msl_e nh (LBound k) = MInfo (nh + k) /\
  msl_e nh (LLen b) = MInfo b /\
  msl_e nh (LUn LNeg e) = MUn MNeg (msl_e nh e) /\
  msl_e nh (LUn LNot e) = MUn MCompl (msl_e nh e) /\
  msl_e nh (LBin op a b) =
    (let x = msl_e nh a in let y = msl_e nh b in
     case op of
       LAdd => MBin MPlus x y | LSub => MBin MMinus x y | LMul => MBin MTimes x y
     | LAnd => MBin MBitAnd x y | LOr => MBin MBitOr x y | LXor => MBin MBitXor x y
     | LShl => MBin MShl x y | LShrU => MBin MShr x y | LShrS => MSBin MSShr x y
     | LDivU => MBin MDiv x y | LRemU => MBin MMod x y | LDivS => MSBin MSDiv x y | LRemS => MSBin MSMod x y
     | LEq => MCmp MEq x y | LNe => MCmp MNe x y | LLtU => MCmp MLt x y | LLeU => MCmp MLe x y
     | LLtS => MSCmp MLt x y | LLeS => MSCmp MLe x y
     | LFAdd => MFBin MFAdd x y | LFSub => MFBin MFSub x y | LFMul => MFBin MFMul x y) /\
  msl_e nh (LSel c a b) = MSelect (msl_e nh b) (msl_e nh a) (msl_e nh c)
End

Definition msl_p_def:
  msl_p (LBuf b) = MDev b /\
  msl_p LShared = MTg
End

Definition msl_s_def:
  msl_s nh LSkip = MNop /\
  msl_s nh (LSet v e) = MAssign v (msl_e nh e) /\
  msl_s nh (LLoad v p e) = MRead v (msl_p p) (msl_e nh e) /\
  msl_s nh (LStore p e1 e2) = MWrite (msl_p p) (msl_e nh e1) (msl_e nh e2) /\
  msl_s nh (LAtomic op p e1 e2) = MAtomic op (msl_p p) (msl_e nh e1) (msl_e nh e2) /\
  msl_s nh LBarrier = MBarrier /\
  msl_s nh (LSeq s1 s2) = MBlock (msl_s nh s1) (msl_s nh s2) /\
  msl_s nh (LIf e s1 s2) = MIf (msl_e nh e) (msl_s nh s1) (msl_s nh s2) /\
  msl_s nh (LFor v e s) = MFor v (msl_e nh e) (msl_s nh s)
End

(* ---- The printer ---- *)

Definition num_str_def:
  num_str n = toString (n : num)
End

Definition lit_def:
  lit (w : word32) = num_str (w2n w) ++ "u"
End

Definition pexp_def:
  pexp (MLit w) = lit w /\
  pexp (MVar v) = "v" ++ num_str v /\
  pexp (MBuiltin MLid) = "lid" /\
  pexp (MBuiltin MGid) = "gid" /\
  pexp (MBuiltin MGsz) = "gsz" /\
  pexp (MBuiltin MNgr) = "ngr" /\
  pexp (MInfo i) = "info[" ++ num_str i ++ "]" /\
  pexp (MUn MNeg e) = "(-" ++ pexp e ++ ")" /\
  pexp (MUn MCompl e) = "(~" ++ pexp e ++ ")" /\
  pexp (MBin op a b) =
    "(" ++ pexp a ++
    (case op of MPlus => " + " | MMinus => " - " | MTimes => " * " | MBitAnd => " & " | MBitOr => " | "
              | MBitXor => " ^ " | MShl => " << " | MShr => " >> " | MDiv => " / " | MMod => " % ") ++
    pexp b ++ ")" /\
  pexp (MSBin op a b) =
    "as_type<uint>(as_type<int>(" ++ pexp a ++ ")" ++
    (case op of MSShr => " >> " | MSDiv => " / " | MSMod => " % ") ++ "as_type<int>(" ++ pexp b ++ "))" /\
  pexp (MCmp op a b) =
    "uint(" ++ pexp a ++ (case op of MEq => " == " | MNe => " != " | MLt => " < " | MLe => " <= ") ++ pexp b ++ ")" /\
  pexp (MSCmp op a b) =
    "uint(as_type<int>(" ++ pexp a ++ ")" ++ (case op of MEq => " == " | MNe => " != " | MLt => " < " | MLe => " <= ") ++
    "as_type<int>(" ++ pexp b ++ "))" /\
  pexp (MSelect a b c) = "select(" ++ pexp a ++ ", " ++ pexp b ++ ", " ++ pexp c ++ " != 0u)" /\
  pexp (MFBin op a b) = (case op of MFAdd => "fadd(" | MFSub => "fsub(" | MFMul => "fmul(") ++ pexp a ++ ", " ++ pexp b ++ ")"
End

Definition pplace_def:
  pplace (MDev b) = "b" ++ num_str b /\
  pplace MTg = "sh"
End

Definition aname_def:
  aname AAdd = "add" /\ aname AUMin = "min" /\ aname AUMax = "max" /\ aname ASMin = "min" /\ aname ASMax = "max" /\
  aname AAnd = "and" /\ aname AOr = "or" /\ aname AXor = "xor"
End

Definition asigned_def:
  asigned ASMin = T /\ asigned ASMax = T /\ asigned _ = F
End

Definition pstmt_def:
  pstmt MNop = "" /\
  pstmt (MAssign v e) = "v" ++ num_str v ++ " = " ++ pexp e ++ ";\n" /\
  pstmt (MRead v p e) = "v" ++ num_str v ++ " = " ++ pplace p ++ "[" ++ pexp e ++ "];\n" /\
  pstmt (MWrite p e1 e2) = pplace p ++ "[" ++ pexp e1 ++ "] = " ++ pexp e2 ++ ";\n" /\
  pstmt (MAtomic op p e1 e2) =
    "atomic_fetch_" ++ aname op ++ "_explicit((" ++ (case p of MDev b => "device " | MTg => "threadgroup ") ++
    (if asigned op then "atomic_int" else "atomic_uint") ++ "*)&" ++ pplace p ++ "[" ++ pexp e1 ++ "], " ++
    (if asigned op then "as_type<int>(" ++ pexp e2 ++ ")" else pexp e2) ++ ", memory_order_relaxed);\n" /\
  pstmt MBarrier = "threadgroup_barrier(mem_flags::mem_threadgroup);\n" /\
  pstmt (MBlock s1 s2) = pstmt s1 ++ pstmt s2 /\
  pstmt (MIf e s1 s2) = "if (" ++ pexp e ++ " != 0u) {\n" ++ pstmt s1 ++ "} else {\n" ++ pstmt s2 ++ "}\n" /\
  pstmt (MFor v e s) =
    "{\nuint n" ++ num_str v ++ " = " ++ pexp e ++ ";\nfor (v" ++ num_str v ++ " = 0u; v" ++ num_str v ++ " < n" ++
    num_str v ++ "; v" ++ num_str v ++ " = v" ++ num_str v ++ " + 1u) {\n" ++ pstmt s ++ "}\n}\n"
End

(* The locals the body names, to declare. *)
Definition mevars_def:
  mevars (MVar v) = [v] /\
  mevars (MUn op a) = mevars a /\
  mevars (MBin op a b) = mevars a ++ mevars b /\
  mevars (MSBin op a b) = mevars a ++ mevars b /\
  mevars (MCmp op a b) = mevars a ++ mevars b /\
  mevars (MSCmp op a b) = mevars a ++ mevars b /\
  mevars (MSelect a b c) = mevars a ++ mevars b ++ mevars c /\
  mevars (MFBin op a b) = mevars a ++ mevars b /\
  mevars _ = []
End

Definition msvars_def:
  msvars (MAssign v e) = v :: mevars e /\
  msvars (MRead v p e) = v :: mevars e /\
  msvars (MWrite p e1 e2) = mevars e1 ++ mevars e2 /\
  msvars (MAtomic op p e1 e2) = mevars e1 ++ mevars e2 /\
  msvars (MBlock s1 s2) = msvars s1 ++ msvars s2 /\
  msvars (MIf e s1 s2) = mevars e ++ msvars s1 ++ msvars s2 /\
  msvars (MFor v e s) = v :: mevars e ++ msvars s /\
  msvars _ = []
End

Definition pkernel_def:
  pkernel mk =
    "#include <metal_stdlib>\nusing namespace metal;\n\n" ++
    "#pragma METAL fp math_mode(safe)\n#pragma METAL fp contract(off)\n" ++
    "static uint fadd(uint a, uint b) { float r = as_type<float>(a) + as_type<float>(b); return as_type<uint>(r); }\n" ++
    "static uint fsub(uint a, uint b) { float r = as_type<float>(a) - as_type<float>(b); return as_type<uint>(r); }\n" ++
    "static uint fmul(uint a, uint b) { float r = as_type<float>(a) * as_type<float>(b); return as_type<uint>(r); }\n\n" ++
    "kernel void fahr(\n" ++
    CONCAT (GENLIST (\b. "device uint* b" ++ num_str b ++ " [[buffer(" ++ num_str b ++ ")]],\n") mk.mbufs) ++
    "constant uint* info [[buffer(" ++ num_str mk.mbufs ++ ")]],\n" ++
    "uint lid [[thread_position_in_threadgroup]], uint gid [[threadgroup_position_in_grid]],\n" ++
    "uint gsz [[threads_per_threadgroup]], uint ngr [[threadgroups_per_grid]])\n{\n" ++
    CONCAT (MAP (\v. "uint v" ++ num_str v ++ " = 0u;\n") (nub (msvars mk.mbody))) ++
    "threadgroup uint sh[" ++ num_str (MAX mk.mtg 1) ++ "];\n" ++
    "for (uint z = lid; z < " ++ num_str mk.mtg ++ "u; z = z + gsz) sh[z] = 0u;\n" ++
    "threadgroup_barrier(mem_flags::mem_threadgroup);\n" ++
    pstmt mk.mbody ++ "}\n"
End
