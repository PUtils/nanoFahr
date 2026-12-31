(* A model of the SPIR-V subset the SPIR-V backend emits (docs/design/graphics.md, "Backends").

   DRAFT for review (G1 model fidelity). gpuSpirvProof proves the translation from the IR against it.

   The module: SPIR-V 1.3, capability Shader, Logical addressing, the GLSL450 memory model, one GLCompute entry point. Every value is
   a 32-bit integer of one type, %uint; the signed operations are SPIR-V's own opcodes, which read the bits as two's complement. The
   storage buffers are Block structs of one runtime array of %uint, at set 0, bindings 0 .. nh, the last the info buffer (the
   buffers' lengths, then the bounds). One Workgroup array of %uint without an initializer. The workgroup size is specialization
   constant 0 (decorated WorkgroupSize); LocalInvocationId, WorkgroupId and NumWorkgroups are Input variables of %v3uint. Registers
   and counters are Function variables initialized to 0.

   SPIR-V is a control-flow graph of blocks of SSA instructions, not a tree, so the model is one: a function is a list of blocks,
   each a label, its instructions, an optional merge instruction and a terminator; a thread is at a block and an instruction in it,
   with the values its ids have been given. Merge instructions are part of the module (spirv-val checks them) and do nothing.

   ---- Specifications transcribed, and how this file cites them ----

   [SPIR-V]  SPIR-V Specification, Unified, Revision for 1.3. https://registry.khronos.org/SPIR-V/specs/unified1/SPIRV.html
             Cited by the spec's own stable anchors: an opcode by its name (e.g. [SPIR-V OpIAdd]) and a section by its heading
             anchor (Arithmetic Instructions #Arithmetic, Bit Instructions #Bit, Conversion Instructions #Conversion, Relational
             and Logical Instructions #Relational_and_Logical, Memory Instructions #Memory, Atomic Instructions #Atomic, Barrier
             Instructions #Barrier, Scope <id> #Scope_-id-, Memory Semantics <id> #Memory_Semantics_-id-, Structured Control Flow
             #StructuredControlFlow). Opcode-name and heading anchors are stable across SPIR-V versions; numeric section numbers
             are not, so they are not cited here.
   [Vulkan]  Vulkan, Appendix "Vulkan Environment for SPIR-V".
             https://registry.khronos.org/vulkan/specs/latest/html/vkspec.html  (per-appendix mirror: docs.vulkan.org/spec/latest/
             appendices/spirvenv.html). Cited by appendix anchor: Precision and Operation of SPIR-V Instructions
             #spirvenv-precision-operation, Precision of Individual Operations (and its "Correctly Rounded" subsections)
             #spirvenv-op-prec, Evaluation of Expressions #spirvenv-evaluation-expressions, Runtime SPIR-V Validation
             #spirvenv-module-validation-runtime, Standalone SPIR-V Validation #spirvenv-module-validation-standalone, Buffer
             Indexing Calculations #spirvenv-buffer-indexing, Versions and Formats #_versions_and_formats. The target is the
             Vulkan 1.1 environment, which requires SPIR-V 1.3 ([Vulkan] #_versions_and_formats); every opcode the model reads
             exists in SPIR-V 1.3. Appendix anchors were read 2026-12-25.

   ---- Clause by clause, what this model reads each construct as ----

   Integer arithmetic ([SPIR-V] #Arithmetic):
   - [SPIR-V OpIAdd], [SPIR-V OpISub], [SPIR-V OpIMul] -- the result is the low 32 bits of the exact result, i.e. wrap modulo 2^32
     (the components are %uint, 32 bits). No NoSignedWrap/NoUnsignedWrap decoration is emitted, so overflow is defined (wrapping).
   - [SPIR-V OpSNegate] -- signed negate, read as 0 - x (two's complement), which wraps.
   - [SPIR-V OpUDiv], [SPIR-V OpUMod] -- unsigned division/remainder; [SPIR-V] leaves the result undefined when the divisor is 0.
   - [SPIR-V OpSDiv] -- signed division truncating toward zero; undefined when the divisor is 0 ([SPIR-V]). The model also reads the
     INT_MIN / -1 case as undefined: [SPIR-V] does not define it (the true quotient 2^31 is not a representable signed 32-bit value),
     so this is a conservative reading, left to `sub`.
   - [SPIR-V OpSRem] -- signed remainder whose sign follows the dividend; undefined when the divisor is 0 ([SPIR-V]), and (as OpSDiv)
     the model reads INT_MIN / -1 conservatively as undefined. NOTE: the backend does not EMIT OpSRem; see "language vs. emitted
     fragment" below. The constructor SSRem gives OpSRem's meaning for the model's own completeness.
   Bitwise and shifts ([SPIR-V] #Bit):
   - [SPIR-V OpBitwiseAnd], [SPIR-V OpBitwiseOr], [SPIR-V OpBitwiseXor] -- bitwise and/or/xor (SAnd/SOr/SXor).
   - [SPIR-V OpNot] -- bitwise complement (SNot).
   - [SPIR-V OpShiftLeftLogical], [SPIR-V OpShiftRightLogical], [SPIR-V OpShiftRightArithmetic] -- the Shift operand is consumed as
     unsigned, and the result is undefined when it is >= the bit width (32). ShiftRightArithmetic sign-extends.
   Comparisons ([SPIR-V] #Relational_and_Logical) -- each yields a %bool:
   - [SPIR-V OpIEqual] (SIEq), [SPIR-V OpINotEqual] (SINe), [SPIR-V OpULessThan] (SULt), [SPIR-V OpSLessThan] (SSLt),
     [SPIR-V OpULessThanEqual] (SULe), [SPIR-V OpSLessThanEqual] (SSLe).
   - [SPIR-V OpSelect] -- picks Object 1 or Object 2 (both already computed) on a scalar %bool Condition; this 1.3 module uses the
     pre-1.4 scalar-bool form (SSel).
   Floating point ([SPIR-V] #Arithmetic; [Vulkan] #spirvenv-op-prec):
   - [SPIR-V OpFAdd], [SPIR-V OpFSub], [SPIR-V OpFMul] on %float. [Vulkan] #spirvenv-op-prec (Table "Precision of Core SPIR-V
     Instructions") makes these "correctly rounded"; with the RoundingModeRTE execution mode for 32-bit floats they round to nearest
     even. RoundingModeRTE for 32 bits needs the device property shaderRoundingModeRTEFloat32 ([Vulkan]
     #spirvenv-module-validation-runtime, VUID-RuntimeSpirv-shaderRoundingModeRTEFloat32-06303). The NoContraction decoration
     forbids fusing these with other operations ([Vulkan] #spirvenv-evaluation-expressions). Where an operand or the result is not
     normal the device may flush it to zero, drop a zero's sign or assume no infinity or NaN, so the model leaves the step undefined
     there (gpuHw's `rte`). The model's SFAdd/SFSub/SFMul are such an instruction between two [SPIR-V OpBitcast]s (#Conversion,
     bit-pattern preserving) of the operands to %float and one of the result back to %uint.
   Memory ([SPIR-V] #Memory):
   - [SPIR-V OpAccessChain] into a runtime array or the Workgroup array: defined only within bounds. [Vulkan]'s robustBufferAccess
     (a device feature, in the Robustness chapter, not the SPIR-V appendix) is NOT relied on, so an out-of-bounds index is read as
     undefined. (The info buffer's words are reached only through its own chain.)
   - [SPIR-V OpLoad], [SPIR-V OpStore] -- load/store through a pointer in StorageBuffer or Workgroup.
   - Workgroup memory without an initializer is undefined at entry (the prologue zeroes it behind a barrier; gpuPrologue).
   Atomics ([SPIR-V] #Atomic):
   - [SPIR-V OpAtomicIAdd] and the other OpAtomic* the backend uses, with Relaxed Memory Semantics ([SPIR-V] #Memory_Semantics_-id-,
     Relaxed = no ordering), are each indivisible on their word.
   Barrier ([SPIR-V] #Barrier):
   - [SPIR-V OpControlBarrier] with Execution scope Workgroup, Memory scope Workgroup ([SPIR-V] #Scope_-id-, Workgroup = 2) and
     Memory Semantics AcquireRelease | WorkgroupMemory. [Vulkan] #spirvenv-module-validation-standalone allows Workgroup execution
     scope (VUID-StandaloneSpirv-None-04637) and Workgroup memory scope (VUID-StandaloneSpirv-None-07321) in the GLCompute model.
     It must be reached in dynamically uniform control flow and orders workgroup memory among the workgroup's invocations.
   Inputs and constants:
   - LocalInvocationId, WorkgroupId, NumWorkgroups are read by [SPIR-V OpLoad] of %v3uint Input variables (BuiltIn-decorated) and
     [SPIR-V OpCompositeExtract] of component 0; this 1-D module reads them as stid MOD/DIV the workgroup size and the group count.
   - The workgroup size is specialization constant 0 (OpSpecConstant, WorkgroupSize-decorated): it has the value the pipeline is
     created with.

   ---- Language vs. the fragment we emit ----
   The model gives each SPIR-V opcode above its own meaning, so it reads a spec-shaped subset slightly larger than what the backend
   emits. The backend proof (gpuSpirvProof) is about the emitted fragment only. One case is load-bearing: the backend computes a
   signed remainder as a - (a / b) * b via OpSDiv/OpIMul/OpISub, NOT OpSRem, because NVIDIA's compiler (580) miscompiles OpSRem of
   %uint operands when one is negative (docs/design/gpu-testing.md). OpSRem's meaning stays in the model (SSRem) but is never emitted.

   ---- What stays assumed, and the exit from DRAFT ----
   Undefined is a step to `sub`. What this model does not establish, and the proofs assume:
   - that the driver and GPU do what this reading says (item 5 of the trust table, graphics.md);
   - (G2, gpu-g2-memmodel) that for dispatches that keep FahrGPU's rules, the Vulkan memory model gives the results of interleaving
     these steps. This single sentence is G2's, not G1's; it is not transcribed here.
   This file leaves DRAFT only when (a) the clauses above are cited [done], (b) an executable reference interpreter compiled from
   this model's step function agrees with real drivers on the suite and on fuzz-transformed modules (G1b), and (c) a structural
   validity predicate transcribing [SPIR-V] #StructuredControlFlow replaces reliance on spirv-val and the backend is proved to emit
   only valid modules (G1c). Until then the self-tests check (a) against the interpreter on three drivers. *)
Theory gpuSpirv
Ancestors
  gpuMachine gpuLir gpuHw machine_ieee words
Libs
  wordsLib

(* ---- Syntax ---- *)

Datatype: sbuiltin = SLid | SGid | SNgr
End

Datatype:
  sbin = SIAdd | SISub | SIMul | SUDiv | SSDiv | SUMod | SSRem | SShl | SShrL | SShrA | SAnd | SOr | SXor
       | SFAdd | SFSub | SFMul                (* OpBitcast both, OpFAdd ..., OpBitcast back *)
End

Datatype: scmp = SIEq | SINe | SULt | SSLt | SULe | SSLe
End

(* An operand: an id the function computed, a constant, the workgroup size (the specialization constant). *)
Datatype: sarg = SId num | SConst word32 | SGsz
End

Datatype:
  sinstr = SBin num sbin sarg sarg               (* %r = OpIAdd %uint %a %b, ... *)
         | SCmp num scmp sarg sarg               (* %r = OpIEqual %bool %a %b, ... *)
         | SNeg num sarg | SNot num sarg         (* OpSNegate, OpNot *)
         | SSel num sarg sarg sarg               (* %r = OpSelect %uint %c %a %b, %c a bool id *)
         | SBuiltin num sbuiltin                 (* %v = OpLoad %v3uint %gl_X ; %r = OpCompositeExtract %uint %v 0 *)
         | SChainBuf num num sarg                (* %r = OpAccessChain %ptr %buf_b %uint_0 %i *)
         | SChainSh num sarg                     (* %r = OpAccessChain %ptr %sh %i *)
         | SLoad num num                         (* %r = OpLoad %uint %p *)
         | SLoadVar num num                      (* %r = OpLoad %uint %var_v *)
         | SStore num sarg                       (* OpStore %p %x *)
         | SStoreVar num sarg                    (* OpStore %var_v %x *)
         | SAtomic aop num num sarg              (* %r = OpAtomicIAdd %uint %p %scope %relaxed %x, ... *)
         | SBarrier                              (* OpControlBarrier %wg %wg %acqrel_wgmem *)
End

Datatype: smerge = SNoMerge | SSelMerge num | SLoopMerge num num
End

Datatype: sterm = SBranch num | SBranchCond num num num | SReturn
End

Datatype: sblock = <| slabel : num ; sbody : sinstr list ; smerge : smerge ; sterm : sterm |>
End

(* A module: how many storage buffers before info, the workgroup array's length (0: none), the Function variables, the blocks
   (the first is the entry). *)
Datatype: smodule = <| sbufs : num ; ssh : num ; svars : num list ; sblocks : sblock list |>
End

Datatype: senv = <| shandles : num list ; sinfo : num -> word32 ; slens : num -> num ; sgs : num ; sngroups : num |>
End

(* ---- Semantics ---- *)

Datatype: sptr = PBuf num num | PSh num | PInfo num
End

Datatype: sval = VW word32 | VB bool | VP sptr
End

Datatype:
  sthread = <| sat : sinstr list ; snext : smerge # sterm ; sids : num -> sval option ; sv : num -> word32 ; stid : num ;
               sub : bool |>
End

(* Each case transcribes the like-named opcode; see the header's "Clause by clause" for the [SPIR-V]/[Vulkan] anchors. The
   divide/remainder and shift cases give NONE exactly where the spec leaves the result undefined; sinstr_step turns NONE into a
   step to `sub`. SSDiv/SSRem also give NONE for INT_MIN / -1 (conservative; [SPIR-V] does not define it). *)
Definition sbinv_def:
  sbinv SIAdd x y = SOME (x + y) /\
  sbinv SISub x y = SOME (x - y) /\
  sbinv SIMul x y = SOME (x * y) /\
  sbinv SAnd x y = SOME (x && y) /\
  sbinv SOr x y = SOME (x || y) /\
  sbinv SXor x y = SOME (x ?? y) /\
  sbinv SShl x y = (if w2n y < 32 then SOME (x << w2n y) else NONE) /\
  sbinv SShrL x y = (if w2n y < 32 then SOME (x >>> w2n y) else NONE) /\
  sbinv SShrA x y = (if w2n y < 32 then SOME (x >> w2n y) else NONE) /\
  sbinv SUDiv x y = (if y = 0w then NONE else SOME (word_div x y)) /\
  sbinv SUMod x y = (if y = 0w then NONE else SOME (word_mod x y)) /\
  sbinv SSDiv x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_quot x y)) /\
  sbinv SSRem x y = (if y = 0w \/ (x = int_min /\ y = -1w) then NONE else SOME (word_rem x y)) /\
  sbinv SFAdd x y = rte fp32_add x y /\
  sbinv SFSub x y = rte fp32_sub x y /\
  sbinv SFMul x y = rte fp32_mul x y
End

Definition scmpv_def:
  scmpv SIEq x y = (x = y) /\
  scmpv SINe x y = (x <> y) /\
  scmpv SULt x y = (x <+ y) /\
  scmpv SSLt x y = ((x : word32) < y) /\
  scmpv SULe x y = (x <=+ y) /\
  scmpv SSLe x y = (x <= y)
End

Definition sarg_def:
  sarg env th (SId i) = th.sids i /\
  sarg env th (SConst w) = SOME (VW w) /\
  sarg env th SGsz = SOME (VW (n2w env.sgs))
End

Definition sword_def:
  sword env th a = case sarg env th a of SOME (VW w) => SOME w | _ => NONE
End

Definition sbuiltin_def:
  sbuiltin env th SLid = n2w (th.stid MOD env.sgs) /\
  sbuiltin env th SGid = n2w (th.stid DIV env.sgs) /\
  sbuiltin env th SNgr = n2w env.sngroups
End

(* The word a pointer names: buffer b is the handles' b-th; binding sbufs is info, read only through its words. *)
Definition sloc_def:
  sloc env th (PBuf b i) = G (EL b env.shandles) i /\
  sloc env th (PSh i) = S (th.stid DIV env.sgs) i
End

Definition sdef_def:
  sdef r v th = th with sids := (r =+ SOME v) th.sids
End

Definition sbad_def:
  sbad th = th with sub := T
End

(* An instruction's step: a value for a pure one, an access for a memory one. Each branch transcribes one opcode group; the
   header's "Clause by clause" gives the [SPIR-V] opcode/section and [Vulkan] appendix anchor for each (SChainBuf/SChainSh are
   [SPIR-V OpAccessChain] #Memory, out-of-bounds undefined with robustBufferAccess not relied on; SBarrier is
   [SPIR-V OpControlBarrier] #Barrier). *)
Definition sinstr_step_def:
  sinstr_step (sm : smodule) env th i c =
    let th' = th with sat := c in
    case i of
      SBin r op a b =>
        (case (sword env th a, sword env th b) of
           (SOME x, SOME y) => (case sbinv op x y of SOME z => ALocal (sdef r (VW z) th') | NONE => ALocal (sbad th))
         | _ => ALocal (sbad th))
    | SCmp r op a b =>
        (case (sword env th a, sword env th b) of
           (SOME x, SOME y) => ALocal (sdef r (VB (scmpv op x y)) th')
         | _ => ALocal (sbad th))
    | SNeg r a => (case sword env th a of SOME x => ALocal (sdef r (VW (- x)) th') | NONE => ALocal (sbad th))
    | SNot r a => (case sword env th a of SOME x => ALocal (sdef r (VW (~ x)) th') | NONE => ALocal (sbad th))
    | SSel r cnd a b =>
        (case (sarg env th cnd, sword env th a, sword env th b) of
           (SOME (VB p), SOME x, SOME y) => ALocal (sdef r (VW (if p then x else y)) th')
         | _ => ALocal (sbad th))
    | SBuiltin r bi => ALocal (sdef r (VW (sbuiltin env th bi)) th')
    | SChainBuf r b a =>
        (case sword env th a of
           SOME x =>
             if b < sm.sbufs then
               (if b < LENGTH env.shandles /\ w2n x < env.slens b then ALocal (sdef r (VP (PBuf b (w2n x))) th')
                else ALocal (sbad th))
             else if b = sm.sbufs then ALocal (sdef r (VP (PInfo (w2n x))) th')
             else ALocal (sbad th)
         | NONE => ALocal (sbad th))
    | SChainSh r a =>
        (case sword env th a of
           SOME x => if w2n x < sm.ssh then ALocal (sdef r (VP (PSh (w2n x))) th') else ALocal (sbad th)
         | NONE => ALocal (sbad th))
    | SLoad r p =>
        (case th.sids p of
           SOME (VP (PInfo i)) => ALocal (sdef r (VW (env.sinfo i)) th')
         | SOME (VP q) => ARead (sloc env th q) (\x. sdef r (VW x) th')
         | _ => ALocal (sbad th))
    | SLoadVar r v => ALocal (sdef r (VW (th.sv v)) th')
    | SStore p a =>
        (case (th.sids p, sword env th a) of
           (SOME (VP (PInfo i)), _) => ALocal (sbad th)
         | (SOME (VP q), SOME x) => AUpdate (sloc env th q) (K x) th'
         | _ => ALocal (sbad th))
    | SStoreVar v a =>
        (case sword env th a of SOME x => ALocal (th' with sv := (v =+ x) th.sv) | NONE => ALocal (sbad th))
    | SAtomic op r p a =>
        (case (th.sids p, sword env th a) of
           (SOME (VP (PInfo i)), _) => ALocal (sbad th)
         | (SOME (VP q), SOME x) => AUpdate (sloc env th q) (aop op x) th'
         | _ => ALocal (sbad th))
    | SBarrier => ABar th'
End

Definition sblock_of_def:
  sblock_of sm l = FIND (\b. b.slabel = l) sm.sblocks
End

Definition senter_def:
  senter sm l th =
    case sblock_of sm l of
      SOME b => th with <| sat := b.sbody ; snext := (b.smerge, b.sterm) |>
    | NONE => sbad th
End

Definition sstep_def:
  sstep sm env th =
    if th.sub then ADone else
    case th.sat of
      i :: c => sinstr_step sm env th i c
    | [] =>
        case SND th.snext of
          SReturn => ADone
        | SBranch l => ALocal (senter sm l th)
        | SBranchCond cnd l1 l2 =>
            (case th.sids cnd of
               SOME (VB p) => ALocal (senter sm (if p then l1 else l2) th)
             | _ => ALocal (sbad th))
End

(* A thread starts at the entry block, its Function variables 0, no ids defined. *)
Definition sinit_def:
  sinit sm t =
    case sm.sblocks of
      b :: _ => <| sat := b.sbody ; snext := (b.smerge, b.sterm) ; sids := K NONE ; sv := K 0w ; stid := t ; sub := F |>
    | [] => <| sat := [] ; snext := (SNoMerge, SReturn) ; sids := K NONE ; sv := K 0w ; stid := t ; sub := F |>
End

(* ---- From the IR ----

   spv_e: an expression's instructions, appended to the current block, and the operand that holds its value; fresh ids from n. A
   signed remainder is a - (a / b) * b, by OpSDiv, OpIMul and OpISub, not OpSRem: NVIDIA's compiler (580) computes OpSRem of
   %uint operands wrongly when one is negative (docs/design/gpu-testing.md).
   spv_s: a statement, given the current block's label and instructions so far: the finished blocks, then the open block. A loop is
   a header (only its OpLoopMerge and a branch), a test block, the body, a continue block that steps the counter. The workgroup
   array, when there is one, is zeroed first by the same loop shape over a counter variable of its own, then a barrier. *)

Definition spv_cmp_def:
  spv_cmp LEq = SOME SIEq /\ spv_cmp LNe = SOME SINe /\ spv_cmp LLtU = SOME SULt /\ spv_cmp LLtS = SOME SSLt /\
  spv_cmp LLeU = SOME SULe /\ spv_cmp LLeS = SOME SSLe /\ spv_cmp _ = NONE
End

Definition spv_bin_def:
  spv_bin LAdd = SIAdd /\ spv_bin LSub = SISub /\ spv_bin LMul = SIMul /\ spv_bin LAnd = SAnd /\ spv_bin LOr = SOr /\
  spv_bin LXor = SXor /\ spv_bin LShl = SShl /\ spv_bin LShrU = SShrL /\ spv_bin LShrS = SShrA /\ spv_bin LDivU = SUDiv /\
  spv_bin LDivS = SSDiv /\ spv_bin LRemU = SUMod /\ spv_bin LRemS = SSRem /\ spv_bin LFAdd = SFAdd /\ spv_bin LFSub = SFSub /\
  spv_bin LFMul = SFMul /\ spv_bin _ = SIAdd
End

Definition spv_e_def:
  spv_e nh n (LConst w) = ([], SConst w, n) /\
  spv_e nh n (LVar r) = ([SLoadVar n r], SId n, n + 1) /\
  spv_e nh n LLocalId = ([SBuiltin n SLid], SId n, n + 1) /\
  spv_e nh n LGroupId = ([SBuiltin n SGid], SId n, n + 1) /\
  spv_e nh n LGroupSize = ([], SGsz, n) /\
  spv_e nh n LNumGroups = ([SBuiltin n SNgr], SId n, n + 1) /\
  spv_e nh n (LBound k) = ([SChainBuf n nh (SConst (n2w (nh + k))); SLoad (n + 1) n], SId (n + 1), n + 2) /\
  spv_e nh n (LLen b) = ([SChainBuf n nh (SConst (n2w b)); SLoad (n + 1) n], SId (n + 1), n + 2) /\
  spv_e nh n (LUn op e) =
    (let (is, a, n1) = spv_e nh n e in (is ++ [if op = LNeg then SNeg n1 a else SNot n1 a], SId n1, n1 + 1)) /\
  spv_e nh n (LBin op e1 e2) =
    (let (is1, a, n1) = spv_e nh n e1 in
     let (is2, b, n2) = spv_e nh n1 e2 in
     case spv_cmp op of
       SOME c => (is1 ++ is2 ++ [SCmp n2 c a b; SSel (n2 + 1) (SId n2) (SConst 1w) (SConst 0w)], SId (n2 + 1), n2 + 2)
     | NONE =>
         if op = LRemS then
           (is1 ++ is2 ++ [SBin n2 SSDiv a b; SBin (n2 + 1) SIMul (SId n2) b; SBin (n2 + 2) SISub a (SId (n2 + 1))], SId (n2 + 2),
            n2 + 3)
         else (is1 ++ is2 ++ [SBin n2 (spv_bin op) a b], SId n2, n2 + 1)) /\
  spv_e nh n (LSel c e1 e2) =
    (let (is0, x, n0) = spv_e nh n c in
     let (is1, a, n1) = spv_e nh n0 e1 in
     let (is2, b, n2) = spv_e nh n1 e2 in
     (is0 ++ is1 ++ is2 ++ [SCmp n2 SINe x (SConst 0w); SSel (n2 + 1) (SId n2) a b], SId (n2 + 1), n2 + 2))
End

(* The open block: its label and instructions so far. *)
Definition spv_s_def:
  spv_s nh n (l, is) LSkip = ([], (l, is), n) /\
  spv_s nh n (l, is) (LSet r e) = (let (ie, a, n1) = spv_e nh n e in ([], (l, is ++ ie ++ [SStoreVar r a]), n1)) /\
  spv_s nh n (l, is) (LLoad r sp e) =
    (let (ie, a, n1) = spv_e nh n e in
     let ch = (case sp of LBuf b => SChainBuf n1 b a | LShared => SChainSh n1 a) in
     ([], (l, is ++ ie ++ [ch; SLoad (n1 + 1) n1; SStoreVar r (SId (n1 + 1))]), n1 + 2)) /\
  spv_s nh n (l, is) (LStore sp e1 e2) =
    (let (i1, a, n1) = spv_e nh n e1 in
     let ch = (case sp of LBuf b => SChainBuf n1 b a | LShared => SChainSh n1 a) in
     let (i2, x, n2) = spv_e nh (n1 + 1) e2 in
     ([], (l, is ++ i1 ++ [ch] ++ i2 ++ [SStore n1 x]), n2)) /\
  spv_s nh n (l, is) (LAtomic op sp e1 e2) =
    (let (i1, a, n1) = spv_e nh n e1 in
     let ch = (case sp of LBuf b => SChainBuf n1 b a | LShared => SChainSh n1 a) in
     let (i2, x, n2) = spv_e nh (n1 + 1) e2 in
     ([], (l, is ++ i1 ++ [ch] ++ i2 ++ [SAtomic op n2 n1 x]), n2 + 1)) /\
  spv_s nh n (l, is) LBarrier = ([], (l, is ++ [SBarrier]), n) /\
  spv_s nh n (l, is) (LSeq s1 s2) =
    (let (bs1, o1, n1) = spv_s nh n (l, is) s1 in
     let (bs2, o2, n2) = spv_s nh n1 o1 s2 in
     (bs1 ++ bs2, o2, n2)) /\
  spv_s nh n (l, is) (LIf e s1 s2) =
    (let (ie, a, n1) = spv_e nh n e in
     let (lt, lf, lm, c) = (n1, n1 + 1, n1 + 2, n1 + 3) in
     let (bt, (lt', it), n2) = spv_s nh (n1 + 4) (lt, []) s1 in
     let (bf, (lf', if'), n3) = spv_s nh n2 (lf, []) s2 in
     ([<| slabel := l ; sbody := is ++ ie ++ [SCmp c SINe a (SConst 0w)] ; smerge := SSelMerge lm ;
          sterm := SBranchCond c lt lf |>] ++
      bt ++ [<| slabel := lt' ; sbody := it ; smerge := SNoMerge ; sterm := SBranch lm |>] ++
      bf ++ [<| slabel := lf' ; sbody := if' ; smerge := SNoMerge ; sterm := SBranch lm |>],
      (lm, []), n3)) /\
  spv_s nh n (l, is) (LFor cv e s) =
    (let (ie, a, n1) = spv_e nh n e in
     let (lh, lc, lb, lk, lm, t, x, y, z) = (n1, n1 + 1, n1 + 2, n1 + 3, n1 + 4, n1 + 5, n1 + 6, n1 + 7, n1 + 8) in
     let (bb, (lb', ib), n2) = spv_s nh (n1 + 9) (lb, []) s in
     ([<| slabel := l ; sbody := is ++ ie ++ [SStoreVar cv (SConst 0w)] ; smerge := SNoMerge ; sterm := SBranch lh |>;
       <| slabel := lh ; sbody := [] ; smerge := SLoopMerge lm lk ; sterm := SBranch lc |>;
       <| slabel := lc ; sbody := [SLoadVar x cv; SCmp t SULt (SId x) a] ; smerge := SNoMerge ; sterm := SBranchCond t lb lm |>] ++
      bb ++ [<| slabel := lb' ; sbody := ib ; smerge := SNoMerge ; sterm := SBranch lk |>;
             <| slabel := lk ; sbody := [SLoadVar y cv; SBin z SIAdd (SId y) (SConst 1w); SStoreVar cv (SId z)] ;
                smerge := SNoMerge ; sterm := SBranch lh |>],
      (lm, []), n2))
End

(* The largest variable an IR statement names; the prologue's counter is the next one. *)
Definition evmax_def:
  evmax (LVar r) = r /\
  evmax (LUn op e) = evmax e /\
  evmax (LBin op e1 e2) = MAX (evmax e1) (evmax e2) /\
  evmax (LSel c e1 e2) = MAX (evmax c) (MAX (evmax e1) (evmax e2)) /\
  evmax _ = 0
End

Definition svmax_def:
  svmax (LSet r e) = MAX r (evmax e) /\
  svmax (LLoad r sp e) = MAX r (evmax e) /\
  svmax (LStore sp e1 e2) = MAX (evmax e1) (evmax e2) /\
  svmax (LAtomic op sp e1 e2) = MAX (evmax e1) (evmax e2) /\
  svmax (LSeq s1 s2) = MAX (svmax s1) (svmax s2) /\
  svmax (LIf e s1 s2) = MAX (evmax e) (MAX (svmax s1) (svmax s2)) /\
  svmax (LFor cv e s) = MAX cv (MAX (evmax e) (svmax s)) /\
  svmax _ = 0
End

(* The prologue: counter variable pv from the local id, stepping by the workgroup size, storing 0 below ws; then a barrier and pv
   back to 0, which open the block the body starts in, so the body starts with every variable 0. Labels and ids 0 .. 11 are the
   prologue's; the body's are from 12. The loop is there when ws is 0 too: it then stores nothing, and the barrier stays. *)
Definition spv_pro_def:
  spv_pro pv ws =
    [<| slabel := 0 ; sbody := [SBuiltin 1 SLid; SStoreVar pv (SId 1)] ; smerge := SNoMerge ; sterm := SBranch 2 |>;
     <| slabel := 2 ; sbody := [] ; smerge := SLoopMerge 6 5 ; sterm := SBranch 3 |>;
     <| slabel := 3 ; sbody := [SLoadVar 7 pv; SCmp 8 SULt (SId 7) (SConst (n2w ws))] ; smerge := SNoMerge ;
        sterm := SBranchCond 8 4 6 |>;
     <| slabel := 4 ; sbody := [SChainSh 9 (SId 7); SStore 9 (SConst 0w)] ; smerge := SNoMerge ; sterm := SBranch 5 |>;
     <| slabel := 5 ; sbody := [SLoadVar 10 pv; SBin 11 SIAdd (SId 10) SGsz; SStoreVar pv (SId 11)] ; smerge := SNoMerge ;
        sterm := SBranch 2 |>]
End

(* What the module builder checks: every buffer an access names is bound, and every word of the info buffer an expression reads has
   a 32-bit index. A kernel that fails it is refused. *)
Definition eok_def:
  (eok nh (LLen b) <=> b < nh /\ b < 4294967296) /\
  (eok nh (LBound k) <=> nh + k < 4294967296) /\
  (eok nh (LUn op e) <=> eok nh e) /\
  (eok nh (LBin op e1 e2) <=> eok nh e1 /\ eok nh e2) /\
  (eok nh (LSel c e1 e2) <=> eok nh c /\ eok nh e1 /\ eok nh e2) /\
  (eok nh _ <=> T)
End

Definition pok_def:
  pok nh (LBuf b) = (b < nh) /\ pok nh LShared = T
End

Definition sok_def:
  (sok nh (LSet r e) <=> eok nh e) /\
  (sok nh (LLoad r sp e) <=> pok nh sp /\ eok nh e) /\
  (sok nh (LStore sp e1 e2) <=> pok nh sp /\ eok nh e1 /\ eok nh e2) /\
  (sok nh (LAtomic op sp e1 e2) <=> pok nh sp /\ eok nh e1 /\ eok nh e2) /\
  (sok nh (LSeq s1 s2) <=> sok nh s1 /\ sok nh s2) /\
  (sok nh (LIf e s1 s2) <=> eok nh e /\ sok nh s1 /\ sok nh s2) /\
  (sok nh (LFor cv e s) <=> eok nh e /\ sok nh s) /\
  (sok nh _ <=> T)
End

Definition spv_k_def:
  spv_k (lk : lkernel) nh =
    if ~sok nh lk.lbody then NONE else
    let pv = svmax lk.lbody + 1 in
    let (bs, (lo, io), n) = spv_s nh 12 (6, [SBarrier; SStoreVar pv (SConst 0w)]) lk.lbody in
    SOME <| sbufs := nh ; ssh := lk.lshared ; svars := GENLIST I (pv + 1) ;
            sblocks := spv_pro pv lk.lshared ++ bs ++
                       [<| slabel := lo ; sbody := io ; smerge := SNoMerge ; sterm := SReturn |>] |>
End
