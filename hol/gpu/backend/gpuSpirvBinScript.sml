(* The SPIR-V module as words (docs/design/graphics.md, "Backends").

   spv_enc writes gpuSpirv's module as a SPIR-V 1.3 binary, a list of 32-bit words; spv_dec reads one back. spv_dec is what the
   binary is taken to mean: it accepts only the preamble below, word for word, and reads the function's instructions by the
   specification's opcodes and operand orders. spv_enc_dec: what spv_enc writes, spv_dec reads as the module it was given, so the
   proof about the module is about the words.

   Ids. SPIR-V has one space of ids for types, constants, variables, labels and results, all below the header's bound:
     1 .. 11   void bool uint v3uint, the runtime array, its block, pointers to the block, a buffer word, an input, a Function
               variable, and main's type
     12 .. 21  LocalInvocationId, WorkgroupId, NumWorkgroups, the workgroup size, its vector, the workgroup array's type, pointers to
               the array and to a word of it, the array, main
     22 ..     the constants, then the buffers with info last, then the Function variables, then %float, then four for each id or
               label i of the model: i's own, the vector a built-in is loaded through, and for a float operation the operands and
               the result as %float.

   A float operation (SFAdd, SFSub, SFMul) is written as OpBitcast of each operand to %float, the instruction, and OpBitcast of its
   result back to %uint, and read back only in that shape. A module with any declares the capability RoundingModeRTE, the
   extension SPV_KHR_float_controls and the execution mode RoundingModeRTE for 32 bits, and decorates each instruction's result
   NoContraction; the decoder checks that the decorated results are exactly the float operations'.

   A Workgroup array of length 0 is not valid SPIR-V, so it is written as length 1, and read back as that (same_runs: a module that
   never goes out of the smaller array runs the same with the larger). *)
Theory gpuSpirvBin
Ancestors
  gpuMachine gpuSched gpuBackend gpuLir gpuLower gpuSpirv gpuSpirvProof words list rich_list alist indexedLists arithmetic combin option
Libs
  wordsLib

(* ---- Instructions as opcode and operands, and those as words ---- *)

Definition ewords_def:
  ewords [] = [] /\
  ewords ((op : num, xs : num list) :: is) = (n2w (65536 * (LENGTH xs + 1) + op) : word32) :: MAP n2w xs ++ ewords is
End

Definition dwords_def:
  dwords [] = SOME [] /\
  dwords ((w : word32) :: ws) =
    let k = w2n w DIV 65536 in
      if k = 0 \/ LENGTH ws < k - 1 then NONE else
      case dwords (DROP (k - 1) ws) of
        SOME is => SOME ((w2n w MOD 65536, MAP w2n (TAKE (k - 1) ws)) :: is)
      | NONE => NONE
Termination
  WF_REL_TAC `measure LENGTH` >> rw[]
End

Definition wfi_def:
  wfi (op : num, xs : num list) <=> op < 65536 /\ LENGTH xs < 65535 /\ EVERY (\x. x < 4294967296) xs
End

Theorem ewords_dwords:
  !is. EVERY wfi is ==> dwords (ewords is) = SOME is
Proof
  Induct >- simp[ewords_def, dwords_def] >> Cases >> rename1 `(op, xs)` >> rw[wfi_def] >> fs[] >>
  `op DIV 65536 = 0` by simp[LESS_DIV_EQ_ZERO] >>
  `65536 * (LENGTH xs + 1) + op < 4294967296` by simp[] >>
  `(65536 * (LENGTH xs + 1) + op) DIV 65536 = LENGTH xs + 1` by (irule DIV_UNIQUE >> qexists_tac `op` >> simp[]) >>
  `(65536 * (LENGTH xs + 1) + op) MOD 65536 = op` by (irule MOD_UNIQUE >> qexists_tac `LENGTH xs + 1` >> simp[]) >>
  `MAP w2n (MAP n2w xs : word32 list) = xs`
    by (qpat_x_assum `EVERY _ xs` mp_tac >> rpt (pop_assum kall_tac) >> Induct_on `xs` >> rw[]) >>
  `TAKE (LENGTH xs) (MAP n2w xs ++ ewords is) = MAP n2w xs /\ DROP (LENGTH xs) (MAP n2w xs ++ ewords is) = ewords is`
    by metis_tac[TAKE_LENGTH_APPEND, DROP_LENGTH_APPEND, LENGTH_MAP] >>
  qabbrev_tac `N = 65536 * (LENGTH xs + 1) + op` >>
  simp[ewords_def, Once dwords_def]
QED

(* ---- Ids ---- *)

(* The constants, how many buffers before info, how many Function variables. *)
Datatype: layout = <| cs : word32 list ; nb : num ; nv : num ; nc : num list |>
End

Definition bbase_def: bbase L = 22 + LENGTH L.cs
End
Definition vbase_def: vbase L = bbase L + L.nb + 1
End
Definition fty_def: fty L = vbase L + L.nv
End
Definition fbase_def: fbase L = vbase L + L.nv + 1
End
Definition eid_def: eid L i = fbase L + 4 * i
End
Definition tid_def: tid L i = fbase L + 4 * i + 1
End
Definition ecst_def: ecst L w = 22 + findi w L.cs
End

Definition earg_def:
  earg L (SId i) = eid L i /\ earg L (SConst w) = ecst L w /\ earg L SGsz = 15
End

Definition did_def:
  did L x = if fbase L <= x /\ (x - fbase L) MOD 4 = 0 then SOME ((x - fbase L) DIV 4) else NONE
End
Definition dvar_def:
  dvar L x = if vbase L <= x /\ x < vbase L + L.nv then SOME (x - vbase L) else NONE
End
Definition dbuf_def:
  dbuf L x = if bbase L <= x /\ x < vbase L then SOME (x - bbase L) else NONE
End
Definition darg_def:
  darg L x = if x = 15 then SOME SGsz else
             if 22 <= x /\ x < bbase L then SOME (SConst (EL (x - 22) L.cs)) else OPTION_MAP SId (did L x)
End

Definition aok_def:
  (aok L (SConst w) <=> MEM w L.cs) /\ (aok L _ <=> T)
End

Theorem did_eid[simp]:
  did L (eid L i) = SOME i
Proof
  rw[did_def, eid_def] >> simp[Once MULT_COMM, MULT_DIV, MOD_EQ_0]
QED

Theorem dvar_eid[simp]:
  dvar L (eid L i) = NONE
Proof
  rw[dvar_def, eid_def, fbase_def]
QED

Theorem dvar_var:
  v < L.nv ==> dvar L (vbase L + v) = SOME v /\ dvar L (v + vbase L) = SOME v
Proof
  rw[dvar_def, fbase_def]
QED

Theorem dbuf_buf:
  b <= L.nb ==> dbuf L (bbase L + b) = SOME b /\ dbuf L (b + bbase L) = SOME b
Proof
  rw[dbuf_def, vbase_def]
QED

Theorem findi_el:
  !l x. MEM x l ==> findi x l < LENGTH l /\ EL (findi x l) l = x
Proof
  Induct >> rw[findi_def] >> fs[GSYM ADD1]
QED

Theorem darg_earg:
  aok L a ==> darg L (earg L a) = SOME a
Proof
  Cases_on `a` >> rw[aok_def, earg_def]
  >- (rw[darg_def] >> fs[eid_def, fbase_def, vbase_def, bbase_def])
  >- (imp_res_tac findi_el >> rw[darg_def, ecst_def, bbase_def])
  >> simp[darg_def]
QED

(* ---- Opcodes ---- *)

Definition ebin_def:
  ebin SIAdd = 128 /\ ebin SISub = 130 /\ ebin SIMul = 132 /\ ebin SUDiv = 134 /\ ebin SSDiv = 135 /\ ebin SUMod = 137 /\
  ebin SSRem = 138 /\ ebin SShrL = 194 /\ ebin SShrA = 195 /\ ebin SShl = 196 /\ ebin SOr = 197 /\ ebin SXor = 198 /\
  ebin SAnd = 199 /\ ebin SFAdd = 129 /\ ebin SFSub = 131 /\ ebin SFMul = 133n
End

Definition isf_def:
  isf SFAdd = T /\ isf SFSub = T /\ isf SFMul = T /\ isf _ = F
End

Definition dfop_def:
  dfop (n : num) = ALOOKUP [(129,SFAdd); (131,SFSub); (133,SFMul)] n
End

Definition dbin_def:
  dbin (n : num) =
    ALOOKUP [(128,SIAdd); (130,SISub); (132,SIMul); (134,SUDiv); (135,SSDiv); (137,SUMod); (138,SSRem); (194,SShrL); (195,SShrA);
             (196,SShl); (197,SOr); (198,SXor); (199,SAnd)] n
End

Definition ecmp_def:
  ecmp SIEq = 170 /\ ecmp SINe = 171 /\ ecmp SULt = 176 /\ ecmp SSLt = 177 /\ ecmp SULe = 178 /\ ecmp SSLe = 179n
End

Definition dcmp_def:
  dcmp (n : num) = ALOOKUP [(170,SIEq); (171,SINe); (176,SULt); (177,SSLt); (178,SULe); (179,SSLe)] n
End

Definition eaop_def:
  eaop AAdd = 234 /\ eaop ASMin = 236 /\ eaop AUMin = 237 /\ eaop ASMax = 238 /\ eaop AUMax = 239 /\ eaop AAnd = 240 /\
  eaop AOr = 241 /\ eaop AXor = 242n
End

Definition daop_def:
  daop (n : num) =
    ALOOKUP [(234,AAdd); (236,ASMin); (237,AUMin); (238,ASMax); (239,AUMax); (240,AAnd); (241,AOr); (242,AXor)] n
End

Definition ebi_def:
  ebi SLid = 12 /\ ebi SGid = 13 /\ ebi SNgr = 14n
End

Definition dbi_def:
  dbi (n : num) = ALOOKUP [(12,SLid); (13,SGid); (14,SNgr)] n
End

Theorem dbin_ebin:
  (~isf op ==> dbin (ebin op) = SOME op) /\ ebin op <> 65 /\ ebin op <> 59 /\ ebin op <> 124 /\ (isf op ==> dfop (ebin op) = SOME op)
Proof
  Cases_on `op` >> EVAL_TAC
QED

Theorem dcmp_ecmp:
  dcmp (ecmp op) = SOME op /\ ecmp op <> 65
Proof
  Cases_on `op` >> EVAL_TAC
QED

Theorem daop_eaop:
  daop (eaop op) = SOME op
Proof
  Cases_on `op` >> EVAL_TAC
QED

Theorem dbi_ebi:
  dbi (ebi b) = SOME b
Proof
  Cases_on `b` >> EVAL_TAC
QED

(* ---- A function's instructions ----

   The atomics' scope is Device, which holds for a workgroup word too. The barrier's scopes are Workgroup (2) and its semantics
   AcquireRelease | WorkgroupMemory (264). *)

Definition einstr_def:
  einstr L (SBin r op a b) =
    (if isf op then
       [(124, [fty L; tid L r; earg L a]); (124, [fty L; eid L r + 2; earg L b]);
        (ebin op, [fty L; eid L r + 3; tid L r; eid L r + 2]); (124, [3; eid L r; eid L r + 3])]
     else [(ebin op, [3; eid L r; earg L a; earg L b])]) /\
  einstr L (SCmp r op a b) = [(ecmp op, [2; eid L r; earg L a; earg L b])] /\
  einstr L (SNeg r a) = [(126, [3; eid L r; earg L a])] /\
  einstr L (SNot r a) = [(200, [3; eid L r; earg L a])] /\
  einstr L (SSel r c a b) = [(169, [3; eid L r; earg L c; earg L a; earg L b])] /\
  einstr L (SBuiltin r b) = [(61, [4; tid L r; ebi b]); (81, [3; eid L r; tid L r; 0])] /\
  einstr L (SChainBuf r b a) = [(65, [8; eid L r; bbase L + b; ecst L 0w; earg L a])] /\
  einstr L (SChainSh r a) = [(65, [19; eid L r; 20; earg L a])] /\
  einstr L (SLoad r p) = [(61, [3; eid L r; eid L p])] /\
  einstr L (SLoadVar r v) = [(61, [3; eid L r; vbase L + v])] /\
  einstr L (SStore p a) = [(62, [eid L p; earg L a])] /\
  einstr L (SStoreVar v a) = [(62, [vbase L + v; earg L a])] /\
  einstr L (SAtomic op r p a) = [(eaop op, [3; eid L r; eid L p; ecst L 1w; ecst L 0w; earg L a])] /\
  einstr L SBarrier = [(224n, [ecst L 2w; ecst L 2w; ecst L 264w])]
End

Definition iok_def:
  (iok L (SBin r op a b) <=> aok L a /\ aok L b) /\
  (iok L (SCmp r op a b) <=> aok L a /\ aok L b) /\
  (iok L (SNeg r a) <=> aok L a) /\
  (iok L (SNot r a) <=> aok L a) /\
  (iok L (SSel r c a b) <=> aok L c /\ aok L a /\ aok L b) /\
  (iok L (SBuiltin r b) <=> T) /\
  (iok L (SChainBuf r b a) <=> b <= L.nb /\ aok L a) /\
  (iok L (SChainSh r a) <=> aok L a) /\
  (iok L (SLoad r p) <=> T) /\
  (iok L (SLoadVar r v) <=> v < L.nv) /\
  (iok L (SStore p a) <=> aok L a) /\
  (iok L (SStoreVar v a) <=> v < L.nv /\ aok L a) /\
  (iok L (SAtomic op r p a) <=> aok L a) /\
  (iok L SBarrier <=> T)
End

(* A built-in: the load of its vector, then the extract of the first word. *)
Definition dbuiltin_def:
  dbuiltin L t v rest =
    case rest of
      (op, [u; r; t'; z]) :: rest' =>
        if op = 81n /\ u = 3n /\ t' = t /\ z = 0n then
          (case did L r of
             SOME i => if t = tid L i then OPTION_MAP (\b. (SBuiltin i b, rest')) (dbi v) else NONE
           | NONE => NONE)
        else NONE
    | _ => NONE
End

(* A float operation: the second bitcast, the instruction and the bitcast back, after the first bitcast of a to t. *)
Definition dfloat_def:
  dfloat L t a rest =
    case rest of
      (o2, [f2t; f2; b]) :: (o3, [f3t; f3; t'; f2']) :: (o4, [u; r; f3']) :: rest' =>
        if o2 = 124n /\ o4 = 124n /\ f2t = fty L /\ f3t = fty L /\ u = 3n /\ t' = t /\ f2' = f2 /\ f3' = f3 then
          (case (did L r, dfop o3, darg L a, darg L b) of
             (SOME i, SOME o', SOME x, SOME y) =>
               if t = tid L i /\ f2 = eid L i + 2 /\ f3 = eid L i + 3 then SOME (SBin i o' x y, rest') else NONE
           | _ => NONE)
        else NONE
    | _ => NONE
End

(* An instruction of two, three, ... operands; the first is the result's type, but for a store and a barrier. *)
Definition dins1_def:
  dins1 L (op : num) xs =
    case xs of
      [p; x] =>
        if op = 62 then
          (case dvar L p of SOME v => OPTION_MAP (SStoreVar v) (darg L x) | NONE => OPTION_MAP2 SStore (did L p) (darg L x))
        else NONE
    | [a; b; c] =>
        if op = 224 then (if a = ecst L 2w /\ b = ecst L 2w /\ c = ecst L 264w then SOME SBarrier else NONE)
        else if a <> 3 then NONE
        else if op = 61 then
          (case dvar L c of SOME v => OPTION_MAP (\r. SLoadVar r v) (did L b) | NONE => OPTION_MAP2 SLoad (did L b) (did L c))
        else if op = 126 then OPTION_MAP2 SNeg (did L b) (darg L c)
        else if op = 200 then OPTION_MAP2 SNot (did L b) (darg L c)
        else NONE
    | [ty; r; a; b] =>
        if op = 65 then (if ty = 19 /\ a = 20 then OPTION_MAP2 SChainSh (did L r) (darg L b) else NONE)
        else if ty = 3 then
          (case (dbin op, did L r, darg L a, darg L b) of (SOME o', SOME i, SOME x, SOME y) => SOME (SBin i o' x y) | _ => NONE)
        else if ty = 2 then
          (case (dcmp op, did L r, darg L a, darg L b) of (SOME o', SOME i, SOME x, SOME y) => SOME (SCmp i o' x y) | _ => NONE)
        else NONE
    | [ty; r; a; b; c] =>
        if op = 65 /\ ty = 8 /\ b = ecst L 0w then
          (case (did L r, dbuf L a, darg L c) of (SOME i, SOME n, SOME x) => SOME (SChainBuf i n x) | _ => NONE)
        else if op = 169 /\ ty = 3 then
          (case (did L r, darg L a, darg L b, darg L c) of (SOME i, SOME x, SOME y, SOME z) => SOME (SSel i x y z) | _ => NONE)
        else NONE
    | [ty; r; p; sc; sem; x] =>
        if ty = 3 /\ sc = ecst L 1w /\ sem = ecst L 0w then
          (case (daop op, did L r, did L p, darg L x) of (SOME o', SOME i, SOME j, SOME y) => SOME (SAtomic o' i j y) | _ => NONE)
        else NONE
    | _ => NONE
End

Definition dinstr_def:
  dinstr L [] = NONE /\
  dinstr L ((op, xs) :: rest) =
    (if op = 61n /\ LENGTH xs = 3 /\ HD xs = 4 then dbuiltin L (EL 1 xs) (EL 2 xs) rest
     else if op = 124 /\ LENGTH xs = 3 /\ HD xs = fty L then dfloat L (EL 1 xs) (EL 2 xs) rest
     else OPTION_MAP (\i. (i, rest)) (dins1 L op xs))
End

Theorem dinstr_einstr:
  iok L i ==> dinstr L (einstr L i ++ rest) = SOME (i, rest)
Proof
  Cases_on `i` >> rw[iok_def, einstr_def, dinstr_def, dins1_def, dbuiltin_def, dfloat_def, dbin_ebin, dcmp_ecmp, daop_eaop,
                     dbi_ebi, darg_earg, dvar_var, dbuf_buf] >> fs[fty_def, fbase_def, tid_def, eid_def]
QED

Theorem einstr_nonempty:
  einstr L i <> [] /\ 0 < LENGTH (einstr L i) /\ (FST (HD (einstr L i ++ rest)) <> 59)
Proof
  Cases_on `i` >> rw[einstr_def, dbin_ebin] >> rename1 `_ op <> 59` >> Cases_on `op` >> EVAL_TAC
QED

Theorem einstr_cons:
  ?x y. einstr L i = x :: y /\ FST x <> 59
Proof
  `einstr L i <> [] /\ FST (HD (einstr L i ++ [])) <> 59` by rewrite_tac[einstr_nonempty] >>
  Cases_on `einstr L i` >> fs[]
QED

Definition dinstrs_def:
  dinstrs L is =
    case dinstr L is of
      NONE => ([], is)
    | SOME (i, rest) => if LENGTH rest < LENGTH is then (let (c, r) = dinstrs L rest in (i :: c, r)) else ([], is)
Termination
  WF_REL_TAC `measure (LENGTH o SND)` >> rw[]
End

Theorem dinstrs_einstr:
  !c rest. EVERY (iok L) c /\ dinstr L rest = NONE ==> dinstrs L (FLAT (MAP (einstr L) c) ++ rest) = (c, rest)
Proof
  Induct >> rw[] >- simp[Once dinstrs_def] >>
  rewrite_tac[GSYM APPEND_ASSOC] >> simp[Once dinstrs_def, dinstr_einstr, einstr_nonempty]
QED

(* ---- Blocks ---- *)

Definition emerge_def:
  emerge L SNoMerge = [] /\
  emerge L (SSelMerge m) = [(247n, [eid L m; 0])] /\
  emerge L (SLoopMerge m c) = [(246, [eid L m; eid L c; 0])]
End

Definition eterm_def:
  eterm L (SBranch l) = (249n, [eid L l]) /\
  eterm L (SBranchCond c l1 l2) = (250, [eid L c; eid L l1; eid L l2]) /\
  eterm L SReturn = (253, [])
End

Definition eblock_def:
  eblock L vs b =
    (248n, [eid L b.slabel]) :: vs ++ FLAT (MAP (einstr L) b.sbody) ++ emerge L b.smerge ++ [eterm L b.sterm]
End

Definition dmerge_def:
  dmerge L is =
    case is of
      (op, [a; b]) :: r => if op = 247n /\ b = 0n then OPTION_MAP (\m. (SSelMerge m, r)) (did L a) else NONE
    | (op, [a; b; c]) :: r =>
        if op = 246 /\ c = 0 then
          (case (did L a, did L b) of (SOME m, SOME k) => SOME (SLoopMerge m k, r) | _ => NONE)
        else SOME (SNoMerge, is)
    | _ => SOME (SNoMerge, is)
End

Definition dterm_def:
  dterm L is =
    case is of
      (op, []) :: r => if op = 253n then SOME (SReturn, r) else NONE
    | (op, [l]) :: r => if op = 249 then OPTION_MAP (\i. (SBranch i, r)) (did L l) else NONE
    | (op, [c; a; b]) :: r =>
        if op = 250 then
          (case (did L c, did L a, did L b) of (SOME i, SOME j, SOME k) => SOME (SBranchCond i j k, r) | _ => NONE)
        else NONE
    | _ => NONE
End

(* A block; vs is what must follow its label: the variables in the first, nothing in the others. *)
Definition dblock_def:
  dblock L vs is =
    case is of
      (op, [l]) :: r =>
        if op = 248n /\ vs <<= r then
          (case did L l of
             NONE => NONE
           | SOME i =>
             let (c, r1) = dinstrs L (DROP (LENGTH vs) r) in
               case dmerge L r1 of
                 NONE => NONE
               | SOME (m, r2) =>
                   (case dterm L r2 of
                      NONE => NONE
                    | SOME (tm, r3) => SOME (<| slabel := i ; sbody := c ; smerge := m ; sterm := tm |>, r3)))
        else NONE
    | _ => NONE
End

Theorem tail_not_instr:
  dinstr L (emerge L m ++ eterm L tm :: rest) = NONE
Proof
  Cases_on `m` >> Cases_on `tm` >> rw[emerge_def, eterm_def, dinstr_def, dins1_def]
QED

Theorem dmerge_emerge:
  dmerge L (emerge L m ++ eterm L tm :: rest) = SOME (m, eterm L tm :: rest)
Proof
  Cases_on `m` >> Cases_on `tm` >> rw[emerge_def, eterm_def, dmerge_def]
QED

Theorem dterm_eterm:
  dterm L (eterm L tm :: rest) = SOME (tm, rest)
Proof
  Cases_on `tm` >> rw[eterm_def, dterm_def]
QED

Theorem dinstrs_tail:
  EVERY (iok L) c ==>
  dinstrs L (FLAT (MAP (einstr L) c) ++ emerge L m ++ eterm L tm :: rest) = (c, emerge L m ++ eterm L tm :: rest)
Proof
  strip_tac >> rewrite_tac[GSYM APPEND_ASSOC] >> irule dinstrs_einstr >> asm_rewrite_tac[tail_not_instr]
QED

Theorem dblock_eblock:
  EVERY (iok L) b.sbody ==> dblock L vs (eblock L vs b ++ rest) = SOME (b, rest)
Proof
  strip_tac >>
  `eblock L vs b ++ rest =
   (248n, [eid L b.slabel]) :: (vs ++ (FLAT (MAP (einstr L) b.sbody) ++ emerge L b.smerge ++ eterm L b.sterm :: rest))`
    by simp[eblock_def] >>
  pop_assum SUBST1_TAC >>
  simp[dblock_def, rich_listTheory.DROP_LENGTH_APPEND, GSYM APPEND_ASSOC, Excl "APPEND_ASSOC"] >>
  rewrite_tac[APPEND_ASSOC] >> simp[dinstrs_tail, dmerge_emerge, dterm_eterm, sblock_component_equality]
QED

Theorem dblock_eblock2:
  EVERY (iok L) b.sbody ==> dblock L vs (eblock L vs b ++ r1 ++ r2) = SOME (b, r1 ++ r2)
Proof
  rewrite_tac[GSYM APPEND_ASSOC, dblock_eblock]
QED

Definition dblocks_def:
  dblocks L is =
    if is = [(56n, [])] then SOME [] else
    case dblock L [] is of
      NONE => NONE
    | SOME (b, r) => if LENGTH r < LENGTH is then OPTION_MAP (CONS b) (dblocks L r) else NONE
Termination
  WF_REL_TAC `measure (LENGTH o SND)` >> rw[]
End

Theorem dblocks_eblocks:
  !bs. EVERY (\b. EVERY (iok L) b.sbody) bs ==> dblocks L (FLAT (MAP (eblock L []) bs) ++ [(56, [])]) = SOME bs
Proof
  Induct >> rw[] >- simp[Once dblocks_def] >>
  simp[Once dblocks_def, dblock_eblock2] >> simp[eblock_def]
QED

(* ---- The module ---- *)

Definition evars_def:
  evars L = GENLIST (\v. (59n, [10; vbase L + v; 7; ecst L 0w])) L.nv
End

(* Everything before main: capability Shader, Logical addressing and GLSL450, the entry point and its three inputs, the decorations
   (a storage buffer is a Block of one runtime array with stride 4, at set 0 and its own binding), the types, the constants and the
   module's variables. ws is the workgroup array's length, at least 1. *)
(* "SPV_KHR_float_controls" as a SPIR-V string. *)
Definition fext_def:
  fext = [1599492179n; 1599227979; 1634692198; 1868783476; 1869771886; 29548]
End

Definition pre_def:
  pre L ws =
    [(17n, [1n])] ++ (if L.nc = [] then [] else [(17, [4467]); (10, fext)]) ++
    [(14, [0; 1]); (15, [5; 21; 0x6E69616D; 0; 12; 13; 14]); (16, [21; 17; 1; 1; 1])] ++
    (if L.nc = [] then [] else [(16, [21; 4462; 32])]) ++
    MAP (\i. (71, [eid L i + 3; 42])) L.nc ++
    [(71, [5; 6; 4]); (71, [6; 2]); (72, [6; 0; 35; 0]);
     (71, [12; 11; 27]); (71, [13; 11; 26]); (71, [14; 11; 24]); (71, [15; 1; 0]); (71, [16; 11; 25])] ++
    GENLIST (\b. (71, [bbase L + b; 34; 0])) (L.nb + 1) ++
    GENLIST (\b. (71, [bbase L + b; 33; b])) (L.nb + 1) ++
    [(19, [1]); (20, [2]); (21, [3; 32; 0]); (23, [4; 3; 3]); (29, [5; 3]); (30, [6; 5]); (32, [7; 12; 6]); (32, [8; 12; 3]);
     (32, [9; 1; 4]); (32, [10; 7; 3]); (33, [11; 1]); (22, [fty L; 32])] ++
    GENLIST (\k. (43, [3; 22 + k; w2n (EL k L.cs)])) (LENGTH L.cs) ++
    [(59, [9; 12; 1]); (59, [9; 13; 1]); (59, [9; 14; 1]); (50, [3; 15; 64]); (51, [4; 16; 15; ecst L 1w; ecst L 1w]);
     (28, [17; 3; ecst L (n2w ws)]); (32, [18; 4; 17]); (32, [19; 4; 3]); (59, [18; 20; 4])] ++
    GENLIST (\b. (59, [7; bbase L + b; 12])) (L.nb + 1)
End

(* main, its variables at the head of its first block. *)
Definition efun_def:
  efun L bs =
    (54n, [1; 21; 0; 11]) :: eblock L (evars L) (HD bs) ++ FLAT (MAP (eblock L []) (TL bs)) ++ [(56, [])]
End

Definition dfun_def:
  dfun L f =
    case f of
      [] => NONE
    | h :: r =>
        if h = (54n, [1; 21; 0; 11]) then
          (case dblock L (evars L) r of SOME (b, r') => OPTION_MAP (CONS b) (dblocks L r') | NONE => NONE)
        else NONE
End

(* Above every id main uses. *)
Definition ebound_def:
  ebound L (f : (num # num list) list) = FOLDR MAX (fbase L) (FLAT (MAP SND f)) + 1
End

Definition aconst_def:
  aconst (SConst w) = [w] /\ aconst _ = []
End

Definition consts_def:
  consts (SBin r op a b) = aconst a ++ aconst b /\
  consts (SCmp r op a b) = aconst a ++ aconst b /\
  consts (SNeg r a) = aconst a /\
  consts (SNot r a) = aconst a /\
  consts (SSel r c a b) = aconst c ++ aconst a ++ aconst b /\
  consts (SChainBuf r b a) = aconst a /\
  consts (SChainSh r a) = aconst a /\
  consts (SStore p a) = aconst a /\
  consts (SStoreVar v a) = aconst a /\
  consts (SAtomic op r p a) = aconst a /\
  consts _ = []
End

(* The float operations' results, in order. *)
Definition fids_def:
  fids bs = FLAT (MAP (\b. FLAT (MAP (\i. case i of SBin r op a b => if isf op then [r] else [] | _ => []) b.sbody)) bs)
End

Definition spv_layout_def:
  spv_layout sm =
    <| cs := nub ([0w; 1w; 2w; 264w; n2w (MAX 1 sm.ssh)] ++ FLAT (MAP (\b. FLAT (MAP consts b.sbody)) sm.sblocks)) ;
       nb := sm.sbufs ; nv := LENGTH sm.svars ; nc := fids sm.sblocks |>
End

(* A module whose ids, constants or instructions do not fit is refused. *)
Definition spv_enc_def:
  spv_enc sm =
    let L = spv_layout sm in
    let p = pre L (MAX 1 sm.ssh) in
    let f = efun L sm.sblocks in
      if sm.sblocks <> [] /\ sm.svars = GENLIST I L.nv /\ sm.ssh < 4294967296 /\ EVERY (\b. EVERY (iok L) b.sbody) sm.sblocks /\
         ebound L f < 4294967296 /\ EVERY wfi (p ++ f) then
        SOME ([0x07230203w; 0x00010300w; 0w; n2w (ebound L f); 0w : word32] ++ ewords (p ++ f))
      else NONE
End

(* The layout is read off the preamble's constants and buffers and main's variables; then the preamble must be that layout's. *)
Definition dmod_def:
  dmod bnd is =
    let (p, f) = SPLITP (\i. FST i = 54) is in
    let cs = MAP (\i. n2w (EL 2 (SND i)) : word32) (FILTER (\i. FST i = 43) p) in
    let nb = LENGTH (FILTER (\i. FST i = 59 /\ HD (SND i) = 7) p) - 1 in
    let nv = LENGTH (FST (SPLITP (\i. FST i <> 59) (DROP 2 f))) in
    let L0 = <| cs := cs ; nb := nb ; nv := nv ; nc := [] |> in
    let nc = MAP (\i. THE (did L0 (HD (SND i) - 3))) (FILTER (\i. FST i = 71 /\ LENGTH (SND i) = 2 /\ EL 1 (SND i) = 42) p) in
    let L = <| cs := cs ; nb := nb ; nv := nv ; nc := nc |> in
    let ws = w2n (EL (EL 2 (SND (HD (FILTER (\i. FST i = 28) p))) - 22) cs) in
      if p = pre L ws /\ bnd = ebound L f /\ EVERY (\w. MEM w cs) [0w; 1w; 2w; 264w; n2w ws] then
        case dfun L f of
          SOME bs => if fids bs = nc then SOME <| sbufs := nb ; ssh := ws ; svars := GENLIST I nv ; sblocks := bs |> else NONE
        | NONE => NONE
      else NONE
End

Definition spv_dec_def:
  spv_dec (ws : word32 list) =
    case ws of
      mg :: ver :: gen :: bnd :: sch :: r =>
        if mg = 0x07230203w /\ ver = 0x00010300w /\ gen = 0w /\ sch = 0w then
          (case dwords r of SOME is => dmod (w2n bnd) is | NONE => NONE)
        else NONE
    | _ => NONE
End

Theorem splitp_app:
  !p. EVERY (\x. ~P x) p /\ P h ==> SPLITP P (p ++ h :: f) = (p, h :: f)
Proof
  Induct >> rw[SPLITP]
QED

Theorem filter_genlist:
  !n. ((!k. k < n ==> P (f k)) ==> FILTER P (GENLIST f n) = GENLIST f n) /\
      ((!k. k < n ==> ~P (f k)) ==> FILTER P (GENLIST f n) = [])
Proof
  Induct >> rw[GENLIST, SNOC_APPEND, FILTER_APPEND_DISTRIB]
QED

(* One element at a time, so that the preamble's filters stay linear. *)
Theorem filter_cons:
  (P x ==> FILTER P (x :: l) = x :: FILTER P l) /\ (~P x ==> FILTER P (x :: l) = FILTER P l) /\ FILTER P [] = []
Proof
  rw[]
QED

Theorem pre_no_fun:
  EVERY (\i. FST i <> 54) (pre L ws)
Proof
  simp[pre_def, EVERY_GENLIST] >> rw[EVERY_MAP]
QED

Theorem filter_map_nil[local]:
  (!x. ~P (f x)) ==> FILTER P (MAP f l) = []
Proof
  rw[FILTER_EQ_NIL, EVERY_MAP]
QED

(* The NoContraction decorations, one for each float operation's result. *)
Theorem pre_decs:
  FILTER (\i. FST i = 71 /\ LENGTH (SND i) = 2 /\ EL 1 (SND i) = 42) (pre L ws) = MAP (\i. (71, [eid L i + 3; 42])) L.nc
Proof
  simp[pre_def, FILTER_APPEND_DISTRIB, filter_genlist, filter_cons, Excl "FILTER"] >> rw[] >>
  `!l. FILTER (\i. FST i = 71 /\ LENGTH (SND i) = 2 /\ EL 1 (SND i) = 42) (MAP (\i. (71n, [eid L i + 3; 42n])) l) =
       MAP (\i. (71, [eid L i + 3; 42])) l` by (Induct >> simp[]) >> simp[]
QED

Theorem pre_consts:
  MAP (\i. n2w (EL 2 (SND i))) (FILTER (\i. FST i = 43) (pre L ws)) = L.cs
Proof
  simp[pre_def, FILTER_APPEND_DISTRIB, filter_genlist, filter_cons, Excl "FILTER", MAP_GENLIST, o_DEF, GENLIST_ID] >>
  rw[] >> simp[filter_map_nil]
QED

Theorem pre_bufs:
  LENGTH (FILTER (\i. FST i = 59 /\ HD (SND i) = 7) (pre L ws)) = L.nb + 1
Proof
  simp[pre_def, FILTER_APPEND_DISTRIB, filter_genlist, filter_cons, Excl "FILTER", MAP_GENLIST, o_DEF, GENLIST_ID] >>
  rw[] >> simp[filter_map_nil]
QED

Theorem pre_shared:
  FILTER (\i. FST i = 28) (pre L ws) = [(28, [17; 3; ecst L (n2w ws)])]
Proof
  simp[pre_def, FILTER_APPEND_DISTRIB, filter_genlist, filter_cons, Excl "FILTER", MAP_GENLIST, o_DEF, GENLIST_ID] >>
  rw[] >> simp[filter_map_nil]
QED

(* What follows main's variables is not one. *)
Theorem body_head:
  FST (HD (FLAT (MAP (einstr L) c) ++ emerge L m ++ eterm L tm :: rest)) <> 59 /\
  FLAT (MAP (einstr L) c) ++ emerge L m ++ eterm L tm :: rest <> []
Proof
  Cases_on `c` >> rw[]
  >- (Cases_on `m` >> Cases_on `tm` >> rw[emerge_def, eterm_def])
  >> qspecl_then [`h`, `L`] strip_assume_tac (GEN_ALL einstr_cons) >> simp[]
QED

Theorem efun_vars:
  bs <> [] ==> LENGTH (FST (SPLITP (\i. FST i <> 59) (DROP 2 (efun L bs)))) = L.nv
Proof
  Cases_on `bs` >> rw[efun_def, eblock_def] >> rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  qmatch_goalsub_abbrev_tac `evars L ++ X` >>
  `FST (HD X) <> 59 /\ X <> []` by (simp[Abbr `X`] >> rewrite_tac[APPEND_ASSOC, body_head] >> simp[body_head]) >>
  Cases_on `X` >> fs[] >>
  `SPLITP (\i. FST i <> 59) (evars L ++ h' :: t') = (evars L, h' :: t')`
    by (irule splitp_app >> simp[evars_def, EVERY_GENLIST]) >>
  simp[evars_def]
QED

Theorem dfun_efun:
  bs <> [] /\ EVERY (\b. EVERY (iok L) b.sbody) bs ==> dfun L (efun L bs) = SOME bs
Proof
  Cases_on `bs` >> rw[efun_def, dfun_def] >> simp[dblock_eblock2, dblocks_eblocks]
QED

Theorem layout_eta:
  !l. <| cs := l.cs ; nb := l.nb ; nv := l.nv ; nc := l.nc |> = l
Proof
  rw[fetch "-" "layout_component_equality"]
QED

Theorem layout_mem:
  EVERY (\w. MEM w (spv_layout sm).cs) [0w; 1w; 2w; 264w; n2w (MAX 1 sm.ssh)] /\ (spv_layout sm).nb = sm.sbufs /\
  (spv_layout sm).nc = fids sm.sblocks
Proof
  qabbrev_tac `s = MAX 1 sm.ssh` >> simp_tac (srw_ss()) [spv_layout_def, MEM_nub, Excl "nub_def"] >>
  asm_simp_tac bool_ss [markerTheory.Abbrev_def]
QED

Theorem dmod_pre:
  EVERY (\w. MEM w L.cs) [0w; 1w; 2w; 264w; n2w s] /\ s < 4294967296 /\ bs <> [] /\ EVERY (\b. EVERY (iok L) b.sbody) bs /\
  fids bs = L.nc ==>
  dmod (ebound L (efun L bs)) (pre L s ++ efun L bs) =
  SOME <| sbufs := L.nb ; ssh := s ; svars := GENLIST I L.nv ; sblocks := bs |>
Proof
  strip_tac >>
  `SPLITP (\i. FST i = 54) (pre L s ++ efun L bs) = (pre L s, efun L bs)`
    by (rewrite_tac[efun_def, APPEND] >> irule splitp_app >> simp_tac bool_ss [pre_no_fun, pairTheory.FST]) >>
  `LENGTH (FST (SPLITP (\i. FST i <> 59) (DROP 2 (efun L bs)))) = L.nv` by (irule efun_vars >> first_assum ACCEPT_TAC) >>
  `dfun L (efun L bs) = SOME bs` by (irule dfun_efun >> asm_rewrite_tac[]) >>
  `<| cs := L.cs ; nb := L.nb ; nv := L.nv ; nc := L.nc |> = L` by rewrite_tac[layout_eta] >>
  `MAP (\i. THE (did <| cs := L.cs ; nb := L.nb ; nv := L.nv ; nc := [] |> (HD (SND i) - 3)))
       (FILTER (\i. FST i = 71 /\ LENGTH (SND i) = 2 /\ EL 1 (SND i) = 42) (pre L s)) = L.nc`
    by (rewrite_tac[pre_decs, MAP_MAP_o, o_DEF] >> simp[] >>
        `!i. did <| cs := L.cs ; nb := L.nb ; nv := L.nv ; nc := [] |> (eid L i) = SOME i`
          by (rw[did_def, eid_def, fbase_def, vbase_def, bbase_def] >> simp[Once MULT_COMM, MULT_DIV, MOD_EQ_0]) >>
        simp[] >> `!l : num list. MAP (\i. i) l = l` by (Induct >> simp[]) >> simp[]) >>
  `w2n (EL (ecst L (n2w s : word32) - 22) L.cs) = s`
    by (`MEM (n2w s) L.cs` by (qpat_x_assum `EVERY _ [_; _; _; _; _]` mp_tac >> simp_tac bool_ss [EVERY_DEF]) >>
        simp[ecst_def] >> drule findi_el >> simp[]) >>
  qabbrev_tac `f = efun L bs` >>
  rewrite_tac[dmod_def] >> asm_rewrite_tac[] >> CONV_TAC (DEPTH_CONV pairLib.let_CONV) >>
  rewrite_tac[pre_consts, pre_bufs, pre_shared, HD, pairTheory.SND, EVAL ``EL 2 [a; b; c : 'a]``, ADD_SUB] >>
  asm_rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> asm_rewrite_tac[]
QED

Theorem spv_enc_dec:
  spv_enc sm = SOME ws ==> spv_dec ws = SOME (sm with ssh := MAX 1 sm.ssh)
Proof
  simp_tac bool_ss [spv_enc_def, LET_THM] >> BETA_TAC >> qabbrev_tac `L = spv_layout sm` >> qabbrev_tac `s = MAX 1 sm.ssh` >>
  qabbrev_tac `f = efun L sm.sblocks` >> qabbrev_tac `p = pre L s` >> rewrite_tac[COND_RATOR, COND_RAND] >>
  IF_CASES_TAC >> rewrite_tac[optionTheory.NOT_NONE_SOME, optionTheory.SOME_11] >> disch_then (SUBST1_TAC o SYM) >> pop_assum strip_assume_tac >>
  `s < 4294967296` by rw[Abbr `s`, MAX_DEF] >>
  `EVERY (\w. MEM w L.cs) [0w; 1w; 2w; 264w; n2w s] /\ L.nb = sm.sbufs`
    by (qunabbrev_tac `L` >> qunabbrev_tac `s` >> rewrite_tac[layout_mem]) >>
  `fids sm.sblocks = L.nc` by (qunabbrev_tac `L` >> rewrite_tac[layout_mem]) >>
  `dmod (ebound L f) (p ++ f) = SOME <| sbufs := L.nb ; ssh := s ; svars := GENLIST I L.nv ; sblocks := sm.sblocks |>`
    by (qunabbrev_tac `f` >> qunabbrev_tac `p` >> irule dmod_pre >> asm_rewrite_tac[]) >>
  `dwords (ewords (p ++ f)) = SOME (p ++ f)` by (irule ewords_dwords >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [spv_dec_def] >> asm_simp_tac (srw_ss()) [smodule_component_equality]
QED

(* ---- The same module with the larger workgroup array runs the same ---- *)

(* Two machines whose steps differ only where the first goes wrong, which no interleaving of it does. *)
Definition never_def:
  never next n gs s bad <=> !l t. valid next n gs s l /\ t < n ==> ~bad ((exec next s l).ls t)
End

Definition differ_bad_def:
  differ_bad next next' bad <=> !a. next' a = next a \/ ?b. next a = ALocal b /\ bad b
End

Theorem never_same:
  never next n gs s bad /\ differ_bad next next' bad ==> !u. u < n ==> next' (s.ls u) = next (s.ls u)
Proof
  rw[differ_bad_def] >> first_x_assum (qspec_then `s.ls u` strip_assume_tac) >>
  fs[never_def] >> first_x_assum (qspecl_then [`[u]`, `u`] mp_tac) >>
  simp[valid_def, exec_def, enabled_def, tstep_def, APPLY_UPDATE_THM]
QED

Theorem never_enabled:
  never next n gs s bad /\ differ_bad next next' bad ==> (enabled next' n gs s t <=> enabled next n gs s t)
Proof
  strip_tac >> imp_res_tac never_same >> rw[enabled_def] >> Cases_on `t < n` >> simp[] >>
  `can_pass next' n gs s t <=> can_pass next n gs s t` by (rw[can_pass_def] >> metis_tac[]) >> simp[]
QED

Theorem never_step:
  never next n gs s bad /\ enabled next n gs s t ==> never next n gs (tstep next t s) bad
Proof
  rw[never_def] >> first_x_assum (qspecl_then [`t :: l`, `t'`] mp_tac) >> simp[valid_def, exec_def]
QED

Theorem same_runs:
  differ_bad next next' bad ==>
  !l s. never next n gs s bad /\ valid next' n gs s l ==>
        valid next n gs s l /\ exec next' s l = exec next s l /\ never next n gs (exec next s l) bad
Proof
  strip_tac >> Induct >- simp[valid_def, exec_def] >> rpt gen_tac >> simp[valid_def, exec_def] >> strip_tac >>
  `enabled next n gs s h` by metis_tac[never_enabled] >>
  `h < n` by fs[enabled_def] >>
  `tstep next' h s = tstep next h s` by (imp_res_tac never_same >> simp[tstep_def]) >>
  fs[] >> metis_tac[never_step]
QED

Theorem wider_shared:
  sm.ssh <= s ==> differ_bad (sstep sm env) (sstep (sm with ssh := s) env) (\a. a.sub)
Proof
  strip_tac >> simp[differ_bad_def] >> gen_tac >>
  `!l. senter (sm with ssh := s) l a = senter sm l a` by simp[senter_def, sblock_of_def] >>
  simp[sstep_def] >> Cases_on `a.sub` >> simp[] >> Cases_on `a.sat` >> simp[] >>
  Cases_on `h` >> simp[sinstr_step_def] >> Cases_on `sword env a s'` >> simp[] >> rw[sbad_def] >> fs[]
QED

(* spirv_correct, of the words: what spv_enc writes means a module no thread of which reaches an undefined step, and whose finished
   dispatch writes back what FahrGPU's dispatch does. *)
Theorem spirv_bin_correct:
  lower_kh T k (LENGTH handles) = SOME lk /\ env = denv k bufs handles bounds ngroups gs /\ fits_ir env /\
  dispatch_ok k bufs handles bounds ngroups gs /\ n = ngroups * gs /\ k.shared + gs <= 4294967296 /\
  spv_k lk (LENGTH handles) = SOME sm0 /\ spv_enc sm0 = SOME ws /\ se = senv_of (lenv_of env) (LENGTH handles) /\
  (!h i. md (G h i) = buf_mem bufs (G h i)) /\ (!g i. k.shared <= i ==> md (S g i) = 0w) ==>
  ?sm. spv_dec ws = SOME sm /\
       !ta0 sched.
         ta0 = <| ls := sinit sm ; nb := K 0 ; m := md |> /\ valid (sstep sm se) n gs ta0 sched ==>
         (!t. t < n ==> ~((exec (sstep sm se) ta0 sched).ls t).sub) /\
         (terminal (sstep sm se) n gs (exec (sstep sm se) ta0 sched) ==>
          write_back (exec (sstep sm se) ta0 sched).m bufs = dispatch k bufs handles bounds ngroups gs)
Proof
  strip_tac >> imp_res_tac spv_enc_dec >> qexists_tac `sm0 with ssh := MAX 1 sm0.ssh` >>
  conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `ss = sstep sm0 se` >> qabbrev_tac `ss' = sstep (sm0 with ssh := MAX 1 sm0.ssh) se` >>
  `sinit (sm0 with ssh := MAX 1 sm0.ssh) = sinit sm0` by simp[FUN_EQ_THM, sinit_def] >>
  `!l. valid ss n gs ta0 l ==>
       (!t. t < n ==> ~((exec ss ta0 l).ls t).sub) /\
       (terminal ss n gs (exec ss ta0 l) ==> write_back (exec ss ta0 l).m bufs = dispatch k bufs handles bounds ngroups gs)`
    by (gen_tac >> strip_tac >> qunabbrev_tac `ss` >>
        irule (Q.INST [`sm` |-> `sm0`, `sched` |-> `l`] spirv_correct) >> metis_tac[]) >>
  `differ_bad ss ss' (\a. a.sub)` by (qunabbrev_tac `ss` >> qunabbrev_tac `ss'` >> irule wider_shared >> simp[]) >>
  `never ss n gs ta0 (\a. a.sub)` by (rewrite_tac[never_def] >> BETA_TAC >> metis_tac[]) >>
  drule same_runs >> disch_then (qspecl_then [`n`, `gs`, `sched`, `ta0`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `terminal ss' n gs (exec ss ta0 sched) <=> terminal ss n gs (exec ss ta0 sched)`
    by (rewrite_tac[terminal_def] >> metis_tac[never_enabled]) >>
  qpat_x_assum `exec ss' ta0 sched = _` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `terminal ss' _ _ _ <=> _` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `!l. valid ss n gs ta0 l ==> _` (qspec_then `sched` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC
QED
