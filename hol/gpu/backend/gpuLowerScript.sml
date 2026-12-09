(* From FahrGPU to the lowered IR, and its proof: done once, for every backend.

   The lowering writes out the rows of "What exactness costs on a GPU" that are about integers and memory:
   - a shift masks its amount with 31;
   - a division or remainder chooses a divisor of 1 where FahrGPU defines the result, and selects that result;
   - a load, store or atomic compares its index with the buffer's length, or the workgroup memory's size, and does its access only
     inside, a load reading 0 outside; one on a buffer the dispatch does not bind is a constant;
   - global_id is group_id * group_size + local_id;
   - a loop is a counted loop over a variable of its own, one per depth of nesting, above every register, that copies its count into
     the loop's register at the start of each pass.
   - a float operation is a block of integer code (gpuSoft), run before the statement whose expression has it, its result in a variable
     of its own between the registers and the loops' counters. The rest of the expression stays an expression.

   `lower_lsim` is the proof: each IR thread runs in lockstep with a FahrGPU thread, the guards' steps and the float blocks' matched by nothing. With
   `sim_dispatch` it says that every finished interleaving of the lowered kernel leaves the buffers `dispatch` gives, and no thread
   ever does an undefined step. *)
Theory gpuLower
Ancestors
  gpuMachine gpuSched gpuBackend gpuLir gpuSoft words arithmetic list relation
Libs
  wordsLib blastLib

(* ---- The lowering ---- *)

Definition eq0_def:
  eq0 y = LBin LEq y (LConst 0w)
End

(* The case FahrGPU defines for signed division: by zero, or int_min by -1. *)
Definition scase_def:
  scase x y = LBin LOr (eq0 y) (LBin LAnd (LBin LEq x (LConst int_min)) (LBin LEq y (LConst (-1w))))
End

Definition lower_bin_def:
  lower_bin IAdd x y = SOME (LBin LAdd x y) /\
  lower_bin ISub x y = SOME (LBin LSub x y) /\
  lower_bin IMul x y = SOME (LBin LMul x y) /\
  lower_bin IAnd x y = SOME (LBin LAnd x y) /\
  lower_bin IOr x y = SOME (LBin LOr x y) /\
  lower_bin IXor x y = SOME (LBin LXor x y) /\
  lower_bin IShl x y = SOME (LBin LShl x (LBin LAnd y (LConst 31w))) /\
  lower_bin UShr x y = SOME (LBin LShrU x (LBin LAnd y (LConst 31w))) /\
  lower_bin SShr x y = SOME (LBin LShrS x (LBin LAnd y (LConst 31w))) /\
  lower_bin UDiv x y = SOME (LSel (eq0 y) x (LBin LDivU x (LSel (eq0 y) (LConst 1w) y))) /\
  lower_bin URem x y = SOME (LSel (eq0 y) (LConst 0w) (LBin LRemU x (LSel (eq0 y) (LConst 1w) y))) /\
  lower_bin SDiv x y = SOME (LSel (scase x y) x (LBin LDivS x (LSel (scase x y) (LConst 1w) y))) /\
  lower_bin SRem x y = SOME (LSel (scase x y) (LConst 0w) (LBin LRemS x (LSel (scase x y) (LConst 1w) y))) /\
  lower_bin IEq x y = SOME (LBin LEq x y) /\
  lower_bin INe x y = SOME (LBin LNe x y) /\
  lower_bin ULt x y = SOME (LBin LLtU x y) /\
  lower_bin SLt x y = SOME (LBin LLtS x y) /\
  lower_bin ULe x y = SOME (LBin LLeU x y) /\
  lower_bin SLe x y = SOME (LBin LLeS x y) /\
  lower_bin _ x y = NONE
End

Definition lower_un_def:
  lower_un INeg x = SOME (LUn LNeg x) /\
  lower_un INot x = SOME (LUn LNot x) /\
  lower_un _ x = NONE
End

(* One statement after another, without the skips. *)
Definition nseq_def:
  nseq a b = case a of LSkip => b | _ => (case b of LSkip => a | _ => LSeq a b)
End

(* An expression, as code to run first, an expression over what it leaves, and the next free variable. The registers are the variables
   below rb, and the code uses variables from t up to cb. *)
Definition lower_e_def:
  lower_e hw rb cb t (Const w) = SOME (LSkip, LConst w, t) /\
  lower_e hw rb cb t (Reg r) = (if r < rb then SOME (LSkip, LVar r, t) else NONE) /\
  lower_e hw rb cb t GlobalId = SOME (LSkip, LBin LAdd (LBin LMul LGroupId LGroupSize) LLocalId, t) /\
  lower_e hw rb cb t LocalId = SOME (LSkip, LLocalId, t) /\
  lower_e hw rb cb t GroupId = SOME (LSkip, LGroupId, t) /\
  lower_e hw rb cb t GroupSize = SOME (LSkip, LGroupSize, t) /\
  lower_e hw rb cb t NumGroups = SOME (LSkip, LNumGroups, t) /\
  lower_e hw rb cb t (Un op e) =
    (case lower_e hw rb cb t e of
       NONE => NONE
     | SOME (p, x, t1) =>
         case soft_un op of
           NONE => OPTION_MAP (\z. (p, z, t1)) (lower_un op x)
         | SOME blk =>
             if t1 + 11 <= cb then SOME (nseq p (LSeq (LSet (t1 + 1) x) (blk t1)), LVar t1, t1 + 1) else NONE) /\
  lower_e hw rb cb t (Bin op e1 e2) =
    (case lower_e hw rb cb t e1 of
       NONE => NONE
     | SOME (p1, x1, t1) =>
         case lower_e hw rb cb t1 e2 of
           NONE => NONE
         | SOME (p2, x2, t2) =>
             case soft_bin hw op of
               NONE => OPTION_MAP (\z. (nseq p1 p2, z, t2)) (lower_bin op x1 x2)
             | SOME blk =>
                 if t2 + 11 <= cb then
                   SOME (nseq (nseq p1 p2) (LSeq (LSet (t2 + 1) x1) (LSeq (LSet (t2 + 2) x2) (blk t2))), LVar t2, t2 + 1)
                 else NONE)
End

(* Two expressions, the second's code after the first's. *)
Definition lower_e2_def:
  lower_e2 hw rb cb e1 e2 =
    (case lower_e hw rb cb rb e1 of
       NONE => NONE
     | SOME (p1, x1, t1) => case lower_e hw rb cb t1 e2 of NONE => NONE | SOME (p2, x2, t2) => SOME (nseq p1 p2, x1, x2))
End

(* nh buffers are bound; a space past them is no space. *)
Definition lspace_of_def:
  lspace_of nh (Buf b) = (if b < nh then SOME (LBuf b) else NONE) /\
  lspace_of nh Shared = SOME LShared
End

Definition len_of_def:
  len_of ws (LBuf b) = LLen b /\
  len_of ws LShared = LConst (n2w ws)
End

Definition inside_def:
  inside ws lsp x = LBin LLtU x (len_of ws lsp)
End

(* d is the depth of loops around the statement: its loops count in variable cb + d. *)
Definition lower_s_def:
  lower_s hw rb cb nh ws d Skip = SOME LSkip /\
  lower_s hw rb cb nh ws d (Set r e) =
    (if r < rb then (case lower_e hw rb cb rb e of NONE => NONE | SOME (p, x, t) => SOME (nseq p (LSet r x))) else NONE) /\
  lower_s hw rb cb nh ws d (Load r sp e) =
    (if r < rb then
       case lower_e hw rb cb rb e of
         NONE => NONE
       | SOME (p, x, t) =>
           (case lspace_of nh sp of
              NONE => SOME (LSet r (LConst 0w))
            | SOME lsp => SOME (nseq p (LIf (inside ws lsp x) (LLoad r lsp x) (LSet r (LConst 0w)))))
     else NONE) /\
  lower_s hw rb cb nh ws d (Store sp e1 e2) =
    (case lower_e2 hw rb cb e1 e2 of
       NONE => NONE
     | SOME (p, x, v) => (case lspace_of nh sp of
                            NONE => SOME LSkip
                          | SOME lsp => SOME (nseq p (LIf (inside ws lsp x) (LStore lsp x v) LSkip)))) /\
  lower_s hw rb cb nh ws d (Atomic op sp e1 e2) =
    (case lower_e2 hw rb cb e1 e2 of
       NONE => NONE
     | SOME (p, x, v) => (case lspace_of nh sp of
                            NONE => SOME LSkip
                          | SOME lsp => SOME (nseq p (LIf (inside ws lsp x) (LAtomic op lsp x v) LSkip)))) /\
  lower_s hw rb cb nh ws d Barrier = SOME LBarrier /\
  lower_s hw rb cb nh ws d (Seq s1 s2) =
    (case (lower_s hw rb cb nh ws d s1, lower_s hw rb cb nh ws d s2) of (SOME a, SOME b) => SOME (LSeq a b) | _ => NONE) /\
  lower_s hw rb cb nh ws d (If e s1 s2) =
    (case lower_e hw rb cb rb e of
       NONE => NONE
     | SOME (p, x, t) =>
         case (lower_s hw rb cb nh ws d s1, lower_s hw rb cb nh ws d s2) of
           (SOME a, SOME b) => SOME (nseq p (LIf x a b))
         | _ => NONE) /\
  lower_s hw rb cb nh ws d (Loop r k s) =
    (if r < rb then
       OPTION_MAP (\b. LFor (cb + d) (LBound k) (LSeq (LSet r (LVar (cb + d))) b)) (lower_s hw rb cb nh ws (d + 1) s)
     else NONE)
End

(* The highest register a kernel names. *)
Definition eregs_def:
  eregs (Reg r) = r /\
  eregs (Un op e) = eregs e /\
  eregs (Bin op e1 e2) = MAX (eregs e1) (eregs e2) /\
  eregs _ = 0
End

Definition sregs_def:
  sregs (Set r e) = MAX r (eregs e) /\
  sregs (Load r sp e) = MAX r (eregs e) /\
  sregs (Store sp e1 e2) = MAX (eregs e1) (eregs e2) /\
  sregs (Atomic op sp e1 e2) = MAX (eregs e1) (eregs e2) /\
  sregs (Seq s1 s2) = MAX (sregs s1) (sregs s2) /\
  sregs (If e s1 s2) = MAX (eregs e) (MAX (sregs s1) (sregs s2)) /\
  sregs (Loop r k s) = MAX r (sregs s) /\
  sregs _ = 0
End

(* The variables a statement's float operations need, at most: one for each result, and ten more for the last one's block. *)
Definition efl_def:
  efl (Un op e) = efl e + (if IS_SOME (soft_un op) then 1 else 0n) /\
  efl (Bin op e1 e2) = efl e1 + efl e2 + (if IS_SOME (soft_bin F op) then 1 else 0) /\
  efl _ = 0
End

Definition tmps_def:
  tmps n = if n = 0 then 0 else n + 10n
End

Definition stemps_def:
  stemps (Set r e) = tmps (efl e) /\
  stemps (Load r sp e) = tmps (efl e) /\
  stemps (Store sp e1 e2) = tmps (efl e1 + efl e2) /\
  stemps (Atomic op sp e1 e2) = tmps (efl e1 + efl e2) /\
  stemps (Seq s1 s2) = MAX (stemps s1) (stemps s2) /\
  stemps (If e s1 s2) = MAX (tmps (efl e)) (MAX (stemps s1) (stemps s2)) /\
  stemps (Loop r k s) = stemps s /\
  stemps _ = 0
End

(* The lowering of a kernel for a dispatch that binds nh buffers: its registers, then its float blocks' variables, then its loops'
   counters. *)
Definition lower_kh_def:
  lower_kh hw k nh =
    let rb = sregs k.body + 1 in
      OPTION_MAP (\b. <| lbody := b ; lshared := k.shared |>) (lower_s hw rb (rb + stemps k.body) nh k.shared 0 k.body)
End

(* The integer code for every float operation: what MSL and WGSL get. SPIR-V and HLSL get lower_kh T. *)
Definition lower_k_def:
  lower_k k nh = lower_kh F k nh
End

(* What the dispatch binds, in the IR's terms. *)
Definition lenv_of_def:
  lenv_of env =
    <| lhandles := env.handles ; llens := (\b. n2w (env.sizes (EL b env.handles))) ;
       lbounds := (\k. n2w (bound env k)) ; lwsize := env.wsize ; lgs := env.gs ; lngroups := env.ngroups |>
End

(* What a dispatch must fit for its lengths and bounds to be 32-bit words, as a GPU's are. *)
Definition fits_ir_def:
  fits_ir env <=>
    0 < env.gs /\ env.wsize < 4294967296 /\
    (!b. b < LENGTH env.handles ==> env.sizes (EL b env.handles) < 4294967296) /\
    (!k. bound env k < 4294967296)
End

(* ---- Expressions ---- *)

Theorem mask_lt[local]:
  w2n ((y : word32) && 31w) < 32
Proof
  `(y && 31w) <+ (32w : word32)` by BBLAST_TAC >> fs[WORD_LO]
QED

Theorem mask_lt2[local]:
  w2n (31w && (y : word32)) < 32
Proof
  `(31w && y) <+ (32w : word32)` by BBLAST_TAC >> fs[WORD_LO]
QED

Theorem scase_eval[local]:
  leval env th x = SOME vx /\ leval env th y = SOME vy ==>
  leval env th (scase x y) = SOME (b2w (vy = 0w \/ (vx = int_min /\ vy = -1w)))
Proof
  rw[scase_def, eq0_def, leval_def, lbin_def] >> rw[b2w_def] >> fs[] >> EVAL_TAC
QED

Theorem lower_bin_correct:
  lower_bin op x y = SOME z /\ leval env th x = SOME vx /\ leval env th y = SOME vy ==>
  leval env th z = SOME (binop op vx vy)
Proof
  strip_tac >>
  `leval env th (scase x y) = SOME (b2w (vy = 0w \/ (vx = int_min /\ vy = -1w)))` by (irule scase_eval >> asm_rewrite_tac[]) >>
  Cases_on `op` >> fs[lower_bin_def] >> rw[] >>
  asm_simp_tac (srw_ss()) [leval_def, lbin_def, binop_def, eq0_def, b2w_ne0, mask_lt, mask_lt2, udiv_def, urem_def, sdiv_def,
                           srem_def] >>
  rpt (IF_CASES_TAC >> fs[b2w_ne0]) >>
  rpt (qpat_x_assum `(if _ then _ else _) = _` mp_tac) >> rw[] >> fs[]
QED

Theorem nseq_lblk[simp]:
  lblk env (nseq a b) th = lblk env (LSeq a b) th
Proof
  Cases_on `a` >> Cases_on `b` >> rw[nseq_def, lblk_def] >> rpt (CASE_TAC >> rw[])
QED

Theorem nseq_within[simp]:
  within lo hi (nseq a b) <=> within lo hi a /\ within lo hi b
Proof
  Cases_on `a` >> Cases_on `b` >> rw[nseq_def, within_def]
QED

Theorem lower_e_correct:
  !e t p x t1 th.
    lower_e hw rb cb t e = SOME (p, x, t1) /\ rb <= t /\ (!r. r < rb ==> th.vars r = b.regs r) /\ th.ltid = b.tid /\
    ienv = lenv_of env /\ 0 < env.gs ==>
    t <= t1 /\ within t cb p /\
    ?th1. lblk ienv p th = SOME th1 /\
          !th2. (!v. v < t1 ==> th2.vars v = th1.vars v) /\ th2.ltid = b.tid ==> leval ienv th2 x = SOME (eval env b e)
Proof
  Induct >> rpt gen_tac >> strip_tac >> qpat_x_assum `lower_e _ _ _ _ _ = _` mp_tac >> simp[lower_e_def]
  >- (strip_tac >> gvs[] >> simp[within_def, lblk_def, leval_def, eval_def])
  >- (strip_tac >> gvs[] >> simp[within_def, lblk_def, leval_def, eval_def])
  >- (strip_tac >> gvs[] >> simp[within_def, lblk_def, leval_def, lbin_def, eval_def, lenv_of_def, word_mul_n2w, word_add_n2w] >>
      `env.gs * (b.tid DIV env.gs) + b.tid MOD env.gs = b.tid` by
        (qspec_then `env.gs` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `b.tid` mp_tac) >> simp[]) >>
      simp[])
  >- (strip_tac >> gvs[] >> simp[within_def, lblk_def, leval_def, eval_def, lenv_of_def])
  >- (strip_tac >> gvs[] >> simp[within_def, lblk_def, leval_def, eval_def, lenv_of_def])
  >- (strip_tac >> gvs[] >> simp[within_def, lblk_def, leval_def, eval_def, lenv_of_def])
  >- (strip_tac >> gvs[] >> simp[within_def, lblk_def, leval_def, eval_def, lenv_of_def])
  >- ((* one operand *)
      simp[AllCaseEqs()] >> strip_tac >> gvs[] >> rename1 `lower_e hw rb cb t e = SOME (p1, x1, t2)` >>
      qpat_x_assum `!t p x t1 th. _` (qspecl_then [`t`, `p1`, `x1`, `t2`, `th`] mp_tac) >> simp[] >> strip_tac
      >- (qexists_tac `th1` >> simp[] >> rpt strip_tac >> `leval (lenv_of env) th2 x1 = SOME (eval env b e)` by (first_x_assum irule >> simp[]) >>
          Cases_on `u` >> fs[lower_un_def] >> rw[leval_def, lun_def, unop_def, eval_def])
      >> `same_but t cb th th1` by metis_tac[within_same] >> `th1.ltid = b.tid` by fs[same_but_def] >>
      `leval (lenv_of env) th1 x1 = SOME (eval env b e)` by (first_x_assum irule >> simp[]) >>
      `within t2 (t2 + 11) (blk t2)` by metis_tac[soft_within] >>
      mp_tac (Q.GENL [`env`, `t`, `th`, `op`, `blk`, `x`] soft_un_correct) >>
      disch_then (qspecl_then [`lenv_of env`, `t2`, `setvar (t2 + 1) (eval env b e) th1`, `u`, `blk`, `eval env b e`] mp_tac) >>
      impl_tac >- simp[setvar_def, combinTheory.APPLY_UPDATE_THM] >> strip_tac >>
      simp[within_def, lblk_def] >> conj_tac >- (irule within_mono >> qexistsl_tac [`t2 + 11`, `t2`] >> simp[]) >>
      simp[leval_def, eval_def])
  >> (* two *)
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `lower_e hw rb cb _ e' = SOME (p2, x2, t3)` >> rename1 `lower_e hw rb cb t e = SOME (p1, x1, t2)` >>
  qpat_x_assum `!t p x t1 th. lower_e _ _ _ _ e = _ /\ _ ==> _` (qspecl_then [`t`, `p1`, `x1`, `t2`, `th`] mp_tac) >> simp[] >> strip_tac >>
  `same_but t cb th th1` by metis_tac[within_same] >> `th1.ltid = b.tid` by fs[same_but_def] >>
  qpat_x_assum `!t p x t1 th. lower_e _ _ _ _ e' = _ /\ _ ==> _` (qspecl_then [`t2`, `p2`, `x2`, `t3`, `th1`] mp_tac) >>
  (impl_tac >- (simp[] >> fs[same_but_def])) >> strip_tac >>
  rename1 `lblk (lenv_of env) p2 th1 = SOME th3` >>
  `same_but t2 cb th1 th3` by metis_tac[within_same] >> `th3.ltid = b.tid` by fs[same_but_def] >>
  `within t cb p2` by (irule within_mono >> qexistsl_tac [`cb`, `t2`] >> simp[])
  >- (simp[within_def, lblk_def] >> rpt strip_tac >>
      `leval (lenv_of env) th2 x1 = SOME (eval env b e)` by (qpat_x_assum `!th2. _ ==> leval _ _ x1 = _` irule >> fs[same_but_def]) >>
      `leval (lenv_of env) th2 x2 = SOME (eval env b e')` by (qpat_x_assum `!th2. _ ==> leval _ _ x2 = _` irule >> simp[]) >>
      simp[eval_def] >> irule lower_bin_correct >> metis_tac[])
  >> `leval (lenv_of env) th3 x1 = SOME (eval env b e)` by (qpat_x_assum `!th2. _ ==> leval _ _ x1 = _` irule >> fs[same_but_def]) >>
  `within t3 (t3 + 11) (blk t3)` by metis_tac[soft_within] >>
  `leval (lenv_of env) (setvar (t3 + 1) (eval env b e) th3) x2 = SOME (eval env b e')`
    by (qpat_x_assum `!th2. _ ==> leval _ _ x2 = _` irule >> simp[setvar_def, combinTheory.APPLY_UPDATE_THM]) >>
  mp_tac (Q.GENL [`env`, `t`, `th`, `op`, `blk`, `x`, `y`] soft_bin_correct) >>
  disch_then (qspecl_then [`lenv_of env`, `t3`, `setvar (t3 + 2) (eval env b e') (setvar (t3 + 1) (eval env b e) th3)`, `b'`, `blk`,
                           `eval env b e`, `eval env b e'`] mp_tac) >>
  impl_tac >- simp[setvar_def, combinTheory.APPLY_UPDATE_THM] >> strip_tac >>
  simp[within_def, lblk_def] >> conj_tac >- (irule within_mono >> qexistsl_tac [`t3 + 11`, `t3`] >> simp[]) >>
  simp[leval_def, eval_def]
QED

Theorem lower_e2_correct:
  lower_e2 hw rb cb e1 e2 = SOME (p, x, v) /\ (!r. r < rb ==> th.vars r = b.regs r) /\ th.ltid = b.tid /\
  ienv = lenv_of env /\ 0 < env.gs ==>
  within rb cb p /\
  ?th1. lblk ienv p th = SOME th1 /\
        !th2. th2.vars = th1.vars /\ th2.ltid = b.tid ==>
              leval ienv th2 x = SOME (eval env b e1) /\ leval ienv th2 v = SOME (eval env b e2)
Proof
  simp[lower_e2_def, AllCaseEqs()] >> strip_tac >> gvs[] >> rename1 `lower_e hw rb cb rb e1 = SOME (p1, x, t1)` >>
  mp_tac (Q.SPECL [`e1`, `rb`, `p1`, `x`, `t1`, `th`] (Q.INST [`ienv` |-> `lenv_of env`] lower_e_correct)) >> simp[] >> strip_tac >>
  `same_but rb cb th th1` by metis_tac[within_same] >> rename1 `lower_e hw rb cb t1 e2 = SOME (p2, v, t2)` >>
  mp_tac (Q.SPECL [`e2`, `t1`, `p2`, `v`, `t2`, `th1`] (Q.INST [`ienv` |-> `lenv_of env`] lower_e_correct)) >>
  impl_tac >- (simp[] >> fs[same_but_def]) >> strip_tac >> rename1 `lblk (lenv_of env) p2 th1 = SOME th3` >>
  `same_but t1 cb th1 th3` by metis_tac[within_same] >>
  simp[lblk_def] >> conj_tac >- (irule within_mono >> qexistsl_tac [`cb`, `t1`] >> simp[]) >>
  rpt strip_tac >> first_x_assum irule >> fs[same_but_def]
QED

(* ---- Accesses ---- *)

Theorem lres_resolve:
  lspace_of (LENGTH env.handles) sp = SOME lsp /\ ienv = lenv_of env /\ fits_ir env /\ th.ltid = b.tid ==>
  lres ienv th lsp i = resolve env b sp i
Proof
  Cases_on `sp` >> fs[lspace_of_def] >> rw[] >> simp[lres_def, resolve_def, lenv_of_def] >> fs[fits_ir_def] >>
  rw[] >> fs[LESS_MOD] >> res_tac >> fs[LESS_MOD]
QED

Theorem resolve_none:
  lspace_of (LENGTH env.handles) sp = NONE ==> resolve env b sp i = NONE
Proof
  Cases_on `sp` >> rw[lspace_of_def, resolve_def]
QED

Theorem inside_eval:
  lspace_of (LENGTH env.handles) sp = SOME lsp /\ ienv = lenv_of env /\ fits_ir env /\ th.ltid = b.tid /\
  leval ienv th x = SOME v ==>
  leval ienv th (inside env.wsize lsp x) = SOME (b2w (IS_SOME (resolve env b sp (w2n v))))
Proof
  Cases_on `sp` >> fs[lspace_of_def] >> rw[] >> fs[inside_def, len_of_def] >>
  simp[leval_def, lbin_def, resolve_def, lenv_of_def, WORD_LO] >> fs[fits_ir_def] >> rw[b2w_def] >> fs[LESS_MOD]
QED

(* ---- The relation between an IR thread and a FahrGPU thread ---- *)

Definition iters_def:
  iters [] = (0 : num) /\
  iters (Run s :: c) = iters c /\
  iters (Iter r i n s :: c) = iters c + 1
End

(* Frames below the head: statements still to run, lowered at their depth, and loops, waiting at their test or at their increment,
   their counter variable holding how many passes have started. *)
Inductive ftail:
[~nil:]
  ftail rb cb nh ws vars [] []
[~run:]
  lower_s hw rb cb nh ws (iters c) s = SOME ls /\ ftail rb cb nh ws vars lc c ==>
  ftail rb cb nh ws vars (LRun ls :: lc) (Run s :: c)
[~iter:]
  r < rb /\ lower_s hw rb cb nh ws (iters c + 1) s = SOME ls /\ vars (cb + iters c) = n2w i /\ i <= n /\ n < 4294967296 /\
  ftail rb cb nh ws vars lc c ==>
  ftail rb cb nh ws vars (LIter (cb + iters c) (n2w n) (LSeq (LSet r (LVar (cb + iters c))) ls) :: lc) (Iter r i n s :: c)
[~next:]
  r < rb /\ lower_s hw rb cb nh ws (iters c + 1) s = SOME ls /\ 0 < i /\ vars (cb + iters c) = n2w (i - 1) /\ i <= n /\
  n < 4294967296 /\ ftail rb cb nh ws vars lc c ==>
  ftail rb cb nh ws vars (LNext (cb + iters c) (n2w n) (LSeq (LSet r (LVar (cb + iters c))) ls) :: lc) (Iter r i n s :: c)
End

(* A statement whose code for its expressions has run, so that they evaluate to FahrGPU's values. *)
Definition ready_def:
  ready rb cb env th b d ls s <=>
    (?r e x. s = Set r e /\ ls = LSet r x /\ r < rb /\ leval (lenv_of env) th x = SOME (eval env b e)) \/
    (?r sp e x lsp. s = Load r sp e /\ ls = LIf (inside env.wsize lsp x) (LLoad r lsp x) (LSet r (LConst 0w)) /\ r < rb /\
       lspace_of (LENGTH env.handles) sp = SOME lsp /\ leval (lenv_of env) th x = SOME (eval env b e)) \/
    (?sp e1 e2 x v lsp. s = Store sp e1 e2 /\ ls = LIf (inside env.wsize lsp x) (LStore lsp x v) LSkip /\
       lspace_of (LENGTH env.handles) sp = SOME lsp /\ leval (lenv_of env) th x = SOME (eval env b e1) /\
       leval (lenv_of env) th v = SOME (eval env b e2)) \/
    (?op sp e1 e2 x v lsp. s = Atomic op sp e1 e2 /\ ls = LIf (inside env.wsize lsp x) (LAtomic op lsp x v) LSkip /\
       lspace_of (LENGTH env.handles) sp = SOME lsp /\ leval (lenv_of env) th x = SOME (eval env b e1) /\
       leval (lenv_of env) th v = SOME (eval env b e2)) \/
    (?e s1 s2 x l1 l2 hw. s = If e s1 s2 /\ ls = LIf x l1 l2 /\ leval (lenv_of env) th x = SOME (eval env b e) /\
       lower_s hw rb cb (LENGTH env.handles) env.wsize d s1 = SOME l1 /\ lower_s hw rb cb (LENGTH env.handles) env.wsize d s2 = SOME l2)
End

(* An access whose guard has been passed: the access inside, what FahrGPU defines outside. *)
Definition passed_def:
  passed rb env th b ls s <=>
    (?r sp e x l. s = Load r sp e /\ r < rb /\ leval (lenv_of env) th x = SOME (eval env b e) /\
       resolve env b sp (w2n (eval env b e)) = SOME l /\
       ?lsp. ls = LLoad r lsp x /\ lres (lenv_of env) th lsp (w2n (eval env b e)) = SOME l) \/
    (?r sp e. s = Load r sp e /\ r < rb /\ ls = LSet r (LConst 0w) /\ resolve env b sp (w2n (eval env b e)) = NONE) \/
    (?sp e1 e2 x v l. s = Store sp e1 e2 /\ leval (lenv_of env) th x = SOME (eval env b e1) /\
       leval (lenv_of env) th v = SOME (eval env b e2) /\ resolve env b sp (w2n (eval env b e1)) = SOME l /\
       ?lsp. ls = LStore lsp x v /\ lres (lenv_of env) th lsp (w2n (eval env b e1)) = SOME l) \/
    (?sp e1 e2. s = Store sp e1 e2 /\ ls = LSkip /\ resolve env b sp (w2n (eval env b e1)) = NONE) \/
    (?op sp e1 e2 x v l. s = Atomic op sp e1 e2 /\ leval (lenv_of env) th x = SOME (eval env b e1) /\
       leval (lenv_of env) th v = SOME (eval env b e2) /\ resolve env b sp (w2n (eval env b e1)) = SOME l /\
       ?lsp. ls = LAtomic op lsp x v /\ lres (lenv_of env) th lsp (w2n (eval env b e1)) = SOME l) \/
    (?op sp e1 e2. s = Atomic op sp e1 e2 /\ ls = LSkip /\ resolve env b sp (w2n (eval env b e1)) = NONE)
End

(* The whole frame list: a tail, or a head halfway through a statement or a loop's pass, then a tail. *)
Definition frel_def:
  frel rb cb env th b lc c <=>
    ftail rb cb (LENGTH env.handles) env.wsize th.vars lc c \/
    (?ls s lc' c'. lc = LRun ls :: lc' /\ c = Run s :: c' /\ (ready rb cb env th b (iters c') ls s \/ passed rb env th b ls s) /\
       ftail rb cb (LENGTH env.handles) env.wsize th.vars lc' c') \/
    (?r i n s ls lc' c' hw. lc = LRun (LSeq (LSet r (LVar (cb + iters c'))) ls) ::
                              LNext (cb + iters c') (n2w n) (LSeq (LSet r (LVar (cb + iters c'))) ls) :: lc' /\
       c = Iter r i n s :: c' /\ r < rb /\ lower_s hw rb cb (LENGTH env.handles) env.wsize (iters c' + 1) s = SOME ls /\
       th.vars (cb + iters c') = n2w i /\ i < n /\ n < 4294967296 /\
       ftail rb cb (LENGTH env.handles) env.wsize th.vars lc' c') \/
    (?r i n s ls lc' c' hw. lc = LRun (LSet r (LVar (cb + iters c'))) :: LRun ls ::
                              LNext (cb + iters c') (n2w n) (LSeq (LSet r (LVar (cb + iters c'))) ls) :: lc' /\
       c = Iter r i n s :: c' /\ r < rb /\ lower_s hw rb cb (LENGTH env.handles) env.wsize (iters c' + 1) s = SOME ls /\
       th.vars (cb + iters c') = n2w i /\ i < n /\ n < 4294967296 /\
       ftail rb cb (LENGTH env.handles) env.wsize th.vars lc' c')
End

Definition lblks_def:
  lblks env [] th = SOME th /\
  lblks env (s :: ss) th = (case lblk env s th of NONE => NONE | SOME th1 => lblks env ss th1)
End

(* An IR thread and a FahrGPU thread: float blocks ss still to run, which set only their own variables, then frames that are related
   once they have. *)
Definition lrel_def:
  lrel rb env (t : num) th b <=>
    ~th.ub /\ th.ltid = b.tid /\ (!r. r < rb ==> th.vars r = b.regs r) /\
    ?cb ss lc th1.
      rb <= cb /\ th.lcont = MAP LRun ss ++ lc /\ EVERY (within rb cb) ss /\ lblks (lenv_of env) ss th = SOME th1 /\
      frel rb cb env th1 b lc b.cont
End

(* A tail stays a tail when variables change that are neither its loops' counters. *)
Theorem ftail_vars:
  !lc c. ftail rb cb nh ws vars lc c ==>
         !vars'. (!d. d < iters c ==> vars' (cb + d) = vars (cb + d)) ==> ftail rb cb nh ws vars' lc c
Proof
  Induct_on `ftail` >> rw[iters_def] >> simp[Once ftail_cases] >> fs[iters_def] >> metis_tac[]
QED

Theorem ftail_reg:
  ftail rb cb nh ws vs lc c /\ r < cb ==> ftail rb cb nh ws ((r =+ v) vs) lc c
Proof
  strip_tac >> irule ftail_vars >> qexists_tac `vs` >> rw[combinTheory.APPLY_UPDATE_THM]
QED

(* ---- The proof ---- *)

Theorem leval_thread[simp]:
  !e. leval env (th with lcont := c) e = leval env th e /\ leval env (th with ub := u) e = leval env th e
Proof
  Induct >> rw[leval_def]
QED

Theorem lres_thread[simp]:
  lres env (th with lcont := c) sp i = lres env th sp i /\ lres env (setvar r v th) sp i = lres env th sp i
Proof
  Cases_on `sp` >> rw[lres_def, setvar_def]
QED

Theorem w2n_lt[local]:
  i < 4294967296 /\ n < 4294967296 ==> (n2w i <+ (n2w n : word32) <=> i < n)
Proof
  rw[WORD_LO]
QED

(* With no block to run, related frames are related threads. *)
Theorem lrel_intro:
  ~th.ub /\ th.ltid = b.tid /\ (!r. r < rb ==> th.vars r = b.regs r) /\ rb <= cb /\ frel rb cb env th b th.lcont b.cont ==>
  lrel rb env t th b
Proof
  rw[lrel_def] >> qexistsl_tac [`cb`, `[]`] >> simp[lblks_def]
QED

Theorem frel_tail:
  ftail rb cb (LENGTH env.handles) env.wsize th.vars lc c ==> frel rb cb env th b lc c
Proof
  rw[frel_def]
QED

Theorem frel_head:
  (ready rb cb env th b (iters c) ls s \/ passed rb env th b ls s) /\ ftail rb cb (LENGTH env.handles) env.wsize th.vars lc c ==>
  frel rb cb env th b (LRun ls :: lc) (Run s :: c)
Proof
  rw[frel_def] >> metis_tac[]
QED

Theorem lblk_lcont:
  !s th th1. lblk env s th = SOME th1 ==> !c. lblk env s (th with lcont := c) = SOME (th1 with lcont := c)
Proof
  Induct >> rw[lblk_def, AllCaseEqs()] >> fs[] >> res_tac >> fs[setvar_def]
QED

Theorem lblks_lcont:
  !ss th th1. lblks env ss th = SOME th1 ==> !c. lblks env ss (th with lcont := c) = SOME (th1 with lcont := c)
Proof
  Induct >> rw[lblks_def, AllCaseEqs()] >> fs[] >> metis_tac[lblk_lcont]
QED

Theorem ready_lcont[simp]:
  ready rb cb env (th with lcont := c) b d ls s = ready rb cb env th b d ls s
Proof
  simp[ready_def]
QED

Theorem passed_lcont[simp]:
  passed rb env (th with lcont := c) b ls s = passed rb env th b ls s
Proof
  simp[passed_def]
QED

Theorem frel_lcont[simp]:
  frel rb cb env (th with lcont := x) b lc c = frel rb cb env th b lc c
Proof
  simp[frel_def]
QED

(* A step of a block is matched by nothing. *)
Theorem block_step:
  lrel rb env t a b0 /\ a.lcont = MAP LRun (s :: ss) ++ lc /\ rb <= cb /\ EVERY (within rb cb) (s :: ss) /\
  lblks (lenv_of env) (s :: ss) a = SOME th1 /\ frel rb cb env th1 b0 lc b0.cont ==>
  lmatch (kstep env) (lstep (lenv_of env)) (lrel rb env) t a b0
Proof
  strip_tac >> `~a.ub /\ a.ltid = b0.tid /\ !r. r < rb ==> a.vars r = b0.regs r` by fs[lrel_def] >>
  irule lmatch_stutter >> qpat_x_assum `lblks _ _ _ = _` mp_tac >> qpat_x_assum `EVERY _ _` mp_tac >>
  simp[lblks_def] >> Cases_on `s` >> simp[within_def, lblk_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >> simp[lstep_def] >>
  simp[lrel_def, setvar_def, combinTheory.APPLY_UPDATE_THM]
  >- (qexistsl_tac [`cb`, `ss`, `lc`] >> simp[] >> drule lblks_lcont >> disch_then (fn th => simp[th]))
  >- (qexistsl_tac [`cb`, `ss`, `lc`] >> simp[] >> drule lblks_lcont >>
      disch_then (qspec_then `MAP LRun ss ++ lc` mp_tac) >> simp[setvar_def] >> strip_tac >> simp[])
  >- (qexistsl_tac [`cb`, `l :: l0 :: ss`, `lc`] >> simp[lblks_def] >>
      imp_res_tac lblk_lcont >> simp[] >> drule lblks_lcont >> disch_then (fn th => simp[th]))
  >- (qexistsl_tac [`cb`, `l :: ss`, `lc`] >> simp[lblks_def] >> imp_res_tac lblk_lcont >> simp[] >>
      drule lblks_lcont >> disch_then (fn th => simp[th]))
  >> qexistsl_tac [`cb`, `l0 :: ss`, `lc`] >> simp[lblks_def] >> imp_res_tac lblk_lcont >> simp[] >>
  drule lblks_lcont >> disch_then (fn th => simp[th])
QED

(* A statement whose expressions are ready. *)
Theorem ready_step:
  fits_ir env /\ ~a.ub /\ a.ltid = b0.tid /\ (!r. r < rb ==> a.vars r = b0.regs r) /\ rb <= cb /\
  a.lcont = LRun ls :: lc /\ b0.cont = Run s :: c /\ ready rb cb env a b0 (iters c) ls s /\
  ftail rb cb (LENGTH env.handles) env.wsize a.vars lc c ==>
  lmatch (kstep env) (lstep (lenv_of env)) (lrel rb env) t a b0
Proof
  strip_tac >> qpat_x_assum `ready _ _ _ _ _ _ _ _` mp_tac >> simp[ready_def] >> strip_tac >> gvs[]
  >- (irule lmatch_local >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >>
      simp[setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >> irule frel_tail >> simp[] >> irule ftail_reg >> simp[])
  >- (irule lmatch_stutter >> simp[lstep_def] >>
      `leval (lenv_of env) a (inside env.wsize lsp x) = SOME (b2w (IS_SOME (resolve env b0 sp (w2n (eval env b0 e)))))`
        by (irule inside_eval >> simp[]) >>
      `lres (lenv_of env) a lsp (w2n (eval env b0 e)) = resolve env b0 sp (w2n (eval env b0 e))` by (irule lres_resolve >> simp[]) >>
      simp[b2w_ne0] >> match_mp_tac lrel_intro >> simp[] >> irule frel_head >> simp[] >> disj2_tac >>
      Cases_on `resolve env b0 sp (w2n (eval env b0 e))` >> simp[passed_def] >> metis_tac[])
  >- (irule lmatch_stutter >> simp[lstep_def] >>
      `leval (lenv_of env) a (inside env.wsize lsp x) = SOME (b2w (IS_SOME (resolve env b0 sp (w2n (eval env b0 e1)))))`
        by (irule inside_eval >> simp[]) >>
      `lres (lenv_of env) a lsp (w2n (eval env b0 e1)) = resolve env b0 sp (w2n (eval env b0 e1))` by (irule lres_resolve >> simp[]) >>
      simp[b2w_ne0] >> match_mp_tac lrel_intro >> simp[] >> irule frel_head >> simp[] >> disj2_tac >>
      Cases_on `resolve env b0 sp (w2n (eval env b0 e1))` >> simp[passed_def])
  >- (irule lmatch_stutter >> simp[lstep_def] >>
      `leval (lenv_of env) a (inside env.wsize lsp x) = SOME (b2w (IS_SOME (resolve env b0 sp (w2n (eval env b0 e1)))))`
        by (irule inside_eval >> simp[]) >>
      `lres (lenv_of env) a lsp (w2n (eval env b0 e1)) = resolve env b0 sp (w2n (eval env b0 e1))` by (irule lres_resolve >> simp[]) >>
      simp[b2w_ne0] >> match_mp_tac lrel_intro >> simp[] >> irule frel_head >> simp[] >> disj2_tac >>
      Cases_on `resolve env b0 sp (w2n (eval env b0 e1))` >> simp[passed_def])
  >> irule lmatch_local >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[] >>
  irule frel_tail >> simp[] >> irule ftail_run >> rw[] >> metis_tac[]
QED

(* An access past its guard: inside, the same access; outside, what FahrGPU defines. *)
Theorem passed_step:
  ~a.ub /\ a.ltid = b0.tid /\ (!r. r < rb ==> a.vars r = b0.regs r) /\ rb <= cb /\
  a.lcont = LRun ls :: lc /\ b0.cont = Run s :: c /\ passed rb env a b0 ls s /\
  ftail rb cb (LENGTH env.handles) env.wsize a.vars lc c ==>
  lmatch (kstep env) (lstep (lenv_of env)) (lrel rb env) t a b0
Proof
  strip_tac >> qpat_x_assum `passed _ _ _ _ _ _` mp_tac >> simp[passed_def] >> strip_tac >> gvs[]
  >- (irule lmatch_read >> simp[lstep_def, kstep_def] >> gen_tac >> match_mp_tac lrel_intro >>
      simp[setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >> irule frel_tail >> simp[] >> irule ftail_reg >> simp[])
  >- (irule lmatch_local >> simp[lstep_def, kstep_def, leval_def] >> match_mp_tac lrel_intro >>
      simp[setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >> irule frel_tail >> simp[] >> irule ftail_reg >> simp[])
  >- (irule lmatch_update >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[] >>
      irule frel_tail >> simp[])
  >- (irule lmatch_local >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[] >>
      irule frel_tail >> simp[])
  >- (irule lmatch_update >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[] >>
      irule frel_tail >> simp[])
  >> irule lmatch_local >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[] >>
  irule frel_tail >> simp[]
QED

(* A statement with its expressions' code in front: run the code, or, with none, the statement itself. *)
Theorem code_step:
  fits_ir env /\ ~a.ub /\ a.ltid = b0.tid /\ (!r. r < rb ==> a.vars r = b0.regs r) /\ rb <= cb /\
  a.lcont = LRun (nseq p ls) :: lc /\ ls <> LSkip /\ b0.cont = Run s :: c /\ within rb cb p /\
  lblk (lenv_of env) p a = SOME th1 /\ ready rb cb env th1 b0 (iters c) ls s /\
  ftail rb cb (LENGTH env.handles) env.wsize a.vars lc c ==>
  lmatch (kstep env) (lstep (lenv_of env)) (lrel rb env) t a b0
Proof
  strip_tac >> Cases_on `p = LSkip`
  >- (gvs[nseq_def, lblk_def] >> irule ready_step >> metis_tac[])
  >> `nseq p ls = LSeq p ls` by (Cases_on `p` >> Cases_on `ls` >> fs[nseq_def]) >>
  irule lmatch_stutter >> simp[lstep_def] >> simp[lrel_def] >>
  qexistsl_tac [`cb`, `[p]`, `LRun ls :: lc`] >> simp[lblks_def] >> drule lblk_lcont >> disch_then (fn th => simp[th]) >>
  irule frel_head >> simp[] >> irule ftail_vars >> qexists_tac `a.vars` >> simp[] >>
  drule_all within_same >> simp[same_but_def]
QED

(* The tail case: a statement lowered at its depth, or a loop at its test or its increment. *)
Theorem tail_step:
  fits_ir env /\ ~a.ub /\ a.ltid = b0.tid /\ (!r. r < rb ==> a.vars r = b0.regs r) /\ rb <= cb /\
  ftail rb cb (LENGTH env.handles) env.wsize a.vars a.lcont b0.cont ==>
  lmatch (kstep env) (lstep (lenv_of env)) (lrel rb env) t a b0
Proof
  strip_tac >> `0 < env.gs` by fs[fits_ir_def] >>
  qpat_x_assum `ftail _ _ _ _ _ _ _` mp_tac >> simp[Once ftail_cases] >> strip_tac
  >- (irule lmatch_done >> simp[lstep_def, kstep_def])
  >- ((* a statement *)
      Cases_on `s` >> fs[lower_s_def, AllCaseEqs()] >> rw[] >>
      FIRST (map (fn tac => tac >> NO_TAC) [
       (irule lmatch_local >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[frel_tail]),
       ((* set *)
          mp_tac (Q.SPECL [`e`, `rb`, `p`, `x`, `t'`, `a`] (Q.INST [`ienv` |-> `lenv_of env`, `b` |-> `b0`] lower_e_correct)) >>
          impl_tac >- simp[] >> strip_tac >>
          mp_tac (Q.INST [`ls` |-> `LSet n x`, `s` |-> `Set n e`] code_step) >> impl_tac
          >- (simp[] >> simp[ready_def] >> first_x_assum irule >> drule_all within_same >> simp[same_but_def]) >>
          simp[]),
       ((* load from a buffer not bound *)
          irule lmatch_local >> simp[lstep_def, kstep_def, resolve_none, leval_def] >> match_mp_tac lrel_intro >>
          simp[setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >> irule frel_tail >> simp[] >> irule ftail_reg >> simp[]),
       ((* load *)
          mp_tac (Q.SPECL [`e`, `rb`, `p`, `x`, `t'`, `a`] (Q.INST [`ienv` |-> `lenv_of env`, `b` |-> `b0`] lower_e_correct)) >>
          impl_tac >- simp[] >> strip_tac >>
          mp_tac (Q.INST [`ls` |-> `LIf (inside env.wsize lsp x) (LLoad n lsp x) (LSet n (LConst 0w))`, `s` |-> `Load n s' e`] code_step) >> impl_tac
          >- (simp[] >> simp[ready_def] >> first_x_assum irule >> drule_all within_same >> simp[same_but_def]) >>
          simp[]),
       (irule lmatch_local >> simp[lstep_def, kstep_def, resolve_none] >> match_mp_tac lrel_intro >> simp[frel_tail]),
       ((* store *)
          mp_tac (Q.INST [`e1` |-> `e`, `e2` |-> `e0`, `th` |-> `a`, `ienv` |-> `lenv_of env`, `b` |-> `b0`] lower_e2_correct) >>
          impl_tac >- simp[] >> strip_tac >>
          mp_tac (Q.INST [`ls` |-> `LIf (inside env.wsize lsp x) (LStore lsp x v) LSkip`, `s` |-> `Store s' e e0`] code_step) >> impl_tac
          >- (simp[] >> simp[ready_def] >> first_x_assum irule >> drule_all within_same >> simp[same_but_def]) >>
          simp[]),
       (irule lmatch_local >> simp[lstep_def, kstep_def, resolve_none] >> match_mp_tac lrel_intro >> simp[frel_tail]),
       ((* atomic *)
          mp_tac (Q.INST [`e1` |-> `e`, `e2` |-> `e0`, `th` |-> `a`, `ienv` |-> `lenv_of env`, `b` |-> `b0`] lower_e2_correct) >>
          impl_tac >- simp[] >> strip_tac >>
          mp_tac (Q.INST [`ls` |-> `LIf (inside env.wsize lsp x) (LAtomic a' lsp x v) LSkip`, `s` |-> `Atomic a' s' e e0`] code_step) >> impl_tac
          >- (simp[] >> simp[ready_def] >> first_x_assum irule >> drule_all within_same >> simp[same_but_def]) >>
          simp[]),
       (irule lmatch_bar >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[frel_tail]),
       ((* seq *)
          irule lmatch_local >> simp[lstep_def, kstep_def] >> match_mp_tac lrel_intro >> simp[] >>
          irule frel_tail >> simp[] >> irule ftail_run >> simp[iters_def] >> conj_tac >- metis_tac[] >>
          irule ftail_run >> simp[] >> metis_tac[]),
       ((* if *)
          mp_tac (Q.SPECL [`e`, `rb`, `p`, `x`, `t'`, `a`] (Q.INST [`ienv` |-> `lenv_of env`, `b` |-> `b0`] lower_e_correct)) >>
          impl_tac >- simp[] >> strip_tac >>
          mp_tac (Q.INST [`ls` |-> `LIf x a' b`, `s` |-> `If e s' s0`] code_step) >> impl_tac
          >- (simp[] >> simp[ready_def] >> qexists_tac `hw` >> simp[] >> first_x_assum irule >> drule_all within_same >>
              simp[same_but_def]) >>
          simp[]),
       (
      irule lmatch_local >> simp[lstep_def, kstep_def, leval_def] >> match_mp_tac lrel_intro >>
      simp[setvar_def, combinTheory.APPLY_UPDATE_THM, lenv_of_def] >>
      `bound env n < 4294967296` by fs[fits_ir_def] >> irule frel_tail >> simp[] >>
      irule ftail_iter >> simp[combinTheory.APPLY_UPDATE_THM] >> conj_tac >- metis_tac[] >>
      irule ftail_vars >> qexists_tac `a.vars` >> rw[combinTheory.APPLY_UPDATE_THM])]))
  >- ((* a loop's test *)
      `i < 4294967296` by fs[] >> Cases_on `i < n`
      >- (irule lmatch_stutter >> simp[lstep_def, w2n_lt] >> match_mp_tac lrel_intro >> simp[frel_def] >> metis_tac[])
      >> `i = n` by fs[] >> rw[] >>
      irule lmatch_local >> simp[lstep_def, kstep_def, w2n_lt] >> match_mp_tac lrel_intro >> simp[frel_tail])
  >> (* a loop's increment *)
  irule lmatch_stutter >> simp[lstep_def] >> match_mp_tac lrel_intro >>
  simp[setvar_def, combinTheory.APPLY_UPDATE_THM] >> irule frel_tail >> simp[] >>
  irule ftail_iter >> simp[combinTheory.APPLY_UPDATE_THM, word_add_n2w] >> conj_tac >- metis_tac[] >>
  irule ftail_vars >> qexists_tac `a.vars` >> rw[combinTheory.APPLY_UPDATE_THM]
QED

Theorem lower_lsim:
  fits_ir env /\ ienv = lenv_of env ==> lsim (kstep env) (lstep ienv) (lrel rb env)
Proof
  rw[] >> irule lsim_intro >> rw[] >>
  qpat_assum `lrel _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [lrel_def]) >> reverse (Cases_on `ss`)
  >- (irule block_step >> metis_tac[])
  >> gvs[lblks_def] >> qpat_x_assum `frel _ _ _ _ _ _ _` mp_tac >> simp[frel_def] >> strip_tac
  >- (irule tail_step >> metis_tac[])
  >- (irule ready_step >> metis_tac[])
  >- (irule passed_step >> metis_tac[])
  >- ((* a pass begins: its block *)
      irule lmatch_stutter >> simp[lstep_def] >> match_mp_tac lrel_intro >> simp[frel_def] >> metis_tac[])
  >> (* a pass begins: the count into the loop's register *)
  irule lmatch_local >> simp[lstep_def, kstep_def, leval_def] >> match_mp_tac lrel_intro >>
  simp[setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >> irule frel_tail >> simp[] >>
  irule ftail_run >> simp[iters_def] >> conj_tac >- metis_tac[] >>
  irule ftail_next >> simp[combinTheory.APPLY_UPDATE_THM] >> conj_tac >- metis_tac[] >> irule ftail_reg >> simp[]
QED

Theorem lower_init_h:
  lower_kh hw k (LENGTH env.handles) = SOME lk /\ env.wsize = k.shared ==>
  lrel (sregs k.body + 1) env t (linit lk t) (init_thread k t)
Proof
  rw[lower_kh_def, LET_THM] >> irule lrel_intro >> rw[linit_def, init_thread_def] >>
  qexists_tac `sregs k.body + 1 + stemps k.body` >> simp[] >> irule frel_tail >> simp[] >>
  irule ftail_run >> simp[iters_def, ftail_nil] >> metis_tac[]
QED

Theorem lower_init:
  lower_k k (LENGTH env.handles) = SOME lk /\ env.wsize = k.shared ==>
  lrel (sregs k.body + 1) env t (linit lk t) (init_thread k t)
Proof
  rw[lower_k_def] >> irule lower_init_h >> metis_tac[]
QED

(* ---- The IR as a backend ---- *)

(* The lowered kernel computes FahrGPU's dispatch: for a dispatch that keeps the rules and fits 32-bit words, every interleaving of the
   IR's threads never does an undefined step, and every one that cannot go on has finished every thread and leaves exactly the
   buffers dispatch gives. *)
Theorem lower_correct:
  lower_kh hw k (LENGTH handles) = SOME lk /\ env = denv k bufs handles bounds ngroups gs /\ fits_ir env /\
  dispatch_ok k bufs handles bounds ngroups gs /\ n = ngroups * gs /\
  ta0 = <| ls := linit lk ; nb := K 0 ; m := buf_mem bufs |> /\
  valid (lstep (lenv_of env)) n gs ta0 sched ==>
  (!t. t < n ==> ~((exec (lstep (lenv_of env)) ta0 sched).ls t).ub) /\
  (terminal (lstep (lenv_of env)) n gs (exec (lstep (lenv_of env)) ta0 sched) ==>
   (!t. t < n ==> lstep (lenv_of env) ((exec (lstep (lenv_of env)) ta0 sched).ls t) = ADone) /\
   write_back (exec (lstep (lenv_of env)) ta0 sched).m bufs = dispatch k bufs handles bounds ngroups gs)
Proof
  strip_tac >>
  qabbrev_tac `cb = sregs k.body + 1` >>
  `env.handles = handles /\ env.wsize = k.shared` by simp[denv_def] >>
  `lsim (kstep env) (lstep (lenv_of env)) (lrel cb env)` by (irule lower_lsim >> simp[]) >>
  qabbrev_tac `R = \t a b. ?b0. lrel cb env t a b0 /\ norm (kstep env) b0 b` >>
  `sim (kstep env) (lstep (lenv_of env)) R` by (simp[Abbr `R`] >> irule lsim_sim >> metis_tac[kstep_ranked]) >>
  `!t. lrel cb env t (linit lk t) (init_thread k t)` by (rw[Abbr `cb`] >> irule lower_init_h >> simp[] >> metis_tac[]) >>
  `!t. ?b. norm (kstep env) (init_thread k t) b /\ R t (linit lk t) b`
    by (rw[Abbr `R`] >> `?b. norm (kstep env) (init_thread k t) b` by metis_tac[norm_exists, kstep_ranked] >>
        qexists_tac `b` >> simp[] >> qexists_tac `init_thread k t` >> simp[]) >>
  `srel R n ta0 <| ls := \t. @b. norm (kstep env) (init_thread k t) b /\ R t (linit lk t) b ;
                   nb := K 0 ; m := buf_mem bufs |>`
    by (rw[srel_def] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`lstep (lenv_of env)`, `ta0`, `kstep env`, `sched`,
                   `<| ls := \t. @b. norm (kstep env) (init_thread k t) b /\ R t (linit lk t) b ; nb := K 0 ;
                       m := buf_mem bufs |>`, `n`, `gs`, `R`]
        mp_tac (GEN_ALL (INST_TYPE [alpha |-> mk_vartype "'z", beta |-> mk_vartype "'y"] sim_reach)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then drule >> simp[Abbr `R`, lrel_def] >> metis_tac[]) >>
  strip_tac >>
  qspecl_then [`lstep (lenv_of env)`, `linit lk`, `ta0`, `sched`, `ngroups`, `n`, `k`, `handles`, `gs`, `env`, `bufs`,
               `bounds`, `R`]
    mp_tac (GEN_ALL (INST_TYPE [alpha |-> mk_vartype "'z"] sim_dispatch)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> first_assum (qspec_then `t` ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

(* ---- No kernel is refused ---- *)

Theorem ops_total:
  (soft_un op = NONE ==> ?z. lower_un op x = SOME z) /\ (soft_bin hw bop = NONE ==> ?z. lower_bin bop x y = SOME z)
Proof
  conj_tac >- (Cases_on `op` >> simp[soft_un_def, lower_un_def]) >>
  Cases_on `bop` >> simp[soft_bin_def, lower_bin_def]
QED

Theorem soft_bin_some:
  IS_SOME (soft_bin hw op) <=> IS_SOME (soft_bin F op)
Proof
  Cases_on `op` >> rw[soft_bin_def]
QED

Theorem lower_e_total:
  !e t. eregs e < rb /\ (efl e <> 0 ==> t + efl e + 10 <= cb) ==> ?p x. lower_e hw rb cb t e = SOME (p, x, t + efl e)
Proof
  Induct >> TRY (simp[lower_e_def, eregs_def, efl_def] >> NO_TAC)
  >- (rpt gen_tac >> Cases_on `soft_un u` >> asm_simp_tac std_ss [eregs_def, efl_def, lower_e_def, optionTheory.IS_SOME_DEF] >> strip_tac >>
      `?p x. lower_e hw rb cb t e = SOME (p, x, t + efl e)` by (first_x_assum irule >> simp[] >> fs[]) >> simp[] >> metis_tac[ops_total])
  >> rpt gen_tac >> `IS_SOME (soft_bin F b) <=> IS_SOME (soft_bin hw b)` by (once_rewrite_tac[soft_bin_some] >> REFL_TAC) >>
  Cases_on `soft_bin hw b` >> asm_simp_tac std_ss [eregs_def, efl_def, lower_e_def, optionTheory.IS_SOME_DEF] >> strip_tac >>
  `eregs e < rb /\ eregs e' < rb` by fs[] >>
  `?p x. lower_e hw rb cb t e = SOME (p, x, t + efl e)` by (first_x_assum irule >> asm_rewrite_tac[] >> decide_tac) >>
  `?p2 x2. lower_e hw rb cb (t + efl e) e' = SOME (p2, x2, t + efl e + efl e')`
    by (first_x_assum irule >> asm_rewrite_tac[] >> decide_tac) >> simp[] >> metis_tac[ops_total]
QED

Theorem lower_e1_total[local]:
  eregs e < rb /\ rb + tmps (efl e) <= cb ==> ?p x t. lower_e hw rb cb rb e = SOME (p, x, t)
Proof
  rw[tmps_def] >> metis_tac[lower_e_total, ADD_ASSOC]
QED

Theorem lower_e2_total[local]:
  eregs e1 < rb /\ eregs e2 < rb /\ rb + tmps (efl e1 + efl e2) <= cb ==> ?p x v. lower_e2 hw rb cb e1 e2 = SOME (p, x, v)
Proof
  rewrite_tac[tmps_def] >> strip_tac >>
  `(efl e1 <> 0 ==> rb + efl e1 + 10 <= cb) /\ (efl e2 <> 0 ==> rb + efl e1 + efl e2 + 10 <= cb)`
    by (Cases_on `efl e1 + efl e2 = 0` >> fs[]) >>
  `?p x. lower_e hw rb cb rb e1 = SOME (p, x, rb + efl e1)` by (irule lower_e_total >> asm_rewrite_tac[]) >>
  `?p2 x2. lower_e hw rb cb (rb + efl e1) e2 = SOME (p2, x2, rb + efl e1 + efl e2)` by (irule lower_e_total >> asm_rewrite_tac[]) >>
  asm_simp_tac std_ss [lower_e2_def, pairTheory.pair_case_thm, optionTheory.option_case_def]
QED

Theorem lower_s_total:
  !s d. sregs s < rb /\ rb + stemps s <= cb ==> ?ls. lower_s hw rb cb nh ws d s = SOME ls
Proof
  Induct >> rpt strip_tac >> fs[sregs_def, stemps_def] >> simp[lower_s_def]
  >- ((`?p x t. lower_e hw rb cb rb e = SOME (p, x, t)` by metis_tac[lower_e1_total] >> pop_assum strip_assume_tac) >> simp[])
  >- ((`?p x t. lower_e hw rb cb rb e = SOME (p, x, t)` by metis_tac[lower_e1_total] >> pop_assum strip_assume_tac) >> simp[] >> CASE_TAC >> simp[])
  >- (`?p x v. lower_e2 hw rb cb e e0 = SOME (p, x, v)` by (irule lower_e2_total >> simp[]) >> simp[] >> CASE_TAC >> simp[])
  >- (`?p x v. lower_e2 hw rb cb e e0 = SOME (p, x, v)` by (irule lower_e2_total >> simp[]) >> simp[] >> CASE_TAC >> simp[])
  >- (`rb + stemps s <= cb /\ rb + stemps s' <= cb` by fs[MAX_DEF] >> 
      `?a b. lower_s hw rb cb nh ws d s = SOME a /\ lower_s hw rb cb nh ws d s' = SOME b` by metis_tac[] >> simp[])
  >- (`rb + stemps s <= cb /\ rb + stemps s' <= cb /\ rb + tmps (efl e) <= cb` by (fs[MAX_DEF] >> rpt (pop_assum mp_tac) >> rw[]) >>
      (`?p x t. lower_e hw rb cb rb e = SOME (p, x, t)` by metis_tac[lower_e1_total] >> pop_assum strip_assume_tac) >> simp[] >>
      `?a b. lower_s hw rb cb nh ws d s = SOME a /\ lower_s hw rb cb nh ws d s' = SOME b` by metis_tac[] >> simp[])
  >> qpat_x_assum `!d. _` (qspec_then `d + 1` strip_assume_tac) >> simp[]
QED

(* Every kernel lowers, floats and all. *)
Theorem lower_total:
  ?lk. lower_kh hw k nh = SOME lk
Proof
  rw[lower_kh_def, LET_THM] >> irule lower_s_total >> simp[]
QED
