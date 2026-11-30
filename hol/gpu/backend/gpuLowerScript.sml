(* From FahrGPU to the lowered IR, and its proof: done once, for every backend.

   The lowering writes out the rows of "What exactness costs on a GPU" that are about integers and memory:
   - a shift masks its amount with 31;
   - a division or remainder chooses a divisor of 1 where FahrGPU defines the result, and selects that result;
   - a load, store or atomic compares its index with the buffer's length, or the workgroup memory's size, and does its access only
     inside, a load reading 0 outside; one on a buffer the dispatch does not bind is a constant;
   - global_id is group_id * group_size + local_id;
   - a loop is a counted loop over a variable of its own, one per depth of nesting, above every register, that copies its count into
     the loop's register at the start of each pass.
   Floats are refused for now (NONE): their rows come with the float targets.

   `lower_lsim` is the proof: each IR thread runs in lockstep with a FahrGPU thread, the guards' steps matched by nothing. With
   `sim_dispatch` it says that every finished interleaving of the lowered kernel leaves the buffers `dispatch` gives, and no thread
   ever does an undefined step. *)
Theory gpuLower
Ancestors
  gpuMachine gpuSched gpuBackend gpuLir words arithmetic list relation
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

(* cb is the first variable above every register. *)
Definition lower_e_def:
  lower_e cb (Const w) = SOME (LConst w) /\
  lower_e cb (Reg r) = (if r < cb then SOME (LVar r) else NONE) /\
  lower_e cb GlobalId = SOME (LBin LAdd (LBin LMul LGroupId LGroupSize) LLocalId) /\
  lower_e cb LocalId = SOME LLocalId /\
  lower_e cb GroupId = SOME LGroupId /\
  lower_e cb GroupSize = SOME LGroupSize /\
  lower_e cb NumGroups = SOME LNumGroups /\
  lower_e cb (Un op e) = OPTION_BIND (lower_e cb e) (lower_un op) /\
  lower_e cb (Bin op e1 e2) =
    (case (lower_e cb e1, lower_e cb e2) of (SOME x, SOME y) => lower_bin op x y | _ => NONE)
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
  lower_s cb nh ws d Skip = SOME LSkip /\
  lower_s cb nh ws d (Set r e) = (if r < cb then OPTION_MAP (LSet r) (lower_e cb e) else NONE) /\
  lower_s cb nh ws d (Load r sp e) =
    (if r < cb then
       case lower_e cb e of
         NONE => NONE
       | SOME x => (case lspace_of nh sp of
                      NONE => SOME (LSet r (LConst 0w))
                    | SOME lsp => SOME (LIf (inside ws lsp x) (LLoad r lsp x) (LSet r (LConst 0w))))
     else NONE) /\
  lower_s cb nh ws d (Store sp e1 e2) =
    (case (lower_e cb e1, lower_e cb e2) of
       (SOME x, SOME v) => (case lspace_of nh sp of
                              NONE => SOME LSkip
                            | SOME lsp => SOME (LIf (inside ws lsp x) (LStore lsp x v) LSkip))
     | _ => NONE) /\
  lower_s cb nh ws d (Atomic op sp e1 e2) =
    (case (lower_e cb e1, lower_e cb e2) of
       (SOME x, SOME v) => (case lspace_of nh sp of
                              NONE => SOME LSkip
                            | SOME lsp => SOME (LIf (inside ws lsp x) (LAtomic op lsp x v) LSkip))
     | _ => NONE) /\
  lower_s cb nh ws d Barrier = SOME LBarrier /\
  lower_s cb nh ws d (Seq s1 s2) =
    (case (lower_s cb nh ws d s1, lower_s cb nh ws d s2) of (SOME a, SOME b) => SOME (LSeq a b) | _ => NONE) /\
  lower_s cb nh ws d (If e s1 s2) =
    (case (lower_e cb e, lower_s cb nh ws d s1, lower_s cb nh ws d s2) of
       (SOME x, SOME a, SOME b) => SOME (LIf x a b)
     | _ => NONE) /\
  lower_s cb nh ws d (Loop r k s) =
    (if r < cb then
       OPTION_MAP (\b. LFor (cb + d) (LBound k) (LSeq (LSet r (LVar (cb + d))) b)) (lower_s cb nh ws (d + 1) s)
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

(* The lowering of a kernel for a dispatch that binds nh buffers. *)
Definition lower_k_def:
  lower_k k nh =
    OPTION_MAP (\b. <| lbody := b ; lshared := k.shared |>) (lower_s (sregs k.body + 1) nh k.shared 0 k.body)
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

Theorem b2w_ne0[local]:
  (b2w b <> 0w) = b
Proof
  rw[b2w_def]
QED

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

Theorem lower_e_correct:
  !e x. lower_e cb e = SOME x /\ (!r. r < cb ==> th.vars r = b.regs r) /\ th.ltid = b.tid /\
        ienv = lenv_of env /\ 0 < env.gs ==>
        leval ienv th x = SOME (eval env b e)
Proof
  Induct >> rpt gen_tac >> strip_tac >> fs[lower_e_def] >> rw[] >>
  TRY (rw[leval_def, lbin_def, eval_def, lenv_of_def] >> NO_TAC)
  >- (rw[leval_def, lbin_def, eval_def, lenv_of_def, word_mul_n2w, word_add_n2w] >>
      `env.gs * (b.tid DIV env.gs) + b.tid MOD env.gs = b.tid` by
        (qspec_then `env.gs` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `b.tid` mp_tac) >> simp[]) >>
      simp[])
  >- (res_tac >> Cases_on `u` >> fs[lower_un_def] >> rw[leval_def, lun_def, unop_def, eval_def])
  >> Cases_on `lower_e cb e` >> Cases_on `lower_e cb e'` >> fs[] >> res_tac >> rw[eval_def] >>
  irule lower_bin_correct >> qexistsl_tac [`x'`, `x''`] >> asm_rewrite_tac[]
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
  ftail cb nh ws vars [] []
[~run:]
  lower_s cb nh ws (iters c) s = SOME ls /\ ftail cb nh ws vars lc c ==>
  ftail cb nh ws vars (LRun ls :: lc) (Run s :: c)
[~iter:]
  r < cb /\ lower_s cb nh ws (iters c + 1) s = SOME ls /\ vars (cb + iters c) = n2w i /\ i <= n /\ n < 4294967296 /\
  ftail cb nh ws vars lc c ==>
  ftail cb nh ws vars (LIter (cb + iters c) (n2w n) (LSeq (LSet r (LVar (cb + iters c))) ls) :: lc) (Iter r i n s :: c)
[~next:]
  r < cb /\ lower_s cb nh ws (iters c + 1) s = SOME ls /\ 0 < i /\ vars (cb + iters c) = n2w (i - 1) /\ i <= n /\
  n < 4294967296 /\ ftail cb nh ws vars lc c ==>
  ftail cb nh ws vars (LNext (cb + iters c) (n2w n) (LSeq (LSet r (LVar (cb + iters c))) ls) :: lc) (Iter r i n s :: c)
End

(* Whether an access is inside, as the IR thread sees it. *)
Definition inr_def:
  inr ienv th lsp x <=> ?i. leval ienv th x = SOME i /\ IS_SOME (lres ienv th lsp (w2n i))
End

(* The whole frame list: a tail, or a head halfway through a guard or a loop's pass, then a tail. *)
Definition frel_def:
  frel cb nh ienv th lc c <=>
    ftail cb nh ienv.lwsize th.vars lc c \/
    (?r sp e x lsp lc' c'. lc = LRun (LLoad r lsp x) :: lc' /\ c = Run (Load r sp e) :: c' /\
       r < cb /\ lower_e cb e = SOME x /\ lspace_of nh sp = SOME lsp /\ inr ienv th lsp x /\
       ftail cb nh ienv.lwsize th.vars lc' c') \/
    (?r sp e x lsp lc' c'. lc = LRun (LSet r (LConst 0w)) :: lc' /\ c = Run (Load r sp e) :: c' /\
       r < cb /\ lower_e cb e = SOME x /\ lspace_of nh sp = SOME lsp /\ ~inr ienv th lsp x /\
       ftail cb nh ienv.lwsize th.vars lc' c') \/
    (?sp e1 e2 x v lsp lc' c'. lc = LRun (LStore lsp x v) :: lc' /\ c = Run (Store sp e1 e2) :: c' /\
       lower_e cb e1 = SOME x /\ lower_e cb e2 = SOME v /\ lspace_of nh sp = SOME lsp /\ inr ienv th lsp x /\
       ftail cb nh ienv.lwsize th.vars lc' c') \/
    (?sp e1 e2 x v lsp lc' c'. lc = LRun LSkip :: lc' /\ c = Run (Store sp e1 e2) :: c' /\
       lower_e cb e1 = SOME x /\ lower_e cb e2 = SOME v /\ lspace_of nh sp = SOME lsp /\ ~inr ienv th lsp x /\
       ftail cb nh ienv.lwsize th.vars lc' c') \/
    (?op sp e1 e2 x v lsp lc' c'. lc = LRun (LAtomic op lsp x v) :: lc' /\ c = Run (Atomic op sp e1 e2) :: c' /\
       lower_e cb e1 = SOME x /\ lower_e cb e2 = SOME v /\ lspace_of nh sp = SOME lsp /\ inr ienv th lsp x /\
       ftail cb nh ienv.lwsize th.vars lc' c') \/
    (?op sp e1 e2 x v lsp lc' c'. lc = LRun LSkip :: lc' /\ c = Run (Atomic op sp e1 e2) :: c' /\
       lower_e cb e1 = SOME x /\ lower_e cb e2 = SOME v /\ lspace_of nh sp = SOME lsp /\ ~inr ienv th lsp x /\
       ftail cb nh ienv.lwsize th.vars lc' c') \/
    (?r i n s ls lc' c'. lc = LRun (LSeq (LSet r (LVar (cb + iters c'))) ls) ::
                              LNext (cb + iters c') (n2w n) (LSeq (LSet r (LVar (cb + iters c'))) ls) :: lc' /\
       c = Iter r i n s :: c' /\ r < cb /\ lower_s cb nh ienv.lwsize (iters c' + 1) s = SOME ls /\
       th.vars (cb + iters c') = n2w i /\ i < n /\ n < 4294967296 /\ ftail cb nh ienv.lwsize th.vars lc' c') \/
    (?r i n s ls lc' c'. lc = LRun (LSet r (LVar (cb + iters c'))) :: LRun ls ::
                              LNext (cb + iters c') (n2w n) (LSeq (LSet r (LVar (cb + iters c'))) ls) :: lc' /\
       c = Iter r i n s :: c' /\ r < cb /\ lower_s cb nh ienv.lwsize (iters c' + 1) s = SOME ls /\
       th.vars (cb + iters c') = n2w i /\ i < n /\ n < 4294967296 /\ ftail cb nh ienv.lwsize th.vars lc' c')
End

Definition lrel_def:
  lrel cb env (t : num) th b <=>
    ~th.ub /\ th.ltid = b.tid /\ (!r. r < cb ==> th.vars r = b.regs r) /\
    frel cb (LENGTH env.handles) (lenv_of env) th th.lcont b.cont
End

(* A tail stays a tail when variables change that are neither its loops' counters. *)
Theorem ftail_vars:
  !lc c. ftail cb nh ws vars lc c ==>
         !vars'. (!d. d < iters c ==> vars' (cb + d) = vars (cb + d)) ==> ftail cb nh ws vars' lc c
Proof
  Induct_on `ftail` >> rw[iters_def] >> simp[Once ftail_cases] >> fs[iters_def] >>
  first_x_assum irule >> rw[]
QED

Theorem setvar_reg_ftail:
  ftail cb nh ws vs lc c /\ r < cb ==>
  (!th'. th'.vars = vs ==> ftail cb nh ws (setvar r v th').vars lc c) /\ ftail cb nh ws ((r =+ v) vs) lc c
Proof
  strip_tac >> `ftail cb nh ws ((r =+ v) vs) lc c`
    by (irule ftail_vars >> qexists_tac `vs` >> rw[combinTheory.APPLY_UPDATE_THM]) >>
  rw[setvar_def]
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

Theorem inr_thread[simp]:
  inr env (th with lcont := c) lsp x = inr env th lsp x
Proof
  rw[inr_def]
QED

Theorem w2n_lt[local]:
  i < 4294967296 /\ n < 4294967296 ==> (n2w i <+ (n2w n : word32) <=> i < n)
Proof
  rw[WORD_LO]
QED

(* A guarded access: the guard's word is whether the access is inside, as FahrGPU resolves it. The names are those the case split
   of lower_tail gives. *)
val guard_tac =
  irule lmatch_stutter >> simp[lstep_def] >>
  `leval (lenv_of env) a (inside env.wsize lsp x) = SOME (b2w (IS_SOME (resolve env b0 s' (w2n (eval env b0 e)))))`
    by (irule inside_eval >> simp[] >> metis_tac[]) >>
  simp[b2w_ne0, lrel_def, frel_def] >>
  `leval (lenv_of env) a x = SOME (eval env b0 e)` by res_tac >>
  `lres (lenv_of env) a lsp (w2n (eval env b0 e)) = resolve env b0 s' (w2n (eval env b0 e))`
    by (irule lres_resolve >> simp[]) >>
  `inr (lenv_of env) a lsp x <=> IS_SOME (resolve env b0 s' (w2n (eval env b0 e)))` by simp[inr_def] >>
  Cases_on `IS_SOME (resolve env b0 s' (w2n (eval env b0 e)))` >> fs[];

(* The tail case: a statement lowered at its depth, or a loop at its test or its increment. *)
Theorem lower_tail:
  fits_ir env /\ lrel cb env t a b0 /\ ftail cb (LENGTH env.handles) env.wsize a.vars a.lcont b0.cont ==>
  lmatch (kstep env) (lstep (lenv_of env)) (lrel cb env) t a b0
Proof
  strip_tac >> `0 < env.gs` by fs[fits_ir_def] >>
  `(lenv_of env).lwsize = env.wsize /\ (lenv_of env).lhandles = env.handles` by simp[lenv_of_def] >>
  `~a.ub /\ a.ltid = b0.tid /\ !r. r < cb ==> a.vars r = b0.regs r` by fs[lrel_def] >>
  `!e x. lower_e cb e = SOME x ==> leval (lenv_of env) a x = SOME (eval env b0 e)`
    by (rpt strip_tac >> irule lower_e_correct >> asm_rewrite_tac[] >> qexists_tac `cb` >> asm_rewrite_tac[]) >>
  qpat_x_assum `ftail _ _ _ _ _ _` mp_tac >> simp[Once ftail_cases] >> strip_tac
  >- ((* both finished *)
      irule lmatch_done >> simp[lstep_def, kstep_def])
  >- ((* a statement *)
      Cases_on `s` >> fs[lower_s_def, AllCaseEqs()] >> rw[]
      >- (irule lmatch_local >> simp[lstep_def, kstep_def, lrel_def, frel_def])
      >- (irule lmatch_local >> simp[lstep_def, kstep_def, lrel_def, frel_def] >> res_tac >>
          simp[setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >> disj1_tac >> metis_tac[setvar_reg_ftail])
      >- ((* load from a buffer not bound *)
          irule lmatch_local >> simp[lstep_def, kstep_def, resolve_none] >>
          simp[lrel_def, frel_def, setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >> simp[leval_def] >>
          conj_tac >- rw[combinTheory.APPLY_UPDATE_THM] >> disj1_tac >> metis_tac[setvar_reg_ftail])
      >- ((* load: the guard *) guard_tac)
      >- ((* store to a buffer not bound *)
          irule lmatch_local >> simp[lstep_def, kstep_def, resolve_none, lrel_def, frel_def])
      >- ((* store: the guard *) guard_tac)
      >- ((* atomic on a buffer not bound *)
          irule lmatch_local >> simp[lstep_def, kstep_def, resolve_none, lrel_def, frel_def])
      >- ((* atomic: the guard *) guard_tac)
      >- ((* barrier *)
          irule lmatch_bar >> simp[lstep_def, kstep_def, lrel_def, frel_def])
      >- ((* seq *)
          irule lmatch_local >> simp[lstep_def, kstep_def, lrel_def, frel_def] >>
          disj1_tac >> irule ftail_run >> simp[iters_def] >> irule ftail_run >> simp[])
      >- ((* if *)
          irule lmatch_local >> simp[lstep_def, kstep_def, lrel_def, frel_def] >> res_tac >> simp[] >>
          disj1_tac >> irule ftail_run >> rw[])
      >> (* loop *)
      irule lmatch_local >> simp[lstep_def, kstep_def, leval_def, lenv_of_def] >>
      simp[lrel_def, frel_def, setvar_def, combinTheory.APPLY_UPDATE_THM, lenv_of_def] >>
      `bound env n < 4294967296` by fs[fits_ir_def] >>
      `ftail cb (LENGTH env.handles) env.wsize ((cb + iters c =+ 0w) a.vars) lc c`
        by (irule ftail_vars >> qexists_tac `a.vars` >> rw[combinTheory.APPLY_UPDATE_THM]) >>
      irule ftail_iter >> simp[combinTheory.APPLY_UPDATE_THM])
  >- ((* a loop's test *)
      `i < 4294967296` by fs[] >> Cases_on `i < n`
      >- (irule lmatch_stutter >> simp[lstep_def, w2n_lt] >> simp[lrel_def, frel_def])
      >> `i = n` by fs[] >> rw[] >>
      irule lmatch_local >> simp[lstep_def, kstep_def, lrel_def, frel_def, w2n_lt])
  >> (* a loop's increment *)
  irule lmatch_stutter >> simp[lstep_def, lrel_def, frel_def, setvar_def, combinTheory.APPLY_UPDATE_THM] >>
  irule ftail_iter >> simp[combinTheory.APPLY_UPDATE_THM, word_add_n2w] >>
  irule ftail_vars >> qexists_tac `a.vars` >> rw[combinTheory.APPLY_UPDATE_THM]
QED

(* A store or an atomic whose guard has been passed: inside, it is the same update; outside, a skip. *)
val access_facts =
  `leval (lenv_of env) a x = SOME (eval env b0 e1)` by res_tac >>
  `lres (lenv_of env) a lsp (w2n (eval env b0 e1)) = resolve env b0 sp (w2n (eval env b0 e1))`
    by (irule lres_resolve >> simp[]);
val access_in_tac = access_facts >>
  `?l. resolve env b0 sp (w2n (eval env b0 e1)) = SOME l`
    by (fs[inr_def] >> Cases_on `resolve env b0 sp (w2n (eval env b0 e1))` >> fs[]) >>
  irule lmatch_update >> simp[lstep_def, kstep_def] >> res_tac >> simp[lrel_def, frel_def];
val access_out_tac = access_facts >>
  `resolve env b0 sp (w2n (eval env b0 e1)) = NONE`
    by (fs[inr_def] >> Cases_on `resolve env b0 sp (w2n (eval env b0 e1))` >> fs[]) >>
  irule lmatch_local >> simp[lstep_def, kstep_def] >> res_tac >> simp[lrel_def, frel_def];

(* The head cases: halfway through a guard, or through the start of a loop's pass. *)
Theorem lower_lsim:
  fits_ir env /\ ienv = lenv_of env ==> lsim (kstep env) (lstep ienv) (lrel cb env)
Proof
  rw[] >> irule lsim_intro >> rw[] >>
  `0 < env.gs` by fs[fits_ir_def] >>
  `(lenv_of env).lwsize = env.wsize /\ (lenv_of env).lhandles = env.handles` by simp[lenv_of_def] >>
  `~a.ub /\ a.ltid = b0.tid /\ (!r. r < cb ==> a.vars r = b0.regs r) /\
   frel cb (LENGTH env.handles) (lenv_of env) a a.lcont b0.cont` by fs[lrel_def] >>
  `!e x. lower_e cb e = SOME x ==> leval (lenv_of env) a x = SOME (eval env b0 e)`
    by (rpt strip_tac >> irule lower_e_correct >> asm_rewrite_tac[] >> qexists_tac `cb` >> asm_rewrite_tac[]) >>
  qpat_x_assum `frel _ _ _ _ _ _` mp_tac >> simp[frel_def] >> strip_tac
  >- (irule lower_tail >> fs[])
  >- ((* load, inside *)
      `leval (lenv_of env) a x = SOME (eval env b0 e)` by res_tac >>
      `lres (lenv_of env) a lsp (w2n (eval env b0 e)) = resolve env b0 sp (w2n (eval env b0 e))`
        by (irule lres_resolve >> simp[]) >>
      `?l. resolve env b0 sp (w2n (eval env b0 e)) = SOME l`
        by (fs[inr_def] >> Cases_on `resolve env b0 sp (w2n (eval env b0 e))` >> fs[]) >>
      irule lmatch_read >> simp[lstep_def, kstep_def] >>
      simp[lrel_def, frel_def, setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >>
      rpt strip_tac >> TRY (rw[] >> NO_TAC) >> disj1_tac >> metis_tac[setvar_reg_ftail])
  >- ((* load, outside *)
      `leval (lenv_of env) a x = SOME (eval env b0 e)` by res_tac >>
      `lres (lenv_of env) a lsp (w2n (eval env b0 e)) = resolve env b0 sp (w2n (eval env b0 e))`
        by (irule lres_resolve >> simp[]) >>
      `resolve env b0 sp (w2n (eval env b0 e)) = NONE`
        by (fs[inr_def] >> Cases_on `resolve env b0 sp (w2n (eval env b0 e))` >> fs[]) >>
      irule lmatch_local >> simp[lstep_def, kstep_def, leval_def] >>
      simp[lrel_def, frel_def, setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >>
      rpt strip_tac >> TRY (rw[] >> NO_TAC) >> disj1_tac >> metis_tac[setvar_reg_ftail])
  >- ((* store, inside *) access_in_tac)
  >- ((* store, outside *) access_out_tac)
  >- ((* atomic, inside *) access_in_tac)
  >- ((* atomic, outside *) access_out_tac)
  >- ((* a pass begins: its block *)
      irule lmatch_stutter >> simp[lstep_def, lrel_def, frel_def])
  >> (* a pass begins: the count into the loop's register *)
  `cb + iters c' <> r` by simp[] >>
  irule lmatch_local >> simp[lstep_def, kstep_def, leval_def] >>
  simp[lrel_def, frel_def, setvar_def, setreg_def, combinTheory.APPLY_UPDATE_THM] >>
  disj1_tac >> irule ftail_run >> simp[iters_def] >>
  irule ftail_next >> simp[combinTheory.APPLY_UPDATE_THM] >> metis_tac[setvar_reg_ftail]
QED

Theorem lower_init:
  lower_k k (LENGTH env.handles) = SOME lk /\ env.wsize = k.shared ==>
  lrel (sregs k.body + 1) env t (linit lk t) (init_thread k t)
Proof
  rw[lower_k_def, lrel_def, linit_def, init_thread_def, frel_def] >>
  simp[Once ftail_cases, iters_def, lenv_of_def] >> simp[Once ftail_cases]
QED

(* ---- The IR as a backend ---- *)

(* The lowered kernel computes FahrGPU's dispatch: for a dispatch that keeps the rules and fits 32-bit words, every interleaving of the
   IR's threads never does an undefined step, and every one that cannot go on has finished every thread and leaves exactly the
   buffers dispatch gives. *)
Theorem lower_correct:
  lower_k k (LENGTH handles) = SOME lk /\ env = denv k bufs handles bounds ngroups gs /\ fits_ir env /\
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
  `!t. lrel cb env t (linit lk t) (init_thread k t)` by (rw[Abbr `cb`] >> irule lower_init >> simp[]) >>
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
