(* The loader, gpuload.pnk: a kernel's words decoded (dkernel), and load proved to build the decoded kernel's tree as the
   interpreter's proofs assume it (stmt_at), with the registers it names and the frames it needs, or to refuse words that do not
   decode; and prep proved to write the control block's cells from the loaded kernel (prep_mem), or to refuse a dispatch that does
   not fit. *)
Theory gpuLoad
Ancestors
  panSem panLang gpuMachine gpuRep gpuLoadProg
Libs
  preamble wordsLib gpuTacsLib proofManagerLib

(* ---- The format ---- *)

(* A space's word: 0 the workgroup memory, b + 1 the dispatch's buffer b. *)
Definition dsp_def:
  dsp (w : word32) = if w = 0w then Shared else Buf (w2n w - 1)
End

(* The expression at the front of ws, and the words after it; NONE if there is none. n is fuel, LENGTH ws enough. *)
Definition dexp_def:
  dexp 0 (ws : word32 list) = NONE /\
  dexp (SUC n) ws =
    case ws of
      [] => NONE
    | t :: r =>
      if t = 0w then (case r of x :: r' => SOME (Const x, r') | [] => NONE)
      else if t = 1w then (case r of x :: r' => SOME (Reg (w2n x), r') | [] => NONE)
      else if t = 2w then SOME (GlobalId, r)
      else if t = 3w then SOME (LocalId, r)
      else if t = 4w then SOME (GroupId, r)
      else if t = 5w then SOME (GroupSize, r)
      else if t = 6w then SOME (NumGroups, r)
      else if t = 7w then
        (case r of
           x :: r' =>
             if w2n x < 9 then
               (case dexp n r' of SOME (e, r1) => SOME (Un (num2unop (w2n x)) e, r1) | NONE => NONE)
             else NONE
         | [] => NONE)
      else if t = 8w then
        (case r of
           x :: r' =>
             if w2n x < 26 then
               (case dexp n r' of
                  SOME (e1, r1) => (case dexp n r1 of SOME (e2, r2) => SOME (Bin (num2binop (w2n x)) e1 e2, r2) | NONE => NONE)
                | NONE => NONE)
             else NONE
         | [] => NONE)
      else NONE
End

(* The statement at the front of ws, inside an if when f: a barrier there is refused. *)
Definition dstmt_def:
  dstmt 0 (f : bool) (ws : word32 list) = NONE /\
  dstmt (SUC n) f ws =
    case ws of
      [] => NONE
    | t :: r =>
      if t = 0w then SOME (Skip, r)
      else if t = 5w then (if f then NONE else SOME (Barrier, r))
      else if t = 1w then
        (case r of
           x :: r' => (case dexp n r' of SOME (e, r1) => SOME (Set (w2n x) e, r1) | NONE => NONE)
         | [] => NONE)
      else if t = 2w then
        (case r of
           x :: y :: r' => (case dexp n r' of SOME (e, r1) => SOME (Load (w2n x) (dsp y) e, r1) | NONE => NONE)
         | _ => NONE)
      else if t = 3w then
        (case r of
           y :: r' =>
             (case dexp n r' of
                SOME (e1, r1) => (case dexp n r1 of SOME (e2, r2) => SOME (Store (dsp y) e1 e2, r2) | NONE => NONE)
              | NONE => NONE)
         | [] => NONE)
      else if t = 4w then
        (case r of
           x :: y :: r' =>
             if w2n x < 8 then
               (case dexp n r' of
                  SOME (e1, r1) =>
                    (case dexp n r1 of SOME (e2, r2) => SOME (Atomic (num2aop (w2n x)) (dsp y) e1 e2, r2) | NONE => NONE)
                | NONE => NONE)
             else NONE
         | _ => NONE)
      else if t = 6w then
        (case dstmt n f r of
           SOME (s1, r1) => (case dstmt n f r1 of SOME (s2, r2) => SOME (Seq s1 s2, r2) | NONE => NONE)
         | NONE => NONE)
      else if t = 7w then
        (case dexp n r of
           SOME (e, r1) =>
             (case dstmt n T r1 of
                SOME (s1, r2) => (case dstmt n T r2 of SOME (s2, r3) => SOME (If e s1 s2, r3) | NONE => NONE)
              | NONE => NONE)
         | NONE => NONE)
      else if t = 8w then
        (case r of
           x :: y :: r' => (case dstmt n f r' of SOME (s, r1) => SOME (Loop (w2n x) (w2n y) s, r1) | NONE => NONE)
         | _ => NONE)
      else NONE
End

(* A kernel's words: the size of its workgroup memory, then its body, and nothing after. *)
Definition dkernel_def:
  dkernel (ws : word32 list) =
    case ws of
      [] => NONE
    | sh :: b => (case dstmt (LENGTH b) F b of SOME (s, []) => SOME <| body := s ; shared := w2n sh |> | _ => NONE)
End

(* The cells a node and its children take, and one more than the highest register named (0 if none). *)
Definition ecells_def:
  ecells (Un op e) = ecells e + 3 /\
  ecells (Bin op e1 e2) = ecells e1 + ecells e2 + 4 /\
  ecells (Const w) = (2 : num) /\ ecells (Reg r) = 2 /\
  ecells _ = 1
End

Definition scells_def:
  scells (Set r e) = ecells e + (3 : num) /\
  scells (Load r sp e) = ecells e + 4 /\
  scells (Store sp e1 e2) = ecells e1 + ecells e2 + 4 /\
  scells (Atomic op sp e1 e2) = ecells e1 + ecells e2 + 5 /\
  scells (Seq s1 s2) = scells s1 + scells s2 + 3 /\
  scells (If e s1 s2) = ecells e + scells s1 + scells s2 + 4 /\
  scells (Loop r b s) = scells s + 4 /\
  scells _ = 1
End

Definition enr_def:
  enr (Reg r) = r + 1 /\
  enr (Un op e) = enr e /\
  enr (Bin op e1 e2) = MAX (enr e1) (enr e2) /\
  enr _ = 0
End

Definition snr_def:
  snr (Set r e) = MAX (r + 1) (enr e) /\
  snr (Load r sp e) = MAX (r + 1) (enr e) /\
  snr (Store sp e1 e2) = MAX (enr e1) (enr e2) /\
  snr (Atomic op sp e1 e2) = MAX (enr e1) (enr e2) /\
  snr (Seq s1 s2) = MAX (snr s1) (snr s2) /\
  snr (If e s1 s2) = MAX (enr e) (MAX (snr s1) (snr s2)) /\
  snr (Loop r b s) = MAX (r + 1) (snr s) /\
  snr _ = 0
End

(* ---- What a decoded kernel is ---- *)

Theorem dexp_drop:
  !n ws e r. dexp n ws = SOME (e, r) ==> ?k. 0 < k /\ k <= LENGTH ws /\ r = DROP k ws
Proof
  Induct >> simp[dexp_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >> rw[] >> gvs[AllCaseEqs()] >>
  TRY (qexists_tac `1` >> simp[] >> NO_TAC) >> TRY (qexists_tac `2` >> simp[] >> NO_TAC) >>
  res_tac >> gvs[] >>
  TRY (qexists_tac `k + 2` >> simp[DROP_DROP_T] >> NO_TAC) >>
  qexists_tac `k + k' + 2` >> simp[] >> fs[LENGTH_DROP] >> simp[DROP_DROP_T]
QED

Theorem dstmt_drop:
  !n f ws s r. dstmt n f ws = SOME (s, r) ==> ?k. 0 < k /\ k <= LENGTH ws /\ r = DROP k ws
Proof
  Induct >> simp[dstmt_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >> rw[] >> gvs[AllCaseEqs()] >>
  TRY (qexists_tac `1` >> simp[] >> NO_TAC) >>
  imp_res_tac dexp_drop >> res_tac >> gvs[LENGTH_DROP] >>
  TRY (qexists_tac `k + 2` >> simp[DROP_DROP_T] >> NO_TAC) >>
  TRY (qexists_tac `k + 3` >> simp[DROP_DROP_T] >> NO_TAC) >>
  TRY (qexists_tac `k + k' + 2` >> simp[DROP_DROP_T] >> NO_TAC) >>
  TRY (qexists_tac `k + k' + 3` >> simp[DROP_DROP_T] >> NO_TAC) >>
  TRY (qexists_tac `k + k' + 1` >> simp[DROP_DROP_T] >> NO_TAC) >>
  qexists_tac `k + k' + k'' + 1` >> simp[DROP_DROP_T]
QED

Theorem exp_regs_mono:
  !e a b. exp_regs a e /\ a <= b ==> exp_regs b e
Proof
  Induct >> simp[exp_regs_def] >> metis_tac[]
QED

Theorem stmt_ok_mono:
  !s a b. stmt_ok a s /\ a <= b ==> stmt_ok b s
Proof
  Induct >> simp[stmt_ok_def] >> metis_tac[exp_regs_mono, LESS_LESS_EQ_TRANS]
QED

Theorem dexp_ok:
  !n ws e r. dexp n ws = SOME (e, r) ==> exp_regs (enr e) e /\ enr e <= 2 ** 32
Proof
  Induct >> simp[dexp_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >> rw[] >> gvs[AllCaseEqs()] >>
  simp[exp_regs_def, enr_def, un_impl_def, bin_impl_def, unop2num_num2unop, binop2num_num2binop, num2unop_unop2num,
       num2binop_binop2num] >>
  TRY (Q.ISPEC_THEN `x` mp_tac w2n_lt >> simp[] >> NO_TAC) >>
  res_tac >> simp[] >> conj_tac >> irule exp_regs_mono >> metis_tac[MAX_LE, LESS_EQ_REFL]
QED

Theorem dsp_ok:
  sp_ok (dsp y) /\ spc (dsp y) = w2w y
Proof
  rw[dsp_def, sp_ok_def, spc_def, w2w_def] >> Q.ISPEC_THEN `y` mp_tac w2n_lt >> simp[] >>
  Cases_on `w2n y` >> fs[] >> metis_tac[n2w_w2n, w2n_eq_0]
QED

Theorem w2n_32[local]:
  w2n (x:word32) < 4294967296 /\ w2n (x:word32) + 1 <= 4294967296
Proof
  Q.ISPEC_THEN `x` mp_tac w2n_lt >> simp[]
QED

Theorem exp_regs_max[local]:
  exp_regs a e ==> exp_regs (MAX a b) e /\ exp_regs (MAX b a) e
Proof
  rw[] >> irule exp_regs_mono >> qexists_tac `a` >> simp[]
QED

Theorem stmt_ok_max[local]:
  stmt_ok a s ==> stmt_ok (MAX a b) s /\ stmt_ok (MAX b a) s
Proof
  rw[] >> irule stmt_ok_mono >> qexists_tac `a` >> simp[]
QED

(* What the loader takes has its registers below snr, only operations gpuops.pnk has, and no barrier inside an if. *)
Theorem dstmt_ok:
  !n f ws s r. dstmt n f ws = SOME (s, r) ==>
    stmt_ok (snr s) s /\ snr s <= 2 ** 32 /\ kernel_ok_stmt s /\ (f ==> barrier_free s)
Proof
  Induct >> simp[dstmt_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >> rw[] >> gvs[AllCaseEqs()] >>
  imp_res_tac dexp_ok >> res_tac >> fs[] >>
  simp[stmt_ok_def, snr_def, kernel_ok_stmt_def, barrier_free_def, dsp_ok, aop2num_num2aop, num2aop_aop2num, w2n_32] >>
  rpt conj_tac >> fs[w2n_32] >> simp[exp_regs_max, stmt_ok_max]
QED

Theorem dkernel_ok:
  dkernel ws = SOME k ==> stmt_ok (snr k.body) k.body /\ snr k.body <= 2 ** 32 /\ kernel_ok k /\ k.shared < 2 ** 32
Proof
  simp[dkernel_def] >> Cases_on `ws` >> simp[] >> every_case_tac >> rw[] >> simp[kernel_ok_def] >>
  imp_res_tac dstmt_ok >> fs[w2n_32]
QED

(* ---- The loader's block ---- *)

(* Cell i from b. *)
Definition ix_def:
  ix (b : word64) i = b + n2w (8 * i)
End
Definition lgeom_def:
  lgeom dm (L : word64) (wa : word64) (WS : word32 list) cap <=>
    cap < 2 ** 61 /\ w2n L + 8 * cap < 2 ** 64 /\ 0 < w2n L /\ LENGTH WS < 2 ** 61 /\
    (!i. i < cap ==> ix L i IN dm) /\ (!i. i < LENGTH WS ==> ix wa i IN dm) /\
    (!i j. i < LENGTH WS /\ j < cap ==> ix wa i <> ix L j /\ ix L j <> ix wa i)
End
Definition lst_def:
  lst (M : word64 -> 64 word_lab) L wa (WS : word32 list) cap q p nr <=>
    q <= LENGTH WS /\ 8 + p <= cap /\ nr <= 2 ** 32 /\
    (!i. i < LENGTH WS ==> M (ix wa i) = Word (w2w (EL i WS))) /\
    M L = Word (ix wa q) /\ M (ix L 1) = Word (n2w (LENGTH WS - q)) /\
    M (ix L 2) = Word (ix L (8 + p)) /\ M (ix L 3) = Word (n2w (cap - (8 + p))) /\ M (ix L 4) = Word (n2w nr)
End
(* Addresses as ix: a base and a cell index. *)
val ix_lit = prove(``(b + 8w = ix b 1) /\ (b + 16w = ix b 2) /\ (b + 24w = ix b 3) /\ (b + 32w = ix b 4) /\
   (b + 40w = ix b 5) /\ (b + 48w = ix b 6) /\ (b + 56w = ix b 7) /\ (b + 64w = ix b 8) /\ (b + n2w (8 * j) = ix b j) /\
   ix (ix b i) j = ix b (i + j) /\ ix b 0 = b /\ b + ix c j = ix (b + c) j``,
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB, WORD_ADD_0, MULT_CLAUSES] >> EVAL_TAC >> simp[WORD_ADD_ASSOC]);
val ix_inj = prove(``i < 2 ** 61 /\ j < 2 ** 61 ==> (ix b i = ix b j <=> i = j) /\ (ix b i = b <=> i = 0) /\ (b = ix b i <=> i = 0)``,
  strip_tac >> `8 * i < 18446744073709551616 /\ 8 * j < 18446744073709551616` by fs[] >>
  simp[ix_def, WORD_EQ_ADD_LCANCEL, n2w_11] >> rpt conj_tac >>
  TRY (`!a. (b + a = b <=> a = 0w) /\ (b = b + a <=> a = 0w)` by metis_tac[WORD_ADD_INV_0_EQ] >> simp[n2w_11]) >> simp[]);
val lo_n2w = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[word_lo_n2w]);
val ls_n2w = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <=+ (n2w b : word64) <=> a <= b)``, simp[word_ls_n2w]);
val shl3 = prove(``(n2w p << 3) = (n2w (8 * p) : word64)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);
val neg_sub = prove(``b <= a /\ a < 2 ** 64 ==> (-1w * n2w b + n2w a : word64) = n2w (a - b) /\ (n2w a + -1w * n2w b : word64) = n2w (a - b)``,
  strip_tac >> `n2w a + -1w * n2w b = (n2w (a - b) : word64)` by
    (rewrite_tac[GSYM WORD_NEG_MUL, GSYM word_sub_def] >> simp[n2w_sub]) >> metis_tac[WORD_ADD_COMM]);
val ix_nz = prove(``lgeom dm L wa WS cap /\ i < cap ==> ix L i <> 0w``,
  rw[lgeom_def, ix_def] >> Cases_on `L` >> fs[word_add_n2w] >> simp[n2w_11]);
val lss = [ix_lit, ix_inj, lo_n2w, ls_n2w, shl3, neg_sub, flag, APPLY_UPDATE_THM];
val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, mem_store_def, mem_stores_def, flatten_def] @ lss;
val grab_correct = prove(``lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\
  t.locals = FEMPTY |+ («L», ValWord L) |+ («ni», ValWord (n2w ni)) |+ («no», ValWord (n2w no)) /\ ni < 8 /\ no < 8 ==>
  ?M'. evaluate (grab_body, t) =
         (SOME (Return (ValWord (if ni <= LENGTH WS - q /\ no + 8 + p <= cap then ix L (8 + p) else 0w))),
          t with <|locals := FEMPTY; memory := M'|>) /\
       if ni <= LENGTH WS - q /\ no + 8 + p <= cap then
         lst M' L wa WS cap (q + ni) (p + no) nr /\ !x. x <> L /\ x <> ix L 1 /\ x <> ix L 2 /\ x <> ix L 3 ==> M' x = t.memory x
       else M' = t.memory``,
  strip_tac >> fs[lst_def, lgeom_def] >>
  `L IN t.memaddrs /\ ix L 1 IN t.memaddrs /\ ix L 2 IN t.memaddrs /\ ix L 3 IN t.memaddrs /\ ix L 4 IN t.memaddrs`
    by (qpat_x_assum `!i. i < cap ==> ix L i IN _` (fn th => map_every (fn i => mp_tac (Q.SPEC i th)) [`0`, `1`, `2`, `3`, `4`]) >>
        simp[ix_lit]) >>
  `LENGTH WS - q < 2 ** 64 /\ cap - (p + 8) < 2 ** 64 /\ ni < 2 ** 64 /\ no < 2 ** 64` by fs[] >>
  `!i. i < LENGTH WS ==> L <> ix wa i /\ ix L 1 <> ix wa i /\ ix L 2 <> ix wa i /\ ix L 3 <> ix wa i /\ ix L 4 <> ix wa i`
    by (rpt strip_tac >> qpat_x_assum `!i j. _ ==> ix wa i <> _ /\ _` (fn th => map_every (fn j => mp_tac (Q.SPECL [`i`, j] th)) [`0`, `1`, `2`, `3`, `4`]) >>
        simp[ix_lit]) >>
  qabbrev_tac `lf = LENGTH WS - q` >> qabbrev_tac `rm = cap - (p + 8)` >>
  simp[grab_body_def] >> Cases_on `ni <= lf /\ no + (p + 8) <= cap` >> fs[] >>
  rpt (CHANGED_TAC (fs pss) ORELSE IF_CASES_TAC) >>
  fs ([state_component_equality] @ lss) >> fs[Abbr `lf`, Abbr `rm`]);

val load_lookup = prove(``load_in c ==>
  FLOOKUP c «grab» = SOME ([(«L», One); («ni», One); («no», One)], grab_body, One) /\
  FLOOKUP c «lreg» = SOME ([(«L», One); («r», One)], lreg_body, One) /\
  FLOOKUP c «dexp» = SOME ([(«L», One)], dexp_body, One) /\
  FLOOKUP c «dstmt» = SOME ([(«L», One); («f», One)], dstmt_body, One) /\
  FLOOKUP c «load» = SOME ([(«L», One); («kw», One); («n», One); («cap», One)], load_body, One) /\
  FLOOKUP c «prep» = SOME ([(«k», One); («L», One); («ar», One); («asz», One); («gs», One); («ng», One)], prep_body, One)``,
  rw[load_in_def] >> first_x_assum irule >> simp[load_code_def]);
val fcall_mem = prove(``FLOOKUP t.code f = SOME (ps, body, One) /\ OPT_MMAP (eval t) es = SOME args /\
  ALL_DISTINCT (MAP FST ps) /\ LIST_REL (\p a. SND p = shape_of a) ps args /\ t.clock <> 0 /\
  evaluate (body, dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) =
    (SOME (Return (ValWord v)), (dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) with <|locals := Lc; clock := ck; memory := M'|>) /\
  ck < t.clock ==>
  evaluate (DecCall rt One f es p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord v) (t with <|clock := ck; memory := M'|>)))``,
  rpt strip_tac >> simp[Once evaluate_def, lookup_code_def, shape_of_def] >>
  fs[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck|> = t with <|memory := M'; clock := ck|>` by simp[state_component_equality] >>
  simp[]);
val reg_correct = prove(``lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\
  t.locals = FEMPTY |+ («L», ValWord L) |+ («r», ValWord (n2w x)) /\ x < 2 ** 32 ==>
  ?M'. evaluate (lreg_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; memory := M'|>) /\
       lst M' L wa WS cap q p (MAX nr (x + 1)) /\ !y. y <> ix L 4 ==> M' y = t.memory y``,
  strip_tac >> fs[lst_def, lgeom_def] >>
  `ix L 4 IN t.memaddrs` by fs[] >>
  `!i. i < LENGTH WS ==> ix L 4 <> ix wa i` by fs[] >>
  `nr < 2 ** 64 /\ x < 2 ** 64 /\ x + 1 < 2 ** 64` by fs[] >>
  simp[lreg_body_def] >> rpt (CHANGED_TAC (fs pss) ORELSE IF_CASES_TAC) >>
  fs ([state_component_equality, word_add_n2w, MAX_DEF] @ lss) >> rw[] >> fs[]);
val call_grab = prove(``load_in t.code /\ lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\
  eval t e1 = SOME (ValWord L) /\ eval t e2 = SOME (ValWord (n2w ni)) /\ eval t e3 = SOME (ValWord (n2w no)) /\
  ni < 8 /\ no < 8 /\ t.clock <> 0 ==>
  ?M'. (if ni <= LENGTH WS - q /\ no + 8 + p <= cap then
          lst M' L wa WS cap (q + ni) (p + no) nr /\ (!x. x <> L /\ x <> ix L 1 /\ x <> ix L 2 /\ x <> ix L 3 ==> M' x = t.memory x)
        else M' = t.memory) /\
   evaluate (DecCall rt One «grab» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
     (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord (if ni <= LENGTH WS - q /\ no + 8 + p <= cap then ix L (8 + p) else 0w))
                                  (t with <|clock := t.clock - 1; memory := M'|>)))``,
  strip_tac >> drule load_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («L», ValWord L) |+ («ni», ValWord (n2w ni)) |+ («no», ValWord (n2w no))`]
    mp_tac (Q.GEN `t` grab_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexists_tac `M'` >> conj_tac >- fs[dec_clock_def] >>
  irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  fs[dec_clock_def] >> qexists_tac `FEMPTY` >> simp[state_component_equality]);
val call_reg = prove(``load_in t.code /\ lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\
  eval t e1 = SOME (ValWord L) /\ eval t e2 = SOME (ValWord (n2w x)) /\ x < 2 ** 32 /\ t.clock <> 0 ==>
  ?M'. lst M' L wa WS cap q p (MAX nr (x + 1)) /\ (!y. y <> ix L 4 ==> M' y = t.memory y) /\
   evaluate (DecCall rt One «lreg» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
     (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord 0w) (t with <|clock := t.clock - 1; memory := M'|>)))``,
  strip_tac >> drule load_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («L», ValWord L) |+ («r», ValWord (n2w x))`]
    mp_tac (Q.GEN `t` reg_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexists_tac `M'` >> conj_tac >- fs[dec_clock_def] >>
  conj_tac >- fs[dec_clock_def] >>
  irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  fs[dec_clock_def] >> qexists_tac `FEMPTY` >> simp[state_component_equality]);


(* ---- dexp ---- *)

(* The cells a run may write: the block's first five, and the nodes from p on. *)
Definition lframe_def:
  lframe L cap p (M : word64 -> 64 word_lab) M' <=>
    !x. (!i. i < cap /\ (i < 5 \/ 8 + p <= i) ==> x <> ix L i) ==> M' x = M x
End

(* The nodes from p below p'. *)
Definition nodes_def:
  nodes L p p' = { ix L i | 8 + p <= i /\ i < 8 + p' }
End

Definition dexp_pre_def:
  dexp_pre n L wa WS cap q p nr (t : (64, 'ffi) panSem$state) <=>
    lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\ load_in t.code /\
    t.locals = FEMPTY |+ («L», ValWord L) /\ LENGTH WS - q <= n /\ 4 * (LENGTH WS - q) <= t.clock
End

(* What dexp leaves, from memory M and clock c0: rv 1 and the expression's node, if the words from q decode to one and its nodes fit
   from p; 0 otherwise. *)
Definition dexp_post_def:
  dexp_post n L wa WS cap q p nr M M' (rv : word64) (c0 : num) (ck : num) <=>
    ck <= c0 /\ c0 <= ck + 4 * (LENGTH WS - q) /\ lframe L cap p M M' /\
    case dexp n (DROP q WS) of
      NONE => rv = 0w
    | SOME (e, r) =>
        if p + ecells e + 8 <= cap then
          rv = 1w /\ ?q'. r = DROP q' WS /\ q < q' /\ q' <= LENGTH WS /\ c0 <= ck + 4 * (q' - q) /\
          lst M' L wa WS cap q' (p + ecells e) (MAX nr (enr e)) /\ exp_at M' (nodes L p (p + ecells e)) (ix L (8 + p)) e
        else rv = 0w
End

Theorem call_dexp_of:
  (!q p nr (t : (64, 'ffi) panSem$state). dexp_pre n L wa WS cap q p nr t ==>
     ?ck M' rv. evaluate (dexp_body, t) = (SOME (Return (ValWord rv)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
                dexp_post n L wa WS cap q p nr t.memory M' rv t.clock ck) ==>
  !q p nr (t : (64, 'ffi) panSem$state) e1 rt p1.
    load_in t.code /\ lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\ eval t e1 = SOME (ValWord L) /\
    LENGTH WS - q <= n /\ 4 * (LENGTH WS - q) + 1 <= t.clock ==>
    ?ck M' rv. dexp_post n L wa WS cap q p nr t.memory M' rv (t.clock - 1) ck /\
      evaluate (DecCall rt One «dexp» [e1] p1, t) =
        (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
          (evaluate (p1, set_var rt (ValWord rv) (t with <|clock := ck; memory := M'|>)))
Proof
  rpt strip_tac >> drule load_lookup >> strip_tac >>
  first_x_assum (qspecl_then [`q`, `p`, `nr`, `dec_clock t with locals := FEMPTY |+ («L», ValWord L)`] mp_tac) >>
  impl_tac >- fs[dexp_pre_def, dec_clock_def] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`, `rv`] >> conj_tac >- fs[dec_clock_def] >>
  irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  fs[dec_clock_def, dexp_post_def] >> qexists_tac `FEMPTY` >> simp[state_component_equality]
QED

fun inst_call2 asl extra tm lem =
  let val lemr = SPEC_ALL lem
      val lem0 = INST (map (fn v => v |-> mk_var (fst (dest_var v) ^ "_l", type_of v)) (op_set_diff aconv (thm_frees lemr) (free_varsl (hyp lemr)))) lemr
      val (_, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = CONV_RULE (LAND_CONV (SIMP_CONV (srw_ss()) [])) (INST s1 (INST_TYPE ty lem0))
      val gvs = free_varsl (tm :: asl)
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown t = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars t)
            fun try_eq h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss @ map ASSUME asl) (lhs h)))
                           in fst (match_term (rhs h) v) end
            fun try_asm h = tryfind (fn a => fst (match_term h a)) asl
            fun resolve h = if is_eq h then (SOME (try_eq h) handle _ => (SOME (try_asm h) handle _ => NONE))
                            else (SOME (try_asm h) handle _ => NONE)
        in case List.mapPartial resolve (filter unknown hs) of [] => th | (sub :: _) => pass (INST sub th) end
  in pass lem1 end;
fun ctac_dbg lems extra (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (inst_call2 asl extra tm) lems) (find_terms is_dc w)
  in (mp_tac th >> impl_tac) g end;
fun ctac lems extra side (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (inst_call2 asl extra tm) lems) (find_terms is_dc w)
  in (mp_tac th >> impl_tac >- side >> disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val sd = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac sd >> once_rewrite_tac [eqn] end) th0)) g end;
val w32_eq = prove(``k < 4294967296 ==> ((x : word32) = n2w k <=> w2n x = k)``,
  rw[] >> eq_tac >> rw[] >> simp[] >> metis_tac[n2w_w2n]);
val lfacts = prove(``lgeom dm L wa WS cap /\ lst M L wa WS cap q p nr ==>
   L IN dm /\ ix L 1 IN dm /\ ix L 2 IN dm /\ ix L 3 IN dm /\ ix L 4 IN dm /\
   (!i. i < LENGTH WS ==> L <> ix wa i /\ ix L 1 <> ix wa i /\ ix L 2 <> ix wa i /\ ix L 3 <> ix wa i /\ ix L 4 <> ix wa i) /\
   LENGTH WS < 2 ** 61 /\ cap < 2 ** 61 /\ q <= LENGTH WS /\ 8 + p <= cap /\ nr <= 2 ** 32 /\
   (!i. i < LENGTH WS ==> ix wa i IN dm) /\ (!i. i < cap ==> ix L i IN dm)``,
  rw[lgeom_def, lst_def] >>
  TRY (qpat_x_assum `!i. i < cap ==> _` (fn th => map_every (fn i => mp_tac (Q.SPEC i th)) [`0`, `1`, `2`, `3`, `4`]) >> simp[ix_lit] >> NO_TAC) >>
  qpat_x_assum `!i j. _ ==> ix wa i <> _ /\ _` (fn th => map_every (fn j => mp_tac (Q.SPECL [`i`, j] th)) [`0`, `1`, `2`, `3`, `4`]) >>
  simp[ix_lit]);
val dexp_nil = prove(``dexp n [] = NONE``, Cases_on `n` >> simp[dexp_def]);
val ss5 = pss @ [w2w_def, w32_eq];
val side = fs ss5 >> rpt conj_tac >> fs ss5 >> TRY decide_tac;
val w2n_32 = prove(``w2n (x:word32) < 4294967296``, Q.ISPEC_THEN `x` mp_tac w2n_lt >> simp[]);
val nil_tac = simp[dexp_body_def] >> fs ss5 >> qexistsl_tac [`t.clock`, `t.memory`] >>
  simp[state_component_equality, dexp_post_def, lframe_def, DROP_LENGTH_TOO_LONG, dexp_nil];

val lst_upd = prove(``lst M L wa WS cap q p nr /\ lgeom dm L wa WS cap /\ 5 <= i /\ i < cap ==>
   lst ((ix L i =+ v) M) L wa WS cap q p nr``,
  rw[lst_def, lgeom_def, APPLY_UPDATE_THM] >> rw[] >> fs[ix_inj, ix_lit] >>
  `ix L i <> L` by (mp_tac (Q.INST [`b` |-> `L`] ix_inj) >> simp[]) >> fs[] >> metis_tac[]);
val lframe_refl = prove(``lframe L cap p M M``, simp[lframe_def]);
val lframe_trans = prove(``lframe L cap p M1 M2 /\ lframe L cap p' M2 M3 /\ p <= p' ==> lframe L cap p M1 M3``,
  simp_tac std_ss [lframe_def] >> rpt strip_tac >>
  `!i. i < cap /\ (i < 5 \/ 8 + p' <= i) ==> x <> ix L i` by
     (rpt strip_tac >> qpat_x_assum `!i. _ ==> x <> ix L i` (qspec_then `i` mp_tac) >> simp[]) >>
  `M3 x = M2 x` by (qpat_x_assum `!x. _ ==> M3 x = M2 x` irule >> metis_tac[]) >>
  `M2 x = M1 x` by (qpat_x_assum `!x. _ ==> M2 x = M1 x` irule >> metis_tac[]) >> simp[]);
val lframe_upd = prove(``lframe L cap p M1 M2 /\ (i < 5 \/ 8 + p <= i) /\ i < cap ==> lframe L cap p M1 ((ix L i =+ v) M2)``,
  rw[lframe_def, APPLY_UPDATE_THM] >> rw[] >> metis_tac[]);
val lframe_grab = prove(``(!x. x <> L /\ x <> ix L 1 /\ x <> ix L 2 /\ x <> ix L 3 ==> M' x = M x) /\ 8 <= cap ==> lframe L cap p M M'``,
  rw[lframe_def] >> first_x_assum irule >> rpt strip_tac >> fs[] >>
  first_x_assum (fn th => map_every (fn i => mp_tac (Q.SPEC i th)) [`0`, `1`, `2`, `3`]) >> simp[ix_lit]);
val lframe_reg = prove(``(!y. y <> ix L 4 ==> M' y = M y) /\ 8 <= cap ==> lframe L cap p M M'``,
  rw[lframe_def] >> first_x_assum irule >> rpt strip_tac >> fs[] >> first_x_assum (qspec_then `4` mp_tac) >> simp[]);
val nodes_frame = prove(``lframe L cap p' M M' /\ cap < 2 ** 61 /\ p' + 8 <= cap /\ x IN nodes L p p' ==> M' x = M x``,
  rw[nodes_def] >> fs[lframe_def] >> first_x_assum irule >> rpt strip_tac >>
  `i < 2 ** 61 /\ i' < 2 ** 61` by fs[] >> fs[ix_inj]);
val exp_at_frame = prove(``!e a. exp_at M ro a e /\ (!x. x IN ro ==> M' x = M x) ==> exp_at M' ro a e``,
  Induct >> rw[exp_at_def, cell_def] >> metis_tac[]);
val exp_at_mono = prove(``!e a. exp_at M ro a e /\ ro SUBSET ro' ==> exp_at M ro' a e``,
  Induct >> rw[exp_at_def, cell_def] >> fs[SUBSET_DEF] >>
  TRY (qexists_tac `b` >> simp[] >> first_x_assum irule >> simp[SUBSET_DEF] >> NO_TAC) >>
  qexistsl_tac [`b`, `c`] >> simp[] >> conj_tac >> first_x_assum irule >> simp[SUBSET_DEF]);
val nodes_sub = prove(``p0 <= p1 /\ p2 <= p3 ==> nodes L p1 p2 SUBSET nodes L p0 p3``,
  rw[nodes_def, SUBSET_DEF] >> qexists_tac `i` >> simp[]);
val nodes_in = prove(``8 + p <= i /\ i < 8 + p' ==> ix L i IN nodes L p p'``, rw[nodes_def] >> metis_tac[]);

val call_grab_ok = prove(``load_in t.code /\ lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\
  eval t e1 = SOME (ValWord L) /\ eval t e2 = SOME (ValWord (n2w ni)) /\ eval t e3 = SOME (ValWord (n2w no)) /\
  ni < 8 /\ no < 8 /\ t.clock <> 0 /\ ni <= LENGTH WS - q /\ no + 8 + p <= cap ==>
  ?M'. lst M' L wa WS cap (q + ni) (p + no) nr /\ lframe L cap p t.memory M' /\
   evaluate (DecCall rt One «grab» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
     (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord (ix L (8 + p))) (t with <|clock := t.clock - 1; memory := M'|>)))``,
  strip_tac >> mp_tac call_grab >> (impl_tac >- fs[]) >> disch_then (qx_choose_then `M'` strip_assume_tac) >>
  qexists_tac `M'` >> `lst M' L wa WS cap (q + ni) (p + no) nr /\ !x. x <> L /\ x <> ix L 1 /\ x <> ix L 2 /\ x <> ix L 3 ==> M' x = t.memory x`
    by (qpat_x_assum `if _ then _ else _` mp_tac >> simp[]) >>
  qpat_x_assum `evaluate _ = _` mp_tac >> simp[] >> strip_tac >> irule lframe_grab >> fs[lst_def]);
val call_grab_no = prove(``load_in t.code /\ lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\
  eval t e1 = SOME (ValWord L) /\ eval t e2 = SOME (ValWord (n2w ni)) /\ eval t e3 = SOME (ValWord (n2w no)) /\
  ni < 8 /\ no < 8 /\ t.clock <> 0 /\ ~(ni <= LENGTH WS - q /\ no + 8 + p <= cap) ==>
   evaluate (DecCall rt One «grab» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
     (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord 0w) (t with clock := t.clock - 1)))``,
  strip_tac >> mp_tac call_grab >> (impl_tac >- fs[]) >> disch_then (qx_choose_then `M'` strip_assume_tac) >>
  `M' = t.memory` by (qpat_x_assum `if _ then _ else _` mp_tac >> simp[]) >>
  `t with <|memory := t.memory; clock := t.clock - 1|> = t with clock := t.clock - 1` by simp[state_component_equality] >>
  qpat_x_assum `evaluate _ = _` mp_tac >> fs[]);
val call_reg_ok = prove(``load_in t.code /\ lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\
  eval t e1 = SOME (ValWord L) /\ eval t e2 = SOME (ValWord (n2w x)) /\ x < 2 ** 32 /\ t.clock <> 0 ==>
  ?M'. lst M' L wa WS cap q p (MAX nr (x + 1)) /\ lframe L cap p t.memory M' /\
   evaluate (DecCall rt One «lreg» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
     (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord 0w) (t with <|clock := t.clock - 1; memory := M'|>)))``,
  strip_tac >> mp_tac call_reg >> (impl_tac >- fs[]) >> disch_then (qx_choose_then `M'` strip_assume_tac) >>
  qexists_tac `M'` >> simp[] >> irule lframe_reg >> fs[lst_def]);

fun hcases ks = `^(list_mk_disj (map (fn k => ``h = n2w ^(numSyntax.term_of_int k) : word32``) ks))` by
   (`^(list_mk_disj (map (fn k => ``w2n (h : word32) = ^(numSyntax.term_of_int k)``) ks))` by decide_tac >> metis_tac[n2w_w2n]);
val dexp_leaf = prove(``w2n h < 2 ==> dexp (SUC n) [h] = NONE /\
    dexp (SUC n) (h :: x :: r) = SOME (if w2n h = 0 then Const x else Reg (w2n x), r)``,
  (strip_tac >> hcases [0, 1] >> pop_assum strip_assume_tac >> rveq >>
             rewrite_tac[dexp_def, listTheory.list_case_def] >> EVAL_TAC));
val dexp_id = prove(``2 <= w2n h /\ w2n h < 7 ==>
    dexp (SUC n) (h :: r) = SOME (if w2n h = 2 then GlobalId else if w2n h = 3 then LocalId else if w2n h = 4 then GroupId
                                  else if w2n h = 5 then GroupSize else NumGroups, r)``,
  (strip_tac >> hcases [2, 3, 4, 5, 6] >> pop_assum strip_assume_tac >> rveq >>
           rewrite_tac[dexp_def, listTheory.list_case_def] >> EVAL_TAC));
val dexp_un = prove(``w2n h = 7 ==> dexp (SUC n) [h] = NONE /\
    dexp (SUC n) (h :: x :: r) =
      if w2n x < 9 then (case dexp n r of SOME (e, r1) => SOME (Un (num2unop (w2n x)) e, r1) | NONE => NONE) else NONE``,
  (strip_tac >> hcases [7] >> rveq >> rewrite_tac[dexp_def, listTheory.list_case_def] >> EVAL_TAC >>
           Cases_on `dexp n r` >> simp[] >> Cases_on `x'` >> simp[]));
val dexp_bin = prove(``w2n h = 8 ==> dexp (SUC n) [h] = NONE /\
    dexp (SUC n) (h :: x :: r) =
      if w2n x < 26 then
        (case dexp n r of
           SOME (e1, r1) => (case dexp n r1 of SOME (e2, r2) => SOME (Bin (num2binop (w2n x)) e1 e2, r2) | NONE => NONE)
         | NONE => NONE)
      else NONE``,
  (strip_tac >> hcases [8] >> rveq >> rewrite_tac[dexp_def, listTheory.list_case_def] >> EVAL_TAC >>
            rw[] >> every_case_tac >> fs[]));
val dexp_bad = prove(``9 <= w2n h ==> dexp (SUC n) (h :: r) = NONE``,
  (strip_tac >> `h <> 0w /\ h <> 1w /\ h <> 2w /\ h <> 3w /\ h <> 4w /\ h <> 5w /\ h <> 6w /\ h <> 7w /\ h <> 8w`
              by (rpt strip_tac >> fs[]) >> rewrite_tac[dexp_def, listTheory.list_case_def] >> BETA_TAC >> asm_rewrite_tac[]));

val lst_upd_rw = prove(``(!i j. i < LENGTH WS /\ j < cap ==> ix wa i <> ix L j /\ ix L j <> ix wa i) /\ cap < 2 ** 61 /\ 5 <= i /\ i < cap ==>
   (lst ((ix L i =+ v) M) L wa WS cap q p nr <=> lst M L wa WS cap q p nr)``,
  rw[lst_def, APPLY_UPDATE_THM] >> `ix L i <> L` by (mp_tac (Q.INST [`b` |-> `L`, `j` |-> `0`] ix_inj) >> simp[]) >>
  `!k. k < 5 ==> ix L i <> ix L k` by (rpt strip_tac >> qspecl_then [`i`, `k`] mp_tac (Q.GENL [`i`, `j`] (Q.INST [`b` |-> `L`] ix_inj)) >> simp[]) >>
  `ix L i <> ix L 1 /\ ix L i <> ix L 2 /\ ix L i <> ix L 3 /\ ix L i <> ix L 4` by simp[] >>
  simp[] >> eq_tac >> rw[] >> first_x_assum (qspec_then `i'` mp_tac) >> simp[] >> metis_tac[]);
val lframe_upd_rw = prove(``(i < 5 \/ 8 + p <= i) /\ i < cap ==> (lframe L cap p M1 ((ix L i =+ v) M2) <=> lframe L cap p M1 M2)``,
  rw[lframe_def, APPLY_UPDATE_THM] >> eq_tac >> rw[] >> first_x_assum drule >> rw[] >> metis_tac[]);

val nodes_mem = prove(``i < 2 ** 61 /\ 8 + p' < 2 ** 61 ==> (ix L i IN nodes L p p' <=> 8 + p <= i /\ i < 8 + p')``,
  rw[nodes_def] >> eq_tac
  >- (rw[] >> `i' < 2 ** 61` by fs[] >> qpat_x_assum `ix L i = ix L i'` mp_tac >> simp[ix_inj])
  >- (rw[] >> qexists_tac `i` >> simp[]));
val exp_at_upd = prove(``~(a IN ro) ==> (exp_at ((a =+ v) M) ro b e <=> exp_at M ro b e)``,
  rw[] >> eq_tac >> strip_tac >> irule exp_at_frame >> first_assum (irule_at Any) >> rw[APPLY_UPDATE_THM] >> metis_tac[]);


(* ---- dexp proved: the induction on the fuel, its hypothesis used as the call lemma for dexp's own calls. Each tag's other branches
   are abbreviated (B0 to B3) so that only the live one is simplified. ---- *)

fun hval k = `h = n2w ^(numSyntax.term_of_int k)` by (qpat_x_assum `w2n h = _` mp_tac >> metis_tac[n2w_w2n]);
val drop1 = `DROP (q + 1) WS = EL (q + 1) WS :: DROP (q + 2) WS` by (qspecl_then [`WS`, `q + 1`] mp_tac DROP_EL_CONS >> simp[]);
val drop2 = `DROP (q + 2) WS = EL (q + 2) WS :: DROP (q + 3) WS` by (qspecl_then [`WS`, `q + 2`] mp_tac DROP_EL_CONS >> simp[]);
val pss2 = [dexp_post_def, ecells_def, enr_def, exp_at_def, cell_def, lst_upd_rw, lframe_upd_rw, nodes_in] @ lss;
(* A leaf: Const or Reg. *)
fun ihc (g as (asl, w)) =
  let val ih = ASSUME (first (fn a => is_forall a andalso String.isSubstring "dexp_pre" (term_to_string a)) asl)
  in ctac [MATCH_MP call_dexp_of ih] [] side g end;
val chain3 = irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[] >>
  irule lframe_trans >> qexistsl_tac [`M''`, `p + (ecells e1 + 4)`] >> simp[];
val nodes_frame2 = prove(``lframe L cap pb M M' /\ cap < 2 ** 61 /\ pb + 8 <= cap ==> !x. x IN nodes L pa pb ==> M' x = M x``,
  metis_tac[nodes_frame]);
val _ = g `!n q p nr (t : (64, 'ffi) panSem$state). dexp_pre n L wa WS cap q p nr t ==>
     ?ck M' rv. evaluate (dexp_body, t) = (SOME (Return (ValWord rv)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
                dexp_post n L wa WS cap q p nr t.memory M' rv t.clock ck`;
val _ = e (Induct >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `dexp_pre _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dexp_pre_def]) >>
  drule_all lfacts >> strip_tac >> `!i. i < cap ==> ix L i <> 0w` by metis_tac[ix_nz] >>
  `t.memory (ix L 1) = Word (n2w (LENGTH WS - q)) /\ LENGTH WS - q < 2 ** 64` by fs[lst_def] >>
  `!i j. i < LENGTH WS /\ j < cap ==> ix wa i <> ix L j /\ ix L j <> ix wa i` by fs[lgeom_def] >>
  Cases_on `LENGTH WS <= q` >> TRY (nil_tac >> NO_TAC) >> TRY (fs[] >> NO_TAC));
val _ = e (`DROP q WS = EL q WS :: DROP (q + 1) WS` by (irule DROP_EL_CONS >> fs[]) >>
  `t.memory L = Word (ix wa q) /\ t.memory (ix wa q) = Word (w2w (EL q WS))` by
     (qpat_x_assum `lst _ _ _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [lst_def] th)) >> fs[]) >>
  qabbrev_tac `h = EL q WS` >> `w2n h < 4294967296` by simp[w2n_32] >>
  simp[dexp_body_def] >>
  qmatch_goalsub_abbrev_tac `If (Cmp Lower (Var Local «tag») (Const 2w)) B0 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Lower (Var Local «tag») (Const 7w)) B1 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 7w)) B2 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 8w)) B3 _` >>
  Cases_on `w2n h < 2`);
val _ = e (fs ss5 >> qunabbrev_tac `B0` >> fs ss5 >> Cases_on `2 <= LENGTH WS - q /\ 2 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side >> fs ss5 >>
      `q + 1 < LENGTH WS` by fs[] >> `M' (ix wa (q + 1)) = Word (w2w (EL (q + 1) WS))` by fs[lst_def] >> drop1 >>
      `w2n (EL (q + 1) WS) < 2 ** 32` by fs[w2n_32] >> Cases_on `w2n h = 1`);
val _ = e (rpt (CHANGED_TAC (simp ss5) ORELSE ctac [call_reg_ok] [] side ORELSE IF_CASES_TAC) >>
          simp[state_component_equality] >> hval 1);
val _ = e (`dexp (SUC n) (DROP q WS) = SOME (Reg (w2n (EL (q + 1) WS)), DROP (q + 2) WS)` by
            (qpat_x_assum `DROP q WS = _` SUBST1_TAC >> simp[dexp_leaf]));
val _ = e (simp pss2);
val _ = e (conj_tac >- (irule lframe_trans >> qexistsl_tac [`M'`, `p + 2`] >> simp[]) >> qexists_tac `q + 2` >> simp[]);
val _ = e (`w2n h = 0` by (qpat_x_assum `w2n h < 2` mp_tac >> qpat_x_assum `w2n h <> 1` mp_tac >> decide_tac) >>
          rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality] >> hval 0);
val _ = e (`dexp (SUC n) (DROP q WS) = SOME (Const (EL (q + 1) WS), DROP (q + 2) WS)` by
            (qpat_x_assum `DROP q WS = _` SUBST1_TAC >> simp[dexp_leaf]));
val _ = e (simp pss2 >> qexists_tac `q + 2` >> simp[w2w_def]);
val _ = e (ctac [call_grab_no] [] side >> fs ss5 >> simp[state_component_equality, dexp_post_def, lframe_refl]);
val _ = e (`DROP (q + 1) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dexp_leaf]);
val _ = e (Cases_on `q + 1 < LENGTH WS` >- (drop1 >> simp[dexp_leaf] >> rw[ecells_def] >> fs[]) >> `DROP (q + 1) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dexp_leaf]);
val _ = e (Cases_on `w2n h < 7`);
val _ = e (fs ss5 >> qunabbrev_tac `B1` >> fs ss5 >> Cases_on `1 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side >> fs ss5 >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality] >>
  `dexp (SUC n) (DROP q WS) = SOME (if w2n h = 2 then GlobalId else if w2n h = 3 then LocalId else if w2n h = 4 then GroupId
                                     else if w2n h = 5 then GroupSize else NumGroups, DROP (q + 1) WS)` by simp[dexp_id] >>
  `w2n h = 2 \/ w2n h = 3 \/ w2n h = 4 \/ w2n h = 5 \/ w2n h = 6` by decide_tac >> pop_assum strip_assume_tac >>
  simp pss2 >> qexists_tac `q + 1` >> simp[]);
val _ = e (ctac [call_grab_no] [] side >> fs ss5 >> simp[state_component_equality, dexp_post_def, lframe_refl, dexp_id] >>
  rw[ecells_def] >> fs[]);
val _ = e (Cases_on `w2n h = 7`);
val _ = e (fs ss5 >> qunabbrev_tac `B2` >> fs ss5 >> Cases_on `2 <= LENGTH WS - q /\ 3 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side >> fs ss5 >>
  `q + 1 < LENGTH WS` by fs[] >> `M' (ix wa (q + 1)) = Word (w2w (EL (q + 1) WS))` by fs[lst_def] >> drop1 >>
  qabbrev_tac `x = EL (q + 1) WS` >> `w2n x < 4294967296` by simp[w2n_32] >> Cases_on `9 <= w2n x`);
val _ = e (rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_un]);
val _ = e (rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC));
val _ = e (ihc >> fs ss5 >> qpat_x_assum `dexp_post _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dexp_post_def]) >>
  Cases_on `dexp n (DROP (q + 2) WS)`);
val _ = e (fs[] >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_un] >>
  irule lframe_trans >> qexistsl_tac [`M'`, `p + 3`] >> simp[]);
val _ = e (Cases_on `x'` >> fs[] >> Cases_on `p + 3 + ecells q' + 8 <= cap`);
val _ = e (fs[] >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality] >>
  `dexp (SUC n) (DROP q WS) = SOME (Un (num2unop (w2n x)) q', r)` by simp[dexp_un]);
val _ = e (simp ([dexp_post_def, ecells_def, enr_def, exp_at_def, cell_def, lst_upd_rw, lframe_upd_rw, nodes_mem] @ lss));
val _ = e (conj_tac >- (irule lframe_trans >> qexistsl_tac [`M'`, `p + 3`] >> simp[]) >>
  `unop2num (num2unop (w2n x)) = w2n x` by (`w2n x < 9` by decide_tac >> metis_tac[unop2num_num2unop]) >>
  qexists_tac `q''` >> simp[] >>
  irule exp_at_mono >> qexists_tac `nodes L (p + 3) (p + (ecells q' + 3))` >> simp[nodes_sub, exp_at_upd, nodes_mem]);
val _ = e (fs[] >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_un, ecells_def] >>
  irule lframe_trans >> qexistsl_tac [`M'`, `p + 3`] >> simp[]);
val _ = e (ctac [call_grab_no] [] side >> fs ss5 >> simp[state_component_equality, dexp_post_def, lframe_refl] >>
  Cases_on `q + 1 < LENGTH WS` >>
  TRY (drop1 >> simp[dexp_un] >> rw[] >> every_case_tac >> fs[ecells_def] >> NO_TAC) >>
  `DROP (q + 1) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dexp_un]);
val _ = e (Cases_on `w2n h = 8`);
val _ = e (fs ss5 >> qunabbrev_tac `B3` >> fs ss5 >> Cases_on `2 <= LENGTH WS - q /\ 4 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side >> fs ss5 >>
  `q + 1 < LENGTH WS` by fs[] >> `M' (ix wa (q + 1)) = Word (w2w (EL (q + 1) WS))` by fs[lst_def] >> drop1 >>
  qabbrev_tac `x = EL (q + 1) WS` >> `w2n x < 4294967296` by simp[w2n_32] >> Cases_on `26 <= w2n x`);
val _ = e (rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_bin]);
val _ = e (rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> ihc >> fs ss5 >>
  qpat_x_assum `dexp_post _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dexp_post_def]) >>
  Cases_on `dexp n (DROP (q + 2) WS)`);
val _ = e (fs[] >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_bin] >>
  irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[]);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP (q + 2) WS) = SOME (e1, r1)` >> Cases_on `p + 4 + ecells e1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >>
  `M'' (ix L 2) = Word (ix L (8 + (p + (ecells e1 + 4))))` by fs[lst_def] >>
  rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> ihc >> fs ss5 >>
  qpat_x_assum `dexp_post _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dexp_post_def]) >>
  Cases_on `dexp n (DROP q1 WS)`);
val _ = e (fs[] >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_bin] >> chain3);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP q1 WS) = SOME (e2, r2)` >> Cases_on `p + (ecells e1 + 4) + ecells e2 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r2 = DROP q2 WS` >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality] >>
  `dexp (SUC n) (DROP q WS) = SOME (Bin (num2binop (w2n x)) e1 e2, r2)` by simp[dexp_bin] >>
  simp ([dexp_post_def, ecells_def, enr_def, exp_at_def, cell_def, lst_upd_rw, lframe_upd_rw, nodes_mem] @ lss));
val _ = e (conj_tac >- chain3);
val _ = e (`binop2num (num2binop (w2n x)) = w2n x` by (`w2n x < 26` by decide_tac >> metis_tac[binop2num_num2binop]) >>
  qexists_tac `q2` >> simp[] >> rpt conj_tac);
val _ = e (qpat_x_assum `lst M''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM]);
val _ = e (irule exp_at_mono >> qexists_tac `nodes L (p + 4) (p + (ecells e1 + 4))` >> simp[nodes_sub, exp_at_upd, nodes_mem]);
val _ = e (irule exp_at_frame);
val _ = e (qexists_tac `M''` >> simp[]);
val _ = e (qpat_x_assum `lframe L cap (p + (ecells e1 + 4)) M'' M'''` (fn th =>
      mp_tac (Q.INST [`pa` |-> `p + 4`] (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] nodes_frame2) th))) >> simp[]);
val _ = e (irule exp_at_mono >> qexists_tac `nodes L (p + (ecells e1 + 4)) (p + (ecells e1 + 4) + ecells e2)` >>
      simp[nodes_sub, exp_at_upd, nodes_mem]);
val _ = e (fs[] >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_bin, ecells_def] >> chain3);
val _ = e (fs[] >> rpt (CHANGED_TAC (simp ss5) ORELSE IF_CASES_TAC) >> simp[state_component_equality, dexp_post_def, dexp_bin] >>
  conj_tac >- (irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[]) >> every_case_tac >> fs[ecells_def]);
val _ = e (ctac [call_grab_no] [] side >> fs ss5 >> simp[state_component_equality, dexp_post_def, lframe_refl] >>
  Cases_on `q + 1 < LENGTH WS` >>
  TRY (drop1 >> simp[dexp_bin] >> rw[] >> every_case_tac >> fs[ecells_def] >> NO_TAC) >>
  `DROP (q + 1) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dexp_bin]);
val _ = e (`9 <= w2n h` by decide_tac >> fs ss5 >> simp[state_component_equality, dexp_post_def, lframe_refl, dexp_bad]);
val dexp_correct = save_thm ("dexp_correct", top_thm ());
val _ = drop ();


(* ---- dstmt ---- *)

Definition dstmt_pre_def:
  dstmt_pre n fw L wa WS cap q p nr (t : (64, 'ffi) panSem$state) <=>
    lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\ load_in t.code /\
    t.locals = FEMPTY |+ («L», ValWord L) |+ («f», ValWord fw) /\ LENGTH WS - q <= n /\ 4 * (LENGTH WS - q) <= t.clock
End

(* What dstmt leaves: the frames the statement needs, and its node, if the words from q decode to one (inside an if when fw is not 0)
   and its nodes fit from p; 0 otherwise. *)
Definition dstmt_post_def:
  dstmt_post n fw L wa WS cap q p nr M M' (rv : word64) (c0 : num) (ck : num) <=>
    ck <= c0 /\ c0 <= ck + 4 * (LENGTH WS - q) /\ lframe L cap p M M' /\
    case dstmt n (fw <> 0w) (DROP q WS) of
      NONE => rv = 0w
    | SOME (s, r) =>
        if p + scells s + 8 <= cap then
          rv = n2w (sdepth s) /\ ?q'. r = DROP q' WS /\ q < q' /\ q' <= LENGTH WS /\ c0 <= ck + 4 * (q' - q) /\
          lst M' L wa WS cap q' (p + scells s) (MAX nr (snr s)) /\ stmt_at M' (nodes L p (p + scells s)) (ix L (8 + p)) s
        else rv = 0w
End

Theorem call_dstmt_of:
  (!q p nr fw (t : (64, 'ffi) panSem$state). dstmt_pre n fw L wa WS cap q p nr t ==>
     ?ck M' rv. evaluate (dstmt_body, t) = (SOME (Return (ValWord rv)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
                dstmt_post n fw L wa WS cap q p nr t.memory M' rv t.clock ck) ==>
  !q p nr fw (t : (64, 'ffi) panSem$state) e1 e2 rt p1.
    load_in t.code /\ lgeom t.memaddrs L wa WS cap /\ lst t.memory L wa WS cap q p nr /\ eval t e1 = SOME (ValWord L) /\
    eval t e2 = SOME (ValWord fw) /\ LENGTH WS - q <= n /\ 4 * (LENGTH WS - q) + 1 <= t.clock ==>
    ?ck M' rv. dstmt_post n fw L wa WS cap q p nr t.memory M' rv (t.clock - 1) ck /\
      evaluate (DecCall rt One «dstmt» [e1; e2] p1, t) =
        (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
          (evaluate (p1, set_var rt (ValWord rv) (t with <|clock := ck; memory := M'|>)))
Proof
  rpt strip_tac >> drule load_lookup >> strip_tac >>
  first_x_assum (qspecl_then [`q`, `p`, `nr`, `fw`, `dec_clock t with locals := FEMPTY |+ («L», ValWord L) |+ («f», ValWord fw)`] mp_tac) >>
  impl_tac >- fs[dstmt_pre_def, dec_clock_def] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`, `rv`] >> conj_tac >- fs[dec_clock_def] >>
  irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  fs[dec_clock_def, dstmt_post_def] >> qexists_tac `FEMPTY` >> simp[state_component_equality]
QED

(* dexp's call, for every fuel. *)
Theorem call_dexp = GEN_ALL (MATCH_MP call_dexp_of (Q.SPEC `n` dexp_correct));


val dstmt_lits = prove(``(dstmt (SUC n) f (h :: r) =
     if h = 0w then SOME (Skip, r)
     else if h = 5w then (if f then NONE else SOME (Barrier, r))
     else if h = 1w then (case r of x :: r' => (case dexp n r' of SOME (e, r1) => SOME (Set (w2n x) e, r1) | NONE => NONE) | [] => NONE)
     else if h = 2w then (case r of x :: y :: r' => (case dexp n r' of SOME (e, r1) => SOME (Load (w2n x) (dsp y) e, r1) | NONE => NONE) | _ => NONE)
     else if h = 3w then
       (case r of y :: r' => (case dexp n r' of SOME (e1, r1) => (case dexp n r1 of SOME (e2, r2) => SOME (Store (dsp y) e1 e2, r2) | NONE => NONE) | NONE => NONE) | [] => NONE)
     else if h = 4w then
       (case r of
          x :: y :: r' =>
            if w2n x < 8 then
              (case dexp n r' of
                 SOME (e1, r1) => (case dexp n r1 of SOME (e2, r2) => SOME (Atomic (num2aop (w2n x)) (dsp y) e1 e2, r2) | NONE => NONE)
               | NONE => NONE)
            else NONE
        | _ => NONE)
     else if h = 6w then
       (case dstmt n f r of SOME (s1, r1) => (case dstmt n f r1 of SOME (s2, r2) => SOME (Seq s1 s2, r2) | NONE => NONE) | NONE => NONE)
     else if h = 7w then
       (case dexp n r of
          SOME (e, r1) => (case dstmt n T r1 of SOME (s1, r2) => (case dstmt n T r2 of SOME (s2, r3) => SOME (If e s1 s2, r3) | NONE => NONE) | NONE => NONE)
        | NONE => NONE)
     else if h = 8w then (case r of x :: y :: r' => (case dstmt n f r' of SOME (s, r1) => SOME (Loop (w2n x) (w2n y) s, r1) | NONE => NONE) | _ => NONE)
     else NONE)``,
  rewrite_tac[dstmt_def, listTheory.list_case_def] >> BETA_TAC >> rewrite_tac[]);


(* ---- dstmt proved, as dexp: the induction hypothesis is the call lemma for its own calls, call_dexp for the expressions. ---- *)

val ss6 = pss @ [w2w_def];
val side6 = fs ss6 >> rpt conj_tac >> fs ss6 >> TRY decide_tac;
fun hval k = `h = n2w ^(numSyntax.term_of_int k)` by (qpat_x_assum `w2n h = _` mp_tac >> metis_tac[n2w_w2n]);
val drop1 = `DROP (q + 1) WS = EL (q + 1) WS :: DROP (q + 2) WS` by (qspecl_then [`WS`, `q + 1`] mp_tac DROP_EL_CONS >> simp[]);
val drop2 = `DROP (q + 2) WS = EL (q + 2) WS :: DROP (q + 3) WS` by (qspecl_then [`WS`, `q + 2`] mp_tac DROP_EL_CONS >> simp[]);
fun inst_call3 keep asl extra tm lem =
  let val lemr = SPEC_ALL lem
      val lem0 = INST (map (fn v => v |-> mk_var (fst (dest_var v) ^ "_l", type_of v))
                         (op_set_diff aconv (thm_frees lemr) (keep @ free_varsl (hyp lemr)))) lemr
      val (_, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = CONV_RULE (LAND_CONV (SIMP_CONV (srw_ss()) [])) (INST s1 (INST_TYPE ty lem0))
      val gvs = free_varsl (tm :: asl)
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown t = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars t)
            fun try_eq h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss @ map ASSUME asl) (lhs h)))
                           in fst (match_term (rhs h) v) end
            fun try_asm h = tryfind (fn a => fst (match_term h a)) asl
            fun resolve h = if is_eq h then (SOME (try_eq h) handle _ => (SOME (try_asm h) handle _ => NONE))
                            else (SOME (try_asm h) handle _ => NONE)
        in case List.mapPartial resolve (filter unknown hs) of [] => th | (sub :: _) => pass (INST sub th) end
  in pass lem1 end;
val nvar = ``n:num``;
val call_dexp_n = SPEC_ALL call_dexp;
fun ctacS (_ : (term, term) subst) (lems : thm list) extra side (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (inst_call3 [nvar] asl extra tm) [call_dexp_n]) (find_terms is_dc w)
  in (mp_tac th >> impl_tac >- side >> disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val sd = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac sd >> once_rewrite_tac [eqn] end) th0)) g end;
fun ihs (g as (asl, w)) =
  let val ih = ASSUME (first (fn a => is_forall a andalso String.isSubstring "dstmt_pre" (term_to_string a)) asl)
  in ctac [MATCH_MP call_dstmt_of ih] [] side6 g end;

val stmt_at_frame = prove(``!s a. stmt_at M ro a s /\ (!x. x IN ro ==> M' x = M x) ==> stmt_at M' ro a s``,
  Induct >> rw[stmt_at_def, cell_def] >> metis_tac[exp_at_frame]);
val stmt_at_mono = prove(``!s a. stmt_at M ro a s /\ ro SUBSET ro' ==> stmt_at M ro' a s``,
  Induct >> rw[stmt_at_def, cell_def] >> fs[SUBSET_DEF] >> metis_tac[exp_at_mono, SUBSET_DEF]);
val stmt_at_upd = prove(``~(a IN ro) ==> (stmt_at ((a =+ v) M) ro b s <=> stmt_at M ro b s)``,
  rw[] >> eq_tac >> strip_tac >> irule stmt_at_frame >> first_assum (irule_at Any) >> rw[APPLY_UPDATE_THM] >> metis_tac[]);
val sdepth_bounds = prove(``!s. 1 <= sdepth s /\ sdepth s <= scells s``,
  Induct >> simp[sdepth_def, scells_def] >> rw[MAX_DEF]);
val dstmt_nil = prove(``dstmt n f [] = NONE``, Cases_on `n` >> simp[dstmt_def]);
fun tagthm k = SIMP_RULE (srw_ss()) [] (Q.INST [`h` |-> `n2w ^(numSyntax.term_of_int k) : word32`] dstmt_lits);
val dstmt_tags = LIST_CONJ (map tagthm [0, 1, 2, 3, 4, 5, 6, 7, 8]);
val dstmt_bad = prove(``(9 <= w2n h \/ w2n h = 9) ==> dstmt (SUC n) f (h :: r) = NONE``,
  strip_tac >> `h <> 0w /\ h <> 1w /\ h <> 2w /\ h <> 3w /\ h <> 4w /\ h <> 5w /\ h <> 6w /\ h <> 7w /\ h <> 8w`
    by (rpt strip_tac >> fs[]) >> asm_rewrite_tac[dstmt_lits]);
val sp2 = [dstmt_post_def, scells_def, snr_def, sdepth_def, stmt_at_def, cell_def, lst_upd_rw, lframe_upd_rw, nodes_mem,
           exp_at_upd, stmt_at_upd] @ lss;
val run = rpt (CHANGED_TAC (simp ss6) ORELSE IF_CASES_TAC);
val nil2 = simp[dstmt_body_def] >> fs ss5 >> qexistsl_tac [`t.clock`, `t.memory`] >>
  simp[state_component_equality, dstmt_post_def, lframe_def, DROP_LENGTH_TOO_LONG, dstmt_nil];
val nodes_frame2 = prove(``lframe L cap pb M M' /\ cap < 2 ** 61 /\ pb + 8 <= cap ==> !x. x IN nodes L pa pb ==> M' x = M x``,
  metis_tac[nodes_frame]);
fun nf2s pa = Q.INST [`pa` |-> pa] o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] nodes_frame2);
val _ = g `!n q p nr fw (t : (64, 'ffi) panSem$state). dstmt_pre n fw L wa WS cap q p nr t ==>
     ?ck M' rv. evaluate (dstmt_body, t) = (SOME (Return (ValWord rv)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
                dstmt_post n fw L wa WS cap q p nr t.memory M' rv t.clock ck`;
val _ = e (Induct >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `dstmt_pre _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dstmt_pre_def]) >>
  drule_all lfacts >> strip_tac >> `!i. i < cap ==> ix L i <> 0w` by metis_tac[ix_nz] >>
  `t.memory (ix L 1) = Word (n2w (LENGTH WS - q)) /\ LENGTH WS - q < 2 ** 64` by fs[lst_def] >>
  `!i j. i < LENGTH WS /\ j < cap ==> ix wa i <> ix L j /\ ix L j <> ix wa i` by fs[lgeom_def] >>
  Cases_on `LENGTH WS <= q` >> TRY (nil2 >> NO_TAC) >> TRY (fs[] >> NO_TAC));
val _ = e (`DROP q WS = EL q WS :: DROP (q + 1) WS` by (irule DROP_EL_CONS >> fs[]) >>
  `t.memory L = Word (ix wa q) /\ t.memory (ix wa q) = Word (w2w (EL q WS))` by
     (qpat_x_assum `lst _ _ _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [lst_def] th)) >> fs[]) >>
  qabbrev_tac `h = EL q WS` >> `w2n h < 4294967296` by simp[w2n_32] >>
  simp[dstmt_body_def] >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 0w)) B0 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 5w)) B5 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 1w)) B1 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 2w)) B2 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 3w)) B3 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 4w)) B4 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 6w)) B6 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 7w)) B7 _` >>
  qmatch_goalsub_abbrev_tac `If (Cmp Equal (Var Local «tag») (Const 8w)) B8 _` >>
  Cases_on `w2n h = 0`);
(* Skip *)
val _ = e (fs ss6 >> qunabbrev_tac `B0` >> fs ss6 >> Cases_on `1 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> run >> simp[state_component_equality] >> simp ([dstmt_tags] @ sp2) >> TRY (qexists_tac `q + 1` >> simp[]));
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> simp[state_component_equality, dstmt_post_def, lframe_refl, dstmt_tags, scells_def]);
(* Barrier *)
val _ = e (Cases_on `w2n h = 5`);
val _ = e (fs ss6 >> qunabbrev_tac `B5` >> fs ss6 >> Cases_on `fw = 0w`);
val _ = e (fs ss6 >> Cases_on `1 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> run >> simp[state_component_equality] >> hval 5 >> simp ([dstmt_tags] @ sp2) >> TRY (qexists_tac `q + 1` >> simp[]));
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 5 >> simp[state_component_equality, dstmt_post_def, lframe_refl, dstmt_tags, scells_def]);
val _ = e (fs ss6 >> hval 5 >> simp[state_component_equality, dstmt_post_def, lframe_refl, dstmt_tags]);
fun rfacts k = `q + 1 < LENGTH WS` by fs[] >> `M' (ix wa (q + 1)) = Word (w2w (EL (q + 1) WS))` by fs[lst_def] >> drop1 >>
  qabbrev_tac `x = EL (q + 1) WS` >> `w2n x < 4294967296` by simp[w2n_32];
val dpost = qpat_x_assum `dexp_post _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dexp_post_def]);
(* Set *)
val _ = e (Cases_on `w2n h = 1`);
val _ = e (fs ss6 >> qunabbrev_tac `B1` >> fs ss6 >> Cases_on `2 <= LENGTH WS - q /\ 3 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6);
val _ = e (rfacts 1);
val _ = e (run >> ctac [call_reg_ok] [] side6);
val _ = e (fs ss6 >> run);
val _ = e (ctacS [``n_l:num`` |-> ``n:num``] [call_dexp] [] side6 >> fs ss6 >> dpost >> Cases_on `dexp n (DROP (q + 2) WS)`);
val chainS = irule lframe_trans >> qexistsl_tac [`M'`, `p + 3`] >> simp[] >> irule lframe_trans >> qexistsl_tac [`M''`, `p + 3`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 1 >> simp[dstmt_tags] >> chainS);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP (q + 2) WS) = SOME (e1, r1)` >> Cases_on `p + 3 + ecells e1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >> run >> simp[state_component_equality] >> hval 1 >>
  `dstmt (SUC n) (fw <> 0w) (DROP q WS) = SOME (Set (w2n x) e1, r1)` by simp[dstmt_tags] >>
  simp sp2 >> conj_tac >- chainS >> qexists_tac `q1` >> simp[] >> conj_tac
  >- (qpat_x_assum `lst M''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM])
  >- (irule exp_at_mono >> qexists_tac `nodes L (p + 3) (p + (ecells e1 + 3))` >> simp[nodes_sub, exp_at_upd, nodes_mem]));
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 1 >> simp[dstmt_tags, scells_def] >> chainS);
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 1 >> simp[state_component_equality, dstmt_post_def, lframe_refl] >>
  Cases_on `q + 1 < LENGTH WS` >>
  TRY (drop1 >> simp[dstmt_tags] >> rw[] >> every_case_tac >> fs[scells_def] >> NO_TAC) >>
  `DROP (q + 1) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dstmt_tags]);
val rfacts2 = `q + 2 < LENGTH WS` by fs[] >> `M' (ix wa (q + 1)) = Word (w2w (EL (q + 1) WS)) /\ M' (ix wa (q + 2)) = Word (w2w (EL (q + 2) WS))` by fs[lst_def] >>
  drop1 >> drop2 >> qabbrev_tac `x = EL (q + 1) WS` >> qabbrev_tac `y = EL (q + 2) WS` >> `w2n x < 4294967296 /\ w2n y < 4294967296` by simp[w2n_32];
fun nogrow3 k = Cases_on `q + 2 < LENGTH WS` >>
  TRY (drop1 >> drop2 >> simp[dstmt_tags] >> rw[] >> every_case_tac >> fs[scells_def] >> NO_TAC) >>
  Cases_on `q + 1 < LENGTH WS` >>
  TRY (drop1 >> `DROP (q + 2) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dstmt_tags] >> NO_TAC) >>
  `DROP (q + 1) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dstmt_tags];
(* Load *)
val _ = e (Cases_on `w2n h = 2`);
val _ = e (fs ss6 >> qunabbrev_tac `B2` >> fs ss6 >> Cases_on `3 <= LENGTH WS - q /\ 4 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> rfacts2 >> run >> ctac [call_reg_ok] [] side6 >> fs ss6 >> run >>
  ctacS [``n_l:num`` |-> ``n:num``] [call_dexp] [] side6 >> fs ss6 >> dpost >> Cases_on `dexp n (DROP (q + 3) WS)`);
val chainL = irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[] >> irule lframe_trans >> qexistsl_tac [`M''`, `p + 4`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 2 >> simp[dstmt_tags] >> chainL);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP (q + 3) WS) = SOME (e1, r1)` >> Cases_on `p + 4 + ecells e1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >> run >> simp[state_component_equality] >> hval 2 >>
  `dstmt (SUC n) (fw <> 0w) (DROP q WS) = SOME (Load (w2n x) (dsp y) e1, r1)` by simp[dstmt_tags] >>
  simp (dsp_ok :: sp2) >> conj_tac >- chainL >> qexists_tac `q1` >> simp[w2w_def] >> conj_tac
  >- (qpat_x_assum `lst M''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM])
  >- (irule exp_at_mono >> qexists_tac `nodes L (p + 4) (p + (ecells e1 + 4))` >> simp[nodes_sub, exp_at_upd, nodes_mem]));
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 2 >> simp[dstmt_tags, scells_def] >> chainL);
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 2 >> simp[state_component_equality, dstmt_post_def, lframe_refl] >> nogrow3 2);
(* Store *)
val _ = e (Cases_on `w2n h = 3`);
val _ = e (fs ss6 >> qunabbrev_tac `B3` >> fs ss6 >> Cases_on `2 <= LENGTH WS - q /\ 4 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> rfacts 3 >> run >>
  ctacS [``n_l:num`` |-> ``n:num``] [call_dexp] [] side6 >> fs ss6 >> dpost >> Cases_on `dexp n (DROP (q + 2) WS)`);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 3 >> simp[dstmt_tags] >>
  irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[]);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP (q + 2) WS) = SOME (e1, r1)` >> Cases_on `p + 4 + ecells e1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >>
  `M'' (ix L 2) = Word (ix L (8 + (p + (ecells e1 + 4))))` by fs[lst_def] >>
  run >> ctacS [``n_l:num`` |-> ``n:num``] [call_dexp] [] side6 >> fs ss6 >> dpost >> Cases_on `dexp n (DROP q1 WS)`);
val chain3 = irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[] >>
  irule lframe_trans >> qexistsl_tac [`M''`, `p + (ecells e1 + 4)`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 3 >> simp[dstmt_tags] >> chain3);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP q1 WS) = SOME (e2, r2)` >> Cases_on `p + (ecells e1 + 4) + ecells e2 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r2 = DROP q2 WS` >> run >> simp[state_component_equality] >> hval 3 >>
  `dstmt (SUC n) (fw <> 0w) (DROP q WS) = SOME (Store (dsp x) e1 e2, r2)` by simp[dstmt_tags] >>
  simp (dsp_ok :: sp2) >> conj_tac >- chain3 >> qexists_tac `q2` >> simp[w2w_def] >> rpt conj_tac
  >- (qpat_x_assum `lst M''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM])
  >- (irule exp_at_mono >> qexists_tac `nodes L (p + 4) (p + (ecells e1 + 4))` >> simp[nodes_sub, exp_at_upd, nodes_mem] >>
      irule exp_at_frame >> qexists_tac `M''` >> simp[] >>
      qpat_x_assum `lframe L cap _ M'' M'''` (fn th => mp_tac (nf2s `p + 4` th)) >> simp[])
  >- (irule exp_at_mono >> qexists_tac `nodes L (p + (ecells e1 + 4)) (p + (ecells e1 + 4) + ecells e2)` >>
      simp[nodes_sub, exp_at_upd, nodes_mem]));
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 3 >> simp[dstmt_tags, scells_def] >> chain3);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 3 >> simp[dstmt_tags] >>
  conj_tac >- (irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[]) >> every_case_tac >> fs[scells_def]);
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 3 >> simp[state_component_equality, dstmt_post_def, lframe_refl] >>
  Cases_on `q + 1 < LENGTH WS` >>
  TRY (drop1 >> simp[dstmt_tags] >> rw[] >> every_case_tac >> fs[scells_def] >> NO_TAC) >>
  `DROP (q + 1) WS = []` by (irule DROP_LENGTH_TOO_LONG >> fs[]) >> simp[dstmt_tags]);
(* Atomic *)
val _ = e (Cases_on `w2n h = 4`);
val _ = e (fs ss6 >> qunabbrev_tac `B4` >> fs ss6 >> Cases_on `3 <= LENGTH WS - q /\ 5 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> rfacts2 >> Cases_on `8 <= w2n x`
  >- (run >> simp[state_component_equality, dstmt_post_def] >> hval 4 >> simp[dstmt_tags])
  >> run >>
  ctacS [``n_l:num`` |-> ``n:num``] [call_dexp] [] side6 >> fs ss6 >> dpost >> Cases_on `dexp n (DROP (q + 3) WS)`);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 4 >> simp[dstmt_tags] >>
  irule lframe_trans >> qexistsl_tac [`M'`, `p + 5`] >> simp[]);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP (q + 3) WS) = SOME (e1, r1)` >> Cases_on `p + 5 + ecells e1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >>
  `M'' (ix L 2) = Word (ix L (8 + (p + (ecells e1 + 5))))` by fs[lst_def] >>
  run >> ctacS [``n_l:num`` |-> ``n:num``] [call_dexp] [] side6 >> fs ss6 >> dpost >> Cases_on `dexp n (DROP q1 WS)`);
val chain3 = irule lframe_trans >> qexistsl_tac [`M'`, `p + 5`] >> simp[] >>
  irule lframe_trans >> qexistsl_tac [`M''`, `p + (ecells e1 + 5)`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 4 >> simp[dstmt_tags] >> chain3);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dexp n (DROP q1 WS) = SOME (e2, r2)` >> Cases_on `p + (ecells e1 + 5) + ecells e2 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r2 = DROP q2 WS` >> run >> simp[state_component_equality] >> hval 4 >>
  `dstmt (SUC n) (fw <> 0w) (DROP q WS) = SOME (Atomic (num2aop (w2n x)) (dsp y) e1 e2, r2)` by simp[dstmt_tags] >>
  `aop2num (num2aop (w2n x)) = w2n x` by (`w2n x < 8` by decide_tac >> metis_tac[aop2num_num2aop]) >>
  simp (dsp_ok :: sp2) >> conj_tac >- chain3 >> qexists_tac `q2` >> simp[w2w_def] >> rpt conj_tac
  >- (qpat_x_assum `lst M''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM])
  >- (irule exp_at_mono >> qexists_tac `nodes L (p + 5) (p + (ecells e1 + 5))` >> simp[nodes_sub, exp_at_upd, nodes_mem] >>
      irule exp_at_frame >> qexists_tac `M''` >> simp[] >>
      qpat_x_assum `lframe L cap (p + (ecells e1 + 5)) M'' M'''` (fn th => mp_tac (nf2s `p + 5` th)) >> simp[])
  >- (irule exp_at_mono >> qexists_tac `nodes L (p + (ecells e1 + 5)) (p + (ecells e1 + 5) + ecells e2)` >>
      simp[nodes_sub, exp_at_upd, nodes_mem]));
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 4 >> simp[dstmt_tags, scells_def] >> chain3);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 4 >> simp[dstmt_tags] >>
  conj_tac >- (irule lframe_trans >> qexistsl_tac [`M'`, `p + 5`] >> simp[]) >> every_case_tac >> fs[scells_def]);
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 4 >> simp[state_component_equality, dstmt_post_def, lframe_refl] >>
  nogrow3 4);
val spost = qpat_x_assum `dstmt_post _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dstmt_post_def]);
fun dnz s = `n2w (sdepth ^s) <> (0w : word64) /\ sdepth ^s < 2 ** 61 /\ 1 <= sdepth ^s /\ sdepth ^s MOD 18446744073709551616 = sdepth ^s` by
  (`1 <= sdepth ^s /\ sdepth ^s <= scells ^s` by simp[sdepth_bounds] >> `sdepth ^s < 2 ** 61` by fs[] >> simp[n2w_11] >> fs[]);
(* Seq *)
val _ = e (Cases_on `w2n h = 6`);
val _ = e (fs ss6 >> qunabbrev_tac `B6` >> fs ss6 >> Cases_on `3 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> run >> ihs >> fs ss6 >> spost >> Cases_on `dstmt n (fw <> 0w) (DROP (q + 1) WS)`);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 6 >> simp[dstmt_tags] >>
  irule lframe_trans >> qexistsl_tac [`M'`, `p + 3`] >> simp[]);
val _ = e (Cases_on `x` >> fs[] >> rename1 `dstmt n (fw <> 0w) (DROP (q + 1) WS) = SOME (s1, r1)` >> Cases_on `p + 3 + scells s1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >> dnz ``s1:stmt`` >>
  `M'' (ix L 2) = Word (ix L (8 + (p + (scells s1 + 3))))` by fs[lst_def] >>
  run >> ihs >> fs ss6 >> spost >> Cases_on `dstmt n (fw <> 0w) (DROP q1 WS)`);
val chainQ = irule lframe_trans >> qexistsl_tac [`M'`, `p + 3`] >> simp[] >>
  irule lframe_trans >> qexistsl_tac [`M''`, `p + (scells s1 + 3)`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 6 >> simp[dstmt_tags] >> chainQ);
val _ = e (Cases_on `x` >> fs[] >> rename1 `dstmt n (fw <> 0w) (DROP q1 WS) = SOME (s2, r2)` >> Cases_on `p + (scells s1 + 3) + scells s2 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r2 = DROP q2 WS` >> dnz ``s2:stmt`` >> run >> simp[state_component_equality, word_add_n2w] >> hval 6 >>
  `dstmt (SUC n) (fw <> 0w) (DROP q WS) = SOME (Seq s1 s2, r2)` by simp[dstmt_tags] >>
  `sdepth s1 + 1 < 2 ** 64 /\ sdepth s2 < 2 ** 64` by fs[] >> simp[lo_n2w]);
val qclose = simp sp2 >> conj_tac >- chainQ >> conj_tac >- (`sdepth s1 + 1 < 18446744073709551616 /\ sdepth s2 < 18446744073709551616` by fs[] >> fs[word_add_n2w, lo_n2w] >> rw[MAX_DEF] >> fs[]) >> qexists_tac `q2` >> simp[] >> rpt conj_tac
  >- (qpat_x_assum `lst M''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM])
  >- (irule stmt_at_mono >> qexists_tac `nodes L (p + 3) (p + (scells s1 + 3))` >> simp[nodes_sub, stmt_at_upd, nodes_mem] >>
      irule stmt_at_frame >> qexists_tac `M''` >> simp[] >>
      qpat_x_assum `lframe L cap (p + (scells s1 + 3)) M'' M'''` (fn th => mp_tac (nf2s `p + 3` th)) >> simp[])
  >- (irule stmt_at_mono >> qexists_tac `nodes L (p + (scells s1 + 3)) (p + (scells s1 + 3) + scells s2)` >>
      simp[nodes_sub, stmt_at_upd, nodes_mem]);
val _ = e (qclose);
val _ = e (qclose);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 6 >> simp[dstmt_tags, scells_def] >> chainQ);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 6 >> simp[dstmt_tags] >>
  conj_tac >- (irule lframe_trans >> qexistsl_tac [`M'`, `p + 3`] >> simp[]) >> every_case_tac >> fs[scells_def]);
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 6 >> simp[state_component_equality, dstmt_post_def, lframe_refl, dstmt_tags] >>
  every_case_tac >> fs[scells_def]);
(* If *)
val _ = e (Cases_on `w2n h = 7`);
val _ = e (fs ss6 >> qunabbrev_tac `B7` >> fs ss6 >> Cases_on `4 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> run >>
  ctacS [] [] [] side6 >> fs ss6 >> dpost >> Cases_on `dexp n (DROP (q + 1) WS)`);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 7 >> simp[dstmt_tags] >>
  irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[]);
val _ = e (Cases_on `x` >> fs[] >> rename1 `dexp n (DROP (q + 1) WS) = SOME (e1, r1)` >> Cases_on `p + 4 + ecells e1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >>
  `M'' (ix L 2) = Word (ix L (8 + (p + (ecells e1 + 4))))` by fs[lst_def] >>
  run >> ihs >> fs ss6 >> spost >> Cases_on `dstmt n T (DROP q1 WS)`);
val chainI2 = irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[] >>
  irule lframe_trans >> qexistsl_tac [`M''`, `p + (ecells e1 + 4)`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 7 >> simp[dstmt_tags] >> chainI2);
val _ = e (Cases_on `x` >> fs[] >> rename1 `dstmt n T (DROP q1 WS) = SOME (s1, r2)` >> Cases_on `p + (ecells e1 + 4) + scells s1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r2 = DROP q2 WS` >> dnz ``s1:stmt`` >>
  `M''' (ix L 2) = Word (ix L (8 + (p + (ecells e1 + 4) + scells s1)))` by fs[lst_def] >>
  run >> ihs >> fs ss6 >> spost >> Cases_on `dstmt n T (DROP q2 WS)`);
val chainI3 = irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[] >>
  irule lframe_trans >> qexistsl_tac [`M''`, `p + (ecells e1 + 4)`] >> simp[] >>
  irule lframe_trans >> qexistsl_tac [`M'''`, `p + (ecells e1 + 4) + scells s1`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 7 >> simp[dstmt_tags] >> chainI3);
val _ = e (Cases_on `x` >> fs[] >> rename1 `dstmt n T (DROP q2 WS) = SOME (s2, r3)` >>
  Cases_on `p + (ecells e1 + 4) + scells s1 + scells s2 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r3 = DROP q3 WS` >> dnz ``s2:stmt`` >> run >> simp[state_component_equality] >> hval 7 >>
  `dstmt (SUC n) (fw <> 0w) (DROP q WS) = SOME (If e1 s1 s2, r3)` by simp[dstmt_tags]);
val iclose = simp sp2 >> conj_tac >- chainI3 >>
  conj_tac >- (`sdepth s1 < 18446744073709551616 /\ sdepth s2 < 18446744073709551616` by fs[] >> TRY (qpat_x_assum `~(_ <+ _)` mp_tac) >> TRY (qpat_x_assum `_ <+ _` mp_tac) >> simp[lo_n2w] >> rw[MAX_DEF] >> fs[]) >>
  qexists_tac `q3` >> simp[] >> rpt conj_tac
  >- (qpat_x_assum `lst M'''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM])
  >- (irule exp_at_mono >> qexists_tac `nodes L (p + 4) (p + (ecells e1 + 4) + scells s1)` >> simp[nodes_sub, exp_at_upd, nodes_mem] >>
      irule exp_at_frame >> qexists_tac `M'''` >> conj_tac
      >- (qpat_x_assum `lframe L cap _ M''' M''''` (fn th => mp_tac (nf2s `p + 4` th)) >> simp[]) >>
      irule exp_at_mono >> qexists_tac `nodes L (p + 4) (p + (ecells e1 + 4))` >> simp[nodes_sub] >>
      irule exp_at_frame >> qexists_tac `M''` >> simp[] >>
      qpat_x_assum `lframe L cap _ M'' M'''` (fn th => mp_tac (nf2s `p + 4` th)) >> simp[])
  >- (irule stmt_at_mono >> qexists_tac `nodes L (p + (ecells e1 + 4)) (p + (ecells e1 + 4) + scells s1)` >>
      simp[nodes_sub, stmt_at_upd, nodes_mem] >>
      irule stmt_at_frame >> qexists_tac `M'''` >> simp[] >>
      qpat_x_assum `lframe L cap _ M''' M''''` (fn th => mp_tac (nf2s `p + (ecells e1 + 4)` th)) >> simp[])
  >- (irule stmt_at_mono >> qexists_tac `nodes L (p + (ecells e1 + 4) + scells s1) (p + (ecells e1 + 4) + scells s1 + scells s2)` >>
      simp[nodes_sub, stmt_at_upd, nodes_mem]);
val _ = e iclose;
val _ = e iclose;
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 7 >> simp[dstmt_tags, scells_def] >> chainI3);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 7 >> simp[dstmt_tags] >>
  conj_tac >- chainI2 >> every_case_tac >> fs[scells_def]);
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 7 >> simp[dstmt_tags] >>
  conj_tac >- (irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[]) >> every_case_tac >> fs[scells_def]);
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 7 >> simp[state_component_equality, dstmt_post_def, lframe_refl, dstmt_tags] >>
  every_case_tac >> fs[scells_def]);
(* Loop *)
val _ = e (Cases_on `w2n h = 8`);
val _ = e (fs ss6 >> qunabbrev_tac `B8` >> fs ss6 >> Cases_on `3 <= LENGTH WS - q /\ 4 + 8 + p <= cap`);
val _ = e (ctac [call_grab_ok] [] side6 >> fs ss6 >> rfacts2 >> run >> ctac [call_reg_ok] [] side6 >> fs ss6 >> run >>
  ihs >> fs ss6 >> spost >> Cases_on `dstmt n (fw <> 0w) (DROP (q + 3) WS)`);
val chainP = irule lframe_trans >> qexistsl_tac [`M'`, `p + 4`] >> simp[] >> irule lframe_trans >> qexistsl_tac [`M''`, `p + 4`] >> simp[];
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 8 >> simp[dstmt_tags] >> chainP);
val _ = e (Cases_on `x'` >> fs[] >> rename1 `dstmt n (fw <> 0w) (DROP (q + 3) WS) = SOME (s1, r1)` >> Cases_on `p + 4 + scells s1 + 8 <= cap`);
val _ = e (fs[] >> rename1 `r1 = DROP q1 WS` >> dnz ``s1:stmt`` >> run >> simp[state_component_equality, word_add_n2w] >> hval 8 >>
  `dstmt (SUC n) (fw <> 0w) (DROP q WS) = SOME (Loop (w2n x) (w2n y) s1, r1)` by simp[dstmt_tags] >>
  simp sp2 >> conj_tac >- chainP >> qexists_tac `q1` >> simp[w2w_def] >> conj_tac
  >- (qpat_x_assum `lst M''' _ _ _ _ _ _ _` mp_tac >> simp[AC MAX_ASSOC MAX_COMM])
  >- (irule stmt_at_mono >> qexists_tac `nodes L (p + 4) (p + (scells s1 + 4))` >> simp[nodes_sub, stmt_at_upd, nodes_mem]));
val _ = e (fs[] >> run >> simp[state_component_equality, dstmt_post_def] >> hval 8 >> simp[dstmt_tags, scells_def] >> chainP);
val _ = e (ctac [call_grab_no] [] side6 >> fs ss6 >> hval 8 >> simp[state_component_equality, dstmt_post_def, lframe_refl] >> nogrow3 8);
(* bad *)
val _ = e (`9 <= w2n h` by decide_tac >> fs ss6 >> simp[state_component_equality, dstmt_post_def, lframe_refl, dstmt_bad]);
val dstmt_correct = save_thm ("dstmt_correct", top_thm ());
val _ = drop ();

(* ---- load ---- *)

(* What a load leaves in the block at L: the body's tree in the nodes from L+64, the registers it names, the frames it needs and the
   workgroup memory's size. *)
Definition load_at_def:
  load_at (M : word64 -> 64 word_lab) L (k : kernel) <=>
    M (ix L 4) = Word (n2w (snr k.body)) /\ M (ix L 5) = Word (ix L 8) /\ M (ix L 6) = Word (n2w (sdepth k.body)) /\
    M (ix L 7) = Word (n2w k.shared) /\ stmt_at M (nodes L 0 (scells k.body)) (ix L 8) k.body
End

val call_dstmt0 = Q.INST [`n` |-> `LENGTH WS - 1`] (SPEC_ALL (MATCH_MP call_dstmt_of (Q.SPEC `n` dstmt_correct)));
val dkernel_eq = prove(``WS <> [] ==> dkernel WS =
    case dstmt (LENGTH WS - 1) F (DROP 1 WS) of
      SOME (s, r) => if r = [] then SOME <| body := s ; shared := w2n (EL 0 WS) |> else NONE
    | NONE => NONE``,
  Cases_on `WS` >> simp[dkernel_def] >> every_case_tac >> fs[]);
val lframe_out = prove(``lframe L cap p M M' /\ (!i. i < cap ==> x <> ix L i) ==> M' x = M x``,
  rw[lframe_def] >> first_x_assum irule >> metis_tac[]);
val _ = g `lgeom t.memaddrs L wa WS cap /\ (!i. i < LENGTH WS ==> t.memory (ix wa i) = Word (w2w (EL i WS))) /\ load_in t.code /\
  t.locals = FEMPTY |+ («L», ValWord L) |+ («kw», ValWord wa) |+ («n», ValWord (n2w (LENGTH WS))) |+ («cap», ValWord (n2w cap)) /\
  4 * LENGTH WS + 2 <= t.clock ==>
  ?ck M' rv. evaluate (load_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord rv)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
    ck <= t.clock /\ t.clock <= ck + 4 * LENGTH WS + 2 /\
    (!x. (!i. i < cap ==> x <> ix L i) ==> M' x = t.memory x) /\
    case dkernel WS of NONE => rv = 0w | SOME k => if scells k.body + 8 <= cap then rv = 1w /\ load_at M' L k /\ t.clock <= ck + 4 * LENGTH WS + 2 else rv = 0w`;
val _ = e (strip_tac >> `LENGTH WS < 2 ** 61 /\ cap < 2 ** 61` by fs[lgeom_def] >>
  `!i j. i < LENGTH WS /\ j < cap ==> ix wa i <> ix L j /\ ix L j <> ix wa i` by fs[lgeom_def] >>
  `(!i. i < cap ==> ix L i IN t.memaddrs) /\ (!i. i < LENGTH WS ==> ix wa i IN t.memaddrs)` by fs[lgeom_def] >>
  simp[load_body_def] >> Cases_on `WS = []`
  >- (fs ss6 >> qexistsl_tac [`t.clock`, `t.memory`] >> simp[state_component_equality, dkernel_def]) >>
  Cases_on `cap < 8`
  >- (`LENGTH WS <> 0` by (Cases_on `WS` >> fs[]) >> fs ss6 >> qexistsl_tac [`t.clock`, `t.memory`] >>
      simp[state_component_equality, dkernel_def] >> every_case_tac >> fs[] >> rw[] >>
      qspec_then `q` mp_tac sdepth_bounds >> simp[]));
val _ = e (`8 <= cap /\ 0 < LENGTH WS /\ LENGTH WS - 1 < 2 ** 64 /\ cap - 8 < 2 ** 64 /\ LENGTH WS < 2 ** 64 /\ cap < 2 ** 64` by
     (Cases_on `WS` >> fs[]) >> `L IN t.memaddrs` by (`ix L 0 IN t.memaddrs` by fs[] >> fs[ix_lit]) >> fs ss6 >> run);
val _ = e (qabbrev_tac `M1 = (ix L 4 =+ Word 0w) ((ix L 3 =+ Word (n2w (cap - 8))) ((ix L 2 =+ Word (ix L 8))
     ((ix L 1 =+ Word (n2w (LENGTH WS - 1))) ((L =+ Word (ix wa 1)) t.memory))))` >>
  `!i. i < LENGTH WS ==> L <> ix wa i` by (rpt strip_tac >> qpat_x_assum `!i j. _ ==> ix wa i <> ix L j /\ _` (qspecl_then [`i`, `0`] mp_tac) >> simp[ix_lit]) >>
  `lst M1 L wa WS cap 1 0 0` by (simp[Abbr `M1`, lst_def] >> simp (w2w_def :: lss)) >>
  ctac [call_dstmt0] [] side6);
val _ = e (simp[dkernel_eq] >> spost >> fs[] >> Cases_on `dstmt (LENGTH WS - 1) F (DROP 1 WS)`);
val fr_tac = rpt strip_tac >>
  qpat_x_assum `lframe _ _ _ M1 M'` (fn lf => qpat_assum `!i. i < cap ==> x <> _` (fn h => assume_tac (MATCH_MP lframe_out (CONJ lf h)))) >>
  `!i. i < 8 ==> ix L i <> x` by (rpt strip_tac >> qpat_x_assum `!i. i < cap ==> x <> _` (qspec_then `i` mp_tac) >> simp[]) >>
  qpat_x_assum `!i. i < 8 ==> _` (fn th => map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [ix_lit] (Q.SPEC i th))) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  asm_simp_tac std_ss [Abbr `M1`, APPLY_UPDATE_THM] >> fs[] >> rfs[];
val _ = e (fs[] >> run >> simp[state_component_equality] >> fr_tac);
val _ = e (rename1 `dstmt _ F (DROP 1 WS) = SOME pr` >> PairCases_on `pr` >> rename1 `dstmt _ F (DROP 1 WS) = SOME (s, r)` >> fs[] >>
  Cases_on `scells s + 8 <= cap`);
val _ = e (fs[] >> dnz ``s:stmt`` >> `M' (ix L 1) = Word (n2w (LENGTH WS - q'))` by fs[lst_def] >> Cases_on `q' = LENGTH WS`);
val _ = e (`r = []` by simp[DROP_LENGTH_TOO_LONG] >> `M' (ix wa 0) = Word (w2w (EL 0 WS))` by fs[lst_def] >>
  `ix L 5 <> wa /\ ix L 6 <> wa /\ ix L 7 <> wa` by (rpt conj_tac >>
     qpat_x_assum `!i j. _ ==> ix wa i <> ix L j /\ _` (fn th => map_every (fn j => mp_tac (Q.SPECL [`0`, j] th)) [`5`, `6`, `7`]) >> simp[ix_lit]) >>
  `wa IN t.memaddrs /\ M' wa = Word (w2w (HD WS))` by (qpat_x_assum `!i. i < LENGTH WS ==> ix wa i IN _` (qspec_then `0` mp_tac) >>
     fs[ix_lit] >> Cases_on `WS` >> fs[]) >>
  fs[] >> run >>
  simp[state_component_equality] >> rpt conj_tac);
val _ = e fr_tac;
val _ = e (simp ([load_at_def, stmt_at_upd, nodes_mem, w2w_def] @ lss) >> fs[lst_def]);
val _ = e (`DROP q' WS <> []` by simp[DROP_NIL] >> fs[] >> run >>
  simp[state_component_equality] >> fr_tac);
val _ = e (fs[] >> run >> simp[state_component_equality] >> Cases_on `r = []` >> fs[] >> fr_tac);
val load_correct = save_thm ("load_correct", top_thm ());
val _ = drop ();

(* ---- prep ---- *)

val ix_lit2 = prove(``(b + 72w = ix b 9) /\ (b + 80w = ix b 10) /\ (b + 88w = ix b 11) /\ (b + 96w = ix b 12) /\
   (b + 104w = ix b 13) /\ (b + 112w = ix b 14) /\ (b + 120w = ix b 15) /\ (b + 128w = ix b 16) /\ (b + 136w = ix b 17) /\
   (b + 144w = ix b 18) /\ (b + 152w = ix b 19) /\ (b + 160w = ix b 20) /\ (b + 168w = ix b 21) /\ (b + 176w = ix b 22) /\
   (b + 184w = ix b 23) /\ (b + 192w = ix b 24)``, rewrite_tac[ix_def] >> EVAL_TAC);
val prep_mem_def = Define `
  prep_mem (M : word64 -> 64 word_lab) k ar nr d ba sh gs ng =
    (ix k 13 =+ Word (n2w ng)) ((ix k 12 =+ Word (n2w gs)) ((ix k 9 =+ Word (n2w sh))
      ((ix k 8 =+ Word (ix ar (gs * nr + gs * d * 5 + gs))) ((ix k 5 =+ Word ba) ((ix k 4 =+ Word (n2w d))
      ((ix k 3 =+ Word (ix ar (gs * nr + gs * d * 5))) ((ix k 2 =+ Word (ix ar (gs * nr))) ((ix k 1 =+ Word (n2w nr))
      ((k =+ Word ar) M)))))))))`;
val _ = g `(!c. c < 25 ==> ix k c IN t.memaddrs) /\ ix L 4 IN t.memaddrs /\ ix L 5 IN t.memaddrs /\ ix L 6 IN t.memaddrs /\
  ix L 7 IN t.memaddrs /\ (!c i. c < 25 /\ 4 <= i /\ i < 8 ==> ix k c <> ix L i) /\
  t.memory (ix L 4) = Word (n2w nr) /\ t.memory (ix L 5) = Word ba /\ t.memory (ix L 6) = Word (n2w d) /\
  t.memory (ix L 7) = Word (n2w sh) /\ nr < 2 ** 64 /\ d < 2 ** 64 /\ sh < 2 ** 32 /\ gs < 2 ** 64 /\ ng < 2 ** 64 /\ asz < 2 ** 64 /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («L», ValWord L) |+ («ar», ValWord ar) |+ («asz», ValWord (n2w asz)) |+
             («gs», ValWord (n2w gs)) |+ («ng», ValWord (n2w ng)) ==>
  ?rv M'. evaluate (prep_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord rv)), t with <|locals := FEMPTY; memory := M'|>) /\
    if 0 < gs /\ 0 < ng /\ gs < 2 ** 24 /\ nr < 2 ** 24 /\ d < 2 ** 24 /\ gs * nr + gs * d * 5 + gs + sh <= asz then
      rv = 1w /\ M' = prep_mem t.memory k ar nr d ba sh gs ng
    else rv = 0w /\ M' = t.memory`;
val _ = e (strip_tac >> `!c. c < 25 ==> ix k c <> ix L 5` by simp[] >>
  map_every (fn c => assume_tac (SIMP_RULE (srw_ss()) [ix_lit] (Q.SPEC c (ASSUME ``!c. c < 25 ==> ix k c <> ix L 5``)))) [`0`,`1`,`2`,`3`,`4`] >>
  `ix k 0 IN t.memaddrs` by simp[] >> fs[ix_lit] >>
  simp[prep_body_def] >> Cases_on `0 < gs /\ 0 < ng /\ gs < 2 ** 24 /\ nr < 2 ** 24 /\ d < 2 ** 24 /\ gs * nr + gs * d * 5 + gs + sh <= asz`);
val _ = e (fs ([ix_lit2, word_mul_n2w, word_add_n2w] @ ss6) >> run);
val ixa = prove(``ix (b + n2w (40 * m)) i = ix b (5 * m + i)``,
  rewrite_tac[ix_def] >> `8 * (5 * m + i) = 40 * m + 8 * i` by decide_tac >>
  asm_rewrite_tac[GSYM word_add_n2w, WORD_ADD_ASSOC]);
val _ = e (rewrite_tac[ixa]);
val _ = e (`5 * (d * gs) + (gs + gs * nr) = gs * nr + gs * d * 5 + gs /\ 5 * (d * gs) + gs * nr = gs * nr + gs * d * 5` by simp[]);
val _ = e (pop_assum (fn th => rewrite_tac[th]));
val _ = e (rewrite_tac[prep_mem_def] >> simp[state_component_equality]);
val sz_tac =
  `gs * nr <= 16777215 * 16777215 /\ d * gs <= 16777215 * 16777215` by (conj_tac >> irule LESS_MONO_MULT2 >> simp[]) >>
  `(n2w gs + n2w sh + 5w * (n2w d * n2w gs) + n2w gs * n2w nr : word64) = n2w (gs + sh + 5 * (d * gs) + gs * nr)` by
     simp[word_mul_n2w, word_add_n2w] >>
  `gs + sh + 5 * (d * gs) + gs * nr < 18446744073709551616` by decide_tac >>
  fs[word_lo_n2w] >> rfs[arithmeticTheory.LESS_MOD];
val _ = e (`asz MOD 18446744073709551616 = asz` by simp[] >> simp ss6 >> run >> simp[state_component_equality] >> fs[] >> sz_tac);
val prep_correct = save_thm ("prep_correct", top_thm ());
val _ = drop ();
