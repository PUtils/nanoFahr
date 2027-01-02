(* Backend W, NTL to WebAssembly (docs/design/translator-wasm.md): a block of code for each pc, the function they sit in, and
   what a block does.

   The block at pc j covers a path of instructions, j and then the target of each exit that has only one, as far as a bound chosen
   per pc (cov). The whole path's fuel is charged at once; a check that fails on the way gives back the fuel of the instructions not
   run, the failing one included, and hands it over. The path's last exit sets the pc and goes back to the dispatch, or falls into
   the next block's code when its target is the next pc.

   The function: the registers and the rest loaded from the control block, then a loop around the dispatch: a br_table on the pc
   over n nested blocks, after the end of the k-th of which block k's code starts, and after all of them the hand-over, which
   writes the state back, calls the import, reads it back, and returns unless the machine still runs.

   block_correct holds for any choice of bounds, so whatever chooses them is not in the proof. *)
Theory wasmBlock
Ancestors
  machine ntl theorems wasmCore wasmStep wasmLower wasmCtx wasmIns list rich_list arithmetic words
Libs
  wordsLib

(* ---- The path, its code and its exit ---- *)

Definition path_def:
  path p 0 i = [] /\
  path p (SUC k) i =
    if ~(i < p.code_len) then []
    else case fetch p i of
         | NONE => []
         | SOME ins =>
             if ok_ins p.code_len i ins then
               i :: (case SND (tr_instr i ins) of XGoto t pc => path p k t | _ => [])
             else []
End

(* nb blocks; this is block j's, dh labels inside the hand-over's and one more inside the loop's. *)
Definition exit_code_def:
  exit_code nb (j : num) (i : num) dh x =
    case x of
    | XGoto t pc => if t = j + 1 then [] else [Const (I64 (n2w t)); LocalSet l_pc; Br (dh + 1)]
    | XBranch a t1 t2 pc =>
        [Const (I64 (n2w t1)); Const (I64 (n2w t2)); LocalGet (lreg a); Const (I64 0w); Relop T_i64 Ne; Select;
         LocalSet l_pc; Br (dh + 1)]
    | XJump a pc =>
        [LocalGet (lreg a); Const (I64 (n2w nb)); Relop T_i64 GeU; If BNone (stub i 1 (dh + 1)) [];
         LocalGet (lreg a); LocalSet l_pc; Br (dh + 1)]
    | _ => []
End

Definition body_def:
  body nb p j dh [] = [] /\
  body nb p j dh (i :: ps) =
    let ins = THE (fetch p i) in
      ins_code i (LENGTH (i :: ps)) dh ins ++
      (if ps = [] then exit_code nb j i dh (SND (tr_instr i ins)) else body nb p j dh ps)
End

Definition charge_code_def:
  charge_code m j dh =
    [LocalGet l_fuel; Const (I64 (n2w m)); Relop T_i64 LtU; If BNone (stub j 0 (dh + 1)) [];
     LocalGet l_fuel; Const (I64 (n2w m)); Binop T_i64 Sub; LocalSet l_fuel]
End

Definition block_def:
  block nb cov p j =
    let ps = path p (MIN (cov j) 4096) j ; dh = nb - 1 - j in
      if ps = [] then stub j 0 dh else charge_code (LENGTH ps) j dh ++ body nb p j dh ps
End

(* ---- The function ---- *)

(* The register block's address, then each register from it. *)
Definition rb_code_def:
  rb_code = [LocalGet 0; Load T_i64 32; Cvt WrapI64; LocalSet l_rb]
End

Definition get_regs_def:
  get_regs js = FLAT (MAP (\j. [LocalGet l_rb; Load T_i64 (8 * j); LocalSet (lreg j)]) js)
End

Definition put_regs_def:
  put_regs js = FLAT (MAP (\j. [LocalGet l_rb; LocalGet (lreg j); Store T_i64 (8 * j)]) js)
End

(* The limit for d + 1 bytes from the size in local 22: size - d, or 0 if that is negative. *)
Definition lim_code_def:
  lim_code (d : num) l =
    [LocalGet 22; Const (I64 (n2w d)); Binop T_i64 Sub; Const (I64 0w); LocalGet 22; Const (I64 (n2w d)); Relop T_i64 GeU;
     Select; LocalSet l]
End

Definition reload_code_def:
  reload_code =
    rb_code ++ get_regs (GENLIST I 16) ++
    [LocalGet 0; Load T_i64 0; LocalSet l_pc; LocalGet 0; Load T_i64 8; LocalSet l_fuel;
     LocalGet 0; Load T_i64 40; LocalSet l_base; LocalGet 0; Load T_i64 48; LocalSet 22] ++
    lim_code 1 23 ++ lim_code 3 24 ++ lim_code 7 25
End

Definition save_code_def:
  save_code = put_regs (GENLIST I 16) ++ [LocalGet 0; LocalGet l_pc; Store T_i64 0; LocalGet 0; LocalGet l_fuel; Store T_i64 8]
End

(* Out, d labels up, unless the status is 0, Running. *)
Definition status_code_def:
  status_code d = [LocalGet 0; Load T_i64 16; Const (I64 0w); Relop T_i64 Ne; BrIf d]
End

Definition hand_code_def:
  hand_code = save_code ++ [LocalGet 0; Call 0] ++ reload_code ++ status_code 1 ++ [Br 0]
End

(* To block pc when pc < nb, else to the hand-over. *)
Definition dispatch_code_def:
  dispatch_code nb =
    [LocalGet l_pc; Cvt WrapI64; Const (I32 (n2w nb)); LocalGet l_pc; Const (I64 (n2w nb)); Relop T_i64 LtU; Select;
     BrTable (GENLIST I nb) nb]
End

Definition codes_def:
  codes nb cov p = GENLIST (block nb cov p) nb
End

Definition lbody_def:
  lbody nb cov p = Block BNone (build (dispatch_code nb) (codes nb cov p)) :: hand_code
End

Definition outer_def:
  outer lb = [(0n, [Loop BNone lb], ([] : instr list)); (0n, ([] : instr list), ([] : instr list))]
End

(* The labels around block k's code. *)
Definition bfs_def:
  bfs cs hc lb k = MAP fr (DROP (SUC k) cs) ++ fr hc :: outer lb
End

Theorem zeros_bfs:
  zeros (bfs cs hc lb k)
Proof
  simp [zeros_def, bfs_def, outer_def, EVERY_MAP, fr_def]
QED

Theorem bfs_facts:
  k < LENGTH cs ==>
  LENGTH (bfs cs hc lb k) = LENGTH cs - k + 2 /\
  EL (LENGTH cs - 1 - k) (bfs cs hc lb k) = (0, [], hc) /\
  EL (LENGTH cs - k) (bfs cs hc lb k) = (0, [Loop BNone lb], []) /\
  DROP (LENGTH cs - k) (bfs cs hc lb k) = outer lb /\
  DROP (LENGTH cs - k + 1) (bfs cs hc lb k) = [(0, [], [])]
Proof
  strip_tac >> `LENGTH (MAP fr (DROP (SUC k) cs)) = LENGTH cs - 1 - k` by simp [] >>
  simp [bfs_def, outer_def] >> rpt conj_tac
  >- simp [EL_APPEND2, fr_def]
  >- (`LENGTH cs - k = (LENGTH cs - 1 - k) + 1` by decide_tac >> pop_assum SUBST1_TAC >> simp [EL_APPEND2])
  >- (`LENGTH cs - k = (LENGTH cs - 1 - k) + 1` by decide_tac >> pop_assum SUBST1_TAC >>
      simp [DROP_APPEND, DROP_LENGTH_TOO_LONG])
  >> `LENGTH cs - k + 1 = (LENGTH cs - 1 - k) + 2` by decide_tac >> pop_assum SUBST1_TAC >>
  simp [DROP_APPEND, DROP_LENGTH_TOO_LONG]
QED

Theorem bfs_next:
  SUC k < LENGTH cs ==> bfs cs hc lb k = fr (EL (SUC k) cs) :: bfs cs hc lb (SUC k)
Proof
  rw [bfs_def] >> `DROP (SUC k) cs = EL (SUC k) cs :: DROP (SUC k + 1) cs` by (irule DROP_EL_CONS >> simp []) >>
  simp [ADD1]
QED

(* Where the run is: at block k's code, at the loop's head with the pc in local 20, or at the hand-over's code. *)
Definition blk_es_def:
  blk_es nb cov p k = plug (bfs (codes nb cov p) hand_code (lbody nb cov p) k) (EL k (codes nb cov p))
End

Definition head_es_def:
  head_es nb cov p = plug (outer (lbody nb cov p)) (lbody nb cov p)
End

Definition hand_es_def:
  hand_es nb cov p = plug (outer (lbody nb cov p)) hand_code
End

Definition arrive_def:
  arrive nb cov cx p s (c : 'h cfg) es <=>
    wrel cx p s c /\ s.stat = Running /\ s.pc < nb /\
    (es = blk_es nb cov p s.pc \/ (es = head_es nb cov p /\ EL l_pc c.locals = I64 (n2w s.pc)))
End

Definition handp_def:
  handp nb cov cx p s (c : 'h cfg) es <=>
    wrel cx p s c /\ s.stat = Running /\ es = hand_es nb cov p /\ EL l_pc c.locals = I64 (n2w s.pc) /\ s.pc < 2 ** 64
End

Definition path_post_def:
  path_post fo host imports (hf : 'w hostfn) nb cov cx p s (w : 'w) (c : 'w cfg) es strict <=>
    ?jn s' c' es'. RTC (rnext imports hf) (c, es) (c', es') /\ out cx p c c' /\ run fo host jn p s w = (s', w) /\
                   ((strict ==> 0 < jn) /\ arrive nb cov cx p s' c' es' \/ handp nb cov cx p s' c' es')
End

(* ---- The path runs on: each instruction is translated, and each but the last goes to the next ---- *)

Definition chain_def:
  chain p [] = T /\
  chain p (i :: ps) =
    (i < p.code_len /\ (?ins. fetch p i = SOME ins /\ ok_ins p.code_len i ins /\
       (ps <> [] ==> ?pc. SND (tr_instr i ins) = XGoto (HD ps) pc)) /\ chain p ps)
End

Theorem path_hd[local]:
  path p k i <> [] ==> HD (path p k i) = i
Proof
  Cases_on `k` >> rw [path_def] >> BasicProvers.EVERY_CASE_TAC >> fs []
QED

Theorem path_chain:
  !k i. chain p (path p k i)
Proof
  Induct >> rw [path_def, chain_def] >> Cases_on `fetch p i` >> rw [chain_def] >> fs []
  >- (Cases_on `SND (tr_instr i x)` >> fs [] >> metis_tac [path_hd])
  >> Cases_on `SND (tr_instr i x)` >> simp [chain_def]
QED

Theorem path_len:
  !k i. LENGTH (path p k i) <= k
Proof
  Induct >> rw [path_def] >> Cases_on `fetch p i` >> rw [] >> Cases_on `SND (tr_instr i x)` >> simp []
QED

(* ---- One machine step, from the operations and the exit ---- *)

(* The operations do not read the fuel, so they may run with any. *)
Theorem ops_fuel[local]:
  ok_ins n i ins /\ nops_eval fo host p (FST (tr_instr i ins)) (s with fuel := f) w = (INL s1, w) ==>
  nops_eval fo host p (FST (tr_instr i ins)) (s with fuel := g) w = (INL (s1 with fuel := g), w) /\ s1.fuel = f /\ s1.stat = s.stat
Proof
  Cases_on `ins` >>
  simp_tac (srw_ss()) [ok_ins_def, tr_instr_def, nops_eval_def, nop_eval_def, LET_THM, set_r_def, ea_def, stop_def] >>
  rpt COND_CASES_TAC >> simp_tac (srw_ss()) [] >>
  rpt (disch_then (map_every (fn th => if is_eq (concl th) andalso is_var (rhs (concl th)) then SUBST_ALL_TAC (SYM th)
                                       else if is_eq (concl th) andalso is_var (lhs (concl th)) then SUBST_ALL_TAC th
                                       else assume_tac th) o CONJUNCTS)) >>
  simp_tac (srw_ss()) []
QED

Theorem step_ins:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ ok_ins p.code_len s.pc ins /\ 0 < s.fuel /\
  nops_eval fo host p (FST (tr_instr s.pc ins)) (s with fuel := f) w = (INL s1, w) ==>
  step fo host p s w = (nexit_eval p (s1 with fuel := s.fuel - 1) (SND (tr_instr s.pc ins)), w) /\
  s1.fuel = f /\ s1.stat = Running
Proof
  strip_tac >> drule_all (Q.GEN `g` ops_fuel) >> disch_then (qspec_then `s.fuel - 1` strip_assume_tac) >>
  `cost ins = 1` by (qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp [ok_ins_def, cost_def, opcode_cost_def]) >>
  `~is_q64 ins` by (qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp [ok_ins_def, isolationTheory.is_q64_def]) >>
  `~(s.fuel < 1)` by decide_tac >> Cases_on `tr_instr s.pc ins` >>
  `step fo host p s w = nstep fo host p (translate p) s w` by (irule (GSYM nstep_step_fetch) >> simp []) >>
  pop_assum SUBST1_TAC >>
  fs [nstep_def, translate_def, tr_block_def, nops_eval_def, nop_eval_def]
QED

Theorem run_1[local]:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

(* ---- The exits ---- *)

val run_ss = [rrun_bind, rstep_def, red_def, step_instr_def, binop_def, ibinop_def, relop_def, cvt_def, extend_def, eqz_def,
              bt_arity_def, is_val_def, EVERY_DEF, irelop_def, EL_LUPDATE, b32_def, stub_def];

Theorem wrel_pc[local]:
  wrel cx p s' (c with locals := LUPDATE v l_pc c.locals) <=> wrel cx p s' c
Proof
  simp [wrel_def, regs_rel_def, EL_LUPDATE, l_pc_def, l_fuel_def, l_base_def, l_rb_def, lreg_def, n_locals_def]
QED

Theorem wrel_vm[local]:
  s'.regs = s.regs /\ s'.mem = s.mem /\ s'.fuel = s.fuel ==> (wrel cx p s' c <=> wrel cx p s c)
Proof
  rw [wrel_def, regs_rel_def]
QED

(* To the dispatch: br out of the hand-over's label and to the loop's, then into the loop again. *)
Theorem to_head[local]:
  j < nb /\ LENGTH (codes nb cov p) = nb /\
  red imports hf c [] es = RBreak (nb - 1 - j + 1) [] ==>
  RTC (rnext imports hf) (c, plug (bfs (codes nb cov p) hand_code (lbody nb cov p) j) es) (c, head_es nb cov p)
Proof
  strip_tac >> qabbrev_tac `cs = codes nb cov p` >> qabbrev_tac `lb = lbody nb cov p` >>
  `j < LENGTH cs` by simp [] >> drule bfs_facts >> disch_then (qspecl_then [`lb`, `hand_code`] strip_assume_tac) >>
  irule rtc_rnext_step >> qexists_tac `(c, plug [(0, [], [])] [Loop BNone lb])` >> reverse conj_tac
  >- (`nb - 1 - j + 1 = LENGTH cs - j` by simp [] >>
      mp_tac (Q.INST [`fs` |-> `bfs cs hand_code lb j`, `d` |-> `LENGTH (cs:instr list list) - j`, `n` |-> `0`,
                      `k` |-> `[Loop BNone lb]`, `r` |-> `[]:instr list`] rnext_break) >>
      impl_tac >- (rpt conj_tac >> fs [zeros_bfs]) >>
      rewrite_tac [ADD1, APPEND_NIL] >> qpat_x_assum `DROP (_ + 1) _ = _` (fn th => rewrite_tac [th])) >>
  irule relationTheory.RTC_SINGLE >> simp [head_es_def, outer_def] >> `[Loop BNone lb] = Loop BNone lb :: []` by simp [] >>
  pop_assum SUBST1_TAC >> simp [rnext_loop, Abbr `lb`]
QED

Definition mid_def:
  mid cx p k s c <=> wrel cx p (s with fuel := s.fuel - k) c /\ k <= s.fuel /\ s.fuel < 2 ** 64
End

Theorem codes_len:
  LENGTH (codes nb cov p) = nb
Proof
  simp [codes_def]
QED

Theorem codes_el:
  k < nb ==> EL k (codes nb cov p) = block nb cov p k
Proof
  simp [codes_def, EL_GENLIST]
QED

(* The three exits, each from s1, the state after the last instruction's operations. *)
Theorem goto_exit[local]:
  wrel cx p s1 c /\ s1.stat = Running /\ t < p.code_len /\ j < p.code_len ==>
  ?c' es'. RTC (rnext imports hf)
             (c, plug (bfs (codes p.code_len cov p) hand_code (lbody p.code_len cov p) j)
                      (exit_code p.code_len j i (p.code_len - 1 - j) (XGoto t pc))) (c', es') /\
           out cx p c c' /\ (arrive p.code_len cov cx p (nexit_eval p s1 (XGoto t pc)) c' es' \/ Q)
Proof
  strip_tac >> `LENGTH (codes p.code_len cov p) = p.code_len` by simp [codes_len] >>
  mp_tac (Q.INST [`cs` |-> `codes p.code_len cov p`, `k` |-> `j`, `lb` |-> `lbody p.code_len cov p`, `hc` |-> `hand_code`] bfs_facts) >>
  impl_tac >- simp [] >> strip_tac >>
  imp_res_tac wrel_len >> simp [exit_code_def, nexit_eval_def, jump_def] >> IF_CASES_TAC
  >- (qexistsl_tac [`c`, `blk_es p.code_len cov p t`] >> simp [out_refl, arrive_def] >> conj_tac
      >- (irule relationTheory.RTC_SINGLE >>
          mp_tac (Q.INST [`cs` |-> `codes p.code_len cov p`, `k` |-> `j`, `lb` |-> `lbody p.code_len cov p`, `hc` |-> `hand_code`] bfs_next) >>
          impl_tac >- simp [] >> disch_then SUBST1_TAC >> simp [blk_es_def, fr_def, rnext_exit, ADD1]) >>
      disj1_tac >> irule (iffRL wrel_vm) >> qexists_tac `s1` >> simp []) >>
  qexistsl_tac [`c with locals := LUPDATE (I64 (n2w t)) l_pc c.locals`, `head_es p.code_len cov p`] >>
  simp [arrive_def, out_mem, EL_LUPDATE, wrel_pc] >>
  conj_tac >> TRY (disj1_tac >> irule (iffRL wrel_vm) >> qexists_tac `s1` >> simp [] >> NO_TAC) >>
  irule rtc_rnext_trans >> qexists_tac `(c with locals := LUPDATE (I64 (n2w t)) l_pc c.locals,
       plug (bfs (codes p.code_len cov p) hand_code (lbody p.code_len cov p) j) [Br (p.code_len - j)])` >>
  conj_tac >> TRY (irule to_head >> simp [red_br, codes_len] >> NO_TAC) >>
  irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `1` >> simp run_ss
QED

Theorem branch_exit[local]:
  wrel cx p s1 c /\ s1.stat = Running /\ t1 < p.code_len /\ t2 < p.code_len /\ a < 16 /\ j < p.code_len ==>
  ?c' es'. RTC (rnext imports hf)
             (c, plug (bfs (codes p.code_len cov p) hand_code (lbody p.code_len cov p) j)
                      (exit_code p.code_len j i (p.code_len - 1 - j) (XBranch a t1 t2 pc))) (c', es') /\
           out cx p c c' /\ (arrive p.code_len cov cx p (nexit_eval p s1 (XBranch a t1 t2 pc)) c' es' \/ Q)
Proof
  strip_tac >> imp_res_tac wrel_len >> drule_all wrel_regs >> strip_tac >>
  qabbrev_tac `tg = if s1.regs a = 0w then t2 else t1` >>
  qexistsl_tac [`c with locals := LUPDATE (I64 (n2w tg)) l_pc c.locals`, `head_es p.code_len cov p`] >>
  `tg < p.code_len` by rw [Abbr `tg`] >>
  simp [arrive_def, out_mem, EL_LUPDATE, wrel_pc, nexit_eval_def, jump_def, exit_code_def] >>
  conj_tac >> TRY (disj1_tac >> irule (iffRL wrel_vm) >> qexists_tac `s1` >> simp [] >> NO_TAC) >>
  irule rtc_rnext_trans >> qexists_tac `(c with locals := LUPDATE (I64 (n2w tg)) l_pc c.locals,
       plug (bfs (codes p.code_len cov p) hand_code (lbody p.code_len cov p) j) [Br (p.code_len - j)])` >>
  conj_tac >> TRY (irule to_head >> simp [red_br, codes_len] >> NO_TAC) >>
  irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `4` >> simp run_ss >>
  simp [Abbr `tg`] >> Cases_on `s1.regs a = 0w` >> simp []
QED

Theorem jump_exit[local]:
  wrel cx p s1 c /\ s1.stat = Running /\ a < 16 /\ j < p.code_len /\ p.code_len < 2 ** 64 /\ s1.pc = i /\ i < 2 ** 64 /\
  s1.fuel + 1 < 2 ** 64 ==>
  ?c' es'. RTC (rnext imports hf)
             (c, plug (bfs (codes p.code_len cov p) hand_code (lbody p.code_len cov p) j)
                      (exit_code p.code_len j i (p.code_len - 1 - j) (XJump a pc))) (c', es') /\
           out cx p c c' /\ (arrive p.code_len cov cx p (nexit_eval p s1 (XJump a pc)) c' es' \/
                             handp p.code_len cov cx p (s1 with fuel := s1.fuel + 1) c' es')
Proof
  strip_tac >> imp_res_tac wrel_len >> drule_all wrel_regs >> strip_tac >>
  `LENGTH (codes p.code_len cov p) = p.code_len` by simp [codes_len] >>
  mp_tac (Q.INST [`cs` |-> `codes p.code_len cov p`, `k` |-> `j`, `lb` |-> `lbody p.code_len cov p`, `hc` |-> `hand_code`] bfs_facts) >>
  impl_tac >- simp [] >> strip_tac >>
  sg `rrun imports hf 2 (c, exit_code p.code_len j i (p.code_len - 1 - j) (XJump a pc)) =
      SOME (c, Const (I32 (b32 (p.code_len <= w2n (s1.regs a)))) :: If BNone (stub i 1 (p.code_len - 1 - j + 1)) [] ::
               [LocalGet (lreg a); LocalSet l_pc; Br (p.code_len - 1 - j + 1)])`
  >- (simp ([exit_code_def] @ run_ss) >> `p.code_len MOD 18446744073709551616 = p.code_len` by fs [LESS_MOD] >>
      simp [GREATER_EQ]) >>
  qabbrev_tac `fs = bfs (codes p.code_len cov p) hand_code (lbody p.code_len cov p) j` >>
  `hand_es p.code_len cov p = plug (DROP (SUC (p.code_len - 1 - j)) fs) hand_code`
    by (`SUC (p.code_len - 1 - j) = LENGTH (codes p.code_len cov p) - j` by simp [] >> pop_assum SUBST1_TAC >>
        qpat_x_assum `DROP (LENGTH _ - j) fs = _` SUBST1_TAC >> simp [hand_es_def]) >>
  Cases_on `p.code_len <= w2n (s1.regs a)` >> fs [b32_def]
  >- (`EL l_fuel c.locals = I64 (n2w s1.fuel) /\ l_pc <> l_fuel` by fs [wrel_def, l_pc_def, l_fuel_def] >>
      mp_tac (Q.INST [`x` |-> `1w`, `f` |-> `n2w s1.fuel`, `r` |-> `1`, `d` |-> `p.code_len - (j + 1) + 1`,
                      `rest` |-> `[LocalGet (lreg a); LocalSet l_pc; Br (p.code_len - (j + 1) + 1)]`] guard_take) >>
      impl_tac >- simp [] >> strip_tac >> drule_all rrun_seq >> strip_tac >>
      qexistsl_tac [`c with locals := LUPDATE (I64 (n2w s1.fuel + n2w 1)) l_fuel (LUPDATE (I64 (n2w i)) l_pc c.locals)`,
                    `hand_es p.code_len cov p`] >>
      simp [out_mem, handp_def, EL_LUPDATE] >> conj_tac
      >- (asm_rewrite_tac [] >> irule take_post >> simp [zeros_bfs, Abbr `fs`] >> conj_tac >- fs [codes_len] >>
          qexists_tac `[LocalGet (lreg a); LocalSet l_pc; Br (p.code_len - (j + 1) + 1)]` >>
          irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `2 + 6` >> fs []) >>
      disj2_tac >> mp_tac (Q.INST [`s` |-> `s1`, `r` |-> `1`] wrel_give) >> simp []) >>
  assume_tac (Q.INST [`st` |-> `stub i 1 (p.code_len - (j + 1) + 1)`,
                      `rest` |-> `[LocalGet (lreg a); LocalSet l_pc; Br (p.code_len - (j + 1) + 1)]`] guard_skip) >>
  `rrun imports hf 2 (c, [LocalGet (lreg a); LocalSet l_pc; Br (p.code_len - (j + 1) + 1)]) =
   SOME (c with locals := LUPDATE (I64 (s1.regs a)) l_pc c.locals, [Br (p.code_len - (j + 1) + 1)])` by simp run_ss >>
  `rrun imports hf (2 + 3 + 2) (c, exit_code p.code_len j i (p.code_len - (j + 1)) (XJump a pc)) =
   SOME (c with locals := LUPDATE (I64 (s1.regs a)) l_pc c.locals, [Br (p.code_len - (j + 1) + 1)])`
    by (irule rrun_seq >> goal_assum (first_assum o mp_then Any mp_tac) >> irule rrun_seq >> metis_tac []) >>
  qexistsl_tac [`c with locals := LUPDATE (I64 (s1.regs a)) l_pc c.locals`, `head_es p.code_len cov p`] >>
  simp [arrive_def, out_mem, EL_LUPDATE, wrel_pc, nexit_eval_def, jump_def] >>
  conj_tac >> TRY (disj1_tac >> irule (iffRL wrel_vm) >> qexists_tac `s1` >> simp [] >> NO_TAC) >>
  irule rtc_rnext_trans >>
  qexists_tac `(c with locals := LUPDATE (I64 (s1.regs a)) l_pc c.locals, plug fs [Br (p.code_len - (j + 1) + 1)])` >>
  conj_tac >> TRY (irule rtc_plug_pair >> irule rrun_rtc >> metis_tac [] >> NO_TAC) >>
  qunabbrev_tac `fs` >> irule to_head >> simp [red_br, codes_len]
QED

(* The exits the translated instructions have. *)
Theorem exit_shape[local]:
  ok_ins n i ins ==>
  (?t pc. SND (tr_instr i ins) = XGoto t pc /\ t < n) \/
  (?a t1 t2 pc. SND (tr_instr i ins) = XBranch a t1 t2 pc /\ a < 16 /\ t1 < n /\ t2 < n) \/
  (?a pc. SND (tr_instr i ins) = XJump a pc /\ a < 16 /\ FST (tr_instr i ins) = [])
Proof
  Cases_on `ins` >> simp [ok_ins_def, tr_instr_def]
QED

(* The last instruction's exit, after its operations, from s1, which has the fuel the step leaves. *)
Theorem exit_correct:
  ok_ins p.code_len i ins /\ SND (tr_instr i ins) = x /\ nb = p.code_len /\ j < nb /\ nb < 2 ** 64 /\
  wrel cx p s1 c /\ s1.stat = Running /\ s1.fuel + 1 < 2 ** 64 /\ i < 2 ** 64 /\
  (!a pc. x = XJump a pc ==> s1.pc = i) ==>
  ?c' es'. RTC (rnext imports hf) (c, plug (bfs (codes nb cov p) hand_code (lbody nb cov p) j) (exit_code nb j i (nb - 1 - j) x))
                                  (c', es') /\ out cx p c c' /\
           (arrive nb cov cx p (nexit_eval p s1 x) c' es' \/
            (?a pc. x = XJump a pc) /\ handp nb cov cx p (s1 with fuel := s1.fuel + 1) c' es')
Proof
  strip_tac >> drule exit_shape >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `SND (tr_instr _ _) = _` (fn th => rewrite_tac [th] >> assume_tac th)
  >- (mp_tac (Q.INST [`Q` |-> `F`] goto_exit) >> impl_tac >- simp [] >> metis_tac [])
  >- (mp_tac (Q.INST [`Q` |-> `F`] branch_exit) >> impl_tac >- simp [] >> metis_tac [])
  >> mp_tac jump_exit >> impl_tac >- fs [] >> metis_tac []
QED

(* ---- A path ---- *)

Theorem run_suc[local]:
  step fo host p s w = (s2, w) /\ run fo host n p s2 w = (s', w) ==> run fo host (SUC n) p s w = (s', w)
Proof
  simp [run_def]
QED

Theorem jr_ops[local]:
  SND (tr_instr i ins) = XJump a pc ==> FST (tr_instr i ins) = []
Proof
  Cases_on `ins` >> simp [tr_instr_def]
QED

Theorem body_correct:
  !ps s c.
    ps <> [] /\ chain p ps /\ s.stat = Running /\ s.pc = HD ps /\ mid cx p (LENGTH ps) s c /\
    nb = p.code_len /\ nb < 2 ** 32 /\ j < nb ==>
    path_post fo host imports hf nb cov cx p s w c
      (plug (bfs (codes nb cov p) hand_code (lbody nb cov p) j) (body nb p j (nb - 1 - j) ps)) T
Proof
  Induct >- simp [] >> rpt gen_tac >> strip_tac >> qpat_x_assum `nb = _` SUBST_ALL_TAC >>
  qabbrev_tac `dh = p.code_len - 1 - j` >> rename1 `i :: ps` >> fs [chain_def] >>
  qabbrev_tac `cs = codes p.code_len cov p` >> qabbrev_tac `lb = lbody p.code_len cov p` >>
  `LENGTH cs = p.code_len` by simp [Abbr `cs`, codes_len] >>
  mp_tac (Q.INST [`k` |-> `j`, `hc` |-> `hand_code`] bfs_facts) >> impl_tac >- simp [] >> strip_tac >>
  `EL dh (bfs cs hand_code lb j) = (0, [], hand_code) /\ dh < LENGTH (bfs cs hand_code lb j)` by (qunabbrev_tac `dh` >> rfs []) >>
  `SUC dh = LENGTH cs - j` by (qunabbrev_tac `dh` >> fs []) >>
  `hand_es p.code_len cov p = plug (DROP (SUC dh) (bfs cs hand_code lb j)) hand_code`
    by (qpat_x_assum `SUC dh = _` (fn th => rewrite_tac [th]) >>
        qpat_x_assum `DROP (LENGTH cs - j) _ = _` (fn th => rewrite_tac [th]) >> simp [hand_es_def, Abbr `lb`]) >>
  qpat_x_assum `mid _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [mid_def]) >>
  qabbrev_tac `s0 = s with fuel := s.fuel - SUC (LENGTH ps)` >>
  qabbrev_tac `rest = if ps = [] then exit_code p.code_len j i dh (SND (tr_instr i ins)) else body p.code_len p j dh ps` >>
  `body p.code_len p j dh (i :: ps) = ins_code i (SUC (LENGTH ps)) dh ins ++ rest`
    by simp [body_def, Abbr `rest`] >>
  pop_assum SUBST1_TAC >>
  `s0 with fuel := s0.fuel + SUC (LENGTH ps) = s` by simp [Abbr `s0`, state_component_equality] >>
  `s0.fuel + SUC (LENGTH ps) < 2 ** 64` by (simp [Abbr `s0`] >> fs []) >>
  mp_tac (Q.INST [`s` |-> `s0`, `r` |-> `SUC (LENGTH (ps:num list))`, `fs` |-> `bfs cs hand_code lb j`,
                  `hc` |-> `hand_code`, `n` |-> `p.code_len`] ins_correct) >>
  impl_tac >- (simp [zeros_bfs] >> fs []) >>
  rewrite_tac [ins_post_def] >> strip_tac
  >- ((* the operations are done *)
      mp_tac (Q.INST [`f` |-> `s.fuel - SUC (LENGTH (ps:num list))`] step_ins) >> impl_tac >- fs [Abbr `s0`] >>
      strip_tac >> fs [] >>
      Cases_on `ps = []`
      >- (fs [Abbr `rest`] >> `s1 with fuel := s.fuel - 1 = s1` by simp [state_component_equality] >> fs [] >>
          qunabbrev_tac `dh` >>
          mp_tac (Q.INST [`c` |-> `c'`, `x` |-> `SND (tr_instr i ins)`, `nb` |-> `p.code_len`] exit_correct) >>
          impl_tac >- (simp [] >> rpt strip_tac >> TRY (fs [] >> NO_TAC) >> imp_res_tac jr_ops >> fs [nops_eval_def] >>
                       gvs [Abbr `s0`]) >>
          qunabbrev_tac `cs` >> qunabbrev_tac `lb` >> fs [] >> strip_tac
          >- (rewrite_tac [path_post_def] >> qexistsl_tac [`1`, `nexit_eval p s1 (SND (tr_instr i ins))`, `c''`, `es'`] >>
              simp [run_1] >> metis_tac [rtc_rnext_trans, out_trans]) >>
          imp_res_tac jr_ops >> fs [nops_eval_def] >>
          `s1 with fuel := s1.fuel + 1 = s` by gvs [Abbr `s0`, state_component_equality] >>
          rewrite_tac [path_post_def] >> qexistsl_tac [`0`, `s`, `c''`, `es'`] >> fs [run_def] >>
          `s1 with fuel := s.fuel = s` by (qpat_x_assum `s1 with fuel := s1.fuel + 1 = s` (SUBST1_TAC o SYM) >>
                                           simp [state_component_equality] >> fs []) >>
          fs [] >> rpt conj_tac
          >- (irule rtc_rnext_trans >> goal_assum (first_assum o mp_then Any mp_tac) >> first_assum ACCEPT_TAC)
          >> irule out_trans >> qexists_tac `c'` >> simp []) >>
      fs [Abbr `rest`] >> `HD ps < p.code_len` by (Cases_on `ps` >> fs [chain_def]) >> fs [] >>
      qabbrev_tac `s2 = s1 with <| fuel := s.fuel - 1; pc := HD ps; stat := Running |>` >>
      `nexit_eval p (s1 with fuel := s.fuel - 1) (XGoto (HD ps) pc) = s2`
        by simp [Abbr `s2`, nexit_eval_def, jump_def, state_component_equality] >>
      `mid cx p (LENGTH ps) s2 c'`
        by (simp [mid_def, Abbr `s2`] >> irule (iffRL wrel_vm) >> qexists_tac `s1` >> simp []) >>
      first_x_assum (qspecl_then [`s2`, `c'`] mp_tac) >> impl_tac >- simp [Abbr `s2`] >>
      rewrite_tac [path_post_def] >> strip_tac >> qexistsl_tac [`SUC jn`, `s'`, `c''`, `es'`] >> rpt conj_tac >>
      TRY (irule rtc_rnext_trans >> qexists_tac `(c', plug (bfs cs hand_code lb j) (body p.code_len p j dh ps))` >>
           simp [] >> NO_TAC) >>
      TRY (irule out_trans >> qexists_tac `c'` >> simp [] >> NO_TAC) >>
      TRY (irule run_suc >> qexists_tac `s2` >> fs [] >> NO_TAC) >> fs []) >>
  (* the hand-over of instruction i *)
  rewrite_tac [path_post_def] >> qexistsl_tac [`0`, `s`, `c'`, `hand_es p.code_len cov p`] >>
  qpat_x_assum `hand_es _ _ _ = _` (fn th => rewrite_tac [th]) >> rewrite_tac [run_def, handp_def] >>
  qpat_x_assum `s0 with fuel := _ = s` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >> asm_rewrite_tac [] >> simp [] >>
  rfs [hand_es_def, Abbr `lb`]
QED

(* ---- A block ---- *)

Theorem charge_skip[local]:
  wrel cx p s c /\ m <= s.fuel /\ m < 2 ** 64 ==>
  rrun imports hf 8 (c, charge_code m j dh ++ rest) = SOME (c with locals := LUPDATE (I64 (n2w (s.fuel - m))) l_fuel c.locals, rest)
Proof
  strip_tac >> imp_res_tac wrel_len >> `EL l_fuel c.locals = I64 (n2w s.fuel) /\ s.fuel < 2 ** 64` by fs [wrel_def] >>
  `s.fuel MOD 18446744073709551616 = s.fuel /\ m MOD 18446744073709551616 = m` by fs [LESS_MOD] >>
  simp ([charge_code_def] @ run_ss) >> simp [n2w_sub]
QED

Theorem charge_take[local]:
  wrel cx p s c /\ s.fuel < m /\ m < 2 ** 64 ==>
  rrun imports hf 8 (c, charge_code m j dh ++ rest) =
  SOME (c with locals := LUPDATE (I64 (n2w s.fuel + n2w 0)) l_fuel (LUPDATE (I64 (n2w j)) l_pc c.locals),
        Label 0 [] [Br (dh + 1)] :: [LocalGet l_fuel; Const (I64 (n2w m)); Binop T_i64 Sub; LocalSet l_fuel] ++ rest)
Proof
  strip_tac >> imp_res_tac wrel_len >> `EL l_fuel c.locals = I64 (n2w s.fuel)` by fs [wrel_def] >>
  fs [l_fuel_def, l_pc_def] >> simp ([charge_code_def, l_fuel_def, l_pc_def] @ run_ss) >> rw [] >> fs [EL_LUPDATE]
QED

(* From the start of the block of the state's pc: on to the code for another pc after at least one step, or to the hand-over, after any
   number of steps, none included. *)
Theorem block_correct:
  s.stat = Running /\ s.pc < nb /\ nb = p.code_len /\ nb < 2 ** 32 /\ wrel cx p s c ==>
  path_post fo host imports hf nb cov cx p s w c (blk_es nb cov p s.pc) T
Proof
  strip_tac >> qpat_x_assum `nb = _` SUBST_ALL_TAC >> qabbrev_tac `j = s.pc` >>
  qabbrev_tac `dh = p.code_len - 1 - j` >>
  qabbrev_tac `cs = codes p.code_len cov p` >> qabbrev_tac `lb = lbody p.code_len cov p` >>
  `LENGTH cs = p.code_len` by simp [Abbr `cs`, codes_len] >>
  mp_tac (Q.INST [`k` |-> `j`, `hc` |-> `hand_code`] bfs_facts) >> impl_tac >- simp [] >> strip_tac >>
  `EL dh (bfs cs hand_code lb j) = (0, [], hand_code) /\ dh < LENGTH (bfs cs hand_code lb j)` by (qunabbrev_tac `dh` >> rfs []) >>
  `SUC dh = LENGTH cs - j` by (qunabbrev_tac `dh` >> fs []) >>
  `hand_es p.code_len cov p = plug (DROP (SUC dh) (bfs cs hand_code lb j)) hand_code`
    by (qpat_x_assum `SUC dh = _` (fn th => rewrite_tac [th]) >>
        qpat_x_assum `DROP (LENGTH cs - j) _ = _` (fn th => rewrite_tac [th]) >> simp [hand_es_def, Abbr `lb`]) >>
  `blk_es p.code_len cov p j = plug (bfs cs hand_code lb j) (block p.code_len cov p j)`
    by simp [blk_es_def, Abbr `cs`, Abbr `lb`, codes_el] >>
  pop_assum SUBST1_TAC >>
  imp_res_tac wrel_len >> `EL l_fuel c.locals = I64 (n2w s.fuel) /\ s.fuel < 2 ** 64` by fs [wrel_def] >>
  qabbrev_tac `ps = path p (MIN (cov j) 4096) j` >>
  `block p.code_len cov p j = if ps = [] then stub j 0 dh else charge_code (LENGTH ps) j dh ++ body p.code_len p j dh ps`
    by simp [block_def, Abbr `dh`, Abbr `ps`] >>
  pop_assum SUBST1_TAC >>
  `LENGTH ps <= 4096` by (`LENGTH ps <= MIN (cov j) 4096` by simp [Abbr `ps`, path_len] >> fs [MIN_DEF] >>
                          BasicProvers.EVERY_CASE_TAC >> decide_tac) >>
  qabbrev_tac `ch = c with locals := LUPDATE (I64 (n2w s.fuel + n2w 0)) l_fuel (LUPDATE (I64 (n2w j)) l_pc c.locals)` >>
  `wrel cx p s ch` by (mp_tac (Q.INST [`r` |-> `0`, `i` |-> `j`] wrel_give) >> fs [Abbr `ch`] >>
                       `s with fuel := s.fuel = s` by simp [machineTheory.state_component_equality] >> fs []) >>
  `l_pc <> l_fuel` by simp [l_pc_def, l_fuel_def] >>
  `handp p.code_len cov cx p s ch (hand_es p.code_len cov p)` by (simp [handp_def, Abbr `ch`, EL_LUPDATE] >> fs [Abbr `j`]) >>
  `out cx p c ch` by simp [out_mem, Abbr `ch`] >>
  Cases_on `ps = []` >> asm_rewrite_tac []
  >- ((* no path: hand it over at once *)
      rewrite_tac [path_post_def] >> qexistsl_tac [`0`, `s`, `ch`, `hand_es p.code_len cov p`] >> simp [run_def] >>
      mp_tac (Q.INST [`x` |-> `(c, plug (bfs cs hand_code lb j) (stub j 0 dh))`, `y` |-> `(ch, plug (bfs cs hand_code lb j) [Br dh])`,
                      `z` |-> `(ch, plug (DROP (p.code_len - j) (bfs cs hand_code lb j)) hand_code)`] rtc_rnext_snoc) >>
      impl_tac >- (conj_tac >- (irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `4` >>
                                simp ([stub_def, Abbr `ch`] @ run_ss) >> simp [EL_LUPDATE]) >>
                   mp_tac (Q.INST [`d` |-> `dh`, `fs` |-> `bfs cs hand_code lb j`, `es` |-> `[Br dh]`, `n` |-> `0`, `k` |-> `[]`,
                                   `r` |-> `hand_code`, `c` |-> `ch`] rnext_break) >>
                   impl_tac >- simp [zeros_bfs, red_br] >> rfs []) >> simp []) >>
  Cases_on `s.fuel < LENGTH ps`
  >- ((* not enough fuel for the path: hand over its first instruction *)
      rewrite_tac [path_post_def] >> qexistsl_tac [`0`, `s`, `ch`, `hand_es p.code_len cov p`] >> simp [run_def] >>
      qpat_x_assum `hand_es _ _ _ = _` (fn th => rewrite_tac [th]) >>
      mp_tac (Q.INST [`fs` |-> `bfs cs hand_code lb j`, `es` |-> `charge_code (LENGTH ps) j dh ++ body p.code_len p j dh ps`,
                      `c1` |-> `ch`, `hc` |-> `hand_code`,
                      `rest` |-> `[LocalGet l_fuel; Const (I64 (n2w (LENGTH (ps:num list)))); Binop T_i64 Sub; LocalSet l_fuel] ++
                                  body p.code_len p j dh ps`] take_post) >>
      impl_tac >- (simp [zeros_bfs] >> irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `8` >>
                   mp_tac (Q.INST [`m` |-> `LENGTH (ps:num list)`, `rest` |-> `body p.code_len p j dh ps`] charge_take) >>
                   impl_tac >- fs [] >> simp [Abbr `ch`]) >> rfs []) >>
  qabbrev_tac `c1 = c with locals := LUPDATE (I64 (n2w (s.fuel - LENGTH ps))) l_fuel c.locals` >>
  `RTC (rnext imports hf) (c, plug (bfs cs hand_code lb j) (charge_code (LENGTH ps) j dh ++ body p.code_len p j dh ps))
                          (c1, plug (bfs cs hand_code lb j) (body p.code_len p j dh ps))`
    by (irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `8` >>
        mp_tac (Q.INST [`m` |-> `LENGTH (ps:num list)`, `rest` |-> `body p.code_len p j dh ps`] charge_skip) >>
        impl_tac >- simp [] >> simp [Abbr `c1`]) >>
  `mid cx p (LENGTH ps) s c1`
    by (simp [mid_def, Abbr `c1`] >> fs [wrel_def, regs_rel_def, EL_LUPDATE, l_fuel_def, l_base_def, l_rb_def, lreg_def,
                                       n_locals_def]) >>
  `chain p ps /\ HD ps = j` by metis_tac [path_chain, path_hd] >>
  mp_tac (Q.INST [`nb` |-> `p.code_len`] (Q.SPECL [`ps`, `s`, `c1`] body_correct)) >> impl_tac >- simp [] >>
  `p.code_len - 1 - j = dh` by simp [Abbr `dh`] >> pop_assum SUBST1_TAC >>
  rewrite_tac [path_post_def] >> strip_tac >> qexistsl_tac [`jn`, `s'`, `c'`, `es'`] >>
  qunabbrev_tac `cs` >> qunabbrev_tac `lb` >> asm_rewrite_tac [] >> conj_tac >>
  TRY (mp_tac (Q.INST [`c2` |-> `c'`] out_trans) >> impl_tac >- simp [out_mem, Abbr `c1`] >> simp [] >> NO_TAC) >>
  metis_tac [rtc_rnext_trans]
QED
