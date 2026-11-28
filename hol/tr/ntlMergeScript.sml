(* Merged blocks: the block at pc i runs on through i + 1, i + 2, ... for as long as each instruction falls through to the next, up to
   a bound. Every pc keeps a block of its own, so a jump to any pc, jr included, still finds one, and no analysis of where jumps go is
   needed. merge_step: one merged block is as many single blocks as it covers, so by translate_step as many machine steps. *)
Theory ntlMerge
Ancestors
  arithmetic machine theorems ntl
Libs
  wordsLib BasicProvers

(* ---- Merging ---- *)

(* Instruction i, then while it falls through and the bound allows, the block of i + 1 after it. *)
Definition mblock_def:
  mblock 0 p i = tr_block p i /\
  mblock (SUC L) p i =
    let (ops, x) = tr_block p i in
    case x of
    | XGoto t pc => if t = i + 1 /\ i + 1 < p.code_len then let (ops', x') = mblock L p (i + 1) in (ops ++ ops', x') else (ops, x)
    | _ => (ops, x)
End

(* How many instructions the block at i covers. *)
Definition mlen_def:
  mlen 0 p i = 1n /\
  mlen (SUC L) p i =
    case SND (tr_block p i) of
    | XGoto t pc => if t = i + 1 /\ i + 1 < p.code_len then 1 + mlen L p (i + 1) else 1
    | _ => 1
End

Definition merge_def:
  merge L p = \i. if i < p.code_len then SOME (mblock L p i) else NONE
End

(* ---- What the pc does not change ---- *)

Theorem nops_eval_append:
  !ops ops' s w. nops_eval fo host p (ops ++ ops') s w =
    case nops_eval fo host p ops s w of
    | (INL s', w') => nops_eval fo host p ops' s' w'
    | (INR s', w') => (INR s', w')
Proof
  Induct >> simp[nops_eval_def] >> rpt gen_tac >> Cases_on `nop_eval fo host p h s w` >> Cases_on `q` >> simp[]
QED

(* An operation never reads the pc, and every stop sets it. *)
Theorem nop_eval_pc:
  nop_eval fo host p op (s with pc := q) w =
    case nop_eval fo host p op s w of
    | (INL s', w') => (INL (s' with pc := q), w')
    | (INR s', w') => (INR s', w')
Proof
  Cases_on `op` >> simp[nop_eval_def, stop_def, set_r_def, ea_def, LET_THM] >> rw[] >>
  TRY (pairarg_tac >> gvs[]) >> rw[] >> TRY (pairarg_tac >> gvs[]) >> rw[] >> simp[state_component_equality]
QED

Theorem nops_eval_pc:
  !ops s w. nops_eval fo host p ops (s with pc := q) w =
    case nops_eval fo host p ops s w of
    | (INL s', w') => (INL (s' with pc := q), w')
    | (INR s', w') => (INR s', w')
Proof
  Induct >> rw[nops_eval_def, nop_eval_pc] >> every_case_tac >> gvs[]
QED

Theorem nexit_eval_pc:
  nexit_eval p (s with pc := q) x = nexit_eval p s x
Proof
  Cases_on `x` >> simp[nexit_eval_def, jump_def, stop_def] >> rw[]
QED

(* An operation keeps the status when it goes on, and every stop leaves it other than Running. *)
Theorem nop_eval_stat:
  nop_eval fo host p op s w = (INL s', w') ==> s'.stat = s.stat
Proof
  Cases_on `op` >> rw[nop_eval_def, stop_def, set_r_def] >> gvs[AllCaseEqs()] >> rpt (pairarg_tac >> gvs[AllCaseEqs()])
QED

Theorem nop_eval_stop:
  nop_eval fo host p op s w = (INR s', w') ==> s'.stat <> Running
Proof
  Cases_on `op` >> rw[nop_eval_def, stop_def, set_r_def] >> gvs[AllCaseEqs()] >> rpt (pairarg_tac >> gvs[AllCaseEqs()])
QED

Theorem nops_eval_stat:
  !ops s w s' w'. nops_eval fo host p ops s w = (INL s', w') ==> s'.stat = s.stat
Proof
  Induct >> rw[nops_eval_def] >> gvs[AllCaseEqs()] >> imp_res_tac nop_eval_stat >> res_tac >> gvs[]
QED

Theorem nops_eval_stop:
  !ops s w s' w'. nops_eval fo host p ops s w = (INR s', w') ==> s'.stat <> Running
Proof
  Induct >> rw[nops_eval_def] >> gvs[AllCaseEqs()] >> imp_res_tac nop_eval_stop >> res_tac >> gvs[]
QED

(* ---- One merged block is the single blocks it covers ---- *)

Theorem nrun_stopped:
  !n s w. s.stat <> Running ==> nrun fo host p B n s w = (s, w)
Proof
  Induct >> simp[nrun_def, nstep_def]
QED

Theorem nrun_add:
  !m n s w. nrun fo host p B (m + n) s w = let (s', w') = nrun fo host p B m s w in nrun fo host p B n s' w'
Proof
  Induct >> simp[nrun_def, ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp[]
QED

Theorem nrun_one[local]:
  nrun fo host p B 1 s w = nstep fo host p B s w
Proof
  rewrite_tac[ONE, nrun_def] >> Cases_on `nstep fo host p B s w` >> simp[nrun_def]
QED

Theorem nrun_suc1[local]:
  nrun fo host p B (n + 1) s w = let (s', w') = nstep fo host p B s w in nrun fo host p B n s' w'
Proof
  rewrite_tac[GSYM ADD1, nrun_def]
QED

Theorem merge0:
  merge 0 p = translate p
Proof
  simp[FUN_EQ_THM, merge_def, mblock_def, translate_def]
QED

Theorem with_running[local]:
  s.stat = Running ==> s with <| pc := a ; stat := Running |> = s with pc := a
Proof
  simp[state_component_equality]
QED

Theorem translate_at[local]:
  i < p.code_len ==> translate p i = SOME (tr_block p i)
Proof
  simp[translate_def]
QED

Theorem merge_step:
  !L i s w. s.stat = Running /\ s.pc = i /\ i < p.code_len ==>
    nstep fo host p (merge L p) s w = nrun fo host p (translate p) (mlen L p i) s w
Proof
  Induct >- (rpt strip_tac >> simp[mlen_def, nrun_one, merge0]) >>
  rpt strip_tac >> gvs[] >>
  `?ops x. tr_block p s.pc = (ops, x)` by metis_tac[pairTheory.pair_CASES] >>
  simp[nstep_def, merge_def, mblock_def, mlen_def] >>
  Cases_on `x` >> simp[] >>
  TRY (rename1 `XGoto t pc0` >> Cases_on `t = s.pc + 1 /\ s.pc + 1 < p.code_len` >> gvs[]) >>
  TRY (simp[nrun_one, nstep_def, translate_def] >> NO_TAC) >>
  `?ops' x'. mblock L p (s.pc + 1) = (ops', x')` by metis_tac[pairTheory.pair_CASES] >>
  simp[nops_eval_append, nrun_suc1] >> simp[nstep_def, translate_at] >>
  qspecl_then [`ops`,`s`,`w`] mp_tac nops_eval_stat >> qspecl_then [`ops`,`s`,`w`] mp_tac nops_eval_stop >>
  Cases_on `nops_eval fo host p ops s w` >> Cases_on `q` >> simp[]
  >- (rpt strip_tac >> simp[nexit_eval_def, jump_def, with_running] >>
      first_x_assum (qspecl_then [`x with pc := s.pc + 1`, `r`] mp_tac) >>
      simp[] >> disch_then (SUBST1_TAC o SYM) >>
      simp[nstep_def, merge_def, nops_eval_pc] >>
      Cases_on `nops_eval fo host p ops' x r` >> Cases_on `q` >> simp[] >>
      Cases_on `x'` >> rw[nexit_eval_def, jump_def, stop_def] >> simp[state_component_equality]) >>
  rpt strip_tac >> simp[nrun_stopped]
QED
