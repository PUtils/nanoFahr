(* The SPIR-V backend against the IR (docs/design/graphics.md, "Backends").

   A SPIR-V function is a graph of blocks, not the IR's tree, so a SPIR-V thread does not take its IR thread's steps one for one: it
   runs several instructions for one IR step, and the IR takes steps of its own (a sequence opened, a skip) that no instruction
   matches. What stays one for one is memory: each IR read, update and barrier is one SPIR-V instruction. That is gpuSiso's
   simulation, and spirv_correct follows from it as msl_correct does from msl_iso. *)
Theory gpuSpirvProof
Ancestors
  gpuMachine gpuSched gpuBackend gpuLir gpuLower gpuPrologue gpuIso gpuSiso gpuSpirv words list rich_list arithmetic combin
  relation
Libs
  wordsLib

(* What the dispatch binds, as SPIR-V sees it: the info buffer holds the lengths of the nh buffers, then the bounds. *)
Definition senv_of_def:
  senv_of (ienv : lenv) nh =
    <| shandles := ienv.lhandles ;
       sinfo := (\i. if i < nh then ienv.llens i else ienv.lbounds (i - nh)) ;
       slens := (\b. w2n (ienv.llens b)) ;
       sgs := ienv.lgs ; sngroups := ienv.lngroups |>
End

(* ---- One instruction ---- *)

Theorem sstep_cons:
  ~th.sub /\ th.sat = i :: c ==> sstep sm env th = sinstr_step sm env th i c
Proof
  rw[sstep_def]
QED

Theorem mloc_step:
  sstep sm env th = ALocal th' /\ mloc (sstep sm env) th' th'' ==> mloc (sstep sm env) th th''
Proof
  rw[] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `th'` >> simp[]
QED

Theorem mloc_bad:
  sstep sm env th = ALocal th' /\ th'.sub ==> ?th''. mloc (sstep sm env) th th'' /\ th''.sub
Proof
  rw[] >> qexists_tac `th'` >> simp[Once RTC_CASES1]
QED

(* ---- Expressions ---- *)

Theorem sdef_run:
  ~th.sub /\ th.sat = i :: R /\ sinstr_step sm env th i R = ALocal (sdef d v (th with sat := R)) ==>
  mloc (sstep sm env) th (th with <| sat := R ; sids := (d =+ SOME v) th.sids |>)
Proof
  rw[] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `sdef d v (th with sat := R)` >>
  simp[sstep_def, sdef_def] >>
  `th with <|sat := R; sids := (d =+ SOME v) th.sids|> = th with <|sids := (d =+ SOME v) th.sids; sat := R|>`
    by simp[sthread_component_equality] >> simp[RTC_REFL]
QED

Theorem sdef_ex:
  ~th.sub /\ th.sat = i :: R /\ sinstr_step sm env th i R = ALocal (sdef d (VW v) (th with sat := R)) /\
  n <= d /\ d < n1 ==>
  ?ids. mloc (sstep sm env) th (th with <| sat := R ; sids := ids |>) /\ (!j. j < n \/ n1 <= j ==> ids j = th.sids j) /\
        sword env (th with <| sat := R ; sids := ids |>) (SId d) = SOME v
Proof
  strip_tac >> qexists_tac `(d =+ SOME (VW v)) th.sids` >> simp[sword_def, sarg_def, APPLY_UPDATE_THM] >>
  rpt strip_tac >- (irule sdef_run >> simp[]) >> rw[]
QED

Theorem spv_e_ids:
  !e n is a n1. spv_e nh n e = (is, a, n1) ==> n <= n1 /\ !i. a = SId i ==> n <= i /\ i < n1
Proof
  Induct >> rw[spv_e_def] >> rpt (pairarg_tac >> fs[]) >> gvs[AllCaseEqs()] >> res_tac >> fs[]
QED

Theorem spv_bin_ok[local]:
  spv_cmp op = NONE ==> sbinv (spv_bin op) x y = lbin op x y
Proof
  Cases_on `op` >> simp[spv_cmp_def, spv_bin_def, sbinv_def, lbin_def]
QED

Theorem spv_cmp_ok[local]:
  spv_cmp op = SOME c ==> lbin op x y = SOME (b2w (scmpv c x y))
Proof
  Cases_on `op` >> simp[spv_cmp_def, lbin_def, scmpv_def] >> rw[] >> simp[scmpv_def]
QED

Theorem mod_div[local]:
  w2n (b:'a word) <> 0 ==> word_mod a b = a - word_div a b * b
Proof
  strip_tac >> `0 < w2n b` by decide_tac >> REWRITE_TAC [word_mod_def, word_div_def] >>
  qabbrev_tac `A = w2n a` >> qabbrev_tac `B = w2n b` >>
  `A DIV B * B + A MOD B = A` by metis_tac[DIVISION] >>
  `A DIV B * B <= A /\ A MOD B = A - A DIV B * B` by decide_tac >>
  `n2w (A DIV B) * b = n2w (A DIV B * B)` by metis_tac[word_mul_n2w, n2w_w2n] >>
  `a = n2w A` by simp[Abbr `A`] >>
  `n2w (A - A DIV B * B) = n2w A - n2w (A DIV B * B) :'a word` by metis_tac[n2w_sub] >>
  metis_tac[]
QED

Theorem neg_sub_mul[local]:
  !a b d:'a word. -(-a - d * -b) = a - d * b /\ -(-a - d * b) = a - -d * b /\ a - d * -b = a - -d * b
Proof
  rpt gen_tac >> rpt conj_tac >| [
    REWRITE_TAC [GSYM WORD_NEG_RMUL, WORD_SUB_RNEG, WORD_NEG_SUB] >> REWRITE_TAC [WORD_SUB_LNEG, WORD_NEG_NEG] >>
    SRW_TAC [WORD_ARITH_ss] [],
    REWRITE_TAC [GSYM WORD_NEG_LMUL, WORD_SUB_RNEG, WORD_NEG_SUB] >> SRW_TAC [WORD_ARITH_ss] [],
    REWRITE_TAC [GSYM WORD_NEG_LMUL, GSYM WORD_NEG_RMUL]]
QED

Theorem rem_quot[local]:
  (y:word32) <> 0w ==> word_rem x y = x - word_quot x y * y
Proof
  strip_tac >> `w2n y <> 0 /\ w2n (-y) <> 0` by (fs[w2n_eq_0] >> simp[WORD_NEG_EQ_0]) >>
  imp_res_tac mod_div >> REWRITE_TAC [word_rem_def, word_quot_def] >>
  Cases_on `word_msb x` >> Cases_on `word_msb y` >> ASM_REWRITE_TAC [neg_sub_mul, WORD_NEG_NEG]
QED

(* sdef_run with the next thread stated by an equation, for a chain of instructions. *)
Theorem sdef_step[local]:
  !sm env th i R d v th'. ~th.sub /\ th.sat = i :: R /\ sinstr_step sm env th i R = ALocal (sdef d v (th with sat := R)) /\
  th' = th with <| sat := R ; sids := (d =+ SOME v) th.sids |> ==> mloc (sstep sm env) th th'
Proof
  rw[] >> irule sdef_run >> simp[]
QED

(* The signed remainder's three instructions: OpSDiv, OpIMul, OpISub. *)
Theorem srem_run[local]:
  ~th.sub /\ th.sat = [SBin n SSDiv a b; SBin (n + 1) SIMul (SId n) b; SBin (n + 2) SISub a (SId (n + 1))] ++ R /\
  sword env th a = SOME x /\ sword env th b = SOME y /\ (!i. a = SId i ==> i < n) /\ (!i. b = SId i ==> i < n) ==>
  case lbin LRemS x y of
    SOME z => ?ids. mloc (sstep sm env) th (th with <| sat := R ; sids := ids |>) /\
                    (!j. j < n \/ n + 3 <= j ==> ids j = th.sids j) /\
                    sword env (th with <| sat := R ; sids := ids |>) (SId (n + 2)) = SOME z
  | NONE => ?th'. mloc (sstep sm env) th th' /\ th'.sub
Proof
  strip_tac >> simp[lbin_def] >> IF_CASES_TAC >> simp[]
  >- (irule mloc_bad >> qexists_tac `sbad th` >> simp[sbad_def] >> gvs[sstep_def, sinstr_step_def, sbad_def, sbinv_def]) >>
  `sbinv SSDiv x y = SOME (word_quot x y)` by fs[sbinv_def] >>
  qabbrev_tac `q = word_quot x y` >>
  qabbrev_tac `I1 = (n =+ SOME (VW q)) th.sids` >>
  qabbrev_tac `I2 = (n + 1 =+ SOME (VW (q * y))) I1` >>
  qabbrev_tac `I3 = (n + 2 =+ SOME (VW (x - q * y))) I2` >>
  qabbrev_tac `S2 = SBin (n + 2) SISub a (SId (n + 1)) :: R` >>
  qabbrev_tac `S1 = SBin (n + 1) SIMul (SId n) b :: S2` >>
  `!s. sword env (th with <| sat := s ; sids := I1 |>) b = SOME y`
    by (simp[Abbr `I1`] >> Cases_on `b` >> fs[sword_def, sarg_def, APPLY_UPDATE_THM]) >>
  `!s. sword env (th with <| sat := s ; sids := I1 |>) (SId n) = SOME q`
    by simp[Abbr `I1`, sword_def, sarg_def, APPLY_UPDATE_THM] >>
  `!s. sword env (th with <| sat := s ; sids := I2 |>) (SId (n + 1)) = SOME (q * y)`
    by simp[Abbr `I2`, sword_def, sarg_def, APPLY_UPDATE_THM] >>
  `!s. sword env (th with <| sat := s ; sids := I2 |>) a = SOME x`
    by (simp[Abbr `I2`, Abbr `I1`] >> Cases_on `a` >> fs[sword_def, sarg_def, APPLY_UPDATE_THM]) >>
  `mloc (sstep sm env) th (th with <| sat := S1 ; sids := I1 |>)`
    by (MATCH_MP_TAC (Q.SPECL [`sm`, `env`, `th`, `SBin n SSDiv a b`, `S1`, `n`, `VW q`] sdef_step) >>
        fs[Abbr `I1`, Abbr `S1`, Abbr `S2`, sinstr_step_def, sdef_def]) >>
  `mloc (sstep sm env) (th with <| sat := S1 ; sids := I1 |>) (th with <| sat := S2 ; sids := I2 |>)`
    by (MATCH_MP_TAC (Q.SPECL [`sm`, `env`, `th with <| sat := S1 ; sids := I1 |>`, `SBin (n + 1) SIMul (SId n) b`, `S2`, `n + 1`, `VW (q * y)`] sdef_step) >>
        simp[Abbr `I2`, Abbr `S1`, sinstr_step_def, sdef_def, sbinv_def]) >>
  `mloc (sstep sm env) (th with <| sat := S2 ; sids := I2 |>) (th with <| sat := R ; sids := I3 |>)`
    by (MATCH_MP_TAC (Q.SPECL [`sm`, `env`, `th with <| sat := S2 ; sids := I2 |>`, `SBin (n + 2) SISub a (SId (n + 1))`, `R`, `n + 2`, `VW (x - q * y)`] sdef_step) >>
        simp[Abbr `I3`, Abbr `S2`, sinstr_step_def, sdef_def, sbinv_def]) >>
  qexists_tac `I3` >> rpt conj_tac
  >- metis_tac[RTC_TRANS]
  >- (rw[Abbr `I3`, Abbr `I2`, Abbr `I1`, APPLY_UPDATE_THM])
  >> `y <> 0w` by fs[] >> `word_rem x y = x - q * y` by (qunabbrev_tac `q` >> metis_tac[rem_quot]) >>
  simp[Abbr `I3`, sword_def, sarg_def, APPLY_UPDATE_THM]
QED

Theorem sword_ids:
  (!i. a = SId i ==> ids' i = ids i) ==>
  sword env (th with <| sat := s1 ; sids := ids' |>) a = sword env (th with <| sat := s2 ; sids := ids |>) a
Proof
  Cases_on `a` >> simp[sword_def, sarg_def]
QED

(* One instruction defining the expression's value; two, a chain into the info buffer and a load. *)
val one_tac = gvs[spv_e_def, leval_def] >> irule sdef_ex >> simp[sinstr_step_def, sdef_def, sbuiltin_def, senv_of_def];
fun two_tac p v =
  gvs[spv_e_def, leval_def, eok_def] >>
  qabbrev_tac `th1 = th with <| sat := SLoad (n' + 1) n' :: R ; sids := (n' =+ SOME (VP (PInfo ^p))) th.sids |>` >>
  `mloc (sstep sm (senv_of ienv sm.sbufs)) th th1`
    by (simp[Abbr `th1`] >> irule sdef_run >> simp[sinstr_step_def, sword_def, sarg_def, sdef_def]) >>
  mp_tac (Q.INST [`th` |-> `th1`, `d` |-> `n' + 1`, `v` |-> v, `n` |-> `n'`, `n1` |-> `n' + 2`,
                  `env` |-> `senv_of ienv sm.sbufs`, `i` |-> `SLoad (n' + 1) n'`] sdef_ex) >>
  impl_tac >- simp[Abbr `th1`, sinstr_step_def, sdef_def, APPLY_UPDATE_THM, senv_of_def] >> strip_tac >>
  qexists_tac `ids` >> rpt conj_tac
  >- (`th1 with <|sat := R; sids := ids|> = th with <|sat := R; sids := ids|>` by simp[Abbr `th1`] >> metis_tac[RTC_TRANS])
  >- (rw[] >> res_tac >> simp[Abbr `th1`, APPLY_UPDATE_THM])
  >> `th1 with <|sat := R; sids := ids|> = th with <|sat := R; sids := ids|>` by simp[Abbr `th1`] >> fs[];

(* An expression's instructions, run from any thread whose variables and id are the IR thread's, compute the IR's value into the
   operand, touching only the ids they define; or reach an undefined step when the IR's value is undefined. *)
Theorem spv_e_run:
  !e n is a n1 th R.
    spv_e nh n e = (is, a, n1) /\ eok nh e /\ th.sat = is ++ R /\ ~th.sub /\ sm.sbufs = nh /\
    env = senv_of ienv nh /\ th.sv = c.vars /\ th.stid = c.ltid ==>
    case leval ienv c e of
      SOME w => ?ids. mloc (sstep sm env) th (th with <| sat := R ; sids := ids |>) /\
                      (!i. i < n \/ n1 <= i ==> ids i = th.sids i) /\
                      sword env (th with <| sat := R ; sids := ids |>) a = SOME w
    | NONE => ?th'. mloc (sstep sm env) th th' /\ th'.sub
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- ((* LConst *)
      gvs[spv_e_def, leval_def] >> qexists_tac `th.sids` >> simp[sword_def, sarg_def] >>
      `th with <|sat := th.sat; sids := th.sids|> = th` by simp[sthread_component_equality] >> simp[RTC_REFL])
  >- one_tac >- one_tac >- one_tac
  >- ((* LGroupSize *)
      gvs[spv_e_def, leval_def] >> qexists_tac `th.sids` >> simp[sword_def, sarg_def, senv_of_def] >>
      `th with <|sat := th.sat; sids := th.sids|> = th` by simp[sthread_component_equality] >> simp[RTC_REFL])
  >- one_tac
  >- two_tac ``n + sm.sbufs`` `ienv.lbounds n`
  >- two_tac ``n:num`` `ienv.llens n`
  >- (
  qpat_x_assum `spv_e _ _ _ = _` mp_tac >> simp[spv_e_def] >> pairarg_tac >> simp[] >> strip_tac >> gvs[eok_def] >>
  first_x_assum (qspecl_then [`n`, `is'`, `a'`, `n1'`, `th`, `[if l0 = LNeg then SNeg n1' a' else SNot n1' a'] ++ R`] mp_tac) >>
  simp[] >> simp[leval_def] >> Cases_on `leval ienv c e` >> simp[] >> strip_tac >>
  qabbrev_tac `th1 = th with <| sat := [if l0 = LNeg then SNeg n1' a' else SNot n1' a'] ++ R ; sids := ids |>` >>
  mp_tac (Q.INST [`th` |-> `th1`, `d` |-> `n1'`, `v` |-> `lun l0 x`, `n` |-> `n1'`, `n1` |-> `n1' + 1`,
                  `env` |-> `senv_of ienv sm.sbufs`, `i` |-> `if l0 = LNeg then SNeg n1' a' else SNot n1' a'`] sdef_ex) >>
  impl_tac >- (simp[Abbr `th1`] >> Cases_on `l0` >> fs[sinstr_step_def, sdef_def, lun_def]) >>
  strip_tac >> qexists_tac `ids'` >>
  `th1 with <|sat := R; sids := ids'|> = th with <|sat := R; sids := ids'|>` by simp[Abbr `th1`] >>
  `n <= n1'` by (imp_res_tac spv_e_ids >> simp[]) >>
  rpt conj_tac
  >- (`mloc (sstep sm (senv_of ienv sm.sbufs)) th th1` by simp[Abbr `th1`] >> metis_tac[RTC_TRANS])
  >- (rw[] >> `ids' i = th1.sids i` by simp[] >> simp[Abbr `th1`])
  >> fs[])
  >- (
  qpat_x_assum `spv_e _ _ _ = _` mp_tac >> simp[spv_e_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[eok_def] >>
  qabbrev_tac `tl = if IS_SOME (spv_cmp l1) then [SCmp n2 (THE (spv_cmp l1)) a' b; SSel (n2 + 1) (SId n2) (SConst 1w) (SConst 0w)]
                    else if l1 = LRemS then
                      [SBin n2 SSDiv a' b; SBin (n2 + 1) SIMul (SId n2) b; SBin (n2 + 2) SISub a' (SId (n2 + 1))]
                    else [SBin n2 (spv_bin l1) a' b]` >>
  `is = is1 ++ is2 ++ tl` by (Cases_on `spv_cmp l1` >> Cases_on `l1 = LRemS` >> gvs[Abbr `tl`]) >>
  qpat_x_assum `!n is a n1 th R. spv_e _ _ e = _ /\ _ ==> _` (qspecl_then [`n`, `is1`, `a'`, `n1'`, `th`, `is2 ++ tl ++ R`] mp_tac) >>
  simp[] >> simp[leval_def] >> Cases_on `leval ienv c e` >> simp[] >> strip_tac >>
  qabbrev_tac `th1 = th with <| sat := is2 ++ tl ++ R ; sids := ids |>` >>
  qpat_x_assum `!n is a n1 th R. spv_e _ _ e' = _ /\ _ ==> _` (qspecl_then [`n1'`, `is2`, `b`, `n2`, `th1`, `tl ++ R`] mp_tac) >>
  simp[Abbr `th1`] >> Cases_on `leval ienv c e'` >> simp[]
  >- (strip_tac >> qexists_tac `th''` >> simp[] >> metis_tac[RTC_TRANS]) >>
  strip_tac >>
  `sword (senv_of ienv sm.sbufs) (th with <|sat := tl ++ R; sids := ids'|>) a' = SOME x`
    by (qpat_x_assum `sword _ (th with <|sat := _; sids := ids|>) a' = _` (SUBST1_TAC o SYM) >> irule sword_ids >>
        rw[] >> imp_res_tac spv_e_ids >> fs[]) >>
  qabbrev_tac `th2 = th with <|sat := tl ++ R; sids := ids'|>` >>
  `mloc (sstep sm (senv_of ienv sm.sbufs)) th th2` by (simp[Abbr `th2`] >> metis_tac[RTC_TRANS]) >>
  `n <= n1' /\ n1' <= n2` by (imp_res_tac spv_e_ids >> simp[]) >>
  Cases_on `spv_cmp l1` >> gvs[Abbr `tl`]
  >- (Cases_on `l1 = LRemS` >> gvs[]
  >- ((* the signed remainder *)
      `(!i. a' = SId i ==> i < n2) /\ (!i. b = SId i ==> i < n2)` by (imp_res_tac spv_e_ids >> rw[] >> res_tac >> simp[]) >>
      `sword (senv_of ienv sm.sbufs) th2 a' = SOME x /\ sword (senv_of ienv sm.sbufs) th2 b = SOME x'` by simp[Abbr `th2`] >>
      mp_tac (Q.INST [`env` |-> `senv_of ienv sm.sbufs`, `n` |-> `n2`, `a` |-> `a'`, `th` |-> `th2`, `y` |-> `x'`] srem_run) >>
      impl_tac >- simp[Abbr `th2`] >>
      Cases_on `lbin LRemS x x'` >> simp[]
      >- (strip_tac >> qexists_tac `th'` >> metis_tac[RTC_TRANS]) >>
      strip_tac >> qexists_tac `ids''` >>
      `th2 with <|sat := R; sids := ids''|> = th with <|sat := R; sids := ids''|>` by simp[Abbr `th2`] >>
      rpt conj_tac
      >- metis_tac[RTC_TRANS]
      >- (rw[] >> `ids'' i = th2.sids i` by simp[] >> simp[Abbr `th2`])
      >> fs[]) >>
      Cases_on `lbin l1 x x'` >> simp[]
      >- (qexists_tac `sbad th2` >> simp[sbad_def] >> irule RTC_TRANS >> qexists_tac `th2` >> simp[] >>
          `sbinv (spv_bin l1) x x' = NONE` by (imp_res_tac spv_bin_ok >> fs[]) >>
          irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `th2 with sub := T` >> simp[RTC_REFL] >>
          simp[Abbr `th2`, sstep_def, sinstr_step_def, sbad_def]) >>
      `sbinv (spv_bin l1) x x' = SOME x''` by (imp_res_tac spv_bin_ok >> fs[]) >>
      mp_tac (Q.INST [`th` |-> `th2`, `d` |-> `n2`, `v` |-> `x''`, `n` |-> `n2`, `n1` |-> `n2 + 1`,
                      `env` |-> `senv_of ienv sm.sbufs`, `i` |-> `SBin n2 (spv_bin l1) a' b`] sdef_ex) >>
      impl_tac >- simp[Abbr `th2`, sinstr_step_def, sdef_def] >>
      strip_tac >> qexists_tac `ids''` >>
      `th2 with <|sat := R; sids := ids''|> = th with <|sat := R; sids := ids''|>` by simp[Abbr `th2`] >>
      rpt conj_tac
      >- metis_tac[RTC_TRANS]
      >- (rw[] >> `ids'' i = th2.sids i` by simp[] >> simp[Abbr `th2`])
      >> fs[])
  >> (* comparison *)
     (drule spv_cmp_ok >> strip_tac >> simp[] >>
  qabbrev_tac `p = scmpv x'' x x'` >>
  qabbrev_tac `th3 = th2 with <| sat := [SSel (n2 + 1) (SId n2) (SConst 1w) (SConst 0w)] ++ R ;
                                 sids := (n2 =+ SOME (VB p)) th2.sids |>` >>
  `mloc (sstep sm (senv_of ienv sm.sbufs)) th2 th3`
    by (simp[Abbr `th3`] >> irule sdef_run >> simp[Abbr `th2`, sinstr_step_def, sdef_def, Abbr `p`]) >>
  mp_tac (Q.INST [`th` |-> `th3`, `d` |-> `n2 + 1`, `v` |-> `b2w p`, `n` |-> `n2`, `n1` |-> `n2 + 2`,
                  `env` |-> `senv_of ienv sm.sbufs`, `i` |-> `SSel (n2 + 1) (SId n2) (SConst 1w) (SConst 0w)`] sdef_ex) >>
  impl_tac >- (simp[Abbr `th3`, Abbr `th2`, sinstr_step_def, sdef_def, sword_def, sarg_def, APPLY_UPDATE_THM] >>
               Cases_on `p` >> simp[b2w_def]) >>
  strip_tac >> qexists_tac `ids''` >>
  `th3 with <|sat := R; sids := ids''|> = th with <|sat := R; sids := ids''|>` by simp[Abbr `th3`, Abbr `th2`] >>
  rpt conj_tac
  >- metis_tac[RTC_TRANS]
  >- (rw[] >> `ids'' i = th3.sids i` by simp[] >> simp[Abbr `th3`, Abbr `th2`, APPLY_UPDATE_THM])
  >> fs[]))
  >> (* LSel *)
  qpat_x_assum `spv_e _ _ _ = _` mp_tac >> simp[spv_e_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[eok_def] >>
  qabbrev_tac `tl = [SCmp n2 SINe x (SConst 0w); SSel (n2 + 1) (SId n2) a' b]` >>
  `n <= n0 /\ n0 <= n1' /\ n1' <= n2 /\ (!i. x = SId i ==> n <= i /\ i < n0) /\ (!i. a' = SId i ==> n0 <= i /\ i < n1') /\
   (!i. b = SId i ==> n1' <= i /\ i < n2)`
    by (imp_res_tac spv_e_ids >> simp[]) >>
  qpat_x_assum `!n is a n1 th R. spv_e _ _ e = _ /\ _ ==> _` (qspecl_then [`n`, `is0`, `x`, `n0`, `th`, `is1 ++ is2 ++ tl ++ R`] mp_tac) >>
  simp[] >> simp[leval_def] >> Cases_on `leval ienv c e` >> simp[] >> strip_tac >>
  qabbrev_tac `th1 = th with <| sat := is1 ++ is2 ++ tl ++ R ; sids := ids |>` >>
  qpat_x_assum `!n is a n1 th R. spv_e _ _ e' = _ /\ _ ==> _` (qspecl_then [`n0`, `is1`, `a'`, `n1'`, `th1`, `is2 ++ tl ++ R`] mp_tac) >>
  simp[Abbr `th1`] >> Cases_on `leval ienv c e'` >> simp[]
  >- (strip_tac >> qexists_tac `th''` >> simp[] >> metis_tac[RTC_TRANS]) >>
  strip_tac >>
  qabbrev_tac `th2 = th with <| sat := is2 ++ tl ++ R ; sids := ids' |>` >>
  qpat_x_assum `!n is a n1 th R. spv_e _ _ e'' = _ /\ _ ==> _` (qspecl_then [`n1'`, `is2`, `b`, `n2`, `th2`, `tl ++ R`] mp_tac) >>
  simp[Abbr `th2`] >> Cases_on `leval ienv c e''` >> simp[]
  >- (strip_tac >> qexists_tac `th''` >> simp[] >> metis_tac[RTC_TRANS]) >>
  strip_tac >>
  rename1 `SOME (if v0 <> 0w then v1 else v2)` >>
  `sword (senv_of ienv sm.sbufs) (th with <|sat := tl ++ R; sids := ids''|>) x = SOME v0`
    by (qpat_x_assum `sword _ (th with <|sat := _; sids := ids|>) x = _` (SUBST1_TAC o SYM) >> irule sword_ids >>
        rw[] >> res_tac >> fs[]) >>
  `sword (senv_of ienv sm.sbufs) (th with <|sat := tl ++ R; sids := ids''|>) a' = SOME v1`
    by (qpat_x_assum `sword _ (th with <|sat := _; sids := ids'|>) a' = _` (SUBST1_TAC o SYM) >> irule sword_ids >>
        rw[] >> res_tac >> fs[]) >>
  qabbrev_tac `th3 = th with <|sat := tl ++ R; sids := ids''|>` >>
  `mloc (sstep sm (senv_of ienv sm.sbufs)) th th3` by (simp[Abbr `th3`] >> metis_tac[RTC_TRANS]) >>
  qabbrev_tac `th4 = th3 with <| sat := [SSel (n2 + 1) (SId n2) a' b] ++ R ; sids := (n2 =+ SOME (VB (v0 <> (0w:word32)))) th3.sids |>` >>
  `mloc (sstep sm (senv_of ienv sm.sbufs)) th3 th4`
    by (simp[Abbr `th4`] >> irule sdef_run >> fs[Abbr `th3`, Abbr `tl`, sinstr_step_def, sdef_def, scmpv_def] >>
        simp[sword_def, sarg_def] >> simp[sthread_component_equality]) >>
  `sword (senv_of ienv sm.sbufs) th4 a' = SOME v1 /\ sword (senv_of ienv sm.sbufs) th4 b = SOME v2`
    by (conj_tac
        >- (qpat_x_assum `sword _ _ a' = SOME v1` (SUBST1_TAC o SYM) >> simp[Abbr `th4`, Abbr `th3`] >>
            Cases_on `a'` >> fs[sword_def, sarg_def, APPLY_UPDATE_THM])
        >> qpat_x_assum `sword _ _ b = SOME v2` (SUBST1_TAC o SYM) >> simp[Abbr `th4`, Abbr `th3`] >>
        Cases_on `b` >> fs[sword_def, sarg_def, APPLY_UPDATE_THM]) >>
  mp_tac (Q.INST [`th` |-> `th4`, `d` |-> `n2 + 1`, `v` |-> `if v0 <> (0w:word32) then v1 else v2`, `n` |-> `n2`, `n1` |-> `n2 + 2`,
                  `env` |-> `senv_of ienv sm.sbufs`, `i` |-> `SSel (n2 + 1) (SId n2) a' b`] sdef_ex) >>
  impl_tac >- (fs[Abbr `th4`, Abbr `th3`, sinstr_step_def, sdef_def, sarg_def, APPLY_UPDATE_THM] >>
               simp[sthread_component_equality]) >>
  disch_then (qx_choose_then `fids` strip_assume_tac) >> qexists_tac `fids` >>
  `th4 with <|sat := R; sids := fids|> = th with <|sat := R; sids := fids|>` by simp[Abbr `th4`, Abbr `th3`] >>
  rpt conj_tac
  >- metis_tac[RTC_TRANS]
  >- (rw[] >> `fids i = th4.sids i` by simp[] >> simp[Abbr `th4`, Abbr `th3`, APPLY_UPDATE_THM])
  >> fs[]
QED

(* ---- Where a statement's code is ----

   A position is what a thread has left of its block: the instructions, then the merge and terminator. spos is a block's start. *)
Definition spos_def:
  spos sm l = OPTION_MAP (\b. (b.sbody, (b.smerge, b.sterm))) (sblock_of sm l)
End

(* scode sm nh s n n' p q: from position p, the module has s's code, with ids n .. n'-1, ending at position q. *)
Inductive scode:
[~skip:]
  scode sm nh LSkip n n p p
[~set:]
  spv_e nh n e = (ie, a, n1) ==>
  scode sm nh (LSet r e) n n1 (ie ++ [SStoreVar r a] ++ R, X) (R, X)
[~load:]
  spv_e nh n e = (ie, a, n1) ==>
  scode sm nh (LLoad r sp e) n (n1 + 2)
    (ie ++ [(case sp of LBuf b => SChainBuf n1 b a | LShared => SChainSh n1 a); SLoad (n1 + 1) n1; SStoreVar r (SId (n1 + 1))]
        ++ R, X) (R, X)
[~store:]
  spv_e nh n e1 = (i1, a, n1) /\ spv_e nh (n1 + 1) e2 = (i2, x, n2) ==>
  scode sm nh (LStore sp e1 e2) n n2
    (i1 ++ [case sp of LBuf b => SChainBuf n1 b a | LShared => SChainSh n1 a] ++ i2 ++ [SStore n1 x] ++ R, X) (R, X)
[~atomic:]
  spv_e nh n e1 = (i1, a, n1) /\ spv_e nh (n1 + 1) e2 = (i2, x, n2) ==>
  scode sm nh (LAtomic op sp e1 e2) n (n2 + 1)
    (i1 ++ [case sp of LBuf b => SChainBuf n1 b a | LShared => SChainSh n1 a] ++ i2 ++ [SAtomic op n2 n1 x] ++ R, X) (R, X)
[~bar:]
  scode sm nh LBarrier n n (SBarrier :: R, X) (R, X)
[~seq:]
  scode sm nh s1 n n1 p q /\ scode sm nh s2 n1 n2 q p2 ==> scode sm nh (LSeq s1 s2) n n2 p p2
[~if:]
  spv_e nh n e = (ie, a, n1) /\
  spos sm n1 = SOME pt /\ spos sm (n1 + 1) = SOME pf /\ spos sm (n1 + 2) = SOME q /\
  scode sm nh s1 (n1 + 4) n2 pt ([], (SNoMerge, SBranch (n1 + 2))) /\
  scode sm nh s2 n2 n3 pf ([], (SNoMerge, SBranch (n1 + 2))) ==>
  scode sm nh (LIf e s1 s2) n n3
    (ie ++ [SCmp (n1 + 3) SINe a (SConst 0w)], (SSelMerge (n1 + 2), SBranchCond (n1 + 3) n1 (n1 + 1))) q
[~for:]
  spv_e nh n e = (ie, a, n1) /\
  spos sm n1 = SOME ([], (SLoopMerge (n1 + 4) (n1 + 3), SBranch (n1 + 1))) /\
  spos sm (n1 + 1) =
    SOME ([SLoadVar (n1 + 6) cv; SCmp (n1 + 5) SULt (SId (n1 + 6)) a], (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4))) /\
  spos sm (n1 + 2) = SOME pb /\
  spos sm (n1 + 3) =
    SOME ([SLoadVar (n1 + 7) cv; SBin (n1 + 8) SIAdd (SId (n1 + 7)) (SConst 1w); SStoreVar cv (SId (n1 + 8))],
          (SNoMerge, SBranch n1)) /\
  spos sm (n1 + 4) = SOME q /\
  scode sm nh s (n1 + 9) n2 pb ([], (SNoMerge, SBranch (n1 + 3))) ==>
  scode sm nh (LFor cv e s) n n2 (ie ++ [SStoreVar cv (SConst 0w)], (SNoMerge, SBranch n1)) q
End

(* A counted loop's blocks: header n1, test n1 + 1, body n1 + 2, step n1 + 3, after it n1 + 4; a is the bound's operand, computed
   before the loop, and the body has ids n1 + 9 .. n2 - 1. *)
Definition sfor_def:
  sfor sm nh cv s a n1 n2 q <=>
    spos sm n1 = SOME ([], (SLoopMerge (n1 + 4) (n1 + 3), SBranch (n1 + 1))) /\
    spos sm (n1 + 1) =
      SOME ([SLoadVar (n1 + 6) cv; SCmp (n1 + 5) SULt (SId (n1 + 6)) a], (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4))) /\
    (?pb. spos sm (n1 + 2) = SOME pb /\ scode sm nh s (n1 + 9) n2 pb ([], (SNoMerge, SBranch (n1 + 3)))) /\
    spos sm (n1 + 3) =
      SOME ([SLoadVar (n1 + 7) cv; SBin (n1 + 8) SIAdd (SId (n1 + 7)) (SConst 1w); SStoreVar cv (SId (n1 + 8))],
            (SNoMerge, SBranch n1)) /\
    spos sm (n1 + 4) = SOME q
End

(* The blocks spv_s makes are where scode needs them. Its first block, if it makes any, is the open block l closed; the open block it
   leaves, (l', is'), closes as is' ++ R then X. The code of s starts after is in block l and ends at (R, X). *)
Definition sopen_def:
  sopen bs (l : num) (is : sinstr list) is' R X =
    if bs = [] then (DROP (LENGTH is) is' ++ R, X)
    else (DROP (LENGTH is) (HD bs).sbody, ((HD bs).smerge, (HD bs).sterm))
End

Theorem sopen_app[local]:
  (bs1 = [] ==> IS_PREFIX is1 is) ==> sopen bs1 l is (is1 ++ l'') R X = sopen bs1 l is is1 (l'' ++ R) X
Proof
  rw[sopen_def] >> fs[IS_PREFIX_APPEND] >> simp[DROP_APPEND, SUB_PLUS]
QED

Theorem sopen_spos[local]:
  (!b. MEM b bt ==> sblock_of sm b.slabel = SOME b) /\
  (bt = [] ==> sblock_of sm lt = SOME <| slabel := lt ; sbody := it ; smerge := FST X ; sterm := SND X |>) /\
  (bt <> [] ==> (HD bt).slabel = lt) ==>
  spos sm lt = SOME (sopen bt lt [] it [] X)
Proof
  rw[spos_def, sopen_def] >> Cases_on `bt` >> fs[] >> first_x_assum (qspec_then `h` mp_tac) >> simp[] >>
  Cases_on `X` >> simp[]
QED

(* The cases of spv_s_code: straight-line code, a sequence, an if, a loop. *)
val srules = map (REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) (CONJUNCTS (SPEC_ALL scode_rules));
val line2_tac = qpat_x_assum `spv_s _ _ _ _ = _` mp_tac >> simp[spv_s_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >>
  gvs[sopen_def] >> rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, APPEND] >> simp[IS_PREFIX_APPEND] >>
  rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> FIRST (map (fn r => irule r >> simp[] >> NO_TAC) srules);
val seq_tac =
  qpat_x_assum `spv_s _ _ _ _ = _` mp_tac >> simp[spv_s_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  PairCases_on `o1` >> rename1 `spv_s nh n1 (l1, is1) s' = _` >>
  qpat_x_assum `!n l is bs l' is' n' R X. spv_s nh n (l,is) s' = _ /\ _ ==> _`
    (qspecl_then [`n1`, `l1`, `is1`, `bs2`, `l'`, `is'`, `n'`, `R`, `X`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >> fs[]) >> strip_tac >>
  Cases_on `bs2 = []`
  >- (fs[] >> qpat_x_assum `IS_PREFIX _ is1` (qx_choose_then `z` SUBST_ALL_TAC o REWRITE_RULE [IS_PREFIX_APPEND]) >>
      qpat_x_assum `l' = l1` SUBST_ALL_TAC >>
      qpat_x_assum `!n l is bs l' is' n' R X. spv_s nh n (l,is) s = _ /\ _ ==> _`
        (qspecl_then [`n`, `l`, `is`, `bs1`, `l1`, `is1`, `n1`, `z ++ R`, `X`] mp_tac) >>
      impl_tac >- (simp[] >> rpt strip_tac >> fs[]) >> strip_tac >>
      `sopen [] l1 is1 (is1 ++ z) R X = (z ++ R, X)` by simp[sopen_def, DROP_APPEND] >>
      `sopen bs1 l is (is1 ++ z) R X = sopen bs1 l is is1 (z ++ R) X` by (irule sopen_app >> fs[]) >>
      fs[] >> conj_tac >- (irule scode_seq >> qexistsl_tac [`n1`, `(z ++ R, X)`] >> fs[]) >>
      rw[] >> fs[IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
  `(HD bs2).slabel = l1 /\ IS_PREFIX (HD bs2).sbody is1` by fs[] >>
  qpat_x_assum `IS_PREFIX (HD bs2).sbody is1` (qx_choose_then `z` assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
  `MEM (HD bs2) (bs1 ++ bs2)` by (Cases_on `bs2` >> fs[]) >>
  `sblock_of sm l1 = SOME <| slabel := l1 ; sbody := is1 ++ z ; smerge := (HD bs2).smerge ; sterm := (HD bs2).sterm |>`
    by (qpat_x_assum `(HD bs2).slabel = l1` (SUBST1_TAC o SYM) >> qpat_x_assum `(HD bs2).sbody = _` (SUBST1_TAC o SYM) >>
        `<|slabel := (HD bs2).slabel; sbody := (HD bs2).sbody; smerge := (HD bs2).smerge; sterm := (HD bs2).sterm|> = HD bs2`
          by simp[sblock_component_equality] >> pop_assum SUBST1_TAC >>
        qpat_x_assum `!b. _ ==> sblock_of sm b.slabel = SOME b` (qspec_then `HD bs2` mp_tac) >> fs[]) >>
  qpat_x_assum `!n l is bs l' is' n' R X. spv_s nh n (l,is) s = _ /\ _ ==> _`
    (qspecl_then [`n`, `l`, `is`, `bs1`, `l1`, `is1`, `n1`, `z`, `((HD bs2).smerge, (HD bs2).sterm)`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >> fs[]) >> strip_tac >>
  `sopen bs2 l1 is1 is' R X = (z, ((HD bs2).smerge, (HD bs2).sterm))` by simp[sopen_def, DROP_APPEND] >>
  `sopen (bs1 ++ bs2) l is is' R X = sopen bs1 l is is1 z ((HD bs2).smerge, (HD bs2).sterm)`
    by (Cases_on `bs1 = []` >> gvs[sopen_def, IS_PREFIX_APPEND] >> simp[DROP_APPEND, SUB_PLUS] >>
        TRY (Cases_on `bs1` >> fs[DROP_APPEND])) >>
  `scode sm nh (LSeq s s') n n' (sopen (bs1 ++ bs2) l is is' R X) (R, X)`
    by (asm_rewrite_tac[] >> irule scode_seq >> qexistsl_tac [`n1`, `(z, (HD bs2).smerge, (HD bs2).sterm)`] >> fs[]) >>
  simp[] >> Cases_on `bs1 = []` >> gvs[IS_PREFIX_APPEND] >> TRY (Cases_on `bs1` >> fs[]) >> metis_tac[APPEND_ASSOC];
val if_tac =
  qpat_x_assum `spv_s _ _ _ _ = _` mp_tac >> simp[spv_s_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  qpat_x_assum `!n l is bs l' is' n' R X. spv_s nh n (l,is) s = _ /\ _ ==> _`
    (qspecl_then [`n1 + 4`, `n1`, `[]`, `bt`, `lt'`, `it`, `n2`, `[]`, `(SNoMerge, SBranch (n1 + 2))`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
               qpat_x_assum `!b. _ ==> sblock_of _ _ = _`
                 (qspec_then `<|slabel := lt'; sbody := it; smerge := SNoMerge; sterm := SBranch (n1 + 2)|>` mp_tac) >> simp[]) >>
  strip_tac >>
  qpat_x_assum `!n l is bs l' is' n' R X. spv_s nh n (l,is) s' = _ /\ _ ==> _`
    (qspecl_then [`n2`, `n1 + 1`, `[]`, `bf`, `lf'`, `if'`, `n'`, `[]`, `(SNoMerge, SBranch (n1 + 2))`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
               qpat_x_assum `!b. _ ==> sblock_of _ _ = _`
                 (qspec_then `<|slabel := lf'; sbody := if'; smerge := SNoMerge; sterm := SBranch (n1 + 2)|>` mp_tac) >> simp[]) >>
  strip_tac >>
  `spos sm n1 = SOME (sopen bt n1 ([]:sinstr list) it [] (SNoMerge, SBranch (n1 + 2)))`
    by (irule sopen_spos >> simp[] >> rpt strip_tac >> fs[] >>
        qpat_x_assum `!b. _ ==> sblock_of _ _ = _`
          (qspec_then `<|slabel := lt'; sbody := it; smerge := SNoMerge; sterm := SBranch (n1 + 2)|>` mp_tac) >> simp[]) >>
  `spos sm (n1 + 1) = SOME (sopen bf (n1 + 1) ([]:sinstr list) if' [] (SNoMerge, SBranch (n1 + 2)))`
    by (irule sopen_spos >> simp[] >> rpt strip_tac >> fs[] >>
        qpat_x_assum `!b. _ ==> sblock_of _ _ = _`
          (qspec_then `<|slabel := lf'; sbody := if'; smerge := SNoMerge; sterm := SBranch (n1 + 2)|>` mp_tac) >> simp[]) >>
  `spos sm (n1 + 2) = SOME (R, X)` by (simp[spos_def] >> Cases_on `X` >> fs[]) >>
  simp[sopen_def] >> rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> simp[] >>
  irule scode_if >> fs[] >> qexists_tac `n2` >> fs[];
fun blk_tac q = Q_TAC (fn rec_t => FIRST_ASSUM (fn a =>
  MP_TAC (SIMP_RULE (srw_ss()) [] (SPEC rec_t a)) >> simp[spos_def] >> NO_TAC)) q;
val for_tac =
  qpat_x_assum `spv_s _ _ _ _ = _` mp_tac >> simp[spv_s_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  qpat_x_assum `!n l is bs l' is' n' R X. spv_s nh n (l,is) s = _ /\ _ ==> _`
    (qspecl_then [`n1 + 9`, `n1 + 2`, `[]`, `bb`, `lb'`, `ib`, `n''`, `[]`, `(SNoMerge, SBranch (n1 + 3))`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >>
               blk_tac `<|slabel := lb'; sbody := ib; smerge := SNoMerge; sterm := SBranch (n1 + 3)|>`) >>
  strip_tac >>
  `spos sm (n1 + 2) = SOME (sopen bb (n1 + 2) ([]:sinstr list) ib [] (SNoMerge, SBranch (n1 + 3)))`
    by (irule sopen_spos >> simp[] >> rpt strip_tac >> fs[] >>
        blk_tac `<|slabel := lb'; sbody := ib; smerge := SNoMerge; sterm := SBranch (n1 + 3)|>`) >>
  `spos sm (n1 + 4) = SOME (R, X)` by (simp[spos_def] >> Cases_on `X` >> fs[]) >>
  `spos sm n1 = SOME ([], (SLoopMerge (n1 + 4) (n1 + 3), SBranch (n1 + 1)))`
    by blk_tac `<|slabel := n1; sbody := []; smerge := SLoopMerge (n1 + 4) (n1 + 3); sterm := SBranch (n1 + 1)|>` >>
  `spos sm (n1 + 1) = SOME ([SLoadVar (n1 + 6) n; SCmp (n1 + 5) SULt (SId (n1 + 6)) a],
                            (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4)))`
    by blk_tac `<|slabel := n1 + 1; sbody := [SLoadVar (n1 + 6) n; SCmp (n1 + 5) SULt (SId (n1 + 6)) a];
                  smerge := SNoMerge; sterm := SBranchCond (n1 + 5) (n1 + 2) (n1 + 4)|>` >>
  `spos sm (n1 + 3) = SOME ([SLoadVar (n1 + 7) n; SBin (n1 + 8) SIAdd (SId (n1 + 7)) (SConst 1w); SStoreVar n (SId (n1 + 8))],
                            (SNoMerge, SBranch n1))`
    by blk_tac `<|slabel := n1 + 3;
                  sbody := [SLoadVar (n1 + 7) n; SBin (n1 + 8) SIAdd (SId (n1 + 7)) (SConst 1w); SStoreVar n (SId (n1 + 8))];
                  smerge := SNoMerge; sterm := SBranch n1|>` >>
  simp[sopen_def] >> rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> simp[] >>
  irule scode_for >> fs[];

Theorem spv_s_code:
  !s n l is bs l' is' n' R X.
    spv_s nh n (l, is) s = (bs, (l', is'), n') /\
    (!b. MEM b bs ==> sblock_of sm b.slabel = SOME b) /\
    (bs <> [] ==> sblock_of sm l' = SOME <| slabel := l' ; sbody := is' ++ R ; smerge := FST X ; sterm := SND X |>) ==>
    scode sm nh s n n' (sopen bs l is is' R X) (R, X) /\
    (bs = [] ==> l' = l /\ IS_PREFIX is' is) /\ (bs <> [] ==> (HD bs).slabel = l /\ IS_PREFIX (HD bs).sbody is)
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (gvs[spv_s_def, sopen_def] >> simp[Once scode_cases])
  >- line2_tac >- line2_tac >- line2_tac >- line2_tac >- line2_tac >- seq_tac >- if_tac >> for_tac
QED

(* A position, or branches through empty blocks to the other position: the code after an if's arm can be some branches away
   (nested ifs end in empty merge blocks). *)
Definition shop_def:
  shop sm p q <=> ?m l. p = ([], (m, SBranch l)) /\ spos sm l = SOME q
End

Definition sgo_def:
  sgo sm = RTC (shop sm)
End

(* An IR continuation and the SPIR-V position that does it. lo: the ids the loops in fs rely on (their bounds' operands) are below
   lo, and the code to run before they are needed defines only ids from lo, so it leaves them. *)
Definition kont_def:
  (kont sm nh env p [] lo th <=> p = ([], (SNoMerge, SReturn))) /\
  (kont sm nh env p (LRun s :: fs) lo th <=>
     sok nh s /\ ?q q' n n' lo'. lo <= n /\ scode sm nh s n n' p q /\ sgo sm q q' /\ lo' <= lo /\ kont sm nh env q' fs lo' th) /\
  (kont sm nh env p (LIter cv w s :: fs) lo th <=>
     sok nh s /\ ?a n1 n2 q lo'. sfor sm nh cv s a n1 n2 q /\ spos sm (n1 + 1) = SOME p /\
       (!i. a = SId i ==> i < lo) /\ lo <= n1 + 5 /\ sword env th a = SOME w /\ lo' <= lo /\ (?q2. sgo sm q q2 /\ kont sm nh env q2 fs lo' th)) /\
  (kont sm nh env p (LNext cv w s :: fs) lo th <=>
     sok nh s /\ ?a n1 n2 q lo'. sfor sm nh cv s a n1 n2 q /\ p = ([], (SNoMerge, SBranch (n1 + 3))) /\
       (!i. a = SId i ==> i < lo) /\ lo <= n1 + 5 /\ sword env th a = SOME w /\ lo' <= lo /\ (?q2. sgo sm q q2 /\ kont sm nh env q2 fs lo' th))
End

val ih_tac = qpat_x_assum `!p lo th th'. _` irule >> qexists_tac `th` >> simp[] >> rw[] >> first_x_assum irule >> simp[];
val sw_tac = qpat_x_assum `sword env th a = _` (SUBST1_TAC o SYM) >> Cases_on `a` >> fs[sword_def, sarg_def];

Theorem kont_ids:
  !fs p lo th th'. kont sm nh env p fs lo th /\ (!i. i < lo ==> th'.sids i = th.sids i) ==> kont sm nh env p fs lo th'
Proof
  Induct >- simp[kont_def] >> Cases >> rw[kont_def]
  >- (qexistsl_tac [`q`, `q'`, `n`, `n'`, `lo'`] >> simp[] >> ih_tac)
  >- (qexistsl_tac [`a`, `n1`, `n2`, `q`, `lo'`] >> simp[] >> conj_tac >- sw_tac >> qexists_tac `q2` >> simp[] >> ih_tac)
  >> qexistsl_tac [`a`, `n2`, `q`, `lo'`] >> simp[] >> conj_tac >- sw_tac >> qexists_tac `q2` >> simp[] >> ih_tac
QED

(* ---- The relation at boundaries ---- *)

(* A SPIR-V thread past its prologue and an IR thread: both undefined; or the SPIR-V thread at the code of the IR thread's
   continuation; or about to do the load, store or atomic the IR thread is at, at the same word. *)
Definition bbody_def:
  bbody sm nh env ienv (t : num) (a : sthread) (c : lthread) <=>
    (a.sub /\ c.ub) \/
    (~a.sub /\ ~c.ub /\ a.sv = c.vars /\ a.stid = c.ltid /\ a.stid = t /\
     ((?p lo. sgo sm (a.sat, a.snext) p /\ kont sm nh env p c.lcont lo a) \/
      (?r sp e fs d R lo q. c.lcont = LRun (LLoad r sp e) :: fs /\
         a.sat = SLoad (d + 1) d :: SStoreVar r (SId (d + 1)) :: R /\ lo <= d /\ (?p. sgo sm (R, a.snext) p /\ kont sm nh env p fs lo a) /\
         a.sids d = SOME (VP q) /\ (!i. q <> PInfo i) /\
         OPTION_BIND (leval ienv c e) (\i. lres ienv c sp (w2n i)) = SOME (sloc env a q)) \/
      (?sp e1 e2 fs d x R lo q v. c.lcont = LRun (LStore sp e1 e2) :: fs /\
         a.sat = SStore d x :: R /\ (?p. sgo sm (R, a.snext) p /\ kont sm nh env p fs lo a) /\
         a.sids d = SOME (VP q) /\ (!i. q <> PInfo i) /\ sword env a x = SOME v /\
         OPTION_BIND (leval ienv c e1) (\i. lres ienv c sp (w2n i)) = SOME (sloc env a q) /\ leval ienv c e2 = SOME v) \/
      (?op sp e1 e2 fs r d x R lo q v. c.lcont = LRun (LAtomic op sp e1 e2) :: fs /\
         a.sat = SAtomic op r d x :: R /\ (?p. sgo sm (R, a.snext) p /\ kont sm nh env p fs lo a) /\
         a.sids d = SOME (VP q) /\ (!i. q <> PInfo i) /\ sword env a x = SOME v /\
         OPTION_BIND (leval ienv c e1) (\i. lres ienv c sp (w2n i)) = SOME (sloc env a q) /\ leval ienv c e2 = SOME v)))
End

(* In the prologue: at the test block with the counter at z, about to store 0 to word z, or at the barrier once z is past the
   workgroup memory. The IR thread waiting behind it is the kernel's initial one. Past the prologue: bbody. *)
Definition bspv_def:
  (bspv sm nh env ienv lk pv (t : num) (a : sthread) (PZero u z c) <=>
     u = t /\ c = linit lk t /\ ~a.sub /\ a.stid = t /\ z < sm.ssh + env.sgs /\ a.sv = (pv =+ n2w z) (K 0w) /\
     ((SOME (a.sat, a.snext) = spos sm 3) \/
      (a.sat = [SStore 9 (SConst 0w)] /\ a.snext = (SNoMerge, SBranch 5) /\ a.sids 9 = SOME (VP (PSh z)) /\ z < sm.ssh) \/
      (sm.ssh <= z /\ ?C Y. spos sm 6 = SOME (SBarrier :: SStoreVar pv (SConst 0w) :: C, Y) /\
                            a.sat = SBarrier :: SStoreVar pv (SConst 0w) :: C /\ a.snext = Y))) /\
  (bspv sm nh env ienv lk pv t a (PBody c) <=> bbody sm nh env ienv t a c)
End

(* ---- The IR's threads touch only their own workgroup's words ---- *)

Theorem lres_S[local]:
  lres ienv c sp i = SOME (S g j) ==> g = c.ltid DIV ienv.lgs /\ j < ienv.lwsize
Proof
  Cases_on `sp` >> rw[lres_def]
QED

Theorem lstep_local_ok:
  ienv.lwsize = ws /\ ienv.lgs = gs ==> local_ok (lstep ienv) (\t (c : lthread). c.ltid = t) ws gs
Proof
  rw[local_ok_def] >> gvs[lstep_def, AllCaseEqs(), setvar_def, lub_def] >> imp_res_tac lres_S >> simp[]
QED

(* ---- What siso_intro asks of a related pair, and two ways to meet it ---- *)

Definition bobl_def:
  bobl ss ls B (t : num) a c <=>
    (!a'. ss a = ALocal a' ==> ?a2 c2. mloc ss a' a2 /\ mloc ls c c2 /\ B t a2 c2) /\
    (ss a = ADone ==> ?c1. mloc ls c c1 /\ ls c1 = ADone /\ B t a c1) /\
    (!l k. ss a = ARead l k ==> ?c1 k'. mloc ls c c1 /\ ls c1 = ARead l k' /\ !v. qof ls ss B t (k v) (k' v)) /\
    (!l f a'. ss a = AUpdate l f a' ==> ?c1 c'. mloc ls c c1 /\ ls c1 = AUpdate l f c' /\ qof ls ss B t a' c') /\
    (!a'. ss a = ABar a' ==> ?c1 c'. mloc ls c c1 /\ ls c1 = ABar c' /\ qof ls ss B t a' c')
End

(* The IR may take local steps first. *)
Theorem bobl_pre:
  mloc ls c c0 /\ bobl ss ls B t a c0 ==> bobl ss ls B t a c
Proof
  rw[bobl_def] >> rpt strip_tac >> res_tac >> metis_tac[RTC_TRANS]
QED

(* The target runs local steps to a related pair. *)
Theorem bobl_run:
  mloc ss a a2 /\ a <> a2 /\ mloc ls c c2 /\ B t a2 c2 ==> bobl ss ls B t a c
Proof
  strip_tac >> qpat_x_assum `mloc ss a a2` mp_tac >> simp[Once RTC_CASES1] >> rw[] >> fs[] >>
  rw[bobl_def] >> fs[] >> metis_tac[]
QED

Theorem mloc_one:
  next x = ALocal y ==> mloc next x y
Proof
  rw[] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `y` >> simp[RTC_REFL]
QED

Theorem senter_spos:
  spos sm l = SOME (b, (m, tt)) ==> senter sm l th = th with <| sat := b ; snext := (m, tt) |>
Proof
  rw[spos_def, senter_def] >> Cases_on `sblock_of sm l` >> fs[] >> rw[]
QED

Theorem mloc_pbody:
  !c c'. mloc (lstep ienv) c c' ==> mloc (pnext (lstep ienv) ws gs) (PBody c) (PBody c')
Proof
  ho_match_mp_tac RTC_INDUCT >> rw[RTC_REFL] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `PBody c'` >> simp[pnext_def, amap_def]
QED

Theorem scode_mono:
  !s n n' p q. scode sm nh s n n' p q ==> n <= n'
Proof
  Induct_on `scode` >> rw[] >> imp_res_tac spv_e_ids >> simp[]
QED

(* The IR's steps that SPIR-V does not match, a skip and opening a sequence, make this smaller. *)
Definition fmeas2_def:
  fmeas2 [] = 0 /\ fmeas2 (LRun s :: fs) = 2 * lstmt_size s + 1 + fmeas2 fs /\
  fmeas2 (LIter v w s :: fs) = fmeas2 fs /\ fmeas2 (LNext v w s :: fs) = fmeas2 fs
End

Theorem bobl_run2:
  mloc ss a a1 /\ ss a1 = ALocal a2 /\ mloc ss a2 a3 /\ mloc ls c c2 /\ B t a3 c2 ==> bobl ss ls B t a c
Proof
  strip_tac >> Cases_on `a = a1`
  >- (gvs[] >> rw[bobl_def] >> metis_tac[]) >>
  qpat_x_assum `mloc ss a a1` mp_tac >> simp[Once RTC_CASES1] >> rw[] >> fs[] >>
  rw[bobl_def] >> fs[] >> qexistsl_tac [`a3`, `c2`] >> simp[] >>
  irule RTC_TRANS >> qexists_tac `a1` >> simp[] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> metis_tac[]
QED

Theorem chain_step:
  sm.sbufs = nh /\ sm.ssh = ienv.lwsize /\ pok nh sp /\ ~th.sub /\
  th.sat = (case sp of LBuf b => SChainBuf d b op | LShared => SChainSh d op) :: rest /\
  sword (senv_of ienv nh) th op = SOME x /\ th.stid = c.ltid ==>
  case lres ienv c sp (w2n x) of
    NONE => sstep sm (senv_of ienv nh) th = ALocal (sbad th)
  | SOME l => ?q. sstep sm (senv_of ienv nh) th = ALocal (sdef d (VP q) (th with sat := rest)) /\ (!i. q <> PInfo i) /\
                  sloc (senv_of ienv nh) (sdef d (VP q) (th with sat := rest)) q = l
Proof
  Cases_on `sp` >> rw[pok_def] >> simp[lres_def, sstep_def, sinstr_step_def] >>
  rw[senv_of_def, sloc_def, sdef_def] >> fs[senv_of_def] >>
  TRY (qexists_tac `PBuf n (w2n x)` >> simp[sloc_def] >> NO_TAC) >> TRY (qexists_tac `PSh (w2n x)` >> simp[sloc_def] >> NO_TAC)
QED

(* An IR thread at a statement and the SPIR-V thread at its code: the obligations of siso_intro, given them for smaller IR
   continuations. *)
Theorem obl_lrun:
  (!m'. m' < m ==> !c' a'. fmeas2 c'.lcont = m' /\ bbody sm nh (senv_of ienv nh) ienv t a' c' ==>
          bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a' c') /\
  fmeas2 c.lcont = m /\ sm.sbufs = nh /\ sm.ssh = ienv.lwsize /\ ~a.sub /\ ~c.ub /\ a.sv = c.vars /\ a.stid = c.ltid /\
  a.stid = t /\ c.lcont = LRun l :: fs /\ sok nh l /\ lo <= n /\ scode sm nh l n n' (a.sat, a.snext) q /\ sgo sm q q' /\
  lo' <= lo /\ kont sm nh (senv_of ienv nh) q' fs lo' a ==>
  bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a c
Proof
  strip_tac >> qpat_x_assum `scode _ _ _ _ _ _ _` (strip_assume_tac o ONCE_REWRITE_RULE [scode_cases])
  (* skip *)
  >- (gvs[] >> `lstep ienv c = ALocal (c with lcont := fs)` by simp[lstep_def] >>
      irule bobl_pre >> qexists_tac `c with lcont := fs` >> conj_tac >- (irule mloc_one >> simp[]) >>
      first_x_assum (qspec_then `fmeas2 fs` mp_tac) >> impl_tac >- fs[fmeas2_def] >> disch_then irule >>
      simp[bbody_def] >> disj1_tac >> qexistsl_tac [`q'`, `lo'`] >> fs[])
  (* set *)
  >- (qpat_x_assum `(a.sat, a.snext) = _` (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
      qpat_x_assum `q = _` SUBST_ALL_TAC >> qpat_x_assum `l = _` SUBST_ALL_TAC >>
      qspecl_then [`e`, `n`, `ie`, `a'`, `n'`, `a`, `[SStoreVar r a'] ++ R`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def]) >>
      Cases_on `leval ienv c e` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >>
          conj_tac >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >>
                       asm_rewrite_tac[]) >>
          irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      qabbrev_tac `a1 = a with <|sat := SStoreVar r a' :: R; sids := ids|>` >>
      qabbrev_tac `a2 = (a1 with sat := R) with sv := (r =+ x) a1.sv` >>
      `sword (senv_of ienv nh) a1 a' = SOME x` by (qpat_x_assum `sword _ _ a' = _` mp_tac >> simp[Abbr `a1`]) >>
      `mloc (sstep sm (senv_of ienv nh)) a1 a2`
        by (irule mloc_one >> qpat_x_assum `sword _ a1 a' = _` mp_tac >> simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def]) >>
      irule bobl_run >> qexistsl_tac [`a2`, `setvar r x (c with lcont := fs)`] >> rpt conj_tac
      >- (`a2.sat <> a.sat` by (simp[Abbr `a2`, Abbr `a1`] >> qpat_x_assum `a.sat = _` SUBST1_TAC >> strip_tac >>
                                pop_assum (mp_tac o AP_TERM ``LENGTH : sinstr list -> num``) >> simp[]) >>
          strip_tac >> qpat_x_assum `a2.sat <> a.sat` mp_tac >> pop_assum (fn eq => rewrite_tac[eq]))
      >- (simp[bbody_def, setvar_def, Abbr `a2`, Abbr `a1`] >> disj1_tac >> qexistsl_tac [`q'`, `lo'`] >>
          conj_tac >- simp[] >>
          irule kont_ids >> qexists_tac `a` >> simp[] >> rw[] >> qpat_x_assum `!i. i < n \/ n' <= i ==> _` irule >> simp[])
      >- (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac
          >- (qpat_x_assum `mloc _ a (a with <| sat := _ ; sids := ids |>)` mp_tac >> simp[Abbr `a1`]) >>
          first_assum ACCEPT_TAC)
      >> irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
         qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, setvar_def])
  (* load *)
  >- (qpat_x_assum `(a.sat, a.snext) = _` (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
      qpat_x_assum `q = _` SUBST_ALL_TAC >> qpat_x_assum `l = _` SUBST_ALL_TAC >>
      qabbrev_tac `ch = (case sp of LBuf b => SChainBuf n1 b a' | LShared => SChainSh n1 a')` >>
      qspecl_then [`e`, `n`, `ie`, `a'`, `n1`, `a`, `[ch; SLoad (n1 + 1) n1; SStoreVar r (SId (n1 + 1))] ++ R`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def] >> strip_tac >> qpat_x_assum `a.sat = _` mp_tac >> simp[]) >>
      Cases_on `leval ienv c e` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >>
          conj_tac >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >>
                       asm_rewrite_tac[]) >>
          irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      qabbrev_tac `a1 = a with <|sat := ch :: SLoad (n1 + 1) n1 :: SStoreVar r (SId (n1 + 1)) :: R; sids := ids|>` >>
      `mloc (sstep sm (senv_of ienv nh)) a a1` by (qpat_x_assum `mloc _ a _` mp_tac >> simp[Abbr `a1`]) >>
      `sword (senv_of ienv nh) a1 a' = SOME x` by (qpat_x_assum `sword _ _ a' = _` mp_tac >> simp[Abbr `a1`]) >>
      `pok nh sp` by (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def]) >>
      mp_tac (Q.INST [`th` |-> `a1`, `d` |-> `n1`, `op` |-> `a'`,
         `rest` |-> `SLoad (n1 + 1) n1 :: SStoreVar r (SId (n1 + 1)) :: R`] chain_step) >>
      impl_tac >- (simp[Abbr `a1`] >> fs[markerTheory.Abbrev_def]) >>
      Cases_on `lres ienv c sp (w2n x)` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`sbad a1`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[sbad_def] >>
          rpt conj_tac
          >- (strip_tac >> qpat_x_assum `~a.sub` mp_tac >> pop_assum (fn eq => rewrite_tac[eq]) >> simp[])
          >- (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac >- first_assum ACCEPT_TAC >> irule mloc_one >>
              qpat_x_assum `sstep _ _ a1 = _` mp_tac >> simp[sbad_def])
          >> irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> qpat_x_assum `lres _ _ _ _ = _` mp_tac >> rpt strip_tac >>
          simp[lstep_def, lub_def]) >>
      qabbrev_tac `a2 = sdef n1 (VP q) (a1 with sat := SLoad (n1 + 1) n1 :: SStoreVar r (SId (n1 + 1)) :: R)` >>
      irule bobl_run >> qexistsl_tac [`a2`, `c`] >> rpt conj_tac
      >- (`a2.sat <> a.sat` by (simp[Abbr `a2`, Abbr `a1`, sdef_def] >> qpat_x_assum `a.sat = _` SUBST1_TAC >> strip_tac >>
                                pop_assum (mp_tac o AP_TERM ``LENGTH : sinstr list -> num``) >> simp[]) >>
          strip_tac >> qpat_x_assum `a2.sat <> a.sat` mp_tac >> pop_assum (fn eq => rewrite_tac[eq]))
      >- (simp[bbody_def] >> rpt conj_tac >> TRY (simp[Abbr `a2`, Abbr `a1`, sdef_def] >> NO_TAC) >>
          disj2_tac >> qexistsl_tac [`n1`, `R`, `lo'`, `q`] >>
          `n <= n1` by (imp_res_tac spv_e_ids >> simp[]) >>
          `a2.snext = X /\ a2.sids n1 = SOME (VP q) /\ a2.sat = SLoad (n1 + 1) n1 :: SStoreVar r (SId (n1 + 1)) :: R`
            by simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
          asm_rewrite_tac[] >> simp[] >> rpt conj_tac
          >- (qexists_tac `q'` >> simp[] >> irule kont_ids >> qexists_tac `a` >> simp[] >> rw[] >>
              simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
              qpat_x_assum `!i. i < n \/ n1 <= i ==> _` irule >> simp[])
          >> qpat_x_assum `sloc _ _ q = _` (SUBST1_TAC o SYM) >> simp[Abbr `a2`])
      >- (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac >- first_assum ACCEPT_TAC >> irule mloc_one >>
          qpat_x_assum `sstep _ _ a1 = _` mp_tac >> simp[Abbr `a2`])
      >> simp[RTC_REFL])
  (* store *)
  >- (qpat_x_assum `(a.sat, a.snext) = _` (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
      qpat_x_assum `q = _` SUBST_ALL_TAC >> qpat_x_assum `l = _` SUBST_ALL_TAC >>
      qabbrev_tac `ch = (case sp of LBuf b => SChainBuf n1 b a' | LShared => SChainSh n1 a')` >>
      qspecl_then [`e1`, `n`, `i1`, `a'`, `n1`, `a`, `[ch] ++ i2 ++ [SStore n1 x] ++ R`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def] >> strip_tac >> qpat_x_assum `a.sat = _` mp_tac >> simp[]) >>
      Cases_on `leval ienv c e1` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >>
          conj_tac >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >>
                       asm_rewrite_tac[]) >>
          irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      rename1 `leval ienv c e1 = SOME xa` >>
      qabbrev_tac `a1 = a with <|sat := [ch] ++ i2 ++ [SStore n1 x] ++ R; sids := ids|>` >>
      `mloc (sstep sm (senv_of ienv nh)) a a1`
        by (qpat_x_assum `mloc _ a _` mp_tac >> rewrite_tac[markerTheory.Abbrev_def] >> qunabbrev_tac `a1` >> simp[]) >>
      `sword (senv_of ienv nh) a1 a' = SOME xa` by (qpat_x_assum `sword _ _ a' = _` mp_tac >> qunabbrev_tac `a1` >> simp[]) >>
      `pok nh sp` by (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def]) >>
      mp_tac (INST [``th:sthread`` |-> ``a1:sthread``, ``d:num`` |-> ``n1:num``, ``op:sarg`` |-> ``a':sarg``,
                    ``x:word32`` |-> ``xa:word32``, ``rest:sinstr list`` |-> ``i2 ++ SStore n1 (x:sarg) :: R``] chain_step) >>
      impl_tac >- (simp[Abbr `a1`] >> fs[markerTheory.Abbrev_def] >> rewrite_tac[GSYM APPEND_ASSOC, APPEND]) >>
      Cases_on `lres ienv c sp (w2n xa)` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`sbad a1`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[sbad_def] >>
          rpt conj_tac
          >- (strip_tac >> qpat_x_assum `~a.sub` mp_tac >> pop_assum (fn eq => rewrite_tac[eq]) >> simp[])
          >- (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac >- first_assum ACCEPT_TAC >> irule mloc_one >>
              qpat_x_assum `sstep _ _ a1 = _` mp_tac >> simp[sbad_def])
          >> irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> qpat_x_assum `lres _ _ _ _ = _` mp_tac >> rpt strip_tac >>
          simp[lstep_def, lub_def]) >>
      qabbrev_tac `a2 = sdef n1 (VP q) (a1 with sat := i2 ++ SStore n1 x :: R)` >>
      `mloc (sstep sm (senv_of ienv nh)) a a2`
        by (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac >- first_assum ACCEPT_TAC >> irule mloc_one >>
            qpat_x_assum `sstep _ _ a1 = _` mp_tac >> simp[Abbr `a2`]) >>
      `n <= n1 /\ n1 + 1 <= n'` by (imp_res_tac spv_e_ids >> simp[]) >>
      qspecl_then [`e2`, `n1 + 1`, `i2`, `x`, `n'`, `a2`, `[SStore n1 x] ++ R`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def, Abbr `a2`, Abbr `a1`, sdef_def]) >>
      Cases_on `leval ienv c e2` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >> rpt conj_tac
          >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >> asm_rewrite_tac[])
          >- metis_tac[RTC_TRANS]
          >> irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ e1 = _` mp_tac >> qpat_x_assum `leval _ _ e2 = _` mp_tac >>
          qpat_x_assum `lres _ _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      qabbrev_tac `a3 = a2 with <|sat := [SStore n1 x] ++ R; sids := ids'|>` >>
      sg `bbody sm nh (senv_of ienv nh) ienv t a3 c`
      >- (simp[bbody_def] >> rpt conj_tac >> TRY (simp[Abbr `a3`, Abbr `a2`, Abbr `a1`, sdef_def] >> NO_TAC) >>
          disj2_tac >> qexistsl_tac [`n1`, `x`, `R`, `lo'`, `q`] >>
          sg `a3.snext = X /\ a3.sat = SStore n1 x :: R /\ a3.sids n1 = SOME (VP q) /\ a3.stid = a.stid`
          >- (simp[Abbr `a3`] >> simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM]) >>
          asm_rewrite_tac[] >> simp[] >> rpt conj_tac
          >- (qexists_tac `q'` >> simp[] >> irule kont_ids >> qexists_tac `a` >> simp[] >> rw[] >>
              simp[Abbr `a3`] >>
              qpat_x_assum `!i. i < n1 + 1 \/ n' <= i ==> _` (qspec_then `i` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
              simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
              qpat_x_assum `!i. i < n \/ n1 <= i ==> _` irule >> simp[])
          >> TRY (qpat_x_assum `sword _ _ x = _` mp_tac >> simp[Abbr `a3`] >> NO_TAC) >>
          qpat_x_assum `sloc _ _ q = _` (SUBST1_TAC o SYM) >> simp[Abbr `a3`, Abbr `a2`, sdef_def] >>
          Cases_on `q` >> simp[sloc_def] >> qpat_x_assum `!i. PInfo _ <> PInfo i` (qspec_then `n''` mp_tac) >> simp[]) >>
      irule bobl_run >> qexistsl_tac [`a3`, `c`] >> rpt conj_tac
      >- (`a3.sat <> a.sat` by (simp[Abbr `a3`] >> qpat_x_assum `a.sat = _` SUBST1_TAC >> strip_tac >>
                                pop_assum (mp_tac o AP_TERM ``LENGTH : sinstr list -> num``) >> simp[]) >>
          strip_tac >> qpat_x_assum `a3.sat <> a.sat` mp_tac >> pop_assum (fn eq => rewrite_tac[eq]))
      >- first_assum ACCEPT_TAC
      >- (irule RTC_TRANS >> qexists_tac `a2` >> conj_tac >- first_assum ACCEPT_TAC >> simp[Abbr `a3`])
      >> simp[RTC_REFL])
  (* atomic *)
  >- (qpat_x_assum `(a.sat, a.snext) = _` (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
      qpat_x_assum `q = _` SUBST_ALL_TAC >> qpat_x_assum `l = _` SUBST_ALL_TAC >>
      qabbrev_tac `ch = (case sp of LBuf b => SChainBuf n1 b a' | LShared => SChainSh n1 a')` >>
      qspecl_then [`e1`, `n`, `i1`, `a'`, `n1`, `a`, `[ch] ++ i2 ++ [SAtomic op n2 n1 x] ++ R`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def] >> strip_tac >> qpat_x_assum `a.sat = _` mp_tac >> simp[]) >>
      Cases_on `leval ienv c e1` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >>
          conj_tac >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >>
                       asm_rewrite_tac[]) >>
          irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      rename1 `leval ienv c e1 = SOME xa` >>
      qabbrev_tac `a1 = a with <|sat := [ch] ++ i2 ++ [SAtomic op n2 n1 x] ++ R; sids := ids|>` >>
      `mloc (sstep sm (senv_of ienv nh)) a a1`
        by (qpat_x_assum `mloc _ a _` mp_tac >> rewrite_tac[markerTheory.Abbrev_def] >> qunabbrev_tac `a1` >> simp[]) >>
      `sword (senv_of ienv nh) a1 a' = SOME xa` by (qpat_x_assum `sword _ _ a' = _` mp_tac >> qunabbrev_tac `a1` >> simp[]) >>
      `pok nh sp` by (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def]) >>
      mp_tac (INST [``th:sthread`` |-> ``a1:sthread``, ``d:num`` |-> ``n1:num``, ``op:sarg`` |-> ``a':sarg``,
                    ``x:word32`` |-> ``xa:word32``, ``rest:sinstr list`` |-> ``i2 ++ SAtomic op n2 n1 (x:sarg) :: R``] chain_step) >>
      impl_tac >- (simp[Abbr `a1`] >> fs[markerTheory.Abbrev_def] >> rewrite_tac[GSYM APPEND_ASSOC, APPEND]) >>
      Cases_on `lres ienv c sp (w2n xa)` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`sbad a1`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[sbad_def] >>
          rpt conj_tac
          >- (strip_tac >> qpat_x_assum `~a.sub` mp_tac >> pop_assum (fn eq => rewrite_tac[eq]) >> simp[])
          >- (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac >- first_assum ACCEPT_TAC >> irule mloc_one >>
              qpat_x_assum `sstep _ _ a1 = _` mp_tac >> simp[sbad_def])
          >> irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> qpat_x_assum `lres _ _ _ _ = _` mp_tac >> rpt strip_tac >>
          simp[lstep_def, lub_def]) >>
      qabbrev_tac `a2 = sdef n1 (VP q) (a1 with sat := i2 ++ SAtomic op n2 n1 x :: R)` >>
      `mloc (sstep sm (senv_of ienv nh)) a a2`
        by (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac >- first_assum ACCEPT_TAC >> irule mloc_one >>
            qpat_x_assum `sstep _ _ a1 = _` mp_tac >> simp[Abbr `a2`]) >>
      `n <= n1 /\ n1 + 1 <= n2` by (imp_res_tac spv_e_ids >> simp[]) >>
      qspecl_then [`e2`, `n1 + 1`, `i2`, `x`, `n2`, `a2`, `[SAtomic op n2 n1 x] ++ R`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def, Abbr `a2`, Abbr `a1`, sdef_def]) >>
      Cases_on `leval ienv c e2` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >> rpt conj_tac
          >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >> asm_rewrite_tac[])
          >- metis_tac[RTC_TRANS]
          >> irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ e1 = _` mp_tac >> qpat_x_assum `leval _ _ e2 = _` mp_tac >>
          qpat_x_assum `lres _ _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      qabbrev_tac `a3 = a2 with <|sat := [SAtomic op n2 n1 x] ++ R; sids := ids'|>` >>
      sg `bbody sm nh (senv_of ienv nh) ienv t a3 c`
      >- (simp[bbody_def] >> rpt conj_tac >> TRY (simp[Abbr `a3`, Abbr `a2`, Abbr `a1`, sdef_def] >> NO_TAC) >>
          disj2_tac >> qexistsl_tac [`n2`, `n1`, `x`, `R`, `lo'`, `q`] >>
          sg `a3.snext = X /\ a3.sat = SAtomic op n2 n1 x :: R /\ a3.sids n1 = SOME (VP q) /\ a3.stid = a.stid`
          >- (simp[Abbr `a3`] >> simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM]) >>
          asm_rewrite_tac[] >> simp[] >> rpt conj_tac
          >- (qexists_tac `q'` >> simp[] >> irule kont_ids >> qexists_tac `a` >> simp[] >> rw[] >>
              simp[Abbr `a3`] >>
              qpat_x_assum `!i. i < n1 + 1 \/ n2 <= i ==> _` (qspec_then `i` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
              simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
              qpat_x_assum `!i. i < n \/ n1 <= i ==> _` irule >> simp[])
          >> TRY (qpat_x_assum `sword _ _ x = _` mp_tac >> simp[Abbr `a3`] >> NO_TAC) >>
          qpat_x_assum `sloc _ _ q = _` (SUBST1_TAC o SYM) >> simp[Abbr `a3`, Abbr `a2`, sdef_def] >>
          Cases_on `q` >> simp[sloc_def] >> qpat_x_assum `!i. PInfo _ <> PInfo i` (qspec_then `n''` mp_tac) >> simp[]) >>
      irule bobl_run >> qexistsl_tac [`a3`, `c`] >> rpt conj_tac
      >- (`a3.sat <> a.sat` by (simp[Abbr `a3`] >> qpat_x_assum `a.sat = _` SUBST1_TAC >> strip_tac >>
                                pop_assum (mp_tac o AP_TERM ``LENGTH : sinstr list -> num``) >> simp[]) >>
          strip_tac >> qpat_x_assum `a3.sat <> a.sat` mp_tac >> pop_assum (fn eq => rewrite_tac[eq]))
      >- first_assum ACCEPT_TAC
      >- (irule RTC_TRANS >> qexists_tac `a2` >> conj_tac >- first_assum ACCEPT_TAC >> simp[Abbr `a3`])
      >> simp[RTC_REFL])
  (* barrier *)
  >- (qpat_x_assum `(a.sat, a.snext) = _` (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
      qpat_x_assum `q = _` SUBST_ALL_TAC >> qpat_x_assum `l = _` SUBST_ALL_TAC >>
      `sstep sm (senv_of ienv nh) a = ABar (a with sat := R)` by simp[sstep_def, sinstr_step_def] >>
      `lstep ienv c = ABar (c with lcont := fs)` by simp[lstep_def] >>
      simp[bobl_def] >> qexistsl_tac [`c`, `c with lcont := fs`] >> simp[RTC_REFL, qof_def] >>
      qexistsl_tac [`a with sat := R`, `c with lcont := fs`] >> simp[RTC_REFL, bbody_def] >>
      disj1_tac >> qexistsl_tac [`q'`, `lo'`] >> simp[] >> irule kont_ids >> qexists_tac `a` >> simp[])
  (* seq *)
  >- (qpat_x_assum `l = _` SUBST_ALL_TAC >>
      `lstep ienv c = ALocal (c with lcont := LRun s1 :: LRun s2 :: fs)` by simp[lstep_def] >>
      irule bobl_pre >> qexists_tac `c with lcont := LRun s1 :: LRun s2 :: fs` >> conj_tac >- (irule mloc_one >> simp[]) >>
      first_x_assum (qspec_then `fmeas2 (LRun s1 :: LRun s2 :: fs)` mp_tac) >> impl_tac >- fs[fmeas2_def] >>
      disch_then irule >> simp[bbody_def] >> disj1_tac >> qexistsl_tac [`(a.sat, a.snext)`, `lo`] >>
      simp[sgo_def, RTC_REFL, kont_def] >> qpat_x_assum `sok _ _` mp_tac >> simp[sok_def] >> strip_tac >>
      qexistsl_tac [`q''`, `q''`, `n`, `n1`, `lo`] >> simp[sgo_def, RTC_REFL] >>
      imp_res_tac scode_mono >> qexistsl_tac [`q`, `q'`, `n1`, `n'`, `lo'`] >> fs[sgo_def])
  (* if *)
  >- (qpat_x_assum `(a.sat, a.snext) = _` (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
      qpat_x_assum `l = _` SUBST_ALL_TAC >>
      qspecl_then [`e`, `n`, `ie`, `a'`, `n1`, `a`, `[SCmp (n1 + 3) SINe a' (SConst 0w)]`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def]) >>
      Cases_on `leval ienv c e` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >>
          conj_tac >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >>
                       asm_rewrite_tac[]) >>
          irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      qabbrev_tac `a1 = a with <|sat := [SCmp (n1 + 3) SINe a' (SConst 0w)]; sids := ids|>` >>
      qabbrev_tac `a2 = sdef (n1 + 3) (VB (x <> 0w)) (a1 with sat := [])` >>
      `mloc (sstep sm (senv_of ienv nh)) a1 a2`
        by (irule mloc_one >> qpat_x_assum `sword _ _ a' = _` mp_tac >>
            simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, scmpv_def, sword_def, sarg_def]) >>
      `n <= n1 /\ n1 + 4 <= n2 /\ n2 <= n'` by (imp_res_tac spv_e_ids >> imp_res_tac scode_mono >> simp[]) >>
      `lstep ienv c = ALocal (c with lcont := LRun (if x <> 0w then s1 else s2) :: fs)`
        by (qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
            qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def]) >>
            `!i. i < lo' ==> a2.sids i = a.sids i`
        by (rw[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
            qpat_x_assum `!i. i < n \/ n1 <= i ==> _` irule >> simp[]) >>
      `sgo sm ([], (SNoMerge, SBranch (n1 + 2))) q'`
        by (simp[sgo_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `q` >>
            conj_tac >- simp[shop_def] >> qpat_x_assum `sgo sm q q'` mp_tac >> simp[sgo_def]) >>
      PairCases_on `pt` >> PairCases_on `pf` >>
      Cases_on `x <> 0w` >> fs[]
      >- (
          qabbrev_tac `a3 = a2 with <| sat := pt0 ; snext := (pt1, pt2) |>` >>
          `mloc (sstep sm (senv_of ienv nh)) a2 a3`
            by (irule mloc_one >> simp[Abbr `a3`, Abbr `a2`, Abbr `a1`, sstep_def, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
                qpat_assum `spos sm n1 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
                simp[sthread_component_equality]) >>
          irule bobl_run2 >> qexistsl_tac [`a1`, `a2`, `a3`, `c with lcont := LRun s1 :: fs`] >> rpt conj_tac
          >- (`!i. i < lo' ==> a3.sids i = a.sids i` by (rw[] >> `a3.sids = a2.sids` by simp[Abbr `a3`] >> simp[]) >>
              `a3.sv = a.sv /\ a3.stid = a.stid /\ ~a3.sub /\ a3.sat = pt0 /\ a3.snext = (pt1, pt2)`
                by simp[Abbr `a3`, Abbr `a2`, Abbr `a1`, sdef_def] >>
              simp[bbody_def] >> disj1_tac >>
              qexistsl_tac [`(pt0, pt1, pt2)`, `lo'`] >> simp[sgo_def, RTC_REFL, kont_def] >>
              qpat_x_assum `sok _ _` mp_tac >> simp[sok_def] >> strip_tac >>
              qexistsl_tac [`([], (SNoMerge, SBranch (n1 + 2)))`, `q'`, `n1 + 4`, `n2`, `lo'`] >> fs[sgo_def] >>
              irule kont_ids >> qexists_tac `a` >> simp[])
          >- (qpat_x_assum `sword _ _ a' = _` mp_tac >>
              simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, scmpv_def, sword_def, sarg_def])
          >- (qpat_x_assum `mloc _ a _` mp_tac >> simp[Abbr `a1`])
          >- first_assum ACCEPT_TAC
          >> irule mloc_one >> simp[])
      >> (
          qabbrev_tac `a3 = a2 with <| sat := pf0 ; snext := (pf1, pf2) |>` >>
          `mloc (sstep sm (senv_of ienv nh)) a2 a3`
            by (irule mloc_one >> simp[Abbr `a3`, Abbr `a2`, Abbr `a1`, sstep_def, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
                qpat_assum `spos sm (n1 + 1) = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
                simp[sthread_component_equality]) >>
          irule bobl_run2 >> qexistsl_tac [`a1`, `a2`, `a3`, `c with lcont := LRun s2 :: fs`] >> rpt conj_tac
          >- (`!i. i < lo' ==> a3.sids i = a.sids i` by (rw[] >> `a3.sids = a2.sids` by simp[Abbr `a3`] >> simp[]) >>
              `a3.sv = a.sv /\ a3.stid = a.stid /\ ~a3.sub /\ a3.sat = pf0 /\ a3.snext = (pf1, pf2)`
                by simp[Abbr `a3`, Abbr `a2`, Abbr `a1`, sdef_def] >>
              simp[bbody_def] >> disj1_tac >>
              qexistsl_tac [`(pf0, pf1, pf2)`, `lo'`] >> simp[sgo_def, RTC_REFL, kont_def] >>
              qpat_x_assum `sok _ _` mp_tac >> simp[sok_def] >> strip_tac >>
              qexistsl_tac [`([], (SNoMerge, SBranch (n1 + 2)))`, `q'`, `n2`, `n'`, `lo'`] >> fs[sgo_def] >>
              irule kont_ids >> qexists_tac `a` >> simp[])
          >- (qpat_x_assum `sword _ _ a' = _` mp_tac >>
              simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, scmpv_def, sword_def, sarg_def])
          >- (qpat_x_assum `mloc _ a _` mp_tac >> simp[Abbr `a1`])
          >- first_assum ACCEPT_TAC
          >> irule mloc_one >> simp[]))
  (* for *)
  >> (qpat_x_assum `(a.sat, a.snext) = _` (strip_assume_tac o REWRITE_RULE [pairTheory.PAIR_EQ]) >>
      qpat_x_assum `l = _` SUBST_ALL_TAC >>
      qspecl_then [`e`, `n`, `ie`, `a'`, `n1`, `a`, `[SStoreVar cv (SConst 0w)]`] mp_tac
        (Q.INST [`env` |-> `senv_of ienv nh`] spv_e_run) >>
      impl_tac >- (qpat_x_assum `sok _ _` mp_tac >> simp[sok_def]) >>
      Cases_on `leval ienv c e` >> rewrite_tac[optionTheory.option_case_def] >> BETA_TAC >> strip_tac
      >- (irule bobl_run >> qexistsl_tac [`th'`, `lub c`] >> rewrite_tac[bbody_def, lub_def] >> simp[] >>
          conj_tac >- (strip_tac >> qpat_x_assum `th'.sub` mp_tac >> qpat_x_assum `a = th'` (SUBST1_TAC o SYM) >>
                       asm_rewrite_tac[]) >>
          irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
          qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, lub_def]) >>
      qabbrev_tac `a1 = a with <|sat := [SStoreVar cv (SConst 0w)]; sids := ids|>` >>
      qabbrev_tac `a2 = (a1 with sat := []) with sv := (cv =+ 0w) a1.sv` >>
      qabbrev_tac `a4 = a2 with <| sat := [SLoadVar (n1 + 6) cv; SCmp (n1 + 5) SULt (SId (n1 + 6)) a'] ;
                                   snext := (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4)) |>` >>
      `mloc (sstep sm (senv_of ienv nh)) a2 a4`
        by (irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
            qexists_tac `a2 with <| sat := [] ; snext := (SLoopMerge (n1 + 4) (n1 + 3), SBranch (n1 + 1)) |>` >>
            conj_tac
            >- (simp[Abbr `a2`, Abbr `a1`, sstep_def] >>
                qpat_assum `spos sm n1 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
                simp[sthread_component_equality]) >>
            irule mloc_one >> simp[Abbr `a4`, Abbr `a2`, Abbr `a1`, sstep_def] >>
            qpat_assum `spos sm (n1 + 1) = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
            simp[sthread_component_equality]) >>
      `n <= n1` by (imp_res_tac spv_e_ids >> simp[]) >>
      `a4.sv = (cv =+ 0w) c.vars /\ a4.stid = a.stid /\ ~a4.sub /\ a4.sids = ids`
        by simp[Abbr `a4`, Abbr `a2`, Abbr `a1`] >>
      `sword (senv_of ienv nh) a1 a' = SOME x` by (qpat_x_assum `sword _ _ a' = _` mp_tac >> simp[Abbr `a1`]) >>
      `sword (senv_of ienv nh) a4 a' = sword (senv_of ienv nh) a1 a'`
        by (Cases_on `a'` >> simp[sword_def, sarg_def] >>
            qpat_x_assum `sword _ a1 _ = _` mp_tac >> simp[sword_def, sarg_def, Abbr `a1`]) >>
      irule bobl_run2 >> qexistsl_tac [`a1`, `a2`, `a4`, `setvar cv 0w (c with lcont := LIter cv x s :: fs)`] >>
      rpt conj_tac
      >- (simp[bbody_def, setvar_def] >>
          qexistsl_tac [`(a4.sat, a4.snext)`, `n1`] >> simp[sgo_def, RTC_REFL, kont_def] >>
          qpat_x_assum `sok _ _` mp_tac >> simp[sok_def] >> strip_tac >>
          qexistsl_tac [`a'`, `n1`, `n'`, `q`, `lo'`] >> simp[sfor_def] >> rpt conj_tac >>
          TRY (simp[Abbr `a4`] >> NO_TAC) >> TRY (rw[] >> imp_res_tac spv_e_ids >> fs[] >> NO_TAC) >>
          TRY (fs[] >> NO_TAC) >>
          qexists_tac `q'` >> fs[sgo_def] >> irule kont_ids >> qexists_tac `a` >> simp[] >> rw[] >>
          qpat_x_assum `!i. i < n \/ n1 <= i ==> _` irule >> simp[])
      >- simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, sword_def, sarg_def]
      >- (qpat_x_assum `mloc _ a _` mp_tac >> simp[Abbr `a1`])
      >- first_assum ACCEPT_TAC
      >> irule mloc_one >> qpat_x_assum `c.lcont = _` mp_tac >> qpat_x_assum `~c.ub` mp_tac >>
      qpat_x_assum `leval _ _ _ = _` mp_tac >> rpt strip_tac >> simp[lstep_def, setvar_def])
QED

(* A loop's test: into the body or out of the loop, as the IR goes. *)
Theorem obl_liter:
  sm.sbufs = nh /\ ~a.sub /\ ~c.ub /\ a.sv = c.vars /\ a.stid = c.ltid /\ a.stid = t /\
  c.lcont = LIter cv w s :: fs /\ sok nh s /\ sfor sm nh cv s a0 n1 n2 q /\ spos sm (n1 + 1) = SOME (a.sat, a.snext) /\
  (!i. a0 = SId i ==> i < lo) /\ lo <= n1 + 5 /\ sword (senv_of ienv nh) a a0 = SOME w /\ lo' <= lo /\
  sgo sm q q2 /\ kont sm nh (senv_of ienv nh) q2 fs lo' a ==>
  bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a c
Proof
  strip_tac >> qpat_x_assum `sfor _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [sfor_def]) >>
  `a.sat = [SLoadVar (n1 + 6) cv; SCmp (n1 + 5) SULt (SId (n1 + 6)) a0] /\
   a.snext = (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4))` by fs[] >>
  qabbrev_tac `a1 = sdef (n1 + 6) (VW (a.sv cv)) (a with sat := [SCmp (n1 + 5) SULt (SId (n1 + 6)) a0])` >>
  qabbrev_tac `a2 = sdef (n1 + 5) (VB (a.sv cv <+ w)) (a1 with sat := [])` >>
  `sstep sm (senv_of ienv nh) a = ALocal a1` by simp[Abbr `a1`, sstep_def, sinstr_step_def] >>
  `sword (senv_of ienv nh) a1 a0 = SOME w`
    by (qpat_x_assum `sword _ a a0 = _` mp_tac >> Cases_on `a0` >>
        simp[Abbr `a1`, sword_def, sarg_def, sdef_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[]) >>
  `mloc (sstep sm (senv_of ienv nh)) a1 a2`
    by (irule mloc_one >> qpat_x_assum `sword _ a1 a0 = _` mp_tac >>
        simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, sword_def, sarg_def, sdef_def, scmpv_def,
             combinTheory.APPLY_UPDATE_THM]) >>
  `!i. i < n1 + 5 ==> a2.sids i = a.sids i`
    by simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
  `a2.sv = a.sv /\ a2.stid = a.stid /\ ~a2.sub /\ a2.sat = [] /\
   a2.snext = (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4)) /\ a2.sids (n1 + 5) = SOME (VB (a.sv cv <+ w))`
    by simp[Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
  PairCases_on `pb` >> PairCases_on `q` >>
  Cases_on `a.sv cv <+ w`
  >- (qabbrev_tac `a3 = a2 with <| sat := pb0 ; snext := (pb1, pb2) |>` >>
      `sstep sm (senv_of ienv nh) a2 = ALocal a3`
        by (simp[sstep_def] >> qpat_assum `spos sm (n1 + 2) = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
            simp[Abbr `a3`]) >>
      irule bobl_run2 >> qexistsl_tac [`a`, `a1`, `a3`, `c with lcont := LRun s :: LNext cv w s :: fs`] >>
      rpt conj_tac
      >- (`!i. i < n1 + 5 ==> a3.sids i = a.sids i` by simp[Abbr `a3`] >>
          `a3.sv = a.sv /\ a3.stid = a.stid /\ ~a3.sub /\ a3.sat = pb0 /\ a3.snext = (pb1, pb2)` by simp[Abbr `a3`] >>
          simp[bbody_def] >> disj1_tac >> qexistsl_tac [`(pb0, pb1, pb2)`, `n1 + 9`] >> simp[sgo_def, RTC_REFL, kont_def] >>
          qexistsl_tac [`([], (SNoMerge, SBranch (n1 + 3)))`, `([], (SNoMerge, SBranch (n1 + 3)))`, `n1 + 9`, `n2`, `lo`] >>
          simp[RTC_REFL] >>
          qexistsl_tac [`a0`, `n2`, `(q0, q1, q2')`, `lo'`] >> simp[sfor_def] >> rpt conj_tac
          >- (qpat_x_assum `sword _ a a0 = _` mp_tac >> Cases_on `a0` >> simp[sword_def, sarg_def] >> rw[] >> fs[])
          >> qexists_tac `q2` >> fs[sgo_def] >> irule kont_ids >> qexists_tac `a` >> simp[])
      >- first_assum ACCEPT_TAC
      >- simp[RTC_REFL]
      >- (irule RTC_TRANS >> qexists_tac `a2` >> simp[] >> irule mloc_one >> simp[])
      >> irule mloc_one >> qpat_x_assum `a.sv cv <+ w` mp_tac >> qpat_assum `a.sv = c.vars` (fn th => rewrite_tac[th]) >>
      simp[lstep_def]) >>
  qabbrev_tac `a3 = a2 with <| sat := q0 ; snext := (q1, q2') |>` >>
  `sstep sm (senv_of ienv nh) a2 = ALocal a3`
    by (simp[sstep_def] >> qpat_assum `spos sm (n1 + 4) = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[Abbr `a3`]) >>
  irule bobl_run2 >> qexistsl_tac [`a`, `a1`, `a3`, `c with lcont := fs`] >> rpt conj_tac
  >- (`!i. i < n1 + 5 ==> a3.sids i = a.sids i` by simp[Abbr `a3`] >>
      `a3.sv = a.sv /\ a3.stid = a.stid /\ ~a3.sub /\ a3.sat = q0 /\ a3.snext = (q1, q2')` by simp[Abbr `a3`] >>
      simp[bbody_def] >> disj1_tac >> qexistsl_tac [`q2`, `lo'`] >> simp[] >> irule kont_ids >> qexists_tac `a` >> simp[])
  >- first_assum ACCEPT_TAC
  >- simp[RTC_REFL]
  >- (irule RTC_TRANS >> qexists_tac `a2` >> simp[] >> irule mloc_one >> simp[])
  >> irule mloc_one >> qpat_x_assum `~(a.sv cv <+ w)` mp_tac >> qpat_assum `a.sv = c.vars` (fn th => rewrite_tac[th]) >>
  simp[lstep_def]
QED

(* A loop's step: the counter up by one, back to the test. *)
Theorem obl_lnext:
  sm.sbufs = nh /\ ~a.sub /\ ~c.ub /\ a.sv = c.vars /\ a.stid = c.ltid /\ a.stid = t /\
  c.lcont = LNext cv w s :: fs /\ sok nh s /\ sfor sm nh cv s a0 n1 n2 q /\
  (a.sat, a.snext) = ([], (SNoMerge, SBranch (n1 + 3))) /\
  (!i. a0 = SId i ==> i < lo) /\ lo <= n1 + 5 /\ sword (senv_of ienv nh) a a0 = SOME w /\ lo' <= lo /\
  sgo sm q q2 /\ kont sm nh (senv_of ienv nh) q2 fs lo' a ==>
  bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a c
Proof
  strip_tac >> qpat_x_assum `sfor _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [sfor_def]) >>
  `a.sat = [] /\ a.snext = (SNoMerge, SBranch (n1 + 3))` by fs[] >>
  qabbrev_tac `blk = [SLoadVar (n1 + 7) cv; SBin (n1 + 8) SIAdd (SId (n1 + 7)) (SConst 1w); SStoreVar cv (SId (n1 + 8))]` >>
  qabbrev_tac `a1 = a with <| sat := blk ; snext := (SNoMerge, SBranch n1) |>` >>
  `sstep sm (senv_of ienv nh) a = ALocal a1`
    by (simp[sstep_def] >> qpat_assum `spos sm (n1 + 3) = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[Abbr `a1`, Abbr `blk`]) >>
  qabbrev_tac `a4 = (a1 with <| sat := [] ;
                                sids := (n1 + 8 =+ SOME (VW (a.sv cv + 1w))) ((n1 + 7 =+ SOME (VW (a.sv cv))) a.sids) |>)
                    with sv := (cv =+ a.sv cv + 1w) a.sv` >>
  `mloc (sstep sm (senv_of ienv nh)) a1 a4`
    by (irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
        qexists_tac `sdef (n1 + 7) (VW (a.sv cv)) (a1 with sat := TL blk)` >> conj_tac
        >- simp[Abbr `a1`, Abbr `blk`, sstep_def, sinstr_step_def] >>
        irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
        qexists_tac `sdef (n1 + 8) (VW (a.sv cv + 1w)) (sdef (n1 + 7) (VW (a.sv cv)) (a1 with sat := TL blk) with sat := TL (TL blk))` >>
        conj_tac
        >- simp[Abbr `a1`, Abbr `blk`, sstep_def, sinstr_step_def, sdef_def, sword_def, sarg_def, sbinv_def,
                combinTheory.APPLY_UPDATE_THM] >>
        irule mloc_one >>
        simp[Abbr `a1`, Abbr `blk`, Abbr `a4`, sstep_def, sinstr_step_def, sdef_def, sword_def, sarg_def,
             combinTheory.APPLY_UPDATE_THM, sthread_component_equality]) >>
  qabbrev_tac `a6 = a4 with <| sat := [SLoadVar (n1 + 6) cv; SCmp (n1 + 5) SULt (SId (n1 + 6)) a0] ;
                              snext := (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4)) |>` >>
  `mloc (sstep sm (senv_of ienv nh)) a4 a6`
    by (irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
        qexists_tac `a4 with <| sat := [] ; snext := (SLoopMerge (n1 + 4) (n1 + 3), SBranch (n1 + 1)) |>` >> conj_tac
        >- (simp[Abbr `a4`, Abbr `a1`, sstep_def] >>
            qpat_assum `spos sm n1 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
            simp[sthread_component_equality]) >>
        irule mloc_one >> simp[Abbr `a6`, Abbr `a4`, Abbr `a1`, sstep_def] >>
        qpat_assum `spos sm (n1 + 1) = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[sthread_component_equality]) >>
  `!i. i < lo ==> a6.sids i = a.sids i` by simp[Abbr `a6`, Abbr `a4`, Abbr `a1`, combinTheory.APPLY_UPDATE_THM] >>
  `a6.sv = (cv =+ c.vars cv + 1w) c.vars /\ a6.stid = a.stid /\ ~a6.sub /\
   a6.sat = [SLoadVar (n1 + 6) cv; SCmp (n1 + 5) SULt (SId (n1 + 6)) a0] /\
   a6.snext = (SNoMerge, SBranchCond (n1 + 5) (n1 + 2) (n1 + 4))`
    by simp[Abbr `a6`, Abbr `a4`, Abbr `a1`] >>
  irule bobl_run2 >> qexistsl_tac [`a`, `a1`, `a6`, `setvar cv (c.vars cv + 1w) (c with lcont := LIter cv w s :: fs)`] >>
  rpt conj_tac
  >- (simp[bbody_def, setvar_def] >> qexistsl_tac [`(a6.sat, a6.snext)`, `lo`] >> simp[sgo_def, RTC_REFL, kont_def] >>
      qexistsl_tac [`a0`, `n1`, `n2`, `q`, `lo'`] >> simp[sfor_def] >> rpt conj_tac >>
      TRY (qpat_x_assum `sword _ a a0 = _` mp_tac >> Cases_on `a0` >> simp[sword_def, sarg_def] >> rw[] >> fs[] >> NO_TAC) >>
      qexists_tac `q2` >> fs[sgo_def] >> irule kont_ids >> qexists_tac `a` >> simp[])
  >- first_assum ACCEPT_TAC
  >- simp[RTC_REFL]
  >- (irule RTC_TRANS >> qexists_tac `a4` >> simp[])
  >> irule mloc_one >> simp[lstep_def, setvar_def]
QED

(* About to load: the same read. *)
Theorem obl_pload:
  ~a.sub /\ ~c.ub /\ a.sv = c.vars /\ a.stid = c.ltid /\ a.stid = t /\ c.lcont = LRun (LLoad r sp e) :: fs /\
  a.sat = SLoad (d + 1) d :: SStoreVar r (SId (d + 1)) :: R /\ lo <= d /\ sgo sm (R, a.snext) p /\
  kont sm nh (senv_of ienv nh) p fs lo a /\ a.sids d = SOME (VP q) /\ (!i. q <> PInfo i) /\
  OPTION_BIND (leval ienv c e) (\i. lres ienv c sp (w2n i)) = SOME (sloc (senv_of ienv nh) a q) ==>
  bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a c
Proof
  strip_tac >>
  `sstep sm (senv_of ienv nh) a =
     ARead (sloc (senv_of ienv nh) a q) (\x. sdef (d + 1) (VW x) (a with sat := SStoreVar r (SId (d + 1)) :: R))`
    by (Cases_on `q` >> fs[sstep_def, sinstr_step_def] >> metis_tac[]) >>
  `lstep ienv c = ARead (sloc (senv_of ienv nh) a q) (\v. setvar r v (c with lcont := fs))`
    by (simp[lstep_def] >> qpat_x_assum `OPTION_BIND _ _ = _` mp_tac >> simp[]) >>
  simp[bobl_def] >> qexistsl_tac [`c`, `\v. setvar r v (c with lcont := fs)`] >> simp[RTC_REFL] >>
  rw[qof_def] >>
  qexistsl_tac [`((sdef (d + 1) (VW v) (a with sat := SStoreVar r (SId (d + 1)) :: R)) with sat := R)
                   with sv := (r =+ v) a.sv`, `setvar r v (c with lcont := fs)`] >>
  rpt conj_tac
  >- (irule mloc_one >> simp[sstep_def, sinstr_step_def, sdef_def, sword_def, sarg_def, combinTheory.APPLY_UPDATE_THM] >>
      simp[sthread_component_equality])
  >- simp[RTC_REFL]
  >> simp[bbody_def, setvar_def, sdef_def] >> disj1_tac >> qexistsl_tac [`p`, `lo`] >> simp[] >>
  irule kont_ids >> qexists_tac `a` >> simp[combinTheory.APPLY_UPDATE_THM]
QED

(* About to store: the same update. *)
Theorem obl_pstore:
  ~a.sub /\ ~c.ub /\ a.sv = c.vars /\ a.stid = c.ltid /\ a.stid = t /\ c.lcont = LRun (LStore sp e1 e2) :: fs /\
  a.sat = SStore d x :: R /\ sgo sm (R, a.snext) p /\ kont sm nh (senv_of ienv nh) p fs lo a /\
  a.sids d = SOME (VP q) /\ (!i. q <> PInfo i) /\ sword (senv_of ienv nh) a x = SOME v /\
  OPTION_BIND (leval ienv c e1) (\i. lres ienv c sp (w2n i)) = SOME (sloc (senv_of ienv nh) a q) /\
  leval ienv c e2 = SOME v ==>
  bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a c
Proof
  strip_tac >>
  `sstep sm (senv_of ienv nh) a = AUpdate (sloc (senv_of ienv nh) a q) (K v) (a with sat := R)`
    by (Cases_on `q` >> fs[sstep_def, sinstr_step_def] >> metis_tac[]) >>
  `lstep ienv c = AUpdate (sloc (senv_of ienv nh) a q) (K v) (c with lcont := fs)`
    by (simp[lstep_def] >> qpat_x_assum `OPTION_BIND _ _ = _` mp_tac >> simp[]) >>
  simp[bobl_def, qof_def] >> qexistsl_tac [`c`, `c with lcont := fs`] >> simp[RTC_REFL] >>
  qexistsl_tac [`a with sat := R`, `c with lcont := fs`] >> simp[RTC_REFL, bbody_def] >>
  disj1_tac >> qexistsl_tac [`p`, `lo`] >> simp[] >> irule kont_ids >> qexists_tac `a` >> simp[]
QED

(* About to do an atomic: the same update. *)
Theorem obl_patomic:
  ~a.sub /\ ~c.ub /\ a.sv = c.vars /\ a.stid = c.ltid /\ a.stid = t /\ c.lcont = LRun (LAtomic op sp e1 e2) :: fs /\
  a.sat = SAtomic op r d x :: R /\ sgo sm (R, a.snext) p /\ kont sm nh (senv_of ienv nh) p fs lo a /\
  a.sids d = SOME (VP q) /\ (!i. q <> PInfo i) /\ sword (senv_of ienv nh) a x = SOME v /\
  OPTION_BIND (leval ienv c e1) (\i. lres ienv c sp (w2n i)) = SOME (sloc (senv_of ienv nh) a q) /\
  leval ienv c e2 = SOME v ==>
  bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a c
Proof
  strip_tac >>
  `sstep sm (senv_of ienv nh) a = AUpdate (sloc (senv_of ienv nh) a q) (aop op v) (a with sat := R)`
    by (Cases_on `q` >> fs[sstep_def, sinstr_step_def] >> metis_tac[]) >>
  `lstep ienv c = AUpdate (sloc (senv_of ienv nh) a q) (aop op v) (c with lcont := fs)`
    by (simp[lstep_def] >> qpat_x_assum `OPTION_BIND _ _ = _` mp_tac >> simp[]) >>
  simp[bobl_def, qof_def] >> qexistsl_tac [`c`, `c with lcont := fs`] >> simp[RTC_REFL] >>
  qexistsl_tac [`a with sat := R`, `c with lcont := fs`] >> simp[RTC_REFL, bbody_def] >>
  disj1_tac >> qexistsl_tac [`p`, `lo`] >> simp[] >> irule kont_ids >> qexists_tac `a` >> simp[]
QED

(* Past the prologue, every related pair meets siso_intro's obligations. *)
Theorem body_obl:
  !m c a. fmeas2 c.lcont = m /\ bbody sm nh (senv_of ienv nh) ienv t a c /\ sm.sbufs = nh /\ sm.ssh = ienv.lwsize ==>
          bobl (sstep sm (senv_of ienv nh)) (lstep ienv) (bbody sm nh (senv_of ienv nh) ienv) t a c
Proof
  completeInduct_on `m` >> rpt gen_tac >> strip_tac >>
  qpat_assum `bbody _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [bbody_def])
  >- (rw[bobl_def, sstep_def] >> qexists_tac `c` >> simp[RTC_REFL, lstep_def])
  >- (qpat_x_assum `sgo _ _ _` (strip_assume_tac o REWRITE_RULE [sgo_def, Once RTC_CASES1])
      >- (qpat_x_assum `_ = p` (SUBST_ALL_TAC o SYM) >> Cases_on `c.lcont` >> fs[kont_def]
          >- (`sstep sm (senv_of ienv nh) a = ADone` by simp[sstep_def] >>
              simp[bobl_def] >> qexists_tac `c` >> simp[RTC_REFL, lstep_def]) >>
          Cases_on `h` >> fs[kont_def]
          >- (irule obl_lrun >> simp[] >> qexistsl_tac [`lo`, `lo'`, `n`, `n'`, `q`, `q'`] >> simp[])
          >- (irule obl_liter >> simp[] >> qexistsl_tac [`a'`, `lo`, `lo'`, `n1`, `n2`, `q`, `q2`] >> simp[])
          >> irule obl_lnext >> simp[] >> qexistsl_tac [`a'`, `lo`, `lo'`, `n2`, `q`, `q2`] >> simp[]) >>
      PairCases_on `u` >> fs[shop_def] >>
      `sstep sm (senv_of ienv nh) a = ALocal (a with <| sat := u0 ; snext := (u1, u2) |>)`
        by (simp[sstep_def] >> drule senter_spos >> simp[]) >>
      simp[bobl_def] >> qexistsl_tac [`a with <| sat := u0 ; snext := (u1, u2) |>`, `c`] >> simp[RTC_REFL, bbody_def] >>
      disj1_tac >> qexistsl_tac [`p`, `lo`] >> simp[sgo_def] >> irule kont_ids >> qexists_tac `a` >> simp[])
  >- (irule obl_pload >> simp[] >> qexistsl_tac [`lo`, `p`] >> fs[])
  >- (irule obl_pstore >> simp[] >> qexistsl_tac [`lo`, `p`] >> fs[])
  >> irule obl_patomic >> simp[] >> qexistsl_tac [`lo`, `p`] >> fs[]
QED

(* ---- The module spv_k builds: its blocks' labels are distinct ---- *)

Theorem distinct_ranges[local]:
  ALL_DISTINCT l1 /\ ALL_DISTINCT l2 /\ (!x. MEM x l1 ==> P x) /\ (!x. MEM x l2 ==> Q x) /\ (!x. P x ==> ~Q x) ==>
  ALL_DISTINCT (l1 ++ l2)
Proof
  rw[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem spv_s_labels:
  !s n l is bs l' is' n'. spv_s nh n (l, is) s = (bs, (l', is'), n') /\ l < n ==>
    n <= n' /\ ALL_DISTINCT (MAP (\b. b.slabel) bs ++ [l']) /\
    EVERY (\b. b.slabel = l \/ n <= b.slabel /\ b.slabel < n') bs /\ (l' = l \/ n <= l' /\ l' < n') /\
    (bs <> [] ==> (HD bs).slabel = l) /\ (bs = [] ==> l' = l)
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `spv_s _ _ _ _ = _` mp_tac >> simp[spv_s_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  imp_res_tac spv_e_ids >> simp[]
  >- (
      PairCases_on `o1` >> rename1 `spv_s nh n1 (l1, is1) s' = _` >>
      qpat_x_assum `!n l is bs l' is' n'. spv_s _ _ _ s = _ /\ _ ==> _` (qspecl_then [`n`, `l`, `is`, `bs1`, `l1`, `is1`, `n1`] mp_tac) >>
      simp[] >> disch_tac >>
      `l1 < n1` by (fs[] >> Cases_on `bs1 = []` >> fs[]) >>
      qpat_x_assum `!n l is bs l' is' n'. spv_s _ _ _ s' = _ /\ _ ==> _` (qspecl_then [`n1`, `l1`, `is1`, `bs2`, `l'`, `is'`, `n'`] mp_tac) >>
      simp[] >> disch_tac >>
      `!x. MEM x (MAP (\b. b.slabel) bs1) ==> x <> l1 /\ (x = l \/ n <= x /\ x < n1)`
        by (fs[EVERY_MEM, MEM_MAP, ALL_DISTINCT_APPEND] >> rw[] >> fs[] >> metis_tac[]) >>
      `!x. MEM x (MAP (\b. b.slabel) bs2 ++ [l']) ==> x = l1 \/ n1 <= x /\ x < n'`
        by (fs[EVERY_MEM, MEM_MAP] >> rw[] >> fs[]) >>
      `ALL_DISTINCT (MAP (\b. b.slabel) bs1 ++ (MAP (\b. b.slabel) bs2 ++ [l']))`
        by (irule (INST [``l1:num list`` |-> ``MAP (\b. b.slabel) bs1``,
                         ``l2:num list`` |-> ``MAP (\b. b.slabel) bs2 ++ [l']``] (INST_TYPE [alpha |-> ``:num``] distinct_ranges)) >>
            simp[] >> rpt conj_tac
            >- (qexistsl_tac [`\x. x <> l1 /\ (x = l \/ n <= x /\ x < n1)`, `\x. x = l1 \/ n1 <= x /\ x < n'`] >>
                rw[] >> fs[] >> res_tac >> fs[])
            >- fs[ALL_DISTINCT_APPEND]
            >> fs[]) >>
      rpt conj_tac >> TRY (fs[] >> NO_TAC) >>
      TRY (fs[EVERY_MEM, MEM_MAP] >> rw[] >> res_tac >> fs[] >> NO_TAC) >>
      Cases_on `bs1` >> fs[])
  >- (
      qpat_x_assum `!n l is bs l' is' n'. spv_s _ _ _ s = _ /\ _ ==> _` (qspecl_then [`n1 + 4`, `n1`, `[]`, `bt`, `lt'`, `it`, `n2`] mp_tac) >>
      simp[] >> disch_tac >>
      qpat_x_assum `!n l is bs l' is' n'. spv_s _ _ _ s' = _ /\ _ ==> _` (qspecl_then [`n2`, `n1 + 1`, `[]`, `bf`, `lf'`, `if'`, `n'`] mp_tac) >>
      simp[] >> disch_tac >>
      `!x. MEM x (MAP (\b. b.slabel) bt ++ [lt']) ==> x = n1 \/ n1 + 4 <= x /\ x < n2`
        by (fs[EVERY_MEM, MEM_MAP] >> rw[] >> fs[]) >>
      `!x. MEM x (MAP (\b. b.slabel) bf ++ [lf']) ==> x = n1 + 1 \/ n2 <= x /\ x < n'`
        by (fs[EVERY_MEM, MEM_MAP] >> rw[] >> fs[]) >>
      `ALL_DISTINCT ((MAP (\b. b.slabel) bt ++ [lt']) ++ ((MAP (\b. b.slabel) bf ++ [lf']) ++ [n1 + 2]))`
        by (irule (INST [``l1:num list`` |-> ``MAP (\b. b.slabel) bt ++ [lt']``,
                         ``l2:num list`` |-> ``MAP (\b. b.slabel) bf ++ [lf'] ++ [(n1:num) + 2]``] (INST_TYPE [alpha |-> ``:num``] distinct_ranges)) >>
            simp[] >> rpt conj_tac
            >- (qexistsl_tac [`\x. x = n1 \/ n1 + 4 <= x /\ x < n2`, `\x. x = n1 + 1 \/ x = n1 + 2 \/ n2 <= x /\ x < n'`] >>
                rw[] >> fs[] >> res_tac >> fs[])
            >> fs[ALL_DISTINCT_APPEND] >> rw[] >> CCONTR_TAC >> fs[] >> res_tac >> fs[]) >>
      rpt conj_tac >> TRY (fs[] >> NO_TAC) >>
      fs[EVERY_MEM, MEM_MAP] >> rw[] >> CCONTR_TAC >> fs[] >> res_tac >> fs[])
  >> (
      qpat_x_assum `!n l is bs l' is' n'. spv_s _ _ _ s = _ /\ _ ==> _` (qspecl_then [`n1 + 9`, `n1 + 2`, `[]`, `bb`, `lb'`, `ib`, `n''`] mp_tac) >>
      simp[] >> disch_tac >>
      `!x. MEM x (MAP (\b. b.slabel) bb ++ [lb']) ==> x = n1 + 2 \/ n1 + 9 <= x /\ x < n''`
        by (fs[EVERY_MEM, MEM_MAP] >> rw[] >> fs[]) >>
      `ALL_DISTINCT ((MAP (\b. b.slabel) bb ++ [lb']) ++ ([n1 + 3] ++ [n1 + 4]))`
        by (irule (INST [``l1:num list`` |-> ``MAP (\b. b.slabel) bb ++ [lb']``,
                         ``l2:num list`` |-> ``[(n1:num) + 3] ++ [n1 + 4]``] (INST_TYPE [alpha |-> ``:num``] distinct_ranges)) >>
            simp[] >> rpt conj_tac
            >- (qexistsl_tac [`\x. x = n1 + 2 \/ n1 + 9 <= x /\ x < n''`, `\x. x = n1 + 3 \/ x = n1 + 4`] >>
                rw[] >> fs[] >> res_tac >> fs[])
            >> fs[]) >>
      rpt conj_tac >> TRY (fs[] >> NO_TAC) >>
      fs[EVERY_MEM, MEM_MAP] >> rw[] >> CCONTR_TAC >> fs[] >> res_tac >> fs[] >>
      TRY (qpat_x_assum `~ALL_DISTINCT _` mp_tac >> qpat_x_assum `ALL_DISTINCT (_ ++ [lb'] ++ _ ++ _)` mp_tac >>
           rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> rpt strip_tac >> fs[]))
QED

Theorem find_label:
  !xs b. ALL_DISTINCT (MAP (\b. b.slabel) xs) /\ MEM b xs ==> FIND (\y. y.slabel = b.slabel) xs = SOME b
Proof
  Induct >> rw[FIND_thm] >> fs[MEM_MAP] >> metis_tac[]
QED

Theorem sopen_spos2:
  (!b. MEM b bs ==> sblock_of sm b.slabel = SOME b) /\
  (bs = [] ==> IS_PREFIX is' is /\ sblock_of sm l = SOME <| slabel := l ; sbody := is' ++ R ; smerge := FST X ; sterm := SND X |>) /\
  (bs <> [] ==> (HD bs).slabel = l /\ IS_PREFIX (HD bs).sbody is) ==>
  spos sm l = SOME (is ++ FST (sopen bs l is is' R X), SND (sopen bs l is is' R X))
Proof
  Cases_on `bs` >> rw[spos_def, sopen_def] >> fs[IS_PREFIX_APPEND] >> simp[DROP_APPEND]
QED

(* What spv_k's module has: every block found by its label, the prologue's blocks first, and block 6 the barrier, then the
   body's code. *)
Theorem spv_k_facts:
  spv_k lk nh = SOME sm ==>
  sm.sbufs = nh /\ sm.ssh = lk.lshared /\ sok nh lk.lbody /\
  (!b. MEM b sm.sblocks ==> sblock_of sm b.slabel = SOME b) /\
  sm.sblocks <> [] /\
  HD sm.sblocks = <| slabel := 0 ; sbody := [SBuiltin 1 SLid; SStoreVar (svmax lk.lbody + 1) (SId 1)] ;
                     smerge := SNoMerge ; sterm := SBranch 2 |> /\
  spv_pro (svmax lk.lbody + 1) lk.lshared = TAKE 5 sm.sblocks /\
  ?C Y n'. spos sm 6 = SOME (SBarrier :: SStoreVar (svmax lk.lbody + 1) (SConst 0w) :: C, Y) /\
           scode sm nh lk.lbody 12 n' (C, Y) ([], (SNoMerge, SReturn))
Proof
  simp[spv_k_def] >> rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  qabbrev_tac `pv = svmax lk.lbody + 1` >>
  qabbrev_tac `fin = <|slabel := lo; sbody := io; smerge := SNoMerge; sterm := SReturn|>` >>
  qspecl_then [`lk.lbody`, `12`, `6`, `[SBarrier; SStoreVar pv (SConst 0w)]`, `bs`, `lo`, `io`, `n`] mp_tac
    spv_s_labels >> simp[] >> disch_tac >>
  `ALL_DISTINCT (MAP (\b. b.slabel) (spv_pro pv lk.lshared ++ bs ++ [fin]))`
    by (simp[Abbr `fin`, spv_pro_def] >> fs[ALL_DISTINCT_APPEND, EVERY_MEM, MEM_MAP] >> rw[] >>
        CCONTR_TAC >> fs[] >> res_tac >> fs[]) >>
  `!b. MEM b (spv_pro pv lk.lshared ++ bs ++ [fin]) ==>
       FIND (\y. y.slabel = b.slabel) (spv_pro pv lk.lshared ++ bs ++ [fin]) = SOME b`
    by (rw[] >> irule find_label >> fs[]) >>
  simp[sblock_of_def] >> rpt conj_tac >> TRY (simp[spv_pro_def, Abbr `pv`] >> NO_TAC) >>
  TRY (rw[] >> first_x_assum irule >> fs[] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `spos sm2 6` >>
  `!b. MEM b (spv_pro pv lk.lshared ++ bs ++ [fin]) ==> sblock_of sm2 b.slabel = SOME b`
    by (rw[Abbr `sm2`, sblock_of_def] >> first_x_assum irule >> simp[]) >>
  `sblock_of sm2 lo = SOME fin`
    by (first_x_assum (qspec_then `fin` mp_tac) >> simp[Abbr `fin`]) >>
  qspecl_then [`lk.lbody`, `12`, `6`, `[SBarrier; SStoreVar pv (SConst 0w)]`, `bs`, `lo`, `io`, `n`, `[]`,
               `(SNoMerge, SReturn)`] mp_tac (Q.INST [`sm` |-> `sm2`] spv_s_code) >>
  impl_tac >- (rw[] >> fs[Abbr `fin`]) >> strip_tac >>
  qexistsl_tac [`FST (sopen bs 6 [SBarrier; SStoreVar pv (SConst 0w)] io [] (SNoMerge, SReturn))`,
                `SND (sopen bs 6 [SBarrier; SStoreVar pv (SConst 0w)] io [] (SNoMerge, SReturn))`, `n`] >>
  simp[] >>
  mp_tac (Q.INST [`sm` |-> `sm2`, `l` |-> `6`, `is` |-> `[SBarrier; SStoreVar pv (SConst 0w)]`, `is'` |-> `io`,
                  `R` |-> `[]`, `X` |-> `(SNoMerge, SReturn)`] sopen_spos2) >>
  impl_tac >- (rw[] >> fs[Abbr `fin`]) >> simp[]
QED

Theorem spv_k_pro:
  spv_k lk nh = SOME sm ==>
  spos sm 0 = SOME ([SBuiltin 1 SLid; SStoreVar (svmax lk.lbody + 1) (SId 1)], (SNoMerge, SBranch 2)) /\
  spos sm 2 = SOME ([], (SLoopMerge 6 5, SBranch 3)) /\
  spos sm 3 = SOME ([SLoadVar 7 (svmax lk.lbody + 1); SCmp 8 SULt (SId 7) (SConst (n2w lk.lshared))],
                    (SNoMerge, SBranchCond 8 4 6)) /\
  spos sm 4 = SOME ([SChainSh 9 (SId 7); SStore 9 (SConst 0w)], (SNoMerge, SBranch 5)) /\
  spos sm 5 = SOME ([SLoadVar 10 (svmax lk.lbody + 1); SBin 11 SIAdd (SId 10) SGsz;
                     SStoreVar (svmax lk.lbody + 1) (SId 11)], (SNoMerge, SBranch 2))
Proof
  strip_tac >> drule spv_k_facts >> strip_tac >>
  `!b. MEM b (spv_pro (svmax lk.lbody + 1) lk.lshared) ==> spos sm b.slabel = SOME (b.sbody, (b.smerge, b.sterm))`
    by (rw[spos_def] >>
        `MEM b sm.sblocks` by metis_tac[TAKE_DROP, MEM_APPEND] >>
        `sblock_of sm b.slabel = SOME b` by (first_x_assum irule >> simp[]) >> simp[]) >>
  pop_assum mp_tac >> qpat_x_assum `spv_pro _ _ = _` (fn th => rewrite_tac[GSYM th]) >>
  simp[spv_pro_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* The prologue: the zeroing loop runs against pnext's stores, the barrier against its barrier into the kernel's start. *)
Theorem obl_pro:
  spv_k lk nh = SOME sm /\ ienv.lwsize = lk.lshared /\ ienv.lgs = gs /\ lk.lshared + gs <= 4294967296 /\ 0 < gs /\
  bspv sm nh (senv_of ienv nh) ienv lk (svmax lk.lbody + 1) t a (PZero u z c) ==>
  bobl (sstep sm (senv_of ienv nh)) (pnext (lstep ienv) lk.lshared gs)
       (bspv sm nh (senv_of ienv nh) ienv lk (svmax lk.lbody + 1)) t a (PZero u z c)
Proof
  strip_tac >> drule spv_k_facts >> drule spv_k_pro >> rpt strip_tac >>
  qpat_x_assum `bspv _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [bspv_def]) >>
  qabbrev_tac `pv = svmax lk.lbody + 1` >> qabbrev_tac `ws = lk.lshared` >> gvs[]
  >- (
      `(senv_of ienv sm.sbufs).sgs = ienv.lgs` by simp[senv_of_def] >>
      `z < 4294967296 /\ ienv.lwsize < 4294967296` by fs[] >>
      `(n2w z <+ (n2w ienv.lwsize : word32) <=> z < ienv.lwsize)` by (simp[wordsTheory.word_lo_n2w] >> rewrite_tac[wordsTheory.dimword_32] >> fs[arithmeticTheory.LESS_MOD]) >>
      qabbrev_tac `a1 = sdef 7 (VW (n2w z)) (a with sat := [SCmp 8 SULt (SId 7) (SConst (n2w ienv.lwsize))])` >>
      `sstep sm (senv_of ienv sm.sbufs) a = ALocal a1`
        by simp[Abbr `a1`, sstep_def, sinstr_step_def, combinTheory.APPLY_UPDATE_THM] >>
      qabbrev_tac `a2 = sdef 8 (VB (z < ienv.lwsize)) (a1 with sat := [])` >>
      `sstep sm (senv_of ienv sm.sbufs) a1 = ALocal a2`
        by simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, sword_def, sarg_def, sdef_def, scmpv_def,
                combinTheory.APPLY_UPDATE_THM] >>
      Cases_on `z < ienv.lwsize`
      >- (qabbrev_tac `a3 = a2 with <| sat := [SChainSh 9 (SId 7); SStore 9 (SConst 0w)] ; snext := (SNoMerge, SBranch 5) |>` >>
          `sstep sm (senv_of ienv sm.sbufs) a2 = ALocal a3`
             by (simp[Abbr `a2`, Abbr `a1`, sstep_def, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
                 qpat_assum `spos sm 4 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
                 simp[Abbr `a3`] >> simp[sthread_component_equality, sdef_def]) >>
          qabbrev_tac `a4 = sdef 9 (VP (PSh z)) (a3 with sat := [SStore 9 (SConst 0w)])` >>
          `sstep sm (senv_of ienv sm.sbufs) a3 = ALocal a4`
            by (simp[Abbr `a4`, Abbr `a3`, Abbr `a2`, Abbr `a1`, sstep_def, sinstr_step_def, sword_def, sarg_def, sdef_def,
                     combinTheory.APPLY_UPDATE_THM] >>
                rewrite_tac[wordsTheory.dimword_32] >> fs[arithmeticTheory.LESS_MOD]) >>
          irule bobl_run2 >> qexistsl_tac [`a`, `a1`, `a4`, `PZero a.stid z (linit lk a.stid)`] >> simp[RTC_REFL] >> conj_tac
          >- simp[bspv_def, Abbr `a4`, Abbr `a3`, Abbr `a2`, Abbr `a1`, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
          irule RTC_TRANS >> qexists_tac `a2` >> conj_tac >- (irule mloc_one >> simp[]) >>
          irule RTC_TRANS >> qexists_tac `a3` >> conj_tac >> irule mloc_one >> simp[])
      >> qabbrev_tac `a3 = a2 with <| sat := SBarrier :: SStoreVar pv (SConst 0w) :: C ; snext := Y |>` >>
      `sstep sm (senv_of ienv sm.sbufs) a2 = ALocal a3`
        by (simp[Abbr `a2`, Abbr `a1`, sstep_def, sdef_def, combinTheory.APPLY_UPDATE_THM] >>
            PairCases_on `Y` >> qpat_assum `spos sm 6 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
            simp[Abbr `a3`] >> simp[sthread_component_equality, sdef_def]) >>
      irule bobl_run2 >> qexistsl_tac [`a`, `a1`, `a3`, `PZero a.stid z (linit lk a.stid)`] >>
      simp[RTC_REFL] >> conj_tac
      >- (simp[bspv_def, Abbr `a3`, Abbr `a2`, Abbr `a1`, sdef_def] >> fs[])
      >> irule RTC_TRANS >> qexists_tac `a2` >> conj_tac >> irule mloc_one >> simp[]
     )
  >- (
  qabbrev_tac `a1 = a with sat := []` >>
  `sstep sm (senv_of ienv sm.sbufs) a = AUpdate (S (a.stid DIV ienv.lgs) z) (K 0w) a1`
    by simp[Abbr `a1`, sstep_def, sinstr_step_def, sword_def, sarg_def, sloc_def, senv_of_def] >>
  `?b. mloc (sstep sm (senv_of ienv sm.sbufs)) a1 b /\ ~b.sub /\ b.stid = a.stid /\ b.sv = (pv =+ n2w (z + ienv.lgs)) (K 0w) /\
       SOME (b.sat, b.snext) = spos sm 3`
    by (
  qabbrev_tac `b1 = a1 with <| sat := [SLoadVar 10 pv; SBin 11 SIAdd (SId 10) SGsz; SStoreVar pv (SId 11)] ; snext := (SNoMerge,SBranch 2) |>` >>
  `sstep sm (senv_of ienv sm.sbufs) a1 = ALocal b1`
    by (simp[Abbr `a1`, sstep_def] >> qpat_assum `spos sm 5 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[Abbr `b1`]) >>
  qabbrev_tac `b2 = sdef 10 (VW (n2w z)) (b1 with sat := [SBin 11 SIAdd (SId 10) SGsz; SStoreVar pv (SId 11)])` >>
  `sstep sm (senv_of ienv sm.sbufs) b1 = ALocal b2`
    by simp[Abbr `b1`, Abbr `b2`, Abbr `a1`, sstep_def, sinstr_step_def, combinTheory.APPLY_UPDATE_THM] >>
  qabbrev_tac `b3 = sdef 11 (VW (n2w (z + ienv.lgs))) (b2 with sat := [SStoreVar pv (SId 11)])` >>
  `sstep sm (senv_of ienv sm.sbufs) b2 = ALocal b3`
    by simp[Abbr `b3`, Abbr `b2`, Abbr `b1`, Abbr `a1`, sstep_def, sinstr_step_def, sword_def, sarg_def, sdef_def,
            senv_of_def, sbinv_def, wordsTheory.word_add_n2w, combinTheory.APPLY_UPDATE_THM] >>
  qabbrev_tac `b4 = b3 with <| sat := [] ; sv := (pv =+ n2w (z + ienv.lgs)) (K 0w) |>` >>
  `sstep sm (senv_of ienv sm.sbufs) b3 = ALocal b4`
    by simp[Abbr `b4`, Abbr `b3`, Abbr `b2`, Abbr `b1`, Abbr `a1`, sstep_def, sinstr_step_def, sword_def, sarg_def, sdef_def,
            combinTheory.APPLY_UPDATE_THM, combinTheory.UPDATE_EQ] >>
  qabbrev_tac `b5 = b4 with <| sat := [] ; snext := (SLoopMerge 6 5, SBranch 3) |>` >>
  `sstep sm (senv_of ienv sm.sbufs) b4 = ALocal b5`
    by (simp[Abbr `b4`, Abbr `b3`, Abbr `b2`, Abbr `b1`, Abbr `a1`, sstep_def, sdef_def] >>
        qpat_assum `spos sm 2 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[Abbr `b5`] >> simp[sthread_component_equality, sdef_def]) >>
  qabbrev_tac `b6 = b5 with <| sat := [SLoadVar 7 pv; SCmp 8 SULt (SId 7) (SConst (n2w ienv.lwsize))] ; snext := (SNoMerge, SBranchCond 8 4 6) |>` >>
  `sstep sm (senv_of ienv sm.sbufs) b5 = ALocal b6`
    by (simp[Abbr `b5`, Abbr `b4`, Abbr `b3`, Abbr `b2`, Abbr `b1`, Abbr `a1`, sstep_def, sdef_def] >>
        qpat_assum `spos sm 3 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[Abbr `b6`] >> simp[sthread_component_equality, sdef_def])
 >>
  qexists_tac `b6` >> conj_tac
  >- (irule RTC_TRANS >> qexists_tac `b1` >> conj_tac >- (irule mloc_one >> simp[]) >>
      irule RTC_TRANS >> qexists_tac `b2` >> conj_tac >- (irule mloc_one >> simp[]) >>
      irule RTC_TRANS >> qexists_tac `b3` >> conj_tac >- (irule mloc_one >> simp[]) >>
      irule RTC_TRANS >> qexists_tac `b4` >> conj_tac >- (irule mloc_one >> simp[]) >>
      irule RTC_TRANS >> qexists_tac `b5` >> conj_tac >> irule mloc_one >> simp[]) >>
  simp[Abbr `b6`, Abbr `b5`, Abbr `b4`, Abbr `b3`, Abbr `b2`, Abbr `b1`, Abbr `a1`, sdef_def]
       ) >>
  pop_assum strip_assume_tac >>
  simp[bobl_def] >> qexistsl_tac [`PZero a.stid z (linit lk a.stid)`, `PZero a.stid (z + ienv.lgs) (linit lk a.stid)`] >>
  simp[RTC_REFL, pnext_def, qof_def] >> qexistsl_tac [`b`, `PZero a.stid (z + ienv.lgs) (linit lk a.stid)`] >>
  simp[RTC_REFL, bspv_def] >> fs[senv_of_def]
     )
  >> (
  qabbrev_tac `a1 = a with sat := SStoreVar pv (SConst 0w) :: C` >>
  `sstep sm (senv_of ienv sm.sbufs) a = ABar a1` by simp[Abbr `a1`, sstep_def, sinstr_step_def] >>
  qabbrev_tac `a2 = a with <| sat := C ; sv := K 0w |>` >>
  `sstep sm (senv_of ienv sm.sbufs) a1 = ALocal a2`
    by (simp[Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, sword_def, sarg_def] >>
        `(K 0w)(|pv |-> 0w|) = (K 0w : num -> word32)` by simp[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM, COND_RAND, COND_RATOR] >>
        simp[]) >>
  simp[bobl_def] >> qexistsl_tac [`PZero a.stid z (linit lk a.stid)`, `PBody (linit lk a.stid)`] >>
  simp[RTC_REFL, pnext_def, qof_def] >> qexistsl_tac [`a2`, `PBody (linit lk a.stid)`] >> simp[RTC_REFL] >>
  simp[bspv_def, bbody_def, linit_def, Abbr `a2`] >> disj1_tac >> qexistsl_tac [`(C, a.snext)`, `12`] >>
  simp[RTC_REFL, sgo_def, kont_def] >> qexistsl_tac [`([],SNoMerge,SReturn)`, `12`, `n'`, `0`] >> simp[RTC_REFL]
     )
QED


(* ---- The per-thread simulation and its start ---- *)

Theorem qof_pbody:
  qof (lstep ienv) ss (bbody sm nh env ienv) t x y ==>
  qof (pnext (lstep ienv) ws gs) ss (bspv sm nh env ienv lk pv) t x (PBody y)
Proof
  rw[qof_def] >> qexistsl_tac [`a1`, `PBody c1`] >> simp[bspv_def] >> irule mloc_pbody >> simp[]
QED

(* Past the prologue, pnext is the IR's step under PBody. *)
Theorem obl_lift:
  bobl ss (lstep ienv) (bbody sm nh env ienv) t a c ==>
  bobl ss (pnext (lstep ienv) ws gs) (bspv sm nh env ienv lk pv) t a (PBody c)
Proof
  rw[bobl_def]
  >- (first_x_assum drule >> strip_tac >> qexistsl_tac [`a2`, `PBody c2`] >> simp[bspv_def, mloc_pbody])
  >- (fs[] >> qexists_tac `PBody c1` >> simp[bspv_def, mloc_pbody, pnext_def, amap_def])
  >- (first_x_assum drule >> strip_tac >> qexistsl_tac [`PBody c1`, `PBody o k'`] >>
      simp[mloc_pbody, pnext_def, amap_def] >> rw[] >> irule qof_pbody >> simp[])
  >- (first_x_assum drule >> strip_tac >> qexistsl_tac [`PBody c1`, `PBody c'`] >>
      simp[mloc_pbody, pnext_def, amap_def] >> irule qof_pbody >> simp[])
  >> first_x_assum drule >> strip_tac >> qexistsl_tac [`PBody c1`, `PBody c'`] >>
  simp[mloc_pbody, pnext_def, amap_def] >> irule qof_pbody >> simp[]
QED

Theorem spirv_siso:
  spv_k lk nh = SOME sm /\ ienv.lwsize = lk.lshared /\ ienv.lgs = gs /\
  lk.lshared + gs <= 4294967296 /\ 0 < gs ==>
  siso (pnext (lstep ienv) lk.lshared gs) (sstep sm (senv_of ienv nh))
       (qof (pnext (lstep ienv) lk.lshared gs) (sstep sm (senv_of ienv nh)) (bspv sm nh (senv_of ienv nh) ienv lk (svmax lk.lbody + 1)))
Proof
  strip_tac >> irule siso_intro >> rpt gen_tac >> strip_tac >>
  `bobl (sstep sm (senv_of ienv nh)) (pnext (lstep ienv) lk.lshared gs) (bspv sm nh (senv_of ienv nh) ienv lk (svmax lk.lbody + 1)) t a c`
    suffices_by simp[bobl_def] >>
  Cases_on `c`
  >- (irule obl_pro >> simp[])
  >> fs[bspv_def] >> irule obl_lift >> drule spv_k_facts >> strip_tac >> irule body_obl >> simp[]
QED

Theorem spirv_init:
  spv_k lk nh = SOME sm /\ ienv.lwsize = lk.lshared /\ ienv.lgs = gs /\
  lk.lshared + gs <= 4294967296 /\ 0 < gs ==>
  qof (pnext (lstep ienv) lk.lshared gs) (sstep sm (senv_of ienv nh)) (bspv sm nh (senv_of ienv nh) ienv lk (svmax lk.lbody + 1))
      t (sinit sm t) (PZero t (t MOD gs) (linit lk t))
Proof
  strip_tac >> drule spv_k_facts >> drule spv_k_pro >> rpt strip_tac >>
  qabbrev_tac `pv = svmax lk.lbody + 1` >>
  qabbrev_tac `a0 = <| sat := [SBuiltin 1 SLid; SStoreVar pv (SId 1)]; snext := (SNoMerge, SBranch 2); sids := K NONE;
                       sv := K 0w; stid := t; sub := F |>` >>
  `sinit sm t = a0` by (Cases_on `sm.sblocks` >> fs[sinit_def, Abbr `a0`]) >>
  qabbrev_tac `a1 = sdef 1 (VW (n2w (t MOD gs))) (a0 with sat := [SStoreVar pv (SId 1)])` >>
  `sstep sm (senv_of ienv nh) a0 = ALocal a1`
    by simp[Abbr `a0`, Abbr `a1`, sstep_def, sinstr_step_def, sbuiltin_def, senv_of_def] >>
  qabbrev_tac `a2 = a1 with <| sat := [] ; sv := (pv =+ n2w (t MOD gs)) (K 0w) |>` >>
  `sstep sm (senv_of ienv nh) a1 = ALocal a2`
    by simp[Abbr `a0`, Abbr `a1`, Abbr `a2`, sstep_def, sinstr_step_def, sword_def, sarg_def, sdef_def,
            combinTheory.APPLY_UPDATE_THM] >>
  qabbrev_tac `a3 = a2 with <| sat := [] ; snext := (SLoopMerge 6 5, SBranch 3) |>` >>
  `sstep sm (senv_of ienv nh) a2 = ALocal a3`
    by (simp[Abbr `a0`, Abbr `a1`, Abbr `a2`, sstep_def, sdef_def] >>
        qpat_assum `spos sm 2 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[Abbr `a3`] >> simp[sthread_component_equality, sdef_def]) >>
  qabbrev_tac `a4 = a3 with <| sat := [SLoadVar 7 pv; SCmp 8 SULt (SId 7) (SConst (n2w lk.lshared))] ;
                               snext := (SNoMerge, SBranchCond 8 4 6) |>` >>
  `sstep sm (senv_of ienv nh) a3 = ALocal a4`
    by (simp[Abbr `a0`, Abbr `a1`, Abbr `a2`, Abbr `a3`, sstep_def, sdef_def] >>
        qpat_assum `spos sm 3 = _` (fn th => rewrite_tac[MATCH_MP senter_spos th]) >>
        simp[Abbr `a4`] >> simp[sthread_component_equality, sdef_def]) >>
  simp[qof_def] >> qexistsl_tac [`a4`, `PZero t (t MOD gs) (linit lk t)`] >> simp[RTC_REFL] >> conj_tac
  >- (irule RTC_TRANS >> qexists_tac `a1` >> conj_tac >- (irule mloc_one >> simp[]) >>
      irule RTC_TRANS >> qexists_tac `a2` >> conj_tac >- (irule mloc_one >> simp[]) >>
      irule RTC_TRANS >> qexists_tac `a3` >> conj_tac >> irule mloc_one >> simp[]) >>
  simp[bspv_def, Abbr `a4`, Abbr `a3`, Abbr `a2`, Abbr `a1`, Abbr `a0`, sdef_def, senv_of_def] >>
  `t MOD gs < gs` by simp[] >> simp[]
QED

(* ---- The SPIR-V backend's correctness ---- *)

Theorem lower_sim:
  fits_ir env ==>
  sim (kstep env) (lstep (lenv_of env)) (\t a b. ?b0. lrel cb env t a b0 /\ norm (kstep env) b0 b)
Proof
  strip_tac >> qspecl_then [`lstep (lenv_of env)`, `kstep env`, `trank env`, `lrel cb env`] mp_tac (GEN_ALL lsim_sim) >>
  impl_tac >- (conj_tac >- simp[kstep_ranked] >> irule lower_lsim >> simp[]) >> simp[]
QED

Theorem write_back_G[local]:
  (!h i. m1 (G h i) = m2 (G h i)) ==> write_back m1 bufs = write_back m2 bufs
Proof
  rw[write_back_def] >> fs[]
QED

(* Whatever the workgroup memory holds at the start, no SPIR-V thread reaches an undefined step, and a finished dispatch writes back
   what FahrGPU's dispatch does. The dispatch's shape must keep the prologue's counter in 32 bits: k.shared + gs <= 2^32. *)
Theorem spirv_correct:
  lower_kh T k (LENGTH handles) = SOME lk /\ env = denv k bufs handles bounds ngroups gs /\ fits_ir env /\
  dispatch_ok k bufs handles bounds ngroups gs /\ n = ngroups * gs /\ k.shared + gs <= 4294967296 /\
  spv_k lk (LENGTH handles) = SOME sm /\ se = senv_of (lenv_of env) (LENGTH handles) /\
  (!h i. md (G h i) = buf_mem bufs (G h i)) /\ (!g i. k.shared <= i ==> md (S g i) = 0w) /\
  ta0 = <| ls := sinit sm ; nb := K 0 ; m := md |> /\
  valid (sstep sm se) n gs ta0 sched ==>
  (!t. t < n ==> ~((exec (sstep sm se) ta0 sched).ls t).sub) /\
  (terminal (sstep sm se) n gs (exec (sstep sm se) ta0 sched) ==>
   write_back (exec (sstep sm se) ta0 sched).m bufs = dispatch k bufs handles bounds ngroups gs)
Proof
  strip_tac >> qpat_x_assum `se = _` SUBST_ALL_TAC >>
  qabbrev_tac `nh = LENGTH handles` >> qabbrev_tac `ienv = lenv_of env` >>
  qabbrev_tac `ss = sstep sm (senv_of ienv nh)` >> qabbrev_tac `pn = pnext (lstep ienv) k.shared gs` >>
  qabbrev_tac `Q = qof pn ss (bspv sm nh (senv_of ienv nh) ienv lk (svmax lk.lbody + 1))` >>
  `env.handles = handles /\ env.wsize = k.shared /\ env.gs = gs` by simp[denv_def] >>
  `0 < gs` by (qpat_x_assum `fits_ir _` mp_tac >> simp[fits_ir_def]) >>
  `ienv.lwsize = k.shared /\ ienv.lgs = gs` by simp[Abbr `ienv`, lenv_of_def] >>
  `lk.lshared = k.shared` by (qpat_x_assum `lower_kh _ _ _ = _` mp_tac >> simp[lower_kh_def, LET_THM] >> strip_tac >> gvs[]) >>
  sg `siso pn ss Q`
  >- (mp_tac spirv_siso >> simp[Abbr `pn`, Abbr `ss`, Abbr `Q`]) >>
  qabbrev_tac `sa0 = <| ls := (\t. PZero t (t MOD gs) (linit lk t)) ; nb := K 0 ; m := md |>` >>
  sg `!t. t < n ==> Q t (ta0.ls t) (sa0.ls t)`
  >- (gen_tac >> strip_tac >> simp[Abbr `sa0`] >> mp_tac spirv_init >> simp[Abbr `Q`, Abbr `pn`, Abbr `ss`]) >>
  sg `?l0. valid pn n gs sa0 l0 /\ sjrel pn ss Q n ta0 (exec pn sa0 l0)`
  >- (irule siso_start >> simp[] >> simp[Abbr `sa0`]) >>
  pop_assum strip_assume_tac >>
  sg `?l1. valid pn n gs (exec pn sa0 l0) l1 /\ sjrel pn ss Q n (exec ss ta0 sched) (exec pn (exec pn sa0 l0) l1)`
  >- (irule siso_runs >> simp[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `L = l0 ++ l1` >>
  `valid pn n gs sa0 L /\ exec pn sa0 L = exec pn (exec pn sa0 l0) l1` by simp[Abbr `L`, valid_append, exec_append]
  >>
  qabbrev_tac `iv = \t (c : lthread). c.ltid = t` >>
  qabbrev_tac `st0 = <| ls := linit lk ; nb := K 0 ; m := buf_mem bufs |>` >>
  sg `prel (lstep ienv) iv k.shared gs n (linit lk) sa0 st0`
  >- (simp[Abbr `sa0`, Abbr `st0`] >> irule prologue_init >> rw[Abbr `iv`, linit_def, buf_mem_def] >> Cases_on `l` >> fs[]) >>
  sg `local_ok (lstep ienv) iv k.shared gs` >- (simp[Abbr `iv`] >> irule lstep_local_ok >> simp[]) >>
  sg `?l. valid (lstep ienv) n gs st0 l /\
          prel (lstep ienv) iv k.shared gs n (linit lk) (exec pn sa0 L) (exec (lstep ienv) st0 l)`
  >- (qunabbrev_tac `pn` >> irule prologue_runs >> simp[] >> simp[Abbr `iv`, linit_def]) >>
  pop_assum strip_assume_tac
  >>
  (* the IR against FahrGPU *)
  qabbrev_tac `R = \t a b. ?b0. lrel (sregs k.body + 1) env t a b0 /\ norm (kstep env) b0 b` >>
  sg `sim (kstep env) (lstep ienv) R`
  >- (simp[Abbr `R`, Abbr `ienv`] >> irule lower_sim >> qpat_x_assum `fits_ir _` mp_tac >> asm_rewrite_tac[]) >>
  sg `!x. ?y. norm (kstep env) x y`
  >- (irule norm_exists >> qexists_tac `trank env` >> rewrite_tac[kstep_ranked]) >>
  sg `!t. ?b. norm (kstep env) (init_thread k t) b /\ R t (linit lk t) b`
  >- (gen_tac >> qpat_assum `!x. ?y. _` (qspec_then `init_thread k t` strip_assume_tac) >>
      qexists_tac `y` >> simp[Abbr `R`] >> qexists_tac `init_thread k t` >> simp[] >>
      qpat_assum `env = _` (fn th => rewrite_tac[GSYM th]) >> asm_rewrite_tac[] >> irule lower_init_h >>
      qpat_assum `env = _` (fn th => rewrite_tac[GSYM th]) >> asm_rewrite_tac[] >> fs[markerTheory.Abbrev_def] >> metis_tac[])
  >>
  conj_tac
  >- ((* no thread reaches an undefined step *)
      gen_tac >> strip_tac >>
      qpat_assum `sjrel _ _ _ _ (exec ss _ _) _` (fn th => qpat_assum `exec pn sa0 L = _` (fn eq =>
        mp_tac (CONJUNCT1 (REWRITE_RULE [sjrel_def, GSYM eq] th)))) >> disch_then (qspec_then `t` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> strip_tac >>
      qabbrev_tac `a = (exec ss ta0 sched).ls t` >> qabbrev_tac `x = (exec pn sa0 L).ls t` >>
      `ss a = ADone` by simp[Abbr `ss`, sstep_def] >>
      `pn x = ADone /\ Q t a x` by (qpat_x_assum `sjoin _ _ _ _ _ _` mp_tac >> simp[sjoin_def]) >>
      sg `?c. x = PBody c /\ c.ub`
      >- (qpat_x_assum `Q t a x` mp_tac >> simp[Abbr `Q`, qof_def] >> strip_tac >>
          `a1 = a` by (irule mloc_settled >> qexists_tac `ss` >> simp[]) >>
          `c1 = x` by (irule mloc_settled >> qexists_tac `pn` >> simp[]) >>
          qpat_x_assum `a1 = a` SUBST_ALL_TAC >> qpat_x_assum `c1 = x` SUBST_ALL_TAC >>
          qpat_x_assum `bspv _ _ _ _ _ _ _ _ _` mp_tac >> Cases_on `x` >> simp[bspv_def, bbody_def]) >>
      pop_assum strip_assume_tac >>
      `(exec (lstep ienv) st0 l).ls t = c`
        by (qpat_x_assum `prel _ _ _ _ _ _ (exec pn sa0 L) _` (mp_tac o CONJUNCT1 o REWRITE_RULE [prel_def]) >>
            disch_then (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
            qpat_x_assum `Abbrev (x = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >> rpt strip_tac >> gvs[]) >>
      `srel R n st0 <| ls := (\t. @b. norm (kstep env) (init_thread k t) b /\ R t (linit lk t) b) ; nb := K 0 ;
                       m := buf_mem bufs |>`
        by (rw[srel_def, Abbr `st0`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
      qpat_assum `sim _ _ R` (fn th1 => qpat_assum `srel R n st0 _` (fn th2 =>
        qpat_assum `valid (lstep ienv) n gs st0 l` (fn th3 => mp_tac (MATCH_MP sim_reach (LIST_CONJ [th1, th2, th3]))))) >>
      disch_then (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      simp[Abbr `R`, lrel_def] >> rpt strip_tac >> gvs[]) >>
  (* a finished dispatch *)
  strip_tac >>
  sg `terminal pn n gs (exec pn sa0 L)`
  >- (qpat_assum `exec pn sa0 L = _` (fn eq => rewrite_tac [eq]) >>
      qpat_assum `sjrel _ _ _ _ (exec ss _ _) _` (fn a => qpat_assum `terminal ss _ _ _` (fn b =>
        ACCEPT_TAC (MATCH_MP siso_terminal (CONJ a b))))) >>
  qpat_assum `Abbrev (pn = _)` (fn ab => qpat_assum `prel _ _ _ _ _ _ (exec pn sa0 L) _` (fn a =>
    qpat_assum `terminal pn _ _ _` (fn b =>
      strip_assume_tac (MATCH_MP prologue_terminal (CONJ a (CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV
        (REWR_CONV (REWRITE_RULE [markerTheory.Abbrev_def] ab)))))) b)))))) >>
  qspecl_then [`lstep ienv`, `linit lk`, `st0`, `l`, `ngroups`, `n`, `k`, `handles`, `gs`, `env`, `bufs`, `bounds`, `R`]
    mp_tac (GEN_ALL (INST_TYPE [alpha |-> ``:lthread``] sim_dispatch)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `st0`]) >> strip_tac >>
  qpat_x_assum `write_back _ _ = dispatch _ _ _ _ _ _` (SUBST1_TAC o SYM) >> irule write_back_G >>
  `(exec ss ta0 sched).m = (exec pn sa0 L).m`
    by (qpat_assum `exec pn sa0 L = _` (fn eq => rewrite_tac [eq]) >> fs[sjrel_def]) >>
  qpat_x_assum `prel _ _ _ _ _ _ (exec pn sa0 L) _` (mp_tac o REWRITE_RULE [prel_def]) >> simp[]
QED
