(* The round trip: the parser reads what the printer prints as the tree it was printed from. *)
Theory fpRoundtrip
Ancestors
  fpAst fpLex fpParse fpParseItems string list rich_list

(* simp with ++ grouped to the right, so that the tokens of a part stay in front of what follows them *)
val RA = [GSYM APPEND_ASSOC, Excl "APPEND_ASSOC"]
val every_case_tac = BasicProvers.EVERY_CASE_TAC

Theorem toks_append[simp]:
  !a b. toks (a ++ b) = toks a ++ toks b
Proof
  Induct >> simp[toks_def] >> Cases >> simp[toks_def]
QED

Theorem toks_paren[simp]:
  toks (paren b ps) = if b then SYM "(" :: (toks ps ++ [SYM ")"]) else toks ps
Proof
  rw[paren_def, toks_def]
QED

(* ---- Where an expression stops ---- *)

(* t continues an expression read at level l *)
Definition cont_def:
  cont l ni t <=>
    (l <= 1 /\ t = ID "implies") \/ (l <= 2 /\ t = ID "or") \/ (l <= 3 /\ t = ID "and") \/
    (l <= 5 /\ ((?s. t = SYM s /\ MEM s ["=="; "!="; "<"; "<="; ">"; ">="]) \/ (t = ID "in" /\ ~ni) \/
                t = ID "subset")) \/
    (l <= 6 /\ (t = SYM "+" \/ t = SYM "-")) \/
    (l <= 7 /\ (t = SYM "*" \/ t = SYM "/" \/ t = SYM "%")) \/
    (l <= 9 /\ (t = SYM "(" \/ t = SYM "." \/ t = SYM "[" \/ t = ID "with"))
End

Definition stops_def:
  stops l ni [] = T /\
  stops l ni (t :: ts) = ~cont l ni t
End

Theorem stops_mono:
  !l l' ni ts. stops l ni ts /\ l <= l' ==> stops l' ni ts
Proof
  Cases_on `ts` >> rw[stops_def, cont_def] >> fs[]
QED

Definition lvl_def:
  lvl k = if k <= 1 then 1n else k
End

Definition fst_ok_def:
  fst_ok k t <=>
    (?x. t = ID x /\ (5 <= k ==> x <> "not")) \/ (?n. t = NUMT n) \/ t = SYM "(" \/ t = SYM "[" \/ t = SYM "{" \/
    (k <= 8 /\ t = SYM "-")
End

Definition tfst_ok_def:
  tfst_ok t <=> (?x. t = ID x) \/ (?v. t = TYV v) \/ t = SYM "("
End

Theorem pe_paren:
  !k e. k <= 10 ==> pe k e = paren (prec e < k) (pe (prec e) e)
Proof
  Cases_on `e` >> rw[pe_def, prec_def, paren_def]
QED

Theorem prec_le:
  !e. prec e <= 10
Proof
  Cases >> rw[prec_def, bprec_def]
QED

(* The first token of what the printer prints. *)
Theorem fst_ok_mono:
  !k k' x. fst_ok k' x /\ k <= k' ==> fst_ok k x
Proof
  rw[fst_ok_def] >> fs[]
QED

Theorem bprec_lctx:
  !op. bprec op <= lctx op
Proof
  rw[lctx_def]
QED

Theorem first_tok:
  (!t. wf_ty t ==> ?x r. toks (pty t) = x :: r /\ tfst_ok x) /\
  (!e. wf_e e ==> !k. ?x r. toks (pe k e) = x :: r /\ fst_ok k x) /\
  (!bs: (ty # string) list. T) /\ (!fs: (string # expr) list. T) /\ (!b: ty # string. T) /\
  (!f: string # expr. T) /\ (!arms: (pat # expr) list. T) /\ (!a: pat # expr. T) /\
  (!ts: ty list. T) /\ (!es: expr list. T)
Proof
  ho_match_mp_tac ty_induction >> rw[pe_def, wf_def, tfst_ok_def] >> rpt IF_CASES_TAC >> fs[toks_def] >>
  TRY (simp[fst_ok_def] >> fs[good_name_def, is_kw_def, keywords_def] >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac `toks (pty T0)` >> fs[] >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac `toks (pe kk ee)` >>
       qpat_x_assum `!k'. ?x r. toks (pe k' ee) = _ /\ _` (qspec_then `kk` strip_assume_tac) >>
       simp[] >> irule fst_ok_mono >> qexists_tac `kk` >> fs[] >> NO_TAC) >>
  qpat_x_assum `!k. ?x r. toks (pe k e) = _ /\ _` (qspec_then `lctx s` strip_assume_tac) >> simp[] >>
  irule fst_ok_mono >> qexists_tac `lctx s` >> simp[] >>
  metis_tac[bprec_lctx, arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.NOT_LESS]
QED

Theorem first_tok_e = CONJUNCT1 (CONJUNCT2 first_tok)
Theorem first_tok_ty = CONJUNCT1 first_tok

(* ---- Climbing: an expression read at one level is read the same at a looser one, if what follows does not go on ---- *)

Theorem sum_stop:
  !ni a rest. stops 6 ni rest ==> parse (GSumL ni a) rest = SOME (RE a, rest)
Proof
  Cases_on `rest` >> simp[Once parse_def, stops_def, cont_def] >> Cases_on `h` >> simp[]
QED

Theorem prod_stop:
  !ni a rest. stops 7 ni rest ==> parse (GProdL ni a) rest = SOME (RE a, rest)
Proof
  Cases_on `rest` >> simp[Once parse_def, stops_def, cont_def] >> Cases_on `h` >> simp[]
QED

Theorem post_stop:
  !ni a rest. stops 9 ni rest ==> parse (GPostL a) rest = SOME (RE a, rest)
Proof
  Cases_on `rest` >> simp[Once parse_def, stops_def, cont_def] >> Cases_on `h` >> simp[]
QED

Theorem climb1:
  !l ni ts e rest.
    1 <= l /\ l <= 9 /\ parse (GE (l + 1) ni) ts = SOME (RE e, rest) /\ LENGTH rest < LENGTH ts /\
    stops l ni rest /\ (l = 4 ==> kwd "not" ts = NONE) /\ (l = 8 ==> sym "-" ts = NONE) ==>
    parse (GE l ni) ts = SOME (RE e, rest)
Proof
  rpt strip_tac >>
  `l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9` by decide_tac >> gvs[] >>
  simp[Once parse_def] >>
  TRY (irule sum_stop >> metis_tac[stops_mono, DECIDE ``5n <= 6``]) >>
  TRY (irule prod_stop >> metis_tac[stops_mono, DECIDE ``6n <= 7``]) >>
  TRY (irule post_stop >> metis_tac[stops_mono, DECIDE ``8n <= 9``]) >>
  Cases_on `rest` >> fs[stops_def, cont_def, kwd_def, cmp_op_def] >> TRY (Cases_on `h`) >> fs[] >> rw[] >> fs[]
QED

Theorem climb_d[local]:
  !d l ni ts e rest.
    1 <= l /\ l + d <= 10 /\ parse (GE (l + d) ni) ts = SOME (RE e, rest) /\ LENGTH rest < LENGTH ts /\
    stops l ni rest /\ (l <= 4 /\ 4 < l + d ==> kwd "not" ts = NONE) /\ (l <= 8 /\ 8 < l + d ==> sym "-" ts = NONE) ==>
    parse (GE l ni) ts = SOME (RE e, rest)
Proof
  Induct >> rw[] >>
  first_x_assum (qspecl_then [`l + 1`, `ni`, `ts`, `e`, `rest`] mp_tac) >>
  impl_tac >- (fs[arithmeticTheory.ADD1] >> metis_tac[stops_mono, DECIDE ``l <= l + 1n``]) >>
  strip_tac >> irule climb1 >> fs[arithmeticTheory.ADD1]
QED

Theorem climb:
  !m l ni ts e rest.
    1 <= l /\ l <= m /\ m <= 10 /\ parse (GE m ni) ts = SOME (RE e, rest) /\ LENGTH rest < LENGTH ts /\
    stops l ni rest /\ (l <= 4 /\ 4 < m ==> kwd "not" ts = NONE) /\ (l <= 8 /\ 8 < m ==> sym "-" ts = NONE) ==>
    parse (GE l ni) ts = SOME (RE e, rest)
Proof
  rpt strip_tac >> qspecl_then [`m - l`, `l`, `ni`, `ts`, `e`, `rest`] mp_tac climb_d >> simp[]
QED

(* ---- Patterns ---- *)

Theorem tok_simps[simp]:
  sym s [] = NONE /\ sym s (SYM s' :: r) = (if s' = s then SOME r else NONE) /\ sym s (ID x :: r) = NONE /\
  sym s (TYV x :: r) = NONE /\ sym s (NUMT x :: r) = NONE /\ sym s (CMT x :: r) = NONE /\
  kwd k [] = NONE /\ kwd k (ID k' :: r) = (if k' = k then SOME r else NONE) /\ kwd k (SYM x :: r) = NONE /\
  kwd k (TYV x :: r) = NONE /\ kwd k (NUMT x :: r) = NONE /\ kwd k (CMT x :: r) = NONE /\
  name [] = NONE /\ name (ID n :: r) = (if is_kw n then NONE else SOME (n, r)) /\ name (SYM x :: r) = NONE /\
  name (TYV x :: r) = NONE /\ name (NUMT x :: r) = NONE /\ name (CMT x :: r) = NONE
Proof
  rw[sym_def, kwd_def, name_def]
QED

Theorem not_kw:
  ~is_kw s ==> s <> "true" /\ s <> "false" /\ s <> "if" /\ s <> "let" /\ s <> "forall" /\ s <> "exists" /\
               s <> "fn" /\ s <> "match" /\ s <> "not" /\ s <> "with" /\ s <> "implies" /\ s <> "or" /\
               s <> "and" /\ s <> "in" /\ s <> "subset" /\ s <> "else" /\ s <> "where" /\ s <> "by" /\
               s <> "have" /\ s <> "contradiction" /\ s <> "assert" /\ s <> "return" /\ s <> "while" /\
               s <> "for" /\ s <> "import" /\ s <> "spec" /\ s <> "theorem" /\ s <> "example" /\
               s <> "read" /\ s <> "write" /\ s <> "requires" /\ s <> "ensures" /\ s <> "decreases" /\
               s <> "invariant"
Proof
  rw[is_kw_def, keywords_def] >> CCONTR_TAC >> fs[]
QED

Definition pstop_def:
  pstop rest = case rest of SYM s :: _ => s <> "(" /\ s <> "+" | _ => T
End

Theorem pat_first:
  !p X. sym ")" (toks (ppat p) ++ X) = NONE /\ sym "}" (toks (ppat p) ++ X) = NONE /\
        0 < LENGTH (toks (ppat p))
Proof
  Cases >> simp[ppat_def, toks_def]
QED

(* One unfolding of the parser for each goal, so that a proof unfolds the step it means to. *)
fun peq tm = SIMP_CONV (srw_ss()) [Once parse_def] tm
Theorem pGTy = peq ``parse GTy ts``
Theorem pGArrays = peq ``parse (GArrays t) ts``
Theorem pGTys = peq ``parse (GTys c) ts``
Theorem pGTys1 = peq ``parse (GTys1 c) ts``
Theorem pGPat = peq ``parse GPat ts``
Theorem pGPats = peq ``parse (GPats c) ts``
Theorem pGPats1 = peq ``parse (GPats1 c) ts``
Theorem pGE1 = peq ``parse (GE 1 ni) ts``
Theorem pGE2 = peq ``parse (GE 2 ni) ts``
Theorem pGE3 = peq ``parse (GE 3 ni) ts``
Theorem pGE4 = peq ``parse (GE 4 ni) ts``
Theorem pGE5 = peq ``parse (GE 5 ni) ts``
Theorem pGE6 = peq ``parse (GE 6 ni) ts``
Theorem pGE7 = peq ``parse (GE 7 ni) ts``
Theorem pGE8 = peq ``parse (GE 8 ni) ts``
Theorem pGE9 = peq ``parse (GE 9 ni) ts``
Theorem pGE10 = peq ``parse (GE 10 ni) ts``
Theorem pGSumL = peq ``parse (GSumL ni a) ts``
Theorem pGProdL = peq ``parse (GProdL ni a) ts``
Theorem pGPostL = peq ``parse (GPostL a) ts``
Theorem pGEs = peq ``parse (GEs c) ts``
Theorem pGEs1 = peq ``parse (GEs1 c) ts``
Theorem pGFields = peq ``parse GFields ts``
Theorem pGFields1 = peq ``parse GFields1 ts``
Theorem pGArms = peq ``parse GArms ts``
Theorem pGArms1 = peq ``parse GArms1 ts``
Theorem pGBinds = peq ``parse GBinds ts``
Theorem pGLBinds = peq ``parse GLBinds ts``
Theorem pGLBinds1 = peq ``parse GLBinds1 ts``

Theorem pat_rt:
  (!p. wf_pat p ==> !rest. pstop rest ==> parse GPat (toks (ppat p) ++ rest) = SOME (RPat p, rest)) /\
  (!ps. wf_pats ps ==> !rest.
     parse (GPats ")") (toks (ppats ps) ++ SYM ")" :: rest) = SOME (RPats ps, rest) /\
     (ps <> [] ==> parse (GPats1 ")") (toks (ppats ps) ++ SYM ")" :: rest) = SOME (RPats ps, rest)))
Proof
  ho_match_mp_tac pat_induction >> rw[ppat_def, wf_pat_def, toks_def, good_name_def] >>
  simp (RA @ [pGPat]) >> simp (RA @ [pGPats, pat_first]) >> simp (RA @ [Once pGPats1, pat_first, pstop_def]) >>
  TRY (Cases_on `rest` >> fs[pstop_def] >> Cases_on `h` >> fs[] >> Cases_on `t` >> fs[] >> Cases_on `h` >> fs[] >>
       NO_TAC) >>
  TRY (Cases_on `ps` >> fs[] >> Cases_on `t` >> fs[] >> NO_TAC)
QED

(* ---- Expressions and types: what the induction proves of each ---- *)

Definition full_def:
  full e <=>
    !k l ni rest.
      k <= 9 /\ 1 <= l /\ l <= (if prec e < k then 10 else lvl (prec e)) /\ stops l ni rest /\ (ni ==> 6 <= k) ==>
      parse (GE l ni) (toks (pe k e) ++ rest) = SOME (RE e, rest)
End

Definition postf_def:
  postf e <=> !ni rest. parse (GE 9 ni) (toks (pe 9 e) ++ rest) = parse (GPostL e) rest
End

Definition prodf_def:
  prodf e <=> !ni rest. stops 8 ni rest ==> parse (GE 7 ni) (toks (pe 7 e) ++ rest) = parse (GProdL ni e) rest
End

Definition sumf_def:
  sumf e <=> !ni rest. stops 7 ni rest ==> parse (GE 6 ni) (toks (pe 6 e) ++ rest) = parse (GSumL ni e) rest
End

Definition coref_def:
  coref e <=>
    !ni rest. stops (lvl (prec e)) ni rest /\ (ni ==> 6 <= prec e) ==>
              parse (GE (lvl (prec e)) ni) (toks (pe (prec e) e) ++ rest) = SOME (RE e, rest)
End

Theorem e_first:
  !e k X. wf_e e ==>
    sym ")" (toks (pe k e) ++ X) = NONE /\ sym "]" (toks (pe k e) ++ X) = NONE /\
    sym "}" (toks (pe k e) ++ X) = NONE /\ sym "," (toks (pe k e) ++ X) = NONE /\
    0 < LENGTH (toks (pe k e)) /\
    (5 <= k ==> kwd "not" (toks (pe k e) ++ X) = NONE) /\ (9 <= k ==> sym "-" (toks (pe k e) ++ X) = NONE)
Proof
  rpt gen_tac >> strip_tac >> drule first_tok_e >> disch_then (qspec_then `k` strip_assume_tac) >>
  fs[fst_ok_def] >> rw[] >> fs[]
QED

Theorem stops10[simp]:
  stops 10 ni rest
Proof
  Cases_on `rest` >> rw[stops_def, cont_def]
QED

Theorem lvl_simps[simp]:
  lvl 0 = 1 /\ lvl 1 = 1 /\ (2 <= k ==> lvl k = k) /\ 1 <= lvl k /\ (k <= 10 ==> lvl k <= 10)
Proof
  rw[lvl_def]
QED

Theorem unbracketed:
  !e k l ni rest.
    wf_e e /\ coref e /\ k <= prec e /\ 1 <= l /\ l <= lvl (prec e) /\ stops l ni rest /\ (ni ==> 6 <= k) ==>
    parse (GE l ni) (toks (pe k e) ++ rest) = SOME (RE e, rest)
Proof
  rpt strip_tac >>
  `pe k e = pe (prec e) e` by (`k <= 10` by metis_tac[prec_le, arithmeticTheory.LESS_EQ_TRANS] >>
                               drule pe_paren >> simp[paren_def]) >>
  simp[] >> qspec_then `e` assume_tac prec_le >>
  qspecl_then [`lvl (prec e)`, `l`, `ni`, `toks (pe (prec e) e) ++ rest`, `e`, `rest`] mp_tac climb >>
  impl_tac >> simp[] >> rpt conj_tac
  >- (fs[coref_def] >> first_x_assum irule >> rw[] >> fs[] >> metis_tac[stops_mono, lvl_simps])
  >- metis_tac[e_first]
  >- (strip_tac >> `5 <= prec e` by (fs[lvl_def] >> Cases_on `prec e <= 1` >> fs[]) >> metis_tac[e_first])
  >- (strip_tac >> `9 <= prec e` by (fs[lvl_def] >> Cases_on `prec e <= 1` >> fs[]) >> metis_tac[e_first])
QED

Theorem from_core:
  !e. wf_e e /\ coref e ==> full e /\ (prec e <> 9 ==> postf e) /\ (prec e <> 7 ==> prodf e) /\ (prec e <> 6 ==> sumf e)
Proof
  rpt gen_tac >> strip_tac >> qspec_then `e` assume_tac prec_le >>
  `full e` by
    (rw[full_def] >> Cases_on `prec e < k`
     >- (`k <= 10` by decide_tac >> drule pe_paren >> disch_then (qspec_then `e` SUBST1_TAC) >>
         simp (RA @ [paren_def, toks_def]) >>
         `parse (GE 1 F) (toks (pe (prec e) e) ++ SYM ")" :: rest) = SOME (RE e, SYM ")" :: rest)` by
           (irule unbracketed >> simp[stops_def, cont_def]) >>
         qspecl_then [`10`, `l`, `ni`, `SYM "(" :: (toks (pe (prec e) e) ++ SYM ")" :: rest)`, `e`, `rest`]
           mp_tac climb >> simp[] >> disch_then irule >>
         simp (RA @ [pGE10, pGEs, e_first]) >> simp (RA @ [Once pGEs1, e_first]))
     >- (irule unbracketed >> fs[])) >>
  simp[] >> rpt conj_tac >> rw[postf_def, prodf_def, sumf_def]
  >- (simp[pGE9] >>
      `parse (GE 10 ni) (toks (pe 9 e) ++ rest) = SOME (RE e, rest)` by
        (fs[full_def] >> first_x_assum irule >> rw[] >> fs[] >> `prec e = 10` by decide_tac >> fs[]) >>
      simp[e_first])
  >- (simp[pGE7] >>
      `parse (GE 8 ni) (toks (pe 7 e) ++ rest) = SOME (RE e, rest)` by
        (fs[full_def] >> first_x_assum irule >> rw[] >> fs[lvl_def]) >>
      simp[e_first])
  >- (simp[pGE6] >>
      `parse (GE 7 ni) (toks (pe 6 e) ++ rest) = SOME (RE e, rest)` by
        (fs[full_def] >> first_x_assum irule >> rw[] >> fs[lvl_def]) >>
      simp[e_first])
QED
