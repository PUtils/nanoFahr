(* The round trip: the parser reads what the printer prints as the tree it was printed from. *)
Theory fpRoundtrip
Ancestors
  fpAst fpLex fpParse fpParseItems string list rich_list

(* simp with ++ grouped to the right, so that the tokens of a part stay in front of what follows them *)
val RA = [GSYM APPEND_ASSOC, Excl "APPEND_ASSOC"]
val every_case_tac = BasicProvers.EVERY_CASE_TAC

Theorem toks_simp[simp]:
  toks [] = [] /\ toks (Tk t :: ps) = t :: toks ps /\ toks (Ws w :: ps) = toks ps
Proof
  rw[toks_def]
QED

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
    (?x. t = ID x /\ (5 <= k ==> x <> "not")) \/ (?n. t = NUMT n) \/ (?s. t = STR s) \/ t = SYM "(" \/ t = SYM "[" \/ t = SYM "{" \/
    (k <= 8 /\ t = SYM "-")
End

Definition tfst_ok_def:
  tfst_ok t <=> (?x. t = ID x) \/ (?v. t = TYV v) \/ (?n. t = NUMT n) \/ t = SYM "("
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
  sym s (TYV x :: r) = NONE /\ sym s (NUMT x :: r) = NONE /\ sym s (STR x :: r) = NONE /\ sym s (CMT x :: r) = NONE /\
  kwd k [] = NONE /\ kwd k (ID k' :: r) = (if k' = k then SOME r else NONE) /\ kwd k (SYM x :: r) = NONE /\
  kwd k (TYV x :: r) = NONE /\ kwd k (NUMT x :: r) = NONE /\ kwd k (STR x :: r) = NONE /\ kwd k (CMT x :: r) = NONE /\
  name [] = NONE /\ name (ID n :: r) = (if is_kw n then NONE else SOME (n, r)) /\ name (SYM x :: r) = NONE /\
  name (TYV x :: r) = NONE /\ name (NUMT x :: r) = NONE /\ name (STR x :: r) = NONE /\ name (CMT x :: r) = NONE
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
               s <> "invariant" /\ s <> "struct"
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

Theorem lk_bound[simp]:
  l <= k /\ k <= 10 ==> (l <= (if p < k then 10 else lvl p) <=> T)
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

Definition tstop_def:
  tstop rest <=> case rest of [] => T | x :: _ => x <> SYM "[" /\ x <> SYM "<"
End

Definition nolt_def:
  nolt rest <=> case rest of [] => T | x :: _ => x <> SYM "<"
End

Definition tyf_def:
  tyf t <=> !rest. tstop rest ==> parse GTy (toks (pty t) ++ rest) = SOME (RTy t, rest)
End

Definition arrf_def:
  arrf t <=> !rest. nolt rest ==> parse GTy (toks (pty t) ++ rest) = parse (GArrays t) rest
End

Definition tysf_def:
  tysf ts <=>
    !c rest. (c = ")" \/ c = ">") ==>
      parse (GTys c) (toks (ptys ts) ++ SYM c :: rest) = SOME (RTys ts, rest) /\
      (ts <> [] ==> parse (GTys1 c) (toks (ptys ts) ++ SYM c :: rest) = SOME (RTys ts, rest))
End

Definition esf_def:
  esf es <=>
    !c rest. (c = ")" \/ c = "]") ==>
      parse (GEs c) (toks (pes es) ++ SYM c :: rest) = SOME (REs es, rest) /\
      (es <> [] ==> parse (GEs1 c) (toks (pes es) ++ SYM c :: rest) = SOME (REs es, rest))
End

Definition fieldsf_def:
  fieldsf fs <=> fs <> [] ==> !rest. parse GFields1 (toks (pfields fs) ++ SYM "}" :: rest) = SOME (RFields fs, rest)
End

Definition armsf_def:
  armsf arms <=> arms <> [] ==> !rest. parse GArms1 (toks (parms arms) ++ SYM "}" :: rest) = SOME (RArms arms, rest)
End

Definition bindsf_def:
  bindsf bs <=>
    (bs <> [] ==> !rest. parse GBinds (toks (pbinds bs) ++ ID "where" :: rest) = SOME (RBinds bs, ID "where" :: rest)) /\
    (!rest. parse GLBinds (toks (pbinds bs) ++ SYM ")" :: rest) = SOME (RBinds bs, rest)) /\
    (bs <> [] ==> !rest. parse GLBinds1 (toks (pbinds bs) ++ SYM ")" :: rest) = SOME (RBinds bs, rest))
End

Theorem t_first:
  !t X. wf_ty t ==> sym ")" (toks (pty t) ++ X) = NONE /\ sym ">" (toks (pty t) ++ X) = NONE /\
                    0 < LENGTH (toks (pty t))
Proof
  rpt gen_tac >> strip_tac >> drule first_tok_ty >> strip_tac >> fs[tfst_ok_def]
QED

Theorem arms_first:
  !arms X. arms <> [] ==> sym "}" (toks (parms arms) ++ X) = NONE /\ 0 < LENGTH (toks (parms arms))
Proof
  Cases >> simp[] >> Cases_on `h` >> qspecl_then [`q`, `[]`] strip_assume_tac pat_first >>
  simp (RA @ [pe_def, pat_first])
QED

Theorem fields_first:
  !fs X. fs <> [] ==> sym "}" (toks (pfields fs) ++ X) = NONE
Proof
  Cases >> simp[] >> Cases_on `h` >> simp (RA @ [pe_def, toks_def])
QED

(* One turn of each loop. *)
Theorem step_call:
  esf args ==> parse (GPostL a) (SYM "(" :: (toks (pes args) ++ SYM ")" :: rest)) = parse (GPostL (Call a args)) rest
Proof
  rw[esf_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGPostL)) >> simp[]
QED

Theorem step_field:
  good_name f ==> parse (GPostL a) (SYM "." :: ID f :: rest) = parse (GPostL (Field a f)) rest
Proof
  rw[good_name_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGPostL)) >> simp[]
QED

Theorem step_index:
  wf_e i /\ full i ==>
  parse (GPostL a) (SYM "[" :: (toks (pe 0 i) ++ SYM "]" :: rest)) = parse (GPostL (Index a i)) rest
Proof
  rw[full_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGPostL)) >> simp[] >>
  `parse (GE 1 F) (toks (pe 0 i) ++ SYM "]" :: rest) = SOME (RE i, SYM "]" :: rest)` by
    (first_x_assum irule >> simp[stops_def, cont_def]) >>
  simp[]
QED

Theorem step_with:
  fieldsf fs /\ fs <> [] ==>
  parse (GPostL a) (ID "with" :: SYM "{" :: (toks (pfields fs) ++ SYM "}" :: rest)) = parse (GPostL (With a fs)) rest
Proof
  rw[fieldsf_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGPostL)) >> simp[pGFields, fields_first]
QED

Theorem step_sum:
  wf_e r /\ full r /\ (op = "+" \/ op = "-") /\ stops 7 ni rest ==>
  parse (GSumL ni a) (SYM op :: (toks (pe 7 r) ++ rest)) = parse (GSumL ni (Bin op a r)) rest
Proof
  rw[full_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGSumL)) >> simp[] >>
  `parse (GE 7 ni) (toks (pe 7 r) ++ rest) = SOME (RE r, rest)` by (first_x_assum irule >> rw[] >> fs[lvl_def]) >>
  simp[e_first]
QED

Theorem step_prod:
  wf_e r /\ full r /\ (op = "*" \/ op = "/" \/ op = "%") /\ stops 8 ni rest ==>
  parse (GProdL ni a) (SYM op :: (toks (pe 8 r) ++ rest)) = parse (GProdL ni (Bin op a r)) rest
Proof
  rw[full_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGProdL)) >> simp[] >>
  `parse (GE 8 ni) (toks (pe 8 r) ++ rest) = SOME (RE r, rest)` by (first_x_assum irule >> rw[] >> fs[lvl_def]) >>
  simp[e_first]
QED

(* ---- Each form of expression ---- *)

Theorem post_core:
  prec e = 9 /\ postf e ==> coref e
Proof
  rw[coref_def, postf_def] >> irule post_stop >> fs[lvl_def] >> metis_tac[]
QED

Theorem c_Id:
  good_name x ==> coref (Id x)
Proof
  rw[coref_def, pe_def, prec_def, toks_def, good_name_def] >> imp_res_tac not_kw >> simp[pGE10]
QED

Theorem c_Num:
  coref (Num n)
Proof
  rw[coref_def, pe_def, prec_def, toks_def] >> simp[pGE10]
QED

Theorem c_Str:
  coref (Str x)
Proof
  rw[coref_def, pe_def, prec_def, toks_def] >> simp[pGE10]
QED

Theorem c_Bool:
  coref (Bool b)
Proof
  Cases_on `b` >> rw[coref_def, pe_def, prec_def, toks_def] >> simp[pGE10]
QED

Theorem c_Call:
  postf f /\ esf args ==> postf (Call f args)
Proof
  rw[] >> simp[postf_def] >> simp (RA @ [pe_def, paren_def]) >> fs[postf_def] >> simp[step_call]
QED

Theorem c_Field:
  postf r /\ good_name f ==> postf (Field r f)
Proof
  rw[] >> simp[postf_def] >> simp (RA @ [pe_def, paren_def, toks_def]) >> fs[postf_def] >> simp[step_field]
QED

Theorem c_Index:
  postf a /\ wf_e i /\ full i ==> postf (Index a i)
Proof
  rw[] >> simp[postf_def] >> simp (RA @ [pe_def, paren_def]) >> fs[postf_def] >> simp[step_index]
QED

Theorem c_With:
  postf r /\ fs <> [] /\ fieldsf fs ==> postf (With r fs)
Proof
  rw[] >> simp[postf_def] >> simp (RA @ [pe_def, paren_def]) >> fs[postf_def] >> simp[step_with]
QED

Theorem c_Not:
  wf_e a /\ full a ==> coref (Not a)
Proof
  rw[coref_def, prec_def, pe_def, paren_def] >> fs[lvl_def] >> simp (RA @ [Once pGE4]) >>
  fs[full_def] >> first_x_assum irule >> rw[] >> fs[lvl_def]
QED

Theorem c_Neg:
  wf_e a /\ full a ==> coref (Neg a)
Proof
  rw[coref_def, prec_def, pe_def, paren_def] >> fs[lvl_def] >> simp (RA @ [Once pGE8]) >>
  fs[full_def] >> first_x_assum irule >> rw[] >> fs[lvl_def]
QED

fun bin_tac eq =
  rw[] >> simp[coref_def, prec_def, bprec_def, lctx_def, rctx_def, optok_def, pe_def, paren_def, lvl_def] >>
  rpt strip_tac >> fs[] >> simp (RA @ [Once eq]) >> fs[full_def] >> simp[stops_def, cont_def]

Theorem c_implies:
  wf_e l /\ wf_e r /\ full l /\ full r ==> coref (Bin "implies" l r)
Proof
  bin_tac pGE1
QED

Theorem c_or:
  wf_e l /\ wf_e r /\ full l /\ full r ==> coref (Bin "or" l r)
Proof
  bin_tac pGE2
QED

Theorem c_and:
  wf_e l /\ wf_e r /\ full l /\ full r ==> coref (Bin "and" l r)
Proof
  bin_tac pGE3
QED

Theorem c_bin5:
  MEM op ["=="; "!="; "<"; "<="; ">"; ">="; "in"; "subset"] /\ wf_e l /\ wf_e r /\ full l /\ full r ==>
  coref (Bin op l r)
Proof
  rw[] >> simp[coref_def, prec_def, bprec_def, lctx_def, rctx_def, optok_def, pe_def, paren_def, lvl_def] >>
  rpt strip_tac >> fs[] >> drule_then (qspec_then `6` mp_tac) stops_mono >> simp[] >> strip_tac >>
  simp (RA @ [pGE5]) >> fs[full_def] >> simp[stops_def, cont_def, cmp_op_def]
QED

Theorem c_bin6:
  (op = "+" \/ op = "-") /\ wf_e l /\ wf_e r /\ sumf l /\ full r ==> sumf (Bin op l r)
Proof
  rw[] >> simp[sumf_def] >> rpt strip_tac >>
  simp (RA @ [pe_def, paren_def, bprec_def, lctx_def, rctx_def, optok_def]) >>
  fs[sumf_def, stops_def, cont_def] >> irule step_sum >> simp[]
QED

Theorem c_bin7:
  (op = "*" \/ op = "/" \/ op = "%") /\ wf_e l /\ wf_e r /\ prodf l /\ full r ==> prodf (Bin op l r)
Proof
  rw[] >> simp[prodf_def] >> rpt strip_tac >>
  simp (RA @ [pe_def, paren_def, bprec_def, lctx_def, rctx_def, optok_def]) >>
  fs[prodf_def, stops_def, cont_def] >> irule step_prod >> simp[]
QED

Theorem sum_core:
  prec e = 6 /\ sumf e ==> coref e
Proof
  rw[coref_def] >> rfs[lvl_def] >> `stops 7 ni rest` by metis_tac[stops_mono, DECIDE ``6n <= 7``] >>
  fs[sumf_def, sum_stop]
QED

Theorem prod_core:
  prec e = 7 /\ prodf e ==> coref e
Proof
  rw[coref_def] >> rfs[lvl_def] >> `stops 8 ni rest` by metis_tac[stops_mono, DECIDE ``7n <= 8``] >>
  fs[prodf_def, prod_stop]
QED

(* The forms that reach as far right as they can: read as atoms, then at every looser level. *)
Theorem prim0:
  prec e = 0 /\ (!rest. stops 1 F rest ==> parse (GE 10 F) (toks (pe 0 e) ++ rest) = SOME (RE e, rest)) /\
  (!X. kwd "not" (toks (pe 0 e) ++ X) = NONE /\ sym "-" (toks (pe 0 e) ++ X) = NONE) /\ 0 < LENGTH (toks (pe 0 e)) ==>
  coref e
Proof
  rw[coref_def] >> fs[lvl_def] >>
  qspecl_then [`10`, `1`, `F`, `toks (pe 0 e) ++ rest`, `e`, `rest`] mp_tac climb >> simp[]
QED

val pat_rt1 = CONJUNCT1 pat_rt

Theorem c_If:
  wf_e c /\ wf_e a /\ wf_e b /\ full c /\ full a /\ full b ==> coref (If c a b)
Proof
  rw[] >> irule prim0 >> simp (RA @ [prec_def, pe_def, paren_def]) >> rw[] >>
  simp (RA @ [pGE10]) >> fs[full_def] >> simp[stops_def, cont_def]
QED

Theorem c_Let:
  wf_pat p /\ wf_e v /\ wf_e b /\ full v /\ full b ==> coref (Let p v b)
Proof
  rw[] >> irule prim0 >> simp (RA @ [prec_def, pe_def, paren_def]) >> rw[] >>
  simp (RA @ [pGE10, pat_rt1, pstop_def]) >> fs[full_def] >> simp[stops_def, cont_def]
QED

Theorem c_Quant:
  (q = "forall" \/ q = "exists") /\ bs <> [] /\ wf_e b /\ bindsf bs /\ full b ==> coref (Quant q bs b)
Proof
  rw[] >> irule prim0 >> simp (RA @ [prec_def, pe_def, paren_def]) >> rw[] >>
  simp (RA @ [pGE10]) >> fs[full_def, bindsf_def] >> simp[stops_def, cont_def]
QED

Theorem c_Lambda:
  wf_e b /\ bindsf bs /\ full b ==> coref (Lambda bs b)
Proof
  rw[] >> irule prim0 >> simp (RA @ [prec_def, pe_def, paren_def]) >> rw[] >>
  simp (RA @ [pGE10]) >> fs[full_def, bindsf_def] >> simp[stops_def, cont_def]
QED

Theorem c_Match:
  wf_e x /\ full x /\ arms <> [] /\ armsf arms ==> coref (Match x arms)
Proof
  rw[coref_def, prec_def, pe_def, lvl_def] >> simp (RA @ [pGE10]) >> fs[full_def, armsf_def] >>
  simp[stops_def, cont_def, pGArms, arms_first]
QED

Theorem c_Tuple:
  2 <= LENGTH es /\ esf es ==> coref (Tuple es)
Proof
  rw[coref_def, prec_def, pe_def, lvl_def] >> simp (RA @ [pGE10]) >> fs[esf_def] >>
  Cases_on `es` >> fs[] >> Cases_on `t` >> fs[]
QED

Theorem c_ListLit:
  esf es ==> coref (ListLit es)
Proof
  rw[coref_def, prec_def, pe_def, lvl_def] >> simp (RA @ [pGE10]) >> fs[esf_def]
QED

Theorem c_SetOf:
  wf_e x /\ wf_e c /\ full x /\ full c ==> coref (SetOf x c)
Proof
  rw[coref_def, prec_def, pe_def, lvl_def] >> simp (RA @ [pGE10]) >> fs[full_def] >> simp[stops_def, cont_def]
QED

(* ---- Each form of type ---- *)

Theorem arr_tyf:
  arrf t ==> tyf t
Proof
  rw[tyf_def, arrf_def] >> `nolt rest` by (Cases_on `rest` >> fs[tstop_def, nolt_def]) >> simp[Once pGArrays] >>
  Cases_on `rest` >> fs[tstop_def] >> Cases_on `h` >> fs[]
QED

Theorem good_not_num:
  good_name n ==> ~valid_num n
Proof
  rpt strip_tac >> fs[good_name_def, valid_id_def, valid_num_def] >> Cases_on `n` >> fs[] >> metis_tac[digit_facts]
QED

Theorem c_TNum:
  valid_num n ==> arrf (TCon n [])
Proof
  rw[arrf_def, pe_def] >> simp (RA @ [Once pGTy])
QED

Theorem c_TCon:
  good_name n /\ tysf ts ==> arrf (TCon n ts)
Proof
  rw[arrf_def, pe_def] >> imp_res_tac good_not_num >> fs[good_name_def] >> imp_res_tac not_kw >> fs[tysf_def] >> simp (RA @ [Once pGTy]) >>
  Cases_on `rest` >> fs[nolt_def] >> Cases_on `h` >> fs[]
QED

Theorem c_TVar:
  arrf (TVar v)
Proof
  rw[arrf_def, pe_def] >> simp (RA @ [Once pGTy])
QED

Theorem c_TFun:
  tysf ts /\ tyf r ==> tyf (TFun ts r)
Proof
  rw[tyf_def, pe_def] >> fs[tysf_def] >> simp (RA @ [Once pGTy, is_tfun_def])
QED

Theorem c_TTuple:
  2 <= LENGTH ts /\ tysf ts ==> arrf (TTuple ts)
Proof
  rw[arrf_def, pe_def] >> fs[tysf_def] >> simp (RA @ [Once pGTy]) >> Cases_on `ts` >> fs[] >> Cases_on `t` >> fs[is_tfun_def]
QED

Theorem c_TArray:
  arrf t /\ wf_e e /\ full e ==> arrf (TArray t e)
Proof
  rw[arrf_def, pe_def] >> simp RA >> fs[nolt_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGArrays)) >> simp[] >>
  fs[full_def] >> simp[stops_def, cont_def]
QED

(* ---- Lists ---- *)

Theorem l_tys_nil:
  tysf []
Proof
  rw[tysf_def, pe_def] >> simp[pGTys]
QED

Theorem l_tys_cons:
  wf_ty t /\ tyf t /\ tysf ts ==> tysf (t :: ts)
Proof
  rw[tysf_def, pe_def] >> fs[tyf_def] >> Cases_on `ts = []` >> fs[] >>
  simp (RA @ [pGTys, t_first]) >> simp (RA @ [Once pGTys1, t_first, tstop_def])
QED

Theorem l_es_nil:
  esf []
Proof
  rw[esf_def, pe_def] >> simp[pGEs]
QED

Theorem l_es_cons:
  wf_e e /\ full e /\ esf es ==> esf (e :: es)
Proof
  rw[esf_def, pe_def] >> fs[full_def] >> Cases_on `es = []` >> fs[] >>
  simp (RA @ [pGEs, e_first]) >> simp (RA @ [Once pGEs1, e_first, stops_def, cont_def])
QED

Theorem l_fields_nil:
  fieldsf []
Proof
  rw[fieldsf_def]
QED

Theorem l_fields_cons:
  good_name f /\ wf_e v /\ full v /\ fieldsf fs ==> fieldsf ((f, v) :: fs)
Proof
  rw[fieldsf_def, pe_def, good_name_def] >> fs[full_def] >> Cases_on `fs = []` >> fs[] >>
  simp (RA @ [Once pGFields1, e_first, stops_def, cont_def])
QED

Theorem l_arms_nil:
  armsf []
Proof
  rw[armsf_def]
QED

Theorem l_arms_cons:
  wf_pat p /\ wf_e v /\ full v /\ armsf arms ==> armsf ((p, v) :: arms)
Proof
  rw[armsf_def, pe_def] >> fs[full_def] >> Cases_on `arms = []` >> fs[] >>
  simp (RA @ [Once pGArms1, e_first, pat_rt1, pstop_def, pat_first, stops_def, cont_def])
QED

Theorem l_binds_nil:
  bindsf []
Proof
  rw[bindsf_def, pe_def] >> simp[pGLBinds]
QED

Theorem l_binds_cons:
  wf_ty t /\ good_name x /\ tyf t /\ bindsf bs ==> bindsf ((t, x) :: bs)
Proof
  rw[bindsf_def, pe_def, good_name_def] >> fs[tyf_def] >> Cases_on `bs = []` >> fs[] >>
  drule t_first >> disch_then (qspec_then `[]` strip_assume_tac) >>
  simp (RA @ [Once pGBinds, pGLBinds, Once pGLBinds1, t_first, tstop_def])
QED

(* ---- The induction ---- *)

Theorem combine_e:
  wf_e e /\ coref e /\ (prec e = 9 ==> postf e) /\ (prec e = 7 ==> prodf e) /\ (prec e = 6 ==> sumf e) ==>
  full e /\ postf e /\ prodf e /\ sumf e
Proof
  strip_tac >> drule_all from_core >> metis_tac[]
QED

val case_tacs = [
  conj_tac >> TRY (irule arr_tyf) >> irule c_TCon >> simp[],
  conj_tac >> TRY (irule arr_tyf) >> irule c_TNum >> simp[],
  conj_tac >> TRY (irule arr_tyf) >> rw[] >> fs[] >> FIRST [irule c_TNum >> simp[] >> NO_TAC, irule c_TCon >> simp[]],
  conj_tac >> TRY (irule arr_tyf) >> simp[c_TVar],
  irule c_TFun >> simp[],
  conj_tac >> TRY (irule arr_tyf) >> irule c_TTuple >> simp[],
  conj_tac >> TRY (irule arr_tyf) >> irule c_TArray >> simp[],
  irule combine_e >> simp[wf_def, prec_def, c_Id, c_Num, c_Str, c_Bool],
  irule combine_e >> simp[wf_def, prec_def] >> qmatch_goalsub_abbrev_tac `coref ee` >>
    `postf ee` by (unabbrev_all_tac >> FIRST (map (fn th => irule th >> simp[] >> NO_TAC)
                                             [c_Call, c_Field, c_Index, c_With])) >>
    unabbrev_all_tac >> simp[post_core, prec_def],
  irule combine_e >> simp[wf_def, prec_def, c_Not, c_Neg, c_If, c_Match, c_Let, c_Tuple, c_ListLit, c_Quant,
                         c_Lambda, c_SetOf],
  irule combine_e >> fs[ops_def] >> rw[prec_def, bprec_def] >>
    FIRST [simp[wf_def, ops_def] >> NO_TAC,
           simp[c_implies, c_or, c_and] >> NO_TAC,
           irule c_bin5 >> simp[] >> NO_TAC,
           irule c_bin6 >> simp[] >> NO_TAC,
           irule c_bin7 >> simp[] >> NO_TAC,
           irule sum_core >> simp[prec_def, bprec_def] >> irule c_bin6 >> simp[] >> NO_TAC,
           irule prod_core >> simp[prec_def, bprec_def] >> irule c_bin7 >> simp[] >> NO_TAC],
  simp[l_binds_nil, l_fields_nil, l_arms_nil, l_tys_nil, l_es_nil],
  Cases_on `b` >> fs[wf_def] >> irule l_binds_cons >> fs[],
  Cases_on `f` >> fs[wf_def] >> irule l_fields_cons >> fs[],
  Cases_on `a` >> fs[wf_def] >> irule l_arms_cons >> fs[],
  irule l_tys_cons >> fs[],
  irule l_es_cons >> fs[],
  fs[]]

Theorem expr_rt:
  (!t. wf_ty t ==> tyf t /\ (~is_tfun t ==> arrf t)) /\
  (!e. wf_e e ==> full e /\ postf e /\ prodf e /\ sumf e) /\
  (!bs. wf_binds bs ==> bindsf bs) /\
  (!fs. wf_fields fs ==> fieldsf fs) /\
  (!b: ty # string. wf_ty (FST b) ==> tyf (FST b)) /\
  (!f: string # expr. wf_e (SND f) ==> full (SND f)) /\
  (!arms. wf_arms arms ==> armsf arms) /\
  (!a: pat # expr. wf_e (SND a) ==> full (SND a)) /\
  (!ts. wf_tys ts ==> tysf ts) /\
  (!es. wf_es es ==> esf es)
Proof
  ho_match_mp_tac ty_induction >> rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  fs[wf_def, is_tfun_def] >> rfs[] >>
  FIRST (map (fn t => t >> NO_TAC) case_tacs)
QED
