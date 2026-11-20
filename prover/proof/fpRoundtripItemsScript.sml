(* The round trip, continued: statements, items and files. *)
Theory fpRoundtripItems
Ancestors
  fpAst fpLex fpParse fpParseItems fpRoundtrip string list rich_list

val RA = [GSYM APPEND_ASSOC, Excl "APPEND_ASSOC"]

val expr_full = expr_rt |> CONJUNCTS |> el 2
val ty_full = expr_rt |> CONJUNCTS |> el 1
val es_full = expr_rt |> CONJUNCTS |> last
val pat_rt1 = CONJUNCT1 pat_rt

Theorem rexpr_rt:
  wf_e e /\ stops 1 F rest ==> rexpr (toks (pe 0 e) ++ rest) = SOME (e, rest)
Proof
  rw[rexpr_def] >> `full e` by metis_tac[expr_full] >> fs[full_def] >> simp[]
QED

Theorem rexprs_rt:
  wf_es es ==> rexprs ")" (toks (pes es) ++ SYM ")" :: rest) = SOME (es, rest)
Proof
  rw[rexprs_def] >> `esf es` by metis_tac[es_full] >> fs[esf_def]
QED

Theorem rty_rt:
  wf_ty t /\ tstop rest ==> rty (toks (pty t) ++ rest) = SOME (t, rest)
Proof
  rw[rty_def] >> `tyf t` by metis_tac[ty_full] >> fs[tyf_def]
QED

Theorem rpat_rt:
  wf_pat p /\ pstop rest ==> rpat (toks (ppat p) ++ rest) = SOME (p, rest)
Proof
  rw[rpat_def] >> simp[pat_rt1]
QED

(* ---- Reasons ---- *)

Definition rsep_def:
  rsep rest <=> case rest of SYM s :: _ => s = ";" \/ s = ")" | _ => F
End

Theorem rreason_rt:
  wf_reason r /\ (rsep rest \/ ?r'. rest = SYM "," :: r') ==> rreason (toks (preason r) ++ rest) = SOME (r, rest)
Proof
  Cases_on `r` >> simp[wf_reason_def, preason_def, rreason_def, good_name_def] >> strip_tac >> imp_res_tac not_kw >>
  gvs[] >> TRY (Cases_on `rest` >> fs[rsep_def] >> Cases_on `h` >> fs[]) >>
  simp (RA @ [rexpr_rt, rexprs_rt, stops_def, cont_def])
QED

Theorem rreasons_rt:
  !rs rest. rs <> [] /\ EVERY wf_reason rs /\ rsep rest ==>
            rreasons (toks (pcommas preason rs) ++ rest) = SOME (rs, rest)
Proof
  Induct >> simp[pcommas_def] >> rpt strip_tac >> simp[Once rreasons_def] >> Cases_on `rs = []` >> fs[]
  >- (simp[rreason_rt] >> Cases_on `rest` >> fs[rsep_def] >> Cases_on `h'` >> fs[])
  >- simp (RA @ [rreason_rt])
QED

Theorem ropt_by_rt:
  EVERY wf_reason rs /\ rsep rest ==> ropt_by (toks (pby rs) ++ rest) = SOME (rs, rest)
Proof
  rw[ropt_by_def, pby_def] >> simp (RA @ [rreasons_rt]) >> Cases_on `rest` >> fs[rsep_def] >> Cases_on `h` >> fs[]
QED

(* ---- Loops ---- *)

Definition lstop_def:
  lstop X <=> case X of ID k :: _ => k = "invariant" \/ k = "decreases" | SYM s :: _ => s = "{" | _ => F
End

Theorem toks_ind[simp]:
  toks (ind n) = []
Proof
  rw[ind_def]
QED

Definition invtoks_def:
  invtoks invs = FLAT (MAP (\i. ID "invariant" :: toks (pe 0 i)) invs)
End

Theorem toks_invs:
  !invs. toks (FLAT (MAP (\i. [nl] ++ ind m ++ [kw "invariant"; sp] ++ pe 0 i) invs)) = invtoks invs
Proof
  Induct >> fs[invtoks_def]
QED

Theorem toks_invs2:
  !invs. toks (FLAT (MAP (\i. nl :: (ind m ++ kw "invariant" :: sp :: pe 0 i)) invs)) = invtoks invs
Proof
  Induct >> fs[invtoks_def]
QED

Theorem rloop_invs:
  !invs acc dec X. EVERY wf_e invs /\ lstop X ==> rloop acc dec (invtoks invs ++ X) = rloop (acc ++ invs) dec X
Proof
  Induct >> rw[invtoks_def] >> simp[Once rloop_def] >>
  `stops 1 F (invtoks invs ++ X)` by
    (Cases_on `invs` >> simp[invtoks_def, stops_def, cont_def] >> Cases_on `X` >> fs[lstop_def] >>
     Cases_on `h'` >> fs[stops_def, cont_def]) >>
  fs[GSYM invtoks_def] >> simp (RA @ [rexpr_rt]) >> fs[invtoks_def] >> simp (RA @ [GSYM invtoks_def])
QED

Theorem rloop_rt:
  wf_loop l /\ (?X'. X = SYM "{" :: X') ==> rloop [] NONE (toks (ploopspec n l) ++ X) = SOME (l, X)
Proof
  Cases_on `l` >> rw[wf_loop_def, ploopspec_def, toks_invs] >>
  Cases_on `r` >> fs[] >> simp (RA @ [toks_invs2]) >>
  qmatch_goalsub_abbrev_tac `invtoks q ++ Y` >>
  `lstop Y` by (unabbrev_all_tac >> simp[lstop_def]) >>
  unabbrev_all_tac >> simp (RA @ [rloop_invs]) >> simp[Once rloop_def] >>
  simp (RA @ [rexpr_rt, stops_def, cont_def]) >> simp[Once rloop_def]
QED

(* ---- Simple statements ---- *)

(* A statement is read first as a declaration, type name = e. What may be assigned to is a name followed by fields and
   elements; read as a type, it is a type name and array sizes, ended by its first field or by the assignment. *)
Definition idx_only_def:
  idx_only (Id x) = T /\ idx_only (Index a i) = idx_only a /\ idx_only _ = F
End

Definition ty_of_def:
  ty_of (Id x) = TCon x [] /\ ty_of (Index a i) = TArray (ty_of a) i /\ ty_of _ = TVar ""
End

Theorem idx_ty:
  !l. idx_only l ==> wf_e l ==> !X. nolt X ==> parse GTy (toks (pe 9 l) ++ X) = parse (GArrays (ty_of l)) X
Proof
  recInduct (fetch "-" "idx_only_ind") >> rw[idx_only_def, ty_of_def, wf_def, pe_def, paren_def]
  >- (fs[good_name_def] >> imp_res_tac not_kw >> simp[Once pGTy] >> Cases_on `X` >> fs[nolt_def] >>
      Cases_on `h` >> fs[])
  >- (simp RA >> fs[nolt_def] >> CONV_TAC (LAND_CONV (REWR_CONV pGArrays)) >> simp[] >>
      `full i` by metis_tac[expr_full] >> fs[full_def] >> simp[stops_def, cont_def])
QED

Theorem lv_dot:
  !l. is_lvalue l ==> wf_e l /\ ~idx_only l ==> !X. nolt X ==>
      ?t m. parse GTy (toks (pe 9 l) ++ X) = SOME (RTy t, SYM "." :: m)
Proof
  recInduct (fetch "fpAst" "is_lvalue_ind") >> rpt conj_tac >> rpt gen_tac >>
  TRY (simp[is_lvalue_def, idx_only_def] >> NO_TAC) >>
  rpt strip_tac >> fs[is_lvalue_def, wf_def, idx_only_def] >> simp (RA @ [pe_def, paren_def]) >>
  TRY (first_x_assum (qspec_then `SYM "[" :: (toks (pe 0 i) ++ SYM "]" :: X)` mp_tac) >> simp[nolt_def] >> NO_TAC) >>
  Cases_on `idx_only r` >> fs[]
  >- (qspec_then `r` mp_tac idx_ty >> simp[] >> disch_then (qspec_then `SYM "." :: ID f :: X` mp_tac) >>
      simp[nolt_def, Once pGArrays])
  >- (first_x_assum (qspec_then `SYM "." :: ID f :: X` mp_tac) >> simp[nolt_def])
QED

Theorem lv_pe0:
  is_lvalue l ==> pe 0 l = pe 9 l
Proof
  Cases_on `l` >> rw[is_lvalue_def, pe_def, paren_def]
QED

Theorem lv_rdecl:
  is_lvalue l /\ wf_e l /\ MEM op ["="; "+="; "-="; "++"; "--"] ==> rdecl (toks (pe 0 l) ++ SYM op :: rest) = NONE
Proof
  strip_tac >> `op <> "<" /\ op <> "["` by (fs[] >> rw[] >> fs[]) >>
  simp[lv_pe0, rdecl_def, rty_def] >> Cases_on `idx_only l`
  >> TRY (qspec_then `l` mp_tac idx_ty >> simp[] >> disch_then (qspec_then `SYM op :: rest` mp_tac) >>
          simp[nolt_def, Once pGArrays] >> NO_TAC)
  >> qspec_then `l` mp_tac lv_dot >> simp[] >> disch_then (qspec_then `SYM op :: rest` mp_tac) >>
     simp[nolt_def] >> rw[] >> simp[]
QED

Definition ssep_def:
  ssep rest <=> ?r. rest = SYM ";" :: r \/ rest = SYM ")" :: r
End

Theorem stops_ssep:
  ssep rest ==> stops 1 F rest /\ rsep rest /\ tstop rest
Proof
  rw[ssep_def] >> simp[stops_def, cont_def, rsep_def, tstop_def]
QED

Theorem stops_by:
  ssep rest ==> stops 1 F (toks (pby rs) ++ rest)
Proof
  rw[pby_def, stops_ssep] >> simp[stops_def, cont_def]
QED

Theorem rs_decl:
  wf_ty t /\ good_name x /\ wf_e e /\ ssep rest ==> rsimple (toks (psimple (Decl t x e)) ++ rest) = SOME (Decl t x e, rest)
Proof
  strip_tac >> imp_res_tac stops_ssep >> simp[psimple_def, Once rsimple_def] >>
  simp (RA @ [rdecl_def, rty_rt, tstop_def]) >> fs[good_name_def] >> simp[rexpr_rt]
QED

Theorem rs_assign:
  is_lvalue l /\ wf_e l /\ MEM op ["="; "+="; "-="] /\ wf_e r /\ ssep rest ==>
  rsimple (toks (psimple (Assign l op r)) ++ rest) = SOME (Assign l op r, rest)
Proof
  strip_tac >> imp_res_tac stops_ssep >>
  `MEM op ["="; "+="; "-="; "++"; "--"]` by fs[] >>
  drule_all lv_rdecl >> disch_then (qspec_then `toks (pe 0 r) ++ rest` assume_tac) >>
  simp[psimple_def, Once rsimple_def] >> simp RA >>
  `rexpr (toks (pe 0 l) ++ SYM op :: (toks (pe 0 r) ++ rest)) = SOME (l, SYM op :: (toks (pe 0 r) ++ rest))` by
    (irule rexpr_rt >> conj_tac >- fs[] >> qpat_x_assum `MEM op ["="; "+="; "-="]` mp_tac >> rw[] >>
     simp[stops_def, cont_def]) >>
  simp[rexpr_rt] >> qpat_x_assum `MEM op ["="; "+="; "-="]` mp_tac >> rw[] >> simp[rexpr_rt]
QED

Theorem rs_incr:
  is_lvalue l /\ wf_e l /\ MEM op ["++"; "--"] /\ ssep rest ==>
  rsimple (toks (psimple (Incr l op)) ++ rest) = SOME (Incr l op, rest)
Proof
  strip_tac >> imp_res_tac stops_ssep >>
  `MEM op ["="; "+="; "-="; "++"; "--"]` by fs[] >>
  drule_all lv_rdecl >> disch_then (qspec_then `rest` assume_tac) >>
  simp[psimple_def, Once rsimple_def] >> simp RA >>
  `rexpr (toks (pe 0 l) ++ SYM op :: rest) = SOME (l, SYM op :: rest)` by
    (irule rexpr_rt >> conj_tac >- fs[] >> qpat_x_assum `MEM op ["++"; "--"]` mp_tac >> rw[] >>
     simp[stops_def, cont_def]) >>
  simp[] >> qpat_x_assum `MEM op ["++"; "--"]` mp_tac >> rw[] >> simp[]
QED

Theorem rs_calls:
  good_name f /\ wf_es args /\ EVERY wf_reason rs /\ ssep rest ==>
  rsimple (toks (psimple (CallS f args rs)) ++ rest) = SOME (CallS f args rs, rest)
Proof
  strip_tac >> imp_res_tac stops_ssep >> fs[good_name_def] >> imp_res_tac not_kw >>
  `rexpr (toks (pe 0 (Call (Id f) args)) ++ (toks (pby rs) ++ rest)) = SOME (Call (Id f) args, toks (pby rs) ++ rest)` by
    (irule rexpr_rt >> simp[wf_def, good_name_def, stops_by]) >>
  `ropt_by (toks (pby rs) ++ rest) = SOME (rs, rest)` by simp[ropt_by_rt] >>
  fs (RA @ [pe_def, paren_def]) >>
  simp (RA @ [psimple_def, Once rsimple_def, rdecl_def, rty_def, Once pGTy]) >> simp[Once pGArrays] >>
  Cases_on `rs` >> fs[pby_def] >> fs[ssep_def]
QED

Theorem rsimple_rt:
  wf_simple s /\ ssep rest ==> rsimple (toks (psimple s) ++ rest) = SOME (s, rest)
Proof
  Cases_on `s` >> simp[wf_simple_def] >> strip_tac >> simp[rs_decl, rs_assign, rs_incr, rs_calls]
QED

(* ---- Statements ---- *)

Definition noelse_def:
  noelse rest <=> case rest of ID k :: _ => k <> "else" | _ => T
End

Definition is_ifs_def:
  is_ifs (IfS c a b) = T /\ is_ifs _ = F
End

(* What follows the first block of an if. *)
Definition else_tail_def:
  else_tail ts =
    case kwd "else" ts of
      SOME r4 =>
        (case kwd "if" r4 of
           SOME _ => (case rst SIf r4 of SOME (RSt b, r5) => SOME (SOME [b], r5) | _ => NONE)
         | NONE => (case rst SBlock r4 of SOME (RSts b, r5) => SOME (SOME b, r5) | _ => NONE))
    | NONE => SOME (NONE, ts)
End

Theorem rst_SIf:
  rst SIf ts =
    case kwd "if" ts of
      SOME r =>
        (case sym "(" r of
           SOME r0 =>
             (case rexpr r0 of
                SOME (c, r1) =>
                  (case sym ")" r1 of
                     SOME r2 =>
                       if LENGTH r2 < LENGTH ts then
                         (case rst SBlock r2 of
                            SOME (RSts a, r3) =>
                              if LENGTH r3 < LENGTH ts then
                                (case else_tail r3 of SOME (b, r5) => SOME (RSt (IfS c a b), r5) | NONE => NONE)
                              else NONE
                          | _ => NONE)
                       else NONE
                   | NONE => NONE)
              | NONE => NONE)
         | NONE => NONE)
    | NONE => NONE
Proof
  simp[Once rst_def, else_tail_def] >> rpt (CASE_TAC >> simp[])
QED

Definition stmtf_def:
  stmtf s <=>
    !n rest. noelse rest ==>
      rst SStmt (toks (praw n s) ++ rest) = SOME (RSt s, rest) /\
      (is_ifs s ==> rst SIf (toks (praw n s) ++ rest) = SOME (RSt s, rest))
End

Definition blockf_def:
  blockf ss <=> !n rest. rst SBlock (toks (pblock n ss) ++ rest) = SOME (RSts ss, rest)
End

Definition stmtsf_def:
  stmtsf ss <=> !m rest. rst SStmts (toks (pstmts m ss) ++ SYM "}" :: rest) = SOME (RSts ss, rest)
End

Definition single_if_f_def:
  single_if_f ss <=>
    !c a b. ss = [IfS c a b] ==>
      !n rest. noelse rest ==> rst SIf (toks (praw n (IfS c a b)) ++ rest) = SOME (RSt (IfS c a b), rest)
End

Definition elsef_def:
  elsef b <=> !n rest. noelse rest ==> else_tail (toks (pelse n b) ++ rest) = SOME (b, rest)
End

Definition sarmsf_def:
  sarmsf arms <=> !m rest. rst SArms (toks (psarms m arms) ++ SYM "}" :: rest) = SOME (RSArms arms, rest)
End

Theorem ty_first_kw:
  (!t. wf_ty t ==> ?x r. toks (pty t) = x :: r /\ x <> ID "else" /\ x <> SYM "}" /\
                         (!k. x = ID k ==> k = "fn" \/ ~is_kw k)) /\
  (!e: expr. T) /\ (!bs: (ty # string) list. T) /\ (!fs: (string # expr) list. T) /\ (!b: ty # string. T) /\
  (!f: string # expr. T) /\ (!arms: (pat # expr) list. T) /\ (!a: pat # expr. T) /\
  (!ts: ty list. T) /\ (!es: expr list. T)
Proof
  ho_match_mp_tac ty_induction >> rw[pe_def, wf_def] >> rpt IF_CASES_TAC >> fs[good_name_def] >>
  imp_res_tac not_kw >> fs[]
QED

Theorem lv_first:
  !l. is_lvalue l ==> wf_e l ==> ?x r. toks (pe 0 l) = ID x :: r /\ good_name x
Proof
  recInduct (fetch "fpAst" "is_lvalue_ind") >> rw[is_lvalue_def, wf_def, pe_def, paren_def] >>
  first_x_assum drule_all >> strip_tac >> rfs[lv_pe0] >> simp[]
QED

Theorem s_first:
  wf_stmt s ==> ?x r. toks (praw n s) = x :: r /\ x <> ID "else" /\ x <> SYM "}" /\
                      (!k. x = ID k /\ is_kw k ==>
                           MEM k ["have"; "by"; "contradiction"; "let"; "assert"; "return"; "if"; "match"; "while";
                                  "for"; "fn"])
Proof
  Cases_on `s` >> simp[Once praw_def, wf_stmt_def, wf_simple_def, psimple_def] >> strip_tac >>
  TRY (drule_all lv_first >> strip_tac >> fs[good_name_def] >> imp_res_tac not_kw >> simp[] >> NO_TAC) >>
  TRY (drule (CONJUNCT1 ty_first_kw) >> strip_tac >> simp[] >> rw[] >> fs[] >> NO_TAC) >>
  fs[good_name_def] >> imp_res_tac not_kw >> rw[] >> fs[]
QED

Theorem pblock_eq:
  pblock n ss = if ss = [] then [sy "{"; sp; sy "}"] else [sy "{"; nl] ++ pstmts (n + 1) ss ++ ind n ++ [sy "}"]
Proof
  simp[Once praw_def]
QED

Theorem pstmts_eq:
  pstmts m [] = [] /\ pstmts m (s :: ss) = ind m ++ praw m s ++ [nl] ++ pstmts m ss
Proof
  simp[Once praw_def] >> simp[Once praw_def]
QED

Theorem pelse_eq:
  pelse n NONE = [] /\ pelse n (SOME ss) = [sp; kw "else"; sp] ++ pelse1 n ss
Proof
  simp[Once praw_def] >> simp[Once praw_def]
QED

Theorem pelse1_eq:
  pelse1 n ss = if is_single_if ss then praw n (HD ss) else pblock n ss
Proof
  Cases_on `ss` >> simp[Once praw_def, is_single_if_def]
QED

Theorem psarms_eq:
  psarms m [] = [] /\ psarms m ((p, b) :: arms) = ind m ++ ppat p ++ [sp; sy "=>"; sp] ++ pblock m b ++ [nl] ++ psarms m arms
Proof
  simp[Once praw_def] >> simp[Once praw_def]
QED

Theorem toks_pblock:
  toks (pblock n ss) = SYM "{" :: (toks (pstmts (n + 1) ss) ++ [SYM "}"])
Proof
  rw[pblock_eq, pstmts_eq]
QED

Theorem s_first2:
  wf_stmt s ==> sym "}" (toks (praw n s) ++ X) = NONE /\ 0 < LENGTH (toks (praw n s)) /\
                noelse (toks (praw n s) ++ X)
Proof
  strip_tac >> drule_then (qspec_then `n` strip_assume_tac) s_first >> simp[noelse_def] >> Cases_on `x` >> fs[]
QED

Theorem noelse_stmts:
  wf_stmts ss ==> noelse (toks (pstmts m ss) ++ SYM "}" :: rest)
Proof
  Cases_on `ss` >> simp[pstmts_eq, wf_stmt_def] >- simp[noelse_def] >> strip_tac >> simp RA >> metis_tac[s_first2]
QED

Theorem noelse_kwd:
  noelse rest ==> kwd "else" rest = NONE
Proof
  Cases_on `rest` >> simp[noelse_def] >> Cases_on `h` >> simp[]
QED

Theorem blk_stmts:
  stmtsf ss ==> blockf ss
Proof
  rw[blockf_def, toks_pblock] >> fs[stmtsf_def] >> simp (RA @ [Once rst_def])
QED

Theorem stmts_nil:
  stmtsf []
Proof
  rw[stmtsf_def, pstmts_eq] >> simp[Once rst_def]
QED

Theorem stmts_cons:
  wf_stmt s /\ stmtf s /\ wf_stmts ss /\ stmtsf ss ==> stmtsf (s :: ss)
Proof
  rw[stmtsf_def, pstmts_eq] >> simp (RA @ [Once rst_def, s_first2]) >>
  `noelse (toks (pstmts m ss) ++ SYM "}" :: rest)` by simp[noelse_stmts] >>
  fs (RA @ [stmtf_def]) >> simp (RA @ [s_first2])
QED

Theorem single_cons:
  stmtf s ==> single_if_f (s :: ss)
Proof
  rw[single_if_f_def] >> fs[stmtf_def, is_ifs_def]
QED

Theorem single_nil:
  single_if_f []
Proof
  rw[single_if_f_def]
QED

Theorem else_none:
  elsef NONE
Proof
  rw[elsef_def, pelse_eq, else_tail_def, noelse_kwd]
QED

Theorem else_some:
  wf_stmts ss /\ blockf ss /\ single_if_f ss ==> elsef (SOME ss)
Proof
  rw[elsef_def, pelse_eq, else_tail_def, pelse1_eq] >> fs[blockf_def, single_if_f_def] >>
  Cases_on `is_single_if ss` >> fs[toks_pblock]
  >- (Cases_on `ss` >> fs[is_single_if_def] >> Cases_on `h` >> Cases_on `t` >> fs[is_single_if_def] >>
      simp (RA @ [Once praw_def]))
QED

Theorem sarms_nil:
  sarmsf []
Proof
  rw[sarmsf_def, psarms_eq] >> simp[Once rst_def]
QED

Theorem sarms_cons:
  wf_pat p /\ blockf b /\ sarmsf arms ==> sarmsf ((p, b) :: arms)
Proof
  rw[sarmsf_def, psarms_eq] >> fs (RA @ [blockf_def]) >> simp (RA @ [Once rst_def, pat_first]) >>
  simp (RA @ [rpat_rt, pstop_def]) >> simp (RA @ [toks_pblock])
QED

Theorem semi_ssep[simp]:
  ssep (SYM ";" :: r) /\ ssep (SYM ")" :: r)
Proof
  simp[ssep_def]
QED

fun stmt_tac ths =
  rw[stmtf_def, is_ifs_def] >> simp (RA @ [Once praw_def]) >> simp (RA @ [Once rst_def]) >>
  fs[good_name_def] >> imp_res_tac not_kw >>
  simp (RA @ [rexpr_rt, stops_by, ropt_by_rt, rreasons_rt, rsemi_def, stops_ssep, rsep_def] @ ths)

Theorem s_have:
  wf_e e /\ EVERY wf_reason rs ==> stmtf (Have e rs)
Proof
  stmt_tac []
QED

Theorem s_by:
  rs <> [] /\ EVERY wf_reason rs ==> stmtf (By rs)
Proof
  stmt_tac []
QED

Theorem s_contra:
  stmtf Contradiction
Proof
  stmt_tac []
QED

Theorem s_let:
  good_name x /\ wf_e e ==> stmtf (LetS x e)
Proof
  stmt_tac []
QED

Theorem s_assert:
  wf_e e ==> stmtf (Assert e)
Proof
  stmt_tac []
QED

Theorem s_return:
  wf_e e ==> stmtf (Return e)
Proof
  stmt_tac []
QED

Theorem s_if:
  wf_e c /\ blockf a /\ elsef b ==> stmtf (IfS c a b)
Proof
  rw[stmtf_def, is_ifs_def] >> simp (RA @ [Once praw_def]) >>
  `rst SIf (ID "if" :: SYM "(" :: (toks (pe 0 c) ++ SYM ")" :: (toks (pblock n a) ++ (toks (pelse n b) ++ rest)))) =
   SOME (RSt (IfS c a b), rest)` by
    (simp (RA @ [rst_SIf, rexpr_rt, stops_def, cont_def]) >> fs (RA @ [blockf_def, elsef_def]) >>
     simp[toks_pblock]) >>
  simp (RA @ [Once rst_def])
QED

Theorem s_match:
  wf_e e /\ sarmsf arms ==> stmtf (MatchS e arms)
Proof
  rw[stmtf_def, is_ifs_def] >> simp (RA @ [Once praw_def]) >> simp (RA @ [Once rst_def]) >>
  fs (RA @ [sarmsf_def]) >> simp (RA @ [rexpr_rt, stops_def, cont_def])
QED

Theorem s_while:
  wf_e c /\ wf_loop l /\ blockf b ==> stmtf (While c l b)
Proof
  rw[stmtf_def, is_ifs_def] >> simp (RA @ [Once praw_def]) >> simp (RA @ [Once rst_def]) >>
  fs (RA @ [blockf_def]) >> simp (RA @ [rexpr_rt, stops_def, cont_def]) >>
  `rloop [] NONE (toks (ploopspec n l) ++ (toks (pblock n b) ++ rest)) = SOME (l, toks (pblock n b) ++ rest)` by
    (irule rloop_rt >> simp[toks_pblock]) >>
  simp[] >> simp[toks_pblock]
QED

Theorem s_for:
  wf_simple i /\ wf_e c /\ wf_simple x /\ wf_loop l /\ blockf b ==> stmtf (For i c x l b)
Proof
  rw[stmtf_def, is_ifs_def] >> simp (RA @ [Once praw_def]) >> simp (RA @ [Once rst_def]) >>
  fs (RA @ [blockf_def]) >> simp (RA @ [rsimple_rt, rexpr_rt, stops_def, cont_def]) >>
  `rloop [] NONE (toks (ploopspec n l) ++ (toks (pblock n b) ++ rest)) = SOME (l, toks (pblock n b) ++ rest)` by
    (irule rloop_rt >> simp[toks_pblock]) >>
  simp[] >> simp[toks_pblock]
QED

Theorem sstmt_dispatch:
  (case ts of ID k :: _ => k = "fn" \/ ~is_kw k | _ => T) ==>
  rst SStmt ts = case rsimple_stmt ts of SOME (s, r1) => SOME (RSt s, r1) | NONE => NONE
Proof
  simp[Once rst_def] >> Cases_on `ts` >> simp[] >> Cases_on `h` >> simp[] >> rw[] >> imp_res_tac not_kw >> fs[]
QED

Theorem s_simple:
  wf_simple s /\ ~is_ifs s /\ (!n. praw n s = psimple s ++ [sy ";"]) /\
  (case toks (psimple s) of ID k :: _ => k = "fn" \/ ~is_kw k | _ => T) ==> stmtf s
Proof
  rw[stmtf_def] >> simp RA >>
  `rst SStmt (toks (psimple s) ++ SYM ";" :: rest) =
   case rsimple_stmt (toks (psimple s) ++ SYM ";" :: rest) of SOME (s, r1) => SOME (RSt s, r1) | NONE => NONE` by
    (irule sstmt_dispatch >> Cases_on `toks (psimple s)` >> fs[]) >>
  simp (RA @ [rsimple_stmt_def, rsimple_rt])
QED

Theorem s_simples:
  wf_simple s ==> stmtf s
Proof
  strip_tac >> irule s_simple >> Cases_on `s` >> fs[wf_simple_def, is_ifs_def] >> simp[Once praw_def] >>
  simp[psimple_def] >>
  FIRST [drule (CONJUNCT1 ty_first_kw) >> strip_tac >> simp[] >> Cases_on `x` >> fs[] >> NO_TAC,
         drule_all lv_first >> strip_tac >> fs[good_name_def] >> simp[] >> NO_TAC,
         fs[good_name_def] >> NO_TAC]
QED

val stmt_tacs = [
  simp[s_have, s_by, s_contra, s_let, s_assert, s_return, s_simples],
  irule s_if >> fs[],
  irule s_match >> fs[],
  irule s_while >> fs[],
  irule s_for >> fs[],
  simp[sarms_nil, else_none, stmts_nil, single_nil] >> irule blk_stmts >> simp[stmts_nil],
  simp[sarms_nil, else_none],
  Cases_on `a` >> fs[wf_stmt_def] >> irule sarms_cons >> fs[],
  irule else_some >> fs[],
  conj_asm1_tac >- (irule stmts_cons >> fs[]) >> conj_tac >- (irule blk_stmts >> fs[]) >> irule single_cons >> fs[],
  fs[]]

Theorem stmt_rt:
  (!s. wf_stmt s ==> stmtf s) /\
  (!arms. wf_sarms arms ==> sarmsf arms) /\
  (!a: pat # stmt list. wf_stmts (SND a) ==> blockf (SND a)) /\
  (!b: stmt list option. wf_else b ==> elsef b) /\
  (!ss. wf_stmts ss ==> stmtsf ss /\ blockf ss /\ single_if_f ss)
Proof
  ho_match_mp_tac stmt_induction >> rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  fs[wf_stmt_def] >> rfs[] >>
  FIRST (map (fn t => t >> NO_TAC) stmt_tacs)
QED
