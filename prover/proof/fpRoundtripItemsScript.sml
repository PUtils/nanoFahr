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
  psarms m [] = [] /\ psarms m ((ps, b) :: arms) = ind m ++ pchoice ps ++ [sp; sy "=>"; sp] ++ pblock m b ++ [nl] ++ psarms m arms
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

(* The patterns of an arm, Halt | Li | Mov, read back as they were printed, up to the => after them. *)
Theorem pchoice_first:
  ps <> [] ==> sym "}" (toks (pchoice ps) ++ X) = NONE
Proof
  Cases_on `ps` >> rw[pchoice_def] >> simp (RA @ [pat_first])
QED

Theorem rpats_rt:
  !ps r. ps <> [] /\ EVERY wf_pat ps ==>
         rpats (toks (pchoice ps) ++ SYM "=>" :: r) = SOME (ps, SYM "=>" :: r)
Proof
  Induct >> simp[pchoice_def] >> rpt strip_tac >> simp[Once rpats_def] >> Cases_on `ps = []` >> fs[]
  >- simp (RA @ [rpat_rt, pstop_def, sym_def])
  >- (simp (RA @ [rpat_rt, pstop_def, sym_def]) >> `0 < LENGTH (toks (ppat h))` by simp[pat_first] >> simp[])
QED

Theorem sarms_cons:
  ps <> [] /\ EVERY wf_pat ps /\ blockf b /\ sarmsf arms ==> sarmsf ((ps, b) :: arms)
Proof
  rw[sarmsf_def, psarms_eq] >> fs (RA @ [blockf_def]) >> simp (RA @ [Once rst_def, pchoice_first]) >>
  simp (RA @ [rpats_rt]) >> simp (RA @ [toks_pblock])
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
  (!a: pat list # stmt list. wf_stmts (SND a) ==> blockf (SND a)) /\
  (!b: stmt list option. wf_else b ==> elsef b) /\
  (!ss. wf_stmts ss ==> stmtsf ss /\ blockf ss /\ single_if_f ss)
Proof
  ho_match_mp_tac stmt_induction >> rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  fs[wf_stmt_def] >> rfs[] >>
  FIRST (map (fn t => t >> NO_TAC) stmt_tacs)
QED

(* ---- Items ---- *)

val block_full = stmt_rt |> CONJUNCTS |> last

Theorem rblock_rt:
  wf_stmts b ==> rblock (toks (pblock n b) ++ rest) = SOME (b, rest)
Proof
  rw[rblock_def] >> `blockf b` by metis_tac[block_full] >> fs[blockf_def]
QED

Theorem rmods_rt:
  !ms Y. EVERY (\m. m = "read" \/ m = "write") ms /\ (case Y of ID k :: _ => k <> "read" /\ k <> "write" | _ => T) ==>
         rmods (MAP ID ms ++ Y) = (ms, Y)
Proof
  Induct >> rw[] >> simp[Once rmods_def] >> Cases_on `Y` >> simp[] >> Cases_on `h` >> fs[]
QED

Theorem rparam_rt:
  wf_param p /\ (?r. X = SYM "," :: r \/ X = SYM ")" :: r) ==> rparam (toks (pparam p) ++ X) = SOME (p, X)
Proof
  PairCases_on `p` >> rw[wf_param_def, pparam_def, rparam_def] >>
  `toks (FLAT (MAP (\m. [kw m; sp]) p0)) = MAP ID p0` by (Induct_on `p0` >> simp[]) >>
  `!Y. rmods (MAP ID p0 ++ (toks (pty p1) ++ Y)) = (p0, toks (pty p1) ++ Y)` by
    (gen_tac >> irule rmods_rt >> simp[] >> drule (CONJUNCT1 ty_first_kw) >> strip_tac >> simp[] >>
     Cases_on `x` >> fs[] >> strip_tac >> fs[is_kw_def, keywords_def]) >>
  fs (RA @ [good_name_def]) >> simp (RA @ [rty_rt, tstop_def])
QED

Theorem rparam_cases:
  wf_param p ==> rparam (toks (pparam p) ++ SYM "," :: r) = SOME (p, SYM "," :: r) /\
                 rparam (toks (pparam p) ++ SYM ")" :: r) = SOME (p, SYM ")" :: r) /\
                 0 < LENGTH (toks (pparam p))
Proof
  strip_tac >> rpt conj_tac >- simp[rparam_rt] >- simp[rparam_rt] >>
  PairCases_on `p` >> fs[wf_param_def, pparam_def] >> drule (CONJUNCT1 ty_first_kw) >> strip_tac >> simp[]
QED

Theorem rparams1_rt:
  !ps rest. ps <> [] /\ EVERY wf_param ps ==>
            rparams1 (toks (pcommas pparam ps) ++ SYM ")" :: rest) = SOME (ps, rest)
Proof
  Induct >> simp[pcommas_def] >> rpt strip_tac >> simp[Once rparams1_def] >> Cases_on `ps = []` >> fs[] >>
  imp_res_tac rparam_cases >> simp (RA @ [rparam_cases])
QED

Theorem rparams_rt:
  EVERY wf_param ps ==> rparams (SYM "(" :: (toks (pcommas pparam ps) ++ SYM ")" :: rest)) = SOME (ps, rest)
Proof
  rw[rparams_def] >> Cases_on `ps` >> fs[pcommas_def] >>
  `!Y. sym ")" (toks (pparam h) ++ Y) = NONE` by
    (PairCases_on `h` >> fs[wf_param_def, pparam_def] >> drule first_tok_ty >> strip_tac >>
     Cases_on `h0` >> fs[tfst_ok_def]) >>
  qspecl_then [`h :: t`, `rest`] mp_tac rparams1_rt >> simp[pcommas_def] >> simp RA
QED

Theorem rnames_rt:
  !ns rest. ns <> [] /\ EVERY good_name ns ==>
            rnames (toks (pcommas (\n. [kw n]) ns) ++ SYM ";" :: rest) = SOME (ns, SYM ";" :: rest)
Proof
  Induct >> rw[pcommas_def] >> simp[Once rnames_def] >> fs[good_name_def] >> Cases_on `ns = []` >> fs[]
QED

Definition reqtoks_def:
  reqtoks w es = FLAT (MAP (\e. ID w :: toks (pe 0 e)) es)
End

Theorem toks_preqs:
  !es. toks (preqs w es) = reqtoks w es
Proof
  Induct >> fs[preqs_def, reqtoks_def]
QED

Definition cstop_def:
  cstop X <=> case X of ID k :: _ => k = "requires" \/ k = "decreases" \/ k = "ensures" | SYM s :: _ => s = "{" | _ => F
End

Theorem rthm_reqs:
  !rs acc X. EVERY wf_e rs /\ cstop X ==> rthm acc NONE NONE (reqtoks "requires" rs ++ X) = rthm (acc ++ rs) NONE NONE X
Proof
  Induct >> rw[reqtoks_def] >> simp[Once rthm_def] >>
  `stops 1 F (reqtoks "requires" rs ++ X)` by
    (Cases_on `rs` >> simp[reqtoks_def, stops_def, cont_def] >> Cases_on `X` >> fs[cstop_def] >>
     Cases_on `h'` >> fs[stops_def, cont_def]) >>
  `cstop (reqtoks "requires" rs ++ X)` by (Cases_on `rs` >> fs[reqtoks_def, cstop_def]) >>
  fs[GSYM reqtoks_def] >> simp (RA @ [rexpr_rt]) >> fs[reqtoks_def] >> simp (RA @ [GSYM reqtoks_def])
QED

Theorem rfunc_reqs:
  !rs acc es X. EVERY wf_e rs /\ cstop X ==> rfunc acc es (reqtoks "requires" rs ++ X) = rfunc (acc ++ rs) es X
Proof
  Induct >> rw[reqtoks_def] >> simp[Once rfunc_def] >>
  `stops 1 F (reqtoks "requires" rs ++ X)` by
    (Cases_on `rs` >> simp[reqtoks_def, stops_def, cont_def] >> Cases_on `X` >> fs[cstop_def] >>
     Cases_on `h'` >> fs[stops_def, cont_def]) >>
  `cstop (reqtoks "requires" rs ++ X)` by (Cases_on `rs` >> fs[reqtoks_def, cstop_def]) >>
  fs[GSYM reqtoks_def] >> simp (RA @ [rexpr_rt]) >> fs[reqtoks_def] >> simp (RA @ [GSYM reqtoks_def])
QED

Theorem rfunc_ens:
  !es acc rs X. EVERY wf_e es /\ (?X'. X = SYM "{" :: X') ==>
                rfunc rs acc (reqtoks "ensures" es ++ X) = SOME ((rs, acc ++ es), X)
Proof
  Induct >> rw[reqtoks_def] >> simp[Once rfunc_def] >>
  `stops 1 F (reqtoks "ensures" es ++ SYM "{" :: X')` by
    (Cases_on `es` >> simp[reqtoks_def, stops_def, cont_def]) >>
  fs[GSYM reqtoks_def] >> simp (RA @ [rexpr_rt]) >> fs[reqtoks_def] >> simp (RA @ [GSYM reqtoks_def])
QED

Definition dtoks_def:
  dtoks d = case d of SOME x => ID "decreases" :: toks (pe 0 x) | NONE => []
End

Theorem rthm_rt:
  EVERY wf_e rs /\ (case d of SOME x => wf_e x | NONE => T) /\ wf_e e /\ (?X'. X = SYM "{" :: X') ==>
  rthm [] NONE NONE (reqtoks "requires" rs ++ (dtoks d ++ ID "ensures" :: (toks (pe 0 e) ++ X))) =
  SOME ((rs, d, SOME e), X)
Proof
  rw[] >>
  `cstop (dtoks d ++ ID "ensures" :: (toks (pe 0 e) ++ SYM "{" :: X'))` by
    (Cases_on `d` >> simp[dtoks_def, cstop_def]) >>
  simp (RA @ [rthm_reqs]) >> Cases_on `d` >> fs[dtoks_def] >> simp[Once rthm_def]
  >- (simp (RA @ [rexpr_rt, stops_def, cont_def]) >> simp[Once rthm_def])
  >- (simp (RA @ [rexpr_rt, stops_def, cont_def]) >> simp[Once rthm_def] >>
      simp (RA @ [rexpr_rt, stops_def, cont_def]) >> simp[Once rthm_def])
QED

Definition rfuncbody_def:
  rfuncbody ts =
    case rty ts of
      SOME (t, r) =>
        (case name r of
           SOME (x, r1) =>
             (case rparams r1 of
                SOME (ps, r2) =>
                  (case rfunc [] [] r2 of
                     SOME ((rs, es), r3) =>
                       (case rblock r3 of SOME (b, r4) => SOME (Func x t ps rs es b, r4) | NONE => NONE)
                   | NONE => NONE)
              | NONE => NONE)
         | NONE => NONE)
    | NONE => NONE
End

Theorem rbody_func:
  (case ts of ID k :: _ => k = "fn" \/ ~is_kw k | _ => T) ==> rbody ts = rfuncbody ts
Proof
  simp[rbody_def, rfuncbody_def] >> Cases_on `ts` >> simp[] >> Cases_on `h` >> simp[] >> rw[] >>
  imp_res_tac not_kw >> fs[]
QED

Theorem rsfields_rt:
  !fs rest. EVERY (\(t, f). wf_ty t /\ good_name f) fs ==>
    rsfields (toks (FLAT (MAP (\(t, f). Ws "    " :: (pty t ++ [sp; kw f; sy ";"; nl])) fs)) ++ SYM "}" :: rest) =
    SOME (fs, rest)
Proof
  Induct >> simp[Once rsfields_def] >> PairCases >> rw[] >>
  `!X. sym "}" (toks (pty h0) ++ X) = NONE` by
    (drule (CONJUNCT1 ty_first_kw) >> strip_tac >> simp[] >> Cases_on `x` >> fs[]) >>
  fs[good_name_def] >> simp (RA @ [rty_rt, tstop_def])
QED

Theorem rbody_rt:
  wf_body b ==> rbody (toks (pbody b) ++ rest) = SOME (b, rest)
Proof
  Cases_on `b` >> simp[wf_body_def, pbody_def] >> strip_tac >> simp RA
  >- ((* Import *) simp (RA @ [rbody_def, rnames_rt]))
  >- ((* Spec *) fs[good_name_def] >> simp (RA @ [rbody_def, rty_rt, tstop_def, rparams_rt, rblock_rt]))
  >- ((* Theorem *)
      fs[good_name_def] >> simp (RA @ [rbody_def, rparams_rt, toks_preqs]) >>
      `rthm [] NONE NONE (reqtoks "requires" l0 ++ (dtoks o' ++ ID "ensures" :: (toks (pe 0 e) ++
         (toks (pblock 0 l1) ++ rest)))) = SOME ((l0, o', SOME e), toks (pblock 0 l1) ++ rest)` by
        (irule rthm_rt >> simp[toks_pblock] >> Cases_on `o'` >> fs[]) >>
      Cases_on `o'` >> fs (RA @ [dtoks_def, reqtoks_def, rblock_rt]))
  >- ((* Example *) simp (RA @ [rbody_def, rblock_rt]))
  >- ((* Func *)
      `rbody (toks (pty t) ++ ID s :: SYM "(" :: (toks (pcommas pparam l) ++ SYM ")" ::
         (reqtoks "requires" l0 ++ (reqtoks "ensures" l1 ++ (toks (pblock 0 l2) ++ rest))))) =
       rfuncbody (toks (pty t) ++ ID s :: SYM "(" :: (toks (pcommas pparam l) ++ SYM ")" ::
         (reqtoks "requires" l0 ++ (reqtoks "ensures" l1 ++ (toks (pblock 0 l2) ++ rest)))))` by
        (irule rbody_func >> drule (CONJUNCT1 ty_first_kw) >> strip_tac >> simp[] >> Cases_on `x` >> fs[]) >>
      fs (RA @ [good_name_def, toks_preqs]) >>
      `cstop (reqtoks "ensures" l1 ++ (toks (pblock 0 l2) ++ rest))` by
        (Cases_on `l1` >> simp[reqtoks_def, cstop_def, toks_pblock]) >>
      simp (RA @ [rfuncbody_def, rty_rt, tstop_def, rparams_rt, rfunc_reqs, toks_preqs]) >>
      `rfunc l0 [] (reqtoks "ensures" l1 ++ (toks (pblock 0 l2) ++ rest)) = SOME ((l0, l1), toks (pblock 0 l2) ++ rest)` by
        (qspecl_then [`l1`, `[]`, `l0`, `toks (pblock 0 l2) ++ rest`] mp_tac rfunc_ens >>
         impl_tac >- simp[toks_pblock] >> simp[]) >>
      simp (RA @ [rblock_rt]))
  >- ((* Struct *)
      drule rsfields_rt >> disch_then (qspec_then `rest` assume_tac) >> fs[good_name_def] >> simp (RA @ [rbody_def]))
QED

(* ---- Files: comments ---- *)

Definition nc_def:
  nc t <=> ~is_cmt t
End

Theorem nc_o[simp]:
  ($~ o is_cmt) = nc
Proof
  simp[FUN_EQ_THM, nc_def]
QED

Theorem nc_simps[simp]:
  nc (ID s) /\ nc (SYM s) /\ nc (NUMT s) /\ nc (STR s) /\ nc (TYV s) /\ ~nc (CMT s)
Proof
  simp[nc_def, is_cmt_def]
QED

Theorem nc_pat:
  (!p. EVERY nc (toks (ppat p))) /\ (!ps. EVERY nc (toks (ppats ps)))
Proof
  ho_match_mp_tac pat_induction >> rw[ppat_def]
QED

Theorem nc_e:
  (!t. EVERY nc (toks (pty t))) /\ (!e k. EVERY nc (toks (pe k e))) /\
  (!bs. EVERY nc (toks (pbinds bs))) /\ (!fs. EVERY nc (toks (pfields fs))) /\
  (!b: ty # string. EVERY nc (toks (pty (FST b)))) /\ (!f: string # expr. EVERY nc (toks (pe 0 (SND f)))) /\
  (!arms. EVERY nc (toks (parms arms))) /\ (!a: pat # expr. EVERY nc (toks (pe 0 (SND a)))) /\
  (!ts. EVERY nc (toks (ptys ts))) /\ (!es. EVERY nc (toks (pes es)))
Proof
  ho_match_mp_tac ty_induction >> rw[pe_def, nc_pat] >> rw[optok_def] >>
  TRY (qmatch_goalsub_rename_tac `pbinds (pp :: _)` >> Cases_on `pp`) >>
  TRY (qmatch_goalsub_rename_tac `pfields (pp :: _)` >> Cases_on `pp`) >>
  TRY (qmatch_goalsub_rename_tac `parms (pp :: _)` >> Cases_on `pp`) >>
  fs[pe_def, nc_pat] >> rw[]
QED

Theorem nc_es[simp]:
  EVERY nc (toks (pty t)) /\ EVERY nc (toks (pe k e)) /\ EVERY nc (toks (pes es)) /\ EVERY nc (toks (ppat p))
Proof
  simp[nc_e, nc_pat]
QED

Theorem nc_comma:
  (!x. EVERY nc (toks (f x))) ==> !xs. EVERY nc (toks (pcommas f xs))
Proof
  strip_tac >> Induct >> rw[pcommas_def]
QED

Theorem nc_reason[simp]:
  EVERY nc (toks (preason r)) /\ EVERY nc (toks (pby rs)) /\ EVERY nc (toks (pcommas preason rs))
Proof
  `!r. EVERY nc (toks (preason r))` by (Cases >> rw[preason_def]) >>
  simp[pby_def, nc_comma] >> rw[nc_comma]
QED

Theorem nc_simple[simp]:
  EVERY nc (toks (psimple s)) /\ EVERY nc (toks (ploopspec n l))
Proof
  conj_tac >- (Cases_on `s` >> rw[psimple_def]) >>
  Cases_on `l` >> rw[ploopspec_def] >- (Induct_on `q` >> rw[]) >> CASE_TAC >> rw[] >> Induct_on `q` >> rw[]
QED

Theorem nc_pchoice[simp]:
  !ps. EVERY nc (toks (pchoice ps))
Proof
  Induct >> rw[pchoice_def, nc_pat]
QED

Theorem nc_stmt:
  (!s n. EVERY nc (toks (praw n s))) /\ (!arms m. EVERY nc (toks (psarms m arms))) /\
  (!a: pat list # stmt list. !n. EVERY nc (toks (pblock n (SND a)))) /\ (!b n. EVERY nc (toks (pelse n b))) /\
  (!ss. (!m. EVERY nc (toks (pstmts m ss))) /\ (!n. EVERY nc (toks (pblock n ss))) /\
        (!n. EVERY nc (toks (pelse1 n ss))))
Proof
  ho_match_mp_tac stmt_induction >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  TRY (qmatch_goalsub_rename_tac `psarms m (pp :: _)` >> Cases_on `pp`) >>
  simp[Once praw_def, pblock_eq, pstmts_eq, pelse_eq, pelse1_eq, psarms_eq] >> rw[] >> fs[] >>
  TRY (fs[pblock_eq] >> NO_TAC) >>
  Cases_on `ss` >> fs[is_single_if_def] >> Cases_on `t` >> fs[is_single_if_def, pstmts_eq]
QED

Theorem nc_body:
  EVERY nc (toks (pbody b))
Proof
  `!ps. EVERY nc (toks (pcommas pparam ps))` by
    (irule nc_comma >> PairCases >> rw[pparam_def] >> Induct_on `x0` >> rw[]) >>
  `!w es. EVERY nc (toks (preqs w es))` by simp[toks_preqs, reqtoks_def, EVERY_FLAT, EVERY_MAP] >>
  `!ns. EVERY nc (toks (pcommas (\n. [kw n]) ns))` by (irule nc_comma >> rw[]) >>
  `!fs. EVERY nc (toks (FLAT (MAP (\(t, f). Ws "    " :: (pty t ++ [sp; kw f; sy ";"; nl])) fs)))` by
    (Induct >> simp[] >> PairCases >> simp[]) >>
  Cases_on `b` >> rw[pbody_def, nc_stmt] >> TRY CASE_TAC >> rw[]
QED

(* ---- Files ---- *)

Theorem body_nonempty:
  wf_body b ==> toks (pbody b) <> []
Proof
  Cases_on `b` >> rw[pbody_def, wf_body_def] >> drule first_tok_ty >> strip_tac >> simp[]
QED

Theorem drop_nc_app:
  !a b. EVERY nc a ==> drop_nc (LENGTH a) (a ++ b) = b
Proof
  Induct >> rw[drop_nc_def] >> fs[nc_def, arithmeticTheory.ADD1] >>
  `LENGTH a + 1 = SUC (LENGTH a)` by decide_tac >> simp[drop_nc_def]
QED

Theorem filter_nc_app:
  EVERY nc a ==> FILTER nc (a ++ b) = a ++ FILTER nc b
Proof
  rw[FILTER_APPEND_DISTRIB, FILTER_EQ_ID]
QED

Theorem toks_docs:
  !docs. toks (FLAT (MAP (\d. [Tk (CMT d); nl]) docs)) = MAP CMT docs
Proof
  Induct >> simp[]
QED

Theorem file_rt:
  !f. wf_file f ==> rfile (toks (pfile f)) = SOME f
Proof
  Induct >- simp[pfile_def, Once rfile_def, takew_def, dropw_def] >>
  Cases >> rw[wf_file_def, wf_item_def] >> fs[GSYM wf_file_def] >>
  qabbrev_tac `R = toks (pbody b) ++ toks (pfile f)` >>
  `toks (pfile (Item l b :: f)) = MAP CMT l ++ R` by
    (unabbrev_all_tac >> Cases_on `f` >> simp[pfile_def, pitem_def, toks_docs]) >>
  `EVERY nc (toks (pbody b))` by simp[nc_body] >>
  `takew is_cmt (MAP CMT l ++ R) = MAP CMT l /\ dropw is_cmt (MAP CMT l ++ R) = R` by
    (irule tw >> unabbrev_all_tac >> simp[EVERY_MAP, is_cmt_def] >> drule body_nonempty >>
     Cases_on `toks (pbody b)` >> fs[nc_def]) >>
  `R <> []` by (simp[Abbr`R`] >> metis_tac[body_nonempty]) >>
  `FILTER nc R = toks (pbody b) ++ FILTER nc (toks (pfile f))` by simp[Abbr`R`, filter_nc_app] >>
  `rbody (toks (pbody b) ++ FILTER nc (toks (pfile f))) = SOME (b, FILTER nc (toks (pfile f)))` by
    simp[rbody_rt] >>
  `drop_nc (LENGTH (toks (pbody b))) R = toks (pfile f)` by simp[Abbr`R`, drop_nc_app] >>
  simp[Once rfile_def] >> simp[MAP_MAP_o, combinTheory.o_DEF, cmt_text_def] >>
  unabbrev_all_tac >> drule body_nonempty >> Cases_on `toks (pbody b)` >> simp[]
QED
