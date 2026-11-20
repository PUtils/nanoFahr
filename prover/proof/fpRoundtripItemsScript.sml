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
