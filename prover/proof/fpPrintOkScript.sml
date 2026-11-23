(* What the printer prints lexes back as its tokens: no two tokens it puts next to each other run together. *)
Theory fpPrintOk
Ancestors
  fpAst fpLex fpParse fpParseItems fpRoundtrip fpRoundtripItems string list rich_list

(* ---- Joining pieces ---- *)

Definition jn_def:
  jn A B <=> (A <> [] /\ B <> [] ==> case LAST A of Tk t => stops_after t (HD (render [HD B])) | Ws w => T)
End

Theorem ok_app:
  !A B. ok (A ++ B) <=> ok A /\ ok B /\ jn A B
Proof
  Induct >> simp[ok_def, jn_def] >> Cases >> simp[ok_def] >> rpt gen_tac >>
  Cases_on `A` >> Cases_on `B` >> simp[ok_def, jn_def] >> metis_tac[]
QED

Theorem last_app[simp]:
  LAST (A ++ B) = if B = [] then LAST A else LAST B
Proof
  rw[] >> Cases_on `B` >> fs[LAST_APPEND_CONS]
QED

Theorem last_cons[simp]:
  LAST (x :: y) = if y = [] then x else LAST y
Proof
  Cases_on `y` >> rw[]
QED

Theorem hd_app[simp]:
  HD (A ++ B) = if A = [] then HD B else HD A
Proof
  Cases_on `A` >> rw[]
QED

Theorem render1[simp]:
  render [Tk t] = text t /\ render [Ws w] = w
Proof
  simp[render_def]
QED

Theorem chars[simp]:
  isSpace #" " /\ isSpace #"\n" /\ isDigit #"1"
Proof
  EVAL_TAC
QED

(* Tokens after which any character may follow. *)
Theorem sa_left:
  MEM s ["("; ")"; "["; "]"; "{"; "}"; ","; ";"; "."; ":"; "|"; "*"; "%";
         "=>"; "->"; "=="; "!="; "<="; ">="; "++"; "--"; "+="; "-="] ==> (stops_after (SYM s) c <=> T)
Proof
  rw[stops_after_def, sym2_def] >> rw[]
QED

Definition safe_def:
  safe c <=> MEM c "()[]{},;.: \n<"
End

(* Characters before which any token but a comment may end. *)
Theorem sa_safe:
  valid_tok t /\ nc t /\ safe c ==> stops_after t c
Proof
  Cases_on `t` >> rw[safe_def, stops_after_def, valid_tok_def, nc_def, is_cmt_def, is_id_char_def, isAlphaNum_def,
                     isAlpha_def, isLower_def, isUpper_def, isDigit_def] >> fs[] >>
  imp_res_tac sym_chars >> Cases_on `s` >> fs[sym2_def] >> rw[] >> fs[]
QED

Theorem ok_mem:
  !A t. ok A /\ MEM (Tk t) A ==> valid_tok t
Proof
  Induct >> simp[] >> Cases >> rw[ok_def] >> fs[]
QED

Theorem nc_mem:
  !A t. EVERY nc (toks A) /\ MEM (Tk t) A ==> nc t
Proof
  Induct >> simp[] >> Cases >> rw[] >> fs[]
QED

Theorem last_safe:
  ok A /\ EVERY nc (toks A) /\ safe c ==> (A <> [] ==> case LAST A of Tk t => stops_after t c | Ws w => T)
Proof
  rw[] >> Cases_on `LAST A` >> simp[] >> irule sa_safe >> simp[] >>
  `MEM (LAST A) A` by metis_tac[MEM_LAST_NOT_NIL] >> metis_tac[ok_mem, nc_mem]
QED

Theorem safe_chars[simp]:
  safe #"(" /\ safe #")" /\ safe #"[" /\ safe #"]" /\ safe #"{" /\ safe #"}" /\ safe #"," /\ safe #";" /\
  safe #"." /\ safe #" " /\ safe #"\n" /\ safe #"<"
Proof
  EVAL_TAC
QED

Theorem valid_id_nopr:
  s <> "" /\ is_id_start (HD s) /\ EVERY is_id_char (TL s) ==> valid_id s
Proof
  rw[valid_id_ex] >> Cases_on `s` >> fs[] >> qexists_tac `t` >> qexists_tac `[]` >> simp[]
QED

Theorem kw_valid[simp]:
  MEM k ("_" :: keywords) ==> valid_tok (ID k)
Proof
  simp[valid_tok_def] >> rw[keywords_def] >> irule valid_id_nopr >> EVAL_TAC
QED

Theorem name_valid[simp]:
  good_name x ==> valid_tok (ID x)
Proof
  simp[good_name_def, valid_tok_def]
QED

Definition fst_okl_def:
  fst_okl k A <=> ?x r. A = Tk x :: r /\ fst_ok k x
End

Definition tfst_okl_def:
  tfst_okl A <=> ?x r. A = Tk x :: r /\ tfst_ok x
End

Definition tlast_ok_def:
  tlast_ok y <=> (?s. y = ID s) \/ (?v. y = TYV v) \/ (?n. y = NUMT n) \/ y = SYM ">" \/ y = SYM ")" \/ y = SYM "]"
End

Definition tlast_okl_def:
  tlast_okl A <=> A <> [] /\ ?y. LAST A = Tk y /\ tlast_ok y
End

Theorem id_start_not:
  is_id_start c ==> c <> #">" /\ c <> #"-" /\ c <> #"=" /\ c <> #"'" /\ ~isDigit c
Proof
  rw[is_id_start_def, isAlpha_def, isLower_def, isUpper_def, isDigit_def] >> CCONTR_TAC >> fs[] >> rfs[]
QED

Theorem digit_not:
  isDigit c ==> c <> #">" /\ c <> #"-" /\ c <> #"="
Proof
  rw[isDigit_def] >> CCONTR_TAC >> fs[] >> rfs[]
QED

Theorem neg_jn:
  ok B /\ fst_okl 9 B ==> stops_after (SYM "-") (HD (render [HD B]))
Proof
  rw[fst_okl_def, fst_ok_def] >> fs[ok_def, valid_tok_def, valid_id_ex, valid_num_def, stops_after_def, sym2_def, text_def] >>
  TRY (imp_res_tac id_start_not >> simp[] >> NO_TAC) >>
  Cases_on `n` >> fs[] >> imp_res_tac digit_not >> simp[]
QED

Theorem lt_jn:
  ok B /\ tfst_okl B ==> stops_after (SYM "<") (HD (render [HD B]))
Proof
  rw[tfst_okl_def, tfst_ok_def] >> fs[ok_def, valid_tok_def, valid_id_ex, valid_tyv_ex, stops_after_def, sym2_def, text_def] >>
  TRY (imp_res_tac id_start_not >> simp[] >> NO_TAC) >>
  fs[valid_num_def] >> Cases_on `n` >> fs[] >> imp_res_tac digit_not >> simp[]
QED

Theorem gt_jn:
  tlast_okl A ==> case LAST A of Tk t => stops_after t #">" | Ws w => T
Proof
  rw[tlast_okl_def, tlast_ok_def] >> simp[stops_after_def, sym2_def] >> EVAL_TAC
QED

Definition lvlast_def:
  lvlast A <=> A <> [] /\ ?y. LAST A = Tk y /\ ((?s. y = ID s) \/ y = SYM "]")
End

Theorem incr_jn:
  lvlast A ==> (case LAST A of Tk t => stops_after t #"+" | Ws w => T) /\
               (case LAST A of Tk t => stops_after t #"-" | Ws w => T)
Proof
  rw[lvlast_def] >> simp[stops_after_def, sym2_def] >> EVAL_TAC
QED

Theorem ok_cons:
  ok (Tk t :: ps) = (valid_tok t /\ ok ps /\ (ps <> [] ==> stops_after t (HD (render [HD ps])))) /\
  ok (Ws w :: ps) = (w <> "" /\ EVERY isSpace w /\ ok ps) /\ ok [] = T
Proof
  Cases_on `ps` >> rw[ok_def] >> metis_tac[]
QED

Theorem valid_sym:
  valid_tok (SYM s) = (MEM s sym2 \/ MEM s sym1)
Proof
  simp[valid_tok_def]
QED

Theorem last_safe2:
  ok A /\ EVERY nc (toks A) /\ safe c /\ A <> [] ==> ((case LAST A of Tk t => stops_after t c | Ws w => T) <=> T)
Proof
  metis_tac[last_safe]
QED

Theorem sa_safe2:
  valid_tok t /\ nc t /\ safe c ==> (stops_after t c <=> T)
Proof
  metis_tac[sa_safe]
QED

val OKS = [sa_safe2, last_safe2, nc_pat, nc_e, ok_app, jn_def, ok_cons, text_def, sa_left, valid_sym, sym1_def, sym2_def, keywords_def]

Theorem ok_pat:
  (!p. wf_pat p ==> ok (ppat p)) /\ (!ps. wf_pats ps ==> ok (ppats ps))
Proof
  ho_match_mp_tac pat_induction >> rw[ppat_def, wf_pat_def] >> simp OKS >>
  fs[valid_tok_def, valid_num_def] >> rw[] >> simp OKS
QED

Theorem first_piece:
  (!t. wf_ty t ==> tfst_okl (pty t) /\ tlast_okl (pty t)) /\
  (!e. wf_e e ==> !k. fst_okl k (pe k e)) /\
  (!bs: (ty # string) list. T) /\ (!fs: (string # expr) list. T) /\ (!b: ty # string. T) /\
  (!f: string # expr. T) /\ (!arms: (pat # expr) list. T) /\ (!a: pat # expr. T) /\
  (!ts. wf_tys ts ==> ts <> [] ==> tfst_okl (ptys ts) /\ tlast_okl (ptys ts)) /\ (!es: expr list. T)
Proof
  ho_match_mp_tac ty_induction >>
  rw[pe_def, wf_def, fst_okl_def, tfst_okl_def, tlast_okl_def, tfst_ok_def, tlast_ok_def, paren_def] >>
  rpt IF_CASES_TAC >> fs[] >>
  TRY (simp[fst_ok_def] >> fs[good_name_def, is_kw_def, keywords_def] >> NO_TAC) >>
  TRY (Cases_on `l = []` >> fs[] >> NO_TAC) >>
  TRY (qmatch_goalsub_rename_tac `pe kk ee ++ _` >>
       qpat_x_assum `!k'. ?x r. pe k' ee = _ /\ _` (qspec_then `kk` strip_assume_tac) >>
       simp[] >> irule fst_ok_mono >> qexists_tac `kk` >> fs[] >> NO_TAC) >>
  TRY (qpat_x_assum `!k. ?x r. pe k e = _ /\ _` (qspec_then `lctx s` strip_assume_tac) >> simp[] >>
       irule fst_ok_mono >> qexists_tac `lctx s` >> simp[] >>
       metis_tac[bprec_lctx, arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.NOT_LESS] >> NO_TAC) >>
  Cases_on `ts = []` >> fs[]
QED

Theorem neg_jn2:
  ok B /\ fst_okl 9 B ==> (stops_after (SYM "-") (HD (render [HD B])) <=> T)
Proof
  metis_tac[neg_jn]
QED

Theorem lt_jn2:
  ok B /\ tfst_okl B ==> (stops_after (SYM "<") (HD (render [HD B])) <=> T)
Proof
  metis_tac[lt_jn]
QED

Theorem gt_jn2:
  tlast_okl A ==> ((case LAST A of Tk t => stops_after t #">" | Ws w => T) <=> T)
Proof
  metis_tac[gt_jn]
QED

Theorem okl_nonempty:
  (fst_okl k A ==> (A = [] <=> F)) /\ (tfst_okl A ==> (A = [] <=> F))
Proof
  rw[fst_okl_def, tfst_okl_def] >> simp[]
QED

Theorem valid_lits:
  (valid_num n ==> valid_tok (NUMT n)) /\ (valid_tyv v ==> valid_tok (TYV v)) /\ (valid_str x ==> valid_tok (STR x))
Proof
  simp[valid_tok_def]
QED

Theorem optok_valid:
  MEM op ops ==> valid_tok (optok op) /\ nc (optok op)
Proof
  rw[ops_def] >> simp[optok_def, nc_def, is_cmt_def, valid_sym, sym1_def, sym2_def] >>
  irule kw_valid >> EVAL_TAC
QED

val fp = first_piece |> CONJUNCTS
val OKE = OKS @ [neg_jn2, lt_jn2, gt_jn2, el 1 fp, el 2 fp, el 9 fp, ok_pat, optok_valid, valid_lits, nc_es, okl_nonempty]

Theorem ok_expr:
  (!t. wf_ty t ==> ok (pty t)) /\ (!e. wf_e e ==> !k. ok (pe k e)) /\
  (!bs. wf_binds bs ==> ok (pbinds bs)) /\ (!fs. wf_fields fs ==> ok (pfields fs)) /\
  (!b: ty # string. wf_ty (FST b) ==> ok (pty (FST b))) /\
  (!f: string # expr. wf_e (SND f) ==> !k. ok (pe k (SND f))) /\
  (!arms. wf_arms arms ==> ok (parms arms)) /\
  (!a: pat # expr. wf_e (SND a) ==> !k. ok (pe k (SND a))) /\
  (!ts. wf_tys ts ==> ok (ptys ts)) /\ (!es. wf_es es ==> ok (pes es))
Proof
  ho_match_mp_tac ty_induction >> rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  fs[wf_def] >> rfs[] >>
  TRY (qmatch_goalsub_rename_tac `pbinds (pp :: _)` >> Cases_on `pp`) >>
  TRY (qmatch_goalsub_rename_tac `pfields (pp :: _)` >> Cases_on `pp`) >>
  TRY (qmatch_goalsub_rename_tac `parms (pp :: _)` >> Cases_on `pp`) >>
  fs[wf_def] >> simp[pe_def, paren_def] >> rw[] >> simp OKE >> fs[wf_def] >> rw[] >> simp OKE
QED

(* ---- Statements, items, files ---- *)

Theorem pe_nonempty:
  (wf_e e ==> (pe k e = [] <=> F)) /\ (wf_ty t ==> (pty t = [] <=> F))
Proof
  rw[] >> imp_res_tac (el 2 fp) >> imp_res_tac (el 1 fp) >> fs[fst_okl_def, tfst_okl_def] >>
  first_x_assum (qspec_then `k` strip_assume_tac) >> fs[]
QED

val oe = ok_expr |> CONJUNCTS
val OKX = OKE @ [el 1 oe, el 2 oe, el 10 oe, nc_reason, nc_simple, pe_nonempty]

Theorem ok_commas:
  !xs. (!x. MEM x xs ==> ok (f x) /\ EVERY nc (toks (f x))) ==> ok (pcommas f xs)
Proof
  Induct >> rw[pcommas_def] >> simp OKX >> rw[] >> simp OKX
QED

Theorem ok_reason:
  wf_reason r ==> ok (preason r)
Proof
  Cases_on `r` >> rw[wf_reason_def, preason_def] >> simp OKX >> rw[] >> simp OKX
QED

Theorem ok_pby:
  EVERY wf_reason rs ==> ok (pby rs) /\ ok (pcommas preason rs)
Proof
  strip_tac >> `ok (pcommas preason rs)` by (irule ok_commas >> fs[EVERY_MEM, ok_reason]) >>
  rw[pby_def] >> simp OKX
QED

Theorem rep_space:
  n <> 0 ==> REPLICATE (4 * n) #" " <> "" /\ EVERY isSpace (REPLICATE (4 * n) #" ") /\
             HD (REPLICATE (4 * n) #" ") = #" "
Proof
  strip_tac >> `?m. 4 * n = SUC m` by (qexists_tac `4 * n - 1` >> decide_tac) >>
  simp[REPLICATE, rich_listTheory.EVERY_REPLICATE]
QED

Theorem ok_ind[simp]:
  ok (ind n)
Proof
  rw[ind_def] >> simp (OKX @ [rep_space])
QED

Theorem lv_last:
  is_lvalue l ==> lvlast (pe 0 l)
Proof
  Cases_on `l` >> rw[is_lvalue_def, lvlast_def, pe_def, paren_def]
QED

Theorem incr_jn2:
  lvlast A ==> ((case LAST A of Tk t => stops_after t #"+" | Ws w => T) <=> T) /\
               ((case LAST A of Tk t => stops_after t #"-" | Ws w => T) <=> T)
Proof
  metis_tac[incr_jn]
QED

Theorem ok_simple:
  wf_simple s ==> ok (psimple s)
Proof
  Cases_on `s` >> rw[wf_simple_def, psimple_def] >> imp_res_tac lv_last >> simp (OKX @ [incr_jn2]) >>
  fs[] >> simp (OKX @ [incr_jn2]) >> imp_res_tac ok_pby >> simp OKX >> rw[] >> simp OKX
QED

Theorem ok_invs:
  !q. EVERY wf_e q ==>
      ok (FLAT (MAP (\i. [nl] ++ ind m ++ [kw "invariant"; sp] ++ pe 0 i) q)) /\
      EVERY nc (toks (FLAT (MAP (\i. [nl] ++ ind m ++ [kw "invariant"; sp] ++ pe 0 i) q))) /\
      (q <> [] ==> HD (FLAT (MAP (\i. [nl] ++ ind m ++ [kw "invariant"; sp] ++ pe 0 i) q)) = nl)
Proof
  Induct >> simp[] >> rpt strip_tac >> fs (OKX @ [ind_def, rep_space]) >> rw[] >> fs (OKX @ [rep_space]) >>
  Cases_on `q` >> fs (OKX @ [rep_space])
QED

Theorem ok_loop:
  wf_loop l ==> ok (ploopspec n l)
Proof
  Cases_on `l` >> rw[wf_loop_def, ploopspec_def] >> drule (Q.GEN `m` ok_invs) >>
  disch_then (qspec_then `n + 1` strip_assume_tac) >>
  Cases_on `r` >> fs[] >> simp (OKX @ [ind_def, rep_space]) >> rw[] >> simp (OKX @ [rep_space])
QED

Theorem praw_nonempty:
  wf_stmt s ==> (praw n s = [] <=> F)
Proof
  strip_tac >> drule_then (qspec_then `n` strip_assume_tac) s_first >> CCONTR_TAC >> fs[]
QED

Theorem psimple_nonempty:
  wf_simple s ==> (psimple s = [] <=> F)
Proof
  Cases_on `s` >> rw[wf_simple_def, psimple_def] >> fs[pe_nonempty]
QED

Theorem pblock_last:
  LAST (pblock n ss) = sy "}" /\ (pblock n ss = [] <=> F)
Proof
  rw[pblock_eq]
QED

Theorem pstmts_last:
  ss <> [] ==> LAST (pstmts m ss) = nl /\ (pstmts m ss = [] <=> F)
Proof
  Induct_on `ss` >> rw[pstmts_eq] >> Cases_on `ss` >> fs[pstmts_eq]
QED

Theorem psarms_last:
  arms <> [] ==> LAST (psarms m arms) = nl /\ (psarms m arms = [] <=> F)
Proof
  Induct_on `arms` >> simp[] >> Cases >> rw[psarms_eq] >> Cases_on `arms` >> fs[psarms_eq] >>
  Cases_on `h` >> fs[psarms_eq]
QED

Theorem pby_hd:
  (pby rs = [] <=> rs = []) /\ (rs <> [] ==> HD (pby rs) = sp)
Proof
  rw[pby_def]
QED

(* The patterns of an arm, Halt | Li | Mov: a space on each side of every |. *)
Theorem ok_pchoice:
  !ps. EVERY wf_pat ps ==> ok (pchoice ps)
Proof
  Induct >> rw[pchoice_def] >> fs[ok_pat] >> simp OKX >> fs[ok_pat, nc_pat] >> rw[] >> simp OKX >> fs[ok_pat, nc_pat]
QED

val OKT = OKX @ [ok_pchoice, ok_pby, ok_simple, ok_loop, ok_ind, nc_stmt, praw_nonempty, psimple_nonempty, pblock_last,
                 pstmts_last, psarms_last, rep_space, ok_pat, nc_pat, ok_reason, pby_hd, ind_def]

Theorem ok_stmt:
  (!s. wf_stmt s ==> !n. ok (praw n s)) /\
  (!arms. wf_sarms arms ==> !m. ok (psarms m arms)) /\
  (!a: pat list # stmt list. wf_stmts (SND a) ==> (!n. ok (pblock n (SND a))) /\ !m. ok (pstmts m (SND a))) /\
  (!b. wf_else b ==> !n. ok (pelse n b)) /\
  (!ss. wf_stmts ss ==> (!m. ok (pstmts m ss)) /\ (!n. ok (pblock n ss)) /\ (!n. ok (pelse1 n ss)))
Proof
  ho_match_mp_tac stmt_induction >> rpt conj_tac >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  fs[wf_stmt_def] >> rfs[] >>
  TRY (qmatch_goalsub_rename_tac `psarms m (pp :: _)` >> Cases_on `pp` >> fs[wf_stmt_def]) >>
  TRY (Cases_on `ss` >> fs[is_single_if_def] >> Cases_on `t` >> fs[is_single_if_def, pstmts_eq, pelse1_eq] >>
       Cases_on `h` >> fs[is_single_if_def] >> fs OKT >> NO_TAC) >>
  fs[Once praw_def, pblock_eq, pelse_eq, pelse1_eq, psarms_eq, ind_def, is_single_if_def] >> fs[pstmts_eq] >>
  rw[] >> fs OKT >> rw[] >> fs OKT
QED

val OKB = OKT @ [el 5 (CONJUNCTS ok_stmt), el 1 (CONJUNCTS ok_stmt)]

Theorem ok_param:
  wf_param p ==> ok (pparam p) /\ EVERY nc (toks (pparam p))
Proof
  PairCases_on `p` >> rw[wf_param_def, pparam_def] >>
  `!ms. EVERY (\m. m = "read" \/ m = "write") ms ==>
        ok (FLAT (MAP (\m. [kw m; sp]) ms)) /\ EVERY nc (toks (FLAT (MAP (\m. [kw m; sp]) ms))) /\
        (FLAT (MAP (\m. [kw m; sp]) ms) = [] <=> ms = []) /\
        (ms <> [] ==> LAST (FLAT (MAP (\m. [kw m; sp]) ms)) = sp)` by
    (Induct >> rw[] >> fs OKT >> rw[] >> fs OKT >> Cases_on `ms` >> fs[]) >>
  fs[] >> simp OKT >> rw[] >> simp OKT
QED

Theorem ok_preqs:
  !es. EVERY wf_e es /\ MEM w ["requires"; "ensures"] ==>
       ok (preqs w es) /\ (preqs w es = [] <=> es = []) /\
       (es <> [] ==> HD (preqs w es) = Ws "    " /\ LAST (preqs w es) = nl)
Proof
  Induct >> rw[preqs_def] >> fs[GSYM preqs_def] >> simp OKT >> rw[] >> fs OKT >> Cases_on `es` >> fs[preqs_def]
QED

Theorem ok_sfields:
  !fs. EVERY (\(t, f). wf_ty t /\ good_name f) fs ==>
       ok (FLAT (MAP (\(t, f). Ws "    " :: (pty t ++ [sp; kw f; sy ";"; nl])) fs)) /\
       (fs <> [] ==> HD (FLAT (MAP (\(t, f). Ws "    " :: (pty t ++ [sp; kw f; sy ";"; nl])) fs)) = Ws "    " /\
                     LAST (FLAT (MAP (\(t, f). Ws "    " :: (pty t ++ [sp; kw f; sy ";"; nl])) fs)) = nl)
Proof
  Induct_on `fs` >> simp[] >> rpt strip_tac >> TRY (Cases_on `h`) >> fs[] >> TRY (Cases_on `fs`) >> fs[] >>
  TRY (Cases_on `h`) >> fs[] >> simp OKB >> rw[] >> fs OKB >> rw[] >> fs OKB
QED

Theorem ok_body:
  wf_body b ==> ok (pbody b) /\ (pbody b = [] <=> F) /\ LAST (pbody b) = nl
Proof
  `!ps. EVERY wf_param ps ==> ok (pcommas pparam ps) /\ EVERY nc (toks (pcommas pparam ps))` by
    (rw[] >- (irule ok_commas >> fs[EVERY_MEM, ok_param]) >> irule nc_comma >> rw[] >>
     PairCases_on `x` >> rw[pparam_def] >> Induct_on `x0` >> rw[]) >>
  `!ns. EVERY good_name ns ==> ok (pcommas (\n. [kw n]) ns) /\ EVERY nc (toks (pcommas (\n. [kw n]) ns))` by
    (rw[] >- (irule ok_commas >> fs[EVERY_MEM] >> simp OKB) >> irule nc_comma >> rw[]) >>
  `!w es. EVERY nc (toks (preqs w es))` by simp[toks_preqs, reqtoks_def, EVERY_FLAT, EVERY_MAP] >>
  Cases_on `b` >>
  TRY (rw[wf_body_def, pbody_def] >> drule ok_sfields >> strip_tac >> fs[] >> simp OKB >> rw[] >> fs OKB >> NO_TAC) >>
  rw[wf_body_def, pbody_def] >> TRY CASE_TAC >> fs[] >>
  imp_res_tac (Q.GEN `w` ok_preqs) >> fs[] >> simp (OKB @ [ok_preqs]) >> rw[] >> fs (OKB @ [ok_preqs]) >>
  rw[] >> simp (OKB @ [ok_preqs])
QED

Theorem ok_item:
  wf_item i ==> ok (pitem i) /\ (pitem i = [] <=> F) /\ LAST (pitem i) = nl
Proof
  Cases_on `i` >> rw[wf_item_def, pitem_def] >> drule ok_body >> strip_tac >>
  `!docs. EVERY (\d. ~MEM #"\n" d) docs ==>
          ok (FLAT (MAP (\d. [Tk (CMT d); nl]) docs)) /\
          (FLAT (MAP (\d. [Tk (CMT d); nl]) docs) = [] <=> docs = []) /\
          (docs <> [] ==> LAST (FLAT (MAP (\d. [Tk (CMT d); nl]) docs)) = nl)` by
    (Induct >> rw[] >> fs OKB >> rw[valid_tok_def, stops_after_def] >> fs OKB >> Cases_on `docs` >> fs[]) >>
  fs[] >> simp OKB >> rw[] >> fs OKB
QED

Theorem ok_file:
  !f. wf_file f ==> ok (pfile f)
Proof
  Induct >> simp[pfile_def, ok_cons, wf_file_def] >> rpt strip_tac >> fs[GSYM wf_file_def] >>
  drule ok_item >> strip_tac >> rw[] >> simp OKB
QED

(* ---- The round trip ---- *)

(* What you read is what is checked: the parser reads the printed text of any file the printer prints as that file. *)
Theorem parse_print:
  !f. wf_file f ==> parse_file (print_file f) = SOME f
Proof
  rw[parse_file_def, print_file_def] >> drule ok_file >> strip_tac >> drule lex_render >> simp[file_rt]
QED
