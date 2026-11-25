(* The lexer, as fpSyntax.sml's `lex`, without line numbers; and the theorem that it reads printed pieces back as their tokens,
   when no two tokens printed next to each other would run together (`ok`). *)
Theory fpLex
Ancestors
  fpAst string list rich_list


Definition takew_def:
  takew P [] = [] /\
  takew P (c :: cs) = if P c then c :: takew P cs else []
End

Definition dropw_def:
  dropw P [] = [] /\
  dropw P (c :: cs) = if P c then dropw P cs else c :: cs
End

Theorem dropw_le:
  !P l. LENGTH (dropw P l) <= LENGTH l
Proof
  Induct_on `l` >> rw[dropw_def] >> first_x_assum (qspec_then `P` mp_tac) >> simp[]
QED

Theorem dropw_lt:
  !P l n. LENGTH l < n ==> LENGTH (dropw P l) < n
Proof
  metis_tac[dropw_le, arithmeticTheory.LESS_EQ_LESS_TRANS]
QED

Theorem dropw_cons_lt:
  !P l d r. dropw P l = d :: r ==> LENGTH r < LENGTH l
Proof
  rpt strip_tac >> qspecl_then [`P`, `l`] mp_tac dropw_le >> simp[]
QED

(* After a /*: what follows its */. *)
Definition close_def:
  close [] = NONE /\
  close [c] = NONE /\
  close (c :: d :: cs) = if c = #"*" /\ d = #"/" then SOME cs else close (d :: cs)
End

Theorem close_shorter:
  !l r. close l = SOME r ==> LENGTH r < LENGTH l
Proof
  recInduct (theorem "close_ind") >> rw[close_def] >> gvs[]
QED

Definition lex_def:
  lex [] = SOME [] /\
  lex (c :: cs) =
    if isSpace c then lex cs
    else if c = #"/" /\ cs <> [] /\ HD cs = #"/" then
      (let body = takew (\x. x <> #"\n") (TL cs) in
       let txt = (case body of #" " :: t => t | _ => body) in
         OPTION_MAP (CONS (CMT txt)) (lex (dropw (\x. x <> #"\n") (TL cs))))
    else if c = #"/" /\ cs <> [] /\ HD cs = #"*" then
      (case close (TL cs) of NONE => NONE | SOME r => lex r)
    else if is_id_start c then
      (let r1 = dropw is_id_char cs in
         OPTION_MAP (CONS (ID (c :: takew is_id_char cs ++ takew ($= #"'") r1))) (lex (dropw ($= #"'") r1)))
    else if c = #"'" /\ cs <> [] /\ is_id_start (HD cs) then
      OPTION_MAP (CONS (TYV (c :: takew is_id_char cs))) (lex (dropw is_id_char cs))
    else if c = #"\"" then
      (case dropw (\x. x <> #"\"" /\ x <> #"\n") cs of
         d :: r => if d = #"\"" then OPTION_MAP (CONS (STR (takew (\x. x <> #"\"" /\ x <> #"\n") cs))) (lex r) else NONE
       | [] => NONE)
    else if isDigit c then
      OPTION_MAP (CONS (NUMT (c :: takew isDigit cs))) (lex (dropw isDigit cs))
    else if cs <> [] /\ MEM [c; HD cs] sym2 then
      OPTION_MAP (CONS (SYM [c; HD cs])) (lex (TL cs))
    else if MEM [c] sym1 then
      OPTION_MAP (CONS (SYM [c])) (lex cs)
    else NONE
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> imp_res_tac close_shorter >> imp_res_tac dropw_cons_lt >>
  Cases_on `cs` >> fs[] >> simp[dropw_lt, dropw_def]
End

(* ---- When printed pieces read back ---- *)

Definition valid_tok_def:
  valid_tok (ID s) = valid_id s /\
  valid_tok (TYV s) = valid_tyv s /\
  valid_tok (NUMT s) = valid_num s /\
  valid_tok (STR s) = valid_str s /\
  valid_tok (SYM s) = (MEM s sym2 \/ MEM s sym1) /\
  valid_tok (CMT d) = ~MEM #"\n" d
End

(* The token t ends where it does when the next character is c. *)
Definition stops_after_def:
  stops_after (ID s) c = (~is_id_char c /\ c <> #"'") /\
  stops_after (TYV s) c = ~is_id_char c /\
  stops_after (NUMT s) c = ~isDigit c /\
  stops_after (STR s) c = T /\
  stops_after (SYM s) c = (LENGTH s = 2 \/ ~MEM [HD s; c] sym2 /\ ~(HD s = #"/" /\ (c = #"/" \/ c = #"*"))) /\
  stops_after (CMT d) c = (c = #"\n")
End

Definition ok_def:
  ok [] = T /\
  ok (Ws w :: ps) = (w <> "" /\ EVERY isSpace w /\ ok ps) /\
  ok (Tk t :: ps) = (valid_tok t /\ (case ps of [] => T | p :: _ => stops_after t (HD (render [p]))) /\ ok ps)
End

Theorem tw:
  !a P r. EVERY P a /\ (case r of [] => T | x :: _ => ~P x) ==> takew P (a ++ r) = a /\ dropw P (a ++ r) = r
Proof
  Induct >> simp[takew_def, dropw_def] >> rpt gen_tac >> Cases_on `r` >> simp[takew_def, dropw_def]
QED

Theorem lex_spaces:
  !w s. EVERY isSpace w ==> lex (w ++ s) = lex s
Proof
  Induct >> rw[lex_def]
QED

Theorem id_char_start:
  !c. is_id_start c ==> is_id_char c
Proof
  rw[is_id_start_def, is_id_char_def, isAlphaNum_def] >> simp[]
QED

Theorem quote_not_id:
  ~is_id_char #"'"
Proof
  EVAL_TAC
QED

Theorem not_space_id:
  !c. is_id_char c ==> ~isSpace c /\ c <> #"/" /\ c <> #"'"
Proof
  rw[is_id_char_def, isAlphaNum_def, isAlpha_def, isLower_def, isUpper_def, isDigit_def, isSpace_def] >>
  CCONTR_TAC >> fs[] >> rfs[]
QED

Theorem digit_facts:
  !c. isDigit c ==> ~isSpace c /\ c <> #"/" /\ c <> #"'" /\ ~is_id_start c /\ c <> #"\""
Proof
  rw[is_id_start_def, isAlpha_def, isLower_def, isUpper_def, isDigit_def, isSpace_def] >> CCONTR_TAC >> fs[] >> rfs[]
QED

Theorem sym_chars:
  !s. (MEM s sym2 \/ MEM s sym1) ==>
      s <> [] /\ ~isSpace (HD s) /\ ~is_id_start (HD s) /\ ~isDigit (HD s) /\ HD s <> #"'" /\ HD s <> #"\"" /\
      (HD s = #"/" ==> s = "/") /\ (LENGTH s = 1 \/ LENGTH s = 2) /\ (MEM s sym2 <=> LENGTH s = 2)
Proof
  simp[sym2_def, sym1_def] >> rpt strip_tac >> gvs[] >> rpt (pop_assum mp_tac) >> EVAL_TAC
QED

Theorem lex_tok:
  !t s. valid_tok t /\ (case s of [] => T | c :: _ => stops_after t c) ==>
        lex (text t ++ s) = OPTION_MAP (CONS t) (lex s)
Proof
  Cases >> simp[valid_tok_def, text_def, stops_after_def]
  >- ((* ID *)
      rpt strip_tac >> fs[valid_id_ex] >> BasicProvers.VAR_EQ_TAC >>
      qspecl_then [`a`, `is_id_char`, `b ++ s'`] mp_tac tw >>
      impl_tac >- (Cases_on `b` >> gvs[quote_not_id] >> Cases_on `s'` >> gvs[]) >>
      qspecl_then [`b`, `$= #"'"`, `s'`] mp_tac tw >>
      impl_tac >- (Cases_on `s'` >> gvs[]) >>
      rpt strip_tac >> simp[Once lex_def] >> imp_res_tac id_char_start >> imp_res_tac not_space_id >> fs[])
  >- ((* TYV *)
      rpt strip_tac >> fs[valid_tyv_ex] >> BasicProvers.VAR_EQ_TAC >> imp_res_tac id_char_start >>
      qspecl_then [`c::a`, `is_id_char`, `s'`] mp_tac tw >>
      impl_tac >- (Cases_on `s'` >> gvs[]) >>
      rpt strip_tac >> simp[Once lex_def] >> fs[] >> EVAL_TAC)
  >- ((* NUMT *)
      rpt strip_tac >> fs[valid_num_def] >> Cases_on `s` >> fs[] >> imp_res_tac digit_facts >>
      qspecl_then [`t`, `isDigit`, `s'`] mp_tac tw >>
      impl_tac >- (Cases_on `s'` >> gvs[]) >>
      rpt strip_tac >> simp[Once lex_def])
  >- ((* STR *)
      rpt strip_tac >> fs[valid_str_def] >>
      qspecl_then [`s`, `\x. x <> #"\"" /\ x <> #"\n"`, `#"\"" :: s'`] mp_tac tw >>
      impl_tac >- simp[] >> strip_tac >>
      `~isSpace #"\"" /\ ~is_id_start #"\""` by EVAL_TAC >> once_rewrite_tac[lex_def] >>
      simp[GSYM APPEND_ASSOC, Excl "APPEND_ASSOC"])
  >- ((* SYM *)
      rpt strip_tac >> imp_res_tac sym_chars >> Cases_on `s` >> fs[] >> Cases_on `t` >> fs[] >>
      TRY (fs[sym1_def] >> NO_TAC) >> Cases_on `s'` >> fs[] >> simp[Once lex_def] >> rw[] >> fs[])
  >- ((* CMT *)
      rpt strip_tac >> qspecl_then [`if s = "" then "" else #" " :: s`, `\x. x <> #"\n"`, `s'`] mp_tac tw >>
      impl_tac >- (Cases_on `s'` >> fs[] >> rw[EVERY_MEM] >> CCONTR_TAC >> fs[]) >>
      strip_tac >> simp[Once lex_def] >> `~isSpace #"/"` by EVAL_TAC >> fs[] >> rw[])
QED

Theorem ok_cons_render:
  !p ps. ok (p :: ps) ==> render [p] <> ""
Proof
  Cases >> rw[ok_def, render_def] >> Cases_on `t` >> fs[valid_tok_def, text_def, valid_id_ex, valid_tyv_ex,
                                                         valid_num_def] >> rw[] >> imp_res_tac sym_chars >> fs[]
QED

Theorem render_cons:
  !p ps. render (p :: ps) = render [p] ++ render ps
Proof
  Cases >> rw[render_def]
QED

(* What the lexer reads from printed pieces: their tokens. *)
Theorem lex_render:
  !ps. ok ps ==> lex (render ps) = SOME (toks ps)
Proof
  Induct >> simp[render_def, toks_def, lex_def] >> Cases >> rw[ok_def, render_def, toks_def]
  >- (`lex (text t ++ render ps) = OPTION_MAP (CONS t) (lex (render ps))` suffices_by simp[] >>
      irule lex_tok >> fs[] >> Cases_on `ps` >> fs[render_def] >>
      imp_res_tac ok_cons_render >> Cases_on `h` >> fs[render_def] >| [Cases_on `text t''`, Cases_on `s`] >> fs[])
  >- fs[lex_spaces]
QED
