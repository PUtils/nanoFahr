(* The parser, continued: statements, items and files, as in fpSyntax.sml. The functions are named r..., for read, where the
   printer's are p..., for print. *)
Theory fpParseItems
Ancestors
  fpAst fpLex fpParse string list rich_list

Definition rexpr_def:
  rexpr ts = case parse (GE 1 F) ts of SOME (RE e, r) => SOME (e, r) | _ => NONE
End

Definition rexprs_def:
  rexprs c ts = case parse (GEs c) ts of SOME (REs es, r) => SOME (es, r) | _ => NONE
End

Definition rty_def:
  rty ts = case parse GTy ts of SOME (RTy t, r) => SOME (t, r) | _ => NONE
End

Definition rpat_def:
  rpat ts = case parse GPat ts of SOME (RPat p, r) => SOME (p, r) | _ => NONE
End

Definition rreason_def:
  rreason ts =
    case kwd "with" ts of
      SOME r => (case rexpr r of SOME (e, r1) => SOME (RWith e, r1) | NONE => NONE)
    | NONE =>
        (case name ts of
           SOME (n, r) =>
             (case sym "(" r of
                SOME r1 => (case rexprs ")" r1 of SOME (args, r2) => SOME (RCall n args, r2) | NONE => NONE)
              | NONE => SOME (RName n, r))
         | NONE => NONE)
End

Definition rreasons_def:
  rreasons ts =
    case rreason ts of
      SOME (x, r) =>
        (case sym "," r of
           SOME r1 =>
             if LENGTH r1 < LENGTH ts then
               (case rreasons r1 of SOME (xs, r2) => SOME (x :: xs, r2) | NONE => NONE)
             else NONE
         | NONE => SOME ([x], r))
    | NONE => NONE
Termination
  WF_REL_TAC `measure LENGTH`
End

Definition ropt_by_def:
  ropt_by ts = case kwd "by" ts of SOME r => rreasons r | NONE => SOME ([], ts)
End

Definition rloop_def:
  rloop invs dec ts =
    case kwd "invariant" ts of
      SOME r =>
        (case rexpr r of
           SOME (e, r1) => if LENGTH r1 < LENGTH ts then rloop (invs ++ [e]) dec r1 else NONE
         | NONE => NONE)
    | NONE =>
        (case kwd "decreases" ts of
           SOME r =>
             if IS_SOME dec then NONE
             else
               (case rexpr r of
                  SOME (e, r1) => if LENGTH r1 < LENGTH ts then rloop invs (SOME e) r1 else NONE
                | NONE => NONE)
         | NONE => SOME ((invs, dec), ts))
Termination
  WF_REL_TAC `measure (\(invs, dec, ts). LENGTH ts)`
End

(* type name = e, tried first; fpSyntax.sml's try_decl. *)
Definition rdecl_def:
  rdecl ts =
    case rty ts of
      SOME (t, r) =>
        (case name r of
           SOME (n, r1) =>
             (case sym "=" r1 of
                SOME r2 => (case rexpr r2 of SOME (e, r3) => SOME (Decl t n e, r3) | NONE => NONE)
              | NONE => NONE)
         | NONE => NONE)
    | NONE => NONE
End

Definition rsimple_def:
  rsimple ts =
    case rdecl ts of
      SOME d => SOME d
    | NONE =>
        (case rexpr ts of
           SOME (e, r) =>
             (case r of
                SYM s :: r1 =>
                  if s = "=" \/ s = "+=" \/ s = "-=" then
                    (case rexpr r1 of SOME (v, r2) => SOME (Assign e s v, r2) | NONE => NONE)
                  else if s = "++" \/ s = "--" then SOME (Incr e s, r1)
                  else
                    (case e of
                       Call (Id f) args => (case ropt_by r of SOME (rs, r2) => SOME (CallS f args rs, r2) | NONE => NONE)
                     | _ => NONE)
              | _ =>
                  (case e of
                     Call (Id f) args => (case ropt_by r of SOME (rs, r2) => SOME (CallS f args rs, r2) | NONE => NONE)
                   | _ => NONE))
         | NONE => NONE)
End

Definition rsimple_stmt_def:
  rsimple_stmt ts =
    case rsimple ts of SOME (s, r) => (case sym ";" r of SOME r1 => SOME (s, r1) | NONE => NONE) | NONE => NONE
End

(* e ; *)
Definition rsemi_def:
  rsemi ts = case rexpr ts of SOME (e, r) => (case sym ";" r of SOME r1 => SOME (e, r1) | NONE => NONE) | NONE => NONE
End

(* p | p | ...: the patterns of an arm of a match statement. *)
Definition rpats_def:
  rpats ts =
    case rpat ts of
      SOME (p, r) =>
        (case sym "|" r of
           SOME r1 =>
             if LENGTH r1 < LENGTH ts then
               (case rpats r1 of SOME (ps, r2) => SOME (p :: ps, r2) | NONE => NONE)
             else NONE
         | NONE => SOME ([p], r))
    | NONE => NONE
Termination
  WF_REL_TAC `measure LENGTH`
End

Datatype:
  sgoal = SBlock | SStmts | SStmt | SIf | SArms
End

Datatype:
  sres = RSt stmt | RSts (stmt list) | RSArms ((pat list # stmt list) list)
End

Definition srank_def:
  srank SBlock = 0n /\ srank SStmts = 3 /\ srank SStmt = 2 /\ srank SIf = 1 /\ srank SArms = 0
End

Definition rst_def:
  rst g ts =
  case g of
    SBlock => (case sym "{" ts of SOME r => rst SStmts r | NONE => NONE)
  | SStmts =>
      (case sym "}" ts of
         SOME r => SOME (RSts [], r)
       | NONE =>
           (case rst SStmt ts of
              SOME (RSt s, r) =>
                if LENGTH r < LENGTH ts then
                  (case rst SStmts r of SOME (RSts ss, r1) => SOME (RSts (s :: ss), r1) | _ => NONE)
                else NONE
            | _ => NONE))
  | SStmt =>
      (case ts of
         ID k :: r =>
           if k = "have" then
             (case rexpr r of
                SOME (e, r1) =>
                  (case ropt_by r1 of
                     SOME (rs, r2) => (case sym ";" r2 of SOME r3 => SOME (RSt (Have e rs), r3) | NONE => NONE)
                   | NONE => NONE)
              | NONE => NONE)
           else if k = "by" then
             (case rreasons r of
                SOME (rs, r1) => (case sym ";" r1 of SOME r2 => SOME (RSt (By rs), r2) | NONE => NONE)
              | NONE => NONE)
           else if k = "contradiction" then
             (case sym ";" r of SOME r1 => SOME (RSt Contradiction, r1) | NONE => NONE)
           else if k = "let" then
             (case name r of
                SOME (x, r1) =>
                  (case sym "=" r1 of
                     SOME r2 => (case rsemi r2 of SOME (e, r3) => SOME (RSt (LetS x e), r3) | NONE => NONE)
                   | NONE => NONE)
              | NONE => NONE)
           else if k = "assert" then
             (case rsemi r of SOME (e, r1) => SOME (RSt (Assert e), r1) | NONE => NONE)
           else if k = "return" then
             (case rsemi r of SOME (e, r1) => SOME (RSt (Return e), r1) | NONE => NONE)
           else if k = "if" then rst SIf ts
           else if k = "match" then
             (case sym "(" r of
                SOME r0 =>
                  (case rexpr r0 of
                     SOME (e, r1) =>
                       (case sym ")" r1 of
                          SOME r2 =>
                            (case sym "{" r2 of
                               SOME r3 =>
                                 if LENGTH r3 < LENGTH ts then
                                   (case rst SArms r3 of SOME (RSArms arms, r4) => SOME (RSt (MatchS e arms), r4) | _ => NONE)
                                 else NONE
                             | NONE => NONE)
                        | NONE => NONE)
                   | NONE => NONE)
              | NONE => NONE)
           else if k = "while" then
             (case sym "(" r of
                SOME r0 =>
                  (case rexpr r0 of
                     SOME (c, r1) =>
                       (case sym ")" r1 of
                          SOME r2 =>
                            (case rloop [] NONE r2 of
                               SOME (l, r3) =>
                                 if LENGTH r3 < LENGTH ts then
                                   (case rst SBlock r3 of SOME (RSts b, r4) => SOME (RSt (While c l b), r4) | _ => NONE)
                                 else NONE
                             | NONE => NONE)
                        | NONE => NONE)
                   | NONE => NONE)
              | NONE => NONE)
           else if k = "for" then
             (case sym "(" r of
                SOME r0 =>
                  (case rsimple r0 of
                     SOME (i, r1) =>
                       (case sym ";" r1 of
                          SOME r2 =>
                            (case rexpr r2 of
                               SOME (c, r3) =>
                                 (case sym ";" r3 of
                                    SOME r4 =>
                                      (case rsimple r4 of
                                         SOME (x, r5) =>
                                           (case sym ")" r5 of
                                              SOME r6 =>
                                                (case rloop [] NONE r6 of
                                                   SOME (l, r7) =>
                                                     if LENGTH r7 < LENGTH ts then
                                                       (case rst SBlock r7 of
                                                          SOME (RSts b, r8) => SOME (RSt (For i c x l b), r8)
                                                        | _ => NONE)
                                                     else NONE
                                                 | NONE => NONE)
                                            | NONE => NONE)
                                       | NONE => NONE)
                                  | NONE => NONE)
                             | NONE => NONE)
                        | NONE => NONE)
                   | NONE => NONE)
              | NONE => NONE)
           else (case rsimple_stmt ts of SOME (s, r1) => SOME (RSt s, r1) | NONE => NONE)
       | _ => (case rsimple_stmt ts of SOME (s, r1) => SOME (RSt s, r1) | NONE => NONE))
  | SIf =>
      (case kwd "if" ts of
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
                                   (case kwd "else" r3 of
                                      SOME r4 =>
                                        (case kwd "if" r4 of
                                           SOME _ =>
                                             (case rst SIf r4 of
                                                SOME (RSt b, r5) => SOME (RSt (IfS c a (SOME [b])), r5)
                                              | _ => NONE)
                                         | NONE =>
                                             (case rst SBlock r4 of
                                                SOME (RSts b, r5) => SOME (RSt (IfS c a (SOME b)), r5)
                                              | _ => NONE))
                                    | NONE => SOME (RSt (IfS c a NONE), r3))
                                 else NONE
                             | _ => NONE)
                          else NONE
                      | NONE => NONE)
                 | NONE => NONE)
            | NONE => NONE)
       | NONE => NONE)
  | SArms =>
      (case sym "}" ts of
         SOME r => SOME (RSArms [], r)
       | NONE =>
           (case rpats ts of
              SOME (p, r) =>
                (case sym "=>" r of
                   SOME r1 =>
                     if LENGTH r1 < LENGTH ts then
                       (case rst SBlock r1 of
                          SOME (RSts b, r2) =>
                            if LENGTH r2 < LENGTH ts then
                              (case rst SArms r2 of SOME (RSArms arms, r3) => SOME (RSArms ((p, b) :: arms), r3) | _ => NONE)
                            else NONE
                        | _ => NONE)
                     else NONE
                 | NONE => NONE)
            | NONE => NONE))
Termination
  WF_REL_TAC `measure (\(g, ts). LENGTH ts * 4 + srank g)` >> rw[srank_def] >>
  imp_res_tac sym_shorter >> imp_res_tac kwd_shorter >> fs[]
End

Definition rmods_def:
  rmods ts =
    case ts of
      ID k :: r => if k = "read" \/ k = "write" then (let (ms, r1) = rmods r in (k :: ms, r1)) else ([], ts)
    | _ => ([], ts)
End

Definition rparam_def:
  rparam ts =
    let (ms, r) = rmods ts in
      case rty r of
        SOME (t, r1) => (case name r1 of SOME (x, r2) => SOME ((ms, t, x), r2) | NONE => NONE)
      | NONE => NONE
End

Definition rparams1_def:
  rparams1 ts =
    case rparam ts of
      SOME (p, r) =>
        if LENGTH r < LENGTH ts then
          (case sym "," r of
             SOME r1 => (case rparams1 r1 of SOME (ps, r2) => SOME (p :: ps, r2) | NONE => NONE)
           | NONE => (case sym ")" r of SOME r1 => SOME ([p], r1) | NONE => NONE))
        else NONE
    | NONE => NONE
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> imp_res_tac sym_shorter >> fs[]
End

Definition rparams_def:
  rparams ts =
    case sym "(" ts of
      SOME r => (case sym ")" r of SOME r1 => SOME ([], r1) | NONE => rparams1 r)
    | NONE => NONE
End

Definition rnames_def:
  rnames ts =
    case name ts of
      SOME (n, r) =>
        (case sym "," r of
           SOME r1 => (case rnames r1 of SOME (ns, r2) => SOME (n :: ns, r2) | NONE => NONE)
         | NONE => SOME ([n], r))
    | NONE => NONE
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> imp_res_tac sym_shorter >> imp_res_tac name_shorter >> fs[]
End

(* A theorem's clauses, in any order; one decreases and one ensures. *)
Definition rthm_def:
  rthm rs dec ens ts =
    case kwd "requires" ts of
      SOME r =>
        (case rexpr r of
           SOME (e, r1) => if LENGTH r1 < LENGTH ts then rthm (rs ++ [e]) dec ens r1 else NONE
         | NONE => NONE)
    | NONE =>
        (case kwd "decreases" ts of
           SOME r =>
             if IS_SOME dec then NONE
             else
               (case rexpr r of
                  SOME (e, r1) => if LENGTH r1 < LENGTH ts then rthm rs (SOME e) ens r1 else NONE
                | NONE => NONE)
         | NONE =>
             (case kwd "ensures" ts of
                SOME r =>
                  if IS_SOME ens then NONE
                  else
                    (case rexpr r of
                       SOME (e, r1) => if LENGTH r1 < LENGTH ts then rthm rs dec (SOME e) r1 else NONE
                     | NONE => NONE)
              | NONE => SOME ((rs, dec, ens), ts)))
Termination
  WF_REL_TAC `measure (\(rs, dec, ens, ts). LENGTH ts)`
End

(* A program function's clauses: requires and ensures, any number. *)
Definition rfunc_def:
  rfunc rs es ts =
    case kwd "requires" ts of
      SOME r =>
        (case rexpr r of
           SOME (e, r1) => if LENGTH r1 < LENGTH ts then rfunc (rs ++ [e]) es r1 else NONE
         | NONE => NONE)
    | NONE =>
        (case kwd "ensures" ts of
           SOME r =>
             (case rexpr r of
                SOME (e, r1) => if LENGTH r1 < LENGTH ts then rfunc rs (es ++ [e]) r1 else NONE
              | NONE => NONE)
         | NONE => SOME ((rs, es), ts))
Termination
  WF_REL_TAC `measure (\(rs, es, ts). LENGTH ts)`
End

Definition rblock_def:
  rblock ts = case rst SBlock ts of SOME (RSts b, r) => SOME (b, r) | _ => NONE
End

(* The fields of a struct, after its {: type name; ..., then }. *)
Definition rsfields_def:
  rsfields ts =
    case sym "}" ts of
      SOME r => SOME ([], r)
    | NONE =>
        (case rty ts of
           SOME (t, r) =>
             (case name r of
                SOME (f, r1) =>
                  (case sym ";" r1 of
                     SOME r2 =>
                       if LENGTH r2 < LENGTH ts then
                         (case rsfields r2 of SOME (fs, r3) => SOME ((t, f) :: fs, r3) | NONE => NONE)
                       else NONE
                   | NONE => NONE)
              | NONE => NONE)
         | NONE => NONE)
Termination
  WF_REL_TAC `measure LENGTH`
End

(* An item, without its comment lines. *)
Definition rbody_def:
  rbody ts =
    let func =
      (case rty ts of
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
       | NONE => NONE) in
    case ts of
      ID k :: r =>
        if k = "import" then
          (case rnames r of
             SOME (ns, r1) => (case sym ";" r1 of SOME r2 => SOME (Import ns, r2) | NONE => NONE)
           | NONE => NONE)
        else if k = "spec" then
          (case rty r of
             SOME (t, r1) =>
               (case name r1 of
                  SOME (x, r2) =>
                    (case rparams r2 of
                       SOME (ps, r3) => (case rblock r3 of SOME (b, r4) => SOME (Spec x t ps b, r4) | NONE => NONE)
                     | NONE => NONE)
                | NONE => NONE)
           | NONE => NONE)
        else if k = "theorem" then
          (case name r of
             SOME (x, r1) =>
               (case rparams r1 of
                  SOME (ps, r2) =>
                    (case rthm [] NONE NONE r2 of
                       SOME ((rs, d, SOME e), r3) =>
                         (case rblock r3 of SOME (b, r4) => SOME (Theorem x ps rs d e b, r4) | NONE => NONE)
                     | _ => NONE)
                | NONE => NONE)
           | NONE => NONE)
        else if k = "example" then
          (case rblock r of SOME (b, r1) => SOME (Example b, r1) | NONE => NONE)
        else if k = "struct" then
          (case name r of
             SOME (x, r1) =>
               (case sym "{" r1 of
                  SOME r2 => (case rsfields r2 of SOME (fs, r3) => SOME (Struct x fs, r3) | NONE => NONE)
                | NONE => NONE)
           | NONE => NONE)
        else func
    | _ => func
End

Definition is_cmt_def:
  is_cmt (CMT d) = T /\ is_cmt _ = F
End

Definition cmt_text_def:
  cmt_text (CMT d) = d /\ cmt_text _ = ""
End

(* The tokens up to and including the k-th that is not a comment. *)
Definition drop_nc_def:
  drop_nc 0 ts = ts /\
  drop_nc (SUC k) [] = [] /\
  drop_nc (SUC k) (t :: ts) = if is_cmt t then drop_nc (SUC k) ts else drop_nc k ts
End

(* Comments just above an item are its comment lines, and comments elsewhere are skipped: fpSyntax.sml's parser skips them
   wherever it looks at the next token, and collects them only at the start of an item. Here the item is read from the tokens
   with the comments taken out, and the file goes on after as many tokens as the item took. *)
Definition rfile_def:
  rfile ts =
    let docs = takew is_cmt ts in
    let r = dropw is_cmt ts in
      if r = [] then SOME []
      else
        case rbody (FILTER ($~ o is_cmt) r) of
          SOME (b, rf) =>
            let r' = drop_nc (LENGTH (FILTER ($~ o is_cmt) r) - LENGTH rf) r in
              if LENGTH r' < LENGTH ts then
                OPTION_MAP (CONS (Item (MAP cmt_text docs) b)) (rfile r')
              else NONE
        | NONE => NONE
Termination
  WF_REL_TAC `measure LENGTH`
End

Definition parse_file_def:
  parse_file s = case lex s of SOME ts => rfile ts | NONE => NONE
End
