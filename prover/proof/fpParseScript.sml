(* The parser, as fpSyntax.sml's `parse`, over the lexer's tokens.

   fpSyntax.sml's parser is recursive descent over a token vector with a position; this one is the same functions over token
   lists, each returning what it read and the tokens after it. Where a function goes on after reading something, it checks that
   the rest is shorter than what it started with: that is how HOL knows it terminates, and it always holds, since every
   successful read takes at least one token. `parse` reads types, patterns and expressions, chosen by its goal; `pst`
   statements; `pitem` items. *)
Theory fpParse
Ancestors
  fpAst fpLex string list rich_list


Definition sym_def:
  sym s ts = case ts of SYM s' :: r => if s' = s then SOME r else NONE | _ => NONE
End

Definition kwd_def:
  kwd k ts = case ts of ID k' :: r => if k' = k then SOME r else NONE | _ => NONE
End

Definition name_def:
  name ts = case ts of ID n :: r => if is_kw n then NONE else SOME (n, r) | _ => NONE
End

Definition cmp_op_def:
  cmp_op ni ts =
    case ts of
      SYM s :: r => if MEM s ["=="; "!="; "<"; "<="; ">"; ">="] then SOME (s, r) else NONE
    | ID k :: r => if k = "in" /\ ~ni then SOME ("in", r) else if k = "subset" then SOME ("subset", r) else NONE
    | _ => NONE
End

Theorem sym_shorter:
  sym s ts = SOME r ==> LENGTH r < LENGTH ts
Proof
  rw[sym_def] >> gvs[AllCaseEqs()]
QED

Theorem kwd_shorter:
  kwd s ts = SOME r ==> LENGTH r < LENGTH ts
Proof
  rw[kwd_def] >> gvs[AllCaseEqs()]
QED

Theorem name_shorter:
  name ts = SOME (n, r) ==> LENGTH r < LENGTH ts
Proof
  rw[name_def] >> gvs[AllCaseEqs()]
QED

Theorem cmp_op_shorter:
  cmp_op ni ts = SOME (s, r) ==> LENGTH r < LENGTH ts
Proof
  rw[cmp_op_def] >> gvs[AllCaseEqs()]
QED

(* What to read. GE l ni: an expression at level l (1 implies, 2 or, 3 and, 4 not, 5 comparisons, 6 + -, 7 * / %, 8 unary -,
   9 postfix, 10 and above an atom); ni: inside the bound expression of a let, where `in` ends it. GSumL, GProdL and GPostL are
   the loops of levels 6, 7 and 9, given what they have read so far. GTys c and the like: a list separated by commas and
   closed by c. *)
Datatype:
  goal = GTy | GArrays ty | GTys string | GTys1 string
       | GPat | GPats string | GPats1 string
       | GE num bool | GSumL bool expr | GProdL bool expr | GPostL expr
       | GEs string | GEs1 string
       | GFields | GFields1 | GArms | GArms1 | GBinds | GLBinds | GLBinds1
End

Datatype:
  res = RTy ty | RTys (ty list) | RPat pat | RPats (pat list) | RE expr | REs (expr list)
      | RFields ((string # expr) list) | RArms ((pat # expr) list) | RBinds ((ty # string) list)
End

Definition rank_def:
  rank GTy = 0n /\ rank (GArrays t) = 0 /\ rank (GTys1 c) = 1 /\ rank (GTys c) = 2 /\
  rank GPat = 0 /\ rank (GPats1 c) = 1 /\ rank (GPats c) = 2 /\
  rank (GE l ni) = 13 - MIN l 10 /\
  rank (GSumL ni a) = 0 /\ rank (GProdL ni a) = 0 /\ rank (GPostL a) = 0 /\
  rank (GEs1 c) = 14 /\ rank (GEs c) = 15 /\
  rank GFields1 = 0 /\ rank GFields = 1 /\ rank GArms1 = 1 /\ rank GArms = 2 /\
  rank GBinds = 1 /\ rank GLBinds1 = 1 /\ rank GLBinds = 2
End

Definition parse_def:
  parse g ts =
  case g of
    GTy =>
      (case ts of
         [] => NONE
       | t :: r =>
           (case t of
              TYV v => parse (GArrays (TVar v)) r
            | NUMT n => parse (GArrays (TCon n [])) r
            | SYM s =>
                if s = "(" then
                  (case parse (GTys ")") r of
                     SOME (RTys tys, r1) =>
                       if LENGTH r1 < LENGTH ts then
                         (let b = (case tys of [t1] => t1 | _ => TTuple tys) in
                            if is_tfun b then SOME (RTy b, r1) else parse (GArrays b) r1)
                       else NONE
                   | _ => NONE)
                else NONE
            | ID n =>
                if n = "fn" then
                  (case sym "(" r of
                     SOME r0 =>
                       (case parse (GTys ")") r0 of
                          SOME (RTys args, r1) =>
                            if LENGTH r1 < LENGTH ts then
                              (case sym "->" r1 of
                                 SOME r2 =>
                                   (case parse GTy r2 of
                                      SOME (RTy t2, r3) => SOME (RTy (TFun args t2), r3)
                                    | _ => NONE)
                               | NONE => NONE)
                            else NONE
                        | _ => NONE)
                   | NONE => NONE)
                else if is_kw n then NONE
                else
                  (case sym "<" r of
                     SOME r0 =>
                       (case parse (GTys ">") r0 of
                          SOME (RTys args, r1) =>
                            if LENGTH r1 < LENGTH ts then parse (GArrays (TCon n args)) r1 else NONE
                        | _ => NONE)
                   | NONE => parse (GArrays (TCon n [])) r)
            | _ => NONE))
  | GArrays t =>
      (case sym "[" ts of
         SOME r =>
           (case parse (GE 1 F) r of
              SOME (RE e, r1) =>
                if LENGTH r1 < LENGTH ts then
                  (case sym "]" r1 of SOME r2 => parse (GArrays (TArray t e)) r2 | NONE => NONE)
                else NONE
            | _ => NONE)
       | NONE => SOME (RTy t, ts))
  | GTys c =>
      (case sym c ts of SOME r => SOME (RTys [], r) | NONE => parse (GTys1 c) ts)
  | GTys1 c =>
      (case parse GTy ts of
         SOME (RTy t, r) =>
           if LENGTH r < LENGTH ts then
             (case sym "," r of
                SOME r1 => (case parse (GTys1 c) r1 of SOME (RTys l, r2) => SOME (RTys (t :: l), r2) | _ => NONE)
              | NONE => (case sym c r of SOME r1 => SOME (RTys [t], r1) | NONE => NONE))
           else NONE
       | _ => NONE)
  | GPat =>
      (case ts of
         [] => NONE
       | t :: r =>
           (case t of
              ID n =>
                if n = "_" then SOME (RPat PWild, r)
                else if is_kw n then NONE
                else
                  (case sym "(" r of
                     SOME r1 => (case parse (GPats ")") r1 of SOME (RPats ps, r2) => SOME (RPat (PCon n ps), r2) | _ => NONE)
                   | NONE =>
                       (case r of
                          SYM s :: NUMT n1 :: r1 =>
                            if s = "+" /\ n1 = "1" then SOME (RPat (PSucc n), r1) else SOME (RPat (PVar n), r)
                        | _ => SOME (RPat (PVar n), r)))
            | NUMT n => SOME (RPat (PNum n), r)
            | SYM s =>
                if s = "(" then
                  (case parse (GPats ")") r of
                     SOME (RPats ps, r1) => SOME (RPat (case ps of [p] => p | _ => PTuple ps), r1)
                   | _ => NONE)
                else NONE
            | _ => NONE))
  | GPats c =>
      (case sym c ts of SOME r => SOME (RPats [], r) | NONE => parse (GPats1 c) ts)
  | GPats1 c =>
      (case parse GPat ts of
         SOME (RPat p, r) =>
           if LENGTH r < LENGTH ts then
             (case sym "," r of
                SOME r1 => (case parse (GPats1 c) r1 of SOME (RPats l, r2) => SOME (RPats (p :: l), r2) | _ => NONE)
              | NONE => (case sym c r of SOME r1 => SOME (RPats [p], r1) | NONE => NONE))
           else NONE
       | _ => NONE)
  | GE l ni =>
      if l <= 1 then
        (case parse (GE 2 ni) ts of
           SOME (RE a, r) =>
             (case kwd "implies" r of
                SOME r1 =>
                  if LENGTH r1 < LENGTH ts then
                    (case parse (GE 1 ni) r1 of SOME (RE b, r2) => SOME (RE (Bin "implies" a b), r2) | _ => NONE)
                  else NONE
              | NONE => SOME (RE a, r))
         | _ => NONE)
      else if l = 2 then
        (case parse (GE 3 ni) ts of
           SOME (RE a, r) =>
             (case kwd "or" r of
                SOME r1 =>
                  if LENGTH r1 < LENGTH ts then
                    (case parse (GE 2 ni) r1 of SOME (RE b, r2) => SOME (RE (Bin "or" a b), r2) | _ => NONE)
                  else NONE
              | NONE => SOME (RE a, r))
         | _ => NONE)
      else if l = 3 then
        (case parse (GE 4 ni) ts of
           SOME (RE a, r) =>
             (case kwd "and" r of
                SOME r1 =>
                  if LENGTH r1 < LENGTH ts then
                    (case parse (GE 3 ni) r1 of SOME (RE b, r2) => SOME (RE (Bin "and" a b), r2) | _ => NONE)
                  else NONE
              | NONE => SOME (RE a, r))
         | _ => NONE)
      else if l = 4 then
        (case kwd "not" ts of
           SOME r => (case parse (GE 4 ni) r of SOME (RE a, r1) => SOME (RE (Not a), r1) | _ => NONE)
         | NONE => parse (GE 5 ni) ts)
      else if l = 5 then
        (case parse (GE 6 ni) ts of
           SOME (RE a, r) =>
             (case cmp_op ni r of
                SOME (op, r1) =>
                  if LENGTH r1 < LENGTH ts then
                    (case parse (GE 6 ni) r1 of SOME (RE b, r2) => SOME (RE (Bin op a b), r2) | _ => NONE)
                  else NONE
              | NONE => SOME (RE a, r))
         | _ => NONE)
      else if l = 6 then
        (case parse (GE 7 ni) ts of
           SOME (RE a, r) => if LENGTH r < LENGTH ts then parse (GSumL ni a) r else NONE
         | _ => NONE)
      else if l = 7 then
        (case parse (GE 8 ni) ts of
           SOME (RE a, r) => if LENGTH r < LENGTH ts then parse (GProdL ni a) r else NONE
         | _ => NONE)
      else if l = 8 then
        (case sym "-" ts of
           SOME r => (case parse (GE 8 ni) r of SOME (RE a, r1) => SOME (RE (Neg a), r1) | _ => NONE)
         | NONE => parse (GE 9 ni) ts)
      else if l = 9 then
        (case parse (GE 10 ni) ts of
           SOME (RE a, r) => if LENGTH r < LENGTH ts then parse (GPostL a) r else NONE
         | _ => NONE)
      else
        (case ts of
           [] => NONE
         | t :: r =>
             (case t of
                NUMT n => SOME (RE (Num n), r)
              | STR x => SOME (RE (Str x), r)
              | ID k =>
                  if k = "true" then SOME (RE (Bool T), r)
                  else if k = "false" then SOME (RE (Bool F), r)
                  else if k = "if" then
                    (case sym "(" r of
                       SOME r0 =>
                         (case parse (GE 1 F) r0 of
                            SOME (RE c, r1) =>
                              if LENGTH r1 < LENGTH ts then
                                (case sym ")" r1 of
                                   SOME r2 =>
                                     (case parse (GE 1 ni) r2 of
                                        SOME (RE a, r3) =>
                                          if LENGTH r3 < LENGTH ts then
                                            (case kwd "else" r3 of
                                               SOME r4 =>
                                                 (case parse (GE 1 ni) r4 of
                                                    SOME (RE b, r5) => SOME (RE (If c a b), r5)
                                                  | _ => NONE)
                                             | NONE => NONE)
                                          else NONE
                                      | _ => NONE)
                                 | NONE => NONE)
                              else NONE
                          | _ => NONE)
                     | NONE => NONE)
                  else if k = "let" then
                    (case parse GPat r of
                       SOME (RPat p, r0) =>
                         (case sym "=" r0 of
                            SOME r1 =>
                              if LENGTH r1 < LENGTH ts then
                                (case parse (GE 1 T) r1 of
                                   SOME (RE v, r2) =>
                                     if LENGTH r2 < LENGTH ts then
                                       (case kwd "in" r2 of
                                          SOME r3 =>
                                            (case parse (GE 1 ni) r3 of
                                               SOME (RE b, r4) => SOME (RE (Let p v b), r4)
                                             | _ => NONE)
                                        | NONE => NONE)
                                     else NONE
                                 | _ => NONE)
                              else NONE
                          | NONE => NONE)
                     | _ => NONE)
                  else if k = "forall" \/ k = "exists" then
                    (case parse GBinds r of
                       SOME (RBinds bs, r0) =>
                         if LENGTH r0 < LENGTH ts then
                           (case kwd "where" r0 of
                              SOME r1 =>
                                (case parse (GE 1 ni) r1 of SOME (RE b, r2) => SOME (RE (Quant k bs b), r2) | _ => NONE)
                            | NONE => NONE)
                         else NONE
                     | _ => NONE)
                  else if k = "fn" then
                    (case sym "(" r of
                       SOME r0 =>
                         (case parse GLBinds r0 of
                            SOME (RBinds bs, r1) =>
                              if LENGTH r1 < LENGTH ts then
                                (case sym "=>" r1 of
                                   SOME r2 =>
                                     (case parse (GE 1 ni) r2 of SOME (RE b, r3) => SOME (RE (Lambda bs b), r3) | _ => NONE)
                                 | NONE => NONE)
                              else NONE
                          | _ => NONE)
                     | NONE => NONE)
                  else if k = "match" then
                    (case sym "(" r of
                       SOME r0 =>
                         (case parse (GE 1 F) r0 of
                            SOME (RE x, r1) =>
                              if LENGTH r1 < LENGTH ts then
                                (case sym ")" r1 of
                                   SOME r2 =>
                                     (case sym "{" r2 of
                                        SOME r3 =>
                                          (case parse GArms r3 of
                                             SOME (RArms arms, r4) => SOME (RE (Match x arms), r4)
                                           | _ => NONE)
                                      | NONE => NONE)
                                 | NONE => NONE)
                              else NONE
                          | _ => NONE)
                     | NONE => NONE)
                  else if is_kw k then NONE
                  else SOME (RE (Id k), r)
              | SYM s =>
                  if s = "(" then
                    (case parse (GEs ")") r of
                       SOME (REs es, r1) =>
                         (case es of [] => NONE | [e] => SOME (RE e, r1) | _ => SOME (RE (Tuple es), r1))
                     | _ => NONE)
                  else if s = "[" then
                    (case parse (GEs "]") r of SOME (REs es, r1) => SOME (RE (ListLit es), r1) | _ => NONE)
                  else if s = "{" then
                    (case parse (GE 1 F) r of
                       SOME (RE x, r1) =>
                         if LENGTH r1 < LENGTH ts then
                           (case sym "|" r1 of
                              SOME r2 =>
                                (case parse (GE 1 F) r2 of
                                   SOME (RE c, r3) =>
                                     (case sym "}" r3 of SOME r4 => SOME (RE (SetOf x c), r4) | NONE => NONE)
                                 | _ => NONE)
                            | NONE => NONE)
                         else NONE
                     | _ => NONE)
                  else NONE
              | _ => NONE))
  | GSumL ni a =>
      (case ts of
         SYM s :: r =>
           if s = "+" \/ s = "-" then
             (case parse (GE 7 ni) r of
                SOME (RE b, r1) => if LENGTH r1 < LENGTH ts then parse (GSumL ni (Bin s a b)) r1 else NONE
              | _ => NONE)
           else SOME (RE a, ts)
       | _ => SOME (RE a, ts))
  | GProdL ni a =>
      (case ts of
         SYM s :: r =>
           if s = "*" \/ s = "/" \/ s = "%" then
             (case parse (GE 8 ni) r of
                SOME (RE b, r1) => if LENGTH r1 < LENGTH ts then parse (GProdL ni (Bin s a b)) r1 else NONE
              | _ => NONE)
           else SOME (RE a, ts)
       | _ => SOME (RE a, ts))
  | GPostL a =>
      (case ts of
         SYM s :: r =>
           if s = "(" then
             (case parse (GEs ")") r of
                SOME (REs args, r1) => if LENGTH r1 < LENGTH ts then parse (GPostL (Call a args)) r1 else NONE
              | _ => NONE)
           else if s = "." then
             (case name r of SOME (f, r1) => parse (GPostL (Field a f)) r1 | NONE => NONE)
           else if s = "[" then
             (case parse (GE 1 F) r of
                SOME (RE i, r1) =>
                  if LENGTH r1 < LENGTH ts then
                    (case sym "]" r1 of SOME r2 => parse (GPostL (Index a i)) r2 | NONE => NONE)
                  else NONE
              | _ => NONE)
           else SOME (RE a, ts)
       | ID k :: r =>
           if k = "with" then
             (case sym "{" r of
                SOME r0 =>
                  (case parse GFields r0 of
                     SOME (RFields fs, r1) =>
                       if LENGTH r1 < LENGTH ts then (if fs = [] then NONE else parse (GPostL (With a fs)) r1) else NONE
                   | _ => NONE)
              | NONE => NONE)
           else SOME (RE a, ts)
       | _ => SOME (RE a, ts))
  | GEs c =>
      (case sym c ts of SOME r => SOME (REs [], r) | NONE => parse (GEs1 c) ts)
  | GEs1 c =>
      (case parse (GE 1 F) ts of
         SOME (RE e, r) =>
           if LENGTH r < LENGTH ts then
             (case sym "," r of
                SOME r1 => (case parse (GEs1 c) r1 of SOME (REs l, r2) => SOME (REs (e :: l), r2) | _ => NONE)
              | NONE => (case sym c r of SOME r1 => SOME (REs [e], r1) | NONE => NONE))
           else NONE
       | _ => NONE)
  | GFields =>
      (case sym "}" ts of SOME r => SOME (RFields [], r) | NONE => parse GFields1 ts)
  | GFields1 =>
      (case name ts of
         SOME (f, r) =>
           (case sym "=" r of
              SOME r1 =>
                (case parse (GE 1 F) r1 of
                   SOME (RE v, r2) =>
                     if LENGTH r2 < LENGTH ts then
                       (case sym "," r2 of
                          SOME r3 =>
                            (case parse GFields1 r3 of
                               SOME (RFields fs, r4) => SOME (RFields ((f, v) :: fs), r4)
                             | _ => NONE)
                        | NONE => (case sym "}" r2 of SOME r3 => SOME (RFields [(f, v)], r3) | NONE => NONE))
                     else NONE
                 | _ => NONE)
            | NONE => NONE)
       | NONE => NONE)
  | GArms =>
      (case sym "}" ts of SOME r => SOME (RArms [], r) | NONE => parse GArms1 ts)
  | GArms1 =>
      (case parse GPat ts of
         SOME (RPat p, r) =>
           (case sym "=>" r of
              SOME r1 =>
                if LENGTH r1 < LENGTH ts then
                  (case parse (GE 1 F) r1 of
                     SOME (RE v, r2) =>
                       if LENGTH r2 < LENGTH ts then
                         (case sym "," r2 of
                            SOME r3 =>
                              (case parse GArms1 r3 of
                                 SOME (RArms arms, r4) => SOME (RArms ((p, v) :: arms), r4)
                               | _ => NONE)
                          | NONE => (case sym "}" r2 of SOME r3 => SOME (RArms [(p, v)], r3) | NONE => NONE))
                       else NONE
                   | _ => NONE)
                else NONE
            | NONE => NONE)
       | _ => NONE)
  | GBinds =>
      (case parse GTy ts of
         SOME (RTy t, r) =>
           if LENGTH r < LENGTH ts then
             (case name r of
                SOME (x, r1) =>
                  (case sym "," r1 of
                     SOME r2 =>
                       (case parse GBinds r2 of
                          SOME (RBinds bs, r3) => SOME (RBinds ((t, x) :: bs), r3)
                        | _ => NONE)
                   | NONE => SOME (RBinds [(t, x)], r1))
              | NONE => NONE)
           else NONE
       | _ => NONE)
  | GLBinds =>
      (case sym ")" ts of SOME r => SOME (RBinds [], r) | NONE => parse GLBinds1 ts)
  | GLBinds1 =>
      (case parse GTy ts of
         SOME (RTy t, r) =>
           if LENGTH r < LENGTH ts then
             (case name r of
                SOME (x, r1) =>
                  (case sym "," r1 of
                     SOME r2 =>
                       (case parse GLBinds1 r2 of
                          SOME (RBinds bs, r3) => SOME (RBinds ((t, x) :: bs), r3)
                        | _ => NONE)
                   | NONE => (case sym ")" r1 of SOME r2 => SOME (RBinds [(t, x)], r2) | NONE => NONE))
              | NONE => NONE)
           else NONE
       | _ => NONE)
Termination
  WF_REL_TAC `measure (\(g, ts). LENGTH ts * 16 + rank g)` >> rw[rank_def] >>
  imp_res_tac sym_shorter >> imp_res_tac kwd_shorter >> imp_res_tac name_shorter >> imp_res_tac cmp_op_shorter >>
  fs[arithmeticTheory.MIN_DEF]
End
