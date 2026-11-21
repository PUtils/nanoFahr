(* The surface language's syntax tree and its printer, as HOL definitions. fpSyntax.sml is the code that runs; this is the same
   tree and the same printer, written so that the round trip can be proved (fpRoundtripScript.sml).

   Two differences from fpSyntax.sml, neither a change of meaning: line numbers are not part of the tree (the round trip there is
   stated with them stripped), and the printer prints pieces, tokens and the white space between them, which `render` joins into
   the text fpSyntax.sml prints. `wf` is when the printer prints a tree: where fpSyntax.sml raises Unprintable, wf is false. *)
Theory fpAst
Ancestors
  string list rich_list


(* ---- The tree ---- *)

Datatype:
  pat = PWild | PVar string | PCon string (pat list) | PTuple (pat list) | PNum string | PSucc string
End

Datatype:
  ty = TCon string (ty list) | TVar string | TFun (ty list) ty | TTuple (ty list) | TArray ty expr
  ;
  expr = Id string | Num string | Str string | Bool bool | Call expr (expr list) | Field expr string | Index expr expr
       | With expr ((string # expr) list) | Not expr | Neg expr | Bin string expr expr | If expr expr expr
       | Match expr ((pat # expr) list) | Let pat expr expr | Tuple (expr list) | ListLit (expr list)
       | Quant string ((ty # string) list) expr | Lambda ((ty # string) list) expr | SetOf expr expr
End

Datatype:
  reason = RName string | RCall string (expr list) | RWith expr
End

Datatype:
  stmt = Have expr (reason list) | CallS string (expr list) (reason list) | By (reason list) | Contradiction
       | LetS string expr | IfS expr (stmt list) (stmt list option) | MatchS expr ((pat list # stmt list) list)
       | Assert expr | Decl ty string expr | Assign expr string expr | Incr expr string | Return expr
       | While expr (expr list # expr option) (stmt list)
       | For stmt expr stmt (expr list # expr option) (stmt list)
End

Datatype:
  body = Import (string list)
       | Spec string ty ((string list # ty # string) list) (stmt list)
       | Theorem string ((string list # ty # string) list) (expr list) (expr option) expr (stmt list)
       | Example (stmt list)
       | Func string ty ((string list # ty # string) list) (expr list) (expr list) (stmt list)
       | Struct string ((ty # string) list)
End

Datatype:
  item = Item (string list) body
End

(* ---- Tokens ---- *)

Datatype:
  tok = ID string | TYV string | NUMT string | STR string | SYM string | CMT string
End

Definition keywords_def:
  keywords = ["spec"; "theorem"; "example"; "assert"; "requires"; "ensures"; "decreases"; "invariant"; "have"; "by";
              "if"; "else"; "match"; "return"; "let"; "in"; "forall"; "exists"; "where"; "and"; "or"; "not"; "implies";
              "true"; "false"; "with"; "fn"; "import"; "for"; "while"; "contradiction"; "read"; "write"; "subset"; "struct"]
End

Definition is_kw_def:
  is_kw s = MEM s keywords
End

Definition sym2_def:
  sym2 = ["=>"; "->"; "=="; "!="; "<="; ">="; "++"; "--"; "+="; "-="]
End

Definition sym1_def:
  sym1 = ["("; ")"; "{"; "}"; "["; "]"; ","; ";"; "."; ":"; "<"; ">"; "+"; "-"; "*"; "/"; "%"; "="; "|"]
End

Definition is_id_start_def:
  is_id_start c <=> isAlpha c \/ c = #"_"
End

Definition is_id_char_def:
  is_id_char c <=> isAlphaNum c \/ c = #"_"
End

(* A name is one ID token: a letter or _, letters, digits and _, then primes. Defined so that EVAL decides it;
   valid_id_ex says it as the definition above. *)
Definition id_tail_def:
  id_tail [] = T /\
  id_tail (c :: cs) = if is_id_char c then id_tail cs else EVERY ($= #"'") (c :: cs)
End

Definition valid_id_def:
  valid_id s <=> case s of [] => F | c :: cs => is_id_start c /\ id_tail cs
End

Theorem id_tail_ex:
  !cs. id_tail cs <=> ?a b. cs = a ++ b /\ EVERY is_id_char a /\ EVERY ($= #"'") b
Proof
  `~is_id_char #"'"` by EVAL_TAC >>
  Induct >> rw[id_tail_def] >> eq_tac >> rw[] >>
  TRY (qexists_tac `h :: a` >> qexists_tac `b` >> simp[] >> NO_TAC) >>
  TRY (qexists_tac `[]` >> simp[] >> NO_TAC) >>
  Cases_on `a` >> fs[] >> rw[] >> fs[] >> metis_tac[]
QED

Theorem valid_id_ex:
  valid_id s <=> ?c a b. s = c :: a ++ b /\ is_id_start c /\ EVERY is_id_char a /\ EVERY ($= #"'") b
Proof
  Cases_on `s` >> rw[valid_id_def, id_tail_ex] >> metis_tac[]
QED

Definition good_name_def:
  good_name s <=> valid_id s /\ ~is_kw s
End

Definition valid_num_def:
  valid_num s <=> s <> "" /\ EVERY isDigit s
End

Definition valid_tyv_def:
  valid_tyv s <=> case s of q :: c :: a => q = #"'" /\ is_id_start c /\ EVERY is_id_char a | _ => F
End

Theorem valid_tyv_ex:
  valid_tyv s <=> ?c a. s = #"'" :: c :: a /\ is_id_start c /\ EVERY is_id_char a
Proof
  rw[valid_tyv_def] >> BasicProvers.EVERY_CASE_TAC >> fs[]
QED

(* A string literal: no quote and no line break inside. *)
Definition valid_str_def:
  valid_str s <=> EVERY (\c. c <> #"\"" /\ c <> #"\n") s
End

(* ---- The printer, as pieces ---- *)

Datatype:
  piece = Tk tok | Ws string
End

Definition text_def:
  text (ID s) = s /\ text (TYV s) = s /\ text (NUMT s) = s /\ text (STR s) = "\"" ++ s ++ "\"" /\ text (SYM s) = s /\
  text (CMT d) = "//" ++ (if d = "" then "" else " " ++ d)
End

Definition render_def:
  render [] = "" /\
  render (Tk t :: ps) = text t ++ render ps /\
  render (Ws w :: ps) = w ++ render ps
End

Definition toks_def:
  toks [] = [] /\
  toks (Tk t :: ps) = t :: toks ps /\
  toks (Ws w :: ps) = toks ps
End

Overload sp = ``Ws " "``
Overload nl = ``Ws "\n"``
Overload sy = ``\s. Tk (SYM s)``
Overload kw = ``\s. Tk (ID s)``

Definition paren_def:
  paren b ps = if b then [sy "("] ++ ps ++ [sy ")"] else ps
End

Definition bprec_def:
  bprec op =
    if op = "implies" then 1n else if op = "or" then 2 else if op = "and" then 3
    else if op = "+" \/ op = "-" then 6 else if op = "*" \/ op = "/" \/ op = "%" then 7 else 5
End

(* The context each operand is printed in: one more on the side that does not group. Comparisons do not chain. *)
Definition lctx_def:
  lctx op = let p = bprec op in if p <= 3 then p + 1 else if p = 5 then 6 else p
End

Definition rctx_def:
  rctx op = let p = bprec op in if p <= 3 then p else if p = 5 then 6 else p + 1
End

Definition optok_def:
  optok op = if op = "implies" \/ op = "or" \/ op = "and" \/ op = "in" \/ op = "subset" then ID op else SYM op
End

(* implies 1, or 2, and 3, not 4, comparisons 5, + - 6, * / % 7, unary - 8, postfix 9, atoms 10. The forms that extend as far
   right as they can are 0. *)
Definition prec_def:
  prec (Bin op l r) = bprec op /\ prec (Not a) = 4 /\ prec (Neg a) = 8 /\
  prec (Call f a) = 9 /\ prec (Field r f) = 9 /\ prec (Index a i) = 9 /\ prec (With r fs) = 9 /\
  prec (If c a b) = 0 /\ prec (Let p v b) = 0 /\ prec (Quant q bs b) = 0 /\ prec (Lambda bs b) = 0 /\
  prec (Id x) = 10 /\ prec (Num n) = 10 /\ prec (Str s) = 10 /\ prec (Bool b) = 10 /\ prec (Match x arms) = 10 /\ prec (Tuple es) = 10 /\
  prec (ListLit es) = 10 /\ prec (SetOf x c) = 10
End

Definition ppat_def:
  ppat PWild = [kw "_"] /\
  ppat (PVar v) = [kw v] /\
  ppat (PCon c ps) = [kw c; sy "("] ++ ppats ps ++ [sy ")"] /\
  ppat (PTuple ps) = [sy "("] ++ ppats ps ++ [sy ")"] /\
  ppat (PNum n) = [Tk (NUMT n)] /\
  ppat (PSucc v) = [kw v; sp; sy "+"; sp; Tk (NUMT "1")] /\
  ppats [] = [] /\
  ppats (p :: ps) = ppat p ++ (if ps = [] then [] else [sy ","; sp] ++ ppats ps)
End

Definition pe_def:
  (pty (TCon n ts) = if ts = [] /\ valid_num n then [Tk (NUMT n)]
                     else if ts = [] then [kw n] else [kw n; sy "<"] ++ ptys ts ++ [sy ">"]) /\
  (pty (TVar v) = [Tk (TYV v)]) /\
  (pty (TFun ts r) = [kw "fn"; sy "("] ++ ptys ts ++ [sy ")"; sp; sy "->"; sp] ++ pty r) /\
  (pty (TTuple ts) = [sy "("] ++ ptys ts ++ [sy ")"]) /\
  (pty (TArray t e) = pty t ++ [sy "["] ++ pe 0 e ++ [sy "]"]) /\
  (pe k (Id x) = [kw x]) /\
  (pe k (Num n) = [Tk (NUMT n)]) /\
  (pe k (Str s) = [Tk (STR s)]) /\
  (pe k (Bool b) = [kw (if b then "true" else "false")]) /\
  (pe k (Call f args) = paren (9 < k) (pe 9 f ++ [sy "("] ++ pes args ++ [sy ")"])) /\
  (pe k (Field r f) = paren (9 < k) (pe 9 r ++ [sy "."; kw f])) /\
  (pe k (Index a i) = paren (9 < k) (pe 9 a ++ [sy "["] ++ pe 0 i ++ [sy "]"])) /\
  (pe k (With r fs) = paren (9 < k) (pe 9 r ++ [sp; kw "with"; sp; sy "{"; sp] ++ pfields fs ++ [sp; sy "}"])) /\
  (pe k (Not a) = paren (4 < k) ([kw "not"; sp] ++ pe 4 a)) /\
  (pe k (Neg a) = paren (8 < k) ([sy "-"] ++ pe 9 a)) /\
  (pe k (Bin op l r) = paren (bprec op < k) (pe (lctx op) l ++ [sp; Tk (optok op); sp] ++ pe (rctx op) r)) /\
  (pe k (If c a b) = paren (0 < k) ([kw "if"; sp; sy "("] ++ pe 0 c ++ [sy ")"; sp] ++ pe 0 a ++
                                     [sp; kw "else"; sp] ++ pe 0 b)) /\
  (pe k (Match x arms) = [kw "match"; sp; sy "("] ++ pe 0 x ++ [sy ")"; sp; sy "{"; sp] ++ parms arms ++ [sp; sy "}"]) /\
  (pe k (Let p v b) = paren (0 < k) ([kw "let"; sp] ++ ppat p ++ [sp; sy "="; sp] ++ pe 6 v ++ [sp; kw "in"; sp] ++
                                      pe 0 b)) /\
  (pe k (Tuple es) = [sy "("] ++ pes es ++ [sy ")"]) /\
  (pe k (ListLit es) = [sy "["] ++ pes es ++ [sy "]"]) /\
  (pe k (Quant q bs b) = paren (0 < k) ([kw q; sp] ++ pbinds bs ++ [sp; kw "where"; sp] ++ pe 0 b)) /\
  (pe k (Lambda bs b) = paren (0 < k) ([kw "fn"; sp; sy "("] ++ pbinds bs ++ [sy ")"; sp; sy "=>"; sp] ++ pe 0 b)) /\
  (pe k (SetOf x c) = [sy "{"; sp] ++ pe 0 x ++ [sp; sy "|"; sp] ++ pe 0 c ++ [sp; sy "}"]) /\
  (ptys [] = []) /\
  (ptys (t :: ts) = pty t ++ (if ts = [] then [] else [sy ","; sp] ++ ptys ts)) /\
  (pes [] = []) /\
  (pes (e :: es) = pe 0 e ++ (if es = [] then [] else [sy ","; sp] ++ pes es)) /\
  (pfields [] = []) /\
  (pfields ((f, v) :: fs) = [kw f; sp; sy "="; sp] ++ pe 0 v ++ (if fs = [] then [] else [sy ","; sp] ++ pfields fs)) /\
  (parms [] = []) /\
  (parms ((p, v) :: arms) = ppat p ++ [sp; sy "=>"; sp] ++ pe 0 v ++
                            (if arms = [] then [] else [sy ","; sp] ++ parms arms)) /\
  (pbinds [] = []) /\
  (pbinds ((t, x) :: bs) = pty t ++ [sp; kw x] ++ (if bs = [] then [] else [sy ","; sp] ++ pbinds bs))
Termination
  WF_REL_TAC `measure (\x. case x of
                 INL t => ty_size t
               | INR (INL (k, e)) => expr_size e
               | INR (INR (INL ts)) => list_size ty_size ts
               | INR (INR (INR (INL es))) => list_size expr_size es
               | INR (INR (INR (INR (INL fs)))) => list_size (pair_size (list_size char_size) expr_size) fs
               | INR (INR (INR (INR (INR (INL a))))) => list_size (pair_size pat_size expr_size) a
               | INR (INR (INR (INR (INR (INR bs))))) => list_size (pair_size ty_size (list_size char_size)) bs)` >>
  rw[fetch "-" "ty_size_def"]
End

Definition pcommas_def:
  pcommas f [] = [] /\
  pcommas f (x :: xs) = f x ++ (if xs = [] then [] else [sy ","; sp] ++ pcommas f xs)
End

Definition preason_def:
  preason (RName n) = [kw n] /\
  preason (RCall n args) = [kw n; sy "("] ++ pes args ++ [sy ")"] /\
  preason (RWith e) = [kw "with"; sp] ++ pe 0 e
End

Definition pby_def:
  pby rs = if rs = [] then [] else [sp; kw "by"; sp] ++ pcommas preason rs
End

(* The patterns of an arm of a match statement, which may name several cases: Halt | Li | Mov. *)
Definition pchoice_def:
  pchoice [] = [] /\
  pchoice (p :: ps) = ppat p ++ (if ps = [] then [] else [sp; sy "|"; sp] ++ pchoice ps)
End

Definition ind_def:
  ind n = if n = 0 then [] else [Ws (REPLICATE (4 * n) #" ")]
End

Definition psimple_def:
  psimple (Decl t x e) = pty t ++ [sp; kw x; sp; sy "="; sp] ++ pe 0 e /\
  psimple (Assign l op r) = pe 0 l ++ [sp; sy op; sp] ++ pe 0 r /\
  psimple (Incr l op) = pe 0 l ++ [sy op] /\
  psimple (CallS f args rs) = [kw f; sy "("] ++ pes args ++ [sy ")"] ++ pby rs /\
  psimple _ = []
End

Definition ploopspec_def:
  ploopspec n (invs, dec) =
    FLAT (MAP (\i. [nl] ++ ind (n + 1) ++ [kw "invariant"; sp] ++ pe 0 i) invs) ++
    (case dec of SOME d => [nl] ++ ind (n + 1) ++ [kw "decreases"; sp] ++ pe 0 d | NONE => [])
End

Definition is_single_if_def:
  is_single_if [IfS c a b] = T /\ is_single_if _ = F
End

(* praw n s: a statement without its indentation and its line end. *)
Definition praw_def:
  (praw n (Have e rs) = [kw "have"; sp] ++ pe 0 e ++ pby rs ++ [sy ";"]) /\
  (praw n (By rs) = [kw "by"; sp] ++ pcommas preason rs ++ [sy ";"]) /\
  (praw n Contradiction = [kw "contradiction"; sy ";"]) /\
  (praw n (LetS x e) = [kw "let"; sp; kw x; sp; sy "="; sp] ++ pe 0 e ++ [sy ";"]) /\
  (praw n (Assert e) = [kw "assert"; sp] ++ pe 0 e ++ [sy ";"]) /\
  (praw n (Return e) = [kw "return"; sp] ++ pe 0 e ++ [sy ";"]) /\
  (praw n (IfS c a b) = [kw "if"; sp; sy "("] ++ pe 0 c ++ [sy ")"; sp] ++ pblock n a ++ pelse n b) /\
  (praw n (MatchS e arms) = [kw "match"; sp; sy "("] ++ pe 0 e ++ [sy ")"; sp; sy "{"; nl] ++ psarms (n + 1) arms ++
                            ind n ++ [sy "}"]) /\
  (praw n (While c l b) = [kw "while"; sp; sy "("] ++ pe 0 c ++ [sy ")"] ++ ploopspec n l ++ [nl] ++ ind n ++ pblock n b) /\
  (praw n (For i c x l b) = [kw "for"; sp; sy "("] ++ psimple i ++ [sy ";"; sp] ++ pe 0 c ++ [sy ";"; sp] ++
                            psimple x ++ [sy ")"] ++ ploopspec n l ++ [nl] ++ ind n ++ pblock n b) /\
  (praw n (Decl t x e) = psimple (Decl t x e) ++ [sy ";"]) /\
  (praw n (Assign l op r) = psimple (Assign l op r) ++ [sy ";"]) /\
  (praw n (Incr l op) = psimple (Incr l op) ++ [sy ";"]) /\
  (praw n (CallS f args rs) = psimple (CallS f args rs) ++ [sy ";"]) /\
  (pblock n ss = if ss = [] then [sy "{"; sp; sy "}"] else [sy "{"; nl] ++ pstmts (n + 1) ss ++ ind n ++ [sy "}"]) /\
  (pstmts m [] = []) /\
  (pstmts m (s :: ss) = ind m ++ praw m s ++ [nl] ++ pstmts m ss) /\
  (pelse n NONE = []) /\
  (pelse n (SOME ss) = [sp; kw "else"; sp] ++ pelse1 n ss) /\
  (pelse1 n [] = pblock n []) /\
  (pelse1 n (s :: ss) = if is_single_if (s :: ss) then praw n s else pblock n (s :: ss)) /\
  (psarms m [] = []) /\
  (psarms m ((ps, b) :: arms) = ind m ++ pchoice ps ++ [sp; sy "=>"; sp] ++ pblock m b ++ [nl] ++ psarms m arms)
Termination
  WF_REL_TAC `measure (\x. case x of
                 INL (n, s) => 4 * stmt_size s
               | INR (INL (n, ss)) => 4 * list_size stmt_size ss + 1
               | INR (INR (INL (m, ss))) => 4 * list_size stmt_size ss
               | INR (INR (INR (INL (n, b)))) => 4 * option_size (list_size stmt_size) b + 3
               | INR (INR (INR (INR (INL (n, ss))))) => 4 * list_size stmt_size ss + 2
               | INR (INR (INR (INR (INR (m, a))))) => 4 * list_size (pair_size (list_size pat_size) (list_size stmt_size)) a + 3)` >>
  rw[fetch "-" "stmt_size_def"]
End

Definition pparam_def:
  pparam (ms, t, x) = FLAT (MAP (\m. [kw m; sp]) ms) ++ pty t ++ [sp; kw x]
End

Definition preqs_def:
  preqs word es = FLAT (MAP (\e. [Ws "    "; kw word; Ws (if word = "ensures" then "  " else " ")] ++ pe 0 e ++ [nl]) es)
End

Definition pbody_def:
  pbody (Import ns) = [kw "import"; sp] ++ pcommas (\n. [kw n]) ns ++ [sy ";"; nl] /\
  pbody (Spec x t ps b) = [kw "spec"; sp] ++ pty t ++ [sp; kw x; sy "("] ++ pcommas pparam ps ++ [sy ")"; sp] ++
                          pblock 0 b ++ [nl] /\
  pbody (Theorem x ps rs d e b) =
    [kw "theorem"; sp; kw x; sy "("] ++ pcommas pparam ps ++ [sy ")"; nl] ++ preqs "requires" rs ++
    (case d of SOME d => [Ws "    "; kw "decreases"; sp] ++ pe 0 d ++ [nl] | NONE => []) ++
    preqs "ensures" [e] ++ pblock 0 b ++ [nl] /\
  pbody (Example b) = [kw "example"; sp] ++ pblock 0 b ++ [nl] /\
  pbody (Func x t ps rs es b) =
    pty t ++ [sp; kw x; sy "("] ++ pcommas pparam ps ++ [sy ")"; nl] ++ preqs "requires" rs ++ preqs "ensures" es ++
    pblock 0 b ++ [nl] /\
  pbody (Struct x fs) =
    [kw "struct"; sp; kw x; sp; sy "{"; nl] ++ FLAT (MAP (\(t, f). [Ws "    "] ++ pty t ++ [sp; kw f; sy ";"; nl]) fs) ++
    [sy "}"; nl]
End

Definition pitem_def:
  pitem (Item docs b) = FLAT (MAP (\d. [Tk (CMT d); nl]) docs) ++ pbody b
End

Definition pfile_def:
  pfile [] = [] /\
  pfile (i :: is) = pitem i ++ (if is = [] then [] else [nl] ++ pfile is)
End

Definition print_file_def:
  print_file f = render (pfile f)
End

(* ---- When the printer prints a tree ---- *)

Definition ops_def:
  ops = ["implies"; "or"; "and"; "=="; "!="; "<"; "<="; ">"; ">="; "in"; "subset"; "+"; "-"; "*"; "/"; "%"]
End

Definition is_tfun_def:
  is_tfun (TFun ts r) = T /\ is_tfun _ = F
End

Definition wf_pat_def:
  wf_pat PWild = T /\
  wf_pat (PVar v) = (good_name v /\ v <> "_") /\
  wf_pat (PCon c ps) = (good_name c /\ c <> "_" /\ wf_pats ps) /\
  wf_pat (PTuple ps) = (2 <= LENGTH ps /\ wf_pats ps) /\
  wf_pat (PNum n) = valid_num n /\
  wf_pat (PSucc v) = (good_name v /\ v <> "_") /\
  wf_pats [] = T /\
  wf_pats (p :: ps) = (wf_pat p /\ wf_pats ps)
End

Definition wf_def:
  (wf_ty (TCon n ts) = if ts = [] /\ valid_num n then T else good_name n /\ wf_tys ts) /\
  (wf_ty (TVar v) = valid_tyv v) /\
  (wf_ty (TFun ts r) = (wf_tys ts /\ wf_ty r)) /\
  (wf_ty (TTuple ts) = (2 <= LENGTH ts /\ wf_tys ts)) /\
  (wf_ty (TArray t e) = (~is_tfun t /\ wf_ty t /\ wf_e e)) /\
  (wf_e (Id x) = good_name x) /\
  (wf_e (Num n) = valid_num n) /\
  (wf_e (Str s) = valid_str s) /\
  (wf_e (Bool b) = T) /\
  (wf_e (Call f args) = (wf_e f /\ wf_es args)) /\
  (wf_e (Field r f) = (wf_e r /\ good_name f)) /\
  (wf_e (Index a i) = (wf_e a /\ wf_e i)) /\
  (wf_e (With r fs) = (wf_e r /\ fs <> [] /\ wf_fields fs)) /\
  (wf_e (Not a) = wf_e a) /\
  (wf_e (Neg a) = wf_e a) /\
  (wf_e (Bin op l r) = (MEM op ops /\ wf_e l /\ wf_e r)) /\
  (wf_e (If c a b) = (wf_e c /\ wf_e a /\ wf_e b)) /\
  (wf_e (Match x arms) = (wf_e x /\ arms <> [] /\ wf_arms arms)) /\
  (wf_e (Let p v b) = (wf_pat p /\ wf_e v /\ wf_e b)) /\
  (wf_e (Tuple es) = (2 <= LENGTH es /\ wf_es es)) /\
  (wf_e (ListLit es) = wf_es es) /\
  (wf_e (Quant q bs b) = ((q = "forall" \/ q = "exists") /\ bs <> [] /\ wf_binds bs /\ wf_e b)) /\
  (wf_e (Lambda bs b) = (wf_binds bs /\ wf_e b)) /\
  (wf_e (SetOf x c) = (wf_e x /\ wf_e c)) /\
  (wf_tys [] = T) /\ (wf_tys (t :: ts) = (wf_ty t /\ wf_tys ts)) /\
  (wf_es [] = T) /\ (wf_es (e :: es) = (wf_e e /\ wf_es es)) /\
  (wf_fields [] = T) /\ (wf_fields ((f, v) :: fs) = (good_name f /\ wf_e v /\ wf_fields fs)) /\
  (wf_arms [] = T) /\ (wf_arms ((p, v) :: arms) = (wf_pat p /\ wf_e v /\ wf_arms arms)) /\
  (wf_binds [] = T) /\ (wf_binds ((t, x) :: bs) = (wf_ty t /\ good_name x /\ wf_binds bs))
End

Definition wf_reason_def:
  wf_reason (RName n) = good_name n /\
  wf_reason (RCall n args) = (good_name n /\ wf_es args) /\
  wf_reason (RWith e) = wf_e e
End

(* What may be assigned to: a variable, a field of one, an element of one. *)
Definition is_lvalue_def:
  is_lvalue (Id x) = T /\
  is_lvalue (Field r f) = is_lvalue r /\
  is_lvalue (Index a i) = is_lvalue a /\
  is_lvalue _ = F
End

Definition wf_simple_def:
  wf_simple (Decl t x e) = (wf_ty t /\ good_name x /\ wf_e e) /\
  wf_simple (Assign l op r) = (is_lvalue l /\ wf_e l /\ MEM op ["="; "+="; "-="] /\ wf_e r) /\
  wf_simple (Incr l op) = (is_lvalue l /\ wf_e l /\ MEM op ["++"; "--"]) /\
  wf_simple (CallS f args rs) = (good_name f /\ wf_es args /\ EVERY wf_reason rs) /\
  wf_simple _ = F
End

Definition wf_loop_def:
  wf_loop (invs, dec) = (EVERY wf_e invs /\ (case dec of SOME d => wf_e d | NONE => T))
End

Definition wf_stmt_def:
  (wf_stmt (Have e rs) = (wf_e e /\ EVERY wf_reason rs)) /\
  (wf_stmt (By rs) = (rs <> [] /\ EVERY wf_reason rs)) /\
  (wf_stmt Contradiction = T) /\
  (wf_stmt (LetS x e) = (good_name x /\ wf_e e)) /\
  (wf_stmt (Assert e) = wf_e e) /\
  (wf_stmt (Return e) = wf_e e) /\
  (wf_stmt (IfS c a b) = (wf_e c /\ wf_stmts a /\ wf_else b)) /\
  (wf_stmt (MatchS e arms) = (wf_e e /\ wf_sarms arms)) /\
  (wf_stmt (While c l b) = (wf_e c /\ wf_loop l /\ wf_stmts b)) /\
  (wf_stmt (For i c x l b) = (wf_simple i /\ wf_e c /\ wf_simple x /\ wf_loop l /\ wf_stmts b)) /\
  (wf_stmt (Decl t x e) = wf_simple (Decl t x e)) /\
  (wf_stmt (Assign l op r) = wf_simple (Assign l op r)) /\
  (wf_stmt (Incr l op) = wf_simple (Incr l op)) /\
  (wf_stmt (CallS f args rs) = wf_simple (CallS f args rs)) /\
  (wf_stmts [] = T) /\ (wf_stmts (s :: ss) = (wf_stmt s /\ wf_stmts ss)) /\
  (wf_else NONE = T) /\ (wf_else (SOME ss) = wf_stmts ss) /\
  (wf_sarms [] = T) /\ (wf_sarms ((ps, b) :: arms) = (ps <> [] /\ EVERY wf_pat ps /\ wf_stmts b /\ wf_sarms arms))
End

Definition wf_param_def:
  wf_param (ms, t, x) = (EVERY (\m. m = "read" \/ m = "write") ms /\ wf_ty t /\ good_name x)
End

Definition wf_body_def:
  wf_body (Import ns) = (ns <> [] /\ EVERY good_name ns) /\
  wf_body (Spec x t ps b) = (good_name x /\ wf_ty t /\ EVERY wf_param ps /\ wf_stmts b) /\
  wf_body (Theorem x ps rs d e b) =
    (good_name x /\ EVERY wf_param ps /\ EVERY wf_e rs /\ (case d of SOME d => wf_e d | NONE => T) /\ wf_e e /\
     wf_stmts b) /\
  wf_body (Example b) = wf_stmts b /\
  wf_body (Func x t ps rs es b) =
    (good_name x /\ wf_ty t /\ EVERY wf_param ps /\ EVERY wf_e rs /\ EVERY wf_e es /\ wf_stmts b) /\
  wf_body (Struct x fs) = (good_name x /\ fs <> [] /\ EVERY (\(t, f). wf_ty t /\ good_name f) fs)
End

Definition wf_item_def:
  wf_item (Item docs b) = (EVERY (\d. ~MEM #"\n" d) docs /\ wf_body b)
End

Definition wf_file_def:
  wf_file f = EVERY wf_item f
End
