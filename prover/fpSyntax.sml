(* The surface language: its abstract syntax, a lexer, a parser and a printer. grammar.md is the grammar this implements.

   Nothing here knows about HOL. The parser and the printer are inverses: parse (print f) = f for every file f the printer
   accepts, comments inside items and the line numbers aside. That is proved of the same functions written in HOL, in
   proof/ (see roundtrip.md), and test/sameScript.sml tests that these are those functions. *)
structure fpSyntax =
struct

(* ---- Abstract syntax ---- *)

datatype ty =
    TCon of string * ty list            (* num, word64, list<word8>, hosts<'w>; a number, 64, is a numeric type *)
  | TVar of string                      (* 'w, stored with its quote *)
  | TFun of ty list * ty                (* fn(num, num) -> bool, curried *)
  | TTuple of ty list                   (* (word64, 'w) *)
  | TArray of ty * expr                 (* u8[W] *)

and pat =
    PWild                               (* _ *)
  | PVar of string                      (* a variable, or a constructor with no arguments *)
  | PCon of string * pat list           (* Some(x) *)
  | PTuple of pat list                  (* (a, b) *)
  | PNum of string                      (* 0 *)
  | PSucc of string                     (* n + 1 *)

and expr =
    Id of string
  | Num of string
  | Str of string                       (* "host": no " and no line break inside *)
  | Bool of bool
  | Call of expr * expr list            (* f(a, b) *)
  | Field of expr * string              (* s.pc *)
  | Index of expr * expr                (* a[i] *)
  | With of expr * (string * expr) list (* s with { pc = 0, fuel = 1 } *)
  | Not of expr
  | Neg of expr
  | Bin of string * expr * expr         (* implies or and == != < <= > >= in subset + - * / % *)
  | If of expr * expr * expr            (* if (c) a else b *)
  | Match of expr * (pat * expr) list   (* match (e) { p => a, q => b } *)
  | Let of pat * expr * expr            (* let (a, b) = e in body *)
  | Tuple of expr list
  | ListLit of expr list                (* [a, b] *)
  | Quant of string * (ty * string) list * expr   (* forall / exists num i, num j where body *)
  | Lambda of (ty * string) list * expr (* fn (num x) => body *)
  | SetOf of expr * expr                (* { e | condition } *)

datatype reason =
    RName of string                     (* a fact: a theorem or a definition *)
  | RCall of string * expr list         (* a method, simplify(a, b), or cases(x) *)
  | RWith of expr                       (* with e: the witness of an exists *)

type loopspec = {invariants : expr list, decreases : expr option}

datatype stmt = St of int * stmt'       (* its line *)
and stmt' =
    Have of expr * reason list          (* have e by r;  no reasons: have e; *)
  | CallS of string * expr list * reason list    (* a lemma used, or a function called *)
  | By of reason list                   (* by r;  the goal follows *)
  | Contradiction
  | LetS of string * expr               (* let x = e; *)
  | IfS of expr * stmt list * stmt list option
  | MatchS of expr * (pat list * stmt list) list    (* an arm may name several cases: Halt | Li | Mov => { ... } *)
  | Assert of expr
  | Decl of ty * string * expr          (* i64 x = 0; *)
  | Assign of expr * string * expr      (* x = e;  x += e;  x -= e; *)
  | Incr of expr * string               (* x++;  x--; *)
  | Return of expr
  | While of expr * loopspec * stmt list
  | For of stmt * expr * stmt * loopspec * stmt list

type param = string list * ty * string  (* modifiers (read, write), type, name *)

datatype item = Item of int * string list * item'   (* line, the // comment lines just above it *)
and item' =
    Import of string list
  | Spec of {name : string, ret : ty, params : param list, body : stmt list}
  | Theorem of {name : string, params : param list, requires : expr list, decreases : expr option, ensures : expr,
                body : stmt list, lines : int list}   (* lines: where each requires starts, then the ensures; [] if not known *)
  | Example of stmt list
  | Func of {name : string, ret : ty, params : param list, requires : expr list, ensures : expr list, body : stmt list}
  | Struct of {name : string, fields : (ty * string) list}    (* struct hblk { word64 tb; list<word64> caps; } *)

(* For comparing what was parsed with what was printed: line numbers do not count. *)
fun strip_stmt (St (_, s)) = St (0, strip_stmt' s)
and strip_stmt' s =
  case s of
    IfS (c, a, b) => IfS (c, map strip_stmt a, Option.map (map strip_stmt) b)
  | MatchS (e, arms) => MatchS (e, map (fn (p, b) => (p, map strip_stmt b)) arms)
  | While (c, l, b) => While (c, l, map strip_stmt b)
  | For (i, c, n, l, b) => For (strip_stmt i, c, strip_stmt n, l, map strip_stmt b)
  | s => s
fun strip_item (Item (_, d, i)) =
  Item (0, d, case i of
                Spec r => Spec {name = #name r, ret = #ret r, params = #params r, body = map strip_stmt (#body r)}
              | Theorem r => Theorem {name = #name r, params = #params r, requires = #requires r, decreases = #decreases r,
                                      ensures = #ensures r, body = map strip_stmt (#body r), lines = []}
              | Example b => Example (map strip_stmt b)
              | Func r => Func {name = #name r, ret = #ret r, params = #params r, requires = #requires r,
                                ensures = #ensures r, body = map strip_stmt (#body r)}
              | i => i)

(* ---- Lexer ---- *)

datatype tok = ID of string | TYV of string | NUMT of string | STR of string | SYM of string | CMT of string | EOF

exception Syntax of string * int        (* message, line *)

val keywords =
  ["spec", "theorem", "example", "assert", "requires", "ensures", "decreases", "invariant", "have", "by", "if", "else",
   "match", "return", "let", "in", "forall", "exists", "where", "and", "or", "not", "implies", "true", "false", "with", "fn",
   "import", "for", "while", "contradiction", "read", "write", "subset", "struct"]
fun is_keyword s = List.exists (fn k => k = s) keywords

val symbols = ["=>", "->", "==", "!=", "<=", ">=", "++", "--", "+=", "-=", "(", ")", "{", "}", "[", "]", ",", ";", ".", ":",
               "<", ">", "+", "-", "*", "/", "%", "=", "|"]

fun is_id_start c = Char.isAlpha c orelse c = #"_"
fun is_id_char c = Char.isAlphaNum c orelse c = #"_"

fun lex (src : string) : (tok * int) list =
  let
    val n = size src
    fun at i = if i < n then String.sub (src, i) else #"\000"
    fun go i line acc =
      if i >= n then rev ((EOF, line) :: acc)
      else
        let val c = at i in
          if c = #"\n" then go (i + 1) (line + 1) acc
          else if Char.isSpace c then go (i + 1) line acc
          else if c = #"/" andalso at (i + 1) = #"/" then
            let fun eol j = if j >= n orelse at j = #"\n" then j else eol (j + 1)
                val j = eol i
                val text = String.substring (src, i + 2, j - i - 2)
                val text = if size text > 0 andalso String.sub (text, 0) = #" " then String.extract (text, 1, NONE) else text
            in go j line ((CMT text, line) :: acc) end
          else if c = #"/" andalso at (i + 1) = #"*" then
            let fun close j l = if j >= n then raise Syntax ("a /* comment is not closed", line)
                                else if at j = #"*" andalso at (j + 1) = #"/" then (j + 2, l)
                                else close (j + 1) (if at j = #"\n" then l + 1 else l)
                val (j, l) = close (i + 2) line
            in go j l acc end
          else if is_id_start c then
            let fun idend j = if is_id_char (at j) then idend (j + 1) else j
                fun primes j = if at j = #"'" then primes (j + 1) else j
                val j = primes (idend i)
            in go j line ((ID (String.substring (src, i, j - i)), line) :: acc) end
          else if c = #"'" andalso is_id_start (at (i + 1)) then
            let fun idend j = if is_id_char (at j) then idend (j + 1) else j
                val j = idend (i + 1)
            in go j line ((TYV (String.substring (src, i, j - i)), line) :: acc) end
          else if c = #"\"" then
            let fun close j = if j >= n then raise Syntax ("a string is not closed", line)
                              else if at j = #"\"" then j
                              else if at j = #"\n" then raise Syntax ("a string ends on the line it starts", line)
                              else close (j + 1)
                val j = close (i + 1)
            in go (j + 1) line ((STR (String.substring (src, i + 1, j - i - 1)), line) :: acc) end
          else if Char.isDigit c then
            let fun numend j = if Char.isDigit (at j) then numend (j + 1) else j
                val j = numend i
            in go j line ((NUMT (String.substring (src, i, j - i)), line) :: acc) end
          else
            case List.find (fn s => String.isPrefix s (String.extract (src, i, SOME (Int.min (2, n - i))))) symbols of
              SOME s => go (i + size s) line ((SYM s, line) :: acc)
            | NONE => raise Syntax ("unexpected character " ^ String.str c, line)
        end
  in go 0 1 [] end

fun tok_to_string t =
  case t of ID s => s | TYV s => s | NUMT s => s | STR s => "\"" ^ s ^ "\"" | SYM s => s | CMT _ => "a comment"
          | EOF => "the end of the file"

(* ---- Parser ---- *)

fun parse (src : string) : item list =
  let
    val toks = Vector.fromList (lex src)
    val pos = ref 0
    fun skip_cmts () = (case Vector.sub (toks, !pos) of (CMT _, _) => (pos := !pos + 1; skip_cmts ()) | _ => ())
    fun peek () = (skip_cmts (); #1 (Vector.sub (toks, !pos)))
    fun peek2 () =
      let val _ = skip_cmts ()
          fun next i = case Vector.sub (toks, i) of (CMT _, _) => next (i + 1) | _ => i
          val i = !pos
      in case Vector.sub (toks, i) of (EOF, _) => EOF | _ => #1 (Vector.sub (toks, next (i + 1))) end
    fun line () = (skip_cmts (); #2 (Vector.sub (toks, !pos)))
    fun advance () = (skip_cmts (); pos := !pos + 1)
    fun fail msg = raise Syntax (msg ^ ", found " ^ tok_to_string (peek ()), line ())
    fun is_sym s = peek () = SYM s
    fun is_kw s = peek () = ID s
    fun sym s = if is_sym s then advance () else fail ("expected " ^ s)
    fun kw s = if is_kw s then advance () else fail ("expected " ^ s)
    fun ident () = case peek () of
                     ID s => if is_keyword s then fail "expected a name" else (advance (); s)
                   | _ => fail "expected a name"
    fun comma_list close item =
      if is_sym close then (advance (); [])
      else let fun more acc = let val x = item () in
                                if is_sym "," then (advance (); more (x :: acc)) else (sym close; rev (x :: acc)) end
           in more [] end

    (* Types *)
    fun ty () =
      let val base =
            case peek () of
              TYV v => (advance (); TVar v)
            | NUMT n => (advance (); TCon (n, []))
            | ID "fn" => (advance (); sym "("; let val args = comma_list ")" ty in sym "->"; TFun (args, ty ()) end)
            | SYM "(" => (advance ();
                          let val ts = comma_list ")" ty in
                            case ts of [t] => t | _ => TTuple ts end)
            | ID _ => let val n = ident () in
                        if is_sym "<" then (advance (); TCon (n, comma_list ">" ty)) else TCon (n, []) end
            | _ => fail "expected a type"
          fun arrays t = if is_sym "[" then (advance (); let val e = expr false in sym "]"; arrays (TArray (t, e)) end)
                         else t
      in case base of TFun _ => base | _ => arrays base end

    (* Patterns *)
    and pat () =
      case peek () of
        ID "_" => (advance (); PWild)
      | NUMT n => (advance (); PNum n)
      | SYM "(" => (advance (); case comma_list ")" pat of [p] => p | ps => PTuple ps)
      | ID _ =>
          let val n = ident () in
            if is_sym "(" then (advance (); PCon (n, comma_list ")" pat))
            else if is_sym "+" andalso peek2 () = NUMT "1" then (advance (); advance (); PSucc n)
            else PVar n
          end
      | _ => fail "expected a pattern"

    (* Expressions, loosest first. no_in: inside the bound expression of a let, where `in` ends it. *)
    and expr no_in = implies no_in
    and implies ni = let val l = disj ni in if is_kw "implies" then (advance (); Bin ("implies", l, implies ni)) else l end
    and disj ni = let val l = conj ni in if is_kw "or" then (advance (); Bin ("or", l, disj ni)) else l end
    and conj ni = let val l = negation ni in if is_kw "and" then (advance (); Bin ("and", l, conj ni)) else l end
    and negation ni = if is_kw "not" then (advance (); Not (negation ni)) else compare ni
    and compare ni =
      let val l = sum ni
          val op_ = case peek () of
                      SYM s => if List.exists (fn x => x = s) ["==", "!=", "<", "<=", ">", ">="] then SOME s else NONE
                    | ID "in" => if ni then NONE else SOME "in"
                    | ID "subset" => SOME "subset"
                    | _ => NONE
      in case op_ of SOME o' => (advance (); Bin (o', l, sum ni)) | NONE => l end
    and sum ni =
      let fun loop l = case peek () of
                         SYM "+" => (advance (); loop (Bin ("+", l, product ni)))
                       | SYM "-" => (advance (); loop (Bin ("-", l, product ni)))
                       | _ => l
      in loop (product ni) end
    and product ni =
      let fun loop l = case peek () of
                         SYM s => if s = "*" orelse s = "/" orelse s = "%" then (advance (); loop (Bin (s, l, unary ni))) else l
                       | _ => l
      in loop (unary ni) end
    and unary ni = if is_sym "-" then (advance (); Neg (unary ni)) else postfix ni
    and postfix ni =
      let fun loop e =
            case peek () of
              SYM "(" => (advance (); loop (Call (e, comma_list ")" (fn () => expr false))))
            | SYM "." => (advance (); loop (Field (e, ident ())))
            | SYM "[" => (advance (); let val i = expr false in sym "]"; loop (Index (e, i)) end)
            | ID "with" =>
                (advance (); sym "{";
                 let val fs = comma_list "}" (fn () => let val f = ident () in sym "="; (f, expr false) end) in
                   if null fs then fail "a with needs at least one field" else loop (With (e, fs)) end)
            | _ => e
      in loop (primary ni) end
    and binders () =
      let fun one () = let val t = ty () in (t, ident ()) end
          fun more acc = let val b = one () in if is_sym "," then (advance (); more (b :: acc)) else rev (b :: acc) end
      in more [] end
    and primary ni =
      case peek () of
        NUMT n => (advance (); Num n)
      | STR s => (advance (); Str s)
      | ID "true" => (advance (); Bool true)
      | ID "false" => (advance (); Bool false)
      | ID "if" => (advance (); sym "(";
                    let val c = expr false val _ = sym ")" val a = expr ni val _ = kw "else" in If (c, a, expr ni) end)
      | ID "let" => (advance ();
                     let val p = pat () val _ = sym "=" val e = expr true val _ = kw "in" in Let (p, e, expr ni) end)
      | ID "forall" => (advance (); let val bs = binders () in kw "where"; Quant ("forall", bs, expr ni) end)
      | ID "exists" => (advance (); let val bs = binders () in kw "where"; Quant ("exists", bs, expr ni) end)
      | ID "fn" => (advance (); sym "(";
                    let val bs = comma_list ")" (fn () => let val t = ty () in (t, ident ()) end) in
                      sym "=>"; Lambda (bs, expr ni) end)
      | ID "match" => (advance (); sym "(";
                       let val e = expr false val _ = sym ")" val _ = sym "{"
                           val arms = comma_list "}" (fn () => let val p = pat () in sym "=>"; (p, expr false) end)
                       in Match (e, arms) end)
      | ID _ => Id (ident ())
      | SYM "(" => (advance ();
                    case comma_list ")" (fn () => expr false) of
                      [] => fail "expected an expression"
                    | [e] => e
                    | es => Tuple es)
      | SYM "[" => (advance (); ListLit (comma_list "]" (fn () => expr false)))
      | SYM "{" => (advance (); let val e = expr false val _ = sym "|" val c = expr false in sym "}"; SetOf (e, c) end)
      | _ => fail "expected an expression"

    (* Proofs and program statements *)
    fun reasons () =
      let fun one () =
            if is_kw "with" then (advance (); RWith (expr false))
            else let val n = ident () in
                   if is_sym "(" then (advance (); RCall (n, comma_list ")" (fn () => expr false))) else RName n end
          fun more acc = let val r = one () in if is_sym "," then (advance (); more (r :: acc)) else rev (r :: acc) end
      in more [] end
    fun opt_by () = if is_kw "by" then (advance (); reasons ()) else []
    fun loopspec () =
      let fun go invs dec =
            if is_kw "invariant" then (advance (); go (expr false :: invs) dec)
            else if is_kw "decreases" then
              (if Option.isSome dec then fail "one decreases per loop" else (advance (); go invs (SOME (expr false))))
            else {invariants = rev invs, decreases = dec}
      in go [] NONE end
    fun try_decl () =
      let val save = !pos in
        (let val t = ty () val n = ident () in
           if is_sym "=" then (advance (); SOME (Decl (t, n, expr false))) else (pos := save; NONE) end)
        handle Syntax _ => (pos := save; NONE)
      end
    (* A statement with no ;, as in the head of a for. *)
    fun simple () =
      case try_decl () of
        SOME d => d
      | NONE =>
          let val e = expr false in
            case peek () of
              SYM "=" => (advance (); Assign (e, "=", expr false))
            | SYM "+=" => (advance (); Assign (e, "+=", expr false))
            | SYM "-=" => (advance (); Assign (e, "-=", expr false))
            | SYM "++" => (advance (); Incr (e, "++"))
            | SYM "--" => (advance (); Incr (e, "--"))
            | _ => (case e of
                      Call (Id f, args) => CallS (f, args, opt_by ())
                    | _ => fail "expected a statement")
          end
    fun block () = (sym "{"; let fun go acc = if is_sym "}" then (advance (); rev acc) else go (stmt () :: acc) in go [] end)
    and stmt () =
      let val l = line () in
        St (l,
          case peek () of
            ID "have" => (advance (); let val e = expr false val r = opt_by () in sym ";"; Have (e, r) end)
          | ID "by" => (advance (); let val r = reasons () in sym ";"; By r end)
          | ID "contradiction" => (advance (); sym ";"; Contradiction)
          | ID "let" => (advance (); let val n = ident () val _ = sym "=" val e = expr false in sym ";"; LetS (n, e) end)
          | ID "assert" => (advance (); let val e = expr false in sym ";"; Assert e end)
          | ID "return" => (advance (); let val e = expr false in sym ";"; Return e end)
          | ID "if" => if_stmt ()
          | ID "match" =>
              (advance (); sym "(";
               let val e = expr false val _ = sym ")" val _ = sym "{"
                   fun arms acc = if is_sym "}" then (advance (); rev acc)
                                  else let val ps = choice () val _ = sym "=>" in arms ((ps, block ()) :: acc) end
                   and choice () = let val p = pat () in if is_sym "|" then (advance (); p :: choice ()) else [p] end
               in MatchS (e, arms []) end)
          | ID "while" =>
              (advance (); sym "(";
               let val c = expr false val _ = sym ")" val l = loopspec () in While (c, l, block ()) end)
          | ID "for" =>
              (advance (); sym "(";
               let val i = St (line (), simple ()) val _ = sym ";" val c = expr false val _ = sym ";"
                   val n = St (line (), simple ()) val _ = sym ")" val l = loopspec ()
               in For (i, c, n, l, block ()) end)
          | _ => let val s = simple () in sym ";"; s end)
      end
    and if_stmt () =
      (kw "if"; sym "(";
       let val c = expr false val _ = sym ")" val a = block ()
           val b = if is_kw "else" then
                     (advance (); if is_kw "if" then let val l = line () in SOME [St (l, if_stmt ())] end else SOME (block ()))
                   else NONE
       in IfS (c, a, b) end)

    fun param () =
      let fun mods acc = if is_kw "read" orelse is_kw "write" then
                           let val m = tok_to_string (peek ()) in advance (); mods (m :: acc) end
                         else rev acc
          val ms = mods [] val t = ty ()
      in (ms, t, ident ()) end
    fun params () = (sym "("; comma_list ")" param)

    fun item () =
      let
        fun docs acc = case Vector.sub (toks, !pos) of
                         (CMT c, _) => (pos := !pos + 1; docs (c :: acc))
                       | _ => rev acc
        val d = docs []
        val l = line ()
      in
        if peek () = EOF then
          NONE    (* comments after the last item belong to nothing, and are dropped *)
        else SOME (Item (l, d,
          case peek () of
            ID "import" =>
              (advance ();
               let fun more acc = let val n = ident () in if is_sym "," then (advance (); more (n :: acc)) else rev (n :: acc) end
                   val ns = more []
               in sym ";"; Import ns end)
          | ID "spec" =>
              (advance (); let val r = ty () val n = ident () val ps = params () in
                             Spec {name = n, ret = r, params = ps, body = block ()} end)
          | ID "theorem" =>
              (advance ();
               let val n = ident () val ps = params ()
                   fun at () = (advance (); line ())
                   fun clauses rs dec ens =
                     if is_kw "requires" then let val l = at () in clauses ((l, expr false) :: rs) dec ens end
                     else if is_kw "decreases" then
                       (if Option.isSome dec then fail "one decreases per theorem" else (advance (); clauses rs (SOME (expr false)) ens))
                     else if is_kw "ensures" then
                       (if Option.isSome ens then fail "one ensures per theorem: join them with and"
                        else let val l = at () in clauses rs dec (SOME (l, expr false)) end)
                     else (rev rs, dec, ens)
                   val (rs, dec, ens) = clauses [] NONE NONE
                   val (el, ens) = case ens of SOME e => e | NONE => fail "a theorem needs an ensures"
               in Theorem {name = n, params = ps, requires = map #2 rs, decreases = dec, ensures = ens, body = block (),
                           lines = map #1 rs @ [el]} end)
          | ID "example" => (advance (); Example (block ()))
          | ID "struct" =>
              (advance ();
               let val n = ident () val _ = sym "{"
                   fun fields acc = if is_sym "}" then (advance (); rev acc)
                                    else let val t = ty () val f = ident () in sym ";"; fields ((t, f) :: acc) end
               in Struct {name = n, fields = fields []} end)
          | _ =>
              let val r = ty () val n = ident () val ps = params ()
                  fun clauses rs es =
                    if is_kw "requires" then (advance (); clauses (expr false :: rs) es)
                    else if is_kw "ensures" then (advance (); clauses rs (expr false :: es))
                    else (rev rs, rev es)
                  val (rs, es) = clauses [] []
              in Func {name = n, ret = r, params = ps, requires = rs, ensures = es, body = block ()} end))
      end
    fun items acc = case item () of SOME i => items (i :: acc) | NONE => rev acc
  in items [] end

(* ---- Printer ---- *)

exception Unprintable of string

fun commas f xs = String.concatWith ", " (map f xs)

(* What the printer prints only if it would read back: names that are names, and so on. Each is a condition of proof/'s wf. *)
fun is_name s =
  size s > 0 andalso is_id_start (String.sub (s, 0)) andalso not (is_keyword s) andalso
  let val cs = String.explode (String.extract (s, 1, NONE))
      fun ids (c :: r) = if is_id_char c then ids r else primes (c :: r)
        | ids [] = true
      and primes r = List.all (fn c => c = #"'") r
  in ids cs end
fun name s = if is_name s then s else raise Unprintable ("the name " ^ s)
fun pname s = if s = "_" then raise Unprintable "_ as a name in a pattern" else name s
fun number n = if size n > 0 andalso CharVector.all Char.isDigit n then n else raise Unprintable ("the number " ^ n)
fun string_lit s =
  if CharVector.exists (fn c => c = #"\"" orelse c = #"\n") s then raise Unprintable "a string with a \" or a line break in it"
  else "\"" ^ s ^ "\""
fun tyvar v =
  if size v >= 2 andalso String.sub (v, 0) = #"'" andalso is_id_start (String.sub (v, 1)) andalso
     CharVector.all is_id_char (String.extract (v, 1, NONE)) then v
  else raise Unprintable ("the type variable " ^ v)
val ops = ["implies", "or", "and", "==", "!=", "<", "<=", ">", ">=", "in", "subset", "+", "-", "*", "/", "%"]
fun is_lvalue e = case e of Id _ => true | Field (r, _) => is_lvalue r | Index (a, _) => is_lvalue a | _ => false

fun print_ty t =
  case t of
    TCon (n, []) => if size n > 0 andalso Char.isDigit (String.sub (n, 0)) then number n else name n
  | TCon (n, args) => name n ^ "<" ^ commas print_ty args ^ ">"
  | TVar v => tyvar v
  | TFun (args, r) => "fn(" ^ commas print_ty args ^ ") -> " ^ print_ty r
  | TTuple ts => if length ts < 2 then raise Unprintable "a tuple type of fewer than two" else "(" ^ commas print_ty ts ^ ")"
  | TArray (TFun _, _) => raise Unprintable "an array of functions"
  | TArray (t, e) => print_ty t ^ "[" ^ print_expr 0 e ^ "]"

and print_pat p =
  case p of
    PWild => "_"
  | PVar v => pname v
  | PCon (c, ps) => pname c ^ "(" ^ commas print_pat ps ^ ")"
  | PTuple ps => if length ps < 2 then raise Unprintable "a tuple pattern of fewer than two" else "(" ^ commas print_pat ps ^ ")"
  | PNum n => number n
  | PSucc v => pname v ^ " + 1"

(* Precedence: implies 1, or 2, and 3, not 4, comparisons 5, + - 6, * / % 7, unary - 8, postfix 9, atoms 10. The forms that
   extend as far right as they can (if, let, forall, exists, fn) are 0, so they are bracketed anywhere but at the top. *)
and prec e =
  case e of
    Bin ("implies", _, _) => 1 | Bin ("or", _, _) => 2 | Bin ("and", _, _) => 3 | Not _ => 4
  | Bin (s, _, _) => if s = "+" orelse s = "-" then 6 else if s = "*" orelse s = "/" orelse s = "%" then 7 else 5
  | Neg _ => 8
  | Call _ => 9 | Field _ => 9 | Index _ => 9 | With _ => 9
  | If _ => 0 | Let _ => 0 | Quant _ => 0 | Lambda _ => 0
  | _ => 10

and print_expr ctx e =
  let
    val s =
      case e of
        Id x => name x
      | Num n => number n
      | Str x => string_lit x
      | Bool b => if b then "true" else "false"
      | Call (f, args) => print_expr 9 f ^ "(" ^ commas (print_expr 0) args ^ ")"
      | Field (r, f) => print_expr 9 r ^ "." ^ name f
      | Index (a, i) => print_expr 9 a ^ "[" ^ print_expr 0 i ^ "]"
      | With (r, fs) =>
          if null fs then raise Unprintable "a with of no fields"
          else print_expr 9 r ^ " with { " ^ commas (fn (f, v) => name f ^ " = " ^ print_expr 0 v) fs ^ " }"
      | Not a => "not " ^ print_expr 4 a
      | Neg a => "-" ^ print_expr 9 a
      | Bin (oper, l, r) =>
          if not (List.exists (fn x => x = oper) ops) then raise Unprintable ("the operator " ^ oper) else
          (case oper of
             "implies" => print_expr 2 l ^ " implies " ^ print_expr 1 r
           | "or" => print_expr 3 l ^ " or " ^ print_expr 2 r
           | "and" => print_expr 4 l ^ " and " ^ print_expr 3 r
           | _ => let val p = prec e in
                    if p = 5 then print_expr 6 l ^ " " ^ oper ^ " " ^ print_expr 6 r
                    else print_expr p l ^ " " ^ oper ^ " " ^ print_expr (p + 1) r
                  end)
      | If (c, a, b) => "if (" ^ print_expr 0 c ^ ") " ^ print_expr 0 a ^ " else " ^ print_expr 0 b
      | Match (x, arms) =>
          if null arms then raise Unprintable "a match of no arms"
          else "match (" ^ print_expr 0 x ^ ") { " ^ commas (fn (p, v) => print_pat p ^ " => " ^ print_expr 0 v) arms ^ " }"
      | Let (p, v, b) => "let " ^ print_pat p ^ " = " ^ print_expr 6 v ^ " in " ^ print_expr 0 b
      | Tuple es => if length es < 2 then raise Unprintable "a tuple of fewer than two" else "(" ^ commas (print_expr 0) es ^ ")"
      | ListLit es => "[" ^ commas (print_expr 0) es ^ "]"
      | Quant (q, bs, b) =>
          if null bs then raise Unprintable "a quantifier with no variables"
          else if q <> "forall" andalso q <> "exists" then raise Unprintable ("the quantifier " ^ q)
          else q ^ " " ^ commas (fn (t, v) => print_ty t ^ " " ^ name v) bs ^ " where " ^ print_expr 0 b
      | Lambda (bs, b) => "fn (" ^ commas (fn (t, v) => print_ty t ^ " " ^ name v) bs ^ ") => " ^ print_expr 0 b
      | SetOf (x, c) => "{ " ^ print_expr 0 x ^ " | " ^ print_expr 0 c ^ " }"
  in if prec e < ctx then "(" ^ s ^ ")" else s end

fun print_reason r =
  case r of
    RName n => name n
  | RCall (n, args) => name n ^ "(" ^ commas (print_expr 0) args ^ ")"
  | RWith e => "with " ^ print_expr 0 e
fun print_by [] = ""
  | print_by rs = " by " ^ commas print_reason rs

fun indent n = CharVector.tabulate (4 * n, fn _ => #" ")

fun print_simple s =
  case s of
    Decl (t, n, e) => print_ty t ^ " " ^ name n ^ " = " ^ print_expr 0 e
  | Assign (l, oper, r) =>
      if not (is_lvalue l) then raise Unprintable "an assignment to what is not a name, a field or an element"
      else if oper <> "=" andalso oper <> "+=" andalso oper <> "-=" then raise Unprintable ("the assignment " ^ oper)
      else print_expr 0 l ^ " " ^ oper ^ " " ^ print_expr 0 r
  | Incr (l, oper) =>
      if not (is_lvalue l) then raise Unprintable "an increment of what is not a name, a field or an element"
      else if oper <> "++" andalso oper <> "--" then raise Unprintable ("the increment " ^ oper)
      else print_expr 0 l ^ oper
  | CallS (f, args, rs) => name f ^ "(" ^ commas (print_expr 0) args ^ ")" ^ print_by rs
  | _ => raise Unprintable "a statement that cannot go in the head of a for"

fun print_loopspec n ({invariants, decreases} : loopspec) =
  String.concat (map (fn i => "\n" ^ indent (n + 1) ^ "invariant " ^ print_expr 0 i) invariants) ^
  (case decreases of SOME d => "\n" ^ indent (n + 1) ^ "decreases " ^ print_expr 0 d | NONE => "")

fun print_block n ss =
  if null ss then "{ }" else "{\n" ^ String.concat (map (print_stmt (n + 1)) ss) ^ indent n ^ "}"
and print_stmt n (St (_, s)) =
  indent n ^
  (case s of
     Have (e, rs) => "have " ^ print_expr 0 e ^ print_by rs ^ ";"
   | By rs => if null rs then raise Unprintable "a by with no reasons" else "by " ^ commas print_reason rs ^ ";"
   | Contradiction => "contradiction;"
   | LetS (x, e) => "let " ^ name x ^ " = " ^ print_expr 0 e ^ ";"
   | Assert e => "assert " ^ print_expr 0 e ^ ";"
   | Return e => "return " ^ print_expr 0 e ^ ";"
   | IfS _ => print_if n s
   | MatchS (e, arms) =>
       "match (" ^ print_expr 0 e ^ ") {\n" ^
       String.concat (map (fn (ps, b) => if null ps then raise Unprintable "an arm with no pattern"
                                          else indent (n + 1) ^ String.concatWith " | " (map print_pat ps) ^ " => " ^
                                               print_block (n + 1) b ^ "\n") arms) ^ indent n ^ "}"
   | While (c, l, b) => "while (" ^ print_expr 0 c ^ ")" ^ print_loopspec n l ^ "\n" ^ indent n ^ print_block n b
   | For (St (_, i), c, St (_, x), l, b) =>
       "for (" ^ print_simple i ^ "; " ^ print_expr 0 c ^ "; " ^ print_simple x ^ ")" ^ print_loopspec n l ^ "\n" ^
       indent n ^ print_block n b
   | s => print_simple s ^ ";") ^ "\n"
and print_if n s =
  case s of
    IfS (c, a, NONE) => "if (" ^ print_expr 0 c ^ ") " ^ print_block n a
  | IfS (c, a, SOME [St (_, (i as IfS _))]) => "if (" ^ print_expr 0 c ^ ") " ^ print_block n a ^ " else " ^ print_if n i
  | IfS (c, a, SOME b) => "if (" ^ print_expr 0 c ^ ") " ^ print_block n a ^ " else " ^ print_block n b
  | _ => raise Unprintable "not an if"

fun print_param (ms, t, n) =
  String.concat (map (fn m => if m = "read" orelse m = "write" then m ^ " " else raise Unprintable ("the modifier " ^ m)) ms) ^
  print_ty t ^ " " ^ name n

fun print_item (Item (_, docs, i)) =
  String.concat (map (fn d => if CharVector.exists (fn c => c = #"\n") d then raise Unprintable "a comment line of two lines"
                            else if d = "" then "//\n" else "// " ^ d ^ "\n") docs) ^
  (case i of
     Import ns => if null ns then raise Unprintable "an import of nothing" else "import " ^ String.concatWith ", " (map name ns) ^ ";\n"
   | Spec {name = x, ret, params, body} =>
       "spec " ^ print_ty ret ^ " " ^ name x ^ "(" ^ commas print_param params ^ ") " ^ print_block 0 body ^ "\n"
   | Theorem {name = x, params, requires, decreases, ensures, body, ...} =>
       "theorem " ^ name x ^ "(" ^ commas print_param params ^ ")\n" ^
       String.concat (map (fn r => "    requires " ^ print_expr 0 r ^ "\n") requires) ^
       (case decreases of SOME d => "    decreases " ^ print_expr 0 d ^ "\n" | NONE => "") ^
       "    ensures  " ^ print_expr 0 ensures ^ "\n" ^ print_block 0 body ^ "\n"
   | Example b => "example " ^ print_block 0 b ^ "\n"
   | Func {name = x, ret, params, requires, ensures, body} =>
       print_ty ret ^ " " ^ name x ^ "(" ^ commas print_param params ^ ")\n" ^
       String.concat (map (fn r => "    requires " ^ print_expr 0 r ^ "\n") requires) ^
       String.concat (map (fn r => "    ensures  " ^ print_expr 0 r ^ "\n") ensures) ^ print_block 0 body ^ "\n"
   | Struct {name = x, fields} =>
       if null fields then raise Unprintable "a struct of no fields"
       else "struct " ^ name x ^ " {\n" ^ String.concat (map (fn (t, f) => "    " ^ print_ty t ^ " " ^ name f ^ ";\n") fields) ^ "}\n")

fun print_file items = String.concatWith "\n" (map print_item items)

fun read_file path =
  let val is = TextIO.openIn path val s = TextIO.inputAll is in TextIO.closeIn is; s end

end
