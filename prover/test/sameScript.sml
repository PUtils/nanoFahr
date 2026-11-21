(* fpSyntax.sml is the printer and the parser proved in proof/: a test, by evaluating the HOL functions and comparing.

   proof/fpPrintOkScript.sml proves parse_file (print_file f) = SOME f for every well-formed f, of the HOL functions. That
   says what fpSyntax.sml does only if fpSyntax.sml computes those functions. This checks it, on every build:

   1. Random trees, some with names that are not names and the like: the SML printer refuses a tree exactly when wf_file is
      false, and when it prints, it prints what print_file evaluates to, character for character.
   2. Every item of isolation.fp and syntax.fp: the same, and parse_file of the SML printer's text is the SML parser's tree.
   3. syntax.fp as written, with its comments and spacing: parse_file of the file is the SML parser's tree. *)
Theory same
Ancestors
  fpPrintOk
Libs
  fpSyntax fpRandom stringSyntax listSyntax optionSyntax pairSyntax

structure S = fpSyntax

(* ---- SML trees as HOL terms ---- *)

fun c n = prim_mk_const {Thy = "fpAst", Name = n}
fun app n args = list_mk_comb (c n, args)
fun tyop n = mk_thy_type {Thy = "fpAst", Tyop = n, Args = []}
val tyT_ = tyop "ty" val exT_ = tyop "expr" val patT_ = tyop "pat" val reasonT_ = tyop "reason"
val stmtT_ = tyop "stmt" val itemT_ = tyop "item"
val strT_ = stringSyntax.string_ty
fun str s = fromMLstring s
fun lst t xs = mk_list (xs, t)
fun opt t NONE = mk_none t | opt t (SOME x) = mk_some x

fun tyH t =
  case t of
    S.TCon (n, ts) => app "TCon" [str n, lst tyT_ (map tyH ts)]
  | S.TVar v => app "TVar" [str v]
  | S.TFun (ts, r) => app "TFun" [lst tyT_ (map tyH ts), tyH r]
  | S.TTuple ts => app "TTuple" [lst tyT_ (map tyH ts)]
  | S.TArray (t, e) => app "TArray" [tyH t, exH e]
and patH p =
  case p of
    S.PWild => c "PWild"
  | S.PVar v => app "PVar" [str v]
  | S.PCon (n, ps) => app "PCon" [str n, lst patT_ (map patH ps)]
  | S.PTuple ps => app "PTuple" [lst patT_ (map patH ps)]
  | S.PNum n => app "PNum" [str n]
  | S.PSucc v => app "PSucc" [str v]
and bindH (t, x) = mk_pair (tyH t, str x)
and exH e =
  case e of
    S.Id x => app "Id" [str x]
  | S.Num n => app "Num" [str n]
  | S.Str x => app "Str" [str x]
  | S.Bool b => app "Bool" [if b then T else F]
  | S.Call (f, a) => app "Call" [exH f, lst exT_ (map exH a)]
  | S.Field (r, f) => app "Field" [exH r, str f]
  | S.Index (a, i) => app "Index" [exH a, exH i]
  | S.With (r, fs) => app "With" [exH r, lst (pairSyntax.mk_prod (strT_, exT_)) (map (fn (f, v) => mk_pair (str f, exH v)) fs)]
  | S.Not a => app "Not" [exH a]
  | S.Neg a => app "Neg" [exH a]
  | S.Bin (o', l, r) => app "Bin" [str o', exH l, exH r]
  | S.If (x, a, b) => app "If" [exH x, exH a, exH b]
  | S.Match (x, arms) => app "Match" [exH x, lst (pairSyntax.mk_prod (patT_, exT_)) (map (fn (p, v) => mk_pair (patH p, exH v)) arms)]
  | S.Let (p, v, b) => app "Let" [patH p, exH v, exH b]
  | S.Tuple es => app "Tuple" [lst exT_ (map exH es)]
  | S.ListLit es => app "ListLit" [lst exT_ (map exH es)]
  | S.Quant (q, bs, b) => app "Quant" [str q, lst (pairSyntax.mk_prod (tyT_, strT_)) (map bindH bs), exH b]
  | S.Lambda (bs, b) => app "Lambda" [lst (pairSyntax.mk_prod (tyT_, strT_)) (map bindH bs), exH b]
  | S.SetOf (x, y) => app "SetOf" [exH x, exH y]

fun reasonH r =
  case r of
    S.RName n => app "RName" [str n]
  | S.RCall (n, a) => app "RCall" [str n, lst exT_ (map exH a)]
  | S.RWith e => app "RWith" [exH e]
fun loopH ({invariants, decreases} : S.loopspec) =
  mk_pair (lst exT_ (map exH invariants), opt exT_ (Option.map exH decreases))
fun blockH ss = lst stmtT_ (map stmtH ss)
and stmtH (S.St (_, s)) =
  case s of
    S.Have (e, rs) => app "Have" [exH e, lst reasonT_ (map reasonH rs)]
  | S.CallS (f, a, rs) => app "CallS" [str f, lst exT_ (map exH a), lst reasonT_ (map reasonH rs)]
  | S.By rs => app "By" [lst reasonT_ (map reasonH rs)]
  | S.Contradiction => c "Contradiction"
  | S.LetS (x, e) => app "LetS" [str x, exH e]
  | S.IfS (x, a, b) => app "IfS" [exH x, blockH a, opt (listSyntax.mk_list_type stmtT_) (Option.map blockH b)]
  | S.MatchS (e, arms) =>
      app "MatchS" [exH e, lst (pairSyntax.mk_prod (listSyntax.mk_list_type patT_, listSyntax.mk_list_type stmtT_))
                               (map (fn (ps, b) => mk_pair (lst patT_ (map patH ps), blockH b)) arms)]
  | S.Assert e => app "Assert" [exH e]
  | S.Decl (t, x, e) => app "Decl" [tyH t, str x, exH e]
  | S.Assign (l, o', r) => app "Assign" [exH l, str o', exH r]
  | S.Incr (l, o') => app "Incr" [exH l, str o']
  | S.Return e => app "Return" [exH e]
  | S.While (x, l, b) => app "While" [exH x, loopH l, blockH b]
  | S.For (i, x, n, l, b) => app "For" [stmtH i, exH x, stmtH n, loopH l, blockH b]
val paramT_ = pairSyntax.mk_prod (listSyntax.mk_list_type strT_, pairSyntax.mk_prod (tyT_, strT_))
fun paramH (ms, t, x) = mk_pair (lst strT_ (map str ms), mk_pair (tyH t, str x))
fun paramsH ps = lst paramT_ (map paramH ps)
fun itemH (S.Item (_, docs, b)) =
  app "Item" [lst strT_ (map str docs),
    case b of
      S.Import ns => app "Import" [lst strT_ (map str ns)]
    | S.Spec {name, ret, params, body} => app "Spec" [str name, tyH ret, paramsH params, blockH body]
    | S.Theorem {name, params, requires, decreases, ensures, body, ...} =>
        app "Theorem" [str name, paramsH params, lst exT_ (map exH requires), opt exT_ (Option.map exH decreases),
                       exH ensures, blockH body]
    | S.Example b => app "Example" [blockH b]
    | S.Func {name, ret, params, requires, ensures, body} =>
        app "Func" [str name, tyH ret, paramsH params, lst exT_ (map exH requires), lst exT_ (map exH ensures),
                    blockH body]
    | S.Struct {name, fields} => app "Struct" [str name, lst (pairSyntax.mk_prod (tyT_, strT_)) (map bindH fields)]]
fun fileH f = lst itemT_ (map itemH f)

(* ---- The comparisons ---- *)

fun eval tm = rhs (concl (EVAL tm))
fun hol_wf f = eval ``wf_file ^(fileH f)`` ~~ T
fun hol_print f = fromHOLstring (eval ``print_file ^(fileH f)``)
fun hol_parses s f = eval ``parse_file ^(str s) = SOME ^(fileH f)`` ~~ T

fun check what f =
  let val printed = SOME (S.print_file f) handle S.Unprintable _ => NONE
      val wf = hol_wf f
  in
    case printed of
      NONE => if wf then raise Fail (what ^ ": fpSyntax.sml refuses to print it, and wf_file holds") else false
    | SOME s =>
        if not wf then raise Fail (what ^ ": fpSyntax.sml prints it, and wf_file does not hold:\n" ^ s)
        else if hol_print f <> s then raise Fail (what ^ ": fpSyntax.sml prints it differently from print_file:\n" ^ s)
        else if not (hol_parses s f) then raise Fail (what ^ ": parse_file does not read it as fpSyntax.sml does:\n" ^ s)
        else true
  end

(* 1. Random trees, a quarter of them with something the printer must refuse. *)
val _ = fpRandom.seed := 20261121
val trials = 80
val printed = ref 0
(* How many printed files hold a struct, a string and a numeric type, so that a run that tests none of them fails. *)
val seen = ref (0, 0, 0)
fun has sub s = String.isSubstring sub s
fun trial i =
  (fpRandom.bad := (i mod 4 = 0);
   let val f = fpRandom.many 1 2 fpRandom.item in
     if check ("random tree " ^ Int.toString i) f then
       let val s = S.print_file f val (a, b, c) = !seen in
         printed := !printed + 1;
         seen := (a + (if has "struct " s then 1 else 0), b + (if has "\"" s then 1 else 0),
                  c + (if List.exists (fn n => has ("<" ^ n) s orelse has (", " ^ n ^ ">") s) ["64", "8", "0"] then 1 else 0))
       end
     else ()
   end)
val _ = List.app trial (List.tabulate (trials, fn i => i))
val _ = print ("  random  " ^ Int.toString trials ^ " random files: printed alike by fpSyntax.sml and print_file (" ^
               Int.toString (!printed) ^ "), refused by both (" ^ Int.toString (trials - !printed) ^
               "), and read back alike\n")
val _ = case !seen of
          (a, b, c) => if a = 0 orelse b = 0 orelse c = 0 then raise Fail "the random files test no struct, string or numeric type"
                       else print ("  random  of them, " ^ Int.toString a ^ " with a struct, " ^ Int.toString b ^
                                   " with a string, " ^ Int.toString c ^ " with a numeric type\n")

(* 2. Each item of the two files, printed. *)
fun items path =
  let val f = map S.strip_item (S.parse (S.read_file path))
      val _ = List.app (fn i => if check (path ^ ", an item") [i] then () else raise Fail (path ^ ": an item does not print"))
                       f
  in print ("  items   " ^ path ^ ": all " ^ Int.toString (length f) ^ " items printed alike and read back alike\n") end
val _ = items "../isolation.fp"
val _ = items "syntax.fp"

(* 3. A file as written: comments, blank lines, its own spacing. *)
val src = S.read_file "syntax.fp"
val _ = if hol_parses src (map S.strip_item (S.parse src)) then
          print "  as written  syntax.fp: parse_file reads it as fpSyntax.sml does\n"
        else raise Fail "syntax.fp: parse_file does not read it as fpSyntax.sml does"

(* The theorem these tests are about rests on no oracle and no axiom. *)
val _ =
  let val (oracles, axioms) = Tag.dest_tag (Thm.tag fpPrintOkTheory.parse_print) in
    if List.all (fn o' => o' = "DISK_THM") oracles andalso null axioms then
      print "  proved  parse_print rests on no oracle and no axiom\n"
    else raise Fail "parse_print rests on an oracle or an axiom"
  end
