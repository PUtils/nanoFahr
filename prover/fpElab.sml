(* The elaborator: the surface language to HOL4 terms, definitions and tactics.

   Nothing here is trusted. Every theorem it produces is made by HOL4's kernel, from a goal this file builds and a tactic it
   builds; if either is wrong, the proof fails or proves a different statement, and isolationFpCheckScript.sml compares the
   statements with the originals. The one way to mislead a reader is a statement that elaborates to something other than what
   it says, which is why the elaboration of statements is kept small and literal: each surface operator is one HOL constant,
   chosen by the types of its operands, and anything ambiguous is refused. *)
structure fpElab =
struct

open HolKernel Parse boolLib bossLib
structure S = fpSyntax
val _ = fpSyntax.keywords   (* so that Holmake sees the dependency *)

exception Elab of string * int          (* message, line *)

(* For finding a slow step: each step's line, as it starts, and each rerun without a fact. *)
val verbose = ref false
fun say msg = if !verbose then (print msg; TextIO.flushOut TextIO.stdOut) else ()
fun err line msg = raise Elab (msg, line)

(* ---- What a file can see ---- *)

val imports : string list ref = ref []
val prelude = ["min", "bool", "num", "prim_rec", "arithmetic", "pair", "list", "option", "words", "combin", "fcp", "integer",
               "rich_list", "marker", "sum", "one", "while", "integer_word"]

(* Library names: the surface name, and the HOL constant it means. The printer always writes the surface name. *)
val aliases =
  [("Some", ("option", "SOME")), ("None", ("option", "NONE")), ("first", ("pair", "FST")), ("second", ("pair", "SND")),
   ("length", ("list", "LENGTH")), ("element", ("list", "EL")), ("cons", ("list", "CONS")),
   ("to_num", ("words", "w2n")), ("to_word", ("words", "n2w")), ("bit", ("words", "word_bit")),
   ("unsigned_less", ("words", "word_lo")), ("unsigned_less_eq", ("words", "word_ls")),
   ("signed_less", ("words", "word_lt")), ("signed_less_eq", ("words", "word_le")),
   ("sign_extend", ("words", "sw2sw")), ("resize", ("words", "w2w")), ("unsigned_div", ("words", "word_div")),
   ("unsigned_mod", ("words", "word_mod")),
   ("update", ("combin", "UPDATE")), ("to_int", ("integer", "int_of_num")),
   ("unsigned_greater", ("words", "word_hi")), ("unsigned_greater_eq", ("words", "word_hs")),
   ("shift_left", ("words", "word_lsl")), ("bit_and", ("words", "word_and")), ("bit_or", ("words", "word_or")),
   ("power", ("arithmetic", "EXP")), ("append", ("list", "APPEND")), ("replicate", ("rich_list", "REPLICATE")),
   ("genlist", ("list", "GENLIST")), ("every", ("list", "EVERY")), ("unwrap", ("option", "THE")),
   ("uncurry", ("pair", "UNCURRY")), ("arbitrary", ("bool", "ARB")),
   ("empty_map", ("finite_map", "FEMPTY")), ("map_update", ("finite_map", "FUPDATE")),
   ("map_lookup", ("finite_map", "FLOOKUP"))]

fun alias_of c =
  let val {Name, Thy, ...} = dest_thy_const c in
    case List.find (fn (_, (t, n)) => t = Thy andalso n = Name) aliases of SOME (a, _) => a | NONE => Name
  end

fun assoc x [] = NONE
  | assoc x ((k, v) :: rest) = if x = k then SOME v else assoc x rest

fun in_scope thy = thy = current_theory () orelse mem thy (!imports) orelse mem thy prelude

fun is_digits n = size n > 0 andalso CharVector.all Char.isDigit n

fun find_const_opt line x =
  case assoc x aliases of
    SOME (thy, n) => SOME (prim_mk_const {Thy = thy, Name = n})
  | NONE =>
      let val cs = Term.decls x
          fun from ts = List.filter (fn c => mem (#Thy (dest_thy_const c)) ts) cs
      in case from [current_theory ()] of
           [c] => SOME c
         | _ => (case from (!imports) of
                   [c] => SOME c
                 | c :: _ :: _ => err line (x ^ " is defined in more than one imported theory: " ^
                                            String.concatWith ", " (map (#Thy o dest_thy_const) (from (!imports))))
                 | [] => (case from prelude of c :: _ => SOME c | [] => NONE))
      end

(* to_word64(n) and resize_to_word64(w): a conversion to a word of a named size, for where nothing else fixes the size. *)
fun sized prefix x =
  if String.isPrefix prefix x andalso is_digits (String.extract (x, size prefix, NONE))
  then SOME (valOf (Int.fromString (String.extract (x, size prefix, NONE)))) else NONE
fun sized_const x =
  case sized "to_word" x of
    SOME k => SOME (inst [alpha |-> fcpSyntax.mk_int_numeric_type k] (prim_mk_const {Thy = "words", Name = "n2w"}))
  | NONE => (case sized "resize_to_word" x of
               SOME k => SOME (inst [beta |-> fcpSyntax.mk_int_numeric_type k] (prim_mk_const {Thy = "words", Name = "w2w"}))
             | NONE => NONE)

fun find_const line x =
  case find_const_opt line x of
    SOME c => c
  | NONE => err line ("unknown name " ^ x ^ ": not a variable here, and not defined in this file or its imports")

(* ---- Types ---- *)

val num_ty = numSyntax.num
fun word_ty k = wordsSyntax.mk_word_type (fcpSyntax.mk_int_numeric_type k)

(* A type name, among those in scope with as many arguments as it is given: this file's, then the imports', then the library's. *)
fun find_type line n nargs =
  let val cands = List.filter (fn {Thy, Tyop} => in_scope Thy andalso Type.op_arity {Thy = Thy, Tyop = Tyop} = SOME nargs)
                              (Type.decls n)
      fun from p = List.filter (fn {Thy, ...} => p Thy) cands
  in case from (fn t => t = current_theory ()) of
       [c] => c
     | _ => (case from (fn t => mem t (!imports)) of
               [c] => c
             | c :: _ :: _ => err line ("the type " ^ n ^ " is defined in more than one imported theory: " ^
                                        String.concatWith ", " (map #Thy (from (fn t => mem t (!imports)))))
             | [] => (case cands of
                        c :: _ => c
                      | [] => if List.exists (fn {Thy, ...} => in_scope Thy) (Type.decls n)
                              then err line ("the type " ^ n ^ " does not take " ^ Int.toString nargs ^ " arguments")
                              else err line ("unknown type " ^ n)))
  end

fun hol_ty line (t : S.ty) : hol_type =
  case t of
    S.TCon (n, []) =>
      if is_digits n then fcpSyntax.mk_numeric_type (Arbnum.fromString n)
      else if n = "num" then num_ty else hol_ty' line t
  | _ => hol_ty' line t
and hol_ty' line (t : S.ty) : hol_type =
  case t of
    S.TCon ("num", []) => num_ty
  | S.TCon ("bool", []) => bool
  | S.TCon ("int", []) => intSyntax.int_ty
  | S.TCon ("list", [a]) => listSyntax.mk_list_type (hol_ty line a)
  | S.TCon ("option", [a]) => optionSyntax.mk_option (hol_ty line a)
  | S.TCon ("set", [a]) => hol_ty line a --> bool
  | S.TCon ("word", [a]) => wordsSyntax.mk_word_type (hol_ty line a)
  | S.TCon (n, args) =>
      if String.isPrefix "word" n andalso size n > 4 andalso null args andalso
         List.all Char.isDigit (explode (String.extract (n, 4, NONE)))
      then word_ty (valOf (Int.fromString (String.extract (n, 4, NONE))))
      else
        let val {Thy, Tyop} = find_type line n (length args) in
          mk_thy_type {Thy = Thy, Tyop = Tyop, Args = map (hol_ty line) args}
        end
  | S.TVar v => mk_vartype v
  | S.TFun (args, r) => List.foldr (op -->) (hol_ty line r) (map (hol_ty line) args)
  | S.TTuple ts => pairSyntax.list_mk_prod (map (hol_ty line) ts)
  | S.TArray _ => err line "array types are not elaborated yet"

(* ---- From HOL back to the surface, for messages and the printing test ---- *)

fun is_uvar t = is_vartype t andalso String.isPrefix "'fpu" (dest_vartype t)

(* Tuples and their types split along the right spine only: ((a, b), c) is two things, not three. HOL's strip_pair and
   strip_prod flatten both sides, and printing with them would print a different term. *)
fun pair_spine t = if pairSyntax.is_pair t then let val (a, b) = pairSyntax.dest_pair t in a :: pair_spine b end else [t]
fun prod_spine ty = case total pairSyntax.dest_prod ty of SOME (a, b) => a :: prod_spine b | NONE => [ty]

fun surface_ty ty : S.ty =
  if is_vartype ty then S.TVar (if is_uvar ty then "'_" else dest_vartype ty)
  else if ty = num_ty then S.TCon ("num", [])
  else if ty = bool then S.TCon ("bool", [])
  else if ty = intSyntax.int_ty then S.TCon ("int", [])
  else if fcpSyntax.is_numeric_type ty then S.TCon (Arbnum.toString (fcpSyntax.dest_numeric_type ty), [])
  else if wordsSyntax.is_word_type ty then
    (S.TCon ("word" ^ Int.toString (fcpSyntax.dest_int_numeric_type (wordsSyntax.dest_word_type ty)), [])
     handle HOL_ERR _ => S.TCon ("word", [surface_ty (wordsSyntax.dest_word_type ty)]))
  else if can dom_rng ty then let val (args, r) = strip_fun ty in S.TFun (map surface_ty args, surface_ty r) end
  else if can pairSyntax.dest_prod ty then S.TTuple (map surface_ty (prod_spine ty))
  else let val {Tyop, Args, ...} = dest_thy_type ty in S.TCon (Tyop, map surface_ty Args) end

fun show_ty ty = S.print_ty (surface_ty ty) handle _ => type_to_string ty

exception Undelab of string

fun pat_of tm : S.pat =
  if is_var tm then S.PVar (fst (dest_var tm))
  else if numSyntax.is_numeral tm then S.PNum (Arbnum.toString (numSyntax.dest_numeral tm))
  else if numSyntax.is_suc tm andalso is_var (numSyntax.dest_suc tm) then S.PSucc (fst (dest_var (numSyntax.dest_suc tm)))
  else if pairSyntax.is_pair tm then S.PTuple (map pat_of (pair_spine tm))
  else if is_const tm then S.PVar (alias_of tm)
  else let val (c, args) = strip_comb tm in
         if is_const c then S.PCon (alias_of c, map pat_of args) else raise Undelab "a pattern"
       end

fun record_field c arg =
  let val fields = TypeBase.fields_of (type_of arg) handle HOL_ERR _ => []
      val {Name, Thy, ...} = dest_thy_const c
  in List.find (fn (_, {accessor, ...}) => let val a = dest_thy_const accessor in #Name a = Name andalso #Thy a = Thy end) fields
  end

fun record_update tm =
  let val (c, args) = strip_comb tm in
    case args of
      [k, r] => if is_const c andalso combinSyntax.is_K_1 k then
                  let val fields = TypeBase.fields_of (type_of r) handle HOL_ERR _ => []
                      val {Name, Thy, ...} = dest_thy_const c
                  in case List.find (fn (_, {fupd, ...}) => let val f = dest_thy_const fupd in
                                                              #Name f = Name andalso #Thy f = Thy end) fields of
                       SOME (f, _) => SOME (f, combinSyntax.dest_K_1 k, r)
                     | NONE => NONE
                  end
                else NONE
    | _ => NONE
  end

val binops =
  [(numSyntax.is_plus, numSyntax.dest_plus, "+"), (numSyntax.is_minus, numSyntax.dest_minus, "-"),
   (numSyntax.is_mult, numSyntax.dest_mult, "*"), (numSyntax.is_div, numSyntax.dest_div, "/"),
   (numSyntax.is_mod, numSyntax.dest_mod, "%"), (numSyntax.is_less, numSyntax.dest_less, "<"),
   (numSyntax.is_leq, numSyntax.dest_leq, "<="), (numSyntax.is_greater, numSyntax.dest_greater, ">"),
   (numSyntax.is_geq, numSyntax.dest_geq, ">="),
   (wordsSyntax.is_word_add, wordsSyntax.dest_word_add, "+"), (wordsSyntax.is_word_sub, wordsSyntax.dest_word_sub, "-"),
   (wordsSyntax.is_word_mul, wordsSyntax.dest_word_mul, "*"),
   (intSyntax.is_plus, intSyntax.dest_plus, "+"), (intSyntax.is_minus, intSyntax.dest_minus, "-"),
   (intSyntax.is_mult, intSyntax.dest_mult, "*"), (intSyntax.is_less, intSyntax.dest_less, "<"),
   (intSyntax.is_leq, intSyntax.dest_leq, "<="), (intSyntax.is_greater, intSyntax.dest_greater, ">"),
   (intSyntax.is_geq, intSyntax.dest_geq, ">=")]

(* An mlstring literal, implode "host", as CakeML's «host» is. *)
fun is_strlit tm =
  is_comb tm andalso is_const (rator tm) andalso
  (let val {Name, Thy, ...} = dest_thy_const (rator tm) in Name = "implode" andalso Thy = "mlstring" end) andalso
  stringSyntax.is_string_literal (rand tm)

fun delab tm : S.expr =
  if is_var tm then S.Id (fst (dest_var tm))
  else if numSyntax.is_numeral tm then S.Num (Arbnum.toString (numSyntax.dest_numeral tm))
  else if wordsSyntax.is_word_literal tm then S.Num (Arbnum.toString (wordsSyntax.dest_word_literal tm))
  else if is_strlit tm then S.Str (stringSyntax.fromHOLstring (rand tm))
  else if stringSyntax.is_string_literal tm andalso not (listSyntax.is_nil tm) then S.Str (stringSyntax.fromHOLstring tm)
  else if listSyntax.is_mem tm then S.Bin ("in", delab (fst (listSyntax.dest_mem tm)), delab (snd (listSyntax.dest_mem tm)))
  else if pred_setSyntax.is_in tm then S.Bin ("in", delab (fst (pred_setSyntax.dest_in tm)), delab (snd (pred_setSyntax.dest_in tm)))
  else if wordsSyntax.is_word_2comp tm then S.Neg (delab (wordsSyntax.dest_word_2comp tm))
  else if intSyntax.is_int_literal tm andalso not (intSyntax.is_negated tm) then
    S.Num (Arbnum.toString (Arbint.toNat (intSyntax.int_of_term tm)))
  else if intSyntax.is_negated tm then S.Neg (delab (intSyntax.dest_negated tm))
  else if aconv tm T then S.Bool true
  else if aconv tm F then S.Bool false
  else if is_neg tm then
    let val a = dest_neg tm in
      if is_eq a then S.Bin ("!=", delab (lhs a), delab (rhs a)) else S.Not (delab a)
    end
  else if is_conj tm then S.Bin ("and", delab (fst (dest_conj tm)), delab (snd (dest_conj tm)))
  else if is_disj tm then S.Bin ("or", delab (fst (dest_disj tm)), delab (snd (dest_disj tm)))
  else if is_imp_only tm then S.Bin ("implies", delab (fst (dest_imp tm)), delab (snd (dest_imp tm)))
  else if is_eq tm then S.Bin ("==", delab (lhs tm), delab (rhs tm))
  else if is_forall tm then
    let val (vs, b) = strip_forall tm in S.Quant ("forall", map (fn v => (surface_ty (type_of v), fst (dest_var v))) vs, delab b) end
  else if is_exists tm then
    let val (vs, b) = strip_exists tm in S.Quant ("exists", map (fn v => (surface_ty (type_of v), fst (dest_var v))) vs, delab b) end
  else if (boolSyntax.is_let tm) then
    (case pairSyntax.dest_anylet tm of
       ([(p, e)], b) => S.Let (pat_of p, delab e, delab b)
     | _ => raise Undelab "a let of several bindings")
  else if is_cond tm then let val (c, a, b) = dest_cond tm in S.If (delab c, delab a, delab b) end
  else if pairSyntax.is_pair tm then S.Tuple (map delab (pair_spine tm))
  else if listSyntax.is_list tm then S.ListLit (map delab (fst (listSyntax.dest_list tm)))
  else if TypeBase.is_case tm then
    let val (x, arms) = TypeBase.strip_case tm in S.Match (delab x, map (fn (p, r) => (pat_of p, delab r)) arms) end
  else
    case List.find (fn (is, _, _) => is tm) binops of
      SOME (_, dest, oper) => let val (l, r) = dest tm in S.Bin (oper, delab l, delab r) end
    | NONE =>
        if is_abs tm then
          let val (vs, b) = strip_abs tm in S.Lambda (map (fn v => (surface_ty (type_of v), fst (dest_var v))) vs, delab b) end
        else if is_comb tm then
          (case record_update tm of
             SOME _ =>
               let fun collect t = case record_update t of
                                     SOME (f, v, r) => let val (fs, base) = collect r in ((f, delab v) :: fs, base) end
                                   | NONE => ([], t)
                   val (fs, base) = collect tm
               in S.With (delab base, fs) end
           | NONE =>
               let val (f, args) = strip_comb tm in
                 if is_const f then
                   case record_field f (hd args) of
                     SOME (name, _) =>
                       let val fld = S.Field (delab (hd args), name) in
                         if null (tl args) then fld else S.Call (fld, map delab (tl args)) end
                   | NONE => S.Call (S.Id (alias_of f), map delab args)
                 else S.Call (delab f, map delab args)
               end)
        else if is_const tm then S.Id (alias_of tm)
        else raise Undelab (term_to_string tm)

fun show_term tm = S.print_expr 0 (delab tm) handle _ => term_to_string tm

fun show_goal (asl, w) =
  String.concat (map (fn a => "      have   " ^ show_term a ^ "\n") (rev asl)) ^ "      to show " ^ show_term w

(* ---- Type inference ---- *)

val counter = ref 0
fun fresh () = (counter := !counter + 1; mk_vartype ("'fpu" ^ Int.toString (!counter)))

val tsubst : (hol_type * hol_type) list ref = ref []
val literals : hol_type list ref = ref []
val negations : hol_type list ref = ref []   (* -x is on int, unless what it is used as says a word *)

fun walk t = if is_uvar t then (case assoc t (!tsubst) of SOME r => walk r | NONE => t) else t
fun resolve t =
  let val t = walk t in
    if is_vartype t then t
    else let val {Thy, Tyop, Args} = dest_thy_type t in mk_thy_type {Thy = Thy, Tyop = Tyop, Args = map resolve Args} end
  end

exception Mismatch
fun occurs u t = let val t = walk t in
                   if is_vartype t then t = u else List.exists (occurs u) (#Args (dest_thy_type t)) end
fun unify a b =
  let val a = walk a val b = walk b in
    if a = b then ()
    else if is_uvar a then (if occurs a b then raise Mismatch else tsubst := (a, b) :: !tsubst)
    else if is_uvar b then unify b a
    else if is_vartype a orelse is_vartype b then raise Mismatch
    else
      let val ta = dest_thy_type a val tb = dest_thy_type b in
        if #Thy ta = #Thy tb andalso #Tyop ta = #Tyop tb andalso length (#Args ta) = length (#Args tb)
        then ListPair.app (fn (x, y) => unify x y) (#Args ta, #Args tb)
        else raise Mismatch
      end
  end
fun unify_or line msg a b = unify a b handle Mismatch => err line (msg (resolve a, resolve b))

(* A polymorphic type, with each of its type variables replaced by a fresh unknown. *)
fun flex ty = type_subst (map (fn v => v |-> fresh ()) (type_vars ty)) ty

fun const_at c ty = let val {Name, Thy, ...} = dest_thy_const c in mk_thy_const {Name = Name, Thy = Thy, Ty = resolve ty} end
fun generic c = let val {Name, Thy, ...} = dest_thy_const c in prim_mk_const {Name = Name, Thy = Thy} end

datatype binding = V of hol_type | M of S.expr

fun pr e = S.print_expr 0 e handle _ => "this expression"

fun arith line oper t (l, r) =
  let val t = resolve t in
    if t = num_ty then
      (case oper of "+" => numSyntax.mk_plus | "-" => numSyntax.mk_minus | "*" => numSyntax.mk_mult
                  | "/" => numSyntax.mk_div | _ => numSyntax.mk_mod) (l, r)
    else if t = intSyntax.int_ty then
      (case oper of "+" => intSyntax.mk_plus | "-" => intSyntax.mk_minus | "*" => intSyntax.mk_mult
                  | _ => err line (oper ^ " on int is not elaborated yet")) (l, r)
    else if wordsSyntax.is_word_type t then
      (case oper of "+" => wordsSyntax.mk_word_add | "-" => wordsSyntax.mk_word_sub | "*" => wordsSyntax.mk_word_mul
                  | _ => err line (oper ^ " on words could be signed or unsigned: write unsigned_div or unsigned_mod")) (l, r)
    else err line (oper ^ " is not defined on " ^ show_ty t)
  end

fun compare line oper t (l, r) =
  let val t = resolve t in
    if t = num_ty then
      (case oper of "<" => numSyntax.mk_less | "<=" => numSyntax.mk_leq | ">" => numSyntax.mk_greater
                  | _ => numSyntax.mk_geq) (l, r)
    else if t = intSyntax.int_ty then
      (case oper of "<" => intSyntax.mk_less | "<=" => intSyntax.mk_leq | ">" => intSyntax.mk_greater
                  | _ => intSyntax.mk_geq) (l, r)
    else if wordsSyntax.is_word_type t then
      err line (oper ^ " on words could be signed or unsigned: write unsigned_less(a, b) or signed_less(a, b), " ^
                "or their _eq forms")
    else err line (oper ^ " is not defined on " ^ show_ty t)
  end

(* A string literal: a HOL string, or an mlstring, by where it is used. *)
fun string_literal line str t =
  let val t = resolve t in
    if t = stringSyntax.string_ty then stringSyntax.fromMLstring str
    else if (let val {Thy, Tyop, ...} = dest_thy_type t in Thy = "mlstring" andalso Tyop = "mlstring" end handle HOL_ERR _ => false)
    then mk_comb (prim_mk_const {Thy = "mlstring", Name = "implode"}, stringSyntax.fromMLstring str)
    else err line ("the string \"" ^ str ^ "\" cannot be a " ^ show_ty t)
  end

fun literal line n t =
  let val t = resolve t in
    if t = num_ty then numSyntax.mk_numeral (Arbnum.fromString n)
    else if t = intSyntax.int_ty then intSyntax.term_of_int (Arbint.fromString n)
    else if wordsSyntax.is_word_type t then
      (* A word of a size the type leaves open, 'a word, is n2w of the number, as HOL reads 1w there. *)
      if fcpSyntax.is_numeric_type (wordsSyntax.dest_word_type t)
      then wordsSyntax.mk_wordi (Arbnum.fromString n, fcpSyntax.dest_int_numeric_type (wordsSyntax.dest_word_type t))
      else wordsSyntax.mk_n2w (numSyntax.mk_numeral (Arbnum.fromString n), wordsSyntax.dest_word_type t)
    else err line ("the number " ^ n ^ " cannot be a " ^ show_ty t)
  end

(* Patterns of a match: a constructor applied to variables, or a catch-all. *)
datatype arm_kind = Ctor of term * (string option * hol_type) list | CatchAll of string option

fun is_ctor c = TypeBase.is_constructor c handle HOL_ERR _ => false

fun ctor_pat line env p tx =
  let
    fun ctor c ps =
      let val ct = flex (type_of c)
          val (argtys, res) = strip_fun ct
          val _ = unify_or line (fn (a, b) => "this pattern is a " ^ show_ty b ^ ", but the value matched is a " ^ show_ty a) tx res
          val _ = if length ps <> length argtys then
                    err line (alias_of c ^ " takes " ^ Int.toString (length argtys) ^ " arguments") else ()
          val vs = ListPair.map (fn (S.PVar v, t) => (SOME v, t) | (S.PWild, t) => (NONE, t)
                                  | _ => err line "patterns inside patterns are not elaborated yet") (ps, argtys)
      in (Ctor (c, vs), List.mapPartial (fn (SOME v, t) => SOME (v, V t) | _ => NONE) vs) end
  in
    case p of
      S.PCon (c, ps) =>
        let val k = find_const line c in
          if is_ctor k then ctor (generic k) ps else err line (c ^ " is not a constructor")
        end
    | S.PVar v =>
        (case find_const_opt line v of
           SOME k => if is_ctor k then ctor (generic k) [] else (CatchAll (SOME v), [(v, V tx)])
         | NONE => (CatchAll (SOME v), [(v, V tx)]))
    | S.PWild => (CatchAll NONE, [])
    | S.PNum "0" => ctor numSyntax.zero_tm []
    | S.PSucc v => ctor numSyntax.suc_tm [S.PVar v]
    | _ => err line "this pattern is not elaborated yet"
  end

fun build_case line ty scrut arms =
  let
    val ctors = TypeBase.constructors_of ty handle HOL_ERR _ => err line ("cannot match on a " ^ show_ty ty)
    val case_c = TypeBase.case_const_of ty
    val used = ref []
    fun same c k = let val a = dest_thy_const c val b = dest_thy_const k in #Name a = #Name b andalso #Thy a = #Thy b end
    fun branch c =
      let
        val (argtys, res) = strip_fun (type_of c)
        val theta = match_type res ty
        val argtys = map (type_subst theta) argtys
        val c' = inst theta c
        fun fresh_vars avoid = List.foldl (fn (t, acc) => acc @ [variant (avoid @ acc) (mk_var ("v", t))]) [] argtys
        fun pick [] = err line ("this match does not say what happens for " ^ alias_of c)
          | pick ((i, (Ctor (k, vs), b)) :: rest) =
              if same c k then
                let val rhs = b ()
                    val avoid = free_vars rhs
                    val vars = ListPair.map (fn ((SOME v, _), t) => mk_var (v, t)
                                              | ((NONE, _), t) => variant avoid (mk_var ("v", t))) (vs, argtys)
                in used := i :: !used; list_mk_abs (vars, rhs) end
              else pick rest
          | pick ((i, (CatchAll v, b)) :: rest) =
              let val rhs = b ()
                  val vars = fresh_vars (free_vars rhs)
                  val rhs = case v of SOME x => subst [mk_var (x, ty) |-> list_mk_comb (c', vars)] rhs | NONE => rhs
              in used := i :: !used; list_mk_abs (vars, rhs) end
      in pick arms end
    val branches = map branch ctors
    val _ = List.app (fn (i, _) => if mem i (!used) then () else err line ("arm " ^ Int.toString (i + 1) ^ " of this match is never used"))
                     arms
  in list_mk_icomb (case_c, scrut :: branches) end

fun infer env line (e : S.expr) : hol_type * (unit -> term) =
  case e of
    S.Id x =>
      (case assoc x env of
         SOME (V ty) => (ty, fn () => mk_var (x, resolve ty))
       | SOME (M e') => infer (List.filter (fn (k, _) => k <> x) env) line e'
       | NONE =>
           case sized_const x of
             SOME c => let val ty = flex (type_of c) in (ty, fn () => const_at c ty) end
           | NONE => let val c = generic (find_const line x) val ty = flex (type_of c) in (ty, fn () => const_at c ty) end)
  | S.Num n => let val u = fresh () in literals := u :: !literals; (u, fn () => literal line n u) end
  | S.Str str => let val u = fresh () in (u, fn () => string_literal line str u) end
  | S.Bool b => (bool, fn () => if b then T else F)
  | S.Call (f, args) =>
      let
        val (tf, bf) = infer env line f
        val fname = pr f
        val abs = map (infer env line) args
        fun go tf [] _ = tf
          | go tf ((ta, _) :: rest) i =
              let val d = fresh () val r = fresh () in
                unify tf (d --> r)
                  handle Mismatch => err line (fname ^ " is given " ^ Int.toString (length args) ^ " arguments, which is more than it takes");
                unify_or line (fn (want, got) => "argument " ^ Int.toString i ^ " of " ^ fname ^ " is a " ^ show_ty got ^
                                                 ", but " ^ fname ^ " needs a " ^ show_ty want) d ta;
                go r rest (i + 1)
              end
        val rt = go tf abs 1
      in (rt, fn () => list_mk_comb (bf (), map (fn (_, b) => b ()) abs)) end
  | S.Field (S.Id thy, x) =>
      if not (Option.isSome (assoc thy env)) andalso mem thy (!imports) then
        (* thy.x: the constant x of the imported theory thy, where x alone would name more than one. *)
        let val c = prim_mk_const {Thy = thy, Name = x}
                      handle HOL_ERR _ => err line ("the theory " ^ thy ^ " defines no " ^ x)
            val ty = flex (type_of c)
        in (ty, fn () => const_at c ty) end
      else infer_field env line (S.Id thy) x
  | S.Field (r, f) => infer_field env line r f
  | S.With (r, fs) => infer_with env line r fs
  | S.Not a =>
      let val (ta, ba) = infer env line a in
        unify_or line (fn _ => "not needs a bool, and " ^ pr a ^ " is not one") bool ta;
        (bool, fn () => mk_neg (ba ()))
      end
  | _ => infer2 env line e

and infer_field env line r f =
      let
        val (tr, br) = infer env line r
        val t = resolve tr
        val _ = if is_uvar t then err line ("cannot tell the type of " ^ pr r ^ ", so not what ." ^ f ^ " is") else ()
        val fields = TypeBase.fields_of t handle HOL_ERR _ => []
        val acc = case assoc f fields of
                    SOME {accessor, ...} => generic accessor
                  | NONE => err line ("a " ^ show_ty t ^ " has no field " ^ f)
        val at = flex (type_of acc)
        val rt = fresh ()
        val _ = unify at (t --> rt) handle Mismatch => err line ("the field " ^ f ^ " does not fit " ^ show_ty t)
      in (rt, fn () => mk_comb (const_at acc at, br ())) end

and infer_with env line r fs =
      let
        val (tr, br) = infer env line r
        (* A base whose type nothing says, as arbitrary is, is of the one record type in scope with all these fields. *)
        val _ = if not (is_uvar (resolve tr)) then ()
                else case List.filter (fn ti => let val names = map #1 (TypeBasePure.fields_of ti)
                                                    val {Thy, ...} = dest_thy_type (TypeBasePure.ty_of ti)
                                                in in_scope Thy andalso List.all (fn (f, _) => mem f names) fs end
                                                handle HOL_ERR _ => false) (TypeBase.elts ()) of
                       [ti] => unify tr (flex (TypeBasePure.ty_of ti))
                     | _ => ()
        val t = resolve tr
        val _ = if is_uvar t then err line ("cannot tell the type of " ^ pr r ^ ", so not what its fields are") else ()
        val fields = TypeBase.fields_of t handle HOL_ERR _ => []
        val ups = map (fn (f, v) =>
                    let val fupd = case assoc f fields of
                                     SOME {fupd, ...} => generic fupd
                                   | NONE => err line ("a " ^ show_ty t ^ " has no field " ^ f)
                        val ft = flex (type_of fupd)
                        val fieldty = fresh ()
                        val _ = unify ft ((fieldty --> fieldty) --> t --> t)
                                  handle Mismatch => err line ("the field " ^ f ^ " does not fit " ^ show_ty t)
                        val (tv, bv) = infer env line v
                        val _ = unify_or line (fn (want, got) => "the field " ^ f ^ " is a " ^ show_ty want ^ ", not a " ^
                                                                 show_ty got) fieldty tv
                    in (fupd, ft, fieldty, bv) end) fs
      in
        (t, fn () => List.foldr (fn ((c, ft, fieldty, bv), acc) =>
                                    mk_comb (mk_comb (const_at c ft, combinSyntax.mk_K_1 (bv (), resolve fieldty)), acc))
                                (br ()) ups)
      end

and infer2 env line (e : S.expr) : hol_type * (unit -> term) =
  case e of
    S.Neg a =>
      let val (ta, ba) = infer env line a in
        negations := ta :: !negations;
        (ta, fn () => let val t = resolve ta in
                        if t = intSyntax.int_ty then intSyntax.mk_negated (ba ())
                        else if wordsSyntax.is_word_type t then wordsSyntax.mk_word_2comp (ba ())
                        else err line ("unary - is on int and on words, and " ^ pr a ^ " is a " ^ show_ty t)
                      end)
      end
  | S.Bin (oper, l, r) =>
      let
        val (tl, bl) = infer env line l
        val (tr, br) = infer env line r
        fun both_bool mk =
          (unify_or line (fn _ => oper ^ " needs a bool on its left") bool tl;
           unify_or line (fn _ => oper ^ " needs a bool on its right") bool tr;
           (bool, fn () => mk (bl (), br ())))
        fun same () = unify_or line (fn (a, b) => "the two sides of " ^ oper ^ " have different types: " ^ show_ty a ^
                                                  " and " ^ show_ty b) tl tr
      in
        case oper of
          "and" => both_bool mk_conj
        | "or" => both_bool mk_disj
        | "implies" => both_bool mk_imp
        | "==" => (same (); (bool, fn () => mk_eq (bl (), br ())))
        | "!=" => (same (); (bool, fn () => mk_neg (mk_eq (bl (), br ()))))
        | "in" =>
            (* x in l, of a list, is that x is one of its items; x in s, of a set, that x is a member. *)
            (case total listSyntax.dest_list_type (resolve tr) of
               SOME el => (unify_or line (fn (a, b) => "the left of in is a " ^ show_ty b ^ ", and the list holds " ^ show_ty a) el tl;
                           (bool, fn () => listSyntax.mk_mem (bl (), br ())))
             | NONE => (unify_or line (fn (a, b) => "the right of in is a list or a set of " ^ show_ty (resolve tl) ^
                                                   ", and is a " ^ show_ty b) (tl --> bool) tr;
                        (bool, fn () => pred_setSyntax.mk_in (bl (), br ()))))
        | "subset" => err line "subset is not elaborated yet"
        | _ =>
            if mem oper ["+", "-", "*", "/", "%"] then (same (); (tl, fn () => arith line oper tl (bl (), br ())))
            else (same (); (bool, fn () => compare line oper tl (bl (), br ())))
      end
  | S.If (c, a, b) =>
      let val (tc, bc) = infer env line c val (ta, ba) = infer env line a val (tb, bb) = infer env line b in
        unify_or line (fn _ => "the condition of an if is a bool") bool tc;
        unify_or line (fn (x, y) => "the two branches of an if have different types: " ^ show_ty x ^ " and " ^ show_ty y) ta tb;
        (ta, fn () => mk_cond (bc (), ba (), bb ()))
      end
  | S.Match (x, arms) =>
      let
        val (tx, bx) = infer env line x
        val rt = fresh ()
        val arms' = ListPair.zip (List.tabulate (length arms, fn i => i),
                      map (fn (p, rhs) =>
                             let val (kind, binds) = ctor_pat line env p tx
                                 val (tr, br) = infer (binds @ env) line rhs
                             in unify_or line (fn (a, b) => "the arms of this match have different types: " ^ show_ty a ^
                                                            " and " ^ show_ty b) rt tr;
                                (kind, br)
                             end) arms)
      in (rt, fn () => build_case line (resolve tx) (bx ()) arms') end
  | S.Let (p, v, body) =>
      let
        val (tv, bv) = infer env line v
        fun lpat (S.PVar x) = let val u = fresh () in (u, [(x, V u)], fn () => mk_var (x, resolve u)) end
          | lpat (S.PTuple ps) =
              let val parts = map lpat ps in
                (pairSyntax.list_mk_prod (map #1 parts), List.concat (map #2 parts),
                 fn () => pairSyntax.list_mk_pair (map (fn (_, _, b) => b ()) parts))
              end
          | lpat _ = err line "a let binds a name or a tuple of names"
        val (pt, binds, bp) = lpat p
        val _ = unify_or line (fn (a, b) => "this let binds a " ^ show_ty a ^ " to a " ^ show_ty b) pt tv
        val (tb, bb) = infer (binds @ env) line body
      in (tb, fn () => pairSyntax.mk_anylet ([(bp (), bv ())], bb ())) end
  | S.Tuple es =>
      let val parts = map (infer env line) es in
        (pairSyntax.list_mk_prod (map #1 parts), fn () => pairSyntax.list_mk_pair (map (fn (_, b) => b ()) parts))
      end
  | S.ListLit es =>
      let val u = fresh () val parts = map (infer env line) es in
        List.app (fn (t, _) => unify_or line (fn _ => "the items of a list have different types") u t) parts;
        (listSyntax.mk_list_type u, fn () => listSyntax.mk_list (map (fn (_, b) => b ()) parts, resolve u))
      end
  | S.Quant (q, bs, body) =>
      let val vs = map (fn (t, n) => (n, hol_ty line t)) bs
          val (tb, bb) = infer (map (fn (n, t) => (n, V t)) vs @ env) line body
      in
        unify_or line (fn _ => "the body of " ^ q ^ " is a bool") bool tb;
        (bool, fn () => (if q = "forall" then list_mk_forall else list_mk_exists) (map mk_var vs, bb ()))
      end
  | S.Lambda (bs, body) =>
      let val vs = map (fn (t, n) => (n, hol_ty line t)) bs
          val (tb, bb) = infer (map (fn (n, t) => (n, V t)) vs @ env) line body
      in (List.foldr (op -->) tb (map #2 vs), fn () => list_mk_abs (map mk_var vs, bb ())) end
  | S.Index _ => err line "indexing is not elaborated yet"
  | S.SetOf _ => err line "set comprehensions are not elaborated yet"
  | _ => raise Fail "infer2: handled by infer"

(* One expression, to one closed-off HOL term: inference, then literals default to num, then the term is built. *)
fun elab_expr env line (expected : hol_type option) e =
  let
    val _ = tsubst := []
    val _ = literals := []
    val _ = negations := []
    val (t, b) = infer env line e
    val _ = case expected of
              SOME x => unify_or line (fn (want, got) => pr e ^ " is a " ^ show_ty got ^ ", but a " ^ show_ty want ^
                                                         " is needed here") (flex x) t
            | NONE => ()
    val _ = List.app (fn u => if is_uvar (walk u) then unify u intSyntax.int_ty else ()) (!negations)
    val _ = List.app (fn u => if is_uvar (walk u) then unify u num_ty else ()) (!literals)
    val tm = b ()
  in
    if List.exists is_uvar (type_vars_in_term tm) then
      err line ("cannot tell the type of everything in " ^ pr e ^ ": name a typed variable, or use a named conversion")
    else tm
  end

(* ---- Facts ---- *)

(* What a theorem of this file was declared with, so a call can pass its arguments in order. *)
type meta = {params : (string * hol_type) list, nreq : int}
val metas : (string * meta) list ref = ref []

(* Facts read like the surface: n + 1, never SUC n. *)
fun surface_fact th = PURE_REWRITE_RULE [arithmeticTheory.ADD1] th handle HOL_ERR _ => th

(* Facts a theory adds under names that are words, as it adds methods: a HOL theorem, proved by the kernel, and named here. *)
val added_facts : (string * thm) list ref = ref []
fun add_fact name th = added_facts := (name, th) :: List.filter (fn (n, _) => n <> name) (!added_facts)

(* The library's facts, by names that are words. *)
fun library_facts () = !added_facts @
  [("add_one", arithmeticTheory.ADD1), ("update", combinTheory.APPLY_UPDATE_THM),
   ("element", surface_fact listTheory.EL), ("length", surface_fact listTheory.LENGTH),
   ("to_num_less", wordsTheory.w2n_lt),                          (* to_num(w) < dimword *)
   ("to_word_of_to_num", wordsTheory.n2w_w2n),                   (* to_word(to_num(w)) == w *)
   ("to_word_plus", wordsTheory.word_add_n2w),                   (* to_word(a) + to_word(b) == to_word(a + b) *)
   ("to_word_times", wordsTheory.word_mul_n2w),                  (* to_word(a) * to_word(b) == to_word(a * b) *)
   ("to_word_equal", wordsTheory.n2w_11),                        (* to_word(a) == to_word(b), mod the word size *)
   ("shift_left_is_times", wordsTheory.WORD_MUL_LSL),            (* shift_left(w, n) == to_word(power(2, n)) * w *)
   ("word_plus_assoc", GSYM wordsTheory.WORD_ADD_ASSOC),         (* a + b + c == a + (b + c) *)
   ("word_size", wordsTheory.dimword_def),
   ("some_not_none", optionTheory.NOT_SOME_NONE),                (* Some(x) != None *)
   ("unwrap_some", optionTheory.THE_DEF),                        (* unwrap(Some(x)) == x *)
   ("zero_plus", CONJUNCT1 arithmeticTheory.ADD),                (* 0 + n == n *)
   ("to_word_successor", wordsTheory.n2w_SUC),                   (* to_word(n + 1) == to_word(n) + 1 *)
   ("to_word_unsigned_less", wordsTheory.word_lo_n2w),           (* unsigned_less(to_word(a), to_word(b)), mod the word size *)
   ("to_word_unsigned_greater_eq", wordsTheory.word_hs_n2w),
   ("if_true", prove (Term [QUOTE "!c (a:'a) b. c ==> ((if c then a else b) = a)"], rw [])),
   ("if_false", prove (Term [QUOTE "!c (a:'a) b. ~c ==> ((if c then a else b) = b)"], rw []))]

fun find_fact line n =
  let
    val thys = current_theory () :: !imports
    fun try [] = NONE
      | try (thy :: rest) = (SOME (DB.fetch thy n) handle HOL_ERR _ => try rest)
    fun try_def [] = NONE
      | try_def (thy :: rest) = (SOME (DB.fetch thy (n ^ "_def")) handle HOL_ERR _ => try_def rest)
    val lib = library_facts ()
    (* A library name's definition, by the library name: resize is w2w's. *)
    fun alias_def () = case assoc n aliases of
                         SOME (thy, c) => (SOME (DB.fetch thy (c ^ "_def")) handle HOL_ERR _ => NONE)
                       | NONE => NONE
  in
    case try thys of
      SOME th => surface_fact th
    | NONE => (case try_def thys of
                 SOME th => surface_fact th
               | NONE => (case assoc n lib of
                            SOME th => th
                          | NONE => (case alias_def () of
                                       SOME th => surface_fact th
                                     | NONE => err line ("no theorem or definition named " ^ n ^ " in this file or its imports"))))
  end

fun fact_name line (S.Id n) = n
  | fact_name line e = err line ("a fact is named, and " ^ pr e ^ " is not a name")

(* ---- Proofs ---- *)

type pctx = {thm : string, line : int, lets : (string * S.expr) list,
             ih : (thm * string * term) option,    (* the induction hypothesis, the decreasing parameter, its predecessor *)
             params : (string * hol_type) list}

fun goal_env (ctx : pctx) (asl, w) =
  map (fn (x, e) => (x, M e)) (#lets ctx) @
  map (fn v => let val (n, t) = dest_var v in (n, V t) end) (free_varsl (w :: asl))

fun elab_in (ctx : pctx) g line expected e = elab_expr (goal_env ctx g) line expected e

fun hol_msg e = Feedback.exn_to_string e

(* A method that could not run here, said in the prover's words rather than in HOL4's. *)
exception Leaf of string

(* What a failed step was missing, as far as the simplifier can tell: the goal it leaves, and the fact that goal needs. Asked
   only when a step has failed, so it costs nothing on a proof that goes through. *)
fun missing (orig : goal) (asl, w) =
  if aconv w F then
    let val ow = snd orig in
      if aconv ow F then "this needs the facts here to contradict each other, and they were not found to"
      else if null asl then "this is false: " ^ show_term ow ^ " simplifies to false"
      else "with the facts here, " ^ show_term ow ^ " simplifies to false: it does not follow from them"
    end
  else "this needs " ^ show_term w ^ ", which is not among the facts here"

fun explain g =
  let val left = (fst (gvs [] g) handle Interrupt => raise Interrupt | _ => [g])
  in case left of
       [] => "\n    The goal was:\n" ^ show_goal g
     | h :: rest => ".\n    " ^ missing g h ^
                    (if null rest then "" else " (and " ^ Int.toString (length rest) ^ " more goals are left)") ^
                    (if aconv (snd h) F then ".\n    The goal was:\n" ^ show_goal g
                     else ".\n    What is left, simplified:\n" ^ show_goal h)
  end

(* A tactic that must close its goal; if it does not, the error names the line, says what is missing, and shows what is left. *)
fun closing line what (tac : tactic) : tactic = fn g =>
  let val (gs, v) = tac g handle e as Elab _ => raise e
                               | Interrupt => raise Interrupt
                               | Leaf msg => err line (what ^ " failed: " ^ msg ^ explain g)
                               | HOL_ERR _ => err line (what ^ " failed: no proof was found" ^ explain g)
                               | e => err line (what ^ " failed (" ^ hol_msg e ^ ").\n    The goal was:\n" ^ show_goal g)
  in if null gs then (say ("      closed at line " ^ Int.toString line ^ "\n");
                      (gs, fn ths => let val th = v ths in say ("      built line " ^ Int.toString line ^ "\n"); th end))
     else err line (what ^ " did not finish" ^
                    (if length gs > 1 then ", and leaves " ^ Int.toString (length gs) ^ " goals; the first" else "") ^
                    ".\n    " ^ missing g (hd gs) ^ ".\n    What is left:\n" ^ show_goal (hd gs)) end

val builtin_methods = ["simplify", "rewrite", "use", "apply", "forward", "cases", "split_case", "split_ifs", "split_pairs", "strip",
                       "arith", "algebra", "by_contradiction", "bits", "compute", "at", "substitute", "split_cases", "opposites"]

(* Methods a theory adds for its own kind of goal, such as running a VM's code: a name, and a tactic given the facts of the by.
   They are automation at the leaves like the others, and their facts must be needed like the others'. *)
val library_methods : (string * (thm list -> tactic)) list ref = ref []
(* True while a step is run again without one of its facts, so that a theory's method can bound its work there: a rerun that
   stops short only keeps the fact, so a bound never refuses a theorem, and a bound in steps, not time, gives the same answer on
   every machine. *)
val rerunning = ref false

fun add_method name f =
  library_methods := (name, f) :: List.filter (fn (n, _) => n <> name) (!library_methods)

fun all_methods () = builtin_methods @ map #1 (!library_methods)
fun is_method n = mem n (all_methods ())

(* Why a method failed, when HOL4's tactic under it raised an error. *)
fun leaf_failure line name args shared =
  let fun named () = String.concatWith ", " (map (fn a => S.print_expr 0 a) args)
      fun conclusion a = (show_term (snd (strip_imp_only (snd (strip_forall (concl (find_fact line (fact_name line a))))))))
                         handle Elab _ => S.print_expr 0 a
  in
    case (name, args) of
      ("use", _) => "use found no proof from the facts here" ^
                    (if null args andalso null shared then "" else " and those named")
    | ("apply", [a]) => "apply " ^ S.print_expr 0 a ^ ": what it concludes, " ^ conclusion a ^ ", does not match what is to be shown"
    | ("forward", [a]) => "forward " ^ S.print_expr 0 a ^ ": no facts here meet what it requires"
    | ("cases", [a]) => "cases " ^ S.print_expr 0 a ^ ": it cannot be split into cases"
    | ("compute", _) => "compute could not evaluate what is to be shown"
    | ("bits", _) => "bits found it false for some bits, or it is not about words of a fixed size"
    | ("split_case", _) => "split_case found no case or match to split"
    | ("split_cases", _) => "split_cases found no case or match to split"
    | ("simplify", _) => "simplify made no progress" ^ (if null args then "" else " with " ^ named ())
    | ("rewrite", _) => "rewrite made no progress" ^ (if null args then "" else " with " ^ named ())
    | _ => name ^ " could not be applied here"
  end

fun method ctx line shared (name, args) : tactic =
  fn g => method0 ctx line shared (name, args) g
          handle HOL_ERR _ => raise Leaf (leaf_failure line name args shared)

and method0 ctx line shared (name, args) : tactic =
  let fun facts () = map (find_fact line o fact_name line) args @ shared
      fun one () = case args of [a] => a | _ => err line (name ^ " takes one argument")
  in
    case name of
      "simplify" => (fn g => gvs (facts ()) g)
    | "rewrite" => (fn g => rw (facts ()) g)
    | "use" => (fn g => metis_tac (facts ()) g)
    | "apply" => (fn g => irule (find_fact line (fact_name line (one ()))) g)
    | "forward" => (fn g => (drule_all (find_fact line (fact_name line (one ()))) THEN strip_tac) g)
    | "cases" => (fn g => Cases_on [QUOTE "", ANTIQUOTE (elab_in ctx g line NONE (one ())), QUOTE ""] g)
    | "split_case" => (fn g => (if null args then CASE_TAC else err line "split_case takes no arguments") g)
    | "split_ifs" => (fn g => (if null args then rpt (IF_CASES_TAC ORELSE CASE_TAC) else err line "split_ifs takes no arguments") g)
    | "split_pairs" => (fn g => rpt (pairarg_tac >> gvs (facts ())) g)
    | "strip" => rpt strip_tac
    | "arith" => (fn g => (gvs (SF numSimps.ARITH_ss :: SF intSimps.INT_ARITH_ss :: facts ())
                           THEN TRY (DECIDE_TAC ORELSE intLib.ARITH_TAC)) g)
    | "by_contradiction" => CCONTR_TAC
 | "at" => (fn (g as (asl, _)) =>
                 let val tms = map (fn a => elab_in ctx g line NONE a) args
                     val _ = if null tms then err line "at takes the values to use a fact for all at" else ()
                     fun inst a =
                       let val (vs, _) = strip_forall a in
                         if length vs >= length tms andalso
                            ListPair.all (fn (v, t) => type_of v = type_of t) (List.take (vs, length tms), tms)
                         then SOME (ISPECL tms (ASSUME a)) else NONE
                       end
                     val ths = List.mapPartial inst asl
                 in if null ths then err line ("at: no fact here holds for all values like " ^
                                               String.concatWith ", " (map show_term tms))
                    (* Simplified on its own first: with the fact it came from, the simplifier would rewrite it away. *)
                    else MAP_EVERY (fn th => ASSUME_TAC (SIMP_RULE (srw_ss ()) [SF numSimps.ARITH_ss] (BETA_RULE th))) ths g end)
 | "substitute" => (fn g => ASM_REWRITE_TAC (facts ()) g)
    | "opposites" => (fn (g as (asl, w)) =>
                        (* A goal where one fact is the negation of another, word for word, is closed; others are left. *)
                        if not (null args) then err line "opposites takes no arguments"
                        else case List.find (fn a => List.exists (fn b => aconv b (mk_neg a)) asl) asl of
                               SOME a => ACCEPT_TAC (CONTR w (MP (NOT_ELIM (ASSUME (mk_neg a))) (ASSUME a))) g
                             | NONE => ALL_TAC g)
    | "split_cases" => (fn g => (if null args then BasicProvers.EVERY_CASE_TAC else err line "split_cases takes no arguments") g)
    | "bits" => (fn g => (if null args then blastLib.BBLAST_TAC else err line "bits takes no arguments") g)
    | "compute" => (fn g => (if null args then EVAL_TAC else err line "compute takes no arguments") g)
    | "algebra" => (fn (g as (_, w)) =>
                      if not (null args) then err line "algebra takes no arguments"
                      else if is_eq w andalso type_of (lhs w) = intSyntax.int_ty then
                        (rpt (qpat_x_assum [QUOTE "(_ : int) = _"] mp_tac) THEN intLib.INT_RING_TAC) g
                      else ALL_TAC g)
    | _ => (case assoc name (!library_methods) of
              SOME f => (fn g => f (facts ()) g)
            | NONE => err line ("no method named " ^ name ^ "; the methods are " ^ String.concatWith ", " (all_methods ())))
  end

fun reasons_tac ctx line (rs : S.reason list) : tactic =
  let
    (* A bare method name is that method with no arguments. *)
    val rs = map (fn S.RName n => if is_method n then S.RCall (n, []) else S.RName n | r => r) rs
    val shared = List.mapPartial (fn S.RName n => SOME (find_fact line n) | _ => NONE) rs
    val steps = List.mapPartial (fn S.RName _ => NONE | r => SOME r) rs
    fun step (S.RCall c) = method ctx line shared c
      | step (S.RWith e) = (fn g as (_, w) =>
                              let val (v, _) = dest_exists w handle HOL_ERR _ => err line "with gives a value for an exists, and the goal is not one"
                              in EXISTS_TAC (elab_in ctx g line (SOME (type_of v)) e) g end)
      | step _ = ALL_TAC
  in
    if null steps then (fn g => gvs shared g) else List.foldl (fn (s, acc) => acc THEN step s) ALL_TAC steps
  end

(* Each fact a by names must be needed: the step, run again without it, must fail. A fact named at one place may be needed for
   only some of the goals it closes there, as in an arm for several cases, so a fact is needed if it is needed once, and the
   theorem is refused at its end if a fact is never needed. *)
val builtin_fact_methods = ["simplify", "rewrite", "use", "arith", "split_pairs", "substitute"]
fun is_fact_method m = mem m builtin_fact_methods orelse Option.isSome (assoc m (!library_methods))

fun bare rs = map (fn S.RName n => if is_method n then S.RCall (n, []) else S.RName n | r => r) rs

(* The facts of a by, in order, as the place each is written and the name it is written as. *)
fun fact_slots rs =
  List.concat (map (fn S.RName n => [S.print_reason (S.RName n)]
                     | S.RCall (m, args) => if is_fact_method m then map (fn a => S.print_expr 0 a) args else []
                     | _ => []) (bare rs))

(* The same by, without its k-th fact. *)
fun without k rs =
  let
    val i = ref 0
    fun keep () = (i := !i + 1; !i - 1 <> k)
  in
    List.mapPartial (fn S.RName n => if keep () then SOME (S.RName n) else NONE
                      | S.RCall (m, args) => if is_fact_method m then SOME (S.RCall (m, List.filter (fn _ => keep ()) args))
                                             else SOME (S.RCall (m, args))
                      | r => SOME r) (bare rs)
  end

val needed : ((int * int) * (string * bool)) list ref = ref []

fun note line k name was_needed =
  case assoc (line, k) (!needed) of
    SOME (_, b) => needed := ((line, k), (name, b orelse was_needed)) :: List.filter (fn (key, _) => key <> (line, k)) (!needed)
  | NONE => needed := ((line, k), (name, was_needed)) :: !needed

fun closes (tac : tactic) g = (null (fst (tac g)) handle Interrupt => raise Interrupt | _ => false)

fun check_needed ctx line rs (tac_of : S.reason list -> tactic) : tactic = fn g =>
  let val result = tac_of rs g
      fun rerun0 k = (rerunning := true; let val b = closes (tac_of (without k rs)) g in rerunning := false; b end)
                     handle e => (rerunning := false; raise e)
      fun rerun k name =
        if not (!verbose) then rerun0 k
        else let val _ = say ("    line " ^ Int.toString line ^ " without " ^ name ^ "\n")
                 val t0 = Time.now ()
                 val b = rerun0 k
             in say ("      " ^ (if b then "closes" else "fails") ^ " without it, in " ^
                     Time.toString (Time.- (Time.now (), t0)) ^ " s\n"); b end
      (* A step that does not close is reported as that, so its facts are not tried. *)
      val _ = if null (fst result) then List.foldl (fn (name, k) => (note line k name (not (rerun k name)); k + 1)) 0 (fact_slots rs)
              else 0
  in result end

fun unneeded_facts () =
  case List.filter (fn (_, (_, b)) => not b) (!needed) of
    [] => ()
  | bad => let val sorted = Listsort.sort (fn (((a, i), _), ((b, j), _)) => case Int.compare (a, b) of EQUAL => Int.compare (i, j) | c => c) bad
               val ((line, _), (name, _)) = hd sorted
               val others = map (fn ((l, _), (n, _)) => n ^ " at line " ^ Int.toString l) (tl sorted)
           in err line (name ^ " is not needed here: the step closes without it. A by names the facts it uses, so leave it out" ^
                        (if null others then "" else ". Nor are " ^ String.concatWith ", " others)) end

val default_tac : tactic = fn g => ((gvs [] THEN NO_TAC) ORELSE metis_tac []) g

fun by_what [] = "the automation"
  | by_what rs = "by " ^ String.concatWith ", " (map S.print_reason rs)

val plus_one_induction =
  prove (Term [QUOTE "!P:num -> bool. P 0 /\\ (!n:num. P n ==> P (n + 1)) ==> !n:num. P n"],
         gen_tac >> strip_tac >> Induct >> fs [arithmeticTheory.ADD1])

val num_cases_plus =
  prove (Term [QUOTE "!m:num. (m = 0) \\/ ?n:num. m = n + 1"], Cases >> simp [arithmeticTheory.ADD1])

fun requires_tac nreq : tactic = if nreq = 0 then ALL_TAC else DISCH_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS)

(* A fact known from here on, one assumption for each part of an and. An exists names its witnesses as written, so that
   after have exists num x where P, x is a name, with P known of it; the same for what a call ensures. *)
fun obtain line : thm_tactic = fn th => fn (g as (asl, w)) =>
  if is_conj (concl th) then (obtain line (CONJUNCT1 th) THEN obtain line (CONJUNCT2 th)) g
  else if is_exists (concl th) then
    let val (v, _) = dest_exists (concl th)
        val n = fst (dest_var v)
    in
      if List.exists (fn u => fst (dest_var u) = n) (free_varsl (w :: asl)) then
        err line (n ^ " is already a name here, so this have cannot name its witness " ^ n ^ ": choose another")
      else X_CHOOSE_THEN v (obtain line) th g
    end
  else ASSUME_TAC th g

(* A lemma used as a call: its arguments fill its parameters, its requires are proved here, and its ensures is then known. *)
fun call_tac (ctx : pctx) line f args rs : tactic = fn g =>
  let
    val (th, ps, nreq, is_rec) =
      if f = #thm ctx then
        case #ih ctx of
          SOME (ih, n, _) => (ih, List.filter (fn (x, _) => x <> n) (#params ctx),
                              #nreq (valOf (assoc "__current__" (!metas))), true)
        | NONE => err line (f ^ " calls itself, so it needs a decreases and a match on what decreases")
      else
        case assoc f (!metas) of
          SOME {params, nreq} => (DB.fetch (current_theory ()) f, params, nreq, false)
        | NONE =>
            (* A theorem of an imported theory takes its arguments in the order of its outer forall, and an implication
               under it is its requires. *)
            let fun try [] = (case assoc f (library_facts ()) of
                                SOME th => th
                              | NONE => err line (f ^ " is not a theorem of this file or its imports, so it cannot be called; name a fact in a by instead"))
                  | try (thy :: rest) = (DB.fetch thy f handle HOL_ERR _ => try rest)
                val th = try (!imports)
                val (vs, body) = strip_forall (concl th)
            in (th, map dest_var vs, if is_imp_only body then 1 else 0, false) end
    val ps_all = if is_rec then #params ctx else ps
    val _ = if length args <> length ps_all then
              err line (f ^ " has " ^ Int.toString (length ps_all) ^ " parameters, and is given " ^ Int.toString (length args))
            else ()
    val tms = ListPair.map (fn (a, (_, t)) => elab_in ctx g line (SOME t) a) (args, ps_all)
    val tms =
      if is_rec then
        let val (_, n, pred) = valOf (#ih ctx)
            val pairs = ListPair.zip (map #1 ps_all, tms)
            val arg = valOf (assoc n pairs)
        in if aconv arg pred then List.mapPartial (fn (x, t) => if x = n then NONE else SOME t) pairs
           else err line ("the call of " ^ f ^ " to itself must pass " ^ show_term pred ^ " for " ^ n ^ ", one less, and passes " ^
                          show_term arg)
        end
      else tms
    val inst = BETA_RULE (ISPECL tms th)
                 handle e => err line ("the arguments of " ^ f ^ " do not fit its parameters: " ^ hol_msg e)
    val has_req = nreq > 0
  in
    if has_req then
      let val (r, _) = dest_imp (concl inst) in
        (SUBGOAL_THEN r (fn rth => obtain line (MP inst rth))
         THENL [closing line ("proving the requires of " ^ f ^ ", " ^ by_what rs)
                  (if null rs then default_tac else check_needed ctx line rs (reasons_tac ctx line)), ALL_TAC]) g
      end
    else obtain line inst g
  end

(* The cases of a match in a proof. For num, 0 and n + 1. *)
fun match_tac (ctx : pctx) line e arms block : tactic = fn (g as (asl, w)) =>
  let
    val x = elab_in ctx g line NONE e
    val ty = type_of x
    val is_num = ty = num_ty
    val cases_th = if is_num then ISPEC x num_cases_plus
                   else ISPEC x (TypeBase.nchotomy_of ty handle HOL_ERR _ => err line ("cannot match on a " ^ show_ty ty))
    val disjs = strip_disj (concl cases_th)
    fun ctor_of d =
      let val r = rhs (snd (strip_exists d)) in
        if is_num then (if numSyntax.is_plus r then numSyntax.suc_tm else numSyntax.zero_tm) else fst (strip_comb r)
      end
    val ctors = map ctor_of disjs
    val used = ref []
    fun same c k = let val a = dest_thy_const c val b = dest_thy_const k in #Name a = #Name b andalso #Thy a = #Thy b end
    (* The names a pattern gives the arguments of the constructor c, if it is a pattern for c. A constructor's bare name is
       it with any arguments, unnamed. *)
    fun single c p =
      case p of
        S.PCon (k, ps) => if same c (find_const line k)
                          then SOME (map (fn S.PVar v => SOME v | S.PWild => NONE | _ => err line "patterns inside patterns are not elaborated yet") ps)
                          else NONE
      | S.PVar v => (case find_const_opt line v of SOME k => if is_ctor k andalso same c k then SOME [] else NONE
                                                 | NONE => err line ("a catch-all " ^ v ^ " is not elaborated in proofs yet; write _"))
      | S.PNum "0" => if same c numSyntax.zero_tm then SOME [] else NONE
      | S.PSucc v => if same c numSyntax.suc_tm then SOME [SOME v] else NONE
      | S.PWild => NONE
      | _ => err line "this pattern is not elaborated yet"
    (* An arm may name several cases, Halt | Li | Mov; each must be a case of what is matched, and named once. *)
    val _ = List.app (fn (ps, _) =>
                        if length ps < 2 then ()
                        else List.app (fn q => if q = S.PWild then err line "_ cannot be one of several patterns: it is all the rest"
                                               else if List.exists (fn c => Option.isSome (single c q)) ctors then ()
                                               else err line (S.print_pat q ^ " is not a case of " ^ show_term x)) ps) arms
    fun arm_for c =
      let
        fun names_of (i, (ps, body)) =
          case List.mapPartial (single c) ps of
            [ns] => SOME (i, ns, body)
          | [] => NONE
          | _ => err line ("this arm names " ^ alias_of c ^ " twice")
        val indexed = ListPair.zip (List.tabulate (length arms, fn i => i), arms)
      in
        case List.mapPartial names_of indexed of
          [a] => a
        | [] => (case List.find (fn (_, (ps, _)) => ps = [S.PWild]) indexed of
                   SOME (i, (_, body)) => (i, [], body)
                 | NONE => err line ("this match does not cover " ^ alias_of c))
        | _ => err line ("this match has two arms for " ^ alias_of c)
      end
    (* An arm for several cases is proved once for each, and a failure says which case it was. *)
    fun several i = case #1 (List.nth (arms, i)) of [S.PWild] => true | [_] => false | _ => true
    fun in_case i eq (tac : tactic) : tactic =
      if not (several i) then tac
      else fn g => tac g handle Elab (msg, l) => raise Elab ("in the case " ^ show_term (rhs (concl eq)) ^ ": " ^ msg, l)
    fun disj_tac (c, d) : thm_tactic = fn dth =>
      let
        val (i, names, body) = arm_for c
        val _ = used := i :: !used
        val (bvs, _) = strip_exists d
        fun choose [] _ = (fn eq => (if is_var x then SUBST_ALL_TAC eq else (ASSUME_TAC eq THEN TRY (SUBST1_TAC eq)))
                                    THEN in_case i eq (block (#2 (List.nth (arms, i)))))
          | choose (bv :: rest) ns = fn th => fn (g as (asl, w)) =>
              let val name = case ns of (SOME n) :: _ => n | _ => fst (dest_var bv)
                  val v = variant (free_varsl (concl th :: w :: asl)) (mk_var (name, type_of bv))
                  val v = case ns of (SOME n) :: _ => if fst (dest_var v) = n then v
                                                       else err line (n ^ " is already a name here: choose another")
                                   | _ => v
              in X_CHOOSE_THEN v (choose rest (case ns of [] => [] | _ :: t => t)) th g end
      in choose bvs (if null bvs then [] else names) dth end
    val pairs = ListPair.zip (ctors, disjs)
    fun chain [p] = disj_tac p
      | chain (p :: rest) = DISJ_CASES_THEN2 (disj_tac p) (chain rest)
      | chain [] = err line "a match on a type with no constructors"
    val result = chain pairs cases_th g
    val _ = List.app (fn i => if mem i (!used) then () else err line ("arm " ^ Int.toString (i + 1) ^ " of this match is never used"))
                     (List.tabulate (length arms, fn i => i))
  in result end

(* The goal before each step of a proof, as the proof ran: one entry each time a step runs, so a step inside a match or an induction
   has one for each case. The renderer shows them, so a proof can be read goal by goal. Inside the k + 1 case of a proof with
   decreases, a step can also use the claim itself for k, which is held for calls and is not a fact of the goal: it is recorded
   beside the goal, with the name of k. *)
val trace : (int * (goal * (string * term) option)) list ref = ref []

fun block (ctx : pctx) (ss : S.stmt list) : tactic =
  case ss of
    S.St (line, _) :: _ =>
      (fn g => (trace := (line, (g, Option.map (fn (ih, _, k) => (fst (dest_var k), concl ih)) (#ih ctx))) :: !trace;
                say ("    step at line " ^ Int.toString line ^ "\n");
                block' ctx ss g))
  | _ => block' ctx ss

and block' (ctx : pctx) (ss : S.stmt list) : tactic =
  case ss of
    [] => closing (#line ctx) "the end of this block" default_tac
  | S.St (line, s) :: rest =>
      let val ctx = {thm = #thm ctx, line = line, lets = #lets ctx, ih = #ih ctx, params = #params ctx}
          fun last what = if null rest then () else err line ("nothing can follow " ^ what ^ ": it closes the goal")
      in
        case s of
          S.Have (e, rs) =>
            (fn g => (SUBGOAL_THEN (elab_in ctx g line (SOME bool) e) (obtain line)
                      THENL [closing line ("have " ^ pr e ^ ", " ^ by_what rs)
                               (if null rs then default_tac else check_needed ctx line rs (reasons_tac ctx line)),
                             block ctx rest]) g)
        | S.CallS (f, args, rs) => call_tac ctx line f args rs THEN block ctx rest
        | S.By rs => (last "a by"; closing line (by_what rs) (check_needed ctx line rs (reasons_tac ctx line)))
        | S.Contradiction =>
            (last "contradiction";
             closing line "contradiction" (fn g => ((CCONTR_TAC THEN gvs [] THEN NO_TAC) ORELSE metis_tac []) g))
        | S.LetS (x, e) => block {thm = #thm ctx, line = line, lets = (x, e) :: #lets ctx, ih = #ih ctx, params = #params ctx} rest
        | S.IfS (c, a, NONE) =>
            (fn g => (ASM_CASES_TAC (elab_in ctx g line (SOME bool) c) THENL [block ctx a, block ctx rest]) g)
        | S.IfS (c, a, SOME b) =>
            (last "an if with an else";
             fn g => (ASM_CASES_TAC (elab_in ctx g line (SOME bool) c) THENL [block ctx a, block ctx b]) g)
        | S.MatchS (e, arms) => (last "a match"; match_tac ctx line e arms (block ctx))
        | S.Assert _ => err line "assert belongs in an example, not in a proof"
        | _ => err line "a program statement in a proof: proofs about programs are not elaborated yet"
      end

(* ---- Items ---- *)

fun params_of line ps = map (fn (_, t, n) => (n, hol_ty line t)) ps

(* What a theorem claims: for all its parameters, its requires imply its ensures. *)
fun statement_at lines line params requires ensures =
  let
    val ps = params_of line params
    val env = map (fn (n, t) => (n, V t)) ps
    (* Each clause is elaborated at its own line, when the parser gave it. *)
    val lines = if length lines = length requires + 1 then lines else List.tabulate (length requires + 1, fn _ => line)
    val rs = ListPair.map (fn (r, l) => elab_expr env l (SOME bool) r) (requires, lines)
    val e = elab_expr env (List.last lines) (SOME bool) ensures
    val vars = map mk_var ps
    val stmt_vars = free_varsl (e :: rs)
    val _ = List.app (fn v => if tmem v stmt_vars then ()
                              else err line ("the parameter " ^ fst (dest_var v) ^ " is not used in the statement")) vars
  in (ps, length rs, list_mk_forall (vars, if null rs then e else mk_imp (list_mk_conj rs, e))) end

fun statement line params requires ensures = statement_at [] line params requires ensures

(* And back: a HOL statement as a theorem with no proof, its free and outer-quantified variables as its parameters. *)
fun delab_statement name tm : S.item =
  let
    val (outer, body) = strip_forall tm
    val rest = Listsort.sort (fn (a, b) => String.compare (fst (dest_var a), fst (dest_var b)))
                             (HOLset.listItems (HOLset.difference (FVL [body] empty_tmset, HOLset.addList (empty_tmset, outer))))
    val vars = outer @ rest
    fun spine t = if is_conj t then fst (dest_conj t) :: spine (snd (dest_conj t)) else [t]
    val (rs, e) = if is_imp_only body then (spine (fst (dest_imp body)), snd (dest_imp body)) else ([], body)
  in
    S.Item (0, [], S.Theorem {name = name, params = map (fn v => ([], surface_ty (type_of v), fst (dest_var v))) vars,
                              requires = map delab rs, decreases = NONE, ensures = delab e, body = [], lines = []})
  end

fun theorem_item line {name, params, requires, decreases, ensures, body, lines} =
  let
    val (ps, nreq, goal) = statement_at lines line params requires ensures
    val _ = metas := ("__current__", {params = ps, nreq = nreq}) :: List.filter (fn (k, _) => k <> "__current__") (!metas)
    val ctx0 = {thm = name, line = line, lets = [], ih = NONE, params = ps}
    val intro = MAP_EVERY (fn _ => GEN_TAC) ps
    val tac =
      case decreases of
        NONE => intro THEN requires_tac nreq THEN block ctx0 body
      | SOME (S.Id n) =>
          let
            val nty = case assoc n ps of SOME t => t | NONE => err line ("decreases names " ^ n ^ ", which is not a parameter")
            val _ = if nty = num_ty then () else err line "decreases names a num parameter"
            val (arms, aline) = case body of
                                  [S.St (l, S.MatchS (S.Id m, arms))] =>
                                    if m = n then (arms, l) else err l ("the proof matches on " ^ m ^ ", and decreases names " ^ n)
                                | _ => err line ("a proof with decreases is one match on " ^ n ^ ", with arms 0 and k + 1")
            val (zero, (k, succ)) =
              case arms of
                [([S.PNum "0"], z), ([S.PSucc k], s)] => (z, (k, s))
              | [([S.PSucc k], s), ([S.PNum "0"], z)] => (z, (k, s))
              | _ => err aline ("the match on " ^ n ^ " has two arms, 0 and k + 1")
            val rest = List.filter (fn (x, _) => x <> n) ps
            val kv = mk_var (k, num_ty)
            val nv = mk_var (n, num_ty)
          in
            intro
            THEN MAP_EVERY (fn v => SPEC_TAC (v, v)) (rev (map mk_var rest)) THEN SPEC_TAC (nv, nv)
            THEN HO_MATCH_MP_TAC plus_one_induction THEN BETA_TAC THEN CONJ_TAC
            THENL [MAP_EVERY (fn _ => GEN_TAC) rest THEN requires_tac nreq THEN block {thm = name, line = aline, lets = [], ih = NONE, params = ps} zero,
                   X_GEN_TAC kv THEN
                   DISCH_THEN (fn ih =>
                     MAP_EVERY (fn _ => GEN_TAC) rest THEN requires_tac nreq THEN
                     block {thm = name, line = aline, lets = [], ih = SOME (ih, n, kv), params = ps} succ)]
          end
      | SOME _ => err line "decreases names a parameter"
    val _ = needed := []
    fun stage what = say ("    " ^ name ^ ": " ^ what ^ "\n")
    val (gs, v) = tac ([], goal)
                    handle e as Elab _ => raise e
                         | e => err line ("the proof of " ^ name ^ " did not go through: " ^ hol_msg e)
    val _ = if null gs then () else err line ("the proof of " ^ name ^ " did not go through: goals are left")
    val _ = stage "every step ran; building the theorem"
    val th = v [] handle e => err line ("the proof of " ^ name ^ " did not go through: " ^ hol_msg e)
    val _ = if aconv (concl th) goal andalso null (hyp th) then ()
            else err line ("the proof of " ^ name ^ " proved something else: " ^ thm_to_string th)
    val _ = stage "built"
    val _ = unneeded_facts ()
    val _ = save_thm (name, th)
  in metas := (name, {params = ps, nreq = nreq}) :: !metas; th end

fun spec_body line (ss : S.stmt list) : S.expr =
  case ss of
    [S.St (_, S.Return e)] => e
  | S.St (l, S.LetS (x, e)) :: rest => S.Let (S.PVar x, e, spec_body line rest)
  | _ => err line "the body of a spec is lets, then one return"

fun pat_expr (S.PVar v) = S.Id v
  | pat_expr S.PWild = raise Fail "wildcard"
  | pat_expr (S.PCon (c, ps)) = S.Call (S.Id c, map pat_expr ps)
  | pat_expr (S.PNum n) = S.Num n
  | pat_expr (S.PSucc v) = S.Call (S.Id "SUC", [S.Id v])
  | pat_expr (S.PTuple ps) = S.Tuple (map pat_expr ps)

fun spec_item line {name, ret, params, body} =
  let
    val ps = params_of line params
    val rt = hol_ty line ret
    val fty = List.foldr (op -->) rt (map #2 ps)
    val e = spec_body line body
    val env = (name, V fty) :: map (fn (n, t) => (n, V t)) ps
    val head = S.Call (S.Id name, map (S.Id o #1) ps)
    val eqn =
      case e of
        S.Match (S.Id x, arms) =>
          if not (Option.isSome (assoc x ps)) then elab_expr env line (SOME bool) (S.Bin ("==", head, e))
          else
            let
              val counter = ref 0
              fun fill S.PWild = (counter := !counter + 1; S.PVar ("v" ^ Int.toString (!counter)))
                | fill (S.PCon (c, qs)) = S.PCon (c, map fill qs)
                | fill (S.PTuple qs) = S.PTuple (map fill qs)
                | fill p = p
              fun vars_of (S.PVar v) = [v] | vars_of (S.PCon (_, qs)) = List.concat (map vars_of qs)
                | vars_of (S.PTuple qs) = List.concat (map vars_of qs) | vars_of (S.PSucc v) = [v] | vars_of _ = []
              fun clause (p, rhs) =
                let
                  val p = case p of S.PWild => S.PVar x | _ => fill p
                  val pvs = List.filter (fn v => not (Option.isSome (find_const_opt line v))) (vars_of p)
                  val env' = map (fn v => (v, V (fresh ()))) pvs @ List.filter (fn (k, _) => k <> x) env
                  val lhs = S.Call (S.Id name, map (fn (n, _) => if n = x then pat_expr p else S.Id n) ps)
                in elab_expr env' line (SOME bool) (S.Bin ("==", lhs, rhs)) end
            in list_mk_conj (map clause arms) end
      | _ => elab_expr env line (SOME bool) (S.Bin ("==", if null ps then S.Id name else head, e))
    val th = Define [QUOTE "", ANTIQUOTE eqn, QUOTE ""]
               handle e => err line ("HOL did not accept the definition of " ^ name ^ ": " ^ hol_msg e)
  in th end

fun example_item line ss =
  List.app (fn S.St (l, S.Assert e) =>
               let val tm = elab_expr [] l (SOME bool) e
                   val th = EVAL tm
               in if aconv (rhs (concl th)) T then ()
                  else err l ("this example does not hold: " ^ pr e ^ " evaluates to " ^ show_term (rhs (concl th)))
               end
             | S.St (l, _) => err l "an example holds asserts only") ss

(* A struct: a HOL record type, by Datatype, with its fields in order. *)
fun struct_item line {name, fields} =
  let
    val _ = if null fields then err line ("the struct " ^ name ^ " has no fields") else ()
    val _ = if List.exists (fn {Thy, ...} => Thy = current_theory ()) (Type.decls name)
            then err line ("the type " ^ name ^ " is already defined in this file") else ()
    val fs = map (fn (t, f) => (f, ParseDatatype.dAQ (hol_ty line t))) fields
    val _ = Datatype.astHol_datatype [(name, ParseDatatype.Record fs)]
              handle e => err line ("HOL did not accept the struct " ^ name ^ ": " ^ hol_msg e)
  in () end

datatype result = Defined of string * thm | Proved of string * thm | Checked of int | Declared of string

fun item (S.Item (line, _, i)) : result list =
  case i of
    S.Import ns =>
      (List.app (fn n => if mem n (ancestry "-") orelse n = current_theory () then ()
                         else err line ("cannot import " ^ n ^ ": it is not an ancestor of this theory")) ns;
       imports := !imports @ ns; [])
  | S.Spec r => [Defined (#name r, spec_item line r)]
  | S.Theorem r => [Proved (#name r, theorem_item line r)]
  | S.Example ss => (example_item line ss; [Checked line])
  | S.Struct r => (struct_item line r; [Declared (#name r)])
  | S.Func r => err line ("the function " ^ #name r ^ " is a program: proofs about programs are not elaborated yet")

(* Elaborate a whole file, in order. Any error stops it, with the file and line. *)
exception Failed of string * int * string    (* file, line, message *)

fun load_source name src : result list =
  let
    val items = S.parse src handle S.Syntax (msg, line) => raise Failed (name, line, msg)
    val _ = imports := []
    val _ = metas := []
    val _ = trace := []
    fun go [] acc = rev acc
      | go (it :: rest) acc =
          let val rs = item it handle Elab (msg, line) => raise Failed (name, line, msg)
              val _ = List.app (fn Defined (n, _) => print ("  spec     " ^ n ^ "\n")
                                 | Proved (n, _) => print ("  theorem  " ^ n ^ "\n")
                                 | Checked l => print ("  example  at line " ^ Int.toString l ^ "\n")
                                 | Declared n => print ("  struct   " ^ n ^ "\n")) rs
          in go rest (List.revAppend (rs, acc)) end
  in go items [] end

fun load_file path : result list =
  load_source path (S.read_file path)
  handle Failed (f, l, msg) => raise Fail ("\n" ^ f ^ ":" ^ Int.toString l ^ ": " ^ msg ^ "\n")

end
