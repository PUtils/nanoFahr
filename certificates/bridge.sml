(* The bridge: proves, from OpenTheory's base library, the assumptions HOL4's articles make that no article before them proves,
   and writes the proofs as an article. Run under HOL4's logging kernel (a HOL4 built with bin/build --otknl), in the directory
   certificates/bridge.py wrote, by certificates/bridge.sh.

   Base's theorems are read as assumptions: in the article this writes they are `axiom` commands, which certificates/chain.py
   turns into references to the theorems base's own articles proved. Where a proof here leans on a theorem of HOL4's own (a
   tactic citing one of boolTheory's), that theorem is an assumption too, and the next round of bridge.py lists it as a goal. *)

load "OpenTheoryReader"; load "Logging"; load "tautLib"; load "metisLib";
open HolKernel boolLib bossLib OpenTheoryReader;

val _ = new_theory "nanofahr_bridge";
val _ = use "decls.sml";
val _ = List.app (fn t => (load (t ^ "Theory")) handle _ => print ("(no theory " ^ t ^ ")\n")) theories;
val _ = List.app (fn (_, n, a) => new_type (n, a)) own_types;
(* Each of base's constants HOL4 lacks, at the least general type covering its uses in base's theorems (bridge.py's lgg), so
   that no proof here can use it at a type its real one does not have. *)
fun hol_type (TyV a) = mk_vartype ("'" ^ a)
  | hol_type (TyO (n, args)) =
    let val {Thy, Tyop} = tyop_name_of n in mk_thy_type {Thy = Thy, Tyop = Tyop, Args = map hol_type args} end
and tyop_name_of k =
  case assoc1 k mapped_types of
      SOME (_, (thy, n)) => {Thy = thy, Tyop = n}
    | NONE => case List.find (fn (a, _, _) => a = k) own_types of
                  SOME (_, n, _) => {Thy = "nanofahr_bridge", Tyop = n}
                | NONE => (case String.fields (fn c => c = #".") k of
                               "HOL4" :: thy :: rest => {Thy = thy, Tyop = String.concatWith "." rest}
                             | _ => raise Fail ("no HOL4 name for type " ^ k));
val _ = List.app (fn (_, n, ty) => new_constant (n, hol_type ty)) own_consts;

fun key (ns, n) = String.concatWith "." (ns @ [n]);
fun hol4 k =
  case String.fields (fn c => c = #".") k of
      "HOL4" :: thy :: rest => SOME (thy, String.concatWith "." rest)
    | _ => NONE;

fun const_name otn =
  let val k = key otn in
    case assoc1 k mapped_consts of
        SOME (_, (thy, n)) => {Thy = thy, Name = n}
      | NONE =>
        case List.find (fn (a, _, _) => a = k) own_consts of
            SOME (_, n, _) => {Thy = "nanofahr_bridge", Name = n}
          | NONE => (case hol4 k of SOME (thy, n) => {Thy = thy, Name = n}
                                  | NONE => raise Fail ("no HOL4 name for constant " ^ k))
  end;

fun tyop_name otn =
  let val k = key otn in
    case assoc1 k mapped_types of
        SOME (_, (thy, n)) => {Thy = thy, Tyop = n}
      | NONE =>
        case List.find (fn (a, _, _) => a = k) own_types of
            SOME (_, n, _) => {Thy = "nanofahr_bridge", Tyop = n}
          | NONE => (case hol4 k of SOME (thy, n) => {Thy = thy, Tyop = n}
                                  | NONE => raise Fail ("no HOL4 name for type " ^ k))
  end;

val reader : reader = {
  define_tyop = fn _ => raise Fail "the bridge's inputs define nothing",
  define_const = fn _ => fn _ => raise Fail "the bridge's inputs define nothing",
  axiom = fn _ => fn (h, c) => mk_thm (h, c),
  const_name = const_name,
  tyop_name = tyop_name};

(* Each statement is its own small article, so that one HOL4 cannot read (a constant of base's at a type more general than
   HOL4's counterpart has) is skipped alone. *)
fun read_each file =
  let
    val text = TextIO.inputAll (TextIO.openIn file)
    fun split s = case Substring.position "6\nversion\n" s of
                      (a, b) => if Substring.isEmpty b then [a] else a :: split (Substring.slice (b, 10, NONE))
    val parts = map Substring.string (List.tl (split (Substring.full text)))
    fun one part = SOME (Net.listItems (raw_read_article (TextIO.openString ("6\nversion\n" ^ part)) reader))
                   handle _ => NONE
    val read = map one parts
  in (List.concat (List.mapPartial I read), length (List.filter (not o isSome) read)) end;

val (base, base_skipped) = read_each "base-thms.art";
val (goal_thms, goals_skipped) = read_each "goals.art";
val goals = map concl goal_thms;
(* HOL4's own definitions of its restricted quantifiers, which no article defines: where a proof cites one, certificates/chain.py
   makes it the constant's definition. *)
val base = base @ [boolTheory.RES_EXISTS_DEF, boolTheory.RES_FORALL_DEF, boolTheory.RES_EXISTS_UNIQUE_DEF,
                   boolTheory.BOUNDED_DEF, boolTheory.DATATYPE_TAG_DEF];
val _ = print (Int.toString base_skipped ^ " theorems of base and " ^ Int.toString goals_skipped ^ " goals not read\n");
val _ = print (Int.toString (length base) ^ " theorems of base, " ^ Int.toString (length goals) ^ " goals\n");

(* indexed by each theorem's conclusion with its outer quantifiers removed as well, so that an instance is found *)
val net = List.foldl (fn (th, n) => Net.insert (concl (SPEC_ALL th), th) (Net.insert (concl th, th) n)) Net.empty base;

(* Base's theorems whose constants, other than the connectives, all occur in the goal. *)
val connectives = map (fn (thy, n) => prim_mk_const {Thy = thy, Name = n})
  [("min", "="), ("min", "==>"), ("bool", "/\\"), ("bool", "\\/"), ("bool", "~"), ("bool", "!"), ("bool", "?"),
   ("bool", "T"), ("bool", "F")];
fun names t = List.filter (fn c => not (List.exists (same_const c) connectives)) (find_terms is_const t)
              |> map (fn c => let val {Thy, Name, ...} = dest_thy_const c in Thy ^ "$" ^ Name end)
              |> Lib.mk_set;
(* and those whose constants occur in base's definitions of the goal's constants, one level down *)
fun relevant g =
  let
    val ns0 = names g
    val defs = List.filter (fn th => null (hyp th) andalso is_eq (concl th) andalso is_const (lhs (concl th)) andalso
                              Lib.mem (let val {Thy, Name, ...} = dest_thy_const (lhs (concl th)) in Thy ^ "$" ^ Name end) ns0)
                           base
    val ns = Lib.mk_set (ns0 @ List.concat (map (names o concl) defs))
  in
    List.filter (fn th => let val ms = names (concl th) in not (null ms) andalso
                                List.all (fn m => Lib.mem m ns) ms end) base
  end;

(* A tautology prover that cites nothing but base's theorems: it splits on each atom with base's theorem that every boolean is
   T or F, rewrites with that case, and evaluates what is left with base's truth tables. HOL4's own tautology prover and Metis
   cite boolTheory's theorems, so proving those with them would go in circles. *)
fun find_base tm = List.find (fn th => aconv (concl th) tm) base;
val truth = valOf (find_base T) handle Option => raise Fail "base has no |- T";
val bool_cases = valOf (find_base ``!t. (t = T) \/ (t = F)``)
                 handle Option => raise Fail "base has no |- !t. (t = T) \/ (t = F)";
fun propositional t =
  is_var t orelse same_const t T orelse same_const t F orelse
  (is_neg t andalso propositional (dest_neg t)) orelse
  (List.exists (fn f => can f t) [dest_conj, dest_disj, dest_imp_only] andalso
     let val (a, b) = (fst (dest_conj t) handle _ => fst (dest_disj t) handle _ => fst (dest_imp_only t),
                       snd (dest_conj t) handle _ => snd (dest_disj t) handle _ => snd (dest_imp_only t))
     in propositional a andalso propositional b end) orelse
  (is_eq t andalso propositional (lhs t) andalso propositional (rhs t)) orelse
  (is_cond t andalso let val (c, a, b) = dest_cond t in propositional c andalso propositional a andalso propositional b end);
fun has_truth_value t = can (find_term (fn x => same_const x T orelse same_const x F)) t;
fun quantifier t = is_forall t orelse is_exists t;
val clauses =
  List.concat (map (CONJUNCTS o SPEC_ALL) base)
  |> map SPEC_ALL
  |> List.filter (fn th => null (hyp th) andalso is_eq (concl th) andalso
                     let val (l, r) = dest_eq (concl th) in
                       not (is_var l) andalso term_size r < term_size l andalso
                       HOLset.isSubset (FVL [r] empty_tmset, FVL [l] empty_tmset) andalso
                       ((has_truth_value l andalso propositional l andalso propositional r) orelse
                        (quantifier l andalso (is_var (snd (dest_abs (rand l))) handle _ => false)))
                     end);
fun connective t =
  same_const t T orelse same_const t F orelse is_neg t orelse is_conj t orelse is_disj t orelse is_imp_only t orelse
  (is_eq t andalso type_of (lhs t) = bool) orelse (is_cond t andalso type_of t = bool);
fun atoms t =
  if same_const t T orelse same_const t F then []
  else if is_neg t then atoms (dest_neg t)
  else if connective t then
    if is_cond t then let val (c, a, b) = dest_cond t in op_union aconv (atoms c) (op_union aconv (atoms a) (atoms b)) end
    else let val (_, [a, b]) = strip_comb t in op_union aconv (atoms a) (atoms b) end
  else [t];
fun evaluate g =
  if same_const g T then truth else
  let val th = QCONV (PURE_REWRITE_CONV clauses) g in
    if same_const (rhs (concl th)) T then EQ_MP (SYM th) truth else raise Fail "not a tautology"
  end;
val eq_true = valOf (List.find (fn th => can (match_term ``(x:bool = T) = x``) (concl th)) clauses)
              handle Option => raise Fail "base has no |- (x = T) = x";
fun refl_true t =
  let val (s, _) = match_term (lhs (concl eq_true)) (mk_eq (t, T)) in EQ_MP (SYM (INST s eq_true)) (REFL (lhs t)) end;
fun base_taut g =
  if is_forall g then let val (v, b) = dest_forall g in GEN v (base_taut b) end
  else case atoms g of
      [] => evaluate g
    | a :: rest =>
      if is_eq a andalso aconv (lhs a) (rhs a) then
        let val eq = QCONV (PURE_REWRITE_CONV [refl_true a]) g in EQ_MP (SYM eq) (base_taut (rhs (concl eq))) end
      else
      let
        fun branch v =
          let val eq = QCONV (PURE_REWRITE_CONV [ASSUME (mk_eq (a, v))]) g
          in EQ_MP (SYM eq) (base_taut (rhs (concl eq))) end
      in DISJ_CASES (SPEC a bool_cases) (branch T) (branch F) end;
val _ = print (Int.toString (length clauses) ^ " truth-table equations from base\n");

val _ = metisTools.limit := {time = SOME 10.0, infs = NONE};
(* Metis's own limit is not one: its retry with types runs on past it. *)
val _ = load "Timeout";
fun within (secs : real) f x = Timeout.apply (Time.fromReal secs) f x;

fun by_match g =
  tryfind (fn th => TAC_PROOF (([], g), MATCH_ACCEPT_TAC th)) (Net.match g net);
fun by_taut g = tautLib.TAUT_PROVE g;
fun by_metis g = metisLib.METIS_PROVE (relevant g) g;

(* Unfolding: base's definitions of the goal's constants, then beta reduction, then the tautology prover. *)
val definitions = List.filter (fn th => null (hyp th) andalso is_eq (concl th) andalso is_const (lhs (concl th)) andalso
                                       not (List.exists (same_const (lhs (concl th))) (``COND`` :: connectives))) base;
fun by_unfold g =
  let
    val defs = List.filter (fn th => can (find_term (fn x => is_const x andalso same_const x (lhs (concl th)))) g) definitions
    val eq = QCONV (PURE_REWRITE_CONV defs THENC TRY_CONV (TOP_DEPTH_CONV BETA_CONV) THENC TRY_CONV (PURE_REWRITE_CONV clauses)) g
  in EQ_MP (SYM eq) (base_taut (rhs (concl eq))) end;

val _ = use "bridge-proofs.sml";

(* A conjunction, each conjunct by the provers below. *)
fun by_conj prove g = let val (a, b) = dest_conj g in CONJ (prove a) (prove b) end;

(* Eta: both sides eta-reduced, then the tautology prover. *)
fun by_eta g =
  let val eq = QCONV (TOP_DEPTH_CONV ETA_CONV) g in EQ_MP (SYM eq) (base_taut (rhs (concl eq))) end;

val provers0 = [("match", by_match), ("base-taut", base_taut), ("unfold", by_unfold), ("eta", by_eta), ("special", by_special),
                ("taut", by_taut), ("metis", by_metis)];
fun prove_any g = tryfind (fn (_, p) => let val th = p g in
                                          if aconv (concl th) g andalso null (hyp th) then th else raise Fail "other" end)
                          provers0;
val provers = provers0 @ [("conj", by_conj prove_any)];

fun prove_goal g =
  let
    fun try [] = NONE
      | try ((name, p) :: rest) =
        (case (SOME (within 20.0 p g) handle _ => NONE) of
             SOME th => if aconv (concl th) g andalso null (hyp th) then SOME (name, th) else try rest
           | NONE => try rest)
  in try provers end;

val _ = Logging.set_const_name_handler
  (fn {Thy = "min", Name = "="} => ([], "=")
    | {Thy = "arithmetic", Name = "NUMERAL"} => (["Unwanted"], "id")
    | {Thy, Name} => (["HOL4", Thy], Name));
val _ = Logging.set_tyop_name_handler
  (fn {Thy = "min", Tyop = "fun"} => ([], "->")
    | {Thy = "min", Tyop = "bool"} => ([], "bool")
    | {Thy, Tyop} => (["HOL4", Thy], Tyop));

val out = TextIO.openOut "round.raw.art";
val _ = Logging.raw_start_logging [] out;
val failed = ref ([] : term list);
val _ = List.app (fn g =>
  case prove_goal g of
      SOME (name, th) => (Logging.export_thm th; print ("proved by " ^ name ^ "\n"))
    | NONE => (failed := g :: !failed; print ("NOT PROVED: " ^ term_to_string g ^ "\n"))) goals;
val _ = Logging.stop_logging ();
val _ = print (Int.toString (length goals - length (!failed)) ^ " of " ^ Int.toString (length goals) ^ " goals proved\n");
