(* The runner compiled to Arm64 in the logic: nfrun_decls through CakeML's backend by evaluation, as eval_cake_compileLib does for
   CakeML's own programs. pan_to_word by EVAL, the rest by cv_eval of backend_arm8's specialised functions, with the register
   allocation computed outside the logic (reg_allocComputeLib, unverified) and checked inside it by from_word_0. The result is the
   theorem nfrun_from_word_0: what from_word_0_arm8 gives, as constants. It also writes nfrun_compiled.S, the assembly of the same
   bytes, which rt/nfrt.c links with. Slow: about two hours and 3.5 GB. *)
Theory nfrunCompile
Ancestors
  nfrunCode backend_arm8_cv arm8_config
Libs
  preamble cv_transLib reg_allocComputeLib

(* The theory's HTML rendering would print every constant below in full: 6.7 GB. eval_cake_compileLib turns it off too. *)
val _ = Feedback.set_trace "TheoryPP.include_html_docs" 0;

val body_defs =
  List.concat (map (fn thy => List.mapPartial (fn (n, th) => if String.isSuffix "_body_def" n then SOME th else NONE)
                                (DB.definitions thy)) ["vmProg", "vmFloatProg", "fastProg", "nfrunProg"]);
val _ = computeLib.add_funs body_defs;

fun report s = print ("nfrunCompile: " ^ s ^ " --- " ^ Date.toString (Date.fromTimeLocal (Time.now())) ^ "\n");

(* ---- pan_to_word, by EVAL ---- *)

val wth = EVAL ``pan_to_word$compile_prog ARMv8 nfrun_decls``;
val _ = report "pan_to_word done";
val nfrun_wprog_def = mk_abbrev "nfrun_wprog" (rhs (concl wth));

Theorem nfrun_pan_to_word:
  pan_to_word$compile_prog ARMv8 nfrun_decls = nfrun_wprog
Proof
  rewrite_tac[wth, GSYM nfrun_wprog_def]
QED

val _ = cv_trans_deep_embedding EVAL nfrun_wprog_def;
val _ = report "deep embedding done";

(* ---- register allocation, outside the logic ---- *)

val conf_th = EVAL ``arm8_backend_config``;
val c = rhs (concl conf_th);
val graphs_raw = cv_eval_raw ``FST (backend_arm8$to_livesets_0_arm8 (^c, nfrun_wprog, LN))`` |> rconc;
val _ = report "livesets done";
val oracles = reg_allocComputeLib.get_oracle_raw reg_alloc.Irc graphs_raw;
val _ = report "allocation done";
val nfrun_oracle_def = mk_abbrev "nfrun_oracle" oracles;
val _ = cv_trans_deep_embedding EVAL nfrun_oracle_def;

(* ---- the rest of the backend, by cv_eval ---- *)

val th1 = cv_eval_raw ``backend_arm8$from_word_0_arm8 (backend$set_oracle ^c nfrun_oracle, nfrun_wprog, LN)``
          |> CONV_RULE (PATH_CONV "lr" (REWRITE_CONV [GSYM conf_th]));
val _ = report "from_word_0 done";

val to_option_some = cv_typeTheory.to_option_def |> cj 2;
val to_pair = cv_typeTheory.to_pair_def |> cj 1;
val c2n_Num = cvTheory.c2n_def |> cj 1;
val th2 = th1 |> CONV_RULE (PATH_CONV "r" (REWR_CONV to_option_some))
          handle HOL_ERR _ => failwith "compiler returned NONE";
val th3 = th2 |> CONV_RULE (PATH_CONV "rr" (REWR_CONV to_pair)
                    THENC PATH_CONV "rrr" (REWR_CONV to_pair)
                    THENC PATH_CONV "rrrr" (REWR_CONV to_pair)
                    THENC PATH_CONV "rrrrr" (REWR_CONV to_pair)
                    THENC PATH_CONV "rrrrrr" (REWR_CONV to_pair)
                    THENC PATH_CONV "rrrrrrr" (REWR_CONV to_pair)
                    THENC PATH_CONV "rrrrrrrr" (REWR_CONV to_pair)
                    THENC PATH_CONV "rrrlr" (REWR_CONV c2n_Num)
                    THENC PATH_CONV "rrrrrlr" (REWR_CONV c2n_Num)
                    THENC PATH_CONV "rrrrrrrlr" (REWR_CONV c2n_Num));

fun abbrev_inside name path th = let
  val def = mk_abbrev name (dest_path path (concl th))
  in (def, CONV_RULE (PATH_CONV path (REWR_CONV (SYM def))) th) end;
val (code_def, th) = abbrev_inside "nfrun_bytes" "rrlr" th3;
val (data_def, th) = abbrev_inside "nfrun_bitmaps" "rrrrlr" th;
val (ffis_def, th) = abbrev_inside "nfrun_ffis" "rrrrrrlr" th;
val (syms_def, th) = abbrev_inside "nfrun_syms" "rrrrrrrrlr" th;
val (cstr_def, th) = abbrev_inside "nfrun_conf_str" "rrrrrrrrr" th;

(* from_word_0_arm8 with the allocation found above gives these bytes and bitmaps. *)
Theorem nfrun_from_word_0 = th;

(* ---- the assembly file, from the same constants ---- *)

val e = backend_arm8_cvTheory.cv_arm8_export_def |> concl |> strip_forall |> snd |> lhs;
fun get_one_subst name abbrev_def = mk_var (name, cvSyntax.cv) |-> (abbrev_def |> concl |> rhs |> rand);
fun cv_explode e = SPEC e basis_cvTheory.cv_mlstring_explode_def |> concl |> lhs;
fun cv_concat e = SPEC e basis_cvTheory.cv_mlstring_concat_def |> concl |> lhs;
fun cv_append e = SPEC e basis_cvTheory.cv_misc_append_def |> concl |> lhs;
(* No exported functions, main not returning to C, and the Pancake startup code, as cake --pancake gives. *)
val export_tm = e |> cv_append |> cv_concat |> cv_explode |> subst
  [get_one_subst "cv_ffi_names" ffis_def, get_one_subst "cv_data" data_def, get_one_subst "cv_bytes" code_def,
   get_one_subst "cv_syms" syms_def,
   mk_var ("cv_exp", cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm,
   mk_var ("cv_ret", cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm,
   mk_var ("cv_pk", cvSyntax.cv) |-> cvSyntax.mk_cv_num (numSyntax.mk_numeral (Arbnum.fromInt 1))];
val _ = null (free_vars export_tm) orelse failwith "failed to build the export term";
val l = cv_computeLib.cv_compute (cv_transLib.cv_eqs_for export_tm) export_tm |> concl |> rhs;
val _ = let
  val f = TextIO.openOut "nfrun_compiled.S"
  fun loop tm = if can cvSyntax.dest_cv_pair tm then
                  let val (n, rest) = cvSyntax.dest_cv_pair tm
                  in TextIO.output1 (f, chr (numSyntax.int_of_term (cvSyntax.dest_cv_num n))); loop rest end
                else ()
  in loop l; TextIO.closeOut f end;
val _ = report "nfrun_compiled.S written";
