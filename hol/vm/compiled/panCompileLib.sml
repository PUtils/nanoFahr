(* A Pancake program compiled to Arm64 in the logic, through CakeML's backend by evaluation, as eval_cake_compileLib does for CakeML's own
   programs. pan_to_word by EVAL, the rest by cv_eval of backend_arm8's specialised functions, with the register allocation computed
   outside the logic (reg_allocComputeLib, unverified) and checked inside it by from_word_0.

   compile {name = "x", decls = d, file = "x.S", exports = e} saves, in the theory being built:
   x_pan_to_word   pan_to_word's result on d, as the constant x_wprog
   x_from_word_0   what from_word_0_arm8 gives with the allocation x_oracle: the bytes x_bytes, the bitmaps x_bitmaps and the rest
   It also writes x.S, the assembly of the same bytes, which rt/nfrt.c links with. With exports = SOME names (an
   mlstring list term, the exported function names) it emits the C-entry trampolines and the return-to-C entry for
   those names, as cake --pancake does for an exported library; with exports = NONE it emits neither, for a program
   that is only entered at main. NONE and SOME [] give the same bytes.

   faithful = true makes the compile match cake --pancake exactly: the backend config is arm8_backend_config under
   pancake_backend_conf (data_conf's gc_kind := None, no GC), and from_word_0 is given the real name map
   (pan_to_target$compile_prog_eq's construction: the sorted word-program section numbers zipped with
   generated_main :: the source function names, unioned with the word_to_stack/stack_alloc/stack_remove stub names),
   so the compiled symbol table carries the true names and the exported trampolines resolve. faithful = false keeps
   arm8_backend_config and an empty name map (every symbol NOTFOUND): the historical path, byte-identical to before. *)
structure panCompileLib :> panCompileLib =
struct
open preamble cv_transLib;

(* Function bodies made by the parser have definitions EVAL is not told of: those of these theories. *)
fun add_bodies thys =
  computeLib.add_funs
    (List.concat (map (fn thy => List.mapPartial (fn (n, th) => if String.isSuffix "_body_def" n then SOME th else NONE)
                                   (DB.definitions thy)) thys));

fun report name s = print (name ^ ": " ^ s ^ " --- " ^ Date.toString (Date.fromTimeLocal (Time.now())) ^ "\n");

fun compile {name, decls, file, exports, faithful} =
  let
    val report = report name
    fun nm s = name ^ "_" ^ s
    (* pan_to_word, by EVAL *)
    val wth = EVAL ``pan_to_word$compile_prog ARMv8 ^decls``
    val _ = report "pan_to_word done"
    val wprog_def = mk_abbrev (nm "wprog") (rhs (concl wth))
    val wprog = lhs (concl wprog_def)
    val _ = save_thm (nm "pan_to_word", CONV_RULE (RAND_CONV (REWR_CONV (SYM wprog_def))) wth)
    val _ = cv_trans_deep_embedding EVAL wprog_def
    val _ = report "deep embedding done"
    (* register allocation, outside the logic *)
    (* cake --pancake compiles under pancake_backend_conf: arm8_backend_config with data_conf's
       gc_kind set to None (no GC). The faithful path matches it; otherwise the config is unchanged. *)
    val conf_th = EVAL (if faithful
      then ``arm8_backend_config with data_conf updated_by (\d. d with gc_kind := data_to_word$None)``
      else ``arm8_backend_config``)
    val c = rhs (concl conf_th)
    val graphs_raw = cv_eval_raw ``FST (backend_arm8$to_livesets_0_arm8 (^c, ^wprog, LN))`` |> rconc
    val _ = report "livesets done"
    val oracles = reg_allocComputeLib.get_oracle_raw reg_alloc.Irc graphs_raw
    val _ = report "allocation done"
    val oracle_def = mk_abbrev (nm "oracle") oracles
    val oracle = lhs (concl oracle_def)
    val _ = cv_trans_deep_embedding EVAL oracle_def
    (* The name map from word-program section numbers to source names. faithful: built exactly as
       pan_to_target$compile_prog_eq does (so symbols and exported trampolines carry the true names);
       otherwise empty, leaving every symbol NOTFOUND. Here decls already has main first, so the
       compile_prog main-reordering (prog1) is the identity and decls stands in for it. *)
    val names_tm =
      if not faithful then ``LN : mlstring num_map``
      else let
        val _ = computeLib.add_funs
          [DB.fetch "panLang" "functions_def", DB.fetch "mllist" "sort_def",
           DB.fetch "word_to_stack" "stub_names_def",
           DB.fetch "stack_alloc" "stub_names_def",
           DB.fetch "stack_remove" "stub_names_def"]
        val prog2_raw = rhs (concl wth)
      in EVAL ``sptree$union
                  (sptree$fromAList (word_to_stack$stub_names () ++
                     stack_alloc$stub_names () ++ stack_remove$stub_names ()))
                  (sptree$fromAList (ZIP (mllist$sort $< (MAP FST ^prog2_raw),
                     (strlit "generated_main") :: MAP FST (panLang$functions ^decls))))``
         |> rconc
      end
    (* the rest of the backend, by cv_eval *)
    val th1 = cv_eval_raw ``backend_arm8$from_word_0_arm8 (backend$set_oracle ^c ^oracle, ^wprog, ^names_tm)``
              |> CONV_RULE (PATH_CONV "lr" (REWRITE_CONV [GSYM conf_th]))
    val _ = report "from_word_0 done"
    val to_option_some = cv_typeTheory.to_option_def |> cj 2
    val to_pair = cv_typeTheory.to_pair_def |> cj 1
    val c2n_Num = cvTheory.c2n_def |> cj 1
    val th2 = th1 |> CONV_RULE (PATH_CONV "r" (REWR_CONV to_option_some))
              handle HOL_ERR _ => failwith "compiler returned NONE"
    val th3 = th2 |> CONV_RULE (PATH_CONV "rr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrrrrrr" (REWR_CONV to_pair)
                        THENC PATH_CONV "rrrlr" (REWR_CONV c2n_Num)
                        THENC PATH_CONV "rrrrrlr" (REWR_CONV c2n_Num)
                        THENC PATH_CONV "rrrrrrrlr" (REWR_CONV c2n_Num))
    fun abbrev_inside s path th =
      let val def = mk_abbrev (nm s) (dest_path path (concl th)) in (def, CONV_RULE (PATH_CONV path (REWR_CONV (SYM def))) th) end
    val (code_def, th) = abbrev_inside "bytes" "rrlr" th3
    val (data_def, th) = abbrev_inside "bitmaps" "rrrrlr" th
    val (ffis_def, th) = abbrev_inside "ffis" "rrrrrrlr" th
    val (syms_def, th) = abbrev_inside "syms" "rrrrrrrrlr" th
    val (cstr_def, th) = abbrev_inside "conf_str" "rrrrrrrrr" th
    val _ = save_thm (nm "from_word_0", th)
    (* the assembly file, from the same constants *)
    val e = backend_arm8_cvTheory.cv_arm8_export_def |> concl |> strip_forall |> snd |> lhs
    fun get_one_subst name abbrev_def = mk_var (name, cvSyntax.cv) |-> (abbrev_def |> concl |> rhs |> rand)
    fun cv_explode e = SPEC e basis_cvTheory.cv_mlstring_explode_def |> concl |> lhs
    fun cv_concat e = SPEC e basis_cvTheory.cv_mlstring_concat_def |> concl |> lhs
    fun cv_append e = SPEC e basis_cvTheory.cv_misc_append_def |> concl |> lhs
    (* The exported names and whether main returns to C: with no exports, the empty list and no C return, as
       cake --pancake gives for a program entered only at main; with exports, the given names (cv-encoded by the
       same cv translator the compiler uses) and a C return, as it gives for an exported library. *)
    val cv_one = cvSyntax.mk_cv_num (numSyntax.mk_numeral (Arbnum.fromInt 1))
    val cv_zero = cvSyntax.mk_cv_num numSyntax.zero_tm
    val (cv_exp_val, cv_ret_val) =
      case exports of
        NONE => (cv_zero, cv_zero)
      | SOME exp_tm => (mk_comb (cv_typeLib.from_term_for (type_of exp_tm), exp_tm) |> EVAL |> rconc,
                        if listSyntax.is_nil exp_tm then cv_zero else cv_one)
    val export_tm = e |> cv_append |> cv_concat |> cv_explode |> subst
      [get_one_subst "cv_ffi_names" ffis_def, get_one_subst "cv_data" data_def, get_one_subst "cv_bytes" code_def,
       get_one_subst "cv_syms" syms_def,
       mk_var ("cv_exp", cvSyntax.cv) |-> cv_exp_val,
       mk_var ("cv_ret", cvSyntax.cv) |-> cv_ret_val,
       mk_var ("cv_pk", cvSyntax.cv) |-> cv_one]
    val _ = null (free_vars export_tm) orelse failwith "failed to build the export term"
    val l = cv_computeLib.cv_compute (cv_transLib.cv_eqs_for export_tm) export_tm |> concl |> rhs
    val f = TextIO.openOut file
    fun loop tm = if can cvSyntax.dest_cv_pair tm then
                    let val (n, rest) = cvSyntax.dest_cv_pair tm
                    in TextIO.output1 (f, chr (numSyntax.int_of_term (cvSyntax.dest_cv_num n))); loop rest end
                  else ()
    val _ = loop l
    val _ = TextIO.closeOut f
  in report (file ^ " written") end;
end
