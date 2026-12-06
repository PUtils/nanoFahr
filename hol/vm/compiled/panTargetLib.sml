(* panCompileLib for another target: a Pancake program compiled to x64 or RISC-V in the logic, through CakeML's backend by evaluation.
   pan_to_word by EVAL, the rest by cv_eval of backend_<t>'s specialised functions, with the register allocation computed outside the
   logic (reg_allocComputeLib, unverified) and checked inside it by from_word_0. The theory using it names backend_<t>_cv and <t>_config
   among its ancestors.

   compile {target = "x64", name = "x", decls = d, file = "x.S"} saves, in the theory being built:
   x_pan_to_word   pan_to_word's result on d, as the constant x_wprog
   x_from_word_0   what from_word_0_x64 gives with the allocation x_oracle: the bytes x_bytes, the bitmaps x_bitmaps and the rest
   It also writes x.S, the assembly of the same bytes, which rt/nfrt.c links with. *)
structure panTargetLib :> panTargetLib =
struct
open preamble cv_transLib;

(* Function bodies made by the parser have definitions EVAL is not told of: those of these theories. *)
fun add_bodies thys =
  computeLib.add_funs
    (List.concat (map (fn thy => List.mapPartial (fn (n, th) => if String.isSuffix "_body_def" n then SOME th else NONE)
                                   (DB.definitions thy)) thys));

fun report name s = print (name ^ ": " ^ s ^ " --- " ^ Date.toString (Date.fromTimeLocal (Time.now())) ^ "\n");

fun isa "x64" = ``x86_64``
  | isa "riscv" = ``RISC_V``
  | isa t = raise Fail ("panTargetLib: no target " ^ t);

fun compile {target, name, decls, file} =
  let
    val report = report name
    val config = prim_mk_const {Thy = target ^ "_config", Name = target ^ "_backend_config"}
    val livesets = prim_mk_const {Thy = "backend_" ^ target, Name = "to_livesets_0_" ^ target}
    val from_word_0 = prim_mk_const {Thy = "backend_" ^ target, Name = "from_word_0_" ^ target}
    val export_def = DB.fetch ("backend_" ^ target ^ "_cv") ("cv_" ^ target ^ "_export_def")
    fun nm s = name ^ "_" ^ s
    (* pan_to_word, by EVAL *)
    val wth = EVAL ``pan_to_word$compile_prog ^(isa target) ^decls``
    val _ = report "pan_to_word done"
    val wprog_def = mk_abbrev (nm "wprog") (rhs (concl wth))
    val wprog = lhs (concl wprog_def)
    val _ = save_thm (nm "pan_to_word", CONV_RULE (RAND_CONV (REWR_CONV (SYM wprog_def))) wth)
    val _ = cv_trans_deep_embedding EVAL wprog_def
    val _ = report "deep embedding done"
    (* register allocation, outside the logic *)
    val conf_th = EVAL config
    val c = rhs (concl conf_th)
    val graphs_raw = cv_eval_raw ``FST (^livesets (^c, ^wprog, LN))`` |> rconc
    val _ = report "livesets done"
    val oracles = reg_allocComputeLib.get_oracle_raw reg_alloc.Irc graphs_raw
    val _ = report "allocation done"
    val oracle_def = mk_abbrev (nm "oracle") oracles
    val oracle = lhs (concl oracle_def)
    val _ = cv_trans_deep_embedding EVAL oracle_def
    (* the rest of the backend, by cv_eval *)
    val th1 = cv_eval_raw ``^from_word_0 (backend$set_oracle ^c ^oracle, ^wprog, LN)``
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
    val e = export_def |> concl |> strip_forall |> snd |> lhs
    fun get_one_subst name abbrev_def = mk_var (name, cvSyntax.cv) |-> (abbrev_def |> concl |> rhs |> rand)
    fun cv_explode e = SPEC e basis_cvTheory.cv_mlstring_explode_def |> concl |> lhs
    fun cv_concat e = SPEC e basis_cvTheory.cv_mlstring_concat_def |> concl |> lhs
    fun cv_append e = SPEC e basis_cvTheory.cv_misc_append_def |> concl |> lhs
    (* No exported functions, main not returning to C, and the Pancake startup code, as cake --pancake gives. *)
    val export_tm = e |> cv_append |> cv_concat |> cv_explode |> subst
      [get_one_subst "cv_ffi_names" ffis_def, get_one_subst "cv_data" data_def, get_one_subst "cv_bytes" code_def,
       get_one_subst "cv_syms" syms_def,
       mk_var ("cv_exp", cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm,
       mk_var ("cv_ret", cvSyntax.cv) |-> cvSyntax.mk_cv_num numSyntax.zero_tm,
       mk_var ("cv_pk", cvSyntax.cv) |-> cvSyntax.mk_cv_num (numSyntax.mk_numeral (Arbnum.fromInt 1))]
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
