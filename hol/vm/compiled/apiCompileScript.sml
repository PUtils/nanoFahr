(* api.pnk compiled to Arm64 in the logic: api_decls through CakeML's backend by evaluation
   (panCompileLib). The results are the theorems api_pan_to_word and api_from_word_0: what
   from_word_0_arm8 gives, as constants. It also writes api_compiled.S, the assembly of the
   same bytes, which rt/nf_vm.c links with.

   The four nf_pk_* are exported, so api_from_word_0 carries their compiled bodies and
   api_syms their positions, and api_compiled.S carries the cake_enter/cake_return entry
   and the C-entry trampolines CakeML emits for them. The exported names passed to
   panCompileLib are pan_to_target$exports api_decls, the compiler's own derivation over
   the export:=T declarations, so the emitted set tracks the declarations with no separate
   list. Those trampolines are what the from-C theorem's cake_enter_ok hypothesis assumes;
   see docs/design/hol4-call-from-c.md. *)
Theory apiCompile
Ancestors
  apiCode backend_arm8_cv arm8_config
Libs
  preamble cv_transLib panCompileLib

(* The theory's HTML rendering would print every constant below in full. eval_cake_compileLib turns it off too. *)
val _ = Feedback.set_trace "TheoryPP.include_html_docs" 0;

val _ = add_bodies ["vmProg", "vmFloatProg", "vmVecProg", "fastProg", "vmSysProg", "apiProg"];
(* The exported names come from the compiler's own exports over the export:=T declarations.
   The declaration definitions go in the compset so exports reduces over the concrete Function
   records: without api_fdecl_def each api_fdecl application stays opaque, matches none of
   exports' Function clause, and the derivation collapses to [] -- silently dropping the C-entry
   trampolines. The derived list is checked to be the four names before it is used. *)
val _ = computeLib.add_funs
  [pan_to_targetTheory.exports_def, apiCodeTheory.api_decls_def, apiCodeTheory.api_fdecl_def,
   apiCodeTheory.is_api_export_def, apiProgTheory.api_code_def, vmProgTheory.core_code_def,
   vmFloatProgTheory.float_code_def, vmVecProgTheory.vec_code_def, fastProgTheory.fast_code_def, vmSysProgTheory.sys_code_def];
val api_exports = EVAL ``pan_to_target$exports api_decls`` |> concl |> rhs;
val _ = (can listSyntax.dest_list api_exports andalso
         List.length (fst (listSyntax.dest_list api_exports)) = 4)
        orelse raise Fail ("api exports derived as " ^ term_to_string api_exports ^
                           " -- expected the four exported nf_pk_* names");
val _ = panCompileLib.compile {name = "api", decls = ``api_decls``, file = "api_compiled.S",
          exports = SOME api_exports, faithful = true};

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("api_pan_to_word", DB.fetch "apiCompile" "api_pan_to_word"),
           ("api_from_word_0", DB.fetch "apiCompile" "api_from_word_0")];
