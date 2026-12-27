(* The runner compiled to Arm64 in the logic: nfrun_decls through CakeML's backend by evaluation (panCompileLib). The results are the
   theorems nfrun_pan_to_word and nfrun_from_word_0: what from_word_0_arm8 gives, as constants. It also writes nfrun_compiled.S, the
   assembly of the same bytes, which rt/nfrt.c links with. *)
Theory nfrunCompile
Ancestors
  nfrunCode backend_arm8_cv arm8_config
Libs
  preamble cv_transLib panCompileLib

(* The theory's HTML rendering would print every constant below in full: 6.7 GB. eval_cake_compileLib turns it off too. *)
val _ = Feedback.set_trace "TheoryPP.include_html_docs" 0;

val _ = add_bodies ["vmProg", "vmFloatProg", "fastProg", "nfrunProg"];
val _ = panCompileLib.compile {name = "nfrun", decls = ``nfrun_decls``, file = "nfrun_compiled.S", exports = NONE, faithful = false};
