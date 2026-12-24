(* api.pnk compiled to Arm64 in the logic: api_decls through CakeML's backend by evaluation
   (panCompileLib). The results are the theorems api_pan_to_word and api_from_word_0: what
   from_word_0_arm8 gives, as constants. It also writes api_compiled.S, the assembly of the
   same bytes, which rt/nf_vm.c links with.

   Because the four nf_pk_* are exported, the assembly carries the cake_enter/cake_return
   entry trampolines CakeML emits for exported functions; that trampoline is what the from-C
   theorem (docs/design/hol4-call-from-c.md) is about. *)
Theory apiCompile
Ancestors
  apiCode backend_arm8_cv arm8_config
Libs
  preamble cv_transLib panCompileLib

(* The theory's HTML rendering would print every constant below in full. eval_cake_compileLib turns it off too. *)
val _ = Feedback.set_trace "TheoryPP.include_html_docs" 0;

val _ = add_bodies ["vmProg", "vmFloatProg", "fastProg", "vmSysProg", "apiProg"];
val _ = panCompileLib.compile {name = "api", decls = ``api_decls``, file = "api_compiled.S"};
