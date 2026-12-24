(* api.pnk compiled to Arm64 in the logic: api_decls through CakeML's backend by evaluation
   (panCompileLib). The results are the theorems api_pan_to_word and api_from_word_0: what
   from_word_0_arm8 gives, as constants. It also writes api_compiled.S, the assembly of the
   same bytes, which rt/nf_vm.c links with.

   The four nf_pk_* are exported, so api_from_word_0 carries their compiled bodies and
   api_syms their positions. It does NOT yet carry the cake_enter/cake_return entry
   trampolines CakeML emits for exported functions: panCompileLib passes cv_exp=0. Those
   trampolines are what the from-C theorem's cake_enter_ok hypothesis assumes; emitting
   them in the logic, and building the shipped library from these bytes, is a separate
   step tracked in docs/design/hol4-call-from-c.md. *)
Theory apiCompile
Ancestors
  apiCode backend_arm8_cv arm8_config
Libs
  preamble cv_transLib panCompileLib

(* The theory's HTML rendering would print every constant below in full. eval_cake_compileLib turns it off too. *)
val _ = Feedback.set_trace "TheoryPP.include_html_docs" 0;

val _ = add_bodies ["vmProg", "vmFloatProg", "fastProg", "vmSysProg", "apiProg"];
val _ = panCompileLib.compile {name = "api", decls = ``api_decls``, file = "api_compiled.S"};

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("api_pan_to_word", DB.fetch "apiCompile" "api_pan_to_word"),
           ("api_from_word_0", DB.fetch "apiCompile" "api_from_word_0")];
