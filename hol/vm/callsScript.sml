(* Calls between the VM's functions: what a DecCall does when the callee returns a word, and what each callee in vm_code is. *)
Theory calls
Ancestors
  panSem panLang vmProg helpers machine arith
Libs
  preamble

(* A call whose callee returns a word: one clock tick, then the rest runs with the result bound, and the binding is undone after. *)
Theorem deccall_word:
  OPT_MMAP (eval t) es = SOME args /\ lookup_code t.code f args = SOME (body, nl, One) /\ t.clock <> 0 /\
  evaluate (body, dec_clock t with locals := nl) = (SOME (Return (ValWord v)), t1) /\ t1.clock <= t.clock - 1 ==>
  evaluate (DecCall rt One f es prog1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (prog1, set_var rt (ValWord v) (t1 with locals := t.locals)))
Proof
  rw[evaluate_def, fix_clock_def, shape_of_def, dec_clock_def] >>
  `t1 with clock := t1.clock = t1` by simp[panSemTheory.state_component_equality] >> simp[]
QED

(* The same, for a callee that changes nothing but the clock it was given. *)
Theorem deccall_pure:
  OPT_MMAP (eval t) es = SOME args /\ lookup_code t.code f args = SOME (body, nl, One) /\ t.clock <> 0 /\
  evaluate (body, dec_clock t with locals := nl) = (SOME (Return (ValWord v)), dec_clock t with locals := FEMPTY) ==>
  evaluate (DecCall rt One f es prog1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (prog1, set_var rt (ValWord v) (t with clock := t.clock - 1)))
Proof
  rw[evaluate_def, fix_clock_def, shape_of_def, dec_clock_def] >>
  `t with <| locals := t.locals; clock := t.clock - 1 |> = t with clock := t.clock - 1` by simp[panSemTheory.state_component_equality] >>
  pop_assum SUBST1_TAC >> simp[]
QED

(* What looking each function up in vm_code gives, for word arguments. *)
local
  val ss = [lookup_code_def, vm_code_def, FLOOKUP_FUPDATE_LIST, ALOOKUP_def, shape_of_def]
  fun params name = let
      val th = SIMP_CONV (srw_ss()) [vm_code_def, FLOOKUP_FUPDATE_LIST, ALOOKUP_def] ``FLOOKUP vm_code ^(mk_mlstring name)``
      val ps = rhs (concl th) |> optionSyntax.dest_some |> pairSyntax.dest_pair |> fst |> listSyntax.dest_list |> fst
    in length ps end
    handle e => (print ("params " ^ name ^ "\n"); raise e)
  and mk_mlstring s = ``strlit ^(stringSyntax.fromMLstring s)``
in
  val _ = List.app (fn name =>
    let val n = params name
        val vs = List.tabulate (n, fn i => mk_var ("a" ^ Int.toString i, ``:word64``))
        val args = listSyntax.mk_list (map (fn v => ``ValWord ^v``) vs, ``:64 v``)
        val th = SIMP_CONV (srw_ss()) ss ``lookup_code vm_code ^(mk_mlstring name) ^args`` |> SIMP_RULE (srw_ss()) [FUPDATE_LIST_THM]
    in ignore (save_thm ("lookup_" ^ name, GEN_ALL th)) end)
    ["sext8", "sext16", "sext32", "fits", "load_le", "store_le", "mulhu", "udiv", "cadd", "csub", "cmul", "goto", "next",
     "reg", "alu", "is_alu"]
end

val lk = fn n => DB.fetch "-" ("lookup_" ^ n);
val lookup_sext8 = lk "sext8"; val lookup_sext16 = lk "sext16"; val lookup_sext32 = lk "sext32"; val lookup_fits = lk "fits";
val lookup_load_le = lk "load_le"; val lookup_store_le = lk "store_le"; val lookup_mulhu = lk "mulhu"; val lookup_udiv = lk "udiv";
val lookup_cadd = lk "cadd"; val lookup_csub = lk "csub"; val lookup_cmul = lk "cmul"; val lookup_goto = lk "goto";
val lookup_next = lk "next"; val lookup_reg = lk "reg"; val lookup_alu = lk "alu"; val lookup_is_alu = lk "is_alu";

fun call_tac lk helper = rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> rewrite_tac[lk] >>
  simp[FUPDATE_LIST_THM] >> irule EQ_TRANS >> irule_at Any helper >> simp[dec_clock_def] >> metis_tac[];

Theorem call_sext8:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e = SOME (ValWord v) ==>
  evaluate (DecCall rt One «sext8» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (ext_eval Sext8 v)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_sext8 sext8_correct
QED

Theorem call_sext16:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e = SOME (ValWord v) ==>
  evaluate (DecCall rt One «sext16» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (ext_eval Sext16 v)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_sext16 sext16_correct
QED

Theorem call_sext32:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e = SOME (ValWord v) ==>
  evaluate (DecCall rt One «sext32» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (ext_eval Sext32 v)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_sext32 sext32_correct
QED

Theorem call_fits:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord ea) /\ eval t e2 = SOME (ValWord n) /\ eval t e3 = SOME (ValWord msz) ==>
  evaluate (DecCall rt One «fits» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (if w2n ea + w2n n <= w2n msz then 1w else 0w)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_fits fits_correct
QED

Theorem call_mulhu:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  evaluate (DecCall rt One «mulhu» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (alu_eval Mulhu x y)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_mulhu mulhu_correct
QED

Theorem call_cadd:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  evaluate (DecCall rt One «cadd» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (alu_eval Cadd x y)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_cadd cadd_correct
QED

Theorem call_csub:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  evaluate (DecCall rt One «csub» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (alu_eval Csub x y)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_csub csub_correct
QED

Theorem call_load_le:
  t.code = vm_code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w k) = SOME (bs k)) ==>
  evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (load_le bs 0 (w2n n))) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> rewrite_tac[lookup_load_le] >> simp[FUPDATE_LIST_THM] >>
  irule EQ_TRANS >> irule_at Any load_le_correct >> simp[dec_clock_def] >> qexistsl_tac [`n`, `bs`, `a`] >> gvs[]
QED
