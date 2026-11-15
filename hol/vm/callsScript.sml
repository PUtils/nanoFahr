(* Calls between the VM's functions: what a DecCall does when the callee returns a word, and what each callee is in a code table
   holding vm.pnk's functions. *)
Theory calls
Ancestors
  panSem panLang vmProg helpers machine arith
Libs
  preamble vmLookupLib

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

(* What looking each function up gives, in any code table holding vm.pnk's functions. *)
val _ = List.app (fn name => ignore (save_thm ("lookup_" ^ name, lookup_from core_in_def core_code_def name)))
    ["sext8", "sext16", "sext32", "fits", "load_le", "store_le", "mulhu", "udiv", "cadd", "csub", "cmul", "goto", "next",
     "reg", "alu", "is_alu", "is_op"];

val lk = fn n => DB.fetch "-" ("lookup_" ^ n);
val lookup_sext8 = lk "sext8"; val lookup_sext16 = lk "sext16"; val lookup_sext32 = lk "sext32"; val lookup_fits = lk "fits";
val lookup_load_le = lk "load_le"; val lookup_store_le = lk "store_le"; val lookup_mulhu = lk "mulhu"; val lookup_udiv = lk "udiv";
val lookup_cadd = lk "cadd"; val lookup_csub = lk "csub"; val lookup_cmul = lk "cmul"; val lookup_goto = lk "goto";
val lookup_next = lk "next"; val lookup_reg = lk "reg"; val lookup_alu = lk "alu"; val lookup_is_alu = lk "is_alu";
val lookup_is_op = lk "is_op";

fun call_tac lk helper = rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lk >>
  simp[FUPDATE_LIST_THM] >> irule EQ_TRANS >> irule_at Any helper >> simp[dec_clock_def] >> metis_tac[];

Theorem call_sext8:
  core_in t.code /\ t.clock <> 0 /\ eval t e = SOME (ValWord v) ==>
  evaluate (DecCall rt One «sext8» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (ext_eval Sext8 v)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_sext8 sext8_correct
QED

Theorem call_sext16:
  core_in t.code /\ t.clock <> 0 /\ eval t e = SOME (ValWord v) ==>
  evaluate (DecCall rt One «sext16» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (ext_eval Sext16 v)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_sext16 sext16_correct
QED

Theorem call_sext32:
  core_in t.code /\ t.clock <> 0 /\ eval t e = SOME (ValWord v) ==>
  evaluate (DecCall rt One «sext32» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (ext_eval Sext32 v)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_sext32 sext32_correct
QED

Theorem call_fits:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord ea) /\ eval t e2 = SOME (ValWord n) /\ eval t e3 = SOME (ValWord msz) ==>
  evaluate (DecCall rt One «fits» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (if w2n ea + w2n n <= w2n msz then 1w else 0w)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_fits fits_correct
QED

Theorem call_mulhu:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  evaluate (DecCall rt One «mulhu» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (alu_eval Mulhu x y)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_mulhu mulhu_correct
QED

Theorem call_cadd:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  evaluate (DecCall rt One «cadd» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (alu_eval Cadd x y)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_cadd cadd_correct
QED

Theorem call_csub:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  evaluate (DecCall rt One «csub» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (alu_eval Csub x y)) (t with clock := t.clock - 1)))
Proof
  call_tac lookup_csub csub_correct
QED

Theorem call_load_le:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w k) = SOME (bs k)) ==>
  evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (load_le bs 0 (w2n n))) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_load_le >> simp[FUPDATE_LIST_THM] >>
  irule EQ_TRANS >> irule_at Any load_le_correct >> simp[dec_clock_def] >> qexistsl_tac [`n`, `bs`, `a`] >> gvs[]
QED
