(* A trial of the HOL4 rewrite's main loop: a machine with two instructions, add and halt, and fuel, as a HOL4 specification and as a Pancake
   loop, with a theorem that running the loop gives what run gives. The specification follows Step.v on everything it covers: fuel is checked
   first, a bad pc traps after fuel is spent, and an add whose next pc is past the code still writes its register, then traps. *)
Theory loopTrial
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble wordsLib blastLib

(* ---- The specification ---- *)

Datatype: instr = AluAdd num num num | Halt num
End

Datatype: status = Running | Halted word64 | BadPc | Illegal | OutOfFuel
End

Datatype: mstate = <| regs : num -> word64 ; pc : num ; fuel : num ; stat : status |>
End

(* An instruction word: op, a, b, c, then a 32-bit immediate, little-endian. Fields an instruction does not use must be zero. *)
Definition decode_def:
  decode (w:word64) =
    let op = w2n ((7 >< 0) w : word8); a = w2n ((15 >< 8) w : word8);
        b = w2n ((23 >< 16) w : word8); c = w2n ((31 >< 24) w : word8); imm = ((63 >< 32) w : word32) in
    if op = 16 /\ a < 16 /\ b < 16 /\ c < 16 /\ imm = 0w then SOME (AluAdd a b c)
    else if op = 1 /\ a < 16 /\ b = 0 /\ c = 0 /\ imm = 0w then SOME (Halt a)
    else NONE
End

Definition step_def:
  step (code : word64 list) s =
    if s.stat <> Running then s
    else if s.fuel = 0 then s with stat := OutOfFuel
    else
      let s1 = s with fuel := s.fuel - 1 in
      if LENGTH code <= s1.pc then s1 with stat := BadPc
      else
        case decode (EL s1.pc code) of
        | NONE => s1 with stat := Illegal
        | SOME (Halt a) => s1 with stat := Halted (s1.regs a)
        | SOME (AluAdd a b c) =>
            let r = (a =+ s1.regs b + s1.regs c) s1.regs in
            if s1.pc + 1 < LENGTH code then s1 with <| regs := r ; pc := s1.pc + 1 |>
            else s1 with <| regs := r ; stat := BadPc |>
End

Definition steps_left_def:
  steps_left s = if s.stat = Running then s.fuel + 1 else 0
End

Theorem step_fuel:
  s.stat = Running /\ s.fuel <> 0 ==> (step code s).fuel = s.fuel - 1
Proof
  rw[step_def] >> Cases_on `decode (EL s.pc code)` >> simp[] >> Cases_on `x` >> rw[]
QED

Theorem step_steps_left:
  s.stat = Running ==> steps_left (step code s) < steps_left s
Proof
  strip_tac >> Cases_on `s.fuel = 0` >- simp[step_def, steps_left_def] >>
  simp[steps_left_def] >> IF_CASES_TAC >> simp[] >>
  `(step code s).fuel = s.fuel - 1` by (irule step_fuel >> simp[]) >> simp[]
QED

Definition run_def:
  run code s = if s.stat <> Running then s else run code (step code s)
Termination
  WF_REL_TAC `measure (steps_left o SND)` >> rw[step_steps_left]
End

(* ---- The implementation, in Pancake ---- *)

(* status: 0 running, 1 halted with its value in hv, 2 a bad pc, 3 illegal, 7 out of fuel, the codes tests/harness.h prints. *)
val loop_src = ‘
fun run(1 r, 1 code, 1 len, 1 fuel, 1 pc, 1 status, 1 hv) {
  while status == 0 {
    if (fuel == 0) {
      status = 7;
    } else {
      fuel = fuel - 1;
      if (pc >=+ len) {
        status = 2;
      } else {
        var w = lds 1 (code + (pc << 3));
        var op = w & 255;
        var a = (w >>> 8) & 255;
        var b = (w >>> 16) & 255;
        var c = (w >>> 24) & 255;
        var imm = w >>> 32;
        var isadd = 0;
        var ishalt = 0;
        if (op == 16) { if (a <+ 16) { if (b <+ 16) { if (c <+ 16) { if (imm == 0) { isadd = 1; } } } } }
        if (op == 1) { if (a <+ 16) { if (b == 0) { if (c == 0) { if (imm == 0) { ishalt = 1; } } } } }
        if (isadd == 1) {
          st (r + (a << 3)), ((lds 1 (r + (b << 3))) + (lds 1 (r + (c << 3))));
          if ((pc + 1) <+ len) { pc = pc + 1; } else { status = 2; }
        } else {
          if (ishalt == 1) {
            hv = lds 1 (r + (a << 3));
            status = 1;
          } else {
            status = 3;
          }
        }
      }
    }
  }
  return status;
}’;

val parsed = EVAL “parse_topdecs_to_ast ^(stringSyntax.fromMLstring (Portable.quote_to_string (fn _ => raise General.Bind) loop_src))”;
val run_decl = rhs (concl parsed) |> sumSyntax.dest_inl |> fst |> listSyntax.dest_list |> fst |> hd;
val run_body = rhs (concl (EVAL “case ^run_decl of Function fi => fi.body | _ => Skip”));

Definition run_body_def:
  run_body = ^run_body
End

(* The while statement, its condition and its body. *)
val while_tm = find_term (can (match_term “While (e:64 panLang$exp) (c:64 panLang$prog)”)) (inst [alpha |-> “:64”] run_body);
val (loop_cond, loop_body) = case snd (strip_comb while_tm) of [e, c] => (e, c) | _ => raise Fail "while";

Definition loop_cond_def:
  loop_cond = ^loop_cond
End

Definition loop_body_def:
  loop_body = ^loop_body
End

(* ---- What it means for Pancake's memory and locals to hold a machine state ---- *)

Definition regs_at_def:
  regs_at (r:word64) (regs:num -> word64) (m:word64 -> 64 word_lab) dm <=>
    !i. i < 16 ==> r + n2w (8 * i) IN dm /\ m (r + n2w (8 * i)) = Word (regs i)
End

Definition code_at_def:
  code_at (ca:word64) (code:word64 list) (m:word64 -> 64 word_lab) dm <=>
    !i. i < LENGTH code ==> ca + n2w (8 * i) IN dm /\ m (ca + n2w (8 * i)) = Word (EL i code)
End

(* Writing a register cannot reach the code. *)
Definition apart_def:
  apart (r:word64) (ca:word64) n <=> !i j. i < 16 /\ j < n ==> r + n2w (8 * i) <> ca + n2w (8 * j)
End

Definition status_word_def:
  status_word Running = (0w:word64) /\ status_word (Halted v) = 1w /\ status_word BadPc = 2w /\
  status_word Illegal = 3w /\ status_word OutOfFuel = 7w
End

Definition rep_def:
  rep code (r:word64) (ca:word64) ms (s:(64,'ffi) panSem$state) <=>
    regs_at r ms.regs s.memory s.memaddrs /\ code_at ca code s.memory s.memaddrs /\ apart r ca (LENGTH code) /\
    LENGTH code < 2 ** 32 /\ ms.pc <= LENGTH code /\ ms.fuel < 2 ** 64 /\
    FLOOKUP s.locals «r» = SOME (ValWord r) /\ FLOOKUP s.locals «code» = SOME (ValWord ca) /\
    FLOOKUP s.locals «len» = SOME (ValWord (n2w (LENGTH code))) /\
    FLOOKUP s.locals «fuel» = SOME (ValWord (n2w ms.fuel)) /\ FLOOKUP s.locals «pc» = SOME (ValWord (n2w ms.pc)) /\
    FLOOKUP s.locals «status» = SOME (ValWord (status_word ms.stat)) /\
    ?h. FLOOKUP s.locals «hv» = SOME (ValWord h) /\ !v. ms.stat = Halted v ==> h = v
End

(* ---- Lemmas about bits and words ---- *)

Theorem fields_bits[local]:
  w && 255w = w2w ((7 >< 0) w : word8) : word64 /\
  (w >>> 8) && 255w = w2w ((15 >< 8) w : word8) : word64 /\
  (w >>> 16) && 255w = w2w ((23 >< 16) w : word8) : word64 /\
  (w >>> 24) && 255w = w2w ((31 >< 24) w : word8) : word64 /\
  (((63 >< 32) w : word32) = 0w <=> w >>> 32 = 0w)
Proof
  rpt conj_tac >> BBLAST_TAC
QED

Theorem byte_eq[local]:
  !x:word8 k. k < 256 ==> ((w2w x : word64 = n2w k) <=> w2n x = k)
Proof
  rw[w2w_def] >> `w2n x < 256` by metis_tac[w2n_lt, EVAL ``dimword (:8)``] >> simp[]
QED

Theorem byte_lo[local]:
  !x:word8. (w2w x : word64) <+ 16w <=> w2n x < 16
Proof
  rw[WORD_LO, w2n_w2w]
QED

Theorem byte_small[local]:
  !x:word8. (w2w x : word64 = 16w <=> w2n x = 16) /\ (w2w x : word64 = 1w <=> w2n x = 1) /\ (w2w x : word64 = 0w <=> x = 0w)
Proof
  rw[] >- (irule byte_eq >> simp[]) >- (irule byte_eq >> simp[]) >> BBLAST_TAC
QED

(* decode, stated with the same tests the Pancake code makes. *)
Theorem decode_words:
  decode w =
    if w && 255w = 16w /\ (w >>> 8) && 255w <+ 16w /\ (w >>> 16) && 255w <+ 16w /\ (w >>> 24) && 255w <+ 16w /\ w >>> 32 = 0w
    then SOME (AluAdd (w2n ((w >>> 8) && 255w)) (w2n ((w >>> 16) && 255w)) (w2n ((w >>> 24) && 255w)))
    else if w && 255w = 1w /\ (w >>> 8) && 255w <+ 16w /\ (w >>> 16) && 255w = 0w /\ (w >>> 24) && 255w = 0w /\ w >>> 32 = 0w
    then SOME (Halt (w2n ((w >>> 8) && 255w)))
    else NONE
Proof
  simp[decode_def, fields_bits, byte_lo, w2n_w2w, byte_small]
QED

Theorem lsl3[local]:
  !x:word64. x << 3 = n2w (8 * w2n x)
Proof
  rw[WORD_MUL_LSL] >> Cases_on `x` >> simp[word_mul_n2w]
QED

Theorem slot_eq[local]:
  i < 16 /\ j < 16 ==> ((r:word64) + n2w (8 * i) = r + n2w (8 * j) <=> i = j)
Proof
  rw[WORD_EQ_ADD_LCANCEL] >> simp[]
QED

Theorem flag_word[local]:
  ((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)
Proof
  rw[]
QED

Theorem status_zero[local]:
  (status_word st = 0w <=> st = Running) /\ (status_word st <> 0w <=> st <> Running)
Proof
  Cases_on `st` >> simp[status_word_def]
QED

Theorem n2w_facts[local]:
  a < 2 ** 64 /\ b < 2 ** 64 ==>
  ((n2w a : word64 = 0w) <=> a = 0) /\ ((n2w a : word64) <+ n2w b <=> a < b) /\ w2n (n2w a : word64) = a
Proof
  rw[WORD_LO, dimword_64]
QED

Theorem n2w_sub1[local]:
  a <> 0 ==> (n2w a : word64) + -1w = n2w (a - 1)
Proof
  rw[] >> Cases_on `a` >> fs[ADD1, GSYM word_add_n2w]
QED

Theorem two_64[local]:
  (2 ** 64 = 18446744073709551616) /\ (2 ** 32 = 4294967296)
Proof
  EVAL_TAC
QED

Theorem n2w_add1[local]:
  (n2w a : word64) + 1w = n2w (a + 1)
Proof
  simp[word_add_n2w]
QED

Theorem lo16[local]:
  (x:word64) <+ 16w <=> w2n x < 16
Proof
  rw[WORD_LO]
QED

Theorem regs_read[local]:
  regs_at r regs m dm /\ i < 16 ==> r + n2w (8 * i) IN dm /\ m (r + n2w (8 * i)) = Word (regs i)
Proof
  rw[regs_at_def]
QED

Theorem regs_write[local]:
  regs_at r regs m dm /\ a < 16 ==> regs_at r ((a =+ v) regs) ((r + n2w (8 * a) =+ Word v) m) dm
Proof
  rw[regs_at_def, combinTheory.APPLY_UPDATE_THM] >> Cases_on `a = i` >> gvs[] >>
  `r + n2w (8 * a) <> r + n2w (8 * i)` by simp[slot_eq] >> simp[]
QED

Theorem code_write[local]:
  code_at ca code m dm /\ apart r ca (LENGTH code) /\ a < 16 ==> code_at ca code ((r + n2w (8 * a) =+ x) m) dm
Proof
  rw[code_at_def, apart_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]
QED

Theorem flookup_res_var[local]:
  FLOOKUP (res_var lc (n, v)) k = if k = n then v else FLOOKUP lc k
Proof
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

val run_ss = [evaluate_def, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
              wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, mem_load_def,
              mem_stores_def, mem_store_def, flatten_def, is_valid_value_def, lookup_kvar_def, set_kvar_def, set_var_def,
              res_var_def, flag_word, lsl3, n2w_add1, n2w_sub1, two_64];

Theorem body_correct:
  rep code r ca ms s /\ ms.stat = Running ==>
  ?s'. evaluate (loop_body, s) = (NONE, s') /\ rep code r ca (step code ms) s' /\ s'.clock = s.clock
Proof
  strip_tac >> qpat_x_assum `rep _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [rep_def]) >> fs[two_64] >>
  Cases_on `ms.fuel = 0`
  >- (simp (loop_body_def :: n2w_facts :: run_ss) >> simp[step_def, rep_def, status_word_def, FLOOKUP_UPDATE]) >>
  simp (loop_body_def :: n2w_facts :: run_ss) >>
  IF_CASES_TAC >- (simp run_ss >> simp[step_def, rep_def, status_word_def, FLOOKUP_UPDATE]) >>
  `ca + n2w (8 * ms.pc) IN s.memaddrs /\ s.memory (ca + n2w (8 * ms.pc)) = Word (EL ms.pc code)` by fs[code_at_def] >>
  simp (n2w_facts :: run_ss) >>
  simp [step_def, decode_words] >> rpt (IF_CASES_TAC >> simp (step_def :: decode_words :: n2w_facts :: run_ss)) >>
  gvs[lo16] >> imp_res_tac regs_read >>
  gvs[rep_def, flookup_res_var, FLOOKUP_UPDATE, status_word_def, regs_write, code_write, shape_of_def]
QED

Theorem rep_clock[local]:
  rep code r ca ms (s with clock := k) <=> rep code r ca ms s
Proof
  simp[rep_def]
QED

(* The whole loop: from a state the Pancake memory and locals represent, with clock for every step it can take, the loop ends in a state
   representing what run gives. *)
Theorem loop_correct:
  !code ms s. rep code r ca ms s /\ steps_left ms <= s.clock ==>
    ?s'. evaluate (While loop_cond loop_body, s) = (NONE, s') /\ rep code r ca (run code ms) s'
Proof
  ho_match_mp_tac run_ind >> rpt strip_tac >>
  `FLOOKUP s.locals «status» = SOME (ValWord (status_word ms.stat))` by fs[rep_def] >>
  once_rewrite_tac[evaluate_def] >>
  simp[loop_cond_def, eval_def, asmTheory.word_cmp_def, flag_word, status_zero] >>
  reverse (Cases_on `ms.stat = Running`) >> simp[]
  >- (once_rewrite_tac[run_def] >> simp[]) >>
  `s.clock <> 0` by fs[steps_left_def] >> simp[] >>
  `rep code r ca ms (dec_clock s)` by fs[dec_clock_def, rep_clock] >>
  drule_all body_correct >> strip_tac >> gvs[fix_clock_def] >>
  `steps_left (step code ms) < steps_left ms` by simp[step_steps_left] >>
  first_x_assum (qspec_then `s'` mp_tac) >>
  impl_tac >- gvs[dec_clock_def] >>
  strip_tac >> once_rewrite_tac[run_def] >> gvs[loop_cond_def] >> metis_tac[]
QED

val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then print (n ^ ": no oracle, no axiom\n")
             else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("body_correct", body_correct), ("loop_correct", loop_correct)];
