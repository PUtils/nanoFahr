(* A trial of the HOL4 rewrite: one instruction of nanoFahr, add, as a HOL4 specification and as Pancake code, with a theorem joining the two.
   It decodes the instruction word as Machine.v does, refuses anything but a valid add, and leaves the registers as the specification says. *)
Theory addTrial
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble wordsLib blastLib

(* ---- The specification, written for HOL4: registers are 64-bit words ---- *)

Datatype: instr = AluAdd num num num
End

(* The fields of an 8-byte instruction word, little-endian: op, a, b, c, then a 32-bit immediate. An add must have a zero immediate and
   registers below 16, so every instruction has one encoding. *)
Definition decode_def:
  decode (w:word64) =
    let op = w2n ((7 >< 0) w : word8); a = w2n ((15 >< 8) w : word8);
        b = w2n ((23 >< 16) w : word8); c = w2n ((31 >< 24) w : word8) in
    if op = 16 /\ a < 16 /\ b < 16 /\ c < 16 /\ (63 >< 32) w = (0w : word32) then SOME (AluAdd a b c) else NONE
End

Definition exec_def:
  exec (AluAdd a b c) (regs : num -> word64) = (a =+ regs b + regs c) regs
End

(* ---- The implementation, in Pancake ---- *)

val add_src = ‘
fun add_step(1 r, 1 w) {
  var op = w & 255;
  var a = (w >>> 8) & 255;
  var b = (w >>> 16) & 255;
  var c = (w >>> 24) & 255;
  if (op != 16) { return 1; }
  if (a >=+ 16) { return 1; }
  if (b >=+ 16) { return 1; }
  if (c >=+ 16) { return 1; }
  if ((w >>> 32) != 0) { return 1; }
  st (r + (a << 3)), ((lds 1 (r + (b << 3))) + (lds 1 (r + (c << 3))));
  return 0;
}’;

val parsed = EVAL “parse_topdecs_to_ast ^(stringSyntax.fromMLstring (Portable.quote_to_string (fn _ => raise General.Bind) add_src) )”;

val add_decl = rhs (concl parsed) |> sumSyntax.dest_inl |> fst |> listSyntax.dest_list |> fst |> hd;
val add_body = rhs (concl (EVAL “case ^add_decl of Function fi => fi.body | _ => Skip”));

Definition add_body_def:
  add_body = ^add_body
End


(* ---- The theorem ---- *)

(* The 16 registers, one word each, from address r. *)
Definition regs_at_def:
  regs_at (r:word64) (regs:num -> word64) (m:word64 -> 64 word_lab) dm <=>
    !i. i < 16 ==> r + n2w (8 * i) IN dm /\ m (r + n2w (8 * i)) = Word (regs i)
End

Theorem fields_bits[local]:
  w && 255w = w2w ((7 >< 0) w : word8) : word64 /\
  (w >>> 8) && 255w = w2w ((15 >< 8) w : word8) : word64 /\
  (w >>> 16) && 255w = w2w ((23 >< 16) w : word8) : word64 /\
  (w >>> 24) && 255w = w2w ((31 >< 24) w : word8) : word64 /\
  (((63 >< 32) w : word32) = 0w <=> w >>> 32 = 0w)
Proof
  rpt conj_tac >> BBLAST_TAC
QED

Theorem decode_fields:
  decode w = SOME (AluAdd a b c) ==>
  w && 255w = 16w /\ (w >>> 8) && 255w = n2w a /\ (w >>> 16) && 255w = n2w b /\ (w >>> 24) && 255w = n2w c /\
  w >>> 32 = 0w /\ a < 16 /\ b < 16 /\ c < 16
Proof
  simp[decode_def, fields_bits, w2w_def] >> rw[] >> gvs[]
QED

Theorem slot_eq[local]:
  i < 16 /\ j < 16 ==> ((r:word64) + n2w (8 * i) = r + n2w (8 * j) <=> i = j)
Proof
  rw[WORD_EQ_ADD_LCANCEL] >> simp[]
QED

Theorem shift3[local]:
  (n2w a : word64) << 3 = n2w (8 * a)
Proof
  simp[WORD_MUL_LSL, word_mul_n2w]
QED

Theorem add_step_correct:
  decode w = SOME (AluAdd a b c) /\ regs_at r regs s.memory s.memaddrs /\
  FLOOKUP s.locals «r» = SOME (ValWord r) /\ FLOOKUP s.locals «w» = SOME (ValWord w) ==>
  ?s'. evaluate (add_body, s) = (SOME (Return (ValWord 0w)), s') /\
       regs_at r (exec (AluAdd a b c) regs) s'.memory s'.memaddrs
Proof
  strip_tac >> drule decode_fields >> strip_tac >>
  `r + n2w (8 * a) IN s.memaddrs /\ r + n2w (8 * b) IN s.memaddrs /\ r + n2w (8 * c) IN s.memaddrs /\
   s.memory (r + n2w (8 * b)) = Word (regs b) /\ s.memory (r + n2w (8 * c)) = Word (regs c)` by gvs[regs_at_def] >>
  simp[add_body_def, evaluate_def, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, shift3,
       mem_load_def, mem_stores_def, mem_store_def, flatten_def, wordLangTheory.word_op_def, wordLangTheory.word_sh_def,
       fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, word_lo_n2w, word_ls_n2w, WORD_LO, WORD_LS] >>
  gvs[regs_at_def, exec_def, empty_locals_def] >> rw[combinTheory.APPLY_UPDATE_THM] >> gvs[slot_eq]
QED

Theorem decode_none[local]:
  decode w = NONE <=>
  w && 255w <> 16w \/ ~((w >>> 8) && 255w <+ 16w) \/ ~((w >>> 16) && 255w <+ 16w) \/ ~((w >>> 24) && 255w <+ 16w) \/
  w >>> 32 <> 0w
Proof
  simp[decode_def, fields_bits, WORD_LO, w2n_w2w] >>
  `!x:word8. (w2w x : word64 = 16w) <=> w2n x = 16` by (rw[w2w_def] >> eq_tac >> rw[] >>
     `w2n x < 256` by metis_tac[w2n_lt, EVAL ``dimword (:8)``] >> fs[]) >>
  simp[] >> metis_tac[]
QED

Theorem flag_word[local]:
  ((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)
Proof
  rw[]
QED

val run_ss = [flag_word, evaluate_def, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def,
              wordLangTheory.word_op_def, wordLangTheory.word_sh_def, fix_clock_def, empty_locals_def,
              is_wf_shape_def, size_of_sh_with_ctxt_def];

Theorem add_step_refuses:
  decode w = NONE /\ FLOOKUP s.locals «w» = SOME (ValWord w) ==>
  ?s'. evaluate (add_body, s) = (SOME (Return (ValWord 1w)), s') /\ s'.memory = s.memory
Proof
  rw[decode_none] >>
  simp (add_body_def :: run_ss) >> rpt (IF_CASES_TAC >> simp run_ss) >> gvs[]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory, which is how every ancestor arrives. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then print (n ^ ": no oracle, no axiom\n")
             else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("add_step_correct", add_step_correct), ("add_step_refuses", add_step_refuses)];
