(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): the encoding of every PowerPC instruction the backend uses, and for
   each one a lemma that HOL4's PowerPC model (examples/machine-code/instruction-set-models/ppc) decodes it back, for any registers and
   any immediate.

   enc writes an instruction's fields where the PowerPC manual puts them. The model's decoder reads a word's bits from the lowest up,
   against patterns copied from the manual; dec_thm walks its trie on enc's output with the fields left as variables, splitting on a field bit
   only where a branch of the trie tests one. *)
Theory ppcEnc
Ancestors
  ppc_ ppc_decoder ppc_opsem bit_list decoder opmon
Libs
  wordsLib blastLib

(* ---- Encodings ---- *)

(* X-form and XO-form: opcode, three 5-bit fields, the extended opcode (with OE) and Rc. *)
Definition xf_def:
  xf (op : num) (f1 : word5) (f2 : word5) (f3 : word5) (xo : num) (rc : bool) : word32 =
    n2w (op * 2 ** 26 + xo * 2 + (if rc then 1 else 0)) || (w2w f1 << 21) || (w2w f2 << 16) || (w2w f3 << 11)
End

(* D-form: opcode, two 5-bit fields and a 16-bit immediate. *)
Definition df_def:
  df (op : num) (f1 : word5) (f2 : word5) (k : word16) : word32 =
    n2w (op * 2 ** 26) || (w2w f1 << 21) || (w2w f2 << 16) || w2w k
End

(* Only the instructions listed have an encoding here; any other is 0w, which the model does not decode. *)
Definition enc_def:
  enc i =
    case i of
    | Padd d a b => xf 31 d a b 266 F
    | Paddi d a k => df 14 d a k
    | Paddis d a k => df 15 d a k
    | Pand_ a s b => xf 31 s a b 28 T
    | Pandc a s b => xf 31 s a b 60 F
    | Pandi_ a s k => df 28 s a k
    | Pandis_ a s k => df 29 s a k
    | Peqv a s b => xf 31 s a b 284 F
    | Pextsb a s => xf 31 s a 0w 954 F
    | Pextsh a s => xf 31 s a 0w 922 F
    | Pmullw d a b => xf 31 d a b 235 F
    | Pmulli d a k => df 7 d a k
    | Pnand a s b => xf 31 s a b 476 F
    | Pnor a s b => xf 31 s a b 124 F
    | Por a s b => xf 31 s a b 444 F
    | Porc a s b => xf 31 s a b 412 F
    | Pori a s k => df 24 s a k
    | Poris a s k => df 25 s a k
    | Pslw a s b => xf 31 s a b 24 F
    | Psraw a s b => xf 31 s a b 792 F
    | Psrawi a s n => xf 31 s a n 824 F
    | Psrw a s b => xf 31 s a b 536 F
    | Psubfc d a b => xf 31 d a b 8 F
    | Psubfic d a k => df 8 d a k
    | Pxor a s b => xf 31 s a b 316 F
    | Pxori a s k => df 26 s a k
    | Pxoris a s k => df 27 s a k
    | Pcmpw a b => xf 31 0w a b 0 F
    | Pcmplw a b => xf 31 0w a b 32 F
    | Pcmpwi a k => df 11 0w a k
    | Pcmplwi a k => df 10 0w a k
    | Plbz d k a => df 34 d a k
    | Plhz d k a => df 40 d a k
    | Plwz d k a => df 32 d a k
    | Pstb s k a => df 38 s a k
    | Psth s k a => df 44 s a k
    | Pstw s k a => df 36 s a k
    | Plbzx d a b => xf 31 d a b 87 F
    | Plwzx d a b => xf 31 d a b 23 F
    | Pstbx s a b => xf 31 s a b 215 F
    | Pstwx s a b => xf 31 s a b 151 F
    | Pb li => n2w (18 * 2 ** 26) || (w2w li << 2)
    | Pbl li => n2w (18 * 2 ** 26 + 1) || (w2w li << 2)
    | Pbc bo bi bd => n2w (16 * 2 ** 26) || (w2w bo << 21) || (w2w bi << 16) || (w2w bd << 2)
    | Pblr => 0x4E800020w
    | Pbctr => 0x4E800420w
    | Pbctrl => 0x4E800421w
    | Pmflr d => xf 31 d 8w 0w 339 F
    | Pmtlr s => xf 31 s 8w 0w 467 F
    | Pmtctr s => xf 31 s 9w 0w 467 F
    | _ => 0w
End

(* ---- A word's bits, as the decoder reads them ---- *)

Theorem n2bits_genlist[local]:
  !i n. n2bits i n = GENLIST (\j. BIT j n) i
Proof
  Induct >> simp [Once n2bits_def, listTheory.GENLIST_CONS, combinTheory.o_DEF, GSYM bitTheory.BIT_DIV2] >>
  simp [bitTheory.BIT_DEF]
QED

Theorem w2bits_genlist[local]:
  !w : 'a word. w2bits w = GENLIST (\j. w ' j) (dimindex (:'a))
Proof
  Cases >> simp [w2bits_def, n2bits_genlist, listTheory.GENLIST_FUN_EQ] >> rpt strip_tac >>
  FIRST [ASM_REWRITE_TAC [wordsTheory.word_index_n2w], metis_tac [wordsTheory.word_index_n2w],
         rw [wordsTheory.word_index_n2w, wordsTheory.word_index]]
QED

fun bits_lemma n = let
  val th = INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type n] w2bits_genlist
  in CONV_RULE (STRIP_QUANT_CONV (RAND_CONV (RAND_CONV (SIMP_CONV (srw_ss ()) [])) THENC RAND_CONV EVAL)) th end

val w2bits_32 = save_thm ("w2bits_32", bits_lemma 32);
val w2bits_8 = save_thm ("w2bits_8", bits_lemma 8);
val field_bits = map bits_lemma [2, 5, 14, 16, 24];

(* That the model decodes an instruction's encoding back to it. *)
Definition dec_ok_def:
  dec_ok i <=> ppc_decode (w2bits (enc i)) = SOME i
End

(* ---- The decoder on symbolic bits ----

   ppc_decode_thm has the model's decoder as a trie: a chain of DT, DF and assign_drop steps, sharing prefixes, joined by >> and ++.
   ev walks it lazily on a bit list whose opcode bits are known and whose field bits are variables: it takes the first branch of
   each ++ to its end before the second. Where a step tests a field bit that no assumption decides, it raises Split, and the tactic
   splits the goal on that bit and starts again. A split happens only where the trie branches on a field bit, so for each instruction
   there are about as many as there are instructions whose patterns share its known bits up to there. *)

Theorem then_NONE[local]:
  !f g x. f x = NONE ==> option_then f g x = NONE
Proof
  rw [option_then_def]
QED

Theorem then_SOME[local]:
  !f g x y. f x = SOME y ==> option_then f g x = g y
Proof
  rw [option_then_def]
QED

Theorem orelse_NONE[local]:
  !f g x. f x = NONE ==> option_orelse f g x = g x
Proof
  rw [option_orelse_def]
QED

Theorem orelse_SOME[local]:
  !f g x y. f x = SOME y ==> option_orelse f g x = SOME y
Proof
  rw [option_orelse_def]
QED

Theorem bit_steps[local]:
  (!g b x. x ==> DT (g, x :: b) = SOME (g, b)) /\ (!g b x. ~x ==> DT (g, x :: b) = NONE) /\
  (!g b x. x ==> DF (g, x :: b) = NONE) /\ (!g b x. ~x ==> DF (g, x :: b) = SOME (g, b))
Proof
  rw [DT_def, DF_def]
QED

val [DT_yes, DT_no, DF_yes, DF_no] = CONJUNCTS bit_steps;

exception Split of term;

val then_c = prim_mk_const {Thy = "opmon", Name = "option_then"};
val orelse_c = prim_mk_const {Thy = "opmon", Name = "option_orelse"};
val DT_c = prim_mk_const {Thy = "decoder", Name = "DT"};
val DF_c = prim_mk_const {Thy = "decoder", Name = "DF"};
val assign_c = prim_mk_const {Thy = "decoder", Name = "assign_drop"};
val init_c = prim_mk_const {Thy = "decoder", Name = "match_init"};
val fail_c = prim_mk_const {Thy = "opmon", Name = "option_fail"};

(* TAKE, DROP and LENGTH of a list of bits, by a compset that knows nothing of words, so it leaves the field bits as they are. *)
val list_cs = computeLib.add_thms [listTheory.TAKE_def, listTheory.DROP_def, listTheory.LENGTH] reduceLib.num_compset;
val assign_conv = REWR_CONV assign_drop_def THENC computeLib.CBV_CONV list_cs;

fun ev asl t = let
  val (f, x) = dest_comb t
  val (h, args) = strip_comb f
  fun known b = if aconv b T orelse aconv b F then NONE
                else if exists (aconv b) asl then SOME true
                else if exists (aconv (mk_neg b)) asl then SOME false
                else raise Split b
  in
  if is_abs f then BETA_CONV t
  else if same_const h then_c andalso length args = 2 then let
    val (p, q) = (hd args, el 2 args)
    val th = ev asl (mk_comb (p, x))
    val r = rhs (concl th)
    in if optionSyntax.is_none r then MP (ISPECL [p, q, x] then_NONE) th
       else let val y = optionSyntax.dest_some r
                val th1 = MP (ISPECL [p, q, x, y] then_SOME) th
            in TRANS th1 (ev asl (rhs (concl th1))) end end
  else if same_const h orelse_c andalso length args = 2 then let
    val (p, q) = (hd args, el 2 args)
    val th = ev asl (mk_comb (p, x))
    val r = rhs (concl th)
    in if optionSyntax.is_none r then let val th1 = MP (ISPECL [p, q, x] orelse_NONE) th
                                      in TRANS th1 (ev asl (rhs (concl th1))) end
       else MP (ISPECL [p, q, x, optionSyntax.dest_some r] orelse_SOME) th end
  else if (same_const h DT_c orelse same_const h DF_c) andalso null args then let
    val (g, l) = pairSyntax.dest_pair x
    in if listSyntax.is_nil l then REWRITE_CONV [DT_def, DF_def] t else let
         val (b, bs) = listSyntax.dest_cons l
         in case known b of
              NONE => REWRITE_CONV [DT_def, DF_def] t
            | SOME v => let val lem = if same_const h DT_c then (if v then DT_yes else DT_no)
                                      else (if v then DF_yes else DF_no)
                        in MP (ISPECL [g, bs, b] lem) (ASSUME (if v then b else mk_neg b)) end end end
  else if same_const h assign_c then assign_conv t
  else if same_const f init_c then (RATOR_CONV (REWR_CONV match_init_def) THENC BETA_CONV) t
  else if same_const f fail_c then (RATOR_CONV (REWR_CONV option_fail_def) THENC BETA_CONV) t
  else raise mk_HOL_ERR "ppcEnc" "ev" ("no step for " ^ term_to_string f)
  end;

fun is_idx t = fcpSyntax.is_fcp_index t andalso not (is_var (fst (fcpSyntax.dest_fcp_index t)))
val IDX_CONV = DEPTH_CONV (fn t => if is_idx t then BBLAST_CONV t else NO_CONV t);

(* enc's case for one instruction, as fields placed in a word. *)
fun front tm = CONV_RULE (RAND_CONV (PURE_REWRITE_CONV [xf_def, df_def] THENC QCONV (SIMP_CONV std_ss [])))
  (SIMP_CONV (srw_ss ()) [enc_def] ``enc ^tm``);

(* bc's BI field is five bits in the word, of which the model keeps two. *)
Theorem bi_bits[local]:
  !b : word2. n2w (bits2num [b ' 0; b ' 1; F; F; F]) = b
Proof
  gen_tac >> Cases_on `b ' 0` >> Cases_on `b ' 1` >> simp [bits2num_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

fun walk (asl, w) =
  (CONV_TAC (LAND_CONV (ev asl)) >>
   simp_tac (srw_ss ()) [b2w_def, combinTheory.APPLY_UPDATE_THM] >> PURE_REWRITE_TAC (map GSYM field_bits) >>
   simp_tac (srw_ss ()) [bits2num_w2bits, bi_bits]) (asl, w)
  handle Split b => (ASM_CASES_TAC b >> walk) (asl, w);

fun dec_thm tm = let
  val goal = ``ppc_decode (w2bits (enc ^tm)) = SOME ^tm``
  val th = Lib.time (fn () => prove (goal,
      PURE_REWRITE_TAC [front tm] >> PURE_REWRITE_TAC [w2bits_32] >> CONV_TAC IDX_CONV >>
      PURE_REWRITE_TAC [ppc_decode_thm] >> walk)) ()
  in th end;

(* The instructions the integer code uses. *)
val dec_tms = [``Padd d a b``, ``Paddi d a k``, ``Paddis d a k``, ``Pand_ a s b``, ``Pandc a s b``, ``Pandi_ a s k``,
  ``Peqv a s b``, ``Pextsb a s``, ``Pextsh a s``, ``Pmullw d a b``, ``Pnor a s b``, ``Por a s b``, ``Pori a s k``,
  ``Pslw a s b``, ``Psraw a s b``, ``Psrawi a s n``, ``Psrw a s b``, ``Psubfc d a b``, ``Psubfic d a k``, ``Pxor a s b``,
  ``Pxori a s k``, ``Plwz d k a``, ``Pstw s k a``, ``Plbz d k a``, ``Pstb s k a``, ``Pb li``, ``Pbl li``, ``Pbc bo bi bd``, ``Pblr``, ``Pbctr``,
  ``Pbctrl``, ``Pmflr d``, ``Pmtlr s``, ``Pmtctr s``, ``Pcmpwi a k``, ``Pcmplw a b``, ``Pcmplwi a k``];

val dec_ok_thms = save_thm ("dec_ok_thms",
  LIST_CONJ (map (GEN_ALL o REWRITE_RULE [GSYM dec_ok_def] o dec_thm) dec_tms));

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
