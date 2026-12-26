(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): the code of NTL's 64-bit integer operations on 32-bit register
   pairs, and one lemma for each.

   An NTL register is a pair of general registers, hi and lo: pv g (h, l) = g h @@ g l. Each operation reads its sources b and c,
   works in scratch registers t0 to t4, and writes its destination a last, hi then lo, from scratch registers only. So the code is right
   whether or not a is b or c, and needs only that the scratch registers are distinct from each other and from every register it names,
   and that a's halves are two registers. Every lemma says the destination gets the value the machine's alu_eval or ext_eval gives
   (hol/machineScript.sml), and every register but the destination and the scratch is left as it was.

   The code has no branches and reads neither CR0 nor CA, which the model leaves unknown after some instructions. Division, remainder,
   mulhu and the checked operations are not here: they go to the hand-over. *)
Theory ppcOps
Ancestors
  ppcStep ppcEnc
Libs
  wordsLib blastLib

(* ---- Pairs ---- *)

Definition pv_def:
  pv (g : ppc_reg -> word32) (h : word5) (l : word5) : word64 = g (PPC_IR h) @@ g (PPC_IR l)
End

Definition fresh_def:
  fresh ah al rs ts <=> ah <> al /\ ALL_DISTINCT ts /\ EVERY (\t. ~MEM t (ah :: al :: rs)) ts
End

(* Every register but the general registers ds is as it was. *)
Definition keeps_def:
  keeps ds (g : ppc_reg -> word32) g' <=> !x. (!w. MEM w ds ==> x <> PPC_IR w) ==> g' x = g x
End

Definition mr_def:
  mr d s = Por d s s
End

Definition li_def:
  li d k = Paddi d 0w k
End

(* x as 0 or -1, whichever its top bit says. *)
Definition sign_def:
  sign t x = Psrawi t x 31w
End

(* ---- The code ---- *)

(* Carry out of bl + cl: the top bit of (bl && cl) || ((bl || cl) && ~(bl + cl)). *)
Definition add_code_def:
  add_code ah al bh bl ch cl t0 t1 t2 =
    [Padd t0 bl cl; Pand_ t1 bl cl; Por t2 bl cl; Pandc t2 t2 t0; Por t1 t1 t2; sign t1 t1; Padd t2 bh ch; Psubfc ah t1 t2;
     mr al t0]
End

(* Borrow out of bl - cl: the top bit of (~bl && cl) || (~(bl ?? cl) && (bl - cl)). *)
Definition sub_code_def:
  sub_code ah al bh bl ch cl t0 t1 t2 =
    [Psubfc t0 cl bl; Pandc t1 cl bl; Peqv t2 bl cl; Pand_ t2 t2 t0; Por t1 t1 t2; sign t1 t1; Psubfc t2 ch bh; Padd ah t2 t1;
     mr al t0]
End

Definition logic_code_def:
  logic_code op ah al bh bl ch cl t0 t1 = [op t0 bh ch; op t1 bl cl; mr ah t0; mr al t1]
End

(* The high word of b - c, in t2, and the top bit of the borrow out of the whole subtraction, as 0 or -1, in t3. *)
Definition borrow_code_def:
  borrow_code bh bl ch cl t0 t1 t2 t3 t4 =
    [Psubfc t0 cl bl; Pandc t1 cl bl; Peqv t2 bl cl; Pand_ t2 t2 t0; Por t1 t1 t2; sign t1 t1; Psubfc t2 ch bh; Padd t2 t2 t1;
     Pandc t3 ch bh; Peqv t4 bh ch; Pand_ t4 t4 t2; Por t3 t3 t4; sign t3 t3]
End

Definition ltu_code_def:
  ltu_code ah al bh bl ch cl t0 t1 t2 t3 t4 =
    borrow_code bh bl ch cl t0 t1 t2 t3 t4 ++ [Psubfic t3 t3 0w; li ah 0w; mr al t3]
End

(* b < c, signed: the top bit of d ?? ((bh ?? ch) && (d ?? bh)), d the high word of b - c. *)
Definition slt_code_def:
  slt_code ah al bh bl ch cl t0 t1 t2 t3 t4 =
    borrow_code bh bl ch cl t0 t1 t2 t3 t4 ++
    [Pxor t3 bh ch; Pxor t4 t2 bh; Pand_ t3 t3 t4; Pxor t3 t3 t2; sign t3 t3; Psubfic t3 t3 0w; li ah 0w; mr al t3]
End

Definition eq_code_def:
  eq_code ah al bh bl ch cl t0 t1 =
    [Pxor t0 bh ch; Pxor t1 bl cl; Por t0 t0 t1; Psubfic t1 t0 0w; Por t0 t0 t1; sign t0 t0; Psubfic t0 t0 0w; Pxori t0 t0 1w;
     li ah 0w; mr al t0]
End

(* Shifts by n = cl mod 64. slw, srw and sraw shift by the low 6 bits of a register, so by 32 or more they give 0, or the sign. *)
Definition shl_code_def:
  shl_code ah al bh bl ch cl t0 t1 t2 =
    [Psubfic t0 cl 32w; Pslw t1 bh cl; Psrw t2 bl t0; Por t1 t1 t2; Pxori t0 cl 32w; Pslw t2 bl t0; Por t1 t1 t2; Pslw t2 bl cl;
     mr ah t1; mr al t2]
End

Definition shr_code_def:
  shr_code ah al bh bl ch cl t0 t1 t2 =
    [Psubfic t0 cl 32w; Psrw t1 bl cl; Pslw t2 bh t0; Por t1 t1 t2; Pxori t0 cl 32w; Psrw t2 bh t0; Por t1 t1 t2; Psrw t2 bh cl;
     mr ah t2; mr al t1]
End

(* sraw by n - 32 gives the sign when n < 32, so its part is masked off then: t3 is -1 when n >= 32, else 0. *)
Definition sra_code_def:
  sra_code ah al bh bl ch cl t0 t1 t2 t3 =
    [Psubfic t0 cl 32w; Psrw t1 bl cl; Pslw t2 bh t0; Por t1 t1 t2; Pandi_ t3 cl 32w; Psubfic t3 t3 0w; sign t3 t3;
     Pxori t0 cl 32w; Psraw t2 bh t0; Pand_ t2 t2 t3; Por t1 t1 t2; Psraw t2 bh cl; mr ah t2; mr al t1]
End

Definition sext_code_def:
  sext_code ext ah al bl t0 t1 = [ext t0 bl; sign t1 t0; mr ah t1; mr al t0]
End

Definition zext32_code_def:
  zext32_code ah al bl t0 = [mr t0 bl; li ah 0w; mr al t0]
End

Definition mov_code_def:
  mov_code ah al bh bl t0 t1 = [mr t0 bh; mr t1 bl; mr ah t0; mr al t1]
End

(* Sel: t0 is -1 when b is not 0, else 0, as eq_code works it out; then (c && t0) || (d && ~t0), d in ah, al, word by word. *)
Definition sel_code_def:
  sel_code ah al bh bl ch cl t0 t1 t2 =
    [Por t0 bh bl; Psubfic t1 t0 0w; Por t0 t0 t1; sign t0 t0; Pand_ t1 ch t0; Pandc t2 ah t0; Por ah t1 t2; Pand_ t1 cl t0;
     Pandc t2 al t0; Por al t1 t2]
End

(* li: the immediate sign-extended to 64 bits. lis then ori for the low word, 0 or -1 for the high one. *)
Definition li_code_def:
  li_code ah al (k : word32) =
    [Paddis al 0w ((31 >< 16) k); Pori al al ((15 >< 0) k); li ah (if word_msb k then 0xFFFFw else 0w)]
End

(* ---- Shift amounts ---- *)

Theorem w2n_word6:
  w2n (w2w (y : word32) : word6) = w2n (y && 63w)
Proof
  `w2w (w2w y : word6) : word32 = y && 63w` by BBLAST_TAC >>
  `w2n (w2w y : word6) = w2n (w2w (w2w y : word6) : word32)` by simp [wordsTheory.w2n_w2w] >>
  simp []
QED

Theorem mod64:
  w2n (y : word64) MOD 64 = w2n (y && 63w)
Proof
  `y && 63w = w2w (w2w y : word6)` by BBLAST_TAC >> pop_assum SUBST1_TAC >> simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
  irule arithmeticTheory.LESS_TRANS >> qexists_tac `64` >> simp []
QED

Theorem mod64_32:
  w2n (y : word32) MOD 64 = w2n (y && 63w)
Proof
  `y && 63w = w2w (w2w y : word6)` by BBLAST_TAC >> pop_assum SUBST1_TAC >> simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
  irule arithmeticTheory.LESS_TRANS >> qexists_tac `64` >> simp []
QED

val bv_rws = [w2n_word6, mod64, mod64_32];
val bv_defs = [GSYM wordsTheory.word_lsl_bv_def, GSYM wordsTheory.word_lsr_bv_def, GSYM wordsTheory.word_asr_bv_def];

(* sign shifts by the constant 31. *)
Theorem sign31:
  !x : word32. x >> w2n (w2w (w2w (31w : word5) : word32) : word6) = x >> 31
Proof
  simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w]
QED

(* ---- The carry of add ----

   The bit-blaster takes the 64-bit sum of two pairs slowly when the carry is written out, so add goes through the carry as a
   comparison. *)

Theorem asr31:
  !x : word32. x >> 31 = if word_msb x then -1w else 0w
Proof
  gen_tac >> IF_CASES_TAC >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem carry_w:
  !(a : word32) (b : word32). (a && b || (a || b) && ~(a + b)) >> 31 = if a + b <+ a then -1w else 0w
Proof
  rewrite_tac [asr31] >> rpt gen_tac >> `word_msb (a && b || (a || b) && ~(a + b)) <=> a + b <+ a` by BBLAST_TAC >>
  asm_rewrite_tac []
QED

Theorem pair_add:
  !(bh : word32) (bl : word32) (ch : word32) (cl : word32).
    (bh @@ bl) + (ch @@ cl) : word64 = (bh + ch + (if bl + cl <+ bl then 1w else 0w)) @@ (bl + cl)
Proof
  rpt gen_tac >> IF_CASES_TAC >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem add_w:
  !(bh : word32) (bl : word32) (ch : word32) (cl : word32).
    (bh + ch - (bl && cl || (bl || cl) && ~(bl + cl)) >> 31) @@ (bl + cl || bl + cl) = (bh @@ bl) + (ch @@ cl) : word64
Proof
  rewrite_tac [carry_w, pair_add, wordsTheory.WORD_OR_IDEM] >> rpt gen_tac >> IF_CASES_TAC >> simp []
QED

(* ---- The lemmas ----

   run_conv runs the code one instruction at a time, the value each writes worked out from the registers before it. Unfolding
   run_alu whole would copy the state into every read and double the term with each instruction. The simpset is plain: srw_ss
   turns a - b into a + -1w * b, which the bit-blaster takes as a multiplication. *)

val run_rws = [fresh_def, keeps_def, pv_def, run_alu_def, alu_upd_def, alu_def, mr_def, li_def, sign_def, rz_def,
  add_code_def, sub_code_def, logic_code_def, borrow_code_def, ltu_code_def, slt_code_def, eq_code_def, shl_code_def, shr_code_def,
  sra_code_def, sext_code_def, zext32_code_def, mov_code_def, li_code_def, sel_code_def, combinTheory.APPLY_UPDATE_THM,
  listTheory.APPEND];

val ev_ss = std_ss ++ boolSimps.LET_ss;
val ev_rws = run_rws @ [TypeBase.case_def_of ``:instruction``, TypeBase.one_one_of ``:ppc_reg``, TypeBase.distinct_of ``:ppc_reg``,
  pairTheory.pair_case_thm, optionTheory.option_case_def];
val code_defs = [add_code_def, sub_code_def, logic_code_def, borrow_code_def, ltu_code_def, slt_code_def, eq_code_def, shl_code_def,
  shr_code_def, sra_code_def, sext_code_def, zext32_code_def, mov_code_def, li_code_def, sel_code_def, mr_def, li_def, sign_def,
  listTheory.APPEND];

val (run_nil, run_cons) = CONJ_PAIR run_alu_def;

fun run_conv thms =
  let val upd = SIMP_CONV ev_ss (ev_rws @ thms)
      fun go tm = (REWR_CONV run_nil ORELSEC (REWR_CONV run_cons THENC RAND_CONV upd THENC go)) tm
  in go end;

fun is_run t = can (match_term ``run_alu (l : instruction list) g``) t andalso listSyntax.is_list (rand (rator t));

fun RUN_TAC (asl, w) =
  CONV_TAC (ONCE_DEPTH_CONV (fn t => if is_run t then run_conv (map ASSUME asl) t else NO_CONV t)) (asl, w);

val ops_tac =
  rpt gen_tac >> strip_tac >> fs [fresh_def] >> PURE_REWRITE_TAC code_defs >> RUN_TAC >> PURE_REWRITE_TAC [LET_THM] >>
  BETA_TAC >> conj_tac
  >- (asm_simp_tac ev_ss ev_rws >> rewrite_tac [sign31] >> rewrite_tac bv_rws >> PURE_REWRITE_TAC bv_defs >>
      FIRST [rewrite_tac [add_w] >> NO_TAC, TRY (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC])
  >> simp [keeps_def] >> rpt strip_tac >> fs [] >> asm_simp_tac ev_ss ev_rws;

Theorem add_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2] ==>
  let g' = run_alu (add_code ah al bh bl ch cl t0 t1 t2) g in
  pv g' ah al = pv g bh bl + pv g ch cl /\ keeps [ah; al; t0; t1; t2] g g'
Proof
  ops_tac
QED

Theorem sub_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2] ==>
  let g' = run_alu (sub_code ah al bh bl ch cl t0 t1 t2) g in
  pv g' ah al = pv g bh bl - pv g ch cl /\ keeps [ah; al; t0; t1; t2] g g'
Proof
  ops_tac
QED

Theorem and_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1] ==>
  let g' = run_alu (logic_code Pand_ ah al bh bl ch cl t0 t1) g in
  pv g' ah al = pv g bh bl && pv g ch cl /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem or_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1] ==>
  let g' = run_alu (logic_code Por ah al bh bl ch cl t0 t1) g in
  pv g' ah al = pv g bh bl || pv g ch cl /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem xor_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1] ==>
  let g' = run_alu (logic_code Pxor ah al bh bl ch cl t0 t1) g in
  pv g' ah al = pv g bh bl ?? pv g ch cl /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem ltu_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2; t3; t4] ==>
  let g' = run_alu (ltu_code ah al bh bl ch cl t0 t1 t2 t3 t4) g in
  pv g' ah al = (if pv g bh bl <+ pv g ch cl then 1w else 0w) /\ keeps [ah; al; t0; t1; t2; t3; t4] g g'
Proof
  ops_tac
QED

Theorem slt_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2; t3; t4] ==>
  let g' = run_alu (slt_code ah al bh bl ch cl t0 t1 t2 t3 t4) g in
  pv g' ah al = (if pv g bh bl < pv g ch cl then 1w else 0w) /\ keeps [ah; al; t0; t1; t2; t3; t4] g g'
Proof
  ops_tac
QED

Theorem eq_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1] ==>
  let g' = run_alu (eq_code ah al bh bl ch cl t0 t1) g in
  pv g' ah al = (if pv g bh bl = pv g ch cl then 1w else 0w) /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem shl_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2] ==>
  let g' = run_alu (shl_code ah al bh bl ch cl t0 t1 t2) g in
  pv g' ah al = pv g bh bl << (w2n (pv g ch cl) MOD 64) /\ keeps [ah; al; t0; t1; t2] g g'
Proof
  ops_tac
QED

Theorem shr_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2] ==>
  let g' = run_alu (shr_code ah al bh bl ch cl t0 t1 t2) g in
  pv g' ah al = pv g bh bl >>> (w2n (pv g ch cl) MOD 64) /\ keeps [ah; al; t0; t1; t2] g g'
Proof
  ops_tac
QED

Theorem sra_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2; t3] ==>
  let g' = run_alu (sra_code ah al bh bl ch cl t0 t1 t2 t3) g in
  pv g' ah al = pv g bh bl >> (w2n (pv g ch cl) MOD 64) /\ keeps [ah; al; t0; t1; t2; t3] g g'
Proof
  ops_tac
QED

Theorem sext8_ok:
  fresh ah al [bh; bl] [t0; t1] ==>
  let g' = run_alu (sext_code Pextsb ah al bl t0 t1) g in
  pv g' ah al = sw2sw (w2w (pv g bh bl) : word8) /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem sext16_ok:
  fresh ah al [bh; bl] [t0; t1] ==>
  let g' = run_alu (sext_code Pextsh ah al bl t0 t1) g in
  pv g' ah al = sw2sw (w2w (pv g bh bl) : word16) /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem sext32_ok:
  fresh ah al [bh; bl] [t0; t1] ==>
  let g' = run_alu (sext_code (\d s. mr d s) ah al bl t0 t1) g in
  pv g' ah al = sw2sw (w2w (pv g bh bl) : word32) /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem zext32_ok:
  fresh ah al [bh; bl] [t0] ==>
  let g' = run_alu (zext32_code ah al bl t0) g in
  pv g' ah al = w2w (w2w (pv g bh bl) : word32) /\ keeps [ah; al; t0] g g'
Proof
  ops_tac
QED

Theorem mov_ok:
  fresh ah al [bh; bl] [t0; t1] ==>
  let g' = run_alu (mov_code ah al bh bl t0 t1) g in
  pv g' ah al = pv g bh bl /\ keeps [ah; al; t0; t1] g g'
Proof
  ops_tac
QED

Theorem li_ok:
  ah <> al ==>
  let g' = run_alu (li_code ah al k) g in
  pv g' ah al = sw2sw k /\ keeps [ah; al] g g'
Proof
  ops_tac
QED

Theorem sel_ok:
  fresh ah al [bh; bl; ch; cl] [t0; t1; t2] /\ ah <> cl /\ cl <> ah ==>
  let g' = run_alu (sel_code ah al bh bl ch cl t0 t1 t2) g in
  pv g' ah al = (if pv g bh bl <> 0w then pv g ch cl else pv g ah al) /\ keeps [ah; al; t0; t1; t2] g g'
Proof
  ops_tac
QED

(* Every instruction these use is one the model decodes and the step lemmas cover. *)
Theorem codes_ok:
  EVERY alu_ok (add_code ah al bh bl ch cl t0 t1 t2) /\ EVERY alu_ok (sub_code ah al bh bl ch cl t0 t1 t2) /\
  EVERY alu_ok (logic_code Pand_ ah al bh bl ch cl t0 t1) /\ EVERY alu_ok (logic_code Por ah al bh bl ch cl t0 t1) /\
  EVERY alu_ok (logic_code Pxor ah al bh bl ch cl t0 t1) /\ EVERY alu_ok (ltu_code ah al bh bl ch cl t0 t1 t2 t3 t4) /\
  EVERY alu_ok (slt_code ah al bh bl ch cl t0 t1 t2 t3 t4) /\ EVERY alu_ok (eq_code ah al bh bl ch cl t0 t1) /\
  EVERY alu_ok (shl_code ah al bh bl ch cl t0 t1 t2) /\ EVERY alu_ok (shr_code ah al bh bl ch cl t0 t1 t2) /\
  EVERY alu_ok (sra_code ah al bh bl ch cl t0 t1 t2 t3) /\ EVERY alu_ok (sext_code Pextsb ah al bl t0 t1) /\
  EVERY alu_ok (sext_code Pextsh ah al bl t0 t1) /\ EVERY alu_ok (sext_code (\d s. mr d s) ah al bl t0 t1) /\
  EVERY alu_ok (zext32_code ah al bl t0) /\ EVERY alu_ok (mov_code ah al bh bl t0 t1) /\ EVERY alu_ok (li_code ah al k) /\
  EVERY alu_ok (sel_code ah al bh bl ch cl t0 t1 t2)
Proof
  simp (alu_ok_def :: ppcEncTheory.dec_ok_thms :: run_rws)
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
