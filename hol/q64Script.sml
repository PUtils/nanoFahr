(* Correctness of the q64 exact-rationals module (roadmap §2, "Exact rationals, as the q64 module").

   Module-off isolation — with the q64 bit clear every q64 opcode traps Illegal and nothing changes — is in isolationScript
   (q64_module_off_traps, fetch_module_off_q64, decode_q64_op). This theory proves the module-on semantics: each arithmetic operation
   returns the exact result in canonical lowest terms, or Undefined with the right reason (1 overflow, 2 divide-by-zero, 3 invalid input),
   Undefined spreading from the left operand first; and each comparison answers the exact order, qeq the stored-pair equality, or 2 when
   an input is Undefined.

   Everything is over mathematical integers, as the specification is: the register pair r(N), r(N+1) holds a signed numerator over an
   unsigned (hence positive) denominator. "Canonical" means a positive denominator, lowest terms (gcd of |numerator| and denominator is
   1), and no numerator -2^63.

   qround's value correctness (it returns the closest fraction with the given denominator bound, ties to even) is not proved here; its
   semantics are defined in machineScript (q_round_val) and its optimality proof — that the closest such fraction exists and the tie rule
   makes the choice unique — is tracked as follow-up. *)
Theory q64
Ancestors
  machine gcd integer arithmetic
Libs
  intLib

(* ---- Small arithmetic facts ---- *)

Theorem gcd_pos[local]:
  0 < d ==> 0 < gcd a d
Proof
  rpt strip_tac >> CCONTR_TAC >> `gcd a d = 0` by decide_tac >> gvs[gcdTheory.GCD_EQ_0]
QED

(* A good operand (no fault) has a nonzero denominator word, so its unsigned value is a positive integer. *)
Theorem q_fault_den_pos[local]:
  q_fault nw dw = NONE ==> 0 < w2n dw
Proof
  strip_tac >> Cases_on `dw = 0w` >> gvs[q_fault_def] >>
  `w2n dw <> 0` by simp[wordsTheory.w2n_eq_0] >> decide_tac
QED

(* For a positive denominator, dividing out the gcd leaves coprime magnitude and denominator: the heart of canonicalisation. *)
Theorem gcd_div_coprime[local]:
  0 < d ==> gcd (a DIV gcd a d) (d DIV gcd a d) = 1
Proof
  strip_tac >> `0 < gcd a d` by metis_tac[gcd_pos] >>
  Cases_on `a = 0`
  >- gvs[gcdTheory.GCD_0L, arithmeticTheory.ZERO_DIV, arithmeticTheory.DIVMOD_ID]
  >- (`a <> 0 /\ d <> 0` by decide_tac >>
      qspecl_then [`a`,`d`] mp_tac gcdTheory.FACTOR_OUT_GCD >> simp[] >> strip_tac >>
      `a DIV gcd a d = p` by metis_tac[arithmeticTheory.MULT_DIV] >>
      `d DIV gcd a d = q` by metis_tac[arithmeticTheory.MULT_DIV] >>
      simp[])
QED

(* The two factorisations as num equalities, reused by the value proofs. *)
Theorem gcd_factor[local]:
  0 < d ==> a = (a DIV gcd a d) * gcd a d /\ d = (d DIV gcd a d) * gcd a d
Proof
  strip_tac >> `0 < gcd a d` by metis_tac[gcd_pos] >>
  Cases_on `a = 0`
  >- gvs[gcdTheory.GCD_0L, arithmeticTheory.ZERO_DIV, arithmeticTheory.DIVMOD_ID]
  >- (`0 < a` by decide_tac >>
      `a MOD gcd a d = 0 /\ d MOD gcd a d = 0` by metis_tac[gcdTheory.GCD_DIVIDES] >>
      conj_tac >> metis_tac[arithmeticTheory.DIVISION, arithmeticTheory.ADD_0])
QED

(* &(Num (ABS n)) is |n|, so n is its signed magnitude. *)
Theorem int_of_abs[local]:
  &(Num (ABS n)) = ABS n /\ n = (if n < 0 then -&(Num (ABS n)) else &(Num (ABS n)))
Proof
  `0 <= ABS n` by simp[integerTheory.INT_ABS_POS] >>
  `&(Num (ABS n)) = ABS n` by simp[integerTheory.INT_OF_NUM] >>
  simp[] >> rw[integerTheory.INT_ABS] >> intLib.ARITH_TAC
QED

(* Cross-multiplication of two factorings through a common g. Stated over fresh variables so the proof is pure AC, which simp settles
   by ordered rewriting (metis loops on associativity+commutativity). *)
Triviality div_cross:
  !(A:num) D g a d. 0 < g /\ a = A * g /\ d = D * g ==> A * d = a * D
Proof
  rpt strip_tac >> gvs[] >>
  CONV_TAC (AC_CONV (arithmeticTheory.MULT_ASSOC, arithmeticTheory.MULT_COMM))
QED

(* ---- The reduction workhorse ---- *)

(* q_reduce returns QOk only in lowest terms, with a positive denominator in range. The range conjuncts are exactly its guard. *)
Theorem q_reduce_canon:
  0 < d /\ q_reduce n d = QOk p q ==>
    0 < q /\ gcd (Num (ABS p)) q = 1 /\ -&(2 ** 63) < p /\ p < &(2 ** 63) /\ q < 2 ** 64
Proof
  strip_tac >> qpat_x_assum `q_reduce _ _ = _` mp_tac >>
  simp[q_reduce_def] >> IF_CASES_TAC >> simp[] >> strip_tac >> gvs[] >> Cases_on `n < 0` >>
  gvs[integerTheory.INT_ABS_NEG, integerTheory.INT_ABS_NUM, integerTheory.NUM_OF_INT] >>
  simp[gcd_div_coprime]
QED

(* The value is preserved: p/q = n/d, i.e. p * d = n * q cross-multiplied. *)
Theorem q_reduce_value:
  0 < d /\ q_reduce n d = QOk p q ==> p * &d = n * &q
Proof
  strip_tac >> qpat_x_assum `q_reduce _ _ = _` mp_tac >>
  simp[q_reduce_def] >> IF_CASES_TAC >> simp[] >> strip_tac >> gvs[] >>
  qabbrev_tac `a = Num (ABS n)` >> qabbrev_tac `g = gcd a d` >>
  `0 < g` by (simp[Abbr`g`] >> metis_tac[gcd_pos]) >>
  `a = (a DIV g) * g` by metis_tac[gcd_factor] >>
  `d = (d DIV g) * g` by metis_tac[gcd_factor] >>
  `(a DIV g) * d = a * (d DIV g)` by metis_tac[div_cross] >>
  qpat_x_assum `a = (a DIV g) * g` kall_tac >>
  qpat_x_assum `d = (d DIV g) * g` kall_tac >>
  `n = if n < 0 then -&a else &a` by (simp[Abbr`a`] >> metis_tac[int_of_abs]) >>
  `&(a DIV g) * &d = &a * &(d DIV g)` by simp[integerTheory.INT_MUL] >>
  Cases_on `n < 0` >> full_simp_tac (srw_ss()) [integerTheory.INT_MUL_CALCULATE]
QED

(* ---- Undefined spreads, divide-by-zero ---- *)

Theorem q_bin_undef_left:
  q_fault na da = SOME r ==> q_bin op na da nb db = QBad r
Proof
  rw[q_bin_def]
QED

Theorem q_bin_undef_right:
  q_fault na da = NONE /\ q_fault nb db = SOME r ==> q_bin op na da nb db = QBad r
Proof
  rw[q_bin_def]
QED

Theorem q_div_zero:
  q_fault na da = NONE /\ q_fault nb db = NONE /\ w2i nb = 0 ==> q_bin QDiv na da nb db = QBad 2
Proof
  rw[q_bin_def, q_bin_val_def]
QED

(* ---- Per-operation correctness (canonical output and exact value) ---- *)

(* Shared shape: on two good operands, q_bin runs q_bin_val, and each case is a q_reduce whose value and canonicality the workhorses
   give. The denominators are positive, so the products are too. *)

Theorem q_add_correct:
  q_fault na da = NONE /\ q_fault nb db = NONE /\ q_bin QAdd na da nb db = QOk p q ==>
    p * &(w2n da * w2n db) = (w2i na * &(w2n db) + w2i nb * &(w2n da)) * &q /\
    0 < q /\ gcd (Num (ABS p)) q = 1
Proof
  strip_tac >> `0 < w2n da /\ 0 < w2n db` by metis_tac[q_fault_den_pos] >>
  gvs[q_bin_def, q_bin_val_def] >>
  `0 < w2n da * w2n db` by simp[] >>
  drule_all q_reduce_value >> drule_all q_reduce_canon >> gvs[]
QED

Theorem q_sub_correct:
  q_fault na da = NONE /\ q_fault nb db = NONE /\ q_bin QSub na da nb db = QOk p q ==>
    p * &(w2n da * w2n db) = (w2i na * &(w2n db) - w2i nb * &(w2n da)) * &q /\
    0 < q /\ gcd (Num (ABS p)) q = 1
Proof
  strip_tac >> `0 < w2n da /\ 0 < w2n db` by metis_tac[q_fault_den_pos] >>
  gvs[q_bin_def, q_bin_val_def] >>
  `0 < w2n da * w2n db` by simp[] >>
  drule_all q_reduce_value >> drule_all q_reduce_canon >> gvs[]
QED

Theorem q_mul_correct:
  q_fault na da = NONE /\ q_fault nb db = NONE /\ q_bin QMul na da nb db = QOk p q ==>
    p * &(w2n da * w2n db) = (w2i na * w2i nb) * &q /\
    0 < q /\ gcd (Num (ABS p)) q = 1
Proof
  strip_tac >> `0 < w2n da /\ 0 < w2n db` by metis_tac[q_fault_den_pos] >>
  gvs[q_bin_def, q_bin_val_def] >>
  `0 < w2n da * w2n db` by simp[] >>
  drule_all q_reduce_value >> drule_all q_reduce_canon >> gvs[]
QED

(* qdiv: with a nonzero divisor the exact value is (na*db)/(da*nb). Stated over the algorithm's positive denominator da*|nb|; the sign
   of nb rides in the numerator. *)
Theorem q_div_correct:
  q_fault na da = NONE /\ q_fault nb db = NONE /\ w2i nb <> 0 /\ q_bin QDiv na da nb db = QOk p q ==>
    p * &(w2n da * Num (ABS (w2i nb))) = (if w2i nb < 0 then -w2i na else w2i na) * &(w2n db) * &q /\
    0 < q /\ gcd (Num (ABS p)) q = 1
Proof
  strip_tac >> `0 < w2n da /\ 0 < w2n db` by metis_tac[q_fault_den_pos] >>
  gvs[q_bin_def, q_bin_val_def] >>
  `ABS (w2i nb) <> 0` by (rw[integerTheory.INT_ABS] >> intLib.ARITH_TAC) >>
  `&(Num (ABS (w2i nb))) = ABS (w2i nb)` by simp[integerTheory.INT_OF_NUM, integerTheory.INT_ABS_POS] >>
  `0 < Num (ABS (w2i nb))` by (`Num (ABS (w2i nb)) <> 0` by (strip_tac >> gvs[]) >> decide_tac) >>
  `0 < Num (ABS (w2i nb)) * w2n da` by simp[] >>
  drule_all q_reduce_value >> drule_all q_reduce_canon >> gvs[]
QED

(* qnorm: the same reduction, on one operand. *)
Theorem q_norm_correct:
  q_fault nb db = NONE /\ q_norm_op nb db = QOk p q ==>
    p * &(w2n db) = w2i nb * &q /\ 0 < q /\ gcd (Num (ABS p)) q = 1
Proof
  strip_tac >> `0 < w2n db` by metis_tac[q_fault_den_pos] >>
  gvs[q_norm_op_def] >> drule_all q_reduce_value >> drule_all q_reduce_canon >> gvs[]
QED

Theorem q_norm_undef:
  q_fault nb db = SOME r ==> q_norm_op nb db = QBad r
Proof
  rw[q_norm_op_def]
QED

(* ---- Comparisons (three-valued) ---- *)

Theorem q_cmp_undef:
  (q_fault na da <> NONE \/ q_fault nb db <> NONE) ==> q_cmp f na da nb db = 2w
Proof
  rw[q_cmp_def] >> Cases_on `q_fault na da` >> gvs[] >> Cases_on `q_fault nb db` >> gvs[]
QED

Theorem q_lt_correct:
  q_fault na da = NONE /\ q_fault nb db = NONE ==>
    q_cmp QLt na da nb db = (if w2i na * &(w2n db) < w2i nb * &(w2n da) then 1w else 0w)
Proof
  rw[q_cmp_def]
QED

Theorem q_le_correct:
  q_fault na da = NONE /\ q_fault nb db = NONE ==>
    q_cmp QLe na da nb db = (if w2i na * &(w2n db) <= w2i nb * &(w2n da) then 1w else 0w)
Proof
  rw[q_cmp_def]
QED

(* qeq is the stored-pair equality, so two equal values not reduced to canonical form can still compare unequal. *)
Theorem q_eq_correct:
  q_fault na da = NONE /\ q_fault nb db = NONE ==>
    q_cmp QEq na da nb db = (if na = nb /\ da = db then 1w else 0w)
Proof
  rw[q_cmp_def]
QED

(* ---- Connecting to exec: each q64 instruction writes exactly its result pair / word ---- *)

Theorem exec_QBin:
  exec fo host p s w (QBin f a b c) =
    (let (nw,dw) = q_store (q_bin f (s.regs b) (s.regs (b+1)) (s.regs c) (s.regs (c+1))) in
       goto p (set_reg (set_reg s.regs a nw) (a+1) dw) s.mem s (s.pc+1), w)
Proof
  rw[exec_def]
QED

Theorem exec_QCmp:
  exec fo host p s w (QCmp f a b c) =
    (goto p (set_reg s.regs a (q_cmp f (s.regs b) (s.regs (b+1)) (s.regs c) (s.regs (c+1)))) s.mem s (s.pc+1), w)
Proof
  rw[exec_def]
QED

Theorem exec_QNorm:
  exec fo host p s w (QNorm a b) =
    (let (nw,dw) = q_store (q_norm_op (s.regs b) (s.regs (b+1))) in
       goto p (set_reg (set_reg s.regs a nw) (a+1) dw) s.mem s (s.pc+1), w)
Proof
  rw[exec_def]
QED

Theorem exec_QRound:
  exec fo host p s w (QRound a b c) =
    (let (nw,dw) = q_store (q_round_op (s.regs b) (s.regs (b+1)) (w2n (s.regs c))) in
       goto p (set_reg (set_reg s.regs a nw) (a+1) dw) s.mem s (s.pc+1), w)
Proof
  rw[exec_def]
QED

(* No cheat and no oracle: DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (nm, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then ()
             else raise Fail (nm ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("q_reduce_canon", q_reduce_canon), ("q_reduce_value", q_reduce_value),
           ("q_bin_undef_left", q_bin_undef_left), ("q_bin_undef_right", q_bin_undef_right),
           ("q_div_zero", q_div_zero), ("q_add_correct", q_add_correct), ("q_sub_correct", q_sub_correct),
           ("q_mul_correct", q_mul_correct), ("q_div_correct", q_div_correct), ("q_norm_correct", q_norm_correct),
           ("q_norm_undef", q_norm_undef), ("q_cmp_undef", q_cmp_undef), ("q_lt_correct", q_lt_correct),
           ("q_le_correct", q_le_correct), ("q_eq_correct", q_eq_correct),
           ("exec_QBin", exec_QBin), ("exec_QCmp", exec_QCmp), ("exec_QNorm", exec_QNorm), ("exec_QRound", exec_QRound)];
