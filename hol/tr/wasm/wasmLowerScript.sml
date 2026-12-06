(* Backend W, NTL to WebAssembly (docs/design/translator-wasm.md): where the VM's registers live, the code of each integer
   operation, and one theorem for all of them.

   The function's locals: 0 is its parameter, the control block's address (i32); 1 to 16 are r0 to r15 (i64); 17 is the fuel
   (i64); 18 and 19 are scratch (i64), never live across an operation. The operations here change only their target register and
   the scratch locals.

   int_op_correct: from a configuration whose locals hold the VM's registers, an operation's code reduces, by steps none of which
   is a trap, to the code after it, with the locals holding the registers nop_eval gives, and the memory, the host and every
   other local as they were. It covers NLi, NMov, NSetReg, NExt, every NAlu but the checked cadd, csub and cmul, and the four
   divisions once the divisor is not 0, which the NZero before them has tested. *)
Theory wasmLower
Ancestors
  machine ntl wasmCore wasmStep integer_word
Libs
  wordsLib blastLib intLib

(* ---- Locals ---- *)

Definition lreg_def:
  lreg (j : num) = j + 1
End

Definition l_fuel_def:
  l_fuel = 17n
End

Definition l_t0_def:
  l_t0 = 18n
End

Definition l_t1_def:
  l_t1 = 19n
End

Definition n_locals_def:
  n_locals = 20n
End

Definition regs_rel_def:
  regs_rel (s : state) (ls : value list) <=>
    n_locals <= LENGTH ls /\ !j. j < 16 ==> EL (lreg j) ls = I64 (s.regs j)
End

(* What an operation's code keeps: the memory, the host's state, the number of locals, and every local but the registers and
   the scratch ones. *)
Definition keeps_def:
  keeps (c : 'h cfg) (c' : 'h cfg) <=>
    c'.mem = c.mem /\ c'.host = c.host /\ LENGTH c'.locals = LENGTH c.locals /\
    !i. i < LENGTH c.locals /\ (i = 0 \/ i = l_fuel \/ n_locals <= i) ==> EL i c'.locals = EL i c.locals
End

Theorem lreg_lt[local]:
  j < 16 /\ n_locals <= LENGTH ls ==> lreg j < LENGTH ls
Proof
  rw [lreg_def, n_locals_def]
QED

Theorem scratch_lt[local]:
  n_locals <= LENGTH ls ==> l_t0 < LENGTH ls /\ l_t1 < LENGTH ls
Proof
  rw [l_t0_def, l_t1_def, n_locals_def]
QED

Theorem lreg_ne[local]:
  j < 16 ==> lreg j <> l_t0 /\ lreg j <> l_t1 /\ l_t0 <> lreg j /\ l_t1 <> lreg j
Proof
  rw [lreg_def, l_t0_def, l_t1_def]
QED

Theorem scratch_ne[local]:
  l_t0 <> l_t1 /\ l_t1 <> l_t0
Proof
  rw [l_t0_def, l_t1_def]
QED

Theorem regs_rel_set:
  regs_rel s ls /\ a < 16 ==> regs_rel (set_r s a v) (LUPDATE (I64 v) (lreg a) ls)
Proof
  rw [regs_rel_def, set_r_def, set_reg_def, EL_LUPDATE, combinTheory.APPLY_UPDATE_THM, lreg_lt] >>
  gvs [lreg_def]
QED

Theorem regs_rel_scratch:
  regs_rel s ls /\ (i = l_t0 \/ i = l_t1) ==> regs_rel s (LUPDATE v i ls)
Proof
  rw [regs_rel_def, EL_LUPDATE, lreg_ne] >> rw [lreg_ne]
QED

(* ---- The code ---- *)

Definition bin_code_def:
  bin_code op a b d = [LocalGet (lreg b); LocalGet (lreg d); Binop T_i64 op; LocalSet (lreg a)]
End

(* An i64 comparison gives an i32 0 or 1, extended to i64. *)
Definition cmp_code_def:
  cmp_code op a b d = [LocalGet (lreg b); LocalGet (lreg d); Relop T_i64 op; Cvt ExtendI32U; LocalSet (lreg a)]
End

(* mulhu from four 32 x 32-bit products, none of which overflows 64 bits: with x = xh 2^32 + xl and y = yh 2^32 + yl,
   t0 = xh yl and t1 = xl yh, the high word is xh yh + t0 / 2^32 + t1 / 2^32 + (xl yl / 2^32 + t0 mod 2^32 + t1 mod 2^32) / 2^32. *)
Definition mulhu_code_def:
  mulhu_code a b d =
    let x = LocalGet (lreg b) ; y = LocalGet (lreg d) ;
        lo = [Const (I64 0xFFFFFFFFw); Binop T_i64 And] ; hi = [Const (I64 32w); Binop T_i64 ShrU] in
    [x] ++ hi ++ [y] ++ lo ++ [Binop T_i64 Mul; LocalSet l_t0] ++
    [x] ++ lo ++ [y] ++ hi ++ [Binop T_i64 Mul; LocalSet l_t1] ++
    [x] ++ lo ++ [y] ++ lo ++ [Binop T_i64 Mul] ++ hi ++
    [LocalGet l_t0] ++ lo ++ [Binop T_i64 Add; LocalGet l_t1] ++ lo ++ [Binop T_i64 Add] ++ hi ++
    [x] ++ hi ++ [y] ++ hi ++ [Binop T_i64 Mul; Binop T_i64 Add] ++
    [LocalGet l_t0] ++ hi ++ [Binop T_i64 Add; LocalGet l_t1] ++ hi ++ [Binop T_i64 Add; LocalSet (lreg a)]
End

Definition alu_code_def:
  alu_code f a b d =
    case f of
    | Add => bin_code Add a b d
    | Sub => bin_code Sub a b d
    | Mul => bin_code Mul a b d
    | And => bin_code And a b d
    | Or => bin_code Or a b d
    | Xor => bin_code Xor a b d
    | Shl => bin_code Shl a b d
    | Shr => bin_code ShrU a b d
    | Sra => bin_code ShrS a b d
    | Ltu => cmp_code LtU a b d
    | Eq => cmp_code Eq a b d
    | Slt => cmp_code LtS a b d
    | Mulhu => mulhu_code a b d
    | _ => []
End

Definition ext_code_def:
  ext_code f a b =
    case f of
    | Sext8 => [LocalGet (lreg b); Extend T_i64 Ext8S; LocalSet (lreg a)]
    | Sext16 => [LocalGet (lreg b); Extend T_i64 Ext16S; LocalSet (lreg a)]
    | Sext32 => [LocalGet (lreg b); Extend T_i64 Ext32S; LocalSet (lreg a)]
    | Zext32 => [LocalGet (lreg b); Cvt WrapI64; Cvt ExtendI32U; LocalSet (lreg a)]
End

(* i64.div_s traps on -2^63 / -1, where NTL gives -2^63: a divisor of -1 is a negation instead. *)
Definition divs_code_def:
  divs_code a b d =
    [LocalGet (lreg d); Const (I64 (-1w)); Relop T_i64 Eq;
     If (BVal T_i64) [Const (I64 0w); LocalGet (lreg b); Binop T_i64 Sub]
                     [LocalGet (lreg b); LocalGet (lreg d); Binop T_i64 DivS];
     LocalSet (lreg a)]
End

Definition op_code_def:
  op_code op =
    case op of
    | NLi a imm => [Const (I64 (sw2sw imm)); LocalSet (lreg a)]
    | NMov a b => [LocalGet (lreg b); LocalSet (lreg a)]
    | NSetReg a v => [Const (I64 v); LocalSet (lreg a)]
    | NExt f a b => ext_code f a b
    | NAlu f a b d => alu_code f a b d
    | NDivu a b d => bin_code DivU a b d
    | NRemu a b d => bin_code RemU a b d
    | NDivs a b d => divs_code a b d
    | NRems a b d => bin_code RemS a b d
    | _ => []
End

(* The operations proved here, with their registers in range; a division also needs its divisor not 0, which `op_pre` says. *)
Definition int_op_def:
  int_op op <=>
    case op of
    | NLi a _ => a < 16
    | NMov a b => a < 16 /\ b < 16
    | NSetReg a _ => a < 16
    | NExt _ a b => a < 16 /\ b < 16
    | NAlu f a b d => f <> Cadd /\ f <> Csub /\ f <> Cmul /\ a < 16 /\ b < 16 /\ d < 16
    | NDivu a b d => a < 16 /\ b < 16 /\ d < 16
    | NRemu a b d => a < 16 /\ b < 16 /\ d < 16
    | NDivs a b d => a < 16 /\ b < 16 /\ d < 16
    | NRems a b d => a < 16 /\ b < 16 /\ d < 16
    | _ => F
End

Definition op_pre_def:
  op_pre op (s : state) <=>
    case op of
    | NDivu _ _ d => s.regs d <> 0w
    | NRemu _ _ d => s.regs d <> 0w
    | NDivs _ _ d => s.regs d <> 0w
    | NRems _ _ d => s.regs d <> 0w
    | _ => T
End

(* ---- The words each piece of code computes ---- *)

Theorem b32_ext[local]:
  (n2w (w2n (b32 p)) : word64) = if p then 1w else 0w
Proof
  rw [b32_def]
QED

Theorem signed_m_w2i[local]:
  n < dimword (:'a) ==> signed_m (dimindex (:'a)) n = w2i (n2w n : 'a word)
Proof
  strip_tac >> simp [signed_m_def, GSYM wordsTheory.INT_MIN_def, GSYM wordsTheory.dimword_def] >> rw []
  >- simp [w2i_n2w_pos]
  >> `INT_MIN (:'a) <= n` by decide_tac >> simp [w2i_n2w_neg] >> ARITH_TAC
QED

Theorem sext_eq[local]:
  dimindex (:'b) <= 64 ==>
  (i2w (signed_m (dimindex (:'b)) (w2n x MOD 2 ** dimindex (:'b))) : word64) = sw2sw (w2w (x : word64) : 'b word)
Proof
  strip_tac >>
  `w2n x MOD 2 ** dimindex (:'b) < dimword (:'b)` by simp [wordsTheory.dimword_def, arithmeticTheory.MOD_LESS] >>
  simp [signed_m_w2i] >>
  `w2w x : 'b word = n2w (w2n x MOD 2 ** dimindex (:'b))` by simp [wordsTheory.w2w_def, GSYM wordsTheory.dimword_def] >>
  pop_assum (SUBST1_TAC o SYM) >>
  qspec_then `w2i (w2w x : 'b word)` mp_tac (INST_TYPE [alpha |-> ``:64``, beta |-> ``:'b``] sw2sw_i2w) >>
  simp [w2i_ge, w2i_le]
QED

Theorem ext_words[local]:
  iextend Ext8S x = (sw2sw (w2w (x : word64) : word8) : word64) /\
  iextend Ext16S x = (sw2sw (w2w (x : word64) : word16) : word64) /\
  iextend Ext32S x = (sw2sw (w2w (x : word64) : word32) : word64) /\
  (n2w (w2n (n2w (w2n x MOD 2 ** 32) : word32)) : word64) = w2w (w2w x : word32)
Proof
  rpt conj_tac
  >- (mp_tac (INST_TYPE [beta |-> ``:8``] sext_eq) >> simp [iextend_def])
  >- (mp_tac (INST_TYPE [beta |-> ``:16``] sext_eq) >> simp [iextend_def])
  >- (mp_tac (INST_TYPE [beta |-> ``:32``] sext_eq) >> simp [iextend_def])
  >> simp [wordsTheory.w2w_def, wordsTheory.w2n_w2w]
QED

Theorem mod_word[local]:
  y <> 0w ==> (n2w (w2n x - w2n y * (w2n x DIV w2n y)) : word64) = word_mod x y
Proof
  rw [wordsTheory.word_mod_def] >>
  `w2n y <> 0` by simp [wordsTheory.w2n_eq_0] >> `0 < w2n y` by decide_tac >>
  `w2n x - w2n y * (w2n x DIV w2n y) = w2n x MOD w2n y` suffices_by simp [] >>
  drule arithmeticTheory.DIVISION >> disch_then (qspec_then `w2n x` strip_assume_tac) >>
  `w2n y * (w2n x DIV w2n y) = w2n x DIV w2n y * w2n y` by simp [arithmeticTheory.MULT_COMM] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `P = w2n x DIV w2n y * w2n y` >> qabbrev_tac `R = w2n x MOD w2n y` >> qabbrev_tac `X = w2n x` >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >> decide_tac
QED

Theorem rems_word[local]:
  y <> 0w ==> (i2w (w2i x - w2i y * (w2i x quot w2i y)) : word64) = i2w (w2i x rem w2i y)
Proof
  rw [] >> `w2i y <> 0` by simp [w2i_eq_0] >>
  drule integerTheory.INT_REMQUOT >> disch_then (qspec_then `w2i x` strip_assume_tac) >>
  `w2i y * (w2i x quot w2i y) = w2i x quot w2i y * w2i y` by simp [integerTheory.INT_MUL_COMM] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `P = w2i x quot w2i y * w2i y` >> qabbrev_tac `R = w2i x rem w2i y` >> qabbrev_tac `X = w2i x` >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >> `X - P = R` by ARITH_TAC >> simp []
QED

Theorem divs_minus1[local]:
  i2w (w2i x quot w2i (-1w : word64)) = (-x : word64) /\ i2w (w2i (x : word64) quot -1) = (-x : word64)
Proof
  `i2w (w2i x quot -1) = (-x : word64)` suffices_by simp [w2i_minus_1] >>
  simp [integerTheory.INT_QUOT_NEG, integerTheory.INT_QUOT_1] >>
  Cases_on `x = INT_MINw` >- EVAL_TAC >>
  `w2i (-x) = -w2i x` by simp [w2i_neg] >> pop_assum (SUBST1_TAC o SYM) >> simp []
QED

Theorem divs_ok[local]:
  y <> 0w /\ y <> -1w ==> w2i (x : word64) <> w2i y * 2 ** (dimindex (:64) - 1)
Proof
  rw [] >> `w2i y <> 0 /\ w2i y <> -1` by simp [w2i_eq_0, GSYM w2i_minus_1] >>
  qspec_then `x` mp_tac (INST_TYPE [alpha |-> ``:64``] w2i_ge) >>
  qspec_then `x` mp_tac (INST_TYPE [alpha |-> ``:64``] w2i_le) >>
  simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def, wordsTheory.INT_MIN_def] >> ARITH_TAC
QED


(* ---- mulhu ---- *)

Theorem expand[local]:
  (xh * k + xl) * (yh * k + yl) = xh * yh * (k * k) + xh * yl * k + xl * yh * k + (xl * yl : num)
Proof
  simp [arithmeticTheory.LEFT_ADD_DISTRIB, arithmeticTheory.RIGHT_ADD_DISTRIB,
        AC arithmeticTheory.MULT_ASSOC arithmeticTheory.MULT_COMM, AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]
QED

(* (x y) DIV 2^64, from the four products of the halves. *)
Theorem mulhu_num[local]:
  ((xh * 4294967296 + xl) * (yh * 4294967296 + yl)) DIV 18446744073709551616 =
  xh * yh + (xh * yl) DIV 4294967296 + (xl * yh) DIV 4294967296 +
  ((xl * yl) DIV 4294967296 + (xh * yl) MOD 4294967296 + (xl * yh) MOD 4294967296) DIV 4294967296
Proof
  ONCE_REWRITE_TAC [expand] >>
  qabbrev_tac `D = xh * yh` >> qabbrev_tac `B = xh * yl` >> qabbrev_tac `C = xl * yh` >> qabbrev_tac `A = xl * yl` >>
  qabbrev_tac `S = A DIV 4294967296 + B MOD 4294967296 + C MOD 4294967296` >>
  `0 < 4294967296n` by simp [] >>
  `A = A DIV 4294967296 * 4294967296 + A MOD 4294967296 /\ A MOD 4294967296 < 4294967296 /\
   B = B DIV 4294967296 * 4294967296 + B MOD 4294967296 /\ C = C DIV 4294967296 * 4294967296 + C MOD 4294967296 /\
   S = S DIV 4294967296 * 4294967296 + S MOD 4294967296 /\ S MOD 4294967296 < 4294967296` by
    metis_tac [arithmeticTheory.DIVISION] >>
  `S = A DIV 4294967296 + B MOD 4294967296 + C MOD 4294967296` by simp [Abbr `S`] >>
  qpat_x_assum `Abbrev (D = _)` kall_tac >> qpat_x_assum `Abbrev (B = _)` kall_tac >>
  qpat_x_assum `Abbrev (C = _)` kall_tac >> qpat_x_assum `Abbrev (A = _)` kall_tac >>
  qpat_x_assum `Abbrev (S = _)` kall_tac >>
  irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `S MOD 4294967296 * 4294967296 + A MOD 4294967296` >>
  qabbrev_tac `Ad = A DIV 4294967296` >> qabbrev_tac `Am = A MOD 4294967296` >>
  qabbrev_tac `Bd = B DIV 4294967296` >> qabbrev_tac `Bm = B MOD 4294967296` >>
  qabbrev_tac `Cd = C DIV 4294967296` >> qabbrev_tac `Cm = C MOD 4294967296` >>
  qabbrev_tac `Sd = S DIV 4294967296` >> qabbrev_tac `Sm = S MOD 4294967296` >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >> decide_tac
QED

Theorem prod_lt[local]:
  a < 4294967296 /\ b < 4294967296 ==> a * b < 18446744073709551616n
Proof
  strip_tac >> irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `4294967295 * 4294967295` >>
  conj_tac >- (irule arithmeticTheory.LESS_MONO_MULT2 >> decide_tac) >> EVAL_TAC
QED

Theorem w2n_lo32[local]:
  w2n ((w : word64) && 0xFFFFFFFFw) = w2n w MOD 4294967296
Proof
  `w && 0xFFFFFFFFw = w2w (w2w w : word32)` by BBLAST_TAC >> simp [wordsTheory.w2n_w2w]
QED

Theorem w2n_hi32[local]:
  w2n ((w : word64) >>> 32) = w2n w DIV 4294967296
Proof
  simp [wordsTheory.w2n_lsr]
QED

Theorem mulw[local]:
  w2n (a : word64) = p /\ w2n (b : word64) = q /\ p < 4294967296 /\ q < 4294967296 ==> w2n (a * b) = p * q
Proof
  rw [wordsTheory.word_mul_def] >> irule arithmeticTheory.LESS_MOD >> simp [prod_lt]
QED

Theorem addw[local]:
  w2n (a : word64) = p /\ w2n (b : word64) = q /\ p + q < 18446744073709551616 ==> w2n (a + b) = p + q
Proof
  rw [wordsTheory.word_add_def] >> irule arithmeticTheory.LESS_MOD >> simp []
QED

Theorem lt_div[local]:
  a < 18446744073709551616n ==> a DIV 4294967296 < 4294967296
Proof
  simp [arithmeticTheory.DIV_LT_X]
QED

val add_tac = rpt (FIRST [first_assum ACCEPT_TAC, rpt (qpat_x_assum `Abbrev _` kall_tac) >> decide_tac,
                          irule addw >> rpt conj_tac]);

Theorem mulhu_word:
  ((((x && 0xFFFFFFFFw) * (y && 0xFFFFFFFFw)) >>> 32 + (((x >>> 32) * (y && 0xFFFFFFFFw)) && 0xFFFFFFFFw) +
      (((x && 0xFFFFFFFFw) * (y >>> 32)) && 0xFFFFFFFFw)) >>> 32) + (x >>> 32) * (y >>> 32) +
    (((x >>> 32) * (y && 0xFFFFFFFFw)) >>> 32) + (((x && 0xFFFFFFFFw) * (y >>> 32)) >>> 32) =
  (n2w ((w2n (x : word64) * w2n (y : word64)) DIV 18446744073709551616) : word64)
Proof
  `w2n x < 18446744073709551616 /\ w2n y < 18446744073709551616` by
    (mp_tac (INST_TYPE [alpha |-> ``:64``] wordsTheory.w2n_lt) >> simp []) >>
  `0 < 4294967296n` by simp [] >>
  `w2n x = w2n x DIV 4294967296 * 4294967296 + w2n x MOD 4294967296 /\
   w2n y = w2n y DIV 4294967296 * 4294967296 + w2n y MOD 4294967296` by metis_tac [arithmeticTheory.DIVISION] >>
  `w2n x DIV 4294967296 < 4294967296 /\ w2n y DIV 4294967296 < 4294967296 /\
   w2n x MOD 4294967296 < 4294967296 /\ w2n y MOD 4294967296 < 4294967296` by simp [lt_div] >>
  `w2n (x >>> 32) = w2n x DIV 4294967296 /\ w2n (y >>> 32) = w2n y DIV 4294967296 /\
   w2n (x && 0xFFFFFFFFw) = w2n x MOD 4294967296 /\ w2n (y && 0xFFFFFFFFw) = w2n y MOD 4294967296` by
    simp [w2n_lo32, w2n_hi32] >>
  `(w2n x * w2n y) DIV 18446744073709551616 < 18446744073709551616` by
    (simp [arithmeticTheory.DIV_LT_X] >> irule arithmeticTheory.LESS_EQ_LESS_TRANS >>
     qexists_tac `18446744073709551615 * 18446744073709551615` >>
     conj_tac >- (irule arithmeticTheory.LESS_MONO_MULT2 >> decide_tac) >> EVAL_TAC) >>
  qabbrev_tac `xh = w2n x DIV 4294967296` >> qabbrev_tac `xl = w2n x MOD 4294967296` >>
  qabbrev_tac `yh = w2n y DIV 4294967296` >> qabbrev_tac `yl = w2n y MOD 4294967296` >>
  `(w2n x * w2n y) DIV 18446744073709551616 =
   xh * yh + (xh * yl) DIV 4294967296 + (xl * yh) DIV 4294967296 +
   ((xl * yl) DIV 4294967296 + (xh * yl) MOD 4294967296 + (xl * yh) MOD 4294967296) DIV 4294967296` by
    (qpat_assum `w2n x = _` SUBST1_TAC >> qpat_assum `w2n y = _` SUBST1_TAC >> rewrite_tac [mulhu_num]) >>
  qabbrev_tac `Q = (w2n x * w2n y) DIV 18446744073709551616` >>
  qabbrev_tac `M = 0xFFFFFFFFw : word64` >>
  qabbrev_tac `t0 = (x >>> 32) * (y && M)` >> qabbrev_tac `t1 = (x && M) * (y >>> 32)` >>
  qabbrev_tac `a0 = (x && M) * (y && M)` >> qabbrev_tac `d0 = (x >>> 32) * (y >>> 32)` >>
  `w2n t0 = xh * yl /\ w2n t1 = xl * yh /\ w2n a0 = xl * yl /\ w2n d0 = xh * yh` by
    (rpt conj_tac >> simp_tac std_ss [Abbr `t0`, Abbr `t1`, Abbr `a0`, Abbr `d0`] >> irule mulw >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp []]) >>
  `xh * yl < 18446744073709551616 /\ xl * yh < 18446744073709551616 /\ xl * yl < 18446744073709551616` by
    (rpt conj_tac >> irule prod_lt >> simp []) >>
  `w2n (a0 >>> 32) = (xl * yl) DIV 4294967296 /\ w2n (t0 && M) = (xh * yl) MOD 4294967296 /\
   w2n (t1 && M) = (xl * yh) MOD 4294967296 /\ w2n (t0 >>> 32) = (xh * yl) DIV 4294967296 /\
   w2n (t1 >>> 32) = (xl * yh) DIV 4294967296` by simp [Abbr `M`, w2n_lo32, w2n_hi32] >>
  qabbrev_tac `D = xh * yh` >> qabbrev_tac `B = xh * yl` >> qabbrev_tac `C = xl * yh` >> qabbrev_tac `A = xl * yl` >>
  `A = A DIV 4294967296 * 4294967296 + A MOD 4294967296 /\ A MOD 4294967296 < 4294967296 /\
   B = B DIV 4294967296 * 4294967296 + B MOD 4294967296 /\ B MOD 4294967296 < 4294967296 /\
   C = C DIV 4294967296 * 4294967296 + C MOD 4294967296 /\ C MOD 4294967296 < 4294967296` by
    metis_tac [arithmeticTheory.DIVISION] >>
  qabbrev_tac `Ad = A DIV 4294967296` >> qabbrev_tac `Am = A MOD 4294967296` >>
  qabbrev_tac `Bd = B DIV 4294967296` >> qabbrev_tac `Bm = B MOD 4294967296` >>
  qabbrev_tac `Cd = C DIV 4294967296` >> qabbrev_tac `Cm = C MOD 4294967296` >>
  `w2n (a0 >>> 32 + (t0 && M) + (t1 && M)) = Ad + Bm + Cm` by add_tac >>
  `w2n ((a0 >>> 32 + (t0 && M) + (t1 && M)) >>> 32) = (Ad + Bm + Cm) DIV 4294967296` by
    (rewrite_tac [w2n_hi32] >> asm_rewrite_tac []) >>
  qabbrev_tac `S = Ad + Bm + Cm` >>
  `S = S DIV 4294967296 * 4294967296 + S MOD 4294967296 /\ S MOD 4294967296 < 4294967296` by
    metis_tac [arithmeticTheory.DIVISION] >>
  qabbrev_tac `Sd = S DIV 4294967296` >> qabbrev_tac `Sm = S MOD 4294967296` >>
  `w2n ((a0 >>> 32 + (t0 && M) + (t1 && M)) >>> 32 + d0 + t0 >>> 32 + t1 >>> 32) = Sd + D + Bd + Cd` by add_tac >>
  qmatch_goalsub_abbrev_tac `bigv = n2w Q` >>
  `Q = w2n bigv` by decide_tac >> simp []
QED

(* ---- Running the code ---- *)

Theorem regs_rel_unfold[local]:
  regs_rel s ls ==> n_locals <= LENGTH ls /\ !j. j < 16 ==> EL (lreg j) ls = I64 (s.regs j)
Proof
  rw [regs_rel_def]
QED

val run_ss = [rrun_num, red_def, step_instr_def, binop_def, ibinop_def, relop_def, cvt_def, extend_def, eqz_def, bt_arity_def,
              is_val_def, EL_LUPDATE, lreg_lt, scratch_lt, lreg_ne, scratch_ne, b32_def];

val fin_ss = [regs_rel_def, keeps_def, EL_LUPDATE, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, alu_eval_def,
              ext_eval_def, ext_words, b32_ext, WORD_LO, WORD_LTi, wordsTheory.word_div_def, mod_word, rems_word, mulhu_word,
              divs_minus1, wordsTheory.w2w_def, wordsTheory.w2n_w2w];

val fin_tac =
  simp fin_ss >> rw [] >> gvs [lreg_def, l_t0_def, l_t1_def, l_fuel_def, n_locals_def] >>
  rpt IF_CASES_TAC >> gvs [] >> simp fin_ss;

Theorem int_op_run:
  int_op op /\ op_pre op s /\ regs_rel s c.locals /\ nop_eval fo host p op s w = (INL s', w') ==>
  ?n c'. rrun imports hf n (c, op_code op ++ rest) = SOME (c', rest) /\ regs_rel s' c'.locals /\ keeps c c'
Proof
  strip_tac >> imp_res_tac regs_rel_unfold >>
  Cases_on `op` >> gvs [int_op_def, op_pre_def, nop_eval_def, op_code_def, LET_THM]
  >~ [`alu_code`] >- (
    rename1 `alu_code f a b d` >>
    Cases_on `f` >> gvs [alu_code_def, bin_code_def, cmp_code_def, mulhu_code_def] >>
    TRY (qexists_tac `4` >> simp run_ss >> fin_tac >> NO_TAC) >>
    TRY (qexists_tac `5` >> simp run_ss >> fin_tac >> NO_TAC) >>
    qexists_tac `38` >> simp run_ss >> fin_tac)
  >~ [`ext_code`] >- (
    rename1 `ext_code f a b` >>
    Cases_on `f` >> gvs [ext_code_def] >>
    TRY (qexists_tac `3` >> simp run_ss >> fin_tac >> NO_TAC) >>
    qexists_tac `4` >> simp run_ss >> fin_tac)
  >~ [`divs_code`] >- (
    rename1 `divs_code a b d` >>
    simp [divs_code_def] >> Cases_on `s.regs d = -1w`
    >- (qexists_tac `8` >> simp run_ss >> fin_tac)
    >> qexists_tac `9` >> simp (divs_ok :: run_ss) >> fin_tac)
  >> TRY (qexists_tac `1` >> simp run_ss >> fin_tac >> NO_TAC)
  >> TRY (qexists_tac `2` >> simp run_ss >> fin_tac >> NO_TAC)
  >> qexists_tac `4` >> simp (bin_code_def :: run_ss) >> fin_tac
QED

Theorem int_op_correct:
  int_op op /\ op_pre op s /\ regs_rel s c.locals /\ nop_eval fo host p op s w = (INL s', w') ==>
  ?c'. RTC (rnext imports hf) (c, op_code op ++ rest) (c', rest) /\ regs_rel s' c'.locals /\ keeps c c' /\ w' = w
Proof
  strip_tac >> drule_all int_op_run >> disch_then (qspecl_then [`imports`, `hf`, `rest`] strip_assume_tac) >>
  first_x_assum (irule_at Any) >> simp [] >> drule rrun_rtc >> simp [] >>
  Cases_on `op` >> gvs [int_op_def, nop_eval_def, LET_THM]
QED
