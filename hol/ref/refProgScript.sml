(* The machine specification as a program, so it can be tested against nanoFahr's conformance vectors.

   Every step of machineScript.sml is translated into CakeML by its proof-producing translator, which only takes a few operations on words
   natively. Each operation it lacks is defined here from the ones it has, and proved equal, so what runs is the specification and not a
   second implementation of it. The test harness around it, reading a vector and printing the final state in the format of
   tests/harness.h, is not part of the specification and is only checked by agreeing with the other implementations. *)
Theory refProg
Ancestors
  machine floatSpec floatWord floatOps file integer_word mlvector regexp_compiler mlstring mlint fromSexp simpleSexpParse machine_ieee
Libs
  preamble basis wordsLib blastLib intLib

val _ = translation_extends "basisProg";
val _ = hide_environments true;

(* ---- What the translator lacks, defined from what it has ---- *)

Definition shl_def:
  shl (x:word64) 0 = x /\ shl x (SUC n) = shl (x << 1) n
End

Definition shr_def:
  shr (x:word64) 0 = x /\ shr x (SUC n) = shr (x >>> 1) n
End

Definition sar_def:
  sar (x:word64) 0 = x /\ sar x (SUC n) = sar (x >> 1) n
End

Theorem shl_thm:
  !n x. shl x n = x << n
Proof
  Induct >> rw[shl_def, LSL_ADD, ADD1] >> simp[LSL_ADD]
QED

Theorem shr_thm:
  !n x. shr x n = x >>> n
Proof
  Induct >> rw[shr_def, LSR_ADD, ADD1] >> simp[LSR_ADD]
QED

Theorem sar_thm:
  !n x. sar x n = x >> n
Proof
  Induct >> rw[sar_def, ASR_ADD, ADD1] >> simp[ASR_ADD]
QED

Theorem mul_thm:
  (x:word64) * y = n2w (w2n x * w2n y)
Proof
  simp[word_mul_def]
QED

Theorem div_thm:
  (x:word64) // y = n2w (w2n x DIV w2n y)
Proof
  simp[word_div_def]
QED

Theorem mod_thm:
  word_mod (x:word64) y = n2w (w2n x MOD w2n y)
Proof
  simp[word_mod_def]
QED

Theorem lt_thm:
  (x:word64) < y <=> w2i x < w2i y
Proof
  simp[WORD_LTi]
QED

Theorem sext32_thm:
  (sw2sw (w:word32) : word64) = if w && 0x80000000w = 0x80000000w then w2w w || 0xFFFFFFFF00000000w else w2w w
Proof
  rw[] >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem ext_thm:
  (sw2sw (w2w (x:word64) : word8) : word64) = (if x && 0x80w = 0x80w then (x && 0xFFw) || 0xFFFFFFFFFFFFFF00w else x && 0xFFw) /\
  (sw2sw (w2w (x:word64) : word16) : word64) = (if x && 0x8000w = 0x8000w then (x && 0xFFFFw) || 0xFFFFFFFFFFFF0000w else x && 0xFFFFw) /\
  (sw2sw (w2w (x:word64) : word32) : word64) =
    (if x && 0x80000000w = 0x80000000w then (x && 0xFFFFFFFFw) || 0xFFFFFFFF00000000w else x && 0xFFFFFFFFw) /\
  (w2w (w2w (x:word64) : word32) : word64) = x && 0xFFFFFFFFw
Proof
  rpt conj_tac >> rw[] >> TRY (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem bit0_thm:
  word_bit 0 (ms:word64) <=> ms && 1w = 1w
Proof
  BBLAST_TAC
QED

Theorem bit2_thm:
  word_bit 2 (ms:word64) <=> ms && 4w = 4w
Proof
  BBLAST_TAC
QED

Definition pow2_def:
  pow2 0 = 1n /\ pow2 (SUC n) = 2 * pow2 n
End

Theorem pow2_thm:
  !n. 2 ** n = pow2 n
Proof
  Induct >> simp[pow2_def, EXP]
QED

(* EL with an answer for every index, used where an index is already known to be in range. *)
Definition el0_def:
  el0 (n:num) ([]:word8 list) = 0w /\ el0 0 (x :: xs) = x /\ el0 (SUC n) (x :: xs) = el0 n xs
End

Theorem el0_thm:
  !l n. n < LENGTH l ==> EL n l = el0 n l
Proof
  Induct >> rw[el0_def] >> Cases_on `n` >> fs[el0_def]
QED

Theorem write_bytes_thm:
  write_bytes m a bs = \x. if a <= x /\ x < a + LENGTH bs then el0 (x - a) bs else m x
Proof
  rw[machineTheory.write_bytes_def, FUN_EQ_THM] >> rw[] >> irule el0_thm >> simp[]
QED

(* Truncating division on integers, from natural numbers. *)
Definition iquot_def:
  iquot (x:int) (y:int) =
    if x < 0 then (if y < 0 then int_of_num (Num (-x) DIV Num (-y)) else - int_of_num (Num (-x) DIV Num y))
    else (if y < 0 then - int_of_num (Num x DIV Num (-y)) else int_of_num (Num x DIV Num y))
End

Definition irem_def:
  irem (x:int) (y:int) = x - iquot x y * y
End

Theorem quot_pos[local]:
  !n m. m <> 0 ==> int_of_num n quot int_of_num m = int_of_num (n DIV m)
Proof
  rpt strip_tac >> irule integerTheory.INT_QUOT >> simp[]
QED

(* Explicit steps: with the reals loaded, the simplifier searches for minutes on the obvious proof. *)
Theorem iquot_thm:
  y <> 0 ==> x quot y = iquot x y
Proof
  strip_tac >> rewrite_tac[iquot_def] >>
  Cases_on `x < 0` >> Cases_on `y < 0` >> asm_rewrite_tac[] >>
  qabbrev_tac `n = Num (if x < 0 then -x else x)` >> qabbrev_tac `m = Num (if y < 0 then -y else y)` >>
  `x = (if x < 0 then - int_of_num n else int_of_num n) /\ y = (if y < 0 then - int_of_num m else int_of_num m) /\ m <> 0` by
     (unabbrev_all_tac >> rw[] >> intLib.ARITH_TAC) >>
  qpat_x_assum `x = _` (fn th => once_rewrite_tac [th]) >> qpat_x_assum `y = _` (fn th => once_rewrite_tac [th]) >>
  rfs[] >>
  simp_tac std_ss [integerTheory.INT_QUOT_NEG, integerTheory.INT_NEG_EQ0, integerTheory.INT_INJ, integerTheory.INT_NEGNEG, quot_pos] >>
  asm_simp_tac std_ss [integerTheory.INT_QUOT_NEG, integerTheory.INT_NEG_EQ0, integerTheory.INT_INJ, integerTheory.INT_NEGNEG,
                       quot_pos, integerTheory.NUM_OF_INT]
QED

Theorem irem_thm:
  y <> 0 ==> x rem y = irem x y
Proof
  strip_tac >> drule integerTheory.INT_REMQUOT >> disch_then (qspec_then `x` strip_assume_tac) >>
  rewrite_tac[irem_def] >> `x quot y = iquot x y` by (irule iquot_thm >> simp[]) >>
  qpat_x_assum `x quot y = _` (fn th => fs[th]) >> intLib.ARITH_TAC
QED

(* Powers and COUNT_LIST by recursion the translator takes. *)
Definition npow_def:
  npow (b:num) 0 = 1n /\ npow b (SUC k) = b * npow b k
End

Theorem npow_thm:
  !k. npow b k = b ** k
Proof
  Induct >> simp[npow_def, EXP]
QED

Definition upto_def:
  upto 0 = [] /\ upto (SUC n) = SNOC n (upto n)
End

Theorem upto_thm:
  !n. upto n = COUNT_LIST n
Proof
  Induct >> simp[upto_def, rich_listTheory.COUNT_LIST_SNOC]
QED

(* lanes and the bytes of imm without a division by a variable, so that decode has no precondition. *)
Theorem lanes_thm:
  lanes ln = case ln of L8 => 16n | L16 => 8 | L32 => 4 | L64 => 2
Proof
  Cases_on `ln` >> EVAL_TAC
QED

Theorem imm_byte_thm:
  imm_byte imm 0 = w2n imm MOD 256 /\ imm_byte imm 1 = (w2n imm DIV 256) MOD 256 /\
  imm_byte imm 2 = (w2n imm DIV 65536) MOD 256 /\ imm_byte imm 3 = (w2n imm DIV 16777216) MOD 256
Proof
  simp[machineTheory.imm_byte_def]
QED

(* vlanes as its own recursion, in place of FOLDL. *)
Definition vfold_def:
  vfold ln f (v : num -> word8) [] = v /\ vfold ln f v (k :: ks) = vfold ln f (vset ln v k (f k)) ks
End

Theorem vfold_thm[local]:
  !ks v. FOLDL (\acc k. vset ln acc k (f k)) v ks = vfold ln f v ks
Proof
  Induct >> simp[vfold_def]
QED

Theorem vlanes_thm:
  vlanes ln f v = vfold ln f v (upto (lanes ln))
Proof
  simp[machineTheory.vlanes_def, upto_thm, vfold_thm]
QED

val word_rw = [shl_thm |> GSYM, shr_thm |> GSYM, sar_thm |> GSYM, mul_thm, div_thm, mod_thm, lt_thm, sext32_thm, ext_thm,
               bit0_thm, bit2_thm, combinTheory.UPDATE_def, EVAL ``INT_MINw : word64``, EVAL ``INT_MAXw : word64``, machineTheory.undefined_word_def,
               EVAL ``(2:int) ** 63``, pow2_thm, GSYM npow_thm, GSYM upto_thm];

(* exec with quot and rem replaced: they are only reached with a non-zero divisor, where they are equal. *)
val exec_body = machineTheory.exec_def |> SPEC_ALL |> concl |> rhs;
val exec_x_body = Term.subst [``int_quot`` |-> ``iquot``, ``int_rem`` |-> ``irem``] exec_body;

Definition exec_x_def:
  exec_x fo host p s (w:'w) i = ^exec_x_body
End

Theorem exec_x_thm:
  exec fo host p s w i = exec_x fo host p s w i
Proof
  simp[machineTheory.exec_def, exec_x_def] >> Cases_on `i` >> simp[] >> rw[] >>
  `w2i (s.regs n1) <> 0` by (CCONTR_TAC >> gvs[w2i_eq_0]) >> simp[iquot_thm, irem_thm]
QED

(* ---- Translation ---- *)

val r = translate pow2_def;
val r = translate shl_def;
val r = translate shr_def;
val r = translate sar_def;
val r = translate iquot_def;
val r = translate irem_def;
val r = register_type ``:trap``;
val r = register_type ``:status``;
val r = register_type ``:prog``;
val r = register_type ``:state``;
val r = register_type ``:alu``;
val r = register_type ``:ext``;
val r = register_type ``:width``;
val r = register_type ``:fbin``;
val r = register_type ``:fcmp``;
val r = register_type ``:fun1``;
val r = register_type ``:lane``;
val r = register_type ``:viop``;
val r = register_type ``:flane``;
val r = register_type ``:vfop``;
val r = register_type ``:vbop``;
val r = register_type ``:vmop``;
val r = register_type ``:instr``;
val r = register_type ``:floatops``;
val r = register_type ``:'w hosts``;
val r = translate (machineTheory.alu_of_opcode_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.is_reg_def |> REWRITE_RULE word_rw);
val r = translate npow_def;
val r = translate upto_def;
val r = translate (machineTheory.lane_of_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.lane_code_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.lane_bytes_def |> REWRITE_RULE word_rw);
val r = translate (lanes_thm |> REWRITE_RULE word_rw);
val r = translate (machineTheory.viop_of_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.viop_code_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.flane_of_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.flane_code_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vfop_of_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vfop_code_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vbop_of_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vbop_code_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vmop_of_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vmop_code_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vint_ok_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vflt_ok_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vmov_ok_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vdecode_def |> REWRITE_RULE [imm_byte_thm] |> REWRITE_RULE word_rw);
val r = translate (machineTheory.decode_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.module_on_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.imm_of_bytes_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.fetch_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.opcode_cost_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.alu_opcode_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.encode_op_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.cost_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.width_bytes_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.load_le_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.byte_of_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.mem_write_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.read_bytes_def |> REWRITE_RULE word_rw);
val r = translate el0_def;
val r = translate write_bytes_thm;
val r = translate (machineTheory.in_bounds_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.set_reg_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.goto_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.checked_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.alu_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.ext_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.fbin_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.f_low63_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.f_is_nan_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.f_key_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.fcmp_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.f_to_long_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.fun1_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vget_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vset_def |> REWRITE_RULE word_rw);
val r = translate (vfold_def |> REWRITE_RULE word_rw);
val r = translate (vlanes_thm |> REWRITE_RULE word_rw);
val r = translate (machineTheory.lane_signed_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.mask_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vint_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.flane_lane_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vflt64_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vflt_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vbit_eval_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.vresult_def |> REWRITE_RULE word_rw);
val r = translate (machineTheory.step_cost_def |> REWRITE_RULE word_rw);

(* ---- Every translator precondition is proved, so the translated machine's correctness theorem holds unconditionally ---- *)

Theorem pow2_nonzero[local]:
  !n. pow2 n <> 0
Proof
  rw[GSYM pow2_thm]
QED

(* Only used inside prove_side, which checks the definition exists first; the tactic is built before that check. *)
fun side name = fetch "-" (name ^ "_side_def") handle HOL_ERR _ => TRUTH;

(* Proves a precondition always holds and records it, or does nothing if the translator created none. A failed proof stops the build. *)
val proved = ref ([] : thm list);
fun prove_side name q tac =
  case total (fetch "-") (name ^ "_side_def") of
    NONE => ()
  | SOME _ => let val th = Q.prove (q, tac) in proved := th :: !proved; ignore (update_precondition th) end;
fun known () = !proved;

val _ = prove_side "f_low63" `!x. f_low63_side x <=> T` (rw[side "f_low63", pow2_nonzero] >> simp (known ()));
val _ = prove_side "f_is_nan" `!x. f_is_nan_side x <=> T` (rw[side "f_is_nan"] >> simp (known ()));
val _ = prove_side "f_key" `!x. f_key_side x <=> T` (rw[side "f_key"] >> simp (known ()));
val _ = prove_side "f_to_long" `!x. f_to_long_side x <=> T` (rw[side "f_to_long", pow2_nonzero] >> simp (known ()));
val _ = prove_side "fun1_eval" `!fo f x. fun1_eval_side fo f x <=> T` (rw[side "fun1_eval"] >> simp (known ()));
val _ = prove_side "fcmp_eval" `!f x y. fcmp_eval_side f x y <=> T` (rw[side "fcmp_eval"] >> simp (known ()));
val _ = prove_side "alu_eval" `!f x y. alu_eval_side f x y <=> T` (rw[side "alu_eval", pow2_nonzero] >> simp (known ()));

(* The v128 module divides only by lane widths and powers of 4 and 256. *)
Theorem npow_nonzero[local]:
  !b k. 0 < b ==> npow b k <> 0
Proof
  rw[npow_thm]
QED

val v_rw = [npow_nonzero, lanes_def, lane_bytes_def];
fun vside name q = prove_side name q (rpt gen_tac >> rw[side name] >> simp (v_rw @ known ()) >>
  TRY (Cases_on `ln` >> simp (v_rw @ known ())));
val _ = vside "lanes" `!ln. lanes_side ln <=> T`;
val _ = vside "vint_ok" `!f ln a b c n. vint_ok_side f ln a b c n <=> T`;
val _ = vside "vmov_ok" `!f ln a b c n. vmov_ok_side f ln a b c n <=> T`;
val _ = vside "vdecode" `!op a b c imm. vdecode_side op a b c imm <=> T`;
val _ = vside "decode" `!op a b c imm. decode_side op a b c imm <=> T`;
val _ = vside "vlanes" `!ln f v. vlanes_side ln f v <=> T`;
val _ = vside "vint_eval" `!f ln n x y. vint_eval_side f ln n x y <=> T`;
val _ = vside "vflt64" `!fo f x y. vflt64_side fo f x y <=> T`;
val _ = prove_side "vflt_eval" `!fo f fl x y. vflt_eval_side fo f fl x y <=> T`
          (rpt gen_tac >> Cases_on `fl` >> simp (side "vflt_eval" :: known ()));
val _ = vside "vbit_eval" `!f d x y. vbit_eval_side f d x y <=> T`;
val _ = vside "vresult" `!fo r v i. vresult_side fo r v i <=> T`;

(* quot and rem need a non-zero divisor, and divs and rems only reach them past the test for one. *)
Theorem iquot_side_nonzero[local]:
  !x y. y <> 0 ==> iquot_side x y
Proof
  rw[side "iquot"] >> intLib.ARITH_TAC
QED

val r = translate (exec_x_def |> REWRITE_RULE word_rw);
val _ = prove_side "exec_x" `!fo host p s w i. exec_x_side fo host p s w i <=> T`
          (rw[side "exec_x", side "irem"] >> simp (known ()) >> irule iquot_side_nonzero >> gvs[integer_wordTheory.w2i_eq_0]);
val r = translate (machineTheory.step_def |> REWRITE_RULE [exec_x_thm] |> REWRITE_RULE word_rw);
val _ = prove_side "step" `!fo host p s w. step_side fo host p s w <=> T` (rw[side "step"] >> simp (known ()));
val r = translate (machineTheory.sys_step_def |> REWRITE_RULE word_rw);
val _ = prove_side "sys_step" `!fo host progs ss w i. sys_step_side fo host progs ss w i <=> T` (rw[side "sys_step"] >> simp (known ()));

(* ---- The test harness: not specification, checked only by agreeing with the other implementations ---- *)

(* The machine's float functions, all eight of them, proved equal to floatSpec's ieee_ops below. The five CakeML has are its own floats,
   whose semantics is these same machine_ieee functions. The three conversions it lacks are floatOps' word-level versions of float.pnk,
   each proved there to compute ieee_ops. *)
Definition test_fo_def:
  test_fo = <| f_add := ieee_ops.f_add ; f_sub := ieee_ops.f_sub ; f_mul := ieee_ops.f_mul ; f_div := ieee_ops.f_div ;
               f_sqrt := ieee_ops.f_sqrt ; f_of_long := fitof_w ; f_to_single := ftos_w ; f_of_single := stof_w |>
End

Theorem test_fo_ieee:
  test_fo = ieee_ops
Proof
  simp[test_fo_def, machineTheory.floatops_component_equality, FUN_EQ_THM, fitof_w_correct, ftos_w_correct, stof_w_correct]
QED

val fp_rw = [ieee_ops_def, fp64_add_def, fp64_sub_def, fp64_mul_def, fp64_div_def, fp64_sqrt_def, combinTheory.o_THM,
             GSYM ml_translatorTheory.float64_add_thm, GSYM ml_translatorTheory.float64_sub_thm,
             GSYM ml_translatorTheory.float64_mul_thm, GSYM ml_translatorTheory.float64_div_thm,
             GSYM ml_translatorTheory.float64_sqrt_thm];

(* The conversions shift by amounts computed at run time, which may be 64 or more, where the shift gives zero: shl and shr would count
   that far. *)
Definition lsl_b_def:
  lsl_b (x:word64) n = if 64 <= n then 0w else shl x n
End

Definition lsr_b_def:
  lsr_b (x:word64) n = if 64 <= n then 0w else shr x n
End

Theorem lsl_b_thm:
  lsl_b x n = x << n
Proof
  rw[lsl_b_def, shl_thm] >> `x << n = 0w` by (irule wordsTheory.LSL_LIMIT >> simp[]) >> simp[]
QED

Theorem lsr_b_thm:
  lsr_b x n = x >>> n
Proof
  rw[lsr_b_def, shr_thm] >> `x >>> n = 0w` by (irule wordsTheory.LSR_LIMIT >> simp[]) >> simp[]
QED

val float_rw = [GSYM lsl_b_thm, GSYM lsr_b_thm, wordsTheory.WORD_LO, wordsTheory.WORD_LS];
fun ftrans th = translate (th |> REWRITE_RULE float_rw |> REWRITE_RULE word_rw);

(* List functions for the harness, so that it depends on nothing the translator has not seen. *)
Definition zeros_def:
  zeros 0 = ([]:word8 list) /\ zeros (SUC n) = 0w :: zeros n
End

Definition take0_def:
  take0 0 (l:word8 list) = [] /\ take0 (SUC n) [] = [] /\ take0 (SUC n) (x :: xs) = x :: take0 n xs
End

Definition bump_def:
  bump ([]:word8 list) = [] /\ bump (b :: bs) = (b + 1w) :: bump bs
End

Definition gen_acc_def:
  gen_acc (f:num -> 'a) 0 acc = acc /\ gen_acc f (SUC n) acc = gen_acc f n (f n :: acc)
End

Definition gen_def:
  gen f n = gen_acc f n []
End

(* The test hosts of tests/harness.h and ref/main.ml. The world is a counter. Capability 7 lies, returning one byte too many. *)
Definition test_hosts_def:
  test_hosts : word64 hosts =
    <| h_word := (\cap a0 a1 w. (a0 + n2w (3 * w2n a1) + w + n2w cap, w + 1w)) ;
       h_bytes := (\cap arg input lim w.
          ((arg + n2w (3 * LENGTH input) + w + n2w cap,
            if cap = 7 then zeros (lim + 1) else bump (take0 lim input)), w + 1w)) |>
End

Definition make_prog_def:
  make_prog (code:word8 list) (mem_size:num) (mask:word64) (mods:word64) =
    let cv = Vector code in
    <| code_byte := (\i. if i < length cv then sub cv i else 0w) ;
       code_len := LENGTH code DIV 8 ; mem_size := mem_size ;
       granted := (\c. c < 64 /\ shr mask c && 1w = 1w) ;
       io_cap := 32 ; modules := mods |>
End

Definition init_state_def:
  init_state fuel = <| regs := (\r. 0w) ; vregs := (\r j. 0w) ; mem := (\x. 0w) ; pc := 0 ; fuel := fuel ; stat := Running |>
End

(* regs and mem are closures that grow with every write, so reads slow down with the length of a run. These replace them with vectors
   holding the same values, as ref/main.ml does. *)
Definition flatten_regs_def:
  flatten_regs s = let v = Vector (gen s.regs 16) in s with regs := (\r. if r < 16 then sub v r else 0w)
End

Definition flatten_mem_def:
  flatten_mem size s = let v = Vector (gen s.mem size) in s with mem := (\x. if x < size then sub v x else 0w)
End

Definition go_def:
  go p size 0 (n:num) s (w:word64) = (s, w) /\
  go p size (SUC k) n s w =
    if s.stat <> Running then (s, w)
    else
      let (s1, w1) = step test_fo test_hosts p s w ;
          s2 = flatten_regs s1 ;
          s3 = (if 0 < size /\ n MOD 128 = 127 then flatten_mem size s2 else s2) in
      go p size k (n + 1) s3 w1
End

Definition status_code_def:
  status_code Running = (0n, 0w:word64) /\ status_code (Halted c) = (1, c) /\
  status_code (Trapped BadPc) = (2, 0w) /\ status_code (Trapped Illegal) = (3, 0w) /\
  status_code (Trapped MemFault) = (4, 0w) /\ status_code (Trapped DivZero) = (5, 0w) /\
  status_code (Trapped BadCap) = (6, 0w) /\ status_code OutOfFuel = (7, 0w) /\
  status_code (Trapped IoTooLarge) = (8, 0w) /\ status_code (Trapped HostFault) = (9, 0w)
End

Definition fnv_def:
  fnv (h:word64) [] = h /\ fnv h ((b:word8) :: bs) = fnv (n2w (w2n (h ?? w2w b) * 1099511628211)) bs
End

(* Total, so that the translator needs no condition on the input: a character that is not a digit counts as 0. *)
Definition digit_def:
  digit c = if ORD c < 48 then 0n else ORD c - 48
End

Definition parse_num_acc_def:
  parse_num_acc n [] = n /\ parse_num_acc n (c :: cs) = parse_num_acc (10 * n + digit c) cs
End

Definition parse_num_def:
  parse_num cs = parse_num_acc 0 cs
End

Definition hex_val_def:
  hex_val c = if ORD c < 48 then 0n else if ORD c < 58 then ORD c - 48 else if ORD c < 65 then 0
              else if ORD c < 71 then ORD c - 55 else if ORD c < 97 then 0 else ORD c - 87
End

Definition parse_hex_def:
  parse_hex (c1 :: c2 :: rest) = (n2w (16 * hex_val c1 + hex_val c2) : word8) :: parse_hex rest /\
  parse_hex _ = []
End

Definition regs_text_def:
  regs_text (r:num -> word64) 0 = [] /\
  regs_text r (SUC n) = regs_text r n ++ [strlit " "; num_to_str (w2n (r n))]
End

Definition run_line_def:
  run_line (l:mlstring) =
    case tokens (\c. c = #" " \/ c = #"\n") l of
    | [ms; fu; ma; mo; hx] =>
        let mem_size = parse_num (explode ms) ; fuel = parse_num (explode fu) ;
            mask = n2w (parse_num (explode ma)) ; mods = n2w (parse_num (explode mo)) ;
            code = parse_hex (explode hx) ;
            sparse = (16777216 < mem_size) ; size = (if sparse then 0 else mem_size) ;
            p = make_prog code mem_size mask mods ;
            (s, w) = go p size (fuel + 2) 0 (init_state fuel) 0w ;
            (st, halt) = status_code s.stat ;
            hash = (if sparse then 0w else fnv 0xcbf29ce484222325w (gen s.mem size)) in
        concat ([num_to_str st; strlit " "; num_to_str (w2n halt); strlit " "; num_to_str s.pc; strlit " ";
                 num_to_str s.fuel; strlit " "; num_to_str (w2n w)] ++ regs_text s.regs 16 ++
                [strlit " "; num_to_str (w2n hash); strlit "\n"])
    | _ => strlit "bad line\n"
End

val r = translate zeros_def;
val r = translate take0_def;
val r = translate bump_def;
val r = translate gen_acc_def;
val r = translate gen_def;
val r = translate canon64_def;
val r = translate lsl_b_def;
val r = translate lsr_b_def;
val r = ftrans top_w_def;
val r = ftrans rnd_w_def;
val r = ftrans mant_w_def;
val r = ftrans expo_w_def;
val r = ftrans fitof_w_def;
val r = ftrans ftos_w_def;
val r = ftrans stof_w_def;
val r = translate (test_fo_def |> SIMP_RULE (srw_ss()) fp_rw);
val r = translate test_hosts_def;
val r = translate make_prog_def;
val r = translate init_state_def;
val r = translate flatten_regs_def;
val r = translate flatten_mem_def;
Theorem gen_acc_length[local]:
  !n f acc. LENGTH (gen_acc f n acc) = n + LENGTH acc
Proof
  Induct >> rw[gen_acc_def]
QED

Theorem gen_length[local]:
  LENGTH (gen f n) = n
Proof
  rw[gen_def, gen_acc_length]
QED

val _ = prove_side "flatten_regs" `!s. flatten_regs_side s <=> T` (rw[side "flatten_regs", regexp_compilerTheory.length_def, gen_length] >> simp (known ()));
val _ = prove_side "flatten_mem" `!n s. flatten_mem_side n s <=> T` (rw[side "flatten_mem", regexp_compilerTheory.length_def, gen_length] >> simp (known ()));
val r = translate go_def;
val _ = prove_side "go" `!p size k n s w. go_side p size k n s w <=> T`
          (Induct_on `k` >> rw[Once (side "go")] >> simp (known ()) >> rpt (pairarg_tac >> gvs[]) >> simp (known ()));
val r = translate status_code_def;
val r = translate fnv_def;
val r = translate digit_def;
val r = translate parse_num_acc_def;
val _ = prove_side "digit" `!c. digit_side c <=> T` (rw[side "digit"] >> simp (known ()));
val _ = prove_side "parse_num_acc" `!n cs. parse_num_acc_side n cs <=> T` (Induct_on `cs` >> rw[Once (side "parse_num_acc")] >> simp (known ()));
val r = translate parse_num_def;
val _ = prove_side "parse_num" `!cs. parse_num_side cs <=> T` (rw[side "parse_num"] >> simp (known ()));
val r = translate hex_val_def;
val _ = prove_side "hex_val" `!c. hex_val_side c <=> T` (rw[side "hex_val"] >> simp (known ()));
val r = translate parse_hex_def;
val _ = prove_side "parse_hex" `!cs. parse_hex_side cs <=> T` (ho_match_mp_tac parse_hex_ind >> rw[] >> rw[Once (side "parse_hex")] >> simp (known ()));
val r = translate regs_text_def;
val r = translate run_line_def;
val _ = prove_side "run_line" `!l. run_line_side l <=> T` (rw[side "run_line"] >> simp (known ()));

(* ---- Several instances: tests/system.py's lines, "schedule;instance;instance...", each instance as above, run by sys_run ---- *)

Definition parse_inst_def:
  parse_inst (t:mlstring) =
    case tokens (\c. c = #" " \/ c = #"\n") t of
    | [ms; fu; ma; mo; hx] => SOME (parse_num (explode ms), parse_num (explode fu), (n2w (parse_num (explode ma)) : word64),
                                    (n2w (parse_num (explode mo)) : word64), parse_hex (explode hx))
    | _ => NONE
End

Definition parse_insts_def:
  parse_insts [] = SOME [] /\
  parse_insts (t :: ts) =
    case parse_inst t of NONE => NONE | SOME x => (case parse_insts ts of NONE => NONE | SOME xs => SOME (x :: xs))
End

Definition inst_prog_def:
  inst_prog ((m:num), (fu:num), (ma:word64), (mo:word64), (code:word8 list)) = make_prog code m ma mo
End

Definition inst_state_def:
  inst_state ((m:num), (fu:num), (ma:word64), (mo:word64), (code:word8 list)) = init_state fu
End

Definition inst_size_def:
  inst_size ((m:num), (fu:num), (ma:word64), (mo:word64), (code:word8 list)) = m
End

(* Every instance's registers and memory as vectors, as flatten_regs and flatten_mem do for one. *)
Definition flatten_sys_def:
  flatten_sys (mv:num vector) (ss:num -> state) =
    let v = Vector (gen (\j. flatten_mem (if j < length mv then sub mv j else 0) (flatten_regs (ss j))) (length mv)) in
    (\j. if j < length v then sub v j else ss j)
End

Definition takes_def:
  takes 0 (l:num list) = [] /\ takes (SUC n) [] = [] /\ takes (SUC n) (x :: xs) = x :: takes n xs
End

Definition drops_def:
  drops 0 (l:num list) = l /\ drops (SUC n) [] = [] /\ drops (SUC n) (x :: xs) = drops n xs
End

(* sys_run on the schedule 64 entries at a time, flattening every instance in between. *)
Definition sys_go_def:
  sys_go progs mv 0 sched ss (w:word64) = (ss, w) /\
  sys_go progs mv (SUC k) sched ss w =
    if NULL sched then (ss, w) else
    let (ss1, w1) = sys_run test_fo test_hosts progs (takes 64 sched) ss w in
    sys_go progs mv k (drops 64 sched) (flatten_sys mv ss1) w1
End

Definition state_text_def:
  state_text size (s:state) =
    let (st, halt) = status_code s.stat in
    [num_to_str st; strlit " "; num_to_str (w2n halt); strlit " "; num_to_str s.pc; strlit " "; num_to_str s.fuel] ++
    regs_text s.regs 16 ++ [strlit " "; num_to_str (w2n (fnv 0xcbf29ce484222325w (gen s.mem size))); strlit "\n"]
End

Definition sys_text_def:
  sys_text mv ss 0 acc = acc /\
  sys_text mv ss (SUC j) acc = sys_text mv ss j (state_text (if j < length mv then sub mv j else 0) (ss j) ++ acc)
End

Definition sys_line_def:
  sys_line (l:mlstring) =
    case tokens (\c. c = #";" \/ c = #"\n") l of
    | [] => strlit "bad line\n"
    | sc :: ts =>
       (case parse_insts ts of
        | NONE => strlit "bad line\n"
        | SOME insts =>
            let sched = MAP (\t. parse_num (explode t)) (tokens (\c. c = #",") sc) ;
                pv = Vector (MAP inst_prog insts) ; mv = Vector (MAP inst_size insts) ; sv = Vector (MAP inst_state insts) ;
                progs = (\j. if j < length pv then sub pv j else make_prog [] 0 0w 0w) ;
                ss0 = flatten_sys mv (\j. if j < length sv then sub sv j else init_state 0) ;
                (ss, w) = sys_go progs mv (LENGTH sched) sched ss0 0w in
            concat (sys_text mv ss (LENGTH insts) [num_to_str (w2n w); strlit "\n"]))
End

(* ---- Files: fileScript's parse, grant_ok and load ---- *)

Theorem byte_at_thm:
  byte_at f i = if i < LENGTH f then el0 i f else 0w
Proof
  rw[fileTheory.byte_at_def, el0_thm]
QED

(* caps_sorted's c - 1, where the translator wants to see it cannot go below zero. *)
Theorem caps_sorted_thm:
  caps_sorted f c = sorted_from f 0 (if c = 0 then 0 else c - 1)
Proof
  rw[fileTheory.caps_sorted_def]
QED

Definition memn_def:
  memn (c:num) [] = F /\ memn c (x :: xs) = (c = x \/ memn c xs)
End

Theorem memn_thm:
  !l. memn c l <=> MEM c l
Proof
  Induct >> rw[memn_def]
QED

Definition error_code_def:
  error_code Truncated = 1n /\ error_code BadMagic = 2 /\ error_code BadVersion = 3 /\ error_code TooLarge = 4 /\
  error_code BadData = 5 /\ error_code BadLength = 6 /\ error_code BadCaps = 7 /\ error_code BadModules = 9
End

Definition hex_digit_def:
  hex_digit (n:num) = if n < 10 then CHR (48 + n) else if n < 16 then CHR (87 + n) else #"?"
End

Definition byte_hex_def:
  byte_hex (b:word8) = implode [hex_digit (w2n b DIV 16); hex_digit (w2n b MOD 16)]
End

(* The loaded memory in hex, and for each capability the host was asked about whether the file requests it. *)
Definition mem_hex_def:
  mem_hex f i 0 acc = acc /\ mem_hex f i (SUC n) acc = mem_hex f i n (byte_hex (load_mem f i n) :: acc)
End

Definition req_text_def:
  req_text f i 0 acc = acc /\
  req_text f i (SUC n) acc = req_text f i n ((if requested f i n then strlit "01" else strlit "00") :: acc)
End

Definition nums_text_def:
  nums_text [] = [] /\ nums_text (n :: ns) = strlit " " :: num_to_str n :: nums_text ns
End

Definition parse_limits_def:
  parse_limits mc mm mi mk ao =
    <| max_code := parse_num (explode mc) ; max_mem := parse_num (explode mm) ; max_io := parse_num (explode mi) ;
       max_caps := parse_num (explode mk) ; allow_modules := n2w (parse_num (explode ao)) |>
End

(* tests/file.py's lines, "max_code max_mem max_io max_caps allow_modules allow_hex file_hex": what parse makes of the file, then
   the grant and the memory it loads. *)
Definition file_line_def:
  file_line (l:mlstring) =
    case tokens (\c. c = #" " \/ c = #"\n") l of
    | [mc; mm; mi; mk; ao; ah; fh] =>
        let allow = parse_hex (explode ah) ; f = parse_hex (explode fh) in
        (case parse (parse_limits mc mm mi mk ao) f of
         | Rejected e => concat [num_to_str (error_code e); strlit "\n"]
         | Accepted i =>
             concat ([strlit "0"] ++
                     nums_text [i.i_code_len; i.i_mem_size; i.i_io_cap; i.i_cap_count; i.i_data_len; code_off i; data_off i;
                                w2n i.i_modules] ++
                     (if grant_ok allow f i then
                        strlit " 0 " :: (if NULL allow then [strlit "-"] else req_text f i (LENGTH allow) [])
                      else [strlit " 8 -"]) ++
                     [strlit " "] ++ (if i.i_mem_size = 0 then [strlit "-"] else mem_hex f i i.i_mem_size []) ++ [strlit "\n"]))
    | _ => strlit "bad line\n"
End

(* loaded_prog with the file as a vector and the capabilities read once: equal to it, as run_prog_thm says. *)
Definition run_prog_def:
  run_prog (fv:word8 vector) (f:word8 list) i =
    let cs = caps_from f 0 i.i_cap_count ; off = code_off i in
    <| code_byte := (\x. if off + x < length fv then sub fv (off + x) else 0w) ; code_len := i.i_code_len ;
       mem_size := i.i_mem_size ; granted := (\c. memn c cs) ; io_cap := i.i_io_cap ; modules := i.i_modules |>
End

Theorem run_prog_thm:
  run_prog (Vector f) f i = loaded_prog f i
Proof
  rw[run_prog_def, fileTheory.loaded_prog_def, fileTheory.requested_def, fileTheory.byte_at_def, FUN_EQ_THM, memn_thm,
     mlvectorTheory.sub_def, mlvectorTheory.length_def, machineTheory.prog_component_equality]
QED

(* hol/vm/test/files.py's lines, "fuel" and then file.py's: the file loaded and run to the end, printed as the retired C file_ref
   printed it: "1 error 0 0 0" for a refused file, else "0 status halt pc world", the registers and a hash of memory. *)
Definition load_line_def:
  load_line (l:mlstring) =
    case tokens (\c. c = #" " \/ c = #"\n") l of
    | [fu; mc; mm; mi; mk; ao; ah; fh] =>
        let allow = parse_hex (explode ah) ; f = parse_hex (explode fh) ; fuel = parse_num (explode fu) in
        (case parse (parse_limits mc mm mi mk ao) f of
         | Rejected e => concat [strlit "1 "; num_to_str (error_code e); strlit " 0 0 0\n"]
         | Accepted i =>
             if ~grant_ok allow f i then strlit "1 8 0 0 0\n" else
             let size = i.i_mem_size ;
                 (s, w) = go (run_prog (Vector f) f i) size (fuel + 2) 0 (flatten_mem size (loaded_state f i fuel)) 0w ;
                 (st, halt) = status_code s.stat in
             concat ([strlit "0 "; num_to_str st; strlit " "; num_to_str (w2n halt); strlit " "; num_to_str s.pc; strlit " ";
                      num_to_str (w2n w)] ++ regs_text s.regs 16 ++
                     [strlit " "; num_to_str (w2n (fnv 0xcbf29ce484222325w (gen s.mem size))); strlit "\n"]))
    | _ => strlit "bad line\n"
End

val r = translate parse_inst_def;
val _ = prove_side "parse_inst" `!t. parse_inst_side t <=> T` (rw[side "parse_inst"] >> simp (known ()));
val r = translate parse_insts_def;
val _ = prove_side "parse_insts" `!ts. parse_insts_side ts <=> T` (Induct >> rw[Once (side "parse_insts")] >> simp (known ()));
val r = translate inst_prog_def;
val r = translate inst_state_def;
val r = translate inst_size_def;
val r = translate flatten_sys_def;
val _ = prove_side "flatten_sys" `!mv ss. flatten_sys_side mv ss <=> T`
          (rw[side "flatten_sys", regexp_compilerTheory.length_def, gen_length] >> simp (known ()));
val r = translate (machineTheory.sys_run_def |> REWRITE_RULE word_rw);
val _ = prove_side "sys_run" `!fo host progs sched ss w. sys_run_side fo host progs sched ss w <=> T`
          (Induct_on `sched` >> rw[Once (side "sys_run")] >> simp (known ()) >> rpt (pairarg_tac >> gvs[]) >> simp (known ()));
val r = translate takes_def;
val r = translate drops_def;
val r = translate sys_go_def;
val _ = prove_side "sys_go" `!progs mv k sched ss w. sys_go_side progs mv k sched ss w <=> T`
          (Induct_on `k` >> rw[Once (side "sys_go")] >> simp (known ()) >> rpt (pairarg_tac >> gvs[]) >> simp (known ()));
val r = translate state_text_def;
val r = translate sys_text_def;
val _ = prove_side "sys_text" `!mv ss j acc. sys_text_side mv ss j acc <=> T`
          (Induct_on `j` >> rw[Once (side "sys_text")] >> simp (known ()));
val r = translate sys_line_def;
val _ = prove_side "sys_line" `!l. sys_line_side l <=> T` (rw[side "sys_line"] >> simp (known ()));

val file_rw = [byte_at_thm, GSYM memn_thm];
val r = translate fileTheory.header_bytes_def;
val r = translate fileTheory.magic_def;
val r = translate fileTheory.version_def;
val r = translate byte_at_thm;
val _ = prove_side "byte_at" `!f i. byte_at_side f i <=> T` (rw[side "byte_at"] >> simp (known ()));
val r = translate memn_def;
fun ftr th = translate (th |> REWRITE_RULE file_rw |> REWRITE_RULE word_rw);
val r = ftr fileTheory.le32_def;
val r = ftr fileTheory.le64_def;
val r = ftr fileTheory.cap_at_def;
val r = ftr fileTheory.caps_from_def;
val r = ftr fileTheory.sorted_from_def;
val r = ftr caps_sorted_thm;
val _ = prove_side "caps_sorted" `!f c. caps_sorted_side f c <=> T` (rw[side "caps_sorted"] >> simp (known ()));
val r = register_type ``:limits``;
val r = register_type ``:image``;
val r = register_type ``:file_error``;
val r = register_type ``:parsed``;
val r = ftr fileTheory.parse_def;
val _ = prove_side "parse" `!l f. parse_side l f <=> T`
          (rw[side "parse"] >> gvs[arithmeticTheory.NOT_LESS, arithmeticTheory.X_LE_DIV] >> simp (known ()));
val r = ftr fileTheory.code_off_def;
val r = ftr fileTheory.data_off_def;
val r = ftr fileTheory.requested_def;
val r = ftr fileTheory.allowed_def;
val r = ftr fileTheory.grant_ok_def;
val r = ftr fileTheory.load_mem_def;
val r = ftr fileTheory.loaded_state_def;
val r = translate error_code_def;
val r = translate hex_digit_def;
val _ = prove_side "hex_digit" `!n. hex_digit_side n <=> T` (rw[side "hex_digit"] >> simp (known ()));
val r = translate byte_hex_def;
val _ = prove_side "byte_hex" `!b. byte_hex_side b <=> T` (rw[side "byte_hex"] >> simp (known ()));
val r = translate mem_hex_def;
val _ = prove_side "mem_hex" `!f i n acc. mem_hex_side f i n acc <=> T` (Induct_on `n` >> rw[Once (side "mem_hex")] >> simp (known ()));
val r = translate req_text_def;
val _ = prove_side "req_text" `!f i n acc. req_text_side f i n acc <=> T` (Induct_on `n` >> rw[Once (side "req_text")] >> simp (known ()));
val r = translate nums_text_def;
val r = translate parse_limits_def;
val _ = prove_side "parse_limits" `!mc mm mi mk ao. parse_limits_side mc mm mi mk ao <=> T` (rw[side "parse_limits"] >> simp (known ()));
val r = translate file_line_def;
val _ = prove_side "file_line" `!l. file_line_side l <=> T` (rw[side "file_line"] >> simp (known ()));
val r = translate run_prog_def;
val r = translate load_line_def;
val _ = prove_side "load_line" `!l. load_line_side l <=> T` (rw[side "load_line"] >> simp (known ()));

(* Stops the build if a mode's certificate still holds only under a precondition: nothing the program runs may be conditional. *)
val _ = List.app (fn name =>
          let val v = concl (fetch "-" (name ^ "_v_thm"))
              val sides = find_terms (fn t => is_const t andalso String.isSuffix "_side" (fst (dest_const t))) v
          in if null sides then print (name ^ " is translated with no precondition\n")
             else raise Fail (name ^ " still has preconditions: " ^ String.concatWith ", " (map (fst o dest_const) sides)) end)
        ["run_line", "sys_line", "file_line", "load_line"];

(* No flag: run_line. --sys: sys_line. --file: file_line. --load: load_line. *)
val main = process_topdecs `
  fun loop f is =
    case TextIO.inputLine is of
      None => ()
    | Some l => (TextIO.print (f l); loop f is);
  fun main u =
    let val args = CommandLine.arguments ()
        val f = if args = ["--sys"] then sys_line else if args = ["--file"] then file_line
                else if args = ["--load"] then load_line else run_line
    in loop f (TextIO.openStdIn ()) end;`;
val _ = append_prog main;

val call = process_topdecs `val _ = main ();`;
val whole = rhs (concl (EVAL (listSyntax.mk_append (get_prog (get_ml_prog_state ()), call))));
val text = rhs (concl (EVAL ``print_sexp (listsexp (MAP decsexp ^whole))``));
val out = TextIO.openOut "nfhol_ref.sexp";
val _ = TextIO.output (out, stringSyntax.fromHOLstring text);
val _ = TextIO.closeOut out;
