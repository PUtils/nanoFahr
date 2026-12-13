(* Backend B, NTL to Arm64 (docs/design/translator.md): what each Arm64 instruction the backend uses does, as HOL4's L3 model of
   Armv8-A (examples/l3-machine-code/arm8) has it, for any registers but 31.

   Each lemma is one instruction, given by its abstract syntax and placed by its encoding (the model's own Encode) at the pc:
   NextStateARM8 takes it to the state the lemma names. arm8_stepLib does the work, from the instruction's bits with the register
   fields left as variables; register 31 is the zero register or the stack pointer, which the backend never uses, so its cases are
   left out. *)
Theory a64Step
Ancestors
  arm8_step
Libs
  wordsLib blastLib arm8_stepLib

(* ---- Where an instruction sits, and the state it can run in ---- *)

(* The four bytes of w at a, little-endian. *)
Definition word_at_def:
  word_at (m : word64 -> word8) a (w : word32) <=>
    m a = (7 >< 0) w /\ m (a + 1w) = (15 >< 8) w /\ m (a + 2w) = (23 >< 16) w /\ m (a + 3w) = (31 >< 24) w
End

(* What every step lemma asks of the state: user mode, little-endian, no exception pending, the pc on an instruction, and no
   alignment check on loads and stores (SCTLR_EL1.A), as macOS and Linux run user programs. *)
Definition a64_ok_def:
  a64_ok (ms : arm8_state) <=>
    aligned 2 ms.PC /\ ms.exception = NoException /\ ms.PSTATE.EL = 0w /\ ~ms.SCTLR_EL1.E0E /\ ~ms.SCTLR_EL1.A
End

(* A branch's target must be an address that tagging leaves as it is: with tagging on, which is the system's choice (TCR_EL1.TBI0 and
   TBI1), the processor writes over a target's top byte, according to bit 55. Any user-space address is far below 2^55. *)
Definition low_def:
  low (t : word64) <=> t <+ 0x80000000000000w
End

(* An instruction's encoding; one the model cannot encode is 0w, which decodes to nothing the backend uses. *)
Definition enc_def:
  enc i = case Encode i of ARM8 w => w | BadCode _ => 0w
End

(* The state after an instruction that writes register d and moves on. *)
Definition set_x_def:
  set_x (ms : arm8_state) (d : word5) (v : word64) = ms with <| PC := ms.PC + 4w ; REG := (d =+ v) ms.REG ; branch_hint := NONE |>
End

(* ---- The machinery ---- *)

(* What a branch's 19- or 26-bit field stands for: a distance in instructions, in bytes. *)
Definition off19_def:
  off19 (d : 19 word) : word64 = sw2sw ((d @@ (0w:word2)) : 21 word)
End

Definition off26_def:
  off26 (d : 26 word) : word64 = sw2sw ((d @@ (0w:word2)) : 28 word)
End

Theorem field_eqs:
  (!w : 19 word. (20 >< 2) (sw2sw ((w @@ (0w:word2)) : 21 word) : word64) = w) /\
  (!w : 26 word. (27 >< 2) (sw2sw ((w @@ (0w:word2)) : 28 word) : word64) = w) /\
  (!w : word12. (11 >< 0) (w2w w : word64) = w) /\
  (!w : word12. (w2w w : word64) && 0xFFFFFFFFFFFFF000w = 0w) /\
  (!w : word12. (11 >< 0) (((w2w w : word64) << 3) >>> 3) = w) /\
  (!w : 21 word. sw2sw (((((20 >< 2) (sw2sw w : word64)) : 19 word) @@ (((1 >< 0) (sw2sw w : word64)) : word2)) : 21 word) =
                 (sw2sw w : word64))
Proof
  rpt conj_tac >> BBLAST_TAC
QED

(* The masks the alignment tests use, as the model encodes and decodes them. *)
val () = computeLib.add_funs [arm8Theory.CountTrailing_def, arm8Theory.EncodeBitMaskAux_def, arm8Theory.EncodeBitMask_def,
  arm8Theory.DecodeBitMasks_def, arm8Theory.HighestSetBit_def, arm8Theory.Ones_def, arm8Theory.Replicate_def];
val masks = map EVAL [``EncodeBitMask (7w:word64)``, ``EncodeBitMask (3w:word64)``, ``EncodeBitMask (1w:word64)``];

val enc_rw = [arm8Theory.Encode_def, arm8Theory.e_data_def, arm8Theory.e_sf_def, arm8Theory.EncodeLogicalOp_def,
  arm8Theory.e_load_store_def, arm8Theory.e_LoadStoreRegister_def, arm8Theory.e_LoadStoreImmediate_def,
  arm8Theory.e_branch_def, arm8Theory.ShiftType2num_thm, arm8Theory.MemOp2num_thm, arm8Theory.ExtendType2num_thm,
  arm8Theory.LogicalOp2num_thm, arm8Theory.MoveWideOp2num_thm, arm8Theory.BranchType2num_thm, LET_THM, off19_def, off26_def,
  field_eqs] @ masks;

(* The masks of sxtb, sxth and sxtw. *)
Theorem sxt_masks:
  (DecodeBitMasks (v2w [T], 7w, 0w, F) = SOME (0xFFw : word64, 0xFFw : word64)) /\
  (DecodeBitMasks (v2w [T], 15w, 0w, F) = SOME (0xFFFFw : word64, 0xFFFFw : word64)) /\
  (DecodeBitMasks (v2w [T], 31w, 0w, F) = SOME (0xFFFFFFFFw : word64, 0xFFFFFFFFw : word64))
Proof
  EVAL_TAC
QED

val bool1 = rhs o concl o blastLib.BBLAST_CONV o fcpSyntax.mk_fcp_index;
fun bits w = List.tabulate (32, fn i => bool1 (w, numLib.term_of_int (31 - i)));
fun enc_thm ast = SIMP_CONV (srw_ss()) (sxt_masks :: enc_rw) (mk_comb (prim_mk_const {Thy = "arm8", Name = "Encode"}, ast));

(* ---- Loads, stores and branches, evaluated again ---- *)

(* arm8_stepLib evaluates these with the stack alignment check off and address tagging off. The check is made only when the base is
   the stack pointer, so with another base it does not matter, and tagging does not matter to a low target. So this evaluates them as
   arm8_stepLib does, with those two conditions instead. *)
Theorem branch_low[local]:
  s.PSTATE.EL = 0w ==> low target ==>
  BranchTo (target, branch_type) s = s with <| PC := target ; branch_hint := SOME branch_type |>
Proof
  rpt strip_tac >>
  `~target ' 55 /\ bit_field_insert 63 56 (0w : word8) target = target` by (fs [low_def] >> FULL_BBLAST_TAC) >>
  `~word_bit 55 target` by simp [wordsTheory.word_bit_def] >>
  simp [arm8Theory.BranchTo_def, arm8Theory.Hint_Branch_def]
QED

val st = ``s : arm8_state``;
local
  val state_fns = utilsLib.accessor_fns ``:arm8_state``
  val other_fns = [pairSyntax.fst_tm, pairSyntax.snd_tm, bitstringSyntax.v2w_tm, ``(h >< l) : 'a word -> 'b word``] @
                  utilsLib.update_fns ``:arm8_state``
  val cond_rand = utilsLib.mk_cond_rand_thms (other_fns @ state_fns)
in
  fun data_thms thms =
    thms @ [pairTheory.FST, pairTheory.SND, wordsTheory.w2w_id, cond_rand, boolTheory.COND_ID, optionTheory.NOT_SOME_NONE] @
    utilsLib.datatype_rewrites true "arm8" ["arm8_state", "MemOp", "LogicalOp", "MoveWideOp", "RevOp", "ShiftType", "BranchType"]
end
val DATA_CONV = REWRITE_CONV (data_thms []);
(* Loads and stores at any address. arm8_stepLib's ask for an aligned one; the model faults on an unaligned one only when SCTLR.A is
   set, or for an atomic or ordered access, and these are neither. *)
Theorem check_normal[local]:
  s.PSTATE.EL = 0w ==> ~s.SCTLR_EL1.A ==> CheckAlignment (address, n, AccType_NORMAL, iswrite) s = s
Proof
  rw [arm8Theory.CheckAlignment_def, arm8Theory.SCTLR_def, arm8Theory.TranslationRegime_def]
QED

fun mem_any thms tm = hd (utilsLib.STEP (data_thms, st) (thms @ [UNDISCH_ALL check_normal, arm8_stepTheory.BigEndian_rwt,
  state_transformerTheory.FOR_def, state_transformerTheory.BIND_DEF]) [] [] tm);
val load_thms = [arm8Theory.Mem_def, wordsTheory.WORD_ADD_0, listTheory.APPEND_NIL, bitstringTheory.v2w_w2v,
                 arm8_stepTheory.concat16, arm8_stepTheory.concat32, arm8_stepTheory.concat64];
val any_thms =
  map (fn (tm, def) => REWRITE_RULE [GSYM def] (mem_any load_thms tm))
    [(``Mem (address, 2, AccType_NORMAL) : arm8_state -> word16 # arm8_state``, arm8_stepTheory.mem_half_def),
     (``Mem (address, 4, AccType_NORMAL) : arm8_state -> word32 # arm8_state``, arm8_stepTheory.mem_word_def),
     (``Mem (address, 8, AccType_NORMAL) : arm8_state -> word64 # arm8_state``, arm8_stepTheory.mem_dword_def)] @
  map (mem_any [arm8Theory.write'Mem_def, arm8_stepTheory.fields])
      [``write'Mem (d : word16, address, 2, AccType_NORMAL)``, ``write'Mem (d : word32, address, 4, AccType_NORMAL)``,
       ``write'Mem (d : word64, address, 8, AccType_NORMAL)``];

val base_thms = any_thms @ [arm8_stepTheory.X_rwt, arm8_stepTheory.write'X_rwt, UNDISCH_ALL branch_low, wordsTheory.word_len_def,
                 arm8_stepTheory.mem1, arm8_stepTheory.mem2, arm8_stepTheory.mem4, arm8_stepTheory.mem8,
                 arm8_stepTheory.write'mem1, arm8_stepTheory.write'mem2, arm8_stepTheory.write'mem4,
                 arm8_stepTheory.write'mem8];
val _ = utilsLib.setStepConv (Conv.DEPTH_CONV wordsLib.SIZES_CONV);
fun EV l = utilsLib.STEP (data_thms, st) (l @ base_thms);

Theorem offset_lem[local]:
  !a : 'a word b c. (if b then a else a + c) = a + (if b then 0w else c)
Proof
  rw []
QED

val ls_cases = [[``n <> 31w : word5``, ``t <> 31w : word5``]];
val memops : (term HOLPP.quotation, term) Lib.subst list = [[`memop` |-> ``MemOp_LOAD``], [`memop` |-> ``MemOp_STORE``]];
fun sz i = mk_var ("sz", wordsSyntax.mk_int_word_type i);
val cond_test = ``ConditionTest (cond, ^st.PSTATE.N, ^st.PSTATE.Z, ^st.PSTATE.C, ^st.PSTATE.V)``;
val own_thms =
  List.concat (map (fn i =>
    EV [arm8Theory.dfn'LoadStoreImmediate_def, arm8Theory.LoadStoreSingle_def, offset_lem] ls_cases
       (map (fn l => (`wback` |-> boolSyntax.F) :: l) memops)
       ``dfn'LoadStoreImmediate (^(sz i), regsize_word, memop, acctype, signed, F, F, wback, postindex, unsigned_offset, offset, n, t)``)
    [64]) @
  List.concat (map (fn i =>
    EV [arm8Theory.dfn'LoadStoreRegister_def, arm8Theory.LoadStoreSingle_def, arm8Theory.ExtendReg_def, offset_lem] ls_cases memops
       ``dfn'LoadStoreRegister (^(sz i), regsize_word, memop, signed, m, extend_type, shift, n, t)``) [8, 16, 32, 64]) @
  EV [arm8Theory.dfn'BranchImmediate_def] [] [] ``dfn'BranchImmediate (offset, branch_type)`` @
  EV [arm8Theory.dfn'BranchRegister_def] [] [] ``dfn'BranchRegister (n, branch_type)`` @
  EV [arm8Theory.dfn'BranchConditional_def, arm8Theory.ConditionHolds_def] [[cond_test], [mk_neg cond_test]] []
     ``dfn'BranchConditional (offset, cond)`` @
  EV [arm8Theory.dfn'CompareAndBranch_def]
     [[``t <> 31w : word5``, ``w2w (s.REG t) = 0w : 'a word``], [``t <> 31w : word5``, ``w2w (s.REG t) <> 0w : 'a word``]] []
     ``dfn'CompareAndBranch (sf, iszero, offset, t)``;
val own_thms = map (utilsLib.FULL_CONV_RULE DATA_CONV o utilsLib.ALL_HYP_CONV_RULE (SIMP_CONV std_ss [wordsTheory.WORD_ADD_0])) own_thms;

(* The fetch of an instruction given by its bits. *)
val fetch_thm =
  utilsLib.STEP (data_thms, st) [arm8Theory.Fetch_def, arm8_stepTheory.mem_word_def, bitstringTheory.word_concat_v2w_rwt, arm8_stepTheory.mem4]
    [[``^st.MEM s.PC = ^(bitstringSyntax.mk_vec 8 0)``, ``^st.MEM (s.PC + 1w) = ^(bitstringSyntax.mk_vec 8 8)``,
      ``^st.MEM (s.PC + 2w) = ^(bitstringSyntax.mk_vec 8 16)``, ``^st.MEM (s.PC + 3w) = ^(bitstringSyntax.mk_vec 8 24)``]] [] ``Fetch``
  |> hd |> INST [st |-> ``^st with branch_hint := NONE``]
  |> SIMP_RULE (srw_ss() ++ boolSimps.LET_ss) [bitstringTheory.fixwidth_def]
  |> utilsLib.ALL_HYP_CONV_RULE DATA_CONV;

fun own_step v =
  let
    val thm1 = INST (fst (match_term (bitstringSyntax.mk_bstring 32 0) v)) fetch_thm
    val thm2 = arm8_stepLib.arm8_decode v
    val thm3 = arm8_stepLib.arm8_run thm2
    val tm = rator (rhs (concl (SPEC_ALL thm3)))
    fun inst th = REWRITE_RULE [] (Drule.INST_TY_TERM (match_term (rator (lhs (concl th))) tm) th)
    val thm4s = List.mapPartial (total (utilsLib.FULL_CONV_RULE DATA_CONV o INST [st |-> ``^st with branch_hint := NONE``] o inst)) own_thms
    fun exc th = DATA_CONV (mk_comb (rator ``(x : arm8_state).exception``, rhs (concl th)))
    fun fin th = arm8_stepLib.REG_31_RULE (Conv.RIGHT_CONV_RULE DATA_CONV
                   (MATCH_MP arm8_stepTheory.NextStateARM8 (LIST_CONJ [thm1, thm2, thm3, th, exc th])))
  in List.filter (not o utilsLib.vacuous) (map fin thm4s) end;

(* A step theorem for a logical immediate asks what its mask decodes to: the answer, evaluated. *)
fun mask_inst th =
  case List.find (can (find_term (same_const ``DecodeBitMasks``))) (hyp th) of
    NONE => th
  | SOME h => let val ev = EVAL (lhs h) in PROVE_HYP ev (INST (fst (match_term (rhs h) (rhs (concl ev)))) th) end;

(* The model's step theorems for ast, with its register fields as variables. *)
fun step_thms ast =
  let val eth = enc_thm ast
      val w = rand (rhs (concl eth))
      val v = listSyntax.mk_list (bits w, Type.bool)
      val own = List.exists (fn c => can (find_term (same_const c)) ast) [``arm8$LoadStore``, ``arm8$Branch``]
  in (eth, if own then own_step v else map mask_inst (arm8_stepLib.arm8_step v)) end;

Theorem v2w5[local]:
  !w:word5. v2w [w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w4[local]:
  !w:word4. v2w [w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w2[local]:
  !w:word2. v2w [w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w16[local]:
  !w:word16. v2w [w ' 15; w ' 14; w ' 13; w ' 12; w ' 11; w ' 10; w ' 9; w ' 8; w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2;
                  w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w12[local]:
  !w : word12. v2w [w ' 11; w ' 10; w ' 9; w ' 8; w ' 7;
      w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w21[local]:
  !w : 19 word. v2w [w ' 18; w ' 17; w ' 16; w ' 15; w ' 14; w ' 13; w ' 12; w ' 11; w ' 10; w ' 9; w ' 8; w ' 7;
      w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0; F; F] = (w @@ (0w:word2)) : 21 word
Proof
  BBLAST_TAC
QED

Theorem v2w28[local]:
  !w : 26 word. v2w [w ' 25; w ' 24; w ' 23; w ' 22; w ' 21; w ' 20; w ' 19; w ' 18; w ' 17; w ' 16; w ' 15; w ' 14; w ' 13; w ' 12; w ' 11; w ' 10; w ' 9; w ' 8; w ' 7;
      w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0; F; F] = (w @@ (0w:word2)) : 28 word
Proof
  BBLAST_TAC
QED

Theorem sub_zero[local]:
  !x y : word64. (x + -1w * y = 0w <=> x = y)
Proof
  rpt gen_tac >> BBLAST_TAC
QED

Theorem ShiftValue_n[local]:
  (!x n. ShiftValue (x, DecodeShift 0w, n) = x << n) /\ (!x n. ShiftValue (x, DecodeShift 1w, n) = x >>> n) /\
  (!x n. ShiftValue (x, DecodeShift 2w, n) = x >> n)
Proof
  rw [arm8Theory.ShiftValue_def, arm8Theory.DecodeShift_def, arm8Theory.num2ShiftType_thm]
QED

Theorem ExtendValue_2[local]:
  !v : word64. ExtendValue (v, ExtendType_UXTX, 2) = v << 2
Proof
  simp [arm8Theory.ExtendValue_def, arm8Theory.Extend_def] >>
  simp [GSYM bitstringTheory.word_lsl_v2w] >> BBLAST_TAC >>
  simp [bitstringTheory.testbit_el, bitstringTheory.length_field, bitstringTheory.el_field, bitstringTheory.el_w2v]
QED

Theorem DecodeRegExtend3[local]:
  DecodeRegExtend 3w = ExtendType_UXTX
Proof
  rw [arm8Theory.DecodeRegExtend_def, arm8Theory.num2ExtendType_thm]
QED

(* The flags a subtraction x - y sets, as subs and cmp set them. *)
Definition sub_flags_def:
  sub_flags (p : ProcState) (x : word64) y =
    p with <| N := word_msb (x - y) ; Z := (x = y) ; C := (y <=+ x) ;
              V := (word_msb x <> word_msb y /\ word_msb (x - y) <> word_msb x) |>
End

val flag_defs = List.map (#1 o #2) (List.filter (fn ((_, n), _) => String.isSuffix "_def" n)
                                      (DB.find "CARRY_OUT" @ DB.find "OVERFLOW"));

val simp_rws = [v2w5, v2w4, v2w2, v2w16, v2w12, v2w21, v2w28, off19_def, off26_def, ShiftValue_n, set_x_def, DecodeRegExtend3, arm8_stepTheory.ExtendValue_0,
                arm8_stepTheory.ExtendWord, sub_flags_def, ExtendValue_2];

(* A value that depends on a register's sign bit, in the case of each. *)
val sign_tac =
  first_x_assum (fn th => if can (find_term (same_const ``word_bit``)) (concl th) then mp_tac th else NO_TAC) >>
  rpt (pop_assum kall_tac) >> simp [wordsTheory.word_bit_def] >> BBLAST_TAC;

(* Proves a step lemma for the instruction ast: the bytes from word_at, the state from a64_ok, and the one step theorem whose
   conditions hold, register 31 excluded. *)
fun step_tac extra ast =
  let val (eth, ths) = step_thms ast
      val ths' = map (REWRITE_RULE [AND_IMP_INTRO] o Q.INST [`s` |-> `ms`] o DISCH_ALL) ths
      val rws = [combinTheory.UPDATE_def] @ simp_rws @ extra
      val ss = srw_ss() ++ bitstringLib.v2w_n2w_ss
      val finish = (asm_simp_tac ss rws >> NO_TAC) ORELSE
                   (asm_simp_tac ss rws >> rw [arm8Theory.arm8_state_component_equality, arm8Theory.ProcState_component_equality,
                                     FUN_EQ_THM] >> rw [] >> TRY BBLAST_TAC >> NO_TAC) ORELSE
                   (asm_simp_tac ss rws >> rw [arm8Theory.arm8_state_component_equality, FUN_EQ_THM] >> rw [] >>
                    sign_tac >> NO_TAC)
  in rpt strip_tac >> fs [a64_ok_def, word_at_def, enc_def, eth] >>
     FIRST (map (fn th => (mp_tac th >> impl_tac >- (rpt conj_tac >> full_simp_tac (srw_ss() ++ bitstringLib.v2w_n2w_ss) (v2w5 :: simp_rws) >> BBLAST_TAC) >> finish)) ths')
  end;

(* ---- Arithmetic ---- *)

Theorem step_add:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, rc, 0w, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb + ms.REG rc))
Proof
  step_tac [] ``Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, rc:word5, 0w, rb:word5, ra:word5))``
QED

Theorem step_sub:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, rc, 0w, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb - ms.REG rc))
Proof
  step_tac [] ``Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, rc:word5, 0w, rb:word5, ra:word5))``
QED

Theorem step_mul:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MultiplyAddSub@64 (1w, F, rc, 31w, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb * ms.REG rc))
Proof
  step_tac [] ``Data (MultiplyAddSub@64 (1w, F, rc:word5, 31w, rb:word5, ra:word5))``
QED

Theorem mulhu_extract:
  (127 >< 64) ((w2w (x:word64) : word128) * w2w (y:word64)) : word64 = n2w ((w2n x * w2n y) DIV 2 ** 64)
Proof
  Cases_on `x` >> Cases_on `y` >>
  fs [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.word_extract_n2w, wordsTheory.w2n_n2w,
      bitTheory.BITS_THM2, arithmeticTheory.DIV_MOD_MOD_DIV, arithmeticTheory.LESS_MOD] >>
  `n * n' <= (2 ** 64 - 1) * (2 ** 64 - 1)` by (irule arithmeticTheory.LESS_MONO_MULT2 >> simp []) >>
  `n * n' < 2 ** 128` by fs [] >>
  simp [arithmeticTheory.LESS_MOD, arithmeticTheory.DIV_MOD_MOD_DIV, bitTheory.BITS_THM2] >>
  simp [arithmeticTheory.DIV_LT_X, arithmeticTheory.LESS_MOD]
QED

Theorem step_umulh:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MultiplyHigh (F, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (n2w ((w2n (ms.REG rb) * w2n (ms.REG rc)) DIV 2 ** 64)))
Proof
  step_tac [mulhu_extract] ``Data (MultiplyHigh (F, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_lslv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Shift@64 (1w, ShiftType_LSL, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb << (w2n (ms.REG rc) MOD 64)))
Proof
  step_tac [] ``Data (Shift@64 (1w, ShiftType_LSL, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_lsrv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Shift@64 (1w, ShiftType_LSR, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb >>> (w2n (ms.REG rc) MOD 64)))
Proof
  step_tac [] ``Data (Shift@64 (1w, ShiftType_LSR, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_asrv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Shift@64 (1w, ShiftType_ASR, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb >> (w2n (ms.REG rc) MOD 64)))
Proof
  step_tac [] ``Data (Shift@64 (1w, ShiftType_ASR, rc:word5, rb:word5, ra:word5))``
QED

(* Arm64 divides by 0 to 0; the backend has tested the divisor before. *)
Theorem step_udiv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Division@64 (1w, T, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (if ms.REG rc = 0w then 0w else ms.REG rb // ms.REG rc))
Proof
  step_tac [] ``Data (Division@64 (1w, T, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_sdiv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Division@64 (1w, F, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (if ms.REG rc = 0w then 0w else ms.REG rb / ms.REG rc))
Proof
  step_tac [] ``Data (Division@64 (1w, F, rc:word5, rb:word5, ra:word5))``
QED

(* msub xa, xb, xc, xd: what a remainder is made of. *)
Theorem step_msub:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ rd <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MultiplyAddSub@64 (1w, T, rc, rd, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rd - ms.REG rb * ms.REG rc))
Proof
  step_tac [] ``Data (MultiplyAddSub@64 (1w, T, rc:word5, rd:word5, rb:word5, ra:word5))``
QED

(* ---- Sign and zero extension ---- *)

Theorem step_sxtb:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (BitfieldMove@64 (1w, T, T, 0xFFw, 0xFFw, 0, 7, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (sw2sw (w2w (ms.REG rb) : word8)))
Proof
  step_tac [] ``Data (BitfieldMove@64 (1w, T, T, 0xFFw, 0xFFw, 0, 7, rb:word5, ra:word5))``
QED

Theorem step_sxth:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (BitfieldMove@64 (1w, T, T, 0xFFFFw, 0xFFFFw, 0, 15, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (sw2sw (w2w (ms.REG rb) : word16)))
Proof
  step_tac [] ``Data (BitfieldMove@64 (1w, T, T, 0xFFFFw, 0xFFFFw, 0, 15, rb:word5, ra:word5))``
QED

Theorem step_sxtw:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (BitfieldMove@64 (1w, T, T, 0xFFFFFFFFw, 0xFFFFFFFFw, 0, 31, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (sw2sw (w2w (ms.REG rb) : word32)))
Proof
  step_tac [] ``Data (BitfieldMove@64 (1w, T, T, 0xFFFFFFFFw, 0xFFFFFFFFw, 0, 31, rb:word5, ra:word5))``
QED

(* mov wa, wb clears the top half. *)
Theorem step_movw:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@32 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rb, 31w, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (w2w (w2w (ms.REG rb) : word32)))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@32 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rb:word5, 31w, ra:word5))``
QED

(* adr xa, the pc plus i. *)
Theorem step_adr:
  ra <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (Address (F, sw2sw (i : 21 word), ra))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.PC + sw2sw i))
Proof
  step_tac [] ``Address (F, sw2sw (i : 21 word), ra:word5)``
QED

(* ---- Logical operations and moves ---- *)

Theorem step_and:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_AND, F, F, ShiftType_LSL, 0, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb && ms.REG rc))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_AND, F, F, ShiftType_LSL, 0, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_orr:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb || ms.REG rc))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_eor:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_EOR, F, F, ShiftType_LSL, 0, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb ?? ms.REG rc))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_EOR, F, F, ShiftType_LSL, 0, rc:word5, rb:word5, ra:word5))``
QED

(* mov xa, xb is orr xa, xzr, xb. *)
Theorem step_mov:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rb, 31w, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rb:word5, 31w, ra:word5))``
QED

(* ---- Compare, and set on a condition ---- *)

(* cmp xb, xc is subs xzr, xb, xc. *)
Theorem step_cmp:
  rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, rc, 0w, rb, 31w)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (ms.REG rb) (ms.REG rc) ; branch_hint := NONE |>)
Proof
  step_tac [wordsTheory.ADD_WITH_CARRY_SUB, sub_zero]
    ``Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, rc:word5, 0w, rb:word5, 31w))``
QED

(* cset xa, c is csinc xa, xzr, xzr with the condition inverted: 0 when it holds, else 1. *)
Theorem step_csinc:
  ra <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (ConditionalSelect@64 (1w, F, T, cnd, 31w, 31w, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (if ConditionTest (cnd, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V) then 0w else 1w))
Proof
  step_tac [] ``Data (ConditionalSelect@64 (1w, F, T, cnd:word4, 31w, 31w, ra:word5))``
QED

(* csel xa, xb, xzr, cnd. *)
Theorem step_csel:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (ConditionalSelect@64 (1w, F, F, cnd, 31w, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (if ConditionTest (cnd, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V) then ms.REG rb else 0w))
Proof
  step_tac [] ``Data (ConditionalSelect@64 (1w, F, F, cnd:word4, 31w, rb:word5, ra:word5))``
QED

(* csel xa, xb, xc, cnd. *)
Theorem step_csel_reg:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (ConditionalSelect@64 (1w, F, F, cnd, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (if ConditionTest (cnd, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V) then ms.REG rb else ms.REG rc))
Proof
  step_tac [] ``Data (ConditionalSelect@64 (1w, F, F, cnd:word4, rc:word5, rb:word5, ra:word5))``
QED

(* ---- A 12-bit immediate added or subtracted ---- *)

Theorem step_addi:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb + w2w i))
Proof
  step_tac [] ``Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), rb:word5, ra:word5))``
QED

(* subs xa, xb, #i: the difference and its flags. *)
Theorem step_subsi:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, T, T, w2w (i:word12), rb, ra)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (ms.REG rb) (w2w i) ;
                     REG := (ra =+ ms.REG rb - w2w i) ms.REG ; branch_hint := NONE |>)
Proof
  step_tac [wordsTheory.ADD_WITH_CARRY_SUB, sub_zero] ``Data (AddSubImmediate@64 (1w, T, T, w2w (i:word12), rb:word5, ra:word5))``
QED

(* cmp xb, #i: subs into the zero register, the flags only. *)
Theorem step_cmpi:
  rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, T, T, w2w (i:word12), rb, 31w)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (ms.REG rb) (w2w i) ; branch_hint := NONE |>)
Proof
  step_tac [wordsTheory.ADD_WITH_CARRY_SUB, sub_zero] ``Data (AddSubImmediate@64 (1w, T, T, w2w (i:word12), rb:word5, 31w))``
QED

Theorem step_subi:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, T, F, w2w (i:word12), rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb - w2w i))
Proof
  step_tac [] ``Data (AddSubImmediate@64 (1w, T, F, w2w (i:word12), rb:word5, ra:word5))``
QED

(* The stack pointer, which is register 31 in an immediate add or subtract: read into a register, and moved. *)
Theorem step_from_sp:
  ra <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), 31w, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.SP_EL0 + w2w i))
Proof
  step_tac [] ``Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), 31w, ra:word5))``
QED

Theorem step_add_sp:
  a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), 31w, 31w)))) ==>
  NextStateARM8 ms = SOME (ms with <| PC := ms.PC + 4w ; SP_EL0 := ms.SP_EL0 + w2w i ; branch_hint := NONE |>)
Proof
  step_tac [] ``Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), 31w, 31w))``
QED

Theorem step_sub_sp:
  a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, T, F, w2w (i:word12), 31w, 31w)))) ==>
  NextStateARM8 ms = SOME (ms with <| PC := ms.PC + 4w ; SP_EL0 := ms.SP_EL0 - w2w i ; branch_hint := NONE |>)
Proof
  step_tac [] ``Data (AddSubImmediate@64 (1w, T, F, w2w (i:word12), 31w, 31w))``
QED

(* ---- tst xb, #m, for the low bits an aligned address has clear ---- *)

Definition and_flags_def:
  and_flags (p : ProcState) (x : word64) = p with <| N := word_msb x ; Z := (x = 0w) ; C := F ; V := F |>
End

Theorem step_tst1:
  rb <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 1w, rb, 31w)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.PC + 4w ; PSTATE := and_flags ms.PSTATE (ms.REG rb && 1w) ; branch_hint := NONE |>)
Proof
  step_tac [and_flags_def] ``Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 1w, rb:word5, 31w))``
QED

Theorem step_tst3:
  rb <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 3w, rb, 31w)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.PC + 4w ; PSTATE := and_flags ms.PSTATE (ms.REG rb && 3w) ; branch_hint := NONE |>)
Proof
  step_tac [and_flags_def] ``Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 3w, rb:word5, 31w))``
QED

Theorem step_tst7:
  rb <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 7w, rb, 31w)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.PC + 4w ; PSTATE := and_flags ms.PSTATE (ms.REG rb && 7w) ; branch_hint := NONE |>)
Proof
  step_tac [and_flags_def] ``Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 7w, rb:word5, 31w))``
QED

(* ---- Branches ---- *)

(* The state after a branch taken to t, and after one not taken. *)
Definition goto_pc_def:
  goto_pc (ms : arm8_state) t = ms with <| PC := t ; branch_hint := SOME BranchType_JMP |>
End

Definition next_pc_def:
  next_pc (ms : arm8_state) = ms with <| PC := ms.PC + 4w ; branch_hint := NONE |>
End

Theorem step_b:
  a64_ok ms /\ low (ms.PC + off26 d) /\ word_at ms.MEM ms.PC (enc (Branch (BranchImmediate (off26 d, BranchType_JMP)))) ==>
  NextStateARM8 ms = SOME (goto_pc ms (ms.PC + off26 d))
Proof
  step_tac [goto_pc_def] ``Branch (BranchImmediate (off26 (d : 26 word), BranchType_JMP))``
QED

Theorem step_br:
  rb <> 31w /\ a64_ok ms /\ low (ms.REG rb) /\ word_at ms.MEM ms.PC (enc (Branch (BranchRegister (rb, BranchType_JMP)))) ==>
  NextStateARM8 ms = SOME (goto_pc ms (ms.REG rb))
Proof
  step_tac [goto_pc_def] ``Branch (BranchRegister (rb:word5, BranchType_JMP))``
QED

(* blr xb: a call. *)
Theorem step_blr:
  rb <> 31w /\ a64_ok ms /\ low (ms.REG rb) /\ word_at ms.MEM ms.PC (enc (Branch (BranchRegister (rb, BranchType_CALL)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.REG rb ; REG := (30w =+ ms.PC + 4w) ms.REG ; branch_hint := SOME BranchType_CALL |>)
Proof
  step_tac [] ``Branch (BranchRegister (rb:word5, BranchType_CALL))``
QED

Theorem step_ret:
  rb <> 31w /\ a64_ok ms /\ low (ms.REG rb) /\ word_at ms.MEM ms.PC (enc (Branch (BranchRegister (rb, BranchType_RET)))) ==>
  NextStateARM8 ms = SOME (ms with <| PC := ms.REG rb ; branch_hint := SOME BranchType_RET |>)
Proof
  step_tac [] ``Branch (BranchRegister (rb:word5, BranchType_RET))``
QED

Theorem step_bcond:
  a64_ok ms /\ low (ms.PC + off19 d) /\ word_at ms.MEM ms.PC (enc (Branch (BranchConditional (off19 d, cnd)))) ==>
  NextStateARM8 ms =
    SOME (if ConditionTest (cnd, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V) then goto_pc ms (ms.PC + off19 d)
          else next_pc ms)
Proof
  Cases_on `ConditionTest (cnd, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V)` >>
  step_tac [goto_pc_def, next_pc_def] ``Branch (BranchConditional (off19 (d : 19 word), cnd:word4))``
QED

Theorem step_cbz:
  rt <> 31w /\ a64_ok ms /\ low (ms.PC + off19 d) /\
  word_at ms.MEM ms.PC (enc (Branch (CompareAndBranch@64 (1w, T, off19 d, rt)))) ==>
  NextStateARM8 ms = SOME (if ms.REG rt = 0w then goto_pc ms (ms.PC + off19 d) else next_pc ms)
Proof
  Cases_on `ms.REG rt = 0w` >>
  step_tac [goto_pc_def, next_pc_def] ``Branch (CompareAndBranch@64 (1w, T, off19 (d : 19 word), rt:word5))``
QED

Theorem step_cbnz:
  rt <> 31w /\ a64_ok ms /\ low (ms.PC + off19 d) /\
  word_at ms.MEM ms.PC (enc (Branch (CompareAndBranch@64 (1w, F, off19 d, rt)))) ==>
  NextStateARM8 ms = SOME (if ms.REG rt <> 0w then goto_pc ms (ms.PC + off19 d) else next_pc ms)
Proof
  Cases_on `ms.REG rt = 0w` >>
  step_tac [goto_pc_def, next_pc_def] ``Branch (CompareAndBranch@64 (1w, F, off19 (d : 19 word), rt:word5))``
QED

(* ---- Byte loads and stores, at a base register plus an index register ---- *)

Theorem step_ldrb:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@8 (0w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (w2w (ms.MEM (ms.REG rm + ms.REG rn))))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@8 (0w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_strb:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@8 (0w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn =+ w2w (ms.REG rt)) ms.MEM ; PC := ms.PC + 4w ;
                                      branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@8 (0w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

(* ---- Constants ---- *)

(* movz xa, #i, lsl #(16 hw), in the model's own terms; the value for each hw the code uses is evaluated where it is used. *)
Theorem step_movz:
  ra <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MoveWide@64 (1w, MoveWideOp_Z, hw, i, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) i 0w))
Proof
  step_tac [] ``Data (MoveWide@64 (1w, MoveWideOp_Z, hw:word2, i:word16, ra:word5))``
QED

(* movn xa, #i, lsl #(16 hw): the complement. *)
Theorem step_movn:
  ra <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MoveWide@64 (1w, MoveWideOp_N, hw, i, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (~bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) i 0w))
Proof
  step_tac [] ``Data (MoveWide@64 (1w, MoveWideOp_N, hw:word2, i:word16, ra:word5))``
QED

(* movk xa, #i, lsl #(16 hw): the other bits kept. *)
Theorem step_movk:
  ra <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MoveWide@64 (1w, MoveWideOp_K, hw, i, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) i (ms.REG ra)))
Proof
  step_tac [] ``Data (MoveWide@64 (1w, MoveWideOp_K, hw:word2, i:word16, ra:word5))``
QED

(* ---- Wider loads, at any address ---- *)

Theorem step_ldrh:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@16 (1w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (w2w (mem_half ms.MEM (ms.REG rm + ms.REG rn))))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@16 (1w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_ldrw:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (w2w (mem_word ms.MEM (ms.REG rm + ms.REG rn))))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_ldrx:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@64 (3w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (mem_dword ms.MEM (ms.REG rm + ms.REG rn)))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@64 (3w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

(* ldr and str of 8 bytes at a base plus 8 i. *)
Theorem step_ldri:
  rt <> 31w /\ rn <> 31w /\ a64_ok ms /\ aligned 3 (ms.REG rn + w2w i << 3) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreImmediate@64
    (3w, F, MemOp_LOAD, AccType_NORMAL, F, F, F, F, F, T, w2w (i:word12) << 3, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (mem_dword ms.MEM (ms.REG rn + w2w i << 3)))
Proof
  step_tac [] ``LoadStore (LoadStoreImmediate@64
    (3w, F, MemOp_LOAD, AccType_NORMAL, F, F, F, F, F, T, w2w (i:word12) << 3, rn:word5, rt:word5))``
QED

Definition put_dword_def:
  put_dword (a : word64) (v : word64) (m : word64 -> word8) =
    (a + 7w =+ (63 >< 56) v) ((a + 6w =+ (55 >< 48) v) ((a + 5w =+ (47 >< 40) v) ((a + 4w =+ (39 >< 32) v)
      ((a + 3w =+ (31 >< 24) v) ((a + 2w =+ (23 >< 16) v) ((a + 1w =+ (15 >< 8) v) ((a =+ (7 >< 0) v) m)))))))
End

Theorem step_stri:
  rt <> 31w /\ rn <> 31w /\ a64_ok ms /\ aligned 3 (ms.REG rn + w2w i << 3) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreImmediate@64
    (3w, F, MemOp_STORE, AccType_NORMAL, F, F, F, F, F, T, w2w (i:word12) << 3, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := put_dword (ms.REG rn + w2w i << 3) (ms.REG rt) ms.MEM ; PC := ms.PC + 4w ;
                                      branch_hint := NONE |>)
Proof
  step_tac [put_dword_def] ``LoadStore (LoadStoreImmediate@64
    (3w, F, MemOp_STORE, AccType_NORMAL, F, F, F, F, F, T, w2w (i:word12) << 3, rn:word5, rt:word5))``
QED

(* ldrsw xt, [xn, xm, lsl #2]: an entry of a table of 32-bit offsets. *)
Theorem step_ldrsw:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\ aligned 2 (ms.REG rn + ms.REG rm << 2) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, T, rm, ExtendType_UXTX, 2, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (sw2sw (mem_word ms.MEM (ms.REG rn + ms.REG rm << 2))))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, T, rm:word5, ExtendType_UXTX, 2, rn:word5, rt:word5))``
QED

(* ---- Wider stores, at any address ---- *)

Theorem step_strh:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@16 (1w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn + 1w =+ (15 >< 8) (w2w (ms.REG rt) : word16)) ((ms.REG rm + ms.REG rn =+ (7 >< 0) (w2w (ms.REG rt) : word16)) (ms.MEM)) ; PC := ms.PC + 4w ; branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@16 (1w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_strw:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn + 3w =+ (31 >< 24) (w2w (ms.REG rt) : word32)) ((ms.REG rm + ms.REG rn + 2w =+ (23 >< 16) (w2w (ms.REG rt) : word32)) ((ms.REG rm + ms.REG rn + 1w =+ (15 >< 8) (w2w (ms.REG rt) : word32)) ((ms.REG rm + ms.REG rn =+ (7 >< 0) (w2w (ms.REG rt) : word32)) (ms.MEM)))) ; PC := ms.PC + 4w ; branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@32 (2w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_strx:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@64 (3w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn + 7w =+ (63 >< 56) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 6w =+ (55 >< 48) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 5w =+ (47 >< 40) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 4w =+ (39 >< 32) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 3w =+ (31 >< 24) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 2w =+ (23 >< 16) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 1w =+ (15 >< 8) (ms.REG rt)) ((ms.REG rm + ms.REG rn =+ (7 >< 0) (ms.REG rt)) (ms.MEM)))))))) ; PC := ms.PC + 4w ; branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@64 (3w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED
