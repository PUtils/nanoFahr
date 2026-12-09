(* Backend B on x86-64 (docs/design/translator.md): what each x86-64 instruction the integer operations use does, as HOL4's L3 model
   of x86-64 (examples/l3-machine-code/x64) has it, for every place a VM register may live.

   A VM register lives in one of ten machine registers or in one of sixteen 8-byte slots of the stack frame (loc). Each lemma is one
   instruction, given by its abstract syntax and placed by the model's own encode at rip: NextStateX64 takes it to the state the lemma
   names. x64_stepLib does the work, for each place in turn. *)
Theory x64Step
Ancestors
  x64_step
Libs
  wordsLib blastLib x64_stepLib

(* ---- Where an instruction sits, and the state it can run in ---- *)

(* The bytes bs at a. *)
Definition bytes_at_def:
  bytes_at (m : word64 -> word8) (a : word64) [] = T /\
  bytes_at m a (b :: bs) = (m a = b /\ bytes_at m (a + 1w) bs)
End

Definition x64_ok_def:
  x64_ok (ms : x64_state) <=> ms.exception = NoException
End

(* ---- Places ---- *)

Datatype:
  loc = LReg Zreg | LSlot num
End

(* The registers a VM register may have: not rsp, not the scratch rax, rcx and rdx, and not r10 and r11, which hold the fuel and
   the memory's base. *)
Definition pool_def:
  pool = [RBX; RBP; zR12; zR13; zR14; zR15; RSI; RDI; zR8; zR9]
End

Definition loc_ok_def:
  loc_ok (LReg r) = MEM r pool /\
  loc_ok (LSlot j) = (j < 16)
End

Definition slot_def:
  slot (ms : x64_state) (j : num) = ms.REG RSP + n2w (8 * j)
End

(* The place as an operand. *)
Definition loc_rm_def:
  loc_rm (LReg r) = Zr r /\
  loc_rm (LSlot j) = Zm (NONE, ZregBase RSP, n2w (8 * j))
End

Definition loc_val_def:
  loc_val ms (LReg r) = ms.REG r /\
  loc_val ms (LSlot j) = read_mem64 ms.MEM (slot ms j)
End

Definition loc_set_def:
  loc_set ms (LReg r) v = (ms with REG := (r =+ v) ms.REG) /\
  loc_set ms (LSlot j) v = (ms with MEM := write_mem64 ms.MEM (slot ms j) v)
End

Theorem loc_ok_cases:
  loc_ok l <=> MEM l (MAP LReg pool ++ GENLIST LSlot 16)
Proof
  Cases_on `l` >> simp [loc_ok_def, pool_def, listTheory.MEM_GENLIST] >> metis_tac []
QED

(* ---- The machinery ---- *)

val more = List.mapPartial (fn ((_, n), (th, _)) =>
  if String.isPrefix "e_" n andalso String.isSuffix "_def" n then SOME th else NONE) (DB.thy "x64");
val () = computeLib.add_funs ([x64Theory.encode_def, x64Theory.rex_prefix_def, x64Theory.not_byte_def, x64Theory.is_rax_def,
  x64Theory.xmm_mem_to_rm_def, x64Theory.encode_sse_binop_def, x64Theory.encode_sse_def, x64Theory.Zsize_width_def] @ more);

(* A sign-extended 32-bit immediate is in the range the encoder asks for, and its bytes are the 32-bit word's. *)
Theorem imm32_eqs:
  !w : word32.
    (0xFFFFFFFF80000000w <= (sw2sw w : word64) /\ (sw2sw w : word64) <= 0x7FFFFFFFw <=> T) /\
    ((7 >< 0) (sw2sw w : word64) = (7 >< 0) w : word8) /\ ((15 >< 8) (sw2sw w : word64) = (15 >< 8) w : word8) /\
    ((23 >< 16) (sw2sw w : word64) = (23 >< 16) w : word8) /\ ((31 >< 24) (sw2sw w : word64) = (31 >< 24) w : word8)
Proof
  rpt strip_tac >> BBLAST_TAC
QED

val encode_tm = prim_mk_const {Thy = "x64", Name = "encode"};
fun is_encode t = is_comb t andalso same_const (rator t) encode_tm;
val ENC_CONV =
  DEPTH_CONV (fn t => if is_encode t then (EVAL THENC SIMP_CONV (srw_ss()) [imm32_eqs] THENC EVAL) t else NO_CONV t);

val ms_tm = ``ms : x64_state``;
val s_tm = ``s : x64_state``;

(* A step theorem's hypotheses l = v, with v a fresh variable, say what v is: instantiate v := l. *)
fun inst_vals th =
  let fun one h = case total dest_eq h of
                    SOME (l, r) => if is_var r andalso not (Lib.mem (fst (dest_var r)) ["ms", "s"]) then SOME (r |-> l) else NONE
                  | NONE => NONE
  in INST (List.mapPartial one (hyp th)) th end;

(* Hypotheses about the flags, ms.EFLAGS f = SOME b with b fresh, take b from an assumption of the same shape. *)
fun inst_asl asl th =
  let fun one h = if null (op_set_diff aconv (free_vars h) [ms_tm]) then NONE
                  else Lib.total (fn () => first (fn a => can (match_term h) a) asl) () |>
                       Option.map (fn a => fst (match_term h a))
  in INST (List.concat (List.mapPartial one (hyp th))) th end;

fun dest_bytes_at t =
  case strip_comb t of
    (c, [_, _, l]) => if fst (dest_const c) = "bytes_at" then SOME (fst (listSyntax.dest_list l)) else NONE
  | _ => NONE
  handle HOL_ERR _ => NONE;

(* mp_tac of the model's step for the bytes at rip, with its state ms. *)
val step_tac : tactic = fn (asl, w) =>
  let val bs = first (fn t => isSome (dest_bytes_at t)) asl |> dest_bytes_at |> valOf
      val th = x64_step bs |> INST [s_tm |-> ms_tm] |> inst_vals |> inst_asl asl |> DISCH_ALL |> PURE_REWRITE_RULE [AND_IMP_INTRO]
  in mp_tac th (asl, w) end;

(* Proves a step lemma for every place: one case for each, the instruction's bytes from its encoding, the step from the model. *)
val loc_cases = SIMP_RULE (srw_ss()) [pool_def] (EVAL_RULE (SPEC_ALL loc_ok_cases));

(* The flags a lemma leaves open, ?fl, are the step's own. *)
val fl_tac : tactic = fn (asl, w) =>
  if is_exists w then
    let val x = w |> dest_exists |> snd |> lhs |> rand
    in exists_tac (mk_comb (rator ``(s : x64_state).EFLAGS``, x)) (asl, w) end
  else ALL_TAC (asl, w);

fun finish_tac ths =
  disch_then SUBST1_TAC >> fl_tac >>
  simp ([x64Theory.x64_state_component_equality, loc_val_def, loc_set_def, slot_def] @ ths) >>
  TRY (rw [FUN_EQ_THM] >> TRY (Cases_on `x`) >> rw [combinTheory.APPLY_UPDATE_THM] >> simp ths >> TRY BBLAST_TAC >> NO_TAC);

fun one_tac_with ths =
  RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >> step_tac >>
  impl_tac >- (fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >>
  finish_tac ths;
val one_tac = one_tac_with [];

fun step_all ths =
  rpt strip_tac >> fs [loc_cases] >> rw [] >> fs [loc_rm_def] >> one_tac_with ths;
val step_tac_all = step_all [];

(* ---- Moves ---- *)

(* mov t, l: t is rax or rcx. *)
Theorem step_load:
  loc_ok l /\ (t = RAX \/ t = RCX) /\ x64_ok ms /\
  bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zr_rm (t, loc_rm l)))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (t =+ loc_val ms l) ms.REG ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (Zmov (Z_ALWAYS, Z64, Zr_rm (t, loc_rm l))))) |>)
Proof
  step_tac_all
QED

(* mov l, t: t is rax or rdx. *)
Theorem step_store:
  loc_ok l /\ (t = RAX \/ t = RDX) /\ x64_ok ms /\
  bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zrm_r (loc_rm l, t)))) ==>
  NextStateX64 ms = SOME (loc_set ms l (ms.REG t) with
                            RIP := ms.RIP + n2w (LENGTH (encode (Zmov (Z_ALWAYS, Z64, Zrm_r (loc_rm l, t))))))
Proof
  step_tac_all
QED

(* A register takes the 10-byte form, whose eight immediate bytes are read as one 64-bit word. *)
Theorem imm64_bytes[local]:
  !w : word32. (7 >< 0) w = (7 >< 0) (sw2sw w : word64) : word8 /\
               (15 >< 8) w = (15 >< 8) (sw2sw w : word64) : word8 /\
               (23 >< 16) w = (23 >< 16) (sw2sw w : word64) : word8 /\
               (31 >< 24) w = (31 >< 24) (sw2sw w : word64) : word8
Proof
  BBLAST_TAC
QED

(* mov l, imm: a sign-extended 32-bit immediate, to a register or a slot. *)
Theorem step_li:
  loc_ok l /\ x64_ok ms /\
  bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (loc_rm l, sw2sw (imm : word32))))) ==>
  NextStateX64 ms = SOME (loc_set ms l (sw2sw imm) with
                            RIP := ms.RIP + n2w (LENGTH (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (loc_rm l, sw2sw imm))))))
Proof
  rpt strip_tac >> fs [loc_cases] >> rw [] >> fs [loc_rm_def] >>
  (RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >>
  (fn (asl, w) => if can (find_term (same_const ``LReg``)) w
                  then (RULE_ASSUM_TAC (PURE_REWRITE_RULE [imm64_bytes]) >> PURE_REWRITE_TAC [imm64_bytes]) (asl, w)
                  else ALL_TAC (asl, w)) >>
  step_tac >>
  impl_tac >- (fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >>
  finish_tac [])
QED

(* ---- Arithmetic with a register or a slot ---- *)

Definition binop_val_def:
  binop_val Zadd x y = x + y /\
  binop_val Zsub x y = x - y /\
  binop_val Zand x y = x && y /\
  binop_val Zor x y = x || y /\
  binop_val Zxor (x : word64) y = x ?? y /\
  binop_val _ x y = 0w
End

(* op rax, l, for add, sub, and, or and xor. The flags are left as they come. *)
Theorem step_binop:
  MEM op [Zadd; Zsub; Zand; Zor; Zxor] /\ loc_ok l /\ x64_ok ms /\
  bytes_at ms.MEM ms.RIP (encode (Zbinop (op, Z64, Zr_rm (RAX, loc_rm l)))) ==>
  ?fl. NextStateX64 ms =
       SOME (ms with <| EFLAGS := fl ; REG := (RAX =+ binop_val op (ms.REG RAX) (loc_val ms l)) ms.REG ;
                        RIP := ms.RIP + n2w (LENGTH (encode (Zbinop (op, Z64, Zr_rm (RAX, loc_rm l))))) |>)
Proof
  step_all [binop_val_def]
QED

(* imul rax, l. *)
Theorem step_imul:
  loc_ok l /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zimul2 (Z64, RAX, loc_rm l))) ==>
  ?fl. NextStateX64 ms =
       SOME (ms with <| EFLAGS := fl ; REG := (RAX =+ ms.REG RAX * loc_val ms l) ms.REG ;
                        RIP := ms.RIP + n2w (LENGTH (encode (Zimul2 (Z64, RAX, loc_rm l)))) |>)
Proof
  step_tac_all
QED

(* mul l: the product of rax and l, its high half in rdx and its low half in rax. *)
Theorem step_mul:
  loc_ok l /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmul (Z64, loc_rm l))) ==>
  ?fl. NextStateX64 ms =
       SOME (ms with <| EFLAGS := fl ;
                        REG := (RDX =+ n2w ((w2n (ms.REG RAX) * w2n (loc_val ms l)) DIV 2 ** 64))
                                 ((RAX =+ ms.REG RAX * loc_val ms l) ms.REG) ;
                        RIP := ms.RIP + n2w (LENGTH (encode (Zmul (Z64, loc_rm l)))) |>)
Proof
  step_tac_all
QED

(* The flags cmp x, y sets, as the model sets them. *)
Definition cmp_flags_def:
  cmp_flags (f : Zeflags -> bool option) (x : word64) y =
    (Z_AF =+ NONE) ((Z_ZF =+ SOME (x - y = 0w)) ((Z_SF =+ SOME ((x - y) ' 63))
      ((Z_PF =+ SOME (ByteParity ((7 >< 0) (x - y)))) ((Z_OF =+ SOME ((word_bit 63 x <=/=> word_bit 63 y) /\
         (word_bit 63 (x - y) <=/=> word_bit 63 x))) ((Z_CF =+ SOME (x <+ y)) f)))))
End

(* cmp rax, l. *)
Theorem step_cmp:
  loc_ok l /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Zcmp, Z64, Zr_rm (RAX, loc_rm l)))) ==>
  NextStateX64 ms =
    SOME (ms with <| EFLAGS := cmp_flags ms.EFLAGS (ms.REG RAX) (loc_val ms l) ;
                     RIP := ms.RIP + n2w (LENGTH (encode (Zbinop (Zcmp, Z64, Zr_rm (RAX, loc_rm l))))) |>)
Proof
  step_all [cmp_flags_def]
QED

(* cmovne rax, l: l when zf is clear, rax as it was when it is set. *)
Theorem step_cmovne:
  loc_ok l /\ x64_ok ms /\ ms.EFLAGS Z_ZF = SOME z /\ bytes_at ms.MEM ms.RIP (encode (Zmov (Z_NE, Z64, Zr_rm (RAX, loc_rm l)))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ (if z then ms.REG RAX else loc_val ms l)) ms.REG ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (Zmov (Z_NE, Z64, Zr_rm (RAX, loc_rm l))))) |>)
Proof
  step_tac_all
QED

(* ---- On rax alone ---- *)

(* A count in cl is taken modulo 64. *)
Theorem count_mod:
  !x : word64. w2n ((5 >< 0) x : word6) = w2n x MOD 64
Proof
  Cases >> simp [wordsTheory.word_extract_n2w, wordsTheory.w2w_n2w, bitTheory.BITS_ZERO3, wordsTheory.w2n_n2w,
                 wordsTheory.word_bits_n2w]
QED

Theorem count_mod64:
  !x : word64. w2n ((5 >< 0) x : word64) = w2n x MOD 64
Proof
  Cases >> simp [wordsTheory.word_extract_n2w, wordsTheory.w2w_n2w, bitTheory.BITS_ZERO3, wordsTheory.w2n_n2w,
                 wordsTheory.word_bits_n2w] >>
  irule arithmeticTheory.LESS_TRANS >> qexists_tac `64` >> simp []
QED

Definition shift_val_def:
  shift_val Zshl (x : word64) n = x << n /\
  shift_val Zshr x n = x >>> n /\
  shift_val Zsar x n = x >> n /\
  shift_val _ x n = 0w
End

(* shl, shr or sar rax, cl. *)
Theorem step_shift:
  MEM op [Zshl; Zshr; Zsar] /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (op, Z64, Zrm_r (Zr RAX, RCX)))) ==>
  ?fl. NextStateX64 ms =
       SOME (ms with <| EFLAGS := fl ; REG := (RAX =+ shift_val op (ms.REG RAX) (w2n (ms.REG RCX) MOD 64)) ms.REG ;
                        RIP := ms.RIP + 3w |>)
Proof
  rpt strip_tac >> fs [] >> rw [] >> one_tac_with [shift_val_def, count_mod, count_mod64]
QED

(* setb, sete and setl al: the condition, from the flags, into rax's low byte. *)
Theorem step_setb:
  x64_ok ms /\ ms.EFLAGS Z_CF = SOME b /\ bytes_at ms.MEM ms.RIP (encode (Zset (Z_B, F, Zr RAX))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ (v2w [b] || (0xFFFFFFFFFFFFFF00w && ms.REG RAX))) ms.REG ;
                                     RIP := ms.RIP + 3w |>)
Proof
  rpt strip_tac >> one_tac
QED

Theorem step_sete:
  x64_ok ms /\ ms.EFLAGS Z_ZF = SOME b /\ bytes_at ms.MEM ms.RIP (encode (Zset (Z_E, F, Zr RAX))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ (v2w [b] || (0xFFFFFFFFFFFFFF00w && ms.REG RAX))) ms.REG ;
                                     RIP := ms.RIP + 3w |>)
Proof
  rpt strip_tac >> one_tac
QED

Theorem step_setl:
  x64_ok ms /\ ms.EFLAGS Z_SF = SOME b1 /\ ms.EFLAGS Z_OF = SOME b2 /\
  bytes_at ms.MEM ms.RIP (encode (Zset (Z_L, F, Zr RAX))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ (v2w [b1 <=/=> b2] || (0xFFFFFFFFFFFFFF00w && ms.REG RAX))) ms.REG ;
                                     RIP := ms.RIP + 3w |>)
Proof
  rpt strip_tac >> one_tac
QED

(* movzx eax, al. *)
Theorem step_movzx8:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmovzx (Z8 F, Zr_rm (RAX, Zr RAX), Z32))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ (ms.REG RAX && 255w)) ms.REG ; RIP := ms.RIP + 3w |>)
Proof
  rpt strip_tac >> one_tac
QED

(* movsx rax, al; movsx rax, ax; movsxd rax, eax; mov eax, eax. *)
Theorem step_movsx8:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmovsx (Z8 F, Zr_rm (RAX, Zr RAX), Z64))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ sw2sw (w2w (ms.REG RAX) : word8)) ms.REG ; RIP := ms.RIP + 4w |>)
Proof
  rpt strip_tac >> one_tac
QED

Theorem step_movsx16:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmovsx (Z16, Zr_rm (RAX, Zr RAX), Z64))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ sw2sw (w2w (ms.REG RAX) : word16)) ms.REG ; RIP := ms.RIP + 4w |>)
Proof
  rpt strip_tac >> one_tac
QED

Theorem step_movsx32:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmovsx (Z32, Zr_rm (RAX, Zr RAX), Z64))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ sw2sw (w2w (ms.REG RAX) : word32)) ms.REG ; RIP := ms.RIP + 3w |>)
Proof
  rpt strip_tac >> one_tac
QED

(* The flags test x, x sets, as the model sets them. *)
Definition test_flags_def:
  test_flags (f : Zeflags -> bool option) (x : word64) =
    (Z_AF =+ NONE) ((Z_ZF =+ SOME (x = 0w)) ((Z_SF =+ SOME (x ' 63))
      ((Z_PF =+ SOME (ByteParity ((7 >< 0) x))) ((Z_OF =+ SOME F) ((Z_CF =+ SOME F) f)))))
End

(* test rax, rax: zf says whether rax is 0. *)
Theorem step_test_flags:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Ztest, Z64, Zrm_r (Zr RAX, RAX)))) ==>
  NextStateX64 ms = SOME (ms with <| EFLAGS := test_flags ms.EFLAGS (ms.REG RAX) ; RIP := ms.RIP + 3w |>)
Proof
  rpt strip_tac >> one_tac_with [test_flags_def]
QED

Theorem step_mov32:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z32, Zr_rm (RAX, Zr RAX)))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ w2w (w2w (ms.REG RAX) : word32)) ms.REG ; RIP := ms.RIP + 2w |>)
Proof
  rpt strip_tac >> one_tac
QED

(* The lengths of the instructions above that name no place. *)
Theorem enc_lens:
  LENGTH (encode (Zbinop (Zshl, Z64, Zrm_r (Zr RAX, RCX)))) = 3 /\
  LENGTH (encode (Zbinop (Zshr, Z64, Zrm_r (Zr RAX, RCX)))) = 3 /\
  LENGTH (encode (Zbinop (Zsar, Z64, Zrm_r (Zr RAX, RCX)))) = 3 /\
  LENGTH (encode (Zset (Z_B, F, Zr RAX))) = 3 /\ LENGTH (encode (Zset (Z_E, F, Zr RAX))) = 3 /\
  LENGTH (encode (Zset (Z_L, F, Zr RAX))) = 3 /\ LENGTH (encode (Zmovzx (Z8 F, Zr_rm (RAX, Zr RAX), Z32))) = 3 /\
  LENGTH (encode (Zmovsx (Z8 F, Zr_rm (RAX, Zr RAX), Z64))) = 4 /\ LENGTH (encode (Zmovsx (Z16, Zr_rm (RAX, Zr RAX), Z64))) = 4 /\
  LENGTH (encode (Zmovsx (Z32, Zr_rm (RAX, Zr RAX), Z64))) = 3 /\ LENGTH (encode (Zmov (Z_ALWAYS, Z32, Zr_rm (RAX, Zr RAX)))) = 2 /\
  LENGTH (encode (Zbinop (Ztest, Z64, Zrm_r (Zr RAX, RAX)))) = 3
Proof
  CONV_TAC ENC_CONV >> simp []
QED
