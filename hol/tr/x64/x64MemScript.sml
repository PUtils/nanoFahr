(* Backend B on x86-64 (docs/design/translator.md): the instructions of the shared code, the function's entry and exit, the call of
   vm_step and the jump through the table, as HOL4's L3 model of x86-64 has them.

   Memory operands are a base register and a 32-bit displacement; the model's encode takes no displacement, one byte or four, by its
   value, and each lemma covers all three. A call is through rax: the model takes the address of a memory operand of call after the push,
   which is not what the processor does, so the shared code loads the address into rax first. *)
Theory x64Mem
Ancestors
  machine ntl x64_step x64Step x64Ops x64Check
Libs
  wordsLib blastLib x64_stepLib

(* ---- The machinery, as in x64Check ---- *)

val more = List.mapPartial (fn ((_, n), (th, _)) =>
  if String.isPrefix "e_" n andalso String.isSuffix "_def" n then SOME th else NONE) (DB.thy "x64");
val () = computeLib.add_funs ([x64Theory.encode_def, x64Theory.rex_prefix_def, x64Theory.not_byte_def, x64Theory.is_rax_def,
  x64Theory.xmm_mem_to_rm_def, x64Theory.encode_sse_binop_def, x64Theory.encode_sse_def, x64Theory.Zsize_width_def] @ more);

val encode_tm = prim_mk_const {Thy = "x64", Name = "encode"};
fun is_enc t = is_comb t andalso same_const (rator t) encode_tm;
val ENC_CONV =
  DEPTH_CONV (fn t => if is_enc t then (EVAL THENC SIMP_CONV (srw_ss()) [imm32_eqs] THENC EVAL) t else NO_CONV t);

val ms_tm = ``ms : x64_state``;
val s_tm = ``s : x64_state``;

fun inst_vals th =
  let fun one h = case total dest_eq h of
                    SOME (l, r) => if is_var r andalso not (Lib.mem (fst (dest_var r)) ["ms", "s"]) then SOME (r |-> l) else NONE
                  | NONE => NONE
  in INST (List.mapPartial one (hyp th)) th end;

fun dest_bytes_at t =
  case strip_comb t of
    (c, [_, _, l]) => if fst (dest_const c) = "bytes_at" then SOME (fst (listSyntax.dest_list l)) else NONE
  | _ => NONE
  handle HOL_ERR _ => NONE;

(* A byte of the code that is not a literal and stands alone is a one-byte displacement: the step library takes it wrapped in I. *)
fun wrap_lone bs =
  let val lit = wordsSyntax.is_n2w
      val n = length bs
      fun at i = List.nth (bs, i)
      fun lone i = not (lit (at i)) andalso (i = 0 orelse lit (at (i - 1))) andalso (i = n - 1 orelse lit (at (i + 1)))
  in List.tabulate (n, fn i => if lone i then combinSyntax.mk_I (at i) else at i) end;

val step_tac : tactic = fn (asl, w) =>
  let val bs = first (fn t => isSome (dest_bytes_at t)) asl |> dest_bytes_at |> valOf
      val th = x64_step (wrap_lone bs) |> INST [s_tm |-> ms_tm] |> inst_vals |> DISCH_ALL
               |> PURE_REWRITE_RULE [AND_IMP_INTRO, combinTheory.I_THM]
  in mp_tac th (asl, w) end;

val into_tac = RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >> step_tac >>
               (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]);
val done_tac = disch_then SUBST1_TAC >> simp [x64Theory.x64_state_component_equality, combinTheory.APPLY_UPDATE_THM];

(* A displacement: none, one byte or four. *)
fun use_tac q =
  qpat_assum q (fn th => RULE_ASSUM_TAC (fn a => if aconv (concl a) (concl th) then a else SIMP_RULE (srw_ss()) [th] a) >>
                         simp_tac (srw_ss()) [th]);
val disp_tac =
  Cases_on `(sw2sw d : word64) = 0w` >|
  [use_tac `sw2sw d = 0w`,
   use_tac `~(sw2sw d = 0w)` >>
   Cases_on `0xFFFFFFFFFFFFFF80w <= (sw2sw d : word64) /\ (sw2sw d : word64) <= 127w` >|
   [use_tac `0xFFFFFFFFFFFFFF80w <= _ /\ _` >>
    `sw2sw ((7 >< 0) d : word8) : word64 = sw2sw d` by (qpat_x_assum `0xFFFFFFFFFFFFFF80w <= _ /\ _` mp_tac >> BBLAST_TAC) >>
    pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> rewrite_tac [th] >> assume_tac th),
    use_tac `~(0xFFFFFFFFFFFFFF80w <= _ /\ _)`]];
val d8_tac = TRY (qpat_assum `sw2sw ((7 >< 0) d) = _` (fn th => rewrite_tac [th]));

(* ---- Moves through memory ---- *)

Definition ldm_def:
  ldm r b (d : word32) = Zmov (Z_ALWAYS, Z64, Zr_rm (r, Zm (NONE, ZregBase b, sw2sw d)))
End

Definition stm_def:
  stm b (d : word32) r = Zmov (Z_ALWAYS, Z64, Zrm_r (Zm (NONE, ZregBase b, sw2sw d), r))
End

(* The bases: rsp for the frame, rcx and rdx for the control block and the registers kept in it. *)
Definition base_ok_def:
  base_ok b <=> b = RSP \/ b = RCX \/ b = RDX
End

Theorem step_ldm:
  base_ok b /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (ldm r b d)) ==>
  NextStateX64 ms = SOME (ms with <| REG := (r =+ read_mem64 ms.MEM (ms.REG b + sw2sw d)) ms.REG ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (ldm r b d))) |>)
Proof
  rewrite_tac [base_ok_def, ldm_def] >> strip_tac >> rw [] >> Cases_on `r` >>
  RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >> disp_tac >> step_tac >> d8_tac >>
  (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >> done_tac
QED

Theorem step_stm:
  base_ok b /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (stm b d r)) ==>
  NextStateX64 ms = SOME (ms with <| MEM := write_mem64 ms.MEM (ms.REG b + sw2sw d) (ms.REG r) ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (stm b d r))) |>)
Proof
  rewrite_tac [base_ok_def, stm_def] >> strip_tac >> rw [] >> Cases_on `r` >>
  RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >> disp_tac >> step_tac >> d8_tac >>
  (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >> done_tac >>
  simp [write_mem64_def] >> rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >> BBLAST_TAC
QED

(* ---- The stack ---- *)

(* The registers the caller keeps, in the order of the pushes. *)
Definition callee_def:
  callee = [RBX; RBP; zR12; zR13; zR14; zR15]
End

Theorem step_push:
  MEM r callee /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zpush (Zrm (Zr r)))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RSP =+ ms.REG RSP - 8w) ms.REG ;
                                     MEM := write_mem64 ms.MEM (ms.REG RSP - 8w) (ms.REG r) ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (Zpush (Zrm (Zr r))))) |>)
Proof
  rewrite_tac [callee_def, listTheory.MEM] >> strip_tac >> rw [] >> into_tac >> done_tac >>
  simp [write_mem64_def] >> rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >> BBLAST_TAC
QED

Theorem step_pop:
  MEM r callee /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zpop (Zr r))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (r =+ read_mem64 ms.MEM (ms.REG RSP)) ((RSP =+ ms.REG RSP + 8w) ms.REG) ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (Zpop (Zr r)))) |>)
Proof
  rewrite_tac [callee_def, listTheory.MEM] >> strip_tac >> rw [] >> into_tac >> done_tac >>
  rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [read_mem64_def]
QED

(* lea rsp, [rsp + d]: the frame made or dropped, the flags left alone. *)
Theorem step_lea_sp:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zlea (Z64, Zr_rm (RSP, Zm (NONE, ZregBase RSP, sw2sw (d : word32)))))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RSP =+ ms.REG RSP + sw2sw d) ms.REG ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (Zlea (Z64, Zr_rm (RSP, Zm (NONE, ZregBase RSP, sw2sw d)))))) |>)
Proof
  strip_tac >> RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >> disp_tac >> step_tac >> d8_tac >>
  (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >> done_tac
QED

(* call rax, and ret. *)
Theorem step_call:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zcall (Zrm (Zr RAX)))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RSP =+ ms.REG RSP - 8w) ms.REG ;
                                     MEM := write_mem64 ms.MEM (ms.REG RSP - 8w) (ms.RIP + n2w (LENGTH (encode (Zcall (Zrm (Zr RAX)))))) ;
                                     RIP := ms.REG RAX |>)
Proof
  strip_tac >> into_tac >> done_tac >>
  simp [write_mem64_def] >> rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >> BBLAST_TAC
QED

Theorem step_ret:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zret 0w)) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RSP =+ ms.REG RSP + 8w) ms.REG ; RIP := read_mem64 ms.MEM (ms.REG RSP) |>)
Proof
  strip_tac >> into_tac >> done_tac >> rw [read_mem64_def]
QED

(* ---- The jump through the table ---- *)

Theorem step_jmp_rax:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zjmp (Zr RAX))) ==>
  NextStateX64 ms = SOME (ms with RIP := ms.REG RAX)
Proof
  strip_tac >> into_tac >> done_tac
QED

(* lea rcx, [rip + d]: from the end of the instruction. *)
Theorem step_lea_rip:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zlea (Z64, Zr_rm (RCX, Zm (NONE, ZripBase, sw2sw (d : word32)))))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RCX =+ ms.RIP + 7w + sw2sw d) ms.REG ; RIP := ms.RIP + 7w |>)
Proof
  strip_tac >> into_tac >> done_tac
QED

(* lea rax, [rcx + rax * 8]. *)
Theorem step_lea_idx:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zlea (Z64, Zr_rm (RAX, Zm (SOME (3w, RAX), ZregBase RCX, 0w))))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ ms.REG RCX + 8w * ms.REG RAX) ms.REG ; RIP := ms.RIP + 4w |>)
Proof
  strip_tac >> into_tac >> done_tac >> BBLAST_TAC
QED

(* mov r, r'. *)
Theorem step_mov_rr:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zr_rm (RDI, Zr RCX)))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RDI =+ ms.REG RCX) ms.REG ; RIP := ms.RIP + 3w |>)
Proof
  strip_tac >> into_tac >> done_tac
QED

(* mov rax, w: any 64-bit constant, the 10-byte form. *)
Theorem step_mov64:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, w)))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ w) ms.REG ; RIP := ms.RIP + 10w |>)
Proof
  strip_tac >> into_tac >> done_tac >> BBLAST_TAC
QED
