(* Backend B on x86-64 (docs/design/translator.md): the whole state relation, and the code that can leave a block before its end.

   The fuel charge, the bounds check and the zero test each compare and branch: to the next instruction when the block goes on, and
   else to an address of its own, where the hand-over of that instruction to vm_step starts. Each lemma says which of the two, by the
   condition nop_eval tests, and that the VM's whole state is in place either way, so the hand-over finds it. As on Arm64, the charge
   takes the fuel first and compares after, so its hand-over, and those of checks later in the block, give some back first.

   Code is bytes here: the model's encode of each instruction, and for a branch the model's own 32-bit form, e_jcc_rel32, whose length
   does not depend on how far it goes. *)
Theory x64Check
Ancestors
  machine ntl x64_step x64Step x64Ops
Libs
  wordsLib blastLib x64_stepLib

(* ---- The machinery, as in x64Step, with branches ---- *)

val more = List.mapPartial (fn ((_, n), (th, _)) =>
  if String.isPrefix "e_" n andalso String.isSuffix "_def" n then SOME th else NONE) (DB.thy "x64");
val () = computeLib.add_funs ([x64Theory.encode_def, x64Theory.rex_prefix_def, x64Theory.not_byte_def, x64Theory.is_rax_def,
  x64Theory.xmm_mem_to_rm_def, x64Theory.encode_sse_binop_def, x64Theory.encode_sse_def, x64Theory.Zsize_width_def] @ more);

val encode_tm = prim_mk_const {Thy = "x64", Name = "encode"};
val jcc_tm = prim_mk_const {Thy = "x64", Name = "e_jcc_rel32"};
fun is_enc t = is_comb t andalso (same_const (rator t) encode_tm orelse same_const (rator t) jcc_tm);
val ENC_CONV =
  DEPTH_CONV (fn t => if is_enc t then (EVAL THENC SIMP_CONV (srw_ss()) [imm32_eqs] THENC EVAL) t else NO_CONV t);

val ms_tm = ``ms : x64_state``;
val s_tm = ``s : x64_state``;

fun inst_vals th =
  let fun one h = case total dest_eq h of
                    SOME (l, r) => if is_var r andalso not (Lib.mem (fst (dest_var r)) ["ms", "s"]) then SOME (r |-> l) else NONE
                  | NONE => NONE
  in INST (List.mapPartial one (hyp th)) th end;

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

val step_tac : tactic = fn (asl, w) =>
  let val bs = first (fn t => isSome (dest_bytes_at t)) asl |> dest_bytes_at |> valOf
      val th = x64_step bs |> INST [s_tm |-> ms_tm] |> inst_vals |> inst_asl asl |> DISCH_ALL |> PURE_REWRITE_RULE [AND_IMP_INTRO]
  in mp_tac th (asl, w) end;

val into_tac = RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >> step_tac >>
               (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]);
val done_tac = disch_then SUBST1_TAC >> simp [x64Theory.x64_state_component_equality, combinTheory.APPLY_UPDATE_THM];

(* ---- Branches ---- *)

(* A branch by d from its end: jb, jae, je, jne or jmp, in the 32-bit form, 6 bytes, or 5 for jmp. *)
Definition jcc_def:
  jcc c (d : word32) = e_jcc_rel32 (Zjcc (c, sw2sw d))
End

Theorem jcc_len:
  LENGTH (jcc Z_B d) = 6 /\ LENGTH (jcc Z_NB d) = 6 /\ LENGTH (jcc Z_E d) = 6 /\ LENGTH (jcc Z_NE d) = 6 /\
  LENGTH (jcc Z_ALWAYS d) = 5
Proof
  rewrite_tac [jcc_def] >> CONV_TAC ENC_CONV >> simp []
QED

Theorem step_jb:
  x64_ok ms /\ ms.EFLAGS Z_CF = SOME b /\ bytes_at ms.MEM ms.RIP (jcc Z_B d) ==>
  NextStateX64 ms = SOME (ms with RIP := if b then ms.RIP + 6w + sw2sw d else ms.RIP + 6w)
Proof
  rewrite_tac [jcc_def] >> strip_tac >> into_tac >> done_tac
QED

Theorem step_jae:
  x64_ok ms /\ ms.EFLAGS Z_CF = SOME b /\ bytes_at ms.MEM ms.RIP (jcc Z_NB d) ==>
  NextStateX64 ms = SOME (ms with RIP := if b then ms.RIP + 6w else ms.RIP + 6w + sw2sw d)
Proof
  rewrite_tac [jcc_def] >> strip_tac >> into_tac >> done_tac >> rw []
QED

Theorem step_je:
  x64_ok ms /\ ms.EFLAGS Z_ZF = SOME b /\ bytes_at ms.MEM ms.RIP (jcc Z_E d) ==>
  NextStateX64 ms = SOME (ms with RIP := if b then ms.RIP + 6w + sw2sw d else ms.RIP + 6w)
Proof
  rewrite_tac [jcc_def] >> strip_tac >> into_tac >> done_tac
QED

Theorem step_jne:
  x64_ok ms /\ ms.EFLAGS Z_ZF = SOME b /\ bytes_at ms.MEM ms.RIP (jcc Z_NE d) ==>
  NextStateX64 ms = SOME (ms with RIP := if b then ms.RIP + 6w else ms.RIP + 6w + sw2sw d)
Proof
  rewrite_tac [jcc_def] >> strip_tac >> into_tac >> done_tac >> rw []
QED

Theorem step_jmp:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (jcc Z_ALWAYS d) ==>
  NextStateX64 ms = SOME (ms with RIP := ms.RIP + 5w + sw2sw d)
Proof
  rewrite_tac [jcc_def] >> strip_tac >> into_tac >> done_tac
QED

(* ---- Immediates ---- *)

(* The model's encode takes the 1-byte form of an immediate when it fits, else the 4-byte one: one case each. *)
val imm_tac =
  rpt strip_tac >> RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >>
  Cases_on `0xFFFFFFFFFFFFFF80w <= (sw2sw k : word64) /\ (sw2sw k : word64) <= 127w` >>
  pop_assum (fn th => RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [th]) >> assume_tac th) >> asm_rewrite_tac [] >>
  simp_tac (srw_ss()) [] >>
  step_tac >> (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >>
  TRY (`sw2sw ((7 >< 0) k : word8) : word64 = sw2sw k` by (qpat_x_assum `0xFFFFFFFFFFFFFF80w <= _ /\ _` mp_tac >> BBLAST_TAC) >>
       pop_assum (fn th => rewrite_tac [th])) >>
  done_tac;

(* sub r10, k: the charge. The carry says the fuel did not cover it. *)
Theorem step_sub10:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Zsub, Z64, Zrm_i (Zr zR10, sw2sw (k : word32))))) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ; REG := (zR10 =+ ms.REG zR10 - sw2sw k) ms.REG ;
                                          RIP := ms.RIP + n2w (LENGTH (encode (Zbinop (Zsub, Z64, Zrm_i (Zr zR10, sw2sw k))))) |>) /\
       fl Z_CF = SOME (ms.REG zR10 <+ sw2sw k)
Proof
  imm_tac
QED

(* add r, k, for r10 (the refund) and rax (an address's offset). *)
Theorem step_addi:
  (r = zR10 \/ r = RAX) /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Zadd, Z64, Zrm_i (Zr r, sw2sw (k : word32))))) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ; REG := (r =+ ms.REG r + sw2sw k) ms.REG ;
                                          RIP := ms.RIP + n2w (LENGTH (encode (Zbinop (Zadd, Z64, Zrm_i (Zr r, sw2sw k))))) |>)
Proof
  strip_tac >> rw [] >> imm_tac
QED

(* ---- Tests ---- *)

(* The bounds limits are in the frame, above the sixteen slots. *)
Definition lim_off_def:
  lim_off W8 = 144n /\ lim_off W16 = 152 /\ lim_off W32 = 160 /\ lim_off W64 = 168
End

Definition cmp_lim_def:
  cmp_lim wd = Zbinop (Zcmp, Z64, Zr_rm (RAX, Zm (NONE, ZregBase RSP, n2w (lim_off wd))))
End

(* cmp rax, [rsp + limit]. *)
Theorem step_cmp_lim:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (cmp_lim wd)) ==>
  NextStateX64 ms =
    SOME (ms with <| EFLAGS := cmp_flags ms.EFLAGS (ms.REG RAX) (read_mem64 ms.MEM (ms.REG RSP + n2w (lim_off wd))) ;
                     RIP := ms.RIP + 8w |>)
Proof
  Cases_on `wd` >> rewrite_tac [cmp_lim_def, lim_off_def] >> strip_tac >> into_tac >> done_tac >>
  simp [cmp_flags_def]
QED

Definition test_ins_def:
  test_ins = Zbinop (Ztest, Z64, Zrm_r (Zr RAX, RAX))
End

(* test rax, rax. *)
Theorem step_test:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode test_ins) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ; RIP := ms.RIP + 3w |>) /\ fl Z_ZF = SOME (ms.REG RAX = 0w)
Proof
  rewrite_tac [test_ins_def] >> strip_tac >> into_tac >> done_tac
QED

(* ---- The access, at [r11 + rax] ---- *)

Definition mref_def:
  mref = Zm (SOME (0w, RAX), ZregBase zR11, 0w)
End

(* A load zero-extends into rax; a store writes from rcx. *)
Definition load_ins_def:
  load_ins W8 = Zmovzx (Z8 F, Zr_rm (RAX, mref), Z64) /\
  load_ins W16 = Zmovzx (Z16, Zr_rm (RAX, mref), Z64) /\
  load_ins W32 = Zmov (Z_ALWAYS, Z32, Zr_rm (RAX, mref)) /\
  load_ins W64 = Zmov (Z_ALWAYS, Z64, Zr_rm (RAX, mref))
End

Definition store_ins_def:
  store_ins W8 = Zmov (Z_ALWAYS, Z8 F, Zrm_r (mref, RCX)) /\
  store_ins W16 = Zmov (Z_ALWAYS, Z16, Zrm_r (mref, RCX)) /\
  store_ins W32 = Zmov (Z_ALWAYS, Z32, Zrm_r (mref, RCX)) /\
  store_ins W64 = Zmov (Z_ALWAYS, Z64, Zrm_r (mref, RCX))
End

(* What they read and write, in the model's terms. *)
Definition mload_def:
  mload W8 m a = w2w (m a) /\
  mload W16 m a = w2w (read_mem16 m a) /\
  mload W32 m a = w2w (read_mem32 m a) /\
  mload W64 m a = read_mem64 m a
End

Definition mstore_def:
  mstore W8 m a (v : word64) = (a =+ w2w v) m /\
  mstore W16 m a v = write_mem16 m a (w2w v) /\
  mstore W32 m a v = write_mem32 m a (w2w v) /\
  mstore W64 m a v = write_mem64 m a v
End

Theorem step_load_mem:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (load_ins wd)) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ mload wd ms.MEM (ms.REG RAX + ms.REG zR11)) ms.REG ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (load_ins wd))) |>)
Proof
  Cases_on `wd` >> rewrite_tac [load_ins_def, mref_def, mload_def] >> strip_tac >> into_tac >> done_tac >>
  simp [read_mem16_def, read_mem32_def] >> BBLAST_TAC
QED

Theorem step_store_mem:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (store_ins wd)) ==>
  NextStateX64 ms = SOME (ms with <| MEM := mstore wd ms.MEM (ms.REG RAX + ms.REG zR11) (ms.REG RCX) ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (store_ins wd))) |>)
Proof
  Cases_on `wd` >> rewrite_tac [store_ins_def, mref_def, mstore_def] >> strip_tac >> into_tac >> done_tac >>
  simp [write_mem16_def, write_mem32_def, write_mem64_def] >> rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
  rw [] >> BBLAST_TAC
QED

Theorem mem_lens:
  LENGTH (encode (load_ins W8)) = 5 /\ LENGTH (encode (load_ins W16)) = 5 /\ LENGTH (encode (load_ins W32)) = 4 /\
  LENGTH (encode (load_ins W64)) = 4 /\ LENGTH (encode (store_ins W8)) = 4 /\ LENGTH (encode (store_ins W16)) = 5 /\
  LENGTH (encode (store_ins W32)) = 4 /\ LENGTH (encode (store_ins W64)) = 4 /\ LENGTH (encode test_ins) = 3 /\
  LENGTH (encode (cmp_lim wd)) = 8
Proof
  Cases_on `wd` >> rewrite_tac [load_ins_def, store_ins_def, mref_def, test_ins_def, cmp_lim_def, lim_off_def] >>
  CONV_TAC ENC_CONV >> simp []
QED

(* ---- Code as bytes ---- *)

Theorem bytes_at_append:
  !l1 a. bytes_at m a (l1 ++ l2) <=> bytes_at m a l1 /\ bytes_at m (a + n2w (LENGTH l1)) l2
Proof
  Induct >> asm_simp_tac (srw_ss()) [bytes_at_def] >> rpt strip_tac >> simp [wordsTheory.n2w_SUC] >> metis_tac []
QED

(* The bytes of a list of instructions. *)
Definition enc_all_def:
  enc_all is = FLAT (MAP encode is)
End

Theorem code_at_bytes:
  !is a. code_at m a is <=> bytes_at m a (enc_all is)
Proof
  Induct >> simp [code_at_def, enc_all_def, bytes_at_def, bytes_at_append] >> fs [enc_all_def]
QED

Theorem code_len_enc:
  !is. code_len is = LENGTH (enc_all is)
Proof
  Induct >> simp [code_len_def, enc_all_def] >> fs [enc_all_def]
QED

Theorem enc_all_append:
  enc_all (l1 ++ l2) = enc_all l1 ++ enc_all l2 /\ enc_all (i :: l) = encode i ++ enc_all l /\ enc_all [] = []
Proof
  simp [enc_all_def]
QED

(* ---- Ranges ---- *)

Definition in_rng_def:
  in_rng (a : word64) n (z : word64) <=> w2n (z - a) < n
End

Definition apart_def:
  apart a n b m <=> !z. ~(in_rng a n z /\ in_rng b m z)
End

Theorem in_rng_at:
  k < n /\ n <= dimword (:64) ==> in_rng a n (a + n2w k)
Proof
  rw [in_rng_def] >> `k < dimword (:64)` by decide_tac >> simp []
QED

Theorem read_mem64_same:
  (!i. i < 8 ==> m' (a + n2w i) = m (a + n2w i)) ==> read_mem64 m' a = read_mem64 m a
Proof
  strip_tac >> rewrite_tac [read_mem64_def] >>
  MAP_EVERY (fn i => first_assum (mp_tac o Q.SPEC `^(numSyntax.term_of_int i)`)) (List.tabulate (8, I)) >>
  simp_tac (srw_ss()) [] >> rpt strip_tac >> asm_rewrite_tac []
QED

(* ---- The whole state relation ---- *)

Definition lim_def:
  lim (p : prog) wd = p.mem_size + 1 - width_bytes wd
End

(* The frame from rsp: the sixteen slots, k at 128, the hand-over's address at 136, the limits at 144 to 168. *)
Definition frame_len_def:
  frame_len = 176n
End

(* What the code keeps for the whole run besides the VM's own state: the control block, where the registers are kept in it,
   the instance's memory (in r11), the hand-over's address, and the stack pointer. *)
Datatype:
  x64_ctx = <| cx_k : word64 ; cx_r : word64 ; cx_m : word64 ; cx_stp : word64 ; cx_sp : word64 |>
End

Definition x64_mem_def:
  x64_mem (p : prog) (s : state) ms <=>
    w2n (ms.REG zR11) + p.mem_size <= dimword (:64) /\ !k. k < p.mem_size ==> ms.MEM (ms.REG zR11 + n2w k) = s.mem k
End

(* Everything but the fuel. *)
Definition x64_st_def:
  x64_st vloc cx p (s : state) ms <=>
    vloc_ok vloc /\ x64_regs vloc s ms /\ x64_mem p s ms /\ x64_ok ms /\ p.mem_size + 1 < dimword (:64) /\
    ms.REG zR11 = cx.cx_m /\ ms.REG RSP = cx.cx_sp /\ apart cx.cx_m p.mem_size cx.cx_sp frame_len /\
    read_mem64 ms.MEM (cx.cx_sp + 128w) = cx.cx_k /\ read_mem64 ms.MEM (cx.cx_sp + 136w) = cx.cx_stp /\
    !wd. read_mem64 ms.MEM (cx.cx_sp + n2w (lim_off wd)) = n2w (lim p wd)
End

Definition x64_rel_def:
  x64_rel vloc cx p (s : state) ms <=> x64_st vloc cx p s ms /\ s.fuel < dimword (:64) /\ ms.REG zR10 = n2w s.fuel
End

(* Only rip, the flags and the scratch registers differ. *)
Definition x64_same_def:
  x64_same ms ms' <=> ms'.MEM = ms.MEM /\ x64_ok ms' /\ !r. r <> RAX /\ r <> RCX /\ r <> RDX ==> ms'.REG r = ms.REG r
End

(* What the code may write: the instance's memory and the slots. *)
Definition mine_def:
  mine cx (p : prog) z <=> in_rng cx.cx_m p.mem_size z \/ in_rng cx.cx_sp 128 z
End

Definition out_def:
  out cx p ms ms' <=> !z. ~mine cx p z ==> ms'.MEM z = ms.MEM z
End

Theorem out_same:
  ms'.MEM = ms.MEM ==> out cx p ms ms'
Proof
  rw [out_def]
QED

Theorem out_trans:
  out cx p ms ms1 /\ out cx p ms1 ms2 ==> out cx p ms ms2
Proof
  rw [out_def]
QED

Theorem same_trans:
  x64_same ms ms1 /\ x64_same ms1 ms2 ==> x64_same ms ms2
Proof
  rw [x64_same_def]
QED

Theorem pool_not[local]:
  MEM r pool ==> r <> RAX /\ r <> RCX /\ r <> RDX /\ r <> RSP /\ r <> zR10 /\ r <> zR11
Proof
  rw [pool_def] >> rw []
QED

(* A place reads the same when the registers outside the scratch ones, rsp among them, and the memory of the slots are the same. *)
Theorem loc_val_kept:
  loc_ok l /\ ms'.REG RSP = ms.REG RSP /\ (!r. MEM r pool ==> ms'.REG r = ms.REG r) /\
  (!z. in_rng (ms.REG RSP) 128 z ==> ms'.MEM z = ms.MEM z) ==> loc_val ms' l = loc_val ms l
Proof
  Cases_on `l` >> rw [loc_ok_def, loc_val_def, slot_def] >> irule read_mem64_same >> rpt strip_tac >>
  first_x_assum irule >> simp [in_rng_def, wordsTheory.word_add_n2w]
QED

Theorem regs_kept:
  vloc_ok vloc /\ x64_regs vloc s ms /\ ms'.REG RSP = ms.REG RSP /\ (!r. MEM r pool ==> ms'.REG r = ms.REG r) /\
  (!z. in_rng (ms.REG RSP) 128 z ==> ms'.MEM z = ms.MEM z) ==> x64_regs vloc s ms'
Proof
  rw [x64_regs_def, vloc_ok_def] >> `loc_ok (vloc j)` by metis_tac [] >>
  `loc_val ms' (vloc j) = loc_val ms (vloc j)` by (irule loc_val_kept >> asm_rewrite_tac [] >> metis_tac []) >>
  metis_tac []
QED

(* The frame's words above the slots, read the same when the memory outside the instance's is the same. *)
Theorem frame_kept:
  apart cx.cx_m p.mem_size cx.cx_sp frame_len /\ (!z. ~in_rng cx.cx_m p.mem_size z /\ ~in_rng cx.cx_sp 128 z ==> m' z = m z) /\
  128 <= d /\ d + 8 <= frame_len ==> read_mem64 m' (cx.cx_sp + n2w d) = read_mem64 m (cx.cx_sp + n2w d)
Proof
  rw [frame_len_def] >> irule read_mem64_same >> rpt strip_tac >> first_x_assum irule >>
  conj_tac >- (fs [apart_def, in_rng_def] >> first_x_assum (qspec_then `n2w d + cx.cx_sp + n2w i` mp_tac) >>
               simp [wordsTheory.word_add_n2w]) >>
  simp [in_rng_def, wordsTheory.word_add_n2w]
QED


Theorem mem_same[local]:
  x64_mem p s ms /\ ms'.MEM = ms.MEM /\ ms'.REG zR11 = ms.REG zR11 ==> x64_mem p s ms'
Proof
  rw [x64_mem_def]
QED

Theorem st_kept:
  x64_st vloc cx p s ms /\ x64_ok ms' /\ ms'.REG RSP = ms.REG RSP /\ ms'.REG zR11 = ms.REG zR11 /\
  out cx p ms ms' /\ x64_regs vloc s' ms' /\ x64_mem p s' ms' ==> x64_st vloc cx p s' ms'
Proof
  rw [x64_st_def] >>
  `!d. 128 <= d /\ d + 8 <= frame_len ==> read_mem64 ms'.MEM (cx.cx_sp + n2w d) = read_mem64 ms.MEM (cx.cx_sp + n2w d)`
    by (rpt strip_tac >> irule frame_kept >> asm_rewrite_tac [] >> qexists_tac `p` >> fs [out_def, mine_def] >> metis_tac []) >>
  TRY (first_x_assum (qspec_then `128` mp_tac) >> simp [frame_len_def] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `136` mp_tac) >> simp [frame_len_def] >> NO_TAC) >>
  qpat_x_assum `!wd. read_mem64 ms.MEM _ = n2w _` (qspec_then `wd` assume_tac) >>
  `n2w (lim_off wd) + cx.cx_sp = cx.cx_sp + n2w (lim_off wd)` by MATCH_ACCEPT_TAC wordsTheory.WORD_ADD_COMM >>
  pop_assum (fn eq => RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq]) >> PURE_REWRITE_TAC [eq]) >>
  first_x_assum (qspec_then `lim_off wd` mp_tac) >> impl_tac >- (Cases_on `wd` >> simp [lim_off_def, frame_len_def]) >>
  disch_then SUBST1_TAC >> first_assum ACCEPT_TAC
QED



Theorem st_same:
  x64_st vloc cx p s ms /\ x64_same ms ms' ==> x64_st vloc cx p s ms'
Proof
  strip_tac >> `x64_regs vloc s ms /\ x64_mem p s ms /\ vloc_ok vloc` by fs [x64_st_def] >>
  irule st_kept >> rpt conj_tac
  >- fs [x64_same_def, x64_ok_def]
  >- (irule mem_same >> qexists_tac `ms` >> fs [x64_same_def, x64_ok_def])
  >- (irule regs_kept >> asm_rewrite_tac [] >> qexists_tac `ms` >> fs [x64_same_def, x64_ok_def] >> metis_tac [pool_not])
  >> qexists_tac `ms` >> qexists_tac `s` >> fs [x64_same_def, out_def] >> metis_tac [pool_not]
QED

Theorem rel_same:
  x64_rel vloc cx p s ms /\ x64_same ms ms' ==> x64_rel vloc cx p s ms'
Proof
  rw [x64_rel_def] >- metis_tac [st_same] >> fs [x64_same_def]
QED

(* The fuel register alone changed. *)
Theorem st_fuel:
  x64_st vloc cx p s ms /\ x64_ok ms' /\ ms'.MEM = ms.MEM /\ (!r. r <> zR10 ==> ms'.REG r = ms.REG r) ==> x64_st vloc cx p s ms'
Proof
  strip_tac >> `x64_regs vloc s ms /\ x64_mem p s ms /\ vloc_ok vloc` by fs [x64_st_def] >>
  irule st_kept >> rpt conj_tac
  >- fs [x64_ok_def]
  >- (irule mem_same >> qexists_tac `ms` >> fs [x64_ok_def])
  >- (irule regs_kept >> asm_rewrite_tac [] >> qexists_tac `ms` >> fs [x64_ok_def] >> metis_tac [pool_not])
  >> qexists_tac `ms` >> qexists_tac `s` >> fs [out_def] >> metis_tac [pool_not]
QED

Theorem rtc1:
  NextStateX64 a = SOME b ==> RTC x64_next a b
Proof
  rw [] >> irule relationTheory.RTC_SINGLE >> simp [x64_next_def]
QED

Theorem rtc_trans:
  RTC x64_next x y /\ RTC x64_next y z ==> RTC x64_next x z
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

Theorem rtc_step:
  NextStateX64 a = SOME b /\ RTC x64_next b c ==> RTC x64_next a c
Proof
  rw [] >> irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `b` >> simp [x64_next_def]
QED

Theorem nrc_rtc:
  NRC x64_next n a b ==> RTC x64_next a b
Proof
  metis_tac [arithmeticTheory.NRC_RTC]
QED

(* ---- The fuel charge ---- *)

(* A 31-bit count as the sign-extended 32-bit immediate the code has. *)
Theorem imm31:
  n < 2 ** 31 ==> sw2sw (n2w n : word32) = n2w n : word64
Proof
  strip_tac >> `!w : word32. w <+ 0x80000000w ==> sw2sw w = w2w w : word64` by BBLAST_TAC >>
  pop_assum (qspec_then `n2w n` mp_tac) >> impl_tac >- fs [wordsTheory.word_lo_n2w] >>
  simp [wordsTheory.w2w_n2w, bitTheory.BITS_ZERO3] >> `n < 4294967296` by fs [] >> simp [arithmeticTheory.LESS_MOD]
QED

(* NCharge n: sub r10, n; jb to the hand-over. *)
Definition charge_code_def:
  charge_code n d = encode (Zbinop (Zsub, Z64, Zrm_i (Zr zR10, sw2sw (n2w n : word32)))) ++ jcc Z_B d
End

(* What a hand-over gives back first: add r10, n. *)
Definition refund_code_def:
  refund_code n = encode (Zbinop (Zadd, Z64, Zrm_i (Zr zR10, sw2sw (n2w n : word32))))
End

(* The branch is taken when the fuel does not cover the charge, with the charge taken off modulo 2^64 either way. *)
Theorem charge_correct:
  n < 2 ** 31 /\ x64_rel vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (charge_code n d) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_st vloc cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.REG zR10 = n2w s.fuel - n2w n /\
        ms'.RIP = if s.fuel < n then ms.RIP + n2w (LENGTH (charge_code n d)) + sw2sw d
                  else ms.RIP + n2w (LENGTH (charge_code n d))
Proof
  rewrite_tac [x64_rel_def, charge_code_def, bytes_at_append] >> strip_tac >> `x64_ok ms` by fs [x64_st_def] >>
  drule_all step_sub10 >> strip_tac >>
  `sw2sw (n2w n : word32) = n2w n : word64` by simp [imm31] >>
  pop_assum (fn eq => RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq]) >> PURE_REWRITE_TAC [eq]) >>
  qabbrev_tac `L = LENGTH (encode (Zbinop (Zsub,Z64,Zrm_i (Zr zR10,n2w n))))` >>
  qabbrev_tac `ms1 = ms with <|EFLAGS := fl; REG := (zR10 =+ ms.REG zR10 - n2w n) ms.REG; RIP := ms.RIP + n2w L|>` >>
  `ms1.EFLAGS Z_CF = SOME (n2w s.fuel <+ (n2w n : word64))` by (qunabbrev_tac `ms1` >> fs []) >>
  `x64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.REG zR10 = n2w s.fuel - n2w n /\ ms1.RIP = ms.RIP + n2w L /\
   (!r. r <> zR10 ==> ms1.REG r = ms.REG r)`
     by (qunabbrev_tac `ms1` >> asm_simp_tac std_ss [x64_ok_def, combinTheory.APPLY_UPDATE_THM, x64Theory.x64_state_accfupds,
                                                     combinTheory.K_THM] >> fs [x64_ok_def]) >>
  `bytes_at ms1.MEM ms1.RIP (jcc Z_B d)` by asm_rewrite_tac [] >>
  drule_all step_jb >> strip_tac >>
  qexists_tac `ms1 with RIP := if n2w s.fuel <+ (n2w n : word64) then ms1.RIP + 6w + sw2sw d else ms1.RIP + 6w` >>
  `s.fuel < n <=> n2w s.fuel <+ (n2w n : word64)` by (rewrite_tac [wordsTheory.word_lo_n2w] >> fs []) >>
  rpt conj_tac
  >- (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (irule st_fuel >> rpt conj_tac >> TRY (qexists_tac `ms`) >> fs [x64_ok_def])
  >- fs []
  >- fs []
  >> fs [listTheory.LENGTH_APPEND, jcc_len, Abbr `L`] >> rw [] >> simp [GSYM wordsTheory.word_add_n2w]
QED

(* The relation reads the VM state's registers and memory only. *)
Theorem st_vm:
  s'.regs = s.regs /\ s'.mem = s.mem ==> (x64_st vloc cx p s' ms <=> x64_st vloc cx p s ms)
Proof
  strip_tac >> asm_simp_tac std_ss [x64_st_def, x64_regs_def, x64_mem_def]
QED

(* When it does cover it, the state is the one NCharge leaves. *)
Theorem charge_done:
  ~(s.fuel < n) /\ s.fuel < dimword (:64) /\ x64_st vloc cx p s ms /\ ms.REG zR10 = n2w s.fuel - n2w n ==>
  x64_rel vloc cx p (s with fuel := s.fuel - n) ms
Proof
  rewrite_tac [x64_rel_def] >> strip_tac >> rpt conj_tac
  >- (`x64_st vloc cx p (s with fuel := s.fuel - n) ms <=> x64_st vloc cx p s ms` by (irule st_vm >> simp []) >> fs [])
  >- fs []
  >> `n <= s.fuel` by decide_tac >> asm_simp_tac std_ss [GSYM wordsTheory.n2w_sub] >> simp []
QED

(* When it does not, or when a later instruction of the block is handed over, the refund gives the hand-over the fuel the machine
   has at that instruction. *)
Theorem refund_correct:
  n < 2 ** 31 /\ x64_st vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (refund_code n) /\ s.fuel < dimword (:64) /\
  ms.REG zR10 = n2w s.fuel - n2w n ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.RIP = ms.RIP + n2w (LENGTH (refund_code n))
Proof
  rewrite_tac [refund_code_def] >> strip_tac >> `x64_ok ms` by fs [x64_st_def] >>
  mp_tac (Q.INST [`r` |-> `zR10`, `k` |-> `n2w n`] step_addi) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  `sw2sw (n2w n : word32) = n2w n : word64` by simp [imm31] >>
  pop_assum (fn eq => RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq]) >> PURE_REWRITE_TAC [eq]) >>
  qabbrev_tac `ms1 = ms with <|EFLAGS := fl; REG := (zR10 =+ ms.REG zR10 + n2w n) ms.REG;
                               RIP := ms.RIP + n2w (LENGTH (encode (Zbinop (Zadd,Z64,Zrm_i (Zr zR10,n2w n)))))|>` >>
  qexists_tac `ms1` >>
  `ms1.REG zR10 = n2w s.fuel /\ x64_ok ms1 /\ ms1.MEM = ms.MEM /\ (!r. r <> zR10 ==> ms1.REG r = ms.REG r)`
    by (qunabbrev_tac `ms1` >> asm_simp_tac std_ss [x64_ok_def, combinTheory.APPLY_UPDATE_THM, x64Theory.x64_state_accfupds,
                                                    combinTheory.K_THM, wordsTheory.WORD_SUB_ADD] >> fs [x64_ok_def]) >>
  rpt conj_tac
  >- (irule rtc1 >> asm_rewrite_tac [])
  >- (rewrite_tac [x64_rel_def] >> asm_rewrite_tac [] >> irule st_fuel >> rpt conj_tac >> TRY (qexists_tac `ms`) >> fs [])
  >- asm_rewrite_tac []
  >> qunabbrev_tac `ms1` >> simp []
QED

(* ---- The bounds check ---- *)

Theorem same_upd:
  x64_ok ms /\ (r = RAX \/ r = RCX \/ r = RDX) ==>
  x64_same ms (ms with <| REG := (r =+ v) ms.REG ; RIP := pc |>) /\
  x64_same ms (ms with <| EFLAGS := fl ; REG := (r =+ v) ms.REG ; RIP := pc |>) /\
  x64_same ms (ms with <| EFLAGS := fl ; RIP := pc |>) /\ x64_same ms (ms with RIP := pc)
Proof
  rw [x64_same_def, x64_ok_def, combinTheory.APPLY_UPDATE_THM] >> fs [x64_ok_def]
QED

Theorem lim_test[local]:
  p.mem_size + 1 < dimword (:64) ==> ((x : word64) <+ n2w (lim p wd) <=> w2n x + width_bytes wd <= p.mem_size)
Proof
  strip_tac >> `lim p wd < dimword (:64)` by (fs [lim_def] >> decide_tac) >>
  asm_simp_tac std_ss [wordsTheory.WORD_LO, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  simp_tac std_ss [lim_def] >> decide_tac
QED

(* The address is in rax already. cmp rax, the width's limit; jae to the hand-over. *)
Definition check_code_def:
  check_code wd d = encode (cmp_lim wd) ++ jcc Z_NB d
End

Theorem check_len:
  LENGTH (check_code wd d) = 14
Proof
  simp [check_code_def, mem_lens, jcc_len]
QED

Theorem check_correct:
  x64_st vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (check_code wd d) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_same ms ms' /\ ms'.REG = ms.REG /\
        ms'.RIP = if w2n (ms.REG RAX) + width_bytes wd <= p.mem_size then ms.RIP + 14w else ms.RIP + 14w + sw2sw d
Proof
  rewrite_tac [check_code_def, bytes_at_append, mem_lens] >> strip_tac >>
  `x64_ok ms /\ p.mem_size + 1 < dimword (:64)` by fs [x64_st_def] >>
  `read_mem64 ms.MEM (ms.REG RSP + n2w (lim_off wd)) = n2w (lim p wd)` by fs [x64_st_def] >>
  drule_all step_cmp_lim >> strip_tac >>
  qabbrev_tac `ms1 = ms with <|EFLAGS := cmp_flags ms.EFLAGS (ms.REG RAX) (n2w (lim p wd)); RIP := ms.RIP + 8w|>` >>
  `NextStateX64 ms = SOME ms1` by (qunabbrev_tac `ms1` >> fs []) >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `b` |-> `ms.REG RAX <+ n2w (lim p wd)`] step_jae) >>
  impl_tac >- (qunabbrev_tac `ms1` >> fs [x64_ok_def, cmp_flags_def, combinTheory.APPLY_UPDATE_THM]) >> strip_tac >>
  qexists_tac `ms1 with RIP := if ms.REG RAX <+ n2w (lim p wd) then ms1.RIP + 6w else ms1.RIP + 6w + sw2sw d` >>
  mp_tac (Q.INST [`x` |-> `ms.REG RAX`] lim_test) >> impl_tac >- asm_rewrite_tac [] >> disch_then SUBST_ALL_TAC >>
  rpt conj_tac
  >- (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (qunabbrev_tac `ms1` >> rw [same_upd] >> fs [x64_same_def, x64_ok_def])
  >- (qunabbrev_tac `ms1` >> simp [])
  >> qunabbrev_tac `ms1` >> rw [] >> simp []
QED

(* ---- The address ---- *)

(* rax := the base register + the offset: a move, and an add unless the offset is 0. *)
Definition addr_code_def:
  addr_code vloc b (imm : word32) =
    ld RAX (vloc b) :: if imm = 0w then [] else [Zbinop (Zadd, Z64, Zrm_i (Zr RAX, sw2sw imm))]
End

Theorem addr_correct:
  vloc_ok vloc /\ b < 16 /\ x64_regs vloc s ms /\ x64_ok ms /\ code_at ms.MEM ms.RIP (addr_code vloc b imm) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_same ms ms' /\ ms'.REG RAX = s.regs b + sw2sw imm /\
        ms'.RIP = ms.RIP + n2w (code_len (addr_code vloc b imm))
Proof
  strip_tac >> `loc_ok (vloc b) /\ loc_val ms (vloc b) = s.regs b` by fs [vloc_ok_def, x64_regs_def] >>
  qpat_x_assum `code_at _ _ _` mp_tac >> rewrite_tac [addr_code_def, code_at_def, code_len_def, ld_def] >> strip_tac >>
  mp_tac (Q.INST [`l` |-> `(vloc : num -> loc) (b : num)`, `t` |-> `RAX`] step_load) >> impl_tac >- asm_rewrite_tac [] >>
  asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `L = LENGTH (encode (Zmov (Z_ALWAYS,Z64,Zr_rm (RAX,loc_rm (vloc b)))))` >>
  qabbrev_tac `ms1 = ms with <|REG := (RAX =+ s.regs b) ms.REG; RIP := ms.RIP + n2w L|>` >>
  `x64_same ms ms1` by (qunabbrev_tac `ms1` >> simp [same_upd]) >>
  `ms1.REG RAX = s.regs b /\ ms1.RIP = ms.RIP + n2w L /\ ms1.MEM = ms.MEM /\ x64_ok ms1`
    by (qunabbrev_tac `ms1` >> simp [combinTheory.APPLY_UPDATE_THM] >> fs [x64_ok_def]) >>
  Cases_on `imm = 0w` >> qpat_x_assum `code_at _ _ (if _ then _ else _)` mp_tac >>
  asm_rewrite_tac [code_at_def, code_len_def] >> rpt strip_tac
  >- (qexists_tac `ms1` >> rpt conj_tac
      >- (irule rtc1 >> asm_rewrite_tac [])
      >- asm_rewrite_tac []
      >- simp []
      >> simp []) >>
  `bytes_at ms1.MEM ms1.RIP (encode (Zbinop (Zadd,Z64,Zrm_i (Zr RAX,sw2sw imm))))` by asm_rewrite_tac [] >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `r` |-> `RAX`, `k` |-> `imm`] step_addi) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `ms1 with <|EFLAGS := fl; REG := (RAX =+ ms1.REG RAX + sw2sw imm) ms1.REG;
                          RIP := ms1.RIP + n2w (LENGTH (encode (Zbinop (Zadd,Z64,Zrm_i (Zr RAX,sw2sw imm)))))|>` >>
  rpt conj_tac
  >- (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (irule same_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> fs [x64_same_def, x64_ok_def, combinTheory.APPLY_UPDATE_THM])
  >- simp [combinTheory.APPLY_UPDATE_THM]
  >> asm_simp_tac (srw_ss()) [GSYM wordsTheory.word_add_n2w]
QED

(* The address, its check, and the hand-over when it fails. *)
Definition guard_code_def:
  guard_code vloc wd b imm d = enc_all (addr_code vloc b imm) ++ check_code wd d
End

Theorem guard_correct:
  b < 16 /\ x64_rel vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (guard_code vloc wd b imm d) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p s ms' /\ x64_same ms ms' /\ ms'.REG RAX = s.regs b + sw2sw imm /\
        ms'.RIP = if in_bounds p (ea s b imm) (width_bytes wd) then ms.RIP + n2w (LENGTH (guard_code vloc wd b imm d))
                  else ms.RIP + n2w (LENGTH (guard_code vloc wd b imm d)) + sw2sw d
Proof
  rewrite_tac [guard_code_def, bytes_at_append, GSYM code_at_bytes, listTheory.LENGTH_APPEND, check_len, GSYM code_len_enc] >>
  strip_tac >> `x64_st vloc cx p s ms /\ vloc_ok vloc /\ x64_regs vloc s ms /\ x64_ok ms` by fs [x64_rel_def, x64_st_def] >>
  drule_all addr_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `x64_st vloc cx p s ms1` by metis_tac [st_same] >>
  `ms1.MEM = ms.MEM` by fs [x64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`] check_correct) >> impl_tac >- fs [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >>
  `x64_same ms ms2` by (irule same_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- metis_tac [rel_same]
  >- asm_rewrite_tac []
  >- fs []
  >> asm_rewrite_tac [in_bounds_def, ea_def] >> rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* ---- Writing a VM register ---- *)

Theorem slot_far[local]:
  apart cx.cx_m p.mem_size cx.cx_sp frame_len /\ in_rng cx.cx_m p.mem_size z ==> w2n (z - cx.cx_sp) >= 128
Proof
  rw [apart_def, frame_len_def] >> first_x_assum (qspec_then `z` mp_tac) >> fs [in_rng_def]
QED

Theorem in_rng_at2[local]:
  k < n /\ n <= dimword (:64) ==> in_rng a n (n2w k + a)
Proof
  metis_tac [in_rng_at, wordsTheory.WORD_ADD_COMM]
QED

(* The relation, after code that keeps what x64_keeps says. *)
Theorem rel_keeps:
  x64_rel vloc cx p s ms /\ x64_keeps vloc ms ms' /\ x64_regs vloc s' ms' /\ s'.mem = s.mem /\ s'.fuel = s.fuel ==>
  x64_rel vloc cx p s' ms' /\ out cx p ms ms'
Proof
  strip_tac >> `x64_st vloc cx p s ms /\ vloc_ok vloc /\ x64_mem p s ms` by fs [x64_rel_def, x64_st_def] >>
  `apart cx.cx_m p.mem_size cx.cx_sp frame_len /\ ms.REG RSP = cx.cx_sp /\ ms.REG zR11 = cx.cx_m` by fs [x64_st_def] >>
  `!r. (r = zR10 \/ r = zR11) ==> ms'.REG r = ms.REG r`
    by (rpt strip_tac >> qpat_x_assum `x64_keeps _ _ _` mp_tac >> rewrite_tac [x64_keeps_def] >> strip_tac >>
        first_x_assum irule >> asm_rewrite_tac [] >> rpt strip_tac >>
        `loc_ok (vloc j)` by fs [vloc_ok_def] >> rfs [loc_ok_def] >> imp_res_tac pool_not >> fs []) >>
  `ms'.REG RSP = ms.REG RSP /\ x64_ok ms' /\ !z. ~in_rng cx.cx_sp 128 z ==> ms'.MEM z = ms.MEM z`
    by fs [x64_keeps_def, in_slots_def, in_rng_def] >>
  `out cx p ms ms'` by (rw [out_def, mine_def] >> fs []) >>
  asm_rewrite_tac [] >> fs [x64_rel_def] >>
  irule st_kept >> rpt conj_tac >> TRY (qexists_tac `ms` >> qexists_tac `s`) >> asm_rewrite_tac [] >>
  TRY (metis_tac [] >> NO_TAC) >>
  qpat_x_assum `x64_mem p s ms` mp_tac >> rewrite_tac [x64_mem_def] >> strip_tac >>
  `ms'.REG zR11 = ms.REG zR11` by metis_tac [] >> asm_rewrite_tac [] >> rpt strip_tac >- metis_tac [] >>
  `p.mem_size <= dimword (:64)` by (qpat_x_assum `w2n _ + p.mem_size <= _` mp_tac >> decide_tac) >>
  `in_rng cx.cx_m p.mem_size (cx.cx_m + n2w k)` by (irule in_rng_at >> asm_rewrite_tac []) >>
  `~in_rng cx.cx_sp 128 (cx.cx_m + n2w k)`
    by (qpat_x_assum `apart _ _ _ _` (qspec_then `cx.cx_m + n2w k` mp_tac o REWRITE_RULE [apart_def]) >>
        qpat_x_assum `in_rng _ _ _` mp_tac >> rewrite_tac [frame_len_def, in_rng_def] >> decide_tac) >>
  metis_tac []
QED

Theorem keeps_set2[local]:
  vloc_ok vloc /\ (a : num) < 16 /\ x64_ok ms ==> x64_keeps vloc ms (loc_set ms (vloc a) v with RIP := pc)
Proof
  rpt strip_tac >> `loc_ok (vloc a)` by fs [vloc_ok_def] >> Cases_on `vloc a` >> fs [loc_ok_def]
  >- (fs [pool_def] >>
      rw [x64_keeps_def, loc_set_def, x64_ok_def, combinTheory.APPLY_UPDATE_THM] >> fs [x64_ok_def] >> metis_tac [])
  >> rw [x64_keeps_def, loc_set_def, x64_ok_def, in_slots_def, slot_def] >> fs [x64_ok_def] >>
  mp_tac (Q.INST [`j` |-> `n`, `rsp` |-> `ms.REG RSP`, `m` |-> `ms.MEM`, `a` |-> `a'`] write_slot_out) >> simp []
QED

(* The relation, after a VM register is written in its place. *)
Theorem rel_set:
  x64_rel vloc cx p s ms /\ a < 16 ==>
  x64_rel vloc cx p (set_r s a v) (loc_set ms (vloc a) v with RIP := pc) /\ out cx p ms (loc_set ms (vloc a) v with RIP := pc)
Proof
  strip_tac >> `vloc_ok vloc /\ x64_regs vloc s ms /\ x64_ok ms` by fs [x64_rel_def, x64_st_def] >>
  `x64_keeps vloc ms (loc_set ms (vloc a) v with RIP := pc)` by (irule keeps_set2 >> asm_rewrite_tac []) >>
  `x64_regs vloc (set_r s a v) (loc_set ms (vloc a) v with RIP := pc)` by (irule regs_set >> asm_rewrite_tac []) >>
  `(set_r s a v).mem = s.mem /\ (set_r s a v).fuel = s.fuel` by simp [set_r_def] >>
  metis_tac [rel_keeps]
QED

(* ---- The access itself, from the address in rax ---- *)

Theorem mem_bytes[local]:
  x64_mem p s ms /\ w2n (x : word64) + n <= p.mem_size /\ k < n ==> ms.MEM (x + ms.REG zR11 + n2w k) = s.mem (w2n x + k)
Proof
  rw [x64_mem_def] >> first_x_assum (qspec_then `w2n x + k` mp_tac) >>
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >> metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]
QED

fun bytes_tac n =
  MAP_EVERY (fn k => mp_tac (INST [``k:num`` |-> numSyntax.term_of_int k, ``n:num`` |-> numSyntax.term_of_int n] mem_bytes) >>
                     impl_tac >- fs [] >>
                     disch_then (assume_tac o REWRITE_RULE [wordsTheory.WORD_ADD_0, arithmeticTheory.ADD_0]))
    (List.tabulate (n, I)) >>
  rewrite_tac [read_mem16_def, read_mem32_def, read_mem64_def] >> asm_rewrite_tac [] >>
  CONV_TAC (RAND_CONV EVAL) >> simp [] >> BBLAST_TAC;

(* What the model reads at x + r11 is load_le of the instance's bytes from w2n x. *)
Theorem mload_le:
  x64_mem p s ms /\ w2n (x : word64) + width_bytes wd <= p.mem_size ==>
  mload wd ms.MEM (x + ms.REG zR11) = load_le s.mem (w2n x) (width_bytes wd)
Proof
  Cases_on `wd` >> rewrite_tac [width_bytes_def, mload_def] >> strip_tac
  >- bytes_tac 1 >- bytes_tac 2 >- bytes_tac 4 >> bytes_tac 8
QED

Theorem key_eq[local]:
  k < dimword (:64) /\ w2n (x : word64) + j < dimword (:64) ==> ((x + base + n2w j = base + n2w k) <=> (k = w2n x + j))
Proof
  strip_tac >>
  `!a b c d : word64. a + b + c = b + d <=> a + c = d` by BBLAST_TAC >>
  pop_assum (fn th => rewrite_tac [th]) >>
  `x + n2w j = n2w (w2n x + j)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >>
  asm_rewrite_tac [] >> fs [wordsTheory.n2w_11, arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem key_eq0[local]:
  k < dimword (:64) /\ w2n (x : word64) < dimword (:64) ==> ((x + base = base + n2w k) <=> (k = w2n x))
Proof
  strip_tac >> `!a b d : word64. a + b = b + d <=> a = d` by BBLAST_TAC >> pop_assum (fn th => rewrite_tac [th]) >>
  Cases_on `x` >> fs [wordsTheory.n2w_11, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >> decide_tac
QED

(* n bytes of v written at x + r11, as the model's store writes them, are mem_write of the instance's memory at w2n x. *)
fun write_tac n =
  let val nt = numSyntax.term_of_int n in
  rpt strip_tac >> qpat_x_assum `x64_mem _ _ _` (strip_assume_tac o REWRITE_RULE [x64_mem_def]) >>
  REWRITE_TAC [x64_mem_def] >> SIMP_TAC std_ss [machineTheory.state_accfupds, combinTheory.K_THM] >>
  conj_tac >- (asm_rewrite_tac [] >> decide_tac) >> rpt strip_tac >>
  `k < dimword (:64) /\ w2n x + ^nt <= dimword (:64)` by (fs [] >> decide_tac) >>
  asm_rewrite_tac [combinTheory.APPLY_UPDATE_THM, mem_write_def] >> BETA_TAC >>
  MAP_EVERY (fn j => let val jt = numSyntax.term_of_int j in
      if j = 0 then (mp_tac (Q.INST [`base` |-> `ms.REG zR11`] key_eq0) >> impl_tac >- decide_tac >>
                     disch_then SUBST1_TAC)
      else (mp_tac (Q.INST [`j` |-> `^jt`, `base` |-> `ms.REG zR11`] key_eq) >> impl_tac >- decide_tac >>
            disch_then SUBST1_TAC) end)
    (List.tabulate (n, I)) >>
  rw [] >> fs [byte_of_def] >> TRY BBLAST_TAC >> rfs []
  end;

Theorem mstore_mem:
  x64_mem p s ms /\ w2n (x : word64) + width_bytes wd <= p.mem_size /\ ms'.REG zR11 = ms.REG zR11 /\
  ms'.MEM = mstore wd ms.MEM (x + ms.REG zR11) v ==>
  x64_mem p (s with mem := mem_write s.mem (w2n x) (width_bytes wd) v) ms'
Proof
  Cases_on `wd` >> rewrite_tac [width_bytes_def, mstore_def, write_mem16_def, write_mem32_def, write_mem64_def]
  >- write_tac 1 >- write_tac 2 >- write_tac 4 >> write_tac 8
QED

(* A store leaves alone every address outside the instance's memory. *)
Theorem mstore_out:
  w2n (x : word64) + width_bytes wd <= n /\ n < dimword (:64) /\ ~in_rng c n z ==> mstore wd m (x + c) v z = m z
Proof
  strip_tac >>
  `!k. k < width_bytes wd ==> x + c + n2w k <> z`
    by (rpt strip_tac >> qpat_x_assum `~in_rng _ _ _` mp_tac >> rewrite_tac [in_rng_def] >>
        qpat_x_assum `_ = z` (SUBST1_TAC o SYM) >>
        `!x c y : word64. x + c + y - c = x + y` by BBLAST_TAC >> pop_assum (fn th => rewrite_tac [th]) >>
        `x + n2w k = n2w (w2n x + k)` by rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >>
        pop_assum SUBST1_TAC >> `w2n x + k < dimword (:64)` by decide_tac >>
        asm_simp_tac std_ss [wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >> decide_tac) >>
  MAP_EVERY (fn j => first_assum (qspec_then j (assume_tac o SIMP_RULE std_ss [wordsTheory.WORD_ADD_0])))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`] >>
  Cases_on `wd` >> fs [width_bytes_def] >>
  rw [mstore_def, write_mem16_def, write_mem32_def, write_mem64_def, combinTheory.APPLY_UPDATE_THM] >> fs []
QED


(* NLoad wd a: from the address in rax, its check passed; the value into a's place. *)
Definition load_code_def:
  load_code vloc wd a = [load_ins wd; st (vloc a) RAX]
End

Theorem load_at_correct:
  a < 16 /\ x64_rel vloc cx p s ms /\ w2n (ms.REG RAX) + width_bytes wd <= p.mem_size /\
  code_at ms.MEM ms.RIP (load_code vloc wd a) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p (set_r s a (load_le s.mem (w2n (ms.REG RAX)) (width_bytes wd))) ms' /\
        out cx p ms ms' /\ ms'.RIP = ms.RIP + n2w (code_len (load_code vloc wd a))
Proof
  rewrite_tac [load_code_def, code_at_def, code_len_def, st_def] >> strip_tac >>
  `x64_ok ms /\ x64_mem p s ms /\ vloc_ok vloc` by fs [x64_rel_def, x64_st_def] >>
  `loc_ok (vloc a)` by fs [vloc_ok_def] >>
  qabbrev_tac `v = load_le s.mem (w2n (ms.REG RAX)) (width_bytes wd)` >>
  `mload wd ms.MEM (ms.REG RAX + ms.REG zR11) = v` by (qunabbrev_tac `v` >> metis_tac [mload_le]) >>
  qabbrev_tac `L1 = LENGTH (encode (load_ins wd))` >>
  qabbrev_tac `ms1 = ms with <|REG := (RAX =+ v) ms.REG; RIP := ms.RIP + n2w L1|>` >>
  `NextStateX64 ms = SOME ms1`
    by (qunabbrev_tac `ms1` >> qunabbrev_tac `L1` >> drule_all step_load_mem >> disch_then SUBST1_TAC >> asm_rewrite_tac []) >>
  `x64_same ms ms1` by (qunabbrev_tac `ms1` >> simp [same_upd]) >>
  `ms1.REG RAX = v /\ ms1.MEM = ms.MEM /\ ms1.RIP = ms.RIP + n2w L1 /\ x64_ok ms1`
    by (qunabbrev_tac `ms1` >> simp [combinTheory.APPLY_UPDATE_THM] >> fs [x64_ok_def]) >>
  `x64_rel vloc cx p s ms1` by metis_tac [rel_same] >>
  `bytes_at ms1.MEM ms1.RIP (encode (Zmov (Z_ALWAYS,Z64,Zrm_r (loc_rm (vloc a),RAX))))` by asm_rewrite_tac [] >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `l` |-> `(vloc : num -> loc) (a : num)`, `t` |-> `RAX`] step_store) >>
  impl_tac >- asm_rewrite_tac [] >> asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `L2 = LENGTH (encode (Zmov (Z_ALWAYS,Z64,Zrm_r (loc_rm (vloc a),RAX))))` >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `v` |-> `v`, `pc` |-> `ms1.RIP + n2w L2`] rel_set) >> asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `loc_set ms1 (vloc a) v with RIP := ms.RIP + n2w L1 + n2w L2` >> rpt conj_tac
  >- (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac [])
  >> simp [GSYM wordsTheory.word_add_n2w]
QED

(* NStore wd a: a's value into rcx, then the store. *)
Definition store_code_def:
  store_code vloc wd a = [ld RCX (vloc a); store_ins wd]
End

Theorem store_at_correct:
  a < 16 /\ x64_rel vloc cx p s ms /\ w2n (ms.REG RAX) + width_bytes wd <= p.mem_size /\
  code_at ms.MEM ms.RIP (store_code vloc wd a) ==>
  ?ms'. RTC x64_next ms ms' /\
        x64_rel vloc cx p (s with mem := mem_write s.mem (w2n (ms.REG RAX)) (width_bytes wd) (s.regs a)) ms' /\
        out cx p ms ms' /\ ms'.RIP = ms.RIP + n2w (code_len (store_code vloc wd a))
Proof
  rewrite_tac [store_code_def, code_at_def, code_len_def, ld_def] >> strip_tac >>
  `x64_st vloc cx p s ms /\ x64_ok ms /\ x64_mem p s ms /\ vloc_ok vloc /\ x64_regs vloc s ms /\
   s.fuel < dimword (:64) /\ ms.REG zR10 = n2w s.fuel` by fs [x64_rel_def, x64_st_def] >>
  `loc_ok (vloc a) /\ loc_val ms (vloc a) = s.regs a` by fs [vloc_ok_def, x64_regs_def] >>
  `apart cx.cx_m p.mem_size cx.cx_sp frame_len /\ ms.REG RSP = cx.cx_sp /\ ms.REG zR11 = cx.cx_m /\
   p.mem_size + 1 < dimword (:64)` by fs [x64_st_def] >>
  mp_tac (Q.INST [`l` |-> `(vloc : num -> loc) (a : num)`, `t` |-> `RCX`] step_load) >> impl_tac >- asm_rewrite_tac [] >>
  asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `L1 = LENGTH (encode (Zmov (Z_ALWAYS,Z64,Zr_rm (RCX,loc_rm (vloc a)))))` >>
  qabbrev_tac `ms1 = ms with <|REG := (RCX =+ s.regs a) ms.REG; RIP := ms.RIP + n2w L1|>` >>
  `NextStateX64 ms = SOME ms1` by (qunabbrev_tac `ms1` >> asm_rewrite_tac []) >>
  `x64_same ms ms1` by (qunabbrev_tac `ms1` >> simp [same_upd]) >>
  `ms1.REG RAX = ms.REG RAX /\ ms1.REG RCX = s.regs a /\ ms1.REG zR11 = ms.REG zR11 /\ ms1.REG RSP = ms.REG RSP /\
   ms1.REG zR10 = ms.REG zR10 /\ (!r. MEM r pool ==> ms1.REG r = ms.REG r) /\
   ms1.MEM = ms.MEM /\ ms1.RIP = ms.RIP + n2w L1 /\ x64_ok ms1`
    by (qunabbrev_tac `ms1` >> simp [combinTheory.APPLY_UPDATE_THM] >> fs [x64_ok_def] >> rpt strip_tac >>
        imp_res_tac pool_not >> fs [combinTheory.APPLY_UPDATE_THM]) >>
  `x64_st vloc cx p s ms1` by metis_tac [st_same] >>
  `bytes_at ms1.MEM ms1.RIP (encode (store_ins wd))` by asm_rewrite_tac [] >>
  drule_all step_store_mem >> strip_tac >>
  qabbrev_tac `L2 = LENGTH (encode (store_ins wd))` >>
  qabbrev_tac `ms2 = ms1 with <|MEM := mstore wd ms1.MEM (ms1.REG RAX + ms1.REG zR11) (ms1.REG RCX); RIP := ms1.RIP + n2w L2|>` >>
  `NextStateX64 ms1 = SOME ms2` by (qunabbrev_tac `ms2` >> asm_rewrite_tac []) >>
  `ms2.MEM = mstore wd ms.MEM (ms.REG RAX + ms.REG zR11) (s.regs a) /\ ms2.REG = ms1.REG /\ ms2.RIP = ms1.RIP + n2w L2 /\
   x64_ok ms2` by (qunabbrev_tac `ms2` >> asm_simp_tac (srw_ss()) [] >> fs [x64_ok_def]) >>
  `!z. ~in_rng cx.cx_m p.mem_size z ==> ms2.MEM z = ms.MEM z`
    by (rpt strip_tac >> asm_rewrite_tac [] >> irule mstore_out >> qexists_tac `p.mem_size` >> asm_rewrite_tac [] >>
        decide_tac) >>
  `out cx p ms ms2`
    by (rewrite_tac [out_def, mine_def, DE_MORGAN_THM] >> rpt strip_tac >>
        qpat_x_assum `!z. ~in_rng _ _ z ==> _` irule >> asm_rewrite_tac []) >>
  `!z. in_rng (ms.REG RSP) 128 z ==> ms2.MEM z = ms.MEM z`
    by (rpt strip_tac >> qpat_x_assum `!z. ~in_rng _ _ z ==> _` irule >> strip_tac >>
        qpat_x_assum `apart _ _ _ _` (qspec_then `z` mp_tac o REWRITE_RULE [apart_def]) >>
        qpat_x_assum `in_rng _ 128 _` mp_tac >> qpat_x_assum `in_rng _ p.mem_size _` mp_tac >>
        asm_rewrite_tac [frame_len_def, in_rng_def] >> decide_tac) >>
  `x64_regs vloc s ms2`
    by (mp_tac (Q.INST [`ms'` |-> `ms2`] regs_kept) >> impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >> simp []) >>
  `x64_mem p (s with mem := mem_write s.mem (w2n (ms.REG RAX)) (width_bytes wd) (s.regs a)) ms2`
    by (mp_tac (Q.INST [`ms'` |-> `ms2`, `x` |-> `ms.REG RAX`, `v` |-> `s.regs a`] mstore_mem) >>
        impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >> simp []) >>
  qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (rewrite_tac [x64_rel_def] >> simp_tac (srw_ss()) [] >> rpt conj_tac
      >- (mp_tac (Q.INST [`ms` |-> `ms1`, `ms'` |-> `ms2`,
                          `s'` |-> `s with mem := mem_write s.mem (w2n (ms.REG RAX)) (width_bytes wd) (s.regs a)`] st_kept) >>
          impl_tac
          >- (asm_rewrite_tac [] >> rpt conj_tac
              >- (qpat_x_assum `out cx p ms ms2` mp_tac >> asm_rewrite_tac [out_def])
              >> qpat_x_assum `x64_regs vloc s ms2` mp_tac >> rewrite_tac [x64_regs_def] >> simp_tac (srw_ss()) []) >>
          simp_tac std_ss [])
      >- fs []
      >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >> asm_simp_tac (srw_ss()) [GSYM wordsTheory.word_add_n2w]
QED

(* A checked access: the guard, then the access. *)
Theorem checked_load_correct:
  a < 16 /\ b < 16 /\ x64_rel vloc cx p s ms /\ in_bounds p (ea s b imm) (width_bytes wd) /\
  bytes_at ms.MEM ms.RIP (guard_code vloc wd b imm d ++ enc_all (load_code vloc wd a)) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms' /\
        out cx p ms ms' /\ ms'.RIP = ms.RIP + n2w (LENGTH (guard_code vloc wd b imm d ++ enc_all (load_code vloc wd a)))
Proof
  rewrite_tac [bytes_at_append] >> strip_tac >> drule_all guard_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.MEM = ms.MEM` by fs [x64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`] load_at_correct) >>
  impl_tac >- (fs [in_bounds_def, ea_def, code_at_bytes]) >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- rfs [ea_def]
  >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac [])
  >> rfs [code_len_enc] >> rewrite_tac [listTheory.LENGTH_APPEND, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem checked_store_correct:
  a < 16 /\ b < 16 /\ x64_rel vloc cx p s ms /\ in_bounds p (ea s b imm) (width_bytes wd) /\
  bytes_at ms.MEM ms.RIP (guard_code vloc wd b imm d ++ enc_all (store_code vloc wd a)) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p (s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)) ms' /\
        out cx p ms ms' /\ ms'.RIP = ms.RIP + n2w (LENGTH (guard_code vloc wd b imm d ++ enc_all (store_code vloc wd a)))
Proof
  rewrite_tac [bytes_at_append] >> strip_tac >> drule_all guard_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.MEM = ms.MEM` by fs [x64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`] store_at_correct) >>
  impl_tac >- (fs [in_bounds_def, ea_def, code_at_bytes]) >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- rfs [ea_def]
  >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac [])
  >> rfs [code_len_enc] >> rewrite_tac [listTheory.LENGTH_APPEND, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* ---- The zero test before a division, and the exits ---- *)

(* rax := c; test rax, rax: ZF says c is 0. *)
Definition test_code_def:
  test_code vloc c = enc_all [ld RAX (vloc c); test_ins]
End

Theorem test_correct[local]:
  c < 16 /\ x64_rel vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (test_code vloc c) ==>
  ?ms' fl. RTC x64_next ms ms' /\ x64_same ms ms' /\ ms'.EFLAGS Z_ZF = SOME (s.regs c = 0w) /\
           ms'.RIP = ms.RIP + n2w (LENGTH (test_code vloc c))
Proof
  rewrite_tac [test_code_def, GSYM code_at_bytes, code_at_def, ld_def] >> strip_tac >>
  `x64_ok ms /\ vloc_ok vloc /\ x64_regs vloc s ms` by fs [x64_rel_def, x64_st_def] >>
  `loc_ok (vloc c) /\ loc_val ms (vloc c) = s.regs c` by fs [vloc_ok_def, x64_regs_def] >>
  mp_tac (Q.INST [`l` |-> `(vloc : num -> loc) (c : num)`, `t` |-> `RAX`] step_load) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `ms1 = ms with <|REG := (RAX =+ s.regs c) ms.REG;
                               RIP := ms.RIP + n2w (LENGTH (encode (Zmov (Z_ALWAYS,Z64,Zr_rm (RAX,loc_rm (vloc c))))))|>` >>
  `NextStateX64 ms = SOME ms1` by (qunabbrev_tac `ms1` >> fs []) >>
  mp_tac (Q.INST [`ms` |-> `ms1`] step_test) >> impl_tac >- (qunabbrev_tac `ms1` >> fs [x64_ok_def]) >> strip_tac >>
  qexists_tac `ms1 with <|EFLAGS := fl; RIP := ms1.RIP + 3w|>` >> rpt conj_tac
  >- (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (qunabbrev_tac `ms1` >> fs [x64_same_def, x64_ok_def, combinTheory.APPLY_UPDATE_THM])
  >- (qunabbrev_tac `ms1` >> fs [combinTheory.APPLY_UPDATE_THM])
  >> qunabbrev_tac `ms1` >> simp [enc_all_def, mem_lens] >> rewrite_tac [GSYM wordsTheory.word_add_n2w] >>
  SIMP_TAC std_ss [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

(* NZero c: the test, je to the hand-over. *)
Definition zero_code_def:
  zero_code vloc c d = test_code vloc c ++ jcc Z_E d
End

Theorem zero_correct:
  c < 16 /\ x64_rel vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (zero_code vloc c d) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p s ms' /\ ms'.MEM = ms.MEM /\
        ms'.RIP = if s.regs c = 0w then ms.RIP + n2w (LENGTH (zero_code vloc c d)) + sw2sw d
                  else ms.RIP + n2w (LENGTH (zero_code vloc c d))
Proof
  rewrite_tac [zero_code_def, bytes_at_append] >> strip_tac >> drule_all test_correct >> strip_tac >>
  `x64_ok ms'` by fs [x64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms'`, `b` |-> `s.regs c = 0w`] step_je) >> impl_tac >- fs [x64_same_def] >> strip_tac >>
  qexists_tac `ms' with RIP := if s.regs c = 0w then ms'.RIP + 6w + sw2sw d else ms'.RIP + 6w` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms'` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> irule same_trans >> qexists_tac `ms'` >>
      asm_rewrite_tac [] >> fs [x64_same_def, x64_ok_def])
  >- fs [x64_same_def]
  >> asm_rewrite_tac [listTheory.LENGTH_APPEND, jcc_len] >> simp_tac (srw_ss()) [] >>
  COND_CASES_TAC >> simp [GSYM wordsTheory.word_add_n2w]
QED

(* XGoto: jmp. *)
Theorem goto_correct:
  x64_rel vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (jcc Z_ALWAYS d) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.RIP = ms.RIP + 5w + sw2sw d
Proof
  strip_tac >> `x64_ok ms` by fs [x64_rel_def, x64_st_def] >> drule_all step_jmp >> strip_tac >>
  qexists_tac `ms with RIP := ms.RIP + 5w + sw2sw d` >> rpt conj_tac
  >- (irule rtc1 >> asm_rewrite_tac [])
  >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> fs [x64_same_def, x64_ok_def])
  >> simp []
QED

(* XBranch: the test, jne to the first target, then jmp to the second. *)
Definition branch_code_def:
  branch_code vloc a d1 d2 = test_code vloc a ++ jcc Z_NE d1 ++ jcc Z_ALWAYS d2
End

Theorem branch_correct:
  a < 16 /\ x64_rel vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (branch_code vloc a d1 d2) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p s ms' /\ ms'.MEM = ms.MEM /\
        ms'.RIP = if s.regs a = 0w then ms.RIP + n2w (LENGTH (branch_code vloc a d1 d2)) + sw2sw d2
                  else ms.RIP + n2w (LENGTH (test_code vloc a) + 6) + sw2sw d1
Proof
  rewrite_tac [branch_code_def, bytes_at_append, listTheory.LENGTH_APPEND, jcc_len] >> strip_tac >>
  drule_all test_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `x64_ok ms1 /\ ms1.MEM = ms.MEM` by fs [x64_same_def] >>
  `x64_rel vloc cx p s ms1` by metis_tac [rel_same] >>
  qabbrev_tac `LTC = LENGTH (test_code vloc a)` >>
  `bytes_at ms1.MEM ms1.RIP (jcc Z_NE d1)` by asm_rewrite_tac [] >>
  drule_all step_jne >> strip_tac >>
  Cases_on `s.regs a = 0w`
  >- (qpat_x_assum `NextStateX64 ms1 = _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
      qabbrev_tac `ms2 = ms1 with RIP := ms1.RIP + 6w` >>
      `NextStateX64 ms1 = SOME ms2` by (qunabbrev_tac `ms2` >> asm_rewrite_tac []) >>
      `x64_same ms1 ms2` by (qunabbrev_tac `ms2` >> simp [same_upd]) >>
      `x64_ok ms2 /\ ms2.MEM = ms.MEM /\ ms2.RIP = ms.RIP + n2w (LTC + 6)`
        by (qunabbrev_tac `ms2` >> fs [x64_ok_def, GSYM wordsTheory.word_add_n2w]) >>
      `bytes_at ms2.MEM ms2.RIP (jcc Z_ALWAYS d2)` by asm_rewrite_tac [] >>
      drule_all step_jmp >> strip_tac >>
      qexists_tac `ms2 with RIP := ms2.RIP + 5w + sw2sw d2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc_step >> qexists_tac `ms2` >>
          asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
      >- (irule rel_same >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule same_trans >> qexists_tac `ms2` >>
          asm_rewrite_tac [] >> simp [same_upd])
      >- simp []
      >> simp [GSYM wordsTheory.word_add_n2w]) >>
  qpat_x_assum `NextStateX64 ms1 = _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `ms1 with RIP := ms1.RIP + 6w + sw2sw d1` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (irule rel_same >> qexists_tac `ms1` >> asm_rewrite_tac [] >> simp [same_upd])
  >- simp []
  >> simp [GSYM wordsTheory.word_add_n2w]
QED

(* ---- For the exits and the hand-overs ---- *)

(* cmp rax, k: the carry says rax is below k. *)
Theorem step_cmpi:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Zcmp, Z64, Zrm_i (Zr RAX, sw2sw (k : word32))))) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ;
                                          RIP := ms.RIP + n2w (LENGTH (encode (Zbinop (Zcmp, Z64, Zrm_i (Zr RAX, sw2sw k))))) |>) /\
       fl Z_CF = SOME (ms.REG RAX <+ sw2sw k) /\ fl Z_ZF = SOME (ms.REG RAX = sw2sw k)
Proof
  imm_tac >> TRY (simp [wordsTheory.WORD_EQ_SUB_ZERO] >> NO_TAC) >> TRY BBLAST_TAC
QED

Theorem imm64_bytes[local]:
  !w : word32. (7 >< 0) w = (7 >< 0) (sw2sw w : word64) : word8 /\
               (15 >< 8) w = (15 >< 8) (sw2sw w : word64) : word8 /\
               (23 >< 16) w = (23 >< 16) (sw2sw w : word64) : word8 /\
               (31 >< 24) w = (31 >< 24) (sw2sw w : word64) : word8
Proof
  BBLAST_TAC
QED

(* mov rax, k. *)
Theorem step_movi:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, sw2sw (k : word32))))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RAX =+ sw2sw k) ms.REG ;
                                     RIP := ms.RIP + n2w (LENGTH (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, sw2sw k))))) |>)
Proof
  strip_tac >> RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [imm64_bytes]) >> TRY (PURE_REWRITE_TAC [imm64_bytes]) >>
  step_tac >> (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >> done_tac
QED


Theorem movi_len:
  LENGTH (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, sw2sw (k : word32))))) = 10
Proof
  CONV_TAC ENC_CONV >> simp []
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("charge_correct", charge_correct), ("refund_correct", refund_correct), ("guard_correct", guard_correct),
           ("checked_load_correct", checked_load_correct), ("checked_store_correct", checked_store_correct),
           ("zero_correct", zero_correct), ("goto_correct", goto_correct), ("branch_correct", branch_correct),
           ("rel_set", rel_set), ("rel_keeps", rel_keeps), ("step_cmpi", step_cmpi), ("step_movi", step_movi)];
