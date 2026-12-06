(* NTL to IA-32 (docs/design/translator-ia32.md): the code of each NTL integer operation, and that it computes the operation on the
   VM's register block.

   VM register a is two words of the block at EBP: its low half in slot 2a, its high half in slot 2a + 1 (vm_blk). Each operation
   loads its operands' halves into scratch registers, computes, and stores the result's halves. op_correct: from an abstract state
   whose block holds the VM's registers, the operation's code runs to its end and leaves the block holding the registers nop_eval
   gives, with EBP, ESI, EDI and ESP as they were. ia32StepScript.sml says the model does the same to its state. *)
Theory ia32Ops
Ancestors
  machine ntl ia32Ins x86_opsem
Libs
  wordsLib blastLib

(* ---- Where the VM's registers are ---- *)

Definition lo_def:
  lo (a : num) = 2 * a
End

Definition hi_def:
  hi (a : num) = 2 * a + 1
End

Definition vm_blk_def:
  vm_blk (r : num -> word64) (A : ast) <=>
    !a. a < 16 ==> A.B (lo a) = w2w (r a) /\ A.B (hi a) = w2w (r a >>> 32)
End

(* What every operation's code leaves as it was. *)
Definition keeps_def:
  keeps (A : ast) (A' : ast) <=>
    A'.R EBP = A.R EBP /\ A'.R ESI = A.R ESI /\ A'.R EDI = A.R EDI /\ A'.R ESP = A.R ESP
End

(* ---- The code ---- *)

Definition two_code_def:
  two_code (op1 : bop) op2 a b c =
    [Ld EAX (lo b); Ld EDX (hi b); Op op1 EAX (lo c); Op op2 EDX (hi c); St (lo a) EAX; St (hi a) EDX]
End

(* A flag-made result in EAX: 0 or 1, stored with a high half of 0. *)
Definition bit_out_def:
  bit_out a = [OpR BSbb EAX EAX; OpI BAnd EAX 1w; St (lo a) EAX; MovI EAX 0w; St (hi a) EAX]
End

Definition ltu_code_def:
  ltu_code a b c = [Ld EAX (lo b); Ld EDX (hi b); Op BCmp EAX (lo c); Op BSbb EDX (hi c)] ++ bit_out a
End

Definition slt_code_def:
  slt_code a b c =
    [Ld EAX (lo b); Ld EDX (hi b); Ld ECX (hi c); OpI BXor EDX 0x80000000w; OpI BXor ECX 0x80000000w;
     Op BCmp EAX (lo c); OpR BSbb EDX ECX] ++ bit_out a
End

Definition eq_code_def:
  eq_code a b c =
    [Ld EAX (lo b); Ld EDX (hi b); Op BXor EAX (lo c); Op BXor EDX (hi c); OpR BOr EAX EDX; OpI BCmp EAX 1w] ++ bit_out a
End

(* The low 64 bits: the low halves' full product, plus the cross products' low halves in its high half. *)
Definition mul_code_def:
  mul_code a b c =
    [Ld EAX (hi b); MulM (lo c); MovR ECX EAX;
     Ld EAX (lo b); MulM (hi c); OpR BAdd ECX EAX;
     Ld EAX (lo b); MulM (lo c); OpR BAdd EDX ECX;
     St (lo a) EAX; St (hi a) EDX]
End

(* The high 64 bits of the 128-bit product: four products, the middle column's carries gathered in EBX and ECX. *)
Definition mulhu_code_def:
  mulhu_code a b c =
    [Ld EAX (lo b); MulM (lo c); MovR ECX EDX;
     Ld EAX (lo b); MulM (hi c); OpR BAdd ECX EAX; OpI BAdc EDX 0w; MovR EBX EDX;
     Ld EAX (hi b); MulM (lo c); OpR BAdd ECX EAX; OpR BAdc EBX EDX; MovI ECX 0w; OpI BAdc ECX 0w;
     Ld EAX (hi b); MulM (hi c); OpR BAdd EAX EBX; OpR BAdc EDX ECX;
     St (lo a) EAX; St (hi a) EDX]
End

(* A shift by a register: each of the count's six low bits, tested in ECX, then a step of that size, skipped when the bit is 0. The
   value is in EDX:EAX. *)
Definition stage_def:
  stage k body = [TestI ECX (n2w k); Je (LENGTH (bytes body))] ++ body
End

Definition shl_step_def:
  shl_step k = if k = 32 then [MovR EDX EAX; MovI EAX 0w]
               else [MovR EBX EAX; Sh SShr EBX (32 - k); Sh SShl EDX k; OpR BOr EDX EBX; Sh SShl EAX k]
End

Definition shr_step_def:
  shr_step k = if k = 32 then [MovR EAX EDX; MovI EDX 0w]
               else [MovR EBX EDX; Sh SShl EBX (32 - k); Sh SShr EAX k; OpR BOr EAX EBX; Sh SShr EDX k]
End

Definition sra_step_def:
  sra_step k = if k = 32 then [MovR EAX EDX; Sh SSar EDX 31]
               else [MovR EBX EDX; Sh SShl EBX (32 - k); Sh SShr EAX k; OpR BOr EAX EBX; Sh SSar EDX k]
End

Definition ladder_def:
  ladder f = FLAT (MAP (\k. stage k (f k)) [32; 16; 8; 4; 2; 1])
End

Definition shift_code_def:
  shift_code f a b c = [Ld EAX (lo b); Ld EDX (hi b); Ld ECX (lo c)] ++ ladder f ++ [St (lo a) EAX; St (hi a) EDX]
End

Definition alu_code_def:
  alu_code f a b c =
    case f of
    | Add => SOME (two_code BAdd BAdc a b c)
    | Sub => SOME (two_code BSub BSbb a b c)
    | And => SOME (two_code BAnd BAnd a b c)
    | Or => SOME (two_code BOr BOr a b c)
    | Xor => SOME (two_code BXor BXor a b c)
    | Ltu => SOME (ltu_code a b c)
    | Slt => SOME (slt_code a b c)
    | Eq => SOME (eq_code a b c)
    | Mul => SOME (mul_code a b c)
    | Mulhu => SOME (mulhu_code a b c)
    | Shl => SOME (shift_code shl_step a b c)
    | Shr => SOME (shift_code shr_step a b c)
    | Sra => SOME (shift_code sra_step a b c)
    | _ => NONE
End

Definition ext_code_def:
  ext_code f a b =
    case f of
    | Sext8 => [Ld EAX (lo b); Sh SShl EAX 24; Sh SSar EAX 24; MovR EDX EAX; Sh SSar EDX 31; St (lo a) EAX; St (hi a) EDX]
    | Sext16 => [Ld EAX (lo b); Sh SShl EAX 16; Sh SSar EAX 16; MovR EDX EAX; Sh SSar EDX 31; St (lo a) EAX; St (hi a) EDX]
    | Sext32 => [Ld EAX (lo b); MovR EDX EAX; Sh SSar EDX 31; St (lo a) EAX; St (hi a) EDX]
    | Zext32 => [Ld EAX (lo b); St (lo a) EAX; MovI EAX 0w; St (hi a) EAX]
End

Definition li_code_def:
  li_code a (imm : word32) = [MovI EAX imm; St (lo a) EAX; MovI EAX (w2w ((sw2sw imm : word64) >>> 32)); St (hi a) EAX]
End

Definition mov_code_def:
  mov_code a b = [Ld EAX (lo b); Ld EDX (hi b); St (lo a) EAX; St (hi a) EDX]
End

(* The code of an NTL integer operation; NONE for every other operation. *)
Definition op_code_def:
  op_code op =
    case op of
    | NLi a imm => SOME (li_code a imm)
    | NMov a b => SOME (mov_code a b)
    | NExt f a b => SOME (ext_code f a b)
    | NAlu f a b c => alu_code f a b c
    | _ => NONE
End

Definition is_je_def:
  is_je (Je k) = T /\ is_je (Ld r j) = F /\ is_je (St j r) = F /\ is_je (Op b r j) = F /\ is_je (OpR b r1 r2) = F /\
  is_je (OpI b r w) = F /\ is_je (MovR r1 r2) = F /\ is_je (MovI r w) = F /\ is_je (MulM j) = F /\ is_je (Sh s r k) = F /\
  is_je (TestI r w) = F
End

Definition aseq_def:
  aseq [] A = SOME A /\
  aseq (i :: is) A = case aexec i A of NONE => NONE | SOME A' => aseq is A'
End

Theorem bytes_append:
  !a b. bytes (a ++ b) = bytes a ++ bytes b
Proof
  rw [bytes_def, listTheory.FLAT_APPEND]
QED

Theorem enc_pos:
  !i. 0 < LENGTH (enc i)
Proof
  Cases >> simp [enc_length]
QED

Theorem fetch_append:
  !pre is k. fetch (pre ++ is) (LENGTH (bytes pre) + k) = fetch is k
Proof
  Induct >> rpt gen_tac >> simp_tac std_ss [bytes_def, listTheory.MAP, listTheory.FLAT, listTheory.LENGTH, listTheory.APPEND] >>
  simp_tac std_ss [Once ia32InsTheory.fetch_def] >>
  `0 < LENGTH (enc h)` by simp [enc_pos] >> fs [bytes_def] >>
  `LENGTH (enc h) + LENGTH (FLAT (MAP enc pre)) + k - LENGTH (enc h) = LENGTH (FLAT (MAP enc pre)) + k` by decide_tac >>
  `enc h <> []` by (strip_tac >> fs []) >> simp []
QED

Theorem aexec_next:
  !i A A'. aexec i A = SOME A' /\ ~is_je i ==> A'.E = A.E + n2w (LENGTH (enc i))
Proof
  Cases >> rw [aexec_def, is_je_def, bop_do_def, put_def, next_def, AllCaseEqs ()] >> rw []
QED

Theorem straight:
  !is pre post A A'. EVERY (\i. ~is_je i) is /\ A.E = base + n2w (LENGTH (bytes pre)) /\
    LENGTH (bytes (pre ++ is ++ post)) < 4294967296 /\ aseq is A = SOME A' ==>
    arun (LENGTH is) base (pre ++ is ++ post) A = SOME A' /\ A'.E = base + n2w (LENGTH (bytes (pre ++ is)))
Proof
  Induct >> simp [aseq_def, ia32InsTheory.arun_def] >> rpt gen_tac >> strip_tac >>
  `LENGTH (bytes pre) < 4294967296` by fs [bytes_append] >>
  `fetch (pre ++ h::is ++ post) (LENGTH (bytes pre)) = SOME h` by
    (`pre ++ h::is ++ post = pre ++ (h::(is ++ post))` by simp [] >> pop_assum SUBST1_TAC >>
     qspecl_then [`pre`, `h::(is ++ post)`, `0`] mp_tac fetch_append >> simp [ia32InsTheory.fetch_def]) >>
  simp [] >> Cases_on `aexec h A` >> fs [] >>
  drule_all aexec_next >> strip_tac >>
  first_x_assum (qspecl_then [`pre ++ [h]`, `post`, `x`, `A'`] mp_tac) >>
  `pre ++ [h] ++ is ++ post = pre ++ h::is ++ post /\ pre ++ [h] ++ is = pre ++ h::is` by simp [] >> asm_rewrite_tac [] >>
  `x.E = base + n2w (LENGTH (bytes (pre ++ [h])))` by
    (asm_rewrite_tac [bytes_append, listTheory.LENGTH_APPEND] >>
     rewrite_tac [bytes_def, listTheory.MAP, listTheory.FLAT, listTheory.APPEND_NIL, GSYM word_add_n2w, WORD_ADD_ASSOC]) >>
  asm_rewrite_tac [] >> disch_then irule >>
  rewrite_tac [bytes_append, listTheory.LENGTH_APPEND, bytes_def, listTheory.MAP, listTheory.FLAT, listTheory.APPEND_NIL,
               GSYM word_add_n2w, WORD_ADD_ASSOC]
QED

(* Straight code, run from its start. *)
Theorem straight_run:
  EVERY (\i. ~is_je i) is /\ LENGTH (bytes is) < 4294967296 /\ aseq is A = SOME A' ==>
  arun (LENGTH is) A.E is A = SOME A' /\ A'.E = A.E + n2w (LENGTH (bytes is))
Proof
  strip_tac >> mp_tac (Q.INST [`base` |-> `A.E`, `pre` |-> `[]`, `post` |-> `[]`] (SPEC_ALL straight)) >>
  fs [bytes_def]
QED

Theorem carry32:
  !a b : word32. 4294967296 <= w2n a + w2n b <=> a + b <+ a
Proof
  Cases >> Cases >> simp [word_add_n2w, WORD_LO] >> fs [dimword_def] >>
  Cases_on `4294967296 <= n + n'` >> simp [arithmeticTheory.LESS_MOD] >>
  `n + n' = 1 * 4294967296 + (n + n' - 4294967296)` by decide_tac >> pop_assum SUBST1_TAC >>
  `n + n' - 4294967296 < 4294967296` by decide_tac >> simp [arithmeticTheory.MOD_MULT]
QED

Theorem borrow32:
  !a b : word32 c. w2n a < w2n b + bool2num c <=> if c then a <=+ b else a <+ b
Proof
  rw [x86_opsemTheory.bool2num_def, WORD_LO, WORD_LS]
QED

Theorem bool_word:
  n2w (bool2num c) : word32 = if c then 1w else 0w
Proof
  rw [x86_opsemTheory.bool2num_def]
QED

val run_rw = [aseq_def, aexec_def, scratch_def, bop_do_def, bop_ok_def, bop_res_def, bop_flags_def, cf_def, sop_eval_def,
  next_def, put_def, arith_flags_def, logic_flags_def, carry_flags_def, pzs_def, erased_def, add_with_carry_out_def,
  sub_with_borrow_out_def, combinTheory.APPLY_UPDATE_THM, lo_def, hi_def, carry32, borrow32, bool_word];

(* The block's VM registers, slot by slot. *)
Theorem vm_blk_slots:
  vm_blk r A ==> !x. x < 16 ==> A.B (2 * x) = w2w (r x) /\ A.B (2 * x + 1) = w2w (r x >>> 32)
Proof
  rw [vm_blk_def, lo_def, hi_def]
QED

(* An operation's result in VM register a, stored as its two halves. *)
Theorem vm_blk_store:
  vm_blk r A /\ a < 16 /\ lw = w2w v /\ hw = w2w (v >>> 32) ==>
  vm_blk (set_reg r a v) (A with B := (2 * a + 1 =+ hw) ((2 * a =+ lw) A.B))
Proof
  rw [vm_blk_def, lo_def, hi_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs []
QED

(* What an operation's code is proved to do: run to its end, keep EBP, ESI, EDI and ESP, and leave the block holding r'. *)
Definition runs_to_def:
  runs_to base is A r' <=>
    ?n A'. arun n base is A = SOME A' /\ A'.E = A.E + n2w (LENGTH (bytes is)) /\ keeps A A' /\ vm_blk r' A'
End

