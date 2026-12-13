(* NTL to IA-32 (docs/design/translator-ia32.md): the code of each NTL integer operation, and that it computes the operation on the
   VM's register block.

   VM register a is two words of the block at EBP: its low half in slot 2a, its high half in slot 2a + 1 (vm_blk). Each operation
   loads its operands' halves into scratch registers, computes, and stores the result's halves. op_correct: from an abstract state
   whose block holds the VM's registers, the operation's code runs to its end and leaves the block holding the registers nop_eval
   gives, with EBP, ESI, EDI and ESP as they were. ia32StepScript.sml says the model does the same to its state. *)
Theory ia32Ops
Ancestors
  words machine ntl ia32Ins x86_opsem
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

(* sel, with no branch: cmp and sbb make EAX all ones when both halves of rB are 0 and 0 otherwise; each half of rA is then
   c xor ((c xor d) and EAX), which is d's half under the all-ones mask and c's under 0. *)
Definition sel_code_def:
  sel_code a b c d =
    [Ld EAX (lo b); Op BOr EAX (hi b); OpI BCmp EAX 1w; OpR BSbb EAX EAX;
     Ld ECX (lo c); Op BXor ECX (lo d); OpR BAnd ECX EAX; Op BXor ECX (lo c);
     Ld EDX (hi c); Op BXor EDX (hi d); OpR BAnd EDX EAX; Op BXor EDX (hi c);
     St (lo a) ECX; St (hi a) EDX]
End

(* The code of an NTL integer operation; NONE for every other operation. *)
Definition op_code_def:
  op_code op =
    case op of
    | NLi a imm => SOME (li_code a imm)
    | NMov a b => SOME (mov_code a b)
    | NExt f a b => SOME (ext_code f a b)
    | NAlu f a b c => alu_code f a b c
    | NSel a b c d => SOME (sel_code a b c d)
    | _ => NONE
End

(* The instructions that may go somewhere other than the next one. *)
Definition is_je_def:
  is_je i <=> case i of Je _ => T | Jcc _ _ => T | Jmp _ => T | Call _ => T | CallR _ => T | JmpR _ => T | Ret => T | _ => F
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
  Cases >> simp [enc_length] >> rw []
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
  Cases >> rw [aexec_def, is_je_def, bop_do_def, opd_do_def, put_def, next_def, wr4_def, wr1_def, AllCaseEqs ()] >> rw []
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

Theorem borrow32c:
  !a b : word32 c. w2n a < bool2num c + w2n b <=> if c then a <=+ b else a <+ b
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
  sub_with_borrow_out_def, combinTheory.APPLY_UPDATE_THM, lo_def, hi_def, carry32, borrow32, borrow32c, bool_word];

(* The block's VM registers, slot by slot. *)
Theorem vm_blk_slots:
  vm_blk r A ==> !x. x < 16 ==> A.B (2 * x) = w2w (r x) /\ A.B (2 * x + 1) = w2w (r x >>> 32)
Proof
  rw [vm_blk_def, lo_def, hi_def]
QED

(* An operation's result in VM register a, stored as its two halves. *)
Theorem vm_blk_put:
  !r A a A' v. vm_blk r A /\ a < 16 /\ A'.B = (2 * a + 1 =+ w2w (v >>> 32)) ((2 * a =+ w2w v) A.B) ==> vm_blk (set_reg r a v) A'
Proof
  rw [vm_blk_def, lo_def, hi_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs []
QED
Theorem upd2:
  !x1 y1 x2 y2 i j f. x1 = y1 /\ x2 = y2 ==> (i =+ x1) ((j =+ x2) f) = (i =+ y1) ((j =+ y2) f)
Proof
  rw []
QED

(* What an operation's code is proved to do: run to its end, keep EBP, ESI, EDI and ESP, and leave the block holding r'. *)
Definition runs_to_def:
  runs_to base is A r' <=>
    ?n A'. arun n base is A = SOME A' /\ A'.E = A.E + n2w (LENGTH (bytes is)) /\ keeps A A' /\ vm_blk r' A'
End


(* ---- Straight code ---- *)

(* Word facts with a flag-made 0 or 1 in them: split on each condition, then blast. *)
val if_blast = rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC;

(* An operation whose code is straight: the code runs to SOME A', keeps EBP, ESI, EDI and ESP, and leaves the block holding the
   new registers. *)
fun seq_tac defs =
  rpt strip_tac >> imp_res_tac vm_blk_slots >> fs (defs @ run_rw) >>
  conj_tac >- simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >>
  irule vm_blk_put >> simp [] >> qexists_tac `A` >> simp [] >> irule upd2 >> conj_tac >> if_blast;

Theorem alu_seq:
  (f = Add \/ f = Sub \/ f = And \/ f = Or \/ f = Xor \/ f = Ltu \/ f = Slt \/ f = Eq) /\
  alu_code f a b c = SOME code /\ a < 16 /\ b < 16 /\ c < 16 /\ vm_blk r A ==>
  ?A'. aseq code A = SOME A' /\ keeps A A' /\ vm_blk (set_reg r a (alu_eval f (r b) (r c))) A'
Proof
  rw [] >> gvs [alu_code_def] >>
  seq_tac [two_code_def, ltu_code_def, slt_code_def, eq_code_def, bit_out_def, alu_eval_def]
QED

Theorem mov_seq:
  a < 16 /\ b < 16 /\ vm_blk r A ==>
  ?A'. aseq (mov_code a b) A = SOME A' /\ keeps A A' /\ vm_blk (set_reg r a (r b)) A'
Proof
  seq_tac [mov_code_def]
QED

Theorem li_seq:
  a < 16 /\ vm_blk r A ==>
  ?A'. aseq (li_code a imm) A = SOME A' /\ keeps A A' /\ vm_blk (set_reg r a (sw2sw imm)) A'
Proof
  seq_tac [li_code_def]
QED

Theorem ext_seq:
  a < 16 /\ b < 16 /\ vm_blk r A ==>
  ?A'. aseq (ext_code f a b) A = SOME A' /\ keeps A A' /\ vm_blk (set_reg r a (ext_eval f (r b))) A'
Proof
  Cases_on `f` >> seq_tac [ext_code_def, ext_eval_def]
QED

Theorem sel_seq:
  a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ vm_blk r A ==>
  ?A'. aseq (sel_code a b c d) A = SOME A' /\ keeps A A' /\ vm_blk (set_reg r a (if r b <> 0w then r c else r d)) A'
Proof
  seq_tac [sel_code_def]
QED

(* ---- Multiplies ---- *)

(* mul's two results as 64-bit products of the zero-extended operands. *)
Theorem mul_lo32:
  !a b : word32. a * b = w2w ((w2w a : word64) * w2w b)
Proof
  Cases >> Cases >> fs [dimword_def] >> simp [w2w_def, w2n_n2w, word_mul_n2w] >>
  mp_tac (arithmeticTheory.MOD_MULT_MOD |> Q.SPECL [`4294967296`, `4294967296`]) >> simp []
QED

Theorem mul_hi32:
  !(a : word32) (b : word32). n2w ((w2n a * w2n b) DIV 4294967296) : word32 = w2w (((w2w a : word64) * w2w b) >>> 32)
Proof
  Cases >> Cases >> fs [dimword_def] >> simp [w2w_def, w2n_n2w, word_mul_n2w, w2n_lsr] >>
  `n * n' <= 4294967295 * 4294967295` by (irule arithmeticTheory.LESS_MONO_MULT2 >> simp []) >>
  `n * n' < 18446744073709551616` by (pop_assum mp_tac >> simp []) >> simp [arithmeticTheory.LESS_MOD]
QED

(* A 64-bit product of two 64-bit words, by their halves. *)
Theorem mul_d64:
  !(x : word64) (y : word64). x * y =
    (w2w (w2w x : word32) * w2w (w2w y : word32)) +
    ((w2w (w2w x : word32) * w2w (w2w (y >>> 32) : word32) + w2w (w2w (x >>> 32) : word32) * w2w (w2w y : word32)) << 32)
Proof
  rpt gen_tac >>
  CONV_TAC (LAND_CONV (BINOP_CONV (REWR_CONV
    (BBLAST_PROVE ``!x : word64. x = (w2w (w2w (x >>> 32) : word32) << 32) + w2w (w2w x : word32)``)))) >>
  rewrite_tac [WORD_MUL_LSL] >> simp [WORD_LEFT_ADD_DISTRIB, WORD_RIGHT_ADD_DISTRIB]
QED

(* mulhu's result, the high 64 bits of the 128-bit product, by columns of 32 bits: the high halves' product, the high halves of the
   two cross products, and the carry out of the middle column. Proved on numbers, so that no 128-bit word appears. *)
Theorem div_div_k[local]:
  !x. x DIV 4294967296 DIV 4294967296 = x DIV 18446744073709551616
Proof
  simp [arithmeticTheory.DIV_DIV_DIV_MULT]
QED

Theorem div_mod_k[local]:
  !k. k DIV 4294967296 * 4294967296 + k MOD 4294967296 = k
Proof
  gen_tac >> qspec_then `4294967296` mp_tac arithmeticTheory.DIVISION >> simp [] >> metis_tac []
QED

Theorem nat_cols0[local]:
  !P3 a b c d e f. f < 4294967296 ==>
    (P3 * 18446744073709551616 + ((a * 4294967296 + b) + (c * 4294967296 + d)) * 4294967296 + (e * 4294967296 + f)) DIV
      18446744073709551616 = P3 + a + c + (b + d + e) DIV 4294967296
Proof
  rpt strip_tac >> rewrite_tac [GSYM div_div_k] >>
  `P3 * 18446744073709551616 + ((a * 4294967296 + b) + (c * 4294967296 + d)) * 4294967296 + (e * 4294967296 + f) =
   ((P3 + a + c) * 4294967296 + (b + d + e)) * 4294967296 + f` by decide_tac >>
  pop_assum SUBST1_TAC >>
  asm_simp_tac bool_ss [Q.SPEC `4294967296` arithmeticTheory.DIV_MULT,
                        SIMP_RULE std_ss [] (Q.SPEC `4294967296` arithmeticTheory.ADD_DIV_ADD_DIV)]
QED

Theorem nat_cols[local]:
  !P0 P1 P2 P3. (P3 * 18446744073709551616 + (P1 + P2) * 4294967296 + P0) DIV 18446744073709551616 =
    P3 + P1 DIV 4294967296 + P2 DIV 4294967296 + (P1 MOD 4294967296 + P2 MOD 4294967296 + P0 DIV 4294967296) DIV 4294967296
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`P3`, `P1 DIV 4294967296`, `P1 MOD 4294967296`, `P2 DIV 4294967296`, `P2 MOD 4294967296`,
                   `P0 DIV 4294967296`, `P0 MOD 4294967296`] nat_cols0) >> rewrite_tac [div_mod_k] >> simp []
QED

Theorem prod_lt[local]:
  !(a : word32) (b : word32). w2n a * w2n b < 18446744073709551616
Proof
  rpt gen_tac >>
  `w2n a < 4294967296 /\ w2n b < 4294967296` by (mp_tac (INST_TYPE [alpha |-> ``:32``] w2n_lt) >> simp [dimword_def]) >>
  `w2n a * w2n b <= 4294967295 * 4294967295` by (irule arithmeticTheory.LESS_MONO_MULT2 >> simp []) >> simp []
QED

Theorem prod_n2w[local]:
  !(a : word32) (b : word32). (w2w a : word64) * w2w b = n2w (w2n a * w2n b)
Proof
  simp [w2w_def, word_mul_n2w]
QED

Theorem lsr32_n2w[local]:
  !n. n < 18446744073709551616 ==> (n2w n : word64) >>> 32 = n2w (n DIV 4294967296)
Proof
  rpt strip_tac >> `w2n ((n2w n : word64) >>> 32) = n DIV 4294967296` by simp [w2n_lsr, w2n_n2w, dimword_def] >>
  metis_tac [n2w_w2n]
QED

Theorem low32_n2w[local]:
  !n. (w2w (w2w (n2w n : word64) : word32) : word64) = n2w (n MOD 4294967296)
Proof
  simp [w2w_def, w2n_n2w, dimword_def] >>
  mp_tac (arithmeticTheory.MOD_MULT_MOD |> Q.SPECL [`4294967296`, `4294967296`]) >> simp []
QED

Theorem ring_halves[local]:
  !(xh : num) xl yh yl. (xh * 4294967296 + xl) * (yh * 4294967296 + yl) =
    (xh * yh) * 18446744073709551616 + (xl * yh + xh * yl) * 4294967296 + xl * yl
Proof
  simp [arithmeticTheory.LEFT_ADD_DISTRIB, arithmeticTheory.RIGHT_ADD_DISTRIB]
QED

Theorem hi_cols[local]:
  !(xh : word32) (xl : word32) (yh : word32) (yl : word32).
    n2w (((w2n xh * 4294967296 + w2n xl) * (w2n yh * 4294967296 + w2n yl)) DIV 18446744073709551616) : word64 =
    (w2w xh * w2w yh) + ((w2w xl * w2w yh) >>> 32) + ((w2w xh * w2w yl) >>> 32) +
    ((w2w (w2w ((w2w xl : word64) * w2w yh) : word32) + w2w (w2w ((w2w xh : word64) * w2w yl) : word32) +
      ((w2w xl * w2w yl) >>> 32)) >>> 32)
Proof
  rpt gen_tac >> rewrite_tac [ring_halves, nat_cols, prod_n2w, low32_n2w] >> simp [lsr32_n2w, prod_lt] >>
  rewrite_tac [word_add_n2w] >> qmatch_goalsub_abbrev_tac `n2w s >>> 32` >>
  `s < 18446744073709551616` by (
     unabbrev_all_tac >>
     `w2n xl * w2n yl DIV 4294967296 < 4294967296` by simp [arithmeticTheory.DIV_LT_X, prod_lt] >>
     `w2n xh * w2n yl MOD 4294967296 < 4294967296 /\ w2n xl * w2n yh MOD 4294967296 < 4294967296` by simp [] >>
     decide_tac) >>
  drule lsr32_n2w >> disch_then SUBST1_TAC >> unabbrev_all_tac >> rewrite_tac [word_add_n2w] >> AP_TERM_TAC >> simp []
QED

Theorem halves_n[local]:
  !x : word64. w2n x = w2n (w2w (x >>> 32) : word32) * 4294967296 + w2n (w2w x : word32)
Proof
  Cases >> fs [dimword_def] >> simp [w2w_def, w2n_lsr, w2n_n2w] >>
  `n DIV 4294967296 < 4294967296` by simp [arithmeticTheory.DIV_LT_X] >> simp [arithmeticTheory.LESS_MOD] >>
  metis_tac [div_mod_k, arithmeticTheory.ADD_COMM, arithmeticTheory.MULT_COMM]
QED

Theorem hi64_cols:
  !(x : word64) (y : word64). n2w ((w2n x * w2n y) DIV 18446744073709551616) : word64 =
    (w2w (w2w (x >>> 32) : word32) * w2w (w2w (y >>> 32) : word32)) +
    ((w2w (w2w x : word32) * w2w (w2w (y >>> 32) : word32)) >>> 32) +
    ((w2w (w2w (x >>> 32) : word32) * w2w (w2w y : word32)) >>> 32) +
    ((w2w (w2w ((w2w (w2w x : word32) : word64) * w2w (w2w (y >>> 32) : word32)) : word32) +
      w2w (w2w ((w2w (w2w (x >>> 32) : word32) : word64) * w2w (w2w y : word32)) : word32) +
      ((w2w (w2w x : word32) * w2w (w2w y : word32)) >>> 32)) >>> 32)
Proof
  rpt gen_tac >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [halves_n])) >> MATCH_ACCEPT_TAC hi_cols
QED

(* A product of two 32-bit words has a high half below 0xFFFFFFFF: adding a carry to it does not wrap. *)
Theorem prod_bound:
  !(a : word32) (b : word32). (w2w a : word64) * w2w b <+ 0xFFFFFFFF00000000w
Proof
  Cases >> Cases >> fs [dimword_def] >> simp [w2w_def, w2n_n2w, word_mul_n2w, WORD_LO] >>
  `n * n' <= 4294967295 * 4294967295` by (irule arithmeticTheory.LESS_MONO_MULT2 >> simp []) >>
  `n * n' < 18446744073709551616` by (pop_assum mp_tac >> simp []) >> simp [arithmeticTheory.LESS_MOD]
QED

(* adc's carry out, as a 64-bit sum. *)
Theorem carry3:
  !(a : word32) (b : word32) c.
    4294967296 <= bool2num c + (w2n a + w2n b) <=> 4294967296w <=+ (w2w a + w2w b + (if c then 1w else 0w) : word64)
Proof
  Cases >> Cases >> Cases >> fs [dimword_def, x86_opsemTheory.bool2num_def, w2w_def, w2n_n2w, word_add_n2w, WORD_LS]
QED

Theorem carry2:
  !(a : word32) c. 4294967296 <= bool2num c + w2n a <=> 4294967296w <=+ (w2w a + (if c then 1w else 0w) : word64)
Proof
  Cases >> Cases >> fs [dimword_def, x86_opsemTheory.bool2num_def, w2w_def, w2n_n2w, word_add_n2w, WORD_LS]
QED

(* Each 64-bit product in the goal becomes a variable, so that the bit-blaster sees only additions and shifts. *)
fun gen_prods (asl, g) =
  let val ps = op_mk_set aconv (find_terms (fn t => wordsSyntax.is_word_mul t andalso type_of t = ``:word64``) g)
      val vs = map (fn (i, p) => (p, mk_var ("p" ^ Int.toString i, type_of p))) (Lib.enumerate 0 ps)
  in MAP_EVERY (fn (p, v) => SPEC_TAC (p, v)) vs (asl, g) end;

(* prod_bound for each 64-bit product in the goal, as a hypothesis. *)
fun bound_prods (asl, g) =
  let val ps = op_mk_set aconv (find_terms (fn t => wordsSyntax.is_word_mul t andalso type_of t = ``:word64``) g)
      fun bnd p = let val (x, y) = wordsSyntax.dest_word_mul p
                  in SPECL [fst (wordsSyntax.dest_w2w x), fst (wordsSyntax.dest_w2w y)] prod_bound end
  in MAP_EVERY (mp_tac o bnd) ps (asl, g) end;

Theorem mul_seq:
  a < 16 /\ b < 16 /\ c < 16 /\ vm_blk r A ==>
  ?A'. aseq (mul_code a b c) A = SOME A' /\ keeps A A' /\ vm_blk (set_reg r a (alu_eval Mul (r b) (r c))) A'
Proof
  rpt strip_tac >> imp_res_tac vm_blk_slots >> fs ([mul_code_def, alu_eval_def] @ run_rw) >>
  conj_tac >- simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >>
  irule vm_blk_put >> simp [] >> qexists_tac `A` >> simp [] >> irule upd2 >>
  ONCE_REWRITE_TAC [mul_d64] >> rewrite_tac [mul_lo32, mul_hi32] >> simp_tac bool_ss [WORD_MULT_COMM] >> gen_prods >>
  BBLAST_TAC
QED

(* mulhu, after hi64_cols: each product is split into its 32-bit halves, the low half of the result is a sum of the same terms
   in another order, and the high half is the carry chain below. *)
Theorem split_ex[local]:
  !p : word64. ?(h : word32) (l : word32). p = (w2w h << 32) || w2w l
Proof
  gen_tac >> qexists_tac `(w2w (p >>> 32)) : word32` >> qexists_tac `(w2w p) : word32` >> BBLAST_TAC
QED

Theorem halves_rw[local]:
  (!(h : word32) (l : word32). (w2w ((w2w h : word64) << 32 || w2w l) : word32) = l) /\
  (!(h : word32) (l : word32). (w2w (((w2w h : word64) << 32 || w2w l) >>> 32) : word32) = h) /\
  (!(h : word32) (l : word32). ((w2w h : word64) << 32 || w2w l) >>> 32 = w2w h) /\
  (!(h : word32) (l : word32). ((w2w h : word64) << 32 || w2w l) <+ 0xFFFFFFFF00000000w <=> h <> 0xFFFFFFFFw) /\
  (!x : word32. (w2w (w2w x : word64) : word32) = x) /\
  (!(a : word64) (b : word64). (w2w (a + b) : word32) = w2w a + w2w b)
Proof
  rpt conj_tac >> BBLAST_TAC
QED

(* The carries out of a + b and then + c, as the top of the 64-bit sum. *)
Theorem carry_lo[local]:
  !(a : word32) (b : word32) (c : word32). (w2w ((w2w b + w2w c + w2w a : word64) >>> 32) : word32) =
    (if a + b <+ b then 1w else 0w) + (if a + b + c <+ c then 1w else 0w)
Proof
  rpt gen_tac >> if_blast
QED

Theorem carry_64[local]:
  !(a : word32) (b : word32) (c : word32). (w2w b + w2w c + w2w a : word64) >>> 32 =
    w2w ((if a + b <+ b then 1w else 0w) + (if a + b + c <+ c then 1w else 0w) : word32)
Proof
  rpt gen_tac >> if_blast
QED

Theorem hi_add[local]:
  !(h3 : word32) (l3 : word32) (t : word64).
    (w2w ((((w2w h3 : word64) << 32 || w2w l3) + t) >>> 32) : word32) = h3 + w2w (t >>> 32) + (if l3 + w2w t <+ l3 then 1w else 0w)
Proof
  rpt gen_tac >> if_blast
QED

Theorem hi_add3[local]:
  !(h3 : word32) (l3 : word32) (a : word64) b c.
    (w2w ((((w2w h3 : word64) << 32 || w2w l3) + a + b + c) >>> 32) : word32) =
    h3 + w2w ((a + b + c) >>> 32) + (if l3 + w2w (a + b + c) <+ l3 then 1w else 0w)
Proof
  rpt gen_tac >> qspecl_then [`h3`, `l3`, `a + b + c`] mp_tac hi_add >> rewrite_tac [WORD_ADD_ASSOC]
QED

(* adc of the second carry into h2 + the first carry cannot wrap, since h2 is below 0xFFFFFFFF. *)
Theorem hi_carry[local]:
  !(h2 : word32) (h1 : word32) x1 x2. h2 <> 0xFFFFFFFFw ==>
    (w2w ((w2w h2 + w2w h1 + w2w ((if x1 then 1w else 0w) + (if x2 then 1w else 0w) : word32) : word64) >>> 32) : word32) =
    if 0x100000000w <=+ (w2w h1 + w2w (h2 + if x1 then 1w else 0w) + (if x2 then 1w else 0w) : word64) then 1w else 0w
Proof
  rpt gen_tac >> Cases_on `x1` >> Cases_on `x2` >> simp [] >> if_blast
QED

Theorem hi_half[local]:
  !(h3 : word32) (l3 : word32) (h2 : word32) (h1 : word32) x1 x2. h2 <> 0xFFFFFFFFw ==>
    h3 + (if h2 + h1 + l3 + (if x1 then 1w else 0w) + (if x2 then 1w else 0w) <+ l3 then 1w else 0w) +
    (if 0x100000000w <=+ (w2w h1 + w2w (h2 + if x1 then 1w else 0w) + (if x2 then 1w else 0w) : word64) then 1w else 0w) =
    w2w ((((w2w h3 : word64) << 32 || w2w l3) + w2w h2 + w2w h1 +
          w2w ((if x1 then 1w else 0w) + (if x2 then 1w else 0w) : word32)) >>> 32)
Proof
  rpt strip_tac >> rewrite_tac [hi_add3] >> drule hi_carry >> disch_then (fn th => rewrite_tac [th]) >>
  rewrite_tac [halves_rw] >> simp_tac bool_ss [AC WORD_ADD_ASSOC WORD_ADD_COMM]
QED

Theorem mulhu_seq:
  a < 16 /\ b < 16 /\ c < 16 /\ vm_blk r A ==>
  ?A'. aseq (mulhu_code a b c) A = SOME A' /\ keeps A A' /\ vm_blk (set_reg r a (alu_eval Mulhu (r b) (r c))) A'
Proof
  rpt strip_tac >> imp_res_tac vm_blk_slots >> fs ([mul_hi32, carry3, carry2, mulhu_code_def, alu_eval_def] @ run_rw) >>
  conj_tac >- simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >>
  irule vm_blk_put >> simp [] >> qexists_tac `A` >> simp [] >> irule upd2 >>
  rewrite_tac [hi64_cols, mul_lo32, mul_hi32] >> simp_tac bool_ss [WORD_MULT_COMM] >> bound_prods >> gen_prods >>
  rpt gen_tac >>
  MAP_EVERY (fn v => strip_assume_tac (SPEC v split_ex) >> pop_assum SUBST_ALL_TAC)
    [``p0 : word64``, ``p1 : word64``, ``p2 : word64``, ``p3 : word64``] >>
  rewrite_tac [halves_rw, carry_lo, carry_64] >> rpt strip_tac
  >- (irule hi_half >> first_assum ACCEPT_TAC)
  >> simp_tac bool_ss [AC WORD_ADD_ASSOC WORD_ADD_COMM]
QED

(* ---- Operations ---- *)

(* The registers an operation leaves, as nop_eval gives them (op_regs_nop). *)
Definition op_regs_def:
  op_regs op (r : num -> word64) =
    case op of
    | NLi a imm => set_reg r a (sw2sw imm)
    | NMov a b => set_reg r a (r b)
    | NExt f a b => set_reg r a (ext_eval f (r b))
    | NAlu f a b c => set_reg r a (alu_eval f (r b) (r c))
    | NSel a b c d => set_reg r a (if r b <> 0w then r c else r d)
    | _ => r
End

(* The registers an operation names are VM registers, 0 to 15. *)
Definition op_ok_def:
  op_ok op <=>
    case op of
    | NLi a imm => a < 16
    | NMov a b => a < 16 /\ b < 16
    | NExt f a b => a < 16 /\ b < 16
    | NAlu f a b c => a < 16 /\ b < 16 /\ c < 16
    | NSel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16
    | _ => F
End

Theorem op_regs_nop:
  op_code op = SOME is ==> nop_eval fo host p op s w = (INL (s with regs := op_regs op s.regs), w)
Proof
  Cases_on `op` >> rw [op_code_def, nop_eval_def, op_regs_def, set_r_def, LET_THM]
QED

(* The operations whose code has no branch. *)
Definition straight_op_def:
  straight_op op <=>
    case op of
    | NAlu f a b c => f <> Shl /\ f <> Shr /\ f <> Sra
    | _ => T
End

Theorem straight_op_seq:
  op_code op = SOME is /\ op_ok op /\ straight_op op /\ vm_blk r A ==>
  ?A'. aseq is A = SOME A' /\ keeps A A' /\ vm_blk (op_regs op r) A'
Proof
  Cases_on `op` >> simp [op_code_def, op_ok_def, straight_op_def, op_regs_def] >> rpt strip_tac >> gvs []
  >- (irule li_seq >> simp [])
  >- (irule mov_seq >> simp [])
  >- (irule ext_seq >> simp [])
  >- (qmatch_asmsub_rename_tac `alu_code f _ _ _` >> Cases_on `f` >> gvs [alu_code_def] >>
      FIRST [irule mul_seq >> simp [], irule mulhu_seq >> simp [], irule alu_seq >> simp [alu_code_def]])
  >> irule sel_seq >> simp []
QED

Theorem straight_op_code:
  op_code op = SOME is /\ straight_op op ==> EVERY (\i. ~is_je i) is /\ LENGTH (bytes is) < 4294967296
Proof
  Cases_on `op` >> simp [op_code_def, straight_op_def] >> rpt strip_tac >> gvs [alu_code_def, AllCaseEqs ()] >>
  TRY (Cases_on `e`) >>
  simp [li_code_def, mov_code_def, ext_code_def, two_code_def, ltu_code_def, slt_code_def, eq_code_def, bit_out_def,
        mul_code_def, mulhu_code_def, sel_code_def, is_je_def, bytes_def, enc_length]
QED

(* op_correct, for the operations whose code has no branch: from an abstract state at the code's start whose block holds the VM's
   registers r, the code runs to its end, keeps EBP, ESI, EDI and ESP, and leaves the block holding op_regs op r. *)
Theorem straight_op_correct:
  op_code op = SOME is /\ op_ok op /\ straight_op op /\ vm_blk r A ==> runs_to A.E is A (op_regs op r)
Proof
  strip_tac >> drule_all straight_op_seq >> strip_tac >> drule_all straight_op_code >> strip_tac >>
  rw [runs_to_def] >> qexists_tac `LENGTH is` >> qexists_tac `A'` >> drule_all straight_run >> simp []
QED

(* ---- Shifts by a register ---- *)

(* The 64-bit value in EDX:EAX. *)
Definition pv_def:
  pv (A : ast) = (w2w (A.R EDX) << 32 || w2w (A.R EAX)) : word64
End

(* What a step of the ladder does: shifts EDX:EAX by k, and keeps ECX, the block, EBP, ESI, EDI and ESP. *)
Definition step_ok_def:
  step_ok f (g : word64 -> num -> word64) k <=>
    EVERY (\i. ~is_je i) (f k) /\ LENGTH (bytes (f k)) < 128 /\
    !A. ?A'. aseq (f k) A = SOME A' /\ pv A' = g (pv A) k /\ A'.R ECX = A.R ECX /\ A'.B = A.B /\ keeps A A'
End

fun step_tac def =
  rw [step_ok_def, def, is_je_def, bytes_def, enc_length] >>
  simp ([pv_def, keeps_def] @ run_rw) >> BBLAST_TAC;

Theorem shl_step_ok:
  MEM k [32; 16; 8; 4; 2; 1] ==> step_ok shl_step word_lsl k
Proof
  rw [] >> step_tac shl_step_def
QED

Theorem shr_step_ok:
  MEM k [32; 16; 8; 4; 2; 1] ==> step_ok shr_step word_lsr k
Proof
  rw [] >> step_tac shr_step_def
QED

Theorem sra_step_ok:
  MEM k [32; 16; 8; 4; 2; 1] ==> step_ok sra_step word_asr k
Proof
  rw [] >> step_tac sra_step_def
QED

(* The ladder computes the shift: each stage whose bit of the count is set shifts by its size. *)
Theorem mod64:
  !c : word32. w2n (w2w c : word64) MOD 64 = w2n ((w2w c : word64) && 63w)
Proof
  gen_tac >> `(63w : word64) = n2w (2 ** 6 - 1)` by simp [] >> pop_assum SUBST1_TAC >>
  rewrite_tac [w2w_def, WORD_AND_EXP_SUB1] >> simp [w2n_n2w] >>
  `w2n c < 4294967296` by (assume_tac (Q.ISPEC `c:word32` w2n_lt) >> fs [dimword_def]) >>
  `w2n c MOD 64 < 64` by simp [] >>
  `w2n c < 18446744073709551616 /\ w2n c MOD 64 < 18446744073709551616` by decide_tac >>
  simp [arithmeticTheory.LESS_MOD]
QED
Theorem ladder_shl: !x : word64 c : word32.
  (let v1 = if c && 32w = 0w then x else x << 32 in
   let v2 = if c && 16w = 0w then v1 else v1 << 16 in
   let v3 = if c && 8w = 0w then v2 else v2 << 8 in
   let v4 = if c && 4w = 0w then v3 else v3 << 4 in
   let v5 = if c && 2w = 0w then v4 else v4 << 2 in
   if c && 1w = 0w then v5 else v5 << 1) = x << (w2n (w2w c : word64) MOD 64)
Proof
  rewrite_tac [mod64, GSYM word_lsl_bv_def] >> simp_tac std_ss [LET_THM] >> rpt gen_tac >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem ladder_shr: !x : word64 c : word32.
  (let v1 = if c && 32w = 0w then x else x >>> 32 in
   let v2 = if c && 16w = 0w then v1 else v1 >>> 16 in
   let v3 = if c && 8w = 0w then v2 else v2 >>> 8 in
   let v4 = if c && 4w = 0w then v3 else v3 >>> 4 in
   let v5 = if c && 2w = 0w then v4 else v4 >>> 2 in
   if c && 1w = 0w then v5 else v5 >>> 1) = x >>> (w2n (w2w c : word64) MOD 64)
Proof
  rewrite_tac [mod64, GSYM word_lsr_bv_def] >> simp_tac std_ss [LET_THM] >> rpt gen_tac >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem ladder_sra: !x : word64 c : word32.
  (let v1 = if c && 32w = 0w then x else x >> 32 in
   let v2 = if c && 16w = 0w then v1 else v1 >> 16 in
   let v3 = if c && 8w = 0w then v2 else v2 >> 8 in
   let v4 = if c && 4w = 0w then v3 else v3 >> 4 in
   let v5 = if c && 2w = 0w then v4 else v4 >> 2 in
   if c && 1w = 0w then v5 else v5 >> 1) = x >> (w2n (w2w c : word64) MOD 64)
Proof
  rewrite_tac [mod64, GSYM word_asr_bv_def] >> simp_tac std_ss [LET_THM] >> rpt gen_tac >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED


(* ---- Branches ---- *)

Definition seg_def:
  seg base is A A' <=> ?n. arun n base is A = SOME A'
End

Theorem seg_trans:
  seg base is A A1 /\ seg base is A1 A2 ==> seg base is A A2
Proof
  rw [seg_def] >> qexists_tac `n + n'` >> simp [arun_add]
QED

(* One instruction, any, at its place in the code. *)
Theorem one_step:
  A.E = base + n2w (LENGTH (bytes pre)) /\ LENGTH (bytes (pre ++ i :: rest)) < 4294967296 /\ aexec i A = SOME A' ==>
  arun 1 base (pre ++ i :: rest) A = SOME A'
Proof
  strip_tac >> `LENGTH (bytes pre) < 4294967296` by fs [bytes_append] >>
  qspecl_then [`pre`, `i :: rest`, `0`] mp_tac fetch_append >>
  simp [ia32InsTheory.fetch_def, numLib.SUC_RULE ia32InsTheory.arun_def]
QED

(* A stage of the ladder: test a bit of ECX and skip the body when it is 0. The stage runs to its end, and leaves the registers and
   the block as they were when the bit is 0, or as the body leaves them when it is 1. *)
Theorem stage_seg:
  !pre post k body A Q.
    EVERY (\i. ~is_je i) body /\ LENGTH (bytes body) < 128 /\
    LENGTH (bytes (pre ++ stage k body ++ post)) < 4294967296 /\ A.E = base + n2w (LENGTH (bytes pre)) /\
    (!A1. A1.R = A.R /\ A1.B = A.B ==> ?A2. aseq body A1 = SOME A2 /\ Q A2) ==>
    ?A'. seg base (pre ++ stage k body ++ post) A A' /\ A'.E = base + n2w (LENGTH (bytes (pre ++ stage k body))) /\
         (if A.R ECX && n2w k = 0w then A'.R = A.R /\ A'.B = A.B else Q A')
Proof
  rpt gen_tac >> strip_tac >>
  `pre ++ stage k body ++ post = pre ++ TestI ECX (n2w k) :: (Je (LENGTH (bytes body)) :: (body ++ post))` by simp [stage_def] >>
  `bytes (pre ++ stage k body) = bytes pre ++ enc (TestI ECX (n2w k)) ++ enc (Je (LENGTH (bytes body))) ++ bytes body` by
    simp [stage_def, bytes_append, bytes_def] >>
  asm_rewrite_tac [] >>
  qabbrev_tac `A1 = A with <| F := logic_flags A.F (A.R ECX && n2w k) ; E := A.E + 6w |>` >>
  `arun 1 base (pre ++ TestI ECX (n2w k) :: (Je (LENGTH (bytes body)) :: (body ++ post))) A = SOME A1` by
    (irule one_step >> qpat_x_assum `_ = pre ++ _` (SUBST_ALL_TAC o GSYM) >>
     simp [Abbr `A1`, aexec_def, scratch_def, next_def, enc_length]) >>
  qabbrev_tac `L = LENGTH (bytes body)` >>
  qabbrev_tac `A2 = A1 with E := if A.R ECX && n2w k = 0w then A1.E + 2w + n2w L else A1.E + 2w` >>
  `pre ++ TestI ECX (n2w k) :: Je L :: (body ++ post) = (pre ++ [TestI ECX (n2w k)]) ++ Je L :: (body ++ post)` by simp [] >>
  `arun 1 base (pre ++ TestI ECX (n2w k) :: Je L :: (body ++ post)) A1 = SOME A2` by
    (pop_assum SUBST1_TAC >> irule one_step >> rpt conj_tac
     >- (qpat_x_assum `LENGTH (bytes (pre ++ stage k body ++ post)) < _` mp_tac >>
         simp [stage_def, bytes_append, bytes_def, enc_length])
     >- (qunabbrev_tac `A1` >>
         asm_rewrite_tac [bytes_append, bytes_def, listTheory.MAP, listTheory.FLAT, listTheory.APPEND_NIL,
                          listTheory.LENGTH_APPEND, enc_length] >>
         simp_tac (srw_ss()) [] >> rewrite_tac [GSYM word_add_n2w, WORD_ADD_ASSOC])
     >> simp [Abbr `A1`, Abbr `A2`, aexec_def, next_def, enc_length, logic_flags_def, pzs_def,
              combinTheory.APPLY_UPDATE_THM]) >>
  qpat_x_assum `_ = pre ++ [_] ++ _` kall_tac >>
  `seg base (pre ++ TestI ECX (n2w k) :: Je L :: (body ++ post)) A A2` by
    (rw [seg_def] >> qexists_tac `1 + 1` >> rewrite_tac [arun_add] >> asm_rewrite_tac [] >> simp []) >>
  `A2.R = A.R /\ A2.B = A.B` by simp [Abbr `A2`, Abbr `A1`] >>
  `LENGTH (bytes (pre ++ TestI ECX (n2w k) :: Je L :: (body ++ post))) < 4294967296` by
    (qpat_x_assum `LENGTH (bytes (pre ++ stage k body ++ post)) < _` mp_tac >> asm_rewrite_tac []) >>
  Cases_on `A.R ECX && n2w k = 0w` >> asm_rewrite_tac []
  >- (qexists_tac `A2` >> asm_rewrite_tac [] >>
      simp [Abbr `A2`, Abbr `A1`, bytes_append, enc_length, Abbr `L`] >>
      rewrite_tac [GSYM word_add_n2w, WORD_ADD_ASSOC]) >>
  first_x_assum (qspec_then `A2` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `pre' = pre ++ [TestI ECX (n2w k); Je L]` >>
  `pre ++ TestI ECX (n2w k) :: Je L :: (body ++ post) = pre' ++ body ++ post` by simp [Abbr `pre'`] >>
  `A2.E = base + n2w (LENGTH (bytes pre'))` by
    (simp [Abbr `A2`, Abbr `A1`, Abbr `pre'`, bytes_append, bytes_def, enc_length] >>
     rewrite_tac [GSYM word_add_n2w, WORD_ADD_ASSOC]) >>
  qspecl_then [`body`, `pre'`, `post`, `A2`, `A2'`] mp_tac (Q.GEN `base` straight |> Q.SPEC `base`) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_x_assum `LENGTH (bytes (pre ++ TestI _ _ :: _)) < _` mp_tac >> asm_rewrite_tac []) >> strip_tac >>
  qexists_tac `A2'` >> conj_tac
  >- (irule seg_trans >> qexists_tac `A2` >> conj_tac >- first_assum ACCEPT_TAC >>
      rewrite_tac [seg_def] >> qexists_tac `LENGTH body` >> asm_rewrite_tac []) >>
  asm_rewrite_tac [] >> simp [Abbr `pre'`, bytes_append, bytes_def] >> simp [Abbr `L`, bytes_def]
QED

Definition lad_def:
  lad f ks = FLAT (MAP (\k. stage k (f k)) ks)
End

Theorem keeps_trans:
  keeps A A1 /\ keeps A1 A2 ==> keeps A A2
Proof
  rw [keeps_def]
QED

(* The stages for ks, one after another: EDX:EAX shifted by each k whose bit is set in ECX. *)
Theorem lad_seg:
  !f g ks pre post A. EVERY (step_ok f g) ks /\ LENGTH (bytes (pre ++ lad f ks ++ post)) < 4294967296 /\
    A.E = base + n2w (LENGTH (bytes pre)) ==>
    ?A'. seg base (pre ++ lad f ks ++ post) A A' /\ A'.E = base + n2w (LENGTH (bytes (pre ++ lad f ks))) /\
         pv A' = FOLDL (\v k. if A.R ECX && n2w k = 0w then v else g v k) (pv A) ks /\
         A'.R ECX = A.R ECX /\ A'.B = A.B /\ keeps A A'
Proof
  ntac 2 gen_tac >> Induct
  >- (rw [lad_def] >> qexists_tac `A` >> simp [seg_def, keeps_def] >> qexists_tac `0` >> simp [ia32InsTheory.arun_def]) >>
  rpt gen_tac >> strip_tac >>
  `lad f (h :: ks) = stage h (f h) ++ lad f ks` by simp [lad_def] >>
  `step_ok f g h` by fs [] >> qpat_x_assum `step_ok f g h` (strip_assume_tac o REWRITE_RULE [step_ok_def]) >>
  qspecl_then [`pre`, `lad f ks ++ post`, `h`, `f h`, `A`,
               `\A2. pv A2 = g (pv A) h /\ A2.R ECX = A.R ECX /\ A2.B = A.B /\ keeps A A2`] mp_tac
    (Q.GEN `base` stage_seg |> Q.SPEC `base`) >>
  impl_tac
  >- (fs [] >> rw [] >> first_x_assum (qspec_then `A1` strip_assume_tac) >> qexists_tac `A'` >>
      fs [pv_def, keeps_def]) >>
  strip_tac >>
  first_x_assum (qspecl_then [`pre ++ stage h (f h)`, `post`, `A'`] mp_tac) >>
  impl_tac >- fs [] >> strip_tac >>
  qexists_tac `A''` >> fs [] >> rpt conj_tac
  >- (irule seg_trans >> qexists_tac `A'` >> fs [])
  >- (Cases_on `A.R ECX && n2w h = 0w` >> fs [] >> fs [pv_def])
  >- (Cases_on `A.R ECX && n2w h = 0w` >> fs [])
  >- (Cases_on `A.R ECX && n2w h = 0w` >> fs [])
  >> Cases_on `A.R ECX && n2w h = 0w` >> fs [] >> metis_tac [keeps_trans, keeps_def]
QED

Theorem low6:
  !y : word64. w2n (w2w (w2w y : word32) : word64) MOD 64 = w2n y MOD 64
Proof
  gen_tac >> rewrite_tac [w2w_def] >> simp [w2n_n2w] >>
  `w2n y MOD 4294967296 < 18446744073709551616` by
    (`w2n y MOD 4294967296 < 4294967296` by simp [] >> decide_tac) >>
  simp [] >> mp_tac (arithmeticTheory.MOD_MULT_MOD |> Q.SPECL [`67108864`, `64`]) >> simp []
QED

Theorem pv_halves:
  pv A = v ==> A.R EAX = w2w v /\ A.R EDX = w2w (v >>> 32)
Proof
  rw [pv_def] >> BBLAST_TAC
QED


(* A shift by a register: load the value into EDX:EAX and the count into ECX, run the ladder, store EDX:EAX. *)
fun shift_tac f g ok_thm lad_thm =
  strip_tac >> imp_res_tac vm_blk_slots >>
  `EVERY (step_ok ^f ^g) [32; 16; 8; 4; 2; 1]` by (simp [] >> rpt conj_tac >> irule ok_thm >> simp []) >>
  qabbrev_tac `P = [Ld EAX (lo b); Ld EDX (hi b); Ld ECX (lo c)]` >>
  qabbrev_tac `Sx = [St (lo a) EAX; St (hi a) EDX]` >>
  `shift_code ^f a b c = P ++ lad ^f [32; 16; 8; 4; 2; 1] ++ Sx` by
    simp [shift_code_def, ladder_def, lad_def, Abbr `P`, Abbr `Sx`] >>
  `LENGTH (bytes (P ++ lad ^f [32; 16; 8; 4; 2; 1] ++ Sx)) < 4294967296` by
    simp [Abbr `P`, Abbr `Sx`, lad_def, stage_def, shl_step_def, shr_step_def, sra_step_def, bytes_def, enc_length] >>
  asm_rewrite_tac [] >>
  `?A1. aseq P A = SOME A1 /\ pv A1 = r b /\ A1.R ECX = w2w (r c) /\ A1.B = A.B /\ keeps A A1` by
    (simp [Abbr `P`, lo_def, hi_def, aseq_def, aexec_def, scratch_def, put_def, pv_def, keeps_def,
           combinTheory.APPLY_UPDATE_THM, next_def] >> BBLAST_TAC) >>
  qspecl_then [`P`, `[]`, `lad ^f [32; 16; 8; 4; 2; 1] ++ Sx`, `A`, `A1`] mp_tac
    (Q.GEN `base` straight |> Q.SPEC `A.E`) >>
  impl_tac >- (asm_rewrite_tac [listTheory.APPEND, listTheory.APPEND_ASSOC] >> simp [Abbr `P`, is_je_def, bytes_def]) >>
  strip_tac >>
  qspecl_then [`^f`, `^g`, `[32; 16; 8; 4; 2; 1]`, `P`, `Sx`, `A1`] mp_tac (Q.GEN `base` lad_seg |> Q.SPEC `A.E`) >>
  impl_tac >- fs [bytes_def] >> strip_tac >>
  `?A3. aseq Sx A' = SOME A3 /\ A3.B = (2 * a + 1 =+ A'.R EDX) ((2 * a =+ A'.R EAX) A'.B) /\ keeps A' A3` by
    simp [Abbr `Sx`, lo_def, hi_def, aseq_def, aexec_def, scratch_def, keeps_def, next_def, put_def] >>
  qspecl_then [`Sx`, `P ++ lad ^f [32; 16; 8; 4; 2; 1]`, `[]`, `A'`, `A3`] mp_tac
    (Q.GEN `base` straight |> Q.SPEC `A.E`) >>
  impl_tac >- fs [Abbr `Sx`, is_je_def] >> strip_tac >>
  qpat_x_assum `arun (LENGTH Sx) _ _ _ = _` (assume_tac o REWRITE_RULE [listTheory.APPEND_NIL]) >>
  qpat_x_assum `arun (LENGTH P) _ _ _ = _` (assume_tac o REWRITE_RULE [listTheory.APPEND, listTheory.APPEND_ASSOC]) >>
  `seg A.E (P ++ lad ^f [32; 16; 8; 4; 2; 1] ++ Sx) A A1` by
    (rewrite_tac [seg_def] >> qexists_tac `LENGTH P` >> first_assum ACCEPT_TAC) >>
  `seg A.E (P ++ lad ^f [32; 16; 8; 4; 2; 1] ++ Sx) A' A3` by
    (rewrite_tac [seg_def] >> qexists_tac `LENGTH Sx` >> first_assum ACCEPT_TAC) >>
  `seg A.E (P ++ lad ^f [32; 16; 8; 4; 2; 1] ++ Sx) A A3` by metis_tac [seg_trans] >>
  `pv A' = ^g (r b) (w2n (r c) MOD 64)` by
    (qpat_x_assum `pv A' = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `pv A1 = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `A1.R ECX = _` (fn th => rewrite_tac [th]) >>
     rewrite_tac [listTheory.FOLDL] >> BETA_TAC >>
     rewrite_tac [SIMP_RULE std_ss [LET_THM] lad_thm, low6]) >>
  drule pv_halves >> strip_tac >>
  qpat_x_assum `seg _ _ A A3` (strip_assume_tac o REWRITE_RULE [seg_def]) >>
  rewrite_tac [runs_to_def, alu_eval_def] >> qexists_tac `n` >> qexists_tac `A3` >> asm_rewrite_tac [] >>
  conj_tac >- metis_tac [keeps_trans] >>
  irule vm_blk_put >> asm_rewrite_tac [] >> qexists_tac `A` >> asm_rewrite_tac [] >> metis_tac [];

Theorem shl_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ vm_blk r A ==>
  runs_to A.E (shift_code shl_step a b c) A (set_reg r a (alu_eval Shl (r b) (r c)))
Proof
  shift_tac ``shl_step`` ``word_lsl : word64 -> num -> word64`` shl_step_ok ladder_shl
QED

Theorem shr_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ vm_blk r A ==>
  runs_to A.E (shift_code shr_step a b c) A (set_reg r a (alu_eval Shr (r b) (r c)))
Proof
  shift_tac ``shr_step`` ``word_lsr : word64 -> num -> word64`` shr_step_ok ladder_shr
QED

Theorem sra_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ vm_blk r A ==>
  runs_to A.E (shift_code sra_step a b c) A (set_reg r a (alu_eval Sra (r b) (r c)))
Proof
  shift_tac ``sra_step`` ``word_asr : word64 -> num -> word64`` sra_step_ok ladder_sra
QED

(* ---- op_correct ---- *)

(* From an abstract state at the code's start whose block holds the VM's registers r, an operation's code runs to its end, keeps
   EBP, ESI, EDI and ESP, and leaves the block holding the registers the operation leaves. *)
Theorem op_correct:
  op_code op = SOME is /\ op_ok op /\ vm_blk r A ==> runs_to A.E is A (op_regs op r)
Proof
  strip_tac >> Cases_on `straight_op op` >- metis_tac [straight_op_correct] >>
  Cases_on `op` >> fs [straight_op_def, op_code_def, op_ok_def, op_regs_def] >> gvs [alu_code_def] >>
  metis_tac [shl_correct, shr_correct, sra_correct]
QED
