(* NTL to IA-32 (docs/design/translator-ia32.md): the code of each NTL integer operation, and that it computes the operation on the
   VM's register block.

   VM register a is two words of the block at EBP: its low half in slot 2a, its high half in slot 2a + 1 (vm_blk). Each operation
   loads its operands' halves into scratch registers, computes, and stores the result's halves. op_correct: from an abstract state
   whose block holds the VM's registers, the operation's code runs to its end and leaves the block holding the registers nop_eval
   gives, with EBP, ESI, EDI and ESP as they were. ia32StepScript.sml says the model does the same to its state. *)
Theory ia32Ops
Ancestors
  machine ntl ia32Ins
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

(* What an operation's code is proved to do: run to its end, keep EBP, ESI, EDI and ESP, and leave the block holding r'. *)
Definition runs_to_def:
  runs_to base is A r' <=>
    ?n A'. arun n base is A = SOME A' /\ A'.E = A.E + n2w (LENGTH (bytes is)) /\ keeps A A' /\ vm_blk r' A'
End

