(* NTL to IA-32 (docs/design/translator-ia32.md): the instructions the backend uses, their bytes, and what they do on an abstract
   state that holds what the code works on: the eight registers, eip, the flags, and the 32 words of the VM's register block at EBP.

   ia32StepScript.sml proves that the model, HOL4's IA-32 model (examples/machine-code/instruction-set-models/x86), does to its own
   state what aexec says here. This theory is only definitions and the run of a list of them, so it depends on the model's types
   alone. *)
Theory ia32Ins
Ancestors
  x86_coretypes x86_ast x86_opsem x86_seq_monad bit_list
Libs
  wordsLib

(* ---- Instructions ---- *)

(* The two-operand operations, as the model names them. *)
Datatype:
  bop = BAdd | BAdc | BSub | BSbb | BAnd | BOr | BXor | BCmp
End

Datatype:
  sop = SShl | SShr | SSar
End

(* A slot j is the word at EBP + 4j: VM register a has its low half in slot 2a and its high half in slot 2a + 1. *)
Datatype:
  ins = Ld Xreg num                 (* mov r, [ebp + 4j] *)
      | St num Xreg                 (* mov [ebp + 4j], r *)
      | Op bop Xreg num             (* op r, [ebp + 4j] *)
      | OpR bop Xreg Xreg           (* op r1, r2 *)
      | OpI bop Xreg word32         (* op r, imm32 *)
      | MovR Xreg Xreg              (* mov r1, r2 *)
      | MovI Xreg word32            (* mov r, imm32 *)
      | MulM num                    (* mul dword [ebp + 4j] *)
      | Sh sop Xreg num             (* shift r by an immediate, 1 to 31 *)
      | TestI Xreg word32           (* test r, imm32 *)
      | Je num                      (* je rel8, forward, 0 to 127 *)
End

(* ---- Bytes ---- *)

Definition rnum_def:
  rnum EAX = 0n /\ rnum ECX = 1 /\ rnum EDX = 2 /\ rnum EBX = 3 /\ rnum ESP = 4 /\ rnum EBP = 5 /\ rnum ESI = 6 /\ rnum EDI = 7
End

(* The scratch registers: everything the code writes. EBP, ESI, EDI and ESP stay as they were. *)
Definition scratch_def:
  scratch r <=> r = EAX \/ r = ECX \/ r = EDX \/ r = EBX
End

(* The opcode of op r32, r/m32, and the /n of op r/m32, imm32 (81 /n). *)
Definition bop_rm_def:
  bop_rm BAdd = 0x03n /\ bop_rm BAdc = 0x13 /\ bop_rm BSub = 0x2B /\ bop_rm BSbb = 0x1B /\ bop_rm BAnd = 0x23 /\
  bop_rm BOr = 0x0B /\ bop_rm BXor = 0x33 /\ bop_rm BCmp = 0x3B
End

Definition bop_n_def:
  bop_n BAdd = 0n /\ bop_n BOr = 1 /\ bop_n BAdc = 2 /\ bop_n BSbb = 3 /\ bop_n BAnd = 4 /\ bop_n BSub = 5 /\ bop_n BXor = 6 /\
  bop_n BCmp = 7
End

Definition sop_n_def:
  sop_n SShl = 4n /\ sop_n SShr = 5 /\ sop_n SSar = 7
End

Definition imm_bytes_def:
  imm_bytes (w : word32) = [w2w w; w2w (w >>> 8); w2w (w >>> 16); w2w (w >>> 24)] : word8 list
End

(* modrm for [ebp + disp8] with reg field r: mod 01, r/m 101. *)
Definition enc_def:
  enc i : word8 list =
    case i of
    | Ld r j => [0x8Bw; n2w (0x45 + 8 * rnum r); n2w (4 * j)]
    | St j r => [0x89w; n2w (0x45 + 8 * rnum r); n2w (4 * j)]
    | Op b r j => [n2w (bop_rm b); n2w (0x45 + 8 * rnum r); n2w (4 * j)]
    | OpR b r1 r2 => [n2w (bop_rm b); n2w (0xC0 + 8 * rnum r1 + rnum r2)]
    | OpI b r w => [0x81w; n2w (0xC0 + 8 * bop_n b + rnum r)] ++ imm_bytes w
    | MovR r1 r2 => [0x8Bw; n2w (0xC0 + 8 * rnum r1 + rnum r2)]
    | MovI r w => [n2w (0xB8 + rnum r)] ++ imm_bytes w
    | MulM j => [0xF7w; 0x65w; n2w (4 * j)]
    | Sh s r k => [0xC1w; n2w (0xC0 + 8 * sop_n s + rnum r); n2w k]
    | TestI r w => [0xF7w; n2w (0xC0 + rnum r)] ++ imm_bytes w
    | Je k => [0x74w; n2w k]
End

(* ---- The abstract state ---- *)

Datatype:
  ast = <| R : Xreg -> word32 ; E : word32 ; F : Xeflags -> bool option ; B : num -> word32 |>
End

(* The flags, as x86_opsem writes them. *)
Definition pzs_def:
  pzs (f : Xeflags -> bool option) (w : word32) =
    (X_PF =+ SOME (byte_parity w)) ((X_ZF =+ SOME (w = 0w)) ((X_SF =+ SOME (word_msb w)) ((X_AF =+ NONE) f)))
End

Definition arith_flags_def:
  arith_flags f (w, c, x) = (X_CF =+ SOME c) ((X_OF =+ SOME x) (pzs f w))
End

Definition logic_flags_def:
  logic_flags f w = (X_CF =+ SOME F) ((X_OF =+ SOME F) (pzs f w))
End

Definition carry_flags_def:
  carry_flags f w c = (X_CF =+ SOME c) ((X_OF =+ NONE) (pzs f w))
End

Definition erased_def:
  erased (f : Xeflags -> bool option) =
    (X_PF =+ NONE) ((X_ZF =+ NONE) ((X_SF =+ NONE) ((X_OF =+ NONE) ((X_CF =+ NONE) ((X_AF =+ NONE) f)))))
End

(* A two-operand operation on x and y: whether it can run (adc and sbb read the carry, which must be defined), the result it
   writes, if any, and the flags it leaves. *)
Definition bop_ok_def:
  bop_ok b (f : Xeflags -> bool option) <=> (b = BAdc \/ b = BSbb) ==> f X_CF <> NONE
End

Definition cf_def:
  cf (f : Xeflags -> bool option) = bool2num (THE (f X_CF))
End

Definition bop_res_def:
  bop_res b f (x : word32) y =
    case b of
    | BAdd => SOME (x + y)
    | BSub => SOME (x - y)
    | BCmp => NONE
    | BAnd => SOME (x && y)
    | BOr => SOME (x || y)
    | BXor => SOME (x ?? y)
    | BAdc => SOME (x + y + n2w (cf f))
    | BSbb => SOME (x - (y + n2w (cf f)))
End

Definition bop_flags_def:
  bop_flags b f (x : word32) y =
    case b of
    | BAdd => arith_flags f (add_with_carry_out x y)
    | BSub => arith_flags f (sub_with_borrow_out x y)
    | BCmp => arith_flags f (sub_with_borrow_out x y)
    | BAnd => logic_flags f (x && y)
    | BOr => logic_flags f (x || y)
    | BXor => logic_flags f (x ?? y)
    | BAdc => carry_flags f (x + y + n2w (cf f)) (2 ** 32 <= w2n x + w2n y + cf f)
    | BSbb => carry_flags f (x - (y + n2w (cf f))) (w2n x < w2n y + cf f)
End

Definition sop_eval_def:
  sop_eval SShl (x : word32) k = x << k /\
  sop_eval SShr x k = x >>> k /\
  sop_eval SSar x k = x >> k
End

Definition next_def:
  next A i = A.E + n2w (LENGTH (enc i))
End

Definition put_def:
  put A r w = A with R := (r =+ w) A.R
End

Definition bop_do_def:
  bop_do A i r x y b =
    if bop_ok b A.F then
      SOME (A with <| R := (case bop_res b A.F x y of NONE => A.R | SOME w => (r =+ w) A.R) ;
                      F := bop_flags b A.F x y ; E := next A i |>)
    else NONE
End

(* One instruction. NONE for what the backend never writes: a slot outside the block, a register that is not scratch, a shift
   outside 1 to 31, a branch beyond rel8's forward reach, or a carry or zero flag the instruction reads that is undefined. *)
Definition aexec_def:
  aexec i A =
    case i of
    | Ld r j => if j < 32 /\ scratch r then SOME (put A r (A.B j) with E := next A i) else NONE
    | St j r => if j < 32 /\ scratch r then SOME (A with <| B := (j =+ A.R r) A.B ; E := next A i |>) else NONE
    | Op b r j => if j < 32 /\ scratch r then bop_do A i r (A.R r) (A.B j) b else NONE
    | OpR b r1 r2 => if scratch r1 /\ scratch r2 then bop_do A i r1 (A.R r1) (A.R r2) b else NONE
    | OpI b r w => if scratch r then bop_do A i r (A.R r) w b else NONE
    | MovR r1 r2 => if scratch r1 /\ scratch r2 then SOME (put A r1 (A.R r2) with E := next A i) else NONE
    | MovI r w => if scratch r then SOME (put A r w with E := next A i) else NONE
    | MulM j =>
        if j < 32 then
          SOME (A with <| R := (EDX =+ n2w ((w2n (A.R EAX) * w2n (A.B j)) DIV 2 ** 32)) ((EAX =+ A.R EAX * A.B j) A.R) ;
                          F := erased A.F ; E := next A i |>)
        else NONE
    | Sh s r k =>
        if scratch r /\ 0 < k /\ k < 32 then
          SOME (A with <| R := (r =+ sop_eval s (A.R r) k) A.R ; F := erased A.F ; E := next A i |>)
        else NONE
    | TestI r w => if scratch r then SOME (A with <| F := logic_flags A.F (A.R r && w) ; E := next A i |>) else NONE
    | Je k =>
        if k < 128 /\ A.F X_ZF <> NONE then SOME (A with E := if THE (A.F X_ZF) then next A i + n2w k else next A i)
        else NONE
End

(* ---- Runs of code ---- *)

(* The instruction that starts at byte off of the code, if one does. *)
Definition fetch_def:
  fetch [] (off : num) = NONE /\
  fetch (i :: is) off = if off = 0 then SOME i else if LENGTH (enc i) <= off then fetch is (off - LENGTH (enc i)) else NONE
End

Definition bytes_def:
  bytes is = FLAT (MAP enc is)
End

(* n instructions of the code at base. *)
Definition arun_def:
  arun 0 base is A = SOME A /\
  arun (SUC n) base is A =
    case fetch is (w2n (A.E - base)) of
    | NONE => NONE
    | SOME i => case aexec i A of NONE => NONE | SOME A' => arun n base is A'
End

Theorem arun_add:
  !m n base is A. arun (m + n) base is A = case arun m base is A of NONE => NONE | SOME A' => arun n base is A'
Proof
  Induct >> rw [arun_def, arithmeticTheory.ADD_CLAUSES] >>
  BasicProvers.EVERY_CASE_TAC >> fs []
QED

Theorem enc_length:
  !i. LENGTH (enc i) = case i of OpI _ _ _ => 6 | MovI _ _ => 5 | TestI _ _ => 6 | OpR _ _ _ => 2 | MovR _ _ => 2
                                | Je _ => 2 | _ => 3
Proof
  Cases >> rw [enc_def, imm_bytes_def]
QED

Theorem fetch_bytes:
  !is off i. fetch is off = SOME i ==>
             off + LENGTH (enc i) <= LENGTH (bytes is) /\
             !k. k < LENGTH (enc i) ==> EL (off + k) (bytes is) = EL k (enc i)
Proof
  Induct >> simp [fetch_def, bytes_def] >> rpt gen_tac >> IF_CASES_TAC
  >- (rw [] >> simp [rich_listTheory.EL_APPEND1])
  >> IF_CASES_TAC >> rw [] >> first_x_assum drule >> fs [bytes_def] >> rw [] >>
  first_x_assum drule >> strip_tac >>
  `off + k = LENGTH (enc h) + (off - LENGTH (enc h) + k)` by decide_tac >> pop_assum SUBST1_TAC >>
  simp [rich_listTheory.EL_APPEND2]
QED
