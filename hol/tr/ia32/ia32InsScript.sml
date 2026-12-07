(* NTL to IA-32 (docs/design/translator-ia32.md): the instructions the backend uses, their bytes, and what they do on an abstract
   state that holds what the code works on: the eight registers, eip, the flags, the 32 words of the VM's register block at EBP, and
   the bytes of the rest of memory with which of them can be read and which written.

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

(* The conditions of jcc the code uses. *)
Datatype:
  cnd = CE | CNE | CA | CNA | CB | CNB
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
      | LdD Xreg Xreg num           (* mov r, [b + d8], b EDI or ESP *)
      | StD Xreg num Xreg           (* mov [b + d8], r *)
      | OpS bop Xreg Xreg num       (* op r, [b + d8] *)
      | OpD bop Xreg num Xreg       (* op [b + d8], r *)
      | LdX Xreg num                (* mov r, [esi + eax + d8] *)
      | StX num Xreg                (* mov [esi + eax + d8], r *)
      | LdXB Xreg num               (* movzx r, byte [esi + eax + d8] *)
      | StXB num Xreg               (* mov byte [esi + eax + d8], r8 *)
      | LdT Xreg word32             (* mov r, [ebx + 4 * eax + d32] *)
      | Push Xreg                   (* push r *)
      | Pop Xreg                    (* pop r *)
      | Call word32                 (* call rel32 *)
      | CallR Xreg                  (* call r *)
      | Jmp word32                  (* jmp rel32 *)
      | Jcc cnd word32              (* jcc rel32 *)
      | JmpR Xreg                   (* jmp r *)
      | Ret                         (* ret *)
      | DivM num                    (* div dword [ebp + 4j] *)
      | SpOp bop word32             (* add or sub esp, imm32 *)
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

(* The opcode of op r/m32, r32. *)
Definition bop_mr_def:
  bop_mr BAdd = 0x01n /\ bop_mr BAdc = 0x11 /\ bop_mr BSub = 0x29 /\ bop_mr BSbb = 0x19 /\ bop_mr BAnd = 0x21 /\
  bop_mr BOr = 0x09 /\ bop_mr BXor = 0x31 /\ bop_mr BCmp = 0x39
End

Definition cnd_n_def:
  cnd_n CE = 0x84n /\ cnd_n CNE = 0x85 /\ cnd_n CA = 0x87 /\ cnd_n CNA = 0x86 /\ cnd_n CB = 0x82 /\ cnd_n CNB = 0x83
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

(* modrm, and a SIB byte for ESP, for [b + disp8] with reg field g. *)
Definition dsp_def:
  dsp b g (d : num) : word8 list =
    if b = ESP then [n2w (0x44 + 8 * g); 0x24w; n2w d] else [n2w (0x40 + 8 * g + rnum b); n2w d]
End

(* modrm for [ebp + disp8] with reg field r: mod 01, r/m 101. [esi + eax + disp8] is modrm with r/m 100 and SIB 06. *)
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
    | LdD r b d => 0x8Bw :: dsp b (rnum r) d
    | StD b d r => 0x89w :: dsp b (rnum r) d
    | OpS f r b d => n2w (bop_rm f) :: dsp b (rnum r) d
    | OpD f b d r => n2w (bop_mr f) :: dsp b (rnum r) d
    | LdX r d => [0x8Bw; n2w (0x44 + 8 * rnum r); 0x06w; n2w d]
    | StX d r => [0x89w; n2w (0x44 + 8 * rnum r); 0x06w; n2w d]
    | LdXB r d => [0x0Fw; 0xB6w; n2w (0x44 + 8 * rnum r); 0x06w; n2w d]
    | StXB d r => [0x88w; n2w (0x44 + 8 * rnum r); 0x06w; n2w d]
    | LdT r d => [0x8Bw; n2w (0x84 + 8 * rnum r); 0x83w] ++ imm_bytes d
    | Push r => [n2w (0x50 + rnum r)]
    | Pop r => [n2w (0x58 + rnum r)]
    | Call k => 0xE8w :: imm_bytes k
    | CallR r => [0xFFw; n2w (0xD0 + rnum r)]
    | Jmp k => 0xE9w :: imm_bytes k
    | Jcc c k => [0x0Fw; n2w (cnd_n c)] ++ imm_bytes k
    | JmpR r => [0xFFw; n2w (0xE0 + rnum r)]
    | Ret => [0xC3w]
    | DivM j => [0xF7w; 0x75w; n2w (4 * j)]
    | SpOp f w => [0x81w; n2w (0xC4 + 8 * bop_n f)] ++ imm_bytes w
End

(* ---- The abstract state ---- *)

(* M is memory outside the register block, RD the addresses there that can be read, WR those that can be written. *)
Datatype:
  ast = <| R : Xreg -> word32 ; E : word32 ; F : Xeflags -> bool option ; B : num -> word32 ;
           M : word32 -> word8 ; RD : word32 -> bool ; WR : word32 -> bool |>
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

(* Memory outside the block: a word is four bytes, little-endian, as the model reads and writes them. *)
Definition rd4_def:
  rd4 A (a : word32) = bytes2word [A.M a; A.M (a + 1w); A.M (a + 2w); A.M (a + 3w)] : word32
End

Definition rd_ok4_def:
  rd_ok4 A (a : word32) <=> A.RD a /\ A.RD (a + 1w) /\ A.RD (a + 2w) /\ A.RD (a + 3w)
End

Definition wr_ok4_def:
  wr_ok4 A (a : word32) <=> A.WR a /\ A.WR (a + 1w) /\ A.WR (a + 2w) /\ A.WR (a + 3w)
End

Definition wr4_def:
  wr4 A (a : word32) (w : word32) =
    A with M := (a + 3w =+ EL 3 (word2bytes 4 w)) ((a + 2w =+ EL 2 (word2bytes 4 w))
                ((a + 1w =+ EL 1 (word2bytes 4 w)) ((a =+ EL 0 (word2bytes 4 w)) A.M)))
End

Definition wr1_def:
  wr1 A (a : word32) (b : word8) = A with M := (a =+ b) A.M
End

(* The address of [b + d8], of [esi + eax + d8] and of [ebx + 4 * eax + d32], as the model computes them. *)
Definition baddr_def:
  baddr A b (d : num) = A.R b + n2w d
End

Definition xaddr_def:
  xaddr A (d : num) = A.R EAX + A.R ESI + n2w d
End

Definition taddr_def:
  taddr A (d : word32) = 4w * A.R EAX + A.R EBX + d
End

Definition cnd_ok_def:
  cnd_ok c (f : Xeflags -> bool option) <=>
    case c of CE => f X_ZF <> NONE | CNE => f X_ZF <> NONE | CB => f X_CF <> NONE | CNB => f X_CF <> NONE
            | _ => f X_ZF <> NONE /\ f X_CF <> NONE
End

Definition cnd_val_def:
  cnd_val c (f : Xeflags -> bool option) <=>
    case c of CE => THE (f X_ZF) | CNE => ~THE (f X_ZF) | CA => ~THE (f X_CF) /\ ~THE (f X_ZF)
            | CNA => THE (f X_CF) \/ THE (f X_ZF) | CB => THE (f X_CF) | CNB => ~THE (f X_CF)
End

(* op [b + d8], r: the result, if any, goes to memory. *)
Definition opd_do_def:
  opd_do A i a x y b =
    if bop_ok b A.F then
      SOME ((case bop_res b A.F x y of NONE => A | SOME w => wr4 A a w) with
              <| F := bop_flags b A.F x y ; E := next A i |>)
    else NONE
End

(* The base registers of [b + d8]. *)
Definition dbase_def:
  dbase b <=> b = EDI \/ b = ESP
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
    | LdD r b d =>
        if dbase b /\ r <> ESP /\ d < 128 /\ rd_ok4 A (baddr A b d) then SOME (put A r (rd4 A (baddr A b d)) with E := next A i)
        else NONE
    | StD b d r =>
        if dbase b /\ scratch r /\ d < 128 /\ wr_ok4 A (baddr A b d) then SOME (wr4 A (baddr A b d) (A.R r) with E := next A i)
        else NONE
    | OpS f r b d =>
        if dbase b /\ scratch r /\ d < 128 /\ rd_ok4 A (baddr A b d) then bop_do A i r (A.R r) (rd4 A (baddr A b d)) f
        else NONE
    | OpD f b d r =>
        if dbase b /\ scratch r /\ d < 128 /\ rd_ok4 A (baddr A b d) /\ wr_ok4 A (baddr A b d) then
          opd_do A i (baddr A b d) (rd4 A (baddr A b d)) (A.R r) f
        else NONE
    | LdX r d =>
        if scratch r /\ d < 128 /\ rd_ok4 A (xaddr A d) then SOME (put A r (rd4 A (xaddr A d)) with E := next A i) else NONE
    | StX d r =>
        if scratch r /\ d < 128 /\ wr_ok4 A (xaddr A d) then SOME (wr4 A (xaddr A d) (A.R r) with E := next A i) else NONE
    | LdXB r d =>
        if scratch r /\ d < 128 /\ A.RD (xaddr A d) then SOME (put A r (w2w (A.M (xaddr A d))) with E := next A i) else NONE
    | StXB d r =>
        if scratch r /\ d < 128 /\ A.WR (xaddr A d) then SOME (wr1 A (xaddr A d) (w2w (A.R r)) with E := next A i) else NONE
    | LdT r d =>
        if scratch r /\ rd_ok4 A (taddr A d) then SOME (put A r (rd4 A (taddr A d)) with E := next A i) else NONE
    | Push r =>
        if r <> ESP /\ wr_ok4 A (A.R ESP - 4w) then
          SOME (put (wr4 A (A.R ESP - 4w) (A.R r)) ESP (A.R ESP - 4w) with E := next A i)
        else NONE
    | Pop r =>
        if r <> ESP /\ rd_ok4 A (A.R ESP) then SOME (put (put A ESP (A.R ESP + 4w)) r (rd4 A (A.R ESP)) with E := next A i)
        else NONE
    | Call k =>
        if wr_ok4 A (A.R ESP - 4w) then
          SOME (put (wr4 A (A.R ESP - 4w) (next A i)) ESP (A.R ESP - 4w) with E := next A i + k)
        else NONE
    | CallR r =>
        if scratch r /\ wr_ok4 A (A.R ESP - 4w) then
          SOME (put (wr4 A (A.R ESP - 4w) (next A i)) ESP (A.R ESP - 4w) with E := A.R r)
        else NONE
    | Jmp k => SOME (A with E := next A i + k)
    | Jcc c k => if cnd_ok c A.F then SOME (A with E := if cnd_val c A.F then next A i + k else next A i) else NONE
    | JmpR r => if scratch r then SOME (A with E := A.R r) else NONE
    | Ret => if rd_ok4 A (A.R ESP) then SOME (put A ESP (A.R ESP + 4w) with E := rd4 A (A.R ESP)) else NONE
    | DivM j =>
        if j < 32 /\ A.B j <> 0w /\ (w2n (A.R EDX) * 4294967296 + w2n (A.R EAX)) DIV w2n (A.B j) < 4294967296 then
          SOME (A with <| R := (EDX =+ n2w ((w2n (A.R EDX) * 4294967296 + w2n (A.R EAX)) MOD w2n (A.B j)))
                                 ((EAX =+ n2w ((w2n (A.R EDX) * 4294967296 + w2n (A.R EAX)) DIV w2n (A.B j))) A.R) ;
                          F := erased A.F ; E := next A i |>)
        else NONE
    | SpOp f w =>
        if f = BAdd \/ f = BSub then
          SOME (A with <| R := (ESP =+ THE (bop_res f A.F (A.R ESP) w)) A.R ; F := bop_flags f A.F (A.R ESP) w ;
                          E := next A i |>)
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
  !i. LENGTH (enc i) =
      case i of OpI _ _ _ => 6 | MovI _ _ => 5 | TestI _ _ => 6 | OpR _ _ _ => 2 | MovR _ _ => 2 | Je _ => 2
              | LdD _ b _ => if b = ESP then 4 else 3 | StD b _ _ => if b = ESP then 4 else 3
              | OpS _ _ b _ => if b = ESP then 4 else 3 | OpD _ b _ _ => if b = ESP then 4 else 3
              | LdX _ _ => 4 | StX _ _ => 4 | LdXB _ _ => 5 | StXB _ _ => 4 | LdT _ _ => 7 | Push _ => 1 | Pop _ => 1
              | Call _ => 5 | CallR _ => 2 | Jmp _ => 5 | Jcc _ _ => 6 | JmpR _ => 2 | Ret => 1 | SpOp _ _ => 6 | _ => 3
Proof
  Cases >> rw [enc_def, imm_bytes_def, dsp_def]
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
