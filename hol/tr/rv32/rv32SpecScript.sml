(* Backend RV32, NTL to 32-bit RISC-V (docs/design/translator-rv32.md): RV32IM as the RISC-V unprivileged specification (version
   20191213, chapters 2 and 7) gives it, for the instructions the backend emits and nothing else.

   This is the short readable statement the backend's proofs are about. HOL's L3 RISC-V model is the machine every backend's theorem
   is against; rv32L3Script.sml proves that this file and L3, in its 32-bit mode, agree on every instruction here.

   One state is the hart's user-visible state: 31 registers of 32 bits (x0 reads as 0 and ignores writes), the pc, and byte memory over
   the 32-bit address space. Every instruction is 4 bytes. A control transfer to an address that is not a multiple of 4 and a load or
   store that is not naturally aligned give NONE: the specification lets an execution environment trap on them, and the backend emits
   neither, so nothing is claimed about them. *)
Theory rv32Spec
Ancestors
  words integer_word
Libs
  wordsLib

Datatype:
  rv32 = <| x : word5 -> word32 ; pc : word32 ; mem : word32 -> word8 |>
End

(* ---- Instructions ---- *)

(* OP: the register-register instructions of RV32I and of M. DIVS is the specification's DIV, whose name HOL keeps for division. *)
Datatype:
  rop = ADD | SUB | SLL | SLT | SLTU | XOR | SRL | SRA | OR | AND
      | MUL | MULH | MULHSU | MULHU | DIVS | DIVU | REM | REMU
End

(* OP-IMM, less the shifts. *)
Datatype:
  iop = ADDI | SLTI | SLTIU | XORI | ORI | ANDI
End

Datatype:
  shop = SLLI | SRLI | SRAI
End

Datatype:
  bop = BEQ | BNE | BLT | BGE | BLTU | BGEU
End

Datatype:
  lop = LB | LH | LW | LBU | LHU
End

Datatype:
  sop = SB | SH | SW
End

(* Fields as the encoding holds them: a branch's word12 is offset[12:1], a jal's word20 is offset[20:1], an upper immediate is
   imm[31:12]. *)
Datatype:
  ins = Op rop word5 word5 word5            (* rd, rs1, rs2 *)
      | OpImm iop word5 word5 word12        (* rd, rs1, imm *)
      | Shift shop word5 word5 word5        (* rd, rs1, shamt *)
      | Lui word5 word20
      | Auipc word5 word20
      | Jal word5 word20
      | Jalr word5 word5 word12             (* rd, rs1, imm *)
      | Branch bop word5 word5 word12       (* rs1, rs2, offset[12:1] *)
      | Load lop word5 word5 word12         (* rd, rs1, imm *)
      | Store sop word5 word5 word12        (* rs1 (base), rs2 (data), imm *)
End

(* ---- Encoding (chapter 2.2 and 2.3, and the tables of chapter 24) ---- *)

Definition f3_def:
  f3 (v : word3) : word32 = w2w v << 12
End

Definition rd_f_def:
  rd_f (r : word5) : word32 = w2w r << 7
End

Definition rs1_f_def:
  rs1_f (r : word5) : word32 = w2w r << 15
End

Definition rs2_f_def:
  rs2_f (r : word5) : word32 = w2w r << 20
End

(* funct7 and funct3 of each OP instruction. *)
Definition rop_code_def:
  rop_code ADD = (0w : word7, 0w : word3) /\ rop_code SUB = (0x20w, 0w) /\ rop_code SLL = (0w, 1w) /\
  rop_code SLT = (0w, 2w) /\ rop_code SLTU = (0w, 3w) /\ rop_code XOR = (0w, 4w) /\ rop_code SRL = (0w, 5w) /\
  rop_code SRA = (0x20w, 5w) /\ rop_code OR = (0w, 6w) /\ rop_code AND = (0w, 7w) /\
  rop_code MUL = (1w, 0w) /\ rop_code MULH = (1w, 1w) /\ rop_code MULHSU = (1w, 2w) /\ rop_code MULHU = (1w, 3w) /\
  rop_code DIVS = (1w, 4w) /\ rop_code DIVU = (1w, 5w) /\ rop_code REM = (1w, 6w) /\ rop_code REMU = (1w, 7w)
End

Definition iop_f3_def:
  iop_f3 ADDI = 0w : word3 /\ iop_f3 SLTI = 2w /\ iop_f3 SLTIU = 3w /\ iop_f3 XORI = 4w /\ iop_f3 ORI = 6w /\ iop_f3 ANDI = 7w
End

(* imm[11:5] and funct3 of each shift by an immediate. *)
Definition shop_code_def:
  shop_code SLLI = (0w : word7, 1w : word3) /\ shop_code SRLI = (0w, 5w) /\ shop_code SRAI = (0x20w, 5w)
End

Definition bop_f3_def:
  bop_f3 BEQ = 0w : word3 /\ bop_f3 BNE = 1w /\ bop_f3 BLT = 4w /\ bop_f3 BGE = 5w /\ bop_f3 BLTU = 6w /\ bop_f3 BGEU = 7w
End

Definition lop_f3_def:
  lop_f3 LB = 0w : word3 /\ lop_f3 LH = 1w /\ lop_f3 LW = 2w /\ lop_f3 LBU = 4w /\ lop_f3 LHU = 5w
End

Definition sop_f3_def:
  sop_f3 SB = 0w : word3 /\ sop_f3 SH = 1w /\ sop_f3 SW = 2w
End

Definition rv32_enc_def:
  rv32_enc (Op f rd rs1 rs2) =
    (w2w (FST (rop_code f)) << 25 || rs2_f rs2 || rs1_f rs1 || f3 (SND (rop_code f)) || rd_f rd || 0b0110011w) /\
  rv32_enc (OpImm f rd rs1 imm) = (w2w imm << 20 || rs1_f rs1 || f3 (iop_f3 f) || rd_f rd || 0b0010011w) /\
  rv32_enc (Shift f rd rs1 sh) =
    (w2w (FST (shop_code f)) << 25 || rs2_f sh || rs1_f rs1 || f3 (SND (shop_code f)) || rd_f rd || 0b0010011w) /\
  rv32_enc (Lui rd imm) = (w2w imm << 12 || rd_f rd || 0b0110111w) /\
  rv32_enc (Auipc rd imm) = (w2w imm << 12 || rd_f rd || 0b0010111w) /\
  (* J-type: imm[20|10:1|11|19:12]; the field is offset[20:1], so offset bit k is field bit k - 1. *)
  rv32_enc (Jal rd off) =
    (w2w ((19 >< 19) off : word1) << 31 || w2w ((9 >< 0) off : word10) << 21 || w2w ((10 >< 10) off : word1) << 20 ||
     w2w ((18 >< 11) off : word8) << 12 || rd_f rd || 0b1101111w) /\
  rv32_enc (Jalr rd rs1 imm) = (w2w imm << 20 || rs1_f rs1 || f3 0w || rd_f rd || 0b1100111w) /\
  (* B-type: imm[12|10:5] rs2 rs1 funct3 imm[4:1|11]; the field is offset[12:1]. *)
  rv32_enc (Branch f rs1 rs2 off) =
    (w2w ((11 >< 11) off : word1) << 31 || w2w ((9 >< 4) off : word6) << 25 || rs2_f rs2 || rs1_f rs1 || f3 (bop_f3 f) ||
     w2w ((3 >< 0) off : word4) << 8 || w2w ((10 >< 10) off : word1) << 7 || 0b1100011w) /\
  rv32_enc (Load f rd rs1 imm) = (w2w imm << 20 || rs1_f rs1 || f3 (lop_f3 f) || rd_f rd || 0b0000011w) /\
  (* S-type: imm[11:5] rs2 rs1 funct3 imm[4:0]. *)
  rv32_enc (Store f rs1 rs2 imm) =
    (w2w ((11 >< 5) imm : word7) << 25 || rs2_f rs2 || rs1_f rs1 || f3 (sop_f3 f) || w2w ((4 >< 0) imm : word5) << 7 ||
     0b0100011w)
End

(* ---- Semantics (chapter 2.4 to 2.6, and chapter 7) ---- *)

Definition rx_def:
  rx (t : rv32) (r : word5) = if r = 0w then 0w else t.x r
End

(* Write rd, and go on to the next instruction. *)
Definition wx_def:
  wx (t : rv32) (r : word5) (v : word32) =
    t with <| x := (if r = 0w then t.x else (r =+ v) t.x) ; pc := t.pc + 4w |>
End

(* The shift amount of SLL, SRL and SRA is rs2[4:0]. *)
Definition shamt_def:
  shamt (b : word32) = w2n b MOD 32
End

Definition rop_eval_def:
  rop_eval ADD a b = a + b /\
  rop_eval SUB a b = a - b /\
  rop_eval SLL a b = a << shamt b /\
  rop_eval SLT a b = (if a < b then 1w else 0w) /\
  rop_eval SLTU a b = (if a <+ b then 1w else 0w) /\
  rop_eval XOR a b = a ?? b /\
  rop_eval SRL a b = a >>> shamt b /\
  rop_eval SRA a b = a >> shamt b /\
  rop_eval OR a b = a || b /\
  rop_eval AND a b = a && b /\
  (* MUL is the low 32 bits of the product; MULH, MULHSU and MULHU the high 32 of the 64-bit product, signed x signed, signed x
     unsigned and unsigned x unsigned. int's / rounds down, so it is the arithmetic shift. *)
  rop_eval MUL a b = a * b /\
  rop_eval MULH a b = i2w ((w2i a * w2i b) / 2 ** 32) /\
  rop_eval MULHSU a b = i2w ((w2i a * & (w2n b)) / 2 ** 32) /\
  rop_eval MULHU (a : word32) b = n2w ((w2n a * w2n b) DIV 2 ** 32) /\
  (* Division by zero gives all ones and the remainder the dividend; -2^31 / -1 gives -2^31, its remainder 0 (table 7.1). int's quot
     and rem round towards zero, and i2w takes 2^31 to -2^31. *)
  rop_eval DIVS a b = (if b = 0w then 0xFFFFFFFFw else i2w (w2i a quot w2i b)) /\
  rop_eval DIVU a b = (if b = 0w then 0xFFFFFFFFw else a // b) /\
  rop_eval REM a b = (if b = 0w then a else i2w (w2i a rem w2i b)) /\
  rop_eval REMU a b = (if b = 0w then a else word_mod a b)
End

Definition iop_eval_def:
  iop_eval ADDI a (imm : word12) = a + sw2sw imm /\
  iop_eval SLTI a imm = (if a < sw2sw imm then 1w else 0w) /\
  iop_eval SLTIU a imm = (if a <+ sw2sw imm then 1w else 0w) /\
  iop_eval XORI a imm = a ?? sw2sw imm /\
  iop_eval ORI a imm = a || sw2sw imm /\
  iop_eval ANDI a imm = a && sw2sw imm
End

Definition shop_eval_def:
  shop_eval SLLI (a : word32) (sh : word5) = a << w2n sh /\
  shop_eval SRLI a sh = a >>> w2n sh /\
  shop_eval SRAI a sh = a >> w2n sh
End

Definition bop_eval_def:
  bop_eval BEQ (a : word32) b = (a = b) /\
  bop_eval BNE a b = (a <> b) /\
  bop_eval BLT a b = (a < b) /\
  bop_eval BGE a b = (b <= a) /\
  bop_eval BLTU a b = (a <+ b) /\
  bop_eval BGEU a b = (b <=+ a)
End

(* Bytes and alignment of an access. *)
Definition lop_bytes_def:
  lop_bytes LB = 1n /\ lop_bytes LH = 2 /\ lop_bytes LW = 4 /\ lop_bytes LBU = 1 /\ lop_bytes LHU = 2
End

Definition sop_bytes_def:
  sop_bytes SB = 1n /\ sop_bytes SH = 2 /\ sop_bytes SW = 4
End

(* n bytes from a, little-endian. *)
Definition rd_mem_def:
  rd_mem (m : word32 -> word8) a 0 = (0w : word32) /\
  rd_mem m a (SUC n) = w2w (m a) || (rd_mem m (a + 1w) n << 8)
End

(* The low n bytes of v, from a, little-endian. *)
Definition wr_mem_def:
  wr_mem (m : word32 -> word8) a 0 (v : word32) = m /\
  wr_mem m a (SUC n) v = wr_mem ((a =+ w2w v) m) (a + 1w) n (v >>> 8)
End

Definition lop_ext_def:
  lop_ext LB (v : word32) = sw2sw (w2w v : word8) /\
  lop_ext LH v = sw2sw (w2w v : word16) /\
  lop_ext LW v = v /\
  lop_ext LBU v = w2w (w2w v : word8) /\
  lop_ext LHU v = w2w (w2w v : word16)
End

Definition naturally_aligned_def:
  naturally_aligned (a : word32) n <=> w2n a MOD n = 0
End

(* A taken transfer: NONE unless the target is a multiple of 4. *)
Definition jump_to_def:
  jump_to t (target : word32) = if (1 >< 0) target = (0w : word2) then SOME (t with pc := target) else NONE
End

Definition rv32_exec_def:
  rv32_exec (Op f rd rs1 rs2) t = SOME (wx t rd (rop_eval f (rx t rs1) (rx t rs2))) /\
  rv32_exec (OpImm f rd rs1 imm) t = SOME (wx t rd (iop_eval f (rx t rs1) imm)) /\
  rv32_exec (Shift f rd rs1 sh) t = SOME (wx t rd (shop_eval f (rx t rs1) sh)) /\
  rv32_exec (Lui rd imm) t = SOME (wx t rd (w2w imm << 12)) /\
  rv32_exec (Auipc rd imm) t = SOME (wx t rd (t.pc + (w2w imm << 12))) /\
  rv32_exec (Jal rd off) t =
    jump_to (t with x := (wx t rd (t.pc + 4w)).x) (t.pc + sw2sw ((w2w off : 21 word) << 1)) /\
  rv32_exec (Jalr rd rs1 imm) t =
    jump_to (t with x := (wx t rd (t.pc + 4w)).x) ((rx t rs1 + sw2sw imm) && ~1w) /\
  rv32_exec (Branch f rs1 rs2 off) t =
    (if bop_eval f (rx t rs1) (rx t rs2) then jump_to t (t.pc + sw2sw ((w2w off : 13 word) << 1)) else SOME (t with pc := t.pc + 4w)) /\
  rv32_exec (Load f rd rs1 imm) t =
    (let a = rx t rs1 + sw2sw imm in
     if naturally_aligned a (lop_bytes f) then SOME (wx t rd (lop_ext f (rd_mem t.mem a (lop_bytes f)))) else NONE) /\
  rv32_exec (Store f rs1 rs2 imm) t =
    (let a = rx t rs1 + sw2sw imm in
     if naturally_aligned a (sop_bytes f) then
       SOME (t with <| mem := wr_mem t.mem a (sop_bytes f) (rx t rs2) ; pc := t.pc + 4w |>)
     else NONE)
End

(* ---- Steps ---- *)

(* The four bytes at a, little-endian. *)
Definition word_at_def:
  word_at (m : word32 -> word8) a (w : word32) <=>
    m a = (7 >< 0) w /\ m (a + 1w) = (15 >< 8) w /\ m (a + 2w) = (23 >< 16) w /\ m (a + 3w) = (31 >< 24) w
End

(* One step: the instruction at the pc, run. The backend's code is a list of instructions it knows, so a step is stated for an
   instruction whose encoding is at the pc, and no decoder is needed. *)
Definition rv32_step_def:
  rv32_step t t' <=> ?i. word_at t.mem t.pc (rv32_enc i) /\ rv32_exec i t = SOME t'
End
