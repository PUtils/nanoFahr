(* The nanoFahr machine: its state, instructions, encoding and semantics, written for HOL4.

   This replaces theories/Machine.v and theories/Step.v, and means the same thing: the same instructions, the same .nfb encoding, the same
   traps in the same order. Registers and memory hold words and bytes; addresses, the pc and lengths are natural numbers, so nothing wraps
   by accident. Where this file and a document or VM disagree, the document or the VM is wrong. *)
Theory machine
Ancestors
  words integer_word list rich_list
Libs
  wordsLib intLib

(* ---- State ---- *)

Datatype: trap = BadPc | Illegal | MemFault | DivZero | BadCap | IoTooLarge | HostFault
End

Datatype: status = Running | Halted word64 | Trapped trap | OutOfFuel
End

(* Everything a running program cannot change. Code is not addressable and the capability table is not part of the state, so no
   instruction can reach either. *)
Datatype: prog =
  <| code_byte : num -> word8 ;
     code_len : num ;          (* in instructions; each is 8 bytes *)
     mem_size : num ;          (* in bytes *)
     granted : num -> bool ;
     io_cap : num ;            (* the most bytes hostio copies either way *)
     modules : word64 |>       (* the optional modules this program may use, one bit each: 1 f64, 2 q64, 4 v128 *)
End

(* vregs i j is byte j of vector register i, for i and j below 16, little-endian like memory. Only the v128 module reads or
   writes them. *)
Datatype: state =
  <| regs : num -> word64 ;
     vregs : num -> num -> word8 ;
     mem : num -> word8 ;
     pc : num ;
     fuel : num ;
     stat : status |>
End

(* ---- Instructions ---- *)

Datatype: alu = Add | Sub | Mul | And | Or | Xor | Shl | Shr | Ltu | Eq | Slt | Sra | Mulhu | Cadd | Csub | Cmul
End

Datatype: ext = Sext8 | Sext16 | Sext32 | Zext32
End

Datatype: width = W8 | W16 | W32 | W64
End

Datatype: fbin = FAdd | FSub | FMul | FDiv
End

Datatype: fcmp = FLt | FLe | FEq
End

Datatype: fun1 = FSqrt | IToF | FToI | FToS | SToF
End

(* The v128 module. A lane type names how a 16-byte vector divides into lanes; a lane is read zero-extended into a word. *)
Datatype: lane = L8 | L16 | L32 | L64
End

Datatype: viop = VAdd | VSub | VMul | VShl | VShr | VSra | VEq | VLts | VLtu
End

Datatype: flane = F32 | F64
End

Datatype: vfop = VFAdd | VFSub | VFMul | VFDiv | VFSqrt | VFLt | VFLe | VFEq
End

Datatype: vbop = VAnd | VOr | VXor | VAndn | VSel
End

Datatype: vmop = VCopy | VSplat | VExtract | VInsert | VShuf | VSwz
End

Datatype:
  instr = Halt num
        | Li num word32
        | Mov num num
        | Ext ext num num
        | Alu alu num num num
        | Sel num num num num                 (* dest, condition, then-value, else-value: dest := if cond <> 0 then then else else *)
        | Divu num num num
        | Remu num num num
        | Divs num num num
        | Rems num num num
        | FBin fbin num num num
        | FCmp fcmp num num num
        | FUn fun1 num num
        | Load width num num word32
        | Store width num num word32
        | Jmp num
        | Bnz num num
        | Jal num num
        | Jr num
        | Host num
        | HostIo num
        | VInt viop lane num num num num    (* operation, lanes, a, b, c, and a shift count *)
        | VFlt vfop flane num num num
        | VBit vbop num num num
        | VMov vmop lane num num num num    (* operation, lanes, a, b, c, and a lane or shuffle selector *)
        | VLoad num num word32
        | VStore num num word32
End

Definition is_reg_def:
  is_reg (r:num) <=> r < 16
End

(* The codes the v128 module's imm holds: the operation in byte 0, the lane type in byte 1, a count, lane or selector in byte 2. *)
Definition lane_of_def:
  lane_of (n:num) = if n = 0 then SOME L8 else if n = 1 then SOME L16 else if n = 2 then SOME L32 else if n = 3 then SOME L64
                    else NONE
End

Definition lane_code_def:
  lane_code L8 = 0n /\ lane_code L16 = 1 /\ lane_code L32 = 2 /\ lane_code L64 = 3
End

Definition lane_bytes_def:
  lane_bytes L8 = 1n /\ lane_bytes L16 = 2 /\ lane_bytes L32 = 4 /\ lane_bytes L64 = 8
End

Definition lanes_def:
  lanes ln = 16 DIV lane_bytes ln
End

Definition viop_of_def:
  viop_of (n:num) =
    if n = 0 then SOME VAdd else if n = 1 then SOME VSub else if n = 2 then SOME VMul else if n = 3 then SOME VShl
    else if n = 4 then SOME VShr else if n = 5 then SOME VSra else if n = 6 then SOME VEq else if n = 7 then SOME VLts
    else if n = 8 then SOME VLtu else NONE
End

Definition viop_code_def:
  viop_code VAdd = 0n /\ viop_code VSub = 1 /\ viop_code VMul = 2 /\ viop_code VShl = 3 /\ viop_code VShr = 4 /\
  viop_code VSra = 5 /\ viop_code VEq = 6 /\ viop_code VLts = 7 /\ viop_code VLtu = 8
End

Definition flane_of_def:
  flane_of (n:num) = if n = 0 then SOME F32 else if n = 1 then SOME F64 else NONE
End

Definition flane_code_def:
  flane_code F32 = 0n /\ flane_code F64 = 1
End

Definition vfop_of_def:
  vfop_of (n:num) =
    if n = 0 then SOME VFAdd else if n = 1 then SOME VFSub else if n = 2 then SOME VFMul else if n = 3 then SOME VFDiv
    else if n = 4 then SOME VFSqrt else if n = 5 then SOME VFLt else if n = 6 then SOME VFLe else if n = 7 then SOME VFEq
    else NONE
End

Definition vfop_code_def:
  vfop_code VFAdd = 0n /\ vfop_code VFSub = 1 /\ vfop_code VFMul = 2 /\ vfop_code VFDiv = 3 /\ vfop_code VFSqrt = 4 /\
  vfop_code VFLt = 5 /\ vfop_code VFLe = 6 /\ vfop_code VFEq = 7
End

Definition vbop_of_def:
  vbop_of (n:num) =
    if n = 0 then SOME VAnd else if n = 1 then SOME VOr else if n = 2 then SOME VXor else if n = 3 then SOME VAndn
    else if n = 4 then SOME VSel else NONE
End

Definition vbop_code_def:
  vbop_code VAnd = 0n /\ vbop_code VOr = 1 /\ vbop_code VXor = 2 /\ vbop_code VAndn = 3 /\ vbop_code VSel = 4
End

Definition vmop_of_def:
  vmop_of (n:num) =
    if n = 0 then SOME VCopy else if n = 1 then SOME VSplat else if n = 2 then SOME VExtract else if n = 3 then SOME VInsert
    else if n = 4 then SOME VShuf else if n = 5 then SOME VSwz else NONE
End

Definition vmop_code_def:
  vmop_code VCopy = 0n /\ vmop_code VSplat = 1 /\ vmop_code VExtract = 2 /\ vmop_code VInsert = 3 /\ vmop_code VShuf = 4 /\
  vmop_code VSwz = 5
End

(* Which operands each operation uses. Every field an operation does not use must be zero, so each instruction has one encoding. *)
Definition vint_ok_def:
  vint_ok f ln a b c n <=>
    if f = VShl \/ f = VShr \/ f = VSra then is_reg a /\ is_reg b /\ c = 0 /\ n < 8 * lane_bytes ln
    else is_reg a /\ is_reg b /\ is_reg c /\ n = 0 /\ (f = VMul ==> ln = L16 \/ ln = L32)
End

Definition vflt_ok_def:
  vflt_ok f a b c <=> is_reg a /\ is_reg b /\ (if f = VFSqrt then c = 0 else is_reg c)
End

Definition vmov_ok_def:
  vmov_ok f ln a b c n <=>
    is_reg a /\ is_reg b /\
    case f of
    | VCopy => c = 0 /\ ln = L8 /\ n = 0
    | VSplat => c = 0 /\ n = 0
    | VExtract => c = 0 /\ n < lanes ln
    | VInsert => c = 0 /\ n < lanes ln
    | VShuf => c = 0 /\ ln = L8 /\ n < 256
    | VSwz => is_reg c /\ ln = L8 /\ n = 0
End

(* Byte k of imm, for k from 0. *)
Definition imm_byte_def:
  imm_byte (imm:word32) (k:num) = (w2n imm DIV 256 ** k) MOD 256
End

Definition vdecode_def:
  vdecode (op:num) (a:num) (b:num) (c:num) (imm:word32) =
    let f0 = imm_byte imm 0 ; f1 = imm_byte imm 1 ; f2 = imm_byte imm 2 in
    if imm_byte imm 3 <> 0 then NONE
    else if op = 128 then
      (case (viop_of f0, lane_of f1) of
       | (SOME f, SOME ln) => if vint_ok f ln a b c f2 then SOME (VInt f ln a b c f2) else NONE
       | _ => NONE)
    else if op = 129 then
      (case (vfop_of f0, flane_of f1) of
       | (SOME f, SOME fl) => if f2 = 0 /\ vflt_ok f a b c then SOME (VFlt f fl a b c) else NONE
       | _ => NONE)
    else if op = 130 then
      (case vbop_of f0 of
       | SOME f => if f1 = 0 /\ f2 = 0 /\ is_reg a /\ is_reg b /\ is_reg c then SOME (VBit f a b c) else NONE
       | NONE => NONE)
    else if op = 131 then
      (case (vmop_of f0, lane_of f1) of
       | (SOME f, SOME ln) => if vmov_ok f ln a b c f2 then SOME (VMov f ln a b c f2) else NONE
       | _ => NONE)
    else NONE
End

Definition alu_opcode_def:
  alu_opcode Add = 16n /\ alu_opcode Sub = 17 /\ alu_opcode Mul = 18 /\ alu_opcode And = 19 /\ alu_opcode Or = 20 /\
  alu_opcode Xor = 21 /\ alu_opcode Shl = 22 /\ alu_opcode Shr = 23 /\ alu_opcode Ltu = 24 /\ alu_opcode Eq = 25 /\
  alu_opcode Slt = 28 /\ alu_opcode Sra = 29 /\ alu_opcode Mulhu = 80 /\ alu_opcode Cadd = 81 /\ alu_opcode Csub = 82 /\
  alu_opcode Cmul = 83
End

Definition alu_of_opcode_def:
  alu_of_opcode (n:num) =
    if n = 16 then SOME Add else if n = 17 then SOME Sub else if n = 18 then SOME Mul else if n = 19 then SOME And
    else if n = 20 then SOME Or else if n = 21 then SOME Xor else if n = 22 then SOME Shl else if n = 23 then SOME Shr
    else if n = 24 then SOME Ltu else if n = 25 then SOME Eq else if n = 28 then SOME Slt else if n = 29 then SOME Sra
    else if n = 80 then SOME Mulhu else if n = 81 then SOME Cadd else if n = 82 then SOME Csub else if n = 83 then SOME Cmul
    else NONE
End

(* Every instruction has exactly one encoding: fields an instruction does not use must be zero, and opcode 0 is illegal, so zeroed code
   traps. a, b and c are bytes; imm is the 32-bit immediate. *)
Definition decode_def:
  decode (op:num) (a:num) (b:num) (c:num) (imm:word32) =
    let r3 = (is_reg a /\ is_reg b /\ is_reg c) ; r2 = (is_reg a /\ is_reg b /\ c = 0) ;
        r2z = (r2 /\ imm = 0w) ; r3z = (r3 /\ imm = 0w) in
    if op = 1 then (if is_reg a /\ b = 0 /\ c = 0 /\ imm = 0w then SOME (Halt a) else NONE)
    else if op = 2 then (if is_reg a /\ b = 0 /\ c = 0 then SOME (Li a imm) else NONE)
    else if op = 3 then (if r2z then SOME (Mov a b) else NONE)
    else if op = 4 then (if r2z then SOME (Ext Sext8 a b) else NONE)
    else if op = 5 then (if r2z then SOME (Ext Sext16 a b) else NONE)
    else if op = 6 then (if r2z then SOME (Ext Sext32 a b) else NONE)
    else if op = 7 then (if r2z then SOME (Ext Zext32 a b) else NONE)
    else if op = 26 then (if r3z then SOME (Divu a b c) else NONE)
    else if op = 27 then (if r3z then SOME (Remu a b c) else NONE)
    else if op = 30 then (if r3z then SOME (Divs a b c) else NONE)
    else if op = 31 then (if r3z then SOME (Rems a b c) else NONE)
    (* sel: three register bytes a, b, c hold dest, condition, then; the else register rides in the immediate. *)
    else if op = 40 then (if is_reg a /\ is_reg b /\ is_reg c /\ w2n imm < 16 then SOME (Sel a b c (w2n imm)) else NONE)
    else if op = 96 then (if r3z then SOME (FBin FAdd a b c) else NONE)
    else if op = 97 then (if r3z then SOME (FBin FSub a b c) else NONE)
    else if op = 98 then (if r3z then SOME (FBin FMul a b c) else NONE)
    else if op = 99 then (if r3z then SOME (FBin FDiv a b c) else NONE)
    else if op = 100 then (if r3z then SOME (FCmp FLt a b c) else NONE)
    else if op = 101 then (if r3z then SOME (FCmp FLe a b c) else NONE)
    else if op = 102 then (if r3z then SOME (FCmp FEq a b c) else NONE)
    else if op = 104 then (if r2z then SOME (FUn FSqrt a b) else NONE)
    else if op = 105 then (if r2z then SOME (FUn IToF a b) else NONE)
    else if op = 106 then (if r2z then SOME (FUn FToI a b) else NONE)
    else if op = 107 then (if r2z then SOME (FUn FToS a b) else NONE)
    else if op = 108 then (if r2z then SOME (FUn SToF a b) else NONE)
    else if op = 32 then (if r2 then SOME (Load W8 a b imm) else NONE)
    else if op = 33 then (if r2 then SOME (Load W64 a b imm) else NONE)
    else if op = 34 then (if r2 then SOME (Store W8 a b imm) else NONE)
    else if op = 35 then (if r2 then SOME (Store W64 a b imm) else NONE)
    else if op = 36 then (if r2 then SOME (Load W16 a b imm) else NONE)
    else if op = 37 then (if r2 then SOME (Load W32 a b imm) else NONE)
    else if op = 38 then (if r2 then SOME (Store W16 a b imm) else NONE)
    else if op = 39 then (if r2 then SOME (Store W32 a b imm) else NONE)
    else if op = 48 then (if a = 0 /\ b = 0 /\ c = 0 then SOME (Jmp (w2n imm)) else NONE)
    else if op = 49 then (if is_reg a /\ b = 0 /\ c = 0 then SOME (Bnz a (w2n imm)) else NONE)
    else if op = 50 then (if is_reg a /\ b = 0 /\ c = 0 then SOME (Jal a (w2n imm)) else NONE)
    else if op = 51 then (if is_reg a /\ b = 0 /\ c = 0 /\ imm = 0w then SOME (Jr a) else NONE)
    else if op = 64 then (if a = 0 /\ b = 0 /\ c = 0 then SOME (Host (w2n imm)) else NONE)
    else if op = 65 then (if a = 0 /\ b = 0 /\ c = 0 then SOME (HostIo (w2n imm)) else NONE)
    else if op = 132 then (if r2 then SOME (VLoad a b imm) else NONE)
    else if op = 133 then (if r2 then SOME (VStore a b imm) else NONE)
    else if 128 <= op then vdecode op a b c imm
    else case alu_of_opcode op of
         | SOME f => if r3z then SOME (Alu f a b c) else NONE
         | NONE => NONE
End

(* Opcodes 96 to 127 belong to the f64 module, bit 0, and 128 and up to the v128 module, bit 2. Vector floats, opcode 129, need
   both, so float code is reachable only with f64. A program without a module has none of its instructions at all: those bytes
   decode to nothing, so they trap Illegal like any other unknown opcode. *)
Definition module_on_def:
  module_on (ms:word64) (op:num) <=>
    op < 96 \/ (op < 128 /\ word_bit 0 ms) \/ (128 <= op /\ word_bit 2 ms /\ (op = 129 ==> word_bit 0 ms))
End

(* Little-endian: b4 is the low byte. *)
Definition imm_of_bytes_def:
  imm_of_bytes (b4:word8) (b5:word8) (b6:word8) (b7:word8) : word32 =
    n2w (w2n b4 + 256 * w2n b5 + 65536 * w2n b6 + 16777216 * w2n b7)
End

Definition fetch_def:
  fetch p (i:num) =
    let b k = p.code_byte (i * 8 + k) in
    if module_on p.modules (w2n (b 0))
    then decode (w2n (b 0)) (w2n (b 1)) (w2n (b 2)) (w2n (b 3)) (imm_of_bytes (b 4) (b 5) (b 6) (b 7))
    else NONE
End

(* What an instruction costs in fuel: abstract units, not time on any CPU, so a program stops at the same instruction on every
   platform. Every instruction costs 1 until the cost table arrives. *)
Definition opcode_cost_def:
  opcode_cost (op:num) = 1n
End

Definition encode_op_def:
  encode_op (Halt _) = 1n /\ encode_op (Li _ _) = 2 /\ encode_op (Mov _ _) = 3 /\
  encode_op (Ext Sext8 _ _) = 4 /\ encode_op (Ext Sext16 _ _) = 5 /\ encode_op (Ext Sext32 _ _) = 6 /\
  encode_op (Ext Zext32 _ _) = 7 /\ encode_op (Alu f _ _ _) = alu_opcode f /\ encode_op (Sel _ _ _ _) = 40 /\
  encode_op (Divu _ _ _) = 26 /\
  encode_op (Remu _ _ _) = 27 /\ encode_op (Divs _ _ _) = 30 /\ encode_op (Rems _ _ _) = 31 /\
  encode_op (FBin FAdd _ _ _) = 96 /\ encode_op (FBin FSub _ _ _) = 97 /\ encode_op (FBin FMul _ _ _) = 98 /\
  encode_op (FBin FDiv _ _ _) = 99 /\ encode_op (FCmp FLt _ _ _) = 100 /\ encode_op (FCmp FLe _ _ _) = 101 /\
  encode_op (FCmp FEq _ _ _) = 102 /\ encode_op (FUn FSqrt _ _) = 104 /\ encode_op (FUn IToF _ _) = 105 /\
  encode_op (FUn FToI _ _) = 106 /\ encode_op (FUn FToS _ _) = 107 /\ encode_op (FUn SToF _ _) = 108 /\
  encode_op (Load W8 _ _ _) = 32 /\ encode_op (Load W64 _ _ _) = 33 /\ encode_op (Store W8 _ _ _) = 34 /\
  encode_op (Store W64 _ _ _) = 35 /\ encode_op (Load W16 _ _ _) = 36 /\ encode_op (Load W32 _ _ _) = 37 /\
  encode_op (Store W16 _ _ _) = 38 /\ encode_op (Store W32 _ _ _) = 39 /\ encode_op (Jmp _) = 48 /\
  encode_op (Bnz _ _) = 49 /\ encode_op (Jal _ _) = 50 /\ encode_op (Jr _) = 51 /\ encode_op (Host _) = 64 /\
  encode_op (HostIo _) = 65 /\ encode_op (VInt _ _ _ _ _ _) = 128 /\ encode_op (VFlt _ _ _ _ _) = 129 /\
  encode_op (VBit _ _ _ _) = 130 /\ encode_op (VMov _ _ _ _ _ _) = 131 /\ encode_op (VLoad _ _ _) = 132 /\
  encode_op (VStore _ _ _) = 133
End

Definition cost_def:
  cost i = opcode_cost (encode_op i)
End

(* ---- Semantics ---- *)

Definition width_bytes_def:
  width_bytes W8 = 1n /\ width_bytes W16 = 2 /\ width_bytes W32 = 4 /\ width_bytes W64 = 8
End

(* Little-endian: the byte at a is the lowest. *)
Definition load_le_def:
  load_le (m:num -> word8) (a:num) 0 = (0w:word64) /\
  load_le m a (SUC n) = w2w (m a) + 256w * load_le m (a + 1) n
End

(* Byte k of v, for k from 0. *)
Definition byte_of_def:
  byte_of (v:word64) (k:num) : word8 = w2w (v >>> (8 * k))
End

Definition mem_write_def:
  mem_write (m:num -> word8) (a:num) (n:num) (v:word64) = \x. if a <= x /\ x < a + n then byte_of v (x - a) else m x
End

(* The bytes of a range, in order. This is all a host ever sees of an instance. *)
Definition read_bytes_def:
  read_bytes (m:num -> word8) (a:num) 0 = [] /\
  read_bytes m a (SUC n) = m a :: read_bytes m (a + 1) n
End

Definition write_bytes_def:
  write_bytes (m:num -> word8) (a:num) (bs:word8 list) = \x. if a <= x /\ x < a + LENGTH bs then EL (x - a) bs else m x
End

Definition in_bounds_def:
  in_bounds p (a:num) (n:num) <=> a + n <= p.mem_size
End

Definition set_reg_def:
  set_reg (r:num -> word64) (n:num) (v:word64) = (n =+ v) r
End

(* Control transfers are checked here, so a Running state always has a valid pc. A transfer to outside the code traps with the pc
   unchanged, but keeps the registers and memory it was given. *)
Definition goto_def:
  goto p r m s (t:num) =
    if t < p.code_len then s with <| regs := r ; mem := m ; pc := t ; stat := Running |>
    else s with <| regs := r ; mem := m ; stat := Trapped BadPc |>
End

(* The word Fahr reserves as Undefined: -2^63, so the range is symmetric. A checked operation gives it when either input already is it,
   or when the answer falls outside the symmetric range, -2^63 itself included. *)
Definition undefined_word_def:
  undefined_word : word64 = INT_MINw
End

Definition checked_def:
  checked (x:word64) (y:word64) (s:int) =
    if x = undefined_word \/ y = undefined_word \/ s <= - (2 ** 63) \/ 2 ** 63 <= s then undefined_word else i2w s
End

Definition alu_eval_def:
  alu_eval Add x y = x + y /\
  alu_eval Sub x y = x - y /\
  alu_eval Mul x y = x * y /\
  alu_eval And x y = x && y /\
  alu_eval Or x y = x || y /\
  alu_eval Xor x y = x ?? y /\
  alu_eval Shl x y = x << (w2n y MOD 64) /\
  alu_eval Shr x y = x >>> (w2n y MOD 64) /\
  alu_eval Ltu x y = (if x <+ y then 1w else 0w) /\
  alu_eval Eq x y = (if x = y then 1w else 0w) /\
  alu_eval Slt x y = (if x < y then 1w else 0w) /\
  alu_eval Sra x y = x >> (w2n y MOD 64) /\
  alu_eval Mulhu x y = n2w ((w2n x * w2n y) DIV 2 ** 64) /\
  alu_eval Cadd x y = checked x y (w2i x + w2i y) /\
  alu_eval Csub x y = checked x y (w2i x - w2i y) /\
  alu_eval Cmul (x:word64) y = checked x y (w2i x * w2i y)
End

(* The low n bits, read as two's complement. *)
Definition ext_eval_def:
  ext_eval Sext8 (x:word64) = (sw2sw (w2w x : word8) : word64) /\
  ext_eval Sext16 x = sw2sw (w2w x : word16) /\
  ext_eval Sext32 x = sw2sw (w2w x : word32) /\
  ext_eval Zext32 x = w2w (w2w x : word32)
End

(* The float functions the machine is built on. Everything proved of the machine holds for any choice of them. *)
Datatype: floatops =
  <| f_add : word64 -> word64 -> word64 ;
     f_sub : word64 -> word64 -> word64 ;
     f_mul : word64 -> word64 -> word64 ;
     f_div : word64 -> word64 -> word64 ;
     f_sqrt : word64 -> word64 ;
     f_of_long : word64 -> word64 ;
     f_to_single : word64 -> word64 ;
     f_of_single : word64 -> word64 |>
End

Definition fbin_eval_def:
  fbin_eval fo FAdd x y = fo.f_add x y /\ fbin_eval fo FSub x y = fo.f_sub x y /\
  fbin_eval fo FMul x y = fo.f_mul x y /\ fbin_eval fo FDiv x y = fo.f_div x y
End

(* Comparison and ftoi are integer operations on the bits, so they need no float functions and answer alike on every target. *)
Definition f_low63_def:
  f_low63 (x:word64) = w2n x MOD 2 ** 63
End

Definition f_is_nan_def:
  f_is_nan x <=> 9218868437227405312 < f_low63 x
End

(* Orders finite floats and infinities as numbers, with both zeros at 0. *)
Definition f_key_def:
  f_key (x:word64) : int = if w2n x < 2 ** 63 then &(f_low63 x) else - &(f_low63 x)
End

Definition fcmp_eval_def:
  fcmp_eval f x y : word64 =
    if f_is_nan x \/ f_is_nan y then 0w
    else case f of
         | FLt => (if f_key x < f_key y then 1w else 0w)
         | FLe => (if f_key x <= f_key y then 1w else 0w)
         | FEq => (if f_key x = f_key y then 1w else 0w)
End

(* Truncates. A NaN gives 0, and anything out of range the nearest representable value. *)
Definition f_to_long_def:
  f_to_long (x:word64) : word64 =
    let e = (w2n x DIV 2 ** 52) MOD 2 ** 11 ; m = w2n x MOD 2 ** 52 + 2 ** 52 ; pos = (w2n x < 2 ** 63) in
    let signed_as (v:num) = (if pos then i2w (&v) else i2w (- &v)) : word64 in
    if f_is_nan x then 0w
    else if e < 1023 then 0w
    else if 1086 <= e then (if pos then INT_MAXw else INT_MINw)
    else if e < 1075 then signed_as (m DIV 2 ** (1075 - e))
    else signed_as (m * 2 ** (e - 1075))
End

Definition fun1_eval_def:
  fun1_eval fo FSqrt x = fo.f_sqrt x /\ fun1_eval fo IToF x = fo.f_of_long x /\ fun1_eval fo FToI x = f_to_long x /\
  fun1_eval fo FToS x = fo.f_to_single x /\ fun1_eval fo SToF x = fo.f_of_single x
End

(* ---- The v128 module ---- *)

(* Lane k of a vector, zero-extended, and the vector with lane k replaced by the low bytes of x. *)
Definition vget_def:
  vget ln (v:num -> word8) (k:num) = load_le v (lane_bytes ln * k) (lane_bytes ln)
End

Definition vset_def:
  vset ln (v:num -> word8) (k:num) (x:word64) = mem_write v (lane_bytes ln * k) (lane_bytes ln) x
End

(* v with each lane k replaced by f k, lane 0 first. *)
Definition vlanes_def:
  vlanes ln (f:num -> word64) (v:num -> word8) = FOLDL (\acc k. vset ln acc k (f k)) v (COUNT_LIST (lanes ln))
End

(* A lane read as two's complement. *)
Definition lane_signed_def:
  lane_signed L8 x = ext_eval Sext8 x /\ lane_signed L16 x = ext_eval Sext16 x /\ lane_signed L32 x = ext_eval Sext32 x /\
  lane_signed L64 (x:word64) = x
End

(* A comparison answers all ones or all zeros in the lane. *)
Definition mask_def:
  mask (b:bool) : word64 = if b then 0xFFFFFFFFFFFFFFFFw else 0w
End

(* One integer lane: x and y zero-extended, n the shift count. Only the lane's low bytes are kept. *)
Definition vint_eval_def:
  vint_eval VAdd ln n x y = x + y /\
  vint_eval VSub ln n x y = x - y /\
  vint_eval VMul ln n x y = x * y /\
  vint_eval VShl ln n x y = x << n /\
  vint_eval VShr ln n x y = x >>> n /\
  vint_eval VSra ln n x y = lane_signed ln x >> n /\
  vint_eval VEq ln n x y = mask (x = y) /\
  vint_eval VLts ln n x y = mask (lane_signed ln x < lane_signed ln y) /\
  vint_eval VLtu ln n (x:word64) y = mask (x <+ y)
End

Definition flane_lane_def:
  flane_lane F32 = L32 /\ flane_lane F64 = L64
End

(* One float lane, under the scalar rules. An f32 lane is computed through f64, as stof, the operation and ftos would. *)
Definition vflt64_def:
  vflt64 fo VFAdd x y = fo.f_add x y /\ vflt64 fo VFSub x y = fo.f_sub x y /\ vflt64 fo VFMul x y = fo.f_mul x y /\
  vflt64 fo VFDiv x y = fo.f_div x y /\ vflt64 fo VFSqrt x y = fo.f_sqrt x /\
  vflt64 fo VFLt x y = mask (fcmp_eval FLt x y = 1w) /\ vflt64 fo VFLe x y = mask (fcmp_eval FLe x y = 1w) /\
  vflt64 fo VFEq x y = mask (fcmp_eval FEq x y = 1w)
End

Definition vflt_eval_def:
  vflt_eval fo f F64 x y = vflt64 fo f x y /\
  vflt_eval fo f F32 x y =
    let r = vflt64 fo f (fo.f_of_single x) (fo.f_of_single y) in
    if f = VFLt \/ f = VFLe \/ f = VFEq then r else fo.f_to_single r
End

Definition vbit_eval_def:
  vbit_eval VAnd (d:word64) x y = x && y /\ vbit_eval VOr d x y = x || y /\ vbit_eval VXor d x y = x ?? y /\
  vbit_eval VAndn d x y = x && ~y /\ vbit_eval VSel d x y = (x && d) || (y && ~d)
End

(* The new value of vector register a, for the instructions that write one. b and c are read before a is written, so a may be
   either. *)
Definition vresult_def:
  vresult fo (r:num -> word64) (v:num -> num -> word8) i =
    case i of
    | VInt f ln a b c n => vlanes ln (\k. vint_eval f ln n (vget ln (v b) k) (vget ln (v c) k)) (v a)
    | VFlt f fl a b c =>
        vlanes (flane_lane fl) (\k. vflt_eval fo f fl (vget (flane_lane fl) (v b) k) (vget (flane_lane fl) (v c) k)) (v a)
    | VBit f a b c => vlanes L64 (\k. vbit_eval f (vget L64 (v a) k) (vget L64 (v b) k) (vget L64 (v c) k)) (v a)
    | VMov VCopy ln a b c n => vlanes L64 (\k. vget L64 (v b) k) (v a)
    | VMov VSplat ln a b c n => vlanes ln (\k. r b) (v a)
    | VMov VInsert ln a b c n => vset ln (v a) n (r b)
    | VMov VShuf ln a b c n => vlanes L32 (\k. vget L32 (v b) ((n DIV 4 ** k) MOD 4)) (v a)
    | VMov VSwz ln a b c n =>
        vlanes L8 (\k. let j = w2n (vget L8 (v c) k) in if j < 16 then vget L8 (v b) j else 0w) (v a)
    | _ => v 0
End

(* What the instruction at i costs. With less fuel than this it does not run at all, so the machine stops before an instruction it cannot
   pay for, with nothing changed. A bad pc or an illegal word has no instruction to price, and costs 1. *)
Definition step_cost_def:
  step_cost p (i:num) =
    if i < p.code_len then (case fetch p i of SOME x => cost x | NONE => 1) else 1
End

(* What the embedder provides. A word call sees the capability number and two words, and answers with one word. A byte call sees the
   capability number, one word, the input bytes and the output limit, and answers with a word and some bytes. Neither is given any access
   to the instance's registers or memory. *)
Datatype: hosts =
  <| h_word : num -> word64 -> word64 -> 'w -> word64 # 'w ;
     h_bytes : num -> word64 -> word8 list -> num -> 'w -> (word64 # word8 list) # 'w |>
End

Definition exec_def:
  exec fo host p s (w:'w) i =
    let r = s.regs ; m = s.mem ; next rd v = goto p (set_reg r rd v) m s (s.pc + 1) ;
        vnext va vv = goto p r m (s with vregs := (va =+ vv) s.vregs) (s.pc + 1) in
    case i of
    | Halt a => (s with stat := Halted (r a), w)
    | Li a imm => (next a (sw2sw imm), w)
    | Mov a b => (next a (r b), w)
    | Ext f a b => (next a (ext_eval f (r b)), w)
    | Alu f a b c => (next a (alu_eval f (r b) (r c)), w)
    (* Branchless conditional select: reads the three source registers, writes the chosen value. The direct target of if-conversion. *)
    | Sel a b c d => (next a (if r b <> 0w then r c else r d), w)
    | Divu a b c => if r c = 0w then (s with stat := Trapped DivZero, w) else (next a (r b // r c), w)
    | Remu a b c => if r c = 0w then (s with stat := Trapped DivZero, w) else (next a (word_mod (r b) (r c)), w)
    (* The most negative word divided by -1 is 2^63, which wraps back to itself. *)
    | Divs a b c => if r c = 0w then (s with stat := Trapped DivZero, w) else (next a (i2w (w2i (r b) quot w2i (r c))), w)
    | Rems a b c => if r c = 0w then (s with stat := Trapped DivZero, w) else (next a (i2w (w2i (r b) rem w2i (r c))), w)
    | FBin f a b c => (next a (fbin_eval fo f (r b) (r c)), w)
    | FCmp f a b c => (next a (fcmp_eval f (r b) (r c)), w)
    | FUn f a b => (next a (fun1_eval fo f (r b)), w)
    | Load wd a b imm =>
        let ea = w2n (r b + sw2sw imm) in
        if in_bounds p ea (width_bytes wd) then (next a (load_le m ea (width_bytes wd)), w)
        else (s with stat := Trapped MemFault, w)
    | Store wd a b imm =>
        let ea = w2n (r b + sw2sw imm) in
        if in_bounds p ea (width_bytes wd) then (goto p r (mem_write m ea (width_bytes wd) (r a)) s (s.pc + 1), w)
        else (s with stat := Trapped MemFault, w)
    | Jmp t => (goto p r m s t, w)
    | Bnz a t => (goto p r m s (if r a = 0w then s.pc + 1 else t), w)
    | Jal a t => (goto p (set_reg r a (n2w (s.pc + 1))) m s t, w)
    | Jr a => (goto p r m s (w2n (r a)), w)
    | VLoad a b imm =>
        let ea = w2n (r b + sw2sw imm) in
        if in_bounds p ea 16 then (vnext a (vlanes L64 (\k. load_le m (ea + 8 * k) 8) (s.vregs a)), w)
        else (s with stat := Trapped MemFault, w)
    | VStore a b imm =>
        let ea = w2n (r b + sw2sw imm) in
        if in_bounds p ea 16 then
          (goto p r (mem_write (mem_write m ea 8 (vget L64 (s.vregs a) 0)) (ea + 8) 8 (vget L64 (s.vregs a) 1)) s (s.pc + 1), w)
        else (s with stat := Trapped MemFault, w)
    | VInt _ _ a _ _ _ => (vnext a (vresult fo r s.vregs i), w)
    | VFlt _ _ a _ _ => (vnext a (vresult fo r s.vregs i), w)
    | VBit _ a _ _ => (vnext a (vresult fo r s.vregs i), w)
    | VMov f ln a b _ n =>
        if f = VExtract then (next a (vget ln (s.vregs b) n), w) else (vnext a (vresult fo r s.vregs i), w)
    | Host cap =>
        if p.granted cap then
          let (ret, w') = host.h_word cap (r 1) (r 2) w in
          (goto p (set_reg r 0 ret) m s (s.pc + 1), w')
        else (s with stat := Trapped BadCap, w)
    | HostIo cap =>
        (* Everything that can be refused is refused before the host runs. *)
        if ~p.granted cap then (s with stat := Trapped BadCap, w)
        else if ~(in_bounds p (w2n (r 1)) (w2n (r 2)) /\ in_bounds p (w2n (r 3)) (w2n (r 4))) then (s with stat := Trapped MemFault, w)
        else if ~(w2n (r 2) <= p.io_cap /\ w2n (r 4) <= p.io_cap) then (s with stat := Trapped IoTooLarge, w)
        else
          let ((ret, out), w') = host.h_bytes cap (r 5) (read_bytes m (w2n (r 1)) (w2n (r 2))) (w2n (r 4)) w in
          if w2n (r 4) < LENGTH out then (s with stat := Trapped HostFault, w')
          else (goto p (set_reg (set_reg r 0 ret) 1 (n2w (LENGTH out))) (write_bytes m (w2n (r 3)) out) s (s.pc + 1), w')
End

(* An executed step costs what its instruction costs, including one that traps. *)
Definition step_def:
  step fo host p s (w:'w) =
    if s.stat <> Running then (s, w)
    else if s.fuel < step_cost p s.pc then (s with stat := OutOfFuel, w)
    else
      let s1 = s with fuel := s.fuel - step_cost p s.pc in
      if ~(s.pc < p.code_len) then (s1 with stat := Trapped BadPc, w)
      else case fetch p s.pc of
           | NONE => (s1 with stat := Trapped Illegal, w)
           | SOME i => exec fo host p s1 w i
End

Definition run_def:
  run fo host 0 p s (w:'w) = (s, w) /\
  run fo host (SUC n) p s w = let (s', w') = step fo host p s w in run fo host n p s' w'
End

(* A machine holding several instances. Which instance moves next is chosen by the schedule; the only thing instances share is the
   host's world. *)
Definition sys_step_def:
  sys_step fo host (progs : num -> prog) (ss : num -> state) (w:'w) (i:num) =
    let (s', w') = step fo host (progs i) (ss i) w in ((i =+ s') ss, w')
End

Definition sys_run_def:
  sys_run fo host progs [] ss (w:'w) = (ss, w) /\
  sys_run fo host progs (i :: rest) ss w = let (ss', w') = sys_step fo host progs ss w i in sys_run fo host progs rest ss' w'
End
