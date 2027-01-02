(* The nanoFahr machine: its state, instructions, encoding and semantics, written for HOL4.

   This replaces theories/Machine.v and theories/Step.v, and means the same thing: the same instructions, the same .nfb encoding, the same
   traps in the same order. Registers and memory hold words and bytes; addresses, the pc and lengths are natural numbers, so nothing wraps
   by accident. Where this file and a document or VM disagree, the document or the VM is wrong. *)
Theory machine
Ancestors
  words integer_word list rich_list gcd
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
     modules : word64 |>       (* the optional modules this program may use, one bit each *)
End

Datatype: state =
  <| regs : num -> word64 ;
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

(* The q64 exact-rationals module. A value is a register pair: the even register r(N) is the signed numerator and the odd r(N+1) the
   unsigned denominator. qbin are the arithmetic operations, qcmp the three-valued comparisons. *)
Datatype: qbin = QAdd | QSub | QMul | QDiv
End

Datatype: qcmp = QLt | QLe | QEq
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
        (* q64. QBin a b c: pair a := pair b (op) pair c. QCmp a b c: single register a := compare(pair b, pair c), in {0,1,2}.
           QNorm a b: pair a := canonical(pair b). QRound a b c: pair a := round(pair b) to denominator at most the single register c. *)
        | QBin qbin num num num
        | QCmp qcmp num num num
        | QNorm num num
        | QRound num num num
        | Load width num num word32
        | Store width num num word32
        | Jmp num
        | Bnz num num
        | Jal num num
        | Jr num
        | Host num
        | HostIo num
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

Definition is_reg_def:
  is_reg (r:num) <=> r < 16
End

(* A rational operand names a register pair by its even register; the odd partner r+1 is then also below 16. An odd register operand
   traps Illegal, so decode rejects it. *)
Definition is_pair_def:
  is_pair (r:num) <=> r < 16 /\ EVEN r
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
    (* q64: 112-115 arithmetic over three register pairs; 116-118 compare two pairs into a single result register; 119 normalise a pair;
       120 round a pair with the bound in a single register. Any odd pair operand, or a nonzero unused field, traps Illegal. *)
    else if op = 112 then (if is_pair a /\ is_pair b /\ is_pair c /\ imm = 0w then SOME (QBin QAdd a b c) else NONE)
    else if op = 113 then (if is_pair a /\ is_pair b /\ is_pair c /\ imm = 0w then SOME (QBin QSub a b c) else NONE)
    else if op = 114 then (if is_pair a /\ is_pair b /\ is_pair c /\ imm = 0w then SOME (QBin QMul a b c) else NONE)
    else if op = 115 then (if is_pair a /\ is_pair b /\ is_pair c /\ imm = 0w then SOME (QBin QDiv a b c) else NONE)
    else if op = 116 then (if is_reg a /\ is_pair b /\ is_pair c /\ imm = 0w then SOME (QCmp QLt a b c) else NONE)
    else if op = 117 then (if is_reg a /\ is_pair b /\ is_pair c /\ imm = 0w then SOME (QCmp QLe a b c) else NONE)
    else if op = 118 then (if is_reg a /\ is_pair b /\ is_pair c /\ imm = 0w then SOME (QCmp QEq a b c) else NONE)
    else if op = 119 then (if is_pair a /\ is_pair b /\ c = 0 /\ imm = 0w then SOME (QNorm a b) else NONE)
    else if op = 120 then (if is_pair a /\ is_pair b /\ is_reg c /\ imm = 0w then SOME (QRound a b c) else NONE)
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
    else case alu_of_opcode op of
         | SOME f => if r3z then SOME (Alu f a b c) else NONE
         | NONE => NONE
End

(* Optional modules, one bit each: opcodes 96-111 are the f64 module (bit 0), opcodes 112 and up the q64 module (bit 1). A program
   without a module has none of its instructions at all: those bytes decode to nothing, so they trap Illegal like any other unknown
   opcode. Opcodes outside a defined range decode to NONE regardless, so whichever bit gates them they still trap. *)
Definition module_on_def:
  module_on (ms:word64) (op:num) <=>
    op < 96 \/ (96 <= op /\ op < 112 /\ word_bit 0 ms) \/ (112 <= op /\ op < 128 /\ word_bit 1 ms)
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
  encode_op (QBin QAdd _ _ _) = 112 /\ encode_op (QBin QSub _ _ _) = 113 /\ encode_op (QBin QMul _ _ _) = 114 /\
  encode_op (QBin QDiv _ _ _) = 115 /\ encode_op (QCmp QLt _ _ _) = 116 /\ encode_op (QCmp QLe _ _ _) = 117 /\
  encode_op (QCmp QEq _ _ _) = 118 /\ encode_op (QNorm _ _) = 119 /\ encode_op (QRound _ _ _) = 120 /\
  encode_op (Load W8 _ _ _) = 32 /\ encode_op (Load W64 _ _ _) = 33 /\ encode_op (Store W8 _ _ _) = 34 /\
  encode_op (Store W64 _ _ _) = 35 /\ encode_op (Load W16 _ _ _) = 36 /\ encode_op (Load W32 _ _ _) = 37 /\
  encode_op (Store W16 _ _ _) = 38 /\ encode_op (Store W32 _ _ _) = 39 /\ encode_op (Jmp _) = 48 /\
  encode_op (Bnz _ _) = 49 /\ encode_op (Jal _ _) = 50 /\ encode_op (Jr _) = 51 /\ encode_op (Host _) = 64 /\
  encode_op (HostIo _) = 65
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

(* ---- q64: exact rationals ---- *)

(* The outcome of a rational operation: QBad carries an Undefined reason (1 overflow, 2 divide-by-zero, 3 invalid input), QOk a
   canonical value. q_store lays it back into a register pair, an Undefined being the reason in the numerator over a zero denominator. *)
Datatype: qresult = QBad num | QOk int num
End

Definition q_store_def:
  q_store (QBad r) = (n2w r : word64, 0w : word64) /\
  q_store (QOk p q) = (i2w p, n2w q)
End

(* Reads a register pair. An operand is at fault when its denominator word is zero (it is already Undefined, and its stored reason is
   the numerator) or when its numerator is -2^63 (not a canonical numerator, so invalid input, reason 3). Otherwise it is the value
   w2i (numerator) over w2n (denominator), a strictly positive denominator read unsigned. *)
Definition q_fault_def:
  q_fault (nw:word64) (dw:word64) =
    if dw = 0w then SOME (w2n nw)
    else if nw = INT_MINw then SOME 3n
    else NONE
End

(* Reduces a mathematical rational n/d (d > 0) to canonical form: lowest terms, positive denominator, zero as 0/1 (gcd 0 d = d gives
   numerator 0, denominator 1), and never the numerator -2^63. A numerator or denominator that no longer fits is overflow, reason 1. *)
Definition q_reduce_def:
  q_reduce (n:int) (d:num) =
    let a = Num (ABS n) ; g = gcd a d in
    let p = (if n < 0 then -&(a DIV g) else &(a DIV g)) ; q = d DIV g in
      if -&(2 ** 63) < p /\ p < &(2 ** 63) /\ 0 < q /\ q < 2 ** 64 then QOk p q else QBad 1
End

(* The arithmetic, on two good values p1/q1 and p2/q2 (q1, q2 > 0). Each forms the exact result over a positive denominator, then
   reduces. qdiv by the rational zero (numerator 0) is divide-by-zero; otherwise the divisor's sign moves to the numerator. *)
Definition q_bin_val_def:
  q_bin_val QAdd p1 q1 p2 q2 = q_reduce (p1 * &q2 + p2 * &q1) (q1 * q2) /\
  q_bin_val QSub p1 q1 p2 q2 = q_reduce (p1 * &q2 - p2 * &q1) (q1 * q2) /\
  q_bin_val QMul p1 q1 p2 q2 = q_reduce (p1 * p2) (q1 * q2) /\
  q_bin_val QDiv p1 q1 p2 q2 =
    (if p2 = 0 then QBad 2 else q_reduce ((if p2 < 0 then -p1 else p1) * &q2) (q1 * Num (ABS p2)))
End

(* Undefined spreads, reading the left operand first, so the first reason wins. *)
Definition q_bin_def:
  q_bin op nw1 dw1 nw2 dw2 =
    case q_fault nw1 dw1 of
      SOME r => QBad r
    | NONE => (case q_fault nw2 dw2 of
                 SOME r => QBad r
               | NONE => q_bin_val op (w2i nw1) (w2n dw1) (w2i nw2) (w2n dw2))
End

(* Comparison is three-valued: 2 when either input is at fault. qlt and qle order the values by cross-multiplication, exact whatever the
   inputs' form. qeq compares the stored pair, so two equal values that have not been through qnorm can still compare unequal. *)
Definition q_cmp_def:
  q_cmp f nw1 dw1 nw2 dw2 : word64 =
    case q_fault nw1 dw1 of
      SOME _ => 2w
    | NONE => (case q_fault nw2 dw2 of
                 SOME _ => 2w
               | NONE =>
                   (case f of
                      QLt => (if w2i nw1 * &(w2n dw2) < w2i nw2 * &(w2n dw1) then 1w else 0w)
                    | QLe => (if w2i nw1 * &(w2n dw2) <= w2i nw2 * &(w2n dw1) then 1w else 0w)
                    | QEq => (if nw1 = nw2 /\ dw1 = dw2 then 1w else 0w)))
End

Definition q_norm_op_def:
  q_norm_op nw dw =
    case q_fault nw dw of SOME r => QBad r | NONE => q_reduce (w2i nw) (w2n dw)
End

(* qround. A candidate is a canonical fraction p/q with a positive denominator at most m. q_closer is a strict total order on candidates:
   nearer to the value n/d wins (distances compared by |p*d - n*q| scaled by the other denominator); on a tie the even numerator wins
   (ties-to-even, as f64); any remaining tie is broken by the smaller denominator, then the smaller numerator, so the choice is unique. *)
Definition q_cand_def:
  q_cand (m:num) (a:int # num) <=> 0 < SND a /\ SND a <= m /\ gcd (Num (ABS (FST a))) (SND a) = 1
End

Definition q_closer_def:
  q_closer (n:int) (d:num) (a:int # num) (b:int # num) <=>
    let (p,q) = a ; (p',q') = b in
    let da = ABS (p * &d - n * &q) ; db = ABS (p' * &d - n * &q') in
      da * &q' < db * &q \/
      (da * &q' = db * &q /\
         ((EVEN (Num (ABS p)) /\ ~EVEN (Num (ABS p'))) \/
          (EVEN (Num (ABS p)) = EVEN (Num (ABS p')) /\ (q < q' \/ (q = q' /\ p < p')))))
End

(* With m = 0 no denominator is allowed, so the request is invalid. Otherwise the result is the unique closest canonical fraction; if its
   numerator no longer fits it is overflow. The denominator is at most m < 2^64, so it always fits. *)
Definition q_round_val_def:
  q_round_val (n:int) (d:num) (m:num) =
    if m = 0 then QBad 3
    else
      let best = @a. q_cand m a /\ !b. q_cand m b ==> a = b \/ q_closer n d a b in
      let (p,q) = best in
        if -&(2 ** 63) < p /\ p < &(2 ** 63) then QOk p q else QBad 1
End

Definition q_round_op_def:
  q_round_op nw dw (m:num) =
    case q_fault nw dw of SOME r => QBad r | NONE => q_round_val (w2i nw) (w2n dw) m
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
    let r = s.regs ; m = s.mem ; next rd v = goto p (set_reg r rd v) m s (s.pc + 1) in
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
    (* q64. A pair result writes the numerator into r a and the denominator into r (a+1). The three-valued comparison writes one word. *)
    | QBin f a b c =>
        let (nw, dw) = q_store (q_bin f (r b) (r (b + 1)) (r c) (r (c + 1))) in
          (goto p (set_reg (set_reg r a nw) (a + 1) dw) m s (s.pc + 1), w)
    | QCmp f a b c => (next a (q_cmp f (r b) (r (b + 1)) (r c) (r (c + 1))), w)
    | QNorm a b =>
        let (nw, dw) = q_store (q_norm_op (r b) (r (b + 1))) in
          (goto p (set_reg (set_reg r a nw) (a + 1) dw) m s (s.pc + 1), w)
    | QRound a b c =>
        let (nw, dw) = q_store (q_round_op (r b) (r (b + 1)) (w2n (r c))) in
          (goto p (set_reg (set_reg r a nw) (a + 1) dw) m s (s.pc + 1), w)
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
