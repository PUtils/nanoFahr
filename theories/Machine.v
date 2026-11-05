(* The nanoFahr machine: state, instructions and binary encoding.

   This file and Step.v are the specification. Where a document or the C VM
   disagrees with them, the document or the VM is wrong. *)

From Stdlib Require Import ZArith Bool.
Open Scope Z_scope.

Definition word_mod : Z := 2 ^ 64.
Definition wrap (v : Z) : Z := v mod word_mod.

Inductive trap : Type :=
  | BadPc
  | Illegal
  | MemFault
  | DivZero
  | BadCap
  | IoTooLarge
  | HostFault.

Inductive status : Type :=
  | Running
  | Halted (code : Z)
  | Trapped (t : trap)
  | OutOfFuel.

(* Everything a running program cannot change. Code is not addressable and the
   capability table is not part of State, so no instruction can reach either. *)
Record Prog : Type := mkProg {
  code_byte : Z -> Z;
  code_len : Z;  (* in instructions; each instruction is 8 bytes *)
  mem_size : Z;  (* in bytes *)
  granted : Z -> bool;
  io_cap : Z;    (* size in bytes of the buffer hostio copies through *)
  modules : Z    (* the optional modules this program may use, one bit each *)
}.

Record State : Type := mkState {
  regs : Z -> Z;
  mem : Z -> Z;
  pc : Z;
  fuel : Z;
  stat : status
}.

Inductive alu : Type :=
  | Add | Sub | Mul | And | Or | Xor | Shl | Shr | Ltu | Eq | Slt | Sra | Mulhu | Cadd | Csub | Cmul.

Inductive ext : Type := Sext8 | Sext16 | Sext32 | Zext32.

Inductive width : Type := W8 | W16 | W32 | W64.

Inductive fbin : Type := FAdd | FSub | FMul | FDiv.
Inductive fcmp : Type := FLt | FLe | FEq.
Inductive fun1 : Type := FSqrt | IToF | FToI | FToS | SToF.

Inductive instr : Type :=
  | Halt (a : Z)
  | Li (a imm : Z)
  | Mov (a b : Z)
  | Ext (f : ext) (a b : Z)
  | Alu (op : alu) (a b c : Z)
  | Divu (a b c : Z)
  | Remu (a b c : Z)
  | Divs (a b c : Z)
  | Rems (a b c : Z)
  | FBin (f : fbin) (a b c : Z)
  | FCmp (f : fcmp) (a b c : Z)
  | FUn (f : fun1) (a b : Z)
  | Load (w : width) (a b imm : Z)
  | Store (w : width) (a b imm : Z)
  | Jmp (target : Z)
  | Bnz (a target : Z)
  | Jal (a target : Z)
  | Jr (a : Z)
  | Host (cap : Z)
  | HostIo (cap : Z).

Definition alu_opcode (op : alu) : Z :=
  match op with
  | Add => 16 | Sub => 17 | Mul => 18 | And => 19 | Or => 20
  | Xor => 21 | Shl => 22 | Shr => 23 | Ltu => 24 | Eq => 25
  | Slt => 28 | Sra => 29 | Mulhu => 80 | Cadd => 81 | Csub => 82 | Cmul => 83
  end.

Definition alu_of_opcode (n : Z) : option alu :=
  if n =? 16 then Some Add
  else if n =? 17 then Some Sub
  else if n =? 18 then Some Mul
  else if n =? 19 then Some And
  else if n =? 20 then Some Or
  else if n =? 21 then Some Xor
  else if n =? 22 then Some Shl
  else if n =? 23 then Some Shr
  else if n =? 24 then Some Ltu
  else if n =? 25 then Some Eq
  else if n =? 28 then Some Slt
  else if n =? 29 then Some Sra
  else if n =? 80 then Some Mulhu
  else if n =? 81 then Some Cadd
  else if n =? 82 then Some Csub
  else if n =? 83 then Some Cmul
  else None.

Definition is_reg (r : Z) : bool := (0 <=? r) && (r <? 16).
Definition is_zero (x : Z) : bool := x =? 0.

Definition regs3 (a b c : Z) : bool := is_reg a && is_reg b && is_reg c.

(* Every instruction has exactly one encoding: fields an instruction does not
   use must be zero, and opcode 0 is illegal, so zeroed code traps. *)
Definition decode (op a b c imm : Z) : option instr :=
  if op =? 1 then
    if is_reg a && is_zero b && is_zero c && is_zero imm then Some (Halt a) else None
  else if op =? 2 then
    if is_reg a && is_zero b && is_zero c then Some (Li a imm) else None
  else if op =? 3 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (Mov a b) else None
  else if op =? 4 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (Ext Sext8 a b) else None
  else if op =? 5 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (Ext Sext16 a b) else None
  else if op =? 6 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (Ext Sext32 a b) else None
  else if op =? 7 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (Ext Zext32 a b) else None
  else if op =? 26 then
    if regs3 a b c && is_zero imm then Some (Divu a b c) else None
  else if op =? 27 then
    if regs3 a b c && is_zero imm then Some (Remu a b c) else None
  else if op =? 30 then
    if regs3 a b c && is_zero imm then Some (Divs a b c) else None
  else if op =? 31 then
    if regs3 a b c && is_zero imm then Some (Rems a b c) else None
  else if op =? 96 then
    if regs3 a b c && is_zero imm then Some (FBin FAdd a b c) else None
  else if op =? 97 then
    if regs3 a b c && is_zero imm then Some (FBin FSub a b c) else None
  else if op =? 98 then
    if regs3 a b c && is_zero imm then Some (FBin FMul a b c) else None
  else if op =? 99 then
    if regs3 a b c && is_zero imm then Some (FBin FDiv a b c) else None
  else if op =? 100 then
    if regs3 a b c && is_zero imm then Some (FCmp FLt a b c) else None
  else if op =? 101 then
    if regs3 a b c && is_zero imm then Some (FCmp FLe a b c) else None
  else if op =? 102 then
    if regs3 a b c && is_zero imm then Some (FCmp FEq a b c) else None
  else if op =? 104 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (FUn FSqrt a b) else None
  else if op =? 105 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (FUn IToF a b) else None
  else if op =? 106 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (FUn FToI a b) else None
  else if op =? 107 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (FUn FToS a b) else None
  else if op =? 108 then
    if is_reg a && is_reg b && is_zero c && is_zero imm then Some (FUn SToF a b) else None
  else if op =? 32 then
    if is_reg a && is_reg b && is_zero c then Some (Load W8 a b imm) else None
  else if op =? 33 then
    if is_reg a && is_reg b && is_zero c then Some (Load W64 a b imm) else None
  else if op =? 34 then
    if is_reg a && is_reg b && is_zero c then Some (Store W8 a b imm) else None
  else if op =? 35 then
    if is_reg a && is_reg b && is_zero c then Some (Store W64 a b imm) else None
  else if op =? 36 then
    if is_reg a && is_reg b && is_zero c then Some (Load W16 a b imm) else None
  else if op =? 37 then
    if is_reg a && is_reg b && is_zero c then Some (Load W32 a b imm) else None
  else if op =? 38 then
    if is_reg a && is_reg b && is_zero c then Some (Store W16 a b imm) else None
  else if op =? 39 then
    if is_reg a && is_reg b && is_zero c then Some (Store W32 a b imm) else None
  else if op =? 48 then
    if is_zero a && is_zero b && is_zero c then Some (Jmp imm) else None
  else if op =? 49 then
    if is_reg a && is_zero b && is_zero c then Some (Bnz a imm) else None
  else if op =? 50 then
    if is_reg a && is_zero b && is_zero c then Some (Jal a imm) else None
  else if op =? 51 then
    if is_reg a && is_zero b && is_zero c && is_zero imm then Some (Jr a) else None
  else if op =? 64 then
    if is_zero a && is_zero b && is_zero c then Some (Host imm) else None
  else if op =? 65 then
    if is_zero a && is_zero b && is_zero c then Some (HostIo imm) else None
  else
    match alu_of_opcode op with
    | Some f => if regs3 a b c && is_zero imm then Some (Alu f a b c) else None
    | None => None
    end.

Definition imm_of_bytes (b4 b5 b6 b7 : Z) : Z :=
  b4 + 256 * b5 + 65536 * b6 + 16777216 * b7.

(* Opcode 96 and up belong to the f64 module, bit 0. A program without it has no float
   instruction at all: those bytes decode to nothing, so they trap Illegal like any other
   unknown opcode, whatever the file claimed. *)
Definition module_f64 : Z := 1.

Definition module_on (ms op : Z) : bool :=
  if op <? 96 then true else negb (Z.land ms module_f64 =? 0).

Definition fetch (p : Prog) (i : Z) : option instr :=
  let b k := code_byte p (i * 8 + k) in
  if module_on (modules p) (b 0)
  then decode (b 0) (b 1) (b 2) (b 3) (imm_of_bytes (b 4) (b 5) (b 6) (b 7))
  else None.

(* The inverse of decode, used to state that the encoding is unambiguous. *)
Definition encode (i : instr) : Z * Z * Z * Z * Z :=
  match i with
  | Halt a => (1, a, 0, 0, 0)
  | Li a imm => (2, a, 0, 0, imm)
  | Mov a b => (3, a, b, 0, 0)
  | Ext Sext8 a b => (4, a, b, 0, 0)
  | Ext Sext16 a b => (5, a, b, 0, 0)
  | Ext Sext32 a b => (6, a, b, 0, 0)
  | Ext Zext32 a b => (7, a, b, 0, 0)
  | Alu f a b c => (alu_opcode f, a, b, c, 0)
  | Divu a b c => (26, a, b, c, 0)
  | Remu a b c => (27, a, b, c, 0)
  | Divs a b c => (30, a, b, c, 0)
  | Rems a b c => (31, a, b, c, 0)
  | FBin FAdd a b c => (96, a, b, c, 0)
  | FBin FSub a b c => (97, a, b, c, 0)
  | FBin FMul a b c => (98, a, b, c, 0)
  | FBin FDiv a b c => (99, a, b, c, 0)
  | FCmp FLt a b c => (100, a, b, c, 0)
  | FCmp FLe a b c => (101, a, b, c, 0)
  | FCmp FEq a b c => (102, a, b, c, 0)
  | FUn FSqrt a b => (104, a, b, 0, 0)
  | FUn IToF a b => (105, a, b, 0, 0)
  | FUn FToI a b => (106, a, b, 0, 0)
  | FUn FToS a b => (107, a, b, 0, 0)
  | FUn SToF a b => (108, a, b, 0, 0)
  | Load W8 a b imm => (32, a, b, 0, imm)
  | Load W64 a b imm => (33, a, b, 0, imm)
  | Load W16 a b imm => (36, a, b, 0, imm)
  | Load W32 a b imm => (37, a, b, 0, imm)
  | Store W8 a b imm => (34, a, b, 0, imm)
  | Store W64 a b imm => (35, a, b, 0, imm)
  | Store W16 a b imm => (38, a, b, 0, imm)
  | Store W32 a b imm => (39, a, b, 0, imm)
  | Jmp t => (48, 0, 0, 0, t)
  | Bnz a t => (49, a, 0, 0, t)
  | Jal a t => (50, a, 0, 0, t)
  | Jr a => (51, a, 0, 0, 0)
  | Host cap => (64, 0, 0, 0, cap)
  | HostIo cap => (65, 0, 0, 0, cap)
  end.

Definition opcode_of (i : instr) : Z :=
  match encode i with (op, _, _, _, _) => op end.

(* What an instruction costs in fuel. These are abstract units, not time on any CPU, so a
   program stops at the same instruction on every platform. Nothing above this table relies
   on a value, only on opcode_cost_pos. *)
Definition opcode_cost (op : Z) : Z := 1.

Lemma opcode_cost_pos : forall op, 1 <= opcode_cost op.
Proof. intros. unfold opcode_cost. apply Z.le_refl. Qed.

Lemma opcode_cost_small : forall op, opcode_cost op <= 4294967296.
Proof. intros. unfold opcode_cost. discriminate. Qed.

Definition cost (i : instr) : Z := opcode_cost (opcode_of i).

Definition instr_wf (i : instr) : bool :=
  match i with
  | Halt a | Li a _ | Bnz a _ | Jal a _ | Jr a => is_reg a
  | Mov a b | Ext _ a b | FUn _ a b | Load _ a b _ | Store _ a b _ => is_reg a && is_reg b
  | Alu _ a b c | Divu a b c | Remu a b c | Divs a b c | Rems a b c
  | FBin _ a b c | FCmp _ a b c => regs3 a b c
  | Jmp _ | Host _ | HostIo _ => true
  end.
