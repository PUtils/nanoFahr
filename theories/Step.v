(* The nanoFahr semantics. step is a total Rocq function, so every state has
   exactly one successor: the machine has no undefined behaviour to reason about. *)

From Stdlib Require Import ZArith Bool List.
From NanoFahr Require Import Machine.
Open Scope Z_scope.

Definition sext32 (imm : Z) : Z :=
  if imm <? 2147483648 then imm else imm - 4294967296.

Definition set_reg (r : Z -> Z) (n v : Z) : Z -> Z :=
  fun x => if x =? n then wrap v else r x.

Definition width_bytes (w : width) : Z :=
  match w with W8 => 1 | W16 => 2 | W32 => 4 | W64 => 8 end.

Definition width_nat (w : width) : nat :=
  match w with W8 => 1 | W16 => 2 | W32 => 4 | W64 => 8 end.

Fixpoint load_le (m : Z -> Z) (a : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => m a + 256 * load_le m (a + 1) k
  end.

Definition mem_write (m : Z -> Z) (a n v : Z) : Z -> Z :=
  fun x =>
    if (a <=? x) && (x <? a + n)
    then (v / 2 ^ (8 * (x - a))) mod 256
    else m x.

(* The bytes of a range, in order. This is all a host ever sees of an instance. *)
Fixpoint read_bytes (m : Z -> Z) (a : Z) (n : nat) : list Z :=
  match n with
  | O => nil
  | S k => m a :: read_bytes m (a + 1) k
  end.

(* Memory with bytes written from a, each reduced to a byte, and nothing else changed. *)
Definition write_bytes (m : Z -> Z) (a : Z) (bs : list Z) : Z -> Z :=
  fun x =>
    if (a <=? x) && (x <? a + Z.of_nat (length bs))
    then nth (Z.to_nat (x - a)) bs 0 mod 256
    else m x.

Definition in_bounds (p : Prog) (a n : Z) : bool :=
  (0 <=? a) && (a + n <=? mem_size p).

Definition with_stat (s : State) (t : status) : State :=
  mkState (regs s) (mem s) (pc s) (fuel s) t.

(* Control transfers are checked here, so a Running state always has a valid pc. *)
Definition goto (p : Prog) (r m : Z -> Z) (s : State) (t : Z) : State :=
  if (0 <=? t) && (t <? code_len p)
  then mkState r m t (fuel s) Running
  else mkState r m (pc s) (fuel s) (Trapped BadPc).

(* A register read as two's complement. The result of a signed operation may be negative,
   and set_reg wraps it back to a word. *)
Definition to_signed (x : Z) : Z :=
  if x <? 2 ^ 63 then x else x - 2 ^ 64.

(* The low n bits, read as two's complement. *)
Definition sext_low (n x : Z) : Z :=
  let v := x mod 2 ^ n in
  if v <? 2 ^ (n - 1) then v else v - 2 ^ n.

Definition ext_eval (f : ext) (x : Z) : Z :=
  match f with
  | Sext8 => sext_low 8 x
  | Sext16 => sext_low 16 x
  | Sext32 => sext_low 32 x
  | Zext32 => x mod 2 ^ 32
  end.

(* The word Fahr reserves as Undefined: -2^63, so the range is symmetric. A checked operation gives it
   when either input already is it, so it spreads as a NaN does, or when the answer falls outside the
   symmetric range, -2^63 itself included, so a number never becomes Undefined by accident. *)
Definition undefined_word : Z := 2 ^ 63.

Definition checked (x y s : Z) : Z :=
  if (x =? undefined_word) || (y =? undefined_word) || (s <=? - 2 ^ 63) || (2 ^ 63 <=? s)
  then undefined_word else s.

Definition alu_eval (f : alu) (x y : Z) : Z :=
  match f with
  | Add => x + y
  | Sub => x - y
  | Mul => x * y
  | And => Z.land x y
  | Or => Z.lor x y
  | Xor => Z.lxor x y
  | Shl => Z.shiftl x (y mod 64)
  | Shr => Z.shiftr x (y mod 64)
  | Ltu => if x <? y then 1 else 0
  | Eq => if x =? y then 1 else 0
  | Slt => if to_signed x <? to_signed y then 1 else 0
  | Sra => Z.shiftr (to_signed x) (y mod 64)
  | Mulhu => x * y / 2 ^ 64
  | Cadd => checked x y (to_signed x + to_signed y)
  | Csub => checked x y (to_signed x - to_signed y)
  | Cmul => checked x y (to_signed x * to_signed y)
  end.

(* The float functions the machine is built on. Everything proved in this model holds for
   any choice of them: whatever one returns, set_reg wraps it into a word, so a wrong answer
   stays a wrong answer in a register. FloatSpec.v supplies IEEE 754. *)
Record FloatOps : Type := mkFloatOps {
  f_add : Z -> Z -> Z;
  f_sub : Z -> Z -> Z;
  f_mul : Z -> Z -> Z;
  f_div : Z -> Z -> Z;
  f_sqrt : Z -> Z;
  f_of_long : Z -> Z;
  f_to_single : Z -> Z;
  f_of_single : Z -> Z
}.

Definition fbin_eval (fo : FloatOps) (f : fbin) (x y : Z) : Z :=
  match f with
  | FAdd => f_add fo x y
  | FSub => f_sub fo x y
  | FMul => f_mul fo x y
  | FDiv => f_div fo x y
  end.

(* Comparison and ftoi are integer operations on the bits, so they need no float functions
   and answer alike on every target. *)
Definition f_low63 (x : Z) : Z := x mod 2 ^ 63.
Definition f_is_nan (x : Z) : bool := 9218868437227405312 <? f_low63 x.

(* Orders finite floats and infinities as numbers, with both zeros at 0. *)
Definition f_key (x : Z) : Z := if x <? 2 ^ 63 then f_low63 x else - f_low63 x.

Definition fcmp_eval (f : fcmp) (x y : Z) : Z :=
  if f_is_nan x || f_is_nan y then 0
  else
    match f with
    | FLt => if f_key x <? f_key y then 1 else 0
    | FLe => if f_key x <=? f_key y then 1 else 0
    | FEq => if f_key x =? f_key y then 1 else 0
    end.

(* Truncates. A NaN gives 0, and anything out of range the nearest representable value. *)
Definition f_to_long (x : Z) : Z :=
  let e := x / 2 ^ 52 mod 2 ^ 11 in
  let m := x mod 2 ^ 52 + 2 ^ 52 in
  let signed_as v := if x <? 2 ^ 63 then v else - v in
  if f_is_nan x then 0
  else if e <? 1023 then 0
  else if 1086 <=? e then (if x <? 2 ^ 63 then 2 ^ 63 - 1 else - 2 ^ 63)
  else if e <? 1075 then signed_as (m / 2 ^ (1075 - e))
  else signed_as (m * 2 ^ (e - 1075)).

Definition fun1_eval (fo : FloatOps) (f : fun1) (x : Z) : Z :=
  match f with
  | FSqrt => f_sqrt fo x
  | IToF => f_of_long fo x
  | FToI => f_to_long x
  | FToS => f_to_single fo x
  | SToF => f_of_single fo x
  end.

(* What the instruction at i costs. With less fuel than this it does not run at all, so the
   machine stops before an instruction it cannot pay for, with nothing changed. *)
Definition step_cost (p : Prog) (i : Z) : Z :=
  if (0 <=? i) && (i <? code_len p)
  then match fetch p i with Some x => cost x | None => 1 end
  else 1.

Lemma step_cost_pos : forall p i, 1 <= step_cost p i.
Proof.
  intros. unfold step_cost. destruct (_ && _); [|apply Z.le_refl].
  destruct (fetch p i); [apply opcode_cost_pos | apply Z.le_refl].
Qed.

Section Semantics.

Variable fo : FloatOps.
Variable W : Type.

(* What the embedder provides. A word call sees the capability number and two words,
   and answers with one word. A byte call sees the capability number, one word, the
   input bytes and the output limit, and answers with a word and some bytes. Neither is
   given any access to this instance's registers or memory. *)
Record Hosts : Type := mkHosts {
  h_word : Z -> Z -> Z -> W -> Z * W;
  h_bytes : Z -> Z -> list Z -> Z -> W -> (Z * list Z) * W
}.

Variable host : Hosts.

Definition exec (p : Prog) (s : State) (w : W) (i : instr) : State * W :=
  let r := regs s in
  let m := mem s in
  let next rd v := goto p (set_reg r rd v) m s (pc s + 1) in
  match i with
  | Halt a => (with_stat s (Halted (r a)), w)
  | Li a imm => (next a (sext32 imm), w)
  | Mov a b => (next a (r b), w)
  | Ext f a b => (next a (ext_eval f (r b)), w)
  | Alu f a b c => (next a (alu_eval f (r b) (r c)), w)
  | Divu a b c =>
      if r c =? 0 then (with_stat s (Trapped DivZero), w)
      else (next a (r b / r c), w)
  | Remu a b c =>
      if r c =? 0 then (with_stat s (Trapped DivZero), w)
      else (next a (r b mod r c), w)
  (* The most negative word divided by -1 is 2^63, which wraps back to itself. *)
  | Divs a b c =>
      if r c =? 0 then (with_stat s (Trapped DivZero), w)
      else (next a (Z.quot (to_signed (r b)) (to_signed (r c))), w)
  | Rems a b c =>
      if r c =? 0 then (with_stat s (Trapped DivZero), w)
      else (next a (Z.rem (to_signed (r b)) (to_signed (r c))), w)
  | FBin f a b c => (next a (fbin_eval fo f (r b) (r c)), w)
  | FCmp f a b c => (next a (fcmp_eval f (r b) (r c)), w)
  | FUn f a b => (next a (fun1_eval fo f (r b)), w)
  | Load wd a b imm =>
      let ea := wrap (r b + sext32 imm) in
      if in_bounds p ea (width_bytes wd)
      then (next a (load_le m ea (width_nat wd)), w)
      else (with_stat s (Trapped MemFault), w)
  | Store wd a b imm =>
      let ea := wrap (r b + sext32 imm) in
      if in_bounds p ea (width_bytes wd)
      then (goto p r (mem_write m ea (width_bytes wd) (r a)) s (pc s + 1), w)
      else (with_stat s (Trapped MemFault), w)
  | Jmp t => (goto p r m s t, w)
  | Bnz a t =>
      (goto p r m s (if r a =? 0 then pc s + 1 else t), w)
  | Jal a t => (goto p (set_reg r a (pc s + 1)) m s t, w)
  | Jr a => (goto p r m s (r a), w)
  | Host cap =>
      if granted p cap
      then
        let (ret, w') := h_word host cap (r 1) (r 2) w in
        (goto p (set_reg r 0 ret) m s (pc s + 1), w')
      else (with_stat s (Trapped BadCap), w)
  | HostIo cap =>
      (* Everything that can be refused is refused before the host runs. *)
      if negb (granted p cap) then (with_stat s (Trapped BadCap), w)
      else if negb (in_bounds p (r 1) (r 2) && in_bounds p (r 3) (r 4))
      then (with_stat s (Trapped MemFault), w)
      else if negb ((r 2 <=? io_cap p) && (r 4 <=? io_cap p))
      then (with_stat s (Trapped IoTooLarge), w)
      else
        let (res, w') := h_bytes host cap (r 5) (read_bytes m (r 1) (Z.to_nat (r 2))) (r 4) w in
        let (ret, out) := res in
        let n := Z.of_nat (length out) in
        if r 4 <? n then (with_stat s (Trapped HostFault), w')
        else
          (goto p (set_reg (set_reg r 0 ret) 1 n) (write_bytes m (r 3) out) s (pc s + 1), w')
  end.

(* An executed step costs what its instruction costs, including one that traps. A bad pc or
   an illegal instruction has no instruction to price, and costs 1. *)
Definition step (p : Prog) (s : State) (w : W) : State * W :=
  match stat s with
  | Running =>
      if fuel s <? step_cost p (pc s) then (with_stat s OutOfFuel, w)
      else
        let s1 := mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running in
        if negb ((0 <=? pc s) && (pc s <? code_len p))
        then (with_stat s1 (Trapped BadPc), w)
        else
          match fetch p (pc s) with
          | None => (with_stat s1 (Trapped Illegal), w)
          | Some i => exec p s1 w i
          end
  | _ => (s, w)
  end.

Fixpoint run (n : nat) (p : Prog) (s : State) (w : W) : State * W :=
  match n with
  | O => (s, w)
  | S k => let (s', w') := step p s w in run k p s' w'
  end.

(* A machine holding several instances. Which instance moves next is chosen by
   the schedule; the only thing instances share is the host's world W. *)
Definition sys_states := Z -> State.

Definition sys_step (progs : Z -> Prog) (ss : sys_states) (w : W) (i : Z)
  : sys_states * W :=
  let (s', w') := step (progs i) (ss i) w in
  (fun j => if j =? i then s' else ss j, w').

Fixpoint sys_run (progs : Z -> Prog) (sched : list Z) (ss : sys_states) (w : W)
  : sys_states * W :=
  match sched with
  | nil => (ss, w)
  | cons i rest =>
      let (ss', w') := sys_step progs ss w i in
      sys_run progs rest ss' w'
  end.

End Semantics.

Arguments mkHosts {W}.
Arguments h_word {W}.
Arguments h_bytes {W}.
Arguments exec fo {W}.
Arguments step fo {W}.
Arguments run fo {W}.
Arguments sys_step fo {W}.
Arguments sys_run fo {W}.
