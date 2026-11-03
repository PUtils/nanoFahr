(* Concrete answers the definitions must give. The theorems are about safety and
   would hold of a machine whose add subtracts; these pin down what each operation
   computes, by running the definition inside Rocq. *)

From Stdlib Require Import ZArith List.
From NanoFahr Require Import Machine Step.
Open Scope Z_scope.

Definition top : Z := 18446744073709551615.

Example add_wraps : wrap (alu_eval Add top 1) = 0. Proof. vm_compute. reflexivity. Qed.
Example sub_wraps : wrap (alu_eval Sub 0 1) = top. Proof. vm_compute. reflexivity. Qed.
Example mul_wraps : wrap (alu_eval Mul top top) = 1. Proof. vm_compute. reflexivity. Qed.
Example and_bits : wrap (alu_eval And 12 10) = 8. Proof. vm_compute. reflexivity. Qed.
Example or_bits : wrap (alu_eval Or 12 10) = 14. Proof. vm_compute. reflexivity. Qed.
Example xor_bits : wrap (alu_eval Xor 12 10) = 6. Proof. vm_compute. reflexivity. Qed.
Example shl_masks : wrap (alu_eval Shl 1 65) = 2. Proof. vm_compute. reflexivity. Qed.
Example shl_drops : wrap (alu_eval Shl top 63) = 9223372036854775808. Proof. vm_compute. reflexivity. Qed.
Example shr_masks : wrap (alu_eval Shr 4 65) = 2. Proof. vm_compute. reflexivity. Qed.
Example ltu_unsigned : wrap (alu_eval Ltu 1 top) = 1. Proof. vm_compute. reflexivity. Qed.
Example ltu_false : wrap (alu_eval Ltu top 1) = 0. Proof. vm_compute. reflexivity. Qed.
Example eq_true : wrap (alu_eval Eq 5 5) = 1. Proof. vm_compute. reflexivity. Qed.
Example eq_false : wrap (alu_eval Eq 5 6) = 0. Proof. vm_compute. reflexivity. Qed.

Example sext_positive : sext32 2147483647 = 2147483647. Proof. vm_compute. reflexivity. Qed.
Example sext_negative : sext32 4294967295 = -1. Proof. vm_compute. reflexivity. Qed.

Example little_endian :
  load_le (mem_write (fun _ => 0) 0 8 258) 0 8 = 258.
Proof. vm_compute. reflexivity. Qed.
Example low_byte_first : mem_write (fun _ => 0) 0 8 258 0 = 2. Proof. vm_compute. reflexivity. Qed.
Example second_byte : mem_write (fun _ => 0) 0 8 258 1 = 1. Proof. vm_compute. reflexivity. Qed.

(* A whole program: li r1, 5; li r2, 7; add r0, r1, r2; halt r0. *)
Definition sample_code (i : Z) : Z :=
  if i =? 0 then 2 else if i =? 1 then 1 else if i =? 4 then 5
  else if i =? 8 then 2 else if i =? 9 then 2 else if i =? 12 then 7
  else if i =? 16 then 16 else if i =? 18 then 1 else if i =? 19 then 2
  else if i =? 24 then 1 else 0.

Definition sample_prog : Prog := mkProg sample_code 4 16 (fun _ => false) 16.
Definition sample_start : State := mkState (fun _ => 0) (fun _ => 0) 0 100 Running.
Definition no_host : Hosts unit :=
  mkHosts (fun _ _ _ u => (0, u)) (fun _ _ _ _ u => (0, nil, u)).

Example sample_halts :
  stat (fst (run no_host 4 sample_prog sample_start tt)) = Halted 12.
Proof. vm_compute. reflexivity. Qed.

Example sample_costs_one_fuel_per_instruction :
  fuel (fst (run no_host 4 sample_prog sample_start tt)) = 96.
Proof. vm_compute. reflexivity. Qed.

Example read_two_bytes : read_bytes (fun x => x + 10) 3 2 = (13 :: 14 :: nil).
Proof. vm_compute. reflexivity. Qed.

Example write_inside : write_bytes (fun _ => 9) 3 (7 :: 300 :: nil) 4 = 44.
Proof. vm_compute. reflexivity. Qed.

Example write_outside : write_bytes (fun _ => 9) 3 (7 :: nil) 4 = 9.
Proof. vm_compute. reflexivity. Qed.
