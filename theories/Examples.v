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

Definition min64 : Z := 9223372036854775808.

Example slt_signed : wrap (alu_eval Slt top 1) = 1. Proof. vm_compute. reflexivity. Qed.
Example slt_false : wrap (alu_eval Slt 1 top) = 0. Proof. vm_compute. reflexivity. Qed.
Example slt_positive : wrap (alu_eval Slt 1 2) = 1. Proof. vm_compute. reflexivity. Qed.
Example sra_keeps_sign : wrap (alu_eval Sra min64 63) = top. Proof. vm_compute. reflexivity. Qed.
Example sra_positive : wrap (alu_eval Sra 8 1) = 4. Proof. vm_compute. reflexivity. Qed.
Example sra_masks : wrap (alu_eval Sra 8 65) = 4. Proof. vm_compute. reflexivity. Qed.
Example mulhu_top : wrap (alu_eval Mulhu top top) = 18446744073709551614. Proof. vm_compute. reflexivity. Qed.
Example mulhu_small : wrap (alu_eval Mulhu 2 3) = 0. Proof. vm_compute. reflexivity. Qed.

Example sext8_negative : wrap (ext_eval Sext8 128) = 18446744073709551488. Proof. vm_compute. reflexivity. Qed.
Example sext8_positive : wrap (ext_eval Sext8 127) = 127. Proof. vm_compute. reflexivity. Qed.
Example sext8_drops_high : wrap (ext_eval Sext8 257) = 1. Proof. vm_compute. reflexivity. Qed.
Example sext16_negative : wrap (ext_eval Sext16 65535) = top. Proof. vm_compute. reflexivity. Qed.
Example sext32_negative : wrap (ext_eval Sext32 2147483648) = 18446744071562067968. Proof. vm_compute. reflexivity. Qed.
Example zext32_drops_high : wrap (ext_eval Zext32 top) = 4294967295. Proof. vm_compute. reflexivity. Qed.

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

Definition sample_prog : Prog := mkProg sample_code 4 16 (fun _ => false) 16 0.
Definition sample_start : State := mkState (fun _ => 0) (fun _ => 0) 0 100 Running.
Definition no_floats : FloatOps :=
  mkFloatOps (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
             (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0).
Definition no_host : Hosts unit :=
  mkHosts (fun _ _ _ u => (0, u)) (fun _ _ _ _ u => (0, nil, u)).

Example sample_halts :
  stat (fst (run no_floats no_host 4 sample_prog sample_start tt)) = Halted 12.
Proof. vm_compute. reflexivity. Qed.

Example sample_costs_one_fuel_per_instruction :
  fuel (fst (run no_floats no_host 4 sample_prog sample_start tt)) = 96.
Proof. vm_compute. reflexivity. Qed.

(* Division through exec, on registers holding r1 = x and r2 = y. *)
Definition div_regs (x y : Z) (r : Z) : Z := if r =? 1 then x else if r =? 2 then y else 0.
Definition div_state (x y : Z) : State := mkState (div_regs x y) (fun _ => 0) 0 100 Running.
Definition divs_result (x y : Z) : Z :=
  regs (fst (exec no_floats no_host sample_prog (div_state x y) tt (Divs 3 1 2))) 3.
Definition rems_result (x y : Z) : Z :=
  regs (fst (exec no_floats no_host sample_prog (div_state x y) tt (Rems 3 1 2))) 3.

Example divs_truncates : divs_result (top - 6) 2 = top - 2. Proof. vm_compute. reflexivity. Qed.
Example divs_positive : divs_result 7 2 = 3. Proof. vm_compute. reflexivity. Qed.
Example divs_overflow : divs_result min64 top = min64. Proof. vm_compute. reflexivity. Qed.
Example rems_sign_of_dividend : rems_result (top - 6) 2 = top. Proof. vm_compute. reflexivity. Qed.
Example rems_overflow : rems_result min64 top = 0. Proof. vm_compute. reflexivity. Qed.
Example divs_by_zero :
  stat (fst (exec no_floats no_host sample_prog (div_state 7 0) tt (Divs 3 1 2))) = Trapped DivZero.
Proof. vm_compute. reflexivity. Qed.
Example rems_by_zero :
  stat (fst (exec no_floats no_host sample_prog (div_state 7 0) tt (Rems 3 1 2))) = Trapped DivZero.
Proof. vm_compute. reflexivity. Qed.

Example read_two_bytes : read_bytes (fun x => x + 10) 3 2 = (13 :: 14 :: nil).
Proof. vm_compute. reflexivity. Qed.

Example write_inside : write_bytes (fun _ => 9) 3 (7 :: 300 :: nil) 4 = 44.
Proof. vm_compute. reflexivity. Qed.

Example write_outside : write_bytes (fun _ => 9) 3 (7 :: nil) 4 = 9.
Proof. vm_compute. reflexivity. Qed.

(* Comparison and ftoi are on the bits. 1.0 and 2.0, then negative zero, infinity and a NaN. *)
Definition f_one : Z := 4607182418800017408.
Definition f_two : Z := 4611686018427387904.
Definition f_mone : Z := f_one + 2 ^ 63.
Definition f_nzero : Z := 2 ^ 63.
Definition f_inf : Z := 9218868437227405312.
Definition f_nan : Z := 9221120237041090560.

Example flt_ordinary : fcmp_eval FLt f_one f_two = 1. Proof. vm_compute. reflexivity. Qed.
Example flt_negative : fcmp_eval FLt f_mone f_one = 1. Proof. vm_compute. reflexivity. Qed.
Example flt_not_equal : fcmp_eval FLt f_one f_one = 0. Proof. vm_compute. reflexivity. Qed.
Example feq_zeros : fcmp_eval FEq 0 f_nzero = 1. Proof. vm_compute. reflexivity. Qed.
Example feq_nan : fcmp_eval FEq f_nan f_nan = 0. Proof. vm_compute. reflexivity. Qed.
Example fle_nan : fcmp_eval FLe f_nan f_inf = 0. Proof. vm_compute. reflexivity. Qed.
Example flt_nan_right : fcmp_eval FLt f_inf f_nan = 0. Proof. vm_compute. reflexivity. Qed.
Example flt_nan_left : fcmp_eval FLt f_nan f_inf = 0. Proof. vm_compute. reflexivity. Qed.
Example flt_inf : fcmp_eval FLt f_two f_inf = 1. Proof. vm_compute. reflexivity. Qed.

Example ftoi_is_the_instruction : fun1_eval no_floats FToI f_two = 2. Proof. vm_compute. reflexivity. Qed.
Example ftoi_one : f_to_long f_one = 1. Proof. vm_compute. reflexivity. Qed.
Example ftoi_negative : f_to_long f_mone = -1. Proof. vm_compute. reflexivity. Qed.
Example ftoi_small : f_to_long 4602678819172646912 = 0. Proof. vm_compute. reflexivity. Qed.
Example ftoi_nan : f_to_long f_nan = 0. Proof. vm_compute. reflexivity. Qed.
Example ftoi_inf : f_to_long f_inf = 2 ^ 63 - 1. Proof. vm_compute. reflexivity. Qed.
Example ftoi_minus_inf : f_to_long (f_inf + 2 ^ 63) = - 2 ^ 63. Proof. vm_compute. reflexivity. Qed.

(* Checked arithmetic. top is -1, min64 is Undefined, and max64 the largest number. *)
Definition max64 : Z := min64 - 1.
Definition minus2 : Z := top - 1.
Definition half_down : Z := 2 ^ 64 - 2 ^ 62.
Definition checked_result (f : alu) (x y : Z) : Z := wrap (alu_eval f x y).

Example cadd_fits : checked_result Cadd 1 2 = 3. Proof. vm_compute. reflexivity. Qed.
Example cadd_negative : checked_result Cadd top top = minus2. Proof. vm_compute. reflexivity. Qed.
Example cadd_overflow : checked_result Cadd max64 1 = min64. Proof. vm_compute. reflexivity. Qed.
Example cadd_spreads_left : checked_result Cadd min64 1 = min64. Proof. vm_compute. reflexivity. Qed.
Example cadd_spreads_right : checked_result Cadd 1 min64 = min64. Proof. vm_compute. reflexivity. Qed.
Example cadd_landing : checked_result Cadd half_down half_down = min64. Proof. vm_compute. reflexivity. Qed.
Example cadd_opposite : checked_result Cadd max64 (2 ^ 64 - max64) = 0. Proof. vm_compute. reflexivity. Qed.
Example csub_fits : checked_result Csub 3 2 = 1. Proof. vm_compute. reflexivity. Qed.
Example csub_negative : checked_result Csub 2 3 = top. Proof. vm_compute. reflexivity. Qed.
Example csub_overflow : checked_result Csub max64 top = min64. Proof. vm_compute. reflexivity. Qed.
Example csub_spreads_left : checked_result Csub min64 0 = min64. Proof. vm_compute. reflexivity. Qed.
Example csub_spreads_right : checked_result Csub 0 min64 = min64. Proof. vm_compute. reflexivity. Qed.
Example cmul_fits : checked_result Cmul 3 4 = 12. Proof. vm_compute. reflexivity. Qed.
Example cmul_negative : checked_result Cmul top 5 = top - 4. Proof. vm_compute. reflexivity. Qed.
Example cmul_both_negative : checked_result Cmul top top = 1. Proof. vm_compute. reflexivity. Qed.
Example cmul_overflow : checked_result Cmul max64 2 = min64. Proof. vm_compute. reflexivity. Qed.
Example cmul_landing : checked_result Cmul (2 ^ 62) minus2 = min64. Proof. vm_compute. reflexivity. Qed.
Example cmul_low : checked_result Cmul max64 minus2 = min64. Proof. vm_compute. reflexivity. Qed.
Example cmul_spreads : checked_result Cmul min64 0 = min64. Proof. vm_compute. reflexivity. Qed.
Example cmul_spreads_right : checked_result Cmul 1 min64 = min64. Proof. vm_compute. reflexivity. Qed.
