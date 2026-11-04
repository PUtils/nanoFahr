(* IEEE 754 binary64 and binary32 as FloatOps, using CompCert's floats. This file is the only
   model file that imports them, because they rest on axioms. Nothing in the security theorems
   depends on it: those hold for any FloatOps.

   Hardware disagrees about NaN payloads, so any NaN result is replaced by one canonical NaN.
   The test is on the bits, as nf_vm.c does it. *)

From compcert Require Import Floats Integers.
From Stdlib Require Import ZArith.
From NanoFahr Require Import Step.

Definition canon64 (r : int64) : int64 :=
  if Int64.ltu (Int64.repr 9218868437227405312) (Int64.and r (Int64.repr 9223372036854775807))
  then Int64.repr 9221120237041090560 else r.

Definition canon32 (r : int) : int :=
  if Int.ltu (Int.repr 2139095040) (Int.and r (Int.repr 2147483647))
  then Int.repr 2143289344 else r.

Definition bits64 (f : float) : Z := Int64.unsigned (canon64 (Float.to_bits f)).
Definition of64 (x : Z) : float := Float.of_bits (Int64.repr x).

Definition ops : FloatOps :=
  mkFloatOps
    (fun x y => bits64 (Float.add (of64 x) (of64 y)))
    (fun x y => bits64 (Float.sub (of64 x) (of64 y)))
    (fun x y => bits64 (Float.mul (of64 x) (of64 y)))
    (fun x y => bits64 (Float.div (of64 x) (of64 y)))
    (fun x => bits64 (Float.sqrt (of64 x)))
    (fun x => bits64 (Float.of_long (Int64.repr x)))
    (fun x => Int.unsigned (canon32 (Float32.to_bits (Float.to_single (of64 x)))))
    (fun x => bits64 (Float.of_single (Float32.of_bits (Int.repr x)))).

(* No float instruction leaves a NaN other than the canonical one. *)
Theorem canon64_nan : forall r,
  Int64.ltu (Int64.repr 9218868437227405312)
            (Int64.and (canon64 r) (Int64.repr 9223372036854775807)) = true ->
  canon64 r = Int64.repr 9221120237041090560.
Proof.
  intros r H. unfold canon64 in *.
  destruct (Int64.ltu _ (Int64.and r _)) eqn:E; [reflexivity|].
  rewrite E in H. discriminate H.
Qed.

Theorem canon32_nan : forall r,
  Int.ltu (Int.repr 2139095040) (Int.and (canon32 r) (Int.repr 2147483647)) = true ->
  canon32 r = Int.repr 2143289344.
Proof.
  intros r H. unfold canon32 in *.
  destruct (Int.ltu _ (Int.and r _)) eqn:E; [reflexivity|].
  rewrite E in H. discriminate H.
Qed.
