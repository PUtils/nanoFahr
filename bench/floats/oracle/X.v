From compcert Require Import Floats Integers.
From Stdlib Require Extraction ExtrOcamlBasic.
From Stdlib Require Import ZArith.
Definition canon : Z := 9221120237041090560.
Definition bin (f : float -> float -> float) (x y : Z) : Z :=
  let v := f (Float.of_bits (Int64.repr x)) (Float.of_bits (Int64.repr y)) in
  if Float.cmp Ceq v v then Int64.unsigned (Float.to_bits v) else canon.
Definition fadd := bin Float.add.
Definition fsub := bin Float.sub.
Definition fmul := bin Float.mul.
Definition fdiv := bin Float.div.
Definition fsqrt (x : Z) : Z :=
  let v := Float.sqrt (Float.of_bits (Int64.repr x)) in
  if Float.cmp Ceq v v then Int64.unsigned (Float.to_bits v) else canon.
Set Extraction AccessOpaque.
Extraction "x.ml" fadd fsub fmul fdiv fsqrt.
