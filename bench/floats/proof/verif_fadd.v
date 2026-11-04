Require Import VST.floyd.proofauto.
Require Import fadd.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(* The specification of one operation: the hardware's answer in CompCert's model, with any
   NaN replaced by one canonical NaN, decided from the bits. *)
Definition canon : int64 := Int64.repr 9221120237041090560.
Definition is_nan_bits (r : int64) : bool :=
  Int64.ltu (Int64.repr 9218868437227405312) (Int64.and r (Int64.repr 9223372036854775807)).
Definition canonical (r : int64) : int64 := if is_nan_bits r then canon else r.
Definition fadd_bits (x y : int64) : int64 :=
  canonical (Float.to_bits (Float.add (Float.of_bits x) (Float.of_bits y))).

Definition nf_fadd_spec :=
 DECLARE _nf_fadd
 WITH x : int64, y : int64
 PRE [ tulong, tulong ]
   PROP() PARAMS (Vlong x; Vlong y) SEP()
 POST [ tulong ]
   PROP() RETURN (Vlong (fadd_bits x y)) SEP().

Definition Gprog : funspecs := ltac:(with_library prog [nf_fadd_spec]).

Lemma body_nf_fadd : semax_body Vprog Gprog f_nf_fadd nf_fadd_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward. forward.
  forward_if.
  - forward. entailer!!.
    unfold fadd_bits, canonical, is_nan_bits.
    match goal with H : Int64.ltu _ _ = true |- _ => rewrite H; reflexivity end.
  - forward. unfold fadd_bits, canonical, is_nan_bits.
    match goal with H : Int64.ltu _ _ = false |- _ => rewrite H end.
    entailer!!.
Qed.
Print Assumptions body_nf_fadd.
