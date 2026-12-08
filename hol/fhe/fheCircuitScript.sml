(* The FHE circuit language and its plaintext semantics (docs/design/homomorphic.md, stage 1).

   A homomorphic backend lowers the secret operations of a nanoFahr program to a circuit over ciphertexts. This theory defines that
   circuit's *plaintext meaning*: what each ciphertext would decrypt to, and a static bound on it. It says nothing yet about noise or
   about the cryptography; it is the layer the later "the circuit computes the program" theorem (stage 4) rests on, in the same way
   the translator's proofs rest on NTL.

   A circuit is a list of gates. Gate i names a ciphertext handle, handle i, and refers to earlier handles by their index. A handle
   carries a 64-bit value (what it decrypts to) and a bound: a number the value's w2n is proved to stay strictly below. The bound is
   the static range accounting frc's proved ranges feed, and it is what a later noise plan is computed from.

   Gates, for this first slice:
     - GInput k b      an encrypted input: slot k of the inputs, declared to decrypt below b.
     - GConst c        a public constant.
     - GAdd a b        a + b, as the machine's wrapping add.
     - GMulConst c a   a public constant times a handle (a plaintext-ciphertext multiply).
     - GPbs f a ob     a programmable bootstrap: the lookup table f applied to handle a, declared to land below ob.
     - GSelect c a b   an oblivious branch: a if handle c is non-zero, else b.
     - GBin g a b ob   a binary op g on two handles, declared to land below ob. This is the gate the subtraction and the
                       bitwise ALU ops lower to (stage 2): their result's range is not a simple function of the operands'
                       ranges, so, as with a PBS, the declared output bound is a proof obligation a checker discharges from
                       frc's proved ranges. fheLowerScript proves the word facts (w2n (x && y) <= w2n x, etc.) that make the
                       obligation decidable for and/or/xor/sub.

   The result proved here, eval_in_bounds: for a well-formed circuit (handle indices in range, every input within its declared
   bound, every PBS table respecting its declared output bound on its input's bound), every handle's value stays below its bound.
   That is soundness of the bound accounting: the static ranges over-approximate every value, for every input. *)

Theory fheCircuit
Ancestors
  words arithmetic list
Libs
  wordsLib

(* ---- Syntax ---- *)

Datatype:
  gate = GInput num num                 (* input slot, declared bound *)
       | GConst word64
       | GAdd num num
       | GMulConst word64 num           (* public constant, handle *)
       | GPbs (word64 -> word64) num num (* table, handle, declared output bound *)
       | GSelect num num num            (* condition handle, then handle, else handle *)
       | GBin (word64 -> word64 -> word64) num num num (* binary op, two handles, declared output bound *)
End

(* An environment is the handles computed so far, each a (value, bound) pair. *)
Type env = “:(word64 # num) list”

(* ---- Plaintext semantics ---- *)

Definition gate_val_def:
  gate_val (inp:num -> word64) (env:env) g =
    case g of
    | GInput k b      => inp k
    | GConst c        => c
    | GAdd a b        => FST (EL a env) + FST (EL b env)
    | GMulConst c a   => c * FST (EL a env)
    | GPbs f a ob     => f (FST (EL a env))
    | GSelect c a b   => if FST (EL c env) <> 0w then FST (EL a env) else FST (EL b env)
    | GBin g a b ob   => g (FST (EL a env)) (FST (EL b env))
End

(* The bound depends only on the bounds already computed, never on the inputs. Each is an *exclusive* upper bound (the value is
   proved strictly below it), capped at dimword, which every 64-bit value is below. For a constant times a handle the exclusive
   bound is w2n c * (its input's bound less one) + 1, written here as w2n c * SND ... + 1 with the understanding that a handle's
   bound is itself exclusive; the + 1 keeps it correct when the constant is zero. *)
Definition gate_bound_def:
  gate_bound (env:env) g =
    case g of
    | GInput k b      => b
    | GConst c        => w2n c + 1
    | GAdd a b        => (let s = SND (EL a env) + SND (EL b env) in
                            if s <= dimword (:64) then s else dimword (:64))
    | GMulConst c a   => (let s = w2n c * SND (EL a env) + 1 in
                            if s <= dimword (:64) then s else dimword (:64))
    | GPbs f a ob     => ob
    | GSelect c a b   => MAX (SND (EL a env)) (SND (EL b env))
    | GBin g a b ob   => ob
End

Definition step_def:
  step inp (env:env) g = env ++ [(gate_val inp env g, gate_bound env g)]
End

Definition run_def:
  run inp (env:env) [] = env /\
  run inp (env:env) (g::gs) = run inp (step inp env g) gs
End

(* The plaintext result of a whole circuit: the handle values, in order. *)
Definition eval_def:
  eval inp prog = MAP FST (run inp [] prog)
End

(* ---- Well-formedness ---- *)

(* A gate is well formed in env (and under inp) when its handle references are in range, each input meets its declared bound, and
   each PBS table maps its input's bound into its declared output bound. The PBS condition is exactly "the declared range of the
   lookup's result is respected", which a later checker verifies per table. *)
Definition ok_gate_def:
  ok_gate inp (env:env) g =
    case g of
    | GInput k b      => w2n (inp k) < b
    | GConst c        => T
    | GAdd a b        => a < LENGTH env /\ b < LENGTH env
    | GMulConst c a   => a < LENGTH env
    | GPbs f a ob     => a < LENGTH env /\ (!x. w2n x < SND (EL a env) ==> w2n (f x) < ob)
    | GSelect c a b   => c < LENGTH env /\ a < LENGTH env /\ b < LENGTH env
    | GBin g a b ob   => a < LENGTH env /\ b < LENGTH env /\
                         (!x y. w2n x < SND (EL a env) /\ w2n y < SND (EL b env) ==> w2n (g x y) < ob)
End

Definition ok_prog_def:
  ok_prog inp (env:env) [] = T /\
  ok_prog inp (env:env) (g::gs) = (ok_gate inp env g /\ ok_prog inp (step inp env g) gs)
End

(* The invariant: every handle computed so far holds a value below its bound. *)
Definition bounded_def:
  bounded (p:word64 # num) = (w2n (FST p) < SND p)
End

Definition inv_def:
  inv (env:env) = EVERY bounded env
End

(* ---- Word helpers ---- *)

Theorem w2n_add_mod:
  !x y:word64. w2n (x + y) = (w2n x + w2n y) MOD dimword (:64)
Proof
  rpt strip_tac
  \\ ‘x + y = n2w (w2n x + w2n y)’ by metis_tac [word_add_n2w, n2w_w2n]
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ rewrite_tac [w2n_n2w]
QED

Theorem w2n_mul_mod:
  !x y:word64. w2n (x * y) = (w2n x * w2n y) MOD dimword (:64)
Proof
  rpt strip_tac
  \\ ‘x * y = n2w (w2n x * w2n y)’ by metis_tac [word_mul_n2w, n2w_w2n]
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ rewrite_tac [w2n_n2w]
QED

(* A referenced handle, in a env that satisfies the invariant, holds a value below its bound. *)
Theorem inv_el:
  !env n. inv env /\ n < LENGTH env ==> w2n (FST (EL n env)) < SND (EL n env)
Proof
  rw [inv_def] \\ gs [EVERY_EL, bounded_def]
QED

(* The machine's wrapping add and multiply can only shrink w2n (MOD never grows it), so the plaintext
   sum and product over-approximate the wrapped values. *)
Theorem w2n_add_le:
  !x y:word64. w2n (x + y) <= w2n x + w2n y
Proof
  rw [w2n_add_mod] \\ irule MOD_LESS_EQ \\ fs [ZERO_LT_dimword]
QED

Theorem w2n_mul_le:
  !x y:word64. w2n (x * y) <= w2n x * w2n y
Proof
  rw [w2n_mul_mod] \\ irule MOD_LESS_EQ \\ fs [ZERO_LT_dimword]
QED

(* dimword (:64) as its numeral, so a capped bound's else-branch closes against w2n's range. *)
Theorem w2n_lt64:
  !w:word64. w2n w < 18446744073709551616
Proof
  gen_tac \\ assume_tac (Q.SPEC ‘w’ (INST_TYPE [alpha |-> “:64”] w2n_lt)) \\ fs []
QED

(* ---- Soundness of bound accounting ---- *)

(* The value a well-formed gate produces is below the bound it produces, given the invariant holds of env. *)
Theorem step_preserves_inv:
  !inp env g. inv env /\ ok_gate inp env g ==> inv (step inp env g)
Proof
  rpt strip_tac
  \\ simp [step_def, inv_def, EVERY_APPEND]
  \\ conj_tac >- fs [inv_def]
  \\ Cases_on ‘g’
  \\ fs [ok_gate_def, gate_val_def, gate_bound_def]
  (* Seven goals, one per constructor, in datatype order. The gate constructors no longer appear in
     the goals, so they are discharged positionally rather than by pattern. *)
  >| [
    (* GInput: the declared bound is met by hypothesis. *)
    fs [bounded_def],
    (* GConst: a constant is below its own value plus one. *)
    fs [bounded_def],
    (* GAdd: the wrapped sum is at most the plaintext sum, which is below the summed bounds. *)
    (‘w2n (FST (EL n env)) < SND (EL n env)’ by (irule inv_el \\ fs [])
     \\ ‘w2n (FST (EL n0 env)) < SND (EL n0 env)’ by (irule inv_el \\ fs [])
     \\ ‘w2n (FST (EL n env) + FST (EL n0 env)) <= w2n (FST (EL n env)) + w2n (FST (EL n0 env))’
          by (irule w2n_add_le)
     \\ simp [bounded_def] \\ IF_CASES_TAC >| [ decide_tac, fs [w2n_lt64] ]),
    (* GMulConst: the wrapped product is at most the constant times the handle's bound.
       The commuted form of that bound (as fs leaves it) is supplied as an equation, rather
       than rewriting with MULT_COMM, which loops. *)
    (‘w2n (FST (EL n env)) < SND (EL n env)’ by (irule inv_el \\ fs [])
     \\ ‘w2n (c * FST (EL n env)) <= w2n c * SND (EL n env)’ by
          (‘w2n (c * FST (EL n env)) <= w2n c * w2n (FST (EL n env))’ by (irule w2n_mul_le)
           \\ ‘w2n c * w2n (FST (EL n env)) <= w2n c * SND (EL n env)’ by (irule LESS_MONO_MULT2 \\ fs [])
           \\ decide_tac)
     \\ ‘w2n c * SND (EL n env) = SND (EL n env) * w2n c’ by (MATCH_ACCEPT_TAC MULT_COMM)
     \\ simp [bounded_def] \\ IF_CASES_TAC >| [ decide_tac, fs [w2n_lt64] ]),
    (* GPbs: the table respects its declared output bound on this handle's range. *)
    (‘w2n (FST (EL n env)) < SND (EL n env)’ by (irule inv_el \\ fs [])
     \\ ‘w2n (f (FST (EL n env))) < n0’ by (first_x_assum irule \\ fs [])
     \\ fs [bounded_def]),
    (* GSelect: either branch is below the max of the two bounds. *)
    (‘w2n (FST (EL n0 env)) < SND (EL n0 env)’ by (irule inv_el \\ fs [])
     \\ ‘w2n (FST (EL n1 env)) < SND (EL n1 env)’ by (irule inv_el \\ fs [])
     \\ rw [bounded_def] \\ fs [MAX_DEF] \\ rw [] \\ decide_tac),
    (* GBin: the declared output bound holds of the result on the operands' ranges (discharged
       name-agnostically: the only universally-quantified assumption is the gate's obligation). *)
    (simp [bounded_def] \\ first_x_assum irule \\ conj_tac \\ irule inv_el \\ fs [])
  ]
QED

Theorem run_preserves_inv:
  !prog inp env. inv env /\ ok_prog inp env prog ==> inv (run inp env prog)
Proof
  Induct \\ rw [run_def, ok_prog_def]
  \\ metis_tac [step_preserves_inv]
QED

(* The headline: in a well-formed circuit, every handle value stays below its bound. *)
Theorem eval_in_bounds:
  !prog inp. ok_prog inp [] prog ==> inv (run inp [] prog)
Proof
  rw [] \\ irule run_preserves_inv \\ rw [inv_def]
QED

(* A convenient restatement by index. *)
Theorem eval_in_bounds_el:
  !prog inp i.
    ok_prog inp [] prog /\ i < LENGTH (run inp [] prog) ==>
    w2n (FST (EL i (run inp [] prog))) < SND (EL i (run inp [] prog))
Proof
  metis_tac [eval_in_bounds, inv_el]
QED
