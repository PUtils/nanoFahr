(* Stage 8 of docs/design/homomorphic.md (SPEED), lever 2: lookup fusion.

   A programmable bootstrap resets noise and applies any table (a lookup) to its input, at the cost of one bootstrap. When a
   narrow value (<= 4 bits, so any function of it is one PBS) is run through a chain of lookups -- g after f after the handle --
   a naive lowering spends one bootstrap per lookup. But g . f is itself a single table, so the whole chain can be one
   bootstrap. On the 1772-PBS multiply (hol/fhe/host/RESULTS.md) this is what collapses the digit-lookup chains.

   Per the settled decision 7, fusion is a conservative, semantics-preserving extension of the scalar circuit, added as a
   lemma over fheCircuit's existing GPbs gate (no datatype change). A lookup is GPbs table handle out-bound; fusing two
   lookups on the same value into one replaces GPbs g (GPbs f a) by GPbs (g o f) a. Proved here:

   - fuse_two_pbs: the value of the second lookup, reading the first lookup's output handle, equals the value of the single
     fused lookup GPbs (g o f) a -- fusion computes the same plaintext.
   - fuse_ok: the fused gate is well formed exactly when g . f respects the declared output bound on the input's range, the
     same obligation fheCircuit's checker already discharges per table.
   - fuse_pbs_count / fuse_noise: the fused gate is ONE bootstrap where the chain was two (the measured win on the bootstrap
     count), and like any bootstrap it resets the noise to fresh. Noise stays per-ciphertext, as decision 7 keeps it.
   - fuse_oblivious: obliviousness preserved -- the op-trace of a circuit with a fused lookup is a function of the public
     program only (an instance of fheHost's lower_oblivious).

   As with lever 1 (fheCarry), lifting this local gate-level equivalence through a whole circuit's handle renumbering (a
   lookup chain removed shortens the handle list) is the register-bookkeeping step that follows; the value content is here. *)

Theory fheFuse
Ancestors
  fheCarry fheHost fheNoise fheCircuit words arithmetic list
Libs
  wordsLib

(* ---- Fusing two lookups on the same value into one ---- *)

(* The second lookup reads the first's output handle (index LENGTH env, appended by the first). Its value is g (f x), which
   is exactly the value of the single fused lookup GPbs (g o f) a on the same input handle a. Fusion preserves the plaintext. *)
Theorem fuse_two_pbs:
  !inp env a f g ob1 ob2 ob.
    gate_val inp (run inp env [GPbs f a ob1]) (GPbs g (LENGTH env) ob2) =
    gate_val inp env (GPbs (g o f) a ob)
Proof
  rw [fheCircuitTheory.run_def, fheCircuitTheory.step_def, fheCircuitTheory.gate_val_def,
      EL_APPEND_EQN, combinTheory.o_THM]
QED

(* The fused gate is well formed exactly when the composed table respects the declared output bound on the input's range. *)
Theorem fuse_ok:
  !inp env a f g ob.
    a < LENGTH env /\ (!x. w2n x < SND (EL a env) ==> w2n (g (f x)) < ob) ==>
    ok_gate inp env (GPbs (g o f) a ob)
Proof
  rw [fheCircuitTheory.ok_gate_def, combinTheory.o_THM] \\ fs []
QED

(* One bootstrap in place of two: the measured win on the bootstrap count. *)
Theorem fuse_pbs_count:
  !f g a i ob ob1 ob2.
    pbs_count [GPbs (g o f) a ob] = 1 /\
    pbs_count [GPbs f a ob1; GPbs g i ob2] = 2
Proof
  rw [fheNoiseTheory.pbs_count_def, fheNoiseTheory.is_boot_def]
QED

(* The fused lookup resets the noise to fresh, as any bootstrap does. *)
Theorem fuse_noise:
  !p nenv f g a ob. ngate p nenv (GPbs (g o f) a ob) = p.fresh
Proof
  rw [fheNoiseTheory.ngate_def]
QED

(* Obliviousness preserved: the op-trace of a circuit with a fused lookup is a function of the public program only. *)
Theorem fuse_oblivious:
  !prog f g a ob inp1 env1 inp2 env2.
    run_trace inp1 env1 (prog ++ [GPbs (g o f) a ob]) =
    run_trace inp2 env2 (prog ++ [GPbs (g o f) a ob])
Proof
  rw [fheHostTheory.run_trace_const]
QED
