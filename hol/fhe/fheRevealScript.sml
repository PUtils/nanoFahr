(* Stage 6 of docs/design/homomorphic.md: the revealing decrypter, and a protected region that runs and reveals one result end to
   end.

   The design's rule (piece 4 of the layered protection) is that the only thing on the run-time machine that turns a ciphertext back
   into plaintext is one small decrypter, and a protected region reveals exactly one result through it. Everything around it holds
   only ciphertexts, so an attacker who owns the machine and single-steps it sees no key and no intermediate plaintext -- only the one
   revealed result, which is what they would have seen anyway.

   This theory is the end-to-end functional statement of that, over the straight-line ALU fragment of stages 4 and 5. In the host's
   plaintext model a ciphertext handle is a (value, bound) pair and the decrypter is the projection to the value: the plaintext the
   handle decrypts to. That the real ciphertext decrypts to this value is exactly "the noise is under the threshold at the output",
   which stage 5 (fheNoise.noise_plan_sound) establishes for a checked plan; that the decrypter itself cannot be subverted to leak the
   key or more than its one result is reverse{}'s hardening, assumed in TRUST.md and not proved here.

   reveal_correct and reveal_end_to_end: lower an oblivious ALU region to a circuit (stage 4's lower_block), run it on encrypted
   inputs under the plaintext model (fheCircuit's run), and reveal the handle the output register maps to; the revealed value is
   exactly the output register the original NTL program computes (nops_eval). So the protected region computes the program, and the
   decrypter reveals that one result -- end to end, from NTL through the lowered encrypted run to the plaintext out. *)

Theory fheReveal
Ancestors
  fheHost fheCircuit ntl machine words arithmetic list
Libs
  wordsLib

(* ---- The decrypter ---- *)

(* In the plaintext model a ciphertext handle carries the value it decrypts to (its FST) and a static bound (its SND). Encryption
   lifts a value to such a handle; the decrypter projects it back. The decrypter is a left inverse of encryption -- the one place a
   ciphertext becomes plaintext. The real decrypter needs the secret key and the handle's noise under the threshold; both sit outside
   this plaintext model (the key in reverse{}'s hardening, the threshold in stage 5's noise plan). *)
Definition decrypt_def:
  decrypt (h:word64 # num) = FST h
End

Definition encrypt_def:
  encrypt (v:word64) (b:num) = (v, b)
End

Theorem decrypt_encrypt:
  !v b. decrypt (encrypt v b) = v
Proof
  rw [decrypt_def, encrypt_def]
QED

(* Revealing one result: decrypt the handle at index h of the run's handle environment. This is the whole of the machine's plaintext
   surface -- a protected region calls it once, on the output register's handle. *)
Definition reveal_def:
  reveal (env:env) h = decrypt (EL h env)
End

(* ---- The protected region reveals the program's result ---- *)

(* For an oblivious ALU region whose inputs are encrypted into an env that agrees with the register file, revealing the handle the
   output register maps to, after running the lowered circuit on those inputs, gives exactly the value the register holds after the
   block under the machine's own semantics. *)
Theorem reveal_correct:
  !ops cert rmap env regs inp rout.
    EVERY is_nalu ops /\ agree rmap env regs ==>
    reveal (run inp env (FST (lower_block cert rmap (LENGTH env) ops)))
           (SND (lower_block cert rmap (LENGTH env) ops) rout)
    = alu_block ops regs rout
Proof
  rpt strip_tac
  \\ ‘agree (SND (lower_block cert rmap (LENGTH env) ops))
            (run inp env (FST (lower_block cert rmap (LENGTH env) ops)))
            (alu_block ops regs)’ by (irule lower_correct \\ fs [])
  \\ fs [agree_def, reveal_def, decrypt_def]
QED

(* End to end: the original NTL program (nops_eval) runs the block without stopping, and the single result the decrypter reveals from
   the lowered encrypted run equals the output register of that original run. This is "a protected region runs and reveals one result
   end to end": from the NTL semantics, through the lowering and the plaintext-model run of the circuit, to the one plaintext out. *)
Theorem reveal_end_to_end:
  !ops cert rmap env inp rout fo host p s w.
    EVERY is_nalu ops /\ agree rmap env s.regs ==>
    ?s'. nops_eval fo host p ops s w = (INL s', w) /\
         reveal (run inp env (FST (lower_block cert rmap (LENGTH env) ops)))
                (SND (lower_block cert rmap (LENGTH env) ops) rout)
         = s'.regs rout
Proof
  rpt strip_tac
  \\ qexists_tac ‘s with regs := alu_block ops s.regs’
  \\ conj_tac
  >- simp [nops_eval_alu]
  \\ simp []
  \\ irule reveal_correct \\ fs []
QED
