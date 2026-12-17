(* A worked example of the decrypting machine (reverseScript.sml): a two-instruction program whose region is real ChaCha20
   ciphertext, shown to run byte-identically to its plaintext twin.

   The program is  Li r0, 42 ; Halt r0  — it halts with 42. Both instructions sit in one region, so their eight-byte encodings
   are stored encrypted; demo_cipher is the plaintext XORed with the region's keystream, i.e. exactly what nfas writes. The
   theorems below evaluate: that encryption really changed the bytes, that the decrypting fetch recovers each instruction, and
   that the whole run reaches the same Halted 42 as the plaintext program — for any host, by the transparency theorem. *)
Theory reverseDemo
Ancestors
  arithmetic words rich_list list machine crypto reverse
Libs
  wordsLib

(* The plaintext code bytes: instruction 0 = Li r0 42 = (2,0,0,0,42), instruction 1 = Halt r0 = (1,0,0,0,0). *)
Definition demo_plain_def:
  demo_plain (j:num) : word8 =
    if j = 0 then 2w
    else if j = 4 then 42w
    else if j = 8 then 1w
    else 0w
End

(* One region covering both instructions, its key slot resolved to the RFC 8439 test key. *)
Definition demo_rv_def:
  demo_rv = <| regions := [<| r_start := 0 ; r_end := 2 ; r_slot := 0 |>] ; rkey := (\s. rfc_chacha_key) |>
End

(* The region encrypted: each byte XORed with its keystream byte, exactly ksbyte's convention. *)
Definition demo_cipher_def:
  demo_cipher (j:num) : word8 = demo_plain j ?? ksbyte demo_rv (j DIV 8) (j MOD 8)
End

Definition demo_prog_def:
  demo_prog = <| code_byte := demo_plain ; code_len := 2 ; mem_size := 0 ; granted := (K F) ; io_cap := 0 ; modules := 0w |>
End

Definition demo_state_def:
  demo_state = <| regs := (K 0w) ; mem := (K 0w) ; pc := 0 ; fuel := 10 ; stat := Running |>
End

(* 1. Encryption really changed the code: the stored opcode byte of instruction 0 is not the plaintext opcode. *)
Theorem demo_encrypted:
  demo_cipher 0 <> demo_plain 0
Proof
  EVAL_TAC
QED

(* 2. The decrypting fetch recovers each plaintext instruction from the ciphertext. *)
Theorem demo_fetch0:
  fetch2 demo_rv (demo_prog with code_byte := demo_cipher) 0 = fetch demo_prog 0
Proof
  EVAL_TAC
QED

Theorem demo_fetch1:
  fetch2 demo_rv (demo_prog with code_byte := demo_cipher) 1 = fetch demo_prog 1
Proof
  EVAL_TAC
QED

(* The cipher/plaintext XOR relation holds at every byte, because j DIV 8 and j MOD 8 recover the instruction index and offset.
   Stated with demo_prog.code_byte (the plaintext) to match run2_transparent's hypothesis exactly. *)
Theorem demo_cipher_rel:
  !i k. k < 8 ==> demo_cipher (i * 8 + k) = demo_prog.code_byte (i * 8 + k) ?? ksbyte demo_rv i k
Proof
  rpt strip_tac >>
  `(i * 8 + k) DIV 8 = i` by (irule arithmeticTheory.DIV_MULT >> simp[]) >>
  `(i * 8 + k) MOD 8 = k` by (irule arithmeticTheory.MOD_MULT >> simp[]) >>
  simp[demo_cipher_def, demo_prog_def]
QED

(* 3. The whole run is byte-identical to the plaintext twin, for every host and fuel. A direct instance of theorem 2. *)
Theorem demo_run_eq:
  run2 demo_rv fo host n (demo_prog with code_byte := demo_cipher) demo_state w = run fo host n demo_prog demo_state w
Proof
  irule run2_transparent >> rpt strip_tac >> irule demo_cipher_rel >> simp[]
QED

(* 4. The plaintext program halts with 42; by (3) the encrypted program does too. *)
Theorem demo_plain_halts:
  (FST (run fo host 2 demo_prog demo_state w)).stat = Halted 42w
Proof
  EVAL_TAC
QED

Theorem demo_cipher_halts:
  (FST (run2 demo_rv fo host 2 (demo_prog with code_byte := demo_cipher) demo_state w)).stat = Halted 42w
Proof
  simp[demo_run_eq, demo_plain_halts]
QED
