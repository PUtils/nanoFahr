(* The version-2 "decrypting machine" for reverse{} (docs/design/reverse-runtime.md).

   reverse(key){} ships a block's instructions encrypted; the machine decrypts one instruction at fetch, into the decode
   locals, and never writes the plaintext back. This theory adds that decrypting fetch ON TOP OF machineScript's step, as a
   separate layer, so machineScript's `prog`, `fetch`, `step` and every proof over them are untouched: a plain program (no
   regions) is this machine with an empty region list, and then this machine IS machineScript's machine, instruction for
   instruction (theorem 1 below). The region bytes are ChaCha20 ciphertext (cryptoScript); decryption is XOR with the same
   keystream nfas encrypted with, so it undoes encryption exactly (theorem 2). Keys here are already resolved to ChaCha20 key
   words — for a literal provider that is just the 32 key bytes read little-endian; other providers and the Poly1305 tag check
   (status 10) live in the loader, and their soundness theorem is later work.

   Keys do not change at run time in this layer (the `from` provider and `instkey` are a later PR), so the region/key data is a
   fixed `reverse` value threaded beside the program, not part of the mutable state. *)
Theory reverse
Ancestors
  arithmetic words rich_list list machine crypto
Libs
  wordsLib

(* ---- The region layer ---- *)

(* A region covers the instructions [r_start, r_end) (pcs) and names the key slot that decrypts it. Regions are sorted by
   r_start and do not overlap; the loader enforces that, and this layer needs only that at most one region holds any pc. *)
Datatype: region = <| r_start : num ; r_end : num ; r_slot : num |>
End

(* The reverse configuration: the region table, and each slot resolved to ChaCha20 key words (eight word32, the 32 key bytes
   read little-endian). *)
Datatype: reverse = <| regions : region list ; rkey : num -> word32 list |>
End

(* The region holding instruction i, with its index in the table (the ChaCha20 nonce), or NONE. INDEX_FIND returns the first
   match; as regions do not overlap, that is the only match. *)
Definition region_at_def:
  region_at (rv:reverse) (i:num) = INDEX_FIND 0 (\r. r.r_start <= i /\ i < r.r_end) rv.regions
End

(* The eight keystream bytes for instruction i of a region whose key words are kw, table index idx, first pc st. The byte
   position is a pure function of the pc: block counter (i-st) DIV 8, offset ((i-st) MOD 8) * 8 — exactly what nfas encrypts
   with, and what lets a jump into the middle of a region decrypt with no state from earlier instructions. The nonce is the
   table index in the first of ChaCha20's three nonce words, the other two zero. *)
Definition rev_ks_def:
  rev_ks (kw:word32 list) (idx:num) (st:num) (i:num) : word8 list =
    let j = i - st ;
        ks = chacha_keystream kw (n2w (j DIV 8)) [n2w idx; 0w; 0w]
    in TAKE 8 (DROP ((j MOD 8) * 8) ks)
End

(* Byte k of instruction i's keystream: zero outside every region, so XOR with it is the identity there. *)
Definition ksbyte_def:
  ksbyte (rv:reverse) (i:num) (k:num) : word8 =
    case region_at rv i of
      NONE => 0w
    | SOME (idx, r) => EL k (rev_ks (rv.rkey r.r_slot) idx r.r_start i)
End

(* The decrypting fetch: machineScript's fetch, but each of the eight bytes is XORed with its keystream byte before decode.
   The plaintext lives only in the decoded instruction this returns; nothing writes it back to p.code_byte. *)
Definition fetch2_def:
  fetch2 (rv:reverse) p (i:num) =
    let b k = p.code_byte (i * 8 + k) ?? ksbyte rv i k in
    if module_on p.modules (w2n (b 0))
    then decode (w2n (b 0)) (w2n (b 1)) (w2n (b 2)) (w2n (b 3)) (imm_of_bytes (b 4) (b 5) (b 6) (b 7))
    else NONE
End

(* One step and a run of the version-2 machine: machineScript's step with fetch replaced by fetch2. step_cost is unchanged —
   it is identically 1 while opcode_cost is uniform (step_cost_one below), so decoding ciphertext for the cost does not matter;
   the real decode, the one that decides the step, is fetch2's. *)
Definition step2_def:
  step2 rv fo host p s (w:'w) =
    if s.stat <> Running then (s, w)
    else if s.fuel < step_cost p s.pc then (s with stat := OutOfFuel, w)
    else
      let s1 = s with fuel := s.fuel - step_cost p s.pc in
      if ~(s.pc < p.code_len) then (s1 with stat := Trapped BadPc, w)
      else case fetch2 rv p s.pc of
           | NONE => (s1 with stat := Trapped Illegal, w)
           | SOME i => exec fo host p s1 w i
End

Definition run2_def:
  run2 rv fo host 0 p s (w:'w) = (s, w) /\
  run2 rv fo host (SUC n) p s w = let (s', w') = step2 rv fo host p s w in run2 rv fo host n p s' w'
End

(* ---- Theorem 1: a plain program is untouched ---- *)
(* With no regions, every keystream byte is zero, so fetch2 = fetch and the version-2 machine is machineScript's machine.
   This is why the change is additive: every existing proof is about the machine with no regions. *)

Theorem region_at_nil[simp]:
  rv.regions = [] ==> region_at rv i = NONE
Proof
  simp[region_at_def, INDEX_FIND_def]
QED

Theorem ksbyte_nil[simp]:
  rv.regions = [] ==> ksbyte rv i k = 0w
Proof
  simp[ksbyte_def]
QED

Theorem fetch2_nil:
  rv.regions = [] ==> fetch2 rv p i = fetch p i
Proof
  simp[fetch2_def, fetch_def]
QED

Theorem step2_nil:
  rv.regions = [] ==> step2 rv fo host p s w = step fo host p s w
Proof
  simp[step2_def, step_def, fetch2_nil]
QED

Theorem run2_nil:
  rv.regions = [] ==> run2 rv fo host n p s w = run fo host n p s w
Proof
  strip_tac >>
  map_every qid_spec_tac [`w`, `s`] >>
  Induct_on `n` >>
  asm_simp_tac std_ss [run2_def, run_def, step2_nil] >>
  rpt gen_tac >>
  pairarg_tac >>
  asm_simp_tac std_ss []
QED

(* ---- Theorem 2: decryption is transparent ---- *)
(* If p2 is p with its code XORed by the region keystream (i.e. nfas's encryption), the version-2 machine on p2 takes exactly
   the steps machineScript's machine takes on the plaintext p: same registers, memory, status, output, for every fuel n and any
   key (the key is a free variable of rv). XOR is its own inverse, so fetch2 on the ciphertext recovers the plaintext decode. *)

(* step_cost is identically 1: opcode_cost is uniform, so the cost never depends on which instruction is decoded. *)
Theorem step_cost_one[local]:
  step_cost p i = 1
Proof
  rw[step_cost_def] >> rpt CASE_TAC >> simp[cost_def, opcode_cost_def]
QED

(* exec reads the program only through code_len, mem_size, granted and io_cap — never code_byte or modules — so changing the
   code bytes does not change exec. *)
Theorem exec_code_byte[local]:
  exec fo host (p with code_byte := cb) s w i = exec fo host p s w i
Proof
  Cases_on `i` >>
  simp[exec_def, goto_def, in_bounds_def, set_reg_def] >>
  rpt (CASE_TAC >> simp[goto_def, in_bounds_def, set_reg_def])
QED

(* The XOR involution, byte level. *)
Theorem xor_cancel[local]:
  (x ?? y) ?? y = (x:word8)
Proof
  simp[WORD_XOR_ASSOC, WORD_XOR_CLAUSES]
QED

Theorem fetch2_transparent:
  (!i k. k < 8 ==> cb2 (i * 8 + k) = p.code_byte (i * 8 + k) ?? ksbyte rv i k)
  ==> fetch2 rv (p with code_byte := cb2) i = fetch p i
Proof
  strip_tac >>
  `!k. k < 8 ==> cb2 (i * 8 + k) ?? ksbyte rv i k = p.code_byte (i * 8 + k)`
    by (rpt strip_tac >> first_x_assum (qspecl_then [`i`, `k`] mp_tac) >> simp[xor_cancel]) >>
  simp[fetch2_def, fetch_def] >>
  pop_assum (fn th => simp[SIMP_RULE arith_ss [] (Q.SPEC `0` th),
                           SIMP_RULE arith_ss [] (Q.SPEC `1` th),
                           SIMP_RULE arith_ss [] (Q.SPEC `2` th),
                           SIMP_RULE arith_ss [] (Q.SPEC `3` th),
                           SIMP_RULE arith_ss [] (Q.SPEC `4` th),
                           SIMP_RULE arith_ss [] (Q.SPEC `5` th),
                           SIMP_RULE arith_ss [] (Q.SPEC `6` th),
                           SIMP_RULE arith_ss [] (Q.SPEC `7` th)])
QED

Theorem step2_transparent:
  (!i k. k < 8 ==> cb2 (i * 8 + k) = p.code_byte (i * 8 + k) ?? ksbyte rv i k)
  ==> step2 rv fo host (p with code_byte := cb2) s w = step fo host p s w
Proof
  strip_tac >>
  simp[step2_def, step_def, step_cost_one, fetch2_transparent] >>
  rpt (CASE_TAC >> simp[]) >>
  simp[exec_code_byte]
QED

Theorem run2_transparent:
  (!i k. k < 8 ==> cb2 (i * 8 + k) = p.code_byte (i * 8 + k) ?? ksbyte rv i k)
  ==> run2 rv fo host n (p with code_byte := cb2) s w = run fo host n p s w
Proof
  strip_tac >>
  map_every qid_spec_tac [`w`, `s`] >>
  Induct_on `n` >>
  asm_simp_tac std_ss [run2_def, run_def] >>
  rpt gen_tac >>
  asm_simp_tac std_ss [step2_transparent] >>
  pairarg_tac >>
  asm_simp_tac std_ss []
QED

(* nfas's encryption as a function: each code byte XORed with its region keystream byte, zero outside every region. This is
   exactly the ciphertext nfas writes, and - since XOR is its own inverse - also the decryption the version-2 fetch applies. *)
Definition rev_enc_def:
  rev_enc rv p = p with code_byte := (\j. p.code_byte j ?? ksbyte rv (j DIV 8) (j MOD 8))
End

(* Theorem 2, in the doc's exact form: for every key (rv, hence rv.rkey, is a free variable), running the version-2 machine on
   the encryption of a plain program takes exactly the steps machineScript's machine takes on the plaintext - same registers,
   memory, status and output, for every fuel n and host. Decrypt undoes encrypt. A direct instance of run2_transparent. *)
Theorem reverse_transparent:
  run2 rv fo host n (rev_enc rv p) s w = run fo host n p s w
Proof
  simp[rev_enc_def] >>
  irule run2_transparent >>
  rpt strip_tac >>
  `(i * 8 + k) DIV 8 = i` by (irule arithmeticTheory.DIV_MULT >> simp[]) >>
  `(i * 8 + k) MOD 8 = k` by (irule arithmeticTheory.MOD_MULT >> simp[]) >>
  simp[]
QED

(* ---- Theorem 3: one instruction's plaintext ---- *)
(* The region's plaintext is never in the machine's state; it exists only as the instruction fetch2 returns. Three facts:
   every running code byte is ciphertext (plaintext XORed with its keystream byte - the identity outside a region, where the
   keystream is zero); the state after any number of steps is byte-identical to the plaintext machine's, so it carries no
   decrypted code; and the fetch of an encrypted instruction is exactly the plaintext decode, which exec consumes and stores
   nowhere. The code lives in the immutable p.code_byte and exec never reads it (exec_code_byte), so nothing writes plaintext
   back. *)
Theorem reverse_plaintext_ephemeral:
  ((rev_enc rv p).code_byte j = p.code_byte j ?? ksbyte rv (j DIV 8) (j MOD 8)) /\
  (FST (run2 rv fo host n (rev_enc rv p) s w) = FST (run fo host n p s w)) /\
  (fetch2 rv (rev_enc rv p) pc = fetch p pc)
Proof
  rpt conj_tac
  >- simp[rev_enc_def]
  >- simp[reverse_transparent]
  >- (simp[rev_enc_def] >>
      irule fetch2_transparent >>
      rpt strip_tac >>
      `(i * 8 + k) DIV 8 = i` by (irule arithmeticTheory.DIV_MULT >> simp[]) >>
      `(i * 8 + k) MOD 8 = k` by (irule arithmeticTheory.MOD_MULT >> simp[]) >>
      simp[])
QED

(* ---- Theorem 4: the tag is sound (the reverse-level guard, option B) ---- *)
(* Each region carries a 16-byte Poly1305 tag over its ciphertext under its key (the file holds it; here it is supplied as a
   function from region index to the stored tag, the way the loader reads it). The one-time Poly1305 key is the first 32 bytes
   of the ChaCha20 block at the reserved counter 0xFFFFFFFF, nonce = the region index - the settled cipher convention, disjoint
   from the keystream that encrypts the instructions. The runner checks the tag when the key is installed; a region whose
   recomputed tag does not match the stored one is refused, and none of its instructions runs.

   This is modelled at the reverse level, with no change to machineScript's locked trap set: a guarded step diverts (the refused
   status) the moment the pc sits in a region whose tag does not check out, before any exec. What is proved here is the
   control-flow soundness - a bad-tag region's instructions never execute and leave the registers and memory untouched. That a
   WRONG key makes the recomputed tag differ (so the check fires) is Poly1305 unforgeability, an assumption, not proved here;
   and the Fahr-level catch(Undefined) that the refusal compiles to is a frc-side property, not the pure machine's. The final
   divert representation pairs with 1b's tag-check implementation. *)

(* The region's one-time Poly1305 key: first 32 bytes of the ChaCha20 block at the reserved counter, nonce = region index. *)
Definition rev_otk_def:
  rev_otk (kw:word32 list) (idx:num) : word8 list =
    TAKE 32 (chacha_keystream kw (0xFFFFFFFFw:word32) [n2w idx; 0w; 0w])
End

(* The region's ciphertext in the program: its code bytes, instruction r_start up to (not including) r_end, eight per. *)
Definition rev_cipher_def:
  rev_cipher p (r:region) : word8 list =
    GENLIST (\m. p.code_byte (r.r_start * 8 + m)) ((r.r_end - r.r_start) * 8)
End

(* The tag check: the Poly1305 MAC of the region's ciphertext under the installed key's one-time key equals the stored tag. *)
Definition region_tag_ok_def:
  region_tag_ok rv p (idx:num) (r:region) (tag:word8 list) <=>
    poly1305_mac (rev_otk (rv.rkey r.r_slot) idx) (rev_cipher p r) = tag
End

(* A pc may run when it is in no region, or in a region whose tag checks out against the stored tag tg gives for its index. *)
Definition region_live_def:
  region_live rv p (tg:num -> word8 list) (pc:num) <=>
    case region_at rv pc of
      NONE => T
    | SOME (idx, r) => region_tag_ok rv p idx r (tg idx)
End

(* The guarded step: divert (refused, as Trapped Illegal - machineScript has no bad-key trap and this adds none) the moment the
   pc is in a region whose tag does not check out; otherwise the ordinary decrypting step. *)
Definition step2g_def:
  step2g rv tg fo host p s (w:'w) =
    if s.stat = Running /\ s.pc < p.code_len /\ ~region_live rv p tg s.pc
    then (s with stat := Trapped Illegal, w)
    else step2 rv fo host p s w
End

Definition run2g_def:
  run2g rv tg fo host 0 p s (w:'w) = (s, w) /\
  run2g rv tg fo host (SUC n) p s w = let (s', w') = step2g rv tg fo host p s w in run2g rv tg fo host n p s' w'
End

(* Once stopped, the guarded run stays put - like the plain machine, it takes no step when the status is not Running. *)
Theorem run2g_stopped[local]:
  s.stat <> Running ==> run2g rv tg fo host n p s w = (s, w)
Proof
  map_every qid_spec_tac [`w`, `s`] >>
  Induct_on `n` >>
  simp[run2g_def] >>
  rpt strip_tac >>
  `step2g rv tg fo host p s w = (s, w)` by simp[step2g_def, step2_def] >>
  simp[]
QED

(* One guarded step at a bad-tag region refuses: it diverts to the refused status and runs no instruction. *)
Theorem region_refused:
  s.stat = Running /\ s.pc < p.code_len /\ ~region_live rv p tg s.pc
  ==> step2g rv tg fo host p s w = (s with stat := Trapped Illegal, w)
Proof
  simp[step2g_def]
QED

(* Control-flow soundness: entering a bad-tag region, the guarded machine is refused at once and never runs any of its
   instructions - the registers and memory are exactly those on entry, the status is the refused one. *)
Theorem bad_region_never_runs:
  s.stat = Running /\ s.pc < p.code_len /\ ~region_live rv p tg s.pc
  ==> ((FST (run2g rv tg fo host (SUC n) p s w)).stat = Trapped Illegal) /\
      ((FST (run2g rv tg fo host (SUC n) p s w)).regs = s.regs) /\
      ((FST (run2g rv tg fo host (SUC n) p s w)).mem = s.mem)
Proof
  strip_tac >>
  `step2g rv tg fo host p s w = (s with stat := Trapped Illegal, w)` by simp[step2g_def] >>
  simp[run2g_def] >>
  `(s with stat := Trapped Illegal).stat <> Running` by simp[] >>
  simp[run2g_stopped]
QED
