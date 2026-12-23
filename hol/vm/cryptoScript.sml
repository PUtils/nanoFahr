(* ChaCha20 and Poly1305 (RFC 8439), as pure functions the decrypting VM calls (docs/design/reverse-runtime.md).

   The region of a reverse{} block is encrypted with ChaCha20 and carries a Poly1305 tag over its ciphertext. This theory is
   the functional specification of both: enough to decrypt a fetched instruction and to tell a wrong key from the tag. It is
   standalone — no VM or machine theory above it — so building it regresses nothing. HOL4 proves only the functional behaviour
   (the keystream is what RFC 8439 says, the tag checks out on its own vectors); the cryptographic hardness is assumed, as the
   design's "what is assumed" section states. The RFC's own test vectors are checked by EVAL at the end. *)
Theory crypto
Ancestors
  words rich_list arithmetic
Libs
  wordsLib

(* ---- ChaCha20 (RFC 8439 §2) ---- *)

(* The 20 rounds work on 16 32-bit words; addition is mod 2^32 (word32 +), rotation is left-rotate. *)
Definition qround_def:
  qround ((a:word32),(b:word32),(c:word32),(d:word32)) =
    let a = a + b ; d = (d ?? a) #<< 16 ;
        c = c + d ; b = (b ?? c) #<< 12 ;
        a = a + b ; d = (d ?? a) #<< 8 ;
        c = c + d ; b = (b ?? c) #<< 7
    in (a,b,c,d)
End

(* One quarter-round applied to the four words at the given indices of the state. *)
Definition qr_state_def:
  qr_state s ia ib ic id =
    let (a,b,c,d) = qround (EL ia s, EL ib s, EL ic s, EL id s) in
      LUPDATE a ia (LUPDATE b ib (LUPDATE c ic (LUPDATE d id s)))
End

(* A double round: the four column quarter-rounds, then the four diagonal ones. *)
Definition dround_def:
  dround s =
    let s = qr_state s 0 4 8 12 ; s = qr_state s 1 5 9 13 ;
        s = qr_state s 2 6 10 14 ; s = qr_state s 3 7 11 15 ;
        s = qr_state s 0 5 10 15 ; s = qr_state s 1 6 11 12 ;
        s = qr_state s 2 7 8 13 ; s = qr_state s 3 4 9 14
    in s
End

Definition drounds_def:
  drounds 0 s = s /\ drounds (SUC n) s = drounds n (dround s)
End

(* The initial state: the four constants, eight key words, the block counter, three nonce words. *)
Definition chacha_init_def:
  chacha_init (key:word32 list) (counter:word32) (nonce:word32 list) =
    [0x61707865w; 0x3320646ew; 0x79622d32w; 0x6b206574w] ++ key ++ [counter] ++ nonce
End

(* One 64-byte keystream block as sixteen word32: twenty rounds, then add the initial state. *)
Definition chacha_block_def:
  chacha_block key counter nonce =
    let init = chacha_init key counter nonce in
      MAP2 (\x y. x + y) (drounds 10 init) init
End

(* Each word serialized little-endian to four bytes. *)
Definition w32_bytes_def:
  w32_bytes (w:word32) : word8 list = [w2w w; w2w (w >>> 8); w2w (w >>> 16); w2w (w >>> 24)]
End

Definition chacha_keystream_def:
  chacha_keystream key counter nonce : word8 list = FLAT (MAP w32_bytes (chacha_block key counter nonce))
End

(* ---- Poly1305 (RFC 8439 §2.5) ---- *)
(* Arithmetic is over the naturals, modulo the prime 2^130 - 5. A big number is an input to the proof, not a word. *)

Definition poly_p_def:
  poly_p = 2n ** 130 - 5
End

(* Little-endian bytes as a natural number. *)
Definition le_num_def:
  le_num [] = 0n /\ le_num (b::bs) = w2n (b:word8) + 256 * le_num bs
End

(* The one-time key's r half, clamped as the RFC requires. *)
Definition clamp_r_def:
  clamp_r (r:word8 list) =
    LUPDATE (EL 3 r && 15w) 3 (LUPDATE (EL 7 r && 15w) 7 (LUPDATE (EL 11 r && 15w) 11 (LUPDATE (EL 15 r && 15w) 15
      (LUPDATE (EL 4 r && 252w) 4 (LUPDATE (EL 8 r && 252w) 8 (LUPDATE (EL 12 r && 252w) 12 r))))))
End

(* Fold the message in 16-byte blocks: each block is read little-endian with a high 1 bit appended (2^(8*len)), added to
   the accumulator, then multiplied by r modulo the prime. *)
Definition poly_blocks_def:
  poly_blocks r acc msg =
    if msg = [] then acc
    else
      let c = TAKE 16 msg ;
          n = le_num c + 256n ** (LENGTH c) ;
          acc = ((acc + n) * r) MOD poly_p
      in poly_blocks r acc (DROP 16 msg)
Termination
  WF_REL_TAC `measure (LENGTH o SND o SND)` >> rw[listTheory.LENGTH_DROP] >> Cases_on `msg` >> fs[]
End

(* A natural number as sixteen little-endian bytes (n2w on word8 takes the low byte). *)
Definition num_le16_def:
  num_le16 (x:num) : word8 list = GENLIST (\i. n2w (x DIV (256 ** i))) 16
End

Definition poly1305_mac_def:
  poly1305_mac (key:word8 list) (msg:word8 list) : word8 list =
    let r = le_num (clamp_r (TAKE 16 key)) ;
        s = le_num (DROP 16 key) ;
        acc = poly_blocks r 0 msg ;
        tag = (acc + s) MOD (256 ** 16)
    in num_le16 tag
End

(* ================================================================================================================
   RFC 8439 test vectors, checked by evaluation. These pin the functional behaviour against the standard and against
   OpenSSL, computed independently. ================================================================================ *)

(* §2.3.2: key 00..1f, nonce 00:00:00:09:00:00:00:4a:00:00:00:00, block counter 1. The key and nonce words are the bytes
   read little-endian. The serialized keystream block is the 64 bytes the RFC lists. *)
Definition rfc_chacha_key_def:
  rfc_chacha_key : word32 list =
    [0x03020100w; 0x07060504w; 0x0b0a0908w; 0x0f0e0d0cw; 0x13121110w; 0x17161514w; 0x1b1a1918w; 0x1f1e1d1cw]
End

Definition rfc_chacha_nonce_def:
  rfc_chacha_nonce : word32 list = [0x09000000w; 0x4a000000w; 0x00000000w]
End

Theorem chacha_rfc_2_3_2:
  chacha_keystream rfc_chacha_key 1w rfc_chacha_nonce =
    [0x10w; 0xf1w; 0xe7w; 0xe4w; 0xd1w; 0x3bw; 0x59w; 0x15w; 0x50w; 0x0fw; 0xddw; 0x1fw; 0xa3w; 0x20w; 0x71w; 0xc4w;
     0xc7w; 0xd1w; 0xf4w; 0xc7w; 0x33w; 0xc0w; 0x68w; 0x03w; 0x04w; 0x22w; 0xaaw; 0x9aw; 0xc3w; 0xd4w; 0x6cw; 0x4ew;
     0xd2w; 0x82w; 0x64w; 0x46w; 0x07w; 0x9fw; 0xaaw; 0x09w; 0x14w; 0xc2w; 0xd7w; 0x05w; 0xd9w; 0x8bw; 0x02w; 0xa2w;
     0xb5w; 0x12w; 0x9cw; 0xd1w; 0xdew; 0x16w; 0x4ew; 0xb9w; 0xcbw; 0xd0w; 0x83w; 0xe8w; 0xa2w; 0x50w; 0x3cw; 0x4ew]
Proof
  EVAL_TAC
QED

(* §2.5.2: one-time key and the message "Cryptographic Forum Research Group"; tag confirmed with OpenSSL. *)
Definition rfc_poly_key_def:
  rfc_poly_key : word8 list =
    [0x85w; 0xd6w; 0xbew; 0x78w; 0x57w; 0x55w; 0x6dw; 0x33w; 0x7fw; 0x44w; 0x52w; 0xfew; 0x42w; 0xd5w; 0x06w; 0xa8w;
     0x01w; 0x03w; 0x80w; 0x8aw; 0xfbw; 0x0dw; 0xb2w; 0xfdw; 0x4aw; 0xbfw; 0xf6w; 0xafw; 0x41w; 0x49w; 0xf5w; 0x1bw]
End

Definition rfc_poly_msg_def:
  rfc_poly_msg : word8 list =
    [0x43w; 0x72w; 0x79w; 0x70w; 0x74w; 0x6fw; 0x67w; 0x72w; 0x61w; 0x70w; 0x68w; 0x69w; 0x63w; 0x20w; 0x46w; 0x6fw;
     0x72w; 0x75w; 0x6dw; 0x20w; 0x52w; 0x65w; 0x73w; 0x65w; 0x61w; 0x72w; 0x63w; 0x68w; 0x20w; 0x47w; 0x72w; 0x6fw;
     0x75w; 0x70w]
End

Theorem poly1305_rfc_2_5_2:
  poly1305_mac rfc_poly_key rfc_poly_msg =
    [0xa8w; 0x06w; 0x1dw; 0xc1w; 0x30w; 0x51w; 0x36w; 0xc6w; 0xc2w; 0x2bw; 0x8bw; 0xafw; 0x0cw; 0x01w; 0x27w; 0xa9w]
Proof
  EVAL_TAC
QED
