/* ChaCha20 and Poly1305 (RFC 8439) for nfas, so it can encrypt a reverse{} region and tag it.
   The logic's own copy is hol/vm/cryptoScript.sml, proved against the RFC's test vectors; this C copy is
   unverified tooling, cross-checked against those same vectors and against OpenSSL. */
#ifndef NF_CRYPTO_H
#define NF_CRYPTO_H

#include <stdint.h>

/* One 64-byte ChaCha20 keystream block: 32-byte key, 32-bit block counter, 12-byte nonce. */
void nf_chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12], uint8_t out[64]);

/* Poly1305 one-time MAC: 16-byte tag over len bytes of msg under the 32-byte one-time key. */
void nf_poly1305(const uint8_t key[32], const uint8_t *msg, uint64_t len, uint8_t tag[16]);

#endif
