/* ChaCha20 and Poly1305 (RFC 8439). See nf_crypto.h. Poly1305 is the classic 26-bit-limb ("donna") form, so
   every partial product fits a 64-bit word with no 128-bit type. */
#include "nf_crypto.h"
#include <string.h>

static uint32_t rd32(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint32_t rotl32(uint32_t x, int n)
{
    return (x << n) | (x >> (32 - n));
}

#define QR(a, b, c, d) \
    a += b; d ^= a; d = rotl32(d, 16); \
    c += d; b ^= c; b = rotl32(b, 12); \
    a += b; d ^= a; d = rotl32(d, 8);  \
    c += d; b ^= c; b = rotl32(b, 7);

void nf_chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12], uint8_t out[64])
{
    uint32_t s[16];
    uint32_t x[16];
    int i;
    s[0] = 0x61707865; s[1] = 0x3320646e; s[2] = 0x79622d32; s[3] = 0x6b206574;
    for (i = 0; i < 8; i = i + 1) {
        s[4 + i] = rd32(key + 4 * i);
    }
    s[12] = counter;
    s[13] = rd32(nonce + 0);
    s[14] = rd32(nonce + 4);
    s[15] = rd32(nonce + 8);
    for (i = 0; i < 16; i = i + 1) {
        x[i] = s[i];
    }
    for (i = 0; i < 10; i = i + 1) {
        QR(x[0], x[4], x[8], x[12])
        QR(x[1], x[5], x[9], x[13])
        QR(x[2], x[6], x[10], x[14])
        QR(x[3], x[7], x[11], x[15])
        QR(x[0], x[5], x[10], x[15])
        QR(x[1], x[6], x[11], x[12])
        QR(x[2], x[7], x[8], x[13])
        QR(x[3], x[4], x[9], x[14])
    }
    for (i = 0; i < 16; i = i + 1) {
        uint32_t v = x[i] + s[i];
        out[4 * i + 0] = (uint8_t)(v);
        out[4 * i + 1] = (uint8_t)(v >> 8);
        out[4 * i + 2] = (uint8_t)(v >> 16);
        out[4 * i + 3] = (uint8_t)(v >> 24);
    }
}

void nf_poly1305(const uint8_t key[32], const uint8_t *msg, uint64_t len, uint8_t tag[16])
{
    /* r, clamped, in five 26-bit limbs. */
    uint32_t r0 = (rd32(key +  0)     ) & 0x3ffffff;
    uint32_t r1 = (rd32(key +  3) >> 2) & 0x3ffff03;
    uint32_t r2 = (rd32(key +  6) >> 4) & 0x3ffc0ff;
    uint32_t r3 = (rd32(key +  9) >> 6) & 0x3f03fff;
    uint32_t r4 = (rd32(key + 12) >> 8) & 0x00fffff;
    uint32_t s1 = r1 * 5, s2 = r2 * 5, s3 = r3 * 5, s4 = r4 * 5;
    uint32_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;
    uint32_t c;
    uint32_t g0, g1, g2, g3, g4;
    uint32_t mask;
    uint64_t f;
    uint64_t t0, t1, t2, t3;

    while (len > 0) {
        uint8_t blk[16];
        uint64_t n = len < 16 ? len : 16;
        uint64_t i;
        uint32_t hibit;
        for (i = 0; i < 16; i = i + 1) {
            blk[i] = 0;
        }
        for (i = 0; i < n; i = i + 1) {
            blk[i] = msg[i];
        }
        if (n == 16) {
            hibit = (uint32_t)1 << 24;     /* 2^128 */
        } else {
            blk[n] = 1;                    /* the appended 1 byte */
            hibit = 0;
        }
        {
            uint32_t b0 = rd32(blk + 0), b1 = rd32(blk + 4), b2 = rd32(blk + 8), b3 = rd32(blk + 12);
            uint64_t d0, d1, d2, d3, d4;
            h0 += (b0) & 0x3ffffff;
            h1 += ((b0 >> 26) | (b1 << 6)) & 0x3ffffff;
            h2 += ((b1 >> 20) | (b2 << 12)) & 0x3ffffff;
            h3 += ((b2 >> 14) | (b3 << 18)) & 0x3ffffff;
            h4 += (b3 >> 8) | hibit;

            d0 = (uint64_t)h0 * r0 + (uint64_t)h1 * s4 + (uint64_t)h2 * s3 + (uint64_t)h3 * s2 + (uint64_t)h4 * s1;
            d1 = (uint64_t)h0 * r1 + (uint64_t)h1 * r0 + (uint64_t)h2 * s4 + (uint64_t)h3 * s3 + (uint64_t)h4 * s2;
            d2 = (uint64_t)h0 * r2 + (uint64_t)h1 * r1 + (uint64_t)h2 * r0 + (uint64_t)h3 * s4 + (uint64_t)h4 * s3;
            d3 = (uint64_t)h0 * r3 + (uint64_t)h1 * r2 + (uint64_t)h2 * r1 + (uint64_t)h3 * r0 + (uint64_t)h4 * s4;
            d4 = (uint64_t)h0 * r4 + (uint64_t)h1 * r3 + (uint64_t)h2 * r2 + (uint64_t)h3 * r1 + (uint64_t)h4 * r0;

            c = (uint32_t)(d0 >> 26); h0 = (uint32_t)d0 & 0x3ffffff;
            d1 += c; c = (uint32_t)(d1 >> 26); h1 = (uint32_t)d1 & 0x3ffffff;
            d2 += c; c = (uint32_t)(d2 >> 26); h2 = (uint32_t)d2 & 0x3ffffff;
            d3 += c; c = (uint32_t)(d3 >> 26); h3 = (uint32_t)d3 & 0x3ffffff;
            d4 += c; c = (uint32_t)(d4 >> 26); h4 = (uint32_t)d4 & 0x3ffffff;
            h0 += c * 5; c = h0 >> 26; h0 &= 0x3ffffff; h1 += c;
        }
        msg += n;
        len -= n;
    }

    /* Final reduction. */
    c = h1 >> 26; h1 &= 0x3ffffff; h2 += c;
    c = h2 >> 26; h2 &= 0x3ffffff; h3 += c;
    c = h3 >> 26; h3 &= 0x3ffffff; h4 += c;
    c = h4 >> 26; h4 &= 0x3ffffff; h0 += c * 5;
    c = h0 >> 26; h0 &= 0x3ffffff; h1 += c;

    /* h - p, to choose the fully reduced value. */
    g0 = h0 + 5; c = g0 >> 26; g0 &= 0x3ffffff;
    g1 = h1 + c; c = g1 >> 26; g1 &= 0x3ffffff;
    g2 = h2 + c; c = g2 >> 26; g2 &= 0x3ffffff;
    g3 = h3 + c; c = g3 >> 26; g3 &= 0x3ffffff;
    g4 = h4 + c - ((uint32_t)1 << 26);

    mask = (g4 >> 31) - 1;   /* all ones when g4 did not borrow, i.e. h >= p */
    g0 &= mask; g1 &= mask; g2 &= mask; g3 &= mask; g4 &= mask;
    mask = ~mask;
    h0 = (h0 & mask) | g0; h1 = (h1 & mask) | g1; h2 = (h2 & mask) | g2;
    h3 = (h3 & mask) | g3; h4 = (h4 & mask) | g4;

    /* Pack the 130-bit h into four 32-bit words, add s, serialize the low 128 bits. */
    t0 = ((uint64_t)h0) | ((uint64_t)h1 << 26);
    t1 = ((uint64_t)h1 >> 6) | ((uint64_t)h2 << 20);
    t2 = ((uint64_t)h2 >> 12) | ((uint64_t)h3 << 14);
    t3 = ((uint64_t)h3 >> 18) | ((uint64_t)h4 << 8);

    f = (t0 & 0xffffffff) + rd32(key + 16);              t0 = f & 0xffffffff;
    f = (t1 & 0xffffffff) + rd32(key + 20) + (f >> 32);  t1 = f & 0xffffffff;
    f = (t2 & 0xffffffff) + rd32(key + 24) + (f >> 32);  t2 = f & 0xffffffff;
    f = (t3 & 0xffffffff) + rd32(key + 28) + (f >> 32);  t3 = f & 0xffffffff;

    {
        uint32_t o0 = (uint32_t)t0, o1 = (uint32_t)t1, o2 = (uint32_t)t2, o3 = (uint32_t)t3;
        tag[0]  = (uint8_t)o0;       tag[1]  = (uint8_t)(o0 >> 8);  tag[2]  = (uint8_t)(o0 >> 16);  tag[3]  = (uint8_t)(o0 >> 24);
        tag[4]  = (uint8_t)o1;       tag[5]  = (uint8_t)(o1 >> 8);  tag[6]  = (uint8_t)(o1 >> 16);  tag[7]  = (uint8_t)(o1 >> 24);
        tag[8]  = (uint8_t)o2;       tag[9]  = (uint8_t)(o2 >> 8);  tag[10] = (uint8_t)(o2 >> 16);  tag[11] = (uint8_t)(o2 >> 24);
        tag[12] = (uint8_t)o3;       tag[13] = (uint8_t)(o3 >> 8);  tag[14] = (uint8_t)(o3 >> 16);  tag[15] = (uint8_t)(o3 >> 24);
    }
}
