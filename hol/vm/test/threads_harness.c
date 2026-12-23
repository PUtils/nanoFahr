/* Runs tests/threads.py's systems through rt/nf_threads.h. Each line is
     mode seed cores mem_size fuel io_cap code_hex
   where mode is "run" (every core at once) or "step" (one instruction of a thread chosen by seed at a time, on one core). The root
   is granted the test hosts' capabilities 0 to 7 and every thread operation's. Each thread's host answers from its own world, a
   counter, and a child's world is made from its parent's, so the ending must not depend on the schedule. With mode "runshared" or
   "stepshared" every thread shares one world instead, the control: a channel the theorem does not cover, through which endings do
   differ. Prints the ending as nft_print does, then "E" and nft_run's answer. Test code only. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_threads.h"

typedef struct world { uint64_t w; } world;

static uint64_t word_host(void *ctx, uint32_t cap, uint64_t x, uint64_t y) {
  world *w = ctx;
  uint64_t r = x + 3 * y + w->w + cap;
  w->w = w->w * 6364136223846793005ULL + 1442695040888963407ULL;
  return r;
}

static uint64_t byte_host(void *ctx, uint32_t cap, uint64_t arg, const uint8_t *in, uint64_t in_len, uint8_t *out, uint64_t lim,
                          uint64_t *out_len) {
  world *w = ctx;
  uint64_t r = arg + 3 * in_len + w->w + cap, n = in_len;
  w->w = w->w * 6364136223846793005ULL + 1442695040888963407ULL;
  if (n > lim) n = lim;
  for (uint64_t i = 0; i < n; i++) out[i] = (uint8_t)(in[i] + 1);
  *out_len = n;
  return r;
}

static void *share_world(void *parent) { return parent; }

static void *split(void *parent) {
  world *p = parent, *c = malloc(sizeof *c);
  if (c == NULL) abort();
  c->w = p->w ^ 0x9E3779B97F4A7C15ULL;
  p->w = p->w * 31 + 7;
  return c;
}

int main(void) {
  static char line[1 << 24], hex[1 << 24];
  uint32_t caps[8 + NFT_NUM_OPS];
  int nc = 0;
  for (uint32_t c = 0; c < 8; c++) caps[nc++] = c;
  for (int op = NFT_CHAN; op < NFT_NUM_OPS; op++) caps[nc++] = NFT_CAP_BASE + (uint32_t)op;
  while (fgets(line, sizeof line, stdin)) {
    char mode[16];
    unsigned long long seed, cores, mem_size, fuel, io_cap;
    if (sscanf(line, "%15s %llu %llu %llu %llu %llu %[0-9a-f-]", mode, &seed, &cores, &mem_size, &fuel, &io_cap, hex) != 7) {
      printf("bad line\nE 9\n");
      continue;
    }
    size_t n = strcmp(hex, "-") == 0 ? 0 : strlen(hex) / 2;
    uint8_t *code = malloc(n + 1);
    for (size_t i = 0; i < n; i++) { unsigned v; sscanf(hex + 2 * i, "%2x", &v); code[i] = (uint8_t)v; }
    int step = strncmp(mode, "step", 4) == 0, shared = strstr(mode, "shared") != NULL;
    nft_sys *sys = nft_new(step ? 1 : (int)cores, 64ULL << 20);
    if (sys == NULL) { fprintf(stderr, "threads_harness: nft_new failed\n"); return 2; }
    nft_set_host(sys, word_host, byte_host, shared ? share_world : split);
    world *w = malloc(sizeof *w);
    w->w = 1;
    nft_thread *root = nft_root(sys, code, n / 8, mem_size, caps, (uint64_t)nc, io_cap, 1, fuel, w);
    if (root == NULL) { fprintf(stderr, "threads_harness: no room for the root\n"); return 2; }
    int rc = step ? nft_run_stepwise(sys, seed) : nft_run(sys);
    nft_print(sys, stdout);
    printf("E %d\n", rc);
    fflush(stdout);
    nft_free(sys);
    free(code);
  }
  return 0;
}
