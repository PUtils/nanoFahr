#!/usr/bin/env python3
"""The wide set: kernels shaped as real workloads are, beyond the one subgroup check.py's random kernels fit in. Workgroups of 32 to
1024 threads, barriers inside loops with workgroup memory crossing subgroups, every atomic contended by every thread on a buffer word
and a workgroup word, workgroup memory at the size every API promises (16 KiB), buffers of a million words and the most workgroups
Vulkan promises. Every kernel keeps FahrGPU's rules, so a GPU must give the definition's words.

The words due come from FahrGPU's interpreter (gpu.pnk compiled by CakeML, proved against the definition), which runs a million
threads in seconds; `--self-check` first runs a small copy of every family through check.py's definition and the interpreter both.
Test code only."""
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'interp', 'test'))
import check                                       # noqa: E402
from check import line_of, regs_of, sdepth         # noqa: E402
from checkload import enc_s, image, scells, kok    # noqa: E402

M = 0xFFFFFFFF
L, G, GR, GS, NG = ('LocalId',), ('GlobalId',), ('GroupId',), ('GroupSize',), ('NumGroups',)
def C(x): return ('Const', x & M)
def R(i): return ('Reg', i)
def B(op, a, b): return ('Bin', op, a, b)
ADD, SUB, MUL, REMU, AND, XOR, SHRU, EQ = 0, 1, 2, 5, 7, 9, 11, 13
def seq(*ss):
    s = ss[-1]
    for x in reversed(ss[:-1]): s = ('Seq', x, s)
    return s
def mix(e): return B(XOR, B(MUL, e, C(0x9E3779B1)), B(SHRU, e, C(15)))
SH, B0, B1 = ('Shared',), ('Buf', 0), ('Buf', 1)
# The limits every API promises: Vulkan's minimum maxComputeWorkGroupInvocations and maxComputeSharedMemorySize, Metal's and D3D12's
# are larger. A workgroup past them is the device's to refuse.
CORE_GS, CORE_WORDS = 128, 4096


def reduce_k(gs, ng, r):
    return dict(family='reduce', body=check.reduction(gs), wsize=gs, bufs=[[r.getrandbits(16) for _ in range(gs * ng)], [0]],
                handles=[0, 1], bounds=[gs.bit_length()], ngroups=ng, gs=gs)


SEED = {0: 0, 1: M, 2: 0, 3: 0x7FFFFFFF, 4: 0x80000000, 5: M, 6: 0, 7: 0}


def atomic_k(op, gs, ng, r):
    """Every thread applies the atomic to one workgroup word and to buffer word 0, and to one of four more buffer words."""
    body = seq(('If', B(EQ, L, C(0)), ('Store', SH, C(0), C(SEED[op] ^ r.choice([0, 0, 0x5A5A]))), ('Skip',)),
               ('Barrier',),
               ('Set', 0, mix(B(ADD, G, C(r.getrandbits(32))))),
               ('Atomic', op, SH, C(0), R(0)),
               ('Atomic', op, B0, C(0), R(0)),
               ('Atomic', op, B0, B(ADD, C(1), B(REMU, G, C(4))), R(0)),
               ('Barrier',),
               ('If', B(EQ, L, C(0)), seq(('Load', 1, SH, C(0)), ('Store', B1, GR, R(1))), ('Skip',)))
    return dict(family='atomic%d' % op, body=body, wsize=1, bufs=[[r.getrandbits(32) for _ in range(5)], [0] * ng],
                handles=[0, 1], bounds=[], ngroups=ng, gs=gs)


def shared_k(gs, ng, words, r):
    """Workgroup memory of `words` words: every thread fills its stride, then reads the mirror image across the barrier."""
    idx = B(ADD, L, B(MUL, R(3), GS))
    body = seq(('Loop', 3, 0, ('Store', SH, idx, B(XOR, mix(idx), GR))),
               ('Store', SH, B(ADD, C(words), L), C(1)),
               ('Barrier',),
               ('Set', 1, C(r.getrandbits(32))),
               ('Loop', 3, 0, seq(('Load', 2, SH, B(SUB, C(words - 1), idx)), ('Set', 1, B(XOR, B(MUL, R(1), C(31)), R(2))))),
               ('Load', 2, SH, B(ADD, C(words), L)),
               ('Store', B0, G, B(ADD, R(1), R(2))))
    return dict(family='shared', body=body, wsize=words, bufs=[[0] * (gs * ng)], handles=[0], bounds=[words // gs],
                ngroups=ng, gs=gs)


def rotate_k(gs, ng, rounds, r):
    """Barriers inside a loop: each round every thread publishes its value and takes another subgroup's."""
    body = seq(('Set', 0, mix(B(XOR, G, C(r.getrandbits(32))))),
               ('Loop', 3, 0, seq(('Store', SH, L, R(0)), ('Barrier',),
                                  ('Load', 1, SH, B(REMU, B(ADD, L, B(ADD, C(1), B(MUL, R(3), C(37)))), GS)), ('Barrier',),
                                  ('Set', 0, B(ADD, B(MUL, R(0), C(3)), R(1))))),
               ('Store', B0, G, R(0)))
    return dict(family='rotate', body=body, wsize=gs, bufs=[[0] * (gs * ng)], handles=[0], bounds=[rounds], ngroups=ng, gs=gs)


def large_k(n, gs, r):
    """A buffer of n words, a gather from all of it, and loads and stores past its end."""
    body = seq(('Load', 0, B0, G),
               ('Load', 1, B0, B(ADD, G, C(n // 2))),
               ('Load', 2, B0, B(REMU, mix(G), C(n))),
               ('Store', B1, G, B(ADD, B(XOR, R(0), R(1)), R(2))),
               ('Store', B1, B(ADD, G, C(n)), C(1)))
    return dict(family='large', body=body, wsize=0, bufs=[[r.getrandbits(32) for _ in range(n)], [0] * n], handles=[0, 1],
                bounds=[], ngroups=n // gs, gs=gs)


def huge_k(n, gs, r):
    """large_k's kernel on buffers of 64 MiB each. The interpreter's harness holds 4 MiB, so the words due are worked out thread by
    thread here: the threads share nothing (each reads buffer 0 and writes its own words of buffer 1), so the definition's result is
    each thread's own."""
    t = large_k(n, gs, r)
    t['family'] = 'huge'
    return t


def huge_want(t):
    import numpy as np
    n = len(t['bufs'][0])
    b0 = np.array(t['bufs'][0], dtype=np.uint64)
    g = np.arange(n, dtype=np.uint64)
    m = ((g * 0x9E3779B1) & M) ^ (g >> 15)
    hi = np.where(g + n // 2 < n, b0[np.minimum(g + n // 2, n - 1)], 0)
    out = (((b0 ^ hi) + b0[m % n]) & M).astype(np.uint64)
    return [t['bufs'][0], [int(x) for x in out]]


def groups_k(ng, gs, r):
    body = ('Store', B0, G, B(XOR, B(MUL, GR, C(65537)), B(ADD, NG, L)))
    return dict(family='groups', body=body, wsize=0, bufs=[[0] * (ng * gs)], handles=[0], bounds=[], ngroups=ng, gs=gs)


def tests(r, full=True):
    """The set. full=False is the self-test's share: each atomic in both spaces, and a reduction and a rotation over 128 threads."""
    out = []
    if not full:
        for op in range(8): out.append(atomic_k(op, 64, 2, r))
        # Barriers across subgroups at the size every API promises: a reduction and a rotation over 128 threads.
        out.append(reduce_k(128, 2, r))
        out.append(rotate_k(128, 2, 5, r))
        return out
    for gs in (32, 64, 128, 256, 512, 1024):
        out.append(reduce_k(gs, 3, r))
        out.append(rotate_k(gs, 2, 9, r))
        out.append(shared_k(gs, 2, CORE_WORDS, r))
    for op in range(8):
        for gs, ng in ((64, 3), (128, 8), (1024, 2)):
            out.append(atomic_k(op, gs, ng, r))
    out.append(large_k(1 << 17, 128, r))
    out.append(large_k(1 << 17, 32, r))
    out.append(groups_k(65535, 1, r))
    out.append(groups_k(65535, 2, r))
    out.append(huge_k(1 << 24, 256, r))
    return out


def core(t):
    return t['gs'] <= CORE_GS and t['wsize'] <= CORE_WORDS


def interp(ts, vm):
    """The buffers FahrGPU's interpreter leaves for each test."""
    small = [t for t in ts if t['family'] != 'huge']
    got = iter(interp_small(small, vm) if small else [])
    return [huge_want(t) if t['family'] == 'huge' else next(got) for t in ts]


def interp_small(ts, vm):
    lines, wheres = [], []
    for t in ts:
        body, gs = t['body'], t['gs']
        assert kok(body)
        nr = max(regs_of(body, set()) | {-1}) + 1
        cells, where = image([t['wsize']] + enc_s(body), 8 + scells(body), gs * nr + gs * sdepth(body) * 5 + gs + t['wsize'],
                             t['bufs'], t['handles'], t['bounds'], t['ngroups'], gs)
        lines.append(line_of(cells))
        wheres.append(where)
    out = subprocess.run([vm], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=7200)
    got = out.stdout.splitlines()
    if len(got) != len(ts): raise RuntimeError('interpreter gave %d results for %d: %s' % (len(got), len(ts), out.stderr[-500:]))
    res = []
    for t, g, where in zip(ts, got, wheres):
        cells = [int(x, 16) for x in g.split()]
        if cells[33] != 3: raise RuntimeError('interpreter refused %s (%d)' % (t['family'], cells[33]))
        res.append([[cells[where[h] // 8 + j] for j in range(len(b))] for h, b in enumerate(t['bufs'])])
    return res


def self_check(vm):
    """Small copies of every family: the definition (check_gpu.traced, which also says whether the rules hold) and the interpreter
    give the same words."""
    import check_gpu as cg
    r = random.Random(5)
    small = [reduce_k(8, 2, r), rotate_k(8, 2, 3, r), shared_k(4, 2, 16, r), large_k(64, 4, r), groups_k(9, 2, r)]
    h = large_k(64, 4, r)
    small.append(h)
    small += [atomic_k(op, 8, 2, r) for op in range(8)]
    want = interp(small, vm)
    bad = 0
    for t, w in zip(small, want):
        d, ok = cg.traced(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs'])
        if t is h and huge_want(t) != d:
            bad += 1
            print('self-check: huge_want differs from the definition')
        if not ok or d != w:
            bad += 1
            print('self-check: %s %s' % (t['family'], 'breaks the rules' if not ok else 'definition and interpreter differ'))
    print('self-check: %d families, %d wrong' % (len(small), bad))
    return bad == 0


if __name__ == '__main__':
    vm = sys.argv[1]
    sys.exit(0 if self_check(vm) else 1)
