#!/usr/bin/env python3
"""Differential test of FahrGPU's loader (gpuload.pnk) with the interpreter, against the definition in check.py.

Each test is a kernel's words, as gpuload.pnk's header describes them, and a dispatch: the harness loads the words, lays the dispatch
out in an arena and runs it. Kernels with a barrier inside an if, words cut short or run on, bad tags and operations, and node room
or arenas one cell too small must be refused; the rest must give the definition's buffers. Usage: checkload.py --vm ./loadtest
[--count N] [--seed S]. Test code only.
"""
import argparse
import os
import random
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check import dispatch, gen_test, reduction, regs_of, sdepth, line_of  # noqa: E402

spc = lambda sp: 0 if sp[0] == 'Shared' else sp[1] + 1
ETAG = {'Const': 0, 'Reg': 1, 'GlobalId': 2, 'LocalId': 3, 'GroupId': 4, 'GroupSize': 5, 'NumGroups': 6, 'Un': 7, 'Bin': 8}

def enc_e(e):
    t = e[0]
    if t in ('Const', 'Reg'): return [ETAG[t], e[1]]
    if t == 'Un': return [7, e[1]] + enc_e(e[2])
    if t == 'Bin': return [8, e[1]] + enc_e(e[2]) + enc_e(e[3])
    return [ETAG[t]]

def enc_s(s):
    k = s[0]
    if k == 'Skip': return [0]
    if k == 'Barrier': return [5]
    if k == 'Set': return [1, s[1]] + enc_e(s[2])
    if k == 'Load': return [2, s[1], spc(s[2])] + enc_e(s[3])
    if k == 'Store': return [3, spc(s[1])] + enc_e(s[2]) + enc_e(s[3])
    if k == 'Atomic': return [4, s[1], spc(s[2])] + enc_e(s[3]) + enc_e(s[4])
    if k == 'Seq': return [6] + enc_s(s[1]) + enc_s(s[2])
    if k == 'If': return [7] + enc_e(s[1]) + enc_s(s[2]) + enc_s(s[3])
    if k == 'Loop': return [8, s[1], s[2]] + enc_s(s[3])
    raise ValueError(k)

def ecells(e):
    t = e[0]
    if t in ('Const', 'Reg'): return 2
    if t == 'Un': return 3 + ecells(e[2])
    if t == 'Bin': return 4 + ecells(e[2]) + ecells(e[3])
    return 1

def scells(s):
    k = s[0]
    if k in ('Skip', 'Barrier'): return 1
    if k == 'Set': return 3 + ecells(s[2])
    if k == 'Load': return 4 + ecells(s[3])
    if k == 'Store': return 4 + ecells(s[2]) + ecells(s[3])
    if k == 'Atomic': return 5 + ecells(s[3]) + ecells(s[4])
    if k == 'Seq': return 3 + scells(s[1]) + scells(s[2])
    if k == 'If': return 4 + ecells(s[1]) + scells(s[2]) + scells(s[3])
    return 4 + scells(s[3])

def bfree(s):
    k = s[0]
    if k == 'Barrier': return False
    if k == 'Seq': return bfree(s[1]) and bfree(s[2])
    if k == 'If': return bfree(s[2]) and bfree(s[3])
    if k == 'Loop': return bfree(s[3])
    return True

def kok(s):
    k = s[0]
    if k == 'If': return bfree(s[2]) and bfree(s[3])
    if k == 'Seq': return kok(s[1]) and kok(s[2])
    if k == 'Loop': return kok(s[3])
    return True

def image(words, cap, asz, bufs, handles, bounds, ngroups, gs):
    cells = [0] * 40
    def emit(vals):
        a = len(cells) * 8
        cells.extend(vals)
        return a
    kw = emit(list(words) or [0])
    L = emit([0] * max(cap, 1))
    where = [emit(list(b) or [0]) for b in bufs]
    bt = emit(sum([[('r', where[h]), len(bufs[h])] for h in handles], []) or [0])
    bd = emit(list(bounds) or [0])
    ar = emit([0] * max(asz, 1))
    hdr = {6: ('r', bt), 7: len(handles), 10: ('r', bd), 11: len(bounds), 25: ('r', kw), 26: len(words), 27: ('r', L), 28: cap,
           29: ('r', ar), 30: asz, 31: gs, 32: ngroups}
    for i, v in hdr.items(): cells[i] = v
    return cells, where

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--vm', required=True)
    ap.add_argument('--count', type=int, default=2000)
    ap.add_argument('--seed', type=int, default=1)
    args = ap.parse_args()
    r = random.Random(args.seed)
    tests = []
    for gs, ng in [(4, 3), (8, 2), (2, 1), (1, 5)]:
        tests.append(dict(body=reduction(gs), wsize=gs, bufs=[[r.getrandbits(16) for _ in range(gs * ng)], [0]], handles=[0, 1],
                          bounds=[gs.bit_length()], ngroups=ng, gs=gs))
    tests += [gen_test(r) for _ in range(args.count)]
    lines, wants = [], []
    for t in tests:
        body, gs = t['body'], t['gs']
        words = [t['wsize']] + enc_s(body)
        ok = kok(body)
        c = r.random()
        if c < 0.05: words = words[:-1]; ok = False            # cut short
        elif c < 0.08: words = words + [0]; ok = False         # runs on
        elif c < 0.11:                                        # a bad tag or operation somewhere
            i = r.randrange(1, len(words))
            words[i] = r.choice([9, 26, 40, 0xFFFFFFFF]); ok = None
        nodes = scells(body)
        cap = 8 + nodes
        if r.random() < 0.05 and ok: cap -= 1; ok = False
        nr = max(regs_of(body, set()) | {-1}) + 1
        need = gs * nr + gs * sdepth(body) * 5 + gs + t['wsize']
        asz = need
        pok = True
        if r.random() < 0.05: asz -= 1; pok = False
        if ok is None: cap += 64; asz += 1 << 12; pok = True
        cells, where = image(words, cap, asz, t['bufs'], t['handles'], t['bounds'], t['ngroups'], gs)
        lines.append(line_of(cells))
        want = dispatch(body, t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], gs)[0] if ok else None
        wants.append((ok, pok, want, where))
    out = subprocess.run([args.vm], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=300)
    got = out.stdout.splitlines()
    if len(got) != len(tests):
        print('harness gave %d results for %d tests; stderr: %s' % (len(got), len(tests), out.stderr[-500:]))
        return 1
    bad = refused = ran = 0
    for i, (t, (ok, pok, want, where), g) in enumerate(zip(tests, wants, got)):
        cells = [int(x, 16) for x in g.split()]
        res = cells[33]
        if ok is None:
            if res == 3: ok = True; want = None   # a changed word that still decodes; only check it was not refused wrongly
            else: refused += 1; continue
        if not ok:
            if res != 0: bad += 1; print('NOT REFUSED test %d: %s' % (i, t)) if bad <= 5 else None
            else: refused += 1
            continue
        exp = 3 if pok else 1
        if res != exp:
            bad += 1
            if bad <= 5: print('RESULT test %d: want %d have %d\n  %s' % (i, exp, res, t))
            continue
        if res == 3 and want is not None:
            ran += 1
            have = [[cells[where[h] // 8 + j] for j in range(len(b))] for h, b in enumerate(t['bufs'])]
            if have != want:
                bad += 1
                if bad <= 5: print('MISMATCH test %d: want %s have %s\n  %s' % (i, want, have, t))
    print('%d tests, %d wrong; %d refused, %d loaded and run' % (len(tests), bad, refused, ran))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
