#!/usr/bin/env python3
"""Differential test of FahrGPU's interpreter (gpu.pnk compiled by cake) against the definition.

The reference here is gpuMachineScript.sml written out in Python, run the way the definition runs it: at every step, the
lowest-numbered thread that can step, until none can. It is deliberately not the interpreter's sweep, so the two are independent.
Kernels are random, racy ones included, over integer operations, buffers (aliased ones too), workgroup memory, loops and barriers,
barriers inside ifs included. Usage: check.py --vm ./gputest [--count N] [--seed S]. Test code only.
"""
import argparse
import random
import subprocess
import sys

M = 0xFFFFFFFF

# ---- The definition ----

def sx(x):
    return x - (1 << 32) if x & 0x80000000 else x

def canon(x):
    return 0x7FC00000 if (x & 0x7FFFFFFF) > 0x7F800000 else x

def unop(op, x):
    return [lambda: (-x) & M, lambda: (~x) & M, lambda: canon(x ^ 0x80000000), lambda: canon(x & 0x7FFFFFFF)][op]()

def quot(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q

def binop(op, x, y):
    if op == 0: return (x + y) & M
    if op == 1: return (x - y) & M
    if op == 2: return (x * y) & M
    if op == 3: return x if y == 0 else x // y
    if op == 4: return x if y == 0 or (x == 0x80000000 and y == M) else quot(sx(x), sx(y)) & M
    if op == 5: return 0 if y == 0 else x % y
    if op == 6:
        if y == 0 or (x == 0x80000000 and y == M): return 0
        a, b = sx(x), sx(y)
        return (a - b * quot(a, b)) & M
    if op == 7: return x & y
    if op == 8: return x | y
    if op == 9: return x ^ y
    if op == 10: return (x << (y & 31)) & M
    if op == 11: return x >> (y & 31)
    if op == 12: return (sx(x) >> (y & 31)) & M
    if op == 13: return int(x == y)
    if op == 14: return int(x != y)
    if op == 15: return int(x < y)
    if op == 16: return int(sx(x) < sx(y))
    if op == 17: return int(x <= y)
    if op == 18: return int(sx(x) <= sx(y))
    raise ValueError(op)

def aop(op, v, x):
    if op == 0: return (x + v) & M
    if op == 1: return v if v < x else x
    if op == 2: return v if x < v else x
    if op == 3: return v if sx(v) < sx(x) else x
    if op == 4: return v if sx(x) < sx(v) else x
    if op == 5: return x & v
    if op == 6: return x | v
    return x ^ v

class Env:
    def __init__(self, handles, sizes, bounds, wsize, gs, ngroups):
        self.handles, self.sizes, self.bounds, self.wsize, self.gs, self.ngroups = handles, sizes, bounds, wsize, gs, ngroups

def ev(env, th, e):
    t = e[0]
    if t == 'Const': return e[1]
    if t == 'Reg': return th['regs'].get(e[1], 0)
    if t == 'GlobalId': return th['tid'] & M
    if t == 'LocalId': return (th['tid'] % env.gs) & M
    if t == 'GroupId': return (th['tid'] // env.gs) & M
    if t == 'GroupSize': return env.gs & M
    if t == 'NumGroups': return env.ngroups & M
    if t == 'Un': return unop(e[1], ev(env, th, e[2]))
    return binop(e[1], ev(env, th, e[2]), ev(env, th, e[3]))

def resolve(env, th, sp, i):
    if sp[0] == 'Buf':
        b = sp[1]
        if b < len(env.handles) and i < env.sizes(env.handles[b]): return ('G', env.handles[b], i)
        return None
    return ('S', th['tid'] // env.gs, i) if i < env.wsize else None

def bound(env, k):
    return env.bounds[k] if k < len(env.bounds) else 0

def setreg(th, r, v):
    regs = dict(th['regs']); regs[r] = v
    return dict(th, regs=regs)

def kstep(env, th):
    """The thread's next action: ('Done',) | ('Local', th') | ('Read', a, f) | ('Update', a, f, th') | ('Bar', th')."""
    c = th['cont']
    if not c: return ('Done',)
    f, rest = c[0], c[1:]
    nt = lambda cont: dict(th, cont=cont)
    if f[0] == 'Iter':
        _, r, i, n, s = f
        if i < n: return ('Local', setreg(nt([('Run', s), ('Iter', r, i + 1, n, s)] + rest), r, i & M))
        return ('Local', nt(rest))
    s = f[1]
    k = s[0]
    if k == 'Skip': return ('Local', nt(rest))
    if k == 'Set': return ('Local', setreg(nt(rest), s[1], ev(env, th, s[2])))
    if k == 'Load':
        a = resolve(env, th, s[2], ev(env, th, s[3]))
        if a is None: return ('Local', setreg(nt(rest), s[1], 0))
        return ('Read', a, lambda v, r=s[1]: setreg(nt(rest), r, v))
    if k == 'Store':
        a = resolve(env, th, s[1], ev(env, th, s[2]))
        if a is None: return ('Local', nt(rest))
        v = ev(env, th, s[3])
        return ('Update', a, lambda old: v, nt(rest))
    if k == 'Atomic':
        a = resolve(env, th, s[2], ev(env, th, s[3]))
        if a is None: return ('Local', nt(rest))
        v, op = ev(env, th, s[4]), s[1]
        return ('Update', a, lambda old: aop(op, v, old), nt(rest))
    if k == 'Barrier': return ('Bar', nt(rest))
    if k == 'Seq': return ('Local', nt([('Run', s[1]), ('Run', s[2])] + rest))
    if k == 'If': return ('Local', nt([('Run', s[2] if ev(env, th, s[1]) != 0 else s[3])] + rest))
    if k == 'Loop': return ('Local', nt([('Iter', s[1], 0, bound(env, s[2]), s[3])] + rest))
    raise ValueError(k)

def dispatch(body, wsize, bufs, handles, bounds, ngroups, gs):
    """The fixed order: step the lowest-numbered thread that can step, until none can. Gives the buffers."""
    env = Env(handles, lambda h: len(bufs[h]) if h < len(bufs) else 0, bounds, wsize, gs, ngroups)
    n = ngroups * gs
    ls = [{'cont': [('Run', body)], 'regs': {}, 'tid': t} for t in range(n)]
    nb = [0] * n
    m = {}
    for h, b in enumerate(bufs):
        for i, v in enumerate(b): m[('G', h, i)] = v
    def nxt(t): return kstep(env, ls[t])
    def can_pass(t, acts):
        for u in range(n):
            if u // gs != t // gs: continue
            a = acts[u]
            if not (a[0] == 'Done' or nb[t] < nb[u] or (nb[u] == nb[t] and a[0] == 'Bar')): return False
        return True
    steps = 0
    while True:
        acts = [nxt(t) for t in range(n)]
        t = next((t for t in range(n) if acts[t][0] != 'Done' and (acts[t][0] != 'Bar' or can_pass(t, acts))), None)
        if t is None: break
        a = acts[t]
        if a[0] == 'Local': ls[t] = a[1]
        elif a[0] == 'Read': ls[t] = a[2](m.get(a[1], 0))
        elif a[0] == 'Update': m[a[1]] = a[2](m.get(a[1], 0)); ls[t] = a[3]
        else: ls[t] = a[1]; nb[t] += 1
        steps += 1
    return [[m.get(('G', h, i), 0) for i in range(len(b))] for h, b in enumerate(bufs)], steps

# ---- The interpreter's memory image ----

UN = {'INeg': 0, 'INot': 1, 'FNeg': 2, 'FAbs': 3}
STAG = {'Skip': 0, 'Set': 1, 'Load': 2, 'Store': 3, 'Atomic': 4, 'Barrier': 5, 'Seq': 6, 'If': 7, 'Loop': 8}
ETAG = {'Const': 0, 'Reg': 1, 'GlobalId': 2, 'LocalId': 3, 'GroupId': 4, 'GroupSize': 5, 'NumGroups': 6, 'Un': 7, 'Bin': 8}

def regs_of(x, acc):
    if isinstance(x, tuple):
        if x and x[0] in ('Reg', 'Set', 'Load', 'Loop'): acc.add(x[1])
        for y in x[1:]: regs_of(y, acc)
    return acc

def sdepth(s):
    k = s[0]
    if k == 'Seq': return max(1 + sdepth(s[1]), sdepth(s[2]))
    if k == 'If': return max(sdepth(s[2]), sdepth(s[3]))
    if k == 'Loop': return 1 + sdepth(s[3])
    return 1

def image(body, wsize, bufs, handles, bounds, ngroups, gs):
    """The cells, an address being ('r', offset), and where each buffer's words are."""
    cells = [0] * 32
    def emit(vals):
        a = len(cells) * 8
        cells.extend(vals)
        return a
    spc = lambda sp: 0 if sp[0] == 'Shared' else sp[1] + 1
    def ex(e):
        t = e[0]
        if t == 'Const': return emit([0, e[1]])
        if t == 'Reg': return emit([1, e[1]])
        if t in ('Un', 'Bin'):
            kids = [('r', ex(c)) for c in e[2:]]
            return emit([ETAG[t], e[1]] + kids)
        return emit([ETAG[t]])
    def st(s):
        k = s[0]
        if k in ('Skip', 'Barrier'): return emit([STAG[k]])
        if k == 'Set': return emit([1, s[1], ('r', ex(s[2]))])
        if k == 'Load': return emit([2, s[1], spc(s[2]), ('r', ex(s[3]))])
        if k == 'Store': return emit([3, spc(s[1]), ('r', ex(s[2])), ('r', ex(s[3]))])
        if k == 'Atomic': return emit([4, s[1], spc(s[2]), ('r', ex(s[3])), ('r', ex(s[4]))])
        if k == 'Seq': return emit([6, ('r', st(s[1])), ('r', st(s[2]))])
        if k == 'If': return emit([7, ('r', ex(s[1])), ('r', st(s[2])), ('r', st(s[3]))])
        if k == 'Loop': return emit([8, s[1], s[2], ('r', st(s[3]))])
        raise ValueError(k)
    root = st(body)
    nr = max(regs_of(body, set()) | {0}) + 1
    d = sdepth(body) + 1
    where = [emit(list(b) or [0]) for b in bufs]
    bt = emit(sum([[('r', where[h]), len(bufs[h])] for h in handles], []) or [0])
    bd = emit(list(bounds) or [0])
    w = emit([0] * max(wsize, 1))
    rg = emit([0] * (gs * nr))
    fr = emit([0] * (gs * d * 5))
    sc = emit([0] * gs)
    hdr = {0: ('r', rg), 1: nr, 2: ('r', fr), 3: ('r', sc), 4: d, 5: ('r', root), 6: ('r', bt), 7: len(handles), 8: ('r', w),
           9: wsize, 10: ('r', bd), 11: len(bounds), 12: gs, 13: ngroups}
    for i, v in hdr.items(): cells[i] = v
    return cells, where

def line_of(cells):
    return str(len(cells)) + ' ' + ' '.join('r%d' % c[1] if isinstance(c, tuple) else str(c) for c in cells)

# ---- Random kernels ----

INT_BIN = list(range(19))

def gen_exp(r, d):
    c = r.random()
    if d == 0 or c < 0.35:
        return r.choice([('Const', r.choice([0, 1, 2, 3, 5, 7, 31, 32, 0x7FFFFFFF, 0x80000000, M, r.getrandbits(32)])),
                         ('Reg', r.randrange(4)), ('GlobalId',), ('LocalId',), ('GroupId',), ('GroupSize',), ('NumGroups',)])
    if c < 0.45: return ('Un', r.randrange(4), gen_exp(r, d - 1))
    return ('Bin', r.choice(INT_BIN), gen_exp(r, d - 1), gen_exp(r, d - 1))

def gen_idx(r):
    if r.random() < 0.7:
        return ('Bin', 0, r.choice([('LocalId',), ('GlobalId',), ('Reg', r.randrange(4)), ('GroupId',)]), ('Const', r.randrange(4)))
    return gen_exp(r, 2)

def gen_sp(r, nslots):
    c = r.random()
    if c < 0.35: return ('Shared',)
    return ('Buf', r.randrange(nslots + 1) if c < 0.4 else r.randrange(nslots))

def gen_stmt(r, d, nslots):
    c = r.random()
    if d == 0 or c < 0.25:
        k = r.choice(['Set', 'Set', 'Load', 'Store', 'Store', 'Atomic', 'Barrier', 'Skip'])
        if k == 'Set': return ('Set', r.randrange(4), gen_exp(r, 2))
        if k == 'Load': return ('Load', r.randrange(4), gen_sp(r, nslots), gen_idx(r))
        if k == 'Store': return ('Store', gen_sp(r, nslots), gen_idx(r), gen_exp(r, 2))
        if k == 'Atomic': return ('Atomic', r.randrange(8), gen_sp(r, nslots), gen_idx(r), gen_exp(r, 2))
        return (k,)
    if c < 0.65: return ('Seq', gen_stmt(r, d - 1, nslots), gen_stmt(r, d - 1, nslots))
    if c < 0.85: return ('If', gen_exp(r, 2), gen_stmt(r, d - 1, nslots), gen_stmt(r, d - 1, nslots))
    return ('Loop', r.randrange(4), r.randrange(3), gen_stmt(r, d - 1, nslots))

def gen_test(r):
    nbuf = r.randrange(1, 4)
    bufs = [[r.choice([0, 1, r.getrandbits(32)]) for _ in range(r.choice([0, 3, 8, 12, 16]))] for _ in range(nbuf)]
    handles = [r.randrange(nbuf) for _ in range(r.randrange(1, 4))]
    bounds = [r.randrange(4) for _ in range(r.randrange(0, 4))]
    body = gen_stmt(r, r.randrange(3, 7), len(handles))
    if r.random() < 0.7:
        # Make the registers observable: each thread stores a mix of them at its global id.
        mix = ('Bin', 9, ('Reg', 0), ('Bin', 0, ('Bin', 2, ('Reg', 1), ('Const', 3)), ('Bin', 10, ('Reg', 2), ('Reg', 3))))
        body = ('Seq', body, ('Store', ('Buf', 0), ('GlobalId',), mix))
    return dict(body=body, wsize=r.randrange(0, 5), bufs=bufs, handles=handles, bounds=bounds,
                ngroups=r.randrange(1, 4), gs=r.randrange(1, 5))

# A reduction: each workgroup sums its threads' words in workgroup memory, by halving across barriers, and adds the sum to word 0.
def reduction(gs):
    L, G = ('LocalId',), ('GlobalId',)
    step = ('Seq', ('Barrier',),
            ('If', ('Bin', 15, L, ('Reg', 1)),
             ('Seq', ('Load', 2, ('Shared',), ('Bin', 0, L, ('Reg', 1))),
              ('Seq', ('Load', 3, ('Shared',), L), ('Store', ('Shared',), L, ('Bin', 0, ('Reg', 2), ('Reg', 3))))),
             ('Skip',)))
    body = ('Seq', ('Load', 0, ('Buf', 0), G),
            ('Seq', ('Store', ('Shared',), L, ('Reg', 0)),
             ('Seq', ('Set', 1, ('Const', gs // 2)),
              ('Seq', ('Loop', 3, 0, ('Seq', step, ('Set', 1, ('Bin', 11, ('Reg', 1), ('Const', 1))))),
               ('Seq', ('Barrier',),
                ('If', ('Bin', 13, L, ('Const', 0)),
                 ('Seq', ('Load', 0, ('Shared',), ('Const', 0)), ('Atomic', 0, ('Buf', 1), ('Const', 0), ('Reg', 0))),
                 ('Skip',)))))))
    return body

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
    # Workgroup memory starts at 0 in every workgroup: each thread reads its word before writing it, and the reads are kept.
    for gs, ng in [(1, 3), (3, 2), (4, 4)]:
        L, G = ('LocalId',), ('GlobalId',)
        body = ('Seq', ('Load', 0, ('Shared',), L),
                ('Seq', ('Store', ('Buf', 0), G, ('Reg', 0)), ('Store', ('Shared',), L, ('Bin', 0, G, ('Const', 1)))))
        tests.append(dict(body=body, wsize=gs, bufs=[[7] * (gs * ng)], handles=[0], bounds=[], ngroups=ng, gs=gs))
    tests += [gen_test(r) for _ in range(args.count)]
    lines, wants = [], []
    for t in tests:
        cells, where = image(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs'])
        lines.append(line_of(cells))
        wants.append((dispatch(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs']), where))
    try:
        out = subprocess.run([args.vm], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        print('interpreter did not finish within 120 s')
        return 1
    got = out.stdout.splitlines()
    if len(got) != len(tests):
        print('interpreter gave %d results for %d tests; stderr: %s' % (len(got), len(tests), out.stderr[-500:]))
        return 1
    bad = 0
    changed = 0
    total_steps = 0
    for i, (t, ((want, steps), where), g) in enumerate(zip(tests, wants, got)):
        total_steps += steps
        cells = [int(x, 16) for x in g.split()]
        have = [[cells[where[h] // 8 + j] for j in range(len(b))] for h, b in enumerate(t['bufs'])]
        changed += want != t['bufs']
        if have != want:
            bad += 1
            if bad <= 5:
                print('MISMATCH test %d: want %s have %s\n  %s' % (i, want, have, t))
    print('%d tests, %d mismatches; %d changed a buffer; %d definition steps in all' % (len(tests), bad, changed, total_steps))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
