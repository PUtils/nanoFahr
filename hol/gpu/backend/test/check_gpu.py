#!/usr/bin/env python3
"""Differential test of a backend (MSL through Metal, WGSL through wgpu, SPIR-V through Vulkan, HLSL through D3D12) against FahrGPU's
definition (check.py's dispatch, the fixed order).

Kernels are check.py's random ones. The GPU may run only dispatches that keep the write rules, so each is first run in the fixed order
with every access traced, and kept only if no buffer word one thread touches is updated by another (unless both only apply the same
atomic) and no workgroup word is touched in conflict by two threads between the same barriers; and the loader's kernel_ok holds.
Kept ones are printed, run by the target's runner and compared word for word. The proved printers are HOL definitions, so a run of
them has two steps: --hol writes the kernels as a HOL script (see holgen.py) that writes each one's code, and --code runs that code.
Without --code the Python ports print instead (lower.py with msl.py or spirv.py), which is quicker and covers more kernels.
Test code only.
--floats mixes float operations into the random kernels' expressions, checked against numpy's binary32. --ops runs instead one kernel
for each float operation, over every pair of checkops.py's edge values and --count random pairs.
--suite FILE with --code writes the kernels, their inputs and the expected outputs as JSON, for test/webgpu.
--interp VM takes the words due from FahrGPU's interpreter, proved against the definition, rather than from the Python port, and
fails if the two differ.
Usage: check_gpu.py --target metal|wgsl|hlsl|spirv [--count N] [--seed S] [--floats | --ops] [--interp VM] (--hol FILE --code DIR | --run 'runner command' [--code DIR])"""
import argparse
import json
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'interp', 'test'))
import check                      # noqa: E402
from checkload import kok         # noqa: E402
import checkops                   # noqa: E402
import lower                      # noqa: E402
import msl                        # noqa: E402
import holgen                     # noqa: E402


def traced(body, wsize, bufs, handles, bounds, ngroups, gs):
    """check.dispatch, also giving whether the run kept the rules."""
    env = check.Env(handles, lambda h: len(bufs[h]) if h < len(bufs) else 0, bounds, wsize, gs, ngroups)
    n = ngroups * gs
    ls = [{'cont': [('Run', body)], 'regs': {}, 'tid': t} for t in range(n)]
    nb = [0] * n
    m = {}
    for h, b in enumerate(bufs):
        for i, v in enumerate(b): m[('G', h, i)] = v
    acc = {}                          # word (and epoch, for workgroup words) -> list of (thread, kind)
    def note(t, a, kind):
        key = a if a[0] == 'G' else (a, nb[t])
        acc.setdefault(key, []).append((t, kind))
    def can_pass(t, acts):
        for u in range(n):
            if u // gs != t // gs: continue
            x = acts[u]
            if not (x[0] == 'Done' or nb[t] < nb[u] or (nb[u] == nb[t] and x[0] == 'Bar')): return False
        return True
    while True:
        acts = [check.kstep(env, ls[t]) for t in range(n)]
        t = next((t for t in range(n) if acts[t][0] != 'Done' and (acts[t][0] != 'Bar' or can_pass(t, acts))), None)
        if t is None: break
        x = acts[t]
        if x[0] == 'Local': ls[t] = x[1]
        elif x[0] == 'Read': note(t, x[1], 'r'); ls[t] = x[2](m.get(x[1], 0))
        elif x[0] == 'Update':
            note(t, x[1], x[4] if len(x) > 4 else 'w')
            m[x[1]] = x[2](m.get(x[1], 0)); ls[t] = x[3]
        else: ls[t] = x[1]; nb[t] += 1
    ok = True
    for key, lst in acc.items():
        threads = {t for t, _ in lst}
        if len(threads) < 2: continue
        kinds = {k for _, k in lst}
        if any(k != 'r' for k in kinds) and not (len(kinds) == 1 and isinstance(next(iter(kinds)), int)):
            ok = False
            break
    return [[m.get(('G', h, i), 0) for i in range(len(b))] for h, b in enumerate(bufs)], ok


# check.kstep does not say which atomic an update is; wrap it so the trace can tell atomics of one kind from stores.
_kstep = check.kstep
def kstep_kind(env, th):
    a = _kstep(env, th)
    c = th['cont']
    if a[0] == 'Update' and c and c[0][0] == 'Run' and c[0][1][0] == 'Atomic':
        return a + (c[0][1][1],)
    return a
check.kstep = kstep_kind


# check.py runs the integer operations, and checkops.py says what the float ones give.
_unop, _binop, _gen_exp = check.unop, check.binop, check.gen_exp
check.unop = lambda op, x: _unop(op, x) if op < 4 else checkops.expect(0, op, x, 0)
check.binop = lambda op, x, y: _binop(op, x, y) if op < 19 else checkops.expect(1, op, x, y)


def gen_exp_floats(r, d):
    c = r.random()
    if d == 0 or c < 0.3: return ('Const', checkops.rnd_val(r)) if r.random() < 0.3 else _gen_exp(r, 0)
    if c < 0.45: return ('Un', r.randrange(9), check.gen_exp(r, d - 1))
    if c < 0.8: return ('Bin', r.randrange(19, 26), check.gen_exp(r, d - 1), check.gen_exp(r, d - 1))
    return ('Bin', r.randrange(19), check.gen_exp(r, d - 1), check.gen_exp(r, d - 1))


def ops_tests(r, count):
    """For each float operation, a thread for each pair of operands."""
    pairs = [(a, b) for a in checkops.EDGE for b in checkops.EDGE]
    for _ in range(count):
        a = checkops.rnd_val(r)
        pairs.append((a, (a + r.randrange(-3, 4)) & check.M if r.random() < 0.2 else checkops.rnd_val(r)))
    while len(pairs) % 4: pairs.append((0, 0))
    xs, ys = [a for a, _ in pairs], [b for _, b in pairs]
    G = ('GlobalId',)
    for kind, op in [(0, k) for k in range(2, 9)] + [(1, k) for k in range(19, 26)]:
        e = ('Un', op, ('Reg', 0)) if kind == 0 else ('Bin', op, ('Reg', 0), ('Reg', 1))
        body = ('Seq', ('Load', 0, ('Buf', 0), G), ('Seq', ('Load', 1, ('Buf', 1), G), ('Store', ('Buf', 2), G, e)))
        want = [check.unop(op, a) if kind == 0 else check.binop(op, a, b) for a, b in pairs]
        yield dict(body=body, wsize=0, bufs=[xs, ys, [0] * len(xs)], handles=[0, 1, 2], bounds=[], ngroups=len(xs) // 4, gs=4), [xs, ys, want]


def fits(t, alias=False):
    return t['gs'] > 0 and (alias or len(set(t['handles'])) == len(t['handles']))


def inputs(t, target):
    """The bound buffers and the info words a dispatch of t reads."""
    bound = [t['bufs'][h] for h in t['handles']]
    k = max([0] + [s for s in kbounds(t['body'])]) + 1
    info = ([t['gs'], t['ngroups']] if target in ('wgsl', 'hlsl') else []) + [len(b) for b in bound] + [check.bound(check.Env(None, None, t['bounds'], 0, 0, 0), i) for i in range(k)]
    return bound, info


def job(path, t, reps=1, target='metal', alias=False):
    bound, info = inputs(t, target)
    nh = len(bound)
    words = ['%s %d %d %d %d' % (path, t['gs'], t['ngroups'], nh, reps)]
    for s, b in enumerate(bound + [info]):
        # With alias, a slot naming the same buffer as an earlier one is written =k, k that slot: the host binds one buffer for both.
        first = t['handles'].index(t['handles'][s]) if alias and s < nh else s
        words.append('=%d' % first if first < s else ' '.join([str(len(b))] + ['%x' % w for w in b]))
    return ' '.join(words)


def kbounds(s):
    if s[0] == 'Loop': yield s[2]
    for x in s[1:]:
        if isinstance(x, tuple) and x and isinstance(x[0], str) and x[0] in ('Seq', 'If', 'Loop', 'Set', 'Load', 'Store', 'Atomic', 'Skip', 'Barrier'):
            yield from kbounds(x)


def write_kernel(target, path, lk, nh, t=None, fgtr=None):
    if fgtr and t is not None:
        import struct
        from checkload import enc_s
        ws = [t['wsize']] + enc_s(t['body'])
        inp = struct.pack('<4I', {'metal': 0, 'spirv': 1}[target], int(target in holgen.HW), nh, t['gs']) + struct.pack('<%dI' % len(ws), *ws)
        out = subprocess.run([fgtr], input=inp, capture_output=True, check=True).stdout
        open(path, 'wb').write(out[4:])
        return
    if target == 'metal': open(path, 'w').write(msl.kernel(lk, nh))
    elif target in ('wgsl', 'hlsl'): raise SystemExit('%s has no Python port: use --hol and --code' % target)
    else:
        import spirv
        open(path, 'wb').write(spirv.module(lk, nh))


def mixed(s):
    """gpuTree's ttyped, refused: a signed and an unsigned min or max on one buffer."""
    kinds = {}
    def go(x):
        if isinstance(x, tuple) and x:
            if x[0] == 'LAtomic' and 1 <= x[1] <= 4: kinds.setdefault(x[2], set()).add(x[1] >= 3)
            for y in x: go(y)
    go(s)
    return any(len(v) > 1 for v in kinds.values())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--target', default='metal', choices=['metal', 'wgsl', 'hlsl', 'spirv'])
    ap.add_argument('--run')
    ap.add_argument('--hol')
    ap.add_argument('--code')
    ap.add_argument('--count', type=int, default=500)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--floats', action='store_true')
    ap.add_argument('--ops', action='store_true')
    ap.add_argument('--alias', action='store_true', help='keep dispatches that name a buffer in two slots (host_run only)')
    ap.add_argument('--wide', action='store_true', help='the wide set (wide.py): large workgroups, barriers across subgroups, contended '
                    'atomics, 16 KiB of workgroup memory, large buffers, 65535 workgroups; words due from FahrGPU\'s interpreter')
    ap.add_argument('--fahrdraw', default=os.path.join(HERE, '..', '..', '..', '..', '..', 'fahrdraw'),
                    help='with --wide, where build/fdinterp, the interpreter, is')
    ap.add_argument('--interp', help='FahrGPU\'s interpreter (gpu.pnk compiled by CakeML, proved against the definition; see '
                    'wide.py): the words due come from it, and the Python port must give the same ones. With --wide, it replaces '
                    '--fahrdraw\'s build/fdinterp')
    ap.add_argument('--report', help='append one line per dispatch to this file: its module, then pass, mismatch, refused or not-run')
    ap.add_argument('--fgtr', help='write the kernels with fgtr, the proved translator, rather than the Python ports (MSL and SPIR-V)')
    ap.add_argument('--suite', help='with --code, write the kernels, inputs and expected outputs as JSON for the WebGPU page')
    a = ap.parse_args()
    r = random.Random(a.seed)
    tmp = tempfile.mkdtemp()
    if a.floats: check.gen_exp = gen_exp_floats
    tests = []
    for t, want in ops_tests(r, a.count) if a.ops else ():
        path = os.path.join(a.code or tmp, 'k%d.%s' % (len(tests), a.target))
        if not a.code: write_kernel(a.target, path, lower.lower_k(t['body'], t['wsize'], len(t['handles']), a.target in holgen.HW), len(t['handles']), t, a.fgtr)
        tests.append((t, want, path))
    if a.wide:
        import wide
        ws = wide.tests(r)
        for t, want in zip(ws, wide.interp(ws, a.interp or os.path.join(a.fahrdraw, 'build', 'fdinterp'))):
            path = os.path.join(a.code or tmp, 'w%d.%s' % (len(tests), a.target))
            if not a.code: write_kernel(a.target, path, lower.lower_k(t['body'], t['wsize'], len(t['handles']), a.target in holgen.HW),
                                        len(t['handles']), t, a.fgtr)
            tests.append((t, want, path))
    while not a.ops and not a.wide and len(tests) < a.count:
        t = check.gen_test(r)
        if not fits(t, a.alias) or not kok(t['body']): continue
        want, ok = traced(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs'])
        if not ok: continue
        lk = lower.lower_k(t['body'], t['wsize'], len(t['handles']), a.target in holgen.HW)
        if a.target in ('wgsl', 'hlsl') and mixed(lk[0]): continue
        path = os.path.join(a.code or tmp, 'k%d.%s' % (len(tests), a.target))
        if not a.code: write_kernel(a.target, path, lk, len(t['handles']), t, a.fgtr)
        tests.append((t, want, path))
    if a.hol:
        open(a.hol, 'w').write(holgen.script(a.target, [(p, t) for t, _, p in tests]))
        return 0
    if a.interp and not a.wide:
        import wide
        iw = wide.interp_small([t for t, _, _ in tests], a.interp)
        dis = [p for (t, w, p), v in zip(tests, iw) if w != v]
        if dis:
            print('the Python port and the interpreter differ on %d dispatches, first %s' % (len(dis), dis[:3]))
            return 1
        tests = [(t, v, p) for (t, _, p), v in zip(tests, iw)]
        print('words due from FahrGPU\'s interpreter, %d dispatches; the Python port gives the same' % len(tests))
    if a.suite:
        cases = []
        for t, want, p in tests:
            bound, info = inputs(t, a.target)
            cases.append(dict(code=open(p).read(), gs=t['gs'], ngroups=t['ngroups'], bufs=bound, info=info,
                              want=[want[h] for h in t['handles']]))
        json.dump(cases, open(a.suite, 'w'), separators=(',', ':'))
        return 0
    lines = [job(p, t, target=a.target, alias=a.alias) for t, _, p in tests]
    out = subprocess.run(a.run.split(), input='\n'.join(lines) + '\n', capture_output=True, text=True)
    got = [l for l in out.stdout.splitlines() if not l.startswith('time')]
    report = open(a.report, 'a') if a.report else None
    def verdict(path, v):
        if report: report.write('%s\t%s\n' % (path, v))
    if len(got) != len(tests):
        print('the runner gave %d results for %d: %s' % (len(got), len(tests), out.stderr[-2000:]))
        for i, (_, _, path) in enumerate(tests): verdict(path, 'not-run' if i >= len(got) else 'unchecked')
        return 1
    bad = refused = 0
    for (t, want, path), g in zip(tests, got):
        if g.startswith('refused'):
            # Only a dispatch past what every API promises may be refused, and only for the device's limits.
            core = not a.wide or __import__('wide').core(t)
            if core: bad += 1; print('REFUSED within the promised limits', path, t.get('family'), t['gs']); verdict(path, 'refused')
            else: refused += 1; verdict(path, 'refused-past-limits')
            continue
        parts = [p.split() for p in g.split('|')][:len(t['handles'])]
        res = [[int(x, 16) for x in p] for p in parts]
        exp = [want[h] for h in t['handles']]
        verdict(path, 'pass' if res == exp else 'mismatch')
        if res != exp:
            bad += 1
            if bad <= 3 and a.wide:
                d = [(s_, i) for s_ in range(len(exp)) for i in range(min(len(exp[s_]), len(res[s_]))) if exp[s_][i] != res[s_][i]]
                print('MISMATCH', path, t['family'], 'gs', t['gs'], 'groups', t['ngroups'], len(d), 'words differ, first',
                      [(s_, i, hex(res[s_][i]), hex(exp[s_][i])) for s_, i in d[:4]])
            elif bad <= 3 and not a.ops: print('MISMATCH', path, t, '\n want', exp, '\n got ', res)
            if a.ops:
                d = [i for i in range(len(exp[2])) if res[2][i] != exp[2][i]]
                print('MISMATCH', t['body'][2][2][3], len(d), [tuple(map(hex, (exp[0][i], exp[1][i], res[2][i], exp[2][i]))) for i in d[:4]])
    if a.wide:
        fams = sorted({t['family'] for t, _, _ in tests})
        print('wide set: %d dispatches (%s), %d past the device\'s limits and refused' % (len(tests), ', '.join(fams), refused))
    print('%d dispatches on the GPU, %d mismatches' % (len(tests) - refused, bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
