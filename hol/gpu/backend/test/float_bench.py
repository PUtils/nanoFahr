#!/usr/bin/env python3
"""How much the GPU's own float add, sub and mul (lower_kh T) save against the integer code (lower_kh F): five loops, each thread
running one float expression ITERS times on its own a, x and y, through a runner (metal_run, vk_run). Both kernels of a loop must
give the same words, and the GPU's time per dispatch is compared. With --code DIR the kernels are DIR/<loop>-hw.<target> and
DIR/<loop>-int.<target>, written by --hol's script from the HOL printers; without it the Python ports print them. Test code only.
Usage: float_bench.py --target metal|spirv --run RUNNER [--hol FILE --code DIR | --code DIR] [--iters N] [--groups N]"""
import argparse
import os
import random
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_gpu as cg   # noqa: E402
import holgen            # noqa: E402
import lower             # noqa: E402

G = ('GlobalId',)
R = lambda r: ('Reg', r)                      # noqa: E731
FADD, FMUL, FDIV, FSQRT = 19, 21, 22, 4
LOOPS = {
    'add': ('Bin', FADD, R(0), R(2)),
    'mul': ('Bin', FMUL, R(0), R(1)),
    'muladd': ('Bin', FADD, ('Bin', FMUL, R(0), R(1)), R(2)),
    'div': ('Bin', FDIV, R(2), ('Bin', FADD, R(0), R(2))),
    'sqrt': ('Un', FSQRT, ('Bin', FADD, R(0), R(2))),
}


def body(e):
    load = ('Seq', ('Load', 0, ('Buf', 0), G), ('Seq', ('Load', 1, ('Buf', 1), G), ('Load', 2, ('Buf', 2), G)))
    return ('Seq', load, ('Seq', ('Loop', 3, 0, ('Set', 0, e)), ('Store', ('Buf', 0), G, R(0))))


def fbits(f): return struct.unpack('<I', struct.pack('<f', f))[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--target', default='metal', choices=['metal', 'spirv'])
    ap.add_argument('--run')
    ap.add_argument('--hol')
    ap.add_argument('--code')
    ap.add_argument('--iters', type=int, default=1000)
    ap.add_argument('--groups', type=int, default=256)
    ap.add_argument('--reps', type=int, default=5)
    a = ap.parse_args()
    gs, n = 64, 64 * a.groups
    r = random.Random(1)
    xs = [fbits(r.uniform(1.0, 2.0)) for _ in range(n)]
    ms = [fbits(r.uniform(0.9999, 1.0001)) for _ in range(n)]
    ys = [fbits(r.uniform(1e-4, 1e-3)) for _ in range(n)]
    d = a.code or tempfile.mkdtemp()
    tests, kernels = [], []
    for name, e in LOOPS.items():
        t = dict(body=body(e), wsize=0, bufs=[xs, ms, ys], handles=[0, 1, 2], bounds=[a.iters], ngroups=a.groups, gs=gs)
        for hw in (True, False):
            p = os.path.join(d, '%s-%s.%s' % (name, 'hw' if hw else 'int', a.target))
            kernels.append((p, t, hw))
            if not a.code: cg.write_kernel(a.target, p, lower.lower_k(t['body'], 0, 3, hw), 3)
        tests.append((name, t))
    if a.hol:
        out = []
        for p, t, hw in kernels:
            holgen.HW = (a.target,) if hw else ()
            out.append(holgen.script(a.target, [(p, t)]))
        open(a.hol, 'w').write(''.join(out))
        return 0
    lines = [cg.job(p, t, reps=a.reps, target=a.target) for p, t, hw in kernels]
    res = subprocess.run(a.run.split(), input='\n'.join(lines) + '\n', capture_output=True, text=True)
    got = res.stdout.splitlines()
    if len(got) != 2 * len(kernels): print('runner gave', len(got), 'lines:', res.stderr[-1500:]); return 1
    print('%-8s %12s %12s %8s' % ('loop', 'hardware ms', 'integer ms', 'faster'))
    bad = 0
    for i, (name, t) in enumerate(tests):
        hw_out, hw_t, int_out, int_t = got[4 * i], got[4 * i + 1], got[4 * i + 2], got[4 * i + 3]
        same = hw_out == int_out
        bad += not same
        th, ti = float(hw_t.split()[1]) * 1e3, float(int_t.split()[1]) * 1e3
        print('%-8s %12.3f %12.3f %7.1fx%s' % (name, th, ti, ti / th, '' if same else '  RESULTS DIFFER'))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
