#!/usr/bin/env python3
"""fahrdraw's raster and tiled kernels through a backend (MSL, WGSL, HLSL or SPIR-V), against FahrGPU's interpreter: word for
word on test_raster's and test_image's random scenes, then one big scene for timing. --hol and
--code are check_gpu.py's: the first writes a HOL script that writes both kernels' code, the second runs that code. Test code only.
Usage: fahrdraw_gpu.py --target metal|wgsl|hlsl|spirv (--hol FILE --code DIR | --run 'runner command' [--code DIR]) [--count N]
       [--big W H N] [--fahrdraw DIR]"""
import argparse
import os
import random
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ap = argparse.ArgumentParser()
ap.add_argument('--target', default='metal', choices=['metal', 'wgsl', 'hlsl', 'spirv'])
ap.add_argument('--run')
ap.add_argument('--hol')
ap.add_argument('--code')
ap.add_argument('--count', type=int, default=100)
ap.add_argument('--fgtr', help='write the kernels with fgtr, the proved translator (check_gpu.py --fgtr)')
ap.add_argument('--big', type=int, nargs=3, default=[320, 200, 200])
ap.add_argument('--fahrdraw', default=os.path.join(HERE, '..', '..', '..', '..', '..', 'fahrdraw'))
a = ap.parse_args()
FD = os.path.abspath(a.fahrdraw)
sys.path[:0] = [os.path.join(FD, 'tools'), os.path.join(FD, 'tests'), HERE]
from fdtools import bins as B, commands as C, interp, kernel   # noqa: E402
from test_raster import scene                                    # noqa: E402
from test_image import iscene                                    # noqa: E402
import lower                                                     # noqa: E402
from check_gpu import write_kernel                               # noqa: E402
import holgen                                                    # noqa: E402

GS = 64
tmp = tempfile.mkdtemp()


def kfile(name, body, nh):
    p = os.path.join(a.code or tmp, '%s.%s' % (name, a.target))
    if not a.code: write_kernel(a.target, p, lower.lower_k(body, 0, nh, a.target in holgen.HW), nh, dict(body=body, wsize=0, gs=GS), a.fgtr)
    return p


RK, TK = kernel.raster(), kernel.tiled()
RP, TP = kfile('raster', RK, 3), kfile('tiled', TK, 4)
if a.hol:
    open(a.hol, 'w').write(holgen.script(a.target, [(p, dict(body=k, wsize=0, handles=list(range(nh)), gs=GS))
                                                    for p, k, nh in ((RP, RK, 3), (TP, TK, 4))]))
    sys.exit(0)


def job(path, bufs, bounds, npix, reps):
    ng = (npix + GS - 1) // GS
    info = ([GS, ng] if a.target in ('wgsl', 'hlsl') else []) + [len(b) for b in bufs] + bounds
    parts = ['%s %d %d %d %d' % (path, GS, ng, len(bufs), reps)]
    for b in bufs + [info]: parts.append(' '.join([str(len(b))] + ['%x' % x for x in b]))
    return ' '.join(parts)


def gpu(lines):
    out = subprocess.run(a.run.split(), input='\n'.join(lines) + '\n', capture_output=True, text=True)
    res, times = [], []
    for l in out.stdout.splitlines():
        if l.startswith('time'): times.append(float(l.split()[1]))
        else: res.append([[int(x, 16) for x in p.split()] for p in l.split('|')])
    if len(res) != len(lines): raise RuntimeError(out.stderr[-1500:])
    return res, times


def setup(name, words, img, src, binsize):
    w, h, cmds = C.check(words, len(src))
    if name == 'raster':
        return [list(words), list(img), list(src)], [len(cmds), kernel.MAX_STOPS - 1], (words, img, None, None, src), w * h
    bw = B.bins(words, binsize, len(src))
    return [list(words), list(img), list(src), bw], [bw[3], kernel.MAX_STOPS - 1], (words, img, [bw], bw[3], src), w * h


r = random.Random(1)
scenes = []
for _ in range(a.count):
    if r.random() < 0.5: (words, img), src = scene(r), [0]
    else: words, img, src = iscene(r)
    scenes.append((words, img, src))

bad_all = 0
for name, K, P in (('raster', RK, RP), ('tiled', TK, TP)):
    jobs, lines = [], []
    for words, img, src in scenes:
        bufs, bounds, ij, npix = setup(name, words, img, src, r.choice([1, 4, 8, 16, 64]))
        jobs.append(ij)
        lines.append(job(P, bufs, bounds, npix, 1))
    want = interp.run(jobs, K)
    got, _ = gpu(lines)
    bad = sum(1 for wv, g in zip(want, got) if g[1] != wv)
    bad_all += bad
    print('%s: %d scenes, %d differ from the interpreter' % (name, len(scenes), bad))

# One big scene, for timing.
W, H, N = a.big
r = random.Random(7)
def col(): return C.rgba(r.randrange(256), r.randrange(256), r.randrange(256), r.choice([255, r.randrange(256)]))
cmds = [('clear', C.rgba(20, 24, 40, 255)), ('blend', 1)]
for _ in range(N):
    if r.random() < 0.3:
        xs, ys = sorted(r.randrange(W) for _ in range(2)), sorted(r.randrange(H) for _ in range(2))
        cmds.append(('rect', xs[0], ys[0], xs[1], ys[1], col()))
    else:
        cx, cy, s = r.randrange(W * 16), r.randrange(H * 16), r.randrange(80, 1600)
        v = [min(max(cx + r.randrange(-s, s), 0), W * 16 - 1) if i % 2 == 0 else min(max(cy + r.randrange(-s, s), 0), H * 16 - 1)
             for i in range(6)]
        cmds.append(('tri', *v, col()))
words = C.encode(W, H, cmds)
for name, K, P in (('raster', RK, RP), ('tiled', TK, TP)):
    bufs, bounds, ij, npix = setup(name, words, [0] * (W * H), [0], 16)
    t0 = time.time(); want = interp.run([ij], K)[0]; ti = time.time() - t0
    (got,), times = gpu([job(P, bufs, bounds, npix, 20)])
    ok = got[1] == want
    bad_all += not ok
    print('%s %dx%d, %d commands: %s the interpreter; interpreter %.2f s, GPU %.3f ms per dispatch'
          % (name, W, H, len(cmds), 'equals' if ok else 'DIFFERS from', ti, times[0] * 1e3))
sys.exit(1 if bad_all else 0)
