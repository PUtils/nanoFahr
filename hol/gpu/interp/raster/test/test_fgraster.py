#!/usr/bin/env python3
"""fgraster against fahrdraw (with --fd, through the draw seam's fd_init, fd_check and fd_raster, as the draw runner calls them): every answer against fahrdraw's own fd_check (libfahrdraw, through ctypes), and every image against
fahrdraw's interpreter run (tools/fdtools/interp.py, FahrGPU's interpreter as fahrdraw's tests run it), word for word. The scenes are
fahrdraw's random test scenes, black-and-white rectangle scenes, the same buffers cut, run on or with a word changed, and buffers
that read a sources buffer, which fgraster does not have. Usage: test_fgraster.py --run build/fgr_run --fahrdraw DIR [--count N]
[--seed S]. Test code only."""
import argparse
import ctypes
import os
import random
import subprocess
import sys
import time

ap = argparse.ArgumentParser()
ap.add_argument('--run', required=True)
ap.add_argument('--fahrdraw', required=True)
ap.add_argument('--count', type=int, default=60)
ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--fd', action='store_true', help='the draw seam: fd_init, fd_check with no sources, fd_raster')
a = ap.parse_args()
FD = os.path.abspath(a.fahrdraw)
sys.path[:0] = [os.path.join(FD, 'tools'), os.path.join(FD, 'tests')]
from fdtools import commands as C, interp    # noqa: E402
from test_raster import scene                # noqa: E402
from test_image import iscene                # noqa: E402

lib = ctypes.CDLL(os.path.join(FD, 'build', 'libfahrdraw.dylib' if sys.platform == 'darwin' else 'libfahrdraw.so'))
class Info(ctypes.Structure):
    _fields_ = [('width', ctypes.c_uint32), ('height', ctypes.c_uint32), ('commands', ctypes.c_uint32)]
assert lib.fd_init(ctypes.c_uint64(1 << 20)) == 0

def fd_check(words):
    arr = (ctypes.c_uint32 * max(len(words), 1))(*words)
    info = Info()
    r = lib.fd_check(arr, ctypes.c_size_t(len(words)), ctypes.c_size_t(0 if a.fd else 1), ctypes.byref(info))
    return r, info.width, info.height

def bw_scene(r):
    w, h = r.randrange(1, 120), r.randrange(1, 90)
    white, black = C.rgba(255, 255, 255, 255), C.rgba(0, 0, 0, 255)
    cmds = [('clear', black)]
    for _ in range(r.randrange(0, 40)):
        xs, ys = sorted(r.randrange(w + 1) for _ in range(2)), sorted(r.randrange(h + 1) for _ in range(2))
        cmds.append(('rect', xs[0], ys[0], xs[1], ys[1], white))
    return C.encode(w, h, cmds)

r = random.Random(a.seed)
bufs = []
for i in range(a.count):
    k = i % 3
    if k == 0: bufs.append(bw_scene(r))
    elif k == 1: bufs.append(list(scene(r)[0]))
    else: bufs.append(list(iscene(r)[0]))          # reads a sources buffer: refused with 13
for b in list(bufs[:a.count // 2]):
    c = r.random()
    if c < 0.3: bufs.append(b[:-1])
    elif c < 0.5: bufs.append(b + [0])
    else:
        b = list(b); j = r.randrange(len(b)); b[j] = r.choice([0, 1, 7, 2049, 0xFFFFFFFF, r.getrandbits(32)]); bufs.append(b)

jobs = []
for b in bufs:
    want_r, w, h = fd_check(b)
    jobs.append((b, want_r, w, h, w * h))
if not a.fd:
    room = [j for j in jobs if j[1] == 0][0]
    jobs.append((room[0], 34, room[2], room[3], room[4] - 1))   # one pixel short of room

lines = ['%d %s' % (cap if want == 34 else 4194304, ' '.join('%x' % x for x in b)) for b, want, w, h, cap in jobs]
t0 = time.time()
out = subprocess.run([a.run] + (['fd'] if a.fd else []), input='\n'.join(lines) + '\n', capture_output=True, text=True)
elapsed = time.time() - t0
got = out.stdout.splitlines()
fails = 0
if not got or got[0] != 'misuse ok':
    print('\n'.join(l for l in got if l.startswith('misuse'))); fails += 1
got = [l for l in got if not l.startswith('misuse')]
if len(got) != len(jobs):
    sys.exit('fgr_run gave %d answers for %d buffers: %s' % (len(got), len(jobs), out.stderr[-500:]))
ran = [j for j in jobs if j[1] == 0]
want_img = interp.run([(b, [0] * (w * h)) for b, _, w, h, _ in ran])
imgs = iter(want_img)
refused = drawn = 0
for (b, want, w, h, cap), g in zip(jobs, got):
    f = [int(x) for x in g.split()[:3]]
    pix = [int(x, 16) for x in g.split()[3:]]
    if f[0] != want:
        print('answer %d, fd_check %d' % (f[0], want)); fails += 1; continue
    if want == 0:
        drawn += 1
        if (f[1], f[2]) != (w, h) or pix != next(imgs):
            print('a %dx%d image differs from fahrdraw\'s interpreter run' % (w, h)); fails += 1
    else:
        refused += 1
        if want == 34 and (f[1], f[2]) != (w, h): print('room refusal without the size'); fails += 1
        if any(p != 0xABABABAB for p in pix): print('a refusal wrote pixels'); fails += 1
print(('fd seam: ' if a.fd else '') + '%d buffers: %d drawn equal to fahrdraw\'s interpreter, %d refused as fd_check refuses them; %d wrong; %.2f s'
      % (len(jobs), drawn, refused, fails, elapsed))
sys.exit(1 if fails else 0)
