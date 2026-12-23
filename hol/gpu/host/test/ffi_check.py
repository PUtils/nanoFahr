#!/usr/bin/env python3
"""The host through the channel's FFI calls (fahrgpu_ffi.c), against FahrGPU's definition: random kernels from check.py, aliased slots
included, packed as chan.pnk packs them under the ABI in fahrgpu_ffi.c (each buffer staged once, a slot map, the bounds), loaded with
@fg_load and dispatched with @fg_dispatch through test/ffi_run. Every dispatch the host takes must leave the definition's buffers; one
it refuses (a nonzero status) must leave the array as it was. Usage: ffi_check.py --run 'test/ffi_run metal' [--count N] [--seed S]
[--floats]. FAHRGPU_FGTR names the translator; test/fgtr_stub.py stands in for it. Test code only."""
import argparse
import os
import random
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '..', '..', 'backend', 'test'), os.path.join(HERE, '..', '..', 'interp', 'test')]
import check                     # noqa: E402
import check_gpu as cg           # noqa: E402
from checkload import enc_s      # noqa: E402

le = lambda ws: struct.pack('<%dI' % len(ws), *ws)


def pack(t, k):
    handles = t['handles']
    order = []
    for h in handles:
        if h not in order: order.append(h)
    staged = [t['bufs'][h] for h in order]
    conf = [k, t['ngroups'], t['gs'], len(handles), len(order)] + [order.index(h) for h in handles] + \
           [len(b) for b in staged] + [len(t['bounds'])] + list(t['bounds'])
    array = [0] + [w for b in staged for w in b]
    return le(conf), le(array), order


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run', required=True)
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--floats', action='store_true')
    a = ap.parse_args()
    r = random.Random(a.seed)
    if a.floats: check.gen_exp = cg.gen_exp_floats
    tests, lines = [], []
    while len(tests) < a.count:
        t = check.gen_test(r)
        if not cg.fits(t, True) or not cg.kok(t['body']): continue
        want, ok = cg.traced(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs'])
        if not ok: continue
        k = len(tests)
        lines.append('L %s %s' % (le([k, 0]).hex(), le([t['wsize']] + enc_s(t['body'])).hex()))
        conf, array, order = pack(t, k)
        lines.append('D %s %s' % (conf.hex(), array.hex()))
        tests.append((t, want, order, array))
    env = dict(os.environ)
    env.setdefault('FAHRGPU_FGTR', os.path.join(HERE, 'fgtr_stub.py'))
    out = subprocess.run(a.run.split(), input='\n'.join(lines) + '\n', capture_output=True, text=True, env=env)
    got = out.stdout.splitlines()
    if len(got) != len(tests):
        print('the runner gave %d results for %d: %s' % (len(got), len(tests), out.stderr[-2000:]))
        return 1
    bad = refused = 0
    for (t, want, order, array), g in zip(tests, got):
        b = bytes.fromhex(g)
        status = struct.unpack('<I', b[:4])[0]
        if status:
            refused += 1
            if b[4:] != array[4:]: bad += 1; print('REFUSED AND CHANGED', status, t)
            continue
        ws = list(struct.unpack('<%dI' % ((len(b) - 4) // 4), b[4:]))
        res, i = [], 0
        for h in order:
            res.append(ws[i:i + len(t['bufs'][h])]); i += len(t['bufs'][h])
        exp = [want[h] for h in order]
        if res != exp:
            bad += 1
            if bad <= 3: print('MISMATCH', t, '\n want', exp, '\n got ', res)
    print('%d dispatches through the FFI, %d refused, %d wrong' % (len(tests), refused, bad))
    return 1 if bad or refused else 0


if __name__ == '__main__':
    sys.exit(main())
