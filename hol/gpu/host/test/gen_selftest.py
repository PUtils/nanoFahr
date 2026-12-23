#!/usr/bin/env python3
"""Writes selftest.h, the suite a device runs the first time it uses a backend (host.c, fg_open): each float operation on every pair
of edge values and on random ones, random kernels with and without floats, a reduction through workgroup memory, dispatches that
name a buffer in two slots, each atomic contended in both memory spaces, and barriers across subgroups in 128-thread workgroups, with the buffers FahrGPU's definition (check.py, checkops.py) gives. Usage: gen_selftest.py > selftest.h.
Test code only; the header it writes is what the host carries."""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '..', '..', 'backend', 'test'), os.path.join(HERE, '..', '..', 'interp', 'test')]
import check                     # noqa: E402
import check_gpu as cg           # noqa: E402
from checkload import enc_s      # noqa: E402


def cases():
    r = random.Random(20261213)
    for t, want in cg.ops_tests(r, 12):
        yield t, want
    for floats, alias, n in ((False, False, 10), (True, False, 10), (False, True, 6), (True, True, 4)):
        check.gen_exp = cg.gen_exp_floats if floats else cg._gen_exp
        k = 0
        while k < n:
            t = check.gen_test(r)
            if not cg.fits(t, alias) or not cg.kok(t['body']): continue
            if alias and len(set(t['handles'])) == len(t['handles']): continue
            want, ok = cg.traced(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs'])
            if not ok: continue
            k += 1
            yield t, want
    check.gen_exp = cg._gen_exp
    for gs, ng in ((64, 4), (32, 2)):
        t = dict(body=check.reduction(gs), wsize=gs, bufs=[[r.getrandbits(16) for _ in range(gs * ng)], [0]], handles=[0, 1], bounds=[],
                 ngroups=ng, gs=gs)
        want, ok = cg.traced(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs'])
        assert ok
        yield t, want
    # Each atomic, contended by every thread of two 64-thread workgroups, on a workgroup word and on buffer words, and a reduction and
    # a rotation across 128-thread workgroups (wide.py).
    import wide
    for t in wide.tests(r, full=False):
        want, ok = cg.traced(t['body'], t['wsize'], t['bufs'], t['handles'], t['bounds'], t['ngroups'], t['gs'])
        assert ok
        yield t, want


def main():
    out = ['/* Written by test/gen_selftest.py: the self-test a device runs before a backend is used on it. Each case is a kernel\'s\n'
           '   words, its dispatch, and each slot\'s buffer before and after, as FahrGPU\'s definition gives them; first[s] is the first\n'
           '   slot naming the same buffer as slot s, and only first slots have words. Equal buffers are written once. */\n'
           '#include <stdint.h>\n\n']
    names = {}

    def arr(ws):
        key = tuple(ws)
        if key not in names:
            names[key] = 'w%d' % len(names)
            out.append('static const uint32_t %s[] = {%s};\n' % (names[key], ','.join('%#x' % w for w in ws) or '0'))
        return names[key]

    rows = []
    for t, want in cases():
        h = t['handles']
        first = [h.index(x) for x in h]
        ins = [arr(t['bufs'][h[s]]) if first[s] == s else '0' for s in range(len(h))]
        outs = [arr(want[h[s]]) if first[s] == s else '0' for s in range(len(h))]
        rows.append('    {%s, sizeof %s / 4, %d, %d, %d, {%s}, {%s}, {%s}, {%s}, %s, %d},\n' % (
            arr([t['wsize']] + enc_s(t['body'])), arr([t['wsize']] + enc_s(t['body'])), t['ngroups'], t['gs'], len(h),
            ', '.join(str(len(t['bufs'][x])) for x in h), ', '.join(map(str, first)), ', '.join(ins), ', '.join(outs),
            arr(list(t['bounds'])), len(t['bounds'])))
    out.append('\n#define FG_SELFTEST_SLOTS 4\n\nstatic const struct fg_selftest_case {\n    const uint32_t *kernel;\n'
               '    uint32_t kernel_words, ngroups, gs, nslots;\n    uint32_t lens[FG_SELFTEST_SLOTS], first[FG_SELFTEST_SLOTS];\n'
               '    const uint32_t *in[FG_SELFTEST_SLOTS], *out[FG_SELFTEST_SLOTS];\n    const uint32_t *bounds;\n    uint32_t nbounds;\n'
               '} fg_selftest[] = {\n' + ''.join(rows) + '};\n')
    sys.stdout.write(''.join(out))


if __name__ == '__main__':
    main()
