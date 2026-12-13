#!/usr/bin/env python3
"""A stand-in for fgtr (hol/gpu/backend/fgtr), for testing the host before fgtr is built: the same input and output, through the Python
ports of the lowering and the printers (lower.py, msl.py, spirv.py), which the backend tests check against the HOL ones. It reads
little-endian words on standard input: the language (0 MSL, 1 SPIR-V), 1 for lower_kh T or 0 for F, the buffer count, the workgroup
size, then the kernel's words. It writes a word, how many bounds the kernel reads, then the code. It does not check kernel_ok, as fgtr
(through dec_kernel) does. Test code only."""
import os
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '..', '..', 'backend', 'test'), os.path.join(HERE, '..', '..', 'interp', 'test')]
import lower  # noqa: E402

ETAG = {2: 'GlobalId', 3: 'LocalId', 4: 'GroupId', 5: 'GroupSize', 6: 'NumGroups'}


def dec_e(ws, i):
    t = ws[i]
    if t in (0, 1): return (('Const', 'Reg')[t], ws[i + 1]), i + 2
    if t in ETAG: return (ETAG[t],), i + 1
    if t == 7:
        e, j = dec_e(ws, i + 2)
        return ('Un', ws[i + 1], e), j
    if t == 8:
        a, j = dec_e(ws, i + 2)
        b, j = dec_e(ws, j)
        return ('Bin', ws[i + 1], a, b), j
    raise ValueError('exp tag %d' % t)


def space(w): return ('Shared',) if w == 0 else ('Buf', w - 1)


def dec_s(ws, i):
    t = ws[i]
    if t == 0: return ('Skip',), i + 1
    if t == 5: return ('Barrier',), i + 1
    if t == 1:
        e, j = dec_e(ws, i + 2)
        return ('Set', ws[i + 1], e), j
    if t == 2:
        e, j = dec_e(ws, i + 3)
        return ('Load', ws[i + 1], space(ws[i + 2]), e), j
    if t == 3:
        a, j = dec_e(ws, i + 2)
        b, j = dec_e(ws, j)
        return ('Store', space(ws[i + 1]), a, b), j
    if t == 4:
        a, j = dec_e(ws, i + 3)
        b, j = dec_e(ws, j)
        return ('Atomic', ws[i + 1], space(ws[i + 2]), a, b), j
    if t == 6:
        a, j = dec_s(ws, i + 1)
        b, j = dec_s(ws, j)
        return ('Seq', a, b), j
    if t == 7:
        e, j = dec_e(ws, i + 1)
        a, j = dec_s(ws, j)
        b, j = dec_s(ws, j)
        return ('If', e, a, b), j
    if t == 8:
        s, j = dec_s(ws, i + 3)
        return ('Loop', ws[i + 1], ws[i + 2], s), j
    raise ValueError('stmt tag %d' % t)


def kb(s):
    if s[0] == 'Loop': return max(s[2] + 1, kb(s[3]))
    if s[0] in ('Seq', 'If'): return max(kb(x) for x in s[1:] if isinstance(x, tuple) and x[0] in
                                         ('Skip', 'Barrier', 'Set', 'Load', 'Store', 'Atomic', 'Seq', 'If', 'Loop'))
    return 0


def main():
    data = sys.stdin.buffer.read()
    ws = list(struct.unpack('<%dI' % (len(data) // 4), data[:len(data) // 4 * 4]))
    if len(ws) < 6: sys.exit('fgtr_stub: short input')
    lang, hw, nb, _gs, shared = ws[:5]
    body, end = dec_s(ws, 5)
    if end != len(ws): sys.exit('fgtr_stub: words left over')
    lk = lower.lower_k(body, shared, nb, hw != 0)
    if lk is None: sys.exit('fgtr_stub: the lowering refused it')
    out = sys.stdout.buffer
    out.write(struct.pack('<I', kb(body)))
    if lang == 0:
        import msl
        out.write(msl.kernel(lk, nb).encode())
    elif lang == 1:
        import spirv
        out.write(spirv.module(lk, nb))
    else:
        sys.exit('fgtr_stub: language %d is not built in' % lang)


if __name__ == '__main__':
    main()
