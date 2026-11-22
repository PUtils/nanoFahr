#!/usr/bin/env python3
"""Differential test of the channel (chan.pnk) against chan_step and chan_io (gpuChannelScript.sml, gpuSysScript.sml), written out
here as defined, with check.py's FahrGPU dispatch.

Each session is a fresh GPU with a random grant and a run of random calls: creates, uploads, kernels loaded (some cut, run on, with a
bad word, or a barrier inside an if), dispatches (on kernels and buffers that exist or not, over the work or the cells), downloads,
presents, and calls the registers do not name. After every call the reply, the bytes answered and the image presented must be the
definition's. Usage: checkchan.py --vm ./chantest [--count N] [--seed S]. Test code only.
"""
import argparse
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'interp', 'test'))
from check import dispatch, gen_test, regs_of, sdepth  # noqa: E402
from checkload import enc_s, scells  # noqa: E402

M32 = 0xFFFFFFFF
TOP = 1 << 63
CODE = {'NoBuffer': 1, 'NoKernel': 2, 'NoRoom': 3, 'OutOfRange': 4, 'BadKernel': 5, 'TooMuchWork': 6, 'BadShape': 7}

# ---- The kernel format read back, as dec_kernel ----

def dec_space(ws, i):
    if i >= len(ws): return None
    return (('Shared',) if ws[i] == 0 else ('Buf', ws[i] - 1)), i + 1

def dec_exp(ws, i):
    if i >= len(ws): return None
    t = ws[i]; i += 1
    if t in (0, 1):
        if i >= len(ws): return None
        return (('Const' if t == 0 else 'Reg'), ws[i]), i + 1
    if 2 <= t <= 6: return (['GlobalId', 'LocalId', 'GroupId', 'GroupSize', 'NumGroups'][t - 2],), i
    if t == 7:
        if i >= len(ws) or ws[i] >= 9: return None
        r = dec_exp(ws, i + 1)
        return None if r is None else (('Un', ws[i], r[0]), r[1])
    if t == 8:
        if i >= len(ws) or ws[i] >= 26: return None
        a = dec_exp(ws, i + 1)
        if a is None: return None
        b = dec_exp(ws, a[1])
        return None if b is None else (('Bin', ws[i], a[0], b[0]), b[1])
    return None

def dec_stmt(ws, i):
    if i >= len(ws): return None
    t = ws[i]; i += 1
    if t == 0: return ('Skip',), i
    if t == 5: return ('Barrier',), i
    if t == 1:
        if i >= len(ws): return None
        e = dec_exp(ws, i + 1)
        return None if e is None else (('Set', ws[i], e[0]), e[1])
    if t == 2:
        if i >= len(ws): return None
        sp = dec_space(ws, i + 1)
        if sp is None: return None
        e = dec_exp(ws, sp[1])
        return None if e is None else (('Load', ws[i], sp[0], e[0]), e[1])
    if t == 3:
        sp = dec_space(ws, i)
        if sp is None: return None
        a = dec_exp(ws, sp[1])
        if a is None: return None
        b = dec_exp(ws, a[1])
        return None if b is None else (('Store', sp[0], a[0], b[0]), b[1])
    if t == 4:
        if i >= len(ws) or ws[i] >= 8: return None
        sp = dec_space(ws, i + 1)
        if sp is None: return None
        a = dec_exp(ws, sp[1])
        if a is None: return None
        b = dec_exp(ws, a[1])
        return None if b is None else (('Atomic', ws[i], sp[0], a[0], b[0]), b[1])
    if t == 6:
        a = dec_stmt(ws, i)
        if a is None: return None
        b = dec_stmt(ws, a[1])
        return None if b is None else (('Seq', a[0], b[0]), b[1])
    if t == 7:
        e = dec_exp(ws, i)
        if e is None: return None
        a = dec_stmt(ws, e[1])
        if a is None: return None
        b = dec_stmt(ws, a[1])
        return None if b is None else (('If', e[0], a[0], b[0]), b[1])
    if t == 8:
        if i + 1 >= len(ws): return None
        s = dec_stmt(ws, i + 2)
        return None if s is None else (('Loop', ws[i], ws[i + 1], s[0]), s[1])
    return None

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

def dec_kernel(ws):
    if not ws: return None
    r = dec_stmt(ws, 1)
    if r is None or r[1] != len(ws) or not kok(r[0]): return None
    return dict(body=r[0], shared=ws[0])

# ---- The definition ----

def srank(bounds, s):
    k = s[0]
    if k in ('Seq', 'If'): return srank(bounds, s[-2]) + srank(bounds, s[-1]) + 1
    if k == 'Loop':
        b = bounds[s[2]] if s[2] < len(bounds) else 0
        return b * (srank(bounds, s[3]) + 2) + 2
    return 1

def nregs(s):
    return max(regs_of(s, set()) | {-1}) + 1

def scratch(k, gs):
    return gs * nregs(k['body']) + gs * sdepth(k['body']) * 5 + gs + k['shared']

class Gpu:
    def __init__(self, gr):
        self.gr = gr          # max_words, max_work, max_buffers, max_kernels, max_kernel_cells, max_scratch
        self.bufs, self.kernels, self.frame = [], [], None

    def kcells(self):
        return sum(scells(k['body']) + 8 for k in self.kernels)

    def step(self, op, mem, size):
        mw, mk, mb, mn, mc, ms = self.gr
        t = op[0]
        if t == 'Create':
            n = op[1]
            if sum(map(len, self.bufs)) + n <= mw and len(self.bufs) < mb:
                self.bufs.append([0] * n)
                return ('Handle', len(self.bufs) - 1), mem
            return ('Refused', 'NoRoom'), mem
        if t in ('Upload', 'Download'):
            _, b, off, a, ln = op
            if b >= len(self.bufs): return ('Refused', 'NoBuffer'), mem
            if not (off + ln <= len(self.bufs[b]) and a + 4 * ln <= size): return ('Refused', 'OutOfRange'), mem
            if t == 'Upload':
                for i in range(ln): self.bufs[b][off + i] = int.from_bytes(bytes(mem[a + 4 * i:a + 4 * i + 4]), 'little')
                return ('Ok',), mem
            mem = list(mem)
            for i in range(ln): mem[a + 4 * i:a + 4 * i + 4] = list(self.bufs[b][off + i].to_bytes(4, 'little'))
            return ('Ok',), mem
        if t == 'LoadKernel':
            _, a, ln = op
            if not (a + ln <= size and ln % 4 == 0): return ('Refused', 'OutOfRange'), mem
            ws = [int.from_bytes(bytes(mem[a + 4 * i:a + 4 * i + 4]), 'little') for i in range(ln // 4)]
            k = dec_kernel(ws)
            if k is None: return ('Refused', 'BadKernel'), mem
            if len(self.kernels) < mn and self.kcells() + scells(k['body']) + 8 <= mc:
                self.kernels.append(k)
                return ('Handle', len(self.kernels) - 1), mem
            return ('Refused', 'NoRoom'), mem
        if t == 'Dispatch':
            _, kh, ng, gs, hs, bs = op
            if kh >= len(self.kernels): return ('Refused', 'NoKernel'), mem
            if not all(h < len(self.bufs) for h in hs): return ('Refused', 'NoBuffer'), mem
            k = self.kernels[kh]
            if ng * gs * srank(bs, k['body']) > mk: return ('Refused', 'TooMuchWork'), mem
            if scratch(k, gs) > ms: return ('Refused', 'NoRoom'), mem
            if ng * gs:
                self.bufs = dispatch(k['body'], k['shared'], self.bufs, hs, bs, ng, gs)[0]
            return ('Ok',), mem
        if t == 'Present':
            _, b, w, h = op
            if b >= len(self.bufs): return ('Refused', 'NoBuffer'), mem
            if w * h <= len(self.bufs[b]):
                self.frame = (w, h, self.bufs[b][:w * h])
                return ('Ok',), mem
            return ('Refused', 'BadShape'), mem
        raise ValueError(t)

    def io(self, x5, inb, lim):
        """chan_io: the reply word and the bytes answered."""
        c, b, off, n = x5 & 255, (x5 >> 8) & 0xFFFFFF, x5 >> 32, x5 >> 8
        ln = len(inb)
        ws = [int.from_bytes(bytes(inb[4 * i:4 * i + 4]), 'little') for i in range(ln // 4)]
        op = None
        if c == 1: op = ('Create', n)
        elif c == 2: op = ('Upload', b, off, 0, ln // 4) if ln % 4 == 0 else None
        elif c == 3: op = ('LoadKernel', 0, ln)
        elif c == 4:
            if ln % 4 == 0 and len(ws) >= 4 and ws[3] <= len(ws) - 4:
                op = ('Dispatch', ws[0], ws[1], ws[2], ws[4:4 + ws[3]], ws[4 + ws[3]:])
        elif c == 5: op = ('Download', b, off, 0, lim // 4)
        elif c == 6: op = ('Present', b, ws[0], ws[1]) if ln % 4 == 0 and len(ws) == 2 else None
        if op is None: return TOP | CODE['BadShape'], b''
        size = max(ln, lim)
        mem = list(inb) + [0] * (size - ln)
        r, mem = self.step(op, mem, size)
        word = r[1] if r[0] == 'Handle' else 0 if r[0] == 'Ok' else TOP | CODE[r[1]]
        out = bytes(mem[:4 * op[4]]) if op[0] == 'Download' and r[0] == 'Ok' else b''
        return word, out

# ---- Sessions ----

def words_bytes(ws):
    return b''.join((w & M32).to_bytes(4, 'little') for w in ws)

def gen_session(r, sw):
    gr = (r.choice([0, 8, 40, 200, 200]), r.choice([0, 5, 60, 400, 1 << 20, 1 << 20]), r.choice([0, 1, 3, 6, 6]),
          r.choice([0, 1, 2, 4, 4]), r.choice([0, 20, 120, 600, 3000, 3000]), r.choice([0, 10, 60, 400, 3000, 3000]))
    calls, slots = [], [1]
    # Most sessions make buffers and load kernels first, so that dispatches find them.
    warm = [0.05] * r.randrange(0, 4) + [0.4] * r.randrange(0, 3) if r.random() < 0.8 else []
    for i in range(r.randrange(10, 40)):
        c = warm[i] if i < len(warm) else r.random()
        if c < 0.15:
            calls.append((1 | (r.choice([0, 1, 4, 16, 33, 1000]) << 8), b'', 0))
        elif c < 0.3:
            n = r.choice([0, 1, 3, 8, 16])
            data = words_bytes([r.getrandbits(32) for _ in range(n)])
            if r.random() < 0.05: data += b'\x01'
            x5 = 2 | (r.randrange(4) << 8) | (r.choice([0, 0, 1, 5, 30]) << 32)
            calls.append((x5, data, 0))
        elif c < 0.5:
            t = gen_test(r)
            ws = [t['wsize']] + enc_s(t['body'])
            if r.random() < 0.15:
                ws = ws + [0] if r.random() < 0.3 else ws[:-1] if r.random() < 0.5 else \
                    [w if r.random() > 0.2 else r.choice([9, 26, 0xFFFFFFFF, 5]) for w in ws]
            data = words_bytes(ws)
            if r.random() < 0.03: data = data[:-1]
            if len(data) > 4 * sw: continue
            calls.append((3, data, 0))
            slots.append(len(t['handles']))
        elif c < 0.75:
            kh = r.choice([0, 0, 0, 1, 1, 2, 7])
            ng, gs = r.choice([0, 1, 2, 2, 3]), r.choice([0, 1, 2, 4, 4])
            hs = [r.choice([0, 0, 1, 1, 2, 5]) for _ in range(r.choice(slots + slots + [0, 2]))]
            bs = [r.randrange(4) for _ in range(r.randrange(0, 4))]
            ws = [kh, ng, gs, len(hs)] + hs + bs
            if r.random() < 0.05: ws[3] = len(hs) + len(bs) + 1
            data = words_bytes(ws)
            if r.random() < 0.05: data = data[:r.randrange(len(data))]
            calls.append((4, data, 0))
        elif c < 0.9:
            x5 = 5 | (r.randrange(4) << 8) | (r.choice([0, 0, 2, 9]) << 32)
            calls.append((x5, b'', r.choice([0, 3, 4, 16, 48, 64])))
        elif c < 0.97:
            data = words_bytes([r.choice([0, 1, 2, 4]), r.choice([0, 1, 3])])
            if r.random() < 0.1: data = data[:4]
            calls.append((6 | (r.randrange(4) << 8), data, 0))
        else:
            calls.append((r.choice([0, 7, 255, 1 << 40]), words_bytes([1, 2]), 8))
    return gr, calls

def rich_session(r, sw):
    """A generous grant, the gen_test kernels loaded whole, their buffers made and filled, dispatched, and every buffer read back."""
    calls = []
    work, cells, scr = 1 << 20, 6000, 6000
    for i in range(r.randrange(1, 4)):
        t = gen_test(r)
        if i == 0:
            # The limits at exactly what this dispatch needs, or one less, so that the boundaries are tested.
            k = dict(body=t['body'], shared=t['wsize'])
            need_w = t['ngroups'] * t['gs'] * srank(t['bounds'], t['body'])
            need_c = scells(t['body']) + 8
            need_s = scratch(k, t['gs'])
            work = r.choice([need_w, need_w - 1, work])
            cells = r.choice([need_c, need_c - 1, cells])
            scr = r.choice([need_s, need_s - 1, scr])
        ws = [t['wsize']] + enc_s(t['body'])
        if len(ws) * 4 > 4 * sw: continue
        calls.append((3, words_bytes(ws), 0))
        made = []
        for b in t['bufs']:
            calls.append((1 | (len(b) << 8), b'', 0))
            made.append(len(b))
            if b: calls.append((2 | ((len(made) - 1) << 8), words_bytes(b), 0))
        calls.append(('FIX', t, len(made)))
    return (400, work, 8, 4, cells, scr), calls

def resolve(calls):
    """Rich sessions name their buffers and kernels by order of creation; give each call its numbers."""
    out, nb, nk = [], 0, 0
    for c in calls:
        x5 = c[0]
        if x5 == 'FIX':
            t, n = c[1], c[2]
            first = nb - n
            for x in out[::-1]:
                if isinstance(x[0], int) and x[0] & 255 == 2 and x[3] is not None:
                    x[0] = (x[0] & ~(0xFFFFFF << 8)) | ((first + ((x[0] >> 8) & 0xFFFFFF)) << 8); x[3] = None
            hs = [first + h for h in t['handles']]
            ws = [nk - 1, t['ngroups'], t['gs'], len(hs)] + hs + t['bounds']
            out.append([4, words_bytes(ws), 0, None])
            for j in range(n):
                ln = len(t['bufs'][j])
                out.append([5 | ((first + j) << 8), b'', 4 * ln, None])
            continue
        if x5 & 255 == 1: nb += 1
        if x5 & 255 == 3: nk += 1
        out.append([x5, c[1], c[2], x5 & 255 == 2 or None])
    return [tuple(x[:3]) for x in out]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--vm', required=True)
    ap.add_argument('--count', type=int, default=300)
    ap.add_argument('--seed', type=int, default=1)
    args = ap.parse_args()
    r = random.Random(args.seed)
    sw = 256
    lines, wants, ran = [], [], [0, 0]
    for _ in range(args.count):
        if r.random() < 0.5: gr, calls = rich_session(r, sw); calls = resolve(calls)
        else: gr, calls = gen_session(r, sw)
        lines.append('R %d %d %d %d %d %d %d' % (gr + (sw,)))
        g = Gpu(gr)
        for x5, data, lim in calls:
            xa = r.randrange(0, 64)
            ya = 4096 + r.randrange(0, 64)
            lines.append('C %d %d %d %d %d %s' % (x5, xa, len(data), ya, lim, data.hex()))
            before = [list(b) for b in g.bufs]
            word, out = g.io(x5, list(data), lim)
            if x5 & 255 == 4 and word == 0: ran[0] += 1; ran[1] += g.bufs != before
            fr = '0' if g.frame is None else ' '.join(['1', str(g.frame[0]), str(g.frame[1])] + ['%x' % v for v in g.frame[2]])
            wants.append(('%x %s %s' % (word, out.hex() or '-', fr), (x5, data.hex(), lim)))
    out = subprocess.run([args.vm], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=600)
    got = out.stdout.splitlines()
    if len(got) != len(wants):
        print('harness gave %d results for %d calls; stderr: %s' % (len(got), len(wants), out.stderr[-500:]))
        return 1
    bad = 0
    tally = {}
    for (want, call), have in zip(wants, got):
        key = want.split()[0]
        tally[key] = tally.get(key, 0) + 1
        if have != want:
            bad += 1
            if bad <= 5: print('MISMATCH call %s\n  want %s\n  have %s' % (call, want[:300], have[:300]))
    print('%d dispatches done, %d of them changing a buffer' % tuple(ran))
    print('%d sessions, %d calls, %d wrong; replies: %s' % (args.count, len(wants), bad,
          ', '.join('%s %d' % kv for kv in sorted(tally.items(), key=lambda kv: -kv[1])[:12])))
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
