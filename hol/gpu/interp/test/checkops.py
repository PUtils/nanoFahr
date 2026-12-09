"""Checks gpuops.pnk's float operations against numpy's binary32 (round to nearest even, subnormals kept) on random and edge values.
Usage: python3 -I checkops.py --vm path/to/opstest --count N --seed S. Test code only."""
import argparse, random, subprocess, struct, sys
import numpy as np

NAN = 0x7FC00000
def f(b): return np.frombuffer(struct.pack('<I', b), dtype=np.float32)[0]
def bits(x): return struct.unpack('<I', np.float32(x).tobytes())[0]
def canon(b): return NAN if (b & 0x7FFFFFFF) > 0x7F800000 else b
def isnan(b): return (b & 0x7FFFFFFF) > 0x7F800000

def s32(b): return b - (1 << 32) if b & 0x80000000 else b

def f2i(b, uns):
    if isnan(b): return 0
    x = f(b)
    if np.isinf(x):
        v = -10**40 if x < 0 else 10**40
    else:
        import fractions
        fr = fractions.Fraction(float(x))
        v = int(fr)  # truncates toward zero
    lo, hi = (0, 2**32 - 1) if uns else (-2**31, 2**31 - 1)
    v = max(lo, min(hi, v))
    return v & 0xFFFFFFFF

def i2f(b, uns):
    v = b if uns else s32(b)
    # exact rounding through Python's float (binary64, exact for 32-bit ints) then to float32: double rounding is safe
    # here since the integer is exact in binary64.
    return bits(np.float32(float(v)))

def expect(kind, op, x, y):
    with np.errstate(all='ignore'):
        if kind == 0:
            if op == 4: return canon(bits(np.sqrt(f(x))))
            if op == 5: return f2i(x, False)
            if op == 6: return f2i(x, True)
            if op == 7: return i2f(x, False)
            if op == 8: return i2f(x, True)
        else:
            a, b = f(x), f(y)
            if op == 19: return canon(bits(a + b))
            if op == 20: return canon(bits(a - b))
            if op == 21: return canon(bits(a * b))
            if op == 22: return canon(bits(a / b))
            if op == 23: return int(a == b)
            if op == 24: return int(a < b)
            if op == 25: return int(a <= b)
    raise ValueError

EDGE = [0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000, 0x3F800000, 0xBF800000, 0x7F7FFFFF,
        0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001, 0xFFFFFFFF, 0x3F800001, 0x3FFFFFFF, 0x4B000000, 0x4AFFFFFF,
        0x4F000000, 0xCF000000, 0x4F800000, 0x4EFFFFFF, 0x34000000, 0x00000002, 0x00400000, 0x7FFFFFFF, 0x80000000 - 1, 2**31 - 1]

def rnd_val(r):
    c = r.random()
    if c < 0.15: return r.choice(EDGE)
    if c < 0.3: return r.getrandbits(32)
    if c < 0.45:  # small exponents and subnormals
        return (r.getrandbits(1) << 31) | (r.randrange(0, 30) << 23) | r.getrandbits(23)
    if c < 0.55:  # near overflow
        return (r.getrandbits(1) << 31) | (r.randrange(230, 255) << 23) | r.getrandbits(23)
    if c < 0.7:  # around 1, few significand bits
        return (r.getrandbits(1) << 31) | (r.randrange(110, 145) << 23) | (r.getrandbits(4) << r.randrange(0, 20))
    if c < 0.85:  # integers for conversions
        return r.getrandbits(r.randrange(1, 33))
    return (r.getrandbits(1) << 31) | (r.randrange(120, 160) << 23) | r.getrandbits(23)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--vm', required=True); ap.add_argument('--count', type=int, default=10000); ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    r = random.Random(a.seed)
    cases = []
    ops = [(0, o) for o in range(4, 9)] + [(1, o) for o in range(19, 26)]
    for _ in range(a.count):
        kind, op = r.choice(ops)
        x = rnd_val(r)
        y = rnd_val(r)
        if r.random() < 0.2 and kind == 1:  # nearby exponents, for cancellation and ties
            y = (x & 0xFF800000) ^ (r.getrandbits(1) << 31) | r.getrandbits(23)
        cases.append((kind, op, x, y))
    inp = ''.join(f'5 {k} {o} {x} {y} 0\n' for k, o, x, y in cases)
    out = subprocess.run([a.vm], input=inp, capture_output=True, text=True, check=True).stdout.split('\n')
    bad = 0
    for (k, o, x, y), line in zip(cases, out):
        got = int(line.split()[4], 16)
        want = expect(k, o, x, y)
        if got != want:
            bad += 1
            if bad <= 20: print(f'kind {k} op {o} x {x:08x} y {y:08x}: got {got:08x} want {want:08x}')
    print(f'{len(cases)} cases, {bad} wrong')
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    main()
