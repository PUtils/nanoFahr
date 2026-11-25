# The four bench/programs workloads in plain Python, as bench/native.c writes them, for comparing interpreters. 64-bit wrapping is
# done with & M, which C and Lua get for free. Usage: python3 workloads.py [RUNS]
import sys, time
M = (1 << 64) - 1

def sieve():
    n = 65536
    mem = bytearray(n)
    count = 0
    for rep in range(200):
        for i in range(n):
            mem[i] = 0
        count = 0
        i = 2
        while i < n:
            if mem[i] == 0:
                count += 1
                m = i * i
                while m < n:
                    mem[m] = 1
                    m += i
            i += 1
    return count

def matmul():
    N = 100
    last = 0
    for rep in range(25, 0, -1):
        a = [[i + j + rep for j in range(N)] for i in range(N)]
        b = [[(i ^ j) + 1 for j in range(N)] for i in range(N)]
        c = [[0] * N for _ in range(N)]
        for i in range(N):
            ci = c[i]; ai = a[i]
            for k in range(N):
                x = ai[k]; bk = b[k]
                for j in range(N):
                    ci[j] = (ci[j] + bk[j] * x) & M
        last = c[N - 1][N - 1]
    return last

def fib(n):
    if n < 2:
        return n
    return fib(n - 1) + fib(n - 2)

def fib35():
    return fib(35)

def hashw():
    n = 65536
    mem = bytearray(n)
    x = 12345
    for i in range(n):
        x = (x * 1103515245 + 1) & M
        mem[i] = x & 255
    h = 0
    for rep in range(600):
        h = 0xCBF29CE484222325
        for i in range(n):
            h = ((h ^ mem[i]) * 0x100000001B3) & M
        mem[h & 65535] = h & 255
    return h

runs = int(sys.argv[1]) if len(sys.argv) > 1 else 1
for name, f in [("sieve", sieve), ("matmul", matmul), ("fib", fib35), ("hash", hashw)]:
    best = None
    for _ in range(runs):
        t0 = time.process_time(); r = f(); t = time.process_time() - t0
        best = t if best is None else min(best, t)
    print(f"{name:7} {best:9.3f} s  {r}", flush=True)
