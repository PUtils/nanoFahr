# FNV-1a over a 64 KB buffer, 600 times, as bench/programs/hash.nfahr, in 64-bit arithmetic (masked). Prints the last hash.
N = 65536
M = (1 << 64) - 1
P = 0x100000001B3
mem = bytearray(N)
x = 12345
for i in range(N):
    x = (x * 1103515245 + 1) & M
    mem[i] = x & 255
h = 0
for rep in range(600):
    h = 0xCBF29CE484222325
    for i in range(N):
        h = ((h ^ mem[i]) * P) & M
    mem[h & 65535] = h & 255
print(h)
