# Sieve below 65536, repeated 200 times, as bench/programs/sieve.nfahr. Prints the count of primes.
N = 65536
mem = bytearray(N)
count = 0
for rep in range(200):
    for i in range(N):
        mem[i] = 0
    count = 0
    for i in range(2, N):
        if mem[i] == 0:
            count += 1
            m = i * i
            while m < N:
                mem[m] = 1
                m += i
print(count)
