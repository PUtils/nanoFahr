# 100 by 100 integer matrix multiply, 25 times, as bench/programs/matmul.nfahr. Prints the last element written.
N = 100
a = [0] * (N * N)
b = [0] * (N * N)
c = [0] * (N * N)
last = 0
for rep in range(25, 0, -1):
    for i in range(N):
        for j in range(N):
            a[i * N + j] = i + j + rep
            b[i * N + j] = (i ^ j) + 1
            c[i * N + j] = 0
    for i in range(N):
        for k in range(N):
            x = a[i * N + k]
            for j in range(N):
                c[i * N + j] = c[i * N + j] + b[k * N + j] * x
    last = c[N * N - 1]
print(last)
