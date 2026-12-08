# Recursive fib(35), as bench/programs/fib.nfahr.
import sys
sys.setrecursionlimit(1000)
def fib(n):
    if n < 2:
        return n
    return fib(n - 1) + fib(n - 2)
print(fib(35))
