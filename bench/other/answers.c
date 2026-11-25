#include <stdio.h>
#include <stdint.h>
uint64_t native_sieve(void), native_matmul(void), native_fib(void), native_hash(void);
int main(void) {
  printf("sieve %llu\nmatmul %llu\nfib %llu\nhash %llu\n", (unsigned long long)native_sieve(), (unsigned long long)native_matmul(),
         (unsigned long long)native_fib(), (unsigned long long)native_hash());
  return 0;
}
