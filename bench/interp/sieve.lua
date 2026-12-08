-- Sieve below 65536, repeated 200 times, as bench/programs/sieve.nfahr. Prints the count of primes. Lua 5.4 and LuaJIT.
local N = 65536
local mem = {}
local count = 0
for rep = 1, 200 do
  for i = 0, N - 1 do mem[i] = 0 end
  count = 0
  for i = 2, N - 1 do
    if mem[i] == 0 then
      count = count + 1
      local m = i * i
      while m < N do
        mem[m] = 1
        m = m + i
      end
    end
  end
end
print(count)
