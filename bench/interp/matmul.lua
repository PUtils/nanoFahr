-- 100 by 100 integer matrix multiply, 25 times, as bench/programs/matmul.nfahr. Prints the last element written.
-- Lua 5.4 and LuaJIT: i xor j through bit.bxor where there is one, else Lua 5.4's ~.
local bxor = bit and bit.bxor or load("return function(a, b) return a ~ b end")()
local N = 100
local a, b, c = {}, {}, {}
local last = 0
for rep = 25, 1, -1 do
  for i = 0, N - 1 do
    for j = 0, N - 1 do
      a[i * N + j] = i + j + rep
      b[i * N + j] = bxor(i, j) + 1
      c[i * N + j] = 0
    end
  end
  for i = 0, N - 1 do
    for k = 0, N - 1 do
      local x = a[i * N + k]
      for j = 0, N - 1 do
        c[i * N + j] = c[i * N + j] + b[k * N + j] * x
      end
    end
  end
  last = c[N * N - 1]
end
print(string.format("%d", last))
