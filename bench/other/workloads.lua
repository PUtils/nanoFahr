-- The four bench/programs workloads in plain Lua, as bench/native.c writes them, for comparing interpreters. Lua's integers are
-- 64-bit and wrap, as C's uint64_t does; the answers are printed unsigned. Usage: lua workloads.lua [RUNS]
local function sieve()
  local n = 65536
  local mem = {}
  local count = 0
  for rep = 1, 200 do
    for i = 0, n - 1 do mem[i] = 0 end
    count = 0
    for i = 2, n - 1 do
      if mem[i] == 0 then
        count = count + 1
        local m = i * i
        while m < n do mem[m] = 1; m = m + i end
      end
    end
  end
  return count
end

local function matmul()
  local N = 100
  local last = 0
  for rep = 25, 1, -1 do
    local a, b, c = {}, {}, {}
    for i = 0, N - 1 do
      a[i], b[i], c[i] = {}, {}, {}
      for j = 0, N - 1 do a[i][j] = i + j + rep; b[i][j] = (i ~ j) + 1; c[i][j] = 0 end
    end
    for i = 0, N - 1 do
      local ci, ai = c[i], a[i]
      for k = 0, N - 1 do
        local x, bk = ai[k], b[k]
        for j = 0, N - 1 do ci[j] = ci[j] + bk[j] * x end
      end
    end
    last = c[N - 1][N - 1]
  end
  return last
end

local function fib(n)
  if n < 2 then return n end
  return fib(n - 1) + fib(n - 2)
end

local function hash()
  local n = 65536
  local mem = {}
  local x = 12345
  for i = 0, n - 1 do x = x * 1103515245 + 1; mem[i] = x & 255 end
  local h = 0
  for rep = 1, 600 do
    h = 0xCBF29CE484222325
    for i = 0, n - 1 do h = (h ~ mem[i]) * 0x100000001B3 end
    mem[h & 65535] = h & 255
  end
  return h
end

local runs = tonumber(arg[1] or "1")
for _, w in ipairs({{"sieve", sieve}, {"matmul", matmul}, {"fib", function() return fib(35) end}, {"hash", hash}}) do
  local best, r
  for _ = 1, runs do
    local t0 = os.clock(); r = w[2](); local t = os.clock() - t0
    if not best or t < best then best = t end
  end
  print(string.format("%-7s %9.3f s  %s", w[1], best, string.format("%u", r)))
end
