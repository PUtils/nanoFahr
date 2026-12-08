-- FNV-1a over a 64 KB buffer, 600 times, as bench/programs/hash.nfahr. Lua 5.4: its integers are 64-bit and wrap. Prints the last
-- hash, unsigned.
local N = 65536
local P = 0x100000001B3
local mem = {}
local x = 12345
for i = 0, N - 1 do
  x = x * 1103515245 + 1
  mem[i] = x & 255
end
local h = 0
for rep = 1, 600 do
  h = -3750763034362895579 -- 0xCBF29CE484222325
  for i = 0, N - 1 do
    h = (h ~ mem[i]) * P
  end
  mem[h & 65535] = h & 255
end
-- as unsigned decimal: h / 10 by shifting first, then the last digit
local q = (h >> 1) // 5
print(string.format("%d%d", q, h - q * 10))
