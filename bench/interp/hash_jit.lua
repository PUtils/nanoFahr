-- FNV-1a over a 64 KB buffer, 600 times, as bench/programs/hash.nfahr, for LuaJIT, whose numbers are doubles: the hash is a uint64_t
-- cdata, whose arithmetic wraps. Prints the last hash.
local bit = require("bit")
local N = 65536
local P = 0x100000001B3ULL
local mem = {}
local x = 12345ULL
for i = 0, N - 1 do
  x = x * 1103515245ULL + 1ULL
  mem[i] = tonumber(bit.band(x, 255ULL))
end
local h = 0ULL
for rep = 1, 600 do
  h = 0xCBF29CE484222325ULL
  for i = 0, N - 1 do
    h = bit.bxor(h, mem[i]) * P
  end
  mem[tonumber(bit.band(h, 65535ULL))] = tonumber(bit.band(h, 255ULL))
end
print((tostring(h):gsub("U?LL$", "")))
