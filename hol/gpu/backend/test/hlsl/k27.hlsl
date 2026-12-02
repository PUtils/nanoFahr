RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[3];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v1 = 0u;
uint v0 = 0u;
[loop] for (uint z = lid.x; z < 3u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (uint((gid.x + 2u) < info[3]) != 0u) {
InterlockedAdd(b1[(gid.x + 2u)], (((((gid.x * info[0]) + lid.x) & (0u - uint(uint(lid.x == 0u) != 0u))) | ((((gid.x * info[0]) + lid.x) / ((1u & (0u - uint(uint(lid.x == 0u) != 0u))) | (lid.x & (~(0u - uint(uint(lid.x == 0u) != 0u)))))) & (~(0u - uint(uint(lid.x == 0u) != 0u))))) - uint(info[0] < ((gid.x * info[0]) + lid.x))));
} else {
}
{
const uint n1 = info[5];
[loop] for (v1 = 0u; v1 < n1; v1 = v1 + 1u) {
v0 = v1;
{
sh[0u] = ((0u & (0u - uint((uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 0u) | (uint(uint(v0 == lid.x) == 2147483648u) & uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 4294967295u))) != 0u))) | (srem(uint(v0 == lid.x), ((1u & (0u - uint((uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 0u) | (uint(uint(v0 == lid.x) == 2147483648u) & uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 4294967295u))) != 0u))) | (((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) & (~(0u - uint((uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 0u) | (uint(uint(v0 == lid.x) == 2147483648u) & uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 0u) | (uint(uint(v0 == lid.x) == 2147483648u) & uint(((info[0] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[0] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) == 4294967295u))) != 0u)))));
}
if (uint((gid.x + 1u) < info[2]) != 0u) {
InterlockedXor(b0[(gid.x + 1u)], lid.x);
} else {
}
}
}
}
