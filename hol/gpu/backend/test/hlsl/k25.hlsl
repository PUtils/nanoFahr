RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared int sh[1];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 0u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v1 = v4;
v2 = asuint(si((((gid.x * info[0]) + lid.x) | gid.x)) >> (((0u & 0u) | ((gid.x % 1u) & (~0u))) & 31u));
if (uint(((0u & (0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u))) | (srem((~info[0]), ((1u & (0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u))) | (info[0] & (~(0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u))))) < 0u) != 0u) {
InterlockedMin(sh[((0u & (0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u))) | (srem((~info[0]), ((1u & (0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u))) | (info[0] & (~(0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[0] == 0u) | (uint((~info[0]) == 2147483648u) & uint(info[0] == 4294967295u))) != 0u)))))], si(info[0]));
} else {
}
}
}
{
const uint n4 = info[3];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v1 = v4;
if (uint((((0u & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[1] % ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) - asuint(si(lid.x) >> (info[0] & 31u))) < info[2]) != 0u) {
InterlockedAdd(b0[(((0u & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[1] % ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))) - asuint(si(lid.x) >> (info[0] & 31u)))], uint(si(info[0]) < si(lid.x)));
} else {
}
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
