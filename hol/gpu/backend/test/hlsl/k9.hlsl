RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared int sh[1];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v5 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 0u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v0 = v4;
if (uint((v0 + 3u) < info[2]) != 0u) {
v3 = b0[(v0 + 3u)];
} else {
v3 = 0u;
}
{
const uint n5 = info[4];
[loop] for (v5 = 0u; v5 < n5; v5 = v5 + 1u) {
v0 = v5;
v0 = 2u;
if (uint((lid.x + 2u) < info[2]) != 0u) {
InterlockedAnd(b0[(lid.x + 2u)], lid.x);
} else {
}
if (uint((lid.x + 2u) < 0u) != 0u) {
InterlockedMax(sh[(lid.x + 2u)], si(uint(((v2 & (0u - uint((uint(lid.x == 0u) | (uint(v2 == 2147483648u) & uint(lid.x == 4294967295u))) != 0u))) | (asuint(si(v2) / si(((1u & (0u - uint((uint(lid.x == 0u) | (uint(v2 == 2147483648u) & uint(lid.x == 4294967295u))) != 0u))) | (lid.x & (~(0u - uint((uint(lid.x == 0u) | (uint(v2 == 2147483648u) & uint(lid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(lid.x == 0u) | (uint(v2 == 2147483648u) & uint(lid.x == 4294967295u))) != 0u))))) <= info[0])));
} else {
}
if (uint(((info[0] - gid.x) >> (((gid.x * info[0]) + lid.x) & 31u)) < 0u) != 0u) {
sh[((info[0] - gid.x) >> (((gid.x * info[0]) + lid.x) & 31u))] = si(uint(si(((gid.x * info[0]) + lid.x)) < si(((v0 & (0u - uint((uint(gid.x == 0u) | (uint(v0 == 2147483648u) & uint(gid.x == 4294967295u))) != 0u))) | (asuint(si(v0) / si(((1u & (0u - uint((uint(gid.x == 0u) | (uint(v0 == 2147483648u) & uint(gid.x == 4294967295u))) != 0u))) | (gid.x & (~(0u - uint((uint(gid.x == 0u) | (uint(v0 == 2147483648u) & uint(gid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(gid.x == 0u) | (uint(v0 == 2147483648u) & uint(gid.x == 4294967295u))) != 0u))))))));
} else {
}
if (uint((gid.x + 3u) < info[2]) != 0u) {
b0[(gid.x + 3u)] = ((0u & (0u - uint(uint((gid.x & info[0]) == 0u) != 0u))) | ((((((gid.x * info[0]) + lid.x) & 0u) | ((((gid.x * info[0]) + lid.x) / 2u) & (~0u))) % ((1u & (0u - uint(uint((gid.x & info[0]) == 0u) != 0u))) | ((gid.x & info[0]) & (~(0u - uint(uint((gid.x & info[0]) == 0u) != 0u)))))) & (~(0u - uint(uint((gid.x & info[0]) == 0u) != 0u)))));
} else {
}
}
}
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
