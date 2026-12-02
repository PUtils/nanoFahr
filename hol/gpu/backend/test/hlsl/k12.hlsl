RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared int sh[1];

[numthreads(4, 1, 1)]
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
const uint n4 = info[4];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v1 = v4;
if (uint((gid.x + 2u) < 0u) != 0u) {
v1 = asuint(sh[(gid.x + 2u)]);
} else {
v1 = 0u;
}
}
}
{
v0 = uint(si((gid.x * gid.x)) <= si((~((gid.x * info[0]) + lid.x))));
}
if (uint((lid.x | v3) == (32u ^ lid.x)) != 0u) {
if (uint((v0 + 2u) < info[2]) != 0u) {
InterlockedOr(b0[(v0 + 2u)], info[0]);
} else {
}
} else {
v1 = lid.x;
}
v1 = gid.x;
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v0 = v4;
GroupMemoryBarrierWithGroupSync();
if (uint(info[0] < 0u) != 0u) {
InterlockedMin(sh[info[0]], si(((uint(info[1] < lid.x) & (0u - uint(uint(uint(((gid.x * info[0]) + lid.x) < 32u) == 0u) != 0u))) | ((uint(info[1] < lid.x) / ((1u & (0u - uint(uint(uint(((gid.x * info[0]) + lid.x) < 32u) == 0u) != 0u))) | (uint(((gid.x * info[0]) + lid.x) < 32u) & (~(0u - uint(uint(uint(((gid.x * info[0]) + lid.x) < 32u) == 0u) != 0u)))))) & (~(0u - uint(uint(uint(((gid.x * info[0]) + lid.x) < 32u) == 0u) != 0u)))))));
} else {
}
if (((0u & (0u - uint((uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 0u) | (uint(((32u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (asuint(si(32u) / si(((1u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (gid.x & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))) == 2147483648u) & uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 4294967295u))) != 0u))) | (srem(((32u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (asuint(si(32u) / si(((1u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (gid.x & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))), ((1u & (0u - uint((uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 0u) | (uint(((32u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (asuint(si(32u) / si(((1u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (gid.x & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))) == 2147483648u) & uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 4294967295u))) != 0u))) | ((((gid.x * info[0]) + lid.x) ^ gid.x) & (~(0u - uint((uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 0u) | (uint(((32u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (asuint(si(32u) / si(((1u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (gid.x & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))) == 2147483648u) & uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 4294967295u))) != 0u)))))) & (~(0u - uint((uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 0u) | (uint(((32u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (asuint(si(32u) / si(((1u & (0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))) | (gid.x & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(gid.x == 0u) | (0u & uint(gid.x == 4294967295u))) != 0u))))) == 2147483648u) & uint((((gid.x * info[0]) + lid.x) ^ gid.x) == 4294967295u))) != 0u))))) != 0u) {
} else {
v1 = ((gid.x * info[0]) + lid.x);
}
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
