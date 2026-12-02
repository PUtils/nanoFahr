RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[3];

[numthreads(1, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v0 = 0u;
uint v5 = 0u;
uint v3 = 0u;
uint v2 = 0u;
[loop] for (uint z = lid.x; z < 3u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
GroupMemoryBarrierWithGroupSync();
{
const uint n4 = info[6];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v2 = v4;
{
const uint n5 = info[5];
[loop] for (v5 = 0u; v5 < n5; v5 = v5 + 1u) {
v0 = v5;
if (lid.x != 0u) {
if (uint((v3 + 2u) < info[3]) != 0u) {
b1[(v3 + 2u)] = (~((((gid.x * info[0]) + lid.x) & (0u - uint(uint(info[1] == 0u) != 0u))) | ((((gid.x * info[0]) + lid.x) / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u))))));
} else {
}
} else {
if (uint(((0u & (0u - uint((0u | (uint(v2 == 2147483648u) & 0u)) != 0u))) | (srem(v2, ((1u & (0u - uint((0u | (uint(v2 == 2147483648u) & 0u)) != 0u))) | (3u & (~(0u - uint((0u | (uint(v2 == 2147483648u) & 0u)) != 0u)))))) & (~(0u - uint((0u | (uint(v2 == 2147483648u) & 0u)) != 0u))))) == (~info[1])) != 0u) {
v2 = (uint(si(gid.x) <= si(lid.x)) >> (lid.x & 31u));
} else {
v2 = ((4294967295u << (info[0] & 31u)) * ((gid.x * info[0]) + lid.x));
}
}
}
}
}
}
}
