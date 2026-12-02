RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[4];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v5 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 4u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n4 = info[4];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v2 = v4;
{
const uint n5 = info[4];
[loop] for (v5 = 0u; v5 < n5; v5 = v5 + 1u) {
v1 = v5;
if (uint((v0 + 1u) < info[2]) != 0u) {
v1 = b0[(v0 + 1u)];
} else {
v1 = 0u;
}
}
}
v3 = (((lid.x | info[0]) & (0u - uint(uint(uint(v0 < info[0]) == 0u) != 0u))) | (((lid.x | info[0]) / ((1u & (0u - uint(uint(uint(v0 < info[0]) == 0u) != 0u))) | (uint(v0 < info[0]) & (~(0u - uint(uint(uint(v0 < info[0]) == 0u) != 0u)))))) & (~(0u - uint(uint(uint(v0 < info[0]) == 0u) != 0u)))));
v1 = (info[1] + uint(si(v0) < si(2u)));
if (uint((gid.x + 2u) < info[2]) != 0u) {
InterlockedAnd(b0[(gid.x + 2u)], (((gid.x * info[0]) + lid.x) ^ (info[1] | v2)));
} else {
}
v3 = asuint(si((v0 - info[1])) >> (uint(v0 <= 32u) & 31u));
v3 = ((~info[1]) + 0u);
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
