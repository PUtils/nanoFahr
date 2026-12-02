RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[1];

[numthreads(2, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 1u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v3 = info[1];
v2 = ((0u & (0u - uint(uint((v0 ^ info[1]) == 0u) != 0u))) | (((lid.x & 7u) % ((1u & (0u - uint(uint((v0 ^ info[1]) == 0u) != 0u))) | ((v0 ^ info[1]) & (~(0u - uint(uint((v0 ^ info[1]) == 0u) != 0u)))))) & (~(0u - uint(uint((v0 ^ info[1]) == 0u) != 0u)))));
v3 = asuint(si((lid.x & gid.x)) >> (info[0] & 31u));
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v1 = v4;
v2 = gid.x;
}
}
if (uint((((gid.x * info[0]) + lid.x) + 1u) < 1u) != 0u) {
v2 = sh[(((gid.x * info[0]) + lid.x) + 1u)];
} else {
v2 = 0u;
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
