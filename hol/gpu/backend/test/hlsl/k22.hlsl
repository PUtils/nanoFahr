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
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 3u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n4 = info[4];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v1 = v4;
if (uint((v3 + 0u) < 3u) != 0u) {
sh[(v3 + 0u)] = ((0u & (0u - uint(uint((3u ^ ((gid.x * info[0]) + lid.x)) == 0u) != 0u))) | (((info[0] & gid.x) % ((1u & (0u - uint(uint((3u ^ ((gid.x * info[0]) + lid.x)) == 0u) != 0u))) | ((3u ^ ((gid.x * info[0]) + lid.x)) & (~(0u - uint(uint((3u ^ ((gid.x * info[0]) + lid.x)) == 0u) != 0u)))))) & (~(0u - uint(uint((3u ^ ((gid.x * info[0]) + lid.x)) == 0u) != 0u)))));
} else {
}
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
