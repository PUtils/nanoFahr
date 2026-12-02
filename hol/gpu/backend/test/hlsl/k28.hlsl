RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
RWStructuredBuffer<uint> b2 : register(u2);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[1];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v0 = 0u;
uint v4 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 1u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n4 = info[6];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v0 = v4;
if (uint((v3 + 0u) < 1u) != 0u) {
InterlockedMax(sh[(v3 + 0u)], (uint(info[0] != ((gid.x * info[0]) + lid.x)) ^ uint(info[0] == 1u)));
} else {
}
}
}
}
