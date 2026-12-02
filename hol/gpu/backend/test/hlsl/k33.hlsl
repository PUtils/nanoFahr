RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[1];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v1 = 0u;
uint v3 = 0u;
uint v0 = 0u;
uint v2 = 0u;
[loop] for (uint z = lid.x; z < 1u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n3 = info[3];
[loop] for (v3 = 0u; v3 < n3; v3 = v3 + 1u) {
v1 = v3;
if (uint((((gid.x * info[0]) + lid.x) + 2u) < info[2]) != 0u) {
b0[(((gid.x * info[0]) + lid.x) + 2u)] = uint(v0 == uint(gid.x == lid.x));
} else {
}
v2 = 31u;
}
}
}
