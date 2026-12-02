RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[4];

[numthreads(1, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v0 = 0u;
[loop] for (uint z = lid.x; z < 4u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (uint((gid.x + 0u) < 4u) != 0u) {
sh[(gid.x + 0u)] = ((gid.x * info[0]) + lid.x);
} else {
}
v0 = info[0];
}
