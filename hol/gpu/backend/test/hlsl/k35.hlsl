RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[2];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
GroupMemoryBarrierWithGroupSync();
}
