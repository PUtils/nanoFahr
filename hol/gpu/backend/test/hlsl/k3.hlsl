RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
RWStructuredBuffer<uint> b2 : register(u2);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[4];

[numthreads(2, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v2 = 0u;
[loop] for (uint z = lid.x; z < 4u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v2 = uint(gid.x <= lid.x);
}
