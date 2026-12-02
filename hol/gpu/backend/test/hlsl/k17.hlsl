RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[2];

[numthreads(1, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v3 = uint(si(2147483647u) < si((4294967295u << (((gid.x * info[0]) + lid.x) & 31u))));
}
