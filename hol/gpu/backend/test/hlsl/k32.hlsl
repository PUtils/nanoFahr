RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[1];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v0 = 0u;
[loop] for (uint z = lid.x; z < 1u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (uint((((gid.x * info[0]) + lid.x) + 0u) < 1u) != 0u) {
sh[(((gid.x * info[0]) + lid.x) + 0u)] = ((1u << (v0 & 31u)) | ((1u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | ((1u / ((1u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | (((gid.x * info[0]) + lid.x) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))))) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))))));
} else {
}
}
