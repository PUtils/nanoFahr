RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[2];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v1 = (~((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[1], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))));
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
