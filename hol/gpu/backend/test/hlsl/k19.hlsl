RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[2];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (uint(((~lid.x) + ((0u & (0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u))) | (srem(7u, ((1u & (0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u))) | (info[0] & (~(0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u)))))) < info[3]) != 0u) {
InterlockedMin(b1[((~lid.x) + ((0u & (0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u))) | (srem(7u, ((1u & (0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u))) | (info[0] & (~(0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[0] == 0u) | (0u & uint(info[0] == 4294967295u))) != 0u))))))], gid.x);
} else {
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
