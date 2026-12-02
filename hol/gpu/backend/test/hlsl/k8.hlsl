RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[2];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (lid.x != 0u) {
{
const uint n4 = info[4];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v1 = v4;
if (uint((((gid.x * info[0]) + lid.x) + 0u) < info[2]) != 0u) {
v2 = b0[(((gid.x * info[0]) + lid.x) + 0u)];
} else {
v2 = 0u;
}
if (uint((((gid.x * info[0]) + lid.x) + 2u) < info[2]) != 0u) {
InterlockedAdd(b0[(((gid.x * info[0]) + lid.x) + 2u)], lid.x);
} else {
}
if (uint((gid.x + 2u) < info[2]) != 0u) {
v3 = b0[(gid.x + 2u)];
} else {
v3 = 0u;
}
}
}
} else {
v2 = (0u - ((gid.x & (0u - uint((uint(v2 == 0u) | (uint(gid.x == 2147483648u) & uint(v2 == 4294967295u))) != 0u))) | (asuint(si(gid.x) / si(((1u & (0u - uint((uint(v2 == 0u) | (uint(gid.x == 2147483648u) & uint(v2 == 4294967295u))) != 0u))) | (v2 & (~(0u - uint((uint(v2 == 0u) | (uint(gid.x == 2147483648u) & uint(v2 == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(v2 == 0u) | (uint(gid.x == 2147483648u) & uint(v2 == 4294967295u))) != 0u))))));
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
