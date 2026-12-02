RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[1];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 0u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (((gid.x * v2) ^ gid.x) != 0u) {
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v3 = v4;
if (uint((v0 & gid.x) < 0u) != 0u) {
sh[(v0 & gid.x)] = lid.x;
} else {
}
}
}
if (uint((gid.x + 1u) < info[2]) != 0u) {
InterlockedXor(b0[(gid.x + 1u)], uint(si(((gid.x * info[0]) + lid.x)) < si(((lid.x & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | ((lid.x / ((1u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | (((gid.x * info[0]) + lid.x) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))))) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))))))));
} else {
}
} else {
if (uint(uint(si(((info[1] & (0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (asuint(si(info[1]) / si(((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) <= si(uint(v3 == info[0]))) < 0u) != 0u) {
sh[uint(si(((info[1] & (0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (asuint(si(info[1]) / si(((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[1] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) <= si(uint(v3 == info[0])))] = asuint(si(v1) >> (uint(info[1] <= 3u) & 31u));
} else {
}
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v0 = v4;
if (uint(lid.x < info[2]) != 0u) {
b0[lid.x] = ((0u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | ((((3489564309u & (0u - uint((uint(v1 == 0u) | (0u & uint(v1 == 4294967295u))) != 0u))) | (asuint(si(3489564309u) / si(((1u & (0u - uint((uint(v1 == 0u) | (0u & uint(v1 == 4294967295u))) != 0u))) | (v1 & (~(0u - uint((uint(v1 == 0u) | (0u & uint(v1 == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(v1 == 0u) | (0u & uint(v1 == 4294967295u))) != 0u))))) % ((1u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | (((gid.x * info[0]) + lid.x) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))))) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))));
} else {
}
{
}
}
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
