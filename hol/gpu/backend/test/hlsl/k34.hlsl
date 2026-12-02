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
if (uint(((gid.x & (0u - uint(uint(gid.x == 0u) != 0u))) | ((gid.x / ((1u & (0u - uint(uint(gid.x == 0u) != 0u))) | (gid.x & (~(0u - uint(uint(gid.x == 0u) != 0u)))))) & (~(0u - uint(uint(gid.x == 0u) != 0u))))) != 2147483647u) != 0u) {
if ((v0 >> (uint(((gid.x * info[0]) + lid.x) != lid.x) & 31u)) != 0u) {
if ((uint(info[0] < gid.x) & uint(((gid.x * info[0]) + lid.x) != v0)) != 0u) {
} else {
if (uint((0u - uint(((gid.x * info[0]) + lid.x) == 2147483648u)) < info[2]) != 0u) {
v2 = b0[(0u - uint(((gid.x * info[0]) + lid.x) == 2147483648u))];
} else {
v2 = 0u;
}
}
if (uint((lid.x + 2u) < info[2]) != 0u) {
InterlockedMin(b0[(lid.x + 2u)], uint(uint(info[1] == lid.x) <= uint(si(info[1]) < si(gid.x))));
} else {
}
v0 = ((v3 << (info[0] & 31u)) | (~((gid.x * info[0]) + lid.x)));
} else {
if (uint(si(gid.x) <= si(info[0])) != 0u) {
if (uint((lid.x + 2u) < 0u) != 0u) {
InterlockedMin(sh[(lid.x + 2u)], ((gid.x * info[0]) + lid.x));
} else {
}
} else {
if (uint((v2 + 1u) < info[2]) != 0u) {
b0[(v2 + 1u)] = lid.x;
} else {
}
}
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v3 = v4;
v1 = ((31u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | ((31u / ((1u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | (((gid.x * info[0]) + lid.x) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))))) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))));
}
}
}
} else {
{
v3 = (((0u & (0u - uint((uint(lid.x == 0u) | (uint(info[1] == 2147483648u) & uint(lid.x == 4294967295u))) != 0u))) | (srem(info[1], ((1u & (0u - uint((uint(lid.x == 0u) | (uint(info[1] == 2147483648u) & uint(lid.x == 4294967295u))) != 0u))) | (lid.x & (~(0u - uint((uint(lid.x == 0u) | (uint(info[1] == 2147483648u) & uint(lid.x == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(lid.x == 0u) | (uint(info[1] == 2147483648u) & uint(lid.x == 4294967295u))) != 0u))))) & asuint(si(v2) >> (gid.x & 31u)));
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
