RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[2];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v2 = 0u;
uint v4 = 0u;
uint v5 = 0u;
uint v6 = 0u;
uint v0 = 0u;
uint v7 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (uint(uint(uint(gid.x < info[1]) <= uint(info[0] == ((gid.x * info[0]) + lid.x))) < info[2]) != 0u) {
InterlockedOr(b0[uint(uint(gid.x < info[1]) <= uint(info[0] == ((gid.x * info[0]) + lid.x)))], ((0u & (0u - uint((uint((v2 << (info[1] & 31u)) == 0u) | (uint(gid.x == 2147483648u) & uint((v2 << (info[1] & 31u)) == 4294967295u))) != 0u))) | (srem(gid.x, ((1u & (0u - uint((uint((v2 << (info[1] & 31u)) == 0u) | (uint(gid.x == 2147483648u) & uint((v2 << (info[1] & 31u)) == 4294967295u))) != 0u))) | ((v2 << (info[1] & 31u)) & (~(0u - uint((uint((v2 << (info[1] & 31u)) == 0u) | (uint(gid.x == 2147483648u) & uint((v2 << (info[1] & 31u)) == 4294967295u))) != 0u)))))) & (~(0u - uint((uint((v2 << (info[1] & 31u)) == 0u) | (uint(gid.x == 2147483648u) & uint((v2 << (info[1] & 31u)) == 4294967295u))) != 0u))))));
} else {
}
{
const uint n4 = info[5];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v0 = v4;
{
const uint n5 = info[4];
[loop] for (v5 = 0u; v5 < n5; v5 = v5 + 1u) {
v0 = v5;
GroupMemoryBarrierWithGroupSync();
{
const uint n6 = info[6];
[loop] for (v6 = 0u; v6 < n6; v6 = v6 + 1u) {
v3 = v6;
{
const uint n7 = info[6];
[loop] for (v7 = 0u; v7 < n7; v7 = v7 + 1u) {
v0 = v7;
v3 = lid.x;
}
}
}
}
}
}
}
}
}
