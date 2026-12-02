RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
groupshared uint sh[3];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v2 = 0u;
uint v0 = 0u;
[loop] for (uint z = lid.x; z < 3u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if ((v2 >> 14u) != 0u) {
{
if (uint((lid.x + gid.x) < info[2]) != 0u) {
b0[(lid.x + gid.x)] = (uint(lid.x <= 2147483648u) | (~lid.x));
} else {
}
}
} else {
}
if (uint((lid.x + 0u) < 3u) != 0u) {
sh[(lid.x + 0u)] = ((0u - info[1]) >> ((gid.x * info[0]) & 31u));
} else {
}
if (uint((gid.x + 3u) < info[2]) != 0u) {
v0 = b0[(gid.x + 3u)];
} else {
v0 = 0u;
}
}
