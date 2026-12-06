RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[3];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v1 = 0u;
uint v2 = 0u;
[loop] for (uint z = lid.x; z < 3u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (uint((((gid.x * info[0]) + lid.x) + 0u) < info[3]) != 0u) {
InterlockedAnd(b1[(((gid.x * info[0]) + lid.x) + 0u)], ((gid.x * info[0]) + lid.x));
} else {
}
{
const uint n2 = info[6];
[loop] for (v2 = 0u; v2 < n2; v2 = v2 + 1u) {
v1 = v2;
if (((gid.x * info[0]) + lid.x) != 0u) {
if (uint((gid.x + 3u) < info[2]) != 0u) {
b0[(gid.x + 3u)] = 3405774848u;
} else {
}
} else {
if (uint((lid.x + 3u) < info[2]) != 0u) {
InterlockedOr(b0[(lid.x + 3u)], ((gid.x * info[0]) + lid.x));
} else {
}
}
}
}
}
