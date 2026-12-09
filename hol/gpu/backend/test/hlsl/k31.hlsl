RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[4];

[numthreads(2, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v3 = 0u;
uint v4 = 0u;
uint v1 = 0u;
uint v5 = 0u;
[loop] for (uint z = lid.x; z < 4u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n4 = info[3];
[loop] for (v4 = 0u; v4 < n4; v4 = v4 + 1u) {
v3 = v4;
{
const uint n5 = info[4];
[loop] for (v5 = 0u; v5 < n5; v5 = v5 + 1u) {
v1 = v5;
GroupMemoryBarrierWithGroupSync();
}
}
}
}
}
