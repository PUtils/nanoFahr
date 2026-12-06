RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[1];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v5 = 0u;
uint v10 = 0u;
uint v7 = 0u;
uint v8 = 0u;
uint v9 = 0u;
uint v4 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 1u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
v5 = info[0];
v7 = (v5 & 2147483648u);
v9 = (v5 & 2147483647u);
if (uint(2139095040u < v9) != 0u) {
v4 = 0u;
} else {
v10 = (v9 >> 23u);
if (uint(v10 == 0u) != 0u) {
v10 = 1u;
} else {
v9 = ((v9 & 8388607u) | 8388608u);
}
v8 = uint(158u < v10);
if (uint(v10 < 150u) != 0u) {
v9 = ((0u & (0u - uint(uint(v10 < 119u) != 0u))) | ((v9 >> ((150u - v10) & 31u)) & (~(0u - uint(uint(v10 < 119u) != 0u)))));
} else {
v9 = (v9 << ((v10 - 150u) & 31u));
}
v4 = ((((2147483648u & (0u - uint(v7 != 0u))) | (2147483647u & (~(0u - uint(v7 != 0u))))) & (0u - uint((v8 | uint(2147483648u <= v9)) != 0u))) | ((((0u - v9) & (0u - uint(v7 != 0u))) | (v9 & (~(0u - uint(v7 != 0u))))) & (~(0u - uint((v8 | uint(2147483648u <= v9)) != 0u)))));
}
v2 = v4;
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
