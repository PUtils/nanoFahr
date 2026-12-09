RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[4];

[numthreads(1, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v5 = 0u;
uint v9 = 0u;
uint v13 = 0u;
uint v14 = 0u;
uint v10 = 0u;
uint v11 = 0u;
uint v8 = 0u;
uint v7 = 0u;
uint v12 = 0u;
uint v4 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 4u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v5 = v2;
v7 = (v5 & 2147483648u);
if (uint(v5 == 0u) != 0u) {
v4 = 0u;
} else {
v9 = (((0u - v5) & (0u - uint(v7 != 0u))) | (v5 & (~(0u - uint(v7 != 0u)))));
v8 = 0u;
v10 = 512u;
if (uint(v9 < 65536u) != 0u) {
v9 = (v9 << 16u);
v10 = (v10 - 16u);
} else {
}
if (uint(v9 < 16777216u) != 0u) {
v9 = (v9 << 8u);
v10 = (v10 - 8u);
} else {
}
if (uint(v9 < 268435456u) != 0u) {
v9 = (v9 << 4u);
v10 = (v10 - 4u);
} else {
}
if (uint(v9 < 1073741824u) != 0u) {
v9 = (v9 << 2u);
v10 = (v10 - 2u);
} else {
}
if (uint(v9 < 2147483648u) != 0u) {
v9 = (v9 << 1u);
v10 = (v10 - 1u);
} else {
}
v11 = (((362u - v10) & (0u - uint(uint(v10 < 355u) != 0u))) | (7u & (~(0u - uint(uint(v10 < 355u) != 0u)))));
if (uint(31u < v11) != 0u) {
v4 = v8;
} else {
v12 = (v9 >> v11);
v13 = uint((v12 << v11) != v9);
v14 = (v12 >> 1u);
v12 = (v14 + (v12 & (v13 | (v14 & 1u))));
v12 = ((((v10 + v11) - 362u) << 23u) + v12);
v4 = ((v8 & (0u - uint(uint(v12 == 0u) != 0u))) | ((v7 | ((2139095040u & (0u - uint(uint(2139095040u < v12) != 0u))) | (v12 & (~(0u - uint(uint(2139095040u < v12) != 0u)))))) & (~(0u - uint(uint(v12 == 0u) != 0u)))));
}
}
v1 = v4;
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
