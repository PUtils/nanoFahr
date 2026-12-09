RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[3];

[numthreads(1, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v4 = 0u;
uint v8 = 0u;
uint v7 = 0u;
uint v11 = 0u;
uint v15 = 0u;
uint v16 = 0u;
uint v12 = 0u;
uint v13 = 0u;
uint v10 = 0u;
uint v9 = 0u;
uint v14 = 0u;
uint v5 = 0u;
uint v6 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 3u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v5 = 4129908197u;
v6 = (v5 & 2147483647u);
v4 = ((2143289344u & (0u - uint(uint(2139095040u < (v6 & 2147483647u)) != 0u))) | (v6 & (~(0u - uint(uint(2139095040u < (v6 & 2147483647u)) != 0u)))));
v6 = v4;
v7 = info[1];
if (((uint((((v6 >> 23u) & 255u) - 25u) < 228u) & uint((((v7 >> 23u) & 255u) - 25u) < 228u)) & uint((v6 ^ v7) != 2147483648u)) != 0u) {
v5 = fadd(v6, v7);
} else {
v10 = (v6 & 2147483647u);
v11 = (v7 & 2147483647u);
if ((uint(2139095040u < v10) | uint(2139095040u < v11)) != 0u) {
v5 = 2143289344u;
} else {
if (uint(v10 == 2139095040u) != 0u) {
v5 = ((2143289344u & (0u - uint((uint(v11 == 2139095040u) & uint(v6 != v7)) != 0u))) | (v6 & (~(0u - uint((uint(v11 == 2139095040u) & uint(v6 != v7)) != 0u)))));
} else {
if (uint(v11 == 2139095040u) != 0u) {
v5 = v7;
} else {
v5 = ((v6 & v7) & 2147483648u);
v8 = (((v7 & (0u - uint(uint(v10 < v11) != 0u))) | (v6 & (~(0u - uint(uint(v10 < v11) != 0u))))) & 2147483648u);
v9 = ((v6 ^ v7) & 2147483648u);
v6 = ((v11 & (0u - uint(uint(v10 < v11) != 0u))) | (v10 & (~(0u - uint(uint(v10 < v11) != 0u)))));
v7 = ((v10 & (0u - uint(uint(v10 < v11) != 0u))) | (v11 & (~(0u - uint(uint(v10 < v11) != 0u)))));
v11 = (v6 >> 23u);
if (uint(v11 == 0u) != 0u) {
v11 = 1u;
} else {
v6 = ((v6 & 8388607u) | 8388608u);
}
v12 = (v7 >> 23u);
if (uint(v12 == 0u) != 0u) {
v12 = 1u;
} else {
v7 = ((v7 & 8388607u) | 8388608u);
}
v6 = (v6 << 6u);
v7 = (v7 << 6u);
v12 = (v11 - v12);
v13 = ((0u & (0u - uint(uint(31u < v12) != 0u))) | ((v7 >> (v12 & 31u)) & (~(0u - uint(uint(31u < v12) != 0u)))));
v14 = uint((v13 << (v12 & 31u)) != v7);
v10 = (((v6 + v13) & (0u - uint(uint(v9 == 0u) != 0u))) | (((v6 - v13) - v14) & (~(0u - uint(uint(v9 == 0u) != 0u)))));
v10 = ((v10 << 1u) | v14);
v11 = (v11 + 355u);
v9 = 0u;
if (uint(v10 == 0u) != 0u) {
} else {
if (uint(v10 < 65536u) != 0u) {
v10 = (v10 << 16u);
v11 = (v11 - 16u);
} else {
}
if (uint(v10 < 16777216u) != 0u) {
v10 = (v10 << 8u);
v11 = (v11 - 8u);
} else {
}
if (uint(v10 < 268435456u) != 0u) {
v10 = (v10 << 4u);
v11 = (v11 - 4u);
} else {
}
if (uint(v10 < 1073741824u) != 0u) {
v10 = (v10 << 2u);
v11 = (v11 - 2u);
} else {
}
if (uint(v10 < 2147483648u) != 0u) {
v10 = (v10 << 1u);
v11 = (v11 - 1u);
} else {
}
v12 = (((362u - v11) & (0u - uint(uint(v11 < 355u) != 0u))) | (7u & (~(0u - uint(uint(v11 < 355u) != 0u)))));
if (uint(31u < v12) != 0u) {
v5 = v9;
} else {
v13 = (v10 >> v12);
v14 = uint((v13 << v12) != v10);
v15 = (v13 >> 1u);
v13 = (v15 + (v13 & (v14 | (v15 & 1u))));
v13 = ((((v11 + v12) - 362u) << 23u) + v13);
v5 = ((v9 & (0u - uint(uint(v13 == 0u) != 0u))) | ((v8 | ((2139095040u & (0u - uint(uint(2139095040u < v13) != 0u))) | (v13 & (~(0u - uint(uint(2139095040u < v13) != 0u)))))) & (~(0u - uint(uint(v13 == 0u) != 0u)))));
}
}
}
}
}
}
v7 = ((123786520u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | ((123786520u / ((1u & (0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u))) | (((gid.x * info[0]) + lid.x) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))))) & (~(0u - uint(uint(((gid.x * info[0]) + lid.x) == 0u) != 0u)))));
v9 = 0u;
if (uint(v7 == 0u) != 0u) {
v6 = 0u;
} else {
v11 = v7;
v10 = 0u;
v12 = 512u;
if (uint(v11 < 65536u) != 0u) {
v11 = (v11 << 16u);
v12 = (v12 - 16u);
} else {
}
if (uint(v11 < 16777216u) != 0u) {
v11 = (v11 << 8u);
v12 = (v12 - 8u);
} else {
}
if (uint(v11 < 268435456u) != 0u) {
v11 = (v11 << 4u);
v12 = (v12 - 4u);
} else {
}
if (uint(v11 < 1073741824u) != 0u) {
v11 = (v11 << 2u);
v12 = (v12 - 2u);
} else {
}
if (uint(v11 < 2147483648u) != 0u) {
v11 = (v11 << 1u);
v12 = (v12 - 1u);
} else {
}
v13 = (((362u - v12) & (0u - uint(uint(v12 < 355u) != 0u))) | (7u & (~(0u - uint(uint(v12 < 355u) != 0u)))));
if (uint(31u < v13) != 0u) {
v6 = v10;
} else {
v14 = (v11 >> v13);
v15 = uint((v14 << v13) != v11);
v16 = (v14 >> 1u);
v14 = (v16 + (v14 & (v15 | (v16 & 1u))));
v14 = ((((v12 + v13) - 362u) << 23u) + v14);
v6 = ((v10 & (0u - uint(uint(v14 == 0u) != 0u))) | ((v9 | ((2139095040u & (0u - uint(uint(2139095040u < v14) != 0u))) | (v14 & (~(0u - uint(uint(2139095040u < v14) != 0u)))))) & (~(0u - uint(uint(v14 == 0u) != 0u)))));
}
}
if (uint(v5 < info[3]) != 0u) {
InterlockedMin(b1[v5], v6);
} else {
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
