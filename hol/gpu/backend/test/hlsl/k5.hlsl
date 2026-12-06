RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[2];

[numthreads(4, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v15 = 0u;
uint v6 = 0u;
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
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n15 = info[3];
[loop] for (v15 = 0u; v15 < n15; v15 = v15 + 1u) {
v3 = v15;
v5 = 2147483647u;
v6 = (v5 & 2147483647u);
if (uint(2139095040u < v6) != 0u) {
v4 = 2143289344u;
} else {
if (uint(v6 == 0u) != 0u) {
v4 = v5;
} else {
if (uint((v5 & 2147483648u) != 0u) != 0u) {
v4 = 2143289344u;
} else {
if (uint(v6 == 2139095040u) != 0u) {
v4 = v5;
} else {
if (uint(v5 < 8388608u) != 0u) {
v10 = 65u;
if (uint(v5 < 256u) != 0u) {
v5 = (v5 << 16u);
v10 = (v10 - 16u);
} else {
}
if (uint(v5 < 65536u) != 0u) {
v5 = (v5 << 8u);
v10 = (v10 - 8u);
} else {
}
if (uint(v5 < 1048576u) != 0u) {
v5 = (v5 << 4u);
v10 = (v10 - 4u);
} else {
}
if (uint(v5 < 4194304u) != 0u) {
v5 = (v5 << 2u);
v10 = (v10 - 2u);
} else {
}
if (uint(v5 < 8388608u) != 0u) {
v5 = (v5 << 1u);
v10 = (v10 - 1u);
} else {
}
} else {
v10 = ((v5 >> 23u) + 64u);
v5 = ((v5 & 8388607u) | 8388608u);
}
v5 = (v5 << (6u + (v10 & 1u)));
v6 = 0u;
v9 = 0u;
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v6 = ((v6 << 2u) | (v5 >> 30u));
v5 = (v5 << 2u);
v12 = ((v9 << 2u) | 1u);
v9 = (v9 << 1u);
if (uint(v12 <= v6) != 0u) {
v6 = (v6 - v12);
v9 = (v9 | 1u);
} else {
}
v9 = (v9 | uint(v6 != 0u));
v10 = ((v10 >> 1u) + 390u);
v7 = 0u;
v8 = 0u;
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
}
}
}
if (v4 != 0u) {
if (uint((((gid.x * info[0]) + lid.x) + 0u) < info[2]) != 0u) {
b0[(((gid.x * info[0]) + lid.x) + 0u)] = 2u;
} else {
}
v5 = (3279945756u | v0);
v7 = 0u;
if (uint(v5 == 0u) != 0u) {
v4 = 0u;
} else {
v9 = v5;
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
if (uint((v2 + 1u) < info[2]) != 0u) {
b0[(v2 + 1u)] = v4;
} else {
}
} else {
if (lid.x != 0u) {
if (uint((((gid.x * info[0]) + lid.x) + 2u) < 2u) != 0u) {
InterlockedAdd(sh[(((gid.x * info[0]) + lid.x) + 2u)], 263057u);
} else {
}
} else {
if (uint((((gid.x * info[0]) + lid.x) + 3u) < info[2]) != 0u) {
v1 = b0[(((gid.x * info[0]) + lid.x) + 3u)];
} else {
v1 = 0u;
}
}
}
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
