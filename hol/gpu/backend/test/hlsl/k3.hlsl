RWStructuredBuffer<int> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[3];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v16 = 0u;
uint v17 = 0u;
uint v15 = 0u;
uint v18 = 0u;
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
[loop] for (uint z = lid.x; z < 3u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (((gid.x * info[0]) + lid.x) != 0u) {
v5 = 3354509611u;
v6 = info[0];
if (((uint((((v5 >> 23u) & 255u) - 25u) < 228u) & uint((((v6 >> 23u) & 255u) - 25u) < 228u)) & uint(v5 != v6)) != 0u) {
v4 = fsub(v5, v6);
} else {
v6 = (v6 ^ 2147483648u);
v9 = (v5 & 2147483647u);
v10 = (v6 & 2147483647u);
if ((uint(2139095040u < v9) | uint(2139095040u < v10)) != 0u) {
v4 = 2143289344u;
} else {
if (uint(v9 == 2139095040u) != 0u) {
v4 = ((2143289344u & (0u - uint((uint(v10 == 2139095040u) & uint(v5 != v6)) != 0u))) | (v5 & (~(0u - uint((uint(v10 == 2139095040u) & uint(v5 != v6)) != 0u)))));
} else {
if (uint(v10 == 2139095040u) != 0u) {
v4 = v6;
} else {
v4 = ((v5 & v6) & 2147483648u);
v7 = (((v6 & (0u - uint(uint(v9 < v10) != 0u))) | (v5 & (~(0u - uint(uint(v9 < v10) != 0u))))) & 2147483648u);
v8 = ((v5 ^ v6) & 2147483648u);
v5 = ((v10 & (0u - uint(uint(v9 < v10) != 0u))) | (v9 & (~(0u - uint(uint(v9 < v10) != 0u)))));
v6 = ((v9 & (0u - uint(uint(v9 < v10) != 0u))) | (v10 & (~(0u - uint(uint(v9 < v10) != 0u)))));
v10 = (v5 >> 23u);
if (uint(v10 == 0u) != 0u) {
v10 = 1u;
} else {
v5 = ((v5 & 8388607u) | 8388608u);
}
v11 = (v6 >> 23u);
if (uint(v11 == 0u) != 0u) {
v11 = 1u;
} else {
v6 = ((v6 & 8388607u) | 8388608u);
}
v5 = (v5 << 6u);
v6 = (v6 << 6u);
v11 = (v10 - v11);
v12 = ((0u & (0u - uint(uint(31u < v11) != 0u))) | ((v6 >> (v11 & 31u)) & (~(0u - uint(uint(31u < v11) != 0u)))));
v13 = uint((v12 << (v11 & 31u)) != v6);
v9 = (((v5 + v12) & (0u - uint(uint(v8 == 0u) != 0u))) | (((v5 - v12) - v13) & (~(0u - uint(uint(v8 == 0u) != 0u)))));
v9 = ((v9 << 1u) | v13);
v10 = (v10 + 355u);
v8 = 0u;
if (uint(v9 == 0u) != 0u) {
} else {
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
}
v6 = v4;
v7 = info[0];
if (((uint((((v6 >> 23u) & 255u) - 25u) < 228u) & uint((((v7 >> 23u) & 255u) - 25u) < 228u)) & uint(v6 != v7)) != 0u) {
v5 = fsub(v6, v7);
} else {
v7 = (v7 ^ 2147483648u);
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
v3 = v5;
v5 = ((gid.x * info[0]) + lid.x);
v6 = (v5 ^ 2147483648u);
v4 = ((2143289344u & (0u - uint(uint(2139095040u < (v6 & 2147483647u)) != 0u))) | (v6 & (~(0u - uint(uint(2139095040u < (v6 & 2147483647u)) != 0u)))));
v6 = v4;
v7 = (info[0] | ((gid.x * info[0]) + lid.x));
if (((uint((((v6 >> 23u) & 255u) - 25u) < 228u) & uint((((v7 >> 23u) & 255u) - 25u) < 228u)) & uint(v6 != v7)) != 0u) {
v5 = fsub(v6, v7);
} else {
v7 = (v7 ^ 2147483648u);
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
v7 = 31u;
v8 = (v7 & 2147483647u);
if (uint(2139095040u < v8) != 0u) {
v6 = 2143289344u;
} else {
if (uint(v8 == 0u) != 0u) {
v6 = v7;
} else {
if (uint((v7 & 2147483648u) != 0u) != 0u) {
v6 = 2143289344u;
} else {
if (uint(v8 == 2139095040u) != 0u) {
v6 = v7;
} else {
if (uint(v7 < 8388608u) != 0u) {
v12 = 65u;
if (uint(v7 < 256u) != 0u) {
v7 = (v7 << 16u);
v12 = (v12 - 16u);
} else {
}
if (uint(v7 < 65536u) != 0u) {
v7 = (v7 << 8u);
v12 = (v12 - 8u);
} else {
}
if (uint(v7 < 1048576u) != 0u) {
v7 = (v7 << 4u);
v12 = (v12 - 4u);
} else {
}
if (uint(v7 < 4194304u) != 0u) {
v7 = (v7 << 2u);
v12 = (v12 - 2u);
} else {
}
if (uint(v7 < 8388608u) != 0u) {
v7 = (v7 << 1u);
v12 = (v12 - 1u);
} else {
}
} else {
v12 = ((v7 >> 23u) + 64u);
v7 = ((v7 & 8388607u) | 8388608u);
}
v7 = (v7 << (6u + (v12 & 1u)));
v8 = 0u;
v11 = 0u;
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v8 = ((v8 << 2u) | (v7 >> 30u));
v7 = (v7 << 2u);
v14 = ((v11 << 2u) | 1u);
v11 = (v11 << 1u);
if (uint(v14 <= v8) != 0u) {
v8 = (v8 - v14);
v11 = (v11 | 1u);
} else {
}
v11 = (v11 | uint(v8 != 0u));
v12 = ((v12 >> 1u) + 390u);
v9 = 0u;
v10 = 0u;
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
}
}
}
v8 = v6;
v9 = (lid.x ^ 7u);
if ((uint((((v8 >> 23u) & 255u) - 64u) < 126u) & uint((((v9 >> 23u) & 255u) - 64u) < 126u)) != 0u) {
v7 = fmul(v8, v9);
} else {
v10 = ((v8 ^ v9) & 2147483648u);
v11 = v10;
v8 = (v8 & 2147483647u);
v9 = (v9 & 2147483647u);
if ((uint(2139095040u < v8) | uint(2139095040u < v9)) != 0u) {
v7 = 2143289344u;
} else {
if ((uint(v8 == 2139095040u) | uint(v9 == 2139095040u)) != 0u) {
v7 = ((2143289344u & (0u - uint((uint(v8 == 0u) | uint(v9 == 0u)) != 0u))) | ((v10 | 2139095040u) & (~(0u - uint((uint(v8 == 0u) | uint(v9 == 0u)) != 0u)))));
} else {
if ((uint(v8 == 0u) | uint(v9 == 0u)) != 0u) {
v7 = v10;
} else {
if (uint(v8 < 8388608u) != 0u) {
v13 = 65u;
if (uint(v8 < 256u) != 0u) {
v8 = (v8 << 16u);
v13 = (v13 - 16u);
} else {
}
if (uint(v8 < 65536u) != 0u) {
v8 = (v8 << 8u);
v13 = (v13 - 8u);
} else {
}
if (uint(v8 < 1048576u) != 0u) {
v8 = (v8 << 4u);
v13 = (v13 - 4u);
} else {
}
if (uint(v8 < 4194304u) != 0u) {
v8 = (v8 << 2u);
v13 = (v13 - 2u);
} else {
}
if (uint(v8 < 8388608u) != 0u) {
v8 = (v8 << 1u);
v13 = (v13 - 1u);
} else {
}
} else {
v13 = ((v8 >> 23u) + 64u);
v8 = ((v8 & 8388607u) | 8388608u);
}
if (uint(v9 < 8388608u) != 0u) {
v14 = 65u;
if (uint(v9 < 256u) != 0u) {
v9 = (v9 << 16u);
v14 = (v14 - 16u);
} else {
}
if (uint(v9 < 65536u) != 0u) {
v9 = (v9 << 8u);
v14 = (v14 - 8u);
} else {
}
if (uint(v9 < 1048576u) != 0u) {
v9 = (v9 << 4u);
v14 = (v14 - 4u);
} else {
}
if (uint(v9 < 4194304u) != 0u) {
v9 = (v9 << 2u);
v14 = (v14 - 2u);
} else {
}
if (uint(v9 < 8388608u) != 0u) {
v9 = (v9 << 1u);
v14 = (v14 - 1u);
} else {
}
} else {
v14 = ((v9 >> 23u) + 64u);
v9 = ((v9 & 8388607u) | 8388608u);
}
v15 = ((v8 & 65535u) * (v9 & 65535u));
v12 = ((((v8 >> 16u) * (v9 >> 16u)) << 16u) + ((((v8 >> 16u) * (v9 & 65535u)) + ((v8 & 65535u) * (v9 >> 16u))) + (v15 >> 16u)));
v12 = (v12 | uint((v15 & 65535u) != 0u));
v13 = ((v13 + v14) + 100u);
if (uint(v12 < 65536u) != 0u) {
v12 = (v12 << 16u);
v13 = (v13 - 16u);
} else {
}
if (uint(v12 < 16777216u) != 0u) {
v12 = (v12 << 8u);
v13 = (v13 - 8u);
} else {
}
if (uint(v12 < 268435456u) != 0u) {
v12 = (v12 << 4u);
v13 = (v13 - 4u);
} else {
}
if (uint(v12 < 1073741824u) != 0u) {
v12 = (v12 << 2u);
v13 = (v13 - 2u);
} else {
}
if (uint(v12 < 2147483648u) != 0u) {
v12 = (v12 << 1u);
v13 = (v13 - 1u);
} else {
}
v14 = (((362u - v13) & (0u - uint(uint(v13 < 355u) != 0u))) | (7u & (~(0u - uint(uint(v13 < 355u) != 0u)))));
if (uint(31u < v14) != 0u) {
v7 = v11;
} else {
v15 = (v12 >> v14);
v16 = uint((v15 << v14) != v12);
v17 = (v15 >> 1u);
v15 = (v17 + (v15 & (v16 | (v17 & 1u))));
v15 = ((((v13 + v14) - 362u) << 23u) + v15);
v7 = ((v11 & (0u - uint(uint(v15 == 0u) != 0u))) | ((v10 | ((2139095040u & (0u - uint(uint(2139095040u < v15) != 0u))) | (v15 & (~(0u - uint(uint(2139095040u < v15) != 0u)))))) & (~(0u - uint(uint(v15 == 0u) != 0u)))));
}
}
}
}
}
if (uint(v5 < info[2]) != 0u) {
InterlockedMin(b0[v5], si(v7));
} else {
}
{
const uint n18 = info[4];
[loop] for (v18 = 0u; v18 < n18; v18 = v18 + 1u) {
v1 = v18;
{
v1 = 0u;
}
}
}
} else {
v5 = v2;
v6 = gid.x;
if (((uint((((v5 >> 23u) & 255u) - 25u) < 228u) & uint((((v6 >> 23u) & 255u) - 25u) < 228u)) & uint(v5 != v6)) != 0u) {
v4 = fsub(v5, v6);
} else {
v6 = (v6 ^ 2147483648u);
v9 = (v5 & 2147483647u);
v10 = (v6 & 2147483647u);
if ((uint(2139095040u < v9) | uint(2139095040u < v10)) != 0u) {
v4 = 2143289344u;
} else {
if (uint(v9 == 2139095040u) != 0u) {
v4 = ((2143289344u & (0u - uint((uint(v10 == 2139095040u) & uint(v5 != v6)) != 0u))) | (v5 & (~(0u - uint((uint(v10 == 2139095040u) & uint(v5 != v6)) != 0u)))));
} else {
if (uint(v10 == 2139095040u) != 0u) {
v4 = v6;
} else {
v4 = ((v5 & v6) & 2147483648u);
v7 = (((v6 & (0u - uint(uint(v9 < v10) != 0u))) | (v5 & (~(0u - uint(uint(v9 < v10) != 0u))))) & 2147483648u);
v8 = ((v5 ^ v6) & 2147483648u);
v5 = ((v10 & (0u - uint(uint(v9 < v10) != 0u))) | (v9 & (~(0u - uint(uint(v9 < v10) != 0u)))));
v6 = ((v9 & (0u - uint(uint(v9 < v10) != 0u))) | (v10 & (~(0u - uint(uint(v9 < v10) != 0u)))));
v10 = (v5 >> 23u);
if (uint(v10 == 0u) != 0u) {
v10 = 1u;
} else {
v5 = ((v5 & 8388607u) | 8388608u);
}
v11 = (v6 >> 23u);
if (uint(v11 == 0u) != 0u) {
v11 = 1u;
} else {
v6 = ((v6 & 8388607u) | 8388608u);
}
v5 = (v5 << 6u);
v6 = (v6 << 6u);
v11 = (v10 - v11);
v12 = ((0u & (0u - uint(uint(31u < v11) != 0u))) | ((v6 >> (v11 & 31u)) & (~(0u - uint(uint(31u < v11) != 0u)))));
v13 = uint((v12 << (v11 & 31u)) != v6);
v9 = (((v5 + v12) & (0u - uint(uint(v8 == 0u) != 0u))) | (((v5 - v12) - v13) & (~(0u - uint(uint(v8 == 0u) != 0u)))));
v9 = ((v9 << 1u) | v13);
v10 = (v10 + 355u);
v8 = 0u;
if (uint(v9 == 0u) != 0u) {
} else {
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
}
if (v4 != 0u) {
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
if (v4 != 0u) {
v5 = 275583392u;
v6 = gid.x;
if (((uint((((v5 >> 23u) & 255u) - 25u) < 228u) & uint((((v6 >> 23u) & 255u) - 25u) < 228u)) & uint((v5 ^ v6) != 2147483648u)) != 0u) {
v4 = fadd(v5, v6);
} else {
v9 = (v5 & 2147483647u);
v10 = (v6 & 2147483647u);
if ((uint(2139095040u < v9) | uint(2139095040u < v10)) != 0u) {
v4 = 2143289344u;
} else {
if (uint(v9 == 2139095040u) != 0u) {
v4 = ((2143289344u & (0u - uint((uint(v10 == 2139095040u) & uint(v5 != v6)) != 0u))) | (v5 & (~(0u - uint((uint(v10 == 2139095040u) & uint(v5 != v6)) != 0u)))));
} else {
if (uint(v10 == 2139095040u) != 0u) {
v4 = v6;
} else {
v4 = ((v5 & v6) & 2147483648u);
v7 = (((v6 & (0u - uint(uint(v9 < v10) != 0u))) | (v5 & (~(0u - uint(uint(v9 < v10) != 0u))))) & 2147483648u);
v8 = ((v5 ^ v6) & 2147483648u);
v5 = ((v10 & (0u - uint(uint(v9 < v10) != 0u))) | (v9 & (~(0u - uint(uint(v9 < v10) != 0u)))));
v6 = ((v9 & (0u - uint(uint(v9 < v10) != 0u))) | (v10 & (~(0u - uint(uint(v9 < v10) != 0u)))));
v10 = (v5 >> 23u);
if (uint(v10 == 0u) != 0u) {
v10 = 1u;
} else {
v5 = ((v5 & 8388607u) | 8388608u);
}
v11 = (v6 >> 23u);
if (uint(v11 == 0u) != 0u) {
v11 = 1u;
} else {
v6 = ((v6 & 8388607u) | 8388608u);
}
v5 = (v5 << 6u);
v6 = (v6 << 6u);
v11 = (v10 - v11);
v12 = ((0u & (0u - uint(uint(31u < v11) != 0u))) | ((v6 >> (v11 & 31u)) & (~(0u - uint(uint(31u < v11) != 0u)))));
v13 = uint((v12 << (v11 & 31u)) != v6);
v9 = (((v5 + v12) & (0u - uint(uint(v8 == 0u) != 0u))) | (((v5 - v12) - v13) & (~(0u - uint(uint(v8 == 0u) != 0u)))));
v9 = ((v9 << 1u) | v13);
v10 = (v10 + 355u);
v8 = 0u;
if (uint(v9 == 0u) != 0u) {
} else {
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
}
if (uint((v0 + 3u) < 3u) != 0u) {
InterlockedAdd(sh[(v0 + 3u)], (gid.x * v4));
} else {
}
} else {
v2 = ((gid.x * info[0]) + lid.x);
}
} else {
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = si((v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u)))));
} else {
}
}
