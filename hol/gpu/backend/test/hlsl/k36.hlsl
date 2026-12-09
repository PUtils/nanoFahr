RWStructuredBuffer<uint> b0 : register(u0);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[1];

[numthreads(2, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v7 = 0u;
uint v6 = 0u;
uint v10 = 0u;
uint v14 = 0u;
uint v15 = 0u;
uint v11 = 0u;
uint v12 = 0u;
uint v9 = 0u;
uint v8 = 0u;
uint v13 = 0u;
uint v4 = 0u;
uint v5 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 0u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v5 = 3351625055u;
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
v0 = info[0];
} else {
v5 = ((gid.x * info[0]) + lid.x);
v6 = info[0];
v7 = (v5 & 2147483647u);
v8 = (v6 & 2147483647u);
v9 = (((0u - v7) & (0u - uint((v5 & 2147483648u) != 0u))) | (v7 & (~(0u - uint((v5 & 2147483648u) != 0u)))));
v10 = (((0u - v8) & (0u - uint((v6 & 2147483648u) != 0u))) | (v8 & (~(0u - uint((v6 & 2147483648u) != 0u)))));
v4 = ((0u & (0u - uint((uint(2139095040u < v7) | uint(2139095040u < v8)) != 0u))) | (uint(si(v9) <= si(v10)) & (~(0u - uint((uint(2139095040u < v7) | uint(2139095040u < v8)) != 0u)))));
v6 = v4;
v7 = 2124665947u;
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
if (uint((gid.x + 2u) < 0u) != 0u) {
v1 = sh[(gid.x + 2u)];
} else {
v1 = 0u;
}
v5 = uint(gid.x < 3472883712u);
v6 = uint(((gid.x * info[0]) + lid.x) <= info[0]);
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
v5 = ((gid.x * info[0]) + lid.x);
v6 = 31u;
if ((uint((((v5 >> 23u) & 255u) - 64u) < 126u) & uint((((v6 >> 23u) & 255u) - 64u) < 126u)) != 0u) {
v4 = fmul(v5, v6);
} else {
v7 = ((v5 ^ v6) & 2147483648u);
v8 = v7;
v5 = (v5 & 2147483647u);
v6 = (v6 & 2147483647u);
if ((uint(2139095040u < v5) | uint(2139095040u < v6)) != 0u) {
v4 = 2143289344u;
} else {
if ((uint(v5 == 2139095040u) | uint(v6 == 2139095040u)) != 0u) {
v4 = ((2143289344u & (0u - uint((uint(v5 == 0u) | uint(v6 == 0u)) != 0u))) | ((v7 | 2139095040u) & (~(0u - uint((uint(v5 == 0u) | uint(v6 == 0u)) != 0u)))));
} else {
if ((uint(v5 == 0u) | uint(v6 == 0u)) != 0u) {
v4 = v7;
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
if (uint(v6 < 8388608u) != 0u) {
v11 = 65u;
if (uint(v6 < 256u) != 0u) {
v6 = (v6 << 16u);
v11 = (v11 - 16u);
} else {
}
if (uint(v6 < 65536u) != 0u) {
v6 = (v6 << 8u);
v11 = (v11 - 8u);
} else {
}
if (uint(v6 < 1048576u) != 0u) {
v6 = (v6 << 4u);
v11 = (v11 - 4u);
} else {
}
if (uint(v6 < 4194304u) != 0u) {
v6 = (v6 << 2u);
v11 = (v11 - 2u);
} else {
}
if (uint(v6 < 8388608u) != 0u) {
v6 = (v6 << 1u);
v11 = (v11 - 1u);
} else {
}
} else {
v11 = ((v6 >> 23u) + 64u);
v6 = ((v6 & 8388607u) | 8388608u);
}
v12 = ((v5 & 65535u) * (v6 & 65535u));
v9 = ((((v5 >> 16u) * (v6 >> 16u)) << 16u) + ((((v5 >> 16u) * (v6 & 65535u)) + ((v5 & 65535u) * (v6 >> 16u))) + (v12 >> 16u)));
v9 = (v9 | uint((v12 & 65535u) != 0u));
v10 = ((v10 + v11) + 100u);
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
if (uint((lid.x + 2u) < info[2]) != 0u) {
InterlockedOr(b0[(lid.x + 2u)], (~v4));
} else {
}
} else {
v5 = ((gid.x * info[0]) + lid.x);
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
if (uint(v7 != 0u) != 0u) {
v4 = 0u;
} else {
v4 = ((4294967295u & (0u - uint(v8 != 0u))) | (v9 & (~(0u - uint(v8 != 0u)))));
}
}
v6 = 2016228204u;
v7 = 4294967295u;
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
v0 = ((v4 & (0u - uint(uint(v5 == 0u) != 0u))) | ((v4 / ((1u & (0u - uint(uint(v5 == 0u) != 0u))) | (v5 & (~(0u - uint(uint(v5 == 0u) != 0u)))))) & (~(0u - uint(uint(v5 == 0u) != 0u)))));
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
