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
uint v7 = 0u;
uint v8 = 0u;
uint v11 = 0u;
uint v15 = 0u;
uint v16 = 0u;
uint v12 = 0u;
uint v13 = 0u;
uint v10 = 0u;
uint v9 = 0u;
uint v14 = 0u;
uint v4 = 0u;
uint v6 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 1u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
v5 = 0u;
v6 = 10384631u;
v7 = (v5 & 2147483647u);
v8 = (v6 & 2147483647u);
v9 = (((0u - v7) & (0u - uint((v5 & 2147483648u) != 0u))) | (v7 & (~(0u - uint((v5 & 2147483648u) != 0u)))));
v10 = (((0u - v8) & (0u - uint((v6 & 2147483648u) != 0u))) | (v8 & (~(0u - uint((v6 & 2147483648u) != 0u)))));
v4 = ((0u & (0u - uint((uint(2139095040u < v7) | uint(2139095040u < v8)) != 0u))) | (uint(si(v9) < si(v10)) & (~(0u - uint((uint(2139095040u < v7) | uint(2139095040u < v8)) != 0u)))));
v6 = info[0];
v7 = (v6 & 2147483647u);
v5 = ((2143289344u & (0u - uint(uint(2139095040u < (v7 & 2147483647u)) != 0u))) | (v7 & (~(0u - uint(uint(2139095040u < (v7 & 2147483647u)) != 0u)))));
v7 = v5;
v8 = (v1 - v1);
if ((uint((((v7 >> 23u) & 255u) - 64u) < 126u) & uint((((v8 >> 23u) & 255u) - 64u) < 126u)) != 0u) {
v6 = fmul(v7, v8);
} else {
v9 = ((v7 ^ v8) & 2147483648u);
v10 = v9;
v7 = (v7 & 2147483647u);
v8 = (v8 & 2147483647u);
if ((uint(2139095040u < v7) | uint(2139095040u < v8)) != 0u) {
v6 = 2143289344u;
} else {
if ((uint(v7 == 2139095040u) | uint(v8 == 2139095040u)) != 0u) {
v6 = ((2143289344u & (0u - uint((uint(v7 == 0u) | uint(v8 == 0u)) != 0u))) | ((v9 | 2139095040u) & (~(0u - uint((uint(v7 == 0u) | uint(v8 == 0u)) != 0u)))));
} else {
if ((uint(v7 == 0u) | uint(v8 == 0u)) != 0u) {
v6 = v9;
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
v14 = ((v7 & 65535u) * (v8 & 65535u));
v11 = ((((v7 >> 16u) * (v8 >> 16u)) << 16u) + ((((v7 >> 16u) * (v8 & 65535u)) + ((v7 & 65535u) * (v8 >> 16u))) + (v14 >> 16u)));
v11 = (v11 | uint((v14 & 65535u) != 0u));
v12 = ((v12 + v13) + 100u);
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
if (uint(v4 < info[2]) != 0u) {
b0[v4] = v6;
} else {
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
