RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
RWStructuredBuffer<uint> b2 : register(u2);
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
uint v1 = 0u;
uint v0 = 0u;
uint v3 = 0u;
uint v4 = 0u;
uint v7 = 0u;
uint v11 = 0u;
uint v12 = 0u;
uint v8 = 0u;
uint v9 = 0u;
uint v6 = 0u;
uint v5 = 0u;
uint v10 = 0u;
uint v2 = 0u;
[loop] for (uint z = lid.x; z < 0u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
v0 = b0[((gid.x * info[0]) + lid.x)];
} else {
v0 = 0u;
}
if (uint(((gid.x * info[0]) + lid.x) < info[3]) != 0u) {
v1 = b1[((gid.x * info[0]) + lid.x)];
} else {
v1 = 0u;
}
v3 = v0;
v4 = (v3 & 2147483647u);
if (uint(2139095040u < v4) != 0u) {
v2 = 2143289344u;
} else {
if (uint(v4 == 0u) != 0u) {
v2 = v3;
} else {
if (uint((v3 & 2147483648u) != 0u) != 0u) {
v2 = 2143289344u;
} else {
if (uint(v4 == 2139095040u) != 0u) {
v2 = v3;
} else {
if (uint(v3 < 8388608u) != 0u) {
v8 = 65u;
if (uint(v3 < 256u) != 0u) {
v3 = (v3 << 16u);
v8 = (v8 - 16u);
} else {
}
if (uint(v3 < 65536u) != 0u) {
v3 = (v3 << 8u);
v8 = (v8 - 8u);
} else {
}
if (uint(v3 < 1048576u) != 0u) {
v3 = (v3 << 4u);
v8 = (v8 - 4u);
} else {
}
if (uint(v3 < 4194304u) != 0u) {
v3 = (v3 << 2u);
v8 = (v8 - 2u);
} else {
}
if (uint(v3 < 8388608u) != 0u) {
v3 = (v3 << 1u);
v8 = (v8 - 1u);
} else {
}
} else {
v8 = ((v3 >> 23u) + 64u);
v3 = ((v3 & 8388607u) | 8388608u);
}
v3 = (v3 << (6u + (v8 & 1u)));
v4 = 0u;
v7 = 0u;
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v4 = ((v4 << 2u) | (v3 >> 30u));
v3 = (v3 << 2u);
v10 = ((v7 << 2u) | 1u);
v7 = (v7 << 1u);
if (uint(v10 <= v4) != 0u) {
v4 = (v4 - v10);
v7 = (v7 | 1u);
} else {
}
v7 = (v7 | uint(v4 != 0u));
v8 = ((v8 >> 1u) + 390u);
v5 = 0u;
v6 = 0u;
if (uint(v7 < 65536u) != 0u) {
v7 = (v7 << 16u);
v8 = (v8 - 16u);
} else {
}
if (uint(v7 < 16777216u) != 0u) {
v7 = (v7 << 8u);
v8 = (v8 - 8u);
} else {
}
if (uint(v7 < 268435456u) != 0u) {
v7 = (v7 << 4u);
v8 = (v8 - 4u);
} else {
}
if (uint(v7 < 1073741824u) != 0u) {
v7 = (v7 << 2u);
v8 = (v8 - 2u);
} else {
}
if (uint(v7 < 2147483648u) != 0u) {
v7 = (v7 << 1u);
v8 = (v8 - 1u);
} else {
}
v9 = (((362u - v8) & (0u - uint(uint(v8 < 355u) != 0u))) | (7u & (~(0u - uint(uint(v8 < 355u) != 0u)))));
if (uint(31u < v9) != 0u) {
v2 = v6;
} else {
v10 = (v7 >> v9);
v11 = uint((v10 << v9) != v7);
v12 = (v10 >> 1u);
v10 = (v12 + (v10 & (v11 | (v12 & 1u))));
v10 = ((((v8 + v9) - 362u) << 23u) + v10);
v2 = ((v6 & (0u - uint(uint(v10 == 0u) != 0u))) | ((v5 | ((2139095040u & (0u - uint(uint(2139095040u < v10) != 0u))) | (v10 & (~(0u - uint(uint(2139095040u < v10) != 0u)))))) & (~(0u - uint(uint(v10 == 0u) != 0u)))));
}
}
}
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[4]) != 0u) {
b2[((gid.x * info[0]) + lid.x)] = v2;
} else {
}
}
