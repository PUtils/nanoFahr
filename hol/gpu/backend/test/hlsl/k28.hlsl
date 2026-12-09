RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared int sh[2];

[numthreads(2, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v0 = 0u;
uint v1 = 0u;
uint v11 = 0u;
uint v12 = 0u;
uint v10 = 0u;
uint v4 = 0u;
uint v5 = 0u;
uint v8 = 0u;
uint v9 = 0u;
uint v6 = 0u;
uint v7 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
v2 = v0;
v3 = info[1];
if (((uint((((v2 >> 23u) & 255u) - 25u) < 228u) & uint((((v3 >> 23u) & 255u) - 25u) < 228u)) & uint(v2 != v3)) != 0u) {
v1 = fsub(v2, v3);
} else {
v3 = (v3 ^ 2147483648u);
v6 = (v2 & 2147483647u);
v7 = (v3 & 2147483647u);
if ((uint(2139095040u < v6) | uint(2139095040u < v7)) != 0u) {
v1 = 2143289344u;
} else {
if (uint(v6 == 2139095040u) != 0u) {
v1 = ((2143289344u & (0u - uint((uint(v7 == 2139095040u) & uint(v2 != v3)) != 0u))) | (v2 & (~(0u - uint((uint(v7 == 2139095040u) & uint(v2 != v3)) != 0u)))));
} else {
if (uint(v7 == 2139095040u) != 0u) {
v1 = v3;
} else {
v1 = ((v2 & v3) & 2147483648u);
v4 = (((v3 & (0u - uint(uint(v6 < v7) != 0u))) | (v2 & (~(0u - uint(uint(v6 < v7) != 0u))))) & 2147483648u);
v5 = ((v2 ^ v3) & 2147483648u);
v2 = ((v7 & (0u - uint(uint(v6 < v7) != 0u))) | (v6 & (~(0u - uint(uint(v6 < v7) != 0u)))));
v3 = ((v6 & (0u - uint(uint(v6 < v7) != 0u))) | (v7 & (~(0u - uint(uint(v6 < v7) != 0u)))));
v7 = (v2 >> 23u);
if (uint(v7 == 0u) != 0u) {
v7 = 1u;
} else {
v2 = ((v2 & 8388607u) | 8388608u);
}
v8 = (v3 >> 23u);
if (uint(v8 == 0u) != 0u) {
v8 = 1u;
} else {
v3 = ((v3 & 8388607u) | 8388608u);
}
v2 = (v2 << 6u);
v3 = (v3 << 6u);
v8 = (v7 - v8);
v9 = ((0u & (0u - uint(uint(31u < v8) != 0u))) | ((v3 >> (v8 & 31u)) & (~(0u - uint(uint(31u < v8) != 0u)))));
v10 = uint((v9 << (v8 & 31u)) != v3);
v6 = (((v2 + v9) & (0u - uint(uint(v5 == 0u) != 0u))) | (((v2 - v9) - v10) & (~(0u - uint(uint(v5 == 0u) != 0u)))));
v6 = ((v6 << 1u) | v10);
v7 = (v7 + 355u);
v5 = 0u;
if (uint(v6 == 0u) != 0u) {
} else {
if (uint(v6 < 65536u) != 0u) {
v6 = (v6 << 16u);
v7 = (v7 - 16u);
} else {
}
if (uint(v6 < 16777216u) != 0u) {
v6 = (v6 << 8u);
v7 = (v7 - 8u);
} else {
}
if (uint(v6 < 268435456u) != 0u) {
v6 = (v6 << 4u);
v7 = (v7 - 4u);
} else {
}
if (uint(v6 < 1073741824u) != 0u) {
v6 = (v6 << 2u);
v7 = (v7 - 2u);
} else {
}
if (uint(v6 < 2147483648u) != 0u) {
v6 = (v6 << 1u);
v7 = (v7 - 1u);
} else {
}
v8 = (((362u - v7) & (0u - uint(uint(v7 < 355u) != 0u))) | (7u & (~(0u - uint(uint(v7 < 355u) != 0u)))));
if (uint(31u < v8) != 0u) {
v1 = v5;
} else {
v9 = (v6 >> v8);
v10 = uint((v9 << v8) != v6);
v11 = (v9 >> 1u);
v9 = (v11 + (v9 & (v10 | (v11 & 1u))));
v9 = ((((v7 + v8) - 362u) << 23u) + v9);
v1 = ((v5 & (0u - uint(uint(v9 == 0u) != 0u))) | ((v4 | ((2139095040u & (0u - uint(uint(2139095040u < v9) != 0u))) | (v9 & (~(0u - uint(uint(2139095040u < v9) != 0u)))))) & (~(0u - uint(uint(v9 == 0u) != 0u)))));
}
}
}
}
}
}
v3 = (info[1] & 3313696768u);
v4 = v1;
v5 = (v3 & 2147483647u);
v6 = (v4 & 2147483647u);
v7 = (((0u - v5) & (0u - uint((v3 & 2147483648u) != 0u))) | (v5 & (~(0u - uint((v3 & 2147483648u) != 0u)))));
v8 = (((0u - v6) & (0u - uint((v4 & 2147483648u) != 0u))) | (v6 & (~(0u - uint((v4 & 2147483648u) != 0u)))));
v2 = ((0u & (0u - uint((uint(2139095040u < v5) | uint(2139095040u < v6)) != 0u))) | (uint(si(v7) < si(v8)) & (~(0u - uint((uint(2139095040u < v5) | uint(2139095040u < v6)) != 0u)))));
v4 = info[1];
v5 = (v4 ^ 2147483648u);
v3 = ((2143289344u & (0u - uint(uint(2139095040u < (v5 & 2147483647u)) != 0u))) | (v5 & (~(0u - uint(uint(2139095040u < (v5 & 2147483647u)) != 0u)))));
if (uint(v2 < 2u) != 0u) {
InterlockedMin(sh[v2], si(v3));
} else {
}
v2 = ((gid.x * info[0]) + lid.x);
v3 = 1307395560u;
v4 = (v2 & 2147483647u);
v5 = (v3 & 2147483647u);
v6 = (((0u - v4) & (0u - uint((v2 & 2147483648u) != 0u))) | (v4 & (~(0u - uint((v2 & 2147483648u) != 0u)))));
v7 = (((0u - v5) & (0u - uint((v3 & 2147483648u) != 0u))) | (v5 & (~(0u - uint((v3 & 2147483648u) != 0u)))));
v1 = ((0u & (0u - uint((uint(2139095040u < v4) | uint(2139095040u < v5)) != 0u))) | (uint(v6 == v7) & (~(0u - uint((uint(2139095040u < v4) | uint(2139095040u < v5)) != 0u)))));
if (uint((gid.x + 2u) < info[3]) != 0u) {
InterlockedAnd(b1[(gid.x + 2u)], (v1 ^ uint(info[0] != info[0])));
} else {
}
}
v2 = ((gid.x * info[0]) + lid.x);
v3 = info[0];
v4 = (v2 & 2147483647u);
v5 = (v3 & 2147483647u);
v6 = (((0u - v4) & (0u - uint((v2 & 2147483648u) != 0u))) | (v4 & (~(0u - uint((v2 & 2147483648u) != 0u)))));
v7 = (((0u - v5) & (0u - uint((v3 & 2147483648u) != 0u))) | (v5 & (~(0u - uint((v3 & 2147483648u) != 0u)))));
v1 = ((0u & (0u - uint((uint(2139095040u < v4) | uint(2139095040u < v5)) != 0u))) | (uint(v6 == v7) & (~(0u - uint((uint(2139095040u < v4) | uint(2139095040u < v5)) != 0u)))));
v3 = ((4156077139u & (0u - uint((uint(lid.x == 0u) | (0u & uint(lid.x == 4294967295u))) != 0u))) | (asuint(si(4156077139u) / si(((1u & (0u - uint((uint(lid.x == 0u) | (0u & uint(lid.x == 4294967295u))) != 0u))) | (lid.x & (~(0u - uint((uint(lid.x == 0u) | (0u & uint(lid.x == 4294967295u))) != 0u))))))) & (~(0u - uint((uint(lid.x == 0u) | (0u & uint(lid.x == 4294967295u))) != 0u)))));
v4 = v1;
if ((uint((((v3 >> 23u) & 255u) - 64u) < 126u) & uint((((v4 >> 23u) & 255u) - 64u) < 126u)) != 0u) {
v2 = fmul(v3, v4);
} else {
v5 = ((v3 ^ v4) & 2147483648u);
v6 = v5;
v3 = (v3 & 2147483647u);
v4 = (v4 & 2147483647u);
if ((uint(2139095040u < v3) | uint(2139095040u < v4)) != 0u) {
v2 = 2143289344u;
} else {
if ((uint(v3 == 2139095040u) | uint(v4 == 2139095040u)) != 0u) {
v2 = ((2143289344u & (0u - uint((uint(v3 == 0u) | uint(v4 == 0u)) != 0u))) | ((v5 | 2139095040u) & (~(0u - uint((uint(v3 == 0u) | uint(v4 == 0u)) != 0u)))));
} else {
if ((uint(v3 == 0u) | uint(v4 == 0u)) != 0u) {
v2 = v5;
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
if (uint(v4 < 8388608u) != 0u) {
v9 = 65u;
if (uint(v4 < 256u) != 0u) {
v4 = (v4 << 16u);
v9 = (v9 - 16u);
} else {
}
if (uint(v4 < 65536u) != 0u) {
v4 = (v4 << 8u);
v9 = (v9 - 8u);
} else {
}
if (uint(v4 < 1048576u) != 0u) {
v4 = (v4 << 4u);
v9 = (v9 - 4u);
} else {
}
if (uint(v4 < 4194304u) != 0u) {
v4 = (v4 << 2u);
v9 = (v9 - 2u);
} else {
}
if (uint(v4 < 8388608u) != 0u) {
v4 = (v4 << 1u);
v9 = (v9 - 1u);
} else {
}
} else {
v9 = ((v4 >> 23u) + 64u);
v4 = ((v4 & 8388607u) | 8388608u);
}
v10 = ((v3 & 65535u) * (v4 & 65535u));
v7 = ((((v3 >> 16u) * (v4 >> 16u)) << 16u) + ((((v3 >> 16u) * (v4 & 65535u)) + ((v3 & 65535u) * (v4 >> 16u))) + (v10 >> 16u)));
v7 = (v7 | uint((v10 & 65535u) != 0u));
v8 = ((v8 + v9) + 100u);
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
v4 = 3212836864u;
v5 = gid.x;
v6 = (v4 & 2147483647u);
v7 = (v5 & 2147483647u);
v8 = (((0u - v6) & (0u - uint((v4 & 2147483648u) != 0u))) | (v6 & (~(0u - uint((v4 & 2147483648u) != 0u)))));
v9 = (((0u - v7) & (0u - uint((v5 & 2147483648u) != 0u))) | (v7 & (~(0u - uint((v5 & 2147483648u) != 0u)))));
v3 = ((0u & (0u - uint((uint(2139095040u < v6) | uint(2139095040u < v7)) != 0u))) | (uint(v8 == v9) & (~(0u - uint((uint(2139095040u < v6) | uint(2139095040u < v7)) != 0u)))));
if (uint(v2 < 2u) != 0u) {
InterlockedMax(sh[v2], si(v3));
} else {
}
}
