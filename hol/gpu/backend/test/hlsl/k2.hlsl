RWStructuredBuffer<uint> b0 : register(u0);
RWStructuredBuffer<uint> b1 : register(u1);
StructuredBuffer<uint> info : register(t0);
int si(uint x) { return asint(x); }
uint srem(uint a, uint b) { return a - asuint(si(a) / si(b)) * b; }
uint fadd(uint a, uint b) { precise float r = asfloat(a) + asfloat(b); return asuint(r); }
uint fsub(uint a, uint b) { precise float r = asfloat(a) - asfloat(b); return asuint(r); }
uint fmul(uint a, uint b) { precise float r = asfloat(a) * asfloat(b); return asuint(r); }
groupshared uint sh[2];

[numthreads(3, 1, 1)]
void main(uint3 lid : SV_GroupThreadID, uint3 gid : SV_GroupID)
{
uint v16 = 0u;
uint v13 = 0u;
uint v14 = 0u;
uint v12 = 0u;
uint v4 = 0u;
uint v6 = 0u;
uint v7 = 0u;
uint v10 = 0u;
uint v11 = 0u;
uint v8 = 0u;
uint v9 = 0u;
uint v5 = 0u;
uint v0 = 0u;
uint v1 = 0u;
uint v2 = 0u;
uint v3 = 0u;
[loop] for (uint z = lid.x; z < 2u; z = z + info[0]) { sh[z] = 0; }
GroupMemoryBarrierWithGroupSync();
{
const uint n16 = info[5];
[loop] for (v16 = 0u; v16 < n16; v16 = v16 + 1u) {
v0 = v16;
v5 = 4294967295u;
v6 = ((info[1] & (0u - uint(uint(info[1] == 0u) != 0u))) | ((info[1] / ((1u & (0u - uint(uint(info[1] == 0u) != 0u))) | (info[1] & (~(0u - uint(uint(info[1] == 0u) != 0u)))))) & (~(0u - uint(uint(info[1] == 0u) != 0u)))));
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
if (v4 != 0u) {
{
v5 = 1065353217u;
v6 = (v5 ^ 2147483648u);
v4 = ((2143289344u & (0u - uint(uint(2139095040u < (v6 & 2147483647u)) != 0u))) | (v6 & (~(0u - uint(uint(2139095040u < (v6 & 2147483647u)) != 0u)))));
v1 = v4;
}
} else {
v5 = lid.x;
v6 = 3797471848u;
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
if (uint(((v4 & (0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u))) | ((v4 / ((1u & (0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u))) | (((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) & (~(0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u)))))) & (~(0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u))))) < info[2]) != 0u) {
v3 = b0[((v4 & (0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u))) | ((v4 / ((1u & (0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u))) | (((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) & (~(0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u)))))) & (~(0u - uint(uint(((0u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (srem(info[0], ((1u & (0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))) | (info[1] & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u)))))) & (~(0u - uint((uint(info[1] == 0u) | (uint(info[0] == 2147483648u) & uint(info[1] == 4294967295u))) != 0u))))) == 0u) != 0u)))))];
} else {
v3 = 0u;
}
}
}
}
{
const uint n16 = info[5];
[loop] for (v16 = 0u; v16 < n16; v16 = v16 + 1u) {
v0 = v16;
v5 = 4294967295u;
v6 = v2;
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
v6 = v4;
v7 = info[1];
v8 = (v6 & 2147483647u);
v9 = (v7 & 2147483647u);
v10 = (((0u - v8) & (0u - uint((v6 & 2147483648u) != 0u))) | (v8 & (~(0u - uint((v6 & 2147483648u) != 0u)))));
v11 = (((0u - v9) & (0u - uint((v7 & 2147483648u) != 0u))) | (v9 & (~(0u - uint((v7 & 2147483648u) != 0u)))));
v5 = ((0u & (0u - uint((uint(2139095040u < v8) | uint(2139095040u < v9)) != 0u))) | (uint(si(v10) <= si(v11)) & (~(0u - uint((uint(2139095040u < v8) | uint(2139095040u < v9)) != 0u)))));
v1 = v5;
}
}
if (uint(((gid.x * info[0]) + lid.x) < info[2]) != 0u) {
b0[((gid.x * info[0]) + lid.x)] = (v0 ^ ((v1 * 3u) + (v2 << (v3 & 31u))));
} else {
}
}
