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
uint v8 = 0u;
uint v5 = 0u;
uint v6 = 0u;
uint v7 = 0u;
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
v5 = (v3 & 2147483648u);
v7 = (v3 & 2147483647u);
if (uint(2139095040u < v7) != 0u) {
v2 = 0u;
} else {
v8 = (v7 >> 23u);
if (uint(v8 == 0u) != 0u) {
v8 = 1u;
} else {
v7 = ((v7 & 8388607u) | 8388608u);
}
v6 = uint(158u < v8);
if (uint(v8 < 150u) != 0u) {
v7 = ((0u & (0u - uint(uint(v8 < 119u) != 0u))) | ((v7 >> ((150u - v8) & 31u)) & (~(0u - uint(uint(v8 < 119u) != 0u)))));
} else {
v7 = (v7 << ((v8 - 150u) & 31u));
}
v2 = ((((2147483648u & (0u - uint(v5 != 0u))) | (2147483647u & (~(0u - uint(v5 != 0u))))) & (0u - uint((v6 | uint(2147483648u <= v7)) != 0u))) | ((((0u - v7) & (0u - uint(v5 != 0u))) | (v7 & (~(0u - uint(v5 != 0u))))) & (~(0u - uint((v6 | uint(2147483648u <= v7)) != 0u)))));
}
if (uint(((gid.x * info[0]) + lid.x) < info[4]) != 0u) {
b2[((gid.x * info[0]) + lid.x)] = v2;
} else {
}
}
