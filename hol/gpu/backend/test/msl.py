"""The IR printed as Metal Shading Language: the shape the HOL printer will have. Test code only.

Every value is a uint; signed operations read it with as_type<int>. Buffer b is `device uint* b<b>` at [[buffer(b)]]; one more
buffer, `info`, holds the buffers' lengths and then the bounds. The workgroup memory is zeroed at entry, then a barrier (always, so
every kernel starts the same way), since MSL leaves threadgroup memory undefined. Registers and counters are locals set to 0.
LFAdd, LFSub and LFMul call fadd, fsub and fmul, which compute in float under `fp math_mode(safe)` and `fp contract(off)`."""

U = {'LNeg': '-', 'LNot': '~'}
BINS = {'LAdd': '+', 'LSub': '-', 'LMul': '*', 'LAnd': '&', 'LOr': '|', 'LXor': '^', 'LShl': '<<', 'LShrU': '>>',
        'LDivU': '/', 'LRemU': '%'}
SIGNED = {'LShrS': '>>', 'LDivS': '/', 'LRemS': '%'}
CMP = {'LEq': '==', 'LNe': '!=', 'LLtU': '<', 'LLeU': '<='}
SCMP = {'LLtS': '<', 'LLeS': '<='}
FOP = {'LFAdd': 'fadd', 'LFSub': 'fsub', 'LFMul': 'fmul'}
HEAD = ('#include <metal_stdlib>\nusing namespace metal;\n\n'
        '#pragma METAL fp math_mode(safe)\n#pragma METAL fp contract(off)\n'
        'static uint fadd(uint a, uint b) { float r = as_type<float>(a) + as_type<float>(b); return as_type<uint>(r); }\n'
        'static uint fsub(uint a, uint b) { float r = as_type<float>(a) - as_type<float>(b); return as_type<uint>(r); }\n'
        'static uint fmul(uint a, uint b) { float r = as_type<float>(a) * as_type<float>(b); return as_type<uint>(r); }\n\n')
AOP = ['atomic_fetch_add_explicit', 'atomic_fetch_min_explicit', 'atomic_fetch_max_explicit', 'atomic_fetch_min_explicit',
       'atomic_fetch_max_explicit', 'atomic_fetch_and_explicit', 'atomic_fetch_or_explicit', 'atomic_fetch_xor_explicit']
SIGNED_AOP = {3, 4}


def si(x): return 'as_type<int>(%s)' % x


def exp(e, nh):
    t = e[0]
    if t == 'LConst': return '%du' % e[1]
    if t == 'LVar': return 'v%d' % e[1]
    if t == 'LLocalId': return 'lid'
    if t == 'LGroupId': return 'gid'
    if t == 'LGroupSize': return 'gsz'
    if t == 'LNumGroups': return 'ngr'
    if t == 'LBound': return 'info[%d]' % (nh + e[1])
    if t == 'LLen': return 'info[%d]' % e[1]
    if t == 'LUn': return '(%s%s)' % (U[e[1]], exp(e[2], nh))
    if t == 'LSel': return 'select(%s, %s, %s != 0u)' % (exp(e[3], nh), exp(e[2], nh), exp(e[1], nh))
    op, x, y = e[1], exp(e[2], nh), exp(e[3], nh)
    if op in FOP: return '%s(%s, %s)' % (FOP[op], x, y)
    if op in BINS: return '(%s %s %s)' % (x, BINS[op], y)
    if op in SIGNED: return 'as_type<uint>(%s %s %s)' % (si(x), SIGNED[op], si(y))
    if op in CMP: return 'uint(%s %s %s)' % (x, CMP[op], y)
    return 'uint(%s %s %s)' % (si(x), SCMP[op], si(y))


def place(sp):
    return 'b%d' % sp[1] if sp[0] == 'LBuf' else 'sh'


def stmt(s, nh, ind):
    p = '    ' * ind
    k = s[0]
    if k == 'LSkip': return ''
    if k == 'LSet': return '%sv%d = %s;\n' % (p, s[1], exp(s[2], nh))
    if k == 'LLoad': return '%sv%d = %s[%s];\n' % (p, s[1], place(s[2]), exp(s[3], nh))
    if k == 'LStore': return '%s%s[%s] = %s;\n' % (p, place(s[1]), exp(s[2], nh), exp(s[3], nh))
    if k == 'LAtomic':
        op, sp = s[1], s[2]
        space = 'device' if sp[0] == 'LBuf' else 'threadgroup'
        ty, v = ('atomic_int', si(exp(s[4], nh))) if op in SIGNED_AOP else ('atomic_uint', exp(s[4], nh))
        return '%s%s((%s %s*)&%s[%s], %s, memory_order_relaxed);\n' % (p, AOP[op], space, ty, place(sp), exp(s[3], nh), v)
    if k == 'LBarrier': return '%sthreadgroup_barrier(mem_flags::mem_threadgroup);\n' % p
    if k == 'LSeq': return stmt(s[1], nh, ind) + stmt(s[2], nh, ind)
    if k == 'LIf':
        a, b = stmt(s[2], nh, ind + 1), stmt(s[3], nh, ind + 1)
        out = '%sif (%s != 0u) {\n%s%s}' % (p, exp(s[1], nh), a, p)
        return out + (' else {\n%s%s}\n' % (b, p) if b else '\n')
    if k == 'LFor':
        c = s[1]
        return '%s{\n%s    uint n%d = %s;\n%s    for (v%d = 0u; v%d < n%d; v%d = v%d + 1u) {\n%s%s    }\n%s}\n' % (
            p, p, c, exp(s[2], nh), p, c, c, c, c, c, stmt(s[3], nh, ind + 2), p, p)
    raise ValueError(k)


def nvars(s, acc):
    if isinstance(s, tuple):
        if s and s[0] in ('LVar', 'LSet', 'LLoad', 'LFor'): acc.add(s[1])
        for x in s: nvars(x, acc)
    return acc


def kernel(lk, nh, name='fahr'):
    body, shared = lk
    vs = sorted(nvars(body, set()))
    args = ''.join('    device uint* b%d [[buffer(%d)]],\n' % (b, b) for b in range(nh))
    out = HEAD
    out += 'kernel void %s(\n%s    constant uint* info [[buffer(%d)]],\n' % (name, args, nh)
    out += ('    uint lid [[thread_position_in_threadgroup]], uint gid [[threadgroup_position_in_grid]],\n'
            '    uint gsz [[threads_per_threadgroup]], uint ngr [[threadgroups_per_grid]])\n{\n')
    if vs: out += '    uint %s;\n' % ', '.join('v%d = 0u' % v for v in vs)
    out += '    threadgroup uint sh[%d];\n' % max(shared, 1)
    out += '    for (uint z = lid; z < %du; z = z + gsz) sh[z] = 0u;\n' % shared
    out += '    threadgroup_barrier(mem_flags::mem_threadgroup);\n'
    return out + stmt(body, nh, 1) + '}\n'
