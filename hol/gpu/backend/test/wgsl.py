"""The IR printed as WGSL: the shape the HOL printer will have. Test code only.

Every value is a u32; signed operations read it with bitcast<i32>. Buffer b is `b<b>` at @group(0) @binding(b); one more storage
buffer, `info`, holds the workgroup size, the buffers' lengths and then the bounds. The workgroup size is the override constant `wgs`, so one module serves
every shape. WGSL promises zeroed workgroup memory, but wgpu-native 0.33 on Metal does not give it (a dirty threadgroup is seen
from a fresh dispatch), so the kernel zeroes it itself, as for MSL. Three things differ from MSL:
- an atomic needs an atomic type, so a buffer that any atomic touches is declared array<atomic<u32>>, or atomic<i32> where a
  signed min or max is applied (bitcast in and out), and every access to it is an atomic one; one needing both is refused;
- an operation whose operands are all constants is a const-expression, and one that overflows is a shader-creation error, so the
  printer folds constants first (the IR's own operations, so the meaning is unchanged);
- the workgroup size is an override, and naga folds an override through a let, so gsz is info[0], the lengths and bounds after
  it; and a constant index past a fixed array, or of 2^31 or more into any, is an error even where a guard makes it dead, so an
  if on a constant is folded, and so is a guard k < len(b) with k at least 2^30, false since a WebGPU binding is under 2^30 words."""

M = 0xFFFFFFFF
U = {'LNot': '~'}
BINS = {'LAdd': '+', 'LSub': '-', 'LMul': '*', 'LAnd': '&', 'LOr': '|', 'LXor': '^', 'LShl': '<<', 'LShrU': '>>',
        'LDivU': '/', 'LRemU': '%'}
SIGNED = {'LShrS': '>>', 'LDivS': '/', 'LRemS': '%'}
CMP = {'LEq': '==', 'LNe': '!=', 'LLtU': '<', 'LLeU': '<='}
SCMP = {'LLtS': '<', 'LLeS': '<='}
AOP = ['atomicAdd', 'atomicMin', 'atomicMax', 'atomicMin', 'atomicMax', 'atomicAnd', 'atomicOr', 'atomicXor']


class Refused(Exception):
    pass


def s32(x): return x - (1 << 32) if x & 0x80000000 else x


def lbin(op, x, y):
    """gpuLir's lbin: the raw operation, None where it is undefined."""
    if op == 'LAdd': return (x + y) & M
    if op == 'LSub': return (x - y) & M
    if op == 'LMul': return (x * y) & M
    if op == 'LAnd': return x & y
    if op == 'LOr': return x | y
    if op == 'LXor': return x ^ y
    if op in ('LShl', 'LShrU', 'LShrS'):
        if y >= 32: return None
        if op == 'LShl': return (x << y) & M
        if op == 'LShrU': return x >> y
        return (s32(x) >> y) & M
    if op in ('LDivU', 'LRemU'):
        if y == 0: return None
        return x // y if op == 'LDivU' else x % y
    if op in ('LDivS', 'LRemS'):
        if y == 0 or (x == 0x80000000 and y == M): return None
        a, b = s32(x), s32(y)
        q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
        return (q if op == 'LDivS' else a - q * b) & M
    if op == 'LEq': return int(x == y)
    if op == 'LNe': return int(x != y)
    if op == 'LLtU': return int(x < y)
    if op == 'LLtS': return int(s32(x) < s32(y))
    if op == 'LLeU': return int(x <= y)
    if op == 'LLeS': return int(s32(x) <= s32(y))
    raise ValueError(op)


def fold(e):
    t = e[0]
    if t == 'LUn':
        a = fold(e[2])
        if a[0] == 'LConst': return ('LConst', (-a[1] if e[1] == 'LNeg' else ~a[1]) & M)
        return ('LUn', e[1], a)
    if t == 'LBin':
        a, b = fold(e[2]), fold(e[3])
        if a[0] == 'LConst' and b[0] == 'LConst':
            v = lbin(e[1], a[1], b[1])
            if v is not None: return ('LConst', v)
        return ('LBin', e[1], a, b)
    if t == 'LSel':
        c, a, b = fold(e[1]), fold(e[2]), fold(e[3])
        if c[0] == 'LConst' and a[0] == 'LConst' and b[0] == 'LConst': return a if c[1] else b
        return ('LSel', c, a, b)
    return e


def si(x): return 'bitcast<i32>(%s)' % x


def exp(e, nh, atom):
    t = e[0]
    if t == 'LConst': return '%du' % e[1]
    if t == 'LVar': return 'v%d' % e[1]
    if t == 'LLocalId': return 'lid.x'
    if t == 'LGroupId': return 'gid.x'
    if t == 'LGroupSize': return 'gsz'
    if t == 'LNumGroups': return 'ngr.x'
    if t == 'LBound': return 'info[%d]' % (1 + nh + e[1])
    if t == 'LLen': return 'info[%d]' % (1 + e[1])
    if t == 'LUn':
        x = exp(e[2], nh, atom)
        return '(0u - %s)' % x if e[1] == 'LNeg' else '(~%s)' % x
    if t == 'LSel':
        # (a & m) | (b & ~m) with m all ones when the condition holds: naga prints select() as ?:, which Apple's compiler
        # miscompiles in some kernels on the M1 (see the MSL note); a mask is the same word with no ?: to print.
        m = '(0u - u32(%s != 0u))' % exp(e[1], nh, atom)
        return '((%s & %s) | (%s & ~%s))' % (exp(e[2], nh, atom), m, exp(e[3], nh, atom), m)
    op, x, y = e[1], exp(e[2], nh, atom), exp(e[3], nh, atom)
    if op in BINS: return '(%s %s %s)' % (x, BINS[op], y)
    if op in SIGNED:
        return 'bitcast<u32>(%s %s %s)' % (si(x), SIGNED[op], y if op == 'LShrS' else si(y))
    if op in CMP: return 'u32(%s %s %s)' % (x, CMP[op], y)
    return 'u32(%s %s %s)' % (si(x), SCMP[op], si(y))


def place(sp):
    return 'b%d' % sp[1] if sp[0] == 'LBuf' else 'sh'


def is_atomic(sp, atom):
    return sp in atom


def stmt(s, nh, atom, ind):
    p = '    ' * ind
    E = lambda e: exp(e, nh, atom)
    k = s[0]
    if k == 'LSkip': return ''
    if k == 'LSet': return '%sv%d = %s;\n' % (p, s[1], E(s[2]))
    if k == 'LLoad':
        ref = '%s[%s]' % (place(s[2]), E(s[3]))
        if is_atomic(s[2], atom):
            ld = 'atomicLoad(&%s)' % ref
            return '%sv%d = %s;\n' % (p, s[1], 'bitcast<u32>(%s)' % ld if atom[s[2]] == 'i32' else ld)
        return '%sv%d = %s;\n' % (p, s[1], ref)
    if k == 'LStore':
        ref = '%s[%s]' % (place(s[1]), E(s[2]))
        if is_atomic(s[1], atom):
            v = si(E(s[3])) if atom[s[1]] == 'i32' else E(s[3])
            return '%satomicStore(&%s, %s);\n' % (p, ref, v)
        return '%s%s = %s;\n' % (p, ref, E(s[3]))
    if k == 'LAtomic':
        op, sp, ref, v = s[1], s[2], '&%s[%s]' % (place(s[2]), E(s[3])), E(s[4])
        if atom[sp] == 'i32': return '%s%s(%s, %s);\n' % (p, AOP[op], ref, si(v))
        return '%s%s(%s, %s);\n' % (p, AOP[op], ref, v)
    if k == 'LBarrier': return '%sworkgroupBarrier();\n' % p
    if k == 'LSeq': return stmt(s[1], nh, atom, ind) + stmt(s[2], nh, atom, ind)
    if k == 'LIf':
        a, b = stmt(s[2], nh, atom, ind + 1), stmt(s[3], nh, atom, ind + 1)
        out = '%sif (%s != 0u) {\n%s%s}' % (p, E(s[1]), a, p)
        return out + (' else {\n%s%s}\n' % (b, p) if b else '\n')
    if k == 'LFor':
        c = s[1]
        return '%s{\n%s    let n%d = %s;\n%s    for (v%d = 0u; v%d < n%d; v%d = v%d + 1u) {\n%s%s    }\n%s}\n' % (
            p, p, c, E(s[2]), p, c, c, c, c, c, stmt(s[3], nh, atom, ind + 2), p, p)
    raise ValueError(k)


def fold_s(s):
    k = s[0]
    if k == 'LSet': return ('LSet', s[1], fold(s[2]))
    if k == 'LLoad': return ('LLoad', s[1], s[2], fold(s[3]))
    if k == 'LStore': return ('LStore', s[1], fold(s[2]), fold(s[3]))
    if k == 'LAtomic': return ('LAtomic', s[1], s[2], fold(s[3]), fold(s[4]))
    if k == 'LSeq': return ('LSeq', fold_s(s[1]), fold_s(s[2]))
    if k == 'LIf':
        c = fold(s[1])
        if c[0] == 'LConst': return fold_s(s[2] if c[1] else s[3])
        # A guard k < len(b) with a constant k of 2^30 or more is false: a WebGPU binding is under 2^30 words.
        if c[0] == 'LBin' and c[1] == 'LLtU' and c[2][0] == 'LConst' and c[2][1] >= 1 << 30 and c[3][0] == 'LLen':
            return fold_s(s[3])
        return ('LIf', c, fold_s(s[2]), fold_s(s[3]))
    if k == 'LFor': return ('LFor', s[1], fold(s[2]), fold_s(s[3]))
    return s


def atomics(s, acc):
    """The spaces atomics touch, each with its atomic type: i32 where a signed min or max is applied, u32 where an unsigned one is,
    either for the rest (add, and, or, xor are the same bits for both). A space that needs both is refused."""
    if isinstance(s, tuple) and s:
        if s[0] == 'LAtomic':
            want = 'i32' if s[1] in (3, 4) else 'u32' if s[1] in (1, 2) else None
            have = acc.get(s[2])
            if have and want and have != want and have != 'any': raise Refused('signed and unsigned min/max on one buffer')
            acc[s[2]] = want or have or 'any'
        for x in s: atomics(x, acc)
    return acc


def nvars(s, acc):
    if isinstance(s, tuple):
        if s and s[0] in ('LVar', 'LSet', 'LLoad', 'LFor'): acc.add(s[1])
        for x in s: nvars(x, acc)
    return acc


def kernel(lk, nh):
    body, shared = lk
    body = fold_s(body)
    atom = atomics(body, {})
    vs = sorted(nvars(body, set()))
    out = ''
    for b in range(nh):
        ty = 'atomic<%s>' % atom[('LBuf', b)].replace('any', 'u32') if ('LBuf', b) in atom else 'u32'
        out += '@group(0) @binding(%d) var<storage, read_write> b%d: array<%s>;\n' % (b, b, ty)
    out += '@group(0) @binding(%d) var<storage, read> info: array<u32>;\n' % nh
    if shared or 'LShared' in repr(body):
        ty = 'atomic<%s>' % atom[('LShared',)].replace('any', 'u32') if ('LShared',) in atom else 'u32'
        out += 'var<workgroup> sh: array<%s, %d>;\n' % (ty, max(shared, 1))
    out += 'override wgs: u32 = 64u;\n\n@compute @workgroup_size(wgs)\n'
    out += ('fn main(@builtin(local_invocation_id) lid: vec3<u32>, @builtin(workgroup_id) gid: vec3<u32>,\n'
            '        @builtin(num_workgroups) ngr: vec3<u32>) {\n')
    out += '    let gsz: u32 = info[0];\n'
    for v in vs: out += '    var v%d: u32 = 0u;\n' % v
    if shared:
        st = ('atomicStore(&sh[z], 0%s)' % ('i' if atom[('LShared',)] == 'i32' else 'u')) if ('LShared',) in atom else 'sh[z] = 0u'
        out += '    for (var z = lid.x; z < %du; z = z + gsz) { %s; }\n    workgroupBarrier();\n' % (shared, st)
    return out + stmt(body, nh, atom, 1) + '}\n'
