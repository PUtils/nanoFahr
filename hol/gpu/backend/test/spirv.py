"""The IR encoded as a SPIR-V 1.3 module: the shape the HOL encoder will have. Test code only.

Logical addressing, the GLSL450 memory model, capability Shader only. Every value is a 32-bit unsigned integer; the signed operations
are SPIR-V's own (OpSDiv, OpShiftRightArithmetic, OpSLessThan, OpAtomicSMin, ...), which read the bits as two's complement
whatever the type's signedness. The signed remainder is a - (a / b) * b, not OpSRem, which NVIDIA's compiler gets wrong. Buffer b is a StorageBuffer block at set 0 binding b; one more, `info`, holds the buffers' lengths
and then the bounds, as for MSL. The workgroup size is specialization constant 0, the WorkgroupSize built-in. Workgroup memory has no
initializer, so it is undefined at entry, and the module zeroes it and waits at a barrier first. Registers and counters are Function
variables initialized to 0. A comparison gives a bool, turned to 0 or 1 by OpSelect; an if tests its word against 0."""
import struct

# opcodes
CAP, MEMMODEL, ENTRY, EXECMODE, DECORATE, MEMBERDEC = 17, 14, 15, 16, 71, 72
TVOID, TBOOL, TINT, TVEC, TARRAY, TRTARRAY, TSTRUCT, TPTR, TFUNC = 19, 20, 21, 23, 28, 29, 30, 32, 33
CONST, SPECCONST, SPECCOMP = 43, 50, 51
FUNC, FUNCEND, VAR, LOAD, STORE, ACCESS, EXTRACT = 54, 56, 59, 61, 62, 65, 81
SELECT, CBARRIER = 169, 224
LOOPMERGE, SELMERGE, LABEL, BRANCH, BRCOND, RETURN = 246, 247, 248, 249, 250, 253
BIN = {'LAdd': 128, 'LSub': 130, 'LMul': 132, 'LDivU': 134, 'LDivS': 135, 'LRemU': 137, 'LRemS': 138,
       'LShl': 196, 'LShrU': 194, 'LShrS': 195, 'LOr': 197, 'LXor': 198, 'LAnd': 199}
FOP = {'LFAdd': 129, 'LFSub': 131, 'LFMul': 133}
CMP = {'LEq': 170, 'LNe': 171, 'LLtU': 176, 'LLtS': 177, 'LLeU': 178, 'LLeS': 179}
UN = {'LNeg': 126, 'LNot': 200}
AOP = [234, 237, 239, 236, 238, 240, 241, 242]          # gpuMachine's aop order: add umin umax smin smax and or xor
SC_INPUT, SC_WORKGROUP, SC_FUNCTION, SC_SB = 1, 4, 7, 12
SCOPE_DEVICE, SCOPE_WG = 1, 2
SEM_BARRIER = 0x8 | 0x100                                # AcquireRelease | WorkgroupMemory


def string(s):
    b = s.encode() + b'\0'
    b += b'\0' * (-len(b) % 4)
    return list(struct.unpack('<%dI' % (len(b) // 4), b))


class Module:
    def __init__(self):
        self.bound = 1
        self.head, self.dec, self.types, self.code = [], [], [], []
        self.cache = {}

    def id(self):
        self.bound += 1
        return self.bound - 1

    @staticmethod
    def ins(out, op, *ws):
        ws = [w for x in ws for w in (x if isinstance(x, list) else [x])]
        out.append(((len(ws) + 1) << 16) | op)
        out.extend(ws)

    def ty(self, key, op, *ws):
        """A type or constant, made once."""
        if key not in self.cache:
            i = self.id()
            self.ins(self.types, op, i, *ws)
            self.cache[key] = i
        return self.cache[key]

    def val(self, key, op, rty, *ws):
        """A constant or global variable (result type first), made once."""
        if key not in self.cache:
            i = self.id()
            self.ins(self.types, op, rty, i, *ws)
            self.cache[key] = i
        return self.cache[key]

    def op(self, op, rty, *ws):
        i = self.id()
        self.ins(self.code, op, rty, i, *ws)
        return i

    def words(self):
        body = self.head + self.dec + self.types + self.code
        return [0x07230203, 0x00010300, 0, self.bound, 0] + body


def module(lk, nh):
    body, shared = lk
    m = Module()
    u = m.ty('uint', TINT, 32, 0)
    b = m.ty('bool', TBOOL)
    void = m.ty('void', TVOID)
    v3 = m.ty('v3', TVEC, u, 3)
    def c(w): return m.val(('c', w), CONST, u, w & 0xFFFFFFFF)
    rta = m.ty('rta', TRTARRAY, u)
    blk = m.ty('blk', TSTRUCT, rta)
    p_blk = m.ty('p_blk', TPTR, SC_SB, blk)
    p_sbu = m.ty('p_sbu', TPTR, SC_SB, u)
    p_in3 = m.ty('p_in3', TPTR, SC_INPUT, v3)
    p_fu = m.ty('p_fu', TPTR, SC_FUNCTION, u)
    fty = m.ty('fty', TFUNC, void)
    m.ins(m.dec, DECORATE, rta, 6, 4)                  # ArrayStride 4
    m.ins(m.dec, DECORATE, blk, 2)                     # Block
    m.ins(m.dec, MEMBERDEC, blk, 0, 35, 0)             # Offset 0
    bufs = []
    for i in range(nh + 1):
        v = m.val(('buf', i), VAR, p_blk, SC_SB)
        m.ins(m.dec, DECORATE, v, 34, 0)               # DescriptorSet 0
        m.ins(m.dec, DECORATE, v, 33, i)               # Binding i
        bufs.append(v)
    info = bufs[nh]
    builtins = {}
    for name, bi in (('lid', 27), ('gid', 26), ('ngr', 24)):
        v = m.val(('in', name), VAR, p_in3, SC_INPUT)
        m.ins(m.dec, DECORATE, v, 11, bi)
        builtins[name] = v
    one = c(1)
    gsz = m.val('gsz', SPECCONST, u, 64)
    m.ins(m.dec, DECORATE, gsz, 1, 0)                  # SpecId 0
    wgsize = m.val('wgsize', SPECCOMP, v3, gsz, one, one)
    m.ins(m.dec, DECORATE, wgsize, 11, 25)             # BuiltIn WorkgroupSize
    arr = m.ty('sharr', TARRAY, u, c(max(shared, 1)))
    p_sh = m.ty('p_sh', TPTR, SC_WORKGROUP, arr)
    p_shu = m.ty('p_shu', TPTR, SC_WORKGROUP, u)
    sh = m.val('sh', VAR, p_sh, SC_WORKGROUP)

    floats = []
    main = m.id()
    m.ins(m.code, FUNC, void, main, 0, fty)
    m.ins(m.code, LABEL, m.id())
    vs = sorted(nvars(body, set()) | {'z'}, key=str)
    var = {}
    for r in vs:
        var[r] = m.op(VAR, p_fu, SC_FUNCTION, c(0))

    def label(l): m.ins(m.code, LABEL, l)
    def builtin(name): return m.op(EXTRACT, u, m.op(LOAD, v3, builtins[name]), 0)
    def ptr(sp, idx):
        if sp[0] == 'LBuf': return m.op(ACCESS, p_sbu, bufs[sp[1]], c(0), idx)
        return m.op(ACCESS, p_shu, sh, idx)
    def word(cond): return m.op(SELECT, u, cond, one, c(0))
    def test(x): return m.op(171, b, x, c(0))         # x != 0

    def exp(e):
        t = e[0]
        if t == 'LConst': return c(e[1])
        if t == 'LVar': return m.op(LOAD, u, var[e[1]])
        if t == 'LLocalId': return builtin('lid')
        if t == 'LGroupId': return builtin('gid')
        if t == 'LNumGroups': return builtin('ngr')
        if t == 'LGroupSize': return gsz
        if t == 'LBound': return m.op(LOAD, u, ptr(('LBuf', nh), c(nh + e[1])))
        if t == 'LLen': return m.op(LOAD, u, ptr(('LBuf', nh), c(e[1])))
        if t == 'LUn': return m.op(UN[e[1]], u, exp(e[2]))
        if t == 'LSel':
            cc, x, y = exp(e[1]), exp(e[2]), exp(e[3])
            return m.op(SELECT, u, test(cc), x, y)
        x, y = exp(e[2]), exp(e[3])
        if e[1] in FOP:
            fl = m.ty('float', 22, 32)
            r = m.op(FOP[e[1]], fl, m.op(124, fl, x), m.op(124, fl, y))
            m.ins(m.dec, DECORATE, r, 42)              # NoContraction
            floats.append(r)
            return m.op(124, u, r)
        if e[1] == 'LRemS':                            # a - (a / b) * b: NVIDIA's OpSRem is wrong on %uint operands
            return m.op(BIN['LSub'], u, x, m.op(BIN['LMul'], u, m.op(BIN['LDivS'], u, x, y), y))
        if e[1] in BIN: return m.op(BIN[e[1]], u, x, y)
        return word(m.op(CMP[e[1]], b, x, y))

    def stmt(s):
        k = s[0]
        if k == 'LSkip': return
        if k == 'LSet': m.ins(m.code, STORE, var[s[1]], exp(s[2])); return
        if k == 'LLoad': m.ins(m.code, STORE, var[s[1]], m.op(LOAD, u, ptr(s[2], exp(s[3])))); return
        if k == 'LStore':
            p = ptr(s[1], exp(s[2]))
            m.ins(m.code, STORE, p, exp(s[3])); return
        if k == 'LAtomic':
            p = ptr(s[2], exp(s[3]))
            v = exp(s[4])
            m.op(AOP[s[1]], u, p, c(SCOPE_DEVICE), c(0), v); return
        if k == 'LBarrier': m.ins(m.code, CBARRIER, c(SCOPE_WG), c(SCOPE_WG), c(SEM_BARRIER)); return
        if k == 'LSeq': stmt(s[1]); stmt(s[2]); return
        if k == 'LIf':
            cond = test(exp(s[1]))
            lt, lf, lm = m.id(), m.id(), m.id()
            m.ins(m.code, SELMERGE, lm, 0)
            m.ins(m.code, BRCOND, cond, lt, lf)
            label(lt); stmt(s[2]); m.ins(m.code, BRANCH, lm)
            label(lf); stmt(s[3]); m.ins(m.code, BRANCH, lm)
            label(lm); return
        if k == 'LFor':
            n = exp(s[2])
            loop(s[1], c(0), n, one, lambda: stmt(s[3])); return
        raise ValueError(k)

    def loop(cv, start, n, step, body_fn):
        m.ins(m.code, STORE, var[cv], start)
        lh, lc, lb, lk_, lm = m.id(), m.id(), m.id(), m.id(), m.id()
        m.ins(m.code, BRANCH, lh)
        label(lh); m.ins(m.code, LOOPMERGE, lm, lk_, 0); m.ins(m.code, BRANCH, lc)
        label(lc)
        m.ins(m.code, BRCOND, m.op(176, b, m.op(LOAD, u, var[cv]), n), lb, lm)
        label(lb); body_fn(); m.ins(m.code, BRANCH, lk_)
        label(lk_); m.ins(m.code, STORE, var[cv], m.op(128, u, m.op(LOAD, u, var[cv]), step)); m.ins(m.code, BRANCH, lh)
        label(lm)

    # the prologue (gpuSpirv.spv_pro), there when shared is 0 too: zero this thread's stride, wait, and set z back to 0
    loop('z', builtin('lid'), c(shared), gsz, lambda: m.ins(m.code, STORE, ptr(('LShared',), m.op(LOAD, u, var['z'])), c(0)))
    m.ins(m.code, CBARRIER, c(SCOPE_WG), c(SCOPE_WG), c(SEM_BARRIER))
    m.ins(m.code, STORE, var['z'], c(0))
    stmt(body)
    m.ins(m.code, RETURN)
    m.ins(m.code, FUNCEND)

    m.ins(m.head, CAP, 1)                              # Shader
    if floats:
        m.ins(m.head, CAP, 4467)                       # RoundingModeRTE
        m.ins(m.head, 10, string('SPV_KHR_float_controls'))
    m.ins(m.head, MEMMODEL, 0, 1)                      # Logical GLSL450
    m.ins(m.head, ENTRY, 5, main, string('main'), *builtins.values())
    m.ins(m.head, EXECMODE, main, 17, 1, 1, 1)         # LocalSize, overridden by WorkgroupSize
    if floats: m.ins(m.head, EXECMODE, main, 4462, 32)  # RoundingModeRTE for 32 bits
    return struct.pack('<%dI' % (m.bound and len(m.words())), *m.words())


def nvars(s, acc):
    if isinstance(s, tuple):
        if s and s[0] in ('LVar', 'LSet', 'LLoad', 'LFor'): acc.add(s[1])
        for x in s: nvars(x, acc)
    return acc
