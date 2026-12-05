"""FahrGPU's float operations as IR code on 32-bit integers, gpuSoftScript.sml's blocks written out in Python, for tests. A block reads
its operands from variables t + 1 and t + 2, leaves its result in variable t, and uses variables t to t + NVARS - 1. Test code only."""
NVARS = 11
NAN, INF, SGN, MAG = 0x7FC00000, 0x7F800000, 0x80000000, 0x7FFFFFFF


def C(w): return ('LConst', w & 0xFFFFFFFF)
def B(op, x, y): return ('LBin', op, x, y)
def sel(c, x, y): return ('LSel', c, x, y)
def seq(*ss):
    r = ss[-1]
    for s in reversed(ss[:-1]): r = ('LSeq', s, r)
    return r
def iff(c, a, b): return ('LIf', c, a, b)


def norm(w, m, e):
    """m shifted left until its top bit is bit w - 1, e reduced by the shift."""
    return seq(*[iff(B('LLtU', ('LVar', m), C(1 << (w - j))),
                     seq(('LSet', m, B('LShl', ('LVar', m), C(j))), ('LSet', e, B('LSub', ('LVar', e), C(j)))), ('LSkip',))
                 for j in (16, 8, 4, 2, 1)])


def unpack(m, e):
    """A finite magnitude other than 0: the mantissa with bit 23 set, and the exponent plus 64."""
    return iff(B('LLtU', ('LVar', m), C(0x800000)),
               seq(('LSet', e, C(65)), norm(24, m, e)),
               seq(('LSet', e, B('LAdd', B('LShrU', ('LVar', m), C(23)), C(64))),
                   ('LSet', m, B('LOr', B('LAnd', ('LVar', m), C(0x7FFFFF)), C(0x800000)))))


def rnd(t):
    """Sign t + 3, zero t + 4, q t + 5, exponent t + 6: q * 2 ^ (e - 512) rounded, into t."""
    V = lambda k: ('LVar', t + k)
    return seq(norm(32, t + 5, t + 6),
               ('LSet', t + 7, sel(B('LLtU', V(6), C(355)), B('LSub', C(362), V(6)), C(7))),
               iff(B('LLtU', C(31), V(7)), ('LSet', t, V(4)),
                   seq(('LSet', t + 8, B('LShrU', V(5), V(7))),
                       ('LSet', t + 9, B('LNe', B('LShl', V(8), V(7)), V(5))),
                       ('LSet', t + 10, B('LShrU', V(8), C(1))),
                       ('LSet', t + 8, B('LAdd', V(10), B('LAnd', V(8), B('LOr', V(9), B('LAnd', V(10), C(1)))))),
                       ('LSet', t + 8, B('LAdd', B('LShl', B('LSub', B('LAdd', V(6), V(7)), C(362)), C(23)), V(8))),
                       ('LSet', t, sel(B('LEq', V(8), C(0)), V(4),
                                       B('LOr', V(3), sel(B('LLtU', C(INF), V(8)), C(INF), V(8))))))))


def mags(t):
    """The operands' sign into t + 3, and their magnitudes into t + 1 and t + 2."""
    V = lambda k: ('LVar', t + k)
    return seq(('LSet', t + 3, B('LAnd', B('LXor', V(1), V(2)), C(SGN))), ('LSet', t + 4, V(3)),
               ('LSet', t + 1, B('LAnd', V(1), C(MAG))), ('LSet', t + 2, B('LAnd', V(2), C(MAG))))


def fmul(t):
    V = lambda k: ('LVar', t + k)
    ax, ay = V(1), V(2)
    lo = lambda v: B('LAnd', v, C(0xFFFF))
    hi = lambda v: B('LShrU', v, C(16))
    return seq(mags(t),
        iff(B('LOr', B('LLtU', C(INF), ax), B('LLtU', C(INF), ay)), ('LSet', t, C(NAN)),
        iff(B('LOr', B('LEq', ax, C(INF)), B('LEq', ay, C(INF))),
            ('LSet', t, sel(B('LOr', B('LEq', ax, C(0)), B('LEq', ay, C(0))), C(NAN), B('LOr', V(3), C(INF)))),
        iff(B('LOr', B('LEq', ax, C(0)), B('LEq', ay, C(0))), ('LSet', t, V(3)),
        seq(unpack(t + 1, t + 6), unpack(t + 2, t + 7),
            ('LSet', t + 8, B('LMul', lo(ax), lo(ay))),
            ('LSet', t + 5, B('LAdd', B('LShl', B('LMul', hi(ax), hi(ay)), C(16)),
                              B('LAdd', B('LAdd', B('LMul', hi(ax), lo(ay)), B('LMul', lo(ax), hi(ay))), hi(V(8))))),
            ('LSet', t + 5, B('LOr', V(5), B('LNe', lo(V(8)), C(0)))),
            ('LSet', t + 6, B('LAdd', B('LAdd', V(6), V(7)), C(100))),
            rnd(t))))))


def digit(t, b):
    """b more bits of the quotient t + 5, with its remainder t + 1, of t + 2."""
    V = lambda k: ('LVar', t + k)
    return seq(('LSet', t + 8, B('LShl', V(1), C(b))), ('LSet', t + 9, B('LDivU', V(8), V(2))),
               ('LSet', t + 1, B('LSub', V(8), B('LMul', V(9), V(2)))), ('LSet', t + 5, B('LAdd', B('LShl', V(5), C(b)), V(9))))


def fdiv(t):
    V = lambda k: ('LVar', t + k)
    ax, ay = V(1), V(2)
    return seq(mags(t),
        iff(B('LOr', B('LLtU', C(INF), ax), B('LLtU', C(INF), ay)), ('LSet', t, C(NAN)),
        iff(B('LEq', ax, C(INF)), ('LSet', t, sel(B('LEq', ay, C(INF)), C(NAN), B('LOr', V(3), C(INF)))),
        iff(B('LEq', ay, C(INF)), ('LSet', t, V(3)),
        iff(B('LEq', ay, C(0)), ('LSet', t, sel(B('LEq', ax, C(0)), C(NAN), B('LOr', V(3), C(INF)))),
        iff(B('LEq', ax, C(0)), ('LSet', t, V(3)),
        seq(unpack(t + 1, t + 6), unpack(t + 2, t + 7),
            ('LSet', t + 5, C(0)), digit(t, 0), digit(t, 8), digit(t, 8), digit(t, 8), digit(t, 6),
            ('LSet', t + 5, B('LOr', V(5), B('LNe', V(1), C(0)))),
            ('LSet', t + 6, B('LSub', B('LAdd', V(6), C(482)), V(7))),
            rnd(t))))))))


def root_step(t):
    """One more bit of the root t + 5, with its remainder t + 2, of the bits of t + 1 from the top."""
    V = lambda k: ('LVar', t + k)
    return seq(('LSet', t + 2, B('LOr', B('LShl', V(2), C(2)), B('LShrU', V(1), C(30)))),
               ('LSet', t + 1, B('LShl', V(1), C(2))),
               ('LSet', t + 8, B('LOr', B('LShl', V(5), C(2)), C(1))),
               ('LSet', t + 5, B('LShl', V(5), C(1))),
               iff(B('LLeU', V(8), V(2)),
                   seq(('LSet', t + 2, B('LSub', V(2), V(8))), ('LSet', t + 5, B('LOr', V(5), C(1)))), ('LSkip',)))


def fsqrt(t):
    V = lambda k: ('LVar', t + k)
    x = V(1)
    return seq(('LSet', t + 2, B('LAnd', x, C(MAG))),
        iff(B('LLtU', C(INF), V(2)), ('LSet', t, C(NAN)),
        iff(B('LEq', V(2), C(0)), ('LSet', t, x),
        iff(B('LNe', B('LAnd', x, C(SGN)), C(0)), ('LSet', t, C(NAN)),
        iff(B('LEq', V(2), C(INF)), ('LSet', t, x),
        seq(unpack(t + 1, t + 6),
            ('LSet', t + 1, B('LShl', V(1), B('LAdd', C(6), B('LAnd', V(6), C(1))))),
            ('LSet', t + 2, C(0)), ('LSet', t + 5, C(0)),
            *([root_step(t)] * 28),
            ('LSet', t + 5, B('LOr', V(5), B('LNe', V(2), C(0)))),
            ('LSet', t + 6, B('LAdd', B('LShrU', V(6), C(1)), C(390))),
            ('LSet', t + 3, C(0)), ('LSet', t + 4, C(0)),
            rnd(t)))))))


def unfin(m, e):
    """A finite magnitude: the mantissa, and the exponent, 1 for a subnormal."""
    M, E = ('LVar', m), ('LVar', e)
    return seq(('LSet', e, B('LShrU', M, C(23))),
               iff(B('LEq', E, C(0)), ('LSet', e, C(1)), ('LSet', m, B('LOr', B('LAnd', M, C(0x7FFFFF)), C(0x800000)))))


def fadd(t):
    V = lambda k: ('LVar', t + k)
    x, y, ax, ay = V(1), V(2), V(5), V(6)
    return seq(('LSet', t + 5, B('LAnd', x, C(MAG))), ('LSet', t + 6, B('LAnd', y, C(MAG))),
        iff(B('LOr', B('LLtU', C(INF), ax), B('LLtU', C(INF), ay)), ('LSet', t, C(NAN)),
        iff(B('LEq', ax, C(INF)), ('LSet', t, sel(B('LAnd', B('LEq', ay, C(INF)), B('LNe', x, y)), C(NAN), x)),
        iff(B('LEq', ay, C(INF)), ('LSet', t, y),
        seq(('LSet', t, B('LAnd', B('LAnd', x, y), C(SGN))),
            ('LSet', t + 3, B('LAnd', sel(B('LLtU', ax, ay), y, x), C(SGN))),
            ('LSet', t + 4, B('LAnd', B('LXor', x, y), C(SGN))),
            ('LSet', t + 1, sel(B('LLtU', ax, ay), ay, ax)), ('LSet', t + 2, sel(B('LLtU', ax, ay), ax, ay)),
            unfin(t + 1, t + 6), unfin(t + 2, t + 7),
            ('LSet', t + 1, B('LShl', V(1), C(6))), ('LSet', t + 2, B('LShl', V(2), C(6))),
            ('LSet', t + 7, B('LSub', V(6), V(7))),
            ('LSet', t + 8, sel(B('LLtU', C(31), V(7)), C(0), B('LShrU', V(2), B('LAnd', V(7), C(31))))),
            ('LSet', t + 9, B('LNe', B('LShl', V(8), B('LAnd', V(7), C(31))), V(2))),
            ('LSet', t + 5, sel(B('LEq', V(4), C(0)), B('LAdd', V(1), V(8)), B('LSub', B('LSub', V(1), V(8)), V(9)))),
            ('LSet', t + 5, B('LOr', B('LShl', V(5), C(1)), V(9))),
            ('LSet', t + 6, B('LAdd', V(6), C(355))), ('LSet', t + 4, C(0)),
            iff(B('LEq', V(5), C(0)), ('LSkip',), rnd(t)))))))


def ftoi(uns):
    def block(t):
        V = lambda k: ('LVar', t + k)
        sat = (iff(B('LNe', V(3), C(0)), ('LSet', t, C(0)), ('LSet', t, sel(V(4), C(0xFFFFFFFF), V(5)))) if uns else
               ('LSet', t, sel(B('LOr', V(4), B('LLeU', C(SGN), V(5))), sel(V(3), C(SGN), C(MAG)),
                               sel(V(3), B('LSub', C(0), V(5)), V(5)))))
        return seq(('LSet', t + 3, B('LAnd', V(1), C(SGN))), ('LSet', t + 5, B('LAnd', V(1), C(MAG))),
            iff(B('LLtU', C(INF), V(5)), ('LSet', t, C(0)),
            seq(unfin(t + 5, t + 6),
                ('LSet', t + 4, B('LLtU', C(158), V(6))),
                iff(B('LLtU', V(6), C(150)),
                    ('LSet', t + 5, sel(B('LLtU', V(6), C(119)), C(0), B('LShrU', V(5), B('LAnd', B('LSub', C(150), V(6)), C(31))))),
                    ('LSet', t + 5, B('LShl', V(5), B('LAnd', B('LSub', V(6), C(150)), C(31))))),
                sat)))
    return block


def itof(uns):
    def block(t):
        V = lambda k: ('LVar', t + k)
        return seq(('LSet', t + 3, C(0) if uns else B('LAnd', V(1), C(SGN))),
            iff(B('LEq', V(1), C(0)), ('LSet', t, C(0)),
            seq(('LSet', t + 5, V(1) if uns else sel(V(3), B('LSub', C(0), V(1)), V(1))),
                ('LSet', t + 4, C(0)), ('LSet', t + 6, C(512)), rnd(t))))
    return block


def fcmp(op):
    def block(t):
        V = lambda k: ('LVar', t + k)
        key = lambda x, a: sel(B('LAnd', x, C(SGN)), B('LSub', C(0), a), a)
        return seq(('LSet', t + 3, B('LAnd', V(1), C(MAG))), ('LSet', t + 4, B('LAnd', V(2), C(MAG))),
                   ('LSet', t + 5, key(V(1), V(3))), ('LSet', t + 6, key(V(2), V(4))),
                   ('LSet', t, sel(B('LOr', B('LLtU', C(INF), V(3)), B('LLtU', C(INF), V(4))), C(0), B(op, V(5), V(6)))))
    return block


def fsgn(op, w):
    def block(t):
        V = lambda k: ('LVar', t + k)
        return seq(('LSet', t + 2, B(op, V(1), C(w))), ('LSet', t, sel(B('LLtU', C(INF), B('LAnd', V(2), C(MAG))), C(NAN), V(2))))
    return block


def fsub(t): return seq(('LSet', t + 2, B('LXor', ('LVar', t + 2), C(SGN))), fadd(t))


UN = {2: fsgn('LXor', SGN), 3: fsgn('LAnd', MAG), 4: fsqrt, 5: ftoi(False), 6: ftoi(True), 7: itof(False), 8: itof(True)}
BIN = {19: fadd, 20: fsub, 21: fmul, 22: fdiv, 23: fcmp('LEq'), 24: fcmp('LLtS'), 25: fcmp('LLeS')}


# The target's own instructions where the operands' exponents keep the result normal (gpuSoft's hadd_b, hsub_b, hmul_b).
def erng(a, lo, n): return B('LLtU', B('LSub', B('LAnd', B('LShrU', ('LVar', a), C(23)), C(255)), C(lo)), C(n))
def V(a): return ('LVar', a)
def hadd(t):
    return iff(B('LAnd', B('LAnd', erng(t + 1, 25, 228), erng(t + 2, 25, 228)), B('LNe', B('LXor', V(t + 1), V(t + 2)), C(SGN))),
               ('LSet', t, B('LFAdd', V(t + 1), V(t + 2))), fadd(t))
def hsub(t):
    return iff(B('LAnd', B('LAnd', erng(t + 1, 25, 228), erng(t + 2, 25, 228)), B('LNe', V(t + 1), V(t + 2))),
               ('LSet', t, B('LFSub', V(t + 1), V(t + 2))), fsub(t))
def hmul(t):
    return iff(B('LAnd', erng(t + 1, 64, 126), erng(t + 2, 64, 126)), ('LSet', t, B('LFMul', V(t + 1), V(t + 2))), fmul(t))
HWBIN = {19: hadd, 20: hsub, 21: hmul}
