/* One prepared-code interpreter, included once per tier. The macros say what it does:

     T_NAME      the function
     T_STATIC    jump targets and falling off the end are settled when the code is prepared
     T_LIMIT     one comparison for a bounds check, against a limit computed once
     T_BLOCKS    fuel charged once per block rather than once per instruction
     T_FUSE      superinstructions
     T_NOFUEL    no fuel at all: prices fuel, not a candidate
     T_NOBOUNDS  no bounds check at all: prices the check, not a candidate
     T_WIDE      load64 and store64 as one machine access rather than eight

   Every tier but the priced ones ends in exactly the state nf_step reaches, fuel included,
   and the harness checks that. */

static void T_NAME(const nf_prog *p, nf_state *s, const nf_slot *d)
{
    const nf_slot *ip;
    uint64_t *r = s->regs;
    uint8_t *m = p->mem;
    uint64_t fuel = s->fuel;
    const uint64_t code_len = p->code_len;
#if defined(T_LIMIT)
    const uint64_t lim1 = p->mem_size - 1;
    const uint64_t lim8 = p->mem_size - 8;
#else
    const uint64_t ms = p->mem_size;
#endif

    if (s->status != NF_RUNNING) {
        return;
    }
    if (s->pc >= code_len) {
        nf_step(p, s);
        return;
    }
    ip = d + s->pc;

#if defined(T_BLOCKS)
#define T_ENTER(target) { ip = (target); goto enter; }
#define T_REFUND (ip->rem - 1)
#define T_NEXT { ip = ip + 1; goto dispatch; }
#else
#define T_ENTER(target) { ip = (target); goto enter; }
#define T_REFUND 0
#define T_NEXT { ip = ip + 1; goto enter; }
#endif

#if defined(T_STATIC)
#define T_FALL T_NEXT
#define T_JUMP(t) T_ENTER(d + (t))
#else
#define T_FALL { if ((uint64_t)(ip - d) + 1 >= code_len) { goto bad_pc; } T_NEXT }
#define T_JUMP(t) { if ((uint64_t)(t) >= code_len) { goto bad_pc; } T_ENTER(d + (t)) }
#endif

#if defined(T_NOBOUNDS)
#define T_CHECK(ea, n)
#elif defined(T_LIMIT)
#define T_CHECK(ea, n) if ((ea) > (n == 1 ? lim1 : lim8)) { goto mem_fault; }
#else
#define T_CHECK(ea, n) if (ms < (n) || (ea) > ms - (n)) { goto mem_fault; }
#endif

enter:
#if defined(T_NOFUEL)
    goto dispatch;
#elif defined(T_BLOCKS)
    {
        uint64_t need = ip->rem;
        if (need == 0 || fuel < need) {
            /* A slow instruction, or too little fuel for the block: one step of the proved VM. */
            goto slow;
        }
        fuel = fuel - need;
    }
#else
    if (ip->op == NF_S_SLOW) {
        goto slow;
    }
    if (fuel == 0) {
        goto slow;
    }
    fuel = fuel - 1;
#endif

dispatch:
    switch (ip->op) {
    case NF_S_SLOW:
        goto slow;
    case NF_S_LI:
        r[ip->a] = (uint64_t)(int64_t)(int32_t)ip->imm;
        T_FALL
    case NF_S_MOV:
        r[ip->a] = r[ip->b];
        T_FALL
    case NF_S_ADD:
        r[ip->a] = r[ip->b] + r[ip->c];
        T_FALL
    case NF_S_SUB:
        r[ip->a] = r[ip->b] - r[ip->c];
        T_FALL
    case NF_S_MUL:
        r[ip->a] = r[ip->b] * r[ip->c];
        T_FALL
    case NF_S_AND:
        r[ip->a] = r[ip->b] & r[ip->c];
        T_FALL
    case NF_S_OR:
        r[ip->a] = r[ip->b] | r[ip->c];
        T_FALL
    case NF_S_XOR:
        r[ip->a] = r[ip->b] ^ r[ip->c];
        T_FALL
    case NF_S_SHL:
        r[ip->a] = r[ip->b] << (r[ip->c] & 63);
        T_FALL
    case NF_S_SHR:
        r[ip->a] = r[ip->b] >> (r[ip->c] & 63);
        T_FALL
    case NF_S_LTU:
        r[ip->a] = r[ip->b] < r[ip->c];
        T_FALL
    case NF_S_EQ:
        r[ip->a] = r[ip->b] == r[ip->c];
        T_FALL
    case NF_S_DIVU: {
        uint64_t y = r[ip->c];
        if (y == 0) { goto div_zero; }
        r[ip->a] = r[ip->b] / y;
        T_FALL
    }
    case NF_S_REMU: {
        uint64_t y = r[ip->c];
        if (y == 0) { goto div_zero; }
        r[ip->a] = r[ip->b] % y;
        T_FALL
    }
    case NF_S_LOAD8: {
        uint64_t ea = r[ip->b] + (uint64_t)(int64_t)(int32_t)ip->imm;
        T_CHECK(ea, 1)
        r[ip->a] = m[ea];
        T_FALL
    }
    case NF_S_LOAD64: {
        uint64_t ea = r[ip->b] + (uint64_t)(int64_t)(int32_t)ip->imm;
        T_CHECK(ea, 8)
#if defined(T_WIDE)
        r[ip->a] = *(const uint64_t *)(m + ea);
#else
        {
            const uint8_t *q = m + ea;
            uint64_t v = q[7];
            v = (v << 8) | q[6];
            v = (v << 8) | q[5];
            v = (v << 8) | q[4];
            v = (v << 8) | q[3];
            v = (v << 8) | q[2];
            v = (v << 8) | q[1];
            v = (v << 8) | q[0];
            r[ip->a] = v;
        }
#endif
        T_FALL
    }
    case NF_S_STORE8: {
        uint64_t ea = r[ip->b] + (uint64_t)(int64_t)(int32_t)ip->imm;
        T_CHECK(ea, 1)
        m[ea] = (uint8_t)r[ip->a];
        T_FALL
    }
    case NF_S_STORE64: {
        uint64_t ea = r[ip->b] + (uint64_t)(int64_t)(int32_t)ip->imm;
        T_CHECK(ea, 8)
#if defined(T_WIDE)
        *(uint64_t *)(m + ea) = r[ip->a];
#else
        {
            uint8_t *q = m + ea;
            uint64_t v = r[ip->a];
            q[0] = (uint8_t)v;
            q[1] = (uint8_t)(v >> 8);
            q[2] = (uint8_t)(v >> 16);
            q[3] = (uint8_t)(v >> 24);
            q[4] = (uint8_t)(v >> 32);
            q[5] = (uint8_t)(v >> 40);
            q[6] = (uint8_t)(v >> 48);
            q[7] = (uint8_t)(v >> 56);
        }
#endif
        T_FALL
    }
    case NF_S_JMP:
        T_JUMP(ip->imm)
    case NF_S_BNZ:
        if (r[ip->a] != 0) {
            T_JUMP(ip->imm)
        }
#if defined(T_STATIC)
        T_ENTER(ip + 1)
#else
        T_FALL
#endif
    case NF_S_JAL: {
        uint64_t pc = (uint64_t)(ip - d);
        r[ip->a] = pc + 1;
        T_JUMP(ip->imm)
    }
    case NF_S_JR: {
        uint64_t t = r[ip->a];
        if (t >= code_len) { goto bad_pc; }
        T_ENTER(d + t)
    }
#if defined(T_FUSE)
    case NF_S_LTU_BNZ: {
        uint64_t v = r[ip->b] < r[ip->c];
        r[ip->a] = v;
        if (v != 0) {
            T_ENTER(d + ip->imm)
        }
        T_ENTER(ip + 2)
    }
    case NF_S_EQ_BNZ: {
        uint64_t v = r[ip->b] == r[ip->c];
        r[ip->a] = v;
        if (v != 0) {
            T_ENTER(d + ip->imm)
        }
        T_ENTER(ip + 2)
    }
    case NF_S_ADD_JMP:
        r[ip->a] = r[ip->b] + r[ip->c];
        T_ENTER(d + ip->imm)
#endif
    default:
        goto slow;
    }

slow:
    /* The proved VM takes this one step, charging its own fuel. */
    s->pc = (uint64_t)(ip - d);
    s->fuel = fuel;
    nf_step(p, s);
    if (s->status != NF_RUNNING) {
        return;
    }
    fuel = s->fuel;
    ip = d + s->pc;
    goto enter;

bad_pc:
    s->status = NF_TRAP_BAD_PC;
    goto out;
mem_fault:
    s->status = NF_TRAP_MEM_FAULT;
    goto out;
div_zero:
    s->status = NF_TRAP_DIV_ZERO;
    goto out;
out:
#if defined(T_BLOCKS)
    fuel = fuel + T_REFUND;
#endif
    s->pc = (uint64_t)(ip - d);
    s->fuel = fuel;
}

#undef T_ENTER
#undef T_REFUND
#undef T_NEXT
#undef T_FALL
#undef T_JUMP
#undef T_CHECK
#undef T_NAME
#undef T_STATIC
#undef T_LIMIT
#undef T_BLOCKS
#undef T_FUSE
#undef T_NOFUEL
#undef T_NOBOUNDS
#undef T_WIDE
