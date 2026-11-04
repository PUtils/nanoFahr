/* The "fused" tier rewritten in the subset of C that VST can reason about: no goto, which
   VST has no rule for, no side effects inside expressions, one memory access per statement.
   This is the shape a proved nf_run would have, so its time is the one that counts. Whatever
   it does not handle goes to nf_step, whose proof it would reuse. */
#include "bench.h"

void nf_run_plain(const nf_prog *p, nf_state *s, const nf_slot *d)
{
    uint64_t *r = s->regs;
    uint8_t *m = p->mem;
    uint64_t code_len = p->code_len;
    uint64_t ms = p->mem_size;
    uint64_t lim1 = ms - 1;
    uint64_t lim8 = ms - 8;
    uint32_t status = s->status;
    uint64_t pc;
    uint64_t fuel;

    if (status != NF_RUNNING) {
        return;
    }
    pc = s->pc;
    if (pc >= code_len) {
        nf_step(p, s);
        return;
    }
    fuel = s->fuel;

    while (1) {
        /* A block starts here. A slow slot, or too little fuel: one step of the proved VM. */
        uint64_t need = d[pc].rem;
        if (need == 0 || fuel < need) {
            s->pc = pc;
            s->fuel = fuel;
            nf_step(p, s);
            status = s->status;
            if (status != NF_RUNNING) {
                return;
            }
            pc = s->pc;
            fuel = s->fuel;
            continue;
        }
        fuel = fuel - need;

        while (1) {
            const nf_slot *ip = &d[pc];
            uint8_t op = ip->op;
            uint8_t a = ip->a;
            uint8_t b = ip->b;
            uint8_t c = ip->c;
            uint32_t imm = ip->imm;
            uint64_t x;
            uint64_t y;
            uint64_t ea;
            switch (op) {
            case NF_S_LI:
                if (imm >= 0x80000000u) {
                    x = (uint64_t)imm + 0xFFFFFFFF00000000ULL;
                } else {
                    x = (uint64_t)imm;
                }
                r[a] = x;
                pc = pc + 1;
                continue;
            case NF_S_MOV:
                x = r[b];
                r[a] = x;
                pc = pc + 1;
                continue;
            case NF_S_ADD:
                x = r[b];
                y = r[c];
                r[a] = x + y;
                pc = pc + 1;
                continue;
            case NF_S_SUB:
                x = r[b];
                y = r[c];
                r[a] = x - y;
                pc = pc + 1;
                continue;
            case NF_S_MUL:
                x = r[b];
                y = r[c];
                r[a] = x * y;
                pc = pc + 1;
                continue;
            case NF_S_AND:
                x = r[b];
                y = r[c];
                r[a] = x & y;
                pc = pc + 1;
                continue;
            case NF_S_OR:
                x = r[b];
                y = r[c];
                r[a] = x | y;
                pc = pc + 1;
                continue;
            case NF_S_XOR:
                x = r[b];
                y = r[c];
                r[a] = x ^ y;
                pc = pc + 1;
                continue;
            case NF_S_SHL:
                x = r[b];
                y = r[c];
                r[a] = x << (y & 63);
                pc = pc + 1;
                continue;
            case NF_S_SHR:
                x = r[b];
                y = r[c];
                r[a] = x >> (y & 63);
                pc = pc + 1;
                continue;
            case NF_S_LTU:
                x = r[b];
                y = r[c];
                if (x < y) { r[a] = 1; } else { r[a] = 0; }
                pc = pc + 1;
                continue;
            case NF_S_EQ:
                x = r[b];
                y = r[c];
                if (x == y) { r[a] = 1; } else { r[a] = 0; }
                pc = pc + 1;
                continue;
            case NF_S_DIVU:
                x = r[b];
                y = r[c];
                if (y == 0) {
                    s->status = NF_TRAP_DIV_ZERO;
                    s->pc = pc;
                    s->fuel = fuel + (uint64_t)ip->rem - 1;
                    return;
                }
                r[a] = x / y;
                pc = pc + 1;
                continue;
            case NF_S_REMU:
                x = r[b];
                y = r[c];
                if (y == 0) {
                    s->status = NF_TRAP_DIV_ZERO;
                    s->pc = pc;
                    s->fuel = fuel + (uint64_t)ip->rem - 1;
                    return;
                }
                r[a] = x % y;
                pc = pc + 1;
                continue;
            case NF_S_LOAD8: {
                uint8_t v;
                x = r[b];
                if (imm >= 0x80000000u) {
                    ea = x + (uint64_t)imm + 0xFFFFFFFF00000000ULL;
                } else {
                    ea = x + (uint64_t)imm;
                }
                if (ea > lim1) {
                    s->status = NF_TRAP_MEM_FAULT;
                    s->pc = pc;
                    s->fuel = fuel + (uint64_t)ip->rem - 1;
                    return;
                }
                v = m[ea];
                r[a] = (uint64_t)v;
                pc = pc + 1;
                continue;
            }
            case NF_S_STORE8:
                x = r[b];
                y = r[a];
                if (imm >= 0x80000000u) {
                    ea = x + (uint64_t)imm + 0xFFFFFFFF00000000ULL;
                } else {
                    ea = x + (uint64_t)imm;
                }
                if (ea > lim1) {
                    s->status = NF_TRAP_MEM_FAULT;
                    s->pc = pc;
                    s->fuel = fuel + (uint64_t)ip->rem - 1;
                    return;
                }
                m[ea] = (uint8_t)y;
                pc = pc + 1;
                continue;
            case NF_S_LOAD64: {
                uint8_t b0, b1, b2, b3, b4, b5, b6, b7;
                x = r[b];
                if (imm >= 0x80000000u) {
                    ea = x + (uint64_t)imm + 0xFFFFFFFF00000000ULL;
                } else {
                    ea = x + (uint64_t)imm;
                }
                if (ea > lim8) {
                    s->status = NF_TRAP_MEM_FAULT;
                    s->pc = pc;
                    s->fuel = fuel + (uint64_t)ip->rem - 1;
                    return;
                }
                b0 = m[ea];
                b1 = m[ea + 1];
                b2 = m[ea + 2];
                b3 = m[ea + 3];
                b4 = m[ea + 4];
                b5 = m[ea + 5];
                b6 = m[ea + 6];
                b7 = m[ea + 7];
                x = (uint64_t)b7;
                x = (x << 8) | (uint64_t)b6;
                x = (x << 8) | (uint64_t)b5;
                x = (x << 8) | (uint64_t)b4;
                x = (x << 8) | (uint64_t)b3;
                x = (x << 8) | (uint64_t)b2;
                x = (x << 8) | (uint64_t)b1;
                x = (x << 8) | (uint64_t)b0;
                r[a] = x;
                pc = pc + 1;
                continue;
            }
            case NF_S_STORE64:
                x = r[b];
                y = r[a];
                if (imm >= 0x80000000u) {
                    ea = x + (uint64_t)imm + 0xFFFFFFFF00000000ULL;
                } else {
                    ea = x + (uint64_t)imm;
                }
                if (ea > lim8) {
                    s->status = NF_TRAP_MEM_FAULT;
                    s->pc = pc;
                    s->fuel = fuel + (uint64_t)ip->rem - 1;
                    return;
                }
                m[ea] = (uint8_t)y;
                m[ea + 1] = (uint8_t)(y >> 8);
                m[ea + 2] = (uint8_t)(y >> 16);
                m[ea + 3] = (uint8_t)(y >> 24);
                m[ea + 4] = (uint8_t)(y >> 32);
                m[ea + 5] = (uint8_t)(y >> 40);
                m[ea + 6] = (uint8_t)(y >> 48);
                m[ea + 7] = (uint8_t)(y >> 56);
                pc = pc + 1;
                continue;
            case NF_S_JMP:
                pc = (uint64_t)imm;
                break;
            case NF_S_BNZ:
                x = r[a];
                if (x != 0) {
                    pc = (uint64_t)imm;
                } else {
                    pc = pc + 1;
                }
                break;
            case NF_S_JAL:
                r[a] = pc + 1;
                pc = (uint64_t)imm;
                break;
            case NF_S_JR:
                x = r[a];
                if (x >= code_len) {
                    s->status = NF_TRAP_BAD_PC;
                    s->pc = pc;
                    s->fuel = fuel;
                    return;
                }
                pc = x;
                break;
            case NF_S_LTU_BNZ:
                x = r[b];
                y = r[c];
                if (x < y) {
                    r[a] = 1;
                    pc = (uint64_t)imm;
                } else {
                    r[a] = 0;
                    pc = pc + 2;
                }
                break;
            case NF_S_EQ_BNZ:
                x = r[b];
                y = r[c];
                if (x == y) {
                    r[a] = 1;
                    pc = (uint64_t)imm;
                } else {
                    r[a] = 0;
                    pc = pc + 2;
                }
                break;
            case NF_S_ADD_JMP:
                x = r[b];
                y = r[c];
                r[a] = x + y;
                pc = (uint64_t)imm;
                break;
            default: /* NF_S_SLOW */
                break;
            }
            break;
        }
    }
}
