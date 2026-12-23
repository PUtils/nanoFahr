// Opcode 31, Rems: one pass of vm_step against one machine step. This is hol/vm/vmOpT31Script.sml, written in the surface
// language; vmOpT31FpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, vmStepFp, vmOpsFp, finite_map, mlstring, ffi, alignment,
       words, combin, integer, integer_word;

// The VM tests a sign as the top bit shifted down: 1 or 0, as word_msb says.
theorem lsr63(word64 x)
    ensures  word_lsr(x, 63) == (if (word_msb(x)) 1 else 0)
{
    have word_msb(x) implies word_lsr(x, 63) == 1    by bits;
    have not word_msb(x) implies word_lsr(x, 63) == 0    by bits;
    by split_ifs, simplify();
}

// The machine's signed remainder, for a nonzero divisor, is HOL's word_rem: the remainder of the magnitudes, negated when
// the dividend is negative, as the VM computes it.
theorem rem_cases(word64 x, word64 y)
    requires y != 0
    ensures  i2w(int_rem(w2i(x), w2i(y))) == word_rem(x, y)
{
    by simplify(word_rem);
}

theorem vm_step_op31(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                     hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires p.code_byte(8 * s.pc) == 31
    requires t.locals == map_update(empty_map, ("k", Val(Word(k))))
    requires core_in(t.code)
    requires 200 <= t.clock
    ensures  exists num ck, fn(word64) -> word_lab<64> M' where
                 evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, clock = ck, memory = M' })
             and frame(k, r, m, h, p, M', t.memory) and t.clock <= ck + 200 and ck <= t.clock
             and rep(k, r, m, c, h, M', t.memaddrs, t.be, p, first(step(fo, host, p, s, w)))
             and second(step(fo, host, p, s, w)) == w
{
    let b1 = p.code_byte(8 * s.pc + 1);
    let b2 = p.code_byte(8 * s.pc + 2);
    let b3 = p.code_byte(8 * s.pc + 3);
    // Rems's other fields: three registers and a zero immediate, as the VM tests them.
    let ok = to_num(b1) < 16 and to_num(b2) < 16 and to_num(b3) < 16
             and bit_or(to_word64(to_num(p.code_byte(8 * s.pc + 4))), bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 5))), 8),
                        bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 6))), 16),
                               shift_left(to_word(to_num(p.code_byte(8 * s.pc + 7))), 24)))) == 0;
    let v = word_rem(s.regs(to_num(b2)), s.regs(to_num(b3)));
    // The machine pays one unit of fuel; register a gets the remainder of register b divided by register c, signed, and the pc
    // moves on, if the fields are right and register c is not 0; it traps DivZero if register c is 0, and Illegal if the fields
    // are wrong.
    imm_zero(p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5), p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    have step(fo, host, p, s, w) ==
             (if (ok) (if (s.regs(to_num(b3)) == 0) s with { fuel = s.fuel - 1, stat = Trapped(DivZero) }
                       else goto(p, set_reg(s.regs, to_num(b1), v), s.mem, s with { fuel = s.fuel - 1 }, s.pc + 1))
              else s with { fuel = s.fuel - 1, stat = Trapped(Illegal) }, w)
        by rewrite(step, step_cost_1, fetch, module_on, decode, exec, is_reg), simplify(rem_cases);
    // What the VM reads: the control block's words, the instruction's bytes, and where the registers are.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    // Register 0's word as the VM addresses it, for a third field of 0.
    have t.memory(r) == Word(s.regs(0)) and r in t.memaddrs and r != k + 8    by at(0), simplify();
    // The fuel word first; then Rems writes register a and moves the pc on, or writes DivZero's code if register c is 0, and
    // anything else writes Illegal's code.
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    let M3 = goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), update(r + shift_left(to_word(to_num(b1)), 3), Word(v), M1));
    let M4 = update(k + 16, Word(stat_code(Trapped(DivZero))), M1);
    let M2 = update(k + 16, Word(stat_code(Trapped(Illegal))), M1);
    have evaluate((vm_step_body, t)) ==
             (Some(panSem.Return(Val(Word(0)))),
              t with { locals = empty_map,
                       clock = if (ok) (if (s.regs(to_num(b3)) == 0) t.clock - 4 else t.clock - 71) else t.clock - 2,
                       memory = if (ok) (if (s.regs(to_num(b3)) == 0) M4 else M3) else M2 })
        by run_op(vm_step_body, lsr63), simplify(word_rem_def);
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    if (ok) {
        if (s.regs(to_num(b3)) == 0) {
            // The trap: only the fuel and status words changed.
            rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(DivZero));
            frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(DivZero))))    by simplify(wr, ctrl);
            frame_trans(k, r, m, h, p, M4, M1, t.memory);
            by with t.clock - 4, with M4, simplify();
        } else {
            // So the block holds the machine after the write and the jump, and only the fuel, register a, pc or status
            // words changed.
            rep_next(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, to_num(b1), v);
            frame_next(k, r, m, h, p, M1, to_num(b1), v, to_word(s.pc) + 1, to_word(p.code_len));
            frame_trans(k, r, m, h, p, M3, M1, t.memory);
            by with t.clock - 71, with M3, simplify();
        }
    } else {
        // And otherwise the trapped machine, with only the fuel and status words changed.
        rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(Illegal));
        frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(Illegal))))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, M2, M1, t.memory);
        by with t.clock - 2, with M2, simplify();
    }
}
