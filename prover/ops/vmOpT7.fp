// Opcode 7, Ext Zext32: one pass of vm_step against one machine step. This is hol/vm/vmOpT7Script.sml, written in the surface
// language; vmOpT7FpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, vmStepFp, vmOpsFp, finite_map, mlstring, ffi, alignment,
       words, combin;

// The VM's zero extension: the low 32 bits, masked.
theorem zext32_and(word64 x)
    ensures  ext_eval(Zext32, x) == bit_and(x, 4294967295)
{
    by simplify(ext_eval), bits;
}

theorem vm_step_op7(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                    hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires p.code_byte(8 * s.pc) == 7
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
    // Ext Zext32's other fields: two registers, a zero byte and a zero immediate, as the VM tests them.
    let ok = to_num(b1) < 16 and to_num(b2) < 16 and b3 == 0
             and bit_or(to_word64(to_num(p.code_byte(8 * s.pc + 4))), bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 5))), 8),
                        bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 6))), 16),
                               shift_left(to_word(to_num(p.code_byte(8 * s.pc + 7))), 24)))) == 0;
    // The machine pays one unit of fuel; register a gets register b's value, extended, and the pc moves on, if the fields are
    // right, and it traps Illegal otherwise.
    zext32_and(s.regs(to_num(b2)));
    imm_zero(p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5), p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    have step(fo, host, p, s, w) ==
             (if (ok) goto(p, set_reg(s.regs, to_num(b1), ext_eval(Zext32, s.regs(to_num(b2)))), s.mem, s with { fuel = s.fuel - 1 },
                           s.pc + 1)
              else s with { fuel = s.fuel - 1, stat = Trapped(Illegal) }, w)
        by rewrite(step, step_cost_1, fetch, module_on, decode, exec, is_reg), simplify();
    // What the VM reads: the control block's words, the instruction's bytes, and where the registers are.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    // The fuel word first; then Ext Zext32 writes register a and moves the pc on, and anything else writes Illegal's code.
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    let M3 = goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len),
                      update(r + shift_left(to_word(to_num(b1)), 3), Word(bit_and(s.regs(to_num(b2)), 4294967295)), M1));
    let M2 = update(k + 16, Word(stat_code(Trapped(Illegal))), M1);
    have evaluate((vm_step_body, t)) ==
             (Some(panSem.Return(Val(Word(0)))),
              t with { locals = empty_map, clock = if (ok) t.clock - 4 else t.clock - 2, memory = if (ok) M3 else M2 })
        by run_op(vm_step_body), simplify();
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    if (ok) {
        // So the block holds the machine after the write and the jump, and only the fuel, register a, pc or status words
        // changed.
        rep_next(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, to_num(b1),
                 bit_and(s.regs(to_num(b2)), 4294967295));
        frame_next(k, r, m, h, p, M1, to_num(b1), bit_and(s.regs(to_num(b2)), 4294967295),
                   to_word(s.pc) + 1, to_word(p.code_len));
        frame_trans(k, r, m, h, p, M3, M1, t.memory);
        by with t.clock - 4, with M3, simplify();
    } else {
        // And otherwise the trapped machine, with only the fuel and status words changed.
        rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(Illegal));
        frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(Illegal))))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, M2, M1, t.memory);
        by with t.clock - 2, with M2, simplify();
    }
}
