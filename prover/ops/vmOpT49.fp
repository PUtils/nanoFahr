// Opcode 49, Bnz: one pass of vm_step against one machine step. This is hol/vm/vmOpT49Script.sml, written in the surface
// language; vmOpT49FpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, vmStepFp, vmOpsFp, finite_map, mlstring, ffi, alignment,
       words, combin;

theorem vm_step_op49(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                    hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires p.code_byte(8 * s.pc) == 49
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
    // Bnz's other fields: a register and two zero bytes, as the VM tests them; the immediate is the target.
    let ok = to_num(b1) < 16 and b2 == 0 and b3 == 0;
    let x = s.regs(to_num(b1));
    let to = bit_or(to_word64(to_num(p.code_byte(8 * s.pc + 4))), bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 5))), 8),
                   bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 6))), 16),
                          shift_left(to_word(to_num(p.code_byte(8 * s.pc + 7))), 24))));
    imm_num(p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5), p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    // The machine pays one unit of fuel and jumps, to the next instruction if register a is 0 and to the target if not, if the
    // fields are right, and it traps Illegal otherwise.
    have step(fo, host, p, s, w) ==
             (if (ok) (if (x == 0) goto(p, s.regs, s.mem, s with { fuel = s.fuel - 1 }, s.pc + 1)
                       else goto(p, s.regs, s.mem, s with { fuel = s.fuel - 1 }, to_num(to)))
              else s with { fuel = s.fuel - 1, stat = Trapped(Illegal) }, w)
        by rewrite(step, step_cost_1, fetch, module_on, decode, exec, is_reg), simplify();
    // What the VM reads: the control block's words, the instruction's bytes, and where the registers are.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    // The fuel word first; then Bnz writes the pc, or BadPc's code, and anything else writes Illegal's code.
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    let M4 = goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), M1);
    let M3 = goto_mem(k, to, to_word(p.code_len), M1);
    let M2 = update(k + 16, Word(stat_code(Trapped(Illegal))), M1);
    have evaluate((vm_step_body, t)) ==
             (Some(panSem.Return(Val(Word(0)))),
              t with { locals = empty_map, clock = if (ok) t.clock - 4 else t.clock - 2,
                       memory = if (ok) (if (x == 0) M4 else M3) else M2 })
        by run_op(vm_step_body), simplify();
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    if (ok) {
        // So the block holds the machine after the jump, and only the fuel, pc or status words changed.
        if (x == 0) {
            rep_goto(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 });
            frame_goto(k, r, m, h, p, M1, to_word(s.pc) + 1, to_word(p.code_len));
            frame_trans(k, r, m, h, p, M4, M1, t.memory);
            by with t.clock - 4, with M4, simplify();
        } else {
            rep_jump(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, to);
            frame_goto(k, r, m, h, p, M1, to, to_word(p.code_len));
            frame_trans(k, r, m, h, p, M3, M1, t.memory);
            by with t.clock - 4, with M3, simplify();
        }
    } else {
        // And otherwise the trapped machine, with only the fuel and status words changed.
        rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(Illegal));
        frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(Illegal))))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, M2, M1, t.memory);
        by with t.clock - 2, with M2, simplify();
    }
}
