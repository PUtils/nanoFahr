// Opcode 100, FCmp FLt: one pass of vm_step against one machine step, with IEEE's float functions. This is hol/vm/vmOpT100Script.sml,
// written in the surface language; vmOpT100FpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, vmStepFp, vmOpsFp, vmFloatProg, vmFloatCalls, floatSpec,
       finite_map, mlstring, ffi, alignment, words, combin;

theorem vm_step_op100(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                     hosts<'b> host, 'b w)
    // The conditions every opcode's theorem has, as one, which is how the original groups them, and the two a float opcode adds.
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s) and layout(k, r, m, c, h, t.memaddrs, p) and s.stat == Running
             and s.fuel != 0 and s.pc < p.code_len and p.code_byte(8 * s.pc) == 100
             and t.locals == map_update(empty_map, ("k", Val(Word(k)))) and core_in(t.code) and 200 <= t.clock
    requires float_in(t.code)
    requires fo == ieee_ops
    ensures  exists num ck, fn(word64) -> word_lab<64> M' where
                 evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, clock = ck, memory = M' })
             and frame(k, r, m, h, p, M', t.memory) and t.clock <= ck + 200 and ck <= t.clock
             and rep(k, r, m, c, h, M', t.memaddrs, t.be, p, first(step(fo, host, p, s, w)))
             and second(step(fo, host, p, s, w)) == w
{
    let b1 = p.code_byte(8 * s.pc + 1);
    let b2 = p.code_byte(8 * s.pc + 2);
    let b3 = p.code_byte(8 * s.pc + 3);
    let iw = bit_or(to_word64(to_num(p.code_byte(8 * s.pc + 4))), bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 5))), 8),
                   bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 6))), 16),
                          shift_left(to_word(to_num(p.code_byte(8 * s.pc + 7))), 24))));
    // FCmp FLt's other fields: three registers and a zero immediate, which is what fop accepts.
    let ok = to_num(b1) < 16 and to_num(b2) < 16 and to_num(b3) < 16 and iw == 0;
    let good = fop_ok(100, to_word64(to_num(b1)), to_word64(to_num(b2)), to_word64(to_num(b3)), iw);
    let v = fcmp_eval(FLt, s.regs(to_num(b2)), s.regs(to_num(b3)));
    // The machine pays one unit of fuel; if the program has the f64 module and the fields are right, register a gets 1 if
    // register b is less than register c, and 0 otherwise, and the pc moves on, and it traps Illegal otherwise.
    imm_zero(p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5), p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    have step(fo, host, p, s, w) ==
             (if (bit(0, p.modules) and ok) goto(p, set_reg(s.regs, to_num(b1), v), s.mem, s with { fuel = s.fuel - 1 }, s.pc + 1)
              else s with { fuel = s.fuel - 1, stat = Trapped(Illegal) }, w)
        by rewrite(step, step_cost_1, fetch, module_on, decode, exec, is_reg), simplify();
    // What the VM reads: the control block's words, the instruction's bytes, and where the registers are.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    mods_bit(p.modules);
    // Register 0's word as the VM addresses it, for a third field of 0.
    have t.memory(r) == Word(s.regs(0)) and r in t.memaddrs and r != k + 8    by at(0), simplify();
    // The fuel word first; then FCmp FLt writes register a and moves the pc on, and anything else writes Illegal's code. The float
    // function has no fixed cost, so the run's clock is only bounded.
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    let M3 = goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), update(r + shift_left(to_word(to_num(b1)), 3), Word(v), M1));
    let M2 = update(k + 16, Word(stat_code(Trapped(Illegal))), M1);
    have exists num ck where
             evaluate((vm_step_body, t)) ==
                 (Some(panSem.Return(Val(Word(0)))),
                  t with { locals = empty_map, clock = ck, memory = if (bit(0, p.modules) and good) M3 else M2 })
             and t.clock <= ck + 110 and ck <= t.clock
        by run_float(vm_step_body, fop_val_ieee), simplify(state_component_equality);
    have good == ok    by simplify(fop_ok, small8);
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    if (bit(0, p.modules) and ok) {
        // So the block holds the machine after the write and the jump, and only the fuel, register a, pc or status words
        // changed.
        rep_next(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, to_num(b1), v);
        frame_next(k, r, m, h, p, M1, to_num(b1), v, to_word(s.pc) + 1, to_word(p.code_len));
        frame_trans(k, r, m, h, p, M3, M1, t.memory);
        by with ck, with M3, simplify();
    } else {
        // And otherwise the trapped machine, with only the fuel and status words changed.
        rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(Illegal));
        frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(Illegal))))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, M2, M1, t.memory);
        by with ck, with M2, simplify(), split_ifs, arith();
    }
}
