// Opcode 64, the word host call: one pass of vm_step against one machine step, with the host the FFI oracle gives. This is
// hol/vm/vmOpT64Script.sml, written in the surface language; vmOpT64FpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, hostFuns, vmStepFp, vmOpsFp, vmHostFp, vmHostIoFp, vmHostOpsFp,
       finite_map, mlstring, ffi, alignment, misc, words, combin, list, alist;

theorem vm_step_op64(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires p.code_byte(8 * s.pc) == 64
    requires t.locals == map_update(empty_map, ("k", Val(Word(k))))
    requires core_in(t.code)
    requires 300 + length(h.caps) + 3 * p.io_cap <= t.clock
    requires host_ok(t.ffi.oracle)
    ensures  exists num ck, fn(word64) -> word_lab<64> M' where
                 evaluate((vm_step_body, t)) ==
                     (Some(panSem.Return(Val(Word(0)))),
                      t with { locals = empty_map, clock = ck, memory = M', ffi = second(step(fo, ffi_hosts, p, s, t.ffi)) })
             and frame(k, r, m, h, p, M', t.memory) and t.clock <= ck + (300 + length(h.caps) + 3 * p.io_cap) and ck <= t.clock
             and rep(k, r, m, c, h, M', t.memaddrs, t.be, p, first(step(fo, ffi_hosts, p, s, t.ffi)))
{
    let b1 = p.code_byte(8 * s.pc + 1);
    let b2 = p.code_byte(8 * s.pc + 2);
    let b3 = p.code_byte(8 * s.pc + 3);
    // The call's other fields: three zero bytes, as the VM tests them; the immediate is the capability.
    let ok = b1 == 0 and b2 == 0 and b3 == 0;
    let iw = bit_or(to_word64(to_num(p.code_byte(8 * s.pc + 4))), bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 5))), 8),
                   bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 6))), 16),
                          shift_left(to_word(to_num(p.code_byte(8 * s.pc + 7))), 24))));
    imm_num(p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5), p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    granted_imm(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5),
                p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    // The fuel word is written first. What the VM reads from then on: the control and host blocks' words, the instruction's bytes,
    // where the registers are, the table, and registers 1 and 2.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    host_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    have t.memory(r) == Word(s.regs(0)) and r in t.memaddrs and r != k and r != k + 8 and r != k + 64    by at(0), simplify();
    have t.memory(r + 8) == Word(s.regs(1)) and r + 8 in t.memaddrs and r + 8 != k + 8    by at(1), simplify();
    have t.memory(r + 16) == Word(s.regs(2)) and r + 16 in t.memaddrs and r + 16 != k + 8    by at(2), simplify();
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    scratch_bytes(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 });
    // The VM's four stores and the host's answer, which the answer buffer then holds. Only scratch words changed since the fuel store,
    // so the memory still holds the machine, and next reads what it would have before the call.
    word_call(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, t.ffi, iw, s.regs(1), s.regs(2));
    let S4 = stores(stores(stores(stores(M1, t.memaddrs, t.be, h.sb, iw, 0, 8), t.memaddrs, t.be, h.sb + 8, s.regs(1), 0, 8),
                           t.memaddrs, t.be, h.sb + 16, s.regs(2), 0, 8), t.memaddrs, t.be, h.ob, 0, 0, 8);
    let M4 = write_bytearray(h.ob, bs', S4, t.memaddrs, t.be);
    let v = load_le(fn (num i) => element(i, bs'), 0, 8);
    rep_words(k, r, m, c, h, M4, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 });
    have M4(k) == Word(to_word(s.pc)) and M4(k + 32) == Word(r) and M4(k + 64) == Word(to_word(p.code_len))    by simplify();
    // The machine pays one unit of fuel; if the capability is in the table, register 0 gets the host's answer and the pc moves on.
    // It traps BadCap if it is not, and Illegal if the fields are wrong.
    have step(fo, ffi_hosts, p, s, t.ffi) ==
             (if (ok) (if (iw in h.caps) (goto(p, set_reg(s.regs, 0, v), s.mem, s with { fuel = s.fuel - 1 }, s.pc + 1), st')
                       else (s with { fuel = s.fuel - 1, stat = Trapped(BadCap) }, t.ffi))
              else (s with { fuel = s.fuel - 1, stat = Trapped(Illegal) }, t.ffi))
        by rewrite(step, step_cost_1, fetch, module_on, decode, exec), simplify(ffi_hosts, le8_0);
    let M3 = goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), update(r, Word(v), M4));
    let M5 = update(k + 16, Word(stat_code(Trapped(BadCap))), M1);
    let M2 = update(k + 16, Word(stat_code(Trapped(Illegal))), M1);
    have evaluate((vm_step_body, t)) ==
             (Some(panSem.Return(Val(Word(0)))),
              t with { locals = empty_map,
                       clock = if (ok) (if (iw in h.caps) t.clock - (12 + length(h.caps)) else t.clock - (3 + length(h.caps)))
                               else t.clock - 2,
                       memory = if (ok) (if (iw in h.caps) M3 else M5) else M2,
                       ffi = if (ok and iw in h.caps) st' else t.ffi })
        by run_host(vm_step_body, readable_stores), simplify(state_component_equality);
    if (ok) {
        if (iw in h.caps) {
            // So the block holds the machine after the answer and the jump, and only the fuel, scratch, register 0, pc or status
            // words changed.
            rep_next(k, r, m, c, h, M4, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, 0, v);
            frame_next(k, r, m, h, p, M4, 0, v, to_word(s.pc) + 1, to_word(p.code_len));
            frame_trans(k, r, m, h, p, M4, M1, t.memory);
            frame_trans(k, r, m, h, p, M3, M4, t.memory);
            by with t.clock - (12 + length(h.caps)), with M3, simplify();
        } else {
            // The trap: only the fuel and status words changed.
            rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(BadCap));
            frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(BadCap))))    by simplify(wr, ctrl);
            frame_trans(k, r, m, h, p, M5, M1, t.memory);
            by with t.clock - (3 + length(h.caps)), with M5, simplify();
        }
    } else {
        // And otherwise the trapped machine, with only the fuel and status words changed.
        rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(Illegal));
        frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(Illegal))))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, M2, M1, t.memory);
        by with t.clock - 2, with M2, simplify();
    }
}
