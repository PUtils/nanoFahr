// Opcode 65, the byte host call: one pass of vm_step against one machine step, with the host the FFI oracle gives. This is
// hol/vm/vmOpT65Script.sml, written in the surface language; vmOpT65FpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, hostFuns, vmStepFp, vmOpsFp, vmHostFp, vmHostIoFp, vmHostOpsFp,
       finite_map, mlstring, ffi, alignment, misc, words, combin, list, alist;

theorem vm_step_op65(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires p.code_byte(8 * s.pc) == 65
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
    // The call's other fields: three zero bytes, as the VM tests them; the immediate is the capability. Registers 1 and 2 are the
    // input's address and length, 3 and 4 the output's, and 5 a word for the host.
    let ok = b1 == 0 and b2 == 0 and b3 == 0;
    let iw = bit_or(to_word64(to_num(p.code_byte(8 * s.pc + 4))), bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 5))), 8),
                   bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 6))), 16),
                          shift_left(to_word(to_num(p.code_byte(8 * s.pc + 7))), 24))));
    let inside = to_num(s.regs(1)) + to_num(s.regs(2)) <= p.mem_size and to_num(s.regs(3)) + to_num(s.regs(4)) <= p.mem_size;
    let small = to_num(s.regs(2)) <= p.io_cap and to_num(s.regs(4)) <= p.io_cap;
    imm_num(p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5), p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    granted_imm(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, p.code_byte(8 * s.pc + 4), p.code_byte(8 * s.pc + 5),
                p.code_byte(8 * s.pc + 6), p.code_byte(8 * s.pc + 7));
    // What the VM reads: the control and host blocks' words, the instruction's bytes, where the registers are, the table, and
    // registers 1 to 5.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    host_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    have p.mem_size < power(2, 64)    by arith(layout);
    have p.io_cap < power(2, 64)    by arith();
    over_cap(s.regs(2), p.io_cap);
    over_cap(s.regs(4), p.io_cap);
    have t.memory(r + 8) == Word(s.regs(1)) and r + 8 in t.memaddrs and r + 8 != k + 8    by at(1), simplify();
    have t.memory(r + 16) == Word(s.regs(2)) and r + 16 in t.memaddrs and r + 16 != k + 8    by at(2), simplify();
    have t.memory(r + 24) == Word(s.regs(3)) and r + 24 in t.memaddrs and r + 24 != k + 8    by at(3), simplify();
    have t.memory(r + 32) == Word(s.regs(4)) and r + 32 in t.memaddrs and r + 32 != k + 8    by at(4), simplify();
    have t.memory(r + 40) == Word(s.regs(5)) and r + 40 in t.memaddrs and r + 40 != k + 8    by at(5), simplify();
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    if (ok and iw in h.caps and inside and small) {
        // Nothing is refused, so the run reaches the call itself, in a state where the VM's variables hold what the machine's
        // registers and the blocks do. What the call's code returns with no variables left, the step returns.
        have exists state<64, 'a> u where
                 (first(evaluate((hostio_seg, u))) == Some(panSem.Return(Val(Word(0)))) and second(evaluate((hostio_seg, u))).locals == empty_map
                      implies evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), second(evaluate((hostio_seg, u)))))
                 and u == t with { locals = u.locals, memory = M1, clock = t.clock - (10 + length(h.caps)) }
                 and map_lookup(u.locals, "k") == Some(Val(Word(k))) and map_lookup(u.locals, "pc") == Some(Val(Word(to_word(s.pc))))
                 and map_lookup(u.locals, "imm") == Some(Val(Word(iw))) and map_lookup(u.locals, "xa") == Some(Val(Word(s.regs(1))))
                 and map_lookup(u.locals, "xl") == Some(Val(Word(s.regs(2)))) and map_lookup(u.locals, "ya") == Some(Val(Word(s.regs(3))))
                 and map_lookup(u.locals, "yl") == Some(Val(Word(s.regs(4)))) and map_lookup(u.locals, "x5") == Some(Val(Word(s.regs(5))))
                 and map_lookup(u.locals, "sb") == Some(Val(Word(h.sb))) and map_lookup(u.locals, "ob") == Some(Val(Word(h.ob)))
                 and map_lookup(u.locals, "m") == Some(Val(Word(m)))
                 and map_lookup(u.locals, "z1") == None and map_lookup(u.locals, "z2") == None and map_lookup(u.locals, "z3") == None
                 and map_lookup(u.locals, "z4") == None and map_lookup(u.locals, "z5") == None and map_lookup(u.locals, "z6") == None
                 and map_lookup(u.locals, "ret") == None and map_lookup(u.locals, "len") == None and map_lookup(u.locals, "r") == None
                 and map_lookup(u.locals, "z") == None
            by run_host(vm_step_body_seg), simplify(state_component_equality);
        hostio_pre(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, to_word(s.fuel - 1));
        have u.memory == M1 and u.memaddrs == t.memaddrs and u.be == t.be and u.ffi == t.ffi and u.code == t.code
                 and u.clock == t.clock - (10 + length(h.caps))
            by simplify(state_component_equality);
        hostio_seg_correct(u, k, to_word(s.pc), iw, s.regs(1), s.regs(2), s.regs(3), s.regs(4), s.regs(5), h.sb, h.ob, m, p.mem_size,
                           p.io_cap, s.mem, r, to_word(p.code_len))
            by simplify();
        have evaluate((vm_step_body, t)) == evaluate((hostio_seg, u))    by simplify();
        let len = load_le(fn (num i) => element(i, bs'), 8, 8);
        let out = genlist(fn (num i) => element(16 + i, bs'), to_num(len));
        let v = load_le(fn (num i) => element(i, bs'), 0, 8);
        // The machine's host gives the same answer, since the oracle was given what the machine says.
        have step(fo, ffi_hosts, p, s, t.ffi) ==
                 (if (to_num(s.regs(4)) < to_num(len)) (s with { fuel = s.fuel - 1, stat = Trapped(HostFault) }, st')
                  else (goto(p, set_reg(set_reg(s.regs, 0, v), 1, len), write_bytes(s.mem, to_num(s.regs(3)), out),
                             s with { fuel = s.fuel - 1 }, s.pc + 1), st'))
            by rewrite(step, step_cost_1, fetch, module_on, decode, exec, in_bounds), arith(ffi_hosts, read_bytes_genlist);
        frame_host(k, r, m, h, p, M1, M5)    by simplify();
        frame_trans(k, r, m, h, p, M5, M1, t.memory);
        if (to_num(s.regs(4)) < to_num(len)) {
            // The host answered with more than the limit: the trap, and the instance's memory as it was.
            rep_host(k, r, m, c, h, M1, M5, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, s.mem)    by simplify();
            let M6 = update(k + 16, Word(stat_code(Trapped(HostFault))), M5);
            rep_set_status(k, r, m, c, h, M5, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1, mem = s.mem }, Trapped(HostFault));
            frame_update(k, r, m, h, p, M5, k + 16, Word(stat_code(Trapped(HostFault))))    by simplify(wr, ctrl);
            frame_trans(k, r, m, h, p, M6, M5, t.memory);
            have rep(k, r, m, c, h, M6, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1, stat = Trapped(HostFault) })    by simplify(rep);
            by with ck, with M6, simplify(stat_code, state_component_equality);
        } else {
            // Otherwise the answer is in the instance's memory, its word in register 0 and its length in register 1, and the pc
            // moves on.
            let s2 = s with { fuel = s.fuel - 1, mem = write_bytes(s.mem, to_num(s.regs(3)), out) };
            rep_host(k, r, m, c, h, M1, M5, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, write_bytes(s.mem, to_num(s.regs(3)), out))
                by simplify();
            let M7 = update(r, Word(v), M5);
            let M6 = goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), update(r + 8, Word(len), M7));
            rep_set_reg(k, r, m, c, h, M5, t.memaddrs, t.be, p, s2, 0, v);
            frame_reg(k, r, m, h, p, M5, 0, v);
            rep_next(k, r, m, c, h, M7, t.memaddrs, t.be, p, s2 with { regs = update(0, v, s.regs) }, 1, len)    by simplify();
            frame_next(k, r, m, h, p, M7, 1, len, to_word(s.pc) + 1, to_word(p.code_len));
            frame_trans(k, r, m, h, p, M7, M5, t.memory)    by simplify();
            frame_trans(k, r, m, h, p, M6, M7, t.memory)    by simplify();
            have goto(p, set_reg(set_reg(s.regs, 0, v), 1, len), write_bytes(s.mem, to_num(s.regs(3)), out), s with { fuel = s.fuel - 1 },
                      s.pc + 1) == goto(p, set_reg(update(0, v, s.regs), 1, len), write_bytes(s.mem, to_num(s.regs(3)), out),
                                        s2 with { regs = update(0, v, s.regs) }, s.pc + 1)
                by simplify(goto, set_reg);
            by with ck, with M6, simplify(state_component_equality);
        }
    } else {
        // The call is refused before the host runs, for the machine's reason: only the fuel and status words change.
        let why = if (not ok) Illegal else if (not (iw in h.caps)) BadCap else if (not inside) MemFault else IoTooLarge;
        have step(fo, ffi_hosts, p, s, t.ffi) == (s with { fuel = s.fuel - 1, stat = Trapped(why) }, t.ffi)
            by rewrite(step, step_cost_1, fetch, module_on, decode, exec, in_bounds), simplify();
        let M2 = update(k + 16, Word(stat_code(Trapped(why))), M1);
        have evaluate((vm_step_body, t)) ==
                 (Some(panSem.Return(Val(Word(0)))),
                  t with { locals = empty_map,
                           clock = t.clock - (if (not ok) 2 else if (not (iw in h.caps)) 3 + length(h.caps) else 9 + length(h.caps)),
                           memory = M2 })
            by run_host(vm_step_body_seg, or01b), simplify();
        rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(why))    by simplify();
        frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(why))))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, M2, M1, t.memory);
        by with t.clock - (if (not ok) 2 else if (not (iw in h.caps)) 3 + length(h.caps) else 9 + length(h.caps)), with M2,
           simplify(state_component_equality), split_ifs, simplify();
    }
}
