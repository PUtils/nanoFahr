// Opcode 39, Store W32: one pass of vm_step against one machine step. This is hol/vm/vmOpT39Script.sml, written in the surface
// language; vmOpT39FpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, vmStepFp, vmOpsFp, finite_map, mlstring, ffi, alignment,
       words, combin;

theorem vm_step_op39(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                     hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires p.code_byte(8 * s.pc) == 39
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
    // Store W32's other fields: two registers and a zero byte, as the VM tests them; the immediate is the offset.
    let ok = to_num(b1) < 16 and to_num(b2) < 16 and b3 == 0;
    // The address, as the VM computes it: register b plus sext32 of the word it assembles from bytes 4 to 7.
    let ea = s.regs(to_num(b2))
             + ext_eval(Sext32, bit_or(to_word64(to_num(p.code_byte(8 * s.pc + 4))),
                                       bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 5))), 8),
                                              bit_or(shift_left(to_word(to_num(p.code_byte(8 * s.pc + 6))), 16),
                                                     shift_left(to_word(to_num(p.code_byte(8 * s.pc + 7))), 24)))));
    let v = s.regs(to_num(b1));
    // The machine pays one unit of fuel; the four bytes at the address get register a's low four, and the pc moves on, if the
    // fields are right and the bytes are in memory; it traps MemFault if they are not, and Illegal if the fields are wrong.
    have step(fo, host, p, s, w) ==
             (if (ok) (if (to_num(ea) + 4 <= p.mem_size)
                           goto(p, s.regs, mem_write(s.mem, to_num(ea), 4, v), s with { fuel = s.fuel - 1 }, s.pc + 1)
                       else s with { fuel = s.fuel - 1, stat = Trapped(MemFault) })
              else s with { fuel = s.fuel - 1, stat = Trapped(Illegal) }, w)
        by rewrite(step, step_cost_1, fetch, module_on, decode, exec, is_reg, in_bounds, width_bytes, imm_sext);
    // What the VM reads: the control block's words, the instruction's bytes, where the registers are, and the memory's bytes,
    // which share no word with the fuel word.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    have t.memory(r) == Word(s.regs(0)) and r in t.memaddrs and r != k + 8    by at(0), simplify();
    have forall num j where j < p.mem_size implies mem_load_byte(t.memory, t.memaddrs, t.be, m + to_word(j)) == Some(s.mem(j))
        by simplify(rep);
    have forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != k + 8    by arith(layout, ctrl);
    have p.mem_size < power(2, 64)    by arith(layout);
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    // The fuel word first; then Store W32 writes the bytes and moves the pc on, or writes MemFault's code if its bytes are not
    // in memory, and anything else writes Illegal's code.
    let M5 = stores(M1, t.memaddrs, t.be, m + ea, v, 0, 4);
    // No data byte shares the code length's word, which the jump reads after the store.
    have forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != k + 64    by arith(layout, ctrl);
    let M3 = goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), M5);
    let M4 = update(k + 16, Word(stat_code(Trapped(MemFault))), M1);
    let M2 = update(k + 16, Word(stat_code(Trapped(Illegal))), M1);
    have evaluate((vm_step_body, t)) ==
             (Some(panSem.Return(Val(Word(0)))),
              t with { locals = empty_map,
                       clock = if (ok) (if (to_num(ea) + 4 <= p.mem_size) t.clock - 8 else t.clock - 5) else t.clock - 2,
                       memory = if (ok) (if (to_num(ea) + 4 <= p.mem_size) M3 else M4) else M2 })
        by run_op(vm_step_body), simplify();
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    if (ok) {
        if (to_num(ea) + 4 <= p.mem_size) {
            // So the block holds the machine after the store and the jump, and only the fuel word, the byte's word and the
            // pc or status word changed.
            rep_store(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, ea, 4, v)    by arith();
            rep_goto(k, r, m, c, h, M5, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1, mem = mem_write(s.mem, to_num(ea), 4, v) });
            frame_store(k, r, m, h, p, M1, t.memaddrs, t.be, ea, 4, v)    by arith();
            frame_goto(k, r, m, h, p, M5, to_word(s.pc) + 1, to_word(p.code_len));
            frame_trans(k, r, m, h, p, M3, M5, M1);
            frame_trans(k, r, m, h, p, M3, M1, t.memory);
            by with t.clock - 8, with M3, simplify(goto);
        } else {
            // The trap: only the fuel and status words changed.
            rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(MemFault));
            frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(MemFault))))    by simplify(wr, ctrl);
            frame_trans(k, r, m, h, p, M4, M1, t.memory);
            by with t.clock - 5, with M4, simplify();
        }
    } else {
        // And otherwise the trapped machine, with only the fuel and status words changed.
        rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(Illegal));
        frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(Illegal))))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, M2, M1, t.memory);
        by with t.clock - 2, with M2, simplify();
    }
}
