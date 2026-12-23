// Every byte decode does not know, 0 and 103 among them: one pass of vm_step against one machine step. This is
// hol/vm/vmOpIllScript.sml, written in the surface language; vmOpIllFpCheckScript.sml compares what it states with the original.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, vmStepFp, vmOpsFp, finite_map, mlstring, ffi, alignment,
       words, combin;

theorem vm_step_ill(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                    hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires not (to_num(p.code_byte(8 * s.pc)) in known_ops)
    requires t.locals == map_update(empty_map, ("k", Val(Word(k))))
    requires core_in(t.code)
    requires 200 <= t.clock
    ensures  exists num ck, fn(word64) -> word_lab<64> M' where
                 evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, clock = ck, memory = M' })
             and frame(k, r, m, h, p, M', t.memory) and t.clock <= ck + 200 and ck <= t.clock
             and rep(k, r, m, c, h, M', t.memaddrs, t.be, p, first(step(fo, host, p, s, w)))
             and second(step(fo, host, p, s, w)) == w
{
    // The machine pays one unit of fuel and traps Illegal: the byte decodes to nothing, whatever the other fields.
    have fetch(p, s.pc) == None    by apply(fetch_unknown), simplify();
    have step(fo, host, p, s, w) == (s with { fuel = s.fuel - 1, stat = Trapped(Illegal) }, w)
        by simplify(step, step_cost_1);
    // And is_op does not know it, in the form the VM's byte load leaves it.
    is_known_byte(p.code_byte(8 * s.pc));
    have resize_to_word64(p.code_byte(8 * s.pc)) == to_word(to_num(p.code_byte(8 * s.pc)))    by simplify(w2w8);
    have not is_known(to_word64(to_num(p.code_byte(8 * s.pc))))    by use();
    // What the VM reads: the control block's words, the instruction's bytes, and where the registers are.
    op_setup(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    // The fuel word, then Illegal's code: is_op does not know the byte.
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    let M2 = update(k + 16, Word(stat_code(Trapped(Illegal))), M1);
    have evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, clock = t.clock - 1, memory = M2 })
        by run_op(vm_step_body);
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(Illegal));
    frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(Illegal))))    by simplify(wr, ctrl);
    frame_trans(k, r, m, h, p, M2, M1, t.memory);
    by with t.clock - 1, with M2, simplify();
}
