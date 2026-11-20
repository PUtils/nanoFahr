// What a program can learn: the host, and memory. hol/theoremsScript.sml bounds what a program can change; these bound what it
// can read, which is a separate claim. This is hol/isolationScript.sml, written in the surface language. Every statement
// here elaborates to the same HOL term as the original's: isolationFpCheckScript.sml compares them.
import machine, theorems, encoding;

// The state an instruction runs in: its fuel paid.
spec state charged(prog p, state s) {
    return s with { fuel = s.fuel - step_cost(p, s.pc), stat = Running };
}

theorem step_running(floatops fo, hosts<'a> host, prog p, state s, 'a w)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    ensures  step(fo, host, p, s, w) == match (fetch(p, s.pc)) {
                 None => (charged(p, s) with { stat = Trapped(Illegal) }, w),
                 Some(i) => exec(fo, host, p, charged(p, s), w, i) }
{
    have s with { stat = Running } == s    by simplify(state_component_equality);
    match (fetch(p, s.pc)) {
        None => { by simplify(step, charged); }
        Some(i) => { by simplify(step, charged); }
    }
}

// ---- The host ----
//
// A granted host call: the instruction at the pc calls the host, through a capability the program holds.
spec bool granted_host_call(prog p, state s) {
    return exists num cap where (fetch(p, s.pc) == Some(Host(cap)) or fetch(p, s.pc) == Some(HostIo(cap))) and p.granted(cap);
}

theorem exec_host_free(floatops fo, hosts<'a> h1, hosts<'a> h2, prog p, state s, 'a w, instr i)
    requires forall num cap where i == Host(cap) or i == HostIo(cap) implies not p.granted(cap)
    ensures  exec(fo, h1, p, s, w, i) == exec(fo, h2, p, s, w, i)
{
    by cases(i), rewrite(exec);
}

// Unless the current instruction is a granted host call, the result does not depend on the host at all: swap in a different
// host and nothing changes. This is what rules out a program reading the host without a capability.
theorem host_unreachable_without_capability(floatops fo, hosts<'a> h1, hosts<'a> h2, prog p, state s, 'a w)
    requires not granted_host_call(p, s)
    ensures  step(fo, h1, p, s, w) == step(fo, h2, p, s, w)
{
    match (fetch(p, s.pc)) {
        None => { by rewrite(step); }
        Some(i) => {
            // Whatever i is, it is not a call through a granted capability.
            exec_host_free(fo, h1, h2, p, s with { fuel = s.fuel - step_cost(p, s.pc) }, w, i)    by use(granted_host_call);
            by rewrite(step);
        }
    }
}

theorem run_host_independent(floatops fo, hosts<'a> h1, hosts<'a> h2, num n, prog p, state s, 'a w)
    requires forall num c where not p.granted(c)
    decreases n
    ensures  run(fo, h1, n, p, s, w) == run(fo, h2, n, p, s, w)
{
    match (n) {
        0 => { by simplify(run); }
        k + 1 => {
            // One step is the same under either host, and the rest is the same by the hypothesis for k.
            host_unreachable_without_capability(fo, h1, h2, p, s, w)    by simplify(granted_host_call);
            let next = step(fo, h2, p, s, w);
            run_host_independent(fo, h1, h2, k, p, first(next), second(next));
            by simplify(run), split_pairs;
        }
    }
}

// A granted word call gives the host exactly r1 and r2, and its only effects are r0, the pc and the world.
theorem granted_call_is_exact(floatops fo, hosts<'a> host, prog p, state s, 'a w, num cap)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(Host(cap))
    requires p.granted(cap)
    ensures  step(fo, host, p, s, w) ==
                 let (ret, w') = host.h_word(cap, s.regs(1), s.regs(2), w) in
                 (goto(p, set_reg(s.regs, 0, ret), s.mem, charged(p, s), s.pc + 1), w')
{
    by rewrite(step_running), simplify(exec, charged), split_pairs;
}

theorem ungranted_call_traps(floatops fo, hosts<'a> host, prog p, state s, 'a w, num cap)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(Host(cap))
    requires not p.granted(cap)
    ensures  step(fo, host, p, s, w) == (charged(p, s) with { stat = Trapped(BadCap) }, w)
{
    by rewrite(step_running), simplify(exec);
}

// The conditions under which hostio reaches the host.
spec bool hostio_ok(prog p, state s) {
    return in_bounds(p, to_num(s.regs(1)), to_num(s.regs(2))) and in_bounds(p, to_num(s.regs(3)), to_num(s.regs(4)))
        and to_num(s.regs(2)) <= p.io_cap and to_num(s.regs(4)) <= p.io_cap;
}

// A granted byte call that passes every check gives the host exactly the input range, and if the answer fits, its only
// effects are r0, r1, the output range and the world.
theorem hostio_exact(floatops fo, hosts<'a> host, prog p, state s, 'a w, num cap)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(HostIo(cap))
    requires p.granted(cap)
    requires hostio_ok(p, s)
    ensures  step(fo, host, p, s, w) ==
                 let ((ret, out), w') = host.h_bytes(cap, s.regs(5), read_bytes(s.mem, to_num(s.regs(1)), to_num(s.regs(2))),
                                                     to_num(s.regs(4)), w) in
                 if (to_num(s.regs(4)) < length(out)) (charged(p, s) with { stat = Trapped(HostFault) }, w')
                 else (goto(p, set_reg(set_reg(s.regs, 0, ret), 1, to_word(length(out))),
                            write_bytes(s.mem, to_num(s.regs(3)), out), charged(p, s), s.pc + 1), w')
{
    by simplify(hostio_ok), rewrite(step_running), simplify(exec, charged), split_pairs;
}

theorem hostio_denied(floatops fo, hosts<'a> host, prog p, state s, 'a w, num cap)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(HostIo(cap))
    requires not p.granted(cap)
    ensures  step(fo, host, p, s, w) == (charged(p, s) with { stat = Trapped(BadCap) }, w)
{
    by rewrite(step_running), simplify(exec);
}

theorem hostio_out_of_bounds(floatops fo, hosts<'a> host, prog p, state s, 'a w, num cap)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(HostIo(cap))
    requires p.granted(cap)
    requires not (in_bounds(p, to_num(s.regs(1)), to_num(s.regs(2))) and in_bounds(p, to_num(s.regs(3)), to_num(s.regs(4))))
    ensures  step(fo, host, p, s, w) == (charged(p, s) with { stat = Trapped(MemFault) }, w)
{
    by rewrite(step_running), simplify(exec, charged);
}

theorem hostio_too_large(floatops fo, hosts<'a> host, prog p, state s, 'a w, num cap)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(HostIo(cap))
    requires p.granted(cap)
    requires in_bounds(p, to_num(s.regs(1)), to_num(s.regs(2)))
    requires in_bounds(p, to_num(s.regs(3)), to_num(s.regs(4)))
    requires p.io_cap < to_num(s.regs(2)) or p.io_cap < to_num(s.regs(4))
    ensures  step(fo, host, p, s, w) == (charged(p, s) with { stat = Trapped(IoTooLarge) }, w)
{
    by rewrite(step_running), simplify(exec, charged);
}

// A host that answers more than it was allowed writes nothing at all.
theorem hostio_bad_host_writes_nothing(floatops fo, hosts<'a> host, prog p, state s, 'a w, num cap, word64 ret,
                                       list<word8> out, 'a w')
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(HostIo(cap))
    requires p.granted(cap)
    requires hostio_ok(p, s)
    requires host.h_bytes(cap, s.regs(5), read_bytes(s.mem, to_num(s.regs(1)), to_num(s.regs(2))), to_num(s.regs(4)), w)
             == ((ret, out), w')
    requires to_num(s.regs(4)) < length(out)
    ensures  step(fo, host, p, s, w) == (charged(p, s) with { stat = Trapped(HostFault) }, w')
{
    hostio_exact(fo, host, p, s, w, cap);
}

theorem hostio_write_confined(fn(num) -> word8 m, num a, list<word8> bs, num x)
    requires not (a <= x and x < a + length(bs))
    ensures  write_bytes(m, a, bs, x) == m(x)
{
    by rewrite(write_bytes);
}

theorem read_bytes_exact(num n, fn(num) -> word8 m, num a, num i)
    requires i < n
    decreases n
    ensures  element(i, read_bytes(m, a, n)) == m(a + i)
{
    match (n) {
        0 => { contradiction; }    // nothing is below 0
        k + 1 => {
            match (i) {
                0 => { by simplify(read_bytes, element); }
                j + 1 => {
                    read_bytes_exact(k, m, a + 1, j);
                    by simplify(read_bytes, element);
                }
            }
        }
    }
}

theorem read_bytes_length(num n, fn(num) -> word8 m, num a)
    decreases n
    ensures  length(read_bytes(m, a, n)) == n
{
    match (n) {
        0 => { by simplify(read_bytes); }
        k + 1 => {
            read_bytes_length(k, m, a + 1);
            by simplify(read_bytes);
        }
    }
}

example {
    assert read_bytes(fn (num a) => to_word(a), 5, 3) == [5, 6, 7];
}

// ---- Memory outside the block ----
//
// Two states the program cannot tell apart: they can differ only outside the memory block.
spec bool agree(prog p, state s1, state s2) {
    return s1.regs == s2.regs and (forall num x where x < p.mem_size implies s1.mem(x) == s2.mem(x)) and s1.pc == s2.pc
        and s1.fuel == s2.fuel and s1.stat == s2.stat;
}

theorem load_le_agree(num n, fn(num) -> word8 m1, fn(num) -> word8 m2, num a)
    requires forall num k where a <= k and k < a + n implies m1(k) == m2(k)
    decreases n
    ensures  load_le(m1, a, n) == load_le(m2, a, n)
{
    match (n) {
        0 => { by simplify(load_le); }
        j + 1 => {
            load_le_agree(j, m1, m2, a + 1);
            have m1(a) == m2(a);
            by simplify(load_le);
        }
    }
}

theorem read_bytes_agree(num n, fn(num) -> word8 m1, fn(num) -> word8 m2, num a)
    requires forall num k where a <= k and k < a + n implies m1(k) == m2(k)
    decreases n
    ensures  read_bytes(m1, a, n) == read_bytes(m2, a, n)
{
    match (n) {
        0 => { by simplify(read_bytes); }
        j + 1 => {
            read_bytes_agree(j, m1, m2, a + 1);
            have m1(a) == m2(a);
            by simplify(read_bytes);
        }
    }
}

theorem goto_agree(prog p, fn(num) -> word8 m1, fn(num) -> word8 m2, state s1, state s2, fn(num) -> word64 r, num t)
    requires forall num x where x < p.mem_size implies m1(x) == m2(x)
    requires s1.pc == s2.pc
    requires s1.fuel == s2.fuel
    ensures  agree(p, goto(p, r, m1, s1, t), goto(p, r, m2, s2, t))
{
    by rewrite(goto, agree);
}

theorem exec_agree(floatops fo, hosts<'a> host, prog p, state s1, state s2, 'a w, instr i)
    requires agree(p, s1, s2)
    ensures  agree(p, first(exec(fo, host, p, s1, w, i)), first(exec(fo, host, p, s2, w, i)))
         and second(exec(fo, host, p, s1, w, i)) == second(exec(fo, host, p, s2, w, i))
{
    have s1.regs == s2.regs and s1.pc == s2.pc and s1.fuel == s2.fuel and s1.stat == s2.stat
         and forall num x where x < p.mem_size implies s1.mem(x) == s2.mem(x)    by simplify(agree);
    // One case per instruction. An instruction sees the registers, which agree, and memory only inside the block.
    match (i) {
        // Halting changes the status only.
        Halt => { by simplify(exec, agree); }
        // These change registers and the pc, and keep memory as it is, so the two still agree.
        Li | Mov | Ext | Alu | FBin | FCmp | FUn | Jmp | Bnz | Jal | Jr => { by simplify(exec, goto_agree); }
        // Division traps on the same zero divisor in both, and otherwise is one of the above.
        Divu | Remu | Divs | Rems => { by simplify(exec), split_ifs, simplify(agree, goto_agree); }
        // A load inside the block reads bytes on which the two memories agree.
        Load(wd, a, b, imm) => {
            let ea = to_num(s1.regs(b) + sign_extend(imm));
            if (in_bounds(p, ea, width_bytes(wd))) {
                load_le_agree(width_bytes(wd), s1.mem, s2.mem, ea)    by arith(in_bounds);
                by simplify(exec, goto_agree);
            } else {
                by simplify(exec, agree);
            }
        }
        // A store writes the same bytes at the same place in both.
        Store => { by simplify(exec), split_ifs, simplify(agree, goto_agree, mem_write); }
        // The host is given r1 and r2, which agree, so it answers the same.
        Host => { by simplify(exec), split_ifs, split_pairs, simplify(agree, goto_agree); }
        // The host is shown bytes inside the block, the same in both, so it answers the same, and both write its answer
        // the same way.
        HostIo => {
            let a = to_num(s1.regs(1));
            let n = to_num(s1.regs(2));
            if (in_bounds(p, a, n)) {
                read_bytes_agree(n, s1.mem, s2.mem, a)    by arith(in_bounds);
                by simplify(exec), split_ifs, split_pairs, split_ifs, simplify(agree, goto_agree, write_bytes);
            } else {
                by simplify(exec), split_ifs, simplify(agree);
            }
        }
    }
}

// Memory outside the block cannot influence the program at all, not even through what it reads: start two states that
// differ only out there, and each step leaves them indistinguishable, with the same world.
theorem read_confinement(floatops fo, hosts<'a> host, prog p, state s1, state s2, 'a w)
    requires agree(p, s1, s2)
    ensures  agree(p, first(step(fo, host, p, s1, w)), first(step(fo, host, p, s2, w)))
         and second(step(fo, host, p, s1, w)) == second(step(fo, host, p, s2, w))
{
    have s1.stat == s2.stat and s1.pc == s2.pc and s1.fuel == s2.fuel    by simplify(agree);
    if (s1.stat != Running) { by simplify(step); }
    if (s1.fuel < step_cost(p, s1.pc)) { by simplify(step, agree); }
    if (not (s1.pc < p.code_len)) { by simplify(step, agree); }
    match (fetch(p, s1.pc)) {
        None => { by simplify(step, agree); }
        Some(i) => {
            // The step is the instruction, run on the two states with their fuel paid, which still agree.
            exec_agree(fo, host, p, s1 with { fuel = s1.fuel - step_cost(p, s1.pc) },
                       s2 with { fuel = s2.fuel - step_cost(p, s2.pc) }, w, i)    by simplify(agree);
            by simplify(step);
        }
    }
}

theorem run_read_confinement(floatops fo, hosts<'a> host, num n, prog p, state s1, state s2, 'a w)
    requires agree(p, s1, s2)
    decreases n
    ensures  agree(p, first(run(fo, host, n, p, s1, w)), first(run(fo, host, n, p, s2, w)))
         and second(run(fo, host, n, p, s1, w)) == second(run(fo, host, n, p, s2, w))
{
    match (n) {
        0 => { by simplify(run); }
        k + 1 => {
            read_confinement(fo, host, p, s1, s2, w);
            let w1 = second(step(fo, host, p, s1, w));
            run_read_confinement(fo, host, k, p, first(step(fo, host, p, s1, w)), first(step(fo, host, p, s2, w)), w1);
            by simplify(run), split_pairs;
        }
    }
}

// ---- Floats ----
//
// Without the f64 module, an opcode of 96 or above traps Illegal, whatever its operands.
theorem module_off_traps(floatops fo, hosts<'a> host, prog p, state s, 'a w)
    requires s.stat == Running
    requires step_cost(p, s.pc) <= s.fuel
    requires s.pc < p.code_len
    requires not bit(0, p.modules)
    requires 96 <= to_num(p.code_byte(s.pc * 8 + 0))
    ensures  first(step(fo, host, p, s, w)).stat == Trapped(Illegal)
{
    by rewrite(step_running), simplify(fetch, module_on, charged);
}

spec bool is_float(instr x) {
    return match (x) { FBin(_, _, _, _) => true, FCmp(_, _, _, _) => true, FUn(_, _, _) => true, _ => false };
}

example {
    assert is_float(FBin(FAdd, 0, 1, 2));
    assert not is_float(Halt(0));
}

// Every float instruction is decoded from an opcode of 96 or above.
theorem decode_float_op(num op, num a, num b, num c, word32 imm, instr x)
    requires decode(op, a, b, c, imm) == Some(x)
    requires is_float(x)
    ensures  96 <= op
{
    have encode_op(x) == op    by forward(decode_op);
    match (x) {
        FBin(f, _, _, _) => { by cases(f), simplify(encode_op); }
        FCmp(f, _, _, _) => { by cases(f), simplify(encode_op); }
        FUn(f, _, _) => { by cases(f), simplify(encode_op); }
        _ => { by simplify(is_float); }
    }
}

theorem fetch_module_off(prog p, num i, instr x)
    requires not bit(0, p.modules)
    requires fetch(p, i) == Some(x)
    ensures  not is_float(x)
{
    // The module is off, so the opcode is below 96, and a float instruction is decoded from 96 or above.
    by simplify(fetch, module_on), by_contradiction, simplify(), forward(decode_float_op), simplify();
}

// So without the module, no float function can affect anything.
theorem step_floats_unreachable(floatops f1, floatops f2, hosts<'a> host, prog p, state s, 'a w)
    requires not bit(0, p.modules)
    ensures  step(f1, host, p, s, w) == step(f2, host, p, s, w)
{
    match (fetch(p, s.pc)) {
        None => { by rewrite(step); }
        Some(x) => {
            fetch_module_off(p, s.pc, x);
            by rewrite(step), cases(x), rewrite(exec), simplify(is_float);
        }
    }
}
