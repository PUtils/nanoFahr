// What the per-instruction theories share: how each of the VM's ways of ending a step keeps rep, for the machine's state after
// the same step, and writes only words the step may write. The original keeps these inside its tactics; here they are stated
// once, and each opcode's proof names the ones it uses.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, vmStepFp, finite_map, mlstring, ffi, alignment, words,
       combin;

// ---- Stopping ----
//
// Halt: the VM writes the register's value to the halt word, then Halted's code to the status word.
theorem rep_set_halted(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                       prog p, state s, word64 v)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    ensures  rep(k, r, m, c, h, update(k + 16, Word(1), update(k + 24, Word(v), M)), dm, be, p, s with { stat = Halted(v) })
{
    by simplify(rep, layout, ctrl, update, mlb_upd, readable_upd, stat_code);
}

// ---- What every opcode reads ----
//
// The control block's words the VM reads, the instruction's eight bytes in the forms the evaluation addresses them (none of them in
// the fuel word, which the VM writes before it reads them), and where the registers are: none of them is the pc word, the fuel
// word or the code length's, which next reads after writing one.
theorem op_setup(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                 prog p, state s)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires s.pc < p.code_len
    ensures  M(k) == Word(to_word(s.pc)) and M(k + 8) == Word(to_word(s.fuel)) and M(k + 16) == Word(stat_code(s.stat))
         and M(k + 32) == Word(r) and M(k + 40) == Word(m) and M(k + 48) == Word(to_word(p.mem_size)) and M(k + 56) == Word(c)
         and M(k + 64) == Word(to_word(p.code_len)) and M(k + 72) == Word(p.modules)
         and (forall num i where i < 16 implies M(r + shift_left(to_word(i), 3)) == Word(s.regs(i)))
         and s.pc < power(2, 64) and s.fuel < power(2, 64) and p.code_len < power(2, 64)
         and k in dm and k + 8 in dm and k + 16 in dm and k + 24 in dm and k + 32 in dm and k + 40 in dm and k + 48 in dm
         and k + 56 in dm and k + 64 in dm and k + 72 in dm
         and (forall num i where i < 16 implies r + shift_left(to_word(i), 3) in dm and r + shift_left(to_word(i), 3) != k
                  and r + shift_left(to_word(i), 3) != k + 8 and r + shift_left(to_word(i), 3) != k + 64)
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3)) == Some(p.code_byte(8 * s.pc)) and byte_align(c + shift_left(to_word(s.pc), 3)) != k + 8
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + 1) == Some(p.code_byte(8 * s.pc + 1)) and byte_align(c + shift_left(to_word(s.pc), 3) + 1) != k + 8
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + 2) == Some(p.code_byte(8 * s.pc + 2)) and byte_align(c + shift_left(to_word(s.pc), 3) + 2) != k + 8
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + 3) == Some(p.code_byte(8 * s.pc + 3)) and byte_align(c + shift_left(to_word(s.pc), 3) + 3) != k + 8
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + 4) == Some(p.code_byte(8 * s.pc + 4)) and byte_align(c + shift_left(to_word(s.pc), 3) + 4) != k + 8
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + 5) == Some(p.code_byte(8 * s.pc + 5)) and byte_align(c + shift_left(to_word(s.pc), 3) + 5) != k + 8
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + 6) == Some(p.code_byte(8 * s.pc + 6)) and byte_align(c + shift_left(to_word(s.pc), 3) + 6) != k + 8
         and mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + 7) == Some(p.code_byte(8 * s.pc + 7)) and byte_align(c + shift_left(to_word(s.pc), 3) + 7) != k + 8
{
    have M(k) == Word(to_word(s.pc)) and M(k + 8) == Word(to_word(s.fuel)) and M(k + 16) == Word(stat_code(s.stat))
         and M(k + 32) == Word(r) and M(k + 40) == Word(m) and M(k + 48) == Word(to_word(p.mem_size)) and M(k + 56) == Word(c)
         and M(k + 64) == Word(to_word(p.code_len)) and M(k + 72) == Word(p.modules)
         and (forall num i where i < 16 implies M(r + shift_left(to_word(i), 3)) == Word(s.regs(i)))
         and s.pc < power(2, 64) and s.fuel < power(2, 64)    by simplify(rep);
    have k in dm and k + 8 in dm and k + 16 in dm and k + 24 in dm and k + 32 in dm and k + 40 in dm and k + 48 in dm
         and k + 56 in dm and k + 64 in dm and k + 72 in dm
         and (forall num i where i < 16 implies r + shift_left(to_word(i), 3) in dm and not (r + shift_left(to_word(i), 3) in ctrl(k)))
         and p.code_len < power(2, 64)    by arith(layout, ctrl);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 0);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 1);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 2);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 3);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 4);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 5);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 6);
    code_bytes(k, r, m, c, h, M, dm, be, p, s, 7);
    by simplify(ctrl);
}

// ---- The VM's tests, as the evaluation leaves them ----
//
// A test's result is a word, 1 or 0; compared with 0 it is the test again.
theorem flag(bool c)
    ensures  ((if (c) to_word64(1) else to_word64(0)) == 0) == (not c) and ((if (c) to_word64(1) else to_word64(0)) != 0) == c
{
    by cases(c), simplify();
}

// The VM's && and || of two tests, which it computes bit by bit.
theorem and01(bool a, bool b)
    ensures  bit_and(if (a) to_word64(1) else to_word64(0), if (b) to_word64(1) else to_word64(0)) == (if (a and b) 1 else 0)
{
    by cases(a), cases(b), compute;
}

theorem or01b(bool a, bool b)
    ensures  bit_or(if (a) to_word64(1) else to_word64(0), if (b) to_word64(1) else to_word64(0)) == (if (a or b) 1 else 0)
{
    by cases(a), cases(b), compute;
}

// A byte the VM has loaded, as a word, compares as the number it is.
// And with 1 and 0, as the VM's tests leave them.
theorem one01(bool c)
    ensures  bit_and(1, if (c) to_word64(1) else to_word64(0)) == (if (c) 1 else 0)
         and bit_and(if (c) to_word64(1) else to_word64(0), 1) == (if (c) 1 else 0)
         and bit_or(1, if (c) to_word64(1) else to_word64(0)) == 1 and bit_or(if (c) to_word64(1) else to_word64(0), 1) == 1
         and bit_or(0, if (c) to_word64(1) else to_word64(0)) == (if (c) 1 else 0)
         and bit_or(if (c) to_word64(1) else to_word64(0), 0) == (if (c) 1 else 0)
{
    by cases(c), compute;
}

theorem small8(word8 b, num N)
    requires N < power(2, 64)
    ensures  unsigned_less(to_word64(to_num(b)), to_word(N)) == (to_num(b) < N)
         and (to_word64(to_num(b)) == to_word(N)) == (to_num(b) == N)
         and unsigned_greater_eq(to_word64(to_num(b)), to_word(N)) == (N <= to_num(b))
         and unsigned_less_eq(to_word64(to_num(b)), to_word(N)) == (to_num(b) <= N)
         and to_num(to_word64(to_num(b))) == to_num(b)
{
    b8(b);
    have to_num(b) < power(2, 64)    by arith();
    // <= is not >, which is < the other way.
    have unsigned_less_eq(to_word64(to_num(b)), to_word(N)) == (not unsigned_less(to_word(N), to_word64(to_num(b))))    by bits;
    by simplify(to_word_unsigned_less, to_word_unsigned_greater_eq);
}

// The immediate is 0 when the word the VM assembles from its bytes is.
theorem imm_zero(word8 b4, word8 b5, word8 b6, word8 b7)
    ensures  (imm_of_bytes(b4, b5, b6, b7) == 0) ==
             (bit_or(to_word64(to_num(b4)), bit_or(shift_left(to_word(to_num(b5)), 8), bit_or(shift_left(to_word(to_num(b6)), 16),
                     shift_left(to_word(to_num(b7)), 24)))) == 0)
{
    imm_word(b4, b5, b6, b7);
    have forall word32 x where (resize_to_word64(x) == 0) == (x == 0)    by strip, bits;
    by simplify();
}

// The immediate sign extended is what the VM's sext32 gives for the word it assembles from the bytes.
theorem imm_sext(word8 b4, word8 b5, word8 b6, word8 b7)
    ensures  sign_extend(imm_of_bytes(b4, b5, b6, b7)) ==
             ext_eval(Sext32, bit_or(to_word64(to_num(b4)), bit_or(shift_left(to_word(to_num(b5)), 8),
                                     bit_or(shift_left(to_word(to_num(b6)), 16), shift_left(to_word(to_num(b7)), 24)))))
{
    imm_word(b4, b5, b6, b7);
    have forall word32 x where ext_eval(Sext32, resize_to_word64(x)) == sign_extend(x)    by simplify(ext_eval), strip, bits;
    by simplify();
}

// The immediate as a number is the VM's assembled word's number.
theorem imm_num(word8 b4, word8 b5, word8 b6, word8 b7)
    ensures  to_num(imm_of_bytes(b4, b5, b6, b7)) ==
                 to_num(bit_or(to_word64(to_num(b4)), bit_or(shift_left(to_word(to_num(b5)), 8),
                               bit_or(shift_left(to_word(to_num(b6)), 16), shift_left(to_word(to_num(b7)), 24)))))
{
    imm_word(b4, b5, b6, b7);
    have forall word32 x where to_num(resize_to_word64(x)) == to_num(x)    by strip, simplify(w2n_w2w);
    by simplify();
}

// ---- Writing a register and moving on ----
//
// Two registers' words are the same only for the same register.
theorem reg_eq(word64 r, num i, num j)
    requires i < 16
    requires j < 16
    ensures  (r + shift_left(to_word(i), 3) == r + shift_left(to_word(j), 3)) == (i == j)
{
    by simplify(shift_left_is_times, to_word_times);
}

// A word is not itself moved on by a non-zero offset.
theorem addr_ne(word64 a, word64 c)
    ensures  (a == a + c) == (c == 0) and (a + c == a) == (c == 0)
{
    by bits;
}

// Writing a register keeps rep, for the state with that register changed: no other word rep reads is a register's.
theorem rep_set_reg(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                    prog p, state s, num a, word64 v)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires a < 16
    ensures  rep(k, r, m, c, h, update(r + shift_left(to_word(a), 3), Word(v), M), dm, be, p, s with { regs = update(a, v, s.regs) })
{
    by simplify(rep, layout, ctrl, update, mlb_upd, readable_upd, reg_eq), strip, split_ifs, simplify();
}

// And so does writing the pc, for a pc that fits in a word.
theorem rep_set_pc(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                   prog p, state s, num n)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires n < power(2, 64)
    ensures  rep(k, r, m, c, h, update(k, Word(to_word(n)), M), dm, be, p, s with { pc = n })
{
    by simplify(rep, layout, ctrl, update, mlb_upd, readable_upd, addr_ne);
}

// next: register a gets v, then the pc moves on by one, or the machine traps BadPc if that is past the code; goto_mem writes
// the pc word or the status word, as the machine's goto does.
theorem rep_next(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                 prog p, state s, num a, word64 v)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires s.stat == Running
    requires a < 16
    requires s.pc < p.code_len
    ensures  rep(k, r, m, c, h, goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), update(r + shift_left(to_word(a), 3), Word(v), M)),
                 dm, be, p, goto(p, set_reg(s.regs, a, v), s.mem, s, s.pc + 1))
{
    rep_set_reg(k, r, m, c, h, M, dm, be, p, s, a, v);
    let M1 = update(r + shift_left(to_word(a), 3), Word(v), M);
    have s.pc + 1 < power(2, 64) and p.code_len < power(2, 64)    by arith(layout);
    nums(s.pc + 1, p.code_len);
    have to_word64(s.pc) + 1 == to_word(s.pc + 1)    by simplify(to_word_plus);
    // goto's state names the memory and, inside the code, the status again: the same rep holds of it.
    have rep(k, r, m, c, h, M1, dm, be, p, s with { regs = update(a, v, s.regs), mem = s.mem, stat = Running })    by simplify(rep);
    if (s.pc + 1 < p.code_len) {
        // The pc word gets pc + 1.
        rep_set_pc(k, r, m, c, h, M1, dm, be, p, s with { regs = update(a, v, s.regs), mem = s.mem, stat = Running }, s.pc + 1)
            by arith();
        by simplify(goto_mem, goto, set_reg);
    } else {
        // The status word gets BadPc's code.
        rep_set_status(k, r, m, c, h, M1, dm, be, p, s with { regs = update(a, v, s.regs), mem = s.mem, stat = Running }, Trapped(BadPc));
        by simplify(goto_mem, goto, set_reg, stat_code);
    }
}

theorem frame_next(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<64> M, num a, word64 v, word64 pc,
                   word64 clen)
    requires a < 16
    ensures  frame(k, r, m, h, p, goto_mem(k, pc, clen, update(r + shift_left(to_word(a), 3), Word(v), M)), M)
{
    let M1 = update(r + shift_left(to_word(a), 3), Word(v), M);
    // Register a's word is one of the registers', register a's.
    frame_update(k, r, m, h, p, M, r + shift_left(to_word(a), 3), Word(v))    by simplify(wr), use();
    // Then the jump writes the pc word, inside the code, or the status word, outside it.
    if (unsigned_less(pc, clen)) {
        frame_update(k, r, m, h, p, M1, k, Word(pc))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, update(k, Word(pc), M1), M1, M);
        by simplify(goto_mem);
    } else {
        frame_update(k, r, m, h, p, M1, k + 16, Word(to_word64(2)))    by simplify(wr, ctrl);
        frame_trans(k, r, m, h, p, update(k + 16, Word(to_word64(2)), M1), M1, M);
        by simplify(goto_mem);
    }
}

// ---- Loads and stores ----
//
// The VM reads and writes the data block at its base, the local m, plus an offset: these say which bytes an access reaches.
// Byte ea + i of the data block, as the VM addresses it.
theorem add_index(word64 mb, word64 ea, num i)
    ensures  mb + ea + to_word(i) == mb + to_word(to_num(ea) + i)
{
    have to_word64(to_num(ea) + i) == to_word64(to_num(ea)) + to_word64(i)    by rewrite(to_word_plus);
    by substitute(word_plus_assoc, to_word_of_to_num);
}

// A byte of an access inside the data block is a data byte: what holds of every data byte holds of it.
theorem off_byte(word64 mb, word64 ea, num n, num msz, num i, word64 y)
    requires forall num j where j < msz implies byte_align(mb + to_word(j)) != y
    requires to_num(ea) + n <= msz
    requires i < n
    ensures  byte_align(mb + ea + to_word(i)) != y
{
    add_index(mb, ea, i);
    have byte_align(mb + to_word(to_num(ea) + i)) != y    by at(to_num(ea) + i), arith();
    by substitute();
}

theorem in_byte(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 mb, word64 ea, num n, num msz,
                fn(num) -> word8 sm, num i)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ea) + n <= msz
    requires i < n
    ensures  mem_load_byte(M, dm, be, mb + ea + to_word(i)) != None
{
    add_index(mb, ea, i);
    have mem_load_byte(M, dm, be, mb + to_word(to_num(ea) + i)) == Some(sm(to_num(ea) + i))    by at(to_num(ea) + i), arith();
    by substitute(), simplify();
}

// call_load_rep as the load branches meet it: the address is the block's base, which the local m holds, plus an offset, and the
// bytes are those of the memory before the fuel store, which is not a data word. The memory's addresses and byte order are
// named, dm and be, as the evaluation's state is a record update of t whose fields the run works out by simplification.
theorem call_load_upd(state<64, 'a> t, exp<64> e1, exp<64> e2, word64 mb, word64 a, word64 n, num msz, fn(num) -> word8 sm,
                      fn(word64) -> word_lab<64> M0, set<word64> dm, bool be, word64 ka, word_lab<64> wv, mlstring rt,
                      prog<64> p1)
    requires map_lookup(t.locals, "m") == Some(Val(Word(mb)))
    requires t.memaddrs == dm
    requires t.be == be
    requires forall num j where j < msz implies mem_load_byte(M0, dm, be, mb + to_word(j)) == Some(sm(j))
    requires t.memory == update(ka, wv, M0)
    requires forall num j where j < msz implies byte_align(mb + to_word(j)) != ka
    requires core_in(t.code)
    requires t.clock != 0
    requires eval(t, e1) == Some(Val(Word(a)))
    requires eval(t, e2) == Some(Val(Word(n)))
    requires n == 1 or n == 2 or n == 4 or n == 8
    requires to_num(a - mb) + to_num(n) <= msz
    ensures  evaluate((DecCall(rt, One, "load_le", [e1, e2], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(load_le(sm, to_num(a - mb), to_num(n)))),
                                               t with { clock = t.clock - 1 }))))
{
    // The fuel store is not a data word, so the block's bytes read as before it.
    have forall num j where j < msz implies mem_load_byte(t.memory, t.memaddrs, t.be, mb + to_word(j)) == Some(sm(j))
        by strip, at(j), simplify(mlb_upd);
    call_load_rep(t, e1, e2, mb, a - mb, n, msz, sm, rt, p1)    by simplify();
    by simplify();
}

// A store inside the data block leaves every word no data byte shares.
theorem store_frame(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 mb, word64 ea, word64 v, num n, num msz,
                    word64 x)
    requires forall num j where j < msz implies byte_align(mb + to_word(j)) != x
    requires to_num(ea) + n <= msz
    ensures  stores(M, dm, be, mb + ea, v, 0, n, x) == M(x)
{
    have forall num i where i < n implies byte_align(mb + ea + to_word(i)) != x    by strip, forward(off_byte), simplify();
    stores_word(n, M, 0, mb + ea, x, dm, be, v)    by simplify();
    by simplify();
}

// The same, for a store at an address a in the block, as the VM computes it.
theorem store_frame_at(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 mb, word64 a, word64 v, num n, num msz,
                       word64 x)
    requires forall num j where j < msz implies byte_align(mb + to_word(j)) != x
    requires to_num(a - mb) + n <= msz
    ensures  stores(M, dm, be, a, v, 0, n, x) == M(x)
{
    store_frame(M, dm, be, mb, a - mb, v, n, msz, x);
    by simplify();
}

// call_store_le as the store branches meet it, pinned as call_load_upd is: every byte the call writes is a data byte, so it
// can be read, and the bytes are those of the memory before the fuel store. Every word no data byte shares is left as it was,
// which the run is given with the call, for what it reads after it.
theorem call_store_upd(state<64, 'a> t, exp<64> e1, exp<64> e2, exp<64> e3, word64 mb, word64 a, word64 n, word64 v,
                       num msz, fn(num) -> word8 sm, fn(word64) -> word_lab<64> M0, set<word64> dm, bool be, word64 ka,
                       word_lab<64> wv, mlstring rt, prog<64> p1)
    requires map_lookup(t.locals, "m") == Some(Val(Word(mb)))
    requires t.memaddrs == dm
    requires t.be == be
    requires forall num j where j < msz implies mem_load_byte(M0, dm, be, mb + to_word(j)) == Some(sm(j))
    requires t.memory == update(ka, wv, M0)
    requires forall num j where j < msz implies byte_align(mb + to_word(j)) != ka
    requires core_in(t.code)
    requires t.clock != 0
    requires eval(t, e1) == Some(Val(Word(a)))
    requires eval(t, e2) == Some(Val(Word(n)))
    requires eval(t, e3) == Some(Val(Word(v)))
    requires n == 1 or n == 2 or n == 4 or n == 8
    requires to_num(a - mb) + to_num(n) <= msz
    ensures  (forall word64 x where (forall num j where j < msz implies byte_align(mb + to_word(j)) != x)
                  implies stores(t.memory, t.memaddrs, t.be, a, v, 0, to_num(n), x) == t.memory(x))
             and evaluate((DecCall(rt, One, "store_le", [e1, e2, e3], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(0)),
                                               t with { clock = t.clock - 1,
                                                        memory = stores(t.memory, t.memaddrs, t.be, a, v, 0, to_num(n)) }))))
{
    // The fuel store is not a data word, so the block's bytes read as before it; the call's bytes are block bytes.
    have forall num j where j < msz implies mem_load_byte(t.memory, dm, be, mb + to_word(j)) == Some(sm(j))
        by strip, at(j), simplify(mlb_upd);
    have forall num i where i < to_num(n) implies mem_load_byte(t.memory, dm, be, mb + (a - mb) + to_word(i)) != None
        by strip, forward(in_byte), simplify();
    have evaluate((DecCall(rt, One, "store_le", [e1, e2, e3], p1), t)) ==
             uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                         (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                    (evaluate((p1, set_var(rt, Val(Word(0)),
                                           t with { clock = t.clock - 1,
                                                    memory = stores(t.memory, t.memaddrs, t.be, a, v, 0, to_num(n)) }))))
        by apply(call_store_le), simplify();
    // And every word no data byte shares is as it was, which the run reads after the call: the jump's code length.
    have forall word64 x where (forall num j where j < msz implies byte_align(mb + to_word(j)) != x)
             implies stores(t.memory, t.memaddrs, t.be, a, v, 0, to_num(n), x) == t.memory(x)
        by strip, forward(store_frame_at), simplify();
    by simplify();
}

// And every byte of such a word.
theorem store_frame_byte(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 mb, word64 ea, word64 v, num n,
                         num msz, fn(num) -> word8 sm, word64 u)
    requires forall num j where j < msz implies byte_align(mb + to_word(j)) != byte_align(u)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ea) + n <= msz
    requires n <= 8
    ensures  mem_load_byte(stores(M, dm, be, mb + ea, v, 0, n), dm, be, u) == mem_load_byte(M, dm, be, u)
{
    have forall num i where i < n implies mem_load_byte(M, dm, be, mb + ea + to_word(i)) != None
        by strip, forward(in_byte), simplify();
    stores_load(n, M, 0, u, dm, be, mb + ea, v)    by simplify();
    have forall num i where i < n implies byte_align(mb + ea + to_word(i)) != byte_align(u)
        by strip, forward(off_byte), simplify();
    have not (exists num i where i < n and u == mb + ea + to_word(i))    by strip, use();
    by simplify(), split_ifs, use();
}

// Two data bytes, j and byte i of an access at ea, are the same byte only if j is ea + i.
theorem index_eq(word64 mb, word64 ea, num i, num j, num n, num msz)
    requires mb + to_word(j) == mb + ea + to_word(i)
    requires to_num(ea) + n <= msz
    requires msz < power(2, 64)
    requires i < n
    requires j < msz
    ensures  j == to_num(ea) + i
{
    add_index(mb, ea, i);
    have mb + to_word64(j) == mb + to_word(to_num(ea) + i)    by substitute();
    nums(j, to_num(ea) + i)    by arith();
    by arith();
}

// After a store of n bytes at ea, data byte j reads as the machine's mem_write of the same bytes says.
theorem data_store(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 mb, word64 ea, word64 v, num n, num msz,
                   fn(num) -> word8 sm, num j)
    requires forall num j' where j' < msz implies mem_load_byte(M, dm, be, mb + to_word(j')) == Some(sm(j'))
    requires to_num(ea) + n <= msz
    requires n <= 8
    requires msz < power(2, 64)
    requires j < msz
    ensures  mem_load_byte(stores(M, dm, be, mb + ea, v, 0, n), dm, be, mb + to_word(j))
                 == Some(mem_write(sm, to_num(ea), n, v, j))
{
    have forall num i where i < n implies mem_load_byte(M, dm, be, mb + ea + to_word(i)) != None
        by strip, forward(in_byte), simplify();
    stores_load(n, M, 0, mb + to_word(j), dm, be, mb + ea, v)    by simplify();
    if (to_num(ea) <= j and j < to_num(ea) + n) {
        // Byte j of the block is byte j - ea of the store, which writes byte j - ea of v there.
        have to_num(ea) + (0 + (j - to_num(ea))) == j    by arith();
        have mb + to_word(j) == mb + ea + to_word(0 + (j - to_num(ea)))    by substitute(add_index);
        have (exists num i where i < n and mb + to_word(j) == mb + ea + to_word(0 + i)) == true
            by simplify(), with j - to_num(ea), arith();
        have to_num(mb + to_word(j) - (mb + ea)) == j - to_num(ea)    by substitute(WORD_ADD_SUB2), arith();
        by substitute(mem_write), arith();
    } else {
        // No byte of the store is byte j, which reads as before.
        have not (exists num i where i < n and mb + to_word(j) == mb + ea + to_word(i))    by strip, forward(index_eq), arith();
        have not (exists num i where i < n and mb + to_word(j) == mb + ea + to_word(0 + i))    by simplify();
        have mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))    by at(j), arith();
        by substitute(mem_write), arith();
    }
}

// No data byte shares a word with code byte j.
theorem code_apart(word64 k, word64 r, word64 m, word64 c, hblk h, set<word64> dm, prog p, num j)
    requires layout(k, r, m, c, h, dm, p)
    requires j < 8 * p.code_len
    ensures  forall num j' where j' < p.mem_size implies byte_align(m + to_word(j')) != byte_align(c + to_word(j))
{
    have forall num j' where j' < p.mem_size
             implies (forall num j'' where j'' < 8 * p.code_len implies byte_align(m + to_word(j')) != byte_align(c + to_word(j'')))
        by simplify(layout);
    by strip, at(j'), arith();
}

// So a store inside the data block leaves code byte j as it was.
theorem code_store(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                   prog p, fn(num) -> word8 sm, word64 ea, num n, word64 v, num j)
    requires layout(k, r, m, c, h, dm, p)
    requires forall num j' where j' < p.mem_size implies mem_load_byte(M, dm, be, m + to_word(j')) == Some(sm(j'))
    requires to_num(ea) + n <= p.mem_size
    requires n <= 8
    requires j < 8 * p.code_len
    ensures  mem_load_byte(stores(M, dm, be, m + ea, v, 0, n), dm, be, c + to_word(j))
                 == mem_load_byte(M, dm, be, c + to_word(j))
{
    code_apart(k, r, m, c, h, dm, p, j);
    store_frame_byte(M, dm, be, m, ea, v, n, p.mem_size, sm, c + to_word(j));
    by simplify();
}

// A store of n bytes at ea inside the data block: the block holds the machine with those bytes written, as mem_write says, and
// everything else as it was.
theorem rep_store(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                  prog p, state s, word64 ea, num n, word64 v)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires to_num(ea) + n <= p.mem_size
    requires n <= 8
    ensures  rep(k, r, m, c, h, stores(M, dm, be, m + ea, v, 0, n), dm, be, p,
                 s with { mem = mem_write(s.mem, to_num(ea), n, v) })
{
    let M5 = stores(M, dm, be, m + ea, v, 0, n);
    // Where the data bytes are not: the control block, the registers, the code and the table.
    have forall num j where j < p.mem_size implies not (byte_align(m + to_word(j)) in ctrl(k))
             and (forall num i where i < 16 implies byte_align(m + to_word(j)) != r + shift_left(to_word(i), 3))
             and (forall num j' where j' < 8 * p.code_len implies byte_align(m + to_word(j)) != byte_align(c + to_word(j')))
        by simplify(layout);
    have forall num i where i < length(h.caps)
             implies (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != h.tb + shift_left(to_word(i), 3))
        by simplify(layout);
    have p.mem_size < power(2, 64)    by arith(layout);
    have forall num j where j < p.mem_size implies mem_load_byte(M, dm, be, m + to_word(j)) == Some(s.mem(j))    by simplify(rep);
    // A word no data byte shares keeps its value, and a byte in such a word reads as before.
    have forall word64 x where (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != x)
             implies M5(x) == M(x)
        by strip, forward(store_frame), simplify();
    have forall word64 x where x in ctrl(k) implies M5(x) == M(x)    by strip, use();
    have forall num i where i < 16 implies M5(r + shift_left(to_word(i), 3)) == M(r + shift_left(to_word(i), 3))
        by strip, use();
    have forall num i where i < length(h.caps)
             implies M5(h.tb + shift_left(to_word(i), 3)) == M(h.tb + shift_left(to_word(i), 3))
        by strip, use();
    have forall num j where j < 8 * p.code_len
             implies mem_load_byte(M5, dm, be, c + to_word(j)) == mem_load_byte(M, dm, be, c + to_word(j))
        by strip, forward(code_store), simplify();
    // The data bytes, as the machine writes them.
    have forall num j where j < p.mem_size
             implies mem_load_byte(M5, dm, be, m + to_word(j)) == Some(mem_write(s.mem, to_num(ea), n, v, j))
        by strip, forward(data_store), simplify();
    by arith(rep, ctrl, readable_stores);
}

// And a store inside the data block writes only words a step may write.
theorem frame_store(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                    word64 ea, num n, word64 v)
    requires to_num(ea) + n <= p.mem_size
    ensures  frame(k, r, m, h, p, stores(M, dm, be, m + ea, v, 0, n), M)
{
    have forall word64 a where not wr(k, r, m, h, p, a)
             implies (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != a)
        by simplify(wr), strip, use();
    by substitute(frame), strip, apply(store_frame), with p.mem_size, use();
}

// A jump to the next instruction alone, as a store makes after it writes: the pc moves on by one, or the machine traps BadPc.
theorem rep_goto(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                 prog p, state s)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires s.stat == Running
    requires s.pc < p.code_len
    ensures  rep(k, r, m, c, h, goto_mem(k, to_word(s.pc) + 1, to_word(p.code_len), M), dm, be, p,
                 goto(p, s.regs, s.mem, s, s.pc + 1))
{
    have s.pc + 1 < power(2, 64) and p.code_len < power(2, 64)    by arith(layout);
    nums(s.pc + 1, p.code_len);
    have to_word64(s.pc) + 1 == to_word(s.pc + 1)    by simplify(to_word_plus);
    // goto's state names the registers, the memory and, inside the code, the status again: the same rep holds of it.
    have rep(k, r, m, c, h, M, dm, be, p, s with { regs = s.regs, mem = s.mem, stat = Running })    by simplify(rep);
    if (s.pc + 1 < p.code_len) {
        // The pc word gets pc + 1.
        rep_set_pc(k, r, m, c, h, M, dm, be, p, s with { regs = s.regs, mem = s.mem, stat = Running }, s.pc + 1)    by arith();
        by simplify(goto_mem, goto);
    } else {
        // The status word gets BadPc's code.
        rep_set_status(k, r, m, c, h, M, dm, be, p, s with { regs = s.regs, mem = s.mem, stat = Running }, Trapped(BadPc));
        by simplify(goto_mem, goto, stat_code);
    }
}

theorem frame_goto(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<64> M, word64 pc, word64 clen)
    ensures  frame(k, r, m, h, p, goto_mem(k, pc, clen, M), M)
{
    // The jump writes the pc word, inside the code, or the status word, outside it.
    if (unsigned_less(pc, clen)) {
        frame_update(k, r, m, h, p, M, k, Word(pc))    by simplify(wr, ctrl);
        by simplify(goto_mem);
    } else {
        frame_update(k, r, m, h, p, M, k + 16, Word(to_word64(2)))    by simplify(wr, ctrl);
        by simplify(goto_mem);
    }
}

// ---- Jumps ----
//
// A jump to t: the pc becomes t, or the machine traps BadPc if that is past the code.
theorem rep_jump(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                 prog p, state s, word64 t)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires s.stat == Running
    ensures  rep(k, r, m, c, h, goto_mem(k, t, to_word(p.code_len), M), dm, be, p, goto(p, s.regs, s.mem, s, to_num(t)))
{
    to_num_less(t);
    have to_num(t) < power(2, 64)    by arith();
    have p.code_len < power(2, 64)    by arith(layout);
    nums(to_num(t), p.code_len);
    // goto's state names the registers, the memory and, inside the code, the status again: the same rep holds of it.
    have rep(k, r, m, c, h, M, dm, be, p, s with { regs = s.regs, mem = s.mem, stat = Running })    by simplify(rep);
    if (to_num(t) < p.code_len) {
        rep_set_pc(k, r, m, c, h, M, dm, be, p, s with { regs = s.regs, mem = s.mem, stat = Running }, to_num(t));
        by simplify(goto_mem, goto);
    } else {
        rep_set_status(k, r, m, c, h, M, dm, be, p, s with { regs = s.regs, mem = s.mem, stat = Running }, Trapped(BadPc));
        by simplify(goto_mem, goto, stat_code);
    }
}
