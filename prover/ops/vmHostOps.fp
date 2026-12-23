// What the two host calls' theories, opcodes 64 and 65, share beyond vmOps: what a host call reads and writes, how the block holds the
// machine after the host has answered, and the word call's foreign call. The original keeps these inside its tactics (vmHostLib.sml);
// here they are stated once, and each opcode's proof names the ones it uses.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, hostFuns, vmStepFp, vmOpsFp, vmHostFp, vmHostIoFp, finite_map,
       mlstring, ffi, alignment, misc, words, combin, list, alist;

// A memory that differs from the block's only in the scratch buffers' words, and reads a byte where that one does, still holds the
// machine: nothing else shares a word with them.
theorem rep_scratch(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, fn(word64) -> word_lab<64> M2,
                    set<word64> dm, bool be, prog p, state s)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires forall word64 x where (forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != x)
                 and (forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != x) implies M2(x) == M(x)
    requires forall word64 u where (mem_load_byte(M2, dm, be, u) == None) == (mem_load_byte(M, dm, be, u) == None)
    ensures  rep(k, r, m, c, h, M2, dm, be, p, s)
{
    // The words rep names are none of the scratch buffers' words.
    have forall num j where j < 24 + p.io_cap implies scratch_apart(k, r, m, c, h, dm, p, byte_align(h.sb + to_word(j)))
        by simplify(layout);
    have forall num j where j < 16 + p.io_cap implies scratch_apart(k, r, m, c, h, dm, p, byte_align(h.ob + to_word(j)))
        by simplify(layout);
    have every(fn (word64 x) => M2(x) == M(x), ctrl(k))    by arith(scratch_apart, ctrl);
    have forall num i where i < 16 implies M2(r + shift_left(to_word(i), 3)) == M(r + shift_left(to_word(i), 3))
        by arith(scratch_apart);
    have forall num i where i < length(h.caps) implies M2(h.tb + shift_left(to_word(i), 3)) == M(h.tb + shift_left(to_word(i), 3))
        by arith(scratch_apart);
    have forall num j where j < 8 * p.code_len implies M2(byte_align(c + to_word(j))) == M(byte_align(c + to_word(j)))
        by arith(scratch_apart);
    have forall num j where j < p.mem_size implies M2(byte_align(m + to_word(j))) == M(byte_align(m + to_word(j)))
        by arith(scratch_apart);
    have forall num j where j < 8 * p.code_len
             implies mem_load_byte(M2, dm, be, c + to_word(j)) == mem_load_byte(M, dm, be, c + to_word(j))    by simplify(mlb_word);
    have forall num j where j < p.mem_size
             implies mem_load_byte(M2, dm, be, m + to_word(j)) == mem_load_byte(M, dm, be, m + to_word(j))    by simplify(mlb_word);
    by simplify(rep, ctrl);
}

// And such a memory, or one that differs in the instance's memory too, differs only in words a step may write.
theorem frame_host(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<64> M, fn(word64) -> word_lab<64> M2)
    requires forall word64 x where (forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != x)
                 and (forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != x)
                 and (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != x) implies M2(x) == M(x)
    ensures  frame(k, r, m, h, p, M2, M)
{
    by simplify(frame), strip, forward(wr_facts), simplify();
}

// What a host call reads besides what every opcode does: the host block's words, the capability table's, and registers 1 and 2, none
// of them the fuel word; and the scratch buffers' bytes, in the forms the evaluation addresses them.
theorem host_setup(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                   prog p, state s)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    ensures  M(k + 80) == Word(h.tb) and M(k + 88) == Word(to_word(length(h.caps))) and M(k + 96) == Word(to_word(p.io_cap))
         and M(k + 104) == Word(h.sb) and M(k + 112) == Word(h.ob)
         and k + 80 in dm and k + 88 in dm and k + 96 in dm and k + 104 in dm and k + 112 in dm
         and length(h.caps) < power(2, 64) and p.io_cap < power(2, 32)
         and (forall num i where i < length(h.caps) implies h.tb + shift_left(to_word(i), 3) in dm
                  and M(h.tb + shift_left(to_word(i), 3)) == Word(element(i, h.caps)) and h.tb + shift_left(to_word(i), 3) != k + 8)
{
    have M(k + 80) == Word(h.tb) and M(k + 88) == Word(to_word(length(h.caps))) and M(k + 96) == Word(to_word(p.io_cap))
         and M(k + 104) == Word(h.sb) and M(k + 112) == Word(h.ob) and length(h.caps) < power(2, 64) and p.io_cap < power(2, 32)
         and (forall num i where i < length(h.caps) implies M(h.tb + shift_left(to_word(i), 3)) == Word(element(i, h.caps)))
        by simplify(rep);
    have k + 80 in dm and k + 88 in dm and k + 96 in dm and k + 104 in dm and k + 112 in dm
         and (forall num i where i < length(h.caps) implies h.tb + shift_left(to_word(i), 3) in dm
                  and h.tb + shift_left(to_word(i), 3) != k + 8)
        by arith(layout, ctrl);
    by simplify();
}

theorem scratch_bytes(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                      prog p, state s)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    ensures  (forall num j where j < 24 implies mem_load_byte(M, dm, be, h.sb + to_word(j)) != None)
         and (forall num j where j < 8 implies mem_load_byte(M, dm, be, h.ob + to_word(j)) != None)
         and (forall num j where j < 8 implies mem_load_byte(M, dm, be, h.sb + to_word(j)) != None)
         and (forall num j where j < 8 implies mem_load_byte(M, dm, be, h.sb + to_word(j) + 8) != None)
         and (forall num j where j < 8 implies mem_load_byte(M, dm, be, h.sb + to_word(j) + 16) != None)
{
    have forall num j where j < 24 + p.io_cap implies mem_load_byte(M, dm, be, h.sb + to_word(j)) != None    by simplify(rep);
    have forall num j where j < 16 + p.io_cap implies mem_load_byte(M, dm, be, h.ob + to_word(j)) != None    by simplify(rep);
    have forall num j where j < 8 implies mem_load_byte(M, dm, be, h.sb + to_word(j) + 8) != None
        by strip, at(j + 8), arith(addr_const);
    have forall num j where j < 8 implies mem_load_byte(M, dm, be, h.sb + to_word(j) + 16) != None
        by strip, at(j + 16), arith(addr_const);
    by simplify();
}

// The capability number is the immediate, and the machine grants it if it is in the table.
theorem granted_imm(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                    prog p, state s, word8 b4, word8 b5, word8 b6, word8 b7)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    ensures  let iw = bit_or(to_word64(to_num(b4)), bit_or(shift_left(to_word(to_num(b5)), 8),
                             bit_or(shift_left(to_word(to_num(b6)), 16), shift_left(to_word(to_num(b7)), 24)))) in
             p.granted(to_num(iw)) == (iw in h.caps)
{
    imm_num(b4, b5, b6, b7);
    let iw = bit_or(to_word64(to_num(b4)), bit_or(shift_left(to_word(to_num(b5)), 8),
                    bit_or(shift_left(to_word(to_num(b6)), 16), shift_left(to_word(to_num(b7)), 24))));
    have to_num(imm_of_bytes(b4, b5, b6, b7)) < power(2, 32)    by cases(imm_of_bytes(b4, b5, b6, b7)), simplify();
    have to_num(iw) < power(2, 32)    by arith();
    have forall num cap where cap < power(2, 32) implies (p.granted(cap) == (to_word(cap) in h.caps))    by simplify(rep);
    have p.granted(to_num(iw)) == (to_word(to_num(iw)) in h.caps)    by at(to_num(iw)), simplify();
    by simplify();
}

// The host's answer to a word call is eight bytes.
theorem word_ffi(ffi_state<'a> st, list<word8> conf)
    requires host_ok(st.oracle)
    ensures  exists ffi_state<'a> st', list<word8> bs' where call_FFI(st, ffi.ExtCall("host"), conf, le8(0)) == FFI_return(st', bs')
                 and length(bs') == 8
{
    have length(le8(0)) == 8    by simplify(le8);
    host_ffi(st, "host", conf, le8(0))    by simplify();
    by with st', with bs', simplify();
}

// A word call's foreign call, from the memory M the VM makes its four stores in: what the host is given is the capability, the two words
// and eight zeros; it answers with eight bytes, which the answer buffer then holds; and the block still holds the machine, since only
// scratch words changed.
theorem word_call(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be, prog p,
                  state s, ffi_state<'a> st, word64 iw, word64 v1, word64 v2)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires host_ok(st.oracle)
    ensures  exists ffi_state<'a> st', list<word8> bs' where
                 call_FFI(st, ffi.ExtCall("host"), append(append(le8(iw), le8(v1)), le8(v2)), le8(0)) == FFI_return(st', bs')
             and length(bs') == 8
             and read_bytearray(h.sb, 24, mem_load_byte(stores(stores(stores(stores(M, dm, be, h.sb, iw, 0, 8), dm, be, h.sb + 8, v1, 0, 8), dm, be, h.sb + 16, v2, 0, 8),
                                                dm, be, h.ob, 0, 0, 8), dm, be))
                 == Some(append(append(le8(iw), le8(v1)), le8(v2)))
             and read_bytearray(h.ob, 8, mem_load_byte(stores(stores(stores(stores(M, dm, be, h.sb, iw, 0, 8), dm, be, h.sb + 8, v1, 0, 8), dm, be, h.sb + 16, v2, 0, 8),
                                                dm, be, h.ob, 0, 0, 8), dm, be))
                 == Some(le8(0))
             and (forall num j where j < 8 implies
                      mem_load_byte(write_bytearray(h.ob, bs', stores(stores(stores(stores(M, dm, be, h.sb, iw, 0, 8), dm, be, h.sb + 8, v1, 0, 8), dm, be, h.sb + 16, v2, 0, 8),
                                                dm, be, h.ob, 0, 0, 8), dm, be), dm, be, h.ob + to_word(j)) == Some(element(j, bs')))
             and rep(k, r, m, c, h, write_bytearray(h.ob, bs', stores(stores(stores(stores(M, dm, be, h.sb, iw, 0, 8), dm, be, h.sb + 8, v1, 0, 8), dm, be, h.sb + 16, v2, 0, 8),
                                                dm, be, h.ob, 0, 0, 8), dm, be), dm, be, p, s)
             and frame(k, r, m, h, p, write_bytearray(h.ob, bs', stores(stores(stores(stores(M, dm, be, h.sb, iw, 0, 8), dm, be, h.sb + 8, v1, 0, 8), dm, be, h.sb + 16, v2, 0, 8),
                                                dm, be, h.ob, 0, 0, 8), dm, be), M)
{
    let S4 = stores(stores(stores(stores(M, dm, be, h.sb, iw, 0, 8), dm, be, h.sb + 8, v1, 0, 8), dm, be, h.sb + 16, v2, 0, 8),
                                                dm, be, h.ob, 0, 0, 8);
    scratch_bytes(k, r, m, c, h, M, dm, be, p, s);
    sb_ob_apart(k, r, m, c, h, dm, p);
    host_word_args(M, dm, be, h.sb, h.ob, iw, v1, v2)    by arith();
    have read_bytearray(h.sb, 24, mem_load_byte(S4, dm, be)) == Some(append(append(le8(iw), le8(v1)), le8(v2)))
             and read_bytearray(h.ob, 8, mem_load_byte(S4, dm, be)) == Some(le8(0))    by simplify();
    word_ffi(st, append(append(le8(iw), le8(v1)), le8(v2)));
    // The answer's bytes, read back from the answer buffer.
    let M4 = write_bytearray(h.ob, bs', S4, dm, be);
    have forall num j where j < 8 implies mem_load_byte(S4, dm, be, h.ob + to_word(j)) != None    by simplify(readable_stores);
    have forall num j where j < 8 implies mem_load_byte(M4, dm, be, h.ob + to_word(j)) == Some(element(j, bs'))
        by strip, simplify(write_bytearray_inside);
    have forall word64 x where (forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != x)
             and (forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != x) implies M4(x) == M(x)
        by strip, apply(host_word_frame), simplify();
    have forall word64 u where (mem_load_byte(M4, dm, be, u) == None) == (mem_load_byte(M, dm, be, u) == None)
        by simplify(write_bytearray_readable, readable_stores);
    rep_scratch(k, r, m, c, h, M, M4, dm, be, p, s)    by simplify();
    frame_host(k, r, m, h, p, M, M4)    by simplify();
    by with st', with bs', simplify();
}

// After a byte call the instance's memory may differ too, in the bytes the host's answer is copied to. A memory that differs only in
// the scratch buffers' words and the instance's, and reads a byte where the block does, holds the machine with the memory it reads.
theorem rep_host(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, fn(word64) -> word_lab<64> M2,
                 set<word64> dm, bool be, prog p, state s, fn(num) -> word8 sm)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires forall word64 x where (forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != x)
                 and (forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != x)
                 and (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != x) implies M2(x) == M(x)
    requires forall word64 u where (mem_load_byte(M2, dm, be, u) == None) == (mem_load_byte(M, dm, be, u) == None)
    requires forall num j where j < p.mem_size implies mem_load_byte(M2, dm, be, m + to_word(j)) == Some(sm(j))
    ensures  rep(k, r, m, c, h, M2, dm, be, p, s with { mem = sm })
{
    // The words rep names are none of the scratch buffers' words, and none of the instance's.
    have forall num j where j < 24 + p.io_cap implies scratch_apart(k, r, m, c, h, dm, p, byte_align(h.sb + to_word(j)))
        by simplify(layout);
    have forall num j where j < 16 + p.io_cap implies scratch_apart(k, r, m, c, h, dm, p, byte_align(h.ob + to_word(j)))
        by simplify(layout);
    have forall num j where j < p.mem_size implies not (byte_align(m + to_word(j)) in ctrl(k))
             and (forall num i where i < 16 implies byte_align(m + to_word(j)) != r + shift_left(to_word(i), 3))
             and (forall num j' where j' < 8 * p.code_len implies byte_align(m + to_word(j)) != byte_align(c + to_word(j')))
             and (forall num i where i < length(h.caps) implies byte_align(m + to_word(j)) != h.tb + shift_left(to_word(i), 3))
        by simplify(layout);
    have every(fn (word64 x) => M2(x) == M(x), ctrl(k))    by arith(scratch_apart, ctrl);
    have forall num i where i < 16 implies M2(r + shift_left(to_word(i), 3)) == M(r + shift_left(to_word(i), 3))
        by arith(scratch_apart);
    have forall num i where i < length(h.caps) implies M2(h.tb + shift_left(to_word(i), 3)) == M(h.tb + shift_left(to_word(i), 3))
        by arith(scratch_apart);
    have forall num j where j < 8 * p.code_len implies M2(byte_align(c + to_word(j))) == M(byte_align(c + to_word(j)))
        by arith(scratch_apart);
    have forall num j where j < 8 * p.code_len
             implies mem_load_byte(M2, dm, be, c + to_word(j)) == mem_load_byte(M, dm, be, c + to_word(j))    by simplify(mlb_word);
    by simplify(rep, ctrl);
}

// The VM compares a length with the limit as words.
theorem over_cap(word64 x, num cap)
    requires cap < power(2, 64)
    ensures  unsigned_less(to_word(cap), x) == (not (to_num(x) <= cap))
{
    by cases(x), simplify(to_word_unsigned_less);
}

// The VM's load of the host's answer: the eight bytes are the answer's first, named by the list they are read from, so run_host finds
// them by matching.
theorem call_load_answer(state<64, 'a> t, exp<64> e1, word64 a, exp<64> e2, word64 nw, list<word8> l, mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires eval(t, e1) == Some(Val(Word(a)))
    requires eval(t, e2) == Some(Val(Word(nw)))
    requires nw == 8
    requires forall num k where k < 8 implies mem_load_byte(t.memory, t.memaddrs, t.be, a + to_word(k)) == Some(element(k, l))
    ensures  evaluate((DecCall(rt, One, "load_le", [e1, e2], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(load_le(fn (num k) => element(k, l), 0, to_num(nw)))),
                                               t with { clock = t.clock - 1 }))))
{
    by apply(call_load_le), simplify();
}

// Writing a register's word is something a step may do.
theorem frame_reg(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<64> M, num a, word64 v)
    requires a < 16
    ensures  frame(k, r, m, h, p, update(r + shift_left(to_word(a), 3), Word(v), M), M)
{
    frame_update(k, r, m, h, p, M, r + shift_left(to_word(a), 3), Word(v))    by simplify(wr), use();
}

// The words next reads: the pc, the registers' address and the code length.
theorem rep_words(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be, prog p,
                  state s)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    ensures  M(k) == Word(to_word(s.pc)) and M(k + 32) == Word(r) and M(k + 64) == Word(to_word(p.code_len))
{
    by simplify(rep);
}
