// What the byte call, opcode 65, needs beyond vmHost: the bytes the host is given and the bytes it answers with, through the
// VM's three stores, its copy in, its zeroing of the answer buffer and its copy out, each over a length known only at run time.
// This is hol/vm/vmHostIoScript.sml, written in the surface language. Every statement here elaborates to the same HOL term as
// the original's: vmHostIoFpCheckScript.sml compares them.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, hostFuns, vmStepFp, vmHostFp, finite_map, mlstring, ffi,
       alignment, misc, list, alist, combin, words, rich_list;

// ---- Words and addresses ----
//
// A little-endian load from a + b is the load from b of the bytes from a on.
theorem load_le_shift(num n, fn(num) -> word8 f, num a, num b)
    decreases n
    ensures  load_le(f, a + b, n) == load_le(fn (num i) => f(a + i), b, n)
{
    match (n) {
        0 => { by simplify(load_le); }
        k + 1 => {
            load_le_shift(k, f, a, b + 1);
            by simplify(load_le);
        }
    }
}

// The machine's bytes from a, as a list.
theorem read_bytes_genlist(num n, num a, fn(num) -> word8 m)
    decreases n
    ensures  read_bytes(m, a, n) == genlist(fn (num j) => m(a + j), n)
{
    match (n) {
        0 => { by simplify(read_bytes); }
        k + 1 => {
            read_bytes_genlist(k, a + 1, m);
            by simplify(read_bytes, GENLIST_CONS, o_DEF, add_one);
        }
    }
}

// A byte reads the same from two memories that agree on its word.
theorem mlb_word(fn(word<'a>) -> word_lab<'a> M, fn(word<'a>) -> word_lab<'a> M', set<word<'a>> dm, bool be, word<'a> u)
    requires M'(byte_align(u)) == M(byte_align(u))
    ensures  mem_load_byte(M', dm, be, u) == mem_load_byte(M, dm, be, u)
{
    by simplify(mem_load_byte);
}

theorem addr_const(word64 a, num d, num j)
    ensures  a + to_word(d) + to_word(j) == a + to_word(d + j)
{
    by substitute(word_plus_assoc, to_word_plus);
}

theorem addr_split(word64 a, word64 y, num j)
    ensures  a + y + to_word(j) == a + to_word(to_num(y) + j)
{
    by cases(y), simplify(addr_const);
}

theorem add_swap(word64 a, num i, num d)
    ensures  a + to_word(i) + to_word(d) == a + to_word(d) + to_word(i)
{
    by arith();
}

// A small number added to a small word does not wrap.
theorem w2n_add_small(word64 x, num d)
    requires to_num(x) < power(2, 32)
    requires d < power(2, 32)
    ensures  to_num(to_word(d) + x) == d + to_num(x) and to_num(x + to_word(d)) == d + to_num(x)
{
    by cases(x), arith(to_word_plus);
}

// ---- Byte arrays ----
//
// A read of m bytes, then of n from where it stopped, is a read of m + n.
theorem read_bytearray_append(num m, word64 a, list<'a> xs, fn(word64) -> option<'a> g, num n, list<'a> ys)
    requires read_bytearray(a, m, g) == Some(xs)
    requires read_bytearray(a + to_word(m), n, g) == Some(ys)
    decreases m
    ensures  read_bytearray(a, m + n, g) == Some(append(xs, ys))
{
    match (m) {
        0 => { by simplify(read_bytearray); }
        k + 1 => {
            // The first byte, then k from a + 1.
            have exists 'a b, list<'a> rest where g(a) == Some(b) and read_bytearray(a + 1, k, g) == Some(rest)
                     and xs == cons(b, rest)
                by simplify(read_bytearray), split_cases, simplify();
            read_bytearray_append(k, a + 1, rest, g, n, ys)    by simplify(addr_suc);
            have k + 1 + n == (k + n) + 1    by arith();
            by substitute(), simplify(read_bytearray);
        }
    }
}

// A read sees only the bytes it reads.
theorem read_bytearray_cong(num n, word64 a, fn(word64) -> option<'a> g, fn(word64) -> option<'a> g')
    requires forall num i where i < n implies g(a + to_word(i)) == g'(a + to_word(i))
    decreases n
    ensures  read_bytearray(a, n, g) == read_bytearray(a, n, g')
{
    match (n) {
        0 => { by simplify(read_bytearray); }
        k + 1 => {
            have g(a) == g'(a)    by at(0), simplify();
            read_bytearray_cong(k, a + 1, g, g')    by strip, at(i + 1), simplify(addr_suc);
            by simplify(read_bytearray);
        }
    }
}

// ---- The scratch buffer and the answer buffer ----
//
// The 24 header bytes after the three stores: the capability, r5 and the output limit.
theorem head_bytes(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3)
    requires forall num j where j < 24 implies mem_load_byte(M, dm, be, sb + to_word(j)) != None
    ensures  read_bytearray(sb, 24, mem_load_byte(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be,
                                                         sb + 16, v3, 0, 8), dm, be)) ==
                 Some(append(append(le8(v1), le8(v2)), le8(v3)))
{
    have mem_load_byte(M, dm, be, sb) != None    by at(0), simplify();
    by simplify(rb_num, read_bytearray, stores_n, stores, load_st_byte, readable_st_byte, le8, addr_ne2);
}

// A byte none of the three stores touches reads as it did.
theorem stores3_mlb(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, word64 u)
    requires forall num j where j < 24 implies byte_align(sb + to_word(j)) != byte_align(u)
    ensures  mem_load_byte(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8),
                           dm, be, u) == mem_load_byte(M, dm, be, u)
{
    let S1 = stores(M, dm, be, sb, v1, 0, 8);
    let S2 = stores(S1, dm, be, sb + 8, v2, 0, 8);
    let x = byte_align(u);
    // Each store writes 8 of the 24 bytes, none in u's word.
    stores_word(8, M, 0, sb, x, dm, be, v1)    by simplify();
    have forall num i where i < 8 implies byte_align(sb + to_word(8 + i)) != x    by strip, at(8 + i), arith();
    stores_word(8, S1, 0, sb + 8, x, dm, be, v2)    by substitute(zero_plus, addr_const), use();
    have forall num i where i < 8 implies byte_align(sb + to_word(16 + i)) != x    by strip, at(16 + i), arith();
    stores_word(8, S2, 0, sb + 16, x, dm, be, v3)    by substitute(zero_plus, addr_const), use();
    mlb_word(M, stores(S2, dm, be, sb + 16, v3, 0, 8), dm, be, u)    by simplify();
}

// A word holding none of the scratch bytes is untouched by everything before the copy out: the three stores, the copy in, the
// zeroing of the answer buffer and the answer.
theorem chain_word(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, fn(num) -> word8 bs, num n, word64 ob, num l,
                   list<word8> bs', num cap, word64 x)
    requires forall num j where j < 24 + cap implies byte_align(sb + to_word(j)) != x
    requires forall num j where j < 16 + cap implies byte_align(ob + to_word(j)) != x
    requires n <= cap
    requires l <= 16 + cap
    requires length(bs') == l
    ensures  write_bytearray(ob, bs', bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be, x) == M(x)
{
    let S1 = stores(M, dm, be, sb, v1, 0, 8);
    let S2 = stores(S1, dm, be, sb + 8, v2, 0, 8);
    let S3 = stores(S2, dm, be, sb + 16, v3, 0, 8);
    let B1 = bytes_st(S3, dm, be, sb + 24, bs, n);
    let B2 = bytes_st(B1, dm, be, ob, K(0), l);
    // The answer and the zeroing write the answer buffer, the copy in bytes 24 on of the scratch buffer.
    write_bytearray_word(bs', ob, x, B2, dm, be)    by strip, at(i), arith();
    have B2(x) == B1(x)    by apply(bytes_st_word), strip, at(j), arith();
    have forall num i where i < n implies byte_align(sb + to_word(24 + i)) != x    by strip, at(24 + i), arith();
    have B1(x) == S3(x)    by apply(bytes_st_word), substitute(addr_const), use();
    // The three stores write bytes 0 to 23.
    stores_word(8, M, 0, sb, x, dm, be, v1)    by simplify();
    have forall num i where i < 8 implies byte_align(sb + to_word(8 + i)) != x    by strip, at(8 + i), arith();
    stores_word(8, S1, 0, sb + 8, x, dm, be, v2)    by substitute(zero_plus, addr_const), use();
    have forall num i where i < 8 implies byte_align(sb + to_word(16 + i)) != x    by strip, at(16 + i), arith();
    stores_word(8, S2, 0, sb + 16, x, dm, be, v3)    by substitute(zero_plus, addr_const), use();
}

// It never changes which bytes are readable.
theorem chain_readable(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, fn(num) -> word8 bs, num n, word64 ob, num l,
                       list<word8> bs', word64 u)
    ensures  (mem_load_byte(write_bytearray(ob, bs', bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be), dm, be, u) == None) ==
                 (mem_load_byte(M, dm, be, u) == None)
{
    by simplify(write_bytearray_readable, bytes_st_readable, readable_stores);
}

// So a byte none of the scratch bytes' words holds reads as it did.
theorem chain_mlb(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, fn(num) -> word8 bs, num n, word64 ob, num l,
                  list<word8> bs', num cap, word64 u)
    requires forall num j where j < 24 + cap implies byte_align(sb + to_word(j)) != byte_align(u)
    requires forall num j where j < 16 + cap implies byte_align(ob + to_word(j)) != byte_align(u)
    requires n <= cap
    requires l <= 16 + cap
    requires length(bs') == l
    ensures  mem_load_byte(write_bytearray(ob, bs', bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be), dm, be, u) == mem_load_byte(M, dm, be, u)
{
    chain_word(M, dm, be, sb, v1, v2, v3, bs, n, ob, l, bs', cap, byte_align(u));
    mlb_word(M, write_bytearray(ob, bs', bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be), dm, be, u);
}

// The host's answer, read back from the answer buffer.
theorem ans_bytes(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, fn(num) -> word8 bs, num n, word64 ob, num l,
                  list<word8> bs', num cap, num i)
    requires length(bs') == l
    requires l <= 16 + cap
    requires cap < power(2, 32)
    requires forall num j where j < 16 + cap implies mem_load_byte(M, dm, be, ob + to_word(j)) != None
    requires i < l
    ensures  mem_load_byte(write_bytearray(ob, bs', bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be), dm, be, ob + to_word(i)) == Some(element(i, bs'))
{
    write_bytearray_inside(bs', ob, i, bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be)    by simplify(bytes_st_readable, readable_stores), arith();
}

// What the host is given: the header and the input bytes, and l zeros to answer in.
theorem host_io_args(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, fn(num) -> word8 bs, num n, word64 ob, num l,
                     num cap)
    requires forall num j where j < 24 + cap implies mem_load_byte(M, dm, be, sb + to_word(j)) != None
    requires forall num j where j < 16 + cap implies mem_load_byte(M, dm, be, ob + to_word(j)) != None
    requires forall num j, num j' where j < 24 + cap and j' < 16 + cap implies sb + to_word(j) != ob + to_word(j')
    requires n <= cap
    requires l <= 16 + cap
    requires cap < power(2, 32)
    ensures  read_bytearray(sb, 24 + n, mem_load_byte(bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be)) ==
                 Some(append(append(append(le8(v1), le8(v2)), le8(v3)), genlist(bs, n)))
             and read_bytearray(ob, l, mem_load_byte(bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n), dm, be, ob, K(0), l), dm, be)) == Some(replicate(l, 0))
{
    let S3 = stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8);
    let B1 = bytes_st(S3, dm, be, sb + 24, bs, n);
    let B2 = bytes_st(B1, dm, be, ob, K(0), l);
    // The bytes the copy in and the zeroing write are readable before them.
    have forall num j where j < n implies mem_load_byte(S3, dm, be, sb + to_word(24 + j)) != None
        by strip, at(24 + j), simplify(readable_stores), arith();
    have forall num j where j < l implies mem_load_byte(B1, dm, be, ob + to_word(j)) != None
        by strip, at(j), simplify(bytes_st_readable, readable_stores), arith();
    // The zeroing leaves the scratch buffer as it was, and the copy in leaves the header.
    have forall num i where i < 24 + n implies mem_load_byte(B2, dm, be, sb + to_word(i)) == mem_load_byte(B1, dm, be, sb + to_word(i))
        by strip, apply(bytes_st_other), strip, at(i, j), arith();
    have forall num i where i < 24 implies mem_load_byte(B1, dm, be, sb + to_word(i)) == mem_load_byte(S3, dm, be, sb + to_word(i))
        by strip, apply(bytes_st_other), strip, simplify(addr_const), arith();
    // So the header reads as the three stores left it.
    read_bytearray_cong(24, sb, mem_load_byte(B2, dm, be), mem_load_byte(S3, dm, be))    by simplify();
    head_bytes(M, dm, be, sb, v1, v2, v3)    by simplify();
    // And the input bytes as the copy in wrote them.
    have forall num i where i < n implies mem_load_byte(B1, dm, be, sb + 24 + to_word(i)) == Some(bs(i))
        by strip, apply(bytes_st_inside), simplify(addr_const), arith();
    have forall num i where i < n implies mem_load_byte(B2, dm, be, sb + 24 + to_word(i)) == Some(bs(i))
        by strip, at(24 + i), at(i), simplify(addr_const), arith();
    read_bytearray_bytes(n, sb + 24, bs, B2, dm, be)    by simplify();
    read_bytearray_append(24, sb, append(append(le8(v1), le8(v2)), le8(v3)), mem_load_byte(B2, dm, be), n, genlist(bs, n));
    // The answer buffer reads as l zeros.
    have forall num i where i < l implies mem_load_byte(B2, dm, be, ob + to_word(i)) == Some(K(0)(i))
        by strip, apply(bytes_st_inside), simplify(), arith();
    read_bytearray_bytes(l, ob, K(0), B2, dm, be)    by simplify();
    by simplify(REPLICATE_GENLIST);
}

// The copy out, and the memory bytes it leaves: one byte, then every byte.
theorem out_mem_at(fn(word64) -> word_lab<64> M4, set<word64> dm, bool be, word64 mb, fn(num) -> word8 sm, num msz, word64 ya,
                   num len, fn(num) -> word8 out, num j)
    requires forall num j where j < msz implies mem_load_byte(M4, dm, be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ya) + len <= msz
    requires msz < power(2, 64)
    requires j < msz
    ensures  mem_load_byte(bytes_st(M4, dm, be, mb + ya, out, len), dm, be, mb + to_word(j)) ==
                 Some(write_bytes(sm, to_num(ya), genlist(out, len), j))
{
    if (to_num(ya) <= j and j < to_num(ya) + len) {
        // Byte j is byte j - ya of the copy.
        have mb + to_word(j) == mb + ya + to_word(j - to_num(ya))    by arith(addr_split);
        have mem_load_byte(bytes_st(M4, dm, be, mb + ya, out, len), dm, be, mb + ya + to_word(j - to_num(ya))) ==
                 Some(out(j - to_num(ya)))
            by apply(bytes_st_inside), arith(addr_split);
        by arith(write_bytes);
    } else {
        // Byte j is none of the copy's, and reads as it did.
        have mem_load_byte(bytes_st(M4, dm, be, mb + ya, out, len), dm, be, mb + to_word(j)) == mem_load_byte(M4, dm, be, mb + to_word(j))
            by apply(bytes_st_other), arith(addr_split);
        by arith(write_bytes);
    }
}

theorem out_mem(fn(word64) -> word_lab<64> M4, set<word64> dm, bool be, word64 mb, fn(num) -> word8 sm, num msz, word64 ya,
                num len, fn(num) -> word8 out)
    requires forall num j where j < msz implies mem_load_byte(M4, dm, be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ya) + len <= msz
    requires msz < power(2, 64)
    ensures  forall num j where j < msz implies mem_load_byte(bytes_st(M4, dm, be, mb + ya, out, len), dm, be, mb + to_word(j)) ==
                 Some(write_bytes(sm, to_num(ya), genlist(out, len), j))
{
    by strip, apply(out_mem_at), with msz, simplify();
}

// ---- Calls whose length is a word ----
//
// copy and zero with a length that is a word: vmHost's call_copy and call_zero, at its number.
theorem call_copy_w(state<64, 'a> t, word64 nw, exp<64> e1, word64 dst, exp<64> e2, word64 src, exp<64> e3, fn(num) -> word8 bs,
                    mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires to_num(nw) <= t.clock - 1
    requires eval(t, e1) == Some(Val(Word(dst)))
    requires eval(t, e2) == Some(Val(Word(src)))
    requires eval(t, e3) == Some(Val(Word(nw)))
    requires forall num j where j < to_num(nw) implies mem_load_byte(t.memory, t.memaddrs, t.be, dst + to_word(j)) != None
    requires forall num j where j < to_num(nw) implies mem_load_byte(t.memory, t.memaddrs, t.be, src + to_word(j)) == Some(bs(j))
    requires forall num j, num j' where j < to_num(nw) and j' < to_num(nw) implies src + to_word(j) != dst + to_word(j')
    ensures  evaluate((DecCall(rt, One, "copy", [e1, e2, e3], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(0)),
                                               t with { clock = t.clock - 1 - to_num(nw),
                                                        memory = bytes_st(t.memory, t.memaddrs, t.be, dst, bs, to_num(nw)) }))))
{
    have to_num(nw) < power(2, 64)    by cases(nw), simplify();
    call_copy(t, to_num(nw), e1, dst, e2, src, e3, bs, rt, p1)    by simplify();
}

theorem call_zero_w(state<64, 'a> t, word64 nw, exp<64> e1, word64 dst, exp<64> e2, mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires to_num(nw) <= t.clock - 1
    requires eval(t, e1) == Some(Val(Word(dst)))
    requires eval(t, e2) == Some(Val(Word(nw)))
    requires forall num j where j < to_num(nw) implies mem_load_byte(t.memory, t.memaddrs, t.be, dst + to_word(j)) != None
    ensures  evaluate((DecCall(rt, One, "zero", [e1, e2], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(0)),
                                               t with { clock = t.clock - 1 - to_num(nw),
                                                        memory = bytes_st(t.memory, t.memaddrs, t.be, dst, K(0), to_num(nw)) }))))
{
    have to_num(nw) < power(2, 64)    by cases(nw), simplify();
    call_zero(t, to_num(nw), e1, dst, e2, rt, p1)    by simplify();
}

// ---- From rep and layout to what hostio_seg_correct assumes ----
//
// No byte of the scratch buffer is in the word of register 0 or 1.
theorem sb_not_reg01(word64 k, word64 r, word64 m, word64 c, hblk h, set<word64> dm, prog p, num j)
    requires layout(k, r, m, c, h, dm, p)
    requires j < 24 + p.io_cap
    ensures  byte_align(h.sb + to_word(j)) != r and byte_align(h.sb + to_word(j)) != r + 8
{
    have forall num i where i < 16 implies byte_align(h.sb + to_word(j)) != r + shift_left(to_word(i), 3)
        by simplify(layout, scratch_apart), at(j), simplify();
    by at(0), at(1), simplify();
}

// No byte of the answer buffer is in the word of register 0 or 1.
theorem ob_not_reg01(word64 k, word64 r, word64 m, word64 c, hblk h, set<word64> dm, prog p, num j)
    requires layout(k, r, m, c, h, dm, p)
    requires j < 16 + p.io_cap
    ensures  byte_align(h.ob + to_word(j)) != r and byte_align(h.ob + to_word(j)) != r + 8
{
    have forall num i where i < 16 implies byte_align(h.ob + to_word(j)) != r + shift_left(to_word(i), 3)
        by simplify(layout, scratch_apart), at(j), simplify();
    by at(0), at(1), simplify();
}

// No memory byte is in the word of register 0 or 1.
theorem mem_not_reg01(word64 k, word64 r, word64 m, word64 c, hblk h, set<word64> dm, prog p, num j)
    requires layout(k, r, m, c, h, dm, p)
    requires j < p.mem_size
    ensures  byte_align(m + to_word(j)) != r and byte_align(m + to_word(j)) != r + 8
{
    have forall num i where i < 16 implies byte_align(m + to_word(j)) != r + shift_left(to_word(i), 3)    by simplify(layout), at(j), simplify();
    by at(0), at(1), simplify();
}

// The memory the byte call starts from is rep's, after the fuel store.
theorem hostio_pre(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be, prog p,
                   state s, word64 fv)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    ensures  (forall num j where j < 24 + p.io_cap implies mem_load_byte(update(k + 8, Word(fv), M), dm, be, h.sb + to_word(j)) != None)
             and (forall num j where j < 16 + p.io_cap implies mem_load_byte(update(k + 8, Word(fv), M), dm, be, h.ob + to_word(j)) != None)
             and (forall num j where j < p.mem_size implies mem_load_byte(update(k + 8, Word(fv), M), dm, be, m + to_word(j)) == Some(s.mem(j)))
             and (forall num j, num j' where j < 24 + p.io_cap and j' < 16 + p.io_cap implies h.sb + to_word(j) != h.ob + to_word(j'))
             and (forall num j, num j' where j < 24 + p.io_cap and j' < p.mem_size
                      implies byte_align(h.sb + to_word(j)) != byte_align(m + to_word(j')))
             and (forall num j, num j' where j < 16 + p.io_cap and j' < p.mem_size
                      implies byte_align(h.ob + to_word(j)) != byte_align(m + to_word(j')))
             and every(fn (word64 x) => x in dm
                           and (fn (word64 x) => (forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != x)
                                    and (forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != x)
                                    and (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != x))(x),
                       [k, k + 16, k + 32, k + 64, r, r + 8])
             and update(k + 8, Word(fv), M)(k + 32) == Word(r) and update(k + 8, Word(fv), M)(k + 64) == Word(to_word(p.code_len))
             and r != k + 64 and r + 8 != k + 64 and p.io_cap < power(2, 32) and p.mem_size < power(2, 64)
{
    sb_ob_apart(k, r, m, c, h, dm, p);
    // Registers 0 and 1 are the words r and r + 8, which no scratch byte and no memory byte shares.
    have forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != r and byte_align(h.sb + to_word(j)) != r + 8
        by strip, use(sb_not_reg01);
    have forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != r and byte_align(h.ob + to_word(j)) != r + 8
        by strip, use(ob_not_reg01);
    have forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != r and byte_align(m + to_word(j)) != r + 8
        by strip, use(mem_not_reg01);
    by simplify(layout, scratch_apart, ctrl, rep), at(0), at(1), simplify(update, mlb_upd);
}

// The same calls as hostio_seg makes them: a copy from bytes a function gives from an offset, a copy from a list, and an 8-byte
// load from a list. Here the bytes are named by what they are read from, so run_hostio finds them by matching.
theorem call_copy_from(state<64, 'a> t, word64 nw, exp<64> e1, word64 dst, exp<64> e2, word64 src, exp<64> e3, fn(num) -> word8 sm,
                       num a, mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires to_num(nw) <= t.clock - 1
    requires eval(t, e1) == Some(Val(Word(dst)))
    requires eval(t, e2) == Some(Val(Word(src)))
    requires eval(t, e3) == Some(Val(Word(nw)))
    requires forall num j where j < to_num(nw) implies mem_load_byte(t.memory, t.memaddrs, t.be, dst + to_word(j)) != None
    requires forall num j where j < to_num(nw) implies mem_load_byte(t.memory, t.memaddrs, t.be, src + to_word(j)) == Some(sm(a + j))
    requires forall num j, num j' where j < to_num(nw) and j' < to_num(nw) implies src + to_word(j) != dst + to_word(j')
    ensures  evaluate((DecCall(rt, One, "copy", [e1, e2, e3], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(0)),
                                               t with { clock = t.clock - 1 - to_num(nw),
                                                        memory = bytes_st(t.memory, t.memaddrs, t.be, dst, fn (num j) => sm(a + j),
                                                                          to_num(nw)) }))))
{
    by apply(call_copy_w), simplify();
}

theorem call_copy_list(state<64, 'a> t, word64 nw, exp<64> e1, word64 dst, exp<64> e2, word64 src, exp<64> e3, list<word8> l, num d,
                       mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires to_num(nw) <= t.clock - 1
    requires eval(t, e1) == Some(Val(Word(dst)))
    requires eval(t, e2) == Some(Val(Word(src)))
    requires eval(t, e3) == Some(Val(Word(nw)))
    requires forall num j where j < to_num(nw) implies mem_load_byte(t.memory, t.memaddrs, t.be, dst + to_word(j)) != None
    requires forall num j where j < to_num(nw) implies mem_load_byte(t.memory, t.memaddrs, t.be, src + to_word(j)) == Some(element(j + d, l))
    requires forall num j, num j' where j < to_num(nw) and j' < to_num(nw) implies src + to_word(j) != dst + to_word(j')
    ensures  evaluate((DecCall(rt, One, "copy", [e1, e2, e3], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(0)),
                                               t with { clock = t.clock - 1 - to_num(nw),
                                                        memory = bytes_st(t.memory, t.memaddrs, t.be, dst, fn (num j) => element(j + d, l),
                                                                          to_num(nw)) }))))
{
    by apply(call_copy_w), simplify();
}

theorem call_load_list(state<64, 'a> t, exp<64> e1, word64 a, exp<64> e2, word64 nw, list<word8> l, num d, mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires eval(t, e1) == Some(Val(Word(a)))
    requires eval(t, e2) == Some(Val(Word(nw)))
    requires nw == 8
    requires forall num k where k < 8 implies mem_load_byte(t.memory, t.memaddrs, t.be, a + to_word(k)) == Some(element(d + k, l))
    ensures  evaluate((DecCall(rt, One, "load_le", [e1, e2], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(load_le(fn (num k) => element(d + k, l), 0, to_num(nw)))),
                                               t with { clock = t.clock - 1 }))))
{
    by apply(call_load_le), simplify();
}

// ---- The machine's side of a byte call ----
theorem fetch_hostio(prog p, num pc)
    requires p.code_byte(8 * pc) == 65
    requires p.code_byte(8 * pc + 1) == 0
    requires p.code_byte(8 * pc + 2) == 0
    requires p.code_byte(8 * pc + 3) == 0
    ensures  fetch(p, pc) == Some(HostIo(to_num(imm_of_bytes(p.code_byte(8 * pc + 4), p.code_byte(8 * pc + 5), p.code_byte(8 * pc + 6),
                                                            p.code_byte(8 * pc + 7)))))
{
    have forall num k where pc * 8 + k == 8 * pc + k    by arith();
    by simplify(fetch, module_on, decode);
}

// Register 1's word is the only one of the sixteen at r + 8.
theorem reg1_eq(num i, word64 r)
    requires i < 16
    ensures  (r + shift_left(to_word(i), 3) == r + 8) == (i == 1) and (r + 8 == r + shift_left(to_word(i), 3)) == (i == 1)
{
    have 8 * i < power(2, 64)    by arith();
    by simplify(shift_left_is_times, to_word_times);
}

// The machine's step for a byte call, each refusal before the host runs.
theorem hostio_step(state s, prog p, num cap, floatops fo, hosts<'a> host, 'a w)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(HostIo(cap))
    ensures  step(fo, host, p, s, w) ==
                 if (not p.granted(cap)) (s with { fuel = s.fuel - 1, stat = Trapped(BadCap) }, w)
                 else if (not (to_num(s.regs(1)) + to_num(s.regs(2)) <= p.mem_size
                               and to_num(s.regs(3)) + to_num(s.regs(4)) <= p.mem_size))
                     (s with { fuel = s.fuel - 1, stat = Trapped(MemFault) }, w)
                 else if (not (to_num(s.regs(2)) <= p.io_cap and to_num(s.regs(4)) <= p.io_cap))
                     (s with { fuel = s.fuel - 1, stat = Trapped(IoTooLarge) }, w)
                 else
                     (let ((ret, out), w') = host.h_bytes(cap, s.regs(5), read_bytes(s.mem, to_num(s.regs(1)), to_num(s.regs(2))),
                                                          to_num(s.regs(4)), w) in
                      if (to_num(s.regs(4)) < length(out)) (s with { fuel = s.fuel - 1, stat = Trapped(HostFault) }, w')
                      else (goto(p, set_reg(set_reg(s.regs, 0, ret), 1, to_word(length(out))), write_bytes(s.mem, to_num(s.regs(3)), out),
                                 s with { fuel = s.fuel - 1 }, s.pc + 1), w'))
{
    by rewrite(step, step_cost_1, exec, in_bounds), split_pairs, simplify();
}

// A byte of the instance's memory, after the three stores of the header: they write only the scratch buffer.
theorem copy_in_at(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, word64 mb,
                     word64 xa, word64 xl, fn(num) -> word8 sm, num msz, num cap, num j)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires to_num(xa) + to_num(xl) <= msz
    requires j < to_num(xl)
    ensures  mem_load_byte(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be,
                           mb + xa + to_word(j)) == Some(sm(to_num(xa) + j))
{
    stores3_mlb(M, dm, be, sb, v1, v2, v3, mb + xa + to_word(j))    by strip, at(j', to_num(xa) + j), arith(addr_split);
    by at(to_num(xa) + j), arith(addr_split);
}

theorem copy_in(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, word64 mb,
                word64 xa, word64 xl, fn(num) -> word8 sm, num msz, num cap)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires to_num(xa) + to_num(xl) <= msz
    ensures  forall num j where j < to_num(xl) implies
                 mem_load_byte(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8), dm, be,
                               mb + xa + to_word(j)) == Some(sm(to_num(xa) + j))
{
    by strip, use(copy_in_at);
}

// The memory bytes the copy in reads are apart from the scratch bytes it writes, after the header.
theorem in_apart_at(word64 sb, word64 mb, word64 xa, num cap, num msz, num len, num j, num j')
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires len <= cap
    requires to_num(xa) + len <= msz
    requires j < len
    requires j' < len
    ensures  mb + xa + to_word(j) != sb + to_word(j') + 24
{
    have byte_align(sb + to_word(j' + 24)) != byte_align(mb + to_word(to_num(xa) + j))    by at(j' + 24, to_num(xa) + j), arith();
    by substitute(addr_const, addr_split), use();
}

theorem in_apart(word64 sb, word64 mb, word64 xa, num cap, num msz, num len)
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires len <= cap
    requires to_num(xa) + len <= msz
    ensures  forall num j, num j' where j < len and j' < len implies mb + xa + to_word(j) != sb + to_word(j') + 24
{
    by strip, use(in_apart_at);
}

// The answer bytes the copy out reads, from 16 on, are apart from the memory bytes it writes.
theorem out_apart_at(word64 ob, word64 mb, word64 ya, num cap, num msz, num len, num j, num j')
    requires forall num j, num j' where j < 16 + cap and j' < msz implies byte_align(ob + to_word(j)) != byte_align(mb + to_word(j'))
    requires len <= cap
    requires to_num(ya) + len <= msz
    requires j < len
    requires j' < len
    ensures  ob + to_word(j) + 16 != mb + ya + to_word(j')
{
    have byte_align(ob + to_word(j + 16)) != byte_align(mb + to_word(to_num(ya) + j'))    by at(j + 16, to_num(ya) + j'), arith();
    by substitute(addr_const, addr_split), use();
}

theorem out_apart(word64 ob, word64 mb, word64 ya, num cap, num msz, num len)
    requires forall num j, num j' where j < 16 + cap and j' < msz implies byte_align(ob + to_word(j)) != byte_align(mb + to_word(j'))
    requires len <= cap
    requires to_num(ya) + len <= msz
    ensures  forall num j, num j' where j < len and j' < len implies ob + to_word(j) + 16 != mb + ya + to_word(j')
{
    by strip, use(out_apart_at);
}

// A byte of the instance's memory, after everything before the copy out.
theorem chain_mem_at(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, fn(num) -> word8 bs,
                  num n, word64 ob, num l, list<word8> bs', word64 mb, fn(num) -> word8 sm, num msz, num cap, num i)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires forall num j, num j' where j < 16 + cap and j' < msz implies byte_align(ob + to_word(j)) != byte_align(mb + to_word(j'))
    requires n <= cap
    requires l <= 16 + cap
    requires length(bs') == l
    requires i < msz
    ensures  mem_load_byte(write_bytearray(ob, bs', bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8),
                                                                          dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n),
                                                                 dm, be, ob, K(0), l), dm, be), dm, be, mb + to_word(i)) == Some(sm(i))
{
    have forall num j where j < 24 + cap implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(i))    by strip, at(j, i), simplify();
    have forall num j where j < 16 + cap implies byte_align(ob + to_word(j)) != byte_align(mb + to_word(i))    by strip, at(j, i), simplify();
    chain_mlb(M, dm, be, sb, v1, v2, v3, bs, n, ob, l, bs', cap, mb + to_word(i))    by simplify();
    by at(i), simplify();
}

theorem chain_mem(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 v1, word64 v2, word64 v3, fn(num) -> word8 bs,
                  num n, word64 ob, num l, list<word8> bs', word64 mb, fn(num) -> word8 sm, num msz, num cap)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires forall num j, num j' where j < 16 + cap and j' < msz implies byte_align(ob + to_word(j)) != byte_align(mb + to_word(j'))
    requires n <= cap
    requires l <= 16 + cap
    requires length(bs') == l
    ensures  forall num j where j < msz implies
                 mem_load_byte(write_bytearray(ob, bs', bytes_st(bytes_st(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8),
                                                                              dm, be, sb + 16, v3, 0, 8), dm, be, sb + 24, bs, n),
                                                                     dm, be, ob, K(0), l), dm, be), dm, be, mb + to_word(j)) == Some(sm(j))
{
    by strip, apply(chain_mem_at), simplify(), with cap, with msz, simplify();
}

// ---- The byte call, from its first store to its return ----
//
// Everything opcode 65 does once its checks have passed is one piece of vm_step's body, hostio_seg, which the theory script
// defines as the original does. Its proof is over abstract locals and memory, so it is done once rather than in every case of
// the step. hostio_seg_run says it with the memory first, which is the witness the proof gives; hostio_seg_correct is the
// original's statement.
theorem hostio_seg_run(state<64, 'a> t, word64 k, word64 pc, word64 imm, word64 xa, word64 xl, word64 ya, word64 yl, word64 x5, word64 sb, word64 ob,
                      word64 mb, num msz, num cap, fn(num) -> word8 sm, word64 r, word64 clen)
    requires core_in(t.code)
    requires map_lookup(t.locals, "k") == Some(Val(Word(k)))
    requires map_lookup(t.locals, "pc") == Some(Val(Word(pc)))
    requires map_lookup(t.locals, "imm") == Some(Val(Word(imm)))
    requires map_lookup(t.locals, "xa") == Some(Val(Word(xa)))
    requires map_lookup(t.locals, "xl") == Some(Val(Word(xl)))
    requires map_lookup(t.locals, "ya") == Some(Val(Word(ya)))
    requires map_lookup(t.locals, "yl") == Some(Val(Word(yl)))
    requires map_lookup(t.locals, "x5") == Some(Val(Word(x5)))
    requires map_lookup(t.locals, "sb") == Some(Val(Word(sb)))
    requires map_lookup(t.locals, "ob") == Some(Val(Word(ob)))
    requires map_lookup(t.locals, "m") == Some(Val(Word(mb)))
    requires map_lookup(t.locals, "z1") == None
    requires map_lookup(t.locals, "z2") == None
    requires map_lookup(t.locals, "z3") == None
    requires map_lookup(t.locals, "z4") == None
    requires map_lookup(t.locals, "z5") == None
    requires map_lookup(t.locals, "z6") == None
    requires map_lookup(t.locals, "ret") == None
    requires map_lookup(t.locals, "len") == None
    requires map_lookup(t.locals, "r") == None
    requires map_lookup(t.locals, "z") == None
    requires host_ok(t.ffi.oracle)
    requires to_num(xa) + to_num(xl) <= msz
    requires to_num(ya) + to_num(yl) <= msz
    requires to_num(xl) <= cap
    requires to_num(yl) <= cap
    requires cap < power(2, 32)
    requires msz < power(2, 64)
    requires 25 + 3 * cap <= t.clock
    requires forall num j where j < 24 + cap implies mem_load_byte(t.memory, t.memaddrs, t.be, sb + to_word(j)) != None
    requires forall num j where j < 16 + cap implies mem_load_byte(t.memory, t.memaddrs, t.be, ob + to_word(j)) != None
    requires forall num j where j < msz implies mem_load_byte(t.memory, t.memaddrs, t.be, mb + to_word(j)) == Some(sm(j))
    requires forall num j, num j' where j < 24 + cap and j' < 16 + cap implies sb + to_word(j) != ob + to_word(j')
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires forall num j, num j' where j < 16 + cap and j' < msz implies byte_align(ob + to_word(j)) != byte_align(mb + to_word(j'))
    requires every(fn (word64 x) => x in t.memaddrs
                       and (fn (word64 x) => (forall num j where j < 24 + cap implies byte_align(sb + to_word(j)) != x)
                                and (forall num j where j < 16 + cap implies byte_align(ob + to_word(j)) != x)
                                and (forall num j where j < msz implies byte_align(mb + to_word(j)) != x))(x),
                   [k, k + 16, k + 32, k + 64, r, r + 8])
    requires t.memory(k + 32) == Word(r)
    requires t.memory(k + 64) == Word(clen)
    requires r != k + 64
    requires r + 8 != k + 64
    ensures  exists fn(word64) -> word_lab<64> M5, num ck, ffi_state<'a> st', list<word8> bs' where
                 call_FFI(t.ffi, ffi.ExtCall("hostio"), append(append(append(le8(imm), le8(x5)), le8(yl)),
                                                genlist(fn (num j) => sm(to_num(xa) + j), to_num(xl))),
                          replicate(16 + to_num(yl), 0)) == FFI_return(st', bs')
                 and length(bs') == 16 + to_num(yl)
                 and evaluate((hostio_seg, t)) ==
                     (Some(panSem.Return(Val(Word(0)))),
                      t with { locals = empty_map, clock = ck, ffi = st',
                               memory = if (to_num(yl) < to_num(load_le(fn (num i) => element(i, bs'), 8, 8))) update(k + 16, Word(9), M5)
                                        else goto_mem(k, pc + 1, clen, update(r + 8, Word(load_le(fn (num i) => element(i, bs'), 8, 8)),
                                                                              update(r, Word(load_le(fn (num i) => element(i, bs'), 0, 8)), M5))) })
                 and t.clock <= ck + 25 + 3 * cap and ck <= t.clock
                 and (forall word64 x where (fn (word64 x) => (forall num j where j < 24 + cap implies byte_align(sb + to_word(j)) != x)
                                                 and (forall num j where j < 16 + cap implies byte_align(ob + to_word(j)) != x)
                                                 and (forall num j where j < msz implies byte_align(mb + to_word(j)) != x))(x)
                          implies M5(x) == t.memory(x))
                 and (forall word64 u where (mem_load_byte(M5, t.memaddrs, t.be, u) == None) == (mem_load_byte(t.memory, t.memaddrs, t.be, u) == None))
                 and (forall num j where j < msz implies mem_load_byte(M5, t.memaddrs, t.be, mb + to_word(j)) ==
                          Some(if (to_num(yl) < to_num(load_le(fn (num i) => element(i, bs'), 8, 8))) sm(j)
                               else write_bytes(sm, to_num(ya), genlist(fn (num i) => element(16 + i, bs'), to_num(load_le(fn (num i) => element(i, bs'), 8, 8))), j)))
{
    // The lengths are small, so the VM's sums of them do not wrap.
    have to_num(yl) < power(2, 32) and to_num(xl) < power(2, 32)    by arith();
    have to_num(yl + 16) == 16 + to_num(yl) and to_num(16 + yl) == 16 + to_num(yl) and to_num(xl + 24) == 24 + to_num(xl)
             and to_num(24 + xl) == 24 + to_num(xl)
        by simplify(w2n_add_small);
    // The three stores write the header, readable.
    have forall num i where i < 8 implies mem_load_byte(t.memory, t.memaddrs, t.be, sb + to_word(i)) != None    by arith();
    have forall num i where i < 8 implies mem_load_byte(t.memory, t.memaddrs, t.be, sb + to_word(i) + 8) != None
        by strip, at(i + 8), arith(addr_const);
    have forall num i where i < 8 implies mem_load_byte(t.memory, t.memaddrs, t.be, sb + to_word(i) + 16) != None
        by strip, at(i + 16), arith(addr_const);
    // The copy in: from the instance's memory, which the stores did not touch, to the scratch buffer after the header.
    let S3 = stores(stores(stores(t.memory, t.memaddrs, t.be, sb, imm, 0, 8), t.memaddrs, t.be, sb + 8, x5, 0, 8), t.memaddrs, t.be, sb + 16, yl, 0, 8);
    have forall num j where j < to_num(xl) implies mem_load_byte(t.memory, t.memaddrs, t.be, sb + to_word(j) + 24) != None
        by strip, at(j + 24), arith(addr_const);
    in_apart(sb, mb, xa, cap, msz, to_num(xl))    by arith();
    copy_in(t.memory, t.memaddrs, t.be, sb, imm, x5, yl, mb, xa, xl, sm, msz, cap)    by arith();
    // The zeroing of the answer buffer, then the foreign call, given exactly the bytes host_io_args names.
    have forall num j where j < 16 + to_num(yl) implies mem_load_byte(t.memory, t.memaddrs, t.be, ob + to_word(j)) != None    by arith();
    let MZ = bytes_st(bytes_st(S3, t.memaddrs, t.be, sb + 24, fn (num j) => sm(j + to_num(xa)), to_num(xl)), t.memaddrs, t.be, ob, K(0),
                      to_num(yl) + 16);
    let conf = append(append(append(le8(imm), le8(x5)), le8(yl)), genlist(fn (num j) => sm(j + to_num(xa)), to_num(xl)));
    host_io_args(t.memory, t.memaddrs, t.be, sb, imm, x5, yl, fn (num j) => sm(j + to_num(xa)), to_num(xl), ob, to_num(yl) + 16, cap)
        by arith();
    have read_bytearray(sb, to_num(xl) + 24, mem_load_byte(MZ, t.memaddrs, t.be)) == Some(conf)
             and read_bytearray(ob, to_num(yl) + 16, mem_load_byte(MZ, t.memaddrs, t.be)) == Some(replicate(to_num(yl) + 16, 0))
        by simplify();
    host_ffi(t.ffi, "hostio", conf, replicate(to_num(yl) + 16, 0))    by simplify();
    have length(bs') == to_num(yl) + 16    by simplify();
    // The two words of the answer, read back from the answer buffer.
    let M4 = write_bytearray(ob, bs', MZ, t.memaddrs, t.be);
    have forall num i where i < to_num(yl) + 16 implies mem_load_byte(M4, t.memaddrs, t.be, ob + to_word(i)) == Some(element(i, bs'))
        by strip, apply(ans_bytes), simplify(), with cap, arith();
    have forall num i where i < 8 implies mem_load_byte(M4, t.memaddrs, t.be, ob + to_word(i)) == Some(element(0 + i, bs'))    by arith();
    have forall num i where i < 8 implies mem_load_byte(M4, t.memaddrs, t.be, ob + to_word(i) + 8) == Some(element(8 + i, bs'))
        by strip, at(i + 8), arith(addr_const);
    load_le_shift(8, fn (num i) => element(i, bs'), 8, 0);
    have load_le(fn (num k) => element(k + 8, bs'), 0, 8) == load_le(fn (num i) => element(i, bs'), 8, 8)    by simplify();
    have k in t.memaddrs and k + 16 in t.memaddrs and k + 32 in t.memaddrs and k + 64 in t.memaddrs and r in t.memaddrs
             and r + 8 in t.memaddrs
        by simplify();
    // What the memory before the copy out holds: as it was outside the scratch words, readable where it was, and the
    // instance's bytes unchanged.
    have to_num(yl) + 16 <= 16 + cap    by arith();
    have forall word64 x where (forall num j where j < cap + 24 implies byte_align(sb + to_word(j)) != x)
             and (forall num j where j < cap + 16 implies byte_align(ob + to_word(j)) != x)
             and (forall num j where j < msz implies byte_align(mb + to_word(j)) != x) implies M4(x) == t.memory(x)
        by strip, apply(chain_word), simplify(), with cap, arith();
    have forall word64 u where (mem_load_byte(M4, t.memaddrs, t.be, u) == None) == (mem_load_byte(t.memory, t.memaddrs, t.be, u) == None)
        by simplify(chain_readable);
    chain_mem(t.memory, t.memaddrs, t.be, sb, imm, x5, yl, fn (num j) => sm(j + to_num(xa)), to_num(xl), ob, to_num(yl) + 16, bs', mb, sm, msz, cap)
        by arith();
    if (to_num(yl) < to_num(load_le(fn (num i) => element(i, bs'), 8, 8))) {
        // The host answered with more bytes than the limit: status 9, and nothing else written.
        by with M4, run_hostio(hostio_seg, WORD_LO, state_component_equality, readable_stores, bytes_st_readable, mem_stores, flatten, mem_store);
    } else {
        // Otherwise the copy out, from the answer to the instance's memory, then r0 and r1 and the jump.
        have to_num(load_le(fn (num i) => element(i, bs'), 8, 8)) <= cap and to_num(ya) + to_num(load_le(fn (num i) => element(i, bs'), 8, 8)) <= msz    by arith();
        have forall num j where j < to_num(load_le(fn (num i) => element(i, bs'), 8, 8)) implies mem_load_byte(M4, t.memaddrs, t.be, mb + ya + to_word(j)) != None
            by strip, at(to_num(ya) + j), arith(addr_split);
        have forall num j where j < to_num(load_le(fn (num i) => element(i, bs'), 8, 8)) implies mem_load_byte(M4, t.memaddrs, t.be, ob + to_word(j) + 16) == Some(element(j + 16, bs'))
            by strip, at(j + 16), arith(addr_const);
        out_apart(ob, mb, ya, cap, msz, to_num(load_le(fn (num i) => element(i, bs'), 8, 8)))    by arith();
        let M5 = bytes_st(M4, t.memaddrs, t.be, mb + ya, fn (num j) => element(j + 16, bs'), to_num(load_le(fn (num i) => element(i, bs'), 8, 8)));
        have forall word64 x where (forall num j where j < cap + 24 implies byte_align(sb + to_word(j)) != x)
                 and (forall num j where j < cap + 16 implies byte_align(ob + to_word(j)) != x)
                 and (forall num j where j < msz implies byte_align(mb + to_word(j)) != x) implies M5(x) == M4(x)
            by strip, apply(bytes_st_word), strip, at(to_num(ya) + j), arith(addr_split);
        have forall word64 x where (forall num j where j < cap + 24 implies byte_align(sb + to_word(j)) != x)
                 and (forall num j where j < cap + 16 implies byte_align(ob + to_word(j)) != x)
                 and (forall num j where j < msz implies byte_align(mb + to_word(j)) != x) implies M5(x) == t.memory(x)
            by simplify();
        have M5(k + 32) == Word(r) and M5(k + 64) == Word(clen)    by simplify();
        have forall word64 u where (mem_load_byte(M5, t.memaddrs, t.be, u) == None) == (mem_load_byte(t.memory, t.memaddrs, t.be, u) == None)
            by simplify(bytes_st_readable);
        out_mem(M4, t.memaddrs, t.be, mb, sm, msz, ya, to_num(load_le(fn (num i) => element(i, bs'), 8, 8)), fn (num j) => element(j + 16, bs'))    by arith();
        by with M5, run_hostio(hostio_seg, WORD_LO, state_component_equality, readable_stores, bytes_st_readable, mem_stores, flatten, mem_store, update, mem_load);
    }
}

theorem hostio_seg_correct(state<64, 'a> t, word64 k, word64 pc, word64 imm, word64 xa, word64 xl, word64 ya, word64 yl, word64 x5, word64 sb, word64 ob,
                      word64 mb, num msz, num cap, fn(num) -> word8 sm, word64 r, word64 clen)
    requires core_in(t.code)
    requires map_lookup(t.locals, "k") == Some(Val(Word(k)))
    requires map_lookup(t.locals, "pc") == Some(Val(Word(pc)))
    requires map_lookup(t.locals, "imm") == Some(Val(Word(imm)))
    requires map_lookup(t.locals, "xa") == Some(Val(Word(xa)))
    requires map_lookup(t.locals, "xl") == Some(Val(Word(xl)))
    requires map_lookup(t.locals, "ya") == Some(Val(Word(ya)))
    requires map_lookup(t.locals, "yl") == Some(Val(Word(yl)))
    requires map_lookup(t.locals, "x5") == Some(Val(Word(x5)))
    requires map_lookup(t.locals, "sb") == Some(Val(Word(sb)))
    requires map_lookup(t.locals, "ob") == Some(Val(Word(ob)))
    requires map_lookup(t.locals, "m") == Some(Val(Word(mb)))
    requires map_lookup(t.locals, "z1") == None
    requires map_lookup(t.locals, "z2") == None
    requires map_lookup(t.locals, "z3") == None
    requires map_lookup(t.locals, "z4") == None
    requires map_lookup(t.locals, "z5") == None
    requires map_lookup(t.locals, "z6") == None
    requires map_lookup(t.locals, "ret") == None
    requires map_lookup(t.locals, "len") == None
    requires map_lookup(t.locals, "r") == None
    requires map_lookup(t.locals, "z") == None
    requires host_ok(t.ffi.oracle)
    requires to_num(xa) + to_num(xl) <= msz
    requires to_num(ya) + to_num(yl) <= msz
    requires to_num(xl) <= cap
    requires to_num(yl) <= cap
    requires cap < power(2, 32)
    requires msz < power(2, 64)
    requires 25 + 3 * cap <= t.clock
    requires forall num j where j < 24 + cap implies mem_load_byte(t.memory, t.memaddrs, t.be, sb + to_word(j)) != None
    requires forall num j where j < 16 + cap implies mem_load_byte(t.memory, t.memaddrs, t.be, ob + to_word(j)) != None
    requires forall num j where j < msz implies mem_load_byte(t.memory, t.memaddrs, t.be, mb + to_word(j)) == Some(sm(j))
    requires forall num j, num j' where j < 24 + cap and j' < 16 + cap implies sb + to_word(j) != ob + to_word(j')
    requires forall num j, num j' where j < 24 + cap and j' < msz implies byte_align(sb + to_word(j)) != byte_align(mb + to_word(j'))
    requires forall num j, num j' where j < 16 + cap and j' < msz implies byte_align(ob + to_word(j)) != byte_align(mb + to_word(j'))
    requires every(fn (word64 x) => x in t.memaddrs
                       and (fn (word64 x) => (forall num j where j < 24 + cap implies byte_align(sb + to_word(j)) != x)
                                and (forall num j where j < 16 + cap implies byte_align(ob + to_word(j)) != x)
                                and (forall num j where j < msz implies byte_align(mb + to_word(j)) != x))(x),
                   [k, k + 16, k + 32, k + 64, r, r + 8])
    requires t.memory(k + 32) == Word(r)
    requires t.memory(k + 64) == Word(clen)
    requires r != k + 64
    requires r + 8 != k + 64
    ensures  exists num ck, fn(word64) -> word_lab<64> M5, ffi_state<'a> st', list<word8> bs' where
                 call_FFI(t.ffi, ffi.ExtCall("hostio"), append(append(append(le8(imm), le8(x5)), le8(yl)),
                                                genlist(fn (num j) => sm(to_num(xa) + j), to_num(xl))),
                          replicate(16 + to_num(yl), 0)) == FFI_return(st', bs')
                 and length(bs') == 16 + to_num(yl)
                 and evaluate((hostio_seg, t)) ==
                     (Some(panSem.Return(Val(Word(0)))),
                      t with { locals = empty_map, clock = ck, ffi = st',
                               memory = if (to_num(yl) < to_num(load_le(fn (num i) => element(i, bs'), 8, 8))) update(k + 16, Word(9), M5)
                                        else goto_mem(k, pc + 1, clen, update(r + 8, Word(load_le(fn (num i) => element(i, bs'), 8, 8)),
                                                                              update(r, Word(load_le(fn (num i) => element(i, bs'), 0, 8)), M5))) })
                 and t.clock <= ck + 25 + 3 * cap and ck <= t.clock
                 and (forall word64 x where (fn (word64 x) => (forall num j where j < 24 + cap implies byte_align(sb + to_word(j)) != x)
                                                 and (forall num j where j < 16 + cap implies byte_align(ob + to_word(j)) != x)
                                                 and (forall num j where j < msz implies byte_align(mb + to_word(j)) != x))(x)
                          implies M5(x) == t.memory(x))
                 and (forall word64 u where (mem_load_byte(M5, t.memaddrs, t.be, u) == None) == (mem_load_byte(t.memory, t.memaddrs, t.be, u) == None))
                 and (forall num j where j < msz implies mem_load_byte(M5, t.memaddrs, t.be, mb + to_word(j)) ==
                          Some(if (to_num(yl) < to_num(load_le(fn (num i) => element(i, bs'), 8, 8))) sm(j)
                               else write_bytes(sm, to_num(ya), genlist(fn (num i) => element(16 + i, bs'), to_num(load_le(fn (num i) => element(i, bs'), 8, 8))), j)))
{
    hostio_seg_run(t, k, pc, imm, xa, xl, ya, yl, x5, sb, ob, mb, msz, cap, sm, r, clen);
    by with ck, with M5, with st', with bs', simplify();
}
