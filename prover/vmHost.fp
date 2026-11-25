// What the host calls need beyond vmStep: calling has_cap, copy and zero from vm_step, the byte arrays a foreign call reads and
// writes, and the foreign call itself, which under host_ok always returns. This is hol/vm/vmHostScript.sml, written in the
// surface language. Every statement here elaborates to the same HOL term as the original's: vmHostFpCheckScript.sml compares
// them.
import panSem, panLang, vmProg, machine, arith, helpers, calls, hostFuns, vmStepFp, finite_map, mlstring, ffi, alignment, misc,
       list, alist, combin, words;

// ---- Calls ----
//
// Each function vm_step calls is in the table, with its parameters and its body: the table holds core_code's entries.
theorem lookup_has_cap(fmap<mlstring, (list<(mlstring, shape)>, prog<64>, shape)> c)
    requires core_in(c)
    ensures  forall word64 a0, word64 a1, word64 a2 where
                 lookup_code(c, "has_cap", [Val(Word(a0)), Val(Word(a1)), Val(Word(a2))]) ==
                 Some((has_cap_body, map_update(map_update(map_update(empty_map, ("t", Val(Word(a0)))), ("n", Val(Word(a1)))),
                                                ("cap", Val(Word(a2)))), One))
{
    have ALOOKUP(core_code, "has_cap") == Some(([("t", One), ("n", One), ("cap", One)], has_cap_body, One))
        by simplify(core_code);
    have map_lookup(c, "has_cap") == Some(([("t", One), ("n", One), ("cap", One)], has_cap_body, One))
        by forward(core_flookup), simplify();
    by simplify(lookup_code, FUPDATE_LIST_THM, shape_of);
}

theorem lookup_copy(fmap<mlstring, (list<(mlstring, shape)>, prog<64>, shape)> c)
    requires core_in(c)
    ensures  forall word64 a0, word64 a1, word64 a2 where
                 lookup_code(c, "copy", [Val(Word(a0)), Val(Word(a1)), Val(Word(a2))]) ==
                 Some((copy_body, map_update(map_update(map_update(empty_map, ("dst", Val(Word(a0)))), ("src", Val(Word(a1)))),
                                             ("n", Val(Word(a2)))), One))
{
    have ALOOKUP(core_code, "copy") == Some(([("dst", One), ("src", One), ("n", One)], copy_body, One))
        by simplify(core_code);
    have map_lookup(c, "copy") == Some(([("dst", One), ("src", One), ("n", One)], copy_body, One))
        by forward(core_flookup), simplify();
    by simplify(lookup_code, FUPDATE_LIST_THM, shape_of);
}

theorem lookup_zero(fmap<mlstring, (list<(mlstring, shape)>, prog<64>, shape)> c)
    requires core_in(c)
    ensures  forall word64 a0, word64 a1 where
                 lookup_code(c, "zero", [Val(Word(a0)), Val(Word(a1))]) ==
                 Some((zero_body, map_update(map_update(empty_map, ("dst", Val(Word(a0)))), ("n", Val(Word(a1)))), One))
{
    have ALOOKUP(core_code, "zero") == Some(([("dst", One), ("n", One)], zero_body, One))
        by simplify(core_code);
    have map_lookup(c, "zero") == Some(([("dst", One), ("n", One)], zero_body, One))
        by forward(core_flookup), simplify();
    by simplify(lookup_code, FUPDATE_LIST_THM, shape_of);
}

// A state with its own locals put back is the state.
theorem locals_same(state<'a, 'b> t, fn(word<'a>) -> word_lab<'a> m, num c)
    ensures  t with { locals = t.locals, memory = m, clock = c } == t with { memory = m, clock = c }
         and t with { locals = t.locals, clock = c } == t with { clock = c }
{
    by simplify(state_component_equality);
}

// has_cap takes a tick for each entry of the table, and one for the call.
theorem call_has_cap(state<64, 'a> t, list<word64> caps, exp<64> e1, word64 tb, exp<64> e2, exp<64> e3, word64 cap, mlstring rt,
                     prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires length(caps) <= t.clock - 1
    requires length(caps) < power(2, 64)
    requires eval(t, e1) == Some(Val(Word(tb)))
    requires eval(t, e2) == Some(Val(Word(to_word(length(caps)))))
    requires eval(t, e3) == Some(Val(Word(cap)))
    requires forall num j where j < length(caps) implies tb + shift_left(to_word(j), 3) in t.memaddrs
                 and t.memory(tb + shift_left(to_word(j), 3)) == Word(element(j, caps))
    ensures  evaluate((DecCall(rt, One, "has_cap", [e1, e2, e3], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(if (cap in caps) 1 else 0)), t with { clock = t.clock - 1 - length(caps) }))))
{
    // has_cap's body, run on the call's state with its three arguments as locals, says whether cap is in the table.
    let s1 = dec_clock(t) with { locals = map_update(map_update(map_update(empty_map, ("t", Val(Word(tb)))),
                                                                ("n", Val(Word(to_word(length(caps)))))), ("cap", Val(Word(cap)))) };
    have evaluate((has_cap_body, s1)) == (Some(panSem.Return(Val(Word(if (cap in caps) 1 else 0)))),
                                          s1 with { locals = empty_map, clock = s1.clock - length(caps) })
        by apply(has_cap_correct), simplify(dec_clock), with tb, simplify();
    lookup_has_cap(t.code);
    // The call evaluates its arguments, finds has_cap in the table, runs its body, and gives back the caller's locals.
    by simplify(evaluate, shape_of, dec_clock, locals_same);
}

// copy and zero take a tick for each byte, and one for the call, and leave memory as bytes_st says.
theorem call_zero(state<64, 'a> t, num n, exp<64> e1, word64 dst, exp<64> e2, mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires n <= t.clock - 1
    requires n < power(2, 64)
    requires eval(t, e1) == Some(Val(Word(dst)))
    requires eval(t, e2) == Some(Val(Word(to_word(n))))
    requires forall num j where j < n implies mem_load_byte(t.memory, t.memaddrs, t.be, dst + to_word(j)) != None
    ensures  evaluate((DecCall(rt, One, "zero", [e1, e2], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(0)),
                                               t with { clock = t.clock - 1 - n,
                                                        memory = bytes_st(t.memory, t.memaddrs, t.be, dst, K(0), n) }))))
{
    let s1 = dec_clock(t) with { locals = map_update(map_update(empty_map, ("dst", Val(Word(dst)))), ("n", Val(Word(to_word(n))))) };
    have evaluate((zero_body, s1)) == (Some(panSem.Return(Val(Word(0)))),
                                       s1 with { locals = empty_map, clock = s1.clock - n,
                                                 memory = bytes_st(s1.memory, s1.memaddrs, s1.be, dst, K(0), n) })
        by apply(zero_correct), simplify(dec_clock);
    lookup_zero(t.code);
    by simplify(evaluate, shape_of, dec_clock, locals_same);
}

theorem call_copy(state<64, 'a> t, num n, exp<64> e1, word64 dst, exp<64> e2, word64 src, exp<64> e3, fn(num) -> word8 bs,
                  mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires n <= t.clock - 1
    requires n < power(2, 64)
    requires eval(t, e1) == Some(Val(Word(dst)))
    requires eval(t, e2) == Some(Val(Word(src)))
    requires eval(t, e3) == Some(Val(Word(to_word(n))))
    requires forall num j where j < n implies mem_load_byte(t.memory, t.memaddrs, t.be, dst + to_word(j)) != None
    requires forall num j where j < n implies mem_load_byte(t.memory, t.memaddrs, t.be, src + to_word(j)) == Some(bs(j))
    requires forall num j, num j' where j < n and j' < n implies src + to_word(j) != dst + to_word(j')
    ensures  evaluate((DecCall(rt, One, "copy", [e1, e2, e3], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(0)),
                                               t with { clock = t.clock - 1 - n,
                                                        memory = bytes_st(t.memory, t.memaddrs, t.be, dst, bs, n) }))))
{
    let s1 = dec_clock(t) with { locals = map_update(map_update(map_update(empty_map, ("dst", Val(Word(dst)))), ("src", Val(Word(src)))),
                                                     ("n", Val(Word(to_word(n))))) };
    have evaluate((copy_body, s1)) == (Some(panSem.Return(Val(Word(0)))),
                                       s1 with { locals = empty_map, clock = s1.clock - n,
                                                 memory = bytes_st(s1.memory, s1.memaddrs, s1.be, dst, bs, n) })
        by apply(copy_correct), simplify(dec_clock), with src, simplify();
    lookup_copy(t.code);
    by simplify(evaluate, shape_of, dec_clock, locals_same);
}

// ---- Byte arrays ----
//
// The byte after a + 1 + i is a + (i + 1).
theorem addr_suc(word<'a> a, num i)
    ensures  a + 1 + to_word(i) == a + to_word(i + 1)
{
    by substitute(word_plus_assoc, to_word_plus), arith();
}

theorem read_bytearray_bytes(num n, word<'a> a, fn(num) -> word8 f, fn(word<'a>) -> word_lab<'a> M, set<word<'a>> dm, bool be)
    requires forall num i where i < n implies mem_load_byte(M, dm, be, a + to_word(i)) == Some(f(i))
    decreases n
    ensures  read_bytearray(a, n, mem_load_byte(M, dm, be)) == Some(genlist(f, n))
{
    match (n) {
        0 => { by simplify(read_bytearray); }
        k + 1 => {
            // The first byte is f(0); the rest, from a + 1, is the hypothesis for k, of f one along.
            have mem_load_byte(M, dm, be, a) == Some(f(0))    by at(0), simplify();
            read_bytearray_bytes(k, a + 1, fn (num i) => f(i + 1), M, dm, be)
                by strip, at(i + 1), simplify(addr_suc);
            by simplify(read_bytearray, GENLIST_CONS, o_DEF, add_one);
        }
    }
}

// A byte store succeeds where a byte can be read, and then never changes which bytes can be read; it changes the byte stored and
// only the word holding it.
theorem store_byte_ok(fn(word64) -> word_lab<64> m, set<word64> dm, bool be, word64 w, word8 b)
    requires mem_load_byte(m, dm, be, w) != None
    ensures  mem_store_byte(m, dm, be, w, b) == Some(st_byte(m, dm, be, w, b))
{
    by simplify(st_byte, mem_load_byte, mem_store_byte), split_cases, simplify();
}

theorem readable_st_byte(fn(word64) -> word_lab<64> m, set<word64> dm, bool be, word64 w, word8 b, word64 u)
    ensures  (mem_load_byte(st_byte(m, dm, be, w, b), dm, be, u) == None) == (mem_load_byte(m, dm, be, u) == None)
{
    by simplify(mem_load_byte), split_cases, simplify();
}

theorem load_st_byte(fn(word64) -> word_lab<64> m, set<word64> dm, bool be, word64 w, word8 b, word64 u)
    requires mem_load_byte(m, dm, be, w) != None
    ensures  mem_load_byte(st_byte(m, dm, be, w, b), dm, be, u) == if (u == w) Some(b) else mem_load_byte(m, dm, be, u)
{
    by simplify(st_byte, mem_load_byte, mem_store_byte), split_cases,
       simplify(update, good_dimindex, good_dimindex_get_byte_set_byte), split_cases,
       simplify(get_byte_set_byte_diff, good_dimindex);
}

theorem word_st_byte(fn(word64) -> word_lab<64> m, set<word64> dm, bool be, word64 w, word8 b, word64 x)
    requires byte_align(w) != x
    ensures  st_byte(m, dm, be, w, b, x) == m(x)
{
    by simplify(st_byte, mem_store_byte), split_cases, simplify(update);
}

// write_bytearray stores the last byte first: the first byte is stored into what the rest leaves, if a is readable there;
// if not, the memory is as it was.
theorem write_bytearray_cons(word64 a, word8 b, list<word8> rest, fn(word64) -> word_lab<64> m, set<word64> dm, bool be)
    ensures  write_bytearray(a, cons(b, rest), m, dm, be) ==
                 if (mem_load_byte(write_bytearray(a + 1, rest, m, dm, be), dm, be, a) == None) m
                 else st_byte(write_bytearray(a + 1, rest, m, dm, be), dm, be, a, b)
{
    by simplify(write_bytearray, st_byte, mem_load_byte, mem_store_byte), split_cases, simplify();
}

// It never changes which bytes are readable. This and the lemmas below are proved by induction on the number of bytes, then
// said of every list.
theorem write_bytearray_readable_n(num n, list<word8> bs, word64 a, word64 u, fn(word64) -> word_lab<64> m, set<word64> dm,
                                   bool be)
    requires length(bs) == n
    decreases n
    ensures  (mem_load_byte(write_bytearray(a, bs, m, dm, be), dm, be, u) == None) == (mem_load_byte(m, dm, be, u) == None)
{
    match (n) {
        0 => { by simplify(write_bytearray); }
        k + 1 => {
            match (bs) {
                NIL => { by simplify(); }
                CONS(b, rest) => {
                    write_bytearray_readable_n(k, rest, a + 1, u, m, dm, be)    by simplify();
                    by rewrite(write_bytearray_cons, readable_st_byte);
                }
            }
        }
    }
}

theorem write_bytearray_readable(list<word8> bs, word64 a, word64 u, fn(word64) -> word_lab<64> m, set<word64> dm, bool be)
    ensures  (mem_load_byte(write_bytearray(a, bs, m, dm, be), dm, be, u) == None) == (mem_load_byte(m, dm, be, u) == None)
{
    write_bytearray_readable_n(length(bs), bs, a, u, m, dm, be);
}

// A word holding none of the bytes written is as it was.
theorem write_bytearray_word_n(num n, list<word8> bs, word64 a, word64 x, fn(word64) -> word_lab<64> m, set<word64> dm, bool be)
    requires length(bs) == n
    requires forall num i where i < length(bs) implies byte_align(a + to_word(i)) != x
    decreases n
    ensures  write_bytearray(a, bs, m, dm, be, x) == m(x)
{
    match (n) {
        0 => { by simplify(write_bytearray); }
        k + 1 => {
            match (bs) {
                NIL => { by simplify(); }
                CONS(b, rest) => {
                    // The rest, from a + 1, leaves x as it was, and the first byte goes into a's word, which is not x.
                    have forall num i where i < length(rest) implies byte_align(a + 1 + to_word(i)) != x
                        by strip, at(i + 1), simplify(addr_suc);
                    write_bytearray_word_n(k, rest, a + 1, x, m, dm, be)    by simplify();
                    have byte_align(a) != x    by at(0), simplify();
                    by rewrite(write_bytearray_cons, word_st_byte);
                }
            }
        }
    }
}

theorem write_bytearray_word(list<word8> bs, word64 a, word64 x, fn(word64) -> word_lab<64> m, set<word64> dm, bool be)
    requires forall num i where i < length(bs) implies byte_align(a + to_word(i)) != x
    ensures  write_bytearray(a, bs, m, dm, be, x) == m(x)
{
    write_bytearray_word_n(length(bs), bs, a, x, m, dm, be);
}

// A readable byte that is none of the bytes written reads as it did.
theorem write_bytearray_other_n(num n, list<word8> bs, word64 a, word64 u, fn(word64) -> word_lab<64> m, set<word64> dm,
                                bool be)
    requires length(bs) == n
    requires forall num i where i < length(bs) implies mem_load_byte(m, dm, be, a + to_word(i)) != None
    requires forall num i where i < length(bs) implies u != a + to_word(i)
    decreases n
    ensures  mem_load_byte(write_bytearray(a, bs, m, dm, be), dm, be, u) == mem_load_byte(m, dm, be, u)
{
    match (n) {
        0 => { by simplify(write_bytearray); }
        k + 1 => {
            match (bs) {
                NIL => { by simplify(); }
                CONS(b, rest) => {
                    // The rest, from a + 1, leaves u as it was; the first byte is stored at a, readable after the rest, and
                    // not u.
                    have forall num i where i < length(rest) implies mem_load_byte(m, dm, be, a + 1 + to_word(i)) != None
                        by strip, at(i + 1), simplify(addr_suc);
                    have forall num i where i < length(rest) implies u != a + 1 + to_word(i)
                        by strip, at(i + 1), simplify(addr_suc);
                    write_bytearray_other_n(k, rest, a + 1, u, m, dm, be)    by simplify();
                    have mem_load_byte(m, dm, be, a) != None and u != a    by at(0), simplify();
                    have mem_load_byte(write_bytearray(a + 1, rest, m, dm, be), dm, be, a) != None
                        by simplify(write_bytearray_readable);
                    load_st_byte(write_bytearray(a + 1, rest, m, dm, be), dm, be, a, b, u);
                    by simplify(write_bytearray_cons);
                }
            }
        }
    }
}

theorem write_bytearray_other(list<word8> bs, word64 a, word64 u, fn(word64) -> word_lab<64> m, set<word64> dm, bool be)
    requires forall num i where i < length(bs) implies mem_load_byte(m, dm, be, a + to_word(i)) != None
    requires forall num i where i < length(bs) implies u != a + to_word(i)
    ensures  mem_load_byte(write_bytearray(a, bs, m, dm, be), dm, be, u) == mem_load_byte(m, dm, be, u)
{
    write_bytearray_other_n(length(bs), bs, a, u, m, dm, be);
}

// The bytes written read as the list.
theorem write_bytearray_inside_n(num n, list<word8> bs, word64 a, num i, fn(word64) -> word_lab<64> m, set<word64> dm, bool be)
    requires length(bs) == n
    requires length(bs) < power(2, 64)
    requires forall num i where i < length(bs) implies mem_load_byte(m, dm, be, a + to_word(i)) != None
    requires i < length(bs)
    decreases n
    ensures  mem_load_byte(write_bytearray(a, bs, m, dm, be), dm, be, a + to_word(i)) == Some(element(i, bs))
{
    match (n) {
        0 => { by simplify(); }
        k + 1 => {
            match (bs) {
                NIL => { by simplify(); }
                CONS(b, rest) => {
                    // The first byte, at a, is b; byte j + 1, at a + 1 + j, is the rest's byte j.
                    have forall num i where i < length(rest) implies mem_load_byte(m, dm, be, a + 1 + to_word(i)) != None
                        by strip, at(i + 1), simplify(addr_suc);
                    have mem_load_byte(m, dm, be, a) != None    by at(0), simplify();
                    have mem_load_byte(write_bytearray(a + 1, rest, m, dm, be), dm, be, a) != None
                        by simplify(write_bytearray_readable);
                    load_st_byte(write_bytearray(a + 1, rest, m, dm, be), dm, be, a, b, a + to_word(i));
                    if (i == 0) {
                        by simplify(write_bytearray_cons);
                    } else {
                        write_bytearray_inside_n(k, rest, a + 1, i - 1, m, dm, be)    by arith();
                        have a + 1 + to_word(i - 1) == a + to_word(i)    by simplify(addr_suc);
                        have a + to_word(i) != a    by arith();
                        have element(i, cons(b, rest)) == element(i - 1, rest)    by cases(i), simplify();
                        by simplify(write_bytearray_cons);
                    }
                }
            }
        }
    }
}

theorem write_bytearray_inside(list<word8> bs, word64 a, num i, fn(word64) -> word_lab<64> m, set<word64> dm, bool be)
    requires length(bs) < power(2, 64)
    requires forall num i where i < length(bs) implies mem_load_byte(m, dm, be, a + to_word(i)) != None
    requires i < length(bs)
    ensures  mem_load_byte(write_bytearray(a, bs, m, dm, be), dm, be, a + to_word(i)) == Some(element(i, bs))
{
    write_bytearray_inside_n(length(bs), bs, a, i, m, dm, be);
}

// ---- The foreign call ----
//
// Under host_ok, @host and @hostio return, with as many bytes as they were given, and leave the oracle as it was.
theorem host_ffi(ffi_state<'a> st, mlstring nm, list<word8> conf, list<word8> buf)
    requires host_ok(st.oracle)
    requires nm == "host" or nm == "hostio"
    ensures  exists ffi_state<'a> st', list<word8> bs' where call_FFI(st, ffi.ExtCall(nm), conf, buf) == FFI_return(st', bs')
                 and length(bs') == length(buf) and st'.oracle == st.oracle
{
    // host_ok says the oracle answers nm, with as many bytes as it was given.
    have exists 'a f', list<word8> bs' where st.oracle(ffi.ExtCall(nm), st.ffi_state, conf, buf) == Oracle_return(f', bs')
             and length(bs') == length(buf)
        by simplify(host_ok), at(nm, st.ffi_state, conf, buf), use();
    have nm != ""    by simplify();
    // So the call returns those bytes, and only the FFI's own state moves on.
    by simplify(call_FFI);
}

// Under host_ok a call to @host or @hostio always returns: the buffer gets the oracle's answer, the FFI state moves on, and
// the oracle, so host_ok, is unchanged.
theorem ext_call(state<'a, 'b> t, exp<'a> e1, word<'a> a1, exp<'a> e2, word<'a> l1, exp<'a> e3, word<'a> a2, exp<'a> e4,
                 word<'a> l2, list<word8> conf, list<word8> buf, mlstring nm)
    requires eval(t, e1) == Some(Val(Word(a1)))
    requires eval(t, e2) == Some(Val(Word(l1)))
    requires eval(t, e3) == Some(Val(Word(a2)))
    requires eval(t, e4) == Some(Val(Word(l2)))
    requires read_bytearray(a1, to_num(l1), mem_load_byte(t.memory, t.memaddrs, t.be)) == Some(conf)
    requires read_bytearray(a2, to_num(l2), mem_load_byte(t.memory, t.memaddrs, t.be)) == Some(buf)
    requires host_ok(t.ffi.oracle)
    requires nm == "host" or nm == "hostio"
    ensures  exists ffi_state<'b> st', list<word8> bs' where call_FFI(t.ffi, ffi.ExtCall(nm), conf, buf) == FFI_return(st', bs')
                 and length(bs') == length(buf) and st'.oracle == t.ffi.oracle
                 and evaluate((panLang.ExtCall(nm, e1, e2, e3, e4), t)) ==
                     (None, t with { memory = write_bytearray(a2, bs', t.memory, t.memaddrs, t.be), ffi = st' })
{
    host_ffi(t.ffi, nm, conf, buf);
    // The statement reads the two arrays, calls the host, and writes its answer into the second.
    by with st', with bs', simplify(evaluate);
}

theorem le8_0()
    ensures  le8(0) == replicate(8, 0)
{
    by compute;
}

// ---- What the word call gives the host ----
//
// A read of n > 0 bytes is the first byte, then the rest from the next address.
theorem rb_num(num n, word64 a, fn(word64) -> option<word8> g)
    requires 0 < n
    ensures  read_bytearray(a, n, g) == match (g(a)) {
                 None => None,
                 Some(b) => match (read_bytearray(a + 1, n - 1, g)) { None => None, Some(bs) => Some(cons(b, bs)) } }
{
    match (n) {
        0 => { by simplify(); }
        k + 1 => { by simplify(read_bytearray); }
    }
}

// And n > 0 stores are the first, then the rest.
theorem stores_n(num n, fn(word64) -> word_lab<64> m, set<word64> dm, bool be, word64 a, word64 v, num k)
    requires 0 < n
    ensures  stores(m, dm, be, a, v, k, n) == stores(st_byte(m, dm, be, a + to_word(k), byte_of(v, k)), dm, be, a, v, k + 1, n - 1)
{
    match (n) {
        0 => { by simplify(); }
        j + 1 => { by simplify(stores); }
    }
}

theorem addr_ne2(word64 a, word64 c)
    ensures  (a == a + c) == (c == 0) and (a + c == a) == (c == 0)
{
    by bits;
}

// The 24 bytes @host reads, after the VM's four stores: the capability, r1 and r2, low byte first; and the 8 zero bytes of
// the answer buffer. Every address is concrete, so both reads are worked out byte by byte.
theorem host_word_args(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 ob, word64 v1, word64 v2,
                       word64 v3)
    requires forall num j where j < 24 implies mem_load_byte(M, dm, be, sb + to_word(j)) != None
    requires forall num j where j < 8 implies mem_load_byte(M, dm, be, ob + to_word(j)) != None
    requires forall num j, num j' where j < 24 and j' < 8 implies sb + to_word(j) != ob + to_word(j')
    ensures  let M' = stores(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16, v3, 0, 8),
                             dm, be, ob, 0, 0, 8) in
             read_bytearray(sb, 24, mem_load_byte(M', dm, be)) == Some(append(append(le8(v1), le8(v2)), le8(v3)))
             and read_bytearray(ob, 8, mem_load_byte(M', dm, be)) == Some(le8(0))
{
    // The first byte of each buffer is apart from the other buffer, and readable.
    have sb != ob    by at(0, 0), simplify();
    have forall num j' where j' < 8 implies sb != ob + to_word(j')    by strip, at(0, j'), simplify();
    have forall num j where j < 24 implies sb + to_word(j) != ob    by strip, at(j, 0), simplify();
    have mem_load_byte(M, dm, be, sb) != None and mem_load_byte(M, dm, be, ob) != None    by at(0), simplify();
    by simplify(rb_num, read_bytearray, stores_n, stores, load_st_byte, readable_st_byte, le8, addr_ne2);
}

// No byte of one scratch buffer is a byte of the other: they share no word.
theorem sb_ob_apart(word64 k, word64 r, word64 m, word64 c, hblk h, set<word64> dm, prog p)
    requires layout(k, r, m, c, h, dm, p)
    ensures  forall num j, num j' where j < 24 + p.io_cap and j' < 16 + p.io_cap implies h.sb + to_word(j) != h.ob + to_word(j')
{
    have forall num j, num j' where j < 24 + p.io_cap and j' < 16 + p.io_cap
             implies byte_align(h.sb + to_word(j)) != byte_align(h.ob + to_word(j'))    by simplify(layout);
    by strip, at(j, j'), use();
}

// The byte after a + d is at offset d + k.
theorem add_offset(word64 a, num d, num k)
    ensures  a + to_word(d) + to_word(k) == a + to_word(k + d)
{
    by substitute(word_plus_assoc, to_word_plus), arith();
}

// A word holding none of the scratch bytes is untouched by the word call's stores and the host's answer.
theorem host_word_frame(word64 sb, word64 x, word64 ob, list<word8> bs, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                        word64 v1, word64 v2, word64 v3)
    requires forall num j where j < 24 implies byte_align(sb + to_word(j)) != x
    requires forall num j where j < 8 implies byte_align(ob + to_word(j)) != x
    requires length(bs) == 8
    ensures  write_bytearray(ob, bs, stores(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8), dm, be, sb + 16,
                                                    v3, 0, 8), dm, be, ob, 0, 0, 8), dm, be, x) == M(x)
{
    let S1 = stores(M, dm, be, sb, v1, 0, 8);
    let S2 = stores(S1, dm, be, sb + 8, v2, 0, 8);
    let S3 = stores(S2, dm, be, sb + 16, v3, 0, 8);
    let S4 = stores(S3, dm, be, ob, 0, 0, 8);
    // x is in none of the words the answer and the four stores write, so each leaves it as it was.
    write_bytearray_word(bs, ob, x, S4, dm, be)    by strip, at(i), simplify();
    stores_word(8, S3, 0, ob, x, dm, be, 0)    by simplify();
    // The third and second stores write bytes 16 to 23 and 8 to 15 of the scratch block.
    have forall num i where i < 8 implies byte_align(sb + to_word(i + 16)) != x    by strip, at(i + 16), arith();
    stores_word(8, S2, 0, sb + 16, x, dm, be, v3)    by substitute(zero_plus, add_offset), use();
    have forall num i where i < 8 implies byte_align(sb + to_word(i + 8)) != x    by strip, at(i + 8), arith();
    stores_word(8, S1, 0, sb + 8, x, dm, be, v2)    by substitute(zero_plus, add_offset), use();
    stores_word(8, M, 0, sb, x, dm, be, v1)    by simplify();
}

// A store run that writes none of its bytes at u leaves u reading as it did.
theorem stores_other(num k, num n, fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 a, word64 v, word64 u)
    requires k + n <= 8
    requires forall num i where i < n implies mem_load_byte(M, dm, be, a + to_word(k + i)) != None
    requires forall num i where i < n implies u != a + to_word(k + i)
    ensures  mem_load_byte(stores(M, dm, be, a, v, k, n), dm, be, u) == mem_load_byte(M, dm, be, u)
{
    stores_load(n, M, k, u, dm, be, a, v);
    have not (exists num i where i < n and u == a + to_word(k + i))    by strip, at(i), simplify();
    by simplify();
}

// A byte that is none of the scratch bytes reads the same after the word call's stores and the host's answer.
theorem host_word_bytes(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 sb, word64 ob, list<word8> bs, word64 u,
                        word64 v1, word64 v2, word64 v3)
    requires forall num j where j < 24 implies mem_load_byte(M, dm, be, sb + to_word(j)) != None
    requires forall num j where j < 8 implies mem_load_byte(M, dm, be, ob + to_word(j)) != None
    requires length(bs) == 8
    requires forall num j where j < 24 implies byte_align(sb + to_word(j)) != byte_align(u)
    requires forall num j where j < 8 implies byte_align(ob + to_word(j)) != byte_align(u)
    ensures  mem_load_byte(write_bytearray(ob, bs, stores(stores(stores(stores(M, dm, be, sb, v1, 0, 8), dm, be, sb + 8, v2, 0, 8),
                                                                   dm, be, sb + 16, v3, 0, 8), dm, be, ob, 0, 0, 8), dm, be),
                           dm, be, u) == mem_load_byte(M, dm, be, u)
{
    let S1 = stores(M, dm, be, sb, v1, 0, 8);
    let S2 = stores(S1, dm, be, sb + 8, v2, 0, 8);
    let S3 = stores(S2, dm, be, sb + 16, v3, 0, 8);
    let S4 = stores(S3, dm, be, ob, 0, 0, 8);
    // u is none of the scratch bytes: they are in other words.
    have forall num j where j < 24 implies u != sb + to_word(j)    by strip, at(j), use();
    have forall num j where j < 8 implies u != ob + to_word(j)    by strip, at(j), use();
    // The stores leave every scratch byte readable, and u as it was; so does the answer.
    write_bytearray_other(bs, ob, u, S4, dm, be)    by simplify(readable_stores);
    stores_other(0, 8, S3, dm, be, ob, 0, u)    by simplify(readable_stores);
    // The third and second stores write bytes 16 to 23 and 8 to 15 of the scratch block.
    have forall num i where i < 8 implies mem_load_byte(M, dm, be, sb + to_word(i + 16)) != None    by strip, at(i + 16), arith();
    have forall num i where i < 8 implies u != sb + to_word(i + 16)    by strip, at(i + 16), arith();
    stores_other(0, 8, S2, dm, be, sb + 16, v3, u)    by substitute(add_offset), simplify(readable_stores);
    have forall num i where i < 8 implies mem_load_byte(M, dm, be, sb + to_word(i + 8)) != None    by strip, at(i + 8), arith();
    have forall num i where i < 8 implies u != sb + to_word(i + 8)    by strip, at(i + 8), arith();
    stores_other(0, 8, S1, dm, be, sb + 8, v2, u)    by substitute(add_offset), simplify(readable_stores);
    stores_other(0, 8, M, dm, be, sb, v1, u)    by simplify();
}

// ---- The machine's side of a word call ----
theorem host_step(state s, prog p, num cap, floatops fo, hosts<'a> host, 'a w)
    requires s.stat == Running
    requires s.fuel != 0
    requires s.pc < p.code_len
    requires fetch(p, s.pc) == Some(Host(cap))
    ensures  step(fo, host, p, s, w) ==
                 if (p.granted(cap))
                     (let (ret, w') = host.h_word(cap, s.regs(1), s.regs(2), w) in
                      (goto(p, set_reg(s.regs, 0, ret), s.mem, s with { fuel = s.fuel - 1 }, s.pc + 1), w'))
                 else (s with { fuel = s.fuel - 1, stat = Trapped(BadCap) }, w)
{
    by rewrite(step, step_cost_1, exec), split_pairs;
}

theorem fetch_host(prog p, num pc)
    requires p.code_byte(8 * pc) == 64
    requires p.code_byte(8 * pc + 1) == 0
    requires p.code_byte(8 * pc + 2) == 0
    requires p.code_byte(8 * pc + 3) == 0
    ensures  fetch(p, pc) == Some(Host(to_num(imm_of_bytes(p.code_byte(8 * pc + 4), p.code_byte(8 * pc + 5), p.code_byte(8 * pc + 6),
                                                          p.code_byte(8 * pc + 7)))))
{
    have forall num k where pc * 8 + k == 8 * pc + k    by arith();
    by simplify(fetch, module_on, decode);
}
