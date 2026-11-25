// One pass of vm_step against one machine step. rep says the Pancake memory at the control block k holds the machine state s
// of program p; layout says the blocks it uses do not overlap. This is hol/vm/vmStepScript.sml, written in the surface
// language. Every statement here elaborates to the same HOL term as the original's: vmStepFpCheckScript.sml compares them.
import panSem, panLang, vmProg, machine, arith, helpers, calls, funs, finite_map, mlstring, ffi, alignment;

// The status codes the control block holds; tests/harness.h prints the same numbers.
spec word64 stat_code(status st) {
    return match (st) {
        Running => 0,
        Halted(v) => 1,
        Trapped(BadPc) => 2,
        Trapped(Illegal) => 3,
        Trapped(MemFault) => 4,
        Trapped(DivZero) => 5,
        Trapped(BadCap) => 6,
        OutOfFuel => 7,
        Trapped(IoTooLarge) => 8,
        Trapped(HostFault) => 9
    };
}

// Where the host calls' data is: the capability table's address and the capabilities it holds, and two scratch buffers.
struct hblk {
    word64 tb;
    list<word64> caps;
    word64 sb;
    word64 ob;
}

// The control block's fifteen words, the sixteen registers, the code bytes, the instance's memory bytes, the capability
// table, and the scratch buffers, which must be readable but hold anything. The table holds exactly the granted
// capabilities: a capability number comes from a 32-bit immediate, so only those below 2 ** 32 matter.
spec bool rep(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be, prog p,
              state s) {
    return M(k) == Word(to_word(s.pc)) and M(k + 8) == Word(to_word(s.fuel)) and M(k + 16) == Word(stat_code(s.stat))
        and (forall word64 v where s.stat == Halted(v) implies M(k + 24) == Word(v)) and M(k + 32) == Word(r)
        and M(k + 40) == Word(m) and M(k + 48) == Word(to_word(p.mem_size)) and M(k + 56) == Word(c)
        and M(k + 64) == Word(to_word(p.code_len)) and M(k + 72) == Word(p.modules)
        and (forall num i where i < 16 implies M(r + shift_left(to_word(i), 3)) == Word(s.regs(i)))
        and (forall num j where j < 8 * p.code_len implies mem_load_byte(M, dm, be, c + to_word(j)) == Some(p.code_byte(j)))
        and (forall num j where j < p.mem_size implies mem_load_byte(M, dm, be, m + to_word(j)) == Some(s.mem(j)))
        and s.pc < power(2, 64) and s.fuel < power(2, 64)
        and M(k + 80) == Word(h.tb) and M(k + 88) == Word(to_word(length(h.caps))) and M(k + 96) == Word(to_word(p.io_cap))
        and M(k + 104) == Word(h.sb) and M(k + 112) == Word(h.ob)
        and (forall num i where i < length(h.caps) implies M(h.tb + shift_left(to_word(i), 3)) == Word(element(i, h.caps)))
        and (forall num cap where cap < power(2, 32) implies (p.granted(cap) == (to_word(cap) in h.caps)))
        and (forall num j where j < 24 + p.io_cap implies mem_load_byte(M, dm, be, h.sb + to_word(j)) != None)
        and (forall num j where j < 16 + p.io_cap implies mem_load_byte(M, dm, be, h.ob + to_word(j)) != None)
        and length(h.caps) < power(2, 64) and p.io_cap < power(2, 32);
}

// Where things are, which does not change: every word the VM writes is addressable, and no byte the VM reads as code or
// memory shares a word with the control block or a register, nor a memory byte with a code byte.
spec list<word64> ctrl(word64 k) {
    return [k, k + 8, k + 16, k + 24, k + 32, k + 40, k + 48, k + 56, k + 64, k + 72, k + 80, k + 88, k + 96, k + 104, k + 112];
}

spec bool scratch_apart(word64 k, word64 r, word64 m, word64 c, hblk h, 'a dm, prog p, word64 a) {
    return not (a in ctrl(k)) and (forall num i where i < 16 implies a != r + shift_left(to_word(i), 3))
        and (forall num i where i < length(h.caps) implies a != h.tb + shift_left(to_word(i), 3))
        and (forall num j where j < 8 * p.code_len implies a != byte_align(c + to_word(j)))
        and (forall num j where j < p.mem_size implies a != byte_align(m + to_word(j)));
}

spec bool layout(word64 k, word64 r, word64 m, word64 c, hblk h, set<word64> dm, prog p) {
    return every(fn (word64 a) => a in dm, ctrl(k))
        and (forall num i where i < 16 implies r + shift_left(to_word(i), 3) in dm and not (r + shift_left(to_word(i), 3) in ctrl(k)))
        and (forall num j where j < 8 * p.code_len implies not (byte_align(c + to_word(j)) in ctrl(k))
                and (forall num i where i < 16 implies byte_align(c + to_word(j)) != r + shift_left(to_word(i), 3)))
        and (forall num j where j < p.mem_size implies not (byte_align(m + to_word(j)) in ctrl(k))
                and (forall num i where i < 16 implies byte_align(m + to_word(j)) != r + shift_left(to_word(i), 3))
                and (forall num j' where j' < 8 * p.code_len implies byte_align(m + to_word(j)) != byte_align(c + to_word(j'))))
        and 8 * p.code_len < power(2, 64) and p.mem_size < power(2, 64)
        // The table is only read; every word the VM writes is elsewhere.
        and (forall num i where i < length(h.caps) implies h.tb + shift_left(to_word(i), 3) in dm
                and not (h.tb + shift_left(to_word(i), 3) in ctrl(k))
                and (forall num j where j < 16 implies h.tb + shift_left(to_word(i), 3) != r + shift_left(to_word(j), 3))
                and (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != h.tb + shift_left(to_word(i), 3)))
        // The scratch buffers share no word with anything else, nor with each other.
        and (forall num j where j < 24 + p.io_cap implies scratch_apart(k, r, m, c, h, dm, p, byte_align(h.sb + to_word(j)))
                and (forall num j' where j' < 16 + p.io_cap implies byte_align(h.sb + to_word(j)) != byte_align(h.ob + to_word(j'))))
        and (forall num j where j < 16 + p.io_cap implies scratch_apart(k, r, m, c, h, dm, p, byte_align(h.ob + to_word(j))));
}

// The words a step may write: the control block, the registers, the instance's memory and the scratch buffers. frame says a
// memory differs from another at most there, so an instance beside this one, whose words are elsewhere, is untouched.
spec bool wr(word64 k, word64 r, word64 m, hblk h, prog p, word64 a) {
    return a in ctrl(k) or (exists num i where i < 16 and a == r + shift_left(to_word(i), 3))
        or (exists num j where j < p.mem_size and a == byte_align(m + to_word(j)))
        or (exists num j where j < 24 + p.io_cap and a == byte_align(h.sb + to_word(j)))
        or (exists num j where j < 16 + p.io_cap and a == byte_align(h.ob + to_word(j)));
}

spec bool frame(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<'a> M, fn(word64) -> word_lab<'a> M0) {
    return forall word64 a where not wr(k, r, m, h, p, a) implies M(a) == M0(a);
}

theorem frame_refl(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<'a> M)
    ensures  frame(k, r, m, h, p, M, M)
{
    by simplify(frame);
}

theorem frame_trans(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<'a> M2, fn(word64) -> word_lab<'a> M1,
                    fn(word64) -> word_lab<'a> M0)
    requires frame(k, r, m, h, p, M2, M1)
    requires frame(k, r, m, h, p, M1, M0)
    ensures  frame(k, r, m, h, p, M2, M0)
{
    by simplify(frame);
}

// What a word the step does not write is not, in the forms the evaluation leaves. It is none of the words the step writes,
// since each of those is writable by the definition of wr; the register file's own address is the first register, r + 0.
theorem wr_facts(word64 k, word64 r, word64 m, hblk h, prog p, word64 a)
    requires not wr(k, r, m, h, p, a)
    ensures  not (a in ctrl(k)) and a != r and r != a
         and (forall num i where i < 16 implies a != r + shift_left(to_word(i), 3) and r + shift_left(to_word(i), 3) != a)
         and (forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != a)
         and (forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != a)
         and (forall num j where j < 24 implies byte_align(h.sb + to_word(j)) != a)
         and (forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != a)
         and (forall num j where j < 8 implies byte_align(h.ob + to_word(j)) != a)
{
    have not (a in ctrl(k))    by use(wr);
    have forall num i where i < 16 implies a != r + shift_left(to_word(i), 3)    by use(wr);
    have a != r    by at(0), simplify();
    have forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != a    by use(wr);
    have forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != a    by use(wr);
    have forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != a    by use(wr);
    // The first 24 and the first 8 bytes of the buffers are among those.
    by arith();
}

// ---- The host, as the FFI oracle answers ----
//
// A word's eight bytes, low first, as store_le writes them.
spec list<word8> le8(word64 v) {
    return genlist(byte_of(v), 8);
}

// The machine's hosts are what the oracle answers to @host and @hostio, given exactly what the VM gives it: the capability,
// the words, the limit and the input bytes, and an output buffer of zeros, so the host sees nothing the machine does not show
// it. A host is a record of two functions; this one is an arbitrary record with both set.
spec hosts<ffi_state<'ffi>> ffi_hosts() {
    return arbitrary with {
        h_word = fn (num cap, word64 x, word64 y, ffi_state<'ffi> st) =>
            match (call_FFI(st, ffi.ExtCall("host"), append(append(le8(to_word(cap)), le8(x)), le8(y)), replicate(8, 0))) {
                FFI_return(st', bs) => (load_le(fn (num i) => element(i, bs), 0, 8), st'),
                FFI_final(_) => (0, st)
            },
        h_bytes = fn (num cap, word64 x, list<word8> inb, num lim, ffi_state<'ffi> st) =>
            match (call_FFI(st, ffi.ExtCall("hostio"), append(append(append(le8(to_word(cap)), le8(x)), le8(to_word(lim))), inb),
                            replicate(16 + lim, 0))) {
                FFI_return(st', bs) =>
                    ((load_le(fn (num i) => element(i, bs), 0, 8),
                      genlist(fn (num i) => element(16 + i, bs), to_num(load_le(fn (num i) => element(i, bs), 8, 8)))), st'),
                FFI_final(_) => ((0, []), st)
            }
    };
}

// The trust placed in the embedder: to @host and @hostio its oracle always answers, with as many bytes as it was given. One
// that ended the program instead would stop the VM with FinalFFI, which the machine has no counterpart for. Nothing else
// about the host is assumed.
spec bool host_ok(fn(ffiname, 'ffi, list<word8>, list<word8>) -> oracle_result<'ffi> orc) {
    return forall mlstring nm, 'ffi f, list<word8> conf, list<word8> bs where nm == "host" or nm == "hostio"
        implies exists 'ffi f', list<word8> bs' where orc(ffi.ExtCall(nm), f, conf, bs) == Oracle_return(f', bs')
            and length(bs') == length(bs);
}

// ---- Addresses ----
//
// A shift left by 3 is a multiplication by 8.
theorem shl3(num p)
    ensures  shift_left(to_word64(p), 3) == to_word(8 * p)
{
    by rewrite(shift_left_is_times, to_word_times);
}

theorem code_addr(word64 c, num p, num j)
    ensures  c + shift_left(to_word(p), 3) + to_word(j) == c + to_word(8 * p + j)
         and c + shift_left(to_word(p), 3) == c + to_word(8 * p)
{
    // c + 8p + j is c + (8p + j), and two to_words add as their numbers.
    shl3(p);
    word_plus_assoc(c, to_word64(8 * p), to_word64(j));
    by substitute(to_word_plus);
}

theorem data_addr(word64 m, word64 ea, num j)
    ensures  m + ea + to_word(j) == m + to_word(to_num(ea) + j)
{
    // ea is to_word(n) for its number n, m + ea + j is m + (ea + j), and two to_words add as their numbers.
    by cases(ea), substitute(word_plus_assoc, to_word_plus), simplify();
}

theorem ctrl_mem(word64 a, word64 k)
    ensures  (a in ctrl(k)) == (a == k or a == k + 8 or a == k + 16 or a == k + 24 or a == k + 32 or a == k + 40
                                or a == k + 48 or a == k + 56 or a == k + 64 or a == k + 72 or a == k + 80 or a == k + 88
                                or a == k + 96 or a == k + 104 or a == k + 112)
{
    by simplify(ctrl);
}

// ---- What a store leaves alone ----
//
// A load reads the word holding its byte, so an update of another word leaves it as it was.
theorem mlb_upd(word<'a> u, word<'a> a, word_lab<'a> w, fn(word<'a>) -> word_lab<'a> M, set<word<'a>> dm, bool be)
    requires byte_align(u) != a
    ensures  mem_load_byte(update(a, w, M), dm, be, u) == mem_load_byte(M, dm, be, u)
{
    by simplify(mem_load_byte, update);
}

// Storing a word anywhere never makes a readable byte unreadable: so the scratch buffers stay readable through every step,
// with no reasoning about where the store was.
theorem readable_upd(fn(word<'a>) -> word_lab<'a> M, set<word<'a>> dm, bool be, word<'a> u, word<'a> a, word<'a> v)
    requires mem_load_byte(M, dm, be, u) != None
    ensures  mem_load_byte(update(a, Word(v), M), dm, be, u) != None
{
    by simplify(mem_load_byte), split_cases, simplify();
}

theorem st_byte_word(word64 w, word64 x, fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word8 b)
    requires byte_align(w) != x
    ensures  st_byte(M, dm, be, w, b, x) == M(x)
{
    by simplify(st_byte, mem_store_byte), split_ifs, simplify(update);
}

theorem stores_word(num n, fn(word64) -> word_lab<64> M, num k, word64 a, word64 x, set<word64> dm, bool be, word64 v)
    requires forall num i where i < n implies byte_align(a + to_word(k + i)) != x
    decreases n
    ensures  stores(M, dm, be, a, v, k, n, x) == M(x)
{
    match (n) {
        0 => { by simplify(stores); }
        j + 1 => {
            // The first store is at a + k, in a word other than x; the rest, from k + 1, by the hypothesis for j.
            have byte_align(a + to_word(k)) != x    by at(0), simplify();
            st_byte_word(a + to_word(k), x, M, dm, be, byte_of(v, k));
            stores_word(j, st_byte(M, dm, be, a + to_word(k), byte_of(v, k)), k + 1, a, x, dm, be, v)    by strip, at(i + 1), arith();
            by simplify(stores);
        }
    }
}

// A byte store at a readable address: that byte reads back as the byte stored, and every other byte as it was.
theorem load_st(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 w, word8 b, word64 u)
    requires mem_load_byte(M, dm, be, w) != None
    ensures  mem_load_byte(st_byte(M, dm, be, w, b), dm, be, u) == if (u == w) Some(b) else mem_load_byte(M, dm, be, u)
{
    by simplify(st_byte, mem_load_byte, mem_store_byte), split_cases, simplify(update, byte_written_reads_back), split_cases,
       simplify(), use(other_bytes_unchanged);
}

// Whether a byte can be read depends only on whether its word is in dm, which no store changes.
theorem readable_st_byte(fn(word64) -> word_lab<64> M, set<word64> dm, bool be, word64 w, word8 b, word64 u)
    ensures  (mem_load_byte(st_byte(M, dm, be, w, b), dm, be, u) == None) == (mem_load_byte(M, dm, be, u) == None)
{
    by simplify(mem_load_byte), split_cases;
}

// A byte that is neither a + k nor any of the j after it is none of the j + 1 from a + k.
theorem not_written(word64 u, word64 a, num k, num j, num i)
    requires u != a + to_word(k)
    requires forall num i' where i' < j implies u != a + to_word(k + 1 + i')
    requires i < j + 1
    ensures  u != a + to_word(k + i)
{
    match (i) {
        0 => { by simplify(); }
        i' + 1 => { by at(i'), arith(); }
    }
}

// The bytes a run of stores leaves: those it wrote, and what was there before everywhere else.
theorem stores_load(num n, fn(word64) -> word_lab<64> M, num k, word64 u, set<word64> dm, bool be, word64 a, word64 v)
    requires k + n <= 8
    requires forall num i where i < n implies mem_load_byte(M, dm, be, a + to_word(k + i)) != None
    decreases n
    ensures  mem_load_byte(stores(M, dm, be, a, v, k, n), dm, be, u) ==
                 if (exists num i where i < n and u == a + to_word(k + i)) Some(byte_of(v, to_num(u - a)))
                 else mem_load_byte(M, dm, be, u)
{
    match (n) {
        0 => { by simplify(stores); }
        j + 1 => {
            // The first store writes byte k of v at a + k, which is readable; the rest is the hypothesis for j, from k + 1,
            // on the memory after the first store.
            let M1 = st_byte(M, dm, be, a + to_word(k), byte_of(v, k));
            have mem_load_byte(M, dm, be, a + to_word(k)) != None    by at(0), simplify();
            load_st(M, dm, be, a + to_word(k), byte_of(v, k), u);
            have forall num i where i < j implies mem_load_byte(M1, dm, be, a + to_word(k + 1 + i)) != None
                by strip, at(i + 1), arith(readable_st_byte);
            stores_load(j, M1, k + 1, u, dm, be, a, v)    by arith();
            have stores(M, dm, be, a, v, k, j + 1) == stores(M1, dm, be, a, v, k + 1, j)    by simplify(stores);
            if (exists num i where i < j and u == a + to_word(k + 1 + i)) {
                // A byte the later stores write, a + k + 1 + i: it is a + k + (i + 1), one of the j + 1 too.
                have (exists num i' where i' < j + 1 and u == a + to_word(k + i')) == true    by simplify(), with i + 1, arith();
                by substitute();
            } else if (u == a + to_word(k)) {
                // The byte the first store writes, a + k + 0: byte k of v, and u - a is k, as k < 8.
                have to_num(to_word64(k)) == k    by arith();
                have (exists num i where i < j + 1 and u == a + to_word(k + i)) == true    by simplify(), with 0, simplify();
                by substitute(), arith();
            } else {
                // A byte no store writes: it is none of a + k, ..., a + k + j, and reads as it was.
                have forall num i where i < j implies u != a + to_word(k + 1 + i)    by use();
                have not (exists num i where i < j + 1 and u == a + to_word(k + i))    by strip, forward(not_written), simplify();
                by simplify(if_false);
            }
        }
    }
}

// Nor does a run of byte stores make a byte unreadable, or a byte readable.
theorem readable_stores(num n, fn(word64) -> word_lab<64> M, num k, word64 u, set<word64> dm, bool be, word64 a, word64 v)
    decreases n
    ensures  (mem_load_byte(stores(M, dm, be, a, v, k, n), dm, be, u) == None) == (mem_load_byte(M, dm, be, u) == None)
{
    match (n) {
        0 => { by simplify(stores); }
        j + 1 => {
            readable_stores(j, st_byte(M, dm, be, a + to_word(k), byte_of(v, k)), k + 1, u, dm, be, a, v);
            readable_st_byte(M, dm, be, a + to_word(k), byte_of(v, k), u);
            by simplify(stores);
        }
    }
}

theorem w2w8(word8 b)
    ensures  resize_to_word64(b) == to_word(to_num(b))
{
    by simplify(resize);
}

theorem b8(word8 b)
    ensures  to_num(b) < 256
{
    to_num_less(b);
}

theorem stat_code_0(status st)
    ensures  (stat_code(st) == 0) == (st == Running)
{
    match (st) {
        Trapped(t) => { by cases(t), simplify(stat_code); }
        Running | Halted | OutOfFuel => { by simplify(stat_code); }
    }
}

// ---- The machine side ----
//
// Every instruction costs 1.
theorem step_cost_1(prog p, num i)
    ensures  step_cost(p, i) == 1
{
    by simplify(step_cost, cost, opcode_cost), split_cases, simplify();
}

// The immediate, as the VM assembles it from bytes 4 to 7: the same 32 bits, zero extended.
theorem imm_word(word8 b4, word8 b5, word8 b6, word8 b7)
    ensures  bit_or(to_word(to_num(b4)), bit_or(shift_left(to_word(to_num(b5)), 8), bit_or(shift_left(to_word(to_num(b6)), 16),
                    shift_left(to_word(to_num(b7)), 24)))) == resize_to_word64(imm_of_bytes(b4, b5, b6, b7))
{
    // The machine's immediate is the four bytes as a number, which is the bytes placed side by side.
    have imm_of_bytes(b4, b5, b6, b7) == resize_to_word32(b4) + 256 * resize_to_word32(b5) + 65536 * resize_to_word32(b6)
                                         + 16777216 * resize_to_word32(b7)
        by simplify(imm_of_bytes, resize, to_word_times, to_word_plus);
    have forall word8 b where to_word64(to_num(b)) == resize(b)    by simplify(resize);
    by simplify(), bits;
}

theorem mods_bit(word64 mods)
    ensures  (bit_and(mods, 1) == 0) == (not bit(0, mods))
{
    by bits;
}

// ---- A running machine with an instruction to fetch ----
//
// The facts the evaluation reads, in the forms it reads them: the eight code bytes and the words around them.
theorem code_bytes(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                   prog p, state s, num j)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires s.pc < p.code_len
    requires j < 8
    ensures  mem_load_byte(M, dm, be, c + shift_left(to_word(s.pc), 3) + to_word(j)) == Some(p.code_byte(8 * s.pc + j))
         and not (byte_align(c + shift_left(to_word(s.pc), 3) + to_word(j)) in ctrl(k))
         and (forall num i where i < 16 implies byte_align(c + shift_left(to_word(s.pc), 3) + to_word(j)) != r + shift_left(to_word(i), 3))
{
    // The pc's instruction is code bytes 8 pc to 8 pc + 7, inside the code.
    code_addr(c, s.pc, j);
    have 8 * s.pc + j < 8 * p.code_len    by arith();
    have forall num j where j < 8 * p.code_len implies mem_load_byte(M, dm, be, c + to_word(j)) == Some(p.code_byte(j))
        by simplify(rep);
    have forall num j where j < 8 * p.code_len implies not (byte_align(c + to_word(j)) in ctrl(k))
             and (forall num i where i < 16 implies byte_align(c + to_word(j)) != r + shift_left(to_word(i), 3))
        by simplify(layout);
    by at(8 * s.pc + j), simplify();
}

// ---- The data-memory bytes a load/store touches ----
//
// load_le reads the same word from two byte functions that agree over its range.
theorem load_le_cong(num n, fn(num) -> word8 f, fn(num) -> word8 g, num a, num b)
    requires forall num k where k < n implies f(b + k) == g(a + k)
    decreases n
    ensures  load_le(f, b, n) == load_le(g, a, n)
{
    match (n) {
        0 => { by simplify(load_le); }
        j + 1 => {
            have f(b) == g(a)    by at(0), simplify();
            load_le_cong(j, f, g, a + 1, b + 1)    by strip, at(k + 1), arith();
            by simplify(load_le);
        }
    }
}

// A byte inside the instance's memory, addressed as the VM addresses it (base + ea + k).
theorem rep_mem_byte(num msz, fn(word<'a>) -> word_lab<'a> M, set<word<'a>> dm, bool be, word<'a> mb, fn(num) -> word8 sm,
                     word<'a> ea, num k)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ea) + k < msz
    ensures  mem_load_byte(M, dm, be, mb + ea + to_word(k)) == Some(sm(to_num(ea) + k))
{
    have mb + ea + to_word(k) == mb + to_word(to_num(ea) + k)
        by cases(ea), substitute(word_plus_assoc, to_word_plus), simplify();
    by at(to_num(ea) + k), simplify();
}

// Everything a load of w bytes from ea reads is readable, when ea + w is in bounds.
theorem rep_readable(num msz, fn(word<'a>) -> word_lab<'a> M, set<word<'a>> dm, bool be, word<'a> mb, fn(num) -> word8 sm,
                     word<'a> ea, num w)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ea) + w <= msz
    ensures  forall num k where k < w implies mem_load_byte(M, dm, be, mb + ea + to_word(k)) != None
{
    have forall num k where k < w implies to_num(ea) + k < msz    by arith();
    by strip, at(k), use(rep_mem_byte, some_not_none);
}

// The value the VM loads (unwrap of the bytes) equals the machine's load_le on s.mem at ea.
theorem rep_load_value(num msz, fn(word<'a>) -> word_lab<'a> M, set<word<'a>> dm, bool be, word<'a> mb, fn(num) -> word8 sm,
                       word<'a> ea, num w)
    requires forall num j where j < msz implies mem_load_byte(M, dm, be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ea) + w <= msz
    ensures  load_le(fn (num k) => unwrap(mem_load_byte(M, dm, be, mb + ea + to_word(k))), 0, w) == load_le(sm, to_num(ea), w)
{
    have forall num k where k < w implies to_num(ea) + k < msz    by arith();
    by apply(load_le_cong), strip, at(k), use(rep_mem_byte, zero_plus, unwrap_some);
}

// A load whose bytes come from the instance's memory: its value is the machine's load_le on s.mem, and readability is free.
// Folds rep_readable and rep_load_value onto funs' call_load_mem, so a load opcode's proof has rep-shaped hypotheses.
theorem call_load_rep(state<64, 'a> t, exp<64> e1, exp<64> e2, word64 mb, word64 ea, word64 n, num msz, fn(num) -> word8 sm,
                      mlstring rt, prog<64> p1)
    requires core_in(t.code)
    requires t.clock != 0
    requires eval(t, e1) == Some(Val(Word(mb + ea)))
    requires eval(t, e2) == Some(Val(Word(n)))
    requires n == 1 or n == 2 or n == 4 or n == 8
    requires forall num j where j < msz implies mem_load_byte(t.memory, t.memaddrs, t.be, mb + to_word(j)) == Some(sm(j))
    requires to_num(ea) + to_num(n) <= msz
    ensures  evaluate((DecCall(rt, One, "load_le", [e1, e2], p1), t)) ==
                 uncurry(fn (option<result<64>> res', state<64, 'a> st') =>
                             (res', st' with { locals = res_var(st'.locals, (rt, map_lookup(t.locals, rt))) }))
                        (evaluate((p1, set_var(rt, Val(Word(load_le(sm, to_num(ea), to_num(n)))), t with { clock = t.clock - 1 }))))
{
    // The bytes the call reads are the block's bytes at ea: every one is readable, and the value it loads is load_le of the
    // machine's memory there. The call lemma for load_le then gives the result.
    rep_readable(msz, t.memory, t.memaddrs, t.be, mb, sm, ea, to_num(n));
    rep_load_value(msz, t.memory, t.memaddrs, t.be, mb, sm, ea, to_num(n));
    by forward(call_load_mem), substitute();
}

// ---- Writing the control block ----
//
// A word the step may write is allowed to change, by the definition of frame.
theorem frame_update(word64 k, word64 r, word64 m, hblk h, prog p, fn(word64) -> word_lab<'a> M, word64 a, word_lab<'a> v)
    requires wr(k, r, m, h, p, a)
    ensures  frame(k, r, m, h, p, update(a, v, M), M)
{
    by rewrite(frame, update), split_ifs, simplify();
}

// Writing a status into the control block keeps rep, for the state with that status, unless it is Halted, whose value has a
// word of its own. Nothing the VM reads as code, memory, registers or the table shares a word with the control block.
theorem rep_set_status(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                       prog p, state s, status st)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires forall word64 v where st != Halted(v)
    ensures  rep(k, r, m, c, h, update(k + 16, Word(stat_code(st)), M), dm, be, p, s with { stat = st })
{
    by simplify(rep, layout, ctrl, update, mlb_upd, readable_upd);
}

// And so does writing the fuel.
theorem rep_set_fuel(word64 k, word64 r, word64 m, word64 c, hblk h, fn(word64) -> word_lab<64> M, set<word64> dm, bool be,
                     prog p, state s, num f)
    requires rep(k, r, m, c, h, M, dm, be, p, s)
    requires layout(k, r, m, c, h, dm, p)
    requires f < power(2, 64)
    ensures  rep(k, r, m, c, h, update(k + 8, Word(to_word(f)), M), dm, be, p, s with { fuel = f })
{
    by simplify(rep, layout, ctrl, update, mlb_upd, readable_upd);
}

// ---- Evaluation ----
//
// One less, as the VM computes it: adding -1.
theorem dec1(num a)
    requires 0 < a
    ensures  to_word64(a) + -1 == to_word(a - 1)
{
    by cases(a), simplify(to_word_successor);
}

// Numbers below 2 ** 64 compare as their words do.
theorem nums(num a, num b)
    requires a < power(2, 64)
    requires b < power(2, 64)
    ensures  (to_word64(a) == to_word(b)) == (a == b) and unsigned_less(to_word64(a), to_word(b)) == (a < b)
         and unsigned_greater_eq(to_word64(a), to_word(b)) == (b <= a)
{
    by simplify(to_word_unsigned_less, to_word_unsigned_greater_eq);
}

// A machine that has stopped: the VM sees a status that is not 0 and changes nothing.
theorem vm_step_stopped(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                        hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat != Running
    requires t.locals == map_update(empty_map, ("k", Val(Word(k))))
    requires core_in(t.code)
    ensures  evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map })
         and step(fo, host, p, s, w) == (s, w)
{
    // The machine changes nothing once it has stopped.
    have step(fo, host, p, s, w) == (s, w)    by simplify(step);
    // The VM reads the status word, which is not 0, and returns at once.
    have t.memory(k + 16) == Word(stat_code(s.stat))    by simplify(rep);
    have k + 16 in t.memaddrs    by simplify(layout, ctrl);
    have stat_code(s.stat) != 0    by simplify(stat_code_0);
    by run_vm(vm_step_body, mem_load);
}

// A machine out of fuel: the VM finds the status 0 and the fuel 0, writes OutOfFuel's code, and returns.
theorem vm_step_no_fuel(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                        hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel == 0
    requires t.locals == map_update(empty_map, ("k", Val(Word(k))))
    requires core_in(t.code)
    requires 200 <= t.clock
    ensures  exists num ck, fn(word64) -> word_lab<64> M' where
                 evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, clock = ck, memory = M' })
             and frame(k, r, m, h, p, M', t.memory) and t.clock <= ck + 200 and ck <= t.clock
             and rep(k, r, m, c, h, M', t.memaddrs, t.be, p, first(step(fo, host, p, s, w)))
             and second(step(fo, host, p, s, w)) == w
{
    // The machine stops with OutOfFuel, and the world is as it was.
    have step(fo, host, p, s, w) == (s with { stat = OutOfFuel }, w)    by simplify(step, step_cost_1);
    // The VM reads the status and the fuel, writes OutOfFuel's code to the status word, and returns, calling nothing.
    have t.memory(k + 16) == Word(stat_code(s.stat)) and t.memory(k + 8) == Word(to_word(s.fuel))    by simplify(rep);
    have k + 16 in t.memaddrs and k + 8 in t.memaddrs    by simplify(layout, ctrl);
    let M' = update(k + 16, Word(stat_code(OutOfFuel)), t.memory);
    have evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, memory = M' })
        by run_vm(vm_step_body, mem_load, mem_stores, mem_store, flatten, stat_code);
    // So the block holds the machine's new state, and only the status word changed.
    rep_set_status(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, OutOfFuel);
    frame_update(k, r, m, h, p, t.memory, k + 16, Word(stat_code(OutOfFuel)))    by simplify(wr, ctrl);
    by with t.clock, with M', simplify(state_component_equality);
}

// A pc past the code: the VM pays the fuel, finds the pc out of range, writes BadPc's code, and returns.
theorem vm_step_bad_pc(word64 k, word64 r, word64 m, word64 c, hblk h, state<64, 'a> t, prog p, state s, floatops fo,
                       hosts<'b> host, 'b w)
    requires rep(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s)
    requires layout(k, r, m, c, h, t.memaddrs, p)
    requires s.stat == Running
    requires s.fuel != 0
    requires not (s.pc < p.code_len)
    requires t.locals == map_update(empty_map, ("k", Val(Word(k))))
    requires core_in(t.code)
    requires 200 <= t.clock
    ensures  exists num ck, fn(word64) -> word_lab<64> M' where
                 evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, clock = ck, memory = M' })
             and frame(k, r, m, h, p, M', t.memory) and t.clock <= ck + 200 and ck <= t.clock
             and rep(k, r, m, c, h, M', t.memaddrs, t.be, p, first(step(fo, host, p, s, w)))
             and second(step(fo, host, p, s, w)) == w
{
    // The machine pays one unit of fuel and stops with BadPc.
    have step(fo, host, p, s, w) == (s with { fuel = s.fuel - 1, stat = Trapped(BadPc) }, w)    by simplify(step, step_cost_1);
    // The VM reads the status, 0, and the fuel, not 0, and writes one less; then it reads the pc and the code length, and
    // since the pc is not below it, writes BadPc's code to the status word and returns.
    have t.memory(k) == Word(to_word(s.pc)) and t.memory(k + 8) == Word(to_word(s.fuel))
         and t.memory(k + 16) == Word(stat_code(s.stat)) and t.memory(k + 64) == Word(to_word(p.code_len))
         and s.pc < power(2, 64) and s.fuel < power(2, 64)    by simplify(rep);
    have k in t.memaddrs and k + 8 in t.memaddrs and k + 16 in t.memaddrs and k + 64 in t.memaddrs
         and p.code_len < power(2, 64)    by arith(layout, ctrl);
    nums(s.fuel, 0);
    nums(s.pc, p.code_len);
    dec1(s.fuel);
    let M1 = update(k + 8, Word(to_word(s.fuel - 1)), t.memory);
    let M2 = update(k + 16, Word(stat_code(Trapped(BadPc))), M1);
    have evaluate((vm_step_body, t)) == (Some(panSem.Return(Val(Word(0)))), t with { locals = empty_map, memory = M2 })
        by run_vm(vm_step_body, mem_load, mem_stores, mem_store, flatten, update, stat_code);
    // So the block holds the machine's new state, and only the fuel and status words changed.
    rep_set_fuel(k, r, m, c, h, t.memory, t.memaddrs, t.be, p, s, s.fuel - 1)    by arith();
    rep_set_status(k, r, m, c, h, M1, t.memaddrs, t.be, p, s with { fuel = s.fuel - 1 }, Trapped(BadPc));
    frame_update(k, r, m, h, p, t.memory, k + 8, Word(to_word64(s.fuel - 1)))    by simplify(wr, ctrl);
    frame_update(k, r, m, h, p, M1, k + 16, Word(stat_code(Trapped(BadPc))))    by simplify(wr, ctrl);
    frame_trans(k, r, m, h, p, M2, M1, t.memory);
    by with t.clock, with M2, simplify(state_component_equality);
}
