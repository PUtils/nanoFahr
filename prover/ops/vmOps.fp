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
// the fuel word, which the VM writes before it reads them), and where the registers are.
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
         and (forall num i where i < 16 implies r + shift_left(to_word(i), 3) in dm and r + shift_left(to_word(i), 3) != k + 8)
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
