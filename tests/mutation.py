#!/usr/bin/env python3
"""Plants one bug at a time in a scratch copy and requires it to be caught.

A check that has never failed has not been shown to check anything. Bugs in the C
must fail `make test`. Bugs in the specification must stop the proofs compiling, in
the file named beside each one, so a proof that fails for an unrelated reason does
not count. Faults in the checks themselves must make those checks fail.

A proof that stops compiling shows the proof was using that rule. It is good
evidence, not a theorem, and only covers the bugs listed here.

usage: mutation.py [scratch-dir]
"""

import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

VM = "src/nf_vm.c"
CHECK = "src/nf_check.c"
MACHINE = "theories/Machine.v"
STEP = "theories/Step.v"
THEORIES = ["Machine", "Step", "Theorems", "Isolation", "Invariants", "Encoding", "Examples"]

C_MUTANTS = [
    (VM, "bounds check ignores the access width",
     "if (ea > p->mem_size - n) {", "if (ea > p->mem_size) {"),
    (VM, "bounds subtraction can underflow",
     "if (p->mem_size < n) {\n        return 0;\n    }\n", ""),
    (VM, "bounds check allows one byte past the end",
     "if (ea > p->mem_size - n) {", "if (ea > p->mem_size - n + 1) {"),
    (VM, "store writes one byte too many",
     "while (i < n) {", "while (i <= n) {"),
    (VM, "memory size truncated to 16 bits",
     "if (ea > p->mem_size - n) {", "if (ea > (p->mem_size & 0xFFFF) - n) {"),
    (VM, "memory size truncated to 32 bits",
     "if (ea > p->mem_size - n) {", "if (ea > (p->mem_size & 0xFFFFFFFFULL) - n) {"),
    (VM, "bounds check overflows at the top of the address space",
     "if (ea > p->mem_size - n) {", "if (ea + n > p->mem_size) {"),
    (VM, "address truncated to 32 bits",
     "uint64_t ea = base + nf_sext32(imm);\n    uint64_t v;", "uint64_t ea = (base + nf_sext32(imm)) & 0xFFFFFFFFULL;\n    uint64_t v;"),
    (VM, "capability table not consulted",
     "if (held == 0) {", "if (0) {"),
    (VM, "capability read past the table",
     "if ((uint64_t)imm >= glen) {", "if (0) {"),
    (VM, "checks one capability, calls another",
     "r = host(ctx, imm, a0, a1);", "r = host(ctx, 0, a0, a1);"),
    (VM, "jump target not checked",
     "if (target < p->code_len) {", "if (target < p->code_len || target >= p->code_len) {"),
    (VM, "jump target off by one",
     "if (target < p->code_len) {", "if (target <= p->code_len) {"),
    (VM, "jr target truncated to 32 bits",
     "nf_goto(p, s, target);", "nf_goto(p, s, target & 0xFFFFFFFFULL);"),
    (VM, "jmp target truncated to 16 bits",
     "case 48: /* jmp */\n        nf_goto(p, s, (uint64_t)imm);",
     "case 48: /* jmp */\n        nf_goto(p, s, (uint64_t)imm & 0xFFFF);"),
    (VM, "pc truncated to 8 bits",
     "s->pc = target;", "s->pc = target & 0xFF;"),
    (VM, "fuel not charged",
     "s->fuel = fuel - 1;\n", ""),
    (VM, "shift amount not masked",
     "return x << (y & 63);", "return x << y;"),
    (VM, "immediate not sign extended",
     "if (imm >= 0x80000000u) {", "if (0) {"),
    (VM, "loads are big endian",
     "b = p->mem[ea + i];", "b = p->mem[ea + (n - 1 - i)];"),
    (VM, "load loses bit 63",
     "    return v;\n}\n\nstatic void nf_store", "    return v & 0x7FFFFFFFFFFFFFFFULL;\n}\n\nstatic void nf_store"),
    (VM, "divide by zero not trapped",
     "if (y == 0) {", "if (0) {"),
    (VM, "non-canonical load accepted",
     "if (!nf_is_reg(b)) { return 0; }\n    return nf_is_zero(c);",
     "if (!nf_is_reg(b)) { return 0; }\n    return 1;"),
    (VM, "register index not checked",
     "return r < NF_NUM_REGS;", "return r < 255;"),
    (VM, "host arguments swapped",
     "r = host(ctx, imm, a0, a1);", "r = host(ctx, imm, a1, a0);"),
    (VM, "signed comparison",
     "if (x < y) { return 1; }", "if ((int64_t)x < (int64_t)y) { return 1; }"),
    (VM, "jal saves the wrong return address",
     "s->regs[a] = next;", "s->regs[a] = next - 1;"),
    (VM, "store on the last instruction dropped",
     "nf_store(p, ea, width, v);",
     "if (next < p->code_len) { nf_store(p, ea, width, v); }"),
    (VM, "system steps the wrong instance",
     "nf_step(&insts[i].prog, &insts[i].state);", "nf_step(&insts[0].prog, &insts[0].state);"),
    (VM, "system runs a missing instance",
     "if (i >= count) {", "if (i > count) {"),
    (CHECK, "startup check ignores overlaps",
     "return a->start == a->end || b->start == b->end || a->start >= b->end || b->start >= a->end;", "return 1;"),
    (CHECK, "system check ignores other instances",
     "for (x = 0; x < 2; x = x + 1) {", "for (x = 0; x < 0; x = x + 1) {"),
    (CHECK, "system check skips each instance's own rules",
     "if (code != NF_CHECK_OK) {", "if (0) {"),
    (CHECK, "startup check allows a missing host",
     "(p->host == NULL && p->granted_len != 0)", "0"),
    (CHECK, "startup check allows wrapped ranges",
     "return r->end >= r->start;", "return 1;"),
    (CHECK, "startup check allows oversized code",
     "if (p->code_len > NF_MAX_CODE_LEN) {", "if (0) {"),
]

# Bugs in the VM that the proofs about the C must reject. Separate from C_MUTANTS, which
# the tests must catch, because a proof that still went through with one of these in
# place would say nothing about the code.
C_PROOF_MUTANTS = [
    ("bounds check ignores the access width",
     "if (ea > p->mem_size - n) {", "if (ea > p->mem_size) {"),
    ("store writes one byte too many",
     "while (i < n) {", "while (i <= n) {"),
    ("capability table not consulted",
     "if (held == 0) {", "if (0) {"),
    ("checks one capability, calls another",
     "r = host(ctx, imm, a0, a1);", "r = host(ctx, 0, a0, a1);"),
    ("jump target not checked",
     "if (target < p->code_len) {", "if (target < p->code_len || target >= p->code_len) {"),
    ("fuel not charged",
     "s->fuel = fuel - 1;\n", ""),
    ("decoder accepts a non-canonical load",
     "if (!nf_is_reg(b)) { return 0; }\n    return nf_is_zero(c);",
     "if (!nf_is_reg(b)) { return 0; }\n    return 1;"),
]

# (file, rule removed, text, replacement, the proof file that must stop compiling)
SPEC_MUTANTS = [
    (STEP, "stores skip the bounds check",
     "      if in_bounds p ea (width_bytes wd)\n      then (goto p r (mem_write",
     "      if true\n      then (goto p r (mem_write", "Theorems"),
    (STEP, "writes one byte too many",
     "if (a <=? x) && (x <? a + n)", "if (a <=? x) && (x <? a + n + 1)", "Theorems"),
    (STEP, "loads skip the bounds check",
     "      if in_bounds p ea (width_bytes wd)\n      then (next a",
     "      if true\n      then (next a", "Theorems"),
    (STEP, "out-of-bounds load copies a byte, then traps",
     "      then (next a (load_le m ea (width_nat wd)), w)\n      else (with_stat s (Trapped MemFault), w)",
     "      then (next a (load_le m ea (width_nat wd)), w)\n"
     "      else (mkState (set_reg r a (m ea)) m (pc s) (fuel s) (Trapped MemFault), w)", "Theorems"),
    (STEP, "capability table not consulted",
     "if granted p cap\n", "if true\n", "Theorems"),
    (STEP, "host call on a data instruction",
     "| Jmp t => (goto p r m s t, w)",
     "| Jmp t => (goto p r m s t, snd (host 0 0 0 w))", "Theorems"),
    (STEP, "goto not checked",
     "if (0 <=? t) && (t <? code_len p)\n", "if true\n", "Theorems"),
    (STEP, "negative jump target allowed",
     "if (0 <=? t) && (t <? code_len p)\n", "if (t <? code_len p)\n", "Theorems"),
    (STEP, "fuel not charged",
     "let s1 := mkState (regs s) (mem s) (pc s) (fuel s - 1) Running in",
     "let s1 := mkState (regs s) (mem s) (pc s) (fuel s) Running in", "Theorems"),
    (STEP, "a step overwrites every instance",
     "(fun j => if j =? i then s' else ss j, w')", "(fun j => s', w')", "Theorems"),
    (STEP, "ungranted call reads the host into r0",
     "else (with_stat s (Trapped BadCap), w)",
     "else let (ret, _) := host cap (r 1) (r 2) w in "
     "(with_stat (mkState (set_reg r 0 ret) m (pc s) (fuel s) (stat s)) (Trapped BadCap), w)", "Isolation"),
    (STEP, "checks one capability, calls another",
     "let (ret, w') := host cap (r 1) (r 2) w in", "let (ret, w') := host 0 (r 1) (r 2) w in", "Isolation"),
    (STEP, "64-bit load reads 16 bytes",
     "match w with W8 => 1 | W64 => 8 end.\n\nFixpoint",
     "match w with W8 => 1 | W64 => 16 end.\n\nFixpoint", "Isolation"),
    (STEP, "registers stop wrapping",
     "then wrap v else r x", "then v else r x", "Invariants"),
    (STEP, "memory stops holding bytes",
     "then (v / 2 ^ (8 * (x - a))) mod 256", "then (v / 2 ^ (8 * (x - a)))", "Invariants"),
    (STEP, "add subtracts",
     "| Add => x + y", "| Add => x - y", "Examples"),
    (STEP, "shift amount not masked",
     "Z.shiftl x (y mod 64)", "Z.shiftl x y", "Examples"),
    (STEP, "immediate not sign extended",
     "if imm <? 2147483648 then imm else imm - 4294967296", "imm", "Examples"),
    (MACHINE, "halt accepts any immediate",
     "if is_reg a && is_zero b && is_zero c && is_zero imm then Some (Halt a) else None",
     "if is_reg a && is_zero b && is_zero c then Some (Halt a) else None", "Encoding"),
    (MACHINE, "a second opcode for halt",
     "  else if op =? 2 then\n",
     "  else if op =? 65 then\n    if is_reg a && is_zero b && is_zero c && is_zero imm then Some (Halt a) else None\n"
     "  else if op =? 2 then\n", "Encoding"),
    (MACHINE, "non-canonical load accepted",
     "if is_reg a && is_reg b && is_zero c then Some (Load W8 a b imm) else None",
     "if is_reg a && is_reg b then Some (Load W8 a b imm) else None", "Encoding"),
    (MACHINE, "immediate bytes overlap",
     "b4 + 256 * b5 + 65536 * b6", "b4 + 128 * b5 + 65536 * b6", "Encoding"),
]


def run(cmd, cwd, timeout):
    """Returns (exit code or None on timeout, output)."""
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        return None, ""
    return proc.returncode, out


def first_error(out):
    for line in out.splitlines():
        if "FAIL" in line or "Error" in line or "error:" in line:
            return line.strip()[:80]
    return "non-zero exit"


def apply(path, old, new):
    with open(path, encoding="utf8") as f:
        text = f.read()
    if text.count(old) != 1:
        raise SystemExit(f"mutation does not apply exactly once in {path}: {old!r}")
    with open(path, "w", encoding="utf8") as f:
        f.write(text.replace(old, new))
    return text


def compile_theories(work):
    """Returns the name of the first theory that fails, or None."""
    for name in THEORIES:
        code, _ = run(["rocq", "compile", "-Q", "theories", "NanoFahr", f"theories/{name}.v"], work, 300)
        if code != 0:
            return name
    return None


def main():
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    scratch = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="nf_mutation")
    work = os.path.join(scratch, "work")
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree(root, work, ignore=shutil.ignore_patterns(".git", "build", "*.vo", "*.vos", "*.vok", "*.glob", ".*.aux"))

    # Without this, proofs that were already broken would make every spec mutant
    # look caught.
    code, out = run(["make", "-j4", "all"], work, 1500)
    if code != 0:
        print(f"FAIL baseline: proofs and tests must pass first: {first_error(out)}")
        return 1
    print("baseline: proofs, axiom check and tests all pass", flush=True)

    survived = []

    def report(kind, name, caught, why):
        print(f"{'caught  ' if caught else 'SURVIVED'} {kind}: {name}" + (f"  [{why}]" if why else ""), flush=True)
        if not caught:
            survived.append(f"{kind}: {name}")

    # Faults in the checks themselves.
    conf = ["python3", "tests/conformance.py", "--ref", "build/nf_ref", "--vm", "build/nf_run"]
    code, _ = run(conf + ["--count", "0"], work, 120)
    report("check", "coverage rejects a run with no random programs", code == 1, "")
    code, _ = run(conf + ["--loops", "0"], work, 120)
    report("check", "coverage rejects a run with no long programs", code == 1, "")
    interp = os.path.join(work, "build/interp.c.lines")
    with open(interp) as f:
        saved_lines = f.read()
    with open(interp, "w") as f:
        f.write("")
    code, _ = run(["make", "interp"], work, 120)
    report("check", "interpreter step rejects an empty vector list", code != 0, "")
    with open(interp, "w") as f:
        f.write(saved_lines)
    path = os.path.join(work, "theories/Encoding.v")
    original = apply(path, "Proof. unfold is_byte, imm_of_bytes. intros. lia. Qed.", "Proof. Admitted.")
    code, _ = run(["make", "check-axioms"], work, 300)
    report("check", "axiom check rejects an unfinished proof", code != 0, "")
    with open(path, "w", encoding="utf8") as f:
        f.write(original)
    if compile_theories(work) is not None:
        print("FAIL could not restore the proofs in the scratch copy")
        return 1

    for rel, name, old, new in C_MUTANTS:
        path = os.path.join(work, rel)
        original = apply(path, old, new)
        code, out = run(["make", "test"], work, 180)
        caught = code != 0
        why = "" if not caught else ("timed out" if code is None else first_error(out))
        report(os.path.basename(rel), name, caught, why)
        with open(path, "w", encoding="utf8") as f:
            f.write(original)

    for rel, name, old, new, expected in SPEC_MUTANTS:
        path = os.path.join(work, rel)
        original = apply(path, old, new)
        failed_in = compile_theories(work)
        report("spec", f"{name} -> {expected}", failed_in == expected,
               "" if failed_in == expected else f"failed in {failed_in}, expected {expected}")
        with open(path, "w", encoding="utf8") as f:
            f.write(original)

    for name, old, new in C_PROOF_MUTANTS:
        path = os.path.join(work, VM)
        original = apply(path, old, new)
        code, out = run(["make", "-j4", "c-proofs"], work, 900)
        report("c proof", name, code != 0, first_error(out) if code != 0 else "")
        with open(path, "w", encoding="utf8") as f:
            f.write(original)
    code, out = run(["make", "-j4", "c-proofs"], work, 900)
    if code != 0:
        print(f"FAIL C proofs do not pass after restoring the VM: {first_error(out)}")
        return 1

    # An unfinished C proof compiles, so only the axiom check can catch it.
    path = os.path.join(work, "theories/vst/Rep.v")
    original = apply(path, "Proof. reflexivity. Qed.\n\nLemma mem_size_range",
                     "Proof. Admitted.\n\nLemma mem_size_range")
    code, _ = run(["make", "-j4", "check-axioms"], work, 900)
    report("check", "C axiom check rejects an unfinished proof", code != 0, "")
    with open(path, "w", encoding="utf8") as f:
        f.write(original)
    code, out = run(["make", "-j4", "check-axioms"], work, 900)
    if code != 0:
        print(f"FAIL axiom check does not pass after restoring: {first_error(out)}")
        return 1

    # Everything restored, so the suite must pass again. This also shows the mutants
    # above were not caught merely because something had been left broken.
    if compile_theories(work) is not None:
        print("FAIL proofs do not pass after restoring the scratch copy")
        return 1
    code, out = run(["make", "test"], work, 300)
    if code != 0:
        print(f"FAIL tests do not pass after restoring the scratch copy: {first_error(out)}")
        return 1
    print("control: restored copy passes again")

    total = 5 + len(C_MUTANTS) + len(SPEC_MUTANTS) + len(C_PROOF_MUTANTS)
    print(f"{total - len(survived)} of {total} caught")
    if survived:
        print("FAIL survived:\n  " + "\n  ".join(survived))
        return 1
    print("PASS mutation")
    return 0


if __name__ == "__main__":
    sys.exit(main())
