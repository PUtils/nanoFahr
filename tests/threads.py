#!/usr/bin/env python3
"""Checks the threads runtime, hol/vm/rt/nf_threads.c, against hol/threadsScript.sml.

- directed: each thread operation on a program whose ending is worked out by hand from the model's definitions: messages, capacity 0,
  hand-over, shared blocks and their count, joins, refusals, and deadlock as an ending.
- determinism: random programs full of thread operations, each run under many schedules, one instruction at a time in a random order
  and on 1, 2, 4 and 8 cores at once. kahn_determinism says the ending is the same for all; the runtime must agree.
- control: the same programs with one world shared by every thread's host, which the theorem does not cover. Endings must then
  differ, or the determinism check could pass without the schedules ever mattering.

usage: threads.py --bin build/threads/threads_harness
"""

import argparse
import random
import struct
import subprocess
import sys

BASE = 65536
CHAN, SEND, MOVE, SEND_SHR, RECV, SPAWN, JOIN, SHARE, READ, CLONE, DROP = range(1, 12)
ERR = 2**64 - 1
UNDEFINED = 2**63
HALTED, BAD_PC, ILLEGAL, MEM_FAULT = 1, 2, 3, 4
MIN_SYSTEMS = 300
SCHEDULES = ["step 1", "step 2", "step 3", "step 4", "run 1", "run 2", "run 4", "run 8"]


def ins(op, a=0, b=0, c=0, imm=0):
    return struct.pack("<BBBBI", op, a, b, c, imm & 0xFFFFFFFF)


class Asm:
    """Instructions with labels: an immediate given as a string is the instruction number of that label."""

    def __init__(self):
        self.items, self.labels = [], {}

    def __call__(self, op, a=0, b=0, c=0, imm=0):
        self.items.append((op, a, b, c, imm))
        return self

    def label(self, name):
        self.labels[name] = len(self.items)
        return self

    def li(self, r, v):
        return self(2, r, imm=v)

    def store64(self, r, addr):  # mem[addr] := r, addr < 2^31, through r15
        return self.li(15, addr)(35, r, 15)

    def load64(self, r, addr):
        return self.li(15, addr)(33, r, 15)

    def word(self, addr, v):  # mem[addr] := v, a small value, through r14
        return self.li(14, v).store64(14, addr)

    def op(self, op, hostio=False):
        return self(65 if hostio else 64, imm=BASE + op)

    def halt(self, r):
        return self(1, r)

    def code(self):
        return b"".join(ins(op, a, b, c, self.labels[imm] if isinstance(imm, str) else imm) for op, a, b, c, imm in self.items)


def line(mode, code, mem=256, fuel=200000, io_cap=64):
    return f"{mode} 0 {mem} {fuel} {io_cap} {code.hex() or '-'}".replace(" 0 ", " 0 ", 1)


def run(binary, lines):
    done = subprocess.run([binary], input="\n".join(lines) + "\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        raise SystemExit(f"FAIL {binary} exited {done.returncode}\n{done.stderr[:2000]}")
    endings, cur = [], []
    for ln in done.stdout.splitlines():
        cur.append(ln)
        if ln.startswith("E "):
            endings.append(cur)
            cur = []
    if len(endings) != len(lines):
        raise SystemExit(f"FAIL expected {len(lines)} endings, got {len(endings)}")
    return endings


def parse(ending):
    """{name: (status, halt, pc, fuel, regs, memhash, handles)}, channels, live blocks, answer."""
    threads, chans, blocks, rc = {}, {}, None, None
    for ln in ending:
        f = ln.split()
        if f[0] == "T":
            hi = f.index("h")
            threads[f[1]] = dict(status=int(f[2]), halt=int(f[3]), pc=int(f[4]), fuel=int(f[5]),
                                 regs=[int(x) for x in f[6:22]], mem=int(f[22]), handles=f[hi + 1:])
        elif f[0] == "C":
            chans[f[1]] = dict(cap=int(f[2]), sent=int(f[3]), recvd=int(f[4]), tx=f[5], rx=f[6])
        elif f[0] == "B":
            blocks = int(f[1])
        elif f[0] == "E":
            rc = int(f[1])
    return threads, chans, blocks, rc


def system(mode, seed, cores, code, mem=256, fuel=200000, io_cap=64):
    return f"{mode} {seed} {cores} {mem} {fuel} {io_cap} {code.hex() or '-'}"


def modes(code, **kw):
    out = []
    for i, s in enumerate(SCHEDULES):
        kind, n = s.split()
        out.append(system(kind, 1000 + i * 7919, int(n), code, **kw) if kind == "step" else system(kind, 0, int(n), code, **kw))
    return out


# ---- Directed: endings worked out from the model ----

def spawn(a, entry, fuel, handles, at=128):
    """Spawns a child at entry with fuel and the given handles (registers or small constants), words from mem[at]."""
    a.word(at, fuel) if fuel < 2**31 else None
    for i, h in enumerate(handles):
        if isinstance(h, str):  # a register name "rN"
            a.store64(int(h[1:]), at + 8 * (i + 1))
        else:
            a.word(at + 8 * (i + 1), h)
    return a.li(1, at).li(2, 8 * (1 + len(handles))).li(5, entry).op(SPAWN, True)


def producer_consumer():
    """The parent sends 0..9 on a channel of capacity 4; the child adds them up and halts with the sum, which the join returns."""
    a = Asm()
    a.li(1, 4).op(CHAN)                                   # tx 0, rx 1
    spawn(a, "child", 1000, [1])                          # child 2
    a.li(10, 0).li(11, 10).li(12, 1).label("loop")
    a.store64(10, 16).li(1, 16).li(2, 8).li(5, 0).op(SEND, True)
    a(16, 10, 10, 12)(24, 13, 10, 11)(49, 13, imm="loop")
    a.li(1, 2).op(JOIN).halt(0)
    a.label("child").li(9, 0).li(10, 0).li(11, 10).li(12, 1).label("cl")
    a.li(3, 32).li(4, 8).li(5, 0).op(RECV, True).load64(8, 32)(16, 9, 9, 8)
    a(16, 10, 10, 12)(24, 13, 10, 11)(49, 13, imm="cl").halt(9)
    def check(t, c, b, rc):
        root = t["[]"]
        return rc == 0 and root["status"] == HALTED and root["halt"] == 45 and root["regs"][1] == HALTED and len(t) == 1 \
            and not c and b == 0
    return "producer and consumer", a.code(), check


def rendezvous(cap):
    """Two threads each send on one channel and then receive on the other. With capacity 0 each waits for its message to be taken
    before receiving: a deadlock, an ending with both still running. With capacity 1 both finish."""
    a = Asm()
    a.li(1, cap).op(CHAN).li(1, cap).op(CHAN)             # c1: tx 0, rx 1; c2: tx 2, rx 3
    spawn(a, "child", 1000, [3, 1])                       # the child gets c2's rx as 0 and c1's rx as 1; child number 4
    a.word(16, 7).li(1, 16).li(2, 8).li(5, 0).op(SEND, True)       # send on c1
    a.li(3, 24).li(4, 8).li(5, 2).op(SEND, True)                   # (r1, r2 kept) send on c2 as well, then wait for the child
    a.li(1, 4).op(JOIN).halt(0)
    a.label("child").li(3, 32).li(4, 8).li(5, 0).op(RECV, True).li(5, 1).op(RECV, True).load64(9, 32).halt(9)
    def check(t, c, b, rc):
        root = t["[]"]
        if cap == 0:
            # The parent's first send is taken only after the child has received on c2, which the parent sends on only after
            # its first message is taken: both wait.
            return rc == 1 and root["status"] == 0 and t["[4]"]["status"] == 0
        return rc == 0 and root["status"] == HALTED and root["halt"] == 7
    return f"rendezvous capacity {cap}", a.code(), check


def hand_over():
    """The parent hands 16 bytes to the child. Its own copy then reads as the Undefined word; the child gets the bytes as they were."""
    a = Asm()
    a.li(1, 1).op(CHAN)
    spawn(a, "child", 1000, [1])                          # child 2
    a.word(48, 1234).word(56, 5678).li(1, 48).li(2, 16).li(5, 0).op(MOVE, True)
    a.load64(9, 48).load64(10, 56)
    a.li(1, 2).op(JOIN).halt(0)
    a.label("child").li(3, 64).li(4, 16).li(5, 0).op(RECV, True).load64(9, 64).load64(10, 72)(16, 9, 9, 10).halt(9)
    def check(t, c, b, rc):
        root = t["[]"]
        return rc == 0 and root["halt"] == 1234 + 5678 and root["regs"][9] == UNDEFINED and root["regs"][10] == UNDEFINED
    return "hand-over", a.code(), check


def shared(drop):
    """A frozen block, cloned and sent to two children, which read it. Whether they drop their handles or just halt holding them, the
    block is freed once the last holder lets go: no block is left."""
    a = Asm()
    a.word(16, 4242).li(1, 16).li(2, 8).op(SHARE, True)   # block handle 0
    a.li(1, 0).op(CLONE)                                  # handle 1
    a.li(1, 1).op(CHAN).li(1, 1).op(CHAN)                 # c1 tx 2 rx 3, c2 tx 4 rx 5
    spawn(a, "child", 1000, [3])                          # child 6
    spawn(a, "child", 1000, [5])                          # child 7
    a.li(1, 2).li(2, 0).op(SEND_SHR).li(1, 4).li(2, 1).op(SEND_SHR)
    a.li(1, 6).op(JOIN)(3, 9, 0).li(1, 7).op(JOIN)(16, 9, 9, 0).halt(9)
    a.label("child").li(3, 0).li(4, 0).li(5, 0).op(RECV, True)            # r0 1, r1 the handle
    a(3, 5, 1).li(1, 0).li(3, 32).li(4, 8).op(READ, True).load64(9, 32)
    if drop:
        a(3, 1, 5).op(DROP)
    a.halt(9)
    def check(t, c, b, rc):
        return rc == 0 and t["[]"]["halt"] == 8484 and b == 0
    return f"shared block, {'dropped' if drop else 'held to the end'}", a.code(), check


def gone_receiver():
    """A shared block sent to a receiving end that is then dropped, and another sent after: both references go with it."""
    a = Asm()
    a.word(16, 1).li(1, 16).li(2, 8).op(SHARE, True).li(1, 0).op(CLONE)   # handles 0, 1
    a.li(1, 4).op(CHAN)                                                    # tx 2, rx 3
    a.li(1, 2).li(2, 0).op(SEND_SHR).li(1, 3).op(DROP).li(1, 2).li(2, 1).op(SEND_SHR)
    a.li(9, 1).halt(9)
    def check(t, c, b, rc):
        return rc == 0 and b == 0 and t["[]"]["halt"] == 1
    return "messages to a gone receiving end", a.code(), check


def refusals():
    """Answers to refused operations: a receive into too small a room, a join of no child, a spawn wanting more fuel than there is,
    a send on a receiving end, and a read of a handle that is not a block."""
    a = Asm()
    a.li(1, 2).op(CHAN)                                   # tx 0, rx 1
    a.word(16, 99).word(24, 98).li(1, 16).li(2, 16).li(5, 0).op(SEND, True)
    a.li(3, 32).li(4, 8).li(5, 1).op(RECV, True)(3, 6, 0)(3, 7, 1)      # 16 bytes into 8: r0 2, r1 16
    a.li(1, 9).op(JOIN)(3, 8, 0)                                          # no child 9: err
    a.word(128, 2**30).li(1, 128).li(2, 8).li(5, 0).op(SPAWN, True)(3, 9, 0)   # 2^30 fuel: err
    a.li(1, 16).li(2, 8).li(5, 1).op(SEND, True)(3, 10, 0)              # send on rx: err
    a.li(1, 0).li(3, 32).li(4, 8).li(5, 0).op(READ, True)(3, 11, 0)     # read of tx: err
    a.li(3, 32).li(4, 16).li(5, 1).op(RECV, True).load64(12, 40).halt(12)
    def check(t, c, b, rc):
        r = t["[]"]["regs"]
        return rc == 0 and r[6] == 2 and r[7] == 16 and r[8] == ERR and r[9] == ERR and r[10] == ERR and r[11] == ERR \
            and t["[]"]["halt"] == 98
    return "refusals", a.code(), check


def range_trap():
    """A send whose bytes lie outside memory traps MemFault, with the pc at the send."""
    a = Asm()
    a.li(1, 1).op(CHAN).li(1, 250).li(2, 16).li(5, 0).op(SEND, True).halt(0)
    def check(t, c, b, rc):
        return rc == 0 and t["[]"]["status"] == MEM_FAULT and t["[]"]["pc"] == 5
    return "range trap", a.code(), check


def lone_receive():
    """A receive that nothing will ever answer: the ending is a deadlock."""
    a = Asm()
    a.li(1, 1).op(CHAN).li(3, 0).li(4, 8).li(5, 1).op(RECV, True).halt(0)
    def check(t, c, b, rc):
        return rc == 1 and t["[]"]["status"] == 0
    return "deadlock", a.code(), check


DIRECTED = [producer_consumer, lambda: rendezvous(0), lambda: rendezvous(1), hand_over, lambda: shared(True),
            lambda: shared(False), gone_receiver, refusals, range_trap, lone_receive]


# ---- Random systems ----

def random_program(rng):
    """Code that every thread runs from a different entry: arithmetic, memory, branches and thread operations, with handles, child
    numbers and lengths in the small ranges where they mean something."""
    a = Asm()
    n = rng.randrange(24, 64)
    entries = sorted(rng.sample(range(n), 4))
    for i in range(n):
        if i in entries:
            a.label(f"e{entries.index(i)}")
        k = rng.random()
        if k < 0.30:
            a(rng.choice([16, 17, 18, 19, 20, 21]), rng.randrange(6, 14), rng.randrange(6, 14), rng.randrange(6, 14))
        elif k < 0.40:
            a.li(rng.randrange(6, 14), rng.randrange(0, 300))
        elif k < 0.48:
            a(rng.choice([33, 35]), rng.randrange(6, 14), 0, imm=8 * rng.randrange(0, 24))
        elif k < 0.55:
            a(49, rng.randrange(6, 14), imm=rng.randrange(0, n))
        elif k < 0.58:
            a.halt(rng.randrange(6, 14))
        elif k < 0.64:
            a(64, imm=rng.randrange(0, 4))
            a(3, rng.randrange(6, 14), 0)
        else:
            op = rng.choice([CHAN, CHAN, SEND, MOVE, SEND_SHR, RECV, RECV, SPAWN, JOIN, SHARE, READ, CLONE, DROP])
            if op == SPAWN:
                a.word(160, rng.randrange(20, 400))
                hs = rng.sample(range(6), rng.randrange(0, 3))
                for j, h in enumerate(hs):
                    a.word(168 + 8 * j, h)
                a.li(1, 160).li(2, 8 * (1 + len(hs))).li(5, f"e{rng.randrange(4)}").op(SPAWN, True)
            elif op in (CHAN,):
                a.li(1, rng.choice([0, 1, 2, 4])).op(CHAN)
            elif op in (SEND, MOVE):
                a.li(1, 8 * rng.randrange(0, 16)).li(2, rng.choice([0, 1, 8, 16])).li(5, rng.randrange(0, 6)).op(op, True)
            elif op == SEND_SHR:
                a.li(1, rng.randrange(0, 6)).li(2, rng.randrange(0, 6)).op(op)
            elif op == RECV:
                a.li(3, 8 * rng.randrange(0, 16)).li(4, rng.choice([0, 8, 16])).li(5, rng.randrange(0, 6)).op(op, True)
            elif op == JOIN:
                a.li(1, rng.randrange(0, 8)).op(op)
            elif op == SHARE:
                a.li(1, 8 * rng.randrange(0, 16)).li(2, rng.choice([0, 8, 16])).op(op, True)
            elif op == READ:
                a.li(1, rng.randrange(0, 12)).li(3, 8 * rng.randrange(0, 16)).li(4, 8).li(5, rng.randrange(0, 6)).op(op, True)
            else:
                a.li(1, rng.randrange(0, 6)).op(op)
            a(3, rng.randrange(6, 14), 0)
    a.halt(6)
    return a.code()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", required=True)
    ap.add_argument("--count", type=int, default=400)
    ap.add_argument("--seed", type=int, default=20261214)
    args = ap.parse_args()
    if args.count < MIN_SYSTEMS:
        print(f"FAIL threads: only {args.count} systems, need {MIN_SYSTEMS}")
        return 1
    ok = True

    for make in DIRECTED:
        name, code, check = make()
        endings = run(args.bin, modes(code))
        parsed = [parse(e) for e in endings]
        if any(e != endings[0] for e in endings):
            print(f"FAIL threads {name}: the ending depends on the schedule")
            ok = False
        elif not check(*parsed[0]):
            print(f"FAIL threads {name}: unexpected ending\n  " + "\n  ".join(endings[0]))
            ok = False
        else:
            print(f"PASS threads {name}")

    rng = random.Random(args.seed)
    programs = [random_program(rng) for _ in range(args.count)]
    lines = [m for code in programs for m in modes(code, fuel=rng.randrange(200, 3000))]
    endings = run(args.bin, lines)
    k = len(SCHEDULES)
    differ, threads, chans, ops_done, deadlocks = 0, 0, 0, 0, 0
    for i in range(args.count):
        group = endings[i * k:(i + 1) * k]
        if any(e != group[0] for e in group):
            differ += 1
            if differ == 1:
                j = next(j for j, e in enumerate(group) if e != group[0])
                print(f"FAIL threads determinism: system {i} differs under {SCHEDULES[j]}\n  "
                      + "\n  ".join(group[0]) + "\n  vs\n  " + "\n  ".join(group[j]))
        t, c, _, rc = parse(group[0])
        threads += len(t)
        chans += len(c)
        deadlocks += rc == 1
    if differ:
        print(f"FAIL threads determinism: {differ} of {args.count} systems end differently under different schedules")
        ok = False
    else:
        print(f"PASS threads determinism: {args.count} systems, each the same under {k} schedules "
              f"({threads} threads and {chans} channels left at the endings, {deadlocks} deadlocks)")
    if threads < args.count + args.count // 4 or chans < args.count // 4 or deadlocks < 10:
        print("FAIL threads determinism: the systems barely used threads, channels or waiting")
        ok = False

    # The control: one world for every thread's host.
    lines = [m.replace("step ", "stepshared ", 1).replace("run ", "runshared ", 1)
             for code in programs for m in modes(code, fuel=2000)]
    endings = run(args.bin, lines)
    n = len(programs)
    differ = sum(1 for i in range(n) if any(e != endings[i * k] for e in endings[i * k:(i + 1) * k]))
    if differ < n // 40:
        print(f"FAIL threads control: with a shared world only {differ} of {n} systems depended on the schedule")
        ok = False
    else:
        print(f"PASS threads control: with a shared world {differ} of {n} systems depended on the schedule")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
