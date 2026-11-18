#!/usr/bin/env python3
"""Checks the multi-instance layer on the compiled binary.

Three things, each of which has to be able to fail:
- agreement: the VM gives the same result as sys_step in hol/machineScript.sml
- non-interference: with no capabilities held by the others, changing the others
  leaves instance 0 and the world exactly as they were, as non_interference says
- control: when the others do hold capabilities the channel really exists. Without
  this, the previous check could pass because the test never exercised the host.

usage: system.py --ref BIN --vm BIN [--vm BIN ...]
"""

import argparse
import random
import subprocess
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import conformance as c  # noqa: E402

MIN_SYSTEMS = 300
TRIALS = 200


def to_line(sched, instances):
    return ",".join(map(str, sched)) + ";" + ";".join(c.to_line(v) for v in instances)


def schedule(rng, count, length):
    return [rng.randrange(count) for _ in range(length)]


def run_all(binary, args, lines):
    done = subprocess.run([binary, *args], input="\n".join(lines) + "\n", capture_output=True, text=True)
    if done.returncode != 0:
        raise SystemExit(f"FAIL {binary} exited {done.returncode}\n{done.stderr[:1000]}")
    return done.stdout.splitlines()


def split_results(out, counts):
    """One list of per-instance lines, plus the world, for each system."""
    results = []
    at = 0
    for n in counts:
        results.append((out[at:at + n], out[at + n]))
        at += n + 1
    if at != len(out):
        raise SystemExit(f"FAIL expected {at} output lines, got {len(out)}")
    return results


def host_using_instance(rng):
    """Calls the host in a loop and stores what it answers, so it can see the world."""
    return (64, 300, 0b1, c.li(1, 3) + c.li(2, 5) + c.li(3, rng.randrange(5, 30)) + c.li(4, 1)
            + c.ins(64, imm=0) + c.ins(34, 0, 5) + c.ins(17, 3, 3, 4) + c.ins(49, 3, imm=4) + c.ins(1, 0))


def noisy_instance(rng, mask):
    """Calls the host repeatedly as well, holding whatever capabilities mask gives it."""
    return (16, 300, mask, c.li(1, rng.randrange(100)) + c.ins(64, imm=0) + c.ins(48, imm=1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--vm", action="append", required=True)
    ap.add_argument("--count", type=int, default=400)
    ap.add_argument("--seed", type=int, default=20261103)
    args = ap.parse_args()
    if args.count < MIN_SYSTEMS:
        print(f"FAIL system: only {args.count} systems, need {MIN_SYSTEMS}")
        return 1

    rng = random.Random(args.seed)
    ok = True

    # Agreement with the specification.
    lines, counts = [], []
    for _ in range(args.count):
        n = rng.randrange(1, 5)
        insts = [c.loop_vector(rng) if rng.random() < 0.4 else c.random_vector(rng) for _ in range(n)]
        lines.append(to_line(schedule(rng, n, rng.randrange(1, 400)), insts))
        counts.append(n)
    want = run_all(args.ref, ["--sys"], lines)
    for binary in args.vm:
        got = run_all(binary, [], lines)
        if got == want:
            print(f"PASS system {binary}: {args.count} systems match sys_step")
        else:
            first = next(i for i, (g, w) in enumerate(zip(got, want)) if g != w)
            print(f"FAIL system {binary}: first difference at output line {first}\n  got  {got[first]}\n  want {want[first]}")
            ok = False
    if len({line for line in want if " " not in line}) < 5:
        print("FAIL system: the shared world barely varied, so the host was hardly used")
        ok = False

    # Non-interference, on the binary itself.
    pairs, control = [], []
    for _ in range(TRIALS):
        victim = host_using_instance(rng)
        sched = schedule(rng, 3, 300)
        for out, mask in ((pairs, 0), (control, 1)):
            out.append(to_line(sched, [victim, noisy_instance(rng, mask), noisy_instance(rng, mask)]))
            out.append(to_line(sched, [victim, noisy_instance(rng, mask), c.random_vector(rng)[:2] + (mask,) + (c.li(1, 9) + c.ins(64, imm=0) + c.ins(1, 0),)]))
    for binary in [args.ref, *args.vm]:
        flags = ["--sys"] if binary == args.ref else []
        results = split_results(run_all(binary, flags, pairs), [3] * len(pairs))
        changed = sum(1 for a, b in zip(results[0::2], results[1::2]) if a[0][0] != b[0][0] or a[1] != b[1])
        if changed:
            print(f"FAIL non-interference {binary}: instance 0 or the world changed in {changed} of {TRIALS} trials")
            ok = False
        else:
            print(f"PASS non-interference {binary}: instance 0 identical across {TRIALS} trials")
        results = split_results(run_all(binary, flags, control), [3] * len(control))
        changed = sum(1 for a, b in zip(results[0::2], results[1::2]) if a[0][0] != b[0][0])
        if changed < TRIALS // 2:
            print(f"FAIL control {binary}: others holding capabilities changed instance 0 in only {changed} of {TRIALS} trials")
            ok = False
        else:
            print(f"PASS control {binary}: with capabilities the others do reach instance 0, in {changed} of {TRIALS} trials")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
