# Times the four workloads in Python 3, Lua and LuaJIT, best of RUNS, in the child's CPU time (user and system), each run's output
# checked against the value the VM's program halts with (the same that bench/native.c returns). An interpreter that is not installed
# is skipped. Usage, from this directory: python3 run.py [RUNS]
import os, resource, shutil, subprocess, sys
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 5
EXPECT = {"sieve": "6542", "matmul": "1084258", "fib": "9227465", "hash": "5007957860701976973"}
here = os.path.dirname(os.path.abspath(__file__))
interps = [("python", [sys.executable], "py"), ("lua", [shutil.which("lua5.4") or shutil.which("lua") or ""], "lua"),
           ("luajit", [shutil.which("luajit") or ""], "lua")]
for name, cmd, ext in interps:
    if not cmd[0]:
        print("%s: not installed" % name)
        continue
    v = subprocess.run(cmd + (["-V"] if name == "python" else ["-v"]), capture_output=True, text=True)
    print("%s: %s" % (name, (v.stdout + v.stderr).strip().splitlines()[0]))
print("%-7s %-7s %9s %s" % ("program", "interp", "best s", "check"))
bad = 0
for prog in ["sieve", "matmul", "fib", "hash"]:
    for name, cmd, ext in interps:
        if not cmd[0]:
            continue
        f = os.path.join(here, prog + ("_jit" if name == "luajit" and prog == "hash" else "") + "." + ext)
        best, ok = 1e9, True
        for r in range(RUNS):
            u0 = resource.getrusage(resource.RUSAGE_CHILDREN)
            out = subprocess.run(cmd + [f], capture_output=True, text=True)
            u1 = resource.getrusage(resource.RUSAGE_CHILDREN)
            t = (u1.ru_utime - u0.ru_utime) + (u1.ru_stime - u0.ru_stime)
            best = min(best, t)
            ok &= out.returncode == 0 and out.stdout.strip() == EXPECT[prog]
            if not ok:
                print("%s %s: got %r %r" % (prog, name, out.stdout.strip(), out.stderr.strip()[-300:]))
                break
        bad |= not ok
        print("%-7s %-7s %9.3f %s" % (prog, name, best, "ok" if ok else "MISMATCH"))
sys.exit(bad)
