#!/usr/bin/env python3
"""Golden-diff for the memory-model emitted-bytecode pin (hol/mem/memEmitScript.sml).

Guards against drift between frc's emitted GC/alloc/free/defrag bytecode and the pinned HOL `canonical_prog`. There are
two guards, deliberately separated so the build-time one is self-contained (no Fahr toolchain) and the heavy frc-rebuild
one runs only at the pin-bump boundary:

BUILD-TIME GUARD (default; runs in `make test`, pure Python, no Fahr; fails the build on drift):
  1. transcription: re-run gen_emit.py on the committed canonical.asm and assert its HOL output is byte-identical to the
     `canonical_prog` Definition block embedded in ../memEmitScript.sml -- so the committed literal provably came from the
     generator, never hand-edited.
  2. encoding: assemble the generated stream with gen_emit's 8-byte encoder and assert it equals the COMMITTED golden
     byte file -- the code section of canonical.nfb (nfas's own output at the pin, 10880 bytes) -- so the pinned HOL
     `canonical_prog` cannot silently drift from the golden bytes, every build, without the assembler present.

PERIODIC / PIN-BUMP GUARD (only with --frc-drift, or when FAHR_DIR+MFC are set; heavy -- rebuilds frc):
  3. frc drift: rebuild frc at the pinned commit, re-emit canonical.asm from canonical.fahr, and assert it still matches
     the committed canonical.asm. This is the real frc-drift guard. Rebuilding frc is too heavy for per-build CI, so it
     is NOT part of the build-time guard; run it when bumping the pin or on a schedule.

BUMPING THE PIN (reproducible from the committed canonical.fahr + gen_emit.py + golden byte file):
  1. check out Fahr at the new SHA; `frc asm canonical.fahr > canonical.asm`; refresh canonical.nfb (nfas canonical.asm).
  2. `gen_emit.py canonical.asm` and paste its block into memEmitScript.sml (update canonical_prog + entry PCs).
  3. write the new SHA into ./PIN; re-prove (cd hol/mem && Holmake); run this script with --frc-drift to confirm.

  golden_emit.py              build-time guard only (checks 1-2)
  golden_emit.py --frc-drift  also run the frc-rebuild guard (needs FAHR_DIR and MFC)
  FAHR_DIR=/path MFC=/path golden_emit.py   same as --frc-drift
Exit 0 all pass, 1 on any mismatch, 2 on a setup problem.
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)   # so `import gen_emit` works even under `python3 -I`
import gen_emit
PIN = open(os.path.join(HERE, "PIN")).read().strip()
ASM = os.path.join(HERE, "canonical.asm")
NFB = os.path.join(HERE, "canonical.nfb")
FAHR_SRC = os.path.join(HERE, "canonical.fahr")
SCRIPT = os.path.join(HERE, "..", "memEmitScript.sml")
NFB_HEADER = 56   # NFAH header; the golden code section is nfb[56:]


def fail(msg):
    sys.stderr.write("golden_emit: FAIL: %s\n" % msg)
    sys.exit(1)


def check_transcription():
    instrs, labels = gen_emit.parse(ASM)
    generated = gen_emit.emit_hol(instrs, labels).strip()
    script = open(SCRIPT).read()
    start = script.find("(* GENERATED from frc asm")
    end = script.find("*)", script.find("(* routine entry PCs:"))
    if start < 0 or end < 0:
        fail("could not locate the generated canonical_prog block in memEmitScript.sml")
    embedded = script[start:end + 2].strip()
    if embedded != generated:
        fail("memEmitScript.sml's canonical_prog block differs from gen_emit.py output "
             "(regenerate: gen_emit.py canonical.asm)")
    print("  [build-time 1/2] transcription: HOL canonical_prog == gen_emit(canonical.asm)  (%d instrs)" % len(instrs))
    return instrs, labels


def check_encoding(instrs, labels):
    mine = gen_emit.assemble(instrs, labels)
    code = open(NFB, "rb").read()[NFB_HEADER:]
    if mine != code:
        n = min(len(mine), len(code))
        off = next((i for i in range(0, n, 8) if mine[i:i + 8] != code[i:i + 8]), None)
        fail("assembled bytes != committed golden (nfas code section): len %d vs %d, first diff at instr %s"
             % (len(mine), len(code), off // 8 if off is not None else "end"))
    print("  [build-time 2/2] encoding: assemble(canonical_prog) == committed golden bytes  (%d bytes)" % len(mine))


def check_frc_drift():
    fahr = os.environ.get("FAHR_DIR")
    mfc = os.environ.get("MFC")
    if not fahr or not mfc:
        fail("--frc-drift needs FAHR_DIR (a Fahr checkout at %s) and MFC (path to microFahr's mfc)" % PIN[:12])
    head = subprocess.run(["git", "-C", fahr, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        fail("FAHR_DIR is at %s, not the pin %s; check out the pin to run the frc-drift guard" % (head[:12], PIN[:12]))
    files = [l[:-len(".mfahr")] for l in open(os.path.join(fahr, "frc", "sources.txt")).read().split("\n")
             if l.endswith(".mfahr")]
    frc_bin = os.path.join(fahr, "build", "frc")
    os.makedirs(os.path.dirname(frc_bin), exist_ok=True)
    subprocess.run([mfc] + [os.path.join(fahr, "frc", f + ".mfahr") for f in files] + ["-o", frc_bin], check=True)
    env = dict(os.environ, MFAHR=os.path.dirname(mfc))
    emitted = subprocess.run([os.path.join(fahr, "frc", "frc"), "asm", FAHR_SRC],
                             capture_output=True, text=True, env=env, check=True).stdout
    # Ignore ';' comment lines: frc echoes the input PATH in the header comment, which is irrelevant to the code.
    def code_only(text):
        return [ln for ln in text.splitlines() if not ln.lstrip().startswith(";")]
    if code_only(emitted) != code_only(open(ASM).read()):
        fail("frc@%s re-emitted canonical.fahr differs from committed canonical.asm -- frc has drifted; "
             "bump the pin (see this script's header) and re-prove" % PIN[:12])
    print("  [periodic] frc drift: frc@%s re-emit == committed canonical.asm" % PIN[:12])


def main():
    want_frc = "--frc-drift" in sys.argv[1:] or bool(os.environ.get("FAHR_DIR") and os.environ.get("MFC"))
    print("golden_emit: memory-model emitted pin, Fahr commit %s" % PIN)
    instrs, labels = check_transcription()
    check_encoding(instrs, labels)
    if want_frc:
        check_frc_drift()
    else:
        print("  [periodic] frc drift: not run (build-time guard only; pass --frc-drift with FAHR_DIR+MFC at a pin bump)")
    print("golden_emit: OK")


if __name__ == "__main__":
    main()
