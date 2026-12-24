#!/usr/bin/env python3
"""Golden-diff for the memory-model emitted-bytecode pin (hol/mem/memEmitScript.sml).

Guards against drift between frc's emitted GC/alloc/free/defrag bytecode and the pinned HOL `canonical_prog`. Three
checks, innermost first:

  1. transcription: re-run gen_emit.py on canonical.asm and assert its HOL output is byte-identical to the
     `canonical_prog` Definition block embedded in ../memEmitScript.sml -- so the committed literal provably came from
     the generator, never hand-edited.
  2. encoding: assemble the generated stream with gen_emit's 8-byte encoder and assert it equals the code section of
     canonical.nfb (nfas's own output) -- so the HOL asm1 encoding matches the real assembler, byte for byte.
  3. frc drift (only when a Fahr checkout at the pinned commit and microFahr's mfc are available): rebuild frc at the
     pin, re-emit canonical.asm from canonical.fahr, and assert it matches the committed canonical.asm. This is the
     real drift guard; it is skipped with a notice when the toolchain is absent (checks 1-2 still run).

Pin commit is read from ./PIN. Bumping the pin => regenerate canonical.asm/.nfb + the HOL literal and re-prove.

  golden_emit.py            run checks 1-2 (+3 if FAHR_DIR and mfc are present)
  FAHR_DIR=/path/to/Fahr MFC=/path/to/mfc golden_emit.py    force check 3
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
NFB_HEADER = 56   # NFAH header; code section is nfb[56:]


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
    print("  [1/3] transcription: HOL canonical_prog == gen_emit(canonical.asm)  (%d instrs)" % len(instrs))
    return instrs, labels


def check_encoding(instrs, labels):
    mine = gen_emit.assemble(instrs, labels)
    code = open(NFB, "rb").read()[NFB_HEADER:]
    if mine != code:
        n = min(len(mine), len(code))
        off = next((i for i in range(0, n, 8) if mine[i:i + 8] != code[i:i + 8]), None)
        fail("assembled bytes != nfas code section (len %d vs %d, first diff at instr %s)"
             % (len(mine), len(code), off // 8 if off is not None else "end"))
    print("  [2/3] encoding: assemble(canonical_prog) == nfas code section  (%d bytes)" % len(mine))


def check_frc_drift():
    fahr = os.environ.get("FAHR_DIR")
    mfc = os.environ.get("MFC")
    if not fahr or not mfc:
        print("  [3/3] frc drift: SKIPPED (set FAHR_DIR and MFC to rebuild frc@%s and re-emit)" % PIN[:12])
        return
    head = subprocess.run(["git", "-C", fahr, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        fail("FAHR_DIR is at %s, not the pin %s; check out the pin to run check 3" % (head[:12], PIN[:12]))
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
             "regenerate the pin and re-prove" % PIN[:12])
    print("  [3/3] frc drift: frc@%s re-emit == committed canonical.asm" % PIN[:12])


def main():
    print("golden_emit: memory-model emitted pin, Fahr commit %s" % PIN)
    instrs, labels = check_transcription()
    check_encoding(instrs, labels)
    check_frc_drift()
    print("golden_emit: OK")


if __name__ == "__main__":
    main()
