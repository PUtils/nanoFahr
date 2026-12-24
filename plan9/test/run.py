#!/usr/bin/env python3
"""Builds nfrun inside 9front with 9front's own compilers and checks it against the native build of the same C, from the repository
root:

  plan9/test/run.py --arch amd64 --image 9front-11952.amd64.qcow2
  plan9/test/run.py --arch arm64 --image 9front-11952.arm64.qcow2

The image is one of 9front's ready-installed QEMU disks (https://9front.org/iso/), unpacked; it is never written, as QEMU runs on an
overlay next to it. On the host, it builds nfas and assembles bench/programs, then builds web/test/files.c and web/test/vectors.c
with cc, the references. It boots the image with its console on the serial line this script holds, logs in as glenda, fetches the
sources over QEMU's user network from a web server this script runs on 127.0.0.1, runs mk, and then:

  - each benchmark through $O.out --stats, whose first line must equal what web/test/files.c prints for the same file;
  - the conformance vectors of hol/vm/test/compare.py, sel included, through $O.vectors, whose output must equal web/test/vectors.c's.

The native build is this test's oracle; web/test/run.sh checks it against the HOL4 reference. Set NFHOL_REF (as hol/vm/test/run.sh
writes it) and this script confirms the two agree on the vectors here too, so the chain Plan 9 == native == reference is checked at once.

The outputs come back by HTTP POST to the same server. amd64 runs under TCG on any host that is not x86-64, which takes hours for the
benchmarks; arm64 runs under HVF or KVM on an Arm64 host. docs/plan9.md has the results.
"""
import argparse
import http.server
import io
import os
import re
import shutil
import subprocess
import sys
import tarfile
import threading
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "tests"))
import conformance  # noqa: E402

BENCH = ["sieve", "matmul", "fib", "hash"]
FUEL = 100000000000
SOURCES = ["plan9/mkfile", "plan9/nfrun.c", "plan9/nf_sqrt9.c", "plan9/include/nf9.h", "plan9/include/stdint.h",
           "plan9/include/stdlib.h", "plan9/test/vectors.c", "web/nf_vm.c", "web/nf_vm.h", "web/nfweb.c", "tools/nf_file.c",
           "tools/nf_file.h"]


def sh(*cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def references(work):
    """The benchmarks as .nfb files, and what the native build prints for them and for the vectors."""
    cc = os.environ.get("CC", "cc")
    flags = ["-std=c11", "-O2", "-ffp-contract=off"]
    sh(cc, *flags, "-Itools", "-o", f"{work}/nfas", "tools/nfas.c", "tools/nf_file.c", cwd=ROOT)
    sh(cc, *flags, "-Iweb", "-Itools", "-o", f"{work}/files", "web/test/files.c", "web/nfweb.c", "web/nf_vm.c", "web/nf_sqrt.c",
       "tools/nf_file.c", cwd=ROOT)
    sh(cc, *flags, "-Iweb", "-o", f"{work}/vectors", "web/test/vectors.c", "web/nf_vm.c", "web/nf_sqrt.c", cwd=ROOT)
    files = {}
    for p in BENCH:
        nfb = f"{work}/{p}.nfb"
        sh(f"{work}/nfas", f"bench/programs/{p}.nfahr", "-o", nfb, cwd=ROOT)
        data = open(nfb, "rb").read()
        # nfrun's limits: no limit on the code, 64 MiB of memory, 64 KiB of I/O, 16 capabilities, none allowed, the f64 module.
        line = f"{FUEL} {2**64 - 1} {64 << 20} {64 << 10} 16 1 {'00' * 16} {data.hex()}\n"
        files[p] = subprocess.run([f"{work}/files"], input=line, capture_output=True, text=True, check=True).stdout.strip()
    # The vectors compare.py runs, sel included, less those with more memory than its test buffer, as it leaves them out.
    dirs, rand, loops = conformance.generate(3000, 300, 20261102)
    kept = [v for v in dirs + rand + loops + conformance.sel_vectors() if v[0] <= 4 << 20]
    text = "\n".join(conformance.to_line(v) for v in kept) + "\n"
    open(f"{work}/vectors.txt", "w").write(text)
    want = subprocess.run([f"{work}/vectors"], input=text, capture_output=True, text=True, check=True).stdout
    # The native build is this test's oracle, and it is itself checked against the HOL4 reference by web/test/run.sh. When NFHOL_REF
    # points at that reference, confirm the two agree here too, so the chain Plan 9 == native == reference is checked in one run.
    ref = os.environ.get("NFHOL_REF")
    if ref and os.access(ref, os.X_OK):
        if not conformance.oracle_knows_sel(ref):
            sys.exit(f"the reference {ref} rejects opcode 40, so it predates sel; rebuild it (hol/vm/test/run.sh)")
        refout = subprocess.run([ref], input=text, capture_output=True, text=True, check=True).stdout
        if refout != want:
            sys.exit(f"the native build disagrees with the HOL4 reference {ref} on the vectors; rebuild both from the same source")
        print(f"the native build agrees with the HOL4 reference on all {len(kept)} vectors")
    return files, want, len(kept)


def stage(work):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as t:
        for f in SOURCES:
            t.add(os.path.join(ROOT, f), arcname=f)
        for p in BENCH:
            t.add(f"{work}/{p}.nfb", arcname=f"bench/{p}.nfb")
    open(f"{work}/nf.tar", "wb").write(buf.getvalue())


def serve(work):
    """GET serves the work directory; POST /NAME stores the body as work/out/NAME."""
    shutil.rmtree(f"{work}/out", ignore_errors=True)
    os.makedirs(f"{work}/out")

    class H(http.server.SimpleHTTPRequestHandler):
        def __init__(self, *a, **k):
            super().__init__(*a, directory=work, **k)

        def do_POST(self):
            if self.headers.get("Transfer-Encoding", "").lower() == "chunked":
                # hget -P sends a large body in chunks.
                data = b""
                while True:
                    n = int(self.rfile.readline().split(b";")[0].strip() or b"0", 16)
                    if n == 0:
                        while self.rfile.readline().strip():
                            pass
                        break
                    data += self.rfile.read(n)
                    self.rfile.readline()
            else:
                data = self.rfile.read(int(self.headers.get("Content-Length") or 0))
            open(f"{work}/out/{os.path.basename(self.path)}", "wb").write(data)
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b"ok\n")

        def log_message(self, *a):
            pass

    s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
    threading.Thread(target=s.serve_forever, daemon=True).start()
    return s.server_address[1]


class Guest:
    """QEMU with the guest's console on its stdin and stdout."""

    def __init__(self, cmd, log):
        self.p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.buf = b""
        self.pos = 0
        self.lock = threading.Lock()
        self.log = open(log, "wb", buffering=0)
        threading.Thread(target=self._read, daemon=True).start()

    def _read(self):
        while True:
            b = os.read(self.p.stdout.fileno(), 4096)
            if not b:
                return
            with self.lock:
                self.buf += b
            self.log.write(b)

    def send(self, s):
        # A serial console takes a character at a time.
        for c in s.encode():
            self.p.stdin.write(bytes([c]))
            self.p.stdin.flush()
            time.sleep(0.003)

    def expect(self, pat, timeout):
        rx = re.compile(pat.encode())
        end = time.time() + timeout
        while time.time() < end:
            with self.lock:
                m = rx.search(self.buf.replace(b"\b", b"").replace(b"\r", b""), self.pos)
                if m:
                    self.pos = m.end()
                    return m
            if self.p.poll() is not None:
                raise RuntimeError("QEMU exited")
            time.sleep(0.1)
        raise TimeoutError(f"waited {timeout} s for {pat!r}: see the log")

    def line(self, cmd):
        """Types one short rc command line. Long lines can lose characters on the way in, so the work is in a script fetched by
        HTTP, and only short lines are typed."""
        self.send(cmd + "\n")

    def stop(self):
        self.p.kill()


def arm64_kernel(image, work):
    """9qemu.u, the kernel U-Boot would load, out of the image's FAT partition, with mtools or macOS's hdiutil."""
    raw = f"{work}/head.raw"
    sh("qemu-img", "dd", "-f", "qcow2", "-O", "raw", "bs=1M", "count=128", f"if={image}", f"of={raw}")
    mbr = open(raw, "rb").read(512)
    start = int.from_bytes(mbr[446 + 8:446 + 12], "little")
    size = int.from_bytes(mbr[446 + 12:446 + 16], "little")
    fat = f"{work}/fat.img"
    with open(raw, "rb") as f, open(fat, "wb") as g:
        f.seek(start * 512)
        g.write(f.read(size * 512))
    kernel = f"{work}/9qemu.u"
    if shutil.which("mcopy"):
        sh("mcopy", "-o", "-i", fat, "::9qemu.u", kernel)
    else:
        mnt = f"{work}/fat"
        os.makedirs(mnt, exist_ok=True)
        sh("hdiutil", "attach", "-readonly", "-nobrowse", "-mountpoint", mnt, "-imagekey", "diskimage-class=CRawDiskImage", fat,
           stdout=subprocess.DEVNULL)
        try:
            shutil.copy(os.path.join(mnt, "9qemu.u"), kernel)
        finally:
            sh("hdiutil", "detach", mnt, stdout=subprocess.DEVNULL)
    return kernel


def qemu(a, work):
    overlay = f"{work}/{a.arch}.qcow2"
    if os.path.exists(overlay):
        os.unlink(overlay)
    sh("qemu-img", "create", "-q", "-f", "qcow2", "-F", "qcow2", "-b", os.path.abspath(a.image), overlay)
    if a.arch == "amd64":
        # The image's plan9.ini already sets console=0.
        accel = "hvf" if sys.platform == "darwin" and os.uname().machine == "x86_64" else "tcg"
        return ["qemu-system-x86_64", "-accel", accel, "-m", "2048", "-smp", "2", "-display", "none", "-monitor", "none",
                "-serial", "stdio", "-drive", f"file={overlay},if=ide", "-nic", "user,model=e1000"]
    # In place of U-Boot: QEMU loads the uImage itself, and plan9.ini where boot.scr would put it. The kernel's drivers are virtio
    # 1.0 only, and it finds PCI at the low ECAM window. *maxmem is the top of RAM, which starts at 1 GiB.
    ini = f"{work}/plan9.ini"
    open(ini, "wb").write(b"console=0\nvgasize=text\n*maxmem=0x80000000\n\0")
    kernel = a.kernel or arm64_kernel(a.image, work)
    accel = ["-accel", "hvf", "-cpu", "host"] if sys.platform == "darwin" else ["-accel", "kvm", "-cpu", "host"]
    if os.uname().machine not in ("arm64", "aarch64"):
        accel = ["-accel", "tcg", "-cpu", "cortex-a72"]
    return ["qemu-system-aarch64", "-M", "virt,gic-version=3,highmem-ecam=off", *accel, "-m", "1024", "-smp", "2",
            "-display", "none", "-monitor", "none", "-serial", "stdio", "-kernel", kernel,
            "-device", f"loader,file={ini},addr=0x40010000,force-raw=on",
            "-drive", f"file={overlay},if=none,id=disk", "-device", "virtio-blk-pci-non-transitional,drive=disk",
            "-netdev", "user,id=n0", "-device", "virtio-net-pci-non-transitional,netdev=n0"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--arch", choices=["amd64", "arm64"], required=True)
    ap.add_argument("--image", required=True, help="a 9front qcow2 disk, unpacked")
    ap.add_argument("--kernel", help="arm64: 9qemu.u, if not taken from the image")
    ap.add_argument("--work", default=os.path.join(ROOT, "build", "plan9"))
    ap.add_argument("--timeout", type=int, default=6 * 3600, help="seconds for one benchmark")
    a = ap.parse_args()
    sys.stdout.reconfigure(line_buffering=True)
    work = os.path.abspath(os.path.join(a.work, a.arch))
    os.makedirs(work, exist_ok=True)
    files, want, count = references(work)
    stage(work)
    port = serve(work)
    O = {"amd64": "6", "arm64": "7"}[a.arch]
    url = f"http://10.0.2.2:{port}"

    script = [f"cd /tmp/nf/plan9", f"mk >[2=1] | tee /tmp/mk.log", f"mk vectors >[2=1] | tee -a /tmp/mk.log",
              f"hget -P {url}/mk.log < /tmp/mk.log >/dev/null"]
    for p in BENCH:
        script += [f"echo NFRUN {p}", f"./{O}.out --fuel {FUEL} --stats ../bench/{p}.nfb >[2]/tmp/{p}.err",
                   f"echo $status > /tmp/{p}.st", f"hget -P {url}/{p}.err < /tmp/{p}.err >/dev/null",
                   f"hget -P {url}/{p}.st < /tmp/{p}.st >/dev/null"]
    script += ["echo NFRUN vectors", f"./{O}.vectors < /tmp/vectors.txt > /tmp/vectors.out",
               f"hget -P {url}/vectors.out < /tmp/vectors.out >/dev/null", "echo NF^END"]
    open(f"{work}/t.rc", "w").write(
        f"rm -rf /tmp/nf; mkdir /tmp/nf; cd /tmp/nf; hget {url}/nf.tar | tar x\n"
        f"hget {url}/vectors.txt > /tmp/vectors.txt\n" + "\n".join(script) + "\n")

    g = Guest(qemu(a, work), f"{work}/console.log")
    fails = 0
    try:
        m = g.expect(r"bootargs is \([^)]*\)\[([^\]]*)\] ?$", 1800)
        g.send("\n" if m.group(1) else "local!/dev/sdF0/fs\n")
        g.expect(r"user\[[^\]]*\]: ?$", 600)
        g.send("\n")
        g.expect(r"\n(term)?% $", 600)
        g.line("ip/ipconfig")
        g.expect(r"\n(term)?% $", 120)
        for attempt in range(3):
            g.line(f"hget {url}/t.rc > /tmp/t.rc; rc /tmp/t.rc")
            try:
                g.expect(r"\nNFRUN sieve", 3600)
                break
            except TimeoutError:
                print("the script did not start: typing it again")
        else:
            print("FAIL the script never started: see console.log")
            return 1
        g.expect(r"\nNFEND", len(BENCH) * a.timeout)
        print(open(f"{work}/out/mk.log").read(), end="")
        print(f"{'program':8} {'steps':>10} {'seconds':>8}  {'status':21} end state")
        for p in BENCH:
            err = open(f"{work}/out/{p}.err").read().splitlines()
            status = open(f"{work}/out/{p}.st").read().strip()
            steps = re.match(r"steps (\d+) seconds (\S+)", err[1]) if len(err) > 1 else None
            same = bool(err) and err[0] == files[p]
            fails += not same
            print(f"{p:8} {steps.group(1) if steps else '?':>10} {steps.group(2) if steps else '?':>8}  {status:21} "
                  f"{'same as native' if same else 'DIFFERS: ' + (err[0] if err else '(none)')}")
        got = open(f"{work}/out/vectors.out").read()
        w, gl = want.splitlines(), got.splitlines()
        bad = [i for i in range(len(w)) if i >= len(gl) or gl[i] != w[i]]
        fails += bool(bad) or len(gl) != len(w)
        print(f"vectors: {count}, {len(bad)} differ from the native build" + (f", first at {bad[0]}" if bad else ""))
    finally:
        g.stop()
    print("PASS" if not fails else "FAIL")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
