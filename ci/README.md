# Running on CompCert's targets

A pass here is a test, not a proof. The C proofs were checked once, against CompCert's
AArch64 configuration on macOS. These runs show the same source, built by CompCert for
another target, gives the same answers as the specification, under QEMU.

Build the image once. It builds one CompCert per target, which takes a while:

```bash
docker build -t nanofahr-ci ci
```

Then, after `make all`:

```bash
ci/run-all.sh
```

| CompCert target | How it runs here |
|---|---|
| `aarch64-macos` | Natively: `make all` |
| `x86_64-macos` | `ci/run-rosetta.sh`, under Rosetta |
| `aarch64-linux` | Docker, natively on Apple Silicon |
| `x86_64-linux`, `rv64-linux`, `x86_32-linux`, `arm-linux`, `ppc-linux` | Docker, under QEMU |

Not covered yet:

| CompCert target | What it needs |
|---|---|
| `x86_64-cygwin` | A Windows machine with Cygwin |
| `x86_64-bsd`, `x86_32-bsd` | A BSD machine or VM |
| `rv32-linux`, `armeb-linux` | A cross toolchain Debian does not package |
| `arm-eabi`, `arm-eabihf`, `armeb-eabi`, `armeb-eabihf`, `ppc-eabi` | No OS, so a bare-metal test |
| `ppc-eabi-diab` | Wind River's Diab tools, which are not free |

32-bit targets skip the vectors with sizes above 16 MB, because they cannot hold them.
