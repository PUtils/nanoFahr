# Every Linux target CompCert supports that has a free cross toolchain. One CompCert per
# target, because its proofs and its code generator are per-architecture. Programs are run
# under qemu-user, so a pass here is a test and not a proof: see ci/README.md.
FROM debian:trixie-slim

RUN apt-get -o Acquire::Retries=5 update && apt-get -o Acquire::Retries=5 install -y --no-install-recommends \
    opam gcc make m4 patch unzip bubblewrap git ca-certificates curl pkg-config libgmp-dev \
    python3 qemu-user \
    gcc-x86-64-linux-gnu libc6-dev-amd64-cross \
    gcc-aarch64-linux-gnu libc6-dev-arm64-cross \
    gcc-i686-linux-gnu libc6-dev-i386-cross \
    gcc-arm-linux-gnueabihf libc6-dev-armhf-cross \
    gcc-powerpc-linux-gnu libc6-dev-powerpc-cross \
    gcc-riscv64-linux-gnu libc6-dev-riscv64-cross

# The same versions as docs/setup.md.
RUN opam init -y --disable-sandboxing --bare \
    && opam switch create nf ocaml-base-compiler.4.14.2 -y \
    && opam repo add rocq-released https://rocq-prover.org/opam/released --all-switches \
    && opam install -y rocq-core.9.2.0 rocq-stdlib.9.2.0 menhir.20260209 coq-menhirlib.20260209 coq-flocq.4.2.2 \
    && opam source coq-compcert.3.18 --dir=/opt/compcert-src

COPY build-compcert.sh /opt/build-compcert.sh

# target, tool prefix. Each layer caches on its own, so a failure does not repeat the others.
RUN opam exec --switch=nf -- sh /opt/build-compcert.sh aarch64-linux aarch64-linux-gnu-
RUN opam exec --switch=nf -- sh /opt/build-compcert.sh x86_64-linux  x86_64-linux-gnu-
RUN opam exec --switch=nf -- sh /opt/build-compcert.sh rv64-linux    riscv64-linux-gnu-
RUN opam exec --switch=nf -- sh /opt/build-compcert.sh x86_32-linux  i686-linux-gnu-
RUN opam exec --switch=nf -- sh /opt/build-compcert.sh arm-linux     arm-linux-gnueabihf-
RUN opam exec --switch=nf -- sh /opt/build-compcert.sh ppc-linux     powerpc-linux-gnu-
