# Toolchain

CompCert and VST need a specific Rocq, so everything lives in one isolated opam switch.
It takes about 2 GB once built, more during the build, and a while to compile.

```bash
brew install opam
```

```bash
opam init -n --bare
```

```bash
opam switch create nanofahr-vst ocaml-base-compiler.4.14.2 --repos=default,rocq-released=https://rocq-prover.org/opam/released
```

```bash
opam install --switch=nanofahr-vst coq-compcert=3.18 coq-vst=2.17
```

This was last run on macOS on Apple Silicon, giving CompCert 3.18, VST 2.17 and Rocq 9.2.
`ccomp --version` reports 3.17 for this release, because upstream did not update its
`VERSION` file. Each new shell needs:

```bash
eval "$(opam env --switch=nanofahr-vst)"
```

`make test` also uses clang for its sanitizer build, and Python 3.
