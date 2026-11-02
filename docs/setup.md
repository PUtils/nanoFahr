# Toolchain

CompCert needs a Rocq older than the one in Homebrew, so everything lives in one
isolated opam switch. It needs about 2 GB once built, and more during the build.

```bash
brew install opam
```

```bash
opam init -n --bare
```

```bash
opam switch create nanofahr ocaml-base-compiler.4.14.2 --repos=default,rocq-released=https://rocq-prover.org/opam/released
```

```bash
opam install --switch=nanofahr coq-compcert
```

This was last run on macOS on Apple Silicon, giving CompCert 3.17 and Rocq 9.2. Each
new shell needs:

```bash
eval "$(opam env --switch=nanofahr)"
```

`make test` also uses clang for its sanitizer build, and Python 3.
