<h1><img src="logo/nanofahr-mark.svg" alt="" height="32"> Toolchain</h1>

The proofs are checked with HOL4 `1fd05b5` and CakeML `v3479`, the commit of HOL4 just before that release. The programs are compiled
with the `v3479` release of `cake` for Arm64. Other versions may not build the proofs.

Poly/ML runs HOL4:

```bash
brew install polyml
```

HOL4 and CakeML, side by side in one directory:

```bash
git clone https://github.com/HOL-Theorem-Prover/HOL.git && git -C HOL checkout 1fd05b5
```

```bash
git clone https://github.com/CakeML/cakeml.git && git -C cakeml checkout v3479
```

Build HOL4, then CakeML's basis, which the proofs load:

```bash
(cd HOL && poly < tools/smart-configure.sml && bin/build)
```

```bash
export HOLDIR=$PWD/HOL CAKEMLDIR=$PWD/cakeml
```

```bash
(cd cakeml/basis && $HOLDIR/bin/Holmake -j2)
```

`cake` comes from the `v3479` release on GitHub, as `cake-arm8-64.tar.gz`: unpack it and build it with its own `make`. Pass the
directory holding `cake` and `basis_ffi.c` to this repository's `make` as `CAKE`.

This was last run on macOS on Apple Silicon with Poly/ML 5.9.2. HOL4 and CakeML's basis take a few hours to build, and nanoFahr's
proofs a few hours more. Memory is the limit: on a 16 GB machine use at most two Holmake jobs, and run one big build at a time.

`make test` also needs a C compiler and Python 3.
