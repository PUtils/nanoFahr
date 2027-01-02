# The proofs are HOL4's, built by Holmake; the programs are built from what they compile to. docs/setup.md says how to get HOL4,
# CakeML and the cake binary, at the versions the proofs are checked with.
#
#   make proofs     every theory: the machine and its theorems, the reference, the Pancake VM, and the compiled runner (hours, once)
#   make tools      build/nfas, the assembler, and build/nfrun, the runner compiled in the logic
#   make lib        build/libnfvm.a, the VM for embedding, with hol/vm/rt/nf_vm.h
#   make threads    build/threads/libnfthreads.a, threads as instances on separate cores, with hol/vm/rt/nf_threads.h
#   make trust      TRUST.md, from TRUST.in.md and the built theories: needs make proofs done here, or BUILT=/a/checkout/hol
#   make certificates   the proofs of hol/ and of Pancake's semantics written out and checked again, by CakeML's proved reader:
#                   certificates/certify.sh, which says what it needs (a day, once)
#   make test       that backends.txt agrees with the roadmap, that TRUST.md is generated and every theorem it cites is proved (no HOL
#                   needed), then hol/vm/test/run.sh, then the native C VM of web/ against the reference (web/test/run.sh --native)
#   make web        build/web/nfweb.wasm, the VM for a web page: the C VM in web/, not proved, tested by make web-test (web/README.md)

HOLMAKE ?= Holmake
CAKE    ?= $(error set CAKE to the directory holding cake and basis_ffi.c)
CC      ?= cc
BUILD    = build
HOLJ     = -j2
# A clang with the WebAssembly target and linker: emscripten's has both.
WASM_CC ?= $(shell em-config LLVM_ROOT 2>/dev/null)/clang

.PHONY: all proofs tools lib threads trust certificates test clean web web-test debug keygen-test reverse-test crypt-test

all: proofs tools lib test

proofs:
	cd hol && $(HOLMAKE) $(HOLJ)
	cd hol/mem && $(HOLMAKE) $(HOLJ)
	cd hol/ref && $(HOLMAKE) $(HOLJ)
	cd hol/vm && $(HOLMAKE) $(HOLJ)
	cd hol/vm/compiled && $(HOLMAKE) $(HOLJ)
	cd hol/capi && $(HOLMAKE) $(HOLJ)

hol/vm/compiled/nfrun_compiled.S:
	cd hol/vm/compiled && $(HOLMAKE) $(HOLJ)

hol/vm/compiled/api_compiled.S:
	cd hol/vm/compiled && $(HOLMAKE) $(HOLJ)

tools: $(BUILD)/nfas $(BUILD)/nfrun $(BUILD)/nfkeygen $(BUILD)/nfcrypt

$(BUILD)/nfas: tools/nfas.c tools/nf_file.c tools/nf_file.h tools/nf_crypto.c tools/nf_crypto.h
	mkdir -p $(BUILD)
	$(CC) -O2 -std=c11 -Wall -Wextra -Itools -o $@ tools/nfas.c tools/nf_file.c tools/nf_crypto.c

# reverse{}'s key generator: the one auditable entropy step, kept out of the pure compiler. See docs/design/reverse-runtime.md.
$(BUILD)/nfkeygen: tools/nfkeygen.c
	mkdir -p $(BUILD)
	$(CC) -O2 -std=c11 -Wall -Wextra -o $@ tools/nfkeygen.c

# The crypt lowering pass: rewrites a crypt region's secret ops into host FHE-capability calls
# (NTL -> NTL, trusted, above the proved core). See docs/design/homomorphic.md.
$(BUILD)/nfcrypt: tools/nfcrypt.c
	mkdir -p $(BUILD)
	$(CC) -O2 -std=c11 -Wall -Wextra -o $@ tools/nfcrypt.c

# The bytes nfrun_compiled_correct is about, with the C side that moves bytes for them.
$(BUILD)/nfrun: hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c
	mkdir -p $(BUILD)
	$(CC) -O2 -std=c11 -o $@ hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c

lib: $(BUILD)/libnfvm.a

# The cake binary's own assembly of the same program. The source order matches api_decls
# (api, vm, float, vec, fast, sys), so these bytes are the cake binary's version of what
# apiCompile produces in the logic; check-pk compares the two. Not a link input to libnfvm.a.
$(BUILD)/nf_vm_pk.S: hol/vm/api.pnk hol/vm/vm.pnk hol/vm/float.pnk hol/vm/vec.pnk hol/vm/fast.pnk hol/vm/sys.pnk
	mkdir -p $(BUILD)
	cat $^ > $(BUILD)/api_all.pnk
	"$(CAKE)/cake" --pancake --target=arm8 --main_return=true < $(BUILD)/api_all.pnk > $@

# The VM for embedding, linked from the in-logic api_compiled.S — the bytes the from-C
# theorems are about. The cake binary's nf_vm_pk.S is not a link input.
$(BUILD)/libnfvm.a: hol/vm/compiled/api_compiled.S hol/vm/rt/nf_vm.c hol/vm/rt/nf_vm.h
	mkdir -p $(BUILD)
	$(CC) -O2 -c -o $(BUILD)/api_compiled.o hol/vm/compiled/api_compiled.S
	$(CC) -O2 -std=c11 -Wall -Wextra -Ihol/vm/rt -c -o $(BUILD)/nf_vm.o hol/vm/rt/nf_vm.c
	ar rcs $@ $(BUILD)/api_compiled.o $(BUILD)/nf_vm.o

# Structural cross-check of the proved bytes (api_compiled.S) against the cake binary's
# nf_vm_pk.S on the exported entry surface: the four cdecl(nf_pk_*) trampolines are
# byte-identical, and the exported functions have identical name, order, position and
# length in the symbol table. Bodies may differ (register allocation); see
# docs/design/hol4-call-from-c.md.
check-pk: hol/vm/compiled/api_compiled.S $(BUILD)/nf_vm_pk.S
	mkdir -p $(BUILD)
	sed -n '/\.globl cdecl(nf_pk_step)/,$$p' $(BUILD)/nf_vm_pk.S > $(BUILD)/pk_tramp_cake.s
	sed -n '/\.globl cdecl(nf_pk_step)/,$$p' hol/vm/compiled/api_compiled.S > $(BUILD)/pk_tramp_logic.s
	diff $(BUILD)/pk_tramp_cake.s $(BUILD)/pk_tramp_logic.s
	grep 'makesym(cml_nf_pk_' $(BUILD)/nf_vm_pk.S > $(BUILD)/pk_syms_cake.txt
	grep 'makesym(cml_nf_pk_' hol/vm/compiled/api_compiled.S > $(BUILD)/pk_syms_logic.txt
	diff $(BUILD)/pk_syms_cake.txt $(BUILD)/pk_syms_logic.txt
	n=`grep -c 'makesym(cml_nf_pk_' hol/vm/compiled/api_compiled.S`; test "$$n" = 4 || { echo "check-pk: expected 4 exported symbols, found $$n" >&2; exit 1; }
	@echo "check-pk: export surface matches the cake binary (4 trampolines byte-identical; exported symbol table identical)."

threads:
	CAKE="$(CAKE)" hol/vm/test/threads_build.sh

# The debugger engine, debug/, built on the embedding VM. Drives the proven vm_step and steps
# backward by replay; debug/README.md and docs/design/debugger.md.
debug: lib
	$(MAKE) -C debug test

web: $(BUILD)/web/nfweb.wasm

WEB_SRC = web/nfweb.c web/nf_vm.c web/nf_sqrt.c tools/nf_file.c

# No C library: the module imports only the page's three host functions.
$(BUILD)/web/nfweb.wasm: $(WEB_SRC) web/nf_vm.h tools/nf_file.h
	mkdir -p $(BUILD)/web
	"$(WASM_CC)" --target=wasm32 -std=c11 -O2 -ffp-contract=off -ffreestanding -nostdlib -Wall -Wextra -Werror -Iweb -Itools \
	  -Wl,--no-entry -Wl,--export-memory -Wl,--strip-all -o $@ $(WEB_SRC)

web-test:
	web/test/run.sh

keygen-test: $(BUILD)/nfkeygen
	tests/keygen/run.sh

reverse-test: $(BUILD)/nfas
	tests/reverse/run.sh

crypt-test: $(BUILD)/nfcrypt $(BUILD)/nfas
	tests/crypt/run.sh

BUILT ?= $(CURDIR)/hol

trust:
	python3 tools/trust.py cited
	cd tools/trust && BUILT="$(BUILT)" $(HOLMAKE) -j1 --no_prereqs trustReportTheory
	python3 tools/trust.py render

certificates:
	certificates/certify.sh

test:
	python3 tools/backends.py
	python3 tools/trust.py check
	python3 hol/mem/emit/golden_emit.py
	CAKE="$(CAKE)" hol/vm/test/run.sh
	$(MAKE) CAKE="$(CAKE)" check-pk
	web/test/run.sh --native

clean:
	rm -rf $(BUILD)
