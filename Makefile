# The proofs are HOL4's, built by Holmake; the programs are built from what they compile to. docs/setup.md says how to get HOL4,
# CakeML and the cake binary, at the versions the proofs are checked with.
#
#   make proofs     every theory: the machine and its theorems, the reference, the Pancake VM, and the compiled runner (hours, once)
#   make tools      build/nfas, the assembler, and build/nfrun, the runner compiled in the logic
#   make lib        build/libnfvm.a, the VM for embedding, with hol/vm/rt/nf_vm.h
#   make trust      TRUST.md, from TRUST.in.md and the built theories: needs make proofs done here, or BUILT=/a/checkout/hol
#   make certificates   the proofs of hol/ and of Pancake's semantics written out and checked again, by CakeML's proved reader:
#                   certificates/certify.sh, which says what it needs (a day, once)
#   make test       that TRUST.md is generated and every theorem it cites is proved (no HOL needed), then hol/vm/test/run.sh

HOLMAKE ?= Holmake
CAKE    ?= $(error set CAKE to the directory holding cake and basis_ffi.c)
CC      ?= cc
BUILD    = build
HOLJ     = -j2

.PHONY: all proofs tools lib trust certificates test clean

all: proofs tools lib test

proofs:
	cd hol && $(HOLMAKE) $(HOLJ)
	cd hol/ref && $(HOLMAKE) $(HOLJ)
	cd hol/vm && $(HOLMAKE) $(HOLJ)
	cd hol/vm/compiled && $(HOLMAKE) $(HOLJ)

hol/vm/compiled/nfrun_compiled.S:
	cd hol/vm/compiled && $(HOLMAKE) $(HOLJ)

tools: $(BUILD)/nfas $(BUILD)/nfrun

$(BUILD)/nfas: tools/nfas.c tools/nf_file.c tools/nf_file.h
	mkdir -p $(BUILD)
	$(CC) -O2 -std=c11 -Wall -Wextra -Itools -o $@ tools/nfas.c tools/nf_file.c

# The bytes nfrun_compiled_correct is about, with the C side that moves bytes for them.
$(BUILD)/nfrun: hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c
	mkdir -p $(BUILD)
	$(CC) -O2 -std=c11 -o $@ hol/vm/compiled/nfrun_compiled.S hol/vm/rt/nfrt.c

lib: $(BUILD)/libnfvm.a

$(BUILD)/nf_vm_pk.S: hol/vm/vm.pnk hol/vm/float.pnk hol/vm/sys.pnk hol/vm/fast.pnk hol/vm/api.pnk
	mkdir -p $(BUILD)
	cat $^ > $(BUILD)/api_all.pnk
	"$(CAKE)/cake" --pancake --target=arm8 --main_return=true < $(BUILD)/api_all.pnk > $@

$(BUILD)/libnfvm.a: $(BUILD)/nf_vm_pk.S hol/vm/rt/nf_vm.c hol/vm/rt/nf_vm.h
	$(CC) -O2 -c -o $(BUILD)/nf_vm_pk.o $(BUILD)/nf_vm_pk.S
	$(CC) -O2 -std=c11 -Wall -Wextra -Ihol/vm/rt -c -o $(BUILD)/nf_vm.o hol/vm/rt/nf_vm.c
	ar rcs $@ $(BUILD)/nf_vm_pk.o $(BUILD)/nf_vm.o

BUILT ?= $(CURDIR)/hol

trust:
	python3 tools/trust.py cited
	cd tools/trust && BUILT="$(BUILT)" $(HOLMAKE) -j1 --no_prereqs trustReportTheory
	python3 tools/trust.py render

certificates:
	certificates/certify.sh

test:
	python3 tools/trust.py check
	CAKE="$(CAKE)" hol/vm/test/run.sh

clean:
	rm -rf $(BUILD)
