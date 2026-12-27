# The debugger engine, built on the embedding VM (../build/libnfvm.a from the top-level `make lib`).
#
#   make            build the engine test and the demo
#   make test       build and run the differential + oracle test
#   make demo       build and run the worked session
#
# Needs ../build/libnfvm.a. Build it first from the repository root:
#   make lib CAKE=/path/to/dir/holding/cake

CC     ?= cc
CFLAGS ?= -O2 -std=c11 -Wall -Wextra
TOP     = ..
BUILD   = $(TOP)/build
RT      = $(TOP)/hol/vm/rt
TOOLS   = $(TOP)/tools
VMOBJS  = $(BUILD)/nf_vm.o $(BUILD)/api_compiled.o

.PHONY: all test demo cli clitest clean

all: $(BUILD)/nfdbg_test $(BUILD)/nfdbg_demo $(BUILD)/nfdbg

$(BUILD)/nfdbg_test: nfdbg.c test/nfdbg_test.c nfdbg.h $(VMOBJS)
	$(CC) $(CFLAGS) -I. -I$(RT) nfdbg.c test/nfdbg_test.c $(VMOBJS) -o $@

$(BUILD)/nfdbg_demo: nfdbg.c demo.c nfdbg.h $(VMOBJS)
	$(CC) $(CFLAGS) -I. -I$(RT) nfdbg.c demo.c $(VMOBJS) -o $@

# The stdio wire protocol (debug/nfdbg-wire.md). Links the .nfb loader too.
$(BUILD)/nfdbg: nfdbg.c nfdbg_cli.c nfdbg.h $(TOOLS)/nf_file.c $(VMOBJS)
	$(CC) $(CFLAGS) -I. -I$(RT) -I$(TOOLS) nfdbg.c nfdbg_cli.c $(TOOLS)/nf_file.c $(VMOBJS) -o $@

# The VM objects come from the top-level `make lib`; it leaves them beside libnfvm.a.
$(VMOBJS):
	@echo "Missing $@. Build the VM first from the repo root: make lib CAKE=..." >&2
	@exit 1

test: $(BUILD)/nfdbg_test
	$(BUILD)/nfdbg_test

demo: $(BUILD)/nfdbg_demo
	$(BUILD)/nfdbg_demo

cli: $(BUILD)/nfdbg

clitest: $(BUILD)/nfdbg $(TOP)/build/nfas
	test/cli_test.sh

clean:
	rm -f $(BUILD)/nfdbg_test $(BUILD)/nfdbg_demo $(BUILD)/nfdbg
