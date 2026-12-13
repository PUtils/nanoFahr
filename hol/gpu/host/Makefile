# FahrGPU's host, built with this platform's backends, and its test runners (test/host_run, test/ffi_run). On Windows, the D3D12 workflow builds it
# with cl (.github/workflows/gpu-d3d12.yml).
UNAME := $(shell uname)
CFLAGS ?= -O2 -Wall
ifeq ($(UNAME),Darwin)
  VULKAN ?= /opt/homebrew
  SRC = host.c metal.m vulkan.c
  DEFS = -DFG_WITH_METAL -DFG_WITH_VULKAN
  LIBS = -L$(VULKAN)/lib -lvulkan -framework Metal -framework Foundation
  INC = -I$(VULKAN)/include
  ARC = -fobjc-arc
else
  SRC = host.c vulkan.c
  DEFS = -DFG_WITH_VULKAN
  LIBS = -lvulkan
endif

all: test/host_run test/ffi_run

test/host_run: $(SRC) test/host_run.c fahrgpu_host.h backend.h selftest.h
	$(CC) $(CFLAGS) $(ARC) $(DEFS) $(INC) $(SRC) test/host_run.c $(LIBS) -o $@

test/ffi_run: $(SRC) fahrgpu_ffi.c test/ffi_run.c fahrgpu_host.h backend.h selftest.h
	$(CC) $(CFLAGS) $(ARC) $(DEFS) $(INC) $(SRC) fahrgpu_ffi.c test/ffi_run.c $(LIBS) -o $@

# The self-test's cases, from FahrGPU's definition in Python; the header is kept in the repository.
selftest.h: test/gen_selftest.py
	python3 test/gen_selftest.py > $@

clean:
	rm -f test/host_run test/ffi_run
