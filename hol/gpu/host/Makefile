# FahrGPU's host, built with this platform's backends, and its test runner (test/host_run). On Windows, the D3D12 workflow builds it
# with cl (.github/workflows/gpu-d3d12.yml).
UNAME := $(shell uname)
CFLAGS ?= -O2 -Wall
ifeq ($(UNAME),Darwin)
  VULKAN ?= /opt/homebrew
  SRC = host.c metal.m vulkan.c
  DEFS = -DFG_WITH_METAL -DFG_WITH_VULKAN
  LIBS = -L$(VULKAN)/lib -lvulkan -framework Metal -framework Foundation
  INC = -I$(VULKAN)/include
  OBJC = -fobjc-arc
else
  SRC = host.c vulkan.c
  DEFS = -DFG_WITH_VULKAN
  LIBS = -lvulkan
endif

test/host_run: $(SRC) test/host_run.c fahrgpu_host.h backend.h
	$(CC) $(CFLAGS) $(OBJC) $(DEFS) $(INC) $(SRC) test/host_run.c $(LIBS) -o $@

clean:
	rm -f test/host_run
