# fgraster: a fahrdraw command buffer to pixels on FahrGPU's interpreter, as a C library (fgraster.h).
# FAHRDRAW is a fahrdraw checkout (its checker core/fd.pnk, its kernel kernel/raster.fgk, and its tools for the tests); CAKE the
# directory of CakeML's compiler. The CakeML runtime's names in the compiled program are renamed cml_* -> fgr_cml_* and
# cake_* -> fgr_cake_*, so the library links beside another CakeML program.
FAHRDRAW ?= ../../../../../fahrdraw
CAKE ?= $(HOME)/CLionProjects/proof-tools/cake-arm8/cake-arm8-64
TARGET ?= arm8
PYTHON ?= python3
B = build
NF = ..

all: $(B)/libfgraster.a

$(B)/fgraster.pnk: raster.pnk $(FAHRDRAW)/core/fd.pnk $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk
	mkdir -p $(B)
	cat raster.pnk > $@.tmp
	sed '/^fun main()/,$$d' $(FAHRDRAW)/core/fd.pnk >> $@.tmp   # fahrdraw's functions, without its main and entry points
	grep -q '^fun check(1 k)' $@.tmp
	cat $(NF)/gpu.pnk $(NF)/gpuops.pnk $(NF)/gpuload.pnk >> $@.tmp
	mv $@.tmp $@

$(B)/fgraster_pk.S: $(B)/fgraster.pnk
	"$(CAKE)/cake" --pancake --target=$(TARGET) --main_return=true < $< > $@.tmp
	perl -pe 's/(?<![A-Za-z0-9])(_?)(cml_|cake_)/$$1fgr_$$2/g' $@.tmp > $@
	rm $@.tmp

$(B)/fgr_kernel.c: gen_kernel.py $(FAHRDRAW)/kernel/raster.fgk $(FAHRDRAW)/tools/fdtools/kernel.py
	mkdir -p $(B)
	$(PYTHON) gen_kernel.py $(FAHRDRAW) $@

# fgr_fd.o gives the draw seam's fd_init, fd_check and fd_raster (fahrdraw.h's types), the archive's only names without fgr_.
$(B)/libfgraster.a: $(B)/fgraster_pk.S fgraster.c fgraster.h fgr_fd.c $(B)/fgr_kernel.c
	cc -O2 -c -o $(B)/fgraster_pk.o $(B)/fgraster_pk.S
	cc -O2 -std=c11 -Wall -Wextra -c -o $(B)/fgraster.o fgraster.c
	cc -O2 -std=c11 -Wall -Wextra -I$(FAHRDRAW)/include -c -o $(B)/fgr_fd.o fgr_fd.c
	cc -O2 -std=c11 -c -o $(B)/fgr_kernel.o $(B)/fgr_kernel.c
	rm -f $@
	ar rcs $@ $(B)/fgraster_pk.o $(B)/fgraster.o $(B)/fgr_fd.o $(B)/fgr_kernel.o
	@! nm -g $@ | awk '$$2 ~ /^[TDBSC]$$/ {print $$3}' | grep -v -E '^_?(fgr_|ffifgrbase$$|fd_init$$|fd_check$$|fd_raster$$)' || (echo 'a global name without the fgr_ prefix'; false)

$(B)/fgr_run: test/fgr_run.c $(B)/libfgraster.a
	cc -O2 -std=c11 -Wall -Wextra -I. -I$(FAHRDRAW)/include -o $@ test/fgr_run.c $(B)/libfgraster.a

test: $(B)/fgr_run
	$(PYTHON) test/test_fgraster.py --run $(B)/fgr_run --fahrdraw $(FAHRDRAW)
	$(PYTHON) test/test_fgraster.py --run $(B)/fgr_run --fahrdraw $(FAHRDRAW) --fd

clean:
	rm -rf $(B)

.PHONY: all test clean
