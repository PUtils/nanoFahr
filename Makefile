# Needs the opam switch from docs/setup.md to be active: eval "$(opam env --switch=nanofahr-vst)"
#
# All C that can reach a build is compiled with CompCert. clang appears once, for a
# sanitizer build of the tests, because CompCert has no sanitizers. It never ships.

ROCQ      ?= rocq
CCOMP     ?= ccomp
OCAMLOPT  ?= ocamlopt
PYTHON    ?= python3
CLANG     ?= clang
ROCQFLAGS  = -Q theories NanoFahr -Q build/cl NanoFahrC
CLIGHTGEN ?= clightgen
BUILD      = build

VOS = theories/Machine.vo theories/Step.vo theories/Theorems.vo theories/Isolation.vo \
      theories/Invariants.vo theories/Encoding.vo theories/Examples.vo theories/File.vo \
      theories/FloatSpec.vo
VST = theories/vst/Rep.vo theories/vst/Simple.vo theories/vst/Arith.vo theories/vst/Memory.vo \
      theories/vst/Decode.vo theories/vst/Float.vo theories/vst/Host.vo theories/vst/Io.vo theories/vst/Dispatch.vo theories/vst/VmStep.vo \
      theories/vst/System.vo theories/vst/SysRun.vo theories/vst/Verif.vo theories/vst/FileLoad.vo theories/vst/LoadOk.vo
VM_SRC = src/nf_vm.c src/nf_vm.h src/nf_sqrt.c
VM_C = src/nf_vm.c src/nf_sqrt.c
CHECK_SRC = src/nf_check.c
FILE_SRC = src/nf_file.c src/nf_file.h
RUN_SRC = tests/nf_run.c tests/harness.h

.PHONY: all proofs c-proofs check-axioms vm tools test stack-audit interp mutation clean

all: proofs c-proofs check-axioms vm tools test

proofs: $(VOS)

c-proofs: $(VST)

# The C proofs are always about the current source: Clight is generated from it.
$(BUILD)/cl/nf_vm_clight.v: $(VM_SRC) | $(BUILD)/.dir
	mkdir -p $(BUILD)/cl
	$(CLIGHTGEN) -normalize -Isrc -o $@ src/nf_vm.c

$(BUILD)/cl/nf_vm_clight.vo: $(BUILD)/cl/nf_vm_clight.v
	$(ROCQ) compile $(ROCQFLAGS) $<

$(BUILD)/cl/nf_file_clight.v: $(FILE_SRC) | $(BUILD)/.dir
	mkdir -p $(BUILD)/cl
	$(CLIGHTGEN) -normalize -Isrc -o $@ src/nf_file.c

$(BUILD)/cl/nf_file_clight.vo: $(BUILD)/cl/nf_file_clight.v
	$(ROCQ) compile $(ROCQFLAGS) $<

theories/vst/FileLoad.vo: theories/vst/FileLoad.v $(BUILD)/cl/nf_file_clight.vo theories/File.vo
theories/vst/LoadOk.vo: theories/vst/LoadOk.v theories/vst/Rep.vo theories/File.vo
theories/vst/Rep.vo: theories/vst/Rep.v $(BUILD)/cl/nf_vm_clight.vo theories/Step.vo theories/Invariants.vo theories/FloatSpec.vo
theories/vst/Simple.vo: theories/vst/Simple.v theories/vst/Rep.vo
theories/vst/Arith.vo: theories/vst/Arith.v theories/vst/Simple.vo
theories/vst/Memory.vo: theories/vst/Memory.v theories/vst/Simple.vo
theories/vst/Decode.vo: theories/vst/Decode.v theories/vst/Simple.vo
theories/vst/Float.vo: theories/vst/Float.v theories/vst/Arith.vo
theories/vst/Host.vo: theories/vst/Host.v theories/vst/Simple.vo
theories/vst/Io.vo: theories/vst/Io.v theories/vst/Memory.vo theories/vst/Host.vo
theories/vst/Dispatch.vo: theories/vst/Dispatch.v theories/vst/Arith.vo theories/vst/Float.vo theories/vst/Io.vo theories/Encoding.vo
theories/vst/VmStep.vo: theories/vst/VmStep.v theories/vst/Decode.vo theories/vst/Dispatch.vo theories/Isolation.vo
theories/vst/System.vo: theories/vst/System.v theories/vst/VmStep.vo
theories/vst/SysRun.vo: theories/vst/SysRun.v theories/vst/System.vo theories/Theorems.vo
theories/vst/Verif.vo: theories/vst/Verif.v theories/vst/SysRun.vo

theories/Machine.vo: theories/Machine.v
theories/Step.vo: theories/Step.v theories/Machine.vo
theories/Theorems.vo: theories/Theorems.v theories/Step.vo
theories/Isolation.vo: theories/Isolation.v theories/Step.vo theories/Encoding.vo
theories/Invariants.vo: theories/Invariants.v theories/Step.vo
theories/Encoding.vo: theories/Encoding.v theories/Machine.vo
theories/Examples.vo: theories/Examples.v theories/Step.vo
theories/FloatSpec.vo: theories/FloatSpec.v theories/Step.vo
theories/File.vo: theories/File.v theories/Invariants.vo

%.vo: %.v
	$(ROCQ) compile $(ROCQFLAGS) $<

# A theorem resting on an axiom would pass the build while proving less. The model
# theorems must use none. VST itself rests on a fixed set, which must not grow.
check-axioms: $(VOS) $(VST) | $(BUILD)/.dir
	@$(ROCQ) compile $(ROCQFLAGS) theories/Assumptions.v > $(BUILD)/assumptions.txt 2>&1 || { cat $(BUILD)/assumptions.txt; exit 1; }
	@n=$$(grep -c 'Closed under the global context' $(BUILD)/assumptions.txt); \
	 want=$$(grep -c '^Print Assumptions' theories/Assumptions.v); \
	 if [ "$$want" = 0 ] || [ "$$n" != "$$want" ] || grep -q '^Axioms:' $(BUILD)/assumptions.txt; then \
	   cat $(BUILD)/assumptions.txt; echo "FAIL check-axioms: $$n of $$want axiom-free"; exit 1; \
	 fi; echo "PASS check-axioms: $$n of $$want model theorems use no axioms"
	@$(ROCQ) compile $(ROCQFLAGS) theories/vst/Assumptions.v > $(BUILD)/c_assumptions.txt 2>&1 || { cat $(BUILD)/c_assumptions.txt; exit 1; }
	@$(PYTHON) tests/check_c_axioms.py $(BUILD)/c_assumptions.txt

$(BUILD)/.dir:
	mkdir -p $(BUILD)/ref
	touch $@

vm: $(BUILD)/nf_run

tools: $(BUILD)/nfas $(BUILD)/nfrun

$(BUILD)/nfas: tools/nfas.c $(FILE_SRC) | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -o $@ tools/nfas.c src/nf_file.c

$(BUILD)/nfrun: tools/nfrun.c $(FILE_SRC) $(VM_SRC) $(CHECK_SRC) | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -o $@ tools/nfrun.c src/nf_file.c $(VM_C) src/nf_check.c

$(BUILD)/nfas_asan: tools/nfas.c $(FILE_SRC) | $(BUILD)/.dir
	$(CLANG) -std=c11 -Wall -Wextra -g -ffp-contract=off -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -o $@ tools/nfas.c src/nf_file.c

$(BUILD)/nfrun_asan: tools/nfrun.c $(FILE_SRC) $(VM_SRC) $(CHECK_SRC) | $(BUILD)/.dir
	$(CLANG) -std=c11 -Wall -Wextra -g -ffp-contract=off -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -o $@ tools/nfrun.c src/nf_file.c $(VM_C) src/nf_check.c

$(BUILD)/nf_file_run: tests/nf_file_run.c $(FILE_SRC) | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -o $@ tests/nf_file_run.c src/nf_file.c

$(BUILD)/nf_file_run_asan: tests/nf_file_run.c $(FILE_SRC) | $(BUILD)/.dir
	$(CLANG) -std=c11 -Wall -Wextra -g -ffp-contract=off -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -o $@ tests/nf_file_run.c src/nf_file.c

$(BUILD)/nf_run: $(VM_SRC) $(CHECK_SRC) $(RUN_SRC) | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -Itests -o $@ tests/nf_run.c $(VM_C) src/nf_check.c

$(BUILD)/nf_sys_run: $(VM_SRC) $(CHECK_SRC) tests/nf_sys_run.c | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -o $@ tests/nf_sys_run.c $(VM_C) src/nf_check.c

$(BUILD)/nf_sys_run_asan: $(VM_SRC) $(CHECK_SRC) tests/nf_sys_run.c | $(BUILD)/.dir
	$(CLANG) -std=c11 -Wall -Wextra -g -ffp-contract=off -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -o $@ tests/nf_sys_run.c $(VM_C) src/nf_check.c

$(BUILD)/api_test: $(VM_SRC) $(CHECK_SRC) tests/api_test.c | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -o $@ tests/api_test.c $(VM_C) src/nf_check.c

# Test-only: a second compiler, and runtime checks CompCert does not have.
$(BUILD)/nf_run_asan: $(VM_SRC) $(CHECK_SRC) $(RUN_SRC) | $(BUILD)/.dir
	$(CLANG) -std=c11 -Wall -Wextra -g -ffp-contract=off -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -Itests -o $@ tests/nf_run.c $(VM_C) src/nf_check.c

# The specification, extracted to OCaml, as the test oracle.
$(BUILD)/ref/nanofahr.ml: theories/Extract.v theories/Step.vo theories/File.vo theories/FloatSpec.vo | $(BUILD)/.dir
	$(ROCQ) compile $(ROCQFLAGS) theories/Extract.v

$(BUILD)/nf_ref: $(BUILD)/ref/nanofahr.ml ref/main.ml
	cp ref/main.ml $(BUILD)/ref/main.ml
	cd $(BUILD)/ref && $(OCAMLOPT) -w -a nanofahr.mli nanofahr.ml main.ml -o ../nf_ref

# CompCert's semantics do not model sp alignment, so this is checked on its output.
stack-audit:
	$(PYTHON) tests/stack_audit.py src/nf_vm.c src/nf_sqrt.c src/nf_check.c src/nf_file.c tools/nfas.c tools/nfrun.c tests/nf_run.c tests/nf_sys_run.c tests/nf_file_run.c tests/api_test.c

test: $(BUILD)/nf_ref $(BUILD)/nf_run $(BUILD)/nf_run_asan $(BUILD)/nf_sys_run $(BUILD)/nf_sys_run_asan $(BUILD)/api_test $(BUILD)/nf_file_run $(BUILD)/nf_file_run_asan $(BUILD)/nfas $(BUILD)/nfrun $(BUILD)/nfas_asan $(BUILD)/nfrun_asan stack-audit
	$(BUILD)/api_test
	$(PYTHON) tests/conformance.py --ref $(BUILD)/nf_ref --vm $(BUILD)/nf_run --vm $(BUILD)/nf_run_asan --interp $(BUILD)/interp.c
	$(PYTHON) tests/system.py --ref $(BUILD)/nf_ref --vm $(BUILD)/nf_sys_run --vm $(BUILD)/nf_sys_run_asan
	$(PYTHON) tests/file.py --ref $(BUILD)/nf_ref --vm $(BUILD)/nf_file_run --vm $(BUILD)/nf_file_run_asan
	$(PYTHON) tests/asm.py --nfas $(BUILD)/nfas --nfas $(BUILD)/nfas_asan --nfrun $(BUILD)/nfrun --nfrun $(BUILD)/nfrun_asan
	@$(MAKE) --no-print-directory interp

# CompCert's interpreter runs the VM by C's own semantics and stops at the first
# undefined behaviour any vector reaches.
interp: $(BUILD)/nf_ref
	@test -s $(BUILD)/interp.c || { echo "FAIL interp: no vectors, run make test"; exit 1; }
	@$(CCOMP) -interp -quiet -Isrc -Itests $(BUILD)/interp.c > $(BUILD)/interp.out 2> $(BUILD)/interp.err; code=$$?; \
	 if [ $$code != 0 ]; then echo "FAIL interp: exit $$code"; tail -3 $(BUILD)/interp.out; cat $(BUILD)/interp.err; exit 1; fi
	@$(BUILD)/nf_ref < $(BUILD)/interp.c.lines > $(BUILD)/interp.want
	@n=$$(wc -l < $(BUILD)/interp.want | tr -d ' '); [ "$$n" -ge 100 ] || { echo "FAIL interp: only $$n vectors"; exit 1; }
	@cmp -s $(BUILD)/interp.out $(BUILD)/interp.want || { echo "FAIL interp: output differs from the specification"; exit 1; }
	@echo "PASS interp: $$(wc -l < $(BUILD)/interp.want | tr -d ' ') vectors, no undefined behaviour reached, output matches"

mutation: all
	$(PYTHON) tests/mutation.py

clean:
	rm -rf $(BUILD)
	find theories \( -name '*.vo*' -o -name '*.glob' -o -name '.*.aux' \) -delete
