# Needs the opam switch from docs/setup.md to be active: eval "$(opam env --switch=nanofahr)"
#
# All C that can reach a build is compiled with CompCert. clang appears once, for a
# sanitizer build of the tests, because CompCert has no sanitizers. It never ships.

ROCQ      ?= rocq
CCOMP     ?= ccomp
OCAMLOPT  ?= ocamlopt
PYTHON    ?= python3
CLANG     ?= clang
ROCQFLAGS  = -Q theories NanoFahr
BUILD      = build

VOS = theories/Machine.vo theories/Step.vo theories/Theorems.vo theories/Isolation.vo \
      theories/Invariants.vo theories/Encoding.vo theories/Examples.vo
VM_SRC = src/nf_vm.c src/nf_vm.h
CHECK_SRC = src/nf_check.c
RUN_SRC = tests/nf_run.c tests/harness.h

.PHONY: all proofs check-axioms vm test api interp mutation clean

all: proofs check-axioms vm test

proofs: $(VOS)

theories/Machine.vo: theories/Machine.v
theories/Step.vo: theories/Step.v theories/Machine.vo
theories/Theorems.vo: theories/Theorems.v theories/Step.vo
theories/Isolation.vo: theories/Isolation.v theories/Step.vo
theories/Invariants.vo: theories/Invariants.v theories/Step.vo
theories/Encoding.vo: theories/Encoding.v theories/Machine.vo
theories/Examples.vo: theories/Examples.v theories/Step.vo

%.vo: %.v
	$(ROCQ) compile $(ROCQFLAGS) $<

# A theorem resting on an axiom would pass the build while proving less.
check-axioms: $(VOS) | $(BUILD)/.dir
	@$(ROCQ) compile $(ROCQFLAGS) theories/Assumptions.v > $(BUILD)/assumptions.txt 2>&1 || { cat $(BUILD)/assumptions.txt; exit 1; }
	@n=$$(grep -c 'Closed under the global context' $(BUILD)/assumptions.txt); \
	 want=$$(grep -c '^Print Assumptions' theories/Assumptions.v); \
	 if [ "$$want" = 0 ] || [ "$$n" != "$$want" ] || grep -q '^Axioms:' $(BUILD)/assumptions.txt; then \
	   cat $(BUILD)/assumptions.txt; echo "FAIL check-axioms: $$n of $$want axiom-free"; exit 1; \
	 fi; echo "PASS check-axioms: $$n of $$want theorems use no axioms"

$(BUILD)/.dir:
	mkdir -p $(BUILD)/ref
	touch $@

vm: $(BUILD)/nf_run

$(BUILD)/nf_run: $(VM_SRC) $(CHECK_SRC) $(RUN_SRC) | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -Itests -o $@ tests/nf_run.c src/nf_vm.c src/nf_check.c

$(BUILD)/api_test: $(VM_SRC) $(CHECK_SRC) tests/api_test.c | $(BUILD)/.dir
	$(CCOMP) -O -Isrc -o $@ tests/api_test.c src/nf_vm.c src/nf_check.c

# Test-only: a second compiler, and runtime checks CompCert does not have.
$(BUILD)/nf_run_asan: $(VM_SRC) $(CHECK_SRC) $(RUN_SRC) | $(BUILD)/.dir
	$(CLANG) -std=c11 -Wall -Wextra -g -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc -Itests -o $@ tests/nf_run.c src/nf_vm.c src/nf_check.c

# The specification, extracted to OCaml, as the test oracle.
$(BUILD)/ref/nanofahr.ml: theories/Extract.v theories/Step.vo | $(BUILD)/.dir
	$(ROCQ) compile $(ROCQFLAGS) theories/Extract.v

$(BUILD)/nf_ref: $(BUILD)/ref/nanofahr.ml ref/main.ml
	cp ref/main.ml $(BUILD)/ref/main.ml
	cd $(BUILD)/ref && $(OCAMLOPT) -w -a nanofahr.mli nanofahr.ml main.ml -o ../nf_ref

test: $(BUILD)/nf_ref $(BUILD)/nf_run $(BUILD)/nf_run_asan $(BUILD)/api_test
	$(BUILD)/api_test
	$(PYTHON) tests/conformance.py --ref $(BUILD)/nf_ref --vm $(BUILD)/nf_run --vm $(BUILD)/nf_run_asan --interp $(BUILD)/interp.c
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
