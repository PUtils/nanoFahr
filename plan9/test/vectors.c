/* web/test/vectors.c for Plan 9: the conformance vectors through web/nf_vm.c as 6c or 7c compiles it, with the floating point
   environment nfrun.c sets. Reads "mem_size fuel granted_mask modules hexcode" lines, "-" for no code, and prints each final state
   as web/test/harness.h does, with its test hosts, so the output can be compared byte for byte with the native build's. Vectors
   with more memory than malloc can give are not supported; plan9/test/run.sh leaves them out, as hol/vm/test/compare.py does.
   Test code only. */
#include "nf_vm.h"
#include <bio.h>

#define IO_CAP 32
#define LYING_CAP 7

static uint8_t io_buf[IO_CAP];

static uint64_t
test_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1)
{
	uint64_t *world, r;

	world = ctx;
	r = a0 + 3 * a1 + *world + cap;
	*world = *world + 1;
	return r;
}

/* harness.h's test_host_io: each input byte plus one, as far as the limit allows, except one capability that claims more than it
   was allowed. Both count their calls in the world. */
static uint64_t
test_host_io(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf, uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
	uint64_t *world, ret, n, i;

	world = ctx;
	ret = arg + 3 * in_len + *world + cap;
	*world = *world + 1;
	if(cap == LYING_CAP){
		*out_len = out_limit + 1;
		return ret;
	}
	n = in_len;
	if(n > out_limit)
		n = out_limit;
	for(i = 0; i < n; i++)
		buf[i] = buf[i] + 1;
	*out_len = n;
	return ret;
}

static int
hexval(int c)
{
	if(c >= '0' && c <= '9')
		return c - '0';
	if(c >= 'a' && c <= 'f')
		return c - 'a' + 10;
	return -1;
}

static void
run(Biobuf *out, uchar *code, uint64_t code_len, uint64_t mem_size, uint64_t fuel, uint64_t mask, uint64_t modules)
{
	uint8_t granted[64];
	uint64_t world, hash, j;
	uchar *mem;
	nf_prog p;
	nf_state s;
	int i;

	mem = nil;
	if(mem_size != 0){
		mem = malloc(mem_size);
		if(mem == nil)
			sysfatal("out of memory for %llud bytes", mem_size);
		memset(mem, 0, mem_size);
	}
	world = 0;
	for(i = 0; i < 64; i++)
		granted[i] = (mask >> i) & 1;
	for(i = 0; i < NF_NUM_REGS; i++)
		s.regs[i] = 0;
	p.code = code;
	p.code_len = code_len;
	p.mem = mem;
	p.mem_size = mem_size;
	p.granted = granted;
	p.granted_len = 64;
	p.host = test_host;
	p.host_ctx = &world;
	p.host_io = test_host_io;
	p.io_buf = io_buf;
	p.io_cap = IO_CAP;
	p.modules = modules;
	s.pc = 0;
	s.fuel = fuel;
	s.halt_code = 0;
	s.status = NF_RUNNING;
	while(s.status == NF_RUNNING)
		nf_step(&p, &s);
	hash = 14695981039346656037ULL;
	for(j = 0; j < mem_size; j++)
		hash = (hash ^ mem[j]) * 1099511628211ULL;
	Bprint(out, "%ud %llud %llud %llud %llud", s.status, s.halt_code, s.pc, s.fuel, world);
	for(i = 0; i < NF_NUM_REGS; i++)
		Bprint(out, " %llud", s.regs[i]);
	Bprint(out, " %llud\n", hash);
	free(mem);
}

void
main(void)
{
	Biobuf in, out;
	char *line, *f[6];
	uchar *code;
	long n, i;
	int hi, lo;

	setfcr((getfcr() & ~(FPINVAL | FPZDIV | FPOVFL | FPUNFL | FPINEX | FPRMASK)) | FPRNR);
	Binit(&in, 0, OREAD);
	Binit(&out, 1, OWRITE);
	while((line = Brdstr(&in, '\n', 1)) != nil){
		if(tokenize(line, f, nelem(f)) != 5)
			sysfatal("bad vector");
		n = 0;
		if(strcmp(f[4], "-") != 0)
			n = strlen(f[4]) / 2;
		if(n % NF_INSTR_BYTES != 0)
			sysfatal("code is not a whole number of instructions");
		code = malloc(n + 1);
		if(code == nil)
			sysfatal("out of memory");
		for(i = 0; i < n; i++){
			hi = hexval(f[4][2 * i]);
			lo = hexval(f[4][2 * i + 1]);
			if(hi < 0 || lo < 0)
				sysfatal("bad hex");
			code[i] = hi * 16 + lo;
		}
		run(&out, code, n / NF_INSTR_BYTES, strtoull(f[0], nil, 10), strtoull(f[1], nil, 10), strtoull(f[2], nil, 10),
			strtoull(f[3], nil, 10));
		free(code);
		free(line);
	}
	Bterm(&out);
	exits(nil);
}
