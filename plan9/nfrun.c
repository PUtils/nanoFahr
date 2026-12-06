/* nfrun for Plan 9: the runner of hol/vm/rt/nfrt.c, with the same command line and the same capabilities, around the C VM of web/.

   The proved runner is CakeML's Arm64 output, which Plan 9's compilers cannot take, so this one runs web/nf_vm.c, the VM the web page
   runs, loaded by web/nfweb.c as nfrun.pnk loads a file. This file is what nfweb.c imports from its page: the two host calls and
   the report of how the run ended. Nothing here is proved; docs/plan9.md says what is tested.

   Capabilities it can provide, and only when --allow names them:
     1  hostio: write the input bytes to fd 1. Returns how many were written.
     2  hostio: read up to the output limit from fd 0. Returns how many were read.

   The exit status is a string, as Plan 9's always is: empty for a halt with 0, the halt value in decimal for any other halt, all 64
   bits of it; "stopped" after a trap or running out of fuel, "refused" for a refused file, "memory" if it does not fit, and "usage"
   or "open" for the command line or the file system. --stats prints on fd 2 the line web/test/files.c prints, then the steps
   taken and the time. */
#include "nf_vm.h"
#include "nf_file.h"

#define TABLE_LEN 16
#define MAX_FILE (64ULL << 20)
#define DEFAULT_MAX_MEM (64ULL << 20)
#define DEFAULT_MAX_IO (64ULL << 10)
#define DEFAULT_FUEL 1000000000ULL
#define CHUNK (1L << 30)

int nfw_start(const uint8_t *file, uint64_t len, uint64_t fuel, const uint8_t *allow, uint64_t allow_len, const uint64_t *limits);
int nfw_run(uint64_t steps);
const nf_state *nfw_state(void);
const uint8_t *nfw_memory(void);

static char *path;
static int stats;
static uint64_t fuel = DEFAULT_FUEL;
static uint64_t calls;
static uint64_t mem_size;
static vlong t0;

static char *
parse_error(uint64_t r)
{
	switch((int)r){
	case 1: return "shorter than a header";
	case 2: return "not a .nfb file";
	case 3: return "a version this build cannot run";
	case 4: return "asks for more than the limits allow";
	case 5: return "more data than memory";
	case 6: return "its sections do not fill the file exactly";
	case 7: return "its capabilities are not strictly increasing";
	case 8: return "it requests a capability that was not allowed";
	case 9: return "it needs a module this host does not offer";
	}
	return "unknown error";
}

static char *
status_name(uint64_t s)
{
	switch((int)s){
	case 2: return "jump outside the code";
	case 3: return "illegal instruction";
	case 4: return "memory access out of bounds";
	case 5: return "division by zero";
	case 6: return "capability not held";
	case 7: return "out of fuel";
	case 8: return "transfer larger than the I/O buffer";
	case 9: return "host fault";
	}
	return "unknown status";
}

/* read and write take a long, which is 32 bits here; the VM's buffer can be larger. */
static uint64_t
put(uchar *b, uint64_t n)
{
	uint64_t done;
	long k, w;

	done = 0;
	while(done < n){
		k = n - done > CHUNK ? CHUNK : (long)(n - done);
		w = write(1, b + done, k);
		if(w <= 0)
			break;
		done += w;
	}
	return done;
}

static uint64_t
get(uchar *b, uint64_t n)
{
	uint64_t done;
	long k, r;

	done = 0;
	while(done < n){
		k = n - done > CHUNK ? CHUNK : (long)(n - done);
		r = readn(0, b + done, k);
		if(r <= 0)
			break;
		done += r;
		if(r < k)
			break;
	}
	return done;
}

/* nfrun offers no word capabilities. */
uint64_t
nfw_host(uint32_t cap, uint64_t a0, uint64_t a1)
{
	USED(cap, a0, a1);
	calls++;
	return 0;
}

uint64_t
nfw_hostio(uint32_t cap, uint64_t arg, uint8_t *buf, uint64_t in_len, uint64_t out_limit, uint64_t *out_len)
{
	uint64_t n;

	USED(arg);
	calls++;
	*out_len = 0;
	if(cap == 1)
		return put(buf, in_len);
	if(cap == 2){
		n = get(buf, out_limit);
		*out_len = n;
		return n;
	}
	return 0;
}

/* The line web/test/files.c prints for a file, so the two can be compared byte for byte, then the steps and the time. */
static void
report(uint32_t kind, uint64_t x, uint64_t y, uint64_t pc)
{
	const nf_state *s;
	const uint8_t *m;
	uint64_t hash, j;
	vlong t;
	int r;

	t = nsec() - t0;
	fprint(2, "%ud %llud %llud %llud %llud", kind, x, y, pc, calls);
	if(kind == 0){
		s = nfw_state();
		m = nfw_memory();
		for(r = 0; r < NF_NUM_REGS; r++)
			fprint(2, " %llud", s->regs[r]);
		hash = 0xcbf29ce484222325ULL;
		for(j = 0; j < mem_size; j++)
			hash = (hash ^ m[j]) * 1099511628211ULL;
		fprint(2, " %llud\nsteps %llud seconds %lld.%03lld\n", hash, fuel - s->fuel, t / 1000000000LL, t / 1000000LL % 1000);
	}else
		fprint(2, "\n");
}

void
nfw_done(uint32_t kind, uint64_t x, uint64_t y, uint64_t pc)
{
	if(stats)
		report(kind, x, y, pc);
	if(kind == 0 && x == NF_HALTED){
		if(y == 0)
			exits(nil);
		exits(smprint("%llud", y));
	}
	if(kind == 0){
		fprint(2, "%s: stopped at instruction %llud: %s\n", path, pc, status_name(x));
		exits("stopped");
	}
	if(kind == 1){
		fprint(2, "%s: refused: %s\n", path, parse_error(x));
		exits("refused");
	}
	fprint(2, "%s: does not fit in this process's memory\n", path);
	exits("memory");
}

static int
parse_u64(char *s, uint64_t *out)
{
	uint64_t v, d;

	v = 0;
	if(*s == 0)
		return 0;
	for(; *s != 0; s++){
		if(*s < '0' || *s > '9')
			return 0;
		d = *s - '0';
		if(v > (~0ULL - d) / 10)
			return 0;
		v = v * 10 + d;
	}
	*out = v;
	return 1;
}

static void
usage(void)
{
	fprint(2, "usage: nfrun [--allow CAP]... [--fuel N] [--max-mem BYTES] [--max-io BYTES] [--stats] file.nfb\n");
	exits("usage");
}

/* Plan 9 starts a process with the invalid, divide by zero and overflow traps on. The VM needs IEEE 754's default: round to
   nearest, and no traps (nf_vm.h, rule 7). */
static void
fpdefault(void)
{
	setfcr((getfcr() & ~(FPINVAL | FPZDIV | FPOVFL | FPUNFL | FPINEX | FPRMASK)) | FPRNR);
}

void
main(int argc, char *argv[])
{
	uchar allow[TABLE_LEN];
	uint64_t lim[5], max_mem, max_io, v, file_len;
	uchar *file;
	long n;
	int i, fd;

	fpdefault();
	max_mem = DEFAULT_MAX_MEM;
	max_io = DEFAULT_MAX_IO;
	memset(allow, 0, sizeof allow);
	for(i = 1; i < argc; i++){
		if(strcmp(argv[i], "--stats") == 0)
			stats = 1;
		else if(strcmp(argv[i], "--allow") == 0 || strcmp(argv[i], "--fuel") == 0 || strcmp(argv[i], "--max-mem") == 0
		|| strcmp(argv[i], "--max-io") == 0){
			if(i + 1 >= argc || !parse_u64(argv[i + 1], &v))
				usage();
			if(strcmp(argv[i], "--allow") == 0){
				if(v >= TABLE_LEN){
					fprint(2, "--allow: capabilities stop at %d\n", TABLE_LEN - 1);
					exits("usage");
				}
				allow[v] = 1;
			}else if(strcmp(argv[i], "--fuel") == 0)
				fuel = v;
			else if(strcmp(argv[i], "--max-mem") == 0)
				max_mem = v;
			else
				max_io = v;
			i++;
		}else if(path == nil && argv[i][0] != '-')
			path = argv[i];
		else
			usage();
	}
	if(path == nil)
		usage();
	fd = open(path, OREAD);
	if(fd < 0){
		fprint(2, "%s: %r\n", path);
		exits("open");
	}
	file = malloc(MAX_FILE + 1);
	if(file == nil){
		fprint(2, "%s: out of memory\n", path);
		exits("memory");
	}
	n = readn(fd, file, MAX_FILE + 1);
	if(n < 0 || n > MAX_FILE){
		fprint(2, "%s: cannot read it, or it is larger than %llud bytes\n", path, MAX_FILE);
		exits("open");
	}
	close(fd);
	file_len = n;
	if(file_len >= 24)
		for(i = 7; i >= 0; i--)
			mem_size = mem_size << 8 | file[16 + i];

	/* nfrt.c's @args: no limit on the code, the memory and I/O asked for, sixteen capabilities, and the f64 module. */
	lim[0] = ~0ULL;
	lim[1] = max_mem;
	lim[2] = max_io;
	lim[3] = TABLE_LEN;
	lim[4] = NF_MODULES_BUILT;
	t0 = nsec();
	if(nfw_start(file, file_len, fuel, allow, TABLE_LEN, lim))
		while(nfw_run(1ULL << 24))
			;
	fprint(2, "nfrun: the program ended without reporting\n");
	exits("memory");
}
