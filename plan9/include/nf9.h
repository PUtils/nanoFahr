/* The C99 names nanoFahr's portable C uses, in terms of Plan 9's own libc.

   web/nf_vm.c, web/nfweb.c and tools/nf_file.c include <stdint.h> and <stdlib.h>. Plan 9 has neither: it has <u.h> and <libc.h>.
   The mkfile puts this directory first on the include path, and each of those names here is a one-line header that includes this
   file, so the shared sources compile as they are. Plan 9's headers have no include guards, so they are included once, here. */
#ifndef NF9_H
#define NF9_H

#include <u.h>
#include <libc.h>

typedef u8int uint8_t;
typedef u16int uint16_t;
typedef u32int uint32_t;
typedef u64int uint64_t;
typedef int int32_t;
typedef vlong int64_t;
typedef uintptr uintptr_t;
/* malloc's argument. On amd64 and arm64 a ulong is 32 bits, so nfweb.c's take refuses more than 4 GiB as not fitting. */
typedef ulong size_t;

#endif
