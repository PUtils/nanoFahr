/* The guest side of run.sh: a multiboot kernel for qemu-system-i386 that runs the IA-32 backend's code (ia32_image, written by
   hol/tr/ia32/emit) and gives every hand-over to the host. It talks to the host over COM1. The host sends a run:
     'R', u32 image length, the image, then the state.
   The state is: u32 memory size, pc, fuel, status and halt value (u64 each), the 16 registers (u64 each), the memory.
   The guest copies the image to code memory and lays out the control block and memory for it. It calls the image's start as
   cdecl f(k, step). Each call of step sends 'S' and the state, and takes 'T' and the state back: the host has run one step.
   When f returns, the guest sends 'D' and the state. 'Q' ends the session. */
#include <stdint.h>

#define MB_MAGIC 0x1BADB002u
#define MB_FLAGS 0x00010003u
extern char mb_header[], _start[], __bss_end__[];
__asm__(".section .text\n"
        ".globl _mb_header\n"
        ".align 4\n"
        "_mb_header:\n"
        ".long 0x1BADB002\n.long 0x00010003\n.long -(0x1BADB002 + 0x00010003)\n"
        ".long _mb_header\n.long _mb_header\n.long 0\n.long ___bss_end__\n.long _start\n"
        ".globl _start\n"
        "_start:\n"
        "  movl $_stack_top, %esp\n"
        "  andl $-16, %esp\n"
        "  call _kmain\n"
        "1: hlt\n  jmp 1b\n");

static inline void outb(uint16_t p, uint8_t v) { __asm__ volatile("outb %0, %1" : : "a"(v), "Nd"(p)); }
static inline uint8_t inb(uint16_t p) { uint8_t v; __asm__ volatile("inb %1, %0" : "=a"(v) : "Nd"(p)); return v; }

#define COM1 0x3F8
static void ser_init(void) {
  outb(COM1 + 1, 0); outb(COM1 + 3, 0x80); outb(COM1 + 0, 1); outb(COM1 + 1, 0); outb(COM1 + 3, 3); outb(COM1 + 2, 0xC7);
  outb(COM1 + 4, 3);
}
static void put(uint8_t c) { while (!(inb(COM1 + 5) & 0x20)) {} outb(COM1, c); }
static uint8_t get(void) { while (!(inb(COM1 + 5) & 1)) {} return inb(COM1); }
static void putn(const uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i++) put(p[i]); }
static void getn(uint8_t *p, uint32_t n) { for (uint32_t i = 0; i < n; i++) p[i] = get(); }
static uint32_t get32(void) { uint8_t b[4]; getn(b, 4); return b[0] | b[1] << 8 | b[2] << 16 | (uint32_t)b[3] << 24; }
static void put32(uint32_t v) { for (int i = 0; i < 4; i++) put((uint8_t)(v >> (8 * i))); }

void *memcpy(void *d, const void *s, uint32_t n) { uint8_t *a = d; const uint8_t *b = s; while (n--) *a++ = *b++; return d; }
void *memset(void *d, int c, uint32_t n) { uint8_t *a = d; while (n--) *a++ = (uint8_t)c; return d; }

#define MAX_IMAGE (1u << 20)
#define MAX_MEM (8u << 20)
uint8_t stack_area[1 << 16] __attribute__((aligned(16)));
__asm__(".globl _stack_top\n.set _stack_top, _stack_area + 65536\n");
static uint8_t code[MAX_IMAGE] __attribute__((aligned(16)));
static uint8_t mem[MAX_MEM] __attribute__((aligned(16)));
static uint64_t regs[16] __attribute__((aligned(16)));
static uint32_t ctl[14] __attribute__((aligned(16)));   /* the control block: eight 64-bit fields, as two words each */
static uint32_t mem_size;

static void send_state(void) {
  put32(mem_size); putn((const uint8_t *)ctl, 32); putn((const uint8_t *)regs, 128); putn(mem, mem_size);
}
static void take_state(void) {
  mem_size = get32(); getn((uint8_t *)ctl, 32); getn((uint8_t *)regs, 128); getn(mem, mem_size);
}

static void __attribute__((cdecl)) step(uint32_t *k) {
  (void)k;
  put('S'); send_state();
  if (get() != 'T') for (;;) __asm__ volatile("hlt");
  take_state();
}

typedef void __attribute__((cdecl)) code_fn(uint32_t *k, void (*s)(uint32_t *));

void kmain(void) {
  ser_init();
  put('H');
  for (;;) {
    uint8_t c = get();
    if (c == 'Q') { outb(0xF4, 0); for (;;) __asm__ volatile("hlt"); }
    if (c != 'R') continue;
    uint32_t len = get32();
    getn(code, len);
    take_state();
    ctl[8] = (uint32_t)regs; ctl[9] = 0; ctl[10] = (uint32_t)mem; ctl[11] = 0; ctl[12] = mem_size; ctl[13] = 0;
    ((code_fn *)code)(ctl, step);
    put('D'); send_state();
  }
}
