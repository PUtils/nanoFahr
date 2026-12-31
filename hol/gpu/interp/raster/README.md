# fgraster: fahrdraw command words to pixels, from C

`libfgraster.a` takes a fahrdraw command buffer as bytes and gives back its image. It checks the buffer with fahrdraw's checker
(`core/fd.pnk`, the code behind `fd_check`) and runs fahrdraw's raster kernel (`kernel/raster.fgk`) on FahrGPU's interpreter
(`../gpu.pnk`, `../gpuops.pnk`, `../gpuload.pnk`), one thread per pixel. Checker and interpreter are one Pancake program compiled by
CakeML. The ABI is [`fgraster.h`](fgraster.h).

```c
int fgr_init(void);
int fgr_raster(const uint8_t *cmd, size_t cmd_bytes, uint32_t *pixels, size_t pixel_cap, uint32_t *width, uint32_t *height);
```

| File | What it is |
|---|---|
| [`fgraster.h`](fgraster.h) | The ABI: bounds, answers, the pixel format |
| [`raster.pnk`](raster.pnk) | The Pancake entry points: the checker on a block, then load, layout and dispatch |
| [`fgraster.c`](fgraster.c) | The C side: the runtime set up once, the words copied in, the dispatch laid out, the pixels copied out |
| [`fgr_fd.c`](fgr_fd.c) | The draw seam's names: fahrdraw's `fd_init` and `fd_check`, and `fd_raster`, over the same program |
| [`gen_kernel.py`](gen_kernel.py) | Build step: fahrdraw's kernel words as C, after checking they are what fahrdraw's generator writes |
| [`test/test_fgraster.py`](test/test_fgraster.py) | Every answer against fahrdraw's `fd_check`, every image against fahrdraw's interpreter run, word for word |

## The draw seam's names

A runner written against fahrdraw's `fd_init` and `fd_check` and the seam's `fd_raster` (microFahr's draw runner, `host/mfdraw.c`)
links this archive in place of `libfahrdraw.a`:

```c
int fd_init(uint64_t heap_bytes);                                               /* heap_bytes unused: the memory is fixed */
int fd_check(const uint32_t *words, size_t n, size_t sources, fd_info *info);   /* fahrdraw's checker, answer for answer */
int fd_raster(const uint32_t *words, size_t n, uint32_t width, uint32_t height, uint32_t *px);
```

- `fd_raster` checks the words again before it runs them.
- It answers 0, or nonzero with nothing written: fahrdraw's `FD_E_*` number for a refused buffer, 33 if `width` and `height` are
  not the buffer's, 32 before `fd_init`.
- `px` holds `width * height` words.
- These three are the archive's only global names without `fgr_`. They sit in an object of their own, which a program that uses
  only `fgraster.h` never pulls in.

## Building and testing

```
make FAHRDRAW=<fahrdraw checkout> CAKE=<directory of cake>
make test FAHRDRAW=<fahrdraw checkout>
```

`make test` runs the comparison twice: through `fgr_raster`, and through `fd_init`, `fd_check` with no sources, and `fd_raster`, as the
draw runner calls them. The test needs fahrdraw built (`build/libfahrdraw.dylib` and `build/fdinterp`).

## Bounds

- `fgr_init` takes one block, about 48 MiB: the interpreter's memory for the largest image (2048 × 2048) and command buffer
  (262,144 words), and its stack.
- After that nothing is allocated. `fgr_raster` reads at most `4 * FGR_MAX_WORDS` bytes, writes at most `pixel_cap` words and keeps
  no pointer.
- There is no sources buffer, so images, glyphs and paints that read one are refused (13, as `fd_check` refuses them).

## Linking beside another CakeML program

- Every CakeML program defines the same runtime names (`cml_main`, `cml_heap`, `cml_stack`, …). The Makefile renames this
  program's to `fgr_cml_*` and `fgr_cake_*`, and checks that every global name in the archive starts with `fgr_`, apart from its one
  foreign call, `ffifgrbase`, and the three seam names.
- The library links into a program that has its own CakeML code, such as a nanoFahr runner. A second fahrdraw archive must not be
  linked there: `libfahrdraw.a` keeps the unrenamed names.

## What is proved

- The image is fahrdraw's specification's, by fahrdraw's `raster_correct` and the interpreter's proof against FahrGPU's
  definition.
- The buffer the kernel runs is one fahrdraw's checker accepted.
- The C copying and the two Pancake entry points are glue with the status of the interpreter's test harness (`../test/harness_ffi.c`).
  The test checks them against fahrdraw's own runs.

## Speed

This is the interpreter, not a GPU: a 640 × 480 frame of 200 rectangles takes about 25 s on an M1 Pro, and 2048 × 2048 about
85 s. A frame costs in proportion to pixels times commands.
