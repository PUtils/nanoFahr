# The channel: plan for step 3

Step 3 of [graphics.md](../../docs/design/graphics.md): how a nanoFahr program reaches its FahrGPU instance, and the proof of the two
as one system. [`gpuChannelScript.sml`](gpuChannelScript.sml) already defines the six operations (`chan_step`) over a byte memory and
the GPU's state. What is added is the nanoFahr side and the system.

## The VM side: `hostio` on a GPU capability

The design says the channel is host calls on a capability, so **the nanoFahr machine does not change**: no opcode, no new trap, no new
field in the format. A GPU capability is an ordinary capability number; a program uses it with `hostio cap`, whose arguments the
machine already checks (`exec`'s `HostIo` case: granted, both ranges inside memory, both lengths under `io_cap`) before the host runs.

| Register | Meaning |
|---|---|
| `r5` | The operation in its low byte (1 create, 2 upload, 3 load, 4 dispatch, 5 download, 6 present), a buffer in the next three bytes, a word offset in the top four; for `create`, all but the low byte are the size |
| `r1`, `r2` | The input bytes: the data of `upload` and `load`, or the argument words of `dispatch` (kernel, workgroups, threads per workgroup, how many buffers, the buffers, the bounds) and `present` (width, height) |
| `r3`, `r4` | The output bytes: the data of `download` |
| `r0` on return | The reply: a handle, 0 for done, or a refusal code with the top bit set; `r1` how many bytes came back |

So `upload b, off, a, len` is `hostio` with `r1 = a`, `r2 = 4 len`; `download b, off, a, len` has `r3 = a`, `r4 = 4 len`, and the
host's answer is exactly those bytes. One call moves at most `io_cap` bytes; more is a loop in the program.

## The system

Each nanoFahr instance `i` holds its own FahrGPU instance `gs i`, on capability `gc i`, with grant `gr i`. `gpu_hosts gc gr host`
answers `hostio` on `gc` by `chan_io`, which is `chan_step` on a memory made of the call's input bytes, and `host` on `gc` by 0; every
other capability goes to `host`. A step of the system (`gsys_step`) is one instance's `step` with that host, over its GPU and the
shared world; `gsys_run` runs a schedule, as `sys_run` does. The state is the nanoFahr instances, their GPUs, and the rest of the
world. The queue the implementation keeps between the two machines is not in the definition, whose meaning is sequential.

## The grant's limits

The first `chan_step` limited only the buffers' words and a dispatch's work, so it accepted states no finite host holds: any number
of buffers (`create 0` always fit), any number and size of kernels, and a dispatch whose threads' registers (numbered up to 2^32) and
frames need more memory than there is. The grant now has a limit for each, each checked on its own and refused with `NoRoom`:

| Field | What it bounds |
|---|---|
| `max_words` | The words of all buffers, as before |
| `max_buffers` | How many buffers exist, empty ones included |
| `max_kernels` | How many kernels are loaded |
| `max_kernel_cells` | The cells of the loaded kernels' trees (`kernel_cells`, the loader's count, eight of them its block) |
| `max_scratch` | The cells of one dispatch's working space (`scratch_cells`: every thread's registers, five cells per frame, its count, and the workgroup memory), freed when the dispatch returns |
| `max_work` | The thread steps of one dispatch, as before (`TooMuchWork`) |

**Two budgets of cells**, with these names and refusals. Going over `max_kernel_cells` or `max_scratch` is
`NoRoom`, like the other room limits. `LoadKernel` refuses `OutOfRange`, then `BadKernel`, then `NoRoom` (too many kernels, or their
cells over `max_kernel_cells`). `Dispatch` refuses `NoKernel`, then `NoBuffer`, then `TooMuchWork`, then `NoRoom` (its working space
over `max_scratch`); whether a dispatch fits does not depend on the kernels loaded. The host reserves both, in separate regions.

## The theorems

1. **The channel computes the definition** (`gpu_hostio`): a `hostio` on the GPU capability, its registers set as above, leaves the
   instance's memory and the GPU as `chan_step` does on the instance's memory and its GPU, and `r0` its reply.
2. **Frame:** the existing `memory_confinement` and `capability_safety` hold for any host, so for `gpu_hosts`; with `chan_step_frame`
   a program reaches only its memory, and through its GPU capability only that GPU's buffers, inside its grant. Added: a step changes
   the GPU only by a granted `hostio` on its capability, and the rest of the world only by a call on another (`gpu_world_frame`).
3. **Non-interference across instances** (`gpu_non_interference`): the existing theorem asks that no other instance hold any
   capability. With a GPU each it generalizes: if every other instance holds no capability but its own GPU's, instance `i`, its GPU
   and the world end the same under any schedule, whatever the others are, hold or do with their own GPUs.
4. **In Pancake:** the channel runs in Pancake, not behind the FFI, so the whole system is proved down to Pancake: a call on the GPU
   capability reaches `gpu_chan`, which keeps the GPU's buffers and kernels in Pancake memory and calls FahrGPU's interpreter
   (`gpu.pnk`) for a dispatch. Every other host call still goes to `@host` and `@hostio`.

## Where the branch to the channel lives: a runner beside `vm_step`

The branch is in [`../vm/gpurun.pnk`](../vm/gpurun.pnk), not inside `vm.pnk`. `vm_gpu_step(k, gc, g)` reads the instruction at the pc;
if it is `host` or `hostio` on the instance's GPU capability `gc`, granted, and the machine would not refuse it (fuel, the pc, both
ranges, the io limit), it does the call itself, through `gpu_chan`; otherwise it calls `vm_step(k)`, unchanged. `vm_gpu_run` and
`vm_gpu_sys_run` are `vm_run` and `vm_sys_run` over it.

Why, on the merits:

- **Nothing proved is reopened.** Inside `vm.pnk`, the branch needs the GPU capability and the GPU's address in the control block:
  either new words in `rep`, which every opcode's proof establishes, or a new hypothesis on `vm_step_correct` carried through
  `vmLoop`, `vmSys`, `nfrun.pnk`, `nfrunMain` and `compiled/`. And any edit to `vm.pnk` rebuilds the 70 theories above it, hours a try.
  Beside it, `vm_step_correct` is used as it stands: the runner's proof is the GPU path, from `rep`, plus `vm_step_correct` and
  `step_lift_gen` (what `vm_step` does is what `step` with `gpu_hosts` does, the call on the GPU capability aside).
- **The same guarantee.** The channel is still Pancake, proved, with no FFI between the VM and FahrGPU.
- **A host without a GPU pays nothing.** It runs `vm_run` as now; only the GPU runner decodes the instruction twice, a few loads a step.
- **The cost:** a program with a GPU needs the runner's entry points, in `nfrun` and the C API, beside the existing ones.

`step_lift_gen` and `gpu_host_word` in [`gpuSysScript.sml`](gpuSysScript.sml) are the two machine facts the runner's proof needs
beyond `gpu_hostio`.

## The channel in Pancake: `chan.pnk`

[`chan/chan.pnk`](chan/chan.pnk) is the channel's body: `gpu_chan(g, r5, m, xa, xl, ya, yl)` does one operation of `chan_step`, as
`chan_io` reads it from the call, on the GPU block at `g` and the instance's memory at `m`, returns the reply word and leaves at `g` the
number of bytes answered, written from `ya`. It is in the same program as the VM, the interpreter and the loader, so the GPU's float
functions are named `fadd32` ... `rnd32` and the loader's `lreg`, apart from the VM's double-precision `fadd` ... and its `reg`.

The GPU block holds the grant, what is used of it, and its regions, each sized from the grant: the buffer table and the buffer words
(`max_words`), the kernel table, a region of `max_kernel_cells` cells and a slack for the kernels' blocks from the bottom, a region of
`max_scratch` cells for a dispatch's working space, staging words for a call's input, a dispatch's control block, buffer table and bounds, and the image
presented. A buffer's words are 32-bit values held zero-extended, one a cell, as the interpreter reads them, so a dispatch runs on the
buffers in place.

- **LoadKernel** stages the words and calls the loader's `load` where the kernels' cells end, with the cells left: it takes the kernel
  exactly if it is one and fits (`load_correct`). If not, it calls `load` again with a slack after `max_kernel_cells`, enough for a kernel of
  the most words a call can bring (four cells a word, an `if` being one word and four cells), which then answers exactly whether the
  words are a kernel: `NoRoom` or `BadKernel`, in `chan_step`'s order. The kernel's cells are counted from its tree (`scells`).
- **Dispatch** checks the kernel and the buffers, then the work: `srank` from the tree and the bounds, held at `max_work + 1` at most
  so that nothing overflows, times the threads; then the working space as `prep` lays it out, against `max_scratch`. It then writes the
  dispatch's buffer table (the named buffers' addresses and sizes) and bounds, and calls `prep` and the interpreter's `dispatch`.
- **Create, Upload, Download, Present** move words between the instance's bytes and the buffer cells.

What the host must give the block, beyond the grant (the proof's hypotheses): `max_work < 2^31`, `max_scratch < 2^24` (so `prep`'s
limits follow from the room check), `max_words < 2^32`; staging words for the most bytes one call can bring (`io_cap`), the slack four
times that and eight more; and every region apart from the others and from the instance's memory.

**The kernel format changed to the loader's.** `gpuChannel` first wrote a buffer as two words, `[1; b]`; the loader, proved down to
Pancake, reads one, `b + 1` (0 for workgroup memory). The definition now reads it as the loader does, so the format is one; a kernel
can name buffers below `2^32 - 1`.

**Tested** ([`chan/test`](chan/test)): `checkchan.py` runs `gpu_chan`, compiled with cake with the interpreter and the loader,
against `chan_step` and `chan_io` written out in Python with `check.py`'s dispatch, on 1,200 random sessions of about 20 calls each
(23,000 calls, 285 dispatches done, 103 of them changing a buffer): every operation, on buffers and kernels that exist or not, kernels cut short, run on or with a bad word, inputs of
the wrong length, and the work, kernel-cell and scratch limits at exactly a kernel's or a dispatch's need and one below. Every reply, every byte answered and every
image agree. Of ten bugs planted in `chan.pnk` (a rank, a count of cells, both room checks and the work check off by one, the bytes
answered, the buffer limit, the If's children, the second load's slack), all nine that changed the code were caught.

## Proved

In [`gpuSysScript.sml`](gpuSysScript.sml), no cheat:

| Theorem | What it says |
|---|---|
| `gpu_hostio` | A `hostio` on the GPU capability that the machine does not refuse is `chan_step` on the instance's memory and GPU (`vm_op` reads the operation from the registers); r0 is its reply and r1 the bytes answered. An operation the registers do not name is refused with BadShape and changes nothing |
| `step_lift` | Without its GPU capability granted for the instruction, an instance steps as with the host alone, its GPU untouched |
| `gpu_world_frame` | A step changes the GPU only by a granted `hostio` on its capability, and the rest of the world only by a granted call on another |
| `gpu_step_grant` | The GPU stays inside its grant, keeps every buffer at its size, and loses no kernel |
| `gsys_instance_frame` | One instance's step leaves every other instance and its GPU as they were |
| `gsys_run_no_gpu` | With no GPU capability granted, the system is `sys_run`, every GPU unchanged |
| `gpu_non_interference` | If every other instance holds no capability but its own GPU's, instance `i`, its GPU and the world end the same under any schedule, whatever the others hold or do |

In [`chan/`](chan), `chan.pnk` against the definition, so far (each theory ends with a no-cheat check):

| Theory | What it proves |
|---|---|
| `gpuChanSpec` | What `chan.pnk` relies on of `chan_step`: a dispatch of no threads changes nothing (`dispatch_no_threads`); the rank and the work held at a cap compare with the cap as the numbers do (`min_mul`, `min_seq`, `min_loop`, `min_fuel`, `min_cap`); a kernel takes at most four cells a word (`kernel_cells_words`), which sizes the loader's slack |
| `chanWalk` | The walks over a loaded tree, by induction on it: `ecells` and `scells` return `exp_cells` and `stmt_cells`, and `srank` returns `MIN (srank env s) c` from the bounds in memory, every sum and product below 2^64 |
| `chanBytes` | `rdw` reads `get_word`'s word from four byte loads, and `wrw` writes a word's four `byte`s, leaving every other byte and word as it was; what a byte store does to every later byte load (`store_byte_load`); `refused` returns the refusal's reply word, as a tail call for each code (`tail_refused_codes`) |
| `chanLoops` | The copy loops, each a lemma about its `While`: words read into cells (`rd_loop`: upload, the staging, a dispatch's bounds), a buffer's words written out as bytes (`wr_loop`: download), a dispatch's handles checked (`hk_loop`) and its table copied (`tb_loop`), and cells copied (`cp_loop`: present); create's zeros are gpuSwp's `fill_loop` |
| `chanLoad` | The loader's view of a kernel is `chan_step`'s: `dkernel = dec_kernel` (the loader checks the barriers as it decodes, `dec_kernel` after), and `scells`, `snr`, `sdepth` are `stmt_cells`, `stmt_regs_n`, `frames_n` |
| `chanRep` | The GPU block's representation (`chan_rep`: the grant, what is used, each buffer's table entry and words, each kernel's table entry and `load_at`, the image) and its regions (`gpu_geom`: eleven regions, each addressable, none wrapping, every two apart, as rewrites in `geom_apart` and `geom_regs`) |
| `chanOps` | Each operation against `chan_step`: the reply, the GPU state after in `chan_rep`, and nothing outside the GPU's cells changed (`gframe`). `create_correct` (a new buffer of zeros, or `NoRoom`), `upload_correct` (the host's words into a buffer, or `NoBuffer`, `OutOfRange`), `download_correct` (a buffer's words to the host's bytes) and `present_correct` (the image), the host's bytes in `host_rep` |
| `chanKernel` | `loadkernel_correct`: LoadKernel of `4 * n` bytes in range, from the staged words through both `load` calls: the kernel at the end of the kernels' cells with its table entry and counts (`loadk_rep`), or `NoRoom`, or `BadKernel`. It rests on the loader bounding its clock whether it takes the words or refuses them (gpuLoad's `load_correct`) |
| `chanDisp` | `chan_dispatch_correct`: Dispatch of `n` words, at most `nsw` and below 2^32, with at most `n - 4` handles: the reply `chan_step` gives, the host as it was, the buffers the dispatch leaves in `chan_rep` and nothing outside the GPU's cells changed. The checks in `chan_step`'s order, the bounds and the handle table copied to the dispatch's cells (`bounds_at`, `gmem_at`), the arena apart from the rest (`dgeom`, from `gpu_geom`), then `prep` and the interpreter (`loaded_dispatch_dclk`). `dispatch_short`: fewer than four words, or more handles than words, is refused with `BadShape` and changes nothing |
| `chanCall` | `gpu_chan_correct`: one call, r5's fields and the input's words read as `chan_args` reads them (`gchan`): the reply `chan_step` gives, or `BadShape` for a call `chan_args` does not name; the GPU after in `chan_rep`, the host's bytes after in `host_rep` (a download's written), cell 0 of the block holding the bytes answered (`gout`), and nothing else changed. Each operation through its theorem above (`call_create` ... `call_present`); every operation leaves cell 0 as it was, so the 0 `gpu_chan` stores first stands unless a download writes its length |

The runner, in [`../vm/vmGpuStepScript.sml`](../vm/vmGpuStepScript.sml) and [`run/`](run), one instance's step up to the whole system:

| Theory | What it proves |
|---|---|
| `vmGpuStep` | One pass of `vm_gpu_step` down to its calls: `vm_gpu_step_call` (a byte call on the GPU capability that the machine does not refuse is one call of `gpu_chan`, its reply and length in registers 0 and 1), `vm_gpu_step_host` (a word call answers 0), `vm_gpu_step_other` (every other step, the refused calls included, is `vm_step`'s) |
| `gpuRun` | `vm_gpu_step_correct`: one pass is one `step` with `gpu_hosts`, memory after it representing the machine (`rep`) and its GPU (`chan_rep`), the FFI state the rest of the world, and nothing changed but what `vm_step` may write and the GPU's cells. `vm_gpu_run_correct`: the loop is `run`, and returns the status of the stopped machine. `vm_gpu_sys_run_correct`: several instances, each with its GPU, under a schedule, are `gsys_run` |

With them the channel is proved from `gsys_run` down to its Pancake source. Not covered: the runner's compiled code, which has no
theorem as `nfrun`'s has, and the display buffers, which are not in the definition. What the runner assumes beyond the channel and the
VM: no cell of a GPU is a word an instance reads or writes or another GPU's (`gpu_layout`, `gsys_layout`), the io limit is at most four
bytes a staging word, an instance's memory is below 2^62 bytes, and the clock is what the steps taken need (`gstep_clk`, `grun_clk`,
`gsys_clk`).

The proof assumes of the grant and the block what the program's 64-bit arithmetic needs (`gpu_geom`): `max_work` below 2^31,
`max_scratch` below 2^24, `max_buffers` and `max_kernels` below 2^32, and slack of at least four cells a staging word; Dispatch
also asks `max_words` below 2^32. A call asks its input and output inside the instance's memory, the input at most four
bytes a staging word and below 2^32 bytes.

In [`gpuChannelScript.sml`](gpuChannelScript.sml), `chan_step_limits` (no operation takes the buffers, the kernels or the kernels'
cells past the grant), and FahrGPU's own frame: `dispatch_frame` (a dispatch leaves every buffer it does not
name as it was) and `chan_step_bufs` (an operation changes a buffer only if it names it).
