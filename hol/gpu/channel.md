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
| `max_cells` | The cells of the loaded kernels' trees (`kernel_cells`, the loader's count, eight of them its block) and of a dispatch's working space (`scratch_cells`: every thread's registers, five cells per frame, its count, and the workgroup memory), together |
| `max_work` | The thread steps of one dispatch, as before (`TooMuchWork`) |

**One budget of cells, not two.** Kernel storage and dispatch scratch share `max_cells`: a dispatch is refused when the kernels already
loaded and its own working space would go over it. The channel keeps the kernels from the bottom of one region and lays the dispatch
out right after the last of them, so the region is exactly `max_cells` cells, none kept for a use the program does not make. Split in
two, the host would size each part for its worst case, and a program with one kernel and a large dispatch, or many kernels and small
dispatches, would be refused while memory sat free in the other part. The cost is that loading more kernels leaves less room for a
dispatch; that is in the definition, so it is the same on every host. The scratch is freed when the dispatch returns.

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

In [`gpuChannelScript.sml`](gpuChannelScript.sml), `chan_step_limits` (no operation takes the buffers, the kernels or the kernels'
cells past the grant), and FahrGPU's own frame: `dispatch_frame` (a dispatch leaves every buffer it does not
name as it was) and `chan_step_bufs` (an operation changes a buffer only if it names it).
