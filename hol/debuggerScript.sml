(* The debugger's reconstruction is faithful: the state it rebuilds for an earlier step, by
   restoring a checkpoint and replaying forward, is exactly the state the machine was in at that
   step. See debug/ and docs/design/debugger.md.

   The debugger (debug/nfdbg.c) snapshots the whole machine `state` — regs, mem, pc, fuel, stat —
   which is precisely the argument `step` takes, so a checkpoint captures everything `step` reads
   and writes; there is no hidden footprint to account for. The one thing `step` depends on besides
   the state is the host's world `w`, threaded through host calls. The debugger records every host
   answer and replays it when reconstructing the past, so reconstruction runs the SAME `step` under
   the SAME host from the checkpoint's `(state, world)`. Here the world `w` stands for that recorded
   oracle: the theorems quantify over every `fo`, `host` and `w`, so they hold for the real host and
   for a replay host alike.

   Everything reduces to `run` being iterated `step`, so running to a checkpoint and then onward is
   the same as running straight through. `machineScript.sml` has `step` and `run`; nothing here
   touches the Pancake VM or the compiled code — this is about the machine the debugger observes. *)

Theory debugger
Ancestors
  machine arithmetic

(* Running `n + m` steps is running `n` to a checkpoint, then `m` more from it. *)
Theorem run_add:
  !n m fo host p s w.
    run fo host (n + m) p s w =
    (let (s',w') = run fo host n p s w in run fo host m p s' w')
Proof
  Induct >> rw[run_def, arithmeticTheory.ADD_CLAUSES]
  >> pairarg_tac >> gvs[]
QED

(* Reconstruction is faithful. For any checkpoint step c no later than n, restoring the checkpoint
   state/world (run to c) and replaying n - c steps yields exactly the state and world of running n
   steps from the start. Reverse-step (c = n - 1), seek (any c) and reverse-continue (the latest c
   with a breakpoint) are all instances. *)
Theorem reconstruct_faithful:
  !c n fo host p s w.
    c <= n ==>
    (let (sc,wc) = run fo host c p s w in run fo host (n - c) p sc wc) =
    run fo host n p s w
Proof
  rpt strip_tac
  >> qspecl_then [`c`,`n - c`,`fo`,`host`,`p`,`s`,`w`] mp_tac run_add
  >> `c + (n - c) = n` by decide_tac
  >> rw[]
  >> pairarg_tac >> gvs[]
QED

(* Named instances, for the record. Reverse-step rebuilds step n - 1; a single-step checkpoint
   (c = n - 1) is the extreme, and any coarser checkpoint c < n works the same. *)
Theorem reverse_step_faithful:
  !n fo host p s w.
    0 < n ==>
    (let (sc,wc) = run fo host (n - 1) p s w in run fo host 1 p sc wc) =
    run fo host n p s w
Proof
  rpt strip_tac
  >> qspecl_then [`n - 1`,`n`,`fo`,`host`,`p`,`s`,`w`] mp_tac reconstruct_faithful
  >> `n - (n - 1) = 1` by decide_tac
  >> rw[]
QED
