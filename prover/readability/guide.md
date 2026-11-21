# The readability test: the facilitator's guide

**Passed, 2026-11-21:** the port of `isolationScript.sml` was found readable. The tester's sheet has been removed. This
guide, with its answer key, and [`methods.md`](methods.md) are kept for a later round, such as the step 4 version of `exec_agree`.

This is the test that [the prover's design](../../docs/design/prover.md) names as the first test of the whole idea: show the
port of `isolationScript.sml` to a programmer who has never used a prover, and see whether they can follow why each claim holds,
without running anything. **Keep this guide away from the tester.** It has the answers.

## What you need

- **A tester.** Someone who writes C, Rust or Fahr and has never used Lean, Rocq, Isabelle or HOL. The test is not a result if the
  tester has used one of these. If you go through it yourself first, treat that as a dry run of the material.
- **The files:** the tester's sheet (removed after the test passed), [`methods.md`](methods.md), which is held back until after Part 2, and
  [`../isolation.fp`](../isolation.fp) with line numbers. Print them or put them on screen. The line numbers in the questions match
  `isolation.fp` at commit 47ce259.
- **About an hour,** and a way to take notes. A recording, with the tester's consent, catches more than notes do.

## How to run it

1. Say that this tests the file, not them. Ask them to think aloud.
2. Give them the tester's sheet and `isolation.fp`, and nothing else.
3. **Do not explain, hint or confirm.** If they ask what something means, say "what would you guess?" and write down the question.
   Each question they ask is a finding. Answering it would hide it.
4. After Part 2, give them `methods.md`, and let them go back over Part 2.
5. Finish with the questions at the end of this guide.

## What to write down

For each question, write down:
- whether the answer was **right, partly right or wrong**, by the key below;
- **how long** it took;
- **every word or symbol they stopped at,** and what they guessed it meant;
- for each proof in Part 2, whether they could say **why** it holds, and not only what it says.

A wrong answer from a careful reader is the most useful thing the test finds, because it shows exactly where the file misled them.

## Answer key

**Part 1**

1. It gives back `s` with the instruction's cost taken off the fuel, and with the status `Running`. Nothing else changes.
2. When the state is `Running`, has enough fuel for the instruction and has its `pc` inside the code, a step does one of two things. If
   there is no instruction at the `pc`, it traps `Illegal` from the charged state. Otherwise it runs the instruction from the charged
   state. So it is `step` with its three early exits ruled out.
3. When the instruction at the `pc` is `Host(cap)` or `HostIo(cap)`, for a `cap` that the program has been granted.
4. Unless the current instruction is a call through a granted capability, a step gives the same result with any two hosts. So without
   a capability, a program cannot learn anything from the host, because nothing it does depends on the host.
5. If the program has been granted no capability at all, then `n` steps give the same result with any two hosts. Question 4 is
   about one step, and allows capabilities as long as the current instruction is not a call through one. Question 5 is about a
   whole run, and needs there to be no capability at all.
6. Line 171, `to_num(s.regs(4)) < length(out)`: the host's answer, `out`, which line 169 names, is longer than the room the program
   gave in r4. "Writes nothing" becomes: the step ends as `charged(p, s)` trapped with `HostFault`. That is `s` with only its fuel
   and status changed, so memory and registers are as they were. **A finding to watch for:** the world does change, to `w'`. "Writes
   nothing" is about the program's memory, and the comment does not say so.
7. Only in the memory at addresses from `p.mem_size` up, outside the block. Their registers, their memory inside the block, `pc`,
   fuel and status are all equal.
8. If two states agree, then after one step they still agree, and the world is the same. So bytes outside the block can never
   affect what the program does, or what it tells the host. A program cannot read outside its sandbox, even indirectly.

**Part 2**

9. `step` takes the fuel off `s` and leaves the status alone, while `charged` also sets the status to `Running`. The `have` says that
   setting the status of `s` to `Running` changes nothing, because it is `Running` already. So the two states are the same. `step` is
   a `match` on `fetch(p, s.pc)`, so the proof takes the same two cases, and in each one it unfolds `step` and `charged`.
10. Induction on `n`. With `0`, `run` does nothing under either host. With `k + 1`, `run` is one step and then `k` more. Line 65
    shows that the step is the same under both hosts: `host_unreachable_without_capability` needs the current instruction not to be
    a granted call, and with nothing granted it is not. Line 66 names the state and world after that step. Line 67 is the claim
    itself, for `k`, from there. That is allowed because `k` is smaller than `k + 1`, which `decreases n` declares. Line 68 puts the
    step and the rest together. **Watch** whether they read `k + 1 =>` as "when `n` is some `k` plus 1", and line 67 as recursion.
11. In that case `n` is `0`, and the `requires` says `i < n`. No number is below 0, so the case cannot happen.
12. **Expected: no, or only partly.** The two `have`s, with their comment, can be followed: reads from inside the block are the same
    in both memories. Line 278 is one long chain of automation over every instruction, and the text does not show why each case
    closes. This is the weak spot we know about. Step 4 of the design, on branch `pr1nted/nifty-ardinghelli-0a8bd5`, rewrites
    `exec_agree` as eight groups of instructions, each with its reason. A second round of this test can compare the two.
13. The `if`s handle `step`'s early exits, one at a time, and each line after one knows its `if` was false. Line 290: the state is not
    `Running`, so `step` changes neither state, and they still agree. Line 291: there is not enough fuel, and since fuel and `pc` are
    equal, both run out. Line 292: the `pc` is past the code, and both trap `BadPc`. Then the `match`: with no instruction, both trap
    `Illegal`. With an instruction `i`, `exec_agree` is used on the two states after their fuel is paid, and they still agree.
    **Watch** whether they understand that an `if` with no `else` lets the rest of the block go on with the opposite assumed.

**Part 3**

- **A.** The `not` is gone, so the statement is about `x` *inside* the range, and says the write does not change it there. That is the
  opposite of the comment, and false: the write puts `bs` there. It cannot be proved.
- **B.** `i < n and n <= i` can never hold. So this theorem **can be proved, and says nothing**. It holds because nothing meets its
  `requires`. This is the mistake the design worries about most: a theorem that is checked, and does not say what its author
  believed. Notice whether the tester sees it, and how quickly.
- **C.** The `not` is gone: the claim is now about a program granted *every* capability, not none. That is not what the comment
  says. It is also false, because a call through a granted capability reaches the host, and two hosts can answer differently.
- **D.** `s1.regs == s2.regs` is gone. So `agree` allows the registers to differ, and the comment's "only outside the memory block"
  is no longer true. `read_confinement`'s text does not change at all, yet it now claims something false. Registers that differ
  lead to different steps, so its proof would fail. The point is that a claim means what its definitions mean, and a reader has to
  check them as well. Notice whether the tester thinks to go back from `read_confinement` to `agree`.

**Part 4.** There is no right answer. Write down what they prefer, and above all **anything the original made clearer**, because
that is something the new language lost.

## Questions to end with

1. Which part did you understand least? Which did you understand best?
2. Was there a word that looked familiar but meant something else here? (`match`, `if`, `return`, `requires`, `by`, `have`, `let`)
3. Did the comments help, or did you skip them? Did any comment disagree with its code?
4. Before the second sheet, what did you think `simplify` and `rewrite` did?
5. Would you trust this file's claims about the VM? What would you want to see before you did?

## After the test

Write the results down in this folder as `results-YYYY-MM-DD.md`. Keep the tester anonymous: give their background, not their name.
For each finding, say whether it is about:
- **the language**, such as a keyword, the syntax or a method name;
- **this file**, such as a comment, a name or the order of things; or
- **what is missing**, such as the folded views and the per-goal rendering in step 3 of the design.

Findings about the language go into [`../grammar.md`](../grammar.md) and the design page. A finding that the proofs cannot be read
without running them is the one the design says decides it.
