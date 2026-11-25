<h1><img src="../../docs/logo/fahr-prover-mark.svg" alt="" height="32"> The second sheet: what the proof words mean</h1>

Hand this over only after Part 2. Before then, the test is whether the proofs can be read without it.

- A **theorem** reads like a function. Its parameters are what it is about, `requires` is what it assumes, `ensures` is what it
  claims, and the body is the proof. A theorem holds for every value of its parameters that meets the `requires`.
- A **`spec`** is a definition, and it can be run. An **`example`** is a check that is run.
- **`have X by ...;`** shows a fact `X` part way through a proof, so the steps after it can use it.
- **Calling a theorem**, as in `exec_host_free(fo, h1, ...);`, uses its claim for those values. A `by` after the call shows the
  theorem's `requires` for them.
- **Calling the theorem being proved, with a smaller argument,** is induction. `decreases n` says which argument gets smaller, so the
  calls end. It works like recursion: the `0` case is proved on its own, and the `k + 1` case may use the claim for `k`.
- **`match (x) { ... }`** proves the claim once for each form `x` can take. **`if (c) { ... }`** proves it where `c` holds, and the
  rest of the block goes on knowing that `c` is false.
- **`contradiction`:** the facts known at that point contradict each other, so this case cannot happen.
- **`by ...`** closes what is left with methods. Each method is a kind of automatic step, and it is given the facts named in its
  brackets. The facts are definitions or theorems.
  - `simplify(...)` unfolds the named definitions, and simplifies.
  - `rewrite(...)` does the same, and also splits the claim into cases.
  - `use(...)` searches for a chain of reasoning from the named facts.
  - `cases(x)` takes each form `x` can have, one at a time.
  - `split_pairs` names the two parts of each pair.
  - `strip` takes the `forall` and the `implies` off the claim, and makes them assumptions.
  - `apply(L)` shows the claim by `L`, which leaves `L`'s assumptions to show.
  - `forward(L)` uses `L` on the assumptions there are, to get a new fact.
  - `by_contradiction` assumes the claim is false, and shows that this cannot be.
- Every theorem in the file is checked by HOL4's kernel. If a proof were wrong, the file would not build.
