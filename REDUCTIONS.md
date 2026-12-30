# Polynomial-time maps and composition

[Simulation](SIMULATION.md) · [Output words](PvsNP/Simulation/Output.lean) · [Virtual head](PvsNP/Simulation/VirtualTape.lean) · [Composition](PvsNP/Simulation/Chain.lean) · [Language theorems](PvsNP/Reduction.lean)

## Definition

A `Simulation.Stacks.PolyMap f` has one finite table, one finite family of stacks, a designated output stack, and a bound p in the original format c(n+1)^k. For every input x the program must halt within p(|x|) queries with exactly the bits of f(x) on that stack followed by blanks. The representation admits no dependence of the number of stacks or control states on x. A support induction proves |f(x)| ≤ p(|x|).

A reduction `Reduces L K` is a map of that kind for which K(f(x)) holds exactly when L(x) does. `NPComplete K` means K belongs to NP and every NP language reduces to K.

## Why this transports the original time bounds

1. A virtual head uses two stacks and the current symbol in the finite control. The top cells are the immediate neighbors. Moving off either end of the data and back preserves all positions. The proof covers writes of a blank as well as either bit.
2. When the first table halts, its last query instead initializes the second phase. The output top becomes the current input symbol. The remainder is the right stack and the left stack starts blank. The second phase has a fresh set of work stacks. Both phases use the same physical store.
3. `Chain.run` and `Chain.finish` transport the answer and the designated output, respectively, with a budget of n+k when the two budgets are n and k. The halted phase may have used less than its own allocation.
4. The second phase may be an arbitrary original decider. `Virtual.decider_eval` simulates its work tape in two stacks with one query per original query. Its certificate is the empty tape prescribed in `Decides`.
5. A printer of time p followed by a decider of time c has stack budget s(n) = p(n)+c(p(n)). The entire linked program is realized by **one original machine** with time bounded by K·s(n)·(2s(n)+2). The polynomial majorants already proved in the project bound this by an original `Bound`.

## Theorems

```lean
theorem InP.preimage {K : Language} {f : Bits → Bits}
    (h : InP K) (hf : PolyMap f) : InP (K ∘ f)

theorem Reduces.in_p {L K : Language}
    (h : Reduces L K) (k : InP K) : InP L

theorem NPComplete.criterion {K : Language}
    (h : NPComplete K) : PEqualsNP ↔ InP K
```

The project also proves transitivity of the reductions. A verified printer for reversal followed by itself supplies the identity map and reflexivity. The proofs of composition work for arbitrary input words, including the empty word.

The next obligation for the [bounded computation compiler](COMPUTATION_SAT.md) is a uniform polynomial-time printer for its encoded formula. The reduction theorem requires a bound on execution as well as semantic correctness.
