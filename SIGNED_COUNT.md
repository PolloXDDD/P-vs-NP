# Signed clause-event counting and independent factors

The preceding [dominance search](DOMINANCE.md) retains maximal
assignment-coverage masks. An exponentially large frontier can survive.
This chapter switches to the dual, clause-indexed inclusion-exclusion
identity and uses exact cancellation rather than storing those masks.

## The signed identity

For a rectangular coverage table with m clauses and n variable rows,
let S be a subset of the m clause coordinates. Each row has two choices,
false and true. Define

```text
A_i(S) = number of choices at row i covering no coordinate in S
E(S)   = product over i of A_i(S)
#SAT   = sum over S of (-1)^|S| E(S)
```

E(S) counts assignments that leave **all** selected clauses unsatisfied,
including impossible events for which it is zero. The same assignment
must be used for every clause; no independent existential witnesses
are substituted.

[SignedCover.lean](PvsNP/SignedCover.lean) formalizes this formula over
exact integers. Boolean subset words are enumerated with one positive
and one negative choice at each clause. `event_count` proves the
product formula, `exchange` exchanges the two finite sums, and
`cancellation` shows that the signed weight contributed by a complete
assignment is 1 if it covers all clauses and 0 otherwise.
`explicit_inclusion_exclusion` is the literal signed finite-sum
identity, while `algebraic_exact` proves equality to model counting.
`algebraic_cnf` connects positive count to SAT for every CNF.

The rectangular-table hypothesis ensures that every coordinate is
present. Empty formulas and empty clauses are included. Exact integer
arithmetic does not make an exponentially long sum polynomial.

## Domain-based cancellation

[SignedDomains.lean](PvsNP/SignedDomains.lean) evaluates the same sum
without constructing a list of all assignment masks.

A domain contains two Boolean permissions, one for each value of a
variable. Initially both values are permitted. Selecting a clause
event restricts every domain to values that do not satisfy that clause.
At an internal node, subtract the selected-event child from the
unselected-event child. Both children omit the current clause column.
Two exact simplifications apply:

1. If some domain allows no value, every completion of that selected
   event is impossible; return zero.
2. If selecting a clause does not change any domain, both child
   calculations coincide; return zero by cancellation.

`weighted_step` proves the child states represent the corresponding
events, `blocked_weighted` proves the first pruning rule, and
`fast_exact` proves the entire recursion gives the original signed
sum. `fastCount_cnf` is an exact SAT criterion, not a claimed
polynomial-time algorithm. `fastStats` counts visited nodes, and
`stats_exact` proves that the instrumentation leaves the answer intact.
Its uniform node bound is 2^(m+1)-1.

[SignedExample.lean](PvsNP/SignedExample.lean) proves a uniform
compression result: the actual coverage table of m repeated positive
unit clauses has 2^m terms in the raw signed expression, but the guarded
recursion visits **exactly 2m+1 nodes**. This is a special family, and
node counts do not include row traversal, integer operations, or
machine-level simulation.

## Independent factors

For blocks with disjoint variable and clause coordinates,
[SignedFactors.lean](PvsNP/SignedFactors.lean) proves that their model
counts multiply. The result follows from splitting the signed sum
into two independent subset words. `cnf_factor` connects the
block-diagonal construction to the actual CNF compilation when the
variable orders do not overlap the other formula's support.

[SignedComponents.lean](PvsNP/SignedComponents.lean) implements component
discovery by inserting each clause and merging existing pieces that
share a variable with it. It proves:

- every original clause belongs to the flattened pieces and vice versa;
- the pieces have disjoint support unless they are the same piece;
- the executable independence guard always passes;
- `solvePieces_correct`: every CNF is SAT exactly when each independent
  piece has positive model count.

Thus an independent family no longer needs to enumerate a Cartesian
product of candidate masks. The proof uses local-to-global assignment
gluing; overlapping pieces still need joint consistency. The
implementation checks independence before using the optimization.

## Executable checks

```sh
lake env lean --run tests/SignedCover.lean
```

The test cross-checks direct enumeration, full signed counting,
pruned signed counting, and the product of discovered piece counts.
The order here contains precisely the occurring variables, so the
displayed counts do not include free variables absent from the formula.

| Formula | Model count | Raw signed terms | Pruned recursion nodes | Pieces |
| --- | ---: | ---: | ---: | ---: |
| Positive grid, 2×2 | 7 | 16 | 25 | 1 |
| Positive grid, 3×3 | 63 | 4096 | 1639 | 1 |
| Opposed singleton pairs, 6 | 0 | 4096 | 2185 | 6 |
| Repeated positive unit, 4 | 1 | 16 | 9 | 1 |
| Repeated positive unit, 8 | 1 | 256 | 17 | 1 |
| Repeated positive unit, 12 | 1 | 4096 | 25 | 1 |

A further check processes 100 independent opposed pairs and 100
independent positive unit clauses via the component solver, without
enumerating their full assignment spaces or all clause subsets.

These are exact semantic identities and structural optimizations.
They do not establish a uniform polynomial bound for connected,
arbitrary CNF instances, or a separation of P and NP. The remaining
research question is whether repeated states of the signed transform
can be represented or evaluated with uniformly polynomial cost, or
whether a different representation or lower-bound argument is needed.
