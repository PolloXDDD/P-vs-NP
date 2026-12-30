# Exact maximal coverage masks

The compact [coverage transport](UNIVERSAL.md) reduces SAT to choosing
one mask per variable so that their componentwise OR covers all clauses.
This round investigates whether keeping only inclusion-maximal masks
can avoid the exponential subset construction.

## A verified exact solver

In [Dominance.lean](PvsNP/Dominance.lean), `Below a b` means
`union a b = b`. On equally sized masks this is inclusion of the
covered coordinates. For unequal lengths, the underlying zip operation
truncates; the algebraic proofs explicitly use that behavior.

- OR is associative, commutative and idempotent. Dominance is reflexive,
  transitive and antisymmetric; joining a fixed mask preserves it.
- If a mask is all true, every dominating mask is all true.
- `insertMax` discards a candidate already dominated by an existing
  mask; otherwise it inserts it and removes every dominated mask.
- `prune_subset`, `prune_dominates` and `prune_antichain` establish
  provenance, complete preservation by dominance, and pairwise
  incomparability. No solution is manufactured by merging incompatible
  assignments.
- `raw_exact` relates the unpruned frontier to all choice words of
  exactly the required length. `maximal_subset` and
  `maximal_dominates` lift the invariants through every row.
- `solveMaximal_correct` proves exact acceptance for every table,
  including empty tables and malformed lengths under the specified
  zip semantics. `solveMaximal_cnf` proves equivalence to SAT for
  arbitrary CNF formulas.

The proofs do not give a polynomial running-time bound.

## Exact exponential worst-case cardinality

[DominanceLower.lean](PvsNP/DominanceLower.lean) uses the formula

```text
(x0) AND (NOT x0) AND ... AND (x[n-1]) AND (NOT x[n-1]).
```

For every order without duplicate variables, `pairFormula order`
contains exactly two opposite singleton clauses per variable.
A choice word maps to the coverage mask
`[b0,!b0,b1,!b1,...]`. The correspondence is proved for the actual
CNF compiler, not merely for an artificial table. With equal word
lengths, dominance of one such mask by another implies word equality.
Every one of the 2^n different words therefore survives pruning;
the maximal list has **exactly** 2^n elements.

For the order `List.range n`, the concrete unary-index CNF bit
encoding has length plus one at most 4n²+10n+1.
The quantified theorem `no_polynomial_maximal_frontier` rules out
every polynomial cardinality cap in that encoded length, for this
algorithm. This witness formula is trivially UNSAT when n>0. A solver
that checks contradictory singleton clauses first does not need to
enumerate these masks. Hence the result does not separate P and NP.

## Executable cross-checks

```sh
lake env lean --run tests/Dominance.lean
```

The test enumerates the unpruned frontier, verifies membership and
dominance for every surviving or removed mask, and cross-checks the
answer against the direct word enumeration. Malformed table cases
are also tested.

| Formula | Raw masks | Different raw masks | Maximal masks |
| --- | ---: | ---: | ---: |
| Positive grid 2×2 | 16 | 10 | 1 |
| Positive grid 3×3 | 512 | 250 | 1 |
| Opposing singleton pairs, n=4 | 16 | 16 | 16 |
| Opposing singleton pairs, n=8 | 256 | 256 | 256 |
| Opposing singleton pairs, n=10 | 1024 | 1024 | 1024 |

Dominance collapses the positive grid examples, but exact preservation
alone cannot guarantee efficient global existence testing. The next
algebraic direction is to count uncovered-clause events by a signed
transform, or exploit independent factors, without requiring every
complete mask to be stored. To affect P vs NP, such a representation
must yield a uniformly verified polynomial-time decision procedure or
a lower bound on the original unrestricted machine model.
