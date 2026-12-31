# Exact translation periods of affine-form CNFs

The previous observable quotient used the homogeneous equations of
every literal. This is a sufficient invariant space, but it can
miss cancellations involving several clauses.

For a Boolean predicate F on n-bit words, define a period k by

    F(a XOR k) = F(a) for every n-bit a.

Write its scaled Walsh expansion as

    2^degree(F) F(a) = sum_s c_s (-1)^(s·a).

A translation multiplies each coefficient c_s by (-1)^(s·k).
By orthogonality and coefficient uniqueness, translation invariance
is equivalent to s·k=0 for every nonzero coefficient c_s.
This characterizes the **complete** period space even if individual
literals are not invariant.

## Verified statements

- `AffineFourierPeriods.lean`: character translation, coefficient
  translation, exact spectral annihilator criterion, and plan existence.
- `AffineFourierPeriodQuotient.lean`: the existing pivot/free cube
  bijection factors the model count by the exact kernel multiplicity;
  evaluating all original clauses on the representative is sufficient.
  The quotient solver reconstructs a witness in original coordinates.
- `AffineFourierPeriodCap.lean`: bounded term-list construction checks
  2^clauseLength+1 before expanding a clause and checks the exact
  raw convolution length before multiplication. On failure it uses
  the previous exact literal-kernel solver. A returned polynomial is
  exactly the full product and has length at most the cap.
- `AffineFourierPeriodRank.lean`: rank of the exact period quotient is
  at most the previous observable rank, is invariant under Boolean
  predicate equality, and is minimal among linear quotients whose
  kernel consists of periods.
- `AffineFourierPeriodIrreducible.lean`: lifting a period of the
  quotient yields an original period. The quotient has no nonzero
  translation period.

The cap concerns term-list lengths, not total computation time.
The integer coefficients, Gaussian work, number of clauses and
fallback must also be accounted for. Computing the full spectrum
can require exponentially many terms, and a predicate can have
no nonzero period. No general polynomial-time SAT algorithm or
complexity separation follows.

## Regression

```sh
lake env lean -DwarningAsError=true --run tests/AffineFourierPeriods.lean
```

The hidden-rank family consists of both clauses
(x0 OR xi) and (x0 OR NOT xi) for every i>0.
Its predicate is exactly x0. Although all n coordinate masks
occur, the semantic rank is 1. This illustrates semantic
redundancy; it is not a generic dimension reduction for arbitrary CNFs.

The rank-zero criterion is exactly constancy of the Boolean function.
The count factorization also proves a necessary condition for any
nontrivial compression: the model count must be even. In particular
every unique-SAT instance has full semantic rank. This is a limitation
of translation quotients, **not** a lower bound for arbitrary SAT
algorithms. The paired-clause example is proved for every nonempty
list of bounded auxiliary literals in `AffineFourierPeriodExamples.lean`.

## A direct obstruction to general period discovery

For an arbitrary affine-form CNF F(a), introduce one fresh Boolean
variable b and form G(b,a) = b AND F(a). The gate adds one clause
and one literal, and prepends a zero to each existing literal mask.

`gate_period_iff_unsat` proves that the fixed direction flipping
only b is a semantic period of G if and only if F is unsatisfiable.
`gate_rank_zero_iff_unsat` proves that G has semantic rank zero
if and only if F is unsatisfiable. Both hold uniformly for all
bounded input formulas. Ordinary CNF is a special case using
coordinate masks. Thus even testing a specified period or deciding
whether the exact semantic rank vanishes subsumes UNSAT through this
simple representation-level reduction; the executable machine-time
cost of this conversion is not formalized here.

`gate_clause_count` and `gate_degree` prove the exact increases
of one clause and one literal. See
`PvsNP/AffineFourierPeriodBarrier.lean`.
