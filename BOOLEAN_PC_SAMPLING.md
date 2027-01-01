# Unsatisfiable expanding width-three formulas by finite counting

This round removes the external existence assumption from the
growing-degree result. The entire finite counting argument is checked
in Lean, using only the bundled library and earlier project results.
It proves a lower bound for the specified square-free polynomial-calculus
proof system, not for every SAT algorithm.

## Exact theorem

For every natural degree cap d, Lean proves
[width_three_quantitative](PvsNP/BooleanPCSampleExistence.lean):
there exist an ambient variable count n and a CNF f such that

- f has 6n clauses, each with three literal occurrences;
- every variable index is below n;
- f is unsatisfiable;
- every numbered proof at degree cap d is rejected;
- the exact degree-d closure detector rejects the refutation;
- n ≤ 1799⁴ · 5²⁰ · (d+1)²⁰.

The detector returning false means no refutation in its degree-capped
proof format, not that the input is satisfiable. The full-degree detector
remains complete. This is a coarse polynomial relation between d and n,
not the sharper linear degree lower bound in the classical literature.

The sample model permits independent draws with replacement. Repeated
variable indices and tautological clauses are allowed, so the result is
for CNFs with at most three distinct variables per clause, with exactly
three literal occurrences. It does not rely on every clause having three
distinct indices or exactly n variables actually occurring.

## Derivation

[FiniteSampling.lean](PvsNP/FiniteSampling.lean) defines the finite
tuple sample space and proves its exact cardinality, filtering all
coordinates and filtering a selected mask, an arbitrary finite union
bound, and finite sum interchange. Outcomes count with multiplicity;
neither the union bound nor the counting equality assumes disjoint events.

[BooleanPCIncidence.lean](PvsNP/BooleanPCIncidence.lean) counts a
variable once per selected clause position. A variable is a boundary
variable precisely when its incidence is one. Summing incidences in
either order gives at most three times the number k of selected clauses.
Writing H for their neighborhood and ∂S for their boundary yields

    2|H| ≤ 3k + |∂S|.

If |∂S| < k/2, then 4|H| < 7k. This argument also holds in the
presence of repeated literal indices.

[BooleanPCSample.lean](PvsNP/BooleanPCSample.lean) constructs the
sample of all ordered m-tuples of three independently drawn signed
literals from n variables. The number of outcomes is (8n³)^m.
For any fixed assignment, exactly n³ clauses are false, and 7n³
are true. The satisfiable outcomes are therefore at most

    2^n (7n³)^m.

The count is exact for an individual assignment, and an upper bound
for the union over assignments. At m=6n and n≥7 it is at most half
the sample space, using the integer inequality
2 · 235298^n ≤ 262144^n.

[BooleanPCBadSample.lean](PvsNP/BooleanPCBadSample.lean) enumerates
all clause-position masks of weight k>0 and neighbor masks of weight h
with k≤r and 4h<7k. An event restricts each selected clause to literals
from the neighbor mask. It contains exactly

    (8h³)^k (8n³)^(m−k)

outcomes. Every violation of the expansion ratio 1/2 up to radius r
is covered by one of those events. Grouping by k,h, its union-bound
contribution is the above count times the two mask counts. The
formal theorem exists_expanding_unsat proves existence when the sum
of the satisfiable bound and this expansion-failure bound is strictly
less than the sample size.

[BooleanPCSampleExistence.lean](PvsNP/BooleanPCSampleExistence.lean)
uses the earlier coarse mask bound (N+1)^k. Let

    G = (r+1)(2r+1), L = 4G,
    B = 7 + r + L · 28(2r)³,
    n = B⁴, m = 6n.

For every group k,h, the two mask counts are at most (7n)^k and
(2n)^h. Because 4h<7k, the power n^(k+h) needs at most
n^(3k) after multiplication by B^k. Using B ≥ L·28(2r)³
and h≤2k proves that L times each group contribution is at most
the total sample size. There are at most G groups. Consequently
four times the expansion-failure bound is at most the sample size.

At most one half plus one quarter of outcomes are covered, so some
formula is both unsatisfiable and has the boundary expansion ratio
1/2 up to r. This proves expanding_unsat_at_sample_size for every r,
without computing an actual enormous formula or relying on a random
experiment. The deterministic expansion theorem in
[BOOLEAN_PC_EXPANSION.md](BOOLEAN_PC_EXPANSION.md) then rules out
every degree-d proof by setting r=4(d+1). The explicit polynomial bound
follows from B≤1799(r+1)^5 and r+1≤5(d+1).

## Regression and scope

Run:

    lake env lean -DwarningAsError=true --run tests/BooleanPCSample.lean

Five small tuple spaces were exhaustively enumerated (4,744 outcomes
in total); the test checks 66 exact count identities, 14 union bounds
and group-sum equalities, 20,880 incidence inequalities and coverage
checks, and 12 exact large-integer sample-size inequalities. A concrete
two-clause formula with repeated indices is checked against the
expansion-failure implication. A quantified width-three degree-three
instance is also checked against the theorem above, not enumerated.

This proves unbounded normalized polynomial-calculus degree at
fixed clause width from first principles in Lean. It does not
establish that no polynomial-time algorithm decides arbitrary CNFs.
The nonconstructive formula choice is not an efficient generator.
A substantially sharper mask-count estimate now gives a linear
expansion radius relative to n; see the subsequent
[linear-radius proof](BOOLEAN_PC_LINEAR_RADIUS.md).
