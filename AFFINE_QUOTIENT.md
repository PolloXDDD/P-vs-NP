# Invisible linear directions and independent spectral cuts

The [semantic solver](AFFINE_SEMANTIC.md) removes *forced* degrees
of freedom. A different reduction removes directions along which
the entire formula is invariant, while retaining their exact
multiplicity. Both transformations are verified, but neither
gives a general polynomial bound on the residual problem.

## Quotient by the homogeneous kernel

For an affine-form CNF $F$ on $n$ bits, let $K$ be the homogeneous
system containing every literal's coefficient row, with right
side zero. Translating any assignment by a vector in this kernel
preserves every literal value. The Gaussian plan of $K$ has $d$
free and $r=n-d$ pivot positions.

[AffineFourierQuotientPlan](PvsNP/AffineFourierQuotientPlan.lean)
defines the representative map from $r$ bits by placing zeros in
free positions. A complete assignment decomposes uniquely into
this representative plus a Gaussian kernel vector obtained from
its $d$ free bits. The inverse equations are constructive:
`decode_pair_inverse`, `decode_pair_free`, and
`decode_pair_pivot`. They do not assume a linear-algebra library.

[AffineFourierQuotientCube](PvsNP/AffineFourierQuotientCube.lean)
proves the resulting product of the pivot cube and the free cube
maps bijectively onto the entire original cube. In the executable
quotient, the coefficient masks are just filtered to pivot
coordinates; literal offsets and signs are unchanged. Evaluation
on the representative is exact, and kernel translation changes
neither satisfaction nor the representative's predicate. The
enumerated product cube is used in the proof, not in the solver.

[AffineFourierQuotientCount](PvsNP/AffineFourierQuotientCount.lean)
proves

    count(F) = 2^d * count(quotient(F)).

The left side has $n$ coordinates; the right side's formula
has only $r$. The multiplier is exact, including the empty
or contradictory formula. A satisfying representative is
a valid original-coordinate assignment. The solver
`quotientSolve` invokes the earlier semantic solver only in
the quotient coordinates, multiplies the count and lifts the
witness. The restricted version first performs the exact
unit/restriction reparameterization. Both have end-to-end
correctness theorems (count, witness, and UNSAT).

## Independence even with overlapping variable support

[AffineFourierIndependent](PvsNP/AffineFourierIndependent.lean)
uses the [exact cut dimension](AFFINE_RANK.md). If the common
annihilator of the two homogeneous kernels has dimension zero,
the only common frequency is the all-zero word. The spectral
pairing then reduces to a product of each side's zero coefficient.
After cancelling the numerator scaling powers, Lean proves

    2^n * count(F ++ G) = count(F) * count(G).

The formula is an exact independence identity on the original
assignment cube. It does not require disjoint sets of syntactic
variables.

[AffineFourierIndependentWitness](PvsNP/AffineFourierIndependentWitness.lean)
proves a separate constructive result: given *any* satisfying
assignments of the two independent subproblems, collect the
observed values of their literal coefficient rows. These two
linear systems have the same homogeneous cut rank as the
original formulas. The independence identity proves they have
a joint solution. A single Gaussian plan reconstructs one
assignment realizing both sets of observations and therefore
satisfying both subproblems. No joint SAT search is needed.

[AffineFourierIndependentSolve](PvsNP/AffineFourierIndependentSolve.lean)
recursively splits a supplied clause tree at rank-zero cuts.
It combines counts by the exact division by $2^n$ and merges
witnesses by the preceding Gaussian procedure. At a nonzero
cut it falls back to the full quotient solver; it does not
pretend such a cut is independent. The whole solver is proved
correct for every bounded clause tree.

[AffineFourierIndependentProfile](PvsNP/AffineFourierIndependentProfile.lean)
defines the exact observable rank and proves

    cutRank(F,G) + rank(F ++ G) = rank(F) + rank(G).

In particular rank zero is equivalent to rank additivity.
The list of the actual quotient problem ranks at the terminal
nodes of the independent decomposition sums to the original
observable rank and hence at most $n$. Both the balanced-order
and rank-greedy-order independent solvers are verified against
the original input, including its witnesses. This is a bound
on a decomposition profile, not a bound on the complexity of
solving its largest residual problem.

## Tests

`tests/AffineFourierQuotient.lean` checks 120 small random
affine-form formulas, including empty clauses, constants and
initial restrictions. It checks 5,040 cube inverses against
exhaustive assignments, 372 solver results, 263 independent
cuts, and 207 Gaussian witness mergers.

In a dense-mask example, four independent observable rows
share all of the trailing coordinates. The formula has five
satisfying assignments in its four-dimensional quotient.

| Original variables | Observable rank | Invisible dimension | Exact model count |
|---:|---:|---:|---:|
| 64 | 4 | 60 | $5\cdot2^{60}$ |
| 128 | 4 | 124 | $5\cdot2^{124}$ |
| 256 | 4 | 252 | $5\cdot2^{252}$ |

The original 256-bit formula therefore has an exact count and
a validated 256-bit witness, computed by solving the four-bit
quotient, not the original 256-bit cube.

A second example uses pairs of independent observables, with
every observable sharing a common tail of syntactic variables.
Although the support graph is connected, every tested pair
subtree cut has rank zero. The actual independent tree solver
reduces the largest quotient problem to two bits.

| Original variables | Clauses | Total observable rank | Independent leaves | Maximum leaf rank | Exact model count |
|---:|---:|---:|---:|---:|---:|
| 32 | 8 | 16 | 8 | 2 | $3^8\cdot2^{16}$ |
| 64 | 16 | 32 | 16 | 2 | $3^{16}\cdot2^{32}$ |
| 128 | 32 | 64 | 32 | 2 | $3^{32}\cdot2^{64}$ |

For opposed unit clauses on the same observable, the nonzero
cut invokes the fallback and returns exact UNSAT. None of
these experiments asserts a universal bound on the rank or on
the residual SAT solver.

P versus NP remains open.
