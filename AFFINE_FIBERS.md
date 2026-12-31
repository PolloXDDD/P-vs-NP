# Conditioning on a common spectral interface

The [rank-zero independence theorem](AFFINE_QUOTIENT.md) factors
model counts and merges witnesses if two formulas share no
nonzero frequency. For an arbitrary cut of rank $b$, this stage
conditions on exactly those shared observables.

## Direction space of a fiber

Let $P,Q$ be the homogeneous kernels of all literal masks of the
two sides and $B=P^\perp\cap Q^\perp$ their common frequency
space. Its dimension is the exact cut rank $b$. Let $H=B^\perp$.

[AffineFourierFiberKernel](PvsNP/AffineFourierFiberKernel.lean)
proves that $H$ is a homogeneous space, contains both $P$ and $Q$,
and has dimension $n-b$. This follows from the previous finite
character dimension identity, applied to the dual of $B$.
The canonical seed map of any homogeneous space sends its zero seed
to the zero word; the rows induced on its seeds have zero constant
offset.

[AffineFourierFiberRank](PvsNP/AffineFourierFiberRank.lean)
proves that the pulled homogeneous kernel of each formula on
the seed coordinates of $H$ has the same dimension as the
original kernel. Since

    b + dim(P) + dim(Q) = n + dim(P intersection Q),

the two pulled formulas have **zero cut rank**. The proof does
not suppose their syntactic variable sets are disjoint.

## All affine fibers, not just the zero fiber

[AffineFourierFiberPlan](PvsNP/AffineFourierFiberPlan.lean)
constructs the Gaussian plan of the dual of $B$. Its pivot
coordinates count exactly $b$. The quotient representatives
from the earlier cube bijection index all affine cosets of $H$.
For a representative, shift each literal's offset by its
coefficient mask evaluated on that representative, then pull
the shifted formula back to the direction space. Translation
does not alter the homogeneous rows; therefore **every fiber
has cut rank zero**, including nonzero representatives. Evaluation
on a fiber is exactly evaluation on the full decoded word.

[AffineFourierFiberCount](PvsNP/AffineFourierFiberCount.lean)
proves the conditional product identity. If $N_F(w),N_G(w)$
are the counts of the sides restricted to representative $w$,
the joint count on that fiber is

    N_FG(w) = N_F(w) * N_G(w) / 2^(n-b).

The division is exact. The global count is the sum over the
$2^b$ representatives, since the pivot/kernel cube bijection
partitions every original assignment into exactly one fiber.

The solver for one fiber first folds the fixed literals, then
collects unit equations and applies the restricted quotient solver
on the two independent sides. It merges their witnesses in the
direction space through a single Gaussian solve. The final
witness is decoded back to the original coordinates, with a
proof that its interface seed is the selected representative.

## Exact solver and SAT-only early stopping

[AffineFourierFiberSolve](PvsNP/AffineFourierFiberSolve.lean)
implements the full conditional solver. It sums disjoint
fiber counts, retaining the first satisfying witness. Its
end-to-end theorem proves the exact count, original-coordinate
witness soundness and witness absence iff count zero for
every bounded input cut. The full solver visits exactly
$2^b$ interface branches, not $2^n$ assignments.

[AffineFourierFiberDecision](PvsNP/AffineFourierFiberDecision.lean)
adds a SAT-only scan. It stops at the first satisfying fiber;
if a fiber's left side has no witness, it need not solve that
fiber's right side. The returned option is exactly the same
as the full solver's witness option. This avoids counting
later fibers when only a satisfying assignment is required.

## A charged enumeration variant

[AffineFourierFiberBudget](PvsNP/AffineFourierFiberBudget.lean)
proves that conditioning reduces each side's observable rank
by precisely $b$. For side ranks $r_F$ and $r_G$, the local
quotient ranks are $r_F-b$ and $r_G-b$ in every fiber.
The executable explicit-enumeration variant evaluates the
local quotient cube on each side separately and combines
the exact counts. The total number of candidate predicate
evaluations is exactly

    2^b * (2^(r_F-b) + 2^(r_G-b)) = 2^r_F + 2^r_G.

This is a count of candidate predicate evaluations only.
It excludes Gaussian preprocessing, formula evaluation cost,
integer operations and representation cost. The ranks of
arbitrary formulas may still grow with the input, so this
does not establish a polynomial bound for SAT.

## Verification

`tests/AffineFourierFiber.lean` checks 120 random small
affine-form formulas (99 SAT, 21 UNSAT), with 385 fibers,
5,040 seed-predicate comparisons, and maximum tested cut rank
five. Every conditioned rank is zero, every count matches the
exhaustive reference, and every returned witness belongs to
its reported fiber. The SAT-only scan visits 194 of the 385
fibers in this test set.

| Example | Original bits | Cut rank | Conditional counts | Total count |
|---|---:|---:|---|---|
| 127-clause hub | 128 | 1 | 1, $2^{127}$ | $2^{127}+1$ |
| Two independent hubs | 18 | 2 | 1, 256, 256, 65,536 | 66,049 |
| Opposite clauses on three observables | 12 | 3 | Eight fibers | 3,072 |

The first two examples are checked both in ordinary coordinate
masks and after an invertible parity rotation. The order of
the rank-two fiber counts can change under this rotation, but
their sum does not. The rank-two explicit-enumeration variant
uses 2,048 quotient predicate evaluations, as opposed to
262,144 assignments of the original cube. The rank-three
example uses 16 quotient predicate evaluations. These are
structural examples; they are not worst-case runtime claims.

P versus NP remains open.
