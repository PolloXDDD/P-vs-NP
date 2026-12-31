# Exact spectral cut dimension and rank-only tree search

This extends [spectral boundaries](AFFINE_BOUNDARY.md) and
[contextual clause trees](AFFINE_TREE.md). The exact interface rank
can be calculated in primal coordinates, without constructing the
dual system. For ordinary coordinate clauses it reduces to a count
of variables shared across the cut.

## Finite character proof

Write $K_p,K_q\subseteq\mathbb F_2^n$ for the homogeneous
prefix and suffix kernels and $B=K_p^\perp\cap K_q^\perp$.
Let $d_p,d_q,d_{pq},b$ be the Gaussian free-coordinate counts of
$K_p,K_q,K_p\cap K_q,B$, respectively. Lean establishes

    b + d_p + d_q = n + d_pq.

[AffineFourierNullity](PvsNP/AffineFourierNullity.lean)
first proves that the image of the free-coordinate cube is a
permutation of the enumerated model list. Every kernel character
has sum $2^{d_p}$ when its mask annihilates the kernel, and
zero otherwise (`kernel_character`). The proof substitutes
the canonical Gaussian forms and applies Boolean-cube character
orthogonality. Homogeneity matters: an affine coset can introduce
a negative phase.

[AffineFourierRankIdentity](PvsNP/AffineFourierRankIdentity.lean)
proves the finite exchange of sums and the weighted delta identity.
For the product of the two kernel spectra, summing over all masks
in the two orders gives

    2^(d_p+d_q+b) = 2^(n+d_pq).

The left side restricts the masks to the common annihilator;
the right side uses character orthogonality to restrict the
two assignments to equality. Cancellation of equal powers gives
`boundary_dimension_identity`. It does not import a linear-algebra
library or assume a dimension formula.

The executable `primalCutRank` therefore computes exactly the
previous `cutRank`, even with initial restriction rows.
`primal_cut_bound` transfers the coefficient-count bound unchanged.

## Rank-aware ordering without dual rows

[AffineFourierPrimalGreedy](PvsNP/AffineFourierPrimalGreedy.lean)
caches the global kernel nullity once. Each candidate needs only the
two primal kernel normalizations; the old evaluator also constructed
and normalized the dual intersection. Permuting the forest leaves
does not change global nullity. The new selector chooses exactly the
same candidate and tie break, and the entire tree is equal to the
old scored greedy tree (`primal_greedy_tree_exact`).

This removes a normalization and the construction of
$d_p+d_q+2$ dual rows at every candidate, rather than merely
changing a bound on the cost of a different algorithm. It does not
remove the quadratic number of candidate pairs, or establish a
machine-level time bound.

## Ordinary clauses: shared variables

[AffineFourierCoordinates](PvsNP/AffineFourierCoordinates.lean)
defines coordinate flags, with one flag per standard unit vector.
A coordinate-mask system has nullity equal to its number of
inactive coordinates, proved by counting a product of Boolean
cubes. For arbitrary coordinate clauses (sign and multiplicity
do not matter for the homogeneous kernel),
`coordinate_cut_rank` proves that the exact rank equals the
number of flags active on both sides.

[AffineFourierCoordinateGreedy](PvsNP/AffineFourierCoordinateGreedy.lean)
uses that result to score ordinary CNF trees with occurrence
flags alone. Its selector does not call Gaussian normalization.
For the coordinate subclass it produces precisely the old greedy
tree, including tie breaks, and preserves the exact model count.
This is an ordering optimization; contraction itself may still
have exponential width.

## A large dimension in every tree does not establish hardness

[AffineFourierDenseCuts](PvsNP/AffineFourierDenseCuts.lean)
constructs a full ordered-pair family with $n^2$ clauses
$(\neg x_i\lor\neg x_j)$, including the diagonal $i=j$.
Its complete list is distinct as ordered syntax. Reversing a pair
does not give a logically distinct clause.

For any partition of the clause list, at least one side contains
every coordinate: if a coordinate is absent from one side, all
pairs containing it must be in the other side. Then the boundary
rank equals the number of active coordinates on the smaller-support
side. Since a side can contain at most the square of its number
of active coordinates, the theorem `dense_partition_rank` gives

    min(number of inside clauses, number of outside clauses) <= rank^2.

A separate binary-tree lemma finds a subtree of size between
$k$ and $2k$, where $k=\lfloor n^2/3\rfloor$. Every binary
tree whose leaves permute the dense family has such a cut, so
`dense_tree_cut` and `dense_measured_cut` give

    floor(n^2/3) <= rank^2.

The latter theorem concerns an actual record from the measured
tree evaluation, not just an abstract cut. Importantly,
`dense_count_one` proves this family has **exactly one solution**
for every size: the diagonal clauses force all variables to zero.
Thus even unavoidable large *rank* does not imply an unavoidable
large number of nonzero coefficients, much less general SAT
hardness. It is a rigorous limitation of rank-only certificates
and a reason to investigate semantic simplification or more
compressed representations.

## Verification

`tests/AffineFourierRank.lean` compares the two rank evaluators
on 711 affine cuts and the occurrence formula on 510 coordinate
cuts. The greedy-tree comparisons check tree structure (not just
the answer) and use exhaustive counts for small instances. Dense
balanced and chained trees with 4, 8, 12 and 16 variables give
peak rank equal to the variable count in these instances. The
all-size rank theorem does not require evaluating the spectral
polynomial, and the exact count-one theorem is independent.

In one Lean interpreter run, the 24-variable, 14-clause affine
greedy order took 4.342 s with the dual score and 2.491 s with the
cached primal score. For a coordinate instance of the same size,
the old score took 2.730 s and the occurrence score 0.900 s.
These are local timings of tree selection, not worst-case bounds or
the total SAT solver runtime.

The finite tests supplement the kernel proofs. P versus NP remains
open in this project.
