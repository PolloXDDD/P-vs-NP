# A triangular minor survives signed cancellation

Given a CNF and a partition into two lists of variables, suppose the
assignment function is represented by

    M(x,y) = sum over i from 1 to r of L_i(x) R_i(y).

The factors can be arbitrary functions of all bits on their respective
sides. A single partition is shared by the terms. We require only that
M be nonzero exactly on satisfying assignments. In particular, the
nonzero entries can have different signs and magnitudes.

For the positive square grids from [Grid width](GRID_WIDTH.md), every
partition with at least a quarter of the vertices on each side requires

    r ≥ 2^ceil(n/8)

where n is the side length. This works over integers and fields of
any characteristic. The Lean statement takes a commutative ring with
the explicit hypothesis that products of nonzero elements stay nonzero.

## Proof

1. [Grid.lean](PvsNP/CutRank/Grid.lean) extracts a matching of k ≥ n/8
   crossing edges from the existing grid construction. Among selected
   endpoints there are no other graph edges.
2. Give the left endpoints a k-bit word u and the right endpoints the
   bitwise complement of v. Set all other variables true. The assignment
   satisfies the formula on the diagonal u = v. On any satisfying entry,
   every true coordinate of v must be true in u, by
   [mixed_pair_implication](PvsNP/InducedMatching.lean).
3. [Matching.lean](PvsNP/CutRank/Matching.lean) puts the words in
   lexicographic order, false first. The first differing coordinate
   forbids satisfaction when u precedes v. These rows and columns
   exhibit a triangular minor of order 2^k.
4. [Elimination.lean](PvsNP/CutRank/Elimination.lean) removes one product
   per diagonal entry. Pick a term p with nonzero left factor at the
   first row a. Replace each row x by L_p(a) times that row minus
   L_p(x) times row a. Term p disappears. On the remaining submatrix
   row a was zero, so the diagonal is scaled by a nonzero factor.
   Induct. The proof uses no division.

The methodological connection to gln is the use of evaluations to
isolate coordinates in
[Independent, lines 109–124](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/IntegralRepresentations/Burnside.lean#L109-L124).
That argument separates characters using linear combinations of
group evaluations. Here mixed assignments and elimination provide
the separating evaluations. This is an analogy. The Lean proof is
independent of gln and uses the project's existing dependencies.

## Quantifiers and limits

`PvsNP.CutRank.no_poly_support` takes any coefficient, degree and
lower threshold. It returns a side length above that threshold for
which the bound exceeds the specified polynomial in the actual
encoded length plus one. The same side length works for all admissible
rings, balanced partitions and decompositions. The midpoint of every
permutation is covered by `PvsNP.CutRank.grid_all_orders`.

This statement concerns the assignment function. All these grid
formulas admit the all-true assignment. A single number giving the
total model count need not encode the assignment function. The result
also leaves open representations whose terms can use unrelated
partitions, as well as arbitrary decision algorithms and P versus NP.

Run `lake build PvsNP.CutRank.Grid` to check the proof.
