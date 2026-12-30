# An explicit superpolynomial all-order width lower bound

[DIAGRAMS.md](DIAGRAMS.md) established a general residual-state and
induced-matching criterion for exact deterministic ordered diagrams,
but did not establish a family that is hard for *every* variable
order. That gap is closed here using ordinary square grids.

Let G_n be the n-by-n grid, with n² variables and one positive
two-literal clause x_u OR x_v for each horizontal or vertical
edge. The formula is trivially satisfiable by assigning every
variable true.

The main theorem is

    grid_all_orders:
      for n >= 2, every exact deterministic ordered diagram D
      for G_n, in every permutation of its n² variables,
      has width at least 2^ceil(n/8).

Here width is the maximum number of distinct available states
at a layer. This is a lower bound for representing the complete
Boolean function, not for deciding satisfiability, and not for
unrestricted computational models.

## Balanced cut combinatorics

`PvsNP/GridBalance.lean` partitions an arbitrary coloring of
the grid into rows. A row is mixed if it contains both Boolean
values. A balanced coloring has at least one quarter of its cells
of each color.

If there is no all-true row, every true cell belongs to a mixed row.
The number of true cells is at most n times the number of mixed
rows. The same argument applies when there is no all-false row.
If both constant rows exist, every column is mixed. Thus some axis
has at least n/4 mixed lines (`balanced_mixed_axis)).

Every mixed line contains a crossing edge between consecutive
cells (`mixed_crossing`), without using any graph-expansion result.
At least half the mixed lines have the same index parity
(`large_parity`).

## Constructive induced matching

`PvsNP/GridGeometry.lean` defines the grid as two explicit edge
lists, using indices n*r+c. It proves the exact edge count
2n(n-1), valid endpoint coordinates and looplessness.
The index of a parallel line can change by at most one along a grid
edge; distinct same-parity lines therefore cannot touch
(`axis_edge_close`, `same_parity_far`).

`PvsNP/GridWidth.lean` chooses one crossing edge in each selected
line with an executable list search. The edges are oriented from
the prefix side to the suffix side, distinct, and form an induced
matching. For a balanced cut, the matching has size k satisfying

    n <= 8k.

The earlier residual-state theorem then forces at least 2^k states
at the cut. `balanced_grid_width` verifies the argument in full,
not merely the count of crossing edges.

## Every variable order

`PvsNP/GridOrder.lean` proves that a duplicate-free permutation
of the n² indices splits at its midpoint into a balanced coloring.
No order-selection or heuristic assumption is required.
`grid_all_orders` gives the bound 2^((n+7)/8) for every exact diagram
in every permutation.

The input has exactly 2n(n-1) clauses and two literals per clause.
The canonical unary-return bit encoding has length polynomial
in n (`grid_code_bound`).

## No polynomial width bound

`PvsNP/GridGrowth.lean` proves a sharper convenient encoding bound:

    encoded length + 1 <= 32 n^4.

It then uses a concrete power-of-two subsequence of side lengths
and an elementary, verified exponential-versus-affine lemma.
The theorem `no_poly_ordered_width` is explicitly quantified:

    for every coefficient C and degree d,
    there exists n >= 2 such that for every exact diagram
    and every variable permutation for G_n,

        C (encoded length + 1)^d < width.

Therefore no polynomial bound can apply to exact ordered
representations of all CNFs, even when the order is optimized anew
for each formula. The proof uses only the project's ordinary
Lean kernel and accepted standard axioms.

## Scope and research implication

This is a genuine uniform representation lower bound, unlike a
finite benchmark or a fixed-order example. It does **not** separate
P from NP: the graph family itself has a trivial satisfying
assignment. General circuits, adaptive variable reads, different
symbolic representations and algorithms that need not represent
every assignment's truth value are not excluded.

The next question is whether an unrestricted computation can be
translated into an equally strong representation with controlled
cost. Such a translation is not established and would need to
avoid the very obstruction proved here. In particular, the result
cannot be interpreted as a lower bound on arbitrary SAT solvers.

## Executable checks

```sh
lake env lean --run tests/GridCuts.lean
lake env lean -DwarningAsError=true Audit.lean
```

The executable test enumerates all balanced colorings for the small
grids and evaluates the direct matching construction for larger
row-half and checkerboard cuts. This is an additional implementation
check; the uniform all-order and superpolynomial statements do not
depend on these experiments.

| Grid | Balanced colorings checked exhaustively |
|---|---:|
| 2 x 2 | 14 |
| 3 x 3 | 420 |

For both row-half and checkerboard cuts, the selected matching sizes
for side lengths 8, 16, 32, 64 and 128 were respectively 4, 8, 16,
32 and 64. The universal theorem guarantees the more conservative
exponents 1, 2, 4, 8 and 16, regardless of the chosen variable order.
