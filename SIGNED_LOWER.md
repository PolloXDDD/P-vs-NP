# A lower bound for the pruned signed recursion

For an n by n positive grid, let k = floor(n/2)². After the component
pass, the exact recursion described in [Signed counting](SIGNED_COUNT.md)
visits at least

    2^(k+1) − 1 nodes

and reaches at least **2^k distinct unblocked terminal domains**.
On even sides this gives k = n²/4, one quarter of the variables.
The graph is connected. Permuting clauses or repeating any of them
does not remove the lower bound.

The statement concerns exactly the two guards and the node count of
`Signed.fastStats`. Eliminating independent components first still
leaves one piece that attains this bound. This resolves a specific
question about repeated states in that recursion. Interning identical
terminal domains cannot give a polynomial bound on their number.

## Why a counting procedure has to carry this much information

The fact that a function has large [cut rank](CUT_RANK.md) alone
says little about the cost of adding up its values. The extra step is
to prove that **this particular tree** yields an expression valid on
all assignments simultaneously.

* [Profile](PvsNP/CutRank/Profile.lean) attaches a value to each node
  and each assignment. It is one when the assignment belongs to the
  current domains and covers every remaining clause, zero otherwise.
  The parent profile is the first child profile minus the second.
  A blocked domain gives the zero profile. Equal domains in the two
  children cancel on every assignment. An unblocked depth-zero leaf
  gives the indicator of a box, a product of unary permissions.
* [Terminals](PvsNP/CutRank/Terminals.lean) records unblocked leaves
  using the same branches and guards as `fastStats`. With visits V
  and L such leaves, 2L ≤ V+1. `terminal_profile` combines equal
  domains with integer coefficients independent of the assignment.
* [Boxes](PvsNP/CutRank/Boxes.lean) factors every box across **any**
  variable partition, even if unrelated to the order of rows in the
  computation. Each different domain contributes at most one separated
  product after coefficients are combined. Zero coefficients can be
  discarded. If the formula has an induced matching of k edges, choose
  a partition cutting all of them. The triangular minor then requires
  at least 2^k products.
* [Packing](PvsNP/CutRank/Packing.lean) tiles the largest even square
  by two-by-two blocks. Select one horizontal edge per block, using
  the top row in even block columns and the bottom row in odd block
  columns. No selected endpoints from different blocks touch. This
  yields the stated k. In fact `grid_boxes` applies to **any** signed
  box expression vanishing exactly on rejecting assignments.
* [Components](PvsNP/CutRank/Components.lean) propagates membership
  from the top-left corner along edges. `grid_component` proves that
  the actual output of `components` is a singleton with the same set
  of clauses. `grid_after_components` bounds the tree using exactly
  the scope of that piece. `no_poly_component_nodes` exceeds any given
  polynomial in the original bit length plus one, at arbitrarily large
  side lengths.

## Reproduction

```sh
lake build PvsNP.CutRank.Components
lake env lean -DwarningAsError=true --run tests/CutRank.lean
```

These small examples use the clause order **after** component
extraction. That order can change the number of recursive visits.

| Grid | Input | Distinct terminal domains | Visits |
| --- | --- | ---: | ---: |
| 2 by 2 | original | 10 | 25 |
| 2 by 2 | first clause repeated | 10 | 37 |
| 3 by 3 | original | 230 | 1,475 |
| 3 by 3 | first clause repeated | 226 | 1,775 |

The test also reverses clause order and checks the empty formula
and the empty clause. The general results are proofs in Lean.

## Scope

Visits count calls in a mathematical recursion. They do not measure
Turing machine steps or the time needed by an arbitrary implementation
to compute a scalar count. Other transformations may avoid generating
these domains altogether. In particular the all-true assignment
satisfies every positive grid. A lower bound for this representation
or this one recursion does not establish a lower bound for all SAT
deciders or separate P from NP.
