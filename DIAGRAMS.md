# Exact symbolic interfaces and residual-state lower bounds

Ordinary CNF projection can cause exponential growth
([PROJECTION.md](PROJECTION.md)); explicit interface tables can
also grow exponentially with the boundary width
([INTERFACES.md](INTERFACES.md)). This installment investigates
shared deterministic ordered branching programs as an alternative
representation. It establishes an exact criterion for their width
and generalizes the obstruction to graph CNFs.

## The residual criterion

`PvsNP/DecisionDiagram.lean` defines a diagram with a finite state
space of size w and a transition function for each input position.
The continuation after a fixed prefix is determined by its state and
the common next position.

If two equal-length prefixes reach the same state, they give identical
outputs on **every common suffix** (`same_state_same_suffix`).
Consequently, a pairwise distinguishable family of N equal-length
prefixes requires at least N states at that cut
(`residual_width`). The theorem `fixed_width` only requires
correctness on inputs of the prescribed total length. This is
an exact information-theoretic lower bound on a particular
representation, not on unrestricted Turing machine computation.

The model uses a common finite state set; a layered diagram with
different state counts can be embedded in a common set of its maximum
width. The injection argument itself distinguishes states specifically
at the selected cut.

## Compactness depends on the variable order

`PvsNP/EqualityDiagram.lean` verifies two concrete constructions.

- For equality of two n-bit words, when all bits of the first word
  precede the second word, the 2^n possible prefixes are pairwise
  distinguishable by their equality suffixes. `block_width` proves
  the width lower bound 2^n.
- If pairs of corresponding bits are interleaved, `pairDiagram`
  computes the same relation with exactly three available states:
  two values for the stored bit and a permanent mismatch state.
  `interleaved_exact` proves correctness for all n.
- The even-parity relation has a two-state diagram, proved by
  `parityDiagram_exact`, despite the exponential number of clauses
  required to represent pure parity exactly in ordinary CNF.

Thus exponential growth in one representation does not imply
exponential growth in every representation.

## A graph-theoretic obstruction

`PvsNP/MatchingWidth.lean` defines a formula with 2n clauses for
equalities between variables i and n+i. For an arbitrary cut of a
variable order, each matching edge whose endpoints fall on opposite
sides of the cut carries an independent bit. If k distinct pairs
cross the cut, the exact diagram needs width at least 2^k
(`matching_cut_width`). The block-order corollary
`matching_block_width` gives the full 2^n bound.

`PvsNP/InducedMatching.lean` extends this to **positive graph 2-CNF**:
each graph edge (u,v) represents the clause u OR v. A set of k
pairwise disjoint crossing edges is an induced matching if no other
edge joins its endpoints. Give one endpoint of each pair an arbitrary
bit and the other its complement; set every outside vertex true.
All 2^k assignments satisfy the formula. If two prefixes reached
the same state, both mixed prefix/suffix assignments would also
satisfy it. The matching clauses force their original bits to
coincide, a contradiction. The theorem `induced_matching_width`
formalizes this argument for every graph and valid cut.

Crucially, the positive formula is always satisfiable (the all-true
assignment). Its representation may be hard even though its
decision problem is trivial.

## Constructing a large induced matching

`PvsNP/GreedyCut.lean` constructs a matching from an explicit list of
crossing candidates. Two candidates conflict if they share an endpoint
or a graph edge connects their endpoints. The procedure consumes
one candidate and filters out its conflicts.

- `greedy_sublist`, `greedy_independent`: the returned list is a
  sublist of the candidates and has no pairwise conflicts.
- `greedy_size`: if each candidate conflicts with at most K candidates
  in the original list, the selected list M satisfies
  |candidates| <= (K+1)|M|.
- `greedy_cut_width`: for a loopless graph, the selected edges form
  a valid induced matching across the cut; every exact diagram
  consequently has width at least 2^|M|.

`PvsNP/GraphDegree.lean` removes the need to assume an arbitrary
conflict cap: if closed neighborhoods have at most d vertices and
at most r crossing candidates are incident on any vertex, each
candidate conflicts with at most 2dr candidates. Therefore
`degree_cut_width` proves that for a cut with C distinct crossing
edges,

    there exists k with C <= (2*d*r+1)*k and 2^k <= width.

The proof is uniform and requires no assumption about the existence
of a special graph family. In a bounded-degree graph family with a
large boundary at every balanced cut, it would yield a lower bound
for **every** variable order. Establishing a suitable explicit family
and its balanced-cut combinatorics is the next target. No such
uniform all-order lower bound is claimed yet.

## Reproducibility

```sh
lake env lean --run tests/DiagramCuts.lean
lake env lean -DwarningAsError=true Audit.lean
```

The executable experiment checks the interleaved equality and
parity diagrams, and extracts induced matchings for two chosen cuts
of finite square grids. Finite measurements are illustrations; the
uniform residual, matching and degree theorems are independently
kernel-checked. The equality check covers all word pairs through
length 5 (1,365 pairs in total); the parity check covers all 1,024
length-ten words.

| Grid | Cut | Crossing edges | Maximum candidate conflicts | Selected matching | State lower bound |
|---|---|---:|---:|---:|---:|
| 4 x 4 | row half | 4 | 3 | 2 | 4 |
| 4 x 4 | checkerboard | 24 | 19 | 4 | 16 |
| 8 x 8 | row half | 8 | 3 | 4 | 16 |
| 8 x 8 | checkerboard | 112 | 23 | 15 | 32,768 |

Each lower-bound number follows from the size of the computed
matching and the uniform induced-matching theorem; the grid table
itself is an executable experiment, not a proof of an all-order
family. The 16 x 16 stress experiment was stopped because the
naive edge-list conflict computation was slow.

## Limit of the result

These are lower bounds for exact deterministic ordered
representations of an entire Boolean relation, not for deciding
whether that relation has a satisfying assignment. A proof of
P != NP would need to exclude every polynomial-time computation,
not merely this kind of symbolic state representation. The
constructive direction still lacks an efficient general-purpose
compilation from SAT to suitably compact symbolic interfaces.
