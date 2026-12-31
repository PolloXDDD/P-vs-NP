# Affine partition fusion, dimension, and rank-aware clause cuts

The [canonical affine frontier](AFFINE_FRONTIER.md) identifies equal
model sets and cancels their integer coefficients. Distinct affine
spaces also satisfy useful exact identities. This contribution proves
and implements two such identities:

    1_P = 1_Q + 1_R
    1_P - 1_Q = 1_R

Here Q and R are complementary intersections of P with one affine
equation and its negation. The identities are pointwise on every
ambient Boolean word, not identities only of cardinalities.

## Certified partition and dimension

[AffinePartition.lean](PvsNP/AffinePartition.lean) implements
`difference`: for a proposed child Q of parent P with codimension
one, choose a child basis row that is not implied by P. Intersect P
with that row and compare the resulting complete canonical key with
Q. The complementary intersection is returned only if that equality
guard succeeds.

For sibling union, choose a basis equation of the first space which
is refuted by the second. Retain other equations, XOR the separating
equation into all other refuted equations, and normalize the resulting
weaker system. Certify the proposed parent by checking its two
complementary intersections against the exact canonical keys of the
two input spaces. A failing guard never modifies the expression.

[AffineDimension.lean](PvsNP/AffineDimension.lean) proves:

- Inclusion of nonempty affine model sets implies a nondecreasing free
  dimension.
- Strict inclusion implies a strictly larger free dimension, because
  every valid space has exactly 2^d words and a strict subset admits
  an additional distinct witness in the containing set.
- Inclusion and equal free dimensions imply identical canonical keys.
- `difference_complete`: the executable subtraction succeeds for
  *every* codimension-one inclusion, not only selected examples.

[AffineParallel.lean](PvsNP/AffineParallel.lean) proves the cardinality
identity for complementary intersections and proves that a nonconstant
affine cut splits a space into two equal-dimensional children, each
having dimension one below the parent. It then proves
`join_complete` for distinct equal-dimensional parallel cosets.
The explicit parallel premise is that every basis equation of the
first space is constant (implied or refuted) on the second. This,
together with equal dimension, suffices for the weakening construction
to recover the exact parent.

None of the executable guards enumerates assignments. Model sets and
their power-of-two cardinalities are used in the correctness proofs.

## Signed fusion

[AffineFusion.lean](PvsNP/AffineFusion.lean) adds two operations on
signed entries:

- Two equal-weight complementary cosets merge to their parent with
  the same coefficient.
- A parent and an opposite-weight codimension-one child merge to the
  complementary coset, retaining the parent's coefficient.

For the other order of the parent/child pair, subtraction is tried in
the reverse direction. Failed guards leave the pair unchanged. The
greedy compressor repeatedly attempts a pair fusion, consolidating
equal canonical keys and discarding zero coefficients after each
success. Each successful pair removes one term before consolidation,
so list-length fuel suffices to reach a fixed point. Every operation
preserves the pointwise signed value, validity, and nonincrease of
coefficient mass and list length.

[AffineFusionBounds.lean](PvsNP/AffineFusionBounds.lean) formally
preserves unique canonical keys and nonzero coefficients, and the
same 2^m coefficient bound after m clauses.

## The complement of a general clause event

[AffineClauseCut.lean](PvsNP/AffineClauseCut.lean) uses a different
exact decomposition. A clause fails when all of its affine equations
hold. Its complement within a space is the disjoint sum of
first-failure cosets: at each equation, emit the complementary
intersection and continue only with the satisfying intersection.
An already implied row emits nothing; a refuted row emits the entire
current space and terminates the branch.

The sum of the output indicators is exactly the original space
indicator times the satisfied-clause indicator. The number of
emitted cosets is at most the supplied row count and at most d+1
for a parent of free dimension d.

[AffineCutRank.lean](PvsNP/AffineCutRank.lean) sharpens this result:
if the conjunction of failure equations is consistent within the
parent, the number of emitted cosets is **exactly the rank increase**
(the reduction in free dimension). Redundant equations emit no
additional cosets. Its rank-aware branch chooses:

- no entry when the failure event is the whole parent,
- the original entry when the failure event is empty,
- a direct disjoint complement for rank increase one or two,
- two signed entries when the rank increase is larger.

This variant has an independent exact counter and never emits more
than two terms per input space. The other tested controller uses a
small-equation-count direct cut with a two-term size guard.

## Verified all-size one-space theorem

[AffineFusionDecision.lean](PvsNP/AffineFusionDecision.lean) integrates
direct and signed branches, pair fusion and expired-coordinate
projection, with the existing ordering and dominance preprocessing.
Both the unprojected and ordered projected counts are proved equal
to the exact affine-form counter. The final arbitrary-CNF SAT
wrapper is `decide_fused_correct`.

[AffineFusionBounds.lean](PvsNP/AffineFusionBounds.lean) proves
`arbitrary_affine_units_one`: for any ambient dimension, any
initial affine system, and any sequence of unit affine predicates,
the actual frontier trace has at most **one entry at every stage**,
without projection or variable reordering. If inconsistent, it
becomes empty.

[AffineUnitFusion.lean](PvsNP/AffineUnitFusion.lean) proves the stronger
`signed_affine_units_one` result for the purely signed branch followed
by the pair compressor. No direct complement branch is needed:
a unit predicate either leaves the space unchanged, cancels it
entirely, or produces a codimension-one subtraction which fuses into
one space. This distinguishes the new algebraic identity from the
preceding projection-only result, which kept two entries before
projection.

## Executable checks

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/AffineFusion.lean
```

The tests compare successful subtractions and unions against small
explicit model sets and check completeness under the corresponding
hypotheses (218 successful subtractions and 122 successful joins). They include a non-axis-aligned coset pair. The two
systems

    x XOR y = 0, z = 0
    x XOR y = 1, z = 1

merge into the single affine plane x XOR y XOR z = 0.
Subtracting either coset from the parent recovers the other,
including when the signed coefficient is 7 rather than 1.

Sixty deterministic random affine-form CNFs (39 SAT, 21 UNSAT) agree
with enumeration and the preceding exact counters, including the
rank-aware variant. Relative to the previous projected frontier,
29 tested peaks improve, 31 tie, and none worsen on this small random
suite. A separate linked path below is a counterexample to uniform
improvement. A clause with 100 redundant failure equations has rank
increase one and emits exactly one complement space. The 24-variable
signed-only unit test also peaks at one without coordinate projection. The following numbers are measured peak stored
entries after stages, not a wall-clock improvement or a universal
state bound:

| Family | Previous projected peak | Fused peak | Count |
|---|---:|---:|---:|
| Reverse-order independent units, 128 variables | 2 | 1 (even without projection) | 1 |
| Same units with a later wide clause using all coordinates | Not measured | 1 (without projection) | 1 |
| Contradictory unit sequence, 64 variables | Not measured | 1 (then empty) | 0 |
| Reverse-order positive path, 100 variables | 3 | 4 | 927372692193078999176 |
| Positive 3×3 grid | 72 | 11 | 63 |
| Positive 4×4 grid | Not measured | 90 | 1234 |

The path is an explicit example where this greedy combination
worsens a later stage despite preserving exact correctness.
The previous 4×4 affine frontier comparison was not completed;
the fused result is checked against the independently established
grid count. It is not claimed to be a measured old-versus-new
speedup at that size.

## Scope

These are verified exact identities and useful structural
algorithms. A fixed point under pair fusion can still have many
distinct spaces, and the minimum affine signed representation
may itself be large. The one-space theorem is about a conjunction of
affine equations, not arbitrary nonlinear CNFs, and none of the
results proves polynomial complexity for unrestricted SAT.

A next direction is to use the same coset union operation on the
*forbidden event union itself*: two parallel forbidden cosets
can merge into one weaker affine space without signed expansion;
a forbidden hyperplane then forces its complementary equation.
This may permit repeated extraction and propagation of equations
that are not visible in the original same-scope clause groups.
The question P vs NP remains open.
