# Canonical affine spaces, cancellation, and ordered projection

The [affine clause-event solver](AFFINE_DECISION.md) counts assignments
through inclusion-exclusion over intersections of affine spaces. Its
initial recursion has one Gaussian leaf per subset of the nonlinear
clauses. Equal intersections may be described by different equations,
so merging literal row lists cannot detect all cancellations.

This contribution creates a **complete canonical key for the actual
affine solution set**, consolidates signed coefficients by that key,
and projects expired coordinates with exact affine fiber sizes.
All equations are over F₂; signed multiplicities and resulting
counts are integers.

## A complete canonical key

[AffineCanonical.lean](PvsNP/AffineCanonical.lean) proves that the
left-to-right Gaussian elimination plan's free/pivot behavior and
parameterized function are determined by its model set, even though
its selected raw pivot rows may depend on row order.

The argument is local-to-global. At the first column:

- If there is no pivot, every allowed tail permits both values of the
  first bit.
- If there is a pivot, every allowed tail permits exactly one value.
- The allowed tails are the same whenever the full model sets are the
  same. For a consistent system the two cases cannot be confused.

Induction repeats this argument on the reduced tail. Equal model sets
therefore have equal free dimensions and identical parameterized
functions on the independent coordinates. Affine forms with equal
evaluation functions on a Boolean cube have identical full-width
coefficients and constant (proved by false/true extension induction).
Padding the coefficient vectors to the exact free width accordingly
makes their finite representations identical.

The key stores the free dimension and the list of padded affine forms
reconstructing every ambient coordinate. Inconsistency is represented
by `none`. The central result is

    canonical_iff :
      canonical n r = canonical n s ↔ Equiv n r s

under the two explicit row-width bounds. Here `Equiv` means equality
of models on every n-bit assignment, not row-list equality or merely
equisatisfiability. The executable construction uses Gaussian
elimination and affine form operations; the proof of equality does
not cause an enumeration of the Boolean cube.

[AffineBasis.lean](PvsNP/AffineBasis.lean) retains one triangular
equation per pivot, preserving the entire model set. For every
normalized consistent space, the number of retained rows plus its
free dimension is n. Its representative thus has at most n rows of
width n.

## Exact intersections and signed frontier

[AffineIntersection.lean](PvsNP/AffineIntersection.lean) substitutes a
new equation into the canonical free-coordinate forms. If the
resulting affine form is constant, the equation is already implied
or already refuted. Both tests are proved *complete* for individual
rows relative to a valid nonempty space. The constant tests require
no seed enumeration. An implied system preserves the current
space; a refuted row proves the intersection empty. Otherwise,
normalize the intersection of the compact basis with the new rows.

[AffineFrontier.lean](PvsNP/AffineFrontier.lean) represents the current
sum as entries (space, signed coefficient). For each clause, retain
each existing entry and add its intersection with the clause's
false-event system with the negative coefficient. Consolidate all
equal canonical keys and drop zero coefficients. Inconsistent
intersections add nothing.

For every ambient assignment, the signed sum is exactly the original
system indicator multiplied by every processed clause indicator.
The final scalar uses the exact size of each affine space,
2^(free dimension), rather than visiting each model.

[AffineFrontierBounds.lean](PvsNP/AffineFrontierBounds.lean) proves
that surviving keys are pairwise distinct, zero coefficients are
removed, and the total absolute coefficient mass grows by at most
a factor of two per processed clause. In particular, coefficient
magnitudes are at most 2^m after m clauses starting from a unit
entry, hence need O(m) bits.

## Project expired coordinates exactly

[AffineProjectionFrontier.lean](PvsNP/AffineProjectionFrontier.lean)
projects a leading bit only when it is absent from every future
affine clause. Gaussian reduction on that bit projects the current
space. Every nonempty fiber has the same size:

- A pivot fixes the bit from the tail, so the fiber size is one.
- Otherwise both bit values are possible, so the fiber size is two.

Multiply the signed coefficient by this fiber size, canonicalize the
projected space, and merge again. `project_value` proves that the
result is the sum of the old values at the two extensions of every
tail. `scalar_project` proves that this projection alone preserves
the total count. The full controller interleaves clause processing
with such projection. Its correctness does not depend on the
available fuel: if the fuel is exhausted, it executes the remaining
ordinary exact frontier.

[AffineOrder.lean](PvsNP/AffineOrder.lean) sorts free coordinates by
their **last appearance in the residual clauses**. It proves the
permutation preserves every equation and affine clause under the
corresponding bijection on assignments, and preserves the exact
count. The order is proved sorted by last use; deleting the first
clause preserves this order on the tail, so expired coordinates form
a prefix. Thus the simple leading-coordinate projection is usable
even when the original variable names are unfavorable.

[AffineProjectionExample.lean](PvsNP/AffineProjectionExample.lean)
proves a concrete uniform result, not just a measured peak.
Consuming a first-coordinate positive unit splits the initial full
space into exactly two signed entries. Upon expiration, both project
to the same full space, with coefficients 2 and -1. Consolidation
returns the initial full-space entry on the remaining coordinates.
The actual repeated consume/expire trace has at most **two entries
at every recorded stage for every n**, and ends at the unit entry
in dimension zero. The unprojected exponential peak is a separate
empirical comparison.

## Dominance of forbidden spaces

A narrower forbidden affine space contributes nothing to the union
if it is contained in another forbidden space. The containing
false-event space represents the stronger clause.

[AffineEventDominance.lean](PvsNP/AffineEventDominance.lean) proves
`subset_space_exact`: one valid space is contained in another
exactly when all equations of the latter are implied by the former.
Canonical equality is a fast path. The preprocessing removes
syntactic duplicate clauses, impossible false events, equal affine
events and contained false-event spaces. It leaves a pairwise
incomparable list of forbidden spaces, with exactly the same union
on every input word. The resulting retained original clauses
preserve the pointwise CNF truth function, not just satisfiability.

[AffineFrontierDecision.lean](PvsNP/AffineFrontierDecision.lean) and
the final controller in AffineEventDominance connect this contraction
to the original CNF model count through the preceding affine
parameterization. The SAT wrappers use the existing verified Boolean
preprocessing and compact renumbering.

## Checks and observed size reductions

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/AffineFrontier.lean
```

The regression suite checks 4,032 pairs of small affine systems:
canonical keys agree if and only if their enumerated model sets
agree. Reversing equation order and adding a redundant XOR equation
also preserve keys. Sixty random small affine-form CNFs (44 SAT,
16 UNSAT) agree with direct enumeration across ordinary frontier,
projected frontier, reordered projection, dominance preprocessing,
and the preceding recursive counter.

| Family | Result |
|---|---|
| 100 alternating syntactically different but row-equivalent events on 32 bits | Signed peak 2, exact count 3·2^30, dominance retains 1 event |
| 31 nested false-event spaces on 32 bits | Retains 1 event, exact count 2^31 |
| 100 repetitions of one wide clause on 100 bits | Signed peak 2, exact count 2^100−1, retains 1 event |
| 8 reverse-order independent unit clauses | Ordinary peak 256, ordered projected peak 2, count 1 |
| 128 reverse-order independent unit clauses | Ordered projected peak 2, count 1, 127 coordinates projected before the final scalar |
| Reverse-order positive path with 100 variables | Ordered projected peak 3, count 927372692193078999176, 98 coordinates projected |

Without dominance, the 100-event duplicate tests execute 101 Gaussian
normalizations (including the initial space) by the measured
intersection branch counter, rather than the raw recursion's 2^100
leaf calls. Preprocessing reduces contraction to two such
normalizations; preparing the canonical event keys is additional work.
These are structural counts, not wall-clock speedups.

## Open research

The affine frontier avoids both repeated equivalent intersection
states and already-expired coordinates. Exact canonicalization alone
does not imply that the number of distinct simultaneously needed
spaces is polynomial. The projected unit/path examples have small
frontiers by structure; arbitrary nonlinear residuals need not.
A further promising direction is to characterize or lower-bound the
rank/size of these live affine frontiers, or to exploit additional
algebraic identities among *different* affine spaces without
expanding their entire truth tables.

No universal polynomial complexity bound for SAT, no
original-machine polynomial implementation of this solver, and no
solution of P vs NP have been established here.
