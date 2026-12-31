# Affine overlap certificates and constructive witnesses

The [forbidden-union inference](AFFINE_INFERENCE.md) maintains a feasible
affine space P and a list of forbidden affine spaces E. It reduces the
problem exactly, but the ordinary upper bound on the forbidden union
can be loose:

    |union E| <= sum_{S in E} 2^dim(S).

This contribution gives two stronger certificates and a deterministic
one-path construction of witnesses. None of the executable certificate
or witness routines enumerates the ambient Boolean cube.

## Pair intersections and a greedy union bound

[AffineOverlap.lean](PvsNP/AffineOverlap.lean) proves the cardinality of
each intersection using Gaussian normalization. An inconsistent
intersection contributes zero; a valid intersection contributes 2^d
for its free dimension d. For each event S in the ordered list, choose
its largest intersection with any later event. Subtract the cardinality
of that intersection from |S|. The sum of these differences is
treeBound. Each selected intersection lies in the later union, so the
subtraction is safe even in the presence of arbitrary overlap.

The bound is exact when it equals the original sum: in that
case all pair overlaps vanish. The theorem reduced_four combines this
with the preceding codimension result. At most four events of
codimension at least two have total size at most the base size. If the
improved bound is strictly smaller, SAT follows. Otherwise the
original sum equals the base size and there is no overlap, so UNSAT
follows. The theorem four_events_no_contraction in
[AffinePairCoverage.lean](PvsNP/AffinePairCoverage.lean) lifts this to
every bounded affine-form formula with at most four original clauses,
regardless of ambient dimension. The complete triangular scan of m
events uses m(m-1)/2 pair-intersection requests, with a verified
recurrence pair_checks_exact.

## Exact second-order coverage

For larger event families, a separate certificate checks for absent
triple intersections. For each head event, intersect it with each
later event. All these pair-intersection spaces must be pairwise
disjoint, and the same test is applied to the remaining list. There
are at most quadratically many pair intersections and cubically many
intersection tests.

[AffineMultiplicity.lean](PvsNP/AffineMultiplicity.lean) proves that
this Boolean test noTriples is **equivalent** to every ambient word
belonging to at most two events. It counts membership with multiplicity,
so duplicate entries are handled correctly. Under that condition,
pair_count_exact proves the exact union cardinality by subtracting
pair intersections. The residual model count is therefore the base
size minus this scalar. No signed frontier is required.

The overlapDecision routine first uses the improved bound, then the
exact small-mass UNSAT case, then the multiplicity-two exact count,
and finally the earlier general exact frontier. The theorem
decide_overlap_correct connects this to ordinary CNF satisfiability.

## Witnesses by deterministic conditional expectation

[AffineDensityWitness.lean](PvsNP/AffineDensityWitness.lean)
strengthens the simple strict-density SAT certificate to a constructive
result. Choose two distinct free seeds of the current canonical space,
find the first coordinate at which their images differ, and split
the base with that unit equation and its complement. Both children
exist and lose exactly one free dimension. Intersect every forbidden
event with the two halves. The sum of event cardinalities and the base
cardinality split additively. Hence a strictly positive margin

    |P| - sum_{S in E} |S|

remains positive in at least one of the two halves. Only that half is
followed. At every stage the all-zero free seed is tried; a zero-dimensional
positive-margin base must give a witness. The algorithm returns an actual
ambient word, and soundness and completeness on the certified domain are
proved. At most n cuts are needed, with a bound of 2n(m+1) Gaussian
intersection requests after preparation, not a machine-transition bound.

## Preserve signed charges through the cuts

[AffineTreeCharges.lean](PvsNP/AffineTreeCharges.lean) materializes at most
one selected pair intersection per event. At each word let e be the
number of forbidden events containing it, and c the number of chosen
intersection charges containing it. The following pointwise inequality
is kernel-verified:

    c + [e > 0] <= e.

In particular, the last hit event cannot have a charge to a later hit.
The total charge mass is exactly the difference between the naive sum
and treeBound.

[AffineChargedWitness.lean](PvsNP/AffineChargedWitness.lean) retains
the two lists of spaces through each cut. Their masses split additively,
and the pointwise inequality survives restriction. The positive signed
margin

    |P| + sum(charges) - sum(events)

therefore stays positive along one child. This constructs a witness
whenever the improved tree bound certifies SAT, including cases where
the ordinary union bound fails. The extraction stage has at most
2n(2m+1) intersection requests (in addition to the initial pair scan).

[AffinePairWitness.lean](PvsNP/AffinePairWitness.lean) uses all pair
intersections as charges when noTriples succeeds. In that case the
pointwise inequality becomes an equality, because e is zero, one or
two. It proves complete constructive witness extraction for every SAT
residual with multiplicity at most two, even if both simpler bounds
fail. For m events and d free coordinates, the extraction charge is
at most 2d(m + m(m-1)/2 + 1). The cost of identifying the condition and
building the initial charges is separate.

The coverageWitness function starts from an original affine-form
formula, performs verified preparation, and chooses the applicable
tree or exact-pair certificate. Soundness is stated on the original
formula, not just the residual predicate. Completeness is conditional
on the stated certificates; none does not assert UNSAT in general.
The theorem four_events_witness specializes completeness to every
satisfiable affine-form formula with at most four clauses.

## Verified experiments

Run:

    lake env lean -DwarningAsError=true --run tests/AffineOverlap.lean
    lake build
    lake env lean -DwarningAsError=true Audit.lean

- 160 deterministic small random affine-form formulas: 120 SAT and 40
  UNSAT, all decisions matched exhaustive evaluation. All 56 cases
  with at most four clauses passed the specialized decision theorem's
  executable path. The simple density certificate handled 114 SAT
  cases; the improved tree certificate handled all 120 on this sample.
  The multiplicity-two test matched exhaustive multiplicity, and 112
  exact pair counts were checked. All 120 charged witnesses were valid.
- Four disjoint nonparallel lines partition the 3-dimensional cube.
  Base size, event sum and improved bound are all eight; the specialized
  four-event procedure rejects, and the second-order count is zero.
- Four overlapping codimension-two events in 32 dimensions: naive
  mass equals the base (2^32), whereas the improved bound is
  2,684,354,560. A charged witness is constructed with an extraction
  charge of 16 intersection requests.
- Six affine planes in four Boolean dimensions, with point sets
  (little-endian bit indices) {4,7,9,10}, {0,1,10,11}, {4,6,13,15},
  {1,6,11,12}, {2,3,12,13}, {0,7,9,14}. Every word hits at most two
  planes. Base size 16, mass 24, greedy bound 18: both bounds fail.
  Second-order count is exactly two, and the pair-charged procedure
  returns a valid witness with charge 82. Extending the same equations
  to 64 variables gives exactly 2^61 satisfying words and a valid
  witness with the same extraction charge of 82.
- Simple density witnesses on three separated positive binary clauses
  in 16, 32 and 64 dimensions used charges 86, 166 and 326 respectively,
  below their proved bounds 128, 256 and 512.

These are general correctness theorems for structural certificates,
not a proof that arbitrary CNFs satisfy them. The unrestricted frontier
can still grow exponentially, and the original model's polynomial
machine-transition bound has not been proved for the general case.
P vs NP remains open.
