# Affine equations inferred from forbidden unions

This round extends [affine partition fusion](AFFINE_FUSION.md) from
signed counting to **Boolean unions** of forbidden affine spaces.
The invariant is a feasible affine base P and a list of forbidden
spaces Q_i contained in P. The remaining assignments are exactly

    P minus (Q_1 union ... union Q_m).

The ambient coordinates may already be affine parameters of an original
CNF. Neither the union normalization nor the propagation enumerates
ambient assignments.

## Union and propagation

[AffineUnion.lean](PvsNP/AffineUnion.lean) combines two valid forbidden
spaces when one contains the other or when an exact sibling join succeeds.
The merge preserves the Boolean union even if the two original events
overlap. The pair search removes exactly one event per successful merge.
With fuel equal to the original event count it reaches a fixed point,
preserving the forbidden predicate on every ambient word.

[AffinePropagation.lean](PvsNP/AffinePropagation.lean) processes a directly
available contradiction or forced equation before doing a full union
search. A forbidden event equal to the base proves inconsistency. A
forbidden codimension-one subspace has an exact complementary half inside
the base; every allowed assignment lies in that half. Replace P by this
half, intersect all forbidden spaces with the new base, and discard
inconsistent intersections. Rows already present in the base's canonical
basis are omitted before intersection, with a pointwise correctness
proof. In the absence of a direct equation, pairwise union fusion can reveal
a new forbidden half. Each successful forced step removes exactly one
free dimension. The recursion is sound at every budget; n+1 steps suffice
to reach contradiction or a reduced residual for n ambient variables.

For example, over F2,

    (x OR y) AND (x OR NOT(x XOR y))

has forbidden cosets (x=0,y=0) and (x=0,x XOR y=1). Their union is exactly
the half x=0. Fusion therefore infers x=1 despite different literal
forms. Appending the clauses (NOT x_i OR x_{i+1}) propagates that equation
along a connected chain.

[AffineInference.lean](PvsNP/AffineInference.lean) proves containment
and the following reduced-state properties:

- The forbidden list is an inclusion antichain with no mergeable pair.
- No remaining event has codimension zero or one relative to the base.
  (The difference guard is complete for exactly such inclusions.)
- Preparation preserves the complete Boolean solution predicate, not
  merely satisfiability or the model count.
- Each compressed forbidden basis converts back to an exact affine-form
  clause. The existing signed/projected frontier counts the residual
  exactly.

The theorem inferred_count_exact applies to all bounded affine-form CNFs.

## A density certificate without contraction

[AffineInferenceBounds.lean](PvsNP/AffineInferenceBounds.lean) proves that
the number of events never increases during preparation and the base
dimension never increases. For valid spaces Q_i define

    U = sum_i 2^dim(Q_i).

The exact cardinality of their union is at most U. Therefore
U < 2^dim(P) certifies SAT without running the signed counter.
After propagation every retained forbidden event has codimension at
least two, so 4U <= m 2^dim(P). Consequently every reduced state with
at most three forbidden events passes the density certificate.
The theorem three_events_no_contraction proves that for any bounded
affine-form formula with at most three clauses, preparation alone decides
satisfiability regardless of the ambient dimension.

The inferredDecision function explicitly exits on the density test, using
the previous exact counter only for the unresolved cases.
The theorem decide_inferred_correct lifts this to arbitrary original CNFs
through the existing preprocessing, dense transport and parity extraction.

This local inference is not complete for arbitrary CNFs. In
[AffineInferenceExample.lean](PvsNP/AffineInferenceExample.lean), four
nonparallel lines partition the 3-dimensional Boolean cube: the disjoint
pairs (0,1), (2,4), (3,6), (5,7), with little-endian bit indices. All four
remain at the local fixed point with base dimension 3. The density bound
is tight, and the exact fallback proves UNSAT. Lean checks the finite
example using ordinary kernel reduction and the generic correctness
theorems. Thus neither a fixed point nor a failure of the density test
alone decides satisfiability.

## Verification

Run:

    lake env lean -DwarningAsError=true --run tests/AffineInference.lean
    lake build
    lake env lean -DwarningAsError=true Audit.lean

The tests compare the full solution predicate, model count and SAT decision
against exhaustive evaluation on 100 deterministic random small
affine-form formulas, including additional affine base equations.
All 70 SAT and 30 UNSAT cases agree. The cheap density certificate
decides 68 of the 70 SAT cases; among the noncontradictory preparations,
64 retain fewer forbidden events than original clauses.
Connected hidden-equation chains and their contradicted counterparts
exercise repeated dimension reduction: at 64 variables, 65 clauses reduce
to a zero-dimensional base with no forbidden events (one assignment);
adding the opposite final unit proves contradiction. A 100-variable
mixed-scope two-clause instance reduces to dimension 99 with no remaining
events and exact count 2^99. A separate 100-variable instance with three
nonmergeable residual events passes the density test without contraction. The ordinary finite cube
enumeration appears only in proofs and these small regression tests,
not the preprocessing algorithm.

These structural bounds do not provide a polynomial bound for the
general residual signed contraction, nor do they establish a polynomial
transition count in the project's original Turing-machine model.
P vs NP remains open.
