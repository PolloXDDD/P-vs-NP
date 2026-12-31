# Higher-order affine coverage and signed conditional expectation

The [pair-coverage certificates](AFFINE_COVERAGE.md) count exactly when
each ambient word belongs to at most two forbidden spaces. This round
removes the limitation to multiplicity two. It proves the entire finite
alternating hierarchy, with an executable shared intersection table,
certified bounded-depth costs, an adaptive decision and constructive
witness extraction.

The distinction between fixed order and unrestricted order is essential:
an arbitrary CNF may need unbounded order and exponentially many terms.

## Indexed intersection levels

[AffineLevels.lean](PvsNP/AffineLevels.lean) implements level k
(zero-indexed) as the list of consistent intersections of k+1 distinct
positions in the original event list. For a nonempty list, the
head-containing subfamily is obtained by restricting a lower level
of the tail to the head space. The head-free subfamily is the same
level of the tail. Both are concatenated. Inconsistent intersections
are discarded; duplicate affine spaces retain their distinct index
multiplicities. The algorithm never enumerates ambient assignments.

A small binomial function is defined by Pascal's recurrence. For every
ambient word a, Lean proves the exact identity

    multiplicity(level k, a) = C(multiplicity(events, a), k+1).

The next level is empty if and only if *every* ambient word belongs
to at most k original events. This equivalence uses the existence
of a model in every valid nonempty affine space; it is not a heuristic
graph test.

There are at most C(m,k+1) retained entries at level k for m original
events.

## Full alternating hierarchy

[AffineAlternating.lean](PvsNP/AffineAlternating.lean) proves the
alternating binomial identity, for t>0:

    sum(i=1..k) (-1)^(i+1) C(t,i) = 1 - (-1)^k C(t-1,k).

For t=0 the sum is zero. Thus an odd-order partial sum is a pointwise
upper bound on the forbidden union indicator; an even-order partial
sum is a pointwise lower bound. The result is exact whenever the
point's covering multiplicity is at most k.

The positive list contains all odd-order intersections, including
the original events; the negative list contains all even-order
intersections. For positive depth, the Boolean union of the
positive list is precisely the original forbidden union.

[AffineBonferroni.lean](PvsNP/AffineBonferroni.lean) converts these
pointwise results to scalar inequalities via Gaussian cardinalities.
Let U be the size of the forbidden union, A the positive mass and
B the negative mass. Then

    odd order:    U <= A - B
    even order:   A - B <= U
    next level empty: U = A - B.

These are integer inequalities; the even lower bound may be negative.
If the upper bound is smaller than the feasible base size, SAT follows.
If the lower bound reaches the base size, UNSAT follows. When the next
level is empty, both comparisons are exact. The three-valued routine
higherTest returns none rather than guessing on an unresolved input.
The theorem higher_count_sound verifies exact model counts from the
empty-next-level certificate for every finite depth.

The theorem decide_higher_correct lifts the certified decision with
the existing exact fallback to ordinary CNF satisfiability.

## Constructive witnesses at arbitrary finite depth

[AffineHigherWitness.lean](PvsNP/AffineHigherWitness.lean) uses the
previous signed one-path conditional-expectation algorithm. At odd
depth or an exact bounded-multiplicity depth, the difference between
positive and negative membership counts dominates the original union
indicator. This is exactly the invariant needed by Charged.Valid.

If the signed margin is strictly positive, both lists are restricted
to each complementary affine half, preserving the inequality and
splitting all scalar masses additively. At least one half preserves
the strict margin. The selected half loses one free dimension, and
only that half is followed. The zero-dimensional case yields a
verified satisfying assignment. Higher-order witness extraction is
sound on the original residual predicate and complete whenever the
odd bound or exact certificate proves SAT.

With d free coordinates and m input events, the number of extraction
intersection requests is bounded by

    2d(1 + sum(i=1..k) C(m,i)).

This is separate from preparing the base and constructing the
intersection levels.

## Shared table and bounded construction cost

[AffineLevelTable.lean](PvsNP/AffineLevelTable.lean) computes all requested
levels in a single traversal of the event list. At a head extension,
the tail table is already available. Each new row uses the preceding
tail row and the corresponding tail row; lower levels are not
recomputed recursively. The additional final row checks exactness.
Lean proves equality of every row and the signed summary to the
specification; fastHigherTest, fastHigherCount and fastHigherWitness
are exact executable replacements for the simpler definitions.

[AffineLevelCost.lean](PvsNP/AffineLevelCost.lean) counts the actual
intersection-request charge in this shared construction: each
restriction of an entry in the preceding tail level charges one
request. For table depth D >= 1,

    tableCost + m <= sum(i=1..D) C(m,i).

The output entry count has the same binomial-sum upper bound. Since
C(m,i) <= m^i, for m>=1 the sum is at most D*m^D. In particular, at
a fixed certificate order k, building k levels plus one lookahead
has a polynomial intersection-request bound in m. This is not a
formal transition bound for the original machine model, and the
exponent depends on the chosen depth.

## Adaptive selection: the bounds are not monotone

It would be incorrect to assume that a larger odd order always
produces a tighter upper bound. For t=10, the order-one sum is 10
and the order-three sum is 85. The order-four lower bound is even
smaller than the order-two lower bound. Kernel-checked counterexamples
in [AffineAdaptiveLevels.lean](PvsNP/AffineAdaptiveLevels.lean) exclude
both monotonicity assumptions.

The shared table can instead be scanned with incremental positive
and negative masses, testing each intermediate order. The scanner
performs no additional Gaussian intersections. Its result is the
first decisive positive order within the requested cap; the proof
also states that none means no tested order was decisive. The
lookahead certifies exactness at each order. If the maximum
multiplicity lies within a positive cap, the scanner is complete.
The adaptiveWitness routine constructs an actual witness at its
chosen SAT order and is proved sound and complete on that domain.

At full depth m, the next level is necessarily empty. Thus the
general exact decision is recovered, but its unrestricted
exponential cost has not disappeared.

## Verification and examples

Run:

    lake env lean -DwarningAsError=true --run tests/AffineBonferroni.lean
    lake build
    lake env lean -DwarningAsError=true Audit.lean

The deterministic 100-formula sample contains 89 SAT and 11 UNSAT
inputs. All full decision results agree with exhaustive evaluation.
There were 289 depth checks, 233 classified certificates, 215 exact
counts, 197 valid higher-order witnesses, and 289 adaptive scan
checks. Every reported intersection charge respected its bound.

The following three explicit plane arrangements in F2^4 were
constructed to defeat both the previous greedy-tree bound and the
multiplicity-two test. Points are little-endian bit indices.

- Exact third-order SAT, six planes:
  {5,6,12,15}, {1,4,8,13}, {3,6,9,12}, {2,3,8,9},
  {3,4,10,13}, {0,4,8,12}. Base 16, tree bound 16, order-three
  exact union 13, three satisfying assignments. Shared four-level
  construction charge 38, witness extraction charge 100.
- Partial third-order SAT, six planes:
  {0,3,5,6}, {3,7,11,15}, {3,5,11,13}, {4,5,14,15},
  {5,7,12,14}, {2,3,14,15}. Base 16, tree bound 16, order-three
  upper bound 14, next level nonempty. This is only a SAT bound,
  not an exact count. Construction charge 42 and witness charge 94.
- Exact third-order UNSAT, eight planes:
  {5,6,8,11}, {0,5,9,12}, {2,7,8,13}, {9,10,13,14},
  {0,1,6,7}, {6,7,12,13}, {3,4,8,15}, {0,1,14,15}.
  Base 16, tree bound 24, exact order-three union 16; zero
  satisfying assignments. Construction charge 65.

In all three cases the adaptive scanner selects order three.
The first arrangement extended by sixty unconstrained Boolean
coordinates gives exactly 3*2^60 satisfying words, a checked
witness, and the same construction and extraction charges 38 and
100. The partial-bound example at 64 coordinates also retains
charges 42 and 94.

These results are structural, not a solution of P vs NP. In
particular, high intersection multiplicity and an exponentially
large level table are not excluded for arbitrary CNF. The next
research direction is to aggregate equal canonical intersections
by their exact multiplicities and investigate when the number of
distinct intersections can be bounded independently of depth.
