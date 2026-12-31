# Weighted unary-product contraction and exact local pooling

The [cylinder evaluator](RANK_CONTRACTION.md) stores products of
Boolean indicators. This is sufficient for many wide factors but
can expand a product of independent nonconstant unary sums into
exponentially many cylinder terms. We generalize its representation
so such independent products stay compact.

## Arbitrary unary weights

[UnaryWeight.lean](PvsNP/UnaryWeight.lean) replaces a Boolean
cylinder requirement by a pair of weights at a variable:

    w_i = (w_i(false), w_i(true)).

A sparse key denotes the product of its unary weights; an absent
variable contributes one. A term multiplies this product by a scalar
coefficient. Matching variable indices are merged by multiplying their
two weights pointwise modulo p, and neutral pairs (1,1) are discarded.
Conditioning a variable absorbs its selected weight into the scalar
and removes that variable from the key.

Every operation has a pointwise modular correctness proof.
[UnarySum.lean](PvsNP/UnarySum.lean) adds sums of terms, combines
identical keys, discards zero coefficients and identically zero
weight factors, and defines modular products and restrictions.
These operations are related to the original integer semantics
without using an evaluation oracle.

## Pooling just one differing variable

[UnaryPool.lean](PvsNP/UnaryPool.lean) supplies the key compression
step. Suppose two terms have the same product K of all factors
except variable x. Their remaining weights are u and v, with
coefficients c and d. Then

    c K u(x) + d K v(x) = K (c u(x) + d v(x)).

We absorb both coefficients into one unary pair

    (c u(false)+d v(false), c u(true)+d v(true)) mod p.

No inversion, prime modulus or field assumption is needed.
A candidate is accepted only when the two remaining keys are
literally equal. The proof handles repeated or noncanonical
keys as well; the executable solver maintains canonical ones.

The procedure finds one partner, replaces the pair by one term,
and normalizes. Every successful merge decreases the raw term
list length by exactly one; subsequent normalization cannot
increase it. Lean proves that length fuel reaches a local
fixed point and preserves the exact residue throughout.

[UnaryCanonical.lean](PvsNP/UnaryCanonical.lean) proves that
generated keys have strictly increasing indices. This justifies
an efficient first-difference search: if two distinct canonical
keys become equal on removing one variable, that variable is
the first differing index. The equality check still certifies
the proposed merge. [UnaryUnique.lean](PvsNP/UnaryUnique.lean)
proves that compression returns distinct keys and no pair
differing only in a single variable. This is a local fixed point,
not a minimum-rank decomposition.

[UnaryRange.lean](PvsNP/UnaryRange.lean) proves that actual
generated unary weights and scalar coefficients are reduced
modulo the selected positive modulus. Intermediate arithmetic
only multiplies or adds reduced scalars before reducing again.
For the small-modulus cover, the weights and coefficients have
O(log(n+2)) bits.

## Exact symbolic bucket evaluation

[UnaryLift.lean](PvsNP/UnaryLift.lean) transports the existing
verified Boolean-cylinder encoding to weighted terms.
Original clauses remain compact and are conditioned before
expansion. Empty and singleton clauses, duplicate literals,
tautologies and arbitrary CNFs retain their correct semantics.

[UnaryElimination.lean](PvsNP/UnaryElimination.lean) contracts
the two branches of a variable bucket, compressing after each
sum, product and restriction. Outside factors are unchanged.
The exact residue of the model count follows by induction over
the elimination order. [UnaryAdaptive.lean](PvsNP/UnaryAdaptive.lean)
chooses the variable minimizing the immediate rank-term budget
and stops a modulus query on an explicit constant-zero factor.

Both fixed-order and adaptive SAT evaluators use the full
[deterministic small-modulus cover](MODULAR_COUNT.md) and are
proved correct for every CNF. [UnaryBounds.lean](PvsNP/UnaryBounds.lean)
also preserves the first-binary-bucket two-term bound.

## A connected family with a compact residual

The most useful distinction from Boolean cylinders is already
visible in a single variable. Lean proves, for every p>2,

    compress(1 + indicator(x)) = one term with weights (1,2).

Inductively, a product of any number of such sums is evaluated
by a weighted product with at most one term. In
[UnaryHubProjection.lean](PvsNP/UnaryHubProjection.lean), the
direct Boolean-cylinder distributive expansion of the same
product has exactly 2^n raw terms for n factors. Both
representations are proved pointwise congruent modulo p.
The raw expansion theorem does not assert a lower bound
on every possible Boolean-cylinder representation.

A concrete connected CNF family has n private variables z_i,
n guard variables y_i, and one shared hub h. It contains n
ternary clauses

    (z_i OR h OR y_i),   i = 0,...,n-1.

The private variables are numbered first, the hub next,
the guard variables last. Eliminating the private variables
and then the hub gives the exact residual

    2^n + product_i (1 + indicator(y_i)).

The first summand is the hub=true branch; the second is the
hub=false branch. Lean proves that the actual natural-order
prefix residual has a weighted representation of at most
two terms for every n and p>2. This is an existence and
correctness theorem for that explicit representation, not
a general bound for all subsequent arbitrary projections.

[UnaryHubFamily.lean](PvsNP/UnaryHubFamily.lean) independently
proves the exact full count

    #SAT = 3^n + 4^n.

The proof sums the independent private/guard pairs at a fixed
hub value and then sums the two hub choices. It verifies that
the pair order with the hub is a permutation of the canonical
variable range and connects the result to the original cube
count. No counting oracle or additional mathematical axiom
is used.

## Regression results

[UnaryContraction.lean](tests/UnaryContraction.lean) checks
both weighted solvers against direct Boolean counts for small
formulas and the previous cylinder evaluator on larger cases.

| Hub arms | Variables | Cylinder peak projected terms | Weighted peak projected terms | Exact count |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 5 | 4 | 2 | 25 |
| 4 | 9 | 16 | 2 | 337 |
| 6 | 13 | 64 | 2 | 4,825 |
| 8 | 17 | 256 | 2 | 72,097 |
| 100 | 201 | Not expanded | 2 | 3^100 + 4^100 |
| 500 | 1,001 | Not expanded | 2 | Residue 422 modulo 2005 |

The 100-arm case uses a modulus large enough for exact recovery.
The 500-arm case is a selected small-residue query, not a
benchmark of every modulus in the cover. The symbolic
two-term residual at 100 arms is also tested directly.
These are peaks of returned projection terms, not measurements
of all intermediate work.

Other verified cases:

* Positive path with 100 edges: peak one weighted term, support
  one variable, exact count 1500520536206896083277. The cylinder
  evaluator had peak two terms.
* No-loop positive clique with 32 vertices: peak two, count 33.
* Wide positive clause with 500 variables: peak two, exact
  count 2^500-1.
* Empty clause plus a wide 2,000-variable clause: adaptive
  zero without projecting the wide clause.

Pooling is not always an improvement. For positive grids of
side 2 through 6, the cylinder peaks are 3,5,8,13,21; the
weighted peaks are 2,3,7,14,22. Exact counts agree in every case.
Thus local fusion can change later key patterns unfavorably,
and a smaller factor at one stage does not guarantee a
smaller maximum at subsequent stages.

## Remaining limitations

[UnaryWidth.lean](PvsNP/UnaryWidth.lean) proves that every
weighted unary product factors across every variable partition.
Consequently, the previous composite-modulus triangular-minor
lower bound also applies to full pointwise weighted sums
representing the grid indicator: every balanced cut still
forces at least 2^ceil(side/8) terms over any modulus p>1.
The quantified theorem excludes a polynomial global term
cap for this full representation.

That does not constrain a scalar-only contraction which
never builds the entire indicator. The weighted solver still
may create exponentially many distinct terms at intermediate
stages, and the cost of matching, multiplication, and key
updates must also be included in any general runtime theorem.
The current results prove exact local compression and a
family where it avoids a specific distributive expansion,
not P = NP or P != NP.
