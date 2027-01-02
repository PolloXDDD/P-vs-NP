# Width versus nonlinear extension resources in extended resolution

This round connects the preceding extension-degree and gate-count
bounds to the **original extended-resolution checker**. Unlike the
earlier polynomial proof-size simulation, this translation allocates
no additional extension gates.

## Direct resolution simulation

[BooleanPCResolutionWidth.lean](PvsNP/BooleanPCResolutionWidth.lean)
measures the width of a clause by its distinct variable scope, not
the number of literal occurrences. If two real parents have distinct
width at most W, their normalized false-clause polynomials have
degree at most W. The factors obtained by stripping the pivot from
either parent also have degree at most W.

The actual valid resolution identity is

    false(resolvent) =
      false(positive parent) * false(stripped negative parent)
      + false(negative parent) * false(stripped positive parent).

This holds on all Boolean assignments, including repeated pivot
occurrences. The existing derived polynomial multiplier rule yields
both products using only ordinary variable multiplications at degree
at most 2W. Adding the products and normalizing yields the resolvent
polynomial. Induction through the actual numbered run derives every
stored clause row at degree 2W; an empty clause yields one.

[BooleanPCERTradeoff.lean](PvsNP/BooleanPCERTradeoff.lean) applies
this to accepted extended-resolution records via their exact ordinary
resolution semantics. The defined `ERWidth f p W` requires an actual
checker run whose complete final database (original clauses, gate
definitions and derived clauses) has width at most W. There are no
extra gate declarations in the resulting augmented-CNF derivation.

With a semantic wire-degree cap k, the previous extension
elimination gives an original-coordinate proof of degree k(2W+1).
The cap can be supplied either by 1+t for t charged nonlinear gate
records or by 2^h for nonlinear depth bounded by h. This gives the
first width-times-resource obstruction.

## Whole-row pullback improves multiplication to addition

[BooleanPCCircuitSubstitution.lean](PvsNP/BooleanPCCircuitSubstitution.lean)
applies the backwards gate pullback to an entire source row, then
substitutes the original-coordinate assignment. If the source row
has a positive degree budget D, the whole row has degree at most
D+t after t nonlinear gates, even when its original monomials share
many circuit outputs. This is stronger than multiplying D by a
global wire-degree cap for this situation.

Each actual source literal multiplier is replaced by a normalized
wire polynomial of degree at most 1+t. The intermediate ordinary
multiplication budget is therefore

    (D+t) + (1+t) = D+2t+1.

The new theorem `Derivable.substituteCircuit` proves the simulation by
induction over the actual capped derivation, including both signs of
the multiplier, arbitrary source coefficients, addition, zero and
semantic equivalence. The lifted run preserves original coordinates
and satisfies every actual conservative gate definition on every
original assignment, whether or not the original CNF is satisfied.

[BooleanPCAdditiveER.lean](PvsNP/BooleanPCAdditiveER.lean) uses this to
eliminate extension premises. Source gate rows substitute to zero,
original clause rows retain their semantics, and the constant-one
row remains one. This yields an original-coordinate refutation at
degree **2W+2t+1** of any verified extended-resolution refutation
of width W>0 (with the explicitly stated cap on original clause
scopes). It also gives degree **4+2t** for the actual degree-three
extended polynomial-calculus checker.

## A single hard family

Let C=364791569817010176 be the previously formalized expansion
radius denominator. For n≥7 and

    C * 4 * (2K + 2) ≤ n,

`width_three_er_additive_barrier` establishes existence of an
unsatisfiable width-three CNF with exactly 6n clauses on at most n
variables such that **every accepted actual extended-resolution
certificate** and every positive bound W on its actual stored
clause scopes satisfies

    W + nonlinearCount(gates) > K.

The result is on one fixed formula for all certificates and all
positive W, not separately selected hard formulas for different
proof resources. Affine gate counts and total proof instruction
counts are unrestricted. This refines the multiplicative tradeoff
and does not require expanding gate definitions to be short.

The corresponding `width_three_pc_additive_count_barrier` states
that for C * 4 * (2k+3) ≤ n, every accepted actual degree-three
extended-polynomial certificate of a hard width-three formula
requires at least k charged nonlinear gates.

## Validation and limitation

Lean 4.34.1: full 676-job build and strict axiom audit for 14,858
theorem declarations. The [regression](tests/BooleanPCERWidth.lean)
checks all eight assignments for the repeated-pivot
identity where each parent has three occurrences but distinct width
two. A real 43-bit identity-extension ER certificate has three
numbered steps and seven stored clauses, width two; it transfers
to degree four without new extension variables and then to degree
five on the single original variable. Eight whole-row pullback
checks use a shared nonlinear network. The actual nine-instruction
degree-three PC certificate also transfers to degree four on the
original variable. Prior nonlinear-count and extended-proof
equivalence regressions also passed.

These are degree simulations and restricted circuit/width tradeoffs,
not extracted proof-search algorithms or a general lower bound on
ER proof size. In particular, a proof with large width or enough
nonlinear gates is not excluded. P versus NP remains open.
