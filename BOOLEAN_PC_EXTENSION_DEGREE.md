# Restricted extension elimination and a semantic wire-degree lower bound

The earlier sparse-size obstruction is for the extension-free
polynomial calculus. Extended resolution and the actual degree-three
extended polynomial calculus are stronger systems. This round
formalizes a restriction on the extension circuits themselves and
proves that the previous degree barrier survives that restriction.

## Explicit substitution

[BooleanPCSubstitution.lean](PvsNP/BooleanPCSubstitution.lean)
defines a substitution in the Boolean quotient over F2. For each
source wire i choose an original-coordinate polynomial W_i. A
source square-free support becomes the product of the W_i at its
occupied positions, and a source integer coefficient is reduced
modulo two. The result is normalized into the project's actual
square-free representation.

If every W_i has degree at most k, a source row of degree at most d
substitutes to a row of degree at most kd. Its parity evaluation is
exactly the evaluation of the source row on the lifted word of wire
values. This remains true for addition, normalization, semantic
equivalence and both signs of the actual literal multiplier.
All bounds charge the real mask width, not a fictitious complexity
field.

[BooleanPCExtensionElimination.lean](PvsNP/BooleanPCExtensionElimination.lean)
inducts on the real capped `Derivable` proof rules. A source
literal multiplier becomes a polynomial of degree at most k;
the prior proved `Derivable.poly_mul` rule implements multiplication
by its unit-coefficient monomials using ordinary variable
multipliers. A budget of k(d+1) permits the intermediate products,
including those whose source degree has canceled back down to d.
Original clause rows are preserved when the wire representations
agree on original coordinates. Gate-equation rows become zero when
the lifted assignment models the actual definitions, independently
of whether it satisfies the original clauses.

Thus, under explicitly stated representation and model hypotheses,
a degree-d extended derivation of one gives a genuine extension-free
derivation of one at degree at most k(d+1). This is a degree
simulation. Explicit polynomial expansions and proofs may be large.

## Actual network representation

[BooleanPCWireDegrees.lean](PvsNP/BooleanPCWireDegrees.lean)
constructs the wire polynomials for any finite ordered network of
the existing constant, unary and binary truth-table gates. It also
constructs a conservative numerical degree profile:

* Constant: 0.
* Unary: its input degree bound.
* Binary with zero quadratic ANF coefficient: the maximum of the
  input bounds.
* Binary with nonzero quadratic ANF coefficient: the sum of the
  input bounds.

The original input degree is at most one. The normalized polynomial
evaluation is proved equal to the actual circuit run for every
input word, and well-formed networks have models of all actual
defining clauses. Wires outside the newly allocated interval are
unchanged.

This profile is sufficient, but not necessary: cancellations and
shared inputs can reduce the true degree. The actual expanded
polynomials are checked separately from the profile.

## Restriction on the actual degree-three certificate checker

[BooleanPCExtensionDegreeBarrier.lean](PvsNP/BooleanPCExtensionDegreeBarrier.lean)
transfers the actual gate-CNF premises (not only gate equations) and
the actual accepted numbered proof through substitution. It
handles an original dimension n smaller than the source's
canonical encoded-input width, which is the start index of its
extension records. The target dimension remains n. The source's
unused padding coordinates are represented by the existing
`varPoly n` outside its n-column mask, evaluating to the constant
one; gate definitions remain valid on that restriction.

Let C=364791569817010176 be the previously verified expansion
radius denominator. For 7 ≤ n, k ≥ 1, and

    C * 4 * (4*k + 1) ≤ n

Lean proves existence of an unsatisfiable width-three CNF on at most
n variables with exactly 6n clauses, such that:

* `width_three_extension_profile_barrier`: no actual degree-three
  ExtendedPC certificate whose propagated gate degree profile is
  everywhere at most k is accepted, regardless of the number of
  records or proof instructions.
* `width_three_extension_semantic_barrier`: every accepted actual
  ExtendedPC certificate on the hard formula has some **allocated
  extension wire** whose expanded normalized original-coordinate
  polynomial contains a support of weight strictly greater than k.
  This is not just a failure of the conservative profile. The
  conclusion follows from the cap proof for all actual normalized
  wire rows, and the fact that an unallocated wire stays a
  degree-at-most-one variable polynomial.

The proof uses the substitution degree budget 4k and the previous
finite expansion degree obstruction; no new existence hypothesis
about hard instances is introduced. The bound does not preclude
proofs using high-degree wire functions. In particular it is not
a general size lower bound on extended resolution or a lower
bound on the time of arbitrary SAT algorithms.

## Validation

Lean 4.34.1, 668 build jobs, strict axiom audit for 14,725 theorem
declarations. The new [regression](tests/BooleanPCExtensionElimination.lean)
checks 38 gate tables (including repeated inputs), 152 pointwise
evaluations, integer-coefficient substitution and both multiplier
signs. Two eight-input networks are checked on all 256 assignments
and all 15 wires: the XOR chain stays degree one with eight
monomials, whereas the AND chain reaches degree eight with one
monomial. An actual accepted nine-instruction extended proof with
an identity gate is eliminated to degree four on the single
original variable. Previous extension, linear-radius and extended
proof equivalence regressions passed.

P versus NP remains open. The next question is how to turn the
large wire-degree requirement into sharp restrictions on nonlinear
extension dependencies without conflating a structural circuit
bound with a universal proof-size bound.
