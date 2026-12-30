# Boolean quotient polynomials and weighted identity testing

This chapter changes the algebraic representation rather than
assuming a polynomial time bound for a previous search. It connects
CNF, square-free polynomials, multilinear interpolation, and the
signed event transform. All integer identities are checked in Lean.

## Boolean quotient and exact SAT criterion

In [BooleanPolynomial.lean](PvsNP/BooleanPolynomial.lean), a monomial
is a fixed-length support bit mask, and a polynomial is a list of
support-coefficient pairs. Coefficients are exact integers. Multiplying
monomials takes their coordinatewise union, implementing x_i²=x_i.
`eval_mul` proves that this multiplication agrees with multiplication
of evaluated values at every Boolean input.

[BooleanNormal.lean](PvsNP/BooleanNormal.lean) consolidates equal
supports by integer addition and removes zero coefficients. It proves
that support keys are unique and that evaluating the normal form
preserves the function. To prove uniqueness, split a polynomial into
terms excluding and including its first variable:

    p(x,w) = p0(w) + x p1(w).

Zero evaluations at x=0 and x=1 imply that both smaller polynomials
have zero evaluations. Induction shows that every coefficient is
zero. Thus `normal_zero_iff` proves that the normal form is empty
exactly when the polynomial vanishes on the entire Boolean cube.

[BooleanCNF.lean](PvsNP/BooleanCNF.lean) encodes a positive literal's
falsity by 1-x_i and a negative literal's falsity by x_i. A clause is
one minus the product of its literal falsities; a CNF is the quotient
product of these clause indicators. Its evaluation is 1 precisely
when the Boolean assignment satisfies every clause, and otherwise 0.
The executable decision `algebraicSAT` is proved sound and complete
for arbitrary formulas. There is **no claimed polynomial running
time**: normalization can materialize exponentially many monomials.

[BooleanMobius.lean](PvsNP/BooleanMobius.lean) implements the Boolean
lattice Möbius inverse, evaluating a coefficient through subtraction
on the corresponding support subcube. The identity
`coefficient_mobius` holds for every fixed-length support.
For a CNF indicator, the coefficient magnitude is at most 2^s for
support size s, including coefficients of the actual normal form.
Thus coefficients do not hide exponentially many bits.

## Weighted evaluation without expanding monomials

[BooleanInterpolation.lean](PvsNP/BooleanInterpolation.lean) proves
the unique multilinear extension at arbitrary integer points:
recursively evaluating at x uses (1-x) times the false slice plus x
times the true slice. `extension_exact` identifies this interpolation
with evaluating the square-free polynomial.

**Ordinary circuit evaluation is different.** The Boolean quotient
product of x and 1-x is zero, but evaluating the two ordinary factors
at x=2 and multiplying gives -2. Nor is a single arbitrary
non-Boolean point a deterministic SAT criterion: x OR y is
satisfiable, but its multilinear extension vanishes at (2,2).

[BooleanWeighted.lean](PvsNP/BooleanWeighted.lean) derives an evaluator
without computing the polynomial's coefficient list. For each subset
S of clause events, instead of counting admissible values by 0/1/2,
give a variable's false value weight 1-x_i and its true value weight
x_i. Its event factor is

    (1-x_i) [false avoids S] + x_i [true avoids S].

Multiply these factors over rows, then take the signed sum over S.
The proof exchanges finite weighted interpolation and the signed
transform. `weighted_cnf_extension` proves equality with the
multilinear polynomial at every integer point; `weighted_unsat_zero`
proves that every point evaluates to zero on UNSAT formulas.
The current algorithm may enumerate 2^m clause subsets.

## A verified finite-grid hitting theorem

[BooleanHitting.lean](PvsNP/BooleanHitting.lean) proves a scaled
Schwartz-Zippel bound on integer points. Let a nonzero Boolean
function have n inputs, and evaluate its multilinear extension
on the grid {0,...,M-1}^n. Let Z be the number of zero values.
Then

    M Z <= n M^n.

The proof considers the first variable as an affine function.
For a fixed tail whose affine slope is nonzero, at most one choice
of the first coordinate is a root. Induct on the remaining
variables, treating identically zero slopes separately.

For the actual CNF weighted evaluator, SAT implies this same bound;
UNSAT gives Z=M^n. Taking M>2n yields a zero fraction less than
one half for SAT. `weighted_grid_hitting` proves that SAT holds
exactly when some point on the (n+1)-point grid is nonzero.

This establishes a precise conditional randomized decision route:
if one can evaluate the multilinear extension, or correctly test
whether its value is nonzero, in polynomial time on these small
integer points, uniform sampling gives a one-sided-error polynomial
algorithm for SAT. That would place NP in RP, not by itself prove
deterministic P=NP. The full deterministic grid is exponential.
Neither efficient arbitrary-CNF evaluation nor a polynomial
deterministic hitting set has been established here.

## An expansion obstruction with a compact scalar alternative

[BooleanWide.lean](PvsNP/BooleanWide.lean) proves that the quotient
polynomial of a single n-variable positive disjunction has at least
2^n-1 monomials. Every nonempty support has coefficient
-(-1)^support_size. Yet its arbitrary-point value is exactly

    1 - product_i (1-x_i).

The weighted signed evaluation uses only two clause-event products
for this family, even though the explicit normal form is dense.
Thus the scalar representation can avoid expansion in a precise
uniform example; a general efficient evaluation algorithm remains
the unresolved task.

## Regression checks

```sh
lake env lean --run tests/BooleanPolynomial.lean
```

The tests cross-check Boolean assignments, normalized sparse
polynomials, direct interpolation and the weighted signed evaluator.
The wide clause has 1, 3, 15, 63 and 255 monomials at n=1,2,4,6,8.
At n=200 the weighted evaluator at x_i=3 gives exactly 1-2^200
using two event products, without expanding the polynomial.
On the five-point square, the two-variable OR extension has
2 zero points out of 25; the contradictory pair has every point
zero; the three-variable OR has 4 out of 343 zeros on a
seven-point cube. These experiments complement the uniform
kernel-checked identities.

P versus NP remains open in this project.
