# Exact dynamic degree closure

The dynamic polynomial-calculus checker in [BOOLEAN_CALCULUS.md](BOOLEAN_CALCULUS.md)
replays a supplied proof. This round computes the full fixed point of the admitted
row-space operations, including combinations whose high-degree terms cancel.

## Overflow kernel

Let the currently retained polynomials of degree at most d be p₁,...,pᵣ.
For a fixed literal falsity factor F (either xᵢ or 1+xᵢ), split each
F pⱼ into its low coordinates (degree ≤d) and overflow coordinates
(degree d+1). Put these into row matrices L and H. For any coefficient
word c∈F₂ʳ, the product is legal exactly when cH=0. Its retained
coordinates are cL.

The executable homogeneous Gaussian plan returns the images of its
free-coordinate unit seeds; no enumeration of the 2ʳ combinations is
used. [BooleanClosureLinear.lean](PvsNP/BooleanClosureLinear.lean) proves
that these masks span the **whole** kernel, not just a subset.
[BooleanClosureImage.lean](PvsNP/BooleanClosureImage.lean) proves that
the low images of these masks generate exactly {cL : cH=0}, with at
most r generators. Basis masks are retained for provenance, though
a complete numbered proof exporter is not yet implemented.

[BooleanClosurePolynomial.lean](PvsNP/BooleanClosurePolynomial.lean)
connects matrix operations to exact Boolean quotient coefficients and
proves the equivalence of the zero-overflow test and the reduced
degree cap. [BooleanClosureOperator.lean](PvsNP/BooleanClosureOperator.lean)
proves both directions of the one-multiplier image characterization
for any capped input row list, including dependent rows.

For example, at degree one over two variables consider p=x+y and
q=x+y+1, and multiply by y:
    
    py = xy+y
    qy = xy
    (p+q)y = y

Both individual products overflow, but their sum is legal. The new
row y is not in the original span of p,q; it is retained by the
kernel method. This explicitly refutes the rule that merely tests
each basis row separately and drops overflowing products.

## Fixed point

[BooleanClosureSpan.lean](PvsNP/BooleanClosureSpan.lean) proves exact row
membership by transposed Gaussian solving and proves independent row
lists contain at most as many rows as the dimension.
[BooleanClosureSaturate.lean](PvsNP/BooleanClosureSaturate.lean) inserts
only new independent rows; it runs each of the 2n literal operators
against the current span. A changing round strictly increases
dimension; at most B+1 rounds are needed, where B is the number of
supports of degree at most d. Lean proves the result is a fixed
point, not merely a fuel-truncated approximation.

[BooleanClosureCorrect.lean](PvsNP/BooleanClosureCorrect.lean) proves
closure under legal multiplication of arbitrary span members and
soundness for any actual satisfying assignment. The executable
`detect n d f` checks for constant one in the final span.
[BooleanClosureCompleteness.lean](PvsNP/BooleanClosureCompleteness.lean)
proves that every line of every previously accepted numbered capped
proof belongs to this span (including arbitrary additions and literal
multiplication), hence every accepted capped refutation is found
automatically. It inherits the input-scope guard of the earlier
checker; in particular, wider input clauses are not admitted at low
caps. The converse direction via executable proof export is future work.

[BooleanClosureDual.lean](PvsNP/BooleanClosureDual.lean) proves that
failed row-span membership has a dual separating functional.
[BooleanClosureFull.lean](PvsNP/BooleanClosureFull.lean) proves that
the full-degree fixed point contains every monomial multiple of every
input clause. The earlier exact static linearization then proves

    detect n n f = true ↔ ¬ Satisfiable f

for all bounded CNFs. This is a new exact decision procedure, not a
solution of P vs NP: the full basis has exactly 2^n coordinates.

## Resource bounds

[BooleanClosureCost.lean](PvsNP/BooleanClosureCost.lean) proves at most
(n+1)^d independent retained rows, at most (n+1)^(d+1) overflow
coordinates, at most 2n(n+1)^d candidates per round, and at most
(n+1)^d+1 rounds. These are fixed-degree structural bounds; the present
implementation uses repeated dense Gaussian solves and is not a
costed machine implementation. No uniform polynomial bound in the
unrestricted degree is obtained.

## Reproduction

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/BooleanClosure.lean

The regression tests compare kernel images and span membership
against exhaustive coefficient cubes on 240 matrices; compare
the exact legal polynomial product image on 120 small row spaces;
check the mixed cancellation example; test 100 arbitrary small CNFs
(46 SAT, 54 UNSAT) at full degree and verify fixed points. The
implication-chain experiment automatically discovers refutations
at degree three without receiving a proof.

The default regression includes 3-, 5-, and 7-variable chains. The
optional `--slow` case additionally attempts the much more expensive
9-variable comparison (whose 35-line degree-three certificate was
independently replayed in the preceding round). The dense implementation
is deliberately a mathematical baseline rather than a performance claim.
