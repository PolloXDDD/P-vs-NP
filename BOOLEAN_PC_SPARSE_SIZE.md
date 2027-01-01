# Sparse polynomial-calculus size versus degree

This development goes beyond the previous dense coefficient-vector
footprint. It proves an exponential lower bound on the **total
number of normalized monomial occurrences in actual numbered
refutations** in this repository's Boolean quotient calculus.
It is a formalization of the size-degree method, not a claim that
the known mathematical proof-complexity result is new.

## The quantified statement

Let C=(32·768)^4 be the constant of the previous linear-degree
lower bound, and L=8C. Define

    b(n) = floor(n/L)
    q(n) = floor((b(n)-1)/L).

For every n ≥ 3L, the theorem
[width_three_sparse_barrier](PvsNP/BooleanPCSparseBarrier.lean)
establishes one unsatisfiable formula f with 6n clauses of exactly
three literal occurrences and variable indices below n. The
full-degree detector accepts f. For **every** degree cap d and
every numbered proof ss accepted by the actual checker, its replay
rows satisfy

    sparseSize(rows) >= 2^q(n)

where sparseSize is the sum of the lengths of the normalized
polynomial rows. This bound is independent of the chosen degree cap.
Repeated uses of an earlier line do not duplicate its monomials in
the size accounting. Repeated literal indices and tautological
clauses are permitted in the finite existential construction; it
does not assert that every ambient index occurs.

There is also a convenient exact linear parameterization:
[width_three_parameterized_sparse_barrier](PvsNP/BooleanPCSparseBarrier.lean)
takes any positive natural q and provides a formula in ambient
dimension n=L(Lq+1), with 6n clauses, such that every accepted
numbered refutation has at least 2^q monomial occurrences.
The identity q(n)=q is proved directly, including the division
rounding. The constants are deliberately very conservative.

## Proof architecture

1. [BooleanPCDerivable](PvsNP/BooleanPCDerivable.lean) introduces
   capped derivability from arbitrary polynomial premises. Every
   such refutation of the original, scope-admitted CNF inputs lies
   in the actual degree closure. This bridges the auxiliary
   equivalence rule to the existing detector, rather than assuming
   it has the same power.
2. [BooleanPCDeriveRestriction](PvsNP/BooleanPCDeriveRestriction.lean)
   proves that normalized restriction is a homomorphism of the
   Boolean quotient. The degree cap is preserved. Multiplication
   by a fixed literal becomes either zero or a copy when its
   variable is restricted; otherwise it commutes with restriction.
3. [BooleanPCGate](PvsNP/BooleanPCGate.lean) proves that each row of
   a restricted derivation can be gated by a literal with at most
   one extra degree. The gate commutes with every inference in the
   quotient, including products whose raw expansion cancels.
   [BooleanPCMultiply](PvsNP/BooleanPCMultiply.lean) derives a
   multiplication by a bounded-degree polynomial from individual
   variable multiplications and addition. The degree of the
   source row is distinct from the degree of its earlier proof.
4. [BooleanPCMerge](PvsNP/BooleanPCMerge.lean) proves the asymmetric
   merge. Suppose all inputs have degree ≤d. A zero-branch
   refutation at degree d gives a derived (1+x_i) at degree d+1.
   For every original input p, the identity in the Boolean
   quotient is

       p|x_i=1 = p + (1+x_i)(p|x_i=0 + p|x_i=1).

   The correction factor is of degree at most d, so this identity
   derives the one-branch inputs at degree d+1. A refutation of
   that branch at degree d+1 can now be replayed at the same cap.
   Thus only the zero branch consumes an additional degree layer.

The proof follows the asymmetric size-degree approach in [Impagliazzo,
Pudlák and Sgall, Lower Bounds for the Polynomial Calculus and the
Gröbner Basis Algorithm (ECCC 1997, §5)](https://eccc.weizmann.ac.il/report/1997/042/download/).
The results here are proved in the specific normalized square-free
F₂ calculus, not imported as an external theorem.

## Counting stored monomials

[BooleanPCChronological](PvsNP/BooleanPCChronological.lean) models
a stored list of normal rows with dependencies on earlier rows.
The actual numbered replay maps to this relation. The
[trace restriction theorem](PvsNP/BooleanPCTraceRestriction.lean)
transforms each row once, retains the previous dependencies, and
preserves the constant-one conclusion.

For a threshold k, let S be the number of monomial occurrences of
degree at least k across the stored trace. For variable i let I_i
be the number of those occurrences containing i.
[BooleanPCTraceSize](PvsNP/BooleanPCTraceSize.lean) proves

    S(restriction i=true) <= S
    S(restriction i=false) + I_i <= S.

Normalization cannot introduce a high support with no high
preimage; its output supports are distinct. The latter inequality
uses the fact that the zero restriction deletes every monomial
containing i. These are bounds on stored occurrences, not the
size of an unfolded proof tree.

[BooleanPCTraceIncidence](PvsNP/BooleanPCTraceIncidence.lean)
double-counts the incidences to prove sum_i I_i >= kS. When kS>0,
some i<n satisfies nI_i>=kS. Both restrictions strictly reduce
the number of variables occurring in high monomials.

## Integer resource invariant

[BooleanPCSizeDegree](PvsNP/BooleanPCSizeDegree.lean) proves the
following implication, with b+1≤n and premises of degree at most b:

    S * (n-(b+1))^t < n^t  ==>  a refutation at degree <= b+t,

where S counts monomials of degree at least b+1. If S=0, every
stored row already obeys the cap b. Otherwise the integer
incidence inequality yields nS_0 <= (n-(b+1))S, so the zero
branch satisfies the invariant with t-1. The one branch satisfies
it at t. Induction is on the number of remaining high-support
variables, which strictly decreases in both branches. Asymmetric
merging proves the final degree bound. No logarithms, continuous
probability or assumed size-degree inequality enter the proof.

For any positive L with L(b+1)≥n, the first two terms of the
natural-number binomial expansion give

    2*(n-(b+1))^L <= n^L.

Consequently sparseSize < 2^q implies the resource invariant for
t=Lq and hence a refutation of degree at most b+Lq. The chosen
b(n), q(n) and L give b+Lq < floor(n/(4C)), contradicting the
earlier certified linear degree barrier. This proves the stated
sparse lower bound for the original checker.

## Scope and reproduction

The result excludes polynomial sparse monomial-size refutations
for this particular proof format. It does **not** exclude
polynomial-size proofs in stronger proof systems, compressed
symbolic representations that do not expand monomials, or
arbitrary polynomial-time SAT algorithms. It therefore does
not resolve P versus NP.

Run:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/BooleanPCSparseBarrier.lean
```

The regression tests instantiate the quantified theorem without
enumerating its enormous formula, derive an actual asymmetric
merge on opposed unit inputs, and replay implication-cycle
certificates while checking the restriction and incidence
inequalities against the stored rows.
