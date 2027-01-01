# No polynomial bound on explicit polynomial-calculus proof rows

The earlier exponential sparse-size result measured the ambient
number of variables. This development removes two possible
loopholes:

- a refutation may choose any ambient dimension, including unused
  auxiliary coordinates;
- the complexity parameter is now the **actual input bit length**
  of the repository's canonical unary-return CNF encoding.

The result still concerns explicit normal polynomial-calculus
rows. It is not a lower bound for every proof system, a lower bound
on compressed instruction count, or a resolution of P versus NP.

## Ambient-dimension transport

[BooleanPCResize](PvsNP/BooleanPCResize.lean) defines a map on
Boolean support masks by retaining the common prefix, padding
missing coordinates with zero, and setting removed coordinates to
zero. A monomial containing a removed coordinate is deleted.
Normalization then merges coefficients and removes cancellations.

For every polynomial p whose supports have length m and every
assignment a of length n,

    eval_F2(a, resizePoly(n,p))
       = eval_F2(resizeMask(m,a),p).

The resized normalized row has no more monomial occurrences than
the original. The proof uses distinct output support keys and
their preimages, not an estimate on the number of cancellations.

[BooleanPCResizeTrace](PvsNP/BooleanPCResizeTrace.lean) maps an
entire chronological proof row-for-row. A clause input has the
same Boolean semantics if all its variables are present at both
widths. Addition and in-range multiplication commute with the
map; a multiplier outside the target dimension becomes zero
or the identity. The constant-one conclusion is preserved exactly.

In particular, [width_three_trace_barrier](PvsNP/BooleanPCEncodedSize.lean)
extends the exponential sparse bound to any ambient dimension m
and any degree cap d, as long as all input variable indices are
within m. The proof transports the refutation to the dimension
of the hard CNF, without increasing its sparse size. It excludes
only additional *unconstrained* ambient coordinates, not extension
axioms that define genuinely new variables.

## Actual canonical input size

The formula is encoded directly by [formulaCode](PvsNP/CNF.lean),
with no renaming or change of clauses. Each literal at index i
uses 2i+4 bits, and each clause ends with one delimiter. If the
formula has 6n clauses of three literal occurrences, all indices
less than n, the verified length bound is

    literalCount(f) = 18n
    length(formulaCode(f)) + 1 <= 80(n+1)^2.

The canonical-language theorem supplies
`¬ LanguageOfCNF (formulaCode f)` for each unsatisfiable hard
formula.

Put L=8(32·768)^4 as before. At n=L(Lq+1), every refutation has
at least 2^q monomial occurrences, regardless of ambient width.
Set q=2^t. With elementary integer power estimates,

    length(formulaCode(f)) + 1 <= 2^(4L+11+2t).

For any proposed polynomial coefficient c and degree k, the
previous checked affine-vs-exponential lemma gives a t with

    2kt + c + (4L+11)k < 2^t.

Consequently the proposed size c(length+1)^k is strictly below
2^q. This is a quantified theorem, not just asymptotic intuition.

The declarations `explicit_sparse_no_polynomial` and
`numbered_sparse_no_polynomial` state this for chronological
traces and the original numbered checker, respectively.

## Explicit binary row data

[BooleanPCExplicitRows](PvsNP/BooleanPCExplicitRows.lean) serializes
normal rows as a start bit 1 before each monomial's full support
mask, followed by a row delimiter 0. Coefficients are one by
normalization. With fixed width m the row data length is exactly

    (m+1) * sparseSize(rows) + numberOfRows.

The result `explicit_trace_complete` proves that every
unsatisfiable CNF has a refuting trace (by the earlier complete
exporter). The theorem `not_explicit_polynomial_bounded` proves
that no single polynomial in the actual CNF bit length bounds
these explicit row data for all unsatisfiable CNFs. The numbered
version holds even before adding the bits for the proof references.

This is a proof-size statement for the explicitly expanded
normal rows. We do not assert that the header and proof rules
have been encoded or that a full explicit proof verifier has
a certified Turing-machine clock in this format.

## Why the compressed step count is different

[BooleanPCCompressedGap](PvsNP/BooleanPCCompressedGap.lean) provides
an instructive distinction. A wide positive clause and an empty
clause are loaded with only two numbered input instructions.
The second is already the constant-one contradiction, so the
actual checker accepts. The first row is

    (1+x_0)(1+x_1)...(1+x_(n-1)),

whose square-free F₂ expansion has exactly 2^n monomials.
The coefficient proof uses finite Boolean Möbius inversion and
shows all support coefficients are odd. Thus the two-instruction
replay has exactly 2^n+1 stored monomial occurrences.

The theorem `compressed_gap_no_polynomial_replay` shows such
materialized replay size can exceed any polynomial of the actual
input length with the same two-instruction list. This is **not**
a minimum proof size statement for that easy formula; it proves
that counting only instructions cannot bound the actual explicit
replay expansion. It is also not itself a formal machine-time
lower bound.

This distinction matters: a succinct program for a very large
polynomial row may be short without making the current verification
algorithm polynomial in that compressed representation. Conversely,
the lower bound on expanded row bits does not exclude polynomial
compressed proofs or a different, polynomial-time verifier.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/BooleanPCEncodedSize.lean
```

The regression checks 3,969 mask identities, 378 polynomial
evaluation identities, 28 trace-transport and explicit-length
checks, and nine accepted two-instruction replay examples.
It also instantiates the quantified no-polynomial-bound theorem
without enumerating an astronomical hard formula.
