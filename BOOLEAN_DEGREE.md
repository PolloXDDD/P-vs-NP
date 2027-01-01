# A complete degree hierarchy of Boolean-quotient linear refutations

The previous affine-only controller returned UNKNOWN for a contradiction
consisting of two implication chains. This round extends the verified
provenance-tracked Gaussian machinery to nonlinear Boolean polynomials.
It constructs an exact, adaptive SAT decision method and witness extractor,
but its unrestricted worst-case resource use can be exponential.
There is no proof of P = NP or P ≠ NP.

## From ordinary CNF to a linear relaxation

Work in the Boolean quotient over F₂, with x_i² = x_i. A square-free
monomial is represented by an n-bit support s. Its actual value at a Boolean
assignment a is one exactly when every variable of s is true in a.

For degree d, `BooleanDegreeBasis.basis n d` directly enumerates all
supports of length n and Hamming weight at most d, without first enumerating
the 2^n supports. Lean proves exact membership, no duplicates, and the bound

    B(n,d) ≤ (n+1)^d.

The existing integer clause falsity polynomial P_C is zero on assignments
satisfying clause C and one on assignments falsifying it. We retain the
integer coefficients in the normalized representation and reduce coefficients
modulo two when constructing the matrix. The proof uses exact integer
identities rather than treating arbitrary integer evaluation as Boolean
quotient evaluation.

For each clause C whose distinct variable scope fits d, and each basis
monomial M, form the normalized product M P_C. Retain it only if every
nonzero integer coefficient has a support in the degree-d basis. The
constant monomial is forced to one, and every retained product is forced
to zero. These are linear equations in the formal monomial values.

An arbitrary solution of this linear system need not be an actual Boolean
assignment: the higher monomial coordinates need not equal products of
the singleton coordinates. However, every genuine SAT assignment lifts to
a linear model. Therefore an inconsistent matrix is a sound UNSAT result.

The dual generator from the preceding round selects a set of matrix rows
whose coefficient vectors cancel and whose right-hand sides XOR to one.
`verify n d f mask` reconstructs the matrix from the actual input CNF,
checks its variable bound, and checks the provenance mask independently of
elimination. Its acceptance proves UNSAT for every ordinary CNF. Absence
of a refutation at a degree below n is not a SAT result.

## Exact full-degree completeness

`BooleanDegreeLinear` defines a generalized linear evaluation functional
for arbitrary values of the formal monomial variables. Coefficient
consolidation, addition, subtraction and scalar multiplication are exact
under this functional, even when the formal values do not come from an
assignment. The coefficient rows paired with a formal monomial word compute
its evaluation modulo two.

At d=n, all square-free monomials are present. Every monomial multiple of
every original clause falsity polynomial is in the matrix, since clauses
of an n-variable bounded CNF have at most n distinct variables. Consequently
if a formal linear model existed, every such product would evaluate to zero
modulo two.

For an UNSAT formula, an earlier Lean theorem already verifies the
integer Boolean-quotient telescoping certificate: the sum of clause
falsity polynomials multiplied by the conjunctions of their later clauses
equals the constant one, coefficient by coefficient after normalization.
Under any formal monomial functional, the same identity is preserved.
Every summand is a linear combination of the matrix's monomial multiples,
so each is zero modulo two, while the constant one is forced to one.
This contradiction establishes completeness, without extracting a Boolean
assignment from the formal model or dividing by a possibly even coefficient.

Thus `full_generate`, `full_verifier_iff` and `full_sat` prove the exact
full-degree decision/certificate equivalence. The generator is executable,
not an assumed proof search oracle.

## Monotone adaptive degree and witnesses

`model_restrict` proves every higher-degree model restricts to a
lower-degree model. Consequently `monotone_refutation` proves that
inconsistency persists at higher degrees. `firstRefutation` returns
the least successful degree at or below a supplied cap; its result is
checked and its minimality is proved.

`adaptiveSAT` tries degrees from zero to the actual maximum variable
index plus one. Full-degree completeness makes its answer exact.
`solveCNF` connects the resulting decision function through the canonical
CNF decoder to the previously verified query-based self-reduction, obtaining
an original CNF witness when SAT, or none exactly when UNSAT. The number of
decision queries is at most the earlier assignmentBound+1, not a polynomial
bound on the cost of those queries.

## Explicit limits

The bounded-degree basis contains at most (n+1)^d columns;
`full_basis_count` proves exactly 2^n columns at full degree.
The matrix
has at most 1+|f|(n+1)^d rows, and an emitted provenance mask has at most
that many bits. The number of Gaussian row additions is bounded by their
product. These are structural resource bounds, not a full original-machine
transition-count theorem.

The distinct-scope guard is applied before expanding a clause. Each
normalized intermediate suffix of an admitted clause has supports within
its original scope, and at most (n+1)^d terms; monomial multiplication
cannot increase that term count. This prevents merely filtering the
entire exponential monomial cube after construction when d is fixed.
These term-count theorems do not supply all coefficient-bit and execution
cost bounds needed for a machine-level complexity result.

Two concrete obstructions are verified:

* The earlier five-variable chain contradiction has a **formal degree-two
  model** with 16 coordinates, but a verified degree-three refutation
  using 26 coordinates and a 115-bit row-selection mask with ten selected
  rows. The model and certificate are checked by ordinary kernel reduction
  in Lean. This is an actual separation of the implemented degree levels.
* For the wide positive clause opposed by n negative unit clauses,
  `wide_first_full` proves that the first successful degree is exactly n.
  At lower degrees the wide clause is excluded before expansion, leaving the
  consistent negative units. This is a limitation of the guarded static
  matrix format, not a lower bound for all algebraic proof systems.

The methodology is related to established Nullstellensatz and polynomial
calculus proof systems. See [Beame et al., Lower Bounds on Hilbert's
Nullstellensatz and Propositional Proofs](https://homes.cs.washington.edu/~beame/papers/focsstell.pdf)
and [Clegg, Edmonds, Impagliazzo, Using the Gröbner Basis Algorithm to Find
Proofs of Unsatisfiability](https://www.cse.yorku.ca/~jeff/research/proof_systems/grobner.pdf).
This round does not claim a new general proof-complexity bound; it integrates
a static degree hierarchy with the repository's independently checked
Gaussian provenance and formal SAT semantics. In particular, static
monomial multiples of the initial polynomials are not the same as all
bounded-degree dynamic polynomial calculus derivations.

## Reproduce

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/BooleanDegree.lean

The tests cover all subsets of the canonical 0-, 1- and 2-variable
clauses plus 140 small random CNFs, concrete original-CNF witness extraction,
the degree separation, larger implication chains, wide clauses, a
large low-degree basis, duplicate literals and rejected malformed masks.
All 662 exact cases agreed with exhaustive search (158 SAT, 504 UNSAT),
with monotone refutation results at every tested degree. 60 original
witness/decision checks passed. The 7-variable chain first refuted at degree
3 (64 monomials, 273 mask bits, 13 selected), and the 9-variable chain first
refuted at degree 4 (256 monomials, 1,511 mask bits, 23 selected). The
128-variable degree-two basis contains 8,257 monomials; a clause of 1,000
repeated copies of one literal normalized to two terms. These are concrete
regression results, not asymptotic runtime measurements.
