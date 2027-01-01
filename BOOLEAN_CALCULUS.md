# Dynamic Boolean polynomial calculus

This round separates a **dynamic derivation** from the previous static
degree relaxation ([BOOLEAN_DEGREE.md](BOOLEAN_DEGREE.md)). Both work over
the Boolean quotient with coefficients in F₂. A dynamic certificate can
reuse derived rows, not merely multiply input rows independently.

## Verified replay

* [BooleanCalculus.lean](PvsNP/BooleanCalculus.lean) defines instructions
  for input, addition of prior rows, and multiplication of a prior row
  by a literal falsity factor. The checker independently reconstructs
  all polynomials; it rejects forward references, invalid variable
  indices, wide input scopes before expansion, and normalized rows
  exceeding the degree cap. Reduction consolidates identical support
  masks, removes even coefficients, and replaces odd coefficients by
  one. Multiplication uses square-free support union.
* The cap applies to each reduced row (not to a transient unreduced
  expression). Multiplication by a literal factor can create supports
  of degree at most one above the parent's degree before cancellation.
  Each accepted row evaluates to zero modulo two on any satisfying
  assignment. A checked constant-one row implies UNSAT without extra
  axioms. This is a certificate checker, not a complete degree-bounded
  proof search.
* [BooleanCalculusIdentity.lean](PvsNP/BooleanCalculusIdentity.lean)
  proves via Boolean slicing that vanishing mod two on every Boolean
  assignment forces every square-free coefficient to be even.
  Equivalence therefore transfers degree bounds to reduced rows,
  independently of their monomial ordering.

## Reuse breaks the static chain obstruction

For literal truth bits A, B, C, a clause encoding A → B has falsity
polynomial A(1−B). If we have already derived A → B and B → C, then

    A(1−B)(1−C) + AB(1−C) = A(1−C).

The two products have degree at most three, and the result has degree
at most two. [BooleanCalculusCompose.lean](PvsNP/BooleanCalculusCompose.lean)
proves this for arbitrary signs, variable coincidences and valid
representations of the two parents. It does not assume that the
parents are original clauses.

[BooleanCalculusReplay.lean](PvsNP/BooleanCalculusReplay.lean) connects
this algebraic invariant to the numbered checker. The theorem
`path_replay` proves three accepted new lines per additional edge on
an arbitrarily long implication path. The theorem
`opposing_paths_certificate` proves an accepted constant-one proof
for paired opposing paths supplied with a checked initial prefix,
using precisely three lines per remaining edge plus one final
addition. The original CNF is checked for index bounds.
The executable synthetic chain generator has exactly 8k+3 instructions
for 2k+1 variables (k≥1). Its outputs were tested through k=256.

| Variables | Clauses | Dynamic proof lines | Maximum terms per row |
| ---: | ---: | ---: | ---: |
| 5 | 6 | 19 | 8 |
| 9 | 10 | 35 | 8 |
| 33 | 34 | 131 | 8 |
| 129 | 130 | 515 | 8 |
| 513 | 514 | 2051 | 8 |

On the 9-variable chain the previous static degree-three system has
no refutation, whereas the dynamic checker accepts its 35-line
degree-three proof. This is a strict comparison of the implemented
proof formats, not a new lower bound for all degree-three derivations.

[BooleanCalculusBounds.lean](PvsNP/BooleanCalculusBounds.lean) proves
that every admitted row has at most (n+1)^d monomials, that replay
produces exactly one row per instruction, and that the total retained
term count from an empty prefix is bounded by
m(n+1)^d for m instructions. These are structural bounds; they do
not establish a transition bound for the original Turing-machine
model.

## Reproduction

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/BooleanCalculus.lean

The regression test checks chain proofs across ten sizes, the static
comparison, malformed references, degree guards, variable bounds, and
empty formula/clause behavior. A local 513-variable replay and the
additional row-statistics replay took roughly eight seconds, which
is an observation, not an asymptotic running-time proof.

## Remaining problem

The existence of short degree-three certificates for opposing
implication paths does not extend to arbitrary CNF. The next
mathematical question is how to compute the exact bounded-degree
linear closure efficiently. Testing multiples only on individual
basis rows can miss combinations whose high-degree terms cancel;
an exact closure must account for the kernel of the overflow
projection. Unrestricted degree and proof search remain unresolved.
P vs NP is open.
