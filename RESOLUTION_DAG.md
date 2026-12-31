# Checked factored refutations and a sharp representation gap

The [previous sparse refutation result](BOOLEAN_REFUTATION.md) proves
that an elementary UNSAT formula requires exactly 2^n multiplier
monomials in an integer Boolean-quotient identity. We now verify an
alternative proof representation that avoids this particular
expansion. This is not a general polynomial-time SAT algorithm.

## 1. A complete numbered resolution checker

[ResolutionProof](PvsNP/ResolutionProof.lean) stores the original
clauses at indices 0 through m-1. Each instruction consists of a
pivot variable, a positive-parent index, and a negative-parent
index. Both parents must exist at that point and have the appropriate
pivot sign and no opposite pivot sign. The checker strips **all**
occurrences of the pivot from each parent, concatenates the
remaining literals, and appends the resolvent. Invalid references,
invalid pivots and invalid signs reject. Every step must be valid,
even after an empty clause has appeared. A successful final database
must contain the empty clause.

Lean verifies exact database length growth, preservation of earlier
clauses, and preservation of every satisfying assignment. No SAT
oracle is used. [ResolutionComplete](PvsNP/ResolutionComplete.lean)
uses the exact [variable-elimination theorem](PROJECTION.md) to prove

    (exists proof, verify f proof = true) <-> not Satisfiable f.

The completeness argument first derives all clauses in the
eliminated formula, then compiles derivations to numbered references.
Eliminating every index in the concrete formula code leaves no
literals, so an unsatisfiable result must contain an empty clause.

[ResolutionGenerate](PvsNP/ResolutionGenerate.lean) provides an
**executable complete generator**, not just an existence proof.
It keeps the active projected formula separate from the database
of justified clauses. A positive/negative elimination pair gets
real earlier indices by searching the database. Lean verifies the
exact appended resolvent list for every batch, and proves that the
database contains the projected formula at each stage. The result
`generated_iff_unsat` states that generation returns a certificate
exactly for UNSAT, and `generate_word_sound` proves that every
returned word passes the independent checker.

This generator can use exponential time and space; no polynomial
proof-search or proof-size bound for arbitrary CNFs is asserted.

## 2. Algebraic identities without coefficient expansion

Let F_C(a) be the indicator that clause C is false at assignment a.
For parents P = x OR A, N = (NOT x) OR B, the resolvent R = A OR B
satisfies the exact identity

    F_R = F_P * F_B + F_N * F_A.

Indeed, F_P = (1-x)F_A and F_N = xF_B, so the two products sum
to F_A F_B. [ResolutionAlgebra](PvsNP/ResolutionAlgebra.lean) proves
the identity for every assignment, including repeated pivots, and
proves equality in the integer Boolean quotient using the existing
normal-form theorem. No normal-form expansion is needed to check a
local resolution inference.

[ResolutionDAG](PvsNP/ResolutionDAG.lean) compiles each checked
instruction into a shared gate containing two earlier references
and the two factored clauses A and B. The gate performs two
multiplications and one addition. Its inputs at original indices
are the original clause falsity values. The evaluator is verified to
give exactly the falsity of every database clause, on every Boolean
assignment. Thus a refutation yields a designated gate or premise
with value 1 on the entire Boolean cube. This is a shared factored
linear combination of the original clause falsity indicators, not an
arbitrary unverified circuit identity.

The validity of the identity follows from each local checked
inference. We never assume that general algebraic circuit identity
testing over the Boolean quotient is efficient.

## 3. Explicit proof words and bounded checking

Reference-only instructions might otherwise hide huge intermediate
clauses due to repeated literals. [ResolutionCapped](PvsNP/ResolutionCapped.lean)
requires a supplied width cap, verifies the initial database, and
rejects any newly appended database that exceeds the cap. Even an
oversized raw resolvent has at most twice the cap before rejection.
Completeness is preserved by choosing the maximum width of a
successful finite derivation.

[ResolutionCode](PvsNP/ResolutionCode.lean) charges the actual
certificate bits. Integers are encoded in unary as n true bits
followed by false; the word contains the cap followed by triples
(pivot, positive reference, negative reference). The parser rejects
unterminated integers and incomplete triples. Roundtrip is proved,
and any decoded word of length W with cap C and s steps satisfies
C+1+3s <= W. The independent verifier `verifyWord` is sound and
complete as a certificate relation.

[ResolutionCost](PvsNP/ResolutionCost.lean) gives conservative
list-traversal charges including both parent scans, sign and strip
scans, appends and full width checks. For initial database length m,
s steps and cap C, the charge is at most

    scanCharge(f) + s*((C+4)*(m+s)+10*C+3) + m+s.

The bound covers rejection after a failed step, not only successful
proofs. [ResolutionCodeBounds](PvsNP/ResolutionCodeBounds.lean)
charges parsing, then replaces C and s by the actual proof-word
length W. [ResolutionDAGBounds](PvsNP/ResolutionDAGBounds.lean)
charges the initial formula using its concrete encoding length N:
the resulting structural bound is

    2*W+1+N + W*((W+4)*(N+W)+10*W+3) + N+W.

The factors in a compiled capped DAG have at most C*s total literal
occurrences. These are structural units, **not yet actual bit-level
Turing transition counts**: the original machine implementation,
integer representation costs and formula parser are separate
obligations. In particular, this is not yet a new formal membership
theorem about coNP or a polynomial proof-size theorem.

## 4. The sharp gap is now constructive in both representations

For the n+1-clause contradiction

    (x_1 OR ... OR x_n) AND (NOT x_1) AND ... AND (NOT x_n),

[ResolutionWide](PvsNP/ResolutionWide.lean) constructs an explicit
n-step proof that resolves the wide clause with one opposite unit
at each step. The exact compiled factors contain n(n-1)/2 literal
occurrences. The proof is verified with width cap n for every n,
including n=0, and its actual unary proof word has length at most

    n+1+n*(3*(2*n+1)+3).

The same theorem compares this with the sharp 2^n lower bound for
**every** checked sparse multiplier certificate. The gap is between
two particular proof representations, not between complexity classes
or between arbitrary deterministic algorithms.

| Variables | Resolution steps | Factor literals | Actual proof bits |
| ---: | ---: | ---: | ---: |
| 8 | 8 | 28 | 181 |
| 32 | 32 | 496 | 2,641 |
| 64 | 64 | 2,016 | 10,401 |
| 128 | 128 | 8,128 | 41,281 |
| 256 | 256 | 32,640 | 164,481 |

At n=256 the sparse representation requires exactly 2^256
multiplier monomials, while the new proof is checked as a factored
DAG without expanding those monomials.

Regression: `lake env lean -DwarningAsError=true --run tests/ResolutionProof.lean`.
The generator agrees with explicit truth-table checks on 240 random
formulas (94 SAT, 146 UNSAT) plus four fixed cases, generates 268
resolution steps and passes 1,560 pointwise DAG comparisons.
Malformed bit words, invalid references, wrong signs, absent pivots
and an insufficient cap are rejected. Tested wide instances include
0, 1, 2, 4, 8, 16, 32, 64, 128 and 256 variables. The last instance
has an instrumented structural charge of 6,580,485.

## Next questions

The local rule permits a compact proof of this particular formula;
it does not guarantee short proofs of arbitrary contradictions.
Investigate normalized clauses, proof systems with extension
variables, explicit encoded-machine verification, and what prevents
universal short **and efficiently constructible** refutations.
P versus NP remains open.
