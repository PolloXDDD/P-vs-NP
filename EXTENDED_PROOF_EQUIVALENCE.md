# Polynomial-size equivalence of the actual encoded extended proof systems

**Follow-up:** the [actual polynomial-transition verifier and conditional complexity-class implication](EXTENDED_TRACE_MACHINE.md) are now formalized.

The [complete reverse replay](RESOLUTION_FULL_REPLAY.md) constructed
an actual numbered resolution refutation of the declared extension.
It still charged the intermediate source clause expansions. This
development closes that gap, counts every reference in the actual
certificate format, and establishes a two-way polynomial-size
simulation on width-three CNFs.

## Uniform input and replay bounds

For a non-tautological clause, the preceding
clause_tail_reduced_length theorem bounds every suffix by the
number of terms in the full reduced row. The genuinely
tautological case has an empty reduced row and needs only
the single constant-zero gate.

clause_cost_bound is a generic induction over clause tails.
Its base and step costs are abstract natural numbers so the
proof does not expand the potentially enormous fixed local
resolution proof bounds. Specializing it to each actual
cost establishes clause_row_uniform_gate and
clause_row_uniform_proof. The per-literal uniform step bounds
charge the actual old and new reduced rows, not the number
of states in the truth table.

For maximum accepted row length R and maximum clause length K,
the allocation of any accepted input row now costs at most

    clauseUniformGate(n,R,K) =
      1 + 2K + n + 3 + clauseStepUniformGate(n,R)*K
    clauseUniformProof(n,R,K) =
      5K + localSteps(6,3) + 2 localSteps(2,2)
         + clauseStepUniformProof(n,R)*K + localSteps(3,2).

allocated_clause_input_uniform uses the constant-zero shortcut
for a tautology rather than expanding a hidden exponential suffix.
For any other clause the actual input constructor is the same
checked proof as before. The accepted input row's size, not the
size of every possible input polynomial, controls this bound.

simulate_full_replay_uniform uses the actual successful source
replay to find the new row and every earlier row in the final
chronological row table. It preserves the source CNF and the
ordered conservative extension. Starting from an empty row
table, full_resolution_refutation_uniform returns a checked
numbered run ending in a database containing the literal empty
clause. For k source instructions it bounds the extension gates
by

    G = k*(clauseUniformGate(n,R,K) + derivedGateCost(n,R))

and numbered resolution instructions by

    S = k*(clauseUniformProof(n,R,K) + derivedProofCost(n,R))
          + localSteps(6,3) + 1.

No exponential clause expansion is charged beyond the actual
accepted source rows in these structural bounds.

## Actual target certificate bits

The extended-resolution word uses the existing unary-delimited
format: one header giving the gate count, four fields for every
gate record, and three fields for every numbered resolution step.
resolution_step_weight proves that an actual step references
earlier rows and an in-range pivot. resolution_fields_weight
iterates that fact through the actual checked run. This is not
a bound on a fictitious integer or unverified instruction count.

For original ambient width N, clause count F, G gates and S steps,
resolution_certificate_code_bound proves the concrete bit bound

    resolutionWordCost(N,F,G,S) =
      1 + G*(2*(N+G)+22) + S*(N+G+2*(F+4G+S)+3).

Here the gate widths, clause counts, pivots and parent references
all have proved bounds. The returned word is accepted by the
actual ExtendedResolution.verifyWord. Its verifier uses the
existing fixed-width resolution masks, not arbitrary semantic
premises or an unbounded SAT oracle.

The target's initial width N is fixed to the actual original
CNF word length. For a source that uses an arbitrary ambient
width n, full_resolution_word_uniform declares n fresh
constant padding gates at N, then starts the new extension at
N+n. This preserves the original coordinates and adapts the
source row width to the target's verifier without adding
arbitrary premises. In particular source widths smaller or
larger than N are both covered.

## A single polynomial Bound in explicit source bits

ResolutionCostPolynomial introduces a polynomial majorant
calculus for the six measured size parameters, using the
project's actual Bound type c(s+1)^d. The cost closure proofs
cover fixed constants, projections, addition, multiplication
and fixed powers. Each concrete allocation and proof cost
is shown to be polynomial by composition. Fixed local proof
bounds are treated as natural-number constants without
evaluating them to gigantic numerals. full_transport_polynomial
provides one unconditional polynomial bound.

ResolutionExplicitSimulation then binds all six parameters
to the sum of the original formula word length and the actual
explicit numbered source row word length (rowsCode). Every
row's term count is bounded by that word. The source ambient
width is bounded by the stored constant-one row, and the
number of instructions is bounded by the row delimiters
using replay_length_exact. The original clause lengths and
clause count are bounded by the actual input bits.

The theorem explicit_numbered_reverse_simulation is the
result: there exists a single polynomial Bound b such that
for every accepted numbered polynomial-calculus refutation,
its actual replay rows give an accepted extended-resolution
word of length at most

    b.atSize(|formulaCode(f)| + |rowsCode(rows)|).

This statement uses explicit row bits. It does not equate the
size of a compressed arithmetic instruction sequence with the
size of its expanded rows.

## The genuinely compressed degree-three extended certificates

ExtendedPCReverse proves a stronger result for the existing
degree-three extended polynomial-calculus certificate.
The source's own gate declarations are retained at their
original indices, and all additional gates are appended.
The actual degree cap bounds each reduced row's term count
by (n+1)^3; unlike an unrestricted source degree, this is
polynomial in the source word length.

The source decoder's actual fields are counted:
1+5*records.length+4*steps.length <= source word length.
The source input formula (including gate constraints) has
maximum clause length bounded by N+3. Combining the exact
uniform bounds gives the theorem reverse_degree_three_word:
there is a single polynomial Bound on the accepted target
word in |formulaCode(f)|+|source word|. This reverse direction
does not require an original clause width restriction.

ExtendedProofEquivalence packages the previous
simulate_resolution_word result as forward_degree_three_word
with a single polynomial Bound. That forward theorem does
require original clauses of width at most three. In particular,
for width-three CNFs the two encoded proof systems now
polynomially simulate one another in proof size.

The theorem width_three_polynomial_bounded_iff states:

    WidthThreePolynomialBounded ExtendedResolution.verifyWord
      iff
    WidthThreePolynomialBounded ExtendedPC.verifyWord.

The predicate quantifies over all unsatisfiable width-three
CNFs and asks for an accepted word bounded by a fixed
polynomial in the original formula word length. The
proof transports that conditional bound in each direction,
with explicit polynomial composition. It does not establish
that either system has polynomially bounded proofs.

Importantly, the earlier exponential lower bound on explicit
polynomial-calculus proofs without new extension axioms
does not transfer to these stronger extended systems.
Neither P=NP nor P≠NP follows.

## Local regression evidence and limits

The new test checks an actual degree-three source certificate
that uses a fresh identity wire and both of its gate clauses.
It derives y and 1+y via the two multiplier signs, then adds
them to obtain constant one: one extension gate, nine accepted
source instructions, 107 source certificate bits and 201
explicit row bits. The general reverse theorem is instantiated
with this source and the original formula.

The general explicit-row theorem is also instantiated at
source ambient widths 1 and 13; the target width is fixed by
the original CNF word. A tautological source input with five
variables gives an actual empty reduced input row. Both
directions and conditional equivalence are kernel-checked.
Malformed words, a self-referencing extension and an invalid
input index are rejected. The larger existential target
proof witnesses are not extracted and executed in these tests.

These are proof-size results; they do not yet establish a
polynomial-time translation program or a verified machine
transition clock for the encoded extended checker. The next
step is to connect the actual mask-based checker to a
polynomial-time verifier in the original machine model,
and state the exact conditional complexity-class implications.
