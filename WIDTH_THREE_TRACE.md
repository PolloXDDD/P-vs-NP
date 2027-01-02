# Width-three proof certificates for arbitrary CNFs

The prior [actual extended-resolution verifier](EXTENDED_TRACE_MACHINE.md)
proved that polynomially bounded extended resolution on **all** CNFs
would imply NP=coNP. The earlier polynomial-size equivalence with
the degree-three extended polynomial calculus applies to width-three
clauses. This development closes that width-reduction gap.

All results concern formal proof verification and proof size, not
an algorithm for finding satisfying assignments or refutations.

## Exact OR accumulator for each clause

WidthThreeSlots reads the existing rectangular literal-slot
representation. Every slot is either an actual literal or inactive.
Filtering inactive slots reconstructs precisely the original clause
list, including the order and repetition of literals.

For q slots in clause j and original coordinate width N, use a
fresh block starting at

    a = N + (q+1)j.

The first gate at a is constant false. At output a+k+1 the kth
slot gate computes the OR of the previous accumulator and the
truth value of the actual literal (positive or negative). An
inactive slot applies the identity to the previous accumulator.
Thus the block allocates exactly q+1 gates, regardless of how many
slots are active. Each gate has the four actual padded truth-table
clauses from ExtendedTracePadding. A final unit requires the last
accumulator to be true.

The reduced formula contains only these gate definitions and one
final unit per original clause. It does **not** retain the original
wide clauses. Every resulting clause has width at most three.
The actual gate order is well formed when the original literal
indices lie below N.

The model theorem proves, by induction through the genuine gate
rows, that the block output equals the Boolean disjunction of its
represented literal slots. A model of the reduced formula hence
projects to a model of the original formula. Conversely, the
actual ordered CircuitCNF.run extends every original satisfying
assignment to all gate definitions and final units. The theorem
transformed_sat establishes equisatisfiability; repetitions,
tautologies, inactive slots, empty clauses and the empty formula
are covered. No auxiliary constraint is assumed independently.

## Actual output-size bound

WidthThreeSize proves that for m clauses and q slots per clause,
the transformed formula has exactly

    C = (4(q+1)+1)m

clauses, at most 3C literal occurrences, and every variable index
is below N+(q+1)m. The actual bit-length bound on the canonical
formula word follows from formula_length_le, charging each unary
coordinate rather than treating a large index as free.

For a canonical original formula, choose q=N and m equal to its
clause count, where N is the original formula word length. Both
the original clause lengths and number of clauses are at most N.
With V(N)=N+(N+1)N and C(N)=(4(N+1)+1)N, the new word is bounded by

    widthCap(N) = (2V(N)+4) * 3C(N) + C(N).

This expression has a proved polynomial Bound. The actual
reducedFormula, reduced_formula_sat, reduced_formula_width and
reduced_formula_size theorems specialize the general construction
to a canonical original CNF.

## Static certificate and its polynomial transition clock

WidthThreeTrace defines another static certificate format:

1. Two unary-delimited fields, q and m.
2. Exactly (q+2)qm bits of original rectangular literal slots.
3. An ordinary extended trace certificate of the transformed
   width-three formula.

The verifier checks q equals the actual input word length, m≤q,
the exact literal-slot region size, and equality between the
reconstructed original formula code and the actual input word.
Only then can the genuine extended trace proof of the transformed
formula be accepted. sound_canonical combines that source-code
equality, the semantic width reduction and the prior extended
trace soundness theorem. Changing the original formula or
injecting arbitrary new premises cannot justify acceptance.

encode_verified proves actual roundtrip and acceptance when a
valid extended trace of the reduced formula is supplied. Under a
polynomial bound on accepted width-three extended-resolution
words, width_short_certificates proves a polynomial bound on
these static certificates for every unsatisfiable original CNF.
The source slot overhead is at most

    slotCap(N) = 2N+2+(N+2)N^2,

and the rest is charged by the previously proved extended trace
conversion applied to the reduced formula word and the assumed
short proof word.

WidthThreeBuild constructs the verifier in the already verified
finite-register word language. The actual slot decoder and
literal-code builder are reused. A finite synthetic GateRecord
is constructed per slot, using table 2 for identity, 14 for OR
with the positive literal, and 13 for OR with the negative
literal. slot_record_gate proves the finite record computes the
exact slotGate. The indexed code equalities prove that the two
bounded loops over clause and slot counts print precisely the
semantic reduced formula, with the proved coordinate allocation
and final true units.

The generic width_builder combines the actual header and source
code checks, actual width reduction printer and existing generic
extended trace builder. The verified machine compiler gives
machine m and polynomial transition Bound p with

    m.eval x w (p.atSize (|x|+|w|)) = some (verify x w)

for every input word and every certificate word, including
malformed ones. This is a machine theorem for a certificate
format. It does not assert that the width-reduction algorithm
by itself has been compiled as a standalone deterministic
polynomial-time map on arbitrary encoded inputs.

## Conditional complexity-class result

WidthThreeComplexity composes the already verified Cook–Levin
printer with the generic width-reduction certificate checker in
the same two-input word-program compiler. It charges the actual
printed CNF length, the static clause-slot overhead and the
assumed width-three proof length.

The theorem np_eq_coNP_of_width_three_extended_short proves

    WidthThreePolynomialBounded ExtendedResolution.verifyWord
      -> forall L, InNP L iff InCoNP L.

The established encoded proof-size equivalence then also gives

    WidthThreePolynomialBounded ExtendedPC.verifyWord
      -> forall L, InNP L iff InCoNP L.

Here ExtendedPC is the actual degree-three extended polynomial
calculus word checker. The hypothesis quantifies over all
unsatisfiable width-three formulas and one fixed polynomial
certificate bound. Neither hypothesis is proved. These
implications do not establish a deterministic polynomial-time
SAT algorithm, the converse implication, or either answer
to P vs NP.

## Regression evidence

The local regression checks 48 actual OR block assignments and
64 whole-formula assignment cases, passing repeated literals,
tautologies, inactive slots, an empty clause and an empty
formula. A 51-bit source with a wide clause reduces to 627
clauses, all of width at most three. For the empty source clause,
the actual reduced formula has nine clauses and its explicit
two-step resolution derivation ends in the empty clause. The
nested width trace contains 89,285 bits and its acceptance is
proved using the actual run and encoding theorems, not evaluated
by brute-force reduction of the large list checker.

Three malformed outer headers are rejected. The full machine
clock, the composed verifier and both conditional complexity
theorems are kernel-checked. The large existential compiled
machine and trace witnesses were not executed. The prior
extended trace and proof-size equivalence regressions also pass.

The next proof-size question is whether the width restriction
can be removed directly inside extended resolution itself:
derive each final OR unit from the original wide clause with
a polynomial-size numbered proof, then compose a width-three
refutation while preserving actual gate indices.
