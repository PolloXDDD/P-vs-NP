# Actual extended-resolution proof transport across clause width

The width-three certificate construction in [WIDTH_THREE_TRACE.md](WIDTH_THREE_TRACE.md)
compares satisfiability and gives a concrete polynomial-transition
verifier. This round additionally transfers **actual numbered proof
words** back to the original CNF. It does not assume a general
polynomial bound for these words.

## Positive guard derivation

[WidthThreeProof.lean](PvsNP/WidthThreeProof.lean) uses the existing
rectangular OR accumulators, including their exact gate truth tables.
For an accumulator a, the guarded suffix is (a OR remaining literals).
The original clause covers the initial guard by subsumption. No
initial true pin is introduced as an axiom.

An active slot with literal l and output z=a+1 has two checked
implications: NOT a OR z and NOT l OR z. Each follows from two
actual truth-table rows by one resolution. The previous guard is
moved to z, and the active literal is consumed by ordinary resolution.
If an opposite-sign duplicate occurs in the suffix, the second
implication already covers the desired target. Same-sign duplicates
may disappear together. An inactive slot has an actual identity
row for the first implication and requires at most one resolution.

`block_pin` derives a subclause of the final positive unit with at most
four numbered steps per slot. Empty clauses, repeated literals and
tautologies are included. `rows_covered` shows that from the actual
original rows plus the allocated circuit definitions, a checked
derivation covers the entire width reduction, including all its
padded definitions and final units. For m rows with q slots each it
uses at most 4qm resolution steps. Coverage is not a weakening rule:
each covered clause has a real earlier subclause in the database.

## Proof-word replay

[WidthThreeTransport.lean](PvsNP/WidthThreeTransport.lean) fixes N to
the original encoded formula length and M to the encoded reduced
formula length. The actual rectangular allocation uses (N+1)m
gates. For a nonempty formula, its last positive unit occurs in the
reduction, so the final allocated index is less than M. Thus constant
padding up to M is legal, allowing the source proof's original
extension records to be retained at exactly their original indices.
The empty formula is satisfiable and cannot have an accepted
source refutation.

The preceding checked derivation covers the source formula, and the
source extension definitions are present verbatim. The existing
`run_covered` theorem replays the chronological source resolution
steps using genuine earlier subclauses; if a pivot is absent, a stronger
parent already covers the resolvent. Covering the empty clause forces
the empty clause itself to be present.

For each accepted source word w, `transport_word_structural` proves
existence of an accepted extended-resolution target word on the
original formula, with the explicit encoded upper bound

    resolutionWordCost N m (M + |w|) (4*N*m + |w|)

where the cost charges the actual unary gate records and numbered
references. No oracle, unsound premise or artificial pin is used.

## Polynomial boundedness equivalence

[WidthThreeEquivalence.lean](PvsNP/WidthThreeEquivalence.lean)
establishes one polynomial Bound for the transported bit length in
N+|w|, using the earlier polynomial upper bound for M. Consequently:

* `arbitrary_width_three_bounded_iff`: the actual extended-resolution
  word system is polynomially bounded on arbitrary CNFs iff it is
  polynomially bounded on width-at-most-three CNFs.
* `arbitrary_extended_degree_three_bounded_iff`: the same unrestricted
  extended-resolution boundedness property is equivalent to the
  existing actual degree-three extended polynomial-calculus word
  system being polynomially bounded on width-at-most-three CNFs.

Both directions quantify over unsatisfiable formulas, actual
checker-accepted binary words, and a single polynomial size bound.
These are proof-size equivalences, not new algorithms for finding
proofs. The construction is a verified existence theorem, not a
standalone extracted proof-transformation machine.

## Validation

Lean 4.34.1: full 664-job build; strict axiom audit passed for 14,643
theorem declarations. New modules and regression check use warnings
as errors. [WidthThreeProof tests](tests/WidthThreeProof.lean) check
six slot shapes, two explicit three-step guard derivations (both
literal signs), and rejection of an invalid forward reference. The
canonical reduction of opposite units has an explicitly accepted
23-step, 3,801-bit source proof. The reduced empty clause has a
31-bit accepted source proof, and the structural transport theorem
is instantiated on it. Prior width-three trace, extended-proof
equivalence and clause-input regression tests passed.

## Open boundary

Neither polynomial boundedness premise has been established.
The earlier conditional implication to NP=coNP remains conditional,
and the unrestricted question P versus NP remains open. In
particular, the lower bound for the original extension-free
polynomial calculus does not transfer through these richer proof
systems without an additional extension-elimination argument.
