# A polynomial-transition verifier for extended resolution

**Follow-up:** the [verified width-three bridge](WIDTH_THREE_TRACE.md) now establishes the corresponding conditional implication from short proofs restricted to width-three CNFs.

The [proof-size equivalence theorem](EXTENDED_PROOF_EQUIVALENCE.md)
counts actual gate records and numbered references. This development
adds a verifier whose transition clock is proved in the project's
original finite-control Turing-machine model. It also proves the
conditional NP=coNP implication of polynomially bounded extended
resolution. No short-proof hypothesis is asserted unconditionally.

## Four actual clauses per gate

ExtendedTracePadding uses exactly four rows per declared gate.
A constant has its one unit repeated four times; a unary gate has
its two actual truth-table clauses repeated twice; a binary gate
already has four rows. The padded clause list has exactly the same
clause membership as the original gate constraints. It is a
conservative ordered extension, with width at most three and
exactly 4G clauses for G gates.

padded_refutation embeds an actual ordinary numbered run on the
original extension into the padded extension. The genuine
chronological step count is unchanged. Parent references are
remapped by the verified embedding theorem, not copied blindly.

## Static extended certificate

ExtendedTraceLayout uses the following format:

1. Two ordinary unary-delimited header fields: the fixed record
   width q and the number G of gate declarations.
2. Exactly 4qG bits of rectangular gate records. Each field is
   a fixed-width unary number. The fields are arity, left
   reference, right reference and finite truth table.
3. The existing ordinary rectangular Trace certificate, now
   checking the formula including the padded extension clauses.

The outer checker reads the actual input bit length N and checks
each record at its actual fresh wire index N+i. It accepts only
a valid arity, earlier operands, zero unused references and a
bounded truth table. The input to the inner checker is the
original input word followed by the actual reconstructed padded
gate formula word. The inner checker independently reconstructs
its clauses and compares the entire formula code. It verifies
the initial rows, every derived row and the empty row.

For canonical original input, sound_canonical uses the exact
input code equality, record validity, the ordinary trace soundness
theorem and the conservative extension theorem. A new arbitrary
formula is never accepted just because it appears in the trace.

ExtendedTraceEncode proves the exact header parsing, region
lengths, field round trips, and accepted encoding. The
certificate is data in a fixed format; it is not an assumed
semantic predicate or a solver call.

## Polynomial certificate conversion

ExtendedTraceSize starts from an actual accepted encoded
extended-resolution certificate of length W. With N the original
formula word length, set H=N+W. It uses outer record width H+16;
all gate fields fit, even the largest finite truth table.

The padded augmented formula word length is at most

    A(H) = (2H+4)(13H) + 5H.

After remapping proof references, the numbered proof field word
has length at most 1+H(13H+3), using actual earlier-row
reference bounds and the fixed wire width. This avoids charging
the potentially huge repeated literal lists of raw derived clauses.

The inner rectangular trace length is bounded by

    I(H) = traceCap(2 A(H) + 1 + H(13H+3)).

The entire outer word in convert_extended_word is accepted
and has length at most

    E(H) = 2H + 18 + 4(H+16)H + I(H).

extended_trace_cap_poly proves an actual polynomial Bound for
this expression. static_iff_unsat gives soundness and completeness
on every canonical formula word. Completeness does not imply
that a universally short source proof exists.

## Verified machine transition bound

ExtendedTraceBuild constructs the flag for the actual checker
in the project's finite-register word language using bounded
parsing, fixed-width chunks, unary arithmetic, finite range
iteration and the existing ordinary trace checker builder.

The finite truth tables are compiled without any unbounded
table lookup: safeBit tests membership in an explicitly finite
set of values 0 through 15. For every valid record, safeGate
is proved equal to its actual GateRecord.gate. A malformed
record is rejected by the actual validity flag. Thus replacing
the table operation by the finite builder does not change
the result even on malformed certificate words.

The theorem extended_builder is generic over two word builders.
Theorem machine gives actual finite machine m and polynomial
transition bound p such that for every x,w:

    m.eval x w (p.atSize (|x|+|w|)) = some (verify x w).

This is not merely a polynomial bound assigned to an abstract
cost variable. It follows from the existing Build/Flag
compiler's machine transition correctness theorem.

ExtendedTraceMachine prepends the already verified canonical
CNF syntax machine. It accepts malformed original input as
outside the SAT language, rewinds on well-formed input, and
then runs the actual extended checker. Its added cost is
at most 2|x|+2 transitions before the back phase.

machine_certificate_relation establishes totality and the
unrestricted-certificate relation for the concrete SAT
complement. All malformed input and certificate words are
included in the clock bound.

## Conditional implications in the actual complexity classes

complement_inNP_of_extended_short requires a uniform
polynomial length bound for accepted actual extended-resolution
words on every unsatisfiable CNF. It composes that assumed
bound with the proved certificate conversion and the actual
machine clock to obtain membership of the concrete SAT
complement in NP.

ExtendedTraceComplexity goes beyond the concrete language.
For an arbitrary actual polynomially clocked verifier,
printed_verifier_builder uses the existing verified Cook–Levin
printer in the same two-input register context. The composition
with extended_builder gives a polynomially clocked machine
that checks an extended proof of unsatisfiability of the
generated CNF. No generic NP reduction-closure lemma or
hypothetical composition machine is assumed.

The prior verifierCode_size theorem charges the actual printed
CNF length. The conditional certificate bound composes that
length, the assumed short extended-resolution word length,
and E. Soundness uses verifierCode_correct and the real
extended trace theorem.

The result np_eq_coNP_of_extended_short states, in the
project's original machine definitions,

    ExtendedPolynomialBounded -> forall L, InNP L iff InCoNP L.

The hypothesis asks for an accepted actual extended-resolution
word of one fixed polynomial length on **all** unsatisfiable
CNFs. It is not proved. This implication does not establish
its converse, does not prove polynomial-time proof search,
and does not resolve P vs NP. The stronger width-three-only
hypothesis will need a concrete width-reduction bridge.

## Local regression evidence

The tests check all 22 legal constant/unary/binary truth
tables, the exact four-clause padding and preservation of
actual gate premises. The existing 43-bit identity-extension
proof uses three resolution steps. Its padded augmented
formula is 126 bits; the inner rectangular trace is 100,326
bits; the outer certificate is 100,489 bits. Lean verifies
this acceptance by the encoding and actual run theorems.
Direct list-based evaluation of that larger rectangular
checker was stopped because it was too slow for this
regression; the theorem does not depend on executing it.

A smaller concrete 4,915-bit static extension certificate
was executed and accepted. Eight tampered words and the
wrong original input were rejected. The complement verifier
accepted a malformed original input. The generic transition
clock, the composed Cook–Levin verifier machine theorem and
the conditional NP=coNP theorem were kernel-checked.
The existential full compiled machine was not instantiated
and run on the large trace.

The prior ordinary trace and encoded proof-size regression
suites also pass. All checks are local, not a claim of GitHub
CI or fresh replay of every imported declaration.
