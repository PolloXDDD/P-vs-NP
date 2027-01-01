# Explicit extended resolution and its degree-three polynomial simulation

This round strengthens the [bounded-row simulation](BOOLEAN_PC_RESOLUTION_CANONICAL.md)
to include source extension declarations, with actual bit encodings
at both ends.

## Exact extended-resolution certificate

A gate record has four natural-number fields: arity, two input
references, and a finite truth table. Arity zero denotes a constant,
one denotes a unary table, and two denotes a binary table. The table
entries are encoded in binary input order. Unused references must
be zero. Other arities or oversized tables are rejected.

The checked original ambient width is N, the actual length of the
encoded CNF. Each record allocates the next fresh coordinate, can
reference only earlier coordinates, and denotes an explicit truth
table of at most four entries. The finite record representation
covers every gate of the existing ordered circuit model, as proved
by gate_record_exact and gate_record_valid.

A certificate contains the ordered records and a list of ordinary
numbered resolution steps on the CNF augmented by the gate constraints.
The checker uses the existing fixed-width resolution masks, with
an exact theorem relating this to the raw regular-resolution checker.
This is regular pivot validity (both parents have the appropriate
exclusive pivot polarity), not a restriction that a pivot may occur
at most once along a proof path.

The certificate is sound because any satisfying original assignment
lifts to a model of all fresh definitions. It is complete because
ordinary resolution is complete even with no extension declarations.
Theorems constraints_append and run_append establish composition:
the second stage of definitions starts precisely at the end of the
first. No arbitrary new formula may be introduced as an axiom.

The binary word is a unary-delimited sequence of integers: the number
of gate records, four fields per record, then three fields per
resolution step. The decoder is proved to round-trip the encoder.
It rejects incomplete records and steps. If W is the source word
length, G its record count, and S its instruction count, the actual
encoding satisfies 1+5G+3S ≤ W. The certificate checker and its
encoded version are both proved sound and complete for UNSAT.

## Structural polynomial simulation

For every accepted extended-resolution certificate on a width-at-most-three
original CNF, the normalized resolution compiler runs on its augmented
formula. Its additional gates are appended to the original certificate's
gate list. The combined constraints have exactly the same ordered
definitions as these two consecutive stages. The resulting numbered
polynomial refutation checks at degree three.

Let N be the length of the original CNF word, W the length of the
source extended-resolution certificate, and H=N+W. Lean proves the
following ambient dimension bound for the combined extension:

M = H+(1+4H)(N+4W)+(6+20H)W.

The actual dimension m=N+|combined gates| is at most M. The augmented
CNF length is at most

(2m+4)(N+12|combined gates|)+N+4|combined gates|.

Writing B=(m+1)^3 and T=(B+1)(B+3), the accepted degree-three proof
has at most T numbered instructions, BT stored monomial occurrences,
and ((m+1)B+1)T bits in its explicit row encoding.
The theorem simulate_word_resources retains the actual accepted
proof and replay, the gate-order well-formedness, and the
satisfiability-preserving equivalence with the original CNF.

## Actual polynomial-calculus certificate bits

The target certificate is also given a concrete binary word
encoding. Gate records retain the same four fields. A polynomial
instruction has four unary-delimited fields specifying input,
addition, or literal multiplication and its references/sign.
The decoder round-trips the encoder. The target checker verifies
gate freshness and replays the existing degree-three calculus.

Every accepted replay accesses prior lines, input clause indices,
and in-range variable indices. The bit-size proof charges these
indices rather than treating each reference as a free integer.
For a valid ordered list of gates, the unary weight of its records
is at most |gates|(2m+21); the proof word bound also accounts for the
header and every actual instruction. Define B'=(M+1)^3 and
T'=(B'+1)(B'+3). The theorem simulate_resolution_word proves
that an accepted source word has an accepted target word v with

|v| ≤ 1+M(2M+22)+T'(2(M+N+4M+T')+8).

This is a proof-size simulation in actual bit encodings. It does
not prove a polynomial-time implementation of the conversion or
of the encoded checker, and it does not bound the minimum source
proof size for arbitrary unsatisfiable CNFs. The previously proved
exponential lower bound for polynomial calculus without extension
axioms does not transfer to this stronger system.

In particular, neither P=NP nor P≠NP follows from these theorems.
The next mathematical question concerns which proof systems can
simulate the extended calculus in the reverse direction, and what
would be required for a lower bound that survives arbitrary
conservative extension declarations.

## Local verification

The regression covers all 22 distinct constant, unary and binary
truth tables, 88 assignment models, gate-word round trips, four
illegal record/proof cases, and four malformed words. It also checks
a nontrivial source proof which derives on an actual fresh wire:
three resolution instructions, 43 source bits. The general simulation
theorem is instantiated in the kernel for that proof.

A separate small example runs the actual compiler and proof exporter,
constructs the target bit certificate, and verifies it: five combined
gates, 58 polynomial instructions, 1,607 bits.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ExtendedResolution.lean
~~~
