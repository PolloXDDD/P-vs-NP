# Complete numbered replay from polynomial calculus to extended resolution

**Follow-up:** the [uniform encoded size and equivalence theorem](EXTENDED_PROOF_EQUIVALENCE.md) now closes the intermediate clause-expansion and encoded-size gaps described in this historical stage.

The [preceding input work](RESOLUTION_CLAUSE_INPUT.md) proved the
zero output of an actual clause-falsity circuit and arbitrary
variable multiplication equality. This round completes the input
constructor and the entire actual chronological refutation
transport, without assuming any previous row or adding a zero
unit to the extension by fiat.

## Arbitrary addition and complement equality

ResolutionSumEquality compares a concatenated XOR accumulator with
the actual XOR of two independently named operand rows. For each
right-prefix wire b_j it allocates a fresh direct gate z_j = a XOR
b_j, where a is the left output. The zero neutral of the right
accumulator gives z_0 = a, and an actual four-gate local
associativity proof advances the equality between the joined
accumulator and z_j once per occurrence. Aliases are handled via
live-premise transport, not by assuming distinct old wires.

allocated_sum_equality combines this proof with the earlier
allocated normalized coefficient-word comparison. For operand
lengths k,l and target length s, the gate bound is
addGateCost(n,k+l,s)+l+1. The instruction bound is

    concatEqualityCost(k,l) + polynomialCompareCost(n,k+l,s)
      + transCost.

The target may be an arbitrary explicitly supplied coefficient-word
equivalent row. allocated_add_equality specializes to actual
reduce(p++q). Neither operand is assumed zero.

ResolutionComplementEquality first constructs the actual raw
variable product and its direct AND wire. The signed coefficient
identity complement_word then gives the exact reduced complement
target using the arbitrary sum theorem. Two further fresh gates
compute NOT x and a AND NOT x. A fixed local truth-table gadget
proves equality of a XOR (a AND x) and a AND NOT x, even with the
raw polynomial output and its direct product at independent
indices. All proof runs are joined chronologically. The returned
row is the actual reduced complement product, with its checked
equality to the direct AND gate.

## Exact input polynomial, not just a semantic substitute

The actual clauseFalse definition uses integer normalization
and left multiplication by the literal-falsity polynomial.
The arithmetic circuits use right multiplication followed by
reduce modulo two. ResolutionClauseCoefficient proves that
equal Boolean evaluations modulo two imply equal normalized
coefficient words by equivalent_coeff, reduce_support_iff,
uniqueness of reduced support and list permutation. In particular
it proves clause_product_word for these two precise
representations. This is a theorem about explicit coefficients,
not a new semantic inference rule in resolution.
allocated_row_target_equality allocates any target row with a
proved coefficient-word identity and returns a checked equality.

ResolutionLiteralEquality combines both signs. A negative literal
uses a raw variable and a positive literal uses an actual NOT
gate. The previously allocated clause literal-gate definition is
related to the corresponding wire by its actual unary CNF rows
or local unary congruence. allocated_clause_step then constructs
the exact reduced clause polynomial for one extra literal and
compares the actual direct AND with the existing clause
conjunction gate.

ResolutionClauseRow allocates the original falsity circuit in
reverse literal order. This lets the proof recurse in exactly
the suffix order of clauseFalse. The base row is constant one;
its empty monomial AND has a real true pin. The singleton XOR
output is proved true and equated to the initial constant gate.
Each literal step gives the exact next reduced source row,
whose output is proved equal to the corresponding conjunction
accumulator. The actual original source clause covers the
reversed clause because it has the same literal membership.
The preceding linear guarded proof yields zero at the reversed
circuit's last wire. Transporting that zero across the checked
equality proves the exact reduced input polynomial row zero.

allocated_clause_input returns only new ordered gate definitions
and a checked numbered resolution run whose output contains the
covered row zero; no new assumed zero premise is present. The
gate and instruction bounds in clauseInputGateCost and
clauseInputProofCost explicitly charge the intermediate reduced
suffix rows and the literal multiplications.

## Full chronological proof

ResolutionFullReplay connects the constructor with the actual
accepted next (.input i), including the actual source CNF lookup
and degree test. RowTable retains the original numbered row
descriptors and all their checked zero units.

simulate_full_step handles every accepted instruction:
input, addition and both literal signs of multiplication.
simulate_full_replay inducts over an arbitrary successful source
replay. All fresh gate blocks are declared up front as one
ordered extension; the actual numbered runs are re-embedded
with their step counts preserved. The original CNF clauses
remain available throughout. From a completely empty initial
row table, full_resolution_refutation takes a successful source
replay ending in a table containing constant one, and returns
an actual empty clause in a checked resolution database.

For k source instructions, maximum explicit source row length R,
and upper bounds G,H on the input construction costs, the total
gate count is at most k*(G+derivedGateCost(n,R)), and the total
resolution instruction count is at most
k*(H+derivedProofCost(n,R))+localSteps(6,3)+1.

## Closing the hidden clause-expansion gap

ResolutionClauseSize proves that for a non-tautological bounded
clause, deleting its head literal never increases its reduced
term count. A repeated literal does not change the function.
Otherwise the head variable is absent from the tail; setting
it to its falsifying value restricts the full polynomial to the
tail. Restriction and coefficient reduction never increase
term count, and the equivalent reduced rows are permutations.
Thus every suffix of a non-tautological clause is bounded by
its full reduced row length.

For a tautological bounded clause, taut_clause_reduce_empty
proves the exact reduced source polynomial is empty.
allocated_taut_input gives a direct one-gate zero row, without
expanding the potentially huge intermediate suffixes. It uses
the actual constant-zero gate's covered unit.

The per-literal uniform cost bounds clause_step_uniform_gate
and clause_step_uniform_proof are proved with the old and new
reduced row lengths at most R (the raw/reduced product has
at most 2R terms). The next step is composing these into a
uniform whole-clause bound, substituting the tautology shortcut
into the chronological input step, and lifting the resulting
bounds to actual encoded gate/proof bit size. The general
full_resolution_refutation theorem currently charges the
explicit intermediate clause expansion costs G,H; it does not
yet establish a polynomial bound in the encoded source proof.

## Regression evidence

- Two independent nonzero-capable operands and two alias
  cases, 12 assignment checks of real concatenated and direct
  XOR base circuits. Arbitrary sum and complement equality
  theorems instantiated with no source zero premises.
- Complete five-instruction chronological proof from
  ([x], [not x]): both input instructions, both literal
  multiplier signs and addition. The actual source replay
  produces constant one; the full refutation theorem is
  kernel-checked from the empty row table. Invalid input
  index, premature reference and degree cap are rejected.
- Exact input constructor independently instantiated for
  mixed signs and duplicates, tautology, five negative
  literals and empty clause.
- Non-tautological suffix and tautological one-gate input
  cases checked, including repeated occurrences.

The large existential proof witnesses are verified by Lean's
kernel, not extracted into executable large resolution traces.
These are local checks, not a GitHub CI claim. This proves a
transport between specified proof systems, not a solution to
P vs NP or a general efficient SAT algorithm.
