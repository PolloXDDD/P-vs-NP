# Numbered resolution proofs of allocated factor normalization

This completes the normalization bridge identified in
[the accumulator development](RESOLUTION_ACCUMULATORS.md).
The new result concerns XOR factor cancellation and AND
idempotence on lists of wire indices, not arbitrary Boolean
circuit equivalence.

## Actual block rows and individual moves

A block consists of a fresh neutral constant followed by one
binary accumulator gate per factor. Its output index is the
start plus the number of factors. If its defining CNF clauses
are present in an ambient resolution database, block_rows proves
coverage of the constant pin and every actual chain gate.
The two blocks may have unrelated output indices.

For an elementary FactorMove, chain_move splits each named
chain into its common prefix, the locally changed portion,
and its common suffix. It invokes the appropriate actual
numbered derivation of exchange, XOR cancellation or AND
duplicate merging. The starting constants are related by
a numbered equal-pin derivation; all earlier premises remain
available.

Let K = binaryRuleCost, E = exchangeCost, C = cancelCost,
D = duplicateCost, P = 2*localSteps(2,2) and T = transCost.
These are fixed natural numbers independent of input wire
indices, factor length and ambient database size. The bound
for one move of a word of length n is

    B(n) = P + K*n + E + C + D.

block_move_proof proves existence of a sequence of at most
B(n) actual numbered resolution instructions whose checked
run returns a database covering both output implications
(or no implications when the outputs coincide). It does
not assume a free equivalence inference or a weakening rule.

## Entire allocated normalization

move_plan_proof inducts through the actual allocated blocks.
At each step, constraints_append exposes the current and next
block in the common ambient database. The edge proof is
embedded and composed with the remaining proof by genuine
numbered resolution transitivity.

For a word of length n, allocated_normalization_proof now
establishes simultaneously:

- A valid MovePlan terminating in normalizeFactors.
- Fresh ordered gate definitions, provided every original
  factor index precedes the starting gate index.
- At most (1+n)(n²+n+1) actual gates.
- Equality of the original output and final normalized
  output in the checked proof database, with at most
  Q(n) = (B(n)+T)(n²+n) numbered instructions.
- The final output is literally the last allocated gate,
  including the empty-word case.

Both bounds are cubic polynomials in n, with fixed (very
coarse) coefficients inherited from the local consequence
bounds. This is a structural proof-size theorem. It does
not claim that the witness-producing Lean proofs are a fast
executable certificate generator, or that their final encoded
bit lengths have already been bounded here.

## Compare two independent normalized words

The final_block_rows theorem retains the actual constant pin
and chain gates of the terminal normalized block.
block_congruence_proof relates independently named copies of
the same factor list, with bound P+K*length.

allocated_compare_proof allocates two normalization plans
in disjoint consecutive fresh ranges. If their canonical
factor lists are literally equal, compare_plans derives
equality between their original outputs by composing the
first normalization, equality of the terminal blocks, and
the reversed second normalization. For input lengths n,m,
the total number of gates is bounded by

    (1+n)(n²+n+1) + (1+m)(m²+m+1)

and the number of actual numbered resolution instructions by

    Q(n) + Q(m) + P + K*n + 2*T.

No truth assumptions about the factor wires are added:
the gate definitions themselves are conservative. This
handles independently allocated conjunction products or
XOR sums when their factor *indices* normalize identically.
The next unresolved bridge is to compare factors with
different indices but already proven equal, then to relate
independent monomial wires by their canonical variable
supports and prove the polynomial-calculus instruction
translation. Full reverse extended-calculus simulation,
its actual encoded bit-size bound, and P vs NP remain open.

## Verification

The regression kernel-instantiates the complete numbered
proof for the XOR plan [2,1,2] → [1,2,2] → [1]. The ten
actual gates have outputs 6, 10 and 12 in a block starting
at index 3. The initial and terminal outputs are related
by the fully composed numbered-proof theorem.

A separate AND comparison allocates seventeen actual gates
for [2,1,2] → [1,2,2] → [1,2] and [2,1] → [1,2].
The original outputs 6 and 16 are related by a checked
proof-existence theorem. The general allocation theorem
and the zero-move empty-word case are also instantiated.
All sixteen circuit assignment checks pass. These checks
execute the actual gate circuits; they do not claim to
have executed the full nonconstructively selected proof
witness for these larger examples.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionNormalizationProof.lean
~~~
