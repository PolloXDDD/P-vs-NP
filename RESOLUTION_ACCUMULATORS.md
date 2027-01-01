# Composing numbered resolution proofs along algebraic accumulators

The preceding [local gadget development](RESOLUTION_WIRE_GADGETS.md)
establishes bounded resolution derivations of fixed Boolean identities.
This round composes those derivations along arbitrary-length chains
of independently named gates.

## Covered wire relations

A wire equality is the Covered relation for its two implication
clauses, or an empty request when the two coordinates coincide.
A wire pin is coverage of its unit clause. GateRows means every
non-tautological clause of the actual gate definition is covered.
The latter relation can be obtained directly from a gate's actual
index in an ambient extension.

The compositional rules prove unary and binary congruence, equality
transitivity and symmetry, propagation between equal wires, equal
constant pins, and zero-XOR or zero-AND propagation. They reuse the
alias-aware local proof machinery. The premises are not arbitrary
semantic equations: each is a covered clause or a genuine ordered
gate definition. Every new consequence is witnessed by an actual
numbered resolution run. Existing covered rows remain available
after appending a derivation.

## Arbitrarily long named accumulators

A chain stores pairs (factor wire, next accumulator wire). Its
ChainRows invariant requires the actual gate for every pair.
Given two chains with pairwise equal factors and already established
equality of their initial accumulators, chain_congruence derives
equality of their final wires. Its numbered proof length is at most

K * length(chain), where K=2*localSteps(12,6).

This works for any binary truth table, arbitrary wire numbers,
independently allocated outputs, and aliased factors. The two chains
may be generated at separate contiguous ranges. The namedChain and
chainGates definitions also establish the gate count, output index,
and well-formedness when factor indices refer to earlier wires.

The zero-XOR theorem proves the final zero pin from zero pins for
all factors and the starting accumulator, with a linear number
of local rule calls. The zero-AND theorem needs only a zero starting
accumulator, regardless of the remaining factors.

## Internal rewrites

For XOR and AND, adjacent factors can exchange positions. The
local swap theorem permits separate but already equal incoming
accumulators; the four new outputs must be represented by covered
gate clauses. XOR cancellation removes a pair of identical factors,
and AND idempotence reduces a pair to one. These are actual
numbered proof derivations with fixed local step bounds, not a
free semantic-equivalence rule.

The whole_exchange, whole_cancel and whole_duplicate theorems
compose a common arbitrary-length prefix, the local rewrite, and
a common arbitrary-length suffix. They derive the final output
equality with at most

K * prefixLength + localRewriteCost + K * suffixLength

resolution steps. They allow separately named chain outputs:
no identity of wire labels is assumed.

Finally, EqProof retains a genuine numbered proof and its explicit
length bound. Proof embedding and transitivity allow an arbitrary
finite sequence of already justified rewrites to be composed
in one database. If each edge has cost at most L and there are R
edges, the proof-length bound is R*(L+transCost).

## Combinatorial normalization and the gate budget

FactorMove describes an adjacent exchange, cancellation of two
identical XOR factors, or merging two identical AND factors.
FactorTrace retains the exact number of local changes. Insertion
sorting and adjacent duplicate elimination give a normalization
trace of at most n²+n changes for a factor list of length n.
The output is strictly increasing, with no repeated factor index.
The fold semantics is unchanged under each move and under the
complete trace, for every assignment and initial accumulator.

MovePlan materializes the intermediate factor words: the number of
words equals the trace length, and each word is no longer than and
uses only factors from the original. The allocation theorem constructs
a fresh constant-initialized accumulator block for each intermediate
word and the original word. All gates are well formed when the
original factors are earlier wires. The combined gate count is at most

(1+n)(n²+n+1).

This is a cubic gate budget for the entire normalization path, in
addition to the proof-level linear-cost single rewrites and the
abstract composition theorem above. The remaining bridge is to
identify the actual gate rows of each allocated block and instantiate
the local proof for each move of MovePlan, yielding a full numbered
normalization proof with an explicit polynomial step bound. After
that, the normalized factor chains must be connected to actual
polynomial-calculus instructions and their encoded certificate sizes.

The subsequent [normalization proof](RESOLUTION_NORMALIZATION.md) completes
the allocated-block bridge. This round does not yet establish a complete reverse simulation or
a general proof complexity separation. P vs NP remains open.

## Verification

The regression checks 144 named accumulator assignments, 16
internal-exchange assignments, eight cancellation/duplicate
assignments, 1,024 normalization assignment cases, and an actual
10-gate allocated sample with three equal outputs on all eight
assignments. It kernel-instantiates the whole-prefix/suffix exchange,
aliased duplicate, and allocated normalization theorems. The small
local cancellation proof replays 32 actual numbered instructions.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionAccumulatorChains.lean
~~~
