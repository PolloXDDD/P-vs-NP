# Local resolution derivations for algebraic wire identities

The forward [extended-resolution simulation](EXTENDED_RESOLUTION.md)
uses degree-three extended polynomial calculus to represent numbered
resolution proofs. This round develops the local proof-transport
machinery needed in the opposite direction. It does not yet simulate
an entire polynomial-calculus trace by extended resolution.

## Consequences without additional premises

Suppose the clauses of a finite local formula F entail a
non-tautological target clause C. Eliminate the local variables that
do not appear in C. Exact existential projection ensures that an
assignment falsifying C cannot satisfy the projected formula.
Consequently, at least one projected clause is false on that
assignment. Its variables occur in C, and each false literal has
the same sign as its corresponding false literal of C. This yields
a **subclause** of C, derived by actual regular resolution.

The proof uses the existing numbered elimination construction.
It does not add assumptions falsifying C to the ambient database,
and does not invoke weakening or an arbitrary semantic inference.
For at most A local input clauses, define

- G(0)=A, G(k+1)=G(k)+G(k)^2;
- S(0)=0, S(k+1)=S(k)+G(k)^2.

The number of local clauses after k eliminations is at most G(k).
The existing construction uses at most S(k) numbered steps.
These are coarse bounds intended only for fixed-size wire identities.
Monotonicity in the local variable and clause bounds is proved.

## Embedding and subsumption

A renaming injective on the local support preserves regular pivot
validity, stripping, and the precise resolvent. The complete
numbered trace is transported without increasing its step count.
An independent database embedding locates the actual premise
clauses in a larger ambient database and appends each new resolvent
with checked earlier references.

The more general Covered relation allows the ambient database to
contain strict subclauses of local premises. If a stronger positive
or negative parent lacks the pivot, it already subsumes the expected
resolvent and can be reused without a step. Otherwise the two
stronger parents support a genuine resolution inference. The
run_covered theorem transports an entire numbered proof this way,
using no more instructions than the source. In particular, earlier
local consequences remain usable without silently inserting
weakening axioms.

## Aliases and tautological premises

Noninjective renaming can invalidate an individual pivot, so it
is not treated as an injective trace transport. Instead, derive
the local consequence on the explicit finite image of the local
support. Its length controls the bound even if the same physical
wire is used repeatedly or wire numbers are large.

Identical output wires need no equality premise. When aliasing
makes a source premise tautological, livePremises removes only
clauses proved true under every assignment, and live_models proves
unchanged semantics. All other clauses still require coverage by
actual ambient rows. This permits arbitrary aliased inputs to
binary gate congruence, equality transitivity, and unit transport.

## Fixed gate identities

The following independent wire circuits have kernel-checked
identities, from which actual local numbered proofs derive both
directions of each output equality:

- XOR commutativity, associativity, cancellation and self-XOR;
- AND commutativity, associativity and idempotence;
- AND distribution over XOR with a positive or negative multiplier.

The local rule library also contains arbitrary binary truth-table
congruence, zero XOR, zero AND, the product of a variable with
its complement, equality transitivity, and equality-based unit
propagation. Every rule is derived from its gate clauses and any
specified already-covered input equality or unit clauses.

The Allocated predicate connects local gate formulas to the actual
ambient gate declarations: the mapped output coordinate must
identify a real gate whose table and mapped input references match.
Theorems allocated_constraints_subset and actual_gadget_proof
then require only that these actual ambient gate clauses occur in
the database. Nonconsecutive placement is permitted. The nine fixed
identities use at most nine local coordinates and 24 gate clauses,
so actual_gadget_uniform gives one constant upper bound,
2*S(9) with A=24, on their numbered resolution instructions,
independent of the ambient wire labels and formula size.

## Verification and scope

The regression checks all assignments of the nine circuit identities.
For five small gadgets it also runs the actual local construction
and verifies 194 numbered instructions in total. It checks an
ambient relabeling with 32 instructions, a noninjective map with
four actual instructions, an aliased congruence case where four
tautological premises are omitted (32 instructions), and three zero
rules with 12, 6 and 13 instructions. It instantiates the kernel
theorems for missing-pivot reuse and nonconsecutively allocated
ambient gate declarations.

The larger gadgets are covered by the general kernel proof and
their finite semantic checks. The raw projected-clause construction
for all large gadgets exceeded a local 90-second test limit; it is
not claimed to have passed that executable sweep. No general
polynomial-time proof-construction bound follows from these results.

The next stage is to compose these local proof transformations
along arbitrarily long named conjunction and XOR accumulator
chains, including monomial support normalization, parity
cancellation, and distribution. A global reverse simulation and
its encoded proof-size bound remain open in this development.
Neither a lower bound on extended resolution nor P vs NP has
been established.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionWireGadgets.lean
~~~
