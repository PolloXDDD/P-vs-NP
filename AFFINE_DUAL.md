# Primal and dual certificates from one Gaussian elimination

This round addresses the proof-finding step for affine contradictions, rather
than merely verifying a parity certificate supplied by somebody else. It
implements and verifies a proof-producing algorithm for finite systems over
F₂, integrates it with the actual ordinary CNF scope extractor, and makes the
remaining nonlinear case explicit. It is not a proof of P = NP, P ≠ NP, or
NP = coNP.

## Provenance invariants and a complete affine dual certificate

For a finite system R with t original equations and coefficient width at most
n, a tagged equation consists of its remaining coefficient/RHS row and a
t-bit provenance word. Each bit refers to one **original row position**,
including duplicate rows at different positions. The initial masks are the
t unit vectors. Adding two rows XORs both their coefficients and their
provenance masks; dropping a zero pivot coordinate does not change provenance.

`AffineDual.Invariant` proves, pointwise for every original coordinate, that
each tagged equation is precisely the linear combination named by its mask:
all eliminated columns have coefficient zero, the remaining columns agree
with the current equation, and the RHS is the XOR of the selected original
RHS bits. The result allows ragged coefficient rows with zeros beyond their
stored length. No consistency oracle or nonconstructive choice is involved
in the generator.

After n elimination stages, an inconsistent scalar equation has zero
coefficients and RHS one. Its provenance is a complete certificate of
inconsistency, with exactly t bits, regardless of how many row additions
were made. `generate_iff_unsat` establishes equivalence with the nonexistence
of a model of length n for all systems bounded by n. The independent verifier
checks the length, each zero column, and the odd RHS. `verify_sound` and
`verifier_complete` prove soundness and completeness. In addition,
`selected_contradiction` proves the chosen original rows pass the earlier
XOR-sum contradiction checker.

The structural bounds are explicit: at most nt row additions, at most
(n+1+t)nt coefficient/RHS/provenance bit positions charged to these additions,
and at most t selected original rows. These bounds describe row additions,
not every instruction of a final compiled transition machine. The existing
verified finite-system solver handles the consistent case.

## Integration with ordinary CNF

`AffineDualParity` maps candidate parity claims to rows and rejects any
claim without its complete local CNF blocking clauses. It returns only the
selected claims, accepted by the earlier independently verified parity checker.
This is complete for canonical conjunctions of parity constraints of scope
at most four.

`AffineDualExtract` goes further: it discovers candidate scopes from f
itself, uses the existing bounded local truth-table implication tests against
actual clause groups, and retains the corresponding parity claims. The matrix
of these claims is **exactly** the existing affine extractor's matrix.
`generateDerived` produces a checked contradiction whenever that extracted
system is inconsistent. Every emitted certificate is sound on **arbitrary
CNF**, including non-affine instances, and includes at most 2|f| claims.
Each claim has scope bounded by the supplied cap; local truth-table tests
therefore have at most 2^cap rows per RHS candidate.

`AffineDualComplete.automatic_complete` establishes automatic completeness on
every canonical conjunction of parity equations with scopes within the cap.
It proves every original blocking clause is covered by its extracted
equation. This handles empty scopes, repeated or opposing equations, and does
not require an externally supplied list of parity equations.
When the extractor's earlier `fullyAffine` test succeeds, the same
completeness conclusion follows.

## One pass with three possible CNF outcomes

`AffineDualDecision` proves the new single-pass tagged solver's primal
projection equals the established Gaussian back-substitution solver and
its dual projection equals the provenance generator. The CNF controller
`decidePartial cap m f` returns:

- **SAT** with a witness checked against the **original** CNF;
- **UNSAT** with a selected set of independently checked local parity
  implications whose XOR is contradictory;
- **UNKNOWN** when the extracted affine constraints are consistent but
  the reconstructed assignment does not satisfy the whole CNF.

Both positive and negative answers are formally sound for arbitrary CNFs.
The controller never returns UNKNOWN on the canonical bounded-scope
parity-CNF class, or when the existing fully-affine test succeeds.
There is no claim of completeness on arbitrary ordinary CNFs.
A six-clause nonlinear contradiction over five variables passes every
local affine-consistency check and is correctly reported as UNKNOWN:

    (¬x0 ∨ x1) ∧ (¬x1 ∨ x2) ∧ (¬x2 ∨ ¬x0)
    ∧ (x0 ∨ x3) ∧ (¬x3 ∨ x4) ∧ (¬x4 ∨ x0).

Every pair-scope group is a single clause, so none forces the full-scope parity
equation. The two implication chains rule out both values of x0.

## Tight selection size on the square-grid family

`AffineDualGrid.square_generator_exists` proves a certificate is generated
for every positive odd-charge square grid. Every proper vertex subset is
satisfiable, by the previous round's repair theorem. Thus
`square_selected_length` proves any contradictory provenance selection of
the original vertex equations contains **exactly n² selected equations**.
This is a lower bound within this specific selection-proof format; it is
not a lower bound for other algebraic proof systems or SAT algorithms.

## Reproduce

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/AffineDual.lean

The regression checks 925 systems against exhaustive assignments, including
ragged coefficient vectors; the single-pass primal and dual results agree
with the separate solvers. It also checks 240 canonical parity CNFs against
truth tables, including both automatic and explicit certificates, the
nonlinear UNKNOWN example, grid-generated proofs, and malformed masks. In the
300 arbitrary-CNF regression cases, 83 returned checked SAT, 201 checked
UNSAT, and 16 UNKNOWN; every definite answer agreed with exhaustive search.
Reversing the literal order in every clause of the 4×4 grid also preserved
automatic proof generation. The explicit-candidate generator was tested up to
32×32 (1,984 variables, 7,688 clauses, 1,024 selected equations); automatic
extraction directly from CNF was tested up to 16×16 (480 variables, 1,800
clauses, 256 selected equations). These are verified test instances, not
worst-case runtime claims.

The next mathematical question is how to derive useful nonlinear consequences
without enumerating all assignments or exponentially many monomials. The
dual machinery can operate on Boolean polynomial linearizations, but a
general bounded-degree or polynomial-time SAT theorem still needs proof.
