# Proof-producing bounded-degree closure

The exact overflow-kernel procedure in [BOOLEAN_CLOSURE.md](BOOLEAN_CLOSURE.md)
now produces a numbered certificate rather than only returning a Boolean
decision. This is a mathematical proof-export result, not a change to
the original independently verified checker.

## Provenance and replay

[BooleanClosureReplay.lean](PvsNP/BooleanClosureReplay.lean) formalizes
arbitrary linear combination of previously replayed rows. The proof
references and the intended polynomials form a list of entries. The
actual checker rows are allowed to differ in monomial order, but their
Boolean evaluations modulo two must agree. A selected nonempty mask
starts from the first selected row and adds each remaining row in
sequence. An empty selection derives zero by adding a valid row to
itself. Each intermediate addition stays within the degree cap.
The theorem `realize_product` connects a legal overflow-kernel
combination to actual numbered additions followed by one multiplication.

[BooleanClosureExport.lean](PvsNP/BooleanClosureExport.lean) implements
a trace with a numbered instruction prefix, its replayed rows and
references for independent basis polynomials. A dependent candidate
contributes no instructions. An independent candidate is replayed
and checked for degree and coefficient equality before retaining its
reference. Each round uses the original snapshot of the basis for all
multipliers, so all these references remain valid while rows are
appended. The final transposed Gaussian solve supplies coefficients
for the constant-one polynomial, and the final numbered sequence is
accepted only if the original `Calculus.verify` accepts it.

## Completeness and exactness

[BooleanClosureTraceSpec.lean](PvsNP/BooleanClosureTraceSpec.lean)
proves that inserting an independent candidate preserves replay
validity, valid references and prefix extension, with precisely the
same algebraic basis as decision-only insertion. It proves the
correspondence for inputs and arbitrary legal kernel masks.

[BooleanClosureTraceComplete.lean](PvsNP/BooleanClosureTraceComplete.lean)
lifts the invariant through all masks, multipliers and saturation rounds.
The final trace's algebraic basis is exactly the earlier decision-only
basis. Constant-one membership yields an accepted numbered proof:
the concluding two additions derive zero, then force a final reduction
to the syntactic constant one.

The main theorems are:

- `exported_iff_detect`: a numbered proof is exported iff the capped
  detector returns true.
- `exported_iff_numbered`: a numbered proof is exported iff some
  numbered proof exists in the original normalized, scope-guarded
  capped calculus.
- `exported_full_iff`: at full degree n, an exported proof exists iff
  the bounded CNF is unsatisfiable.

[BooleanClosureProofSize.lean](PvsNP/BooleanClosureProofSize.lean) proves
a structural proof-length bound. If B is the number of square-free
monomials of degree ≤d, at most B independent rows are retained. Each
adds at most B+2 numbered instructions and the final combination at
most B+3. Therefore any accepted degree-d refutation has an accepted
refutation of at most

    (B+1)(B+3) ≤ ((n+1)^d+1)((n+1)^d+3)

numbered instructions in this proof format. This is polynomial for
fixed d. It neither bounds the degree needed for arbitrary CNFs nor
gives a polynomial-time algorithm in the unrestricted case. At full
degree B=2^n. P vs NP remains open.

## Regression

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/BooleanClosureExport.lean

The mixed-cancellation local replay obtains y from x+y and x+y+1
using an addition followed by multiplication by y; both individual
multiplications are rejected at degree one. Across 239 formula/cap
pairs, 115 exported certificates were independently replayed and
124 correctly had no certificate, in exact agreement with the
capped detector. The 3-variable implication-chain contradiction
required 13 exported instructions and the 5-variable chain 38
(on a local run, 24 ms and 1179 ms respectively). Empty input,
empty clause and invalid variable bounds were checked. These are
small correctness experiments, not performance guarantees.
