# Constant-width local resolution transport and shared parent links

This round targets a possible polynomial-size simulation of ordinary
extended resolution at a fixed clause width. It establishes real
constant-width numbered proof links, including a full local source
resolution step with named parent falsity chains. It does **not**
yet establish the global fixed-width simulation.

## Width-preserving proof transport

[ResolutionWidthTransport.lean](PvsNP/ResolutionWidthTransport.lean)
strengthens the existing subsumption-based transport. A subclause
cannot have greater distinct-variable width than its target.
If an intended resolution step is valid, missing pivots in the
actual stronger parents allow the existing parent to be reused;
otherwise one real numbered resolvent subsumes the intended target.
No weakening instruction is inserted. If the intended resolvent
and prior database have width at most W, the whole resulting
database does too. The same invariant holds under actual numbered
run composition and under injective local renaming.

## A sharper local consequence proof

[ResolutionLocalSplit.lean](PvsNP/ResolutionLocalSplit.lean)
proves a direct bounded local entailment lemma. Suppose local premises
entail a falsifiable target clause, their variables are in a fixed
finite alphabet, and earlier database rows cover the premises
by subclauses. Split only the distinct variables not in the target.
At a leaf, a valuation falsifying the target must falsify some
premise. Because every variable in that premise is represented
in the current target, its false signed literals form a subclause
of the target. For an internal split, derive both guarded targets
and use the existing resolution/subsumption transport on the
complementary pivot. Every appended clause stays within the
fixed local alphabet's width.

For t remaining variables, the complete local trace uses at most
2^t-1 new numbered steps. This is independent of the number of
premises. The local alphabet can consist of arbitrary actual
wire indices, with duplicate aliases removed. No satisfying
assignment or falsifying trial is inserted as an extra premise.
The proof guarantees real earlier references and the width
invariant even when premise coverage comes from stronger clauses.
This is a fixed-variable proof gadget, not a polynomial proof
search bound when the local alphabet grows.

## Guarded parent strip links

[ResolutionGuardedAccumulators.lean](PvsNP/ResolutionGuardedAccumulators.lean)
uses the local proof theorem on existing gate constraints.
The clause G(x,b,s,p) = (x=b) OR (s=false) OR (p=true)
represents the relation between the stripped and full falsity
accumulators: if the pivot's literal is false and the stripped
accumulator is true, the full accumulator is true.

- Nonpivot: both accumulators advance by AND with the same
  literal-falsity wire. The new G clause has a genuine proof
  using at most six local variables and 63 numbered steps.
- Pivot: only the full accumulator advances, by its pivot
  falsity. The stripped accumulator remains unchanged. This
  uses at most five local variables and 31 steps. Multiple
  occurrences of the valid pivot sign are allowed.
- A previously derived negative unit on the full accumulator
  releases G to the two-literal guard (x=b) OR (s=false)
  in at most seven steps.
- For opposite pivot guards on the two stripped outputs,
  a single AND gate joining them has a derived negative
  output unit in at most 15 steps and width at most four.

The target clauses are not introduced as new axioms: their
subclauses occur in the final checked database.

[ResolutionSharedStrip.lean](PvsNP/ResolutionSharedStrip.lean)
reuses the literal-falsity wires of an already allocated full
parent chain. The fresh stripped chain begins at a true constant,
skips all pivot occurrences, and allocates one AND gate for
each nonpivot occurrence. Its well-formedness, length and actual
model semantics are proved. Induction through the complete full
parent chain appends at most 64 steps per occurrence at width
at most six. Given a previously derived negative output unit on
the parent, a complete released guard costs at most 64|p|+7
numbered steps and 1+|strip(x,p)| new conservative gates.

## One complete local source resolution step

[ResolutionSharedJoin.lean](PvsNP/ResolutionSharedJoin.lean)
combines the two shared strips and their AND gate. For any valid
source resolution step with parents p,q, provided the full parent
chains are already allocated below the fresh region and their
negative output units previously derived, the new block has
exactly 3+|resolve(x,p,q)| gate records and is well formed.
Its output computes the falsity of the actual source resolvent
on every gate model. The chronological proof derives a negative
unit on that output, via the two released guarded clauses, in

    64(|p|+|q|)+29

or fewer actual numbered resolution steps. If the ambient width
is at most six, the final database still has width at most six.
The proof does not require the full source parents as stored
wide clauses.

**Remaining gap:** the new output is an AND of two shared stripped
accumulators, not yet a standard full source clause chain needed
by this specific replay invariant for subsequent steps. To get
a global simulation we must either transport to a fresh canonical
chain at polynomial cost and constant width, or generalize the
strip invariant to reusable clause trees. We also need the initial
width-three input-to-pin transport and real full chronology/gate
registration. No polynomial bound for arbitrary ER refutations
has been established, and P vs NP remains open.

## Regression

[ResolutionConstantWidth.lean](tests/ResolutionConstantWidth.lean)
kernel-checks a two-clause local implication at arbitrary sparse
indices 100 and 200, with a duplicate alphabet entry. The local
one-step bound is instantiated, and the explicit one-step numbered
run is checked. A valid source step with three positive-parent
occurrences (including a repeated pivot) and two negative-parent
occurrences allocates five actual gates and outputs wire 19.
All eight original assignments agree with the resolvent falsity.
The actual width-six numbered-trace existence theorem and its
349-step bound are instantiated in the kernel using the full
parent gate constraints and previously established parent pins.

Lean 4.34.1: strict new-module checks, full 685-job build, axiom
audit of 15,082 theorem declarations and the preceding wire-sparsity
regression passed. No extra axioms or proof placeholders were used.
