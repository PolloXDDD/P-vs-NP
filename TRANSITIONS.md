# Exact CNF transitions and accepting computation traces

[Local transition encoding](PvsNP/StepCNF.lean) · [Trace assembly](PvsNP/TraceCNF.lean) · [Finite row encodings](ROWS.md) · [Original machine](PvsNP/Machine.lean)

The finite-window and one-hot results now combine into executable CNF constraints for an arbitrary transition of the project's actual three-tape machine. The construction handles boundary errors, writes, all three head movements, halting queries, and padded halted configurations.

## Polynomial case enumeration

A running case contains only the current state, input/certificate/work head positions, and the three symbols actually read by the transition table. For q control states and W=2B+1 finite positions, the number of running cases is 27qW³. There are also two halted cases. The count `caseCount` is exact, and `choices_length` establishes it from the actual list enumeration. No complete work-tape contents or candidate certificate assignments are enumerated.

Every running case has a guard consisting of eight positive literals: running status, state, three head positions and the three read symbols. A halted case uses one status literal. The theorem `guard_correct` proves that a guard is true exactly for the actual local case under the represented snapshots and tapes.

## Guarded updates

For each case, we query the original transition table on its specified state and symbols. For every destination Boolean bit, an update is a copy from the same source slot or a constant value.

- A halted snapshot copies every bit.
- A halting query copies the whole frame and writes the corresponding status.
- A nonhalting step sets the new state and head positions, leaves the status running, writes the symbol at the previous work-head position, and copies all other work cells without alteration.
- A transition that leaves the finite window has no valid successor. Its guard is forbidden.

`tick_specification` proves that the case-specific bit updates agree exactly with the actual finite machine tick. Each copy becomes two guarded clauses and each constant becomes a single guarded clause. The main theorem `step_correct` states, for valid encodings of the two snapshots and read-only tapes:

```
Model a (stepFormula m B old next xb wb)
  ↔ tick m x w s = some t
```

This is both soundness and completeness. It excludes any extraneous state, tape write, head movement or result that the original machine does not permit.

Let D=q+6W+3 be the row width. Lean proves that the transition formula has at most

```
(2 + 27*q*W^3) * 2*D
```

clauses, every clause has width at most ten, and the total literal count is at most ten times this bound. The count follows from the actual finite lists of cases and slots, not from a search over the exponentially many possible tapes.

## Assembly of a complete trace

`traceFormula` conjoins the row validity formulas for T+1 time rows, T local transition formulas, unit clauses fixing the initial snapshot, and a positive accepting-status unit at the final time. The row variable intervals are disjoint.

`traceFormula_correct` proves equivalence between a satisfying assignment and a sequence of represented snapshots with the initial, local adjacency, and accepting final conditions. `accepts_iff_chain` identifies the indexed local conditions with the list path of the exact finite-window computation.

The end-to-end results for prescribed read-only tapes are:

- `trace_sound`: if an assignment models the trace CNF and represents the actual input and certificate, the original machine accepts within T transition queries.
- `trace_complete`: if the original machine accepts, any prescribed matching assignment on disjoint read-only tape blocks can be extended to model the trace CNF, while preserving every variable below the start of the time-row blocks.

With R=q²+3W²+10W+14 and L=q+2q²+6W²+24W+21, the proven bounds on the trace formula are

```
clauses  ≤ (T+1)*R + T*(2+27*q*W^3)*2*D + D+1
literals ≤ (T+1)*L + T*10*(2+27*q*W^3)*2*D + D+1
```

where W=2B+1. Setting B=T yields explicit polynomial size in the transition horizon. Input and certificate row constraints are treated separately in the previous module.

## Remaining integration

The trace theorem takes a correctly represented input and certificate as a premise. The subsequent [bounded-computation compiler](COMPUTATION_SAT.md) now conjoins fixed input, variable-length certificate, length selector, and trace formulas using one disjoint variable allocation. Its satisfiability is exactly existence of a certificate of length at most b accepted within T transitions, with a proven polynomial total size bound.

This is the next part of a Cook–Levin-style construction, not a proof of either answer to P vs NP. Even after polynomial output size is established, a formal transition-count analysis of the reduction compiler in the original machine model remains a separate requirement.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/StepCNF.lean
lake env lean -DwarningAsError=true PvsNP/TraceCNF.lean
lake env lean -DwarningAsError=true Audit.lean
```

Five executable checks confirm the actual case/slot enumeration and test that a halting transition accepts its proper output row, rejects the wrong status, and cannot cross an undersized window. The general proofs cover every transition table in the model.
