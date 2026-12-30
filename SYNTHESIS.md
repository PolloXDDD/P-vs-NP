# Exact reduced trial space and symbolic transition-table synthesis

[Normal form](PvsNP/TrialNormal.lean) · [Shared table CNF](PvsNP/SynthesisTable.lean) · [Exact SAT trial](PvsNP/CookLevin.lean) · [First threshold](CNF_BOUND.md)

The Cook–Levin theorem now proves equivalence between P versus NP and the fixed CNF trial criterion. The first resource level succeeds at horizon five. Higher levels remain unresolved.

This work targets the finite obstruction strategy: instead of enumerating enormous complete tables, encode one unknown reduced deterministic table and constrain its behavior on a finite collection of inputs. A proof of unsatisfiability for such a fitting problem can certify a finite trial, once the trace-fitting equivalence is established.

## 1. Exact normalization

Every deterministic decider in the original P definition runs with an empty certificate tape. All its certificate reads are blank, regardless of certificate-head movements. We can erase that head movement and the irrelevant certificate-symbol entries. Each relevant instruction is now either a Boolean halt or a step specifying its next state, written work symbol, input move and work move.

For every original machine with at most r control states (r>0), the function `normal` constructs an r-state program with initial state zero. It relabels the initial state using an involutive swap and pads unreachable extra states with rejecting instructions. Theorems `normal_entry`, `normal_run` and `normal_eval` prove equality of all bounded executions on every input, including exact halting time, rejection and timeout. This is a semantic equality on blank-certificate runs, not a simulation with overhead.

Only 9r entries remain, and there are exactly 2+27r possible reduced instructions per entry. The list `programs r` contains every such program and has length

```
(2+27r)^(9r).
```

There is no additional start-state factor and no need to separately enumerate smaller state counts. The theorem `trial_iff_reduced` proves that for r>0 the original `CNFTrial r t` is equivalent to the corresponding reduced trial at the exact same resource level and horizon. `trial_of_sample` proves that any finite sample set satisfying the input-length restrictions and refuting every reduced program is enough for the original criterion.

This is a large exact reduction in candidate space, but direct enumeration remains impractical even for two states.

## 2. An unknown table as a CNF object

We do not enumerate complete candidate tables. Each of the 9r relevant entries gets a one-hot block of 2+27r instruction-choice variables. The table is shared: the same entry must designate the same instruction wherever it is subsequently used.

- `decode_surjective`: every reduced instruction is represented by some finite index in the actual instruction list.
- `program_surjective`: every reduced program is represented by an indexed table.
- `id_inj`, `id_bounds`: distinct state/symbol/instruction slots have distinct Boolean variables in a contiguous block of width 9r(2+27r).
- `table_correct`: the executable one-hot table CNF is satisfied exactly when a finite instruction table can be decoded.
- `matches_unique`: the indexed table is unique under a fixed satisfying assignment.
- `selected_action`: the true choice bit is exactly the entry's selected instruction index.
- `encode_matches` and `encode_outside`: any chosen table can be represented by an assignment that preserves all bits outside its allocated block.

The exact table validity formula has

```
9r * ((2+27r)^2+1)
```

clauses, using the existing pairwise one-hot encoding. At r=2 this is 1,008 Boolean variables and 56,466 clauses, verified by executable checks. This count does not include sample traces.

## 3. Next obligation: shared-table trace fitting

The preceding trace compiler encodes a known machine's transitions. The symbolic fitting compiler must instead guard a local case by its *unknown* table entry's selected instruction bit. A sample trace may only use the selected action. All sample traces must refer to that same table; independent copies of the table would make the test unsound.

The remaining proof should show that the joint sample CNF is satisfiable exactly when a single r-state reduced program returns the required answer for every sample within the prescribed clock. A verified UNSAT certificate for this formula would then prove a successful finite trial via the normalization theorem. A model would provide a candidate table, not a general SAT decider.

The aim is to advance beyond the first resource level with certificate-backed symbolic counterexample search. No result here establishes a successful trial for r≥2, and no finite collection of successful levels proves the outer universal quantifier.

P vs NP remains open.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/TrialNormal.lean
lake env lean -DwarningAsError=true PvsNP/SynthesisTable.lean
lake env lean -DwarningAsError=true Audit.lean
```
