# Exact reduced trial space and symbolic transition-table synthesis

[Normal form](PvsNP/TrialNormal.lean) · [Shared table CNF](PvsNP/SynthesisTable.lean) · [Exact SAT trial](PvsNP/CookLevin.lean) · [First threshold](CNF_BOUND.md)

The Cook–Levin theorem now proves equivalence between P versus NP and the fixed CNF trial criterion. The first resource level succeeds at horizon five. Higher levels remain unresolved.

This work targets the finite obstruction strategy: instead of enumerating enormous complete tables, encode one unknown reduced deterministic table and constrain its behavior on a finite collection of inputs. A proof of unsatisfiability for such a fitting problem can certify a finite trial, using the trace-fitting equivalence now established below.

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

## 3. Exact shared-table trace fitting

[Symbolic step](PvsNP/SymbolicStep.lean) · [Labelled trace](PvsNP/SymbolicTrace.lean) · [Joint samples](PvsNP/SynthesisSamples.lean) · [LRAT bridge](PvsNP/SynthesisCertificate.lean)

The symbolic compiler guards each local running case with the selected instruction bit from its *shared* table entry. All other action alternatives are disabled. Already halted configurations copy all bits, and out-of-window actions are forbidden. The theorem `SymbolicStep.step_equivalent` proves equivalence to the existing known-machine step formula under a matching table, before assuming any valid rows. Consequently `step_correct` gives exact transition semantics.

The symbolic trace constrains initial state zero, every adjacent row, and a requested final Boolean result. Both accepting and rejecting labels require actual halting; an exhausted computation cannot satisfy either label. The theorem `SymbolicTrace.eval_iff_chain` extends finite-window correctness to both Boolean outcomes.

Each sample has disjoint input, empty certificate and trace blocks. Only the table-choice block is shared. We prove that any satisfying assignment decodes to a single program passing every sample, and conversely that any one passing program extends to a satisfying assignment preserving previous blocks. In particular:

* `SynthesisSamples.compile_correct`: satisfiability iff one reduced program returns every requested result within the individual clock.
* `unsat_implies_trial`: a finite UNSAT instance with valid CNF labels, resource clocks and length bounds implies the original finite trial.
* `trial_iff_unsat`: for r>0, the complete finite trial is equivalent to unsatisfiability of one executable shared-table CNF containing all words of the relevant lengths. The labels are computed by finite certificate search, not by a presumed efficient SAT algorithm.

The compiler is exact but not yet efficient: the underlying case enumeration includes all three head positions, all three read symbols and every instruction, with complete row updates. At larger horizons this is too large to run directly. Factoring read-symbol selection, action choice and independently updated fields is the next engineering obligation.

## 4. Certificate-backed verification

The conversion to Lean's standard SAT formula preserves every literal and clause in order, with `model_iff_eval` establishing semantic equivalence. The standard DIMACS exporter uses positive identifiers (one plus each internal zero-based index). `verify_sound` transfers the soundness theorem of Lean's standard LRAT checker to this exact formula, and `verified_trial` transfers a successful checker proof to the finite trial with validated labels and clocks.

The reproducible smoke instance has 277 variables and 7,639 clauses. It requires a zero-clock computation to halt true, so is deliberately UNSAT and does **not** meet the finite-trial clock. CaDiCaL generated an LRAT certificate, and Lean's checker accepted it. The smoke test also gives an independent kernel proof of unsatisfiability via `compile_correct`. The executable checker acceptance is not itself a kernel-reduced proof of a new trial; a future actual trial must establish the checker result in the kernel or use a separately audited certificate reconstruction path.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true tests/SynthesisCertificateSmoke.lean
lake env lean --run tests/SynthesisCertificateSmoke.lean export /tmp/synthesis.cnf
# CaDiCaL exits 20 on UNSAT.
cadical --lrat --no-binary /tmp/synthesis.cnf /tmp/synthesis.lrat
lake env lean --run tests/SynthesisCertificateSmoke.lean check /tmp/synthesis.lrat
```

No new resource level r≥2 is proved here. Even a successful finite collection of levels would not establish the universal quantifier required to separate P from NP. P vs NP remains open.
