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

## 5. Factored trace compiler

[Read selection](PvsNP/FastRead.lean) · [Independent updates](PvsNP/FastUpdate.lean) · [Trace layout](PvsNP/FastTrace.lean) · [Joint fitting](PvsNP/FastSamples.lean)

The earlier exact encoder is retained as a reference. The new encoder replaces
the product of head positions, symbols and unknown instructions with an
auxiliary record of only `6 + A` bits per time edge, where `A = 2 + 27q`.
The two three-way symbol selectors read the actual input and work cells; the
action selector is exactly the shared table entry for the actual state and
read symbols. The certificate symbol and head are irrelevant to the lookup.

The updates are independent: each head movement checks its old position and
forces its new position; leaving the finite window is forbidden. A work cell
is written when its own head-membership bit is true and copied otherwise.
The state and result fields are updated, and the certificate head is copied.
A halted row is absorbing. All assertions are actual CNF clauses.

* `FastRead.formula_correct` proves that the auxiliary selectors are exactly
  the evaluated lookup, including halted rows.
* `FastUpdate.formula_correct` proves equivalence to the original machine's
  local transition under valid rows, tape and shared table. `extend_step`
  constructs the auxiliary assignment without changing any outside variable.
* `FastTrace.trace_correct` and `encode_matches` assemble the time-indexed
  lookup banks with disjoint ranges. `FastSamples.compile_correct` proves
  joint fitting in both directions, and `compile_equivalent` proves that the
  optimized and reference formulas are equisatisfiable.
* `FastSamples.trial_iff_unsat` and `SynthesisCertificate.verified_fast_trial`
  preserve the exact finite criterion and its LRAT bridge.

The proved clause upper bound for a single factored edge, excluding row
validity and the shared table, is

```
21 + A² + 6W + 9qA + 4R + A(2W + 3R)
W = 2B + 1; R = q + 6W + 3.
```

For q=2 and B=72, this is 171,775 clauses per edge. The corresponding
straightforward enumerative upper bound is approximately 16.1 trillion.
These are bounds, not measured clause counts. The row validity constraints
still use quadratic pairwise one-hot clauses, and the remaining per-action
update repetition is significant.

The reproducible two-word, one-transition test contains 455 variables and
12,988 clauses. Its LRAT certificate is accepted by the standard checker;
`smoke_unsat` also independently proves the instance UNSAT in the kernel.
Both words begin with the same symbol and have different CNF labels; one
transition cannot distinguish them. This deliberately shortened clock is
not the resource-level clock and does not prove a new finite trial.

```sh
lake env lean -DwarningAsError=true tests/FastSynthesisSmoke.lean
lake env lean --run tests/FastSynthesisSmoke.lean export /tmp/fast.cnf
cadical --lrat --no-binary /tmp/fast.cnf /tmp/fast.lrat
lake env lean --run tests/FastSynthesisSmoke.lean check /tmp/fast.lrat
```

Next: factor instruction fields (move, write, next state and halt) rather
than repeating updates for every action, replace quadratic row one-hot
validity with a linear-size representation or a proved inductive invariant,
and reconstruct actual finite UNSAT proofs without native axioms.

## 6. Grouped instruction fields and actual two-state synthesis

[Grouped updates](PvsNP/GroupedUpdate.lean) · [Trace](PvsNP/GroupedTrace.lean) · [Samples](PvsNP/GroupedSamples.lean) · [Linear one-hot](PvsNP/LinearOneHot.lean) · [Two-state witnesses](PvsNP/TwoStateWitnesses.lean)

A selected action is one-hot. Therefore a field is active precisely when
all action variables outside its group are false. We use this equivalence
to group the next state, input movement, work movement, write symbol,
continuation and halt result. Each group generates its update once,
without adding any variables to the previous layout.

Theorems `guard_correct`, `field_correct`, `fields_correct` and
`updates_equivalent` prove this transformation against the factored
reference. `GroupedSamples.model_equivalent` is pointwise equivalence
on the very same assignment, not just existential equisatisfiability.
The finite-trial and certificate-transfer theorems remain unchanged in meaning.

The new proved per-edge clause bound (again excluding the row and table
validity constraints) is

```
24 + A² + 41W + 9qA + 8R + q².
```

At q=2, B=72 this is 17,117 clauses, compared with the former bound of
171,775. Group guards are longer, so this is a reduction in clause count,
not necessarily the same reduction in encoded bytes.

The new `LinearOneHot` module also establishes a fresh-prefix encoding
with exactly 1+3n clauses for an n-way choice, instead of 1+n².
`formula_sound` proves any model selects exactly one member; `extend`
constructs a satisfying extension from any original one-hot model.
This module is not yet wired into the row layout.

### Actual resource-clock and counterexample-guided experiments

The two-state trial clock is 2(n+1)². We exported the actual-clock sample
set {10000 (true, 72), 100 (false, 32)} using the grouped compiler:
85,626 variables and 6,766,020 clauses (297 MiB DIMACS on disk, rounded).
CaDiCaL with LRAT output was interrupted by a 90-second timeout; it
reported **neither** SAT nor UNSAT within that limit. The trace is not an
UNSAT certificate.

A separate candidate search used a clock cap of twelve transitions.
A SAT model at this shorter clock can be checked at the full clock;
UNSAT at the shortened clock would not imply a real trial. Three
successive finite sample sets produced SAT models:

| Samples | Clauses | Tested words (lengths 3–7) | Incorrect/timeout |
|---|---:|---:|---:|
| 10000, 100 | 267,940 | 248 | 24 |
| Previous + 00000 | 373,677 | 248 | 142 |
| Previous + 000, 0000, 11000 | 690,888 | 248 | 75 |

The candidate tables are preserved in `TwoStateWitnesses.lean`. Lean
proves their sample outputs and their respective false positives on
00000, 000 and 1000 at the **full** resource clock, using kernel-evaluated
proofs. These refute individual candidates, not the entire two-state pool.
The failure counts are executable diagnostics, not a universal lower bound.

Reproduce using the CLI:

```sh
lake env lean --run tests/GroupedTrial.lean short:12 2 /tmp/candidate.cnf 10000 100
cadical /tmp/candidate.cnf > /tmp/candidate.model
lake env lean --run tests/GroupedTrial.lean candidate 2 /tmp/candidate.model 7
lake env lean --run tests/GroupedTrial.lean export 2 /tmp/actual.cnf 10000 100
```

The next resource-level bottlenecks are the quadratic row validity
formula and long group guards. Neither P=NP nor P≠NP has been established.

## 7. Linear head validity, materialized fields and the two-state threshold

[Linear rows](PvsNP/LinearRows.lean) · [Linear samples](PvsNP/LinearSamples.lean) · [Field bits](PvsNP/FieldBits.lean) · [Compact samples](PvsNP/CompactSamples.lean)

The three head-selection blocks in each row now use the proved linear
one-hot encoding. The prefix values are forced by any satisfying model
(`LinearOneHot.prefix_forced`), and one disjoint bank of 3(W+1) bits per
row represents them. The exact row clause count changes from
q²+3W²+10W+14 to **q²+19W+14**. In particular, for q=2, W=145,
64,543 clauses per row become 2,773. The new sample compiler preserves
the shared deterministic program semantics, including the real clock.

The compact compiler also stores q+12 field predicates per time edge.
Each selected action determines their truth values. The longer complement
guards are replaced by a two-literal running-and-field guard. Theorems
`FieldBits.lookup_correct`, `formula_correct`, `CompactTrace.trace_correct`
and `CompactSamples.compile_correct` establish exact semantics.
`FieldBits.clause_bound` adds (q+12)A to the grouped edge clause bound,
in exchange for much shorter update clauses.
`verified_compact_trial` transfers checked LRAT unsatisfiability to
the original trial with valid samples and resource clocks.

### Full-clock synthesis

The earlier two-word instance (10000, 100) was re-exported at its
actual clocks using the linear-row compiler: 1,857,840 clauses instead
of 6,766,020. CaDiCaL returned SAT. Its fourth candidate table has a
kernel-proved false positive on 1000. Adding that counterexample and
using the compact compiler produced an actual-clock instance with
176,763 variables, 2,739,947 clauses and a 67 MiB DIMACS file. It also
returned SAT. The fifth candidate passes all three samples at their
full clocks but incorrectly accepts 000; this is proved in Lean.

A short-cap seven-sample experiment additionally returned SAT; the
candidate failed 144 of 248 tested words through length seven. Finite
candidate discovery is not equivalent to successful finite refutation.

### A new exact negative result for the finite criterion

A lightweight heuristic table search (`tools/two_state_hill.cpp`)
found the control `TwoStateWitnesses.throughFive`. Independently of
the search algorithm and its training labels, Lean's kernel proves
`throughFive_check`: the actual program fits **every one of the 56
words of lengths three through five** with the actual CNF labels and
resource clocks. The theorem `not_trial_five` follows:

```lean
theorem not_trial_five : ¬ CNF.CNFTrial 2 5
```

By monotonicity, `not_trial_at_most_five` excludes every smaller
horizon as well. Therefore any successful finite obstruction at
resource level two must have horizon **at least six**. This differs
from level one, whose exact threshold is five. It is not a proof
of a general polynomial-time decision procedure, or a proof that
the level-two row is empty at every horizon.

Reproduction:

```sh
lake env lean -DwarningAsError=true PvsNP/TwoStateWitnesses.lean
lake env lean --run tests/CompactTrial.lean export 2 /tmp/compact.cnf 10000 100 1000
cadical /tmp/compact.cnf > /tmp/compact.model
lake env lean --run tests/CompactTrial.lean candidate 2 /tmp/compact.model 7
```

P versus NP and the existence of a successful finite obstruction at
resource level two remain open in this project.

## 8. Smaller exact label search and a two-state witness through length eight

The original label generator searches all certificates through the general
verifier bound. For this specific encoding that is unnecessarily costly.
In `PvsNP/FastLabels.lean`, Lean proves that any occurrence of variable
index (j) forces the formula encoding to have length at least 2j+5.
A satisfiable formula of bit length n therefore has an accepting
certificate of length exactly `(n - 3) / 2` (natural-number arithmetic).
This statement covers empty formulas and malformed input via
`language_exact`. The smaller executable search `fastLabel` is proved
equivalent to `LanguageOfCNF` on every binary word, and
`fastSamples_eq` establishes equality of the whole labelled sample list
with the original trial construction. It still enumerates exponentially
many assignments in the worst case.

The external heuristic search now consumes labels and actual resource
clocks exported directly by Lean, rather than relying on hand-written
training labels. Its proposed tables are independently checked by the
kernel. The fast label path exported all 1,016 words of lengths three
through nine, byte-for-byte identical to the original label path.

Three new distinct two-state witnesses were found and proved:

| Maximum word length | Complete sample list | Kernel theorem |
| --- | ---: | --- |
| 6 | 120 | `not_trial_six` |
| 7 | 248 | `not_trial_seven` |
| 8 | 504 | `not_trial_eight` |

In particular, `not_trial_at_most_eight` rules out every level-two
obstruction with horizon at most eight. The length-eight table is
`[8,0,13,19,35,18,53,22,43,1,29,15,28,16,21,28,0,47]`.
These are full-clock checks of both the machine output and the exact
CNF label. This table is **not** a global decider: the word
`100010100` has a false label but receives true, as proved by
`throughEight_refuted` in `PvsNP/TwoStateLimits.lean`. A 1,016-word
experiment through length nine found ten errors in this table.
The particular witness is refuted, not the existence of another
two-state program that fits all length-nine samples.

Reproduction:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run tests/TrialLabels.lean 2 9 > /tmp/labels.txt
c++ -O3 tools/two_state_hill.cpp -o /tmp/hill
/tmp/hill 8 100 < /tmp/labels.txt
/tmp/hill 9 120 < /tmp/labels.txt
```

The search is time-limited, and its results can depend on the run.
The proof of the length-eight witness does not depend on a
successful heuristic replay. The build completed 113 jobs and the
axiom audit passed for 3,206 theorem declarations. No successful
level-two trial or all-resource separation argument has been proved.
P versus NP remains open.

## 9. Exact demand-driven control search

A separate search path dispenses with the shared-table CNF and explores
only table entries actually reached by a sample execution. Its unknown
entry is a branch point, not a rejection. For each partial control
`p : Key q → Option (Index q)`, the evaluator in
`PvsNP/PartialControl.lean` returns either a finished result (including
clock exhaustion) or the first missing transition. Lean proves:

- `done_sound`: every total extension has exactly the same finished result.
- `query_unknown`: a requested entry is genuinely unassigned.
- `pass_sound` and `fail_sound`: completed sample checks transfer to every
  total extension; an erroneous completed trace eliminates the entire
  partial-control subtree.
- `unknowns_decrease`: assigning a queried entry strictly reduces the
  remaining finite set. The initial number of entries is exactly 9q.
- `search_sound` and `search_complete`: the recursive Boolean search
  is sound at any assignment depth and complete when that depth covers
  the remaining entries. Branches enumerate all 2+27q possible actions.
- `solve_correct`: the full search returns true exactly when one
  deterministic table fits every sample.
- `solve_false_iff`: with the exact labels and resource clocks,
  a false result is equivalent to the original `CNFTrial`.

The inspector checks every sample for an already determined failure
before branching, even if another sample has queried an unknown entry.
The assignment-depth bound is distinct from the actual resource clock
of every sample. All simulation is still in the original machine model.
The worst case remains exponential.

`PvsNP/DemandCriterion.lean` connects this exact executable procedure
to the existing Cook–Levin theorem:

```lean
theorem separation_iff_demand :
    ¬ PEqualsNP ↔ ∀ r (hr : 0<r), ∃ t,
      solve hr (CNF.fastSamples r t)=false

theorem equality_iff_demand :
    PEqualsNP ↔ ∃ r, ∃ hr : 0<r, ∀ t,
      solve hr (CNF.fastSamples r t)=true
```

Neither quantified side has been established. Unlike the SAT encoding,
this route needs no external SAT solver or certificate parser.
`PvsNP/PartialRefute.lean` also supplies composable refutation rules
that do not depend on the search's fixed branching order:
`refutes_trace` excludes all completions using one actual erroneous trace,
`refutes_split` combines all choices at any entry, and
`refutes_empty_trial` transfers a full partial-control refutation with
valid samples directly to the finite criterion.

### Experiments

The original ten-input first-level obstruction was reproduced using
the executable Lean search in about 8.4 seconds. The independent C++
mirror (`tools/partial_control.cpp`) explored 49,939 nodes, pruning
48,217, in about 0.014 seconds and reported UNSAT. The full kernel
reduction of this experiment was not completed within 120 seconds;
the previously proved first-level theorem remains the formal result.
Three small smoke results (empty samples, zero-clock failure and
incompatible one-clock outcomes) are independently proved with
kernel reduction in `PvsNP/PartialWitness.lean`.

At level two the C++ search found a full-clock table fitting twelve
selected words (including length-nine positives and negatives) after
15,481,927 nodes, 15,205,453 prunes and about 20.4 seconds. Lean proves
that the proposed table satisfies every selected sample
(`demandCandidate_fits`), and independently refutes the table using
the negative word `000000011` (`demandCandidate_refuted`).
It is not a witness for the whole length-nine horizon. An expanded
eighteen-sample search reached 39,374,848 nodes (38,671,716 prunes)
in 60 seconds and returned INCONCLUSIVE.
Heuristic search through length nine still returned best weighted
score six, not a complete witness. There is no new positive trial.

Reproduction:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run tests/PartialTrial.lean first
lake env lean --run tests/TrialLabels.lean 1 5 > /tmp/first-labels.txt
awk '$1=="10000"||$1=="11000"||$1=="10"||$1=="11"||$1=="100"||$1=="110"||$1=="1000"||$1=="1100"||$1=="01"||$1=="00100"' /tmp/first-labels.txt > /tmp/first-samples.txt
c++ -O3 tools/partial_control.cpp -o /tmp/partial-control
/tmp/partial-control 1 30 < /tmp/first-samples.txt
```

The C++ mirror is experimental, and its UNSAT reports require
independent proof before use in a new trial. A timeout is explicitly
inconclusive. The verified build completed 117 jobs and the axiom audit
passed for 3,285 theorem declarations. P versus NP remains open.

## 10. Uniform symmetry reduction of the control space

The table search includes many descriptions of the same computation.
Three symmetries of the reduced model are now proved in
`PvsNP/ControlSymmetry.lean` for **arbitrary positive state count**:

1. A bijection of the finite states that fixes initial state zero.
2. Exchanging false and true on the work tape while preserving blank.
3. Reflecting the work tape, changing its head coordinate from i
   to -i and exchanging left and right work-head moves.

The input bits, input tape coordinates, certificate tape, and Boolean
halting answers are unchanged. The theorem `config_advance` commutes
the transformed configuration with a real machine step, and
`run_same` / `eval_same` preserve the outcome at **every** clock,
including timeout, rather than only preserving eventual acceptance.

For partial controls, `Neutral` requires each already specified
address and decoded instruction to be fixed pointwise. The
`represent_extension` theorem reconstructs a total table preserving
the actual assigned indices without assuming that the instruction
decoder is injective. The general `refutes_orbit` theorem makes a
restricted branch set complete whenever every excluded action has a
symmetry representative in the allowed set.

`PvsNP/OrbitRules.lean` establishes three safe concrete rules:

- Before any assigned key reads a nonblank work symbol and before any
  instruction writes one, a query reading blank can exclude writes of
  true (false is the representative).
- Before any assigned instruction moves the work head away from stay,
  a new action can exclude left moves (right is the representative).
- If all assigned source and target states lie below a given fresh
  state number, and the new query is also in the named prefix, all
  unnamed target states can be represented by the first fresh one.

These rules apply only under their stated conditions. They are not
global restrictions on all machines.

### Verified executable orbit search

`PvsNP/OrbitSearch.lean` implements the joint color/reflection rule.
The executable checks the assigned portion before every branch.
`allowed_cover` proves that all omitted choices are represented by
a simultaneous symmetry. `orbit_sound` proves that a successful
search has a real fitting completion, and `orbit_refute` proves
that a full-depth failure excludes every completion.
`orbitSolve_eq` proves equality with the unrestricted demand
solver for every sample list. The fresh-state rule is also proved,
but is not yet incorporated into this Lean executable.

`PvsNP/OrbitCriterion.lean` transfers the exact equivalence to
`CNFTrial` and to both unbounded Cook–Levin criteria. No new
assumption is introduced, and the outer resource and horizon
quantifiers remain unresolved.

### Experimental comparison

For the ten-input first-level obstruction, the C++ mirror with
orbit pruning visited 12,826 nodes and pruned 12,364, versus 49,939
nodes in the unrestricted run: about 3.9 times fewer visited nodes.
The Lean executable returned false in about 7.5 seconds, versus
8.4 seconds for the earlier demand solver. The theoretical
correctness proof is uniform; these timings are only local
measurements, not a proof of a worst-case speedup.

The eighteen-sample level-two run with orbit pruning still reached
a 60-second timeout (37,482,496 visited nodes) and reported
INCONCLUSIVE. No new positive trial or complete horizon-nine
witness was found. The experimental C++ mirror optionally also
chooses the most frequent queried entry (35,808 nodes at level one;
35,672,064 nodes before the level-two timeout), but its external results
do not constitute Lean proofs.

Reproduction:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run tests/OrbitTrial.lean first
c++ -O3 tools/partial_control.cpp -o /tmp/partial-control
/tmp/partial-control 1 30 orbit < /tmp/first-samples.txt
```

The build completed 121 jobs with 3,402 audited theorem
declarations. The P versus NP question remains open.
