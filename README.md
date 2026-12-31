# P vs NP in Lean 4

**The question remains open in this project.** The [definition of `PEqualsNP`](PvsNP/Classes.lean) states equality in an explicit machine model. We prove known results and examine why a straightforward strategy does not establish the reverse inclusion.

[Analysis of gln](GLN.md) · [Declaration inventory](inventory.txt) · [Binary dictionary](LOOKUP.md) · [Axiom audit](Audit.lean)

## Cook–Levin and the fixed SAT criterion

[The formal theorem](PvsNP/CookLevin.lean) proves **NP-completeness of the concrete CNF language** for the [verified polynomial reductions](REDUCTIONS.md). The [time proof](SAT_TIME.md) uses the existing compiler and its exact dense numbering. It links a polynomial-time printer to an arbitrary original decider and counts their combined cost on a single work tape.

The remaining question can be stated using one fixed eleven-state verifier. Lean proves `¬ PEqualsNP ↔ ∀ r, ∃ t, CNF.CNFTrial r t`. Each individual trial is decidable. The all-level statement is open.

## A separation under a restricted time budget

For the [NP-complete SAT language itself](CNF_BOUND.md), every fixed deterministic machine fails within n+⌊n/(256·⌊log₂ n⌋)⌋ queries on a canonical formula of **every sufficiently large length n**. The certified lower bound still allows a larger linear time budget. A separate [ten-word obstruction](CNF_BOUND.md#the-exact-first-threshold) proves the exact first threshold, `CNFTrial 1 t ↔ 5 ≤ t`.

The [time-space tradeoff](TIME_SPACE.md) holds on a common sequence of canonical unsatisfiable words. The [cumulative version](CUMULATIVE.md) allows erasure. Even after [deleting the most expensive ⌊n/4⌋ crossings](TRIMMED.md), the remaining crossings of the middle region must carry a total charge of at least n²/(1024 ⌊log₂ n⌋). The [nonblank-cell bound](SPARSE.md) shows that a linear-time rejection requires Ω(n/(log n log log n)) simultaneously occupied cells at crossings of more than n/4 distinct boundaries, for fixed control and a fixed linear time constant. These bounds still permit polynomial time.

The [single-cut capacity theorem](CUT_CAPACITY.md) explains the logarithm in this approach. Among prefixes of length at most n, the maximum number distinguishable by shared suffixes is 2^Θ(n/log n). The upper bound includes arbitrary binary inputs. The lower bound uses canonical formulas of one common total length.

[The tree version](TREE.md) shares prefixes and yields a gap proportional to input length. A verifier halts in n+1 steps, whereas every decider without a certificate fails within n+⌊n/128⌋ steps on arbitrarily long inputs. The precise statement is [`separation_at_fixed_rate`](PvsNP/Tree/LowerBound.lean).

**The tree language is in P.** A [25-state decider](PvsNP/Tree/Deterministic/Correct.lean) establishes the upper bound max(3, ⌊10n/3⌋) without a certificate and in the same model. This limits the scope of the preceding gap.

[The dictionary problem](LOOKUP.md) has a ten-state verifier that always halts in n+1 steps. For every decider without a certificate and every constant c, there are arbitrarily long inputs on which it fails within n+c steps. The [quantitative proof](PvsNP/Lookup/LowerBound.lean) bounds the information the tape heads can access before the time budget is exhausted. A larger polynomial time budget remains possible.

## Verified results

| Declaration | What it establishes |
| --- | --- |
| [Machine.blind_run](PvsNP/Machine.lean) | A machine ignoring its second tape reproduces execution with an empty certificate for every configuration and step budget. |
| [Decides.verifies](PvsNP/Classes.lean) | The transformed decider verifies the same language with the same time polynomial and any certificate-length bound. |
| [p_subset_np](PvsNP/Classes.lean) | P ⊆ NP. The empty word suffices as a certificate. |
| [empty_certificate_iff](PvsNP/Classes.lean) | The class with maximum certificate length zero coincides with P. |
| [InP.complement_mem](PvsNP/Complement.lean) | Reversing the halting answer preserves time and decides the complement. |
| [p_subset_coNP](PvsNP/Complement.lean) | P ⊆ coNP. |

### From local conditions to a global result

**[Higher-order affine coverage and adaptive certificates](AFFINE_BONFERRONI.md).** The full finite alternating hierarchy is kernel-verified: odd orders upper-bound the forbidden union, even orders lower-bound it, and an empty next level certifies exact counting. A shared table avoids recomputing lower levels and gives fixed-order polynomial intersection-request bounds. Sound constructive witnesses carry the signed charges, and a certified scanner selects the first decisive order rather than assuming monotonicity. A 64-variable example with three-way overlap has exactly 3*2^60 solutions and tested construction/extraction charges of 38 and 100. Arbitrary depth can remain exponential.

**[Canonical weighted affine intersection levels](AFFINE_WEIGHTED.md).** Indexed intersections with identical canonical keys now share a single integer coefficient. The weighted table is proved equivalent at every order, with exact counts and constructive witnesses obtained without expanding multiplicities. In a 31-event dependent family, the middle level has one stored key rather than 300,540,195 indexed intersections; the full table uses 1,515 entries. An independent family still has exponentially many distinct keys. A separate three-hyperplane identity proves that equal-key consolidation alone is not the full algebraic compression available.

**[Cross-key affine inference and projected Walsh contraction](AFFINE_FOURIER.md).** Exact three-event coverage merges overlapping, distinct affine keys; shared-row conditioning separates a free half from the remaining constrained half. Walsh convolution is a different exact algebra with a verified zero-frequency count. A Gaussian suffix-kernel filter removes frequencies that cannot cancel, preserving the final scalar. The 31-event dependent family contracts to a single forbidden half-space; a 64-event independent hub has projected peak two rather than an exponential intersection hierarchy. Arbitrary-CNF polynomial time is not established.

**[Spectral boundary dimension and executable cost](AFFINE_BOUNDARY.md).** The actual projected frontier at every clause cut has at most 2^b keys, where b is the Gaussian dimension of the common annihilator of prefix and suffix kernels. Integer mass, raw products and normalization comparisons are bounded; cached suffix kernels and streamed restriction rows avoid repeated normalization and large initialization. An all-size theorem shows that separated duplicate units attain exactly 2^n keys, while measured adjacent orders stay at two. The 128-variable independent hub maintains peak two with exact count 2^127+1. This is structural, not a general P versus NP result.

**[Contextual spectral contraction on clause trees](AFFINE_TREE.md).** A contracted subtree is interchangeable with its full polynomial in every compatible exterior spectral context. The retained coefficients, exact count, Gaussian width bound, measured raw products and greedy leaf permutations are verified. The separated duplicate-unit family previously required 2^n retained keys; an explicit paired tree provably retains at most two for every n, with linear internal product/comparison charges. This avoids that representation obstruction, not the general complexity problem.





**[Exact spectral dimension and rank-only ordering](AFFINE_RANK.md).** Finite Walsh orthogonality proves the exact identity b = n + d(intersection) − d(prefix) − d(suffix). The cached primal greedy selector removes dual normalization, while ordinary CNF scores reduce to shared-variable counts without Gaussian elimination; both produce exactly the previous contraction tree. An explicit dense family has rank² ≥ floor(n²/3) at a cut of every binary contraction tree but exactly one solution, proving that large interface dimension is not a general hardness certificate.

**[Semantic reduction and original-coordinate witnesses](AFFINE_SEMANTIC.md).** Collect unit equations, substitute canonical free coordinates, normalize residual clauses, and repeat after affine union inference before spectral counting. The exact model count and every returned witness are verified in the original coordinates. The previous dense all-tree rank obstruction collapses to zero free coordinates and no residual clauses for every size; 4,096 clauses are tested. A separate relative-codimension identity proves that no forced unit remains after pair inference, and count-guided witnesses need at most one additional exact-count query per free variable. General polynomial complexity remains open.

**[Affine coverage certificates and constructive witnesses](AFFINE_COVERAGE.md).** Gaussian pair intersections yield a certified improved union bound and an exact decision for every reduced problem with at most four original affine-form clauses. A complete multiplicity-two test gives exact second-order model counts. Carrying selected intersection charges through complementary affine cuts constructs witnesses whenever the improved bound or exact pair certificate succeeds, with polynomially many intersection requests. Six affine planes extended to 64 variables give exactly 2^61 solutions and a tested witness with charge 82. Arbitrary residuals retain the exact general fallback.

**[Affine union inference and density certificates](AFFINE_INFERENCE.md).** Exact forbidden-space unions infer new affine equations even across different literal forms. Each forced equation decreases the feasible dimension and no step increases the event count. Reduced states retain only events of codimension at least two; every state with at most three events is certified SAT by a cardinality bound without signed contraction. A four-line partition is a verified UNSAT fixed-point counterexample, so general complexity remains open.

**[Affine hyperplane fusion and rank-aware clause cuts](AFFINE_FUSION.md).** Exact partition identities merge equal-weight parallel cosets and cancel an opposite-weight codimension-one child into its sibling. Both guards are proved complete for their stated classes. Direct clause complements emit exactly the rank increase when the failure event is consistent. The actual signed-only unit-affine trace retains at most one space for every size, even without projection; on a tested 3-by-3 grid, projected peak entries decrease from 72 to 11. General polynomial complexity remains open.

**[Canonical affine cancellation and ordered projection](AFFINE_FRONTIER.md).** A complete canonical key identifies affine systems exactly when their full model sets coincide. Signed intersection frontiers merge equal keys, discard contained false-event spaces, and project expired coordinates with verified one- or two-element fiber multiplicities. An actual consume/expire trace for independent units has at most two entries at every stage for all sizes; the tested reverse-order 128-variable instance also peaks at two. General live-frontier bounds remain open.

**[Affine extraction and dual nonlinear residual search](AFFINE_DECISION.md).** Verified Boolean simplification, complete bounded-scope parity detection, Gaussian elimination, and reusable affine parameterization reduce SAT to its nonlinear residual. The residual can be decided either by enumerating independent bits or by inclusion-exclusion over false-clause events, each of which is an exact affine system. The 300-variable linked-class examples need only eight seed words; a 600-variable example with 300 free coordinates and two nonlinear clauses is counted using four Gaussian leaves; a 12-by-12 odd-charge Tseitin grid is rejected with an independent XOR-row contradiction. Arbitrary CNFs retain the exact modular fallback; general polynomial time remains open.

**[Projective normalization and a certified compressor interface](PROJECTIVE_CONTRACTION.md).** Unit-proportional unary weights normalize to the same direction over composite or prime moduli when a component is a unit. Extended Euclid replaces modular inverse enumeration; exact gcd extraction handles nonunit pairs. A generic residue-preserving compressor interface yields three verified SAT evaluators. On the tested 8-by-8 grid, the projected-term peak of ordinary weighted contraction falls from 229 to 88, with identical exact count. General time and term bounds remain open.

**[Weighted unary-product contraction and exact pooling](UNARY_CONTRACTION.md).** Terms differing in one unary vector fuse without inverses, and a verified first-difference search reaches a local fixed point. A connected n-arm ternary hub CNF has exact count 3^n+4^n and a proved two-term weighted midpoint representation, avoiding the direct 2^n cylinder expansion of its nonconstant branch. The 1,001-variable instance peaks at two projected terms in the tested small-modulus query. The general residue-state complexity remains open, and the composite-modulus full-indicator rank obstruction still applies.

**[Modular cylinder contraction without boundary-table expansion](RANK_CONTRACTION.md).** A sum of sparse rank-one cylinders represents contracted factors without materializing their full tables. Every first 2-CNF bucket needs at most two terms; the tested 100-variable positive clique (4,950 clauses) peaks at two projected terms throughout. A new finite residue-combination proof extends the triangular-minor lower bound for exact full pointwise grid indicators to *every* nontrivial modulus, including composite ones. The scalar contraction may evade that specific representation obstruction, but its general term count and machine runtime remain unresolved.

**[Certified modular sum-product contraction](RESIDUE_CONTRACTION.md).** Compact input clauses become residue-valued finite factors only when contracted. Exact modular independence tests and unit-pivot rank-one splitting can shrink connected boundary tables over a prescribed small modulus even when the integer count function retains all its dependencies. A verified adaptive variable order reduces the peak boundary of a 100-leaf star from 100 to one, and constant-zero residue factors permit early termination. The clique projection still forces exponentially many rows before compression; this does not establish general polynomial SAT.

**[Deterministic small-modulus SAT criterion](MODULAR_COUNT.md).** A single integer point modulo an odd modulus recovers the exact model count. An elementary finite-difference proof then shows that the n+1 odd moduli 2n+3 through 4n+3 detect every positive count on n variables. Executable weighted and grouped evaluators are proved correct, including a grouped implementation that reduces scalar operations at each merge and projection. This replaces large integer arithmetic by logarithmic-bit residues and a polynomial number of specified evaluations; the complexity of the general state search is still open.

**[Boolean quotient and weighted identity testing](BOOLEAN_POLYNOMIAL.md).** Exact CNF arithmetization, unique square-free normal forms, Möbius coefficient bounds and a weighted clause-event evaluator are proved in Lean. A finite integer-grid root bound gives a conditional one-sided-error SAT route if the extension can be evaluated efficiently. One wide clause has exponentially many monomials but a compact exact scalar evaluation. Neither the efficient general evaluator nor deterministic P vs NP is resolved.

**[Dynamic row-histogram quotient](SIGNED_GROUPS.md).** Variables with equal remaining coverage masks become exchangeable for the scalar signed transform. Their permission histograms merge when suffix rows become equal; expired groups are summed out exactly. A fixed shape of g row types has at most (n+1)^(2g) keys and coefficients of O(n+k) bits. The verified structural solver reduces 256 projected states to nine in the eight-variable units-then-OR example. General polynomial time is not established.

**[Signed frontiers and past/future boundary projection](SIGNED_FRONTIER.md).** Equal domain keys merge by adding signed coefficients; expired variables are summed out exactly. The scalar transform has at most 3^b states at a stage with b observed, still-live variable rows, and coefficient magnitudes have O(n+k) bits after k processed clauses. The result is a verified structural algorithm, not a uniform polynomial-time bound.

**[Signed algebraic counting and independent components](SIGNED_COUNT.md).** An exact integer inclusion-exclusion identity over uncovered-clause events gives model counting without materializing assignment masks. A verified domain recursion cancels identical child states and prunes impossible events. Repeated unit clauses need exactly 2m+1 nodes rather than 2^m terms. Independent factors multiply, and an executable component decomposition is proved exact for every CNF. This yields structural speedups, not a general polynomial-time bound.

**[Exact dominance pruning and its limits](DOMINANCE.md).** An executable antichain search retains only maximal clause-coverage masks, preserving satisfiability for every CNF. Positive grids collapse to one maximal mask; opposed singleton pairs have exactly 2^n surviving masks and polynomial encoded input length. A quantified theorem excludes every polynomial frontier cap for this algorithm, not for arbitrary SAT algorithms.

**[Compact universal branching and paired coverage tables](UNIVERSAL.md).** Two states per clause represent every CNF exactly with universal acceptance; a concrete quadratic-size encoded coverage table preserves shared-word nonemptiness. The power-set simulation is exact, and the grid family provably reaches exponentially many distinct masks for every order. Independent clause witnesses do not imply a common word. This isolates the unresolved SAT decision step without a representation-size assumption.

**[Explicit all-order superpolynomial diagram width](GRID_WIDTH.md).** The positive 2-CNF of the n-by-n grid requires exact deterministic ordered diagram width at least 2^ceil(n/8) under every variable permutation. Balanced cuts construct sufficiently large induced matchings, and the canonical input has polynomial bit length. A quantified theorem excludes every polynomial width cap for this representation. The graph formulas are trivially SAT, so this is not a lower bound on general SAT algorithms.

**[Shared symbolic interfaces and residual-state lower bounds](DIAGRAMS.md).** Exact finite-state ordered diagrams must distinguish inequivalent prefixes. Block-order equality needs 2^n states whereas an interleaved diagram uses three; parity uses two. A uniform induced-matching and greedy cut theorem extends the state lower bound to positive graph CNFs with bounded neighborhoods and crossing incidence. This concerns exact relation representations, not general SAT runtime.

**[Finite boundary interfaces and exact bucket elimination](INTERFACES.md).** A concrete verified SAT solver joins only the factors containing the eliminated variable and enumerates boundary assignments. At boundary width w, the relation-probe count is at most 2·2^w·(m+k), for m initial factors and k elimination steps. A trivially satisfiable positive 2-CNF clique nevertheless forces width at least n−1 at the first elimination. This is an exact width-sensitive algorithm and representation-specific obstruction, not a general polynomial-time solver or a separation theorem.

**[Exact existential projection and an exponential representation obstruction](PROJECTION.md).** Resolution-based variable elimination is proved exact on every surviving assignment. A linear-clause extended XOR chain (quadratic concrete bit encoding) projects to parity, which requires exponentially many clauses in ordinary CNF without auxiliary variables. The lower bound survives semantics-preserving cleanup. This is a representation obstruction, not a separation of P and NP.

**[Residual SAT, witness extraction, and local-to-global compatibility](LOCAL_TO_GLOBAL.md).** Exact residual semantics give a verified decision-to-witness self-reduction with at most (n-3)/2+1 canonical CNF queries, each of at most n bits (truncated natural arithmetic). A uniform width-two cycle is globally inconsistent although all subfamilies of any prescribed bounded size are satisfiable. A precise gluing theorem identifies the additional overlap compatibility required. The efficient construction of compatible witnesses is not established.

**[Reduced deterministic trials and symbolic table synthesis](SYNTHESIS.md).** We prove an exact normalization of every machine with at most r states to a zero-start r-state table with only 9r entries and 2+27r actions each. The new finite trial is equivalent to the original one. A single shared-table CNF now exactly represents joint labelled traces, and verified UNSAT implies the original finite trial. The complete finite trial is equivalent to symbolic UNSAT; a standard LRAT checker bridge and smoke tests are included. The grouped edge compiler has a substantially smaller proved clause bound and pointwise model equivalence with the factored implementation. Five two-state candidate tables and full-clock counterexamples are formalized. Separate two-state controls are kernel-verified through lengths five, six, seven, and eight. The strongest witness fits all 504 relevant words and proves that any successful level-two obstruction must have horizon at least nine. An exact smaller certificate search accelerates label generation without assuming an efficient SAT algorithm. The linear-row and compact-field encodings preserve the exact criterion. A second, exact demand-driven search avoids materializing CNF: missing table entries trigger complete case splits, and a determined erroneous trace eliminates all extensions. The search is proved sound and complete and linked to the unbounded Cook–Levin criterion. A uniform exact symmetry proof preserves every clock under state renaming, work-symbol exchange and work-head reflection. The executable orbit reduction has the same result as the unrestricted search. No new positive resource level is proved yet.

**[Time for dense CNF encoding](SAT_TIME.md).** Given a polynomial traversal of the original literal indices, two verified passes produce exactly the existing dense encoding. The proof charges every dictionary lookup.

**[Verified word-program compiler](PRINTING.md).** Assignments, tests and loops compile to fixed finite control. A proved polynomial execution bound for a word program gives a polynomial-time map usable by the original decider.

**[Polynomial-time reductions in the original model](REDUCTIONS.md).** A verified finite-stack transducer can feed an arbitrary original decider. The proof counts both phases on the single work tape. The resulting reductions are reflexive and transitive, and P is closed under their preimages.

**[Finite work alphabets on the binary tape](SIMULATION.md).** Any fixed finite work alphabet can be implemented with constant overhead in the original machine. Lean proves equality of the answers at all scaled budgets, including timeout. A finite family of parallel stacks, with copies and internal blanks, has a verified quadratic simulation on that same tape.

**[Bounded original-machine acceptance → SAT](COMPUTATION_SAT.md).** The executable CNF compiler is now sound and complete for arbitrary machines, input words, certificate-size bounds, and transition horizons. It combines fixed input, genuine variable-length certificates, all actual transitions, and final acceptance. Its output clause and literal counts are bounded by explicit polynomials; the encoded SAT instance has polynomial output length for every NP verifier in the original model. This formalizes the semantic and size parts of a Cook–Levin construction. The [subsequent time proof](SAT_TIME.md) uses this exact encoding.

**[Exact transition and trace CNF](TRANSITIONS.md).** We encode each real local machine transition by guarded Boolean writes and frame copies, with 27qW³+2 cases for W=2B+1 tape positions. Lean proves the CNF equivalent to the actual tick, including halted padding and window errors, and proves polynomial clause/literal bounds. The combined trace formula is sound and complete for a prescribed read-only tape assignment.

**[Finite tableau fields as CNF](ROWS.md).** Executable one-hot and guarded-clause constructors encode each finite snapshot and read-only tape. The row constraints decode to a unique real snapshot, disjoint time rows can share one Boolean assignment, and a polynomial length-selector construction represents exactly the binary certificates within the chosen bound. Explicit clause and literal counts are proved. The [transition proof](TRANSITIONS.md) uses these fields for the local tick-to-CNF translation.

**[Exact finite computation windows](WINDOW.md).** A radius-T tape window reproduces every result of T transitions of the original three-tape machine. Its padded trace has exactly T+1 rows, and acceptance is equivalent to initial, local adjacency and final constraints on that trace. Lean also proves that unknown certificates can be truncated to at most min(b,T+1) bits for a prescribed size bound b. This prepares a polynomial tableau encoding without enumerating tape contents.

**[Verified circuit-to-3-CNF encoding](CIRCUITS.md).** An executable Tseitin transform for ordered circuits with arbitrary unary/binary Boolean truth tables preserves satisfiability in both directions; each gate adds at most four clauses and twelve literal occurrences. Composing with dense renaming gives a quadratic bound on the concrete bit-language representation and a proven accepting run of the eleven-state SAT verifier. The separate [Cook–Levin proof](PvsNP/CookLevin.lean) uses the direct machine tableau.

**[Exact CNF transport and a fixed-verifier separation test](CNF_TRANSPORT.md).** The executable dense renumbering preserves satisfiability and yields an output of at most (2L+4)L+C bits for L literal occurrences and C clauses, with L-bit certificates. We also prove that every accepted input is a canonical encoding of a satisfiable CNF. A single decidable finite obstruction predicate for this fixed 11-state verifier characterizes nonmembership of its language in P; success at all resource levels would separate P from NP. No such all-level success is established.

**[Concrete CNF satisfiability verifier](CNF.md).** We implement an 11-state verifier in the original transition model, prove exact clause semantics, establish a linear transition budget in the explicit unary-return encoding, and prove that the resulting NP language agrees with ordinary CNF satisfiability on canonical encodings. This makes satisfiability concrete without treating a Lean evaluation or an oracle as a machine step.

**[Packed certificates and polynomial cost transport](PACKED.md).** A three-phase machine supports forward certificate readers even after the data ends, by encoding each data bit as a pair and providing a separate blank marker and clock. Lean proves exact simulation, totality for arbitrary tables, and preservation of globally sound forward polynomial verifiers with explicit polynomial certificate expansion. The remaining restriction is the original certificate head: revisiting earlier symbols is not yet supported.

**[Constructively total fuelled verifiers](FUEL.md).** We construct a same-state wrapper using a certificate as a clock, with a proven linear transition budget and no global termination premise on its source. The resulting finite separation test needs no halting-window condition and is monotone in its horizon from the beginning. This is a sufficient strategy, not a solution to the open problem. Effects on arbitrary certificates remain to be addressed.

**[New: stabilization of finite trials](STABILIZATION.md).** For a fixed verifier budget, we prove the existence of a uniform halting horizon and characterize when a row of finite trials becomes permanently true or false. Separation is equivalent to some budget having an eventually true tail in every row; equality is equivalent to every budget having an entirely empty tail of levels. These equivalences do not yet decide P vs NP.

**[Transport to the halting problem](HALTING.md).** We construct an auxiliary machine with only one additional state: a uniform halting cutoff for linearly clocked verifiers would decide blank-input halting. This identifies why extracting an effective compactness horizon is a genuine mathematical obstacle.

[The compactness proof](PvsNP/Compactness.lean) adapts [an argument from gln](GLN.md#from-finite-conditions-to-one-machine). With a fixed state and time bound, if every finite set of inputs admits a correct machine, a single machine works for all inputs. The exact condition for separation appears in `separation_iff_obstructions`. It requires one NP language to defeat every resource level.

The same analysis identifies [two quantifier-order errors](GLN.md#two-ways-to-reverse-the-quantifiers). [The diagonal language](PvsNP/Diagonal.lean) lies outside P, but it has not been shown to belong to NP. Each finite truncation admits a [linear-time decider](PvsNP/Prefix.lean) whose state table depends on the truncation.

### Why deleting the certificate is not enough

In [Examples.lean](PvsNP/Examples.lean), `first` accepts when the first certificate bit is one. For **every** input there exists the valid length-one certificate `[true]`. With `[]`, the same machine always rejects. Lean verifies both facts, and also verifies that the language of all strings belongs to P via a different machine.

Quantifier order matters. In NP, the certificate may depend on the input. Proving that one particular machine fails with an empty certificate leaves open the possibility that another machine decides the language in polynomial time. To resolve the question, one must prove NP ⊆ P or exhibit an NP language outside P.

## Model and scope

- Each input and certificate is a list of bits. There are two read-only tapes and one work tape, infinite in both directions, with a blank symbol distinct from either bit. Tape heads start at position zero.
- The control has finitely many states. Each transition reads three symbols and either halts or writes to the work tape and moves each head by at most one position. The transition table is a function between finite types and is fixed before quantifying over inputs.
- Cost is the number of transition-table queries, including the halting query. The cost of evaluating the Lean interpreter is a different quantity. `none` means the budget was exhausted. Rejection yields `some false`.
- Bounds have the form c(n+1)^k for fixed natural numbers c and k. For P, length means input length and the certificate tape starts empty. For NP, allowed certificate length is bounded as a function of input length, and the verifier must halt for **every** input-certificate pair in polynomial time in their combined length.
- We choose a multitape Turing-machine variant. The project does not formalize its equivalence with an external library or with every formulation of the [Clay Mathematics Institute problem](https://www.claymath.org/millennium/p-vs-np/).

The methodological idea taken from [gln](GLN.md) is to identify the property a change of representation must preserve. Here, equality of executions for every budget gives simultaneous control over answers and time. We do not import gln or assume its theorems are valid.

## Local verification

With Lean **4.34.1** and Lake, run from this directory:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose PvsNP
```

Only the libraries bundled with Lean are used. The first command includes executable tests for tapes, certificates and exhausted step budgets. The second uses `#guard_msgs` to check the axiom dependencies of 14 theorems and inspects all theorem declarations in the `PvsNP` namespace. It rejects local axioms and dependencies other than `propext`, `Quot.sound`, and `Classical.choice`. The third replays the imported declarations in a fresh Lean kernel environment. This checks the written proofs independently of whether the definitions capture the intended problem.
