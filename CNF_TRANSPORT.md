# Exact CNF transport: dense renaming, canonical recognition, fixed finite trials

[Renumbering proof](PvsNP/CNFRename.lean) · [Canonical recognition proof](PvsNP/CNFParse.lean) · [Fixed-verifier criterion](PvsNP/CNFTrial.lean) · [Eleven-state machine](CNF.md)

## 1. Removing variable magnitude from the cost

Let F be an arbitrary CNF over natural-number variable names, with L literal occurrences and C clauses. Enumerate the list of L variable names in occurrence order, and replace every name by the position of its first occurrence. Repeated names map to the same position; distinct names map to distinct positions. There may be unused indices, but every assigned index is less than L.

For example, the names 10^45 and 81 can be mapped to 0 and 1 even if evaluating the previous unary encoding directly would be infeasible. The function `dense` performs this transform. Its inverse on used names is lookup in the original occurrence list. The new formula has the same number of literals and clauses and preserves each literal's polarity.

- `rename_sound`: a model of any renamed formula pulls back to a model of the original.
- `rename_complete`: a renaming with a left inverse on the used names also transports models forward.
- `dense_iff_sat`: dense renumbering preserves satisfiability in both directions.
- `dense_index_lt`: every new index is strictly below L.
- `denseCode_correct`: the executable `denseCode` maps any abstract CNF F to the concrete NP language exactly when F is satisfiable.
- `denseCode_size`: the output bit length is at most (2L+4)L+C, independently of original variable magnitudes.
- `dense_witness`: every satisfiable formula has an accepting certificate of exactly L bits after renumbering.
- `dense_bounded_iff`: ordinary satisfiability is equivalent to existence of an L-bit certificate accepted by the fixed verifier in (2L+4)L+C+1 transitions.

The output-size and target verification-time bounds are established in Lean. The mapping is executable and consists of finite equality lookups and output construction. The source representation in this theorem is an abstract list of clauses with natural-number names. A fully formal polynomial-time many-one reduction from a specified binary-index encoding still requires a machine implementing the parser/renumbering, with its own transition-count proof. Output length alone is not a proof of that source-to-target computation time.

## 2. Recognition on every bit string

The earlier correspondence was stated only for canonical formula encodings. We now remove that limitation.

The proof reconstructs each literal from its accepting certificate-head walk. The forward path determines a natural index j. The read at index j must have a value. The backward walk begins at j-1 and must consume exactly j return bits before observing the left blank at -1 and moving back to index zero. A premature or extra return bit cannot be accepted.

- `back_accept_shape`: a successful return path has exactly the required unary length and delimiter.
- `index_accept_shape`: the forward path and return path reconstruct the complete literal index.
- `literal_accept_shape` and `boundary_accept_shape`: reconstruct the literal and clause structure, using shorter remaining suffixes recursively.
- `accepted_is_canonical`: any accepting input is a canonical formula encoding.
- `language_exact`: for every bit string x,

  ```
  LanguageOfCNF x ↔ ∃ F, x = formulaCode F ∧ Satisfiable F
  ```

Thus the concrete bit-language is exactly the language of canonical encodings of satisfiable formulas. This is not merely agreement on promised well-formed inputs.

## 3. A finite test with the SAT verifier fixed

The earlier compactness approach searches over finite pools of verifier tables. For this concrete language, we no longer need that search or a halting test: the fixed 11-state verifier is total by construction.

`CNFTrial r t` is a decidable predicate. For every decider with at most r control states, it requires a word of length strictly greater than r and at most t on which the decider either fails to halt within r(n+1)^r transitions or returns the wrong satisfiability result. Every input, table, and certificate search inside this predicate is finite. The certificate projection defines the exact satisfiability language from Section 2.

Lean establishes:

- `cnfTrial_up`: success persists as the input horizon t grows.
- `cnfTrial_down`: success at a larger resource level implies success at smaller ones.
- `cnf_trials_iff_outside`:

  ```
  (∀ r, ∃ t, CNFTrial r t) ↔ ¬ InP LanguageOfCNF
  ```

- `cnf_in_p_iff_empty_row`: membership in P is equivalent to the existence of a resource level at which no finite horizon succeeds.
- `separation_of_cnf_trials`: if every resource level has a successful finite refutation, then P ≠ NP in the project's defined model.

The criterion gives neither an effective bound on a successful horizon nor a proof that every level succeeds. Nor does it make brute-force testing efficient. All-level success and an empty row are still unresolved. Proving a finite number of successful trials would not settle the problem.

## 4. Research checkpoint and unresolved obligations

The static study of gln motivated two methods: compactness across compatible finite conditions, and explicit transports preserving the properties of interest. Here these methods produce a uniform-horizon theorem, a halting-problem bridge, total fuelled and packed verifiers, a concrete CNF machine, and the exact finite test above. We have not imported, rebuilt, or independently certified gln.

The hard mathematical steps remain:

1. Construct a deterministic polynomial-time decision procedure with a proven transition bound, or prove a refutation for every resource level of the concrete SAT language.
2. To make the complete equivalence with the standard P vs NP question internal to Lean, prove the necessary machine-model and binary-input reduction theorems, including computation cost rather than only output size.
3. Extend the general packed-verifier transport to unrestricted certificate-head movement, or use a different simulation that preserves arbitrary accesses.

No conclusion about P = NP or P ≠ NP is asserted. In particular, linear verification in the encoded length does not provide a deterministic linear-time SAT solver.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/CNFRename.lean
lake env lean -DwarningAsError=true PvsNP/CNFParse.lean
lake env lean -DwarningAsError=true PvsNP/CNFTrial.lean
lake env lean -DwarningAsError=true Audit.lean
```

The sparse-name test uses a 46-digit variable name without constructing its unary expansion, verifies the exact dense formula and encoding length, and executes both acceptance and rejection on the original transition model. All proof modules use only the libraries shipped with Lean.
