# Exact affine extraction, nullity, and nonlinear residual SAT

The preceding modular contraction work solves SAT by computing exact
residues of a model count. Decision SAT can often avoid that calculation.
This contribution combines certified Boolean simplification, Gaussian
elimination over F₂, and a small nonlinear residual. The key is to
separate independent Boolean degrees of freedom from dependent
coordinates before deciding satisfiability.

## Simplification and compact variable names

[DecisionSimplify.lean](PvsNP/DecisionSimplify.lean) removes tautological
clauses and repeated literals, then repeatedly makes a forced unit
assignment or a pure-literal assignment. Each assignment removes at
least one literal occurrence, so the original literal count suffices
as fuel to reach a fixed point. Empty clauses are preserved.

The assignment trail is not discarded: `preprocess_exact` proves
that every residual assignment satisfies the residual formula if and
only if its restored assignment satisfies the original. The separate
`preprocess_sat` theorem proves equisatisfiability, including the
direction from an arbitrary original model. Pure-literal elimination
does not generally preserve the number of original models.

[AffineDecision.lean](PvsNP/AffineDecision.lean) uses a compact list of
distinct names, rather than allocating variables up to the largest
numeric identifier. The renaming is proved to preserve satisfiability
in both directions.

## Certified extraction, not guessed parity

For each distinct sorted variable scope, collect the original clauses
with exactly that scope. For scopes of size at most a chosen cap,
test all Boolean words on that scope. An equation with coefficient
one on each scoped variable and right hand side b is extracted only
if every satisfying word of the group satisfies it. If the group has
no model, both equations may be extracted.

[AffineExtract.lean](PvsNP/AffineExtract.lean) proves a locality
theorem lifting the finite test to *every* assignment. In particular,
`extract_sound` states that any model of the input CNF satisfies
all extracted equations. The check also has an equivalence mode,
`equals_row_exact`, which identifies groups that are exactly affine.
Wide scopes are skipped instead of constructing their exponential
truth tables.

At most two rows are produced per distinct scope. For m original
clauses and cap c, there are at most 2m equations and 2·2^c·m
tested local words (a conservative structural bound). The bound
does not count the cost of scanning groups or evaluating each word.

## Gaussian elimination with a complete parametric witness

[AffineSystem.lean](PvsNP/AffineSystem.lean) implements Gaussian
elimination on finite zero-padded Boolean coefficient lists. A
pivot is added to the other rows whose current first coefficient is
one, then the first coefficient is removed. If there is no pivot,
the coordinate is free. An empty coefficient row with right hand
side one rejects. Back substitution reconstructs a verified witness.
The proof applies to arbitrary finite affine systems.

[AffinePlan.lean](PvsNP/AffinePlan.lean) performs elimination only
once, building a reusable plan. Each free coordinate consumes one
independent input bit; each pivot is reconstructed from its tail.
The important results are:

- `plan_sound`: every word of independent bits reconstructs a
  satisfying assignment to the extracted system.
- `plan_covers`: every satisfying assignment comes from a word of
  exactly the plan's free dimension.
- `Plan.run_injective`: distinct words of that length reconstruct
  distinct assignments.
- `solution_words_exact`, `solution_words_nodup`, and
  `solution_words_length`: a consistent system with k free
  coordinates has exactly 2^k solutions, with an executable
  one-to-one parameterization.

[AffineBounds.lean](PvsNP/AffineBounds.lean) proves that Gaussian
elimination on n columns and r rows uses at most n·r row additions
and at most (n+1)·n·r coefficient/RHS bit additions under the
stated structural accounting. Width decreases on each pass.
This is not a complete original Turing-machine cost theorem.

[AffineCertificate.lean](PvsNP/AffineCertificate.lean) independently
checks a contradiction by XORing the original extracted rows: zero
coefficients and RHS one imply unsatisfiability. It also verifies
the ordinary CNF encoding of a parity equation, by blocking precisely
its violating words.

## The nonlinear residual

An extracted equation which is only implied by a group cannot replace
that group. Only exact-equivalence groups are removed.

[AffineResidual.lean](PvsNP/AffineResidual.lean) proves that, under
the extracted affine system, the reduced nonlinear CNF is equivalent
to the original CNF. Consequently, every free-bit candidate need
only be checked against the remaining nonlinear clauses. If all
groups are affine, the nonlinear residual is empty, and any
reconstructed affine witness is an original model. An inconsistent
affine system can reject without searching any free word.

[AffineForms.lean](PvsNP/AffineForms.lean) goes further: each original
variable is compiled to one explicit affine form in the k independent
coordinates. `Plan.forms_eval` proves that evaluating these forms
reproduces the complete back-substitution result, and
`Plan.forms_bound` bounds every coefficient list by k. The residual
clauses become disjunctions of affine-form predicates. Testing a
candidate no longer requires reconstructing all n original bits.

## Dual exact search: count clause events instead of free words

For a literal over an affine form, making it false is one linear
equation over the free coordinates. Making a whole residual clause
false is a system of such equations.

[AffineCount.lean](PvsNP/AffineCount.lean) proves the exact recurrence

    C(R, []) = 0 if R inconsistent, otherwise 2^nullity(R)
    C(R, clause :: tail) = C(R, tail) - C(R ∪ falsify(clause), tail)

where R is an accumulated affine system. The subtraction is exact
over natural numbers because the second model set is a subset of
the first. This is inclusion-exclusion in an affine solution space,
not independent decisions of inconsistent local clauses.

`count_forms_exact` proves the recurrence equals the direct
assignment count for arbitrary affine-form CNFs. In addition,
`count_residual_cube_count` proves equality to the project’s original
CNF model-count definition before satisfiability-only preprocessing.
It calls Gaussian
elimination at exactly 2^m recursive leaves for m nonlinear
clauses. Thus a formula may have hundreds of affine free
coordinates but only a handful of nonlinear clause events.

The executable `hybridSAT` first tries trivial and reconstructed
witnesses; it rejects inconsistent affine systems. It then chooses
between enumerating 2^k free words or evaluating 2^m clause-event
leaves when the smaller dimension fits the specified budget.
If neither dimension is sufficiently small, it retains the
existing verified modular SAT fallback. Its correctness is proved
for every bounded CNF, and the compact preprocessing wrapper
`decide_hybrid_correct` holds for arbitrary CNFs.

## Executable checks

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/AffineDecision.lean
```

The regression suite compares 100 affine systems with enumeration of
all short words, including exact solution counts and parameterization
injectivity. A separate suite of 100 deterministic seven-variable
CNFs compares decision controllers to the direct model counter and
checks the simplifier's restored assignment on every word. The latter
contains 72 satisfiable and 28 unsatisfiable formulas; all budget
settings and all four decision controllers agree.

A contradictory equality cycle is detected algebraically at sizes up
to 256 variables; the consistent counterpart has one free coordinate.
Tseitin-style constraints on grid edges give the following results:

| Grid | Edge variables | CNF clauses | Equations | Free bits (even charge) |
|---:|---:|---:|---:|---:|
| 2×2 | 4 | 8 | 4 | 1 |
| 4×4 | 24 | 72 | 16 | 9 |
| 8×8 | 112 | 392 | 64 | 49 |
| 12×12 | 264 | 968 | 144 | 121 |

All odd-charge cases reject, and the independent XOR-all-rows
certificate verifies the contradiction. These are finite tests;
they are not a general lower bound for proof complexity.

Mixed examples link n variables into three equality classes.
For n=300 and 596 clauses, only two nonlinear clauses remain,
and eight free-bit words suffice. A 602-clause unsatisfiable
variant leaves eight nonlinear clauses, with the same eight
candidate words. No enumeration of 2^300 original assignments
is needed in either case.

The opposite tradeoff appears in a family of k independent equality
pairs with two wide nonlinear clauses, one excluding the all-false
word of representatives and the other excluding the all-true word.
The exact count is 2^k−2. At k=300 (600 original variables and
602 clauses), there are 300 free bits but only two nonlinear
clauses. The dual recurrence obtains the count with four Gaussian
leaves rather than enumerating 2^300 free words. The test also checks
the k=10 and k=100 instances.

A positive 16×16 graph grid with 480 clauses disappears entirely
under pure-literal preprocessing; the recovered assignment is tested
against the original CNF. Input names 1,000,000 and 9,000,000
compact to two distinct coordinates.

## Scope and next research

All mathematical identities and controller correctness theorems are
kernel-checked. Neither the free dimension k nor the number m of
nonlinear residual clauses is bounded logarithmically for arbitrary
CNFs. The fallback can still require exponential resources. The new
dual count motivates canonicalizing accumulated affine systems and
merging equal intersection spaces rather than repeating the same
Gaussian computation; however, no universal polynomial bound for
that representation or for decision SAT is known. P vs NP remains
open in this project.
