# Residual SAT, witness extraction, and local-to-global compatibility

This is a separate research direction from the finite machine-table
search in [SYNTHESIS.md](SYNTHESIS.md). It works with the actual CNF
language of the verified [Cook–Levin theorem](PvsNP/CookLevin.lean).
It investigates what a local-to-global principle must preserve to
produce a global SAT witness.

## 1. Exact residual semantics

[PvsNP/Residual.lean](PvsNP/Residual.lean) simplifies a formula under
an arbitrary finite assignment prefix. It removes clauses already
satisfied, removes false fixed literals, and retains empty clauses.
It never changes variable names.

For every prefix and formula, `sat_iff_extension` proves

> The residual is satisfiable if and only if some satisfying assignment
> of the original formula extends the prefix.

The proof is valid for empty formulas, empty clauses, repeated
literals, and arbitrary variable indices. `sat_branch` proves the
two extensions of a prefix cover its possible satisfying assignments.
The bit length of every residual is bounded by that of the original
formula (`formula_length_le`). The original encoding contains both
the forward and return unary path of each index, so for bit length
n every relevant variable index is strictly below (n - 3)/2
(with truncated natural-number division).

## 2. Decision-to-witness self-reduction

[PvsNP/SelfReduction.lean](PvsNP/SelfReduction.lean) implements a
deterministic adaptive algorithm parameterized by a *correct SAT
decision function*:

1. Query the original formula. If it is UNSAT, return no witness.
2. For each variable index through the proven bound, query whether
   the current prefix can be extended with false.
3. Choose false if possible, otherwise true. The exact prefix
   invariant ensures the chosen extension is satisfiable.
4. Return the completed prefix.

`extract_success`, `extract_sound`, and `extract_none_iff`
establish correctness. The returned bit string is checked by the
actual CNF verifier. Every query is an ordinary canonical CNF word.
The full query transcript is explicit.

For an original n-bit formula, let k = (n - 3)/2. Lean proves at
most k+1 queries, each with at most n bits, hence at most
(k+1)n total query bits. The SAT case uses exactly k+1 calls.
These are bounds on the oracle interface, not assumptions that
a query is a unit-cost machine operation.

[PvsNP/SelfReductionCost.lean](PvsNP/SelfReductionCost.lean)
instantiates the decision function using a real deterministic
decider in the project model. If that decider has a transition
budget p(n), the complete transcript has a sum of call budgets
at most (k+1)p(n). The remaining cost of constructing residuals
and linking the adaptive controller into a single machine has
not yet been formalized. We do not claim an unconditional
polynomial SAT search algorithm.

The executable smoke tests use `fastLabel`, an exact but
exponential-time reference, to check both satisfying and
unsatisfying examples.

## 3. Local witnesses alone do not suffice

[PvsNP/LocalObstruction.lean](PvsNP/LocalObstruction.lean)
constructs a uniform family of inconsistent width-two formulas.
For any natural n, there are n equality edges

```text
x0 = x1 = ... = xn
```

and one closing disequality x0 != xn. Each edge consists of two
ordinary 2-CNF clauses.

`full_unsat` proves the whole formula is UNSAT. However, deleting
any edge permits a satisfying assignment: if an equality edge
is omitted, put false on one side of the cut and true on the
other; if the disequality is omitted, a constant assignment works.

The theorem `short_subfamily_sat` proves that every subfamily
of at most n edge constraints is satisfiable.
`short_clause_subformula_sat` strengthens this to **every list of
at most n clauses taken from the full formula**, even arbitrary
individual clauses rather than whole edges. The width-two property
is proved separately.

Consequently, checking satisfiability of all subfamilies of any
fixed cardinality cannot by itself establish global SAT: choose
n at least that cardinality. This is not a lower bound on arbitrary
SAT algorithms, and more sophisticated compatibility or propagation
conditions are not refuted by this example.

## 4. A precise gluing criterion

[PvsNP/AssignmentGluing.lean](PvsNP/AssignmentGluing.lean)
formalizes the missing coherence condition. Given any finite
list of formula pieces, each piece has a local assignment.
The local assignments are compatible if their values agree on
every variable shared by two pieces, with no condition on
unused variables.

`glue_satisfies` proves that compatible satisfying local
assignments yield a satisfying assignment of the union.
`satisfiable_iff_compatible` proves the converse as well:

```lean
theorem satisfiable_iff_compatible (fs : List Formula) :
    Satisfiable fs.flatten ↔
      ∃ u, LocalWitnesses fs u ∧ Compatible fs u
```

The executable variant `glueExec` simply selects the first piece
containing a variable, and `glueExec_satisfies` proves its correctness.
It performs no search for compatible assignments.
`disjoint_gluing` proves a genuine local-to-global special case:
when distinct pieces share no variables, independently satisfying
assignments are automatically compatible.

The cycle example has no such compatible family, even though
all small subfamilies are satisfiable. This is a precise
local-to-global statement inspired by the representation and
gluing perspective discussed in [GLN.md](GLN.md), without
importing or rebuilding that project. The theorem itself is not
a procedure to find compatible local witnesses in polynomial
time. Proving such an efficient construction for arbitrary
CNF, or independently establishing a complexity lower bound,
is the unresolved mathematical problem.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The build completed 126 jobs and the axiom audit passed for
3,506 theorem declarations. P versus NP remains open.
