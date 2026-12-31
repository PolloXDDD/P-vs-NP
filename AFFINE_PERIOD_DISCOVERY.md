# Period discovery without a Walsh spectrum

The previous round characterized the minimum semantic translation
quotient. Exact discovery is itself a difficult problem. Here we
give reductions in both directions between a specified period test
and UNSAT, a solver interface returning concrete counterexamples,
and a sharp lower bound in the period-membership oracle model.

## One direction, then one SAT instance

For any direction k, translation of an affine-form literal simply
changes its offset by the dot product of its mask with k.
`translate_formula_exact` proves the resulting predicate equals
F(a XOR k), for every a. Since XOR by k is an involution, the
period condition is equivalent to the single implication
F(a) => F(a XOR k) on all n-bit words.

For every clause of the translated formula, add the complemented
literals of that clause as units to the original formula.
`period_iff_queries_unsat` proves that all these queries are UNSAT
if and only if k is a period. A formula with m clauses therefore
needs at most m such SAT queries. Each query adds exactly the
length of its selected clause, both in clauses and in literals.

A second construction combines all m queries into one SAT
instance. Introduce m fresh selector variables. Require at least
one to be true, and condition every complemented literal of a
target clause on its selector. The source formula remains
unchanged except for coordinate renumbering. For m clauses and L
literal occurrences, `periodInstance` uses exactly:

- n+m variables (including n original coordinates);
- m+L+1 clauses;
- 3L+m literal occurrences.

`period_instance_sat` proves equivalence between satisfiability
of this instance and non-invariance under k. This holds for every
bounded affine-form CNF, including empty clauses and empty formulas.

`checkedNonperiod` uses the previously verified quotient solver
once and returns either no counterexample (precisely when k is a
period), or an actual original-coordinate a satisfying F(a) but
not F(a XOR k). The proof is independent of a particular exact
solver's implementation. It asserts correctness, not a polynomial
bound for the solver.

## Ordinary CNF and encoded length

Coordinate literals remain coordinate literals throughout both
constructions. `ordinaryPeriodInstance` converts to the explicit
ordinary CNF data type used by the Cook–Levin language. Its
`ordinary_period_language` theorem states that the resulting
concrete input word belongs to the SAT language exactly when a
mismatch exists. With N equal to the original unary-index code
length plus the direction length, the output code length is at most

    (2N+4)N+N+1.

Conversely, adding one ordinary gate variable b and the unit b
gives G(b,a)=b AND F(a). Its gate-flip direction is a period
exactly when F is unsatisfiable. The concrete input code increases
by exactly 2L+5 bits, where L is the original literal count.
These are executable representation-level reductions with
verified output lengths. A transition-count theorem for the
conversion is not included, and no P versus NP conclusion follows.

## An exact black-box obstruction

A deterministic finite adaptive decision tree observes only the
answers to period-membership queries. It does not inspect the input
formula. Consider these two explicit predicates:

- Z(a) accepts only the all-zero n-bit word. Its period space is {0}.
- D_v(a) accepts exactly the two words 0 and v, for any nonzero v.
  Its period space is precisely {0,v}.

Both are ordinary coordinate CNFs. Z is a conjunction of n units.
D_v is the disjunction of two point predicates, distributed into
n² clauses. Its size is polynomial in n. No assumption about a
hidden spectral oracle is needed to construct the examples.

The answer to every possible membership query is identical for the
two predicates except at v itself. Therefore, in a deterministic
adaptive tree that correctly detects whether a nonzero period exists
on this family, the query transcript on Z must include every
nonzero word. Lean proves:

    2^n - 1 <= (t.trace (zeroOracle n)).length

The exhaustive membership scan attains equality. For n=64 the
bound is 18,446,744,073,709,551,615 oracle queries. It is a lower bound
for this exact oracle interface, **not** for an algorithm allowed
to inspect the CNF, nor for arbitrary SAT algorithms.

## Supplied generators

Period directions are closed under XOR. For a supplied list of r
generators, `generator_instances_exact` proves that checking r
single SAT instances for UNSAT validates every vector in the span
(2^r generated words, counted with multiplicity if dependent).
This is a sound certificate for a candidate period space, but does
not prove it maximal or discover generators efficiently.

## Regression

```sh
lake env lean -DwarningAsError=true --run tests/AffineFourierPeriodDiscovery.lean
```

The suite compares the query family and single-instance decision
against direct exhaustive predicate equality, checks concrete
original-coordinate counterexamples, validates the ordinary-CNF
conversion and its code-size bound, verifies the gate reduction,
and tests the two-point oracle family and the exact exhaustive
query transcript.
