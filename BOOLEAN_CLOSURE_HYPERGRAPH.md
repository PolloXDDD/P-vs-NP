# Dynamic degree barrier for simple uniform hypergraphs

The binary-clause result in [BOOLEAN_CLOSURE_THRESHOLD.md](BOOLEAN_CLOSURE_THRESHOLD.md)
extends to arbitrary clause width d. This is a lower bound for the
independently specified normalized polynomial-calculus proof format
over F₂, not for arbitrary algorithms.

## Top signature theorem

[BooleanClosureHyperedgePolys.lean](PvsNP/BooleanClosureHyperedgePolys.lean)
expands the signed clause falsity polynomial as a list of monomial
occurrence supports. The full occurrence list appears once at the
head; every other support has strictly fewer entries than the clause.
Lean proves this expansion equivalent to the actual Boolean quotient
polynomial and derives its top coefficient. The same argument
applies to a product with one literal factor. If the factor refers to
a variable already in the clause, the product is equivalent to the
original falsity polynomial or zero.

[BooleanClosureHypergraph.lean](PvsNP/BooleanClosureHypergraph.lean)
defines a simple uniform family: every clause has exactly d distinct
in-range variable indices, with no repeated unordered index set.
Its unique degree-d monomial is determined by that index set. Two
different clause rows cannot cancel their respective unique top
coordinates to a constant. Under a fixed multiplier referring to
an external variable, each nonincident hyperedge gives a unique
degree-(d+1) overflow coordinate (removing the multiplier index
recovers its original support). Therefore a legal combination
cannot use a nonincident row. Every legal incident product remains
in the original span.

For positive d, Lean proves:

- `uniform_simple_fixed`: the original row space is already the
  exact degree-d dynamic fixed point.
- `uniform_simple_no_refutation`: no numbered degree-d refutation
  exists for such an input, SAT or UNSAT.
- `uniform_simple_detect_false`: the automatic detector cannot
  derive constant one at this cap.

These statements include all sign patterns and every uniform
width, not just bounded experimental samples.

## Explicit UNSAT families at every width

[BooleanClosureHypergraphExamples.lean](PvsNP/BooleanClosureHypergraphExamples.lean)
constructs simple uniform UNSAT formulas at all widths d≥2.

To lift a width-d clause C, allocate a private block of d+1 fresh
variables z₁,...,z_{d+1}, replace C with the d+1 clauses

    C ∨ z₁, ..., C ∨ z_{d+1}

and one clause

    ¬z₁ ∨ ... ∨ ¬z_{d+1}.

If C is false, the extensions require every zᵢ true, contradicting
the guard clause. Across original clauses use disjoint fresh blocks.
Within each block the extension supports are different and the
guard contains only fresh variables. The construction preserves
unsatisfiability while producing exactly width d+1 distinct-variable
clauses and distinct unordered support sets. Lean verifies all
these properties, including allocation bounds.

Start with the opposed one-variable units. Iteration produces:

| Width d | Variables | Clauses | Degree-d refutation |
| ---: | ---: | ---: | --- |
| 2 | 5 | 6 | none |
| 3 | 23 | 24 | none |
| 4 | 119 | 120 | none |
| 5 | 719 | 720 | none |

The exact symbolic recurrence proves (d+1)! clauses and (d+1)!−1
variables for every d≥2, where the project defines factorial by
primitive recursion. The main theorem `width_cap_incomplete`
shows that for every d≥2 there exists an unsatisfiable simple
uniform width-d CNF with no accepted proof at degree d. In particular,
`width_three_incomplete` supplies a 3-CNF for which the degree-three
calculus is incomplete even though every input clause is admitted.
Full-degree completeness from the preceding round still applies.

The lower bound is only in this proof system. In this family the
required degree grows at least with clause width; this does not
establish unbounded required degree for fixed-width 3-CNF, nor any
superpolynomial time lower bound for unrestricted SAT solvers.
P vs NP remains open.

## Verification

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/BooleanClosureHypergraph.lean

The regression constructs widths 2–5 and checks exact dimensions,
distinct support sets, unique in-range variables, and clause widths.
It checks the width-two lifted formula against every original
assignment and the automatic degree-two detector. It also checks
24 additional simple uniform CNFs (all SAT in this particular sample)
for exact closure at their given widths. The UNSAT proof and
degree obstruction for the full lifted family are uniform Lean
theorems, not inferred from the finite tests.
