# Semantic reduction and original-coordinate witnesses

[The exact rank obstruction](AFFINE_RANK.md) applies even to an
ordered-pair CNF with exactly one satisfying assignment. Rather than
searching for a better contraction tree for redundant constraints,
this stage changes the formula by verified semantic equivalences
before spectral contraction.

## Restrictions as a parameterization, not extra factors

[AffineFourierRebase](PvsNP/AffineFourierRebase.lean) substitutes the
canonical Gaussian seed map into every affine literal, including its
constant term and sign. The old formula on an affine feasible space
and the new formula on the complete free-coordinate cube have
exactly the same model count. Each satisfying seed produces a
satisfying original assignment; conversely, every satisfying
original assignment has such a seed.

[AffineFourierConstantFold](PvsNP/AffineFourierConstantFold.lean)
discards clauses with an always-true literal and deletes always-false
literals. An empty false clause is retained. These transformations
are exact on every assignment, not merely bounded inputs. The residual
clause normalizer then reuses canonical forbidden spaces and dominance
from the earlier inference work.

[AffineFourierSemanticBounds](PvsNP/AffineFourierSemanticBounds.lean)
establishes that the normalized basis of any consistent system has
at most as many rows as the original system. The proof relates rank
increase to the number of first-failure cosets. Thus constant folding,
canonical clause normalization and maximal-event elimination never
increase the total number of literals: `reduced_formula_degree`.
The clause-count bound and pointwise equivalence hold as well.

## Two stages of semantic reduction

[AffineFourierUnitPass](PvsNP/AffineFourierUnitPass.lean) scans for
clauses whose literals are all identical (including repeated units).
Their equations are implications of any satisfying assignment.
They are added to the initial restriction system in one Gaussian
pass, then its free coordinates replace the original variables.
An inconsistent base proves UNSAT.

[AffineFourierPrepared](PvsNP/AffineFourierPrepared.lean) takes the
remaining formula through the existing pair or triple affine union
inference. A second verified parameterization removes the newly
forced affine directions, preserving both model count and witnesses.
The residual solver sees only the free coordinates of that base,
not all of the equations duplicated in its original event bases.

[AffineFourierRelativeEvent](PvsNP/AffineFourierRelativeEvent.lean)
proves a more precise result. For a nonempty forbidden space
contained in its feasible base, pulling the event into base seeds
preserves the forbidden space's dimension. Its normalized relative
clause length is exactly

    free(base) - free(event).

The alternative direct relative reconstruction has the same residual
predicate. After pair inference reaches its certified reduced state,
every clause of this relative reconstruction has at least two
literals: no codimension-zero contradiction or codimension-one
forced half remains. This is an invariant of that reduction, not
a completeness theorem for arbitrary CNF.

## Exact witness extraction

[AffineFourierSeedWitness](PvsNP/AffineFourierSeedWitness.lean)
fixes the first coordinate in every affine literal, folding its
coefficient into the constant term. It proves the counts of the
two complementary residual formulas sum to the original count.
Given a positive count, the solver queries just the false branch;
if its count is zero, the true branch is positive. There is no
need to explore both branches. With $d$ free variables this gives
at most (d) further exact-count queries after the initial count.

[AffineFourierFreeTail](PvsNP/AffineFourierFreeTail.lean)
stops querying once the residual formula is empty, fills the
remaining free coordinates with zero, and proves it chooses
the same seed as the unshortened procedure.

[AffineFourierSemanticSolve](PvsNP/AffineFourierSemanticSolve.lean)
combines the two stages with a spectral count, the count-guided
witness path, and the two seed maps back to the original coordinates.
The theorem `semantic_solve_correct` establishes all three facts:
the returned count is exact, any returned witness satisfies the
original restriction system and formula, and no witness is returned
if and only if the count is zero. This theorem is unconditional
for every bounded input in this affine representation; the
complexity of the exact count queries is not bounded polynomially.

## Defeating the dense rank example

[AffineFourierDenseReduction](PvsNP/AffineFourierDenseReduction.lean)
formalizes an all-size reduction of the previous dense family with
$n^2$ ordered clauses, including diagonal units. All coordinate
unit equations are collected by the initial unit pass, so the
normalized base has exactly zero free coordinates. Its unique
assignment is the all-zero word, and the reduced formula is empty.
The theorem `dense_unit_rebase` proves this for every $n$; the
end-to-end `semantic_dense` theorem proves the solver returns count
one and that exact word.

This removes the earlier unavoidable rank obstruction by changing
the semantic representation. It does not prove that every CNF
admits such a reduction.

## Verification

`tests/AffineFourierSemantic.lean` checks both pair and triple
modes on 120 random small affine-form formulas (93 SAT, 27 UNSAT),
240 exact solver results, and 5,040 pointwise reduction comparisons.
The tests also check direct relative reconstruction on 2,460 seed
assignments (115 retained clauses, none a unit), literal-count
nonincrease, and original-coordinate witnesses.

| Original variables | Ordered clauses | Original literals | Residual literals | Free dimension | Count |
|---:|---:|---:|---:|---:|---:|
| 4 | 16 | 32 | 0 | 0 | 1 |
| 8 | 64 | 128 | 0 | 0 | 1 |
| 16 | 256 | 512 | 0 | 0 | 1 |
| 32 | 1,024 | 2,048 | 0 | 0 | 1 |
| 64 | 4,096 | 8,192 | 0 | 0 | 1 |

The 64-variable dense example took 205 ms in one local Lean
interpreter run, including repeated preprocessing for inspection
and a full solver call; this is not a worst-case runtime bound.

One additional test starts with 128 original variables and 124
affine restrictions, and reduces to four free variables and two
nonlinear clauses. It counts eight solutions and reconstructs an
original-coordinate witness using three further count queries.
A test with repeated units, a tautology, and an empty clause
returns UNSAT.

These are kernel-verified correctness and restricted structural
results. P versus NP remains open.
