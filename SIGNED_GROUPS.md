# Dynamic algebraic quotient by symmetric variable rows

The projected [signed frontier](SIGNED_FRONTIER.md) removes expired
variables and merges identical domain vectors. This chapter removes
another distinction: different variables with identical remaining
coverage masks are interchangeable for the **scalar** model count.

## Histograms of variable domains

A row contains the coverage vector of its false value and of its true
value. Fix a remaining clause subset S. For a row type, let x and y be
the 0/1 indicators that its false and true values avoid every clause
in S. A group of identical rows has four multiplicities:

- z variables with neither value permitted;
- a with only false permitted;
- b with only true permitted;
- c with both permitted.

Its contribution to the avoidance count is

    0^z x^a y^b (x+y)^c.

As usual, the zeroth power is one. The exact product identity in
[SignedHistogram.lean](PvsNP/SignedHistogram.lean) proves that adding
the four multiplicities of two equal rows multiplies their
contributions. This equality holds for **every remaining subset**,
not just for the final sum. The row input can contain arbitrary
Boolean coverage masks.

[SignedGroupStep.lean](PvsNP/SignedGroupStep.lean) proves that restricting
a domain on a selected clause updates the histogram exactly. If both
values cover the selected clause, all members become blocked; if just
one covers it, the corresponding permissions are removed. Delete the
current clause column and merge groups with newly identical suffix
rows. The resulting product is the original event evaluated on the
corresponding selected or unselected clause bit.

## Coefficient frontier and projection

[SignedGroupFrontier.lean](PvsNP/SignedGroupFrontier.lean) constructs
a signed coefficient frontier on lists of row histograms. Each step
generates the positive unselected event and negative selected event,
consolidates identical keys, and discards zero coefficients and
blocked groups. The computation is proved equal to the earlier
signed solver for every rectangular coverage table.

[SignedGroupProject.lean](PvsNP/SignedGroupProject.lean) also removes
expired groups and absorbs their permitted domain cardinalities into
the coefficient. `grouped_projected_count_exact` proves the resulting
scalar is unchanged. `grouped_projected_cnf` connects its positivity
to satisfiability of arbitrary CNFs. No assignment-profile
representation is retained, so exact scalar evaluation does not
contradict the [cut-rank](CUT_RANK.md) representation lower bounds.

## Uniform cardinality and coefficient bounds

[SignedGroupShape.lean](PvsNP/SignedGroupShape.lean) proves that the
sequence of remaining row types and their total multiplicities evolves
independently of the selected events. In particular all frontier
entries have the same shape after each step.

For a group of size n_i in a surviving key, the blocked multiplicity
is zero, and the two single-value counts determine the third count.
We enumerate at most (n_i+1)^2 candidate histograms, including some
invalid count combinations only as an upper bound.
[SignedGroupBounds.lean](PvsNP/SignedGroupBounds.lean) proves

    number of grouped keys <= product_i (n_i+1)^2
                            <= (n+1)^(2g),

where n is the number of original variable rows and g is the number
of distinct remaining row types. It also proves the shape is made
of distinct row types and its total multiplicity never exceeds n.
This is polynomial in n for a fixed g, even if many live variables
belong to the same type.

[SignedGroupMass.lean](PvsNP/SignedGroupMass.lean) proves that the
absolute coefficient mass after k clauses, multiplied by 2 to the
power of the remaining total multiplicity, is at most 2^(n+k).
Every coefficient therefore has at most n+k+1 magnitude bits.
Multiplicities are bounded by n. These are data-size bounds;
the association-list implementation is not a proved polynomial
simulation in the original finite-control machine model.

## Experiments

```sh
lake env lean --run tests/SignedGroups.lean
```

Small cases cross-check direct assignment enumeration, the ungrouped
projected solver, and both grouped solvers. The last-OR family has n
positive unit clauses followed by a clause containing all n positive
variables. As clauses are consumed, previously restricted rows have
identical suffixes and their histograms merge.

| Formula | Model count | Ungrouped projected peak | Grouped projected peak |
| --- | ---: | ---: | ---: |
| Positive grid 2×2 | 7 | 4 | 3 |
| Positive grid 3×3 | 63 | 64 | 64 |
| Units then OR, n=4 | 1 | 16 | 5 |
| Units then OR, n=8 | 1 | 256 | 9 |
| Units then OR, n=20 | 1 | not enumerated | 21 |
| Two opposed wide clauses, n=200 | 2^200−2 | not enumerated | 2 |

The 200-variable example contains one positive-wide clause and one
negative-wide clause; all rows are of the same type. The number of
remaining types in generic CNFs can be large, and the above
experimental peak values are not uniform theorems about these
families. This is an exact symmetry quotient, not a general
polynomial algorithm, nor a proof of P versus NP.
