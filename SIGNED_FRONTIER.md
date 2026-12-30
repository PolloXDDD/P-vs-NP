# Signed coefficient frontiers and boundary projection

The [signed clause-event algorithm](SIGNED_COUNT.md) computes a scalar
model count. Its original recursion retains many distinct complete
domains. The parallel [signed-box lower bound](SIGNED_LOWER.md)
establishes that even merging identical terminal boxes cannot give a
polynomial bound for that representation on all CNFs.

Here we change the representation: eliminate a variable immediately
after its last occurrence and carry a scalar coefficient rather than
an assignment function over expired coordinates. This does not claim
to evade the rank lower bound for exact assignment-profile
representations, since information about eliminated coordinates is
intentionally no longer retained.

## Exact merge of signed states

[SignedFrontier.lean](PvsNP/SignedFrontier.lean) represents a frontier
as a list of domain vectors with integer coefficients. For any
function h on domain vectors, its value is

    sum over entries (D,c) of c * h(D).

Adding equal-key coefficients preserves this linear evaluation for
every h. After each clause column, every state (D,c) has two children:
the unchanged domain with coefficient c and the restricted domain with
coefficient -c. Zero coefficients and impossible domains are discarded.
The invariant `advance_eval` proves that this process exactly
preserves the signed sum over the remaining clauses.
`frontier_count_exact` establishes equality to the earlier recursive
algorithm, hence `frontier_cnf` is an exact SAT criterion.

[SignedFrontierBounds.lean](PvsNP/SignedFrontierBounds.lean) proves
that merged keys are unique and surviving domains are nonempty.
For n variable rows, there are at most 3^n distinct nonempty domain
vectors. Absolute coefficient mass doubles at most once per processed
clause; from the initial coefficient 1, every coefficient has absolute
value at most 2^k after k clauses.

## Erasing only unobservable information

[SignedProject.lean](PvsNP/SignedProject.lean) identifies a row that
has no occurrence in any remaining clause. Its current domain can
contain zero, one or two permitted values. The number of permitted
values is a multiplicative factor in every remaining event count.
The row and domain may therefore both be removed and the coefficient
multiplied by that factor. This is proved for every rectangular table
in `projection_event` and `projection_fast`.

After projection, keys that differed only in expired variables now
merge. The theorem `projected_count_exact` proves that repeated
projection, merging, and cancellation give the exact scalar model
count, not merely a relaxation or approximation.

## The actual past/future boundary

[SignedBoundary.lean](PvsNP/SignedBoundary.lean) marks each row when a
consumed clause first observes it. Unmarked domains must still be
full; the theorem `fixed_mark` establishes this invariant. Rows with
no future occurrences are removed, along with their flags.
A surviving true flag thus tracks an observed row that is still
retained for some future occurrence. If b flags are true, the remaining
keys have at most 3^b possible values: fixed full domains for unobserved
rows, three nonempty choices for observed rows.

`stage_boundary_bound` proves this cardinality bound for every stage
of the executable procedure. `stage_final` proves its final scalar
equals the exact signed count. In particular, this bound does not
charge three choices for every variable in an arbitrarily long
unprocessed suffix.

[SignedProjectBounds.lean](PvsNP/SignedProjectBounds.lean) additionally
charges the factors of at most two absorbed when a row is removed.
At stage k, absolute coefficient mass times 2^(remaining row count)
is at most 2^(initial row count + k). Consequently every coefficient
has at most n+k+1 magnitude bits. No huge integer is counted as a
single bit.

These are mathematical state and integer-size bounds. The current
association-list merger can require quadratic comparisons per stage;
row scanning, coefficient addition and multiplication, the input
encoding and simulation overhead must also be accounted for to
establish a machine-level time bound.

## Scope

This reformulation handles instances with small past/future interfaces
without enumerating all complete domains. The interface may still be
large, and neither the state bound nor the scalar-evaluation invariant
establishes polynomial time on arbitrary connected CNFs. The general
problem of finding a uniformly small sufficient scalar representation
remains open. A representation lower bound for retaining all
assignment values is not automatically a lower bound on this
projected scalar computation.

Run:

```sh
lake env lean --run tests/SignedFrontier.lean
```

The executable regression gives:

| Formula | Exact model count | Full frontier peak | Projected peak | Maximum true flags |
| --- | ---: | ---: | ---: | ---: |
| Positive grid 2×2, axis-block order | 7 | 10 | 4 | 4 |
| Positive grid 3×3, axis-block order | 63 | 146 | 64 | 9 |
| Positive path, 4 edges | 13 | 10 | 2 | 1 |
| Opposed singleton pairs, 4 | 0 | 81 | 2 | 1 |
| Repeated positive unit, 12 | 1 | 2 | 2 | 1 |
| Positive path, 100 edges | 1500520536206896083277 | not enumerated | 2 | 1 |
| Positive grid 4×4, ordered by larger endpoint | 1234 | not enumerated | 24 | 5 |

The small cases cross-check direct enumeration, the original
unprojected coefficient frontier, the projected solver, and the
instrumented stage procedure. The 100-edge path count is checked
against the Fibonacci recurrence. The grid 4×4 check uses the known
count obtained by enumerating its 16-variable assignments; the
test does not enumerate its full signed frontier. The ordering and
peak counts above are experiments, not uniform bounds on those
graph families. Different clause orders can produce different
boundary sizes.
