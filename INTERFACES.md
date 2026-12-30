# Exact finite interfaces instead of expanded CNF

The previous [projection result](PROJECTION.md) exposed an exponential
cost of eliminating auxiliary variables while preserving an arbitrary
relation in ordinary CNF. The local-to-global route now retains each
piece as a finite relation on its **boundary**, and removes variables
by joining only the pieces that mention them.

This is an exact algorithm for SAT, not an assumption that every input
admits a small interface width.

## Exact semantics

`PvsNP/InterfaceTable.lean` defines a table of accepted Boolean rows on
a list of variable indices. `tabulate_exact` proves that enumeration
and filtering recover any Boolean predicate that depends only on the
given scope; the accepted rows are distinct and there are at most
2^|scope| of them.

- `join_exact`: joining factors represents their conjunction.
- `project_exact`: projection of a bucket represents existential
  quantification of one variable. Both possible Boolean values are
  considered on the *same* boundary assignment.
- `step_exact`: projecting only the factors containing the variable
  is equivalent to projecting the conjunction of *all* factors.
  Factors outside the bucket remain unchanged.
- `step_scope`, `eliminate_scope`: elimination removes the variable
  and never introduces a new one.
- `decideTables_correct`: after eliminating every scoped variable,
  the constant Boolean result is true exactly when a global witness
  exists. No compatibility assumption or approximate inference is used.

`PvsNP/InterfaceCNF.lean` translates each ordinary clause into one
table and proves `compile_exact`, `compile_sat`, and
`solveCNF_correct`. The latter is unconditional for every finite
formula, including empty formulas and empty clauses.

## Width and work accounting

Let an elimination order contain k variables, the initial relation
list contain m factors, and w bound the size of every freshly
projected boundary. Every projected table has at most 2^w rows.
`eliminate_row_bound` also preserves that bound for a collection
whose initial tables satisfy it.

`probes` counts a conservative number of relation-membership tests:
for each of the 2^boundary candidate rows, test both values of the
eliminated variable against each member of the bucket. This counts
even tests that could be skipped by Boolean short-circuiting.

Each step consumes its entire bucket and introduces one new factor.
`consumed_exact` proves that the sum of all bucket sizes plus the
number of surviving factors is exactly m+k, even with repeated or
absent variables in the order. Consequently, the sharper bound is

    probes(order, initial factors) <= 2 * 2^w * (m + k).

This is the verified theorem `probes_linear`. It is a count of
relation probes, **not** a unit-cost runtime claim. Actual table
membership compares Boolean rows, bucket construction traverses the
factor list, and scope manipulation has a cost. In particular, the
current list implementation is not claimed to run in linear time
even at width two. For an arbitrary CNF, w may grow with input size.
Initialization also enumerates rows for each clause's scope.

## Width is not hardness

`completePositive n` has n² positive two-literal clauses indexed
by all ordered pairs of n variables. It has the explicit all-true
witness. Nevertheless, every pair of variables appears together in
a factor. `completePositive_order_bound` proves that *any* legal
first elimination requires a projected boundary of at least n-1
coordinates. This obstruction concerns this explicit table
representation and algorithm; it does not imply a lower bound
for other SAT algorithms, or P != NP.

## Executable measurements

Run:

```sh
lake env lean --run tests/InterfaceWidth.lean
```

The experiment uses the natural dense variable order and measures the
actual maximum projected boundary, conservative probe count, and SAT
result. The contradictory equality cycle is from
[LOCAL_TO_GLOBAL.md](LOCAL_TO_GLOBAL.md); the extended parity formula
is from [PROJECTION.md](PROJECTION.md).

| Formula | Size parameter | Clauses | Width | Probe bound | SAT |
|---|---:|---:|---:|---:|---|
| Equality cycle | 8 | 18 | 2 | 190 | no |
| Equality cycle | 32 | 66 | 2 | 766 | no |
| Equality cycle | 128 | 258 | 2 | 3070 | no |
| Equality cycle | 512 | 1026 | 2 | 12286 | no |
| Extended parity | 8 | 34 | 2 | 324 | yes |
| Extended parity | 32 | 130 | 2 | 1284 | yes |
| Extended parity | 128 | 514 | 2 | 5124 | yes |
| Extended parity | 512 | 2050 | 2 | 20484 | yes |
| Complete positive | 4 | 16 | 3 | 180 | yes |
| Complete positive | 8 | 64 | 7 | 6916 | yes |
| Complete positive | 12 | 144 | 11 | 176132 | yes |

These are finite observations of width for the first two families,
not a proof of their uniform width bound. The clique bound and the
algorithm's semantic correctness are general kernel-checked results.
The parity experiment eliminates **all** variables; it does not
materialize a relation on all original inputs simultaneously.

## Research frontier

GLN's local-to-global inspiration here yields a concrete compact
interface and an exact composition operation. The unresolved question
is whether arbitrary SAT can be compiled into a uniformly small,
efficiently manipulable interface representation without presupposing
a SAT solver. Explicit tables fail on dense scopes; a symbolic
representation might avoid their enumeration. A constructive next
target is an exact shared-subgraph representation and a uniform
residual-function lower bound identifying when fixed variable orders
cannot give polynomial size. None of these representation-specific
barriers alone settles the complexity classes.
