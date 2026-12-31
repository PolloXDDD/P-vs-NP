# Recursive conditional decomposition and exact memoization

The [conditional fiber solver](AFFINE_FIBERS.md) makes the two
sides of any cut independent after conditioning on its shared
frequency space. This stage applies the same theorem recursively,
while retaining the clause-tree shape and exact witness transport.

## Recursive conditional trees

[AffineFourierRecursiveTree](PvsNP/AffineFourierRecursiveTree.lean)
maps every leaf of a tree to a fiber formula. Its flattened
formula is exactly the transformed original formula; its shape
and node count are unchanged. At each internal node, construct the
interface plan, enumerate its representatives, recursively solve
both transformed child trees, combine the independent counts and
witnesses, and decode back to the node's original coordinates.
Sum disjoint counts and retain the first satisfying witness.

The theorem `recursive_fiber_correct` is unconditional for every
bounded input tree and every fuel. Fuel only limits the depth of
decomposition: on exhaustion it calls the existing exact fiber-side
solver (which folds constants and collects unit equations before
quotienting). It does not limit the SAT problem or introduce an
approximation.

## A static, exact charge profile

[AffineFourierRecursiveEnum](PvsNP/AffineFourierRecursiveEnum.lean)
implements an explicit quotient enumeration variant, returning
its exact count and its number of candidate predicate evaluations
together. Leaf evaluation scans the observable quotient cube,
not the full original cube.

[AffineFourierRecursiveProfile](PvsNP/AffineFourierRecursiveProfile.lean)
proves that the recursive branching plans and observable dimensions
depend solely on coefficient masks and tree shape, not on offsets
or literal signs. Translating an interface changes offsets but
does not change the next homogeneous plan. Consequently the exact
uncompressed query profile can be computed using a *single*
representative at each node and multiplying by the size of the
interface cube. It does not enumerate other representatives merely
to estimate the cost.

The recurrence at a node of cut rank b is

    profile(node) = 2^b * (profile(left') + profile(right')),

where the child trees are transformed using the all-zero
representative. At a terminal call the profile is the cardinality
of that call's observable quotient. Lean proves that this value
is exactly the measured predicate-evaluation charge of the
uncompressed recursive enumerator. Repeated visits to a leaf
through different ancestor fibers are counted separately.

## Exact local memoization

[AffineFourierMemoLeaf](PvsNP/AffineFourierMemoLeaf.lean) returns
the model count and one witness from a single quotient scan,
with its query charge.
[AffineFourierMemoTable](PvsNP/AffineFourierMemoTable.lean)
defines two exact cache keys: the weak key folds constant
literals and the strong key also applies the previous canonical
forbidden-event normalizer and dominance reduction. Both preserve
the Boolean predicate on every word of the given cube. Keys
contain the full reduced formula, not a possibly colliding hash.
A cache entry contains an exact count and a valid witness for
that formula. A table is local to a fixed direction cube.

[AffineFourierMemoRecursive](PvsNP/AffineFourierMemoRecursive.lean)
shares each node's table between the two child calls and across
its interface representatives. A repeated key returns the saved
count and witness without another predicate evaluation. Even
when the original child trees differ, the key equivalence
certifies that the reused witness is valid. The theorem
`memo_recursive_correct` verifies count, witness and witness
absence iff zero count for all depths and inputs.

[AffineFourierMemoBudget](PvsNP/AffineFourierMemoBudget.lean)
proves that the actual new predicate-evaluation charge is never
higher than the corresponding uncompressed recursion.

[AffineFourierMemoKeys](PvsNP/AffineFourierMemoKeys.lean)
proves exact local key accounting. With an empty starting table,
its final length is the number of distinct queried keys, since
misses insert exactly one new key and hits do not change the table.
If every uncached local child call has query charge at most B,
the total local charge is at most B times the number of distinct
keys. The bound concerns measured predicate evaluations; Gaussian
normalization, key construction, key comparison, witness merging
and integer arithmetic all still have their own costs.

## All-size repeated-clause result

[AffineFourierMemoRepeat](PvsNP/AffineFourierMemoRepeat.lean)
proves the following for perfect binary repetition trees.
The observable rank is unchanged by repeating a leaf. A repeated
rank-zero clause needs exactly one new predicate evaluation
with memoization, at any depth and recursion fuel. With rank one,
the first split has two fibers, within which both children
have rank zero. Each representative contributes just one
distinct child key; hence the actual memoized solver needs
at most **two** new predicate evaluations, for every repetition
depth and either key strategy.

For a perfect tree with $2^{d+1}$ copies of the same first-bit
unit clause on $n+1$ variables, Lean proves

    count = 2^n
    memoized queries <= 2
    uncompressed queries = 2^(d+2)

at full decomposition depth, and the generic correctness theorem
also certifies the returned witness. This is a reduction from
linear-in-the-number-of-clauses predicate evaluations to a constant
charge on a redundant family, not a constant-time input-reading
algorithm or a general SAT complexity result.

## Verification

`tests/AffineFourierRecursive.lean` compares the recursive,
uncompressed enumerating, weak-memo and strong-memo solvers
against exhaustive references. It also compares the measured
uncompressed query charge to its static profile and verifies
that the memoized charge never exceeds it. The 100 random
formulas (83 SAT, 17 UNSAT) are checked at 145 depth settings;
the totals are 7,965 uncompressed evaluations, 2,790 weak-key
evaluations, and 1,794 strong-key evaluations. The two memo modes
record 4,949 total hits. Fifteen direct table checks also match
the exact distinct-key cardinality.

| Family | Original bits | Exact count | Uncompressed queries | Weak memo | Strong memo |
|---|---:|---:|---:|---:|---:|
| Positive path | 32 | 5,702,887 | 1,024 | 468 | 356 |
| Rotated path | 32 | 5,702,887 | 1,024 | 476 | 420 |
| Positive hub | 64 | $2^{63}+1$ | 252 | 128 | 128 |
| Positive grid 3x3 | 9 | 63 | 640 | 232 | 109 |
| Positive grid 4x4 | 16 | 1,234 | 15,104 | 5,107 | 1,664 |
| Rotated grid 4x4 | 16 | 1,234 | 15,104 | 5,105 | 2,965 |
| 64 repeated units | 16 | 32,768 | 128 | 2 | 2 |
| Perfect 256 repeated units | 16 | 32,768 | 512 | Not timed | 2 |

These are candidate-evaluation charges, not wall-clock speedups.
For example, the 64-variable hub is still relatively expensive
in the Lean interpreter because repeated Gaussian preprocessing
and key construction are not included in the query charge.

The separate `tests/AffineFourierRecursiveProfile.lean`
evaluates the static profile without running the count solver:
the balanced trees for positive 5x5, 6x6, and 8x8 grids have
charges 1,050,624, 3,538,944, and 4,588,568,576 respectively.
The last figure is a computed profile, not an actually executed
4.6-billion-query search. Large interfaces and repeated subproblems
remain important limitations; no polynomial general bound has
been established.

P versus NP remains open.
