# Compact universal representations and the nonemptiness barrier

The explicit [all-order width lower bound](GRID_WIDTH.md) rules out
polynomial-size deterministic ordered diagrams for representing
every Boolean assignment of arbitrary CNFs. This installment
changes the representation rather than assuming that lower bound
applies to every computation.

## Universal and existential branching

`PvsNP/UniversalDiagram.lean` defines a finite-state ordered
program with a set of initial states and a list of successors at
each position/state/bit. All branches read the same word. The
universal interpretation accepts if every reachable final state
accepts; the existential interpretation accepts if any does.
`universal_dual` verifies the complement duality.

The subset simulation uses an exact Boolean membership mask with
one bit per source state. `pack` enumerates all 2^w masks of length
w; `unpack_pack` and `determinize_run` prove exact equality of
reachable subsets. Both `determinize_universal` and
`determinize_existential` preserve the answer on every word.
This construction may enumerate exponentially many subsets.

## A two-state branch per clause

`PvsNP/ClauseBranches.lean` assigns two states to each clause:
not-yet-satisfied and satisfied. At a read of variable i, a branch
updates its flag if the selected bit satisfies one of its literals.
The flag never returns to false. All clause branches start at false.

The total source width is exactly 2m available states for m clauses.
No clause chooses its own assignment. The program's universal
acceptance is precisely the conjunction of all clause flags.

`clause_assignment` proves exact equivalence on every assignment
for any order that covers the formula's variables.
`nonempty_cnf` proves

    exists a common accepted word of the prescribed length
      iff the original CNF is satisfiable.

The formula with zero clauses is accepted vacuously. An empty clause
never becomes satisfied. The complement/existential interpretation
recognizes assignments that falsify at least one clause.

## Reachable subsets still grow exponentially

`PvsNP/UniversalMasks.lean` does not merely count the 2^w potential
subsets of a w-state program. It proves that exponentially many
**distinct subsets are actually reachable** at the midpoint of
every variable order of the square-grid family.

For an induced matching of k edges across the cut, use the 2^k
different partial assignments from the residual-state lower
bound. Equal masks would give equal determinized residual states
and hence identical continuations; the induced-matching theorem
rules that out. `graphMasks_nodup` and `grid_masks_all_orders`
formalize this injection. For every grid side n >= 2, every
permutation has a midpoint with at least 2^ceil(n/8) distinct
reachable masks, even though the universal program itself has
only 4n(n-1) states.

This does not prove that nonemptiness requires visiting these
states. The grid formulas have the all-true witness.

## A concrete paired-set-cover transport

`PvsNP/CoverTable.lean` makes the universal representation explicit.
Each variable contributes two m-bit vectors indicating which
clauses it satisfies at false and true, respectively. Choosing one
vector per variable and taking their coordinatewise OR covers
every clause exactly when the word satisfies the formula.

The compiled table has exactly 2vm Boolean coordinates, where
v is the number of variables in the chosen order and m the clause
count. The canonical order uses (N-3)/2 indices, truncated at zero,
for N equal to the canonical CNF bit length. The earlier literal
index bound proves that this covers every literal. The payload
is at most 2N² bits, and generating the coordinates requires at
most 2v times the literal-occurrence count in literal comparisons.
These are size and conservative comparison bounds, not a complete
original-machine runtime proof.

`PvsNP/CoverTransport.lean` supplies a concrete bit format:
unary m and v headers, each terminated by a zero, followed by
the pair of fixed-length vectors for each variable. The decoder
validates the length and reconstructs all rectangular rows.
`transport_roundtrip` proves exact decoding.
`canonical_code_size` bounds the entire encoding by

    2N² + 2N + 2.

`canonical_transport` proves that the encoded table has a common
covering word iff the input CNF is satisfiable. This is an exact
reduction on mathematical formulas; polynomial-time execution of
the transport on arbitrary canonical bit strings in the project's
original Turing-machine model is not yet formalized.

## The missing inference

The dual branching construction does not justify exchanging
existential and universal quantifiers:

    exists word, for every clause, that word satisfies the clause

is not equivalent to

    for every clause, exists a word satisfying the clause.

The explicit opposing singleton clauses in `opposed_individual`
and `opposed_not_packed` refute this inference in the actual
transport. The shared-word nonemptiness problem remains the exact
SAT problem. In particular, polynomial size of the representation
alone is not a polynomial-time algorithm.

A promising next constructive target is dominance pruning of
reachable coverage masks: if one mask contains another, only the
larger is needed for reaching full coverage. This must be proved
exact, and its worst-case antichain width must be investigated
before claiming a general efficient decision procedure.

## Checks

```sh
lake env lean --run tests/UniversalCover.lean
lake env lean -DwarningAsError=true Audit.lean
```

The executable checks compare the ordinary CNF verifier, universal
branching, complement/existential branching, subset determinization,
and packed coverage tables on the same words. They also count
actual reachable masks at small grid cuts. The general theorems
are independent of these finite checks.

| Grid side | Universal states | Midpoint bits | Actual distinct masks |
|---|---:|---:|---:|
| 2 | 8 | 2 | 4 |
| 3 | 24 | 4 | 14 |
| 4 | 48 | 8 | 172 |

Six additional formulas, including the empty formula, an empty
clause, opposed singletons, a tautological clause, and a satisfiable
two-variable formula, agreed across all implementations on all
words in their canonical orders (274 words total).
