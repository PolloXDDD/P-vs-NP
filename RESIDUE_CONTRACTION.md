# Certified modular sum-product contraction

The [small-modulus criterion](MODULAR_COUNT.md) reduces SAT to a
deterministic family of n+1 count-residue queries. The grouped signed
frontier is one exact evaluation strategy. This development proves
another: contract variable buckets, simplify the resulting residue
functions, and choose the next variable from the compressed scopes.

## Exact weighted factors

[ResidueTable.lean](PvsNP/ResidueTable.lean) defines finite-scope
integer-valued factors with two explicit input formats:

* an original clause, stored directly with its deduplicated scope;
* a finite table mapping boundary words to scalar values.

A clause is never expanded into its exponentially many rows merely
to initialize the solver. Every factor depends only on its declared
scope, even if a compact clause has extraneous scope metadata.

For factors containing variable x, let B denote their product and
let R denote the product of the remaining factors. The exact
contraction identity is

    sum_{x in {0,1}} B(x,a) R(a)
      = (B(0,a) + B(1,a)) R(a).

Only the bucket containing x is joined. Its new table has exactly
2^w rows, where w is the number of other variables in the bucket.
The product computation uses modular multiplication at each factor
and the resulting two branch values are added modulo p.

[ResidueElimination.lean](PvsNP/ResidueElimination.lean) proves that
eliminating every variable gives the exact count modulo p. In
particular, the proof counts free variables correctly: an empty
bucket contributes a factor of two. It treats empty formulas,
empty clauses, tautologies, and arbitrary bounded CNFs uniformly.
The compact input representation and the finite table interpretation
are both connected to the Boolean cube count.

## Certified loss of dependence

A scalar factor can cease to depend on a variable over a residue
ring, even though its original integer-valued function depends on
that variable. [ResidueShrink.lean](PvsNP/ResidueShrink.lean) tests
every remaining boundary word and checks equality of the two
extensions. If the test passes, it constructs a smaller table using
only the false extension. The proof establishes pointwise equality,
not merely equality of the total count.

The shrinking operation is repeated over the original scope. It
never introduces a variable.

## Unit-pivot rank-one splitting

[ResidueSplit.lean](PvsNP/ResidueSplit.lean) implements a conservative
rank-one factorization for each variable x. For a pivot assignment b,
write q for an inverse of T(b) modulo p. Construct

    L(x) = T(b with x overwritten),
    R(a) = q T(a with x fixed to b(x)).

If the cross-product identity

    T(b with x=a(x)) T(a with x=b(x)) = T(b) T(a) (mod p)

holds everywhere, then L times R agrees with T modulo p.
This implication is proved for arbitrary moduli, not just fields.

The executable procedure searches for a unit pivot among the
2^w boundary words and p possible inverse residues. It verifies
the proposed factorization on every boundary row before accepting
it, and keeps the original factor if no valid split is found.
Repeated peeling can separate unary factors. It is not a general
matrix-rank algorithm and does not test all possible bipartitions.

[ResidueSplitBounds.lean](PvsNP/ResidueSplitBounds.lean) proves that a
rank-one 2-by-2 table must have equal diagonal and off-diagonal
products modulo p. Thus even small rings do not make every table
separable: the identity matrix is not rank one for any p>1.
The same file establishes the exact pivot-candidate count,
a bound of scope length plus one on peeled factors, and preservation
of scopes. [ResidueScalarBounds.lean](PvsNP/ResidueScalarBounds.lean)
proves that actual produced factor values stay between zero and p-1.
For the prescribed small moduli they require O(log(n+2)) bits.

## Adaptive variable selection

[ResidueAdaptive.lean](PvsNP/ResidueAdaptive.lean) proves that
summation over variables is invariant under permutations of the
elimination list. The greedy selector chooses a variable attaining
the smallest current bucket boundary among every remaining
candidate, erases it, contracts its bucket, shrinks the new table
and tries certified rank-one peeling. The proof of the final count
does not assume that the heuristic is effective.

[ResidueEarly.lean](PvsNP/ResidueEarly.lean) additionally stops a
modulus query if any factor is already a constant zero residue.
It proves that all subsequent sums remain zero. A zero residue for
one modulus is not confused with unsatisfiability: the final
decision still uses the complete deterministic modulus cover.

All five evaluators (plain, shrunk, split, adaptive, early) have
unconditional exact CNF SAT-correctness theorems in Lean.

## Modular-only compression on connected CNFs

The regression suite constructs examples in which the optimization
is genuinely specific to a modulus in the prescribed cover.

* Six variables: four private variables are enabled only when two
  guards differ, and two full private words are forbidden. After
  eliminating the private variables, the guard table is
  [1,14,14,1]. Over modulus 15 (the first prescribed modulus for
  n=6), it factors as the product of two unary tables [1,14] and
  [1,14], because 14 squared is one modulo 15. Over modulus 257 it
  does not factor by this test. The original CNF has 30 solutions.
* Seven variables: five private variables are enabled only when
  both guards are true, and 14 nonzero private words are forbidden.
  The integer guard table is [1,1,1,18], which becomes the constant
  [1,1,1,1] modulo 17 (the first prescribed modulus for n=7).
  Both guard variables are removed from that factor. The original
  CNF has 21 solutions.

These are exact residue computations on connected clause sets,
not a claim that the corresponding integer-valued functions can be
compressed the same way.

[Executable regressions](tests/ResidueContraction.lean) compare all
five evaluators against direct cube counts for small instances and
verify the following larger structural examples:

| Instance | Verified result |
| --- | --- |
| Positive star, 8 leaves | Exact count 257, initial natural boundary 8, adaptive peak 1 |
| Positive star, 100 leaves | Initial natural boundary 100, adaptive peak 1, count residue 2 modulo 205 |
| Positive path, 100 edges | Count residue 162 modulo 205, agrees with the exact count 1500520536206896083277 |
| 100 positive unit clauses, then 100 opposed negative units | Zero residue by variable buckets, without clause-prefix midpoint expansion |
| One 2,000-variable positive clause | Compact input factor has zero explicit rows |
| Empty clause plus that wide clause | Early zero modulo 4003 without projecting the wide clause |

## Remaining obstruction

This is a scalar-specific structural optimization, not a polynomial
runtime theorem. It constructs the entire new boundary table before
trying shrinking or rank-one splitting. Even if that table
eventually factors, the initial expansion may be exponential.

[ResidueWidth.lean](PvsNP/ResidueWidth.lean) transfers the previous
complete-positive-clique scope theorem to these residue factors:
for every legal first variable, including the greedy choice,
the projected table has at least 2^(n-1) rows on an n-variable
complete positive CNF. These formulas have an immediate satisfying
assignment. This is a lower bound for the specified projection
representation, not for SAT in general. The solver also does not
yet exploit arbitrary low-rank sums of products, which can represent
large boundary tables without materializing all their rows.

A general polynomial-time implementation of the small residue
queries would still be needed to conclude P = NP. No such
implementation or separation is proved here.
