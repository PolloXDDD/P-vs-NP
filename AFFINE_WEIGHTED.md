# Canonical weighted affine intersection levels

This extends [the ranked Bonferroni hierarchy](AFFINE_BONFERRONI.md).
An intersection of $k+1$ indexed events retains its multiplicity but
need not be stored as that many copies. A canonical Gaussian key
identifies equal affine model sets. Each weighted row is a list of
pairs (space, signed integer coefficient).

## Kernel-checked statements

- [AffineWeightedLevel.lean](PvsNP/AffineWeightedLevel.lean):
  restricting a weighted state to an affine space multiplies its
  pointwise value by that space's indicator. It does not increase
  absolute coefficient mass. The Pascal recurrence with consolidation
  computes exactly the indexed intersection recurrence.

  More precisely, for any word $a$ of length $n$, if it lies in
  $t$ original events, the zero-indexed weighted row $k$ evaluates
  to $\binom{t}{k+1}$. Its scalar is exactly the sum of the cardinalities of
  the original indexed intersections. Each key is unique and the sum
  of absolute coefficients is at most $\binom{m}{k+1}$, where $m$ is the number
  of indexed events. This bounds each coefficient's bit length; the
  weights are not assumed to be unit-cost.
- [AffineWeightedTable.lean](PvsNP/AffineWeightedTable.lean):
  bottom-up sharing computes every specified weighted row.
  A zero scalar of the lookahead row is equivalent to the original
  indexed lookahead being empty. The exact same three-valued
  verdict and optional count are obtained at every depth. Full
  depth yields the exact model count.
- [AffineWeightedCharges.lean](PvsNP/AffineWeightedCharges.lean):
  signed integration of the rows consolidates across ranks and
  has pointwise value equal to the finite alternating binomial
  sum. At odd order or exact depth it dominates the forbidden-union
  indicator. Its scalar is precisely positive mass minus negative mass.
- [AffineWeightedCut.lean](PvsNP/AffineWeightedCut.lean) and
  [AffineWeightedWitness.lean](PvsNP/AffineWeightedWitness.lean):
  complementary cuts partition the weighted scalar; domination is
  preserved under restriction. A strictly positive margin survives
  in one half. Each step reduces the dimension by one and never
  increases the number of charge entries. The extraction keeps the
  **original** forbidden events, not expanded indexed intersections.
  For dimension $d$, $m$ events and $B$ signed keys, it costs at
  most $2d(m+B+1)$ intersection requests. A certified positive
  result yields a real satisfying word.
- [AffineWeightedCost.lean](PvsNP/AffineWeightedCost.lean):
  the instrumented table agrees with the uninstrumented table.
  If $B$ is the largest total canonical row length at any suffix
  table, at most $mB$ Gaussian intersection requests are made.
  The original binomial bound remains valid. Signed integration
  also preserves the absolute coefficient-mass bound by the sum
  of binomial coefficients; at full depth each coefficient has
  magnitude strictly below $2^m$. This does not charge
  comparison, list consolidation, integer arithmetic or actual
  Turing-machine transitions.
- [AffineWeightedSolve.lean](PvsNP/AffineWeightedSolve.lean):
  a single shared table can return verdict, optional exact count and
  witness. At full depth, all three are verified against the original
  residual problem, including witness correctness and existence.
- [AffineTripleCover.lean](PvsNP/AffineTripleCover.lean):
  for any two affine equations $r,s$, at least one of $r,s,r+s$
  holds. Their indicator sum minus twice their common intersection
  indicator equals one. Restricting to any valid base space preserves
  this identity. Thus three distinct overlapping canonical keys can
  participate in a genuine linear dependency, not just a duplicate.

## Regression results

The executable [test](tests/AffineWeighted.lean) retains the previous
100 deterministic small random instances (89 SAT, 11 UNSAT), checking
289 weighted depth summaries against the unweighted algorithm.
It validates 233 weighted witnesses, including empty-event exact cases,
and checks the shared solver verdict and count against the separate
implementations.

For the dependent family in $k+1$ variables, use one forbidden
space for each nonzero $r$ in $\mathbb F_2^k$:

```
x0 = 0, r dot x = 0.
```

All indexed intersections are consistent. The original $m=2^k-1$
events survive pair compression. When $k\ge 2$, they cover exactly
the half $x_0=0$: the masks of two coordinate forms and their sum
already cover it, by the proved three-equation identity.

| k | Events | Weighted table entries | Largest row | Middle row keys | Gaussian requests | Signed keys | #SAT | Witness requests |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 26 | 8 | 1 | 60 | 15 | 8 | 46 |
| 4 | 15 | 172 | 50 | 1 | 913 | 66 | 16 | 164 |
| 5 | 31 | 1,515 | 310 | 1 | 17,396 | 373 | 32 | 810 |

The unweighted middle row for 31 events has exactly
`C(31,16) = 300,540,195` indexed entries. Any 16 distinct nonzero
masks span the full five-dimensional dual space, since a proper
subspace contains at most 15 nonzero masks. In the weighted
table the same row contains one key with a large multiplicity.
The unweighted full hierarchy would have $2^{31}-1$ entries; it
was **not** constructed in the experiment. The signed final state
retains 373 distinct keys, so this is not an optimal compression
of the function (the union itself is just one half-space).

Conversely, take $m$ forbidden spaces $x_0=0,x_i=0$, one for
each distinct $i=1,\ldots,m$. Different nonempty subsets of these
events constrain different variable sets, so canonical keys cannot
merge those intersections. The full hierarchy has $2^m-1$ keys
and the exact count is $2^m+1$: all assignments with $x_0=1$,
plus the single assignment with $x_0=0$ and all other variables one.
The test observes 15, 255 and 1,023 keys for $m=4,8,10$,
respectively, with exact counts 17, 257 and 1,025. This is a
limitation of the ranked representation, not a complexity lower
bound on SAT algorithms.

## Implication for P vs NP

The construction supplies exact compression, a certificate for
early verdicts, and a measured intersection budget depending on
canonical suffix width. Exponential width remains possible even
when the final scalar has a simple closed form. The three-cut
identity is an example of algebraic compression across different
keys, motivating a more general basis of indicator dependencies
or a method that projects before ranked intersections are formed.

No polynomial bound for arbitrary CNF, nor a general superpolynomial
lower bound on deterministic computation, is established.
