# Projective normalization of weighted SAT contraction

The [previous weighted contraction](UNARY_CONTRACTION.md) fuses two
separable terms when their keys agree everywhere except one variable.
The literal-equality requirement can hide a fusion: a unary vector
and a scalar multiple of it may be stored as different keys even
though they describe the same direction. This module extracts such
scalars before comparing keys.

## Exact scalar extraction over every residue ring

For a modulus p > 1, a vector (u,v) with unit first component can be
replaced by (1,qv), where qu = 1 modulo p. Its original scalar u is
absorbed into the term coefficient. If the first component is not a
unit, the second component is tried. The implementation uses the
extended Euclidean algorithm rather than enumerating all p residues.

[UnaryNormalize.lean](PvsNP/UnaryNormalize.lean) proves:

* `bezout_exact`: the actual recursive integer coefficients satisfy
  Bezout's identity for natural inputs.
* `inverse_sound` and `inverse_complete`: the gcd test finds an
  inverse exactly when there exists one modulo p.
* `normalize_weight_exact`: extracting a scalar and replacing the
  vector preserves both Boolean evaluations modulo p.
* `normalize_unit_proportional`: multiplying a vector by any unit
  leaves its normalized direction unchanged whenever at least one of
  its components is a unit. This holds even when p is composite; the
  first available pivot is preserved by multiplication by a unit.

There is no assumption that all nonzero residues are invertible. If
neither component is a unit, the implementation extracts the gcd of
the two nonnegative integer residues by exact integer division. This
is valid even if that gcd is a zero divisor in the residue ring.
It is not a canonical classification of all unit orbits without a
unit component.

For example, modulo 15, (2,4) becomes 2·(1,2), and (3,6) becomes
3·(1,2). The latter uses integer gcd extraction rather than an inverse
of 3. Therefore

    (2,4)(x)·[y=false] + (3,6)(x)·[y=true]
    = (1,2)(x)·(2,3)(y) modulo 15.

The executable compressor merges these two terms into one, then
normalizes the resulting vector again. No Boolean assignments to the
remaining variables are enumerated in this normalization.

## Normalized fusion and a certified compressor interface

[UnaryProjective.lean](PvsNP/UnaryProjective.lean) normalizes all terms
before consolidation and after every successful one-variable pooling.
The existing exact pair-fusion theorem remains applicable. Each
successful fusion removes one term; list-length fuel suffices to
reach the local fixed point. The normalized variant preserves the
value of every input sum on every assignment, modulo p.

[UnaryPortfolio.lean](PvsNP/UnaryPortfolio.lean) computes the ordinary
and normalized compressions of the same input sum and keeps the one
with fewer terms (ties favor the normalized form). The result is exact
and no longer than either alternative for that particular input.
This does not imply that a later intermediate result or the runtime
is smaller: two equivalent expressions may lead to different fusions.

[UnaryCompressionElimination.lean](PvsNP/UnaryCompressionElimination.lean)
exposes the common certified `Compressor` interface. The only semantic
requirement is preservation of the residue value on all assignments.
For *any* such compressor, the same bucket-elimination theorem proves
that the executable count is the actual number of satisfying
assignments modulo p. The existing small-modulus cover then decides
SAT exactly, without a new assumption about primality. The original
weighted compressor, normalized compressor, and portfolio compressor
are separate verified instances of this interface.

[UnaryNormalizeBounds.lean](PvsNP/UnaryNormalizeBounds.lean) proves
that normalized keys retain their original variable indices and
canonical sorted order, that normalization cannot increase the size
of a key, and that every normalized compressed coefficient and weight
is in [0,p). The canonical-key invariant is preserved by the complete
generic solver for all three compressors. Unique keys and the absence
of an available single-variable fusion are proved for the normalized
local fixed point.

The Euclidean recurrence has at most 2(log2(a)+1) remainder steps
starting from first argument a (`euclid_steps_log`). This follows
because every two nonzero remainder steps reduce the first argument
by more than half. For the prescribed O(n)-sized moduli this is
O(log n) Euclidean steps, not a scan of the modulus. This is a
recurrence-depth bound, not a Turing-machine runtime proof for the
entire compressor or solver.

## Executable checks

Run:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ProjectiveContraction.lean
```

The tests compare inverse existence to a brute-force oracle for small
moduli 2 through 29, verify both components after extracting a scalar,
test unit-scale invariance, check all prescribed moduli on deterministic
random CNFs, and compare contracted counts on positive grids and
connected ternary hub formulas.

For positive grids in natural variable order, the following peak
numbers refer to *projected terms*, not the peak total memory or
the full expanded pointwise indicator. The query uses the earlier
large exact-count modulus, so the returned residue is the exact count.

| Grid side | Ordinary weighted | Projective | Exact count |
|---:|---:|---:|---:|
| 2 | 2 | 2 | 7 |
| 3 | 3 | 3 | 63 |
| 4 | 7 | 5 | 1234 |
| 5 | 14 | 12 | 55447 |
| 6 | 22 | 21 | 5598861 |
| 7 | 62 | 42 | 1280128950 |
| 8 | 229 | 88 | 660647962955 |

The portfolio matches the normalized peak on grids of side 2 through
6. On 60 deterministic seven-variable random CNFs (56 satisfiable,
4 unsatisfiable), all 480 prescribed residue queries agree with the
direct count. Relative to ordinary pooling, normalized peaks are
smaller in 256 queries, larger in 32, and equal in 192. The tested
portfolio has the same aggregate outcomes. These results do not
justify a claim that the portfolio is always an improvement.

The normalized solver also retains the two-term peak of the previous
weighted solver for the 100-arm connected hub, with 201 variables
and exact count 3^100 + 4^100.

The grid results improve the ordinary weighted method, but do not
uniformly beat the earlier cylinder representation. Normalization
sometimes enables a different fusion that worsens a later stage.
The full modular grid-indicator lower bound still applies to any
sum of separable weighted terms.

## Remaining question

The generic correctness theorem deliberately permits a compressor
with arbitrarily large intermediates. It does not establish general
polynomial state counts or original-machine execution costs. A
universal efficient scalar contraction is not known; neither P = NP
nor P != NP follows from these results. For decision SAT, exact model
counting may be unnecessary. An important next direction is
certified satisfiability-preserving preprocessing that avoids
contracting irrelevant but count-expensive subformulas.
