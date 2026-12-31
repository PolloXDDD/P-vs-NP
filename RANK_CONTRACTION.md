# Modular cylinder sums without boundary-table expansion

The [preceding contraction solver](RESIDUE_CONTRACTION.md) constructs
a full boundary table before trying to compress it. Here we replace
that representation directly, using sums of sparse rank-one Boolean
cylinders. This is a form of the [signed event transform](SIGNED_COUNT.md)
with a different variable-bucket contraction order, not a claim of
a new general polynomial counting method.

## Sparse products and exact modular arithmetic

[RankCube.lean](PvsNP/RankCube.lean) represents a cylinder by two
sets of variable indices, required true and required false. A cube
evaluates to one precisely on assignments satisfying all those
requirements, and zero otherwise. Empty requirements evaluate to
one; inconsistent requirements evaluate to zero.

The meet of two cubes is the normalized union of their requirements,
so its value is the product of their values. Conditioning a cube
on a variable either makes it zero or removes that variable from
the cube. A clause has an exact rank-two identity:

    clause_indicator = 1 - indicator(all its literals are false).

Empty and singleton clauses are compiled directly as zero or one
cylinder. This identity covers duplicates and tautologies.

[RankSum.lean](PvsNP/RankSum.lean) defines the finite weighted sum of
cylinders. Multiplication distributes over term pairs, each pair
merges its cube requirements and multiplies its coefficient
modulo p. Addition merges identical keys and discards contradictory
cubes and zero coefficients. Every operation preserves the
appropriate pointwise residue. No list of boundary assignments is
required. [RankInvariants.lean](PvsNP/RankInvariants.lean) verifies
canonical strictly sorted keys, preservation of canonicality by
the executable pipeline, uniqueness after consolidation, and
reduced coefficient values in [0,p) after every projection.

## Condition first, then contract a bucket

[RankElimination.lean](PvsNP/RankElimination.lean) leaves each input
clause compact until it enters a bucket. To eliminate x, it
conditions all bucket factors on x=false, multiplies those
conditioned sums, and does the same for x=true. The two results
are added and consolidated. All outside factors are unchanged.
An empty conditioned factor ends that branch immediately.

Lean proves the exact identity

    project(B,x)(a) = B(a[x:=false]) + B(a[x:=true]) (mod p).

Induction over the elimination order connects the resulting
scalar to the exact Boolean cube count. The executable solver
then uses the previously proved n+1 [small moduli](MODULAR_COUNT.md).
Free variables, empty formulas and contradictory clauses all
retain their correct counting semantics.

[RankBounds.lean](PvsNP/RankBounds.lean) establishes a useful
unconditional structural result: **for every 2-CNF and every
first variable, the first projected bucket has at most two
cylinder terms**, regardless of its boundary width. Every
conditioned original clause in that bucket is satisfied,
contradictory, or unary. Each branch is therefore a product
of at most one term per factor. This specifically avoids the
2^w-row obstruction of the previous explicit-table algorithm.

It also proves the general product-of-term-counts upper bound
on branch length. Subsequent factors need not remain rank one,
so this is not a uniform polynomial bound on the whole run.

[RankAdaptive.lean](PvsNP/RankAdaptive.lean) uses that bound to
choose a variable minimizing the immediate projected term budget,
and proves correctness independently of whether the heuristic
finds a good order. Empty sums or empty clauses allow immediate
zero termination for the current modulus. The final decision
still checks the entire deterministic modulus family when needed.

## A composite-modulus rank obstruction

Small residue rings do not automatically admit compact full
indicator representations. The previous [grid rank proof](CUT_RANK.md)
required an integral domain and allowed arbitrary nonzero
accepted values. For exact indicator residues we now prove a
different, stronger-in-modulus result.

[ResidueRankLower.lean](PvsNP/ResidueRankLower.lean) considers
a d-by-d identity minor of a matrix represented by r separated
terms over integers modulo p, p>1. For every p-ary vector of d
coefficients, form the linear combination of the d rows.
Its image under the separated representation is determined
by just r residues: the combination of the left factors.
Distinct coefficient vectors must give distinct codes because
the minor is the identity. Lean constructs and counts these
finite word sets, giving p^d <= p^r, hence d <= r.

[ResidueTriangular.lean](PvsNP/ResidueTriangular.lean) extends
the injection to triangular minors with unit diagonal. Starting
at the first column of a lower-zero triangular matrix, equality
of row combinations implies equality of the first coefficient,
since all subsequent rows in that column are zero and its
diagonal entry is one. Cancel the common contribution and
induct on the remaining minor. Transposition handles the
other orientation. No field division, primality, or
absence of zero divisors is assumed.

[ResidueGridRank.lean](PvsNP/ResidueGridRank.lean) transfers the
existing induced matching construction to this unit-diagonal
theorem. Exact CNF indicators on positive square grids have the
same triangular witness even modulo composite p. For every
balanced cut, every exact separated representation over every
p>1 needs at least 2^ceil(n/8) terms, where n is the side length.
The quantified growth theorem excludes every polynomial cap in
the encoded CNF length for this representation.

[RankCubeWidth.lean](PvsNP/RankCubeWidth.lean) links the lower
bound directly to cylinder sums: any covered cube factors
across every partition, hence a full pointwise modular cylinder
representation of the positive grid indicator has this lower
bound. All of these positive grid formulas are trivially SAT.
The theorem does **not** constrain scalar-only contractions that
avoid materializing the full indicator, nor general SAT algorithms.

## Executable regressions

[RankContraction.lean](tests/RankContraction.lean) checks both
the fixed-order and adaptive solvers against direct Boolean
counts and the prescribed small-modulus cover on small formulas.
It also records the peak **output terms of one projected bucket**,
not total machine work or the number of raw intermediate pairs.

| Instance | Verified result |
| --- | --- |
| Positive complete graph, 100 variables, no loops, 4,950 clauses | 101 satisfying assignments; peak two projected terms, largest cube 99 variables |
| Positive star, 100 leaves, hub eliminated first | Peak two terms despite boundary width 100; residue 2 modulo 205 |
| Positive path, 100 edges | Peak two terms, largest cube one variable; residue 162 modulo 205 |
| Wide positive clause, 500 variables | Exact count 2^500-1; peak two terms |
| Two opposite wide clauses, 200 variables | Exact count 2^200-2; peak three terms |
| Empty clause plus wide 2,000-variable clause | Adaptive zero without expanding the wide clause |

For the grid family the exact counts also agree with
the independent row-mask dynamic program in
[rank_grid.py](checks/rank_grid.py):

| Grid side | Exact count | Peak projected terms |
| ---: | ---: | ---: |
| 2 | 7 | 3 |
| 3 | 63 | 5 |
| 4 | 1,234 | 8 |
| 5 | 55,447 | 13 |
| 6 | 5,598,861 | 21 |
| 7 | 1,280,128,950 | 34 |
| 8 | 660,647,962,955 | 55 |
| 9 | 770,548,397,261,707 | 89 |
| 10 | 2,030,049,051,145,980,050 | 144 |

The observed peak sequence matches Fibonacci numbers on these
tested grids. No general Fibonacci law has yet been proved.

The cylinder representation avoids explicit exponential boundary
tables, but its own term products and number of distinct keys can
still grow exponentially. A polynomial-time implementation of
the general residue queries in the original machine model remains
unproved. P vs NP is unresolved.
