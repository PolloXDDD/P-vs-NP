# Modular weighted counting and deterministic finite residue covers

This extends [the Boolean quotient evaluation](BOOLEAN_POLYNOMIAL.md)
and [the grouped signed frontier](SIGNED_GROUPS.md). The goal is to
remove the cost of large scalar arithmetic without assuming that the
remaining state space has polynomial cardinality.

## One point recovers the count

Let F be a CNF on indices below n, and write C(F) for
the number of satisfying words of length n. Let E_F(x) be the
multilinear extension of its Boolean indicator, not the ordinary
arithmetic product of its clause polynomials before Boolean reduction.

Set S = 2^n, M = 2S+1, and x = S+1.
Then 2x = 1+M and 2(1-x) = 1-M. Both branch weights therefore
become one after scaling by two modulo M.

[BooleanModular.lean](PvsNP/BooleanModular.lean) proves the following
more general identity for every integer-valued function on Boolean
words, by induction on the interpolation recursion:

    2^n E_f(x,...,x) = sum_{w in {0,1}^n} f(w)  (mod M)

whenever 2x = 2(1-x) = 1 (mod M).
Since 0 <= C(F) <= 2^n < M, the residue is the exact count for
the above M. In particular, efficient general full-value evaluation
of the weighted extension at this point would give exact model counting,
not merely a decision procedure.

[BooleanResidues.lean](PvsNP/BooleanResidues.lean) implements the
signed event transform with reductions at every product and signed
join. It proves exact equality with the unreduced residue and shows
that the unscaled residue is zero if and only if the bounded CNF is
unsatisfiable. The modulus need not be prime. All residues are bounded
by 2^(n+2); products of two reduced values are below M^2.
The number of event subsets can still be exponential.

## A deterministic cover with logarithmic-size moduli

A single modulus of linear bit length is not necessary for the
decision problem. Define

    p_i = 2n+3+2i,  x_i = n+2+i,  0 <= i <= n.

These are n+1 odd moduli no larger than 4n+3, and
2x_i = 2(1-x_i) = 1 (mod p_i).

The key arithmetic theorem in [ModulusCover.lean](PvsNP/ModulusCover.lean)
is independent of SAT. Every positive common multiple L of
a, a+2, ..., a+2k, with a>1 and a>2k, exceeds 2^k.

Here is the finite-difference proof. Set u(i) = L/(a+2i), an integer
at each of these indices. Define D_0 u = u(0) and
D_{j+1} u = D_j u - D_j(u shifted by one index).
Cross-multiplication and induction give

    (product_{i=0}^k (a+2i)) D_k u = L * 2^k * k!.

The right side is positive, so D_k u is a positive integer and at
least one. Also

    product_{i=0}^k (a+2i) > 2^k * (2^k * k!),

because the initial factor exceeds one and a+2i >= 4i for
1 <= i <= k. Hence L > 2^k. Lean verifies these statements
using only integer operations, without prime distribution, pairwise
coprimality, or rational arithmetic.

Taking a = 2n+3, no positive count at most 2^n can be divisible
by all p_i. Therefore F is satisfiable if and only if, for some
i in [0,n], C(F) is not zero modulo p_i.
[SmallModuli.lean](PvsNP/SmallModuli.lean) constructs both weighted
and grouped modular SAT procedures with that exact criterion. The
factor 2^n is itself evaluated by modular products, so the small
weighted evaluator never needs to materialize it. No random selection,
prime search, or large-grid enumeration is needed in this reduction.
It replaces the general integer evaluation problem by at most n+1
specified evaluations over small residue rings.

The first modulus alone is not enough: a four-variable CNF with
eleven satisfying assignments has zero count modulo 11 but nonzero
count modulo 13.

## Residue-only grouped projection

[SignedGroupModular.lean](PvsNP/SignedGroupModular.lean) first reduces
the signed coefficients after each grouped projection and proves
that deleting a state whose coefficient is zero modulo the selected
modulus preserves the desired residue. The same stage shape and
coefficient range are preserved.

[SignedGroupResidueOps.lean](PvsNP/SignedGroupResidueOps.lean)
refines this further:

* modAdd and modCompact reduce each coefficient sum, including
  insertions and merges.
* modHistogram evaluates the allowed cardinality of a histogram
  as zero if it has an empty domain, otherwise as 2^h.both
  reduced by repeated modular multiplication.
* modProject multiplies a reduced weight into the coefficient and
  consolidates again; expired variable groups are removed exactly.
* modFinal reduces each final multiply and add.
* bounded_mod_count_exact identifies the result with the preceding
  grouped modular evaluator for every rectangular coverage table.
* bounded_mod_stage_range, bounded_mod_stage_unique and
  bounded_mod_stage_keys retain the residue bound and the
  existing shape-budget bound.
* bounded_mod_sat_all proves correctness for every CNF, using the
  canonical code length as a valid variable bound.

For the small modulus family, retained positive coefficients have
O(log(n+2)) bits. The operations on two reduced scalar values
require at most a constant multiple of that many bits before the
next modular reduction. Histogram counts and row masks remain
separate data; their storage is not eliminated by modular arithmetic.

## Scope

This is an unconditional deterministic criterion, not a proof of
polynomial-time general SAT. The number of distinct histogram keys,
the cost of processing those keys, or the cost of directly evaluating
the weighted clause-event transform may still be exponential.
The small modulus theorem proves that a polynomial number of
logarithmic-bit residue evaluations suffices. A polynomial-time
implementation of these particular residue queries is still needed
to deduce P = NP in the [original machine model](PvsNP/Classes.lean).
The existing representation lower bounds remain relevant; no general
machine lower bound follows from them.

[Regression tests](tests/SmallModuli.lean) cross-check the direct
Boolean count, large-modulus recovery, small weighted residues, and
both grouped residue implementations.

Verified executable examples:

| Formula | Exact count | Residue result |
| --- | ---: | --- |
| Four-variable formula with five forbidden words | 11 | mod 11 = 0; mod 13 = 11 |
| Positive 2-by-2 grid | 7 | All five moduli agree |
| Opposed wide clauses, 200 variables | 2^200 - 2 | Large-modulus recovery and sampled moduli 403 to 803 agree |
| Positive path, 24 edges | 196418 | Sampled moduli 53 to 103 agree; peak 2 grouped keys at modulus 53 |
| Twelve positive units followed by one wide positive clause | 1 | All 13 moduli agree; peak 13 keys normally, 11 at modulus 33, 12 at modulus 47 |

The detector was also tested on every integer count from zero through
2^n for each n from zero through twelve. The 100-edge grouped path
interpreter experiment was stopped for runtime, so no new modular
claim is made for that larger example.
