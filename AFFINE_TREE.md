# Contextual spectral contraction on clause trees

The [linear spectral boundary](AFFINE_BOUNDARY.md) depends on
clause order. A single bad middle cut can retain exponentially
many frequencies. The new implementation generalizes contraction
to an arbitrary binary tree of clauses, with independent,
kernel-checked arithmetic and proofs of exactness under
reordering.

## 1. Contextual replacement theorem

[AffineFourierTree.lean](PvsNP/AffineFourierTree.lean) defines
trees with empty nodes, single-clause leaves and binary products.
A subtree has a flattened formula and an exterior formula. At each
node, both children are contracted against the exterior plus the
other child's formula. The two polynomials are convolved; frequencies
which cannot be matched by the parent exterior are pruned.

The proof is stronger than a statement about one final count.
For every polynomial $q$ of full-width masks supported in the
exterior row space (equivalently annihilating the exterior kernel),

$$
[0](P_{\mathrm{contracted}}q)=[0](P_{\mathrm{full}}q).
$$

Here $[0]$ denotes the coefficient of the zero frequency. At an
internal node, the other child times the exterior test polynomial
is a compatible test for the first child, even if that other child
has already been contracted. The proof uses orthogonality and
associativity of the actual verified convolution evaluation.
It does not assume that a pruned intermediate polynomial has
the same truth function as the unpruned product.

[AffineFourierTreeCount.lean](PvsNP/AffineFourierTreeCount.lean)
applies the contextual result to single-frequency test polynomials.
This proves that **every retained coefficient** equals its
corresponding full-subtree coefficient. In particular, for a
subtree of $D$ literal occurrences each retained coefficient
lies in $[-2^D,2^D]$, by character orthogonality. This is sharper
than the earlier absolute-mass bound and does not depend on
the number of tree nodes. At the root, the zero-frequency test
gives the exact model count. Arbitrary permutations of the leaves
preserve the predicate and count.

## 2. Boundary dimension and measured work

[AffineFourierTreeBounds.lean](PvsNP/AffineFourierTreeBounds.lean)
proves that the retained mask keys at each node lie in the common
annihilator of its subtree and exterior homogeneous kernels.
For subtree boundary dimension $b$ the actual state contains at most
$2^b$ distinct keys. A node with child dimensions $b_L,b_R$
produces at most $2^{b_L+b_R}$ raw ordered convolution products,
and the list normalizer's key-comparison count is bounded by
the square of that quantity. The tree mass is at most
$2^{D+m}$, where $m$ counts subtree clauses.

A measured evaluator shares both child results and records the
subtree, exterior, retained spectrum, raw-product count and
key-comparison count. Its result exactly equals the uninstrumented
contraction, and every recorded state satisfies the boundary
bound. The recorded comparison charge concerns internal
convolutions; construction of leaf factors and Gaussian
normalization are separate.

[AffineFourierMeasured.lean](PvsNP/AffineFourierMeasured.lean)
counts the comparisons while consolidating each list only once,
and its returned state and records are proved exactly equal to
the original measurement. This avoids repeatedly rebuilding
consolidated suffixes merely to count work.

[AffineFourierRoot.lean](PvsNP/AffineFourierRoot.lean) uses the
zero-mode pairing theorem directly at the root: match the two
child frequency lists instead of forming their full Cartesian
product and then discarding all nonzero frequencies.
The count is proved equal to the original tree contraction.
The optimization does not eliminate high-width child states.

## 3. Tree construction

[AffineFourierTreeOrder.lean](PvsNP/AffineFourierTreeOrder.lean)
provides two verified choices:

- Pair adjacent trees repeatedly to build a balanced tree, preserving
  the exact order of the input clauses.
- Greedily select an indexed pair whose merged component has smallest
  boundary dimension against the remaining forest. The exact leaf
  permutation and minimum score among enumerated candidates are
  proved. No global optimality is claimed.

[AffineFourierGroups.lean](PvsNP/AffineFourierGroups.lean)
first puts equal clauses into the same subtree, preserving all
occurrences and thus their dyadic scaling. This is a cheap way to
avoid the separated-duplicate obstruction before rank search.

[AffineFourierGreedyCost.lean](PvsNP/AffineFourierGreedyCost.lean)
proves that a forest of $m$ components has exactly $m(m-1)$
ordered indexed pair candidates. The total candidate charge
is bounded by fuel times $m^2$. A scored implementation stores
each candidate's score once, and selects exactly the original
greedy tree. This bounds rank-score requests, not the cost of
the Gaussian algebra within each request.

## 4. An exact all-size escape from a previous obstruction

The preceding chapter established a genuine width $2^n$ in the
linear order $U_n U_n$, two consecutive copies of $n$ independent
coordinate-unit clauses forcing the zero assignment.

[AffineFourierUnitTrees.lean](PvsNP/AffineFourierUnitTrees.lean)
proves orthogonality of the individual coordinate unit masks.
If a subtree and its exterior consist of coordinate-unit clauses
and share no coordinate clause, every retained mask annihilates
every unit seed. It must be the zero mask. Consequently the
entire subtree retains at most one key. A single coordinate-unit
leaf retains at most two keys.

[AffineFourierPairChain.lean](PvsNP/AffineFourierPairChain.lean)
constructs a tree that makes the two occurrences of each coordinate
siblings and joins the resulting groups. Its leaves are a verified
permutation of the original separated input. All complete groups
have disjoint exterior coordinate supports. For **every** natural
number $n$, every recorded node therefore retains at most two
keys (the theorem pair_chain_peak_two). This is an all-size theorem about
the actual executable measurement trace.

[AffineFourierTreeWork.lean](PvsNP/AffineFourierTreeWork.lean)
proves that the pair chain has $4n+1$ nodes. The total internal
raw-product charge is at most $4(4n+1)$, and total internal
list-key comparisons at most $16(4n+1)$. Thus the exponential
representation from the previous bad order is not compulsory
for this family. These linear charges still exclude the
Gaussian kernels and the cost of individual bit operations.

## 5. Regression results

The executable regression is [tests/AffineFourierTree.lean](tests/AffineFourierTree.lean).
It includes direct small-cube cross-checks, arbitrary grouping,
positive grids and a duplicate-unit family whose full separated
linear spectrum is exponentially larger than the paired tree.

All 100 random instances passed (89 SAT, 11 UNSAT). The balanced
and duplicate-grouped trees visited a total of 1,668 recorded
nodes, with peak 64. The first 25 random instances additionally
checked Gaussian rank bounds at every recorded node of both
trees; three small cases also ran the scored greedy search.
All counts matched the streamed linear solver and direct
enumeration.

| Duplicate units | Method | Peak | Rank | Internal raw products | Key comparisons |
|---:|---|---:|---:|---:|---:|
| 4 | balanced, original order | 16 | 4 | 304 | 2,424 |
| 4 | grouped or greedy | 2 | 1 | 19 | 16 |
| 4 | paired chain | 2 | 1 | 20 | 16 |
| 8 | grouped | 2 | 1 | 39 | 32 |
| 8 | paired chain | 2 | 1 | 40 | 32 |
| 10 | grouped | 2 | 1 | 49 | 40 |
| 10 | paired chain | 2 | 1 | 50 | 40 |

The separated balanced tree on eight variables also returned
count one using direct root pairing, without constructing its
full root convolution. On 32 variables the paired chain
recorded peak two, 160 raw products and 128 key comparisons,
with count one. The theorem gives the width bound for every
size, not just this experiment.

Balanced trees do not always help. The ordinary and invertibly
parity-rotated positive grids give identical results:

| Grid | Linear peak | Balanced peak | Balanced rank | Raw products | Key comparisons | Exact count |
|---|---:|---:|---:|---:|---:|---:|
| 3x3 | 8 | 32 | 5 | 712 | 9,860 | 63 |
| 4x4 | 14 | 168 | 8 | 9,208 | 1,703,016 | 1,234 |

This is a concrete reason to measure or optimize tree boundaries
rather than assuming a balanced tree is preferable. For the
rotated independent hub on 33 variables, the balanced tree had
peak two, 124 raw products and 124 key comparisons, returning
$2^{32}+1$ models.

## Scope

A tree can remove the particular exponential order obstruction
without changing the model predicate. It is not established
that every CNF has a tree of small spectral boundary width, or
that the greedy construction would find it. The work counts
do not formalize a polynomial-time unrestricted deterministic
machine implementation. P versus NP remains unresolved.
