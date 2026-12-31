# Spectral boundary dimension and executable cost

This extends the [verified Walsh contraction](AFFINE_FOURIER.md).
The suffix-support filter preserves the final zero coefficient, but
that alone does not explain the computational resources it needs.
The new result bounds each actual intermediate frontier by a
constructible linear-algebraic parameter, bounds integer magnitudes
and raw products, and gives an all-size example attaining the
exponential boundary even though satisfiability is trivial.

## 1. A Gaussian system for the spectral boundary

For a clause order and a cut between its prefix and suffix, let
$K_P$ and $K_S$ be their homogeneous kernels. Explicit affine
restriction rows are included in the prefix. A retained mask
annihilates both kernels: multiplication has introduced only XORs
of prefix masks, and the suffix filter removes frequencies which
do not annihilate the suffix kernel.

Define the boundary space by the equations

$$
B = \{s : s\cdot x=0\ \text{for every }x\in K_P\cup K_S\}.
$$

[AffineFourierBoundary.lean](PvsNP/AffineFourierBoundary.lean)
constructs exactly this space without enumerating exponentially
many kernel vectors. A normalized kernel with $d$ free coordinates
is parameterized by a verified affine key. Evaluating a linear
functional on the zero seed and the $d$ unit seeds suffices to
determine whether it vanishes on every point of the space. These
$d+1$ images become homogeneous equations on the *frequency* mask.
The zero seed also handles possible affine offsets. For the two
kernels, combine the two lists and normalize them by Gaussian
elimination.

Let $b$ denote the number of free coordinates of this boundary
space. [AffineFourierCuts.lean](PvsNP/AffineFourierCuts.lean) proves
that at **every** prefix/suffix split of every bounded affine CNF:

- The actual projected state has unique full-width mask keys.
- Every key lies in the constructed boundary space.
- Its length is at most $2^b$, where $0\le b\le n$.
- The state obtained by processing the prefix is exactly the
  corresponding state of the executable projected trace.

The parameter is the dimension of the intersection of the two
annihilators, not the number of literals, variables or clauses
crossing a cut. The proof uses the actual Gaussian construction.
It does not require an independently assumed dimension formula.

## 2. A bit-size bound and explicit work charges

[AffineFourierMass.lean](PvsNP/AffineFourierMass.lean) defines the
absolute coefficient mass of a sparse integer polynomial.
Convolution has raw mass exactly the product of the two masses;
normalization, pruning and deletion of zero coefficients never
increase it. The numerator of one row has mass at most two,
and that of a clause with $l$ literals has mass at most $2^{l+1}$.

If a processed prefix contains $L$ literal occurrences and $m$
clauses and the initial system has $r$ restriction rows, the
entire retained state has mass at most $2^{r+L+m}$. In particular,
each stored integer coefficient has this magnitude bound.
A raw convolution with the next $l$-literal clause has mass at
most $2^{r+L+m+l+1}$. These bounds apply to pruned states even
though they need not be the original full truth function.

[AffineFourierWork.lean](PvsNP/AffineFourierWork.lean) proves
a stronger representation-size estimate for a single clause:
its sparse numerator has at most $2^l+1$ terms. At a cut of
dimension $b$, multiplying the actual state by that numerator
generates at most

$$
R=2^b(2^l+1)
$$

raw ordered products. The list-based normalizer performs at most
$R^2$ key comparisons; its instrumented comparison count is
defined alongside the original insertion algorithm. These are
distinct charges. They do not include the bit cost of integer
arithmetic, mask comparison, or Gaussian normalization and are
not a formal original-Turing-machine runtime theorem.

## 3. Reuse suffix kernels and stream restriction rows

[AffineFourierCache.lean](PvsNP/AffineFourierCache.lean) builds
the suffix-kernel table once from right to left. It extends the
already normalized tail with only the incoming clause's
homogeneous rows. The canonical-key proof shows that every
cached pruning function is exactly the original recomputed
function. The execution trace and scalar are therefore unchanged.
There are $m$ extension attempts plus one initial empty kernel,
rather than a full suffix normalization requested separately at
each of the $m+1$ positions. The stack contains $m$ suffix entries
and one initial kernel.

[AffineFourierStream.lean](PvsNP/AffineFourierStream.lean)
removes a remaining initialization problem: the original algorithm
could expand all explicit restriction rows before it pruned.
Convert each restriction into its exact unit affine clause and
stream it along with the formula. The model predicate and count
are formally unchanged, while the large initial product is no
longer required.

## 4. A kernel-verified exponential-width example

[AffineFourierWide.lean](PvsNP/AffineFourierWide.lean) proves a
concrete obstruction to a uniform small-boundary assertion.
Let $U_n$ be the $n$ coordinate-unit clauses that force every
bit to zero. Order the formula as two consecutive copies
$U_n U_n$.

At the middle cut the suffix contains every coordinate mask, so
no frequency can be pruned. The scaled prefix is the delta
function of the all-zero word. Orthogonality proves that every
one of its $2^n$ full-width Walsh coefficients is exactly one.
Uniqueness and finite-cardinality arguments yield the exact
lower and upper bounds:

$$
|\mathrm{frontier}(U_n,U_n)|=2^n,\qquad b=n.
$$

Lean verifies the state at this position of the actual trace,
not merely the existence of a large alternative representation.
The CNF itself is satisfiable with a unique solution. Pairing
the two copies of each unit adjacently instead gives very
small width in the executable regressions. This is a lower
bound on this particular order-dependent representation,
not on SAT algorithms or even on all orders of this formula.

## 5. Experiments

The executable [regression](tests/AffineFourierBoundary.lean)
compares the full, projected, cached and streamed counts with
direct enumeration on 100 deterministic random small formulas.
All 542 trace cuts satisfy the proven rank and mass bounds.
The largest observed retained width is 64, with maximum rank six.

| Duplicated units | Separated peak / rank | Adjacent peak / rank | Exact count |
|---:|---:|---:|---:|
| 4 | 16 / 4 | 2 / 1 | 1 |
| 8 | 256 / 8 | 2 / 1 | 1 |
| 10 | 1,024 / 10 | 2 / 1 | 1 |

The exact separated width holds for all sizes by the theorem.
The adjacent widths in this table are measured, not a claimed
all-size theorem.

The positive grid CNFs in row-major edge order and their
invertible triangular parity-coordinate changes produce:

| Grid | Coordinate representation | Peak | Boundary rank | Exact count |
|---|---|---:|---:|---:|
| 3x3 | ordinary | 8 | 3 | 63 |
| 3x3 | parity-rotated | 8 | 3 | 63 |
| 4x4 | ordinary | 14 | 4 | 1,234 |
| 4x4 | parity-rotated | 14 | 4 | 1,234 |

A 128-variable independent hub with 127 clauses retains only
two frequencies, with middle rank one and exact count
$2^{127}+1=170141183460469231731687303715884105729$.
The triangular parity-coordinate version gives the same numbers.
The streamed 128 independent restriction rows have a unique
solution and peak one: the full unpruned row product was not built.

## Scope

The results expose a real structural parameter and give exact
algorithmic work estimates. The boundary can be exponential
even in a small, easy instance under a bad order. It remains
necessary to study how to choose, decompose or bypass high-rank
cuts for arbitrary CNF and to connect the cost of a resulting
algorithm to the original deterministic machine model.
No solution to P versus NP is asserted.
