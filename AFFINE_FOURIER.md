# Cross-key affine inference and projected Walsh contraction

The [previous weighted hierarchy](AFFINE_WEIGHTED.md) consolidated
identical affine intersections. This chapter changes the representation
in two ways: use actual covering identities between *different*
spaces, and contract in a sparse Walsh character basis instead of
constructing intersection spaces.

Neither procedure assumes a polynomial representation for arbitrary
CNF. All stated algorithmic equivalences below concern the definitions
in this repository and the original Boolean predicate.

## 1. Exact cross-key inference

[AffineTripleMerge.lean](PvsNP/AffineTripleMerge.lean) chooses candidate
equations from the first affine basis that are implied by the other
two spaces. Gaussian normalization builds a candidate super-space.
The three original spaces are contained in it, by the verified
entailment test. The exact three-event coverage calculation certifies
the merge only if no uncovered model remains. This gives pointwise
union equality, not a heuristic density threshold.

The test is complete for the chosen candidate, but no completeness
claim is made for the common-row construction as a general affine hull
algorithm. In particular, a shared linear combination need not be a
row of the first basis.

[AffineTripleScan.lean](PvsNP/AffineTripleScan.lean) searches indexed
triples, preserving every unselected event. Every triple contraction
deletes two entries, while the existing pair contraction deletes one.
The loop gives an exact union at a joint pair/triple fixed point.
[AffineTripleCost.lean](PvsNP/AffineTripleCost.lean) bounds the triple
tests per pass by the cube of the number of events and all iterations
by the fuel times that cube. This counts candidate triple tests, not
the cost of pair scans, Gaussian elimination or machine transitions.

[AffineTripleInference.lean](PvsNP/AffineTripleInference.lean) repeats
inference after each forced affine half-cut. The final residual
predicate is pointwise equivalent to the input, and its exact
counting routine is kernel-verified.

## 2. Conditioning on a common equation

[AffineHub.lean](PvsNP/AffineHub.lean) uses a different structural
rule. If all forbidden events imply an affine row $r$, the branch
where $r$ is false contains no forbidden event. Its cardinality is
computed by Gaussian nullity alone. Only the branch where $r$ holds
still needs a general solver. The exact partition theorem and
soundness of the detected common row are proved.

This bypasses the exponential intersection hierarchy of the independent
hub example from the previous chapter: events $x_0=0,x_i=0$.
When $x_0=0$, each surviving event is an affine half and forces
$x_i=1$. When $x_0=1$, every assignment to the other variables
is allowed. The exact total for $m$ such events in $n$ variables is
$2^{n-1}+2^{n-m-1}$.

## 3. Integer-scaled Walsh representation

[AffineFourier.lean](PvsNP/AffineFourier.lean) defines the character
of mask $s$ on assignment $a$ as

$$
\chi_s(a)=(-1)^{s\cdot a}.
$$

The dot product is over $\mathbb F_2$. Multiplication is XOR
convolution, since $\chi_s\chi_t=\chi_{s+t}$. The implementation
reuses the equal-key integer coefficient normalizer; its evaluation
in the new basis is independently proved.

For an affine equation $r\cdot a=b$, its scaled indicator is
$1+(-1)^b\chi_r(a)$, with denominator 2.
[AffineFourierCount.lean](PvsNP/AffineFourierCount.lean) multiplies
these numerators for the false rows of a clause and subtracts that
product from the corresponding power of two. This produces the
scaled indicator of the clause. The full numerator is the product of
the explicit affine restrictions and the scaled clause indicators.
All computations are exact integers; no floating point is used.

If $D$ is the number of restriction rows plus the total number of
literal occurrences, the whole numerator evaluates to $2^D$ times
the acceptance indicator. Orthogonality shows that every nonzero
frequency sums to zero over the Boolean cube. Thus the zero-mode
coefficient $c_0$ obeys the kernel-checked equality

$$
2^n c_0=2^D\,\#\mathrm{SAT}.
$$

Its sign decides satisfiability, and exact integer division gives
the count. [AffineFourierDual.lean](PvsNP/AffineFourierDual.lean)
proves all pairwise character orthogonality relations, recovers any
coefficient by a twisted sum, proves coefficient uniqueness from
pointwise equality and bounds each stored coefficient of the full
numerator between $-2^D$ and $2^D$.

## 4. Project before the next convolution

[AffineFourierSupport.lean](PvsNP/AffineFourierSupport.lean) proves
that all frequencies of a product annihilate the common kernel of
its input coefficient masks, and that a canonical full-width
numerator contains at most $2^n$ distinct masks.

[AffineFourierPrune.lean](PvsNP/AffineFourierPrune.lean) proves the
exact zero-mode pairing identity: the zero coefficient of the
product of two polynomials is the sum of products of matching
coefficients. Consequently, any current frequency outside a
certified support of the suffix can be removed without changing
the final zero coefficient.

[AffineFourierKernel.lean](PvsNP/AffineFourierKernel.lean) implements
this filter by constructing a homogeneous Gaussian system for the
remaining clause masks. A frequency survives if its dot product
with every vector in that kernel is zero, using the existing
verified affine entailment algorithm. It is not necessary to
enumerate all XOR combinations of the suffix masks.

[AffineFourierProjected.lean](PvsNP/AffineFourierProjected.lean)
multiplies one clause at a time and immediately filters the result
against the remaining suffix. It is formally equivalent to the
unprojected exact count for every bounded affine CNF. The proof
preserves the final scalar, not the full intermediate truth
function. The trace measures retained key width, not temporary
raw convolution size or bit-time.

## 5. Executable regressions

[tests/AffineTripleFourier.lean](tests/AffineTripleFourier.lean)
compares triple inference, common-row conditioning, full spectral
counting, and projected spectral counting against direct enumeration
on 120 deterministic small formulas (108 SAT, 12 UNSAT). A common
row is detected on 24 cases. Every assignment is also checked
against the full scaled Fourier numerator; the largest final
spectrum has 64 terms.

The dependent hub family from the weighted chapter has one event
$x_0=0,r\cdot x=0$ for each nonzero mask in $k$ leaf coordinates.
For $k\ge2$ the union is a half-space: three dependent cuts already
cover it.

| Variables | Events | Triple tests until first successful triple | Residual events | Full spectral terms | Exact count |
|---:|---:|---:|---:|---:|---:|
| 4 | 7 | 1 | 0 | 2 | 8 |
| 5 | 15 | 1 | 0 | 2 | 16 |
| 6 | 31 | 1 | 0 | 2 | 32 |
| 64 | 31 | 1 | 0 | 2 | $2^{63}$ |
| 128 | 7 | 1 | 0 | 2 | $2^{127}$ |

The one triple test is not a claim of one operation for the whole
solver: pair tests and row normalization also occur. For 31 events
the previous weighted hierarchy processed 17,396 Gaussian
intersection requests. The new route finds a covering half-space
rather than constructing that hierarchy. The Walsh numerator
also independently reduces to just two frequencies.

For the independent hub family with $m=32$ in 33 variables, the
conditioned branch has dimension zero and no residual events.
The projected spectral trace has peak two retained frequencies,
and the answer is $2^{32}+1$. For $m=64$ in 65 variables the
corresponding count is $2^{64}+1$; the same peak width is checked
by the regression. The full intersection hierarchy of that second
case has $2^{64}-1$ different keys and was not constructed.

## Scope and open direction

Different representations have different obstructions. The
triple candidate rule is not a complete recognition of an affine
union. The Fourier suffix filter can retain many frequencies when
the remaining row span is large. Gaussian preprocessing,
convolution, coefficient growth and the cost of maintaining the
kernel must all be considered for an actual complexity theorem.

The next question is whether conditional spectral support can
be contracted without retaining a large full-width span, and how
the width relates to the interaction between prefix and suffix
row spaces. The current results are exact structural improvements,
not a universal polynomial bound or a proof of P versus NP.
