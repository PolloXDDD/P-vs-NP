# Actual polynomial reduction by numbered resolution

The preceding [monomial registry](RESOLUTION_MONOMIAL_REGISTRY.md)
related explicitly chosen monomial lists when the normalized registry
words were equal. The new result discharges that equality premise
for the actual polynomial-calculus reduction, and allocates both
original and reduced polynomial rows without an external registry.

## XOR multiplicity

occurrenceParity is the parity of the number of times a given wire
index occurs in a factor list. The evaluation of an XOR chain on
the single-index indicator assignment is its occurrence parity,
up to XOR with the initial bit. The earlier normalization semantics
therefore preserves each occurrence parity. For a strictly increasing
list, each parity equals membership. Hence

    a ∈ normalizeFactors true xs ↔ occurrenceParity a xs = true.

Two normalized XOR words are equal exactly when their occurrence
parities agree for every wire index. This is a syntactic statement
about canonical words, not a general Boolean-equivalence inference.

## Signed coefficients and actual reduce

The polynomial calculus uses

    reduce p = ((merge p).filter (fun t => odd t.2)).map (fun t => (t.1,1)),

where the filter in the actual implementation tests each merged term's
integer coefficient. A polynomialWord takes each original term with
odd integer coefficient and maps its mask through an arbitrary
function key : Bits → Nat. Its length is at most the raw term count.

For every key and every a, Lean proves that the occurrence parity of
this word is the odd parity of the existing arbitrary formal linear
functional on the polynomial with test function s ↦ (a == key s).
That functional does not require the monomial values to arise from
a Boolean assignment. Its parity is preserved by merge/filter/map,
so the actual reduce implementation preserves every occurrence parity.
Consequently:

    normalizeFactors true (polynomialWord key (reduce p))
      = normalizeFactors true (polynomialWord key p).

No injectivity hypothesis on key is needed; collisions are allowed,
including the constant map. It is the parity of the whole fiber
that is preserved. Signed coefficients, including negative and even
coefficients, are covered. The coefficient selector specialization
also proves exactly that (s,1) occurs in reduce p iff the original
integer coefficient sum of s is odd. Addition is handled by the
actual raw list concatenation and the same reduction theorem.

## From algebraic identity to a genuine numbered proof

RowAlignment connects a list of actual MonomialPlans to the
odd terms of an explicit polynomial: their normalized support
lists equal the maskFactors translations, occurrence by occurrence.
The chosen registry word is exactly a polynomialWord under the
syntactic key function that selects the first common representative
wire for each support. The canonical-equality premise of the previous
registry theorem now follows from the actual reduce code, including
arbitrary key collisions.

allocated_reduce_comparison proves equality between the already
covered original and reduced XOR outputs with fresh representative
normalization gates and explicit polynomial step bounds.
allocated_add_comparison does the same for the raw concatenation
of two operand rows, followed by reduce. Connecting two separately
named operand XOR outputs to that concatenated block is still a
separate accumulator identity.

## Fully allocated explicit rows

For each odd term, maskPlan creates an already canonical AND list
of the variable indices from its fixed-width mask. maskPlans and
maskGates allocate the monomial blocks successively; their definitions
and output positions are covered by their actual CNF clauses.
rowGates appends a fresh XOR block of those original monomial outputs.

For a polynomial p whose masks all have width n, with starting
index at least n, Lean proves:

- All actual row gates are fresh and ordered.
- Every monomial plan is valid in the gate CNF, and the row
  alignment is derived from the construction.
- Every monomial output is an earlier variable for the XOR block.
- The row output is literally the last allocated gate.
- The total row gate count is at most (n+2)*length(p)+1.

allocated_polynomial_reduction allocates two independent rows for p
and reduce p, then adds the representative normalization blocks.
It proves a numbered equality between their original output wires
in the complete augmented CNF. No external monomial registry, row
alignment, gate coverage or semantic equality hypothesis remains.

Let r = length(p), r' = length(reduce p), and let G(k) be the previous
cubic gate-count bound for XOR normalization. The entire extension
uses at most

    (n+2)*(r+r')+2+G(r)+G(r')

gates, and the numbered proof bound is polynomialCompareCost(n,r,r').
Since r' ≤ r, the uniform gate bound is also at most

    2*((n+2)*r+1+G(r)),

with numbered instructions bounded by polynomialCompareCost(n,r,r).
All constants in these structural polynomials are independent of the
input wire indices. The polynomials concern explicit row sizes, not
the possibly exponentially smaller compressed source instruction word.

This is a full allocated proof for coefficient normalization of one
explicit polynomial. The remaining instruction bridges are named
operand addition/concatenation, variable and complement multiplication
(distribution over a named XOR chain and support union), clause
falsity of input rows, and chronological proof conversion. Encoded
target bit size and executable construction time must also be
separately justified. This does not prove the full reverse simulation
or settle P vs NP.

## Verification

A mixed signed row of eight terms with two-bit supports includes
coefficients -3, 2, 1, 5, -1, -2, 1, -3. The actual reduce cancels
two supports and retains two odd supports. The original and reduced
row allocations use 26 gates; outputs at indices 21 and 27 agree
with the actual polynomial evaluation on all four assignments.

Lean kernel-instantiates the fully allocated numbered resolution
proof, with actual source and target gate definitions, for this
row and verifies the exact odd support membership. An additional
784 signed coefficient cases pass for both an injective key and a
constant key, exercising the actual reduce and XOR normalization
implementations. The larger nonconstructively selected resolution
proof witness itself is not claimed to have been executed.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionPolynomialReduction.lean
~~~
