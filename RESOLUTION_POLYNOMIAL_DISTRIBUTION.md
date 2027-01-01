# Numbered distribution of multiplication over XOR rows

This development prepares the variable multiplication rule of
the [chronological polynomial simulation](RESOLUTION_POLYNOMIAL_ADD.md).
It proves local and arbitrary-length distributivity in actual
numbered resolution, allocates the required fresh definitions, and
identifies the product of an existing monomial with the actual
Boolean-polynomial mask union.

## Local numbered distribution

For a fixed multiplier wire x, let a and b be an old prefix and next
factor. The five actual gate definitions describe

    A = a XOR b
    Z = a AND x
    M = b AND x
    Y = A AND x
    C = c XOR M.

The previously derived wire equality c = Z is represented by its
covered implication clauses. The local truth table implies Y = C,
and Lean constructs a genuine numbered resolution proof of that
equality. The proof is transported to arbitrary actual indices,
including aliases, through the earlier live-premise machinery.
No semantic equivalence is an inference rule.

The local formula has at most 22 clauses on nine local coordinates.
The uniform instruction bound D = 2*localSteps(22,9) does not
depend on the ambient database size or numeric wire labels.

## Arbitrarily long distribution

DistStep records the old factor wire, old next accumulator,
product factor, product next accumulator and distributed next
sum. DistRows records actual gate coverage, including the initial
AND product. It can supply the old XOR chain, the distributed
XOR chain, and the final product gate.

With equality of the initial distributed sum and product wires
already established, dist_chain_proof advances that equality
through every step. Its actual chronological run uses at most
D*k instructions, with k the number of factors.

For an old neutral XOR row already proved zero, its initial
product is zero by AND-unit transport. The new sum starts at zero.
The numbered chain proof relates its final sum to the last
old-prefix product. That product is pinned to zero using the
previously covered original row's zero unit. The final zero
is then transported by the proved equality.

The total numbered instruction bound is

    U(k) = 2*localSteps(5,3) + 2*localSteps(2,2)
             + D*k + localSteps(3,2).

The original zero unit must be covered in the earlier database;
the new zero unit is not appended as a fresh premise.

## Actual gate allocation

distGates allocates two fresh initial gates and three actual
definitions per old factor: its product M, the next old-prefix
product Y, and the next distributed sum C. The old XOR gates
are reused, not allocated again.

allocated_distribution_zero proves that whenever all original
factors, accumulator coordinates and the multiplier are earlier:

- The extension is fresh and ordered.
- Its gate count is exactly 2+3*k, including an empty chain.
- The distributed output is literally the last allocated gate.
- An actual numbered resolution run from the old database plus
  these gate clauses derives the distributed output zero unit,
  with bound U(k).

The product-factor list is retained explicitly, and
dist_allocated_factor_pairs proves that each position is the real
AND gate of the corresponding original factor and multiplier.

The distributed accumulator is noncontiguous. The generalized
chain_replace_proof collects actual factor equality proofs and
transports them through arbitrary independently named chains, not
just contiguous named blocks. If each factor equality costs K,
the full proof costs at most

    R(K,k) = K*k + 2*localSteps(2,2) + binaryRuleCost*k.

Thus distributed_block_compare connects the actual distributed
sum to a separately specified standard XOR block, provided the
factor equalities have their own numbered proofs.

## Multiplication of a named monomial

appended_and_product compares the actual AND of a named monomial
output and a multiplier x with a separately allocated AND block
for the original factor word followed by x. It relates the common
prefix and applies one actual binary congruence. Its proof bound
is P+B*k+B, where P = 2*localSteps(2,2) and B = binaryRuleCost.

mask_factors_variable establishes that the project's actual
variableMask at a valid coordinate i is translated into a one-element
factor list. appended_support_union combines this with exact
support membership to prove that the appended word normalizes to
the actual quotient product mask:

    normalizeFactors false (oldFactors ++ [i])
      = maskFactors 0 (union oldMask (variableMask n i)).

This allows repeated variables and an unsorted original word.
product_monomial_compare then composes the actual appended-product
equality with the earlier canonical monomial comparison. If the
appended and target monomial plans are valid and have the same
canonical support, the actual product gate is related to the target
monomial output with an explicit polynomial bound.

The remaining bridge is to allocate all such appended monomial
plans for a real row, derive each product-factor equality, align
the target row with the actual raw variable product, and transport
zero through its coefficient reduction. Complement multiplication,
input clause rows, full chronological replay and encoded proof
sizes remain open. The current results are structural proof-system
theorems, not a general SAT-time result or a P vs NP proof.

## Verification

The regression uses an old XOR word [0,1,0], multiplier wire 2,
and a fresh eleven-gate distributed chain. All eight assignments
agree with the actual product; the four assignments satisfying
the old zero unit have distributed output zero. Lean kernel-instantiates
the entire allocated proof, the actual product-factor gate relation,
the independently named noncontiguous-chain comparison, and the
empty-chain case.

The separate monomial example uses an existing [1,0] AND word,
appends variable 0, and normalizes to [0,1]. The actual product gate
at index 8 and target output at index 26 are related by the numbered
proof theorem. Twenty-five gates agree on all four assignments.
All 64 four-bit mask and valid variable-position pairs also pass
the exact support-union check.

These tests execute the actual gate circuits and mask operations
and kernel-check the larger proof-existence theorems; they do not
claim execution of the full nonconstructively selected numbered
witnesses.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionDistributiveAllocation.lean
~~~
