# Certified replacement of independently named monomial factors

The previous [normalization theorem](RESOLUTION_NORMALIZATION.md)
compared two lists of numeric factor-wire indices. Equal products
may be computed on different wires, so the literal equality of
those indices is too restrictive for an XOR of AND products.

This development proves the missing equality transport for explicit
monomial lists, and connects monomial supports to the project's actual
fixed-width Boolean-polynomial bit masks.

## Collect separately numbered equality proofs

FactorPairs is a positionwise relation between two equally long lists.
If every position supplies EqProof with at most K numbered steps,
collect_factor_proofs embeds and concatenates those proofs into one
actual checked database. All earlier implications remain covered.
The total number of supplied proof steps is at most K*n.

The two accumulator blocks may have different starting indices,
different factors and independently allocated outputs.
block_pair_congruence derives the output equality from the collected
factor equalities and the actual gate clauses. It charges the initial
constant equality and at most one bounded congruence derivation at each
position. The combined replacement bound is

    R(K,n) = K*n + P + B*n,

where P = 2*localSteps(2,2) and B = binaryRuleCost are fixed natural
numbers. This is not an uncharged semantic equivalence rule.

replace_then_normalize composes replacement with the earlier actual
numbered normalization proof. If the representative XOR word
normalizes to the empty list, replacement_cancels derives a zero
unit consequence on the original output. It charges the additional
local pin transport.

## Independent AND products and shared representatives

MonomialPlan records a starting gate index, a variable word and
an explicit normalization plan. Valid requires actual gate coverage,
a valid plan, the quadratic move bound and a bound L on the word
length. The output is the original AND accumulator wire, while its
support is the canonical normalized variable list.

If two valid monomials have literally equal supports,
MonomialPlan.compare derives equality of their original output wires
with at most C(L,L) numbered instructions, where C(n,m) is the
previous compareCost polynomial. The proof permits repeated
variables, independently allocated constants and different outputs.

MonomialPairs gives each occurrence of a monomial an explicitly
chosen representative with the same support. The resulting equality
proofs are collected, re-embedded and transported into XOR sums.
compare_monomial_sums relates two original XOR outputs when the
canonical representative words agree after XOR normalization, with
the bound

    R(C(L,L),n) + R(C(L,L),m) + C(n,m) + 2*T,

where T = transCost, and n,m are the numbers of monomial occurrences.

The finite registry removes the need to externally specify each
representative. selectMonomial selects the first member matching
a canonical support. It is proved to return a member of the registry
with that support whenever an original member exists. Any two members
with the same support select the same actual representative. The
selection itself is syntactic: the equality used in the proof is
still derived separately from the actual gate definitions.

allocate_registry_comparison starts with covered original monomial
and XOR blocks and adds only fresh, correctly ordered representative
XOR normalization blocks. If all registry outputs are earlier than
the new starting index, the total new gate count is bounded by

    (1+n)(n²+n+1) + (1+m)(m²+m+1).

It returns a proof of equality of the two original outputs in the
augmented CNF, with the same explicit numbered step bound above.
The canonical-equality hypothesis concerns representative index
lists. It is not an assumption about all Boolean circuit functions.

## Exact mask support union

maskFactors translates the existing fixed-width Bits support to a
strictly ordered list of selected variable indices starting at an
arbitrary offset. Its length is at most the mask width. Every selected
index lies within the corresponding interval, and the translation is
injective at a fixed width.

For AND normalization, membership is exactly preserved. Two strictly
ordered lists with equal membership are literally equal. Consequently
a translated mask is fixed by AND normalization, and, for two masks of
equal width,

    normalizeFactors false (maskFactors k s ++ maskFactors k t)
      = maskFactors k (union s t).

Here union is the actual zipWith-or operation used by the project's
Boolean quotient monomial multiplication. This is an exact syntactic
bridge for the support of a product, including overlapping variables.

Still missing: an allocation and checker-level translation of each
actual polynomial-calculus input, addition, variable/complement
multiplication, and equivalence instruction, including distribution
over XOR, normalization of coefficient parity, and costs measured in
the source and target bit encodings. No unrestricted reverse simulation
or P vs NP result follows from this round.

## Verification

The regression builds two distinct monomial accumulators:

- [0,1] with output wire 4;
- [1,0,0] with output wire 8 and an allocated normalization plan.

Both have the same canonical support. Their original XOR has wire 22.
The registry chooses [4,4] (or [8,8] in the reversed registry).
Lean kernel-instantiates the actual numbered equality proof for wires
4 and 8, the complete allocated comparison to an empty XOR at wire 23,
and a zero unit proof for wire 22.

The concrete gate circuits use 26 gates including the explicit
representative normalization, and pass all four assignments.
A further 256 pairs of four-bit masks check exact support union and
injectivity at a fixed width. The actual circuits and mask operations
are executed; the full larger nonconstructively selected resolution
proof witnesses are not claimed to have been executed.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionMonomialRegistry.lean
~~~
