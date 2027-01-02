# Complete arithmetic segments and the final resolution contradiction

The [addition](RESOLUTION_POLYNOMIAL_ADD.md) and
[variable multiplication](RESOLUTION_POLYNOMIAL_VARIABLE.md)
developments provide the underlying fresh extensions and numbered
zero-unit proofs. This round completes the complement multiplier,
combines all actual arithmetic instructions across a chronological
source replay, and connects a proved constant-one row to an actual
empty resolution clause.

## General sum-to-target bridge

allocated_aligned_comparison takes actual source and target row
alignments, covered monomial definitions, and a syntactic equality
of normalized coefficient words for every representative-key map.
That identity implies the specific common-registry equality needed
by the earlier allocated proof theorem. No arbitrary semantic
equivalence is an inference rule.

The previous addition construction is now reused by
allocated_sum_target. It allocates a fresh concatenated neutral XOR
block of the two already proved zero operands, then a fresh target
row, with an actual numbered comparison between their outputs.
It derives the concatenation's zero and transports it to the
specified target. The existing allocated_polynomial_add theorem
is preserved as the specialization r = reduce(p ++ q) using the
proved coefficient normalization identity.

For operand lengths totaling k and target length s, the gate
bound remains addGateCost(n,k,s), and the numbered proof bound
remains addProofCost(n,k,s). The number of explicitly written terms,
not a possibly compressed source instruction encoding, is charged.

## Actual complement multiplier

The actual literal-falsity polynomial for a positive literal
is 1-x. With fixed-width masks, the earlier complement_word
theorem establishes that its actual interleaved signed raw product,
after reduce, has the same normalized word as the concatenation
p ++ rawVarProduct(n,i,p) for every key.

allocated_complement_product first produces the actual raw
variable product with a checked zero proof. In that resulting
database, the original row still has its proved zero unit.
It allocates the concatenated XOR and the actual reduced
complement row using allocated_sum_target and complement_word.
join_gate_runs re-embeds the two actual proofs so that all gates
are declared in one ordered extension without increasing the
number of resolution instructions.

For r = length(p), the actual raw variable product has length r
and the complement raw product has length 2r. Coefficient reduction
does not increase the explicit term count. Accordingly the bounds are

    complementGateCost(n,r) = rawVarGateCost(n,r)
                               + addGateCost(n,2r,2r)
    complementProofCost(n,r) = rawVarProofCost(n,r)
                                + addProofCost(n,2r,2r).

The source's actual successful next instruction determines the
literal index and the exact reduced result; the degree and reference
checks are preserved. simulate_complement_step updates the
chronological RowTable. simulate_multiply_step handles both signs
with a single conservative size bound given by the sum of the
variable and complement bounds.

## Entire arithmetic replay

DerivedOnly distinguishes the two actual arithmetic instruction
constructors (.add and .multiply) from .input.
simulate_derived_step performs the actual operand lookups, without
the caller specifying which polynomial those references denote.
The real accepted next result is retained.

For n fixed mask coordinates and an upper bound R on the number
of explicitly written terms of every prior row, one arithmetic
instruction uses at most

    derivedGateCost(n,R) = addGateCost(n,2R,2R)+multiplyGateCost(n,R)
    derivedProofCost(n,R) = addProofCost(n,2R,2R)+multiplyProofCost(n,R).

All bounds are monotone in the explicit term count. Source replay
retains all prior rows. Thus an upper bound R on all rows of an
actual final source table also bounds the intermediate operands.

simulate_derived_replay inducts on an arbitrary accepted
arithmetic-only segment. If it has k instructions, it supplies
a single well-formed fresh extension and actual numbered
resolution run with at most k times the above gate and proof
bounds. All old circuit rows remain usable and exactly k new
row descriptors are appended, matching the actual final source
row list index by index. The proof does not assume that the
source segment was found efficiently, or that explicit row counts
are polynomial in the compressed source instruction encoding.

## Terminal empty clause

The source refutation checker specifically requires the constant-one
polynomial row. constant_one_alignment proves that its actual
RowWires has exactly one monomial, with empty factor word. That
monomial's actual neutral AND definition gives true, and the
actual singleton neutral XOR row gives a true output by a local
numbered proof.

A RowWires.Proved for the same row already entails its covered
zero unit. unit_conflict uses one actual regular resolution
step on the opposite units (or reuses an already covered empty
subclause). constant_one_refutation derives the literal empty
clause in the checked output database, with at most localSteps(6,3)+1
numbered instructions. table_constant_refutation finds the proved
constant-one row through its actual table reference.

This completes both arithmetic inference constructors and the
terminal contradiction, but not the input clause constructor.
The remaining input bridge must prove the actual clause-falsity
polynomial row zero from the corresponding actual CNF clause,
with a resource bound in the explicit representation. General
mixed input/arithmetic replay, final encoded target proof size,
and any general complexity separation are still open. None of
this asserts P=NP or P≠NP.

## Verification

For p = x+y+xy, the actual complement multiplier 1-x yields
y+xy after coefficient reduction. The actual source checker
accepts degree cap two, rejects cap one, invalid variable index,
and invalid row reference. Kernel instances cover both literal
signs, the empty row, and a four-instruction arithmetic replay
using the variable product, complement product and two additions.

The concrete old, raw-variable, concatenated and complement
target base circuits use 49 gates. All eight assignments agree
with actual polynomial evaluation, including both assignments
satisfying the given earlier zero unit.

The constant-one terminal theorem is kernel-instantiated with
the actual allocated row and a given zero unit. An explicit
one-step opposite-unit resolution run is executed and returns
the empty clause. The larger nonconstructively chosen extension
and proof witnesses are not claimed to have been executed.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionComplementMultiplyStep.lean
~~~
