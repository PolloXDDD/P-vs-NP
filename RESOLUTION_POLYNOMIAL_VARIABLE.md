# Chronological multiplication by a variable

The [distributed XOR development](RESOLUTION_POLYNOMIAL_DISTRIBUTION.md)
proved the actual numbered distributive chain and related a single
product factor to an independently named monomial. This round
connects those results to the real polynomial-calculus multiplication
instruction for the variable multiplier, including the actual
coefficient reduction and chronological row lookup.

## Actual raw product and positional support

rawVarProduct n i p is the actual Boolean-polynomial multiplication
mul p (varPoly n i). Lean identifies it with a map of the original
explicit term list that takes each support union with variableMask n i
and retains the original signed coefficient. Its term count is
exactly the original term count. Filtering odd integer coefficients
commutes with this map.

For two RowAlignments of p and its raw variable product, the
corresponding monomial plans therefore have exactly the canonical
support of the old AND word with variable i appended. Any factor
index of an aligned original monomial is less than its fixed mask
width, even if the original factor word repeats or reorders indices.
No free bound on those indices is assumed.

allocate_product_matches allocates an appended normalization plan
for every actual product factor. The original monomial, corresponding
actual AND product gate, and independently allocated target monomial
already have covered gate definitions. The newly allocated appended
monomial connects them by the numbered product equality theorem.
The proof is embedded into the database of all fresh gates; no
equivalence is introduced as an uncharged premise.

For mask width n and k odd term occurrences, the additional gate
budget is G(n+1)*k, where G is the preceding cubic normalization
bound. Each product equality has a uniform numbered step budget

    K(n) = appendFactorCost(n+1) + compareCost(n+1,n+1) + transCost.

This matches actual product wire indices positionwise, including
multiple source monomials whose multiplied support becomes the same.

## Fully allocated raw variable row

The old RowWires is proved zero in the existing database.
The construction first allocates the actual distributed noncontiguous
XOR chain, then the explicit raw product row, then the appended
monomial comparison plans. All added gates are fresh and ordered.
The distributed zero proof and the numbered equality to the explicit
raw product output are composed. The returned RowWires is aligned,
covered, earlier than the next allocation, and has an actual covered
zero unit in the checked result database.

For r = length(p), the fresh gate bound is

    Rg(n,r) = 2+3*r+(n+2)*r+1+G(n+1)*r

and the numbered step bound is

    Rp(n,r) = distZeroCost(r)+replaceCost(K(n),r)+localSteps(3,2).

Only existing proved zero units are premises. The output zero is
not appended as a gate definition.

## Complete reduced variable inference

allocated_reduce_zero transports the proved zero unit of any explicit
row to a freshly allocated actual reduced row. The bounds for raw
length r and reduced length s are

    Dg(n,r,s) = (n+2)*s+1+G(r)+G(s)
    Dp(n,r,s) = polynomialCompareCost(n,r,s)+localSteps(3,2).

The construction may add new gate blocks after an earlier proof
stage. join_extension_runs and join_gate_runs prove that all such
gate definitions can instead be declared first, with the two genuine
numbered runs embedded in chronological order. The number of proof
instructions is preserved exactly and all rows of the second output
remain covered.

allocated_variable_product thus derives the actual reduced variable
product row with gate and step bounds Rg(n,r)+Dg(n,r,r) and
Rp(n,r)+Dp(n,r,r). The reduction never increases the explicit
raw term count.

The actual source calculus stores literal falsity polynomials:
a negative literal has falsity equal to the variable itself.
simulate_variable_step consumes a real successful numbered
multiplication by that literal, looks up its actual previous row
reference in the verified circuit RowTable, and extends the table
with the newly proved row at the same index. The source variable
range and degree check are not replaced. This completes the real
variable (rather than complement) multiplication inference.

## Complement coefficient-word bridge

For the other literal sign, the actual multiplier is 1-x.
Its raw product interleaves an unchanged term and a term whose
support is unioned with the variable mask and whose signed
coefficient is negated. With fixed-width masks, Lean proves that
this actual signed product has the same parity under every arbitrary
formal linear monomial functional as p followed by its raw variable
product.

In particular, the actual reduced complement product and the
concatenation p ++ rawVarProduct n i p have identical canonical
XOR words under every representative key, including collisions.
The allocated_complement_comparison theorem consequently compares
already covered concatenated and actual reduced complement blocks
without a semantic equality assumption. Its gate and instruction
bounds use their actual explicit row lengths.

The next step is to allocate the concatenated zero block and
compose this comparison into the full chronological complement rule.
Input clause-falsity rows, general chronological replay, final
refutation and target bit length remain to be formalized. The
current results are proof-system simulation theorems; they do not
give a general deterministic SAT procedure, a bound in the compressed
source instruction count, or a solution of P vs NP.

## Verification

The source example is p = x+y+xy, multiplied by x. The real raw
product is x+xy+xy and the actual reduced product is x. The
source degree-one checker accepts the reduced degree-one result
even though two raw degree-two terms cancel.

The regression kernel-instantiates the completely allocated raw
and reduced inferences, the actual chronological source step and
an empty row. Incorrect row reference, variable index and degree
cap are rejected. The old and raw-product base circuits have 34
gates; all eight assignments agree with the actual polynomial
evaluation, including the two models of the given old zero unit.
A further 192 signed coefficient cases pass term alignment and
complement canonical-word checks (for injective and constant keys).

The tests execute the actual base circuits and algebraic word
operations, and check the full proof-existence theorems in the Lean
kernel. They do not claim to execute the larger nonconstructively
selected resolution proof witnesses.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/ResolutionVariableMultiplyStep.lean
~~~
