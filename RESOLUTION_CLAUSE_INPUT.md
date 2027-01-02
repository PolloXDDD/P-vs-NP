# Direct clause-falsity proofs and nonzero variable products

The [arithmetic replay](RESOLUTION_POLYNOMIAL_ARITHMETIC.md) handles
addition, both multiplier signs, and the final constant-one
contradiction. The input instruction remains the missing link in
a reverse simulation from the actual square-free polynomial calculus
to extended resolution. This development proves two independent
parts of the required input constructor.

## A linear numbered proof from the original clause

For a clause of length k whose variables all precede a fresh index a,
the existing ordered circuit clauseGates(a,c) allocates:

- a constant-true accumulator a;
- for each literal, one unary gate whose output is true precisely
  when that literal is false;
- one AND gate combining that output with the previous accumulator.

There are exactly 1+2k gates, and the last wire a+2k is the
falsity bit of the entire clause. The gate definitions are their
actual truth-table CNF encoding, not semantic premises added to
the checker.

ResolutionClauseInput introduces guardedClause(a,c) = [not a] ++ c.
The original source clause covers this larger clause by subsumption.
For one literal l and current accumulator a, write t=a+1 and z=a+2.
The two pairwise resolutions of actual AND truth-table rows give
covered implications (not z or a) and (not z or t). Resolving
the second with an actual literal-gate row gives
(not z or the complement of l). Resolution of the guarded clause
with the first implication replaces the old guard by the new guard.
Resolving on l then removes that occurrence. This uses at most
five genuine numbered steps.

If the opposite sign of l appears later, the third implication
already subsumes the desired guarded suffix. Thus no resolution
with a tautological pivot parent is necessary. Repeated same-sign
occurrences may disappear together, and the actual stronger
clause still covers the required suffix. The empty source clause
already subsumes the zero unit.

guard_tail iterates this invariant. The main theorem
allocated_clause_falsity_zero starts from an actual source clause
in the database, declares exactly the 1+2k fresh ordered gate
definitions, and produces a checked resolution trace of at most
5k instructions whose final database covers the negative unit on
wire a+2k. No unit asserting its zero value is assumed.
The covered clause can be a stronger subclause (including the
empty clause), so no weakening instruction is introduced.

## Equality for a polynomial row that may be nonzero

The earlier multiplication proof transported a previously proved
zero unit. That is not enough to build an input polynomial from
intermediate partial products, which can be nonzero.

ResolutionVariableEquality removes that assumption.
dist_chain_equality needs only the two actual neutral XOR pins.
The first AND is zero because its accumulator is the old neutral
wire. The distributed neutral and this first product are equal;
dist_chain_proof then advances equality once per factor.
The final distributed XOR sum equals the direct AND of the full
original XOR output and the variable. The final product is a
real gate, with its actual definition rows and earlier index.

For r explicit terms, the equality cost is

    D(r) = localSteps(5,3) + 2 localSteps(2,2) + distributionCost*r.

allocated_raw_variable_equality reuses the actual variable factor
allocation, matching normalized monomial supports. The new raw
row is covered, and its output equals the actual direct product
gate's output. It uses the earlier rawVarGateCost(n,r) and a
numbered proof bound

    rawVarEqualityCost(n,r) =
      replaceCost(variableFactorCost(n),r) + D(r) + transCost.

allocated_reduce_equality allocates the actual coefficient-reduced
row, returning a checked equality rather than transporting a
zero unit. allocated_variable_equality combines both actual stages
by re-embedding their chronological runs and then applying equality
transitivity. It returns the reduced row, the earlier direct AND
wire, its gate rows, and the checked equality between their
outputs. With s reduced terms its gate and proof bounds are

    variableEqualityGateCost(n,r,s) =
      rawVarGateCost(n,r) + reduceRowGateCost(n,r,s)
    variableEqualityProofCost(n,r,s) =
      rawVarEqualityCost(n,r) + polynomialCompareCost(n,r,s) + transCost.

The entire construction is independent of whether the old
polynomial is zero; only its actual circuit definitions, alignment,
and earlier-wire bounds are required.

## Regression checks

- Five concrete clause shapes: singleton, five negative literals,
  mixed signs with repeated variable, tautology, and empty clause.
  The theorem is instantiated on each actual encoded database with
  no assumed output unit. All 47 assignments verify the circuit's
  falsity bit.
- An explicit four-instruction numbered proof on the singleton
  source produces a clause containing only negative output
  literals. The checker rejects an invalid forward reference.
- For p=x+y+xy, all four assignments (including three with old
  output one) check the allocated base circuit's raw product.
  The raw and reduced equality theorems are instantiated with
  the actual covered definitions only; reduction of p*x is x.

The general existential proof witnesses are kernel-checked, not
evaluated into executable large proof traces. These are local
checks, not claims about a fresh kernel replay of all imported
declarations or GitHub CI.

## Remaining gap

The direct clause-falsity circuit now has an actual zero proof,
and variable-product equality no longer presupposes zero.
It remains to derive arbitrary nonzero XOR concatenation and
complement-product equalities and connect the circuit to the
precise reduced clauseFalse polynomial of a real input instruction.
Then the full mixed chronological replay and explicit encoded
size bounds must be completed. The source polynomial expansion
can itself be exponential in clause width, so bounds charge
explicit terms rather than compressed source instructions.
No proof of P=NP or P≠NP is obtained.
