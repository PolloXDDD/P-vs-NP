# Conservative gate extensions of Boolean polynomial calculus

The previous sparse proof-size obstruction applies to explicit
normalized polynomial rows, even with arbitrary **unused**
coordinates. It does not apply automatically to proof systems
that introduce variables with new defining equations. This round
formalizes that distinction using ordered Boolean gates. It does
not establish a polynomial proof-size bound for arbitrary CNFs.

## One small equation per gate

[BooleanPCExtensionGate](PvsNP/BooleanPCExtensionGate.lean) constructs
the algebraic normal form over F2 for each constant, unary or
binary truth table. For a binary table f(a,b), write c=f(0,0).
The value polynomial is

    c + (c+f(1,0))*x + (c+f(0,1))*y
      + (c+f(1,0)+f(0,1)+f(1,1))*xy.

The gate equation is z plus that polynomial. It is normalized
using the existing square-free quotient, so repeated input
coordinates and cancellations are handled. Its cap is at most
two and it contains at most five monomial occurrences. The
evaluation identity is proved for every valid gate and assignment.

## Conservativity and the CNF bridge

[BooleanPCExtensionModel](PvsNP/BooleanPCExtensionModel.lean) uses
the existing ordered CircuitCNF gate semantics. If all original
indices are below n and g gates reference only earlier indices,
every original model lifts to a model of the added gate equations,
preserving all original coordinates. Every extended model
projects to an original model. With the original coordinates
fixed, all defined gate coordinates are uniquely determined.
Extra coordinates past the declared gates need not be unique.

The key `extension_sat_iff` proves exact equivalence of original
SAT and existence of an extended polynomial zero model.
`extended_refutation_sound` in
[BooleanPCExtensionBridge](PvsNP/BooleanPCExtensionBridge.lean)
then establishes soundness of a constant-one derivation.
The proof checks every derivability rule against any zero model.

Each truth-table gate already has at most four CNF clauses
of width at most three. At any assignment, at most one such
clause is false, including when both inputs alias the same wire.
The normalized gate equation is equivalent to the sum over F2
of these clauses' falsity polynomials. Thus
`derive_gate_from_cnf` proves the gate equation using the existing
degree-three calculus, without treating it as an unverified axiom.

[BooleanPCExtensionTransfer](PvsNP/BooleanPCExtensionTransfer.lean)
substitutes those small derivations in an extended derivation.
For a cap d≥3 admitting the original CNF clauses, it transfers a
constant-one refutation to the augmented CNF at the **same cap**
and obtains an independently checked numbered proof through the
existing exporter. Full degree remains complete, with no uniform
polynomial bound on that degree. The gate equation rows alone
cost at most 5g monomial occurrences or (5(m+1)+1)g explicit
row bits for g gates in ambient dimension m; these bounds do
not count the subsequent entire proof.

## Bit substitution at the same degree

[BooleanPCUnitSubstitution](PvsNP/BooleanPCUnitSubstitution.lean)
defines the square-free Boolean derivative D_i p by selecting
terms containing x_i and deleting that coordinate. If p has
degree ≤d+1, the resulting normalized derivative has degree ≤d.
Its value is exactly p|x_i=0 + p|x_i=1 over F2.

Given the separately derived bit equation x_i+b=0, the identity

    p|x_i=b = p + (x_i+b) D_i p

is valid in the quotient. The correction is derivable by the
existing monomial multiplication rule at cap d+1. Consequently
`Derivable.substitute_bit` restricts a previously derived row
without increasing its proof degree. This theorem is not a
rule for guessing a satisfying assignment: the bit equation
must already have a derivation.

[BooleanPCExtensionPropagation](PvsNP/BooleanPCExtensionPropagation.lean)
applies this construction to constants and arbitrary unary or
binary truth tables. Gate equations plus derived input bit
equations give the correct output bit equation at the same cap,
including the case of repeated input indices. The theorem
`derive_run_values` proves the result for every wire of any
well-ordered circuit, given all its original input bits as
derived equations.

## Example family: wrong output on a pinned circuit

[BooleanPCExtensionPinned](PvsNP/BooleanPCExtensionPinned.lean)
formalizes refutations of an assertion that contradicts the
evaluated output of a completely pinned circuit. All input pins
are explicit CNF unit premises. The result uses degree two with
the gate equations, and transfers to an actual degree-three
numbered proof for the CNF gate encoding. The output constraint
is on a defined wire; it is intentionally an added constraint,
not itself a conservative extension of the input pins alone.

[BooleanPCExtensionPinnedSize](PvsNP/BooleanPCExtensionPinnedSize.lean)
also proves bounds for the actual exporter. Put B=(m+1)^3 and
T=(B+1)(B+3), where m is the ambient dimension. There exists an
accepted numbered proof with at most T instructions, a replay
with at most BT monomial occurrences, and explicit row data
length at most ((m+1)B+1)T. This follows from the established
capped exporter bound, distinct support masks in each normal
row, and exact replay row count.

This is a polynomial structural proof-size result for a family
where every primary input has already been fixed. It is not a
polynomial-time SAT algorithm and does not solve P versus NP.
In particular, it does not show that adding arbitrary extension
gates to the earlier hard CNFs gives short refutations.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/BooleanPCExtension.lean
```

The tests cover all constant and unary tables and all sixteen
binary tables both with distinct and repeated input indices
(38 gate descriptions), 304 pointwise equation/row-sum
comparisons, 912 Boolean derivative comparisons, eight exact
model lifts and eight exported independently checked
degree-three pinned-circuit refutations.
