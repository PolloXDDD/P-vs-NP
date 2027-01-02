# Nonlinear gate count and depth in the actual extension system

The preceding [semantic wire-degree barrier](BOOLEAN_PC_EXTENSION_DEGREE.md)
forces large original-coordinate Boolean polynomial degree in some
extension wire of a successful degree-three certificate. This round
converts that algebraic condition into two structural circuit
requirements.

## Backward substitution charges a gate once

[BooleanPCGatePullback.lean](PvsNP/BooleanPCGatePullback.lean)
assigns charge one to a binary truth-table gate whose quadratic
algebraic-normal-form coefficient is nonzero, and zero to every
other gate. The count t is the sum over the actual ordered extension
records. A gate with repeated inputs may be charged even if its
actual output simplifies to an affine function; this is a count of
the recorded truth tables, not of minimal Boolean circuits.

For a polynomial p and fresh output coordinate j, the pullback along
a gate g is its restriction at j=false plus its Boolean derivative
at j multiplied by the actual gate-value polynomial, all normalized
in F2. The derivative removes one occupied position. Therefore for a
positive degree budget D the new row has degree at most

    D + nonlinearCharge(g).

This works for arbitrary signed integer source coefficients and
arbitrary reuse of the gate output. The arithmetic is in the
square-free Boolean quotient. The parity evaluation of the pullback
equals evaluation of the old row on the word with j updated to the
actual gate value. Repeating in reverse gate order proves a degree
bound D+t for the complete pullback and exact evaluation against the
ordered circuit execution.

## Count bound on real wire functions

[BooleanPCNonlinearCount.lean](PvsNP/BooleanPCNonlinearCount.lean)
starts with a degree-one coordinate polynomial, pulls it backward,
then substitutes the original-coordinate inputs (the unused source
padding is fixed as in the previous round). Every wire has a
representation of degree at most 1+t. The representations preserve
all original coordinates and model every actual gate clause,
irrespective of satisfiability of the original formula.

This bound survives shared nonlinear subcircuits: merely adding the
forward degrees of two parents can overestimate the actual degree.
[BooleanPCWireCountExact.lean](PvsNP/BooleanPCWireCountExact.lean)
goes further and proves the additive bound for the actual normalized
forward wire polynomials too. The two representations evaluate to
the same Boolean function on every assignment. Coefficient
uniqueness transfers the degree bound without requiring any
particular row ordering.

Let C=364791569817010176 be the existing finite expansion radius
constant. For n≥7, k≥1 and

    C * 4 * (4*k + 1) ≤ n,

`width_three_nonlinear_count_barrier` constructs an unsatisfiable
width-three formula with 6n clauses on at most n variables. Every
accepted actual degree-three ExtendedPC certificate of that formula
has at least k charged nonlinear extension gates. There is no limit
on its number of affine gates or proof instructions.

## Nonlinear depth

[BooleanPCNonlinearDepth.lean](PvsNP/BooleanPCNonlinearDepth.lean)
propagates the maximum of the input depths, adding one only for a
charged quadratic gate. The conservative forward degree profile is
at most 2^h at depth h, and the actual normalized wire degree is no
larger.

For the analogous input condition C * 4 * (4*2^h + 1) ≤ n, every
accepted degree-three extended certificate on a hard formula must
have some allocated extension wire with nonlinear depth strictly
greater than h. The joint theorem
`width_three_joint_nonlinear_barrier` imposes both requirements on
the **same** hard formula whenever 2^h≤k and the count condition
above holds.

These are a linear nonlinear-record-count lower bound and a
logarithmic nonlinear-depth lower bound (with the explicit large
constant), not an exponential lower bound on extended proof size.
They do not rule out general extension circuits of polynomial size
and do not establish P≠NP.

## Validation

Lean 4.34.1: 672 build jobs, 14,796 theorem declarations passed the
strict axiom audit. [Regression](tests/BooleanPCNonlinearCount.lean)
checks 38 truth tables (including repeated inputs), 304 pointwise
pullbacks of a signed degree-two row, and 264 wire/assignment
comparisons. Three shared nonlinear gates give a forward profile of
five but actual output degree three; a balanced three-gate network
has degree four and nonlinear depth two. Ten affine gates have
charge and nonlinear depth zero. The actual previously accepted
nine-instruction identity-gate certificate retains zero charge.
The extension-elimination, linear-radius and extended-equivalence
regressions passed.

The unrestricted P versus NP question remains open.
