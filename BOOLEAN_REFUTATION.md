# Boolean-quotient UNSAT certificates and an exact sparse obstruction

This is a new proof-system direction, distinct from finding a general
SAT algorithm. We work over the integer Boolean quotient x_i^2=x_i.
For a clause C_i, let F_i be its falsity polynomial: the product of the
falsity indicators of its literals. F_i(a)=1 precisely when C_i is false.
A refutation is an explicit list of sparse integer multipliers H_i with

    sum_i H_i F_i = 1    (in the Boolean quotient).

[BooleanRefutation](PvsNP/BooleanRefutation.lean) verifies this identity
by exact support-key consolidation, not by enumerating assignments. It
checks the number of multipliers, their mask widths and (in the safe
external verifier) literal bounds. A satisfying assignment would make
the sum zero, so success certifies UNSAT. Conversely, for every
unsatisfiable bounded CNF the telescoping multipliers

    H_i = product_{j>i} (1-F_j)

give the identity 1-product_i(1-F_i). The executable underlying normal
forms are square-free; the proof uses the established uniqueness of
Boolean-quotient coefficients. The checker is sound without a caller
boundedness assumption through `verify`, and `verify_cnf_iff_unsat`
provides a complete certificate relation using the concrete formula code.

## Exact minimum size, not just a bad construction

[BooleanRefutationLower](PvsNP/BooleanRefutationLower.lean) proves a
sharp lower bound for **every** checked certificate in this representation.
For n variables consider the n+1-clause contradiction

    (x_1 OR ... OR x_n) AND (NOT x_1) AND ... AND (NOT x_n).

Despite the elementary contradiction, every sparse certificate has
at least 2^n multiplier terms in total. This is not an asymptotic
estimate: the verified theorem `exact_minimum` includes a checked
certificate attaining precisely 2^n for every n, including n=0.

Reason: the wide clause's false indicator is the point mass at the
all-zero word. All unit-clause products vanish at zero, so the first
product must equal that point mass on the whole Boolean cube. The unit
part is consequently the indicator that at least one variable is true.
Möbius inversion makes every nonempty support coefficient equal to
-(-1)^|support|, hence nonzero. Each negative unit contributes only
one monomial factor x_i; every input multiplier term contributes at
most one support to the unit part. Therefore at least 2^n-1 terms
are required on the units, plus at least one on the wide clause.
The explicit optimum uses constant 1 on the wide clause and telescoping
suffix multipliers on the units.

The lower bound is **representation-specific**. Factored multipliers
can write products (1-x_j) succinctly, and the example has a trivial
ordinary linear scan for contradiction. This does not establish a
general lower bound for other proof systems or deterministic machines.
The width of its first clause is n; it also does not prove an exponential
obstruction for fixed width 3.

## Measured and proved operation charges

[BooleanRefutationCost](PvsNP/BooleanRefutationCost.lean) instruments the
actual insertion traversal and normalization equality/zero tests.
For total multiplier term count T, maximum clause width W and total
literal occurrences L, define M=2^W*T+1 and K=(2^W)^2+2^W. The raw
residual has at most M terms. Its normalization uses at most M^2+M
support equality tests and coefficient-zero tests. Including clause
expansion and multiplication, the charged operations are at most

    L*(2^W+K) + 2^W*T + M^2+M.

This is polynomial in L and T for fixed W. Mask width, integer bit
lengths, list traversal and a formal Turing-machine implementation of
the verifier have not yet been charged here. In particular no
unit-cost assumption about arbitrarily large integers is made.

Regression: `lake env lean -DwarningAsError=true --run tests/BooleanRefutation.lean`.
The tests compare telescoping checks with truth-table answers on 240
bounded small formulas, reject malformed certificates and exercise the
exact optimum for n=0 through 8. The family has exact term counts
1, 2, 4, ..., 256 in those cases. At n=8, the raw residual contains 512
terms and the instrumented normalization makes 65,792 tests.

## Next question

Can a compact proof representation with efficient **sound checking**
avoid this exact sparse obstruction on broad CNF families? A factored
expression can compress this example, but the generic Boolean quotient
identity problem is itself SAT/UNSAT-hard. Any proposed general
polynomial certificate theorem must account for this distinction and
for actual machine-level verification cost. P versus NP remains open.
