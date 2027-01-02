# Expanded wire sparsity and distinct clause width

The previous chronological transport bounds extended resolution by
the number of gates, numbered resolution instructions, and the
maximum normalized semantic expansion of all stored clauses and
their pivot strips. This round bounds the latter observable using
the actual expansion of individual wires and distinct-variable
clause width.

## Uniqueness and a product over distinct variables

[BooleanPCWireSparsity.lean](PvsNP/BooleanPCWireSparsity.lean)
proves that the support of a normalized unit-coefficient polynomial
is included in the support of any fitting equivalent polynomial.
The normalized row has no repeated monomial keys, so its length
cannot exceed the other row's length. Two normalized equivalent
rows have exactly equal lengths, independently of list order.

For clause c and wire-polynomial family w, define one factor per
variable x in the distinct scope of c:

- x does not occur: constant one;
- only positive occurrences: normalized 1+w(x);
- only negative occurrences: normalized w(x);
- both signs: zero.

The product of these factors has the same F2 value on every original
Boolean assignment as the normalized semantic falsity row S(c)
from the previous round. Each factor is evaluated at the actual
lifted ordered extension run; the product records precisely that
no literal in c is true. No assumption of satisfiability is used.

If each expanded wire has at most K normalized monomials, every
factor has at most K+1 terms. Multiplication and normalization give

    |S(c)| ≤ (K+1)^width(c).

Here width(c) is the number of **distinct variables**, not literal
occurrences. Both repeated literals and opposite polarities are
handled by the actual factor. A pivot strip cannot increase the
distinct scope.

## Actual finite wire measure

The forward normalized wire network expands each ordered gate into
original-coordinate Boolean polynomials. The backwards substitution
representation used by the semantic replay has identical values,
and the new uniqueness lemma gives identical term counts.

The finite observable `wireDensityValue` is the maximum of one
and the forward normalized term counts at all allocated extension
wires. Original and padded coordinates have at most one term, so
they do not require extra expansion budget. The exactness theorem
characterizes this observable by all allocated wire-length bounds.
This counts actual expanded functions, not a conservative product
of syntactic gate charges and not the size of the compact circuit.
No efficient way to calculate the observable is claimed.

For an accepted real numbered ER certificate with distinct width
bound W on the **complete stored clause database**, let K be its
actual measured wire density. The theorem
`er_density_le_wire_power` proves that the previous all-strip
semantic density R satisfies

    R ≤ (K+1)^W.

The proof uses the exact numbered checker, the actual gate list,
boundedness of every stored source clause, and the scope bound
for every strip. Width-three input alone is not a bound on proof
width.

## Inherited exponential lower bound

`width_three_er_wire_size_tradeoff` gives the same hard width-three
CNF family as before, on n=L(Lq+1) variables and 6n clauses,
L=8·364791569817010176 and q>0. For every accepted ER certificate
with G gate records, T resolution instructions and any actual
width bound W, its measured wire density K obeys

    R = (K+1)^W
    2^q ≤ (6n+4G)R + T(2R((n+1)R+R²)+R) + 1.

Here R on the right is an upper bound on all-strip density, rather
than its exact value. This is one formula for all source certificates
and all choices of width bound.

For every fixed W and polynomial c(N+1)^k in the encoded input
length N, `er_no_joint_wire_polynomial` gives a width-three UNSAT
formula such that every accepted ER certificate of width at most W
exceeds the polynomial in at least one of G, T or K. This follows by
dominating the induced density bound with
((c+1)(N+1)^k)^(W+1) and using the preceding no-joint-polynomial
theorem.

This is **not an unrestricted extended-resolution proof-size lower
bound**. Both the width and normalized wire expansion can grow,
and a small gate circuit can have a large expansion. This neither
establishes NP≠coNP nor resolves P vs NP.

## Regression

[BooleanPCWireSparsity.lean](tests/BooleanPCWireSparsity.lean)
checks 159 clause shapes (empty, repeated, opposite signs, signed
pairs) across eight assignments of a shared nonlinear network.
The measured wire density is six. Four copies of the same negative
literal have distinct width one and a three-term falsity row; a
tautological row reduces to zero. Six forward/backward term counts
agree. A real three-step, 43-bit identity-extension certificate has
width two, wire density one, and exact all-strip density two; its
kernel-checked upper bound is four. Seven OR gates on eight inputs
have measured wire density 255, illustrating why small circuit size
does not imply small expansion.

Lean 4.34.1: strict new-module check, full 680-job build, axiom
audit of 14,972 theorem declarations, and the prior semantic-size
and resolution-width regressions passed. No extra axioms or proof
placeholders were introduced.
