# Chronological sparse size after extension elimination

The preceding width and degree transfers were ordinary derivability
statements. This round counts **actual stored chronological rows**,
so reusing a parent does not recursively duplicate its proof.

## Sparse multiplication

[BooleanPCChronologicalMultiply.lean](PvsNP/BooleanPCChronologicalMultiply.lean)
uses the existing `Chronological` relation and its actual
`RowRule.multiply`, `RowRule.add`, `RowRule.copy` and `RowRule.zero`
constructors. The ambient dimension and degree cap are both n. Given
an already stored normalized row p, multiplying by a monomial traverses
its occupied mask bits. Every intermediate variable multiplication
has at most |p| terms, since multiplying by a single variable does
not increase the raw term count, and reduction cannot increase it.
A final copy records the exact normalized product. At most n+1 rows
and (n+1)|p| monomial occurrences are appended, including the case of
the empty support.

For a unit-coefficient multiplier q with |q| ≤ R, the proof reuses p
for each monomial rather than rederiving p. The partial products and
sums are normalized, and partial sums have at most |p|R terms.
`Chronological.append_polynomial_bounded` bounds the additional
rows and monomial occurrences by

    rows ≤ (n+2)|q|+1
    sparse size ≤ |q|((n+1)|p|+|p|R).

The multiplier itself is **not** assumed to be a proved row or
introduced as an axiom. Zero factors and zero rows are allowed.

## Real numbered extended-resolution run

[BooleanPCSemanticReplay.lean](PvsNP/BooleanPCSemanticReplay.lean)
defines S(c) by substituting the actual ordered extension circuit into
the normalized falsity polynomial of clause c, then reducing in the
original n coordinates. On every original assignment, S(c) agrees
with the clause's falsity at the lifted circuit run. This does not
assume that the original CNF is satisfiable.

For each actual valid resolution step with pivot x and parents p, q,
the resolution identity after substitution gives

    S(resolve x p q) =
      S(p)·S(strip x q) + S(q)·S(strip x p)  (as Boolean F2 functions).

It holds even for repeated pivot occurrences. The two parent rows
are already stored. Apply the sparse multiplier theorem to both
stripped factors, then append the normalized resolvent using a legal
add rule. If each parent, stripped factor, and resolvent has at most
R terms, the new sparse size is at most

    B(n,R) = R((n+1)R+R²)
    C(n,R) = 2B(n,R)+R.

The original clauses enter via actual input rules; all extension
definition clauses enter via zero rules after substitution. A
chronological induction over the real numbered run preserves every
stored semantic clause row. The final empty clause is equivalent to
one and is recorded by a copy.

For an accepted extended-resolution certificate with F original
clauses, G registered gates and T numbered resolution instructions,
`er_semantic_trace` proves existence of a refuting trace without
extension variables whose total stored monomial occurrences are at most

    (F+4G)R + T C(n,R) + 1.

Here each gate contributes at most four defining clauses. The
destination proof does not unfold the parent derivation trees.

## Measured density and the inherited exponential tradeoff

[BooleanPCSemanticDensity.lean](PvsNP/BooleanPCSemanticDensity.lean)
defines the exact finite all-strip density R of an accepted source
proof. It is the maximum number of normalized terms in S(c) and
S(strip x c) over the final stored clauses c. Only x occurring in c
need be inspected: a strip of an absent variable leaves c unchanged.
This is a conservative observable; it charges even strips not used
by a particular proof. The equality `semantic_density_iff` and
`er_density_exact` connect the actual finite measurement to the
semantic predicate. No claim is made that the measurement is fast.

With the earlier L=8·364791569817010176 and n=L(Lq+1), q>0,
`width_three_er_measured_tradeoff` proves existence of an
unsatisfiable width-three CNF with 6n clauses such that every
accepted extended-resolution proof, using its **actual measured R**,
satisfies

    2^q ≤ (6n+4G)R + T(2R((n+1)R+R²)+R) + 1.

`er_no_joint_polynomial` states the consequence directly in the
canonical encoded input length N. For every coefficient c and
degree k there is one such hard input on which every accepted ER
certificate exceeds c(N+1)^k in at least one resource: its gate
record count, numbered resolution step count, or exact all-strip
semantic density. The proof uses the explicit earlier sparse
no-polynomial theorem and a uniform 12B^4 upper bound whenever
n+1, F, G, T and R are all bounded by B.

**This is a joint resource lower bound, not a general ER proof-size
lower bound.** In particular, even a small circuit can have an
exponentially large normalized semantic expansion. Such a circuit
can evade the small-density premise without requiring a long
extended-resolution proof. This result does not establish NP≠coNP,
P≠NP, or P=NP, and provides no efficient proof-search algorithm.

## Regression

[BooleanPCSemanticSize.lean](tests/BooleanPCSemanticSize.lean)
instantiates the chronological bounds in the kernel for a 2-term
stored row multiplied by a 3-term polynomial, an empty monomial
support, and a zero multiplier. The exact normalized product has
4 terms, and all 8 Boolean assignments agree. A real 43-bit
identity-extension refutation with 3 numbered steps has measured
density 2 and an original-coordinate refuting trace with at most
115 stored monomial occurrences. The stricter density bound 1 is
rejected. Eight nonlinear repeated-pivot checks use a shared
three-gate network. Two small OR-chain term counts are verified in
the kernel; the seven-gate OR chain on eight inputs expands its
negative and positive output-literal falsity rows to 255 and 256
terms respectively in the executable regression.

Lean 4.34.1 verification: strict new-module checks, full 679-job
build, and axiom audit of 14,923 theorem declarations passed;
the earlier width and nonlinear-count regressions also passed.
No extra axioms or proof placeholders were introduced.
