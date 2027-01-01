# Connection to square-free polynomial calculus and expansion supports

This round connects the implemented degree cap to the classical
square-free polynomial calculus (PC) proof model. It also formalizes
the local support and restriction ingredients of an expansion-based
degree lower bound. It does not claim a general SAT lower bound.

## No degree overhead for variable-only PC

The previous checker allowed multiplication by either x or 1+x.
The classical variable-only PC rule uses x, with Boolean reduction
after each operation.

[BooleanPCVariable.lean](PvsNP/BooleanPCVariable.lean) proves that if
the old row p and its complement product (1+x)p are both legal at
degree d, then xp is legal at the same degree, since the latter
equals their sum in F₂. One variable multiplication and one addition
therefore realize the complement operation with the same cap.

[BooleanPCTranslation.lean](PvsNP/BooleanPCTranslation.lean) lifts
that fact through the actual numbered replay. A row-transfer
relation retains a reference to an equivalent, capped polynomial
for each source row. Every instruction is replaced by at most two
variable-only instructions; two concluding additions suffice to
produce the syntactic constant one. The theorem
`variable_refutation_translation` proves existence of a checked
variable-only refutation of length at most 2L+2 for a source proof
of L instructions. `variable_refutation_iff` and
`variable_detect_iff` give the exact equivalence of refutation
existence and detection, with the same degree bound.

The correspondence is with PC over the square-free Boolean
quotient, not a model charging the degree of a transient
unreduced ordinary polynomial. Both checkers retain the original
clause-scope admission guard, which is vacuous for inputs of
distinct-variable width at most d.

## Known external degree lower bounds

The primary literature already studies the same algebraic quotient:

- Michael Alekhnovich and Alexander A. Razborov, [Lower Bounds for
  Polynomial Calculus: Non-Binomial Case](https://static.aminer.org/pdf/PDF/000/209/798/lower_bounds_for_polynomial_calculus_non_binomial_case.pdf),
  Section 2 and Corollary 4.8. The authors work over the Boolean
  quotient and establish asymptotically linear refutation-degree
  lower bounds on random fixed-width CNFs at constant clause
  density, including characteristic two.
- Yuval Filmus, [Another look at degree lower bounds for polynomial
  calculus](https://www.cs.toronto.edu/~yuvalf/AlRa.pdf), Sections 2–4.
  This account uses square-free rows and variable multiplication
  and abstracts the local-support argument.

In particular, for random 3-CNFs with independently chosen
distinct-variable clauses and uniformly random signs, a constant
density of six gives probability of satisfiability at most
2^n(7/8)^(6n), which tends to zero. Together with the cited
degree lower bound, the literature supplies unsatisfiable
fixed-width formulas with growing required PC degree. The
variable-only translation explains why the complement operation
does not circumvent the classical bound. This is a connection
to an established theorem, not a new proof of that theorem:
at round 64 neither the probabilistic expander construction nor the
complete dynamic lower-bound argument had been kernel-formalized.
Round 65 proves the deterministic dynamic argument below; the
probabilistic linear-radius existence statement remained external
at round 65. The subsequent finite-counting proof establishes it in
[BOOLEAN_PC_LINEAR_RADIUS.md](BOOLEAN_PC_LINEAR_RADIUS.md).
Round 66 proves a coarser finite-counting existence result in
[BOOLEAN_PC_SAMPLING.md](BOOLEAN_PC_SAMPLING.md).

## Formal local support ingredients

[BooleanPCRestriction.lean](PvsNP/BooleanPCRestriction.lean) defines
one-coordinate Boolean restriction and proves the exact evaluation
identity, nonincreasing degree, preservation of a top coefficient
whose support omits that coordinate, and non-creation of any
nonzero coefficient on the old top-degree layer.

[BooleanPCIdeal.lean](PvsNP/BooleanPCIdeal.lean) proves that
membership in the generated Boolean quotient ideal is equivalent
to vanishing on all models of the selected clauses. Its converse
uses the earlier telescoping identity, multiplied by the target
polynomial. Multipliers are unrestricted; ideal membership alone
does not imply a low-degree dynamic derivation.

[BooleanPCPeeling.lean](PvsNP/BooleanPCPeeling.lean) proves that
removing a clause with a private variable outside a chosen leading
support can be justified by restricting that variable to satisfy
the removed clause. Iteration preserves the chosen top coefficient.
If such a sequence removes all clauses, the chosen coefficient
must be zero in every ideal consequence of the corresponding
degree bound.

[BooleanPCSupport.lean](PvsNP/BooleanPCSupport.lean) formalizes
relevant sets of **clause positions**, including the case of repeated
clauses as distinct positions. Under an expansion hypothesis stated
as a ratio of positive integers and the appropriate degree budget,
every relevant set occupies at most half the permitted clause-set
size. Their union is relevant, hence a maximal relevant support
exists. Monotonicity and locality under addition of variables
already appearing in the larger support are proved.

[BooleanPCSupportPeel.lean](PvsNP/BooleanPCSupportPeel.lean) shows
that a small clause set containing the maximal relevant support
can be shrunk to that support when it provides an ideal consequence
with a given leading monomial. Excess clauses are removed by
private-variable restriction. The coefficient of the leader
and absence of larger same-degree monomials are preserved.

[BooleanPCSupportAxioms.lean](PvsNP/BooleanPCSupportAxioms.lean)
proves empty-support and input-clause membership prerequisites
and trims irrelevant variables from local representatives.
These pieces establish the support-localization and leading-term
preservation prerequisites for a degree-ordered proof. The
remaining task is the invariant for all derived rows, including
multiplication of a combination whose individual products may
exceed the cap. This cannot be replaced by merely checking the
original monomial multiples.

## Regression

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/BooleanPCSupport.lean

An independent test compiler converted six supplied implication
chain refutations to variable-only proofs. All were accepted
at degree 3; the 257-variable example has 1,027 original and
1,410 converted steps. The restriction tests checked 3,920
exact assignment evaluations and 720 top-layer coefficient
conditions. A concrete two-clause maximal-support example
also instantiates the general ideal-localization theorem.

All the new results concern mathematical proof formats. They
do not imply P=NP or P≠NP; the problem remains open.

## Kernel-checked dynamic degree barrier (round 65)

The local-to-global argument is now complete for any formula supplied
with the stated boundary-expansion property. No external theorem is
imported and no assumption of polynomial-time computation is made.
The original numbered checker and closure detector are unchanged.

For a clause-position set S, let ∂S be its variables occurring in exactly
one selected clause. For integers a > 0, b ≥ 0, r > 0, assume

    a |S| ≤ b |∂S|    for every S with |S| ≤ r.

The Lean theorem
[expansion_no_refutation](PvsNP/BooleanPCExpansionBarrier.lean)
states that for every proof sequence ss,

    2 b (d+1) ≤ a r  ⟹  Calculus.verify n d f ss = false.

The same hypotheses imply
[expansion_detect_false](PvsNP/BooleanPCExpansionBarrier.lean):
the exact degree-d closure detector returns false. This includes
its simultaneous linear combinations with cancelling overflow, because
the prior proof exporter connects all accepted closure results to genuine
numbered derivations at the same degree.

### Proof structure

1. [BooleanPCNormalForm.lean](PvsNP/BooleanPCNormalForm.lean):
   construct a triangular normal form for an arbitrary F₂ subspace
   using a pivot at the highest occupied coordinate. Prove uniqueness,
   linearity, exact kernel, congruence, idempotence, every-prefix
   nonincrease, and support preservation when allowed pivots have
   allowed witnesses. This is a classical existence construction,
   not an efficient algorithm.
2. [BooleanPCMonomialOrder.lean](PvsNP/BooleanPCMonomialOrder.lean):
   inject fixed-width square-free masks into an ordered coordinate
   space by degree times the cube size plus the mask's binary
   enumeration index. A degree prefix contains precisely the masks
   at or below its bound. Invalid coordinates are zero.
3. [BooleanPCIdealSpace.lean](PvsNP/BooleanPCIdealSpace.lean):
   local Boolean vanishing ideals are coefficient subspaces. Normal
   forms represent actual square-free polynomials, and leading
   reducibility under a small clause set agrees with leading
   reducibility under the monomial's maximal relevant support.
4. [BooleanPCLocalNormal.lean](PvsNP/BooleanPCLocalNormal.lean):
   prove that reduction of a monomial uses only its own variables
   and the variables of its maximal support. Via support locality,
   all its remaining coefficients are irreducible even in a larger
   small set containing that support. Consequently its normal form
   agrees with reduction modulo any such larger ideal.
5. [BooleanPCGlobalNormal.lean](PvsNP/BooleanPCGlobalNormal.lean):
   extend local normal forms linearly over the full Boolean monomial
   basis to obtain a single global operator R. It respects the
   equivalence of polynomial representations and agrees with ordinary
   ideal reduction when all the monomial supports lie inside one
   small set.
6. [BooleanPCGlobalAxioms.lean](PvsNP/BooleanPCGlobalAxioms.lean):
   show R(1)=1 and R(initial clause polynomial)=0, using the actual
   distinct-variable scope guard rather than a restriction excluding
   clauses with duplicate literals.
7. [BooleanPCGlobalProduct.lean](PvsNP/BooleanPCGlobalProduct.lean)
   and [BooleanPCGlobalInvariant.lean](PvsNP/BooleanPCGlobalInvariant.lean):
   for a degree-d monomial m and its representative R(m), use the
   maximal support of m multiplied by x_i to compare both products
   in one small ideal. Their difference belongs to that ideal.
   Extend the relation linearly through arbitrary degree-d rows.
   Consequently R(p)=0 implies R(x_i p)=0 and R((1+x_i)p)=0.
   All individual monomial products are covered by the spare
   degree layer D=d+1; we do not assume each such product would
   have been legal at degree d.
8. [BooleanPCExpansionBarrier.lean](PvsNP/BooleanPCExpansionBarrier.lean):
   induct over actual raw instructions, normalization, and replay.
   Every derived row is killed by R; hence no accepted row can be 1.
   The same conclusion applies to the variable-only checker and
   to the proof-exporting closure detector.

This establishes the deterministic expansion-to-degree implication
behind the previous literature connection. It does not establish the
probabilistic existence of expanding unsatisfiable 3-CNFs in Lean yet,
nor a lower bound for arbitrary algorithms. The next independent
mathematical obligation was to construct an unsatisfiable expanding
family with growing r and a fixed positive expansion ratio. This is
now proved by finite counting for an explicit polynomial relation
between r and the ambient size; see
[BOOLEAN_PC_SAMPLING.md](BOOLEAN_PC_SAMPLING.md). Round 67 also proves the stronger linear-radius theorem in
[BOOLEAN_PC_LINEAR_RADIUS.md](BOOLEAN_PC_LINEAR_RADIUS.md).

### Regression

Run `lake env lean -DwarningAsError=true --run tests/BooleanPCExpansionBarrier.lean`.
The file proves boundary expansion for two disjoint signed binary
clauses at n=4, r=3, a=2, b=1, instantiates the degree-two barrier,
and instantiates the one-variable product invariant with a cubic
raw product. It also proves the exact normal form of a two-coordinate
linear relation using the generic uniqueness theorem. These are
kernel-checked instances, not executions of the noncomputable
operator. The executable portion checks four legal replay rows,
the closure detector, 127 monomial ranks and 769 degree-prefix
comparisons over widths zero through six.
