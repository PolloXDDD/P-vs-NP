# A linear degree lower bound from finite integer counting

The previous finite sample proof established an unbounded degree
requirement with a coarse polynomial size-degree relation. This
round sharpens the counting estimate and establishes the linear
degree bound within the actual Lean checker, from first principles.

## The quantified result

Define C = (32·768)^4 = 364791569817010176 and

    D(n) = floor(n/(4C)).

For every n ≥ 4C, [width_three_linear_family](PvsNP/BooleanPCLinearBarrier.lean)
proves existence of one formula f with 6n clauses of three literal
occurrences, all indices below n, such that:

- f is unsatisfiable;
- for every d < D(n), **every** degree-d numbered proof is rejected;
- the exact degree-d closure detector returns false.

The formula works for all of these degree caps simultaneously. It
can have repeated variables or complementary literals within a
clause, and it is not asserted that all n variable indices occur.
The absolute constant is deliberately conservative.

The theorem [width_three_dense_barrier](PvsNP/BooleanPCLinearBarrier.lean)
additionally shows that the same kind of instance is accepted at
full degree n, but at any successful cap d the explicit coefficient
vector of the constant polynomial has at least 2^D(n) entries.
This is an exponential structural footprint for the implemented
dense monomial representation. It is not a runtime theorem, an
exponential bound on sparse proof size, or a general lower bound
on SAT algorithms.

## Sharper combinatorial counting

[BooleanPCBinomial.lean](PvsNP/BooleanPCBinomial.lean) identifies the
count of weight-k masks over N coordinates with the existing
Pascal binomial coefficient C(N,k). No asymptotic estimates or
real-valued probabilities are assumed. The proof chain is:

    k! C(N,k) ≤ N^k,
    (k+1)^k ≤ 3 k^k,
    k^k ≤ 3^k k!,
    C(N,k) k^k ≤ (4N)^k.

The first inequality follows inductively from Pascal's recurrence
and the lower bound on the first two terms of a power expansion.
The second follows from the finite binomial expansion, the first
bound, the inequality j! ≥ 2^(j−1) for positive j, and a geometric
sum. The third is an induction using the second. The last follows
by multiplication and leaves a small amount of slack.

## Finite expansion at a linear radius

[BooleanPCLinearRadius.lean](PvsNP/BooleanPCLinearRadius.lean) applies
the sharper bound to the same sample space of ordered signed
literal triples with replacement. For a group of k selected
clause positions and h neighbor variables, its union count is

    C(6n,k) C(n,h) (8h³)^k (8n³)^(6n−k).

Only groups with k>0 and 4h<7k are relevant to expansion failures.
The two mask-count bounds and h≤2k give the cross-multiplied
inequality

    C(6n,k) C(n,h) h^(3k) ≤ 768^k n^(k+h) k^(2k−h).

The proof cancels a positive k^k factor, and does not divide
by h or assume that h is positive. Put e=2k−h; the expansion
failure criterion gives 4e≥k. When n≥Ck, we have

    (32·768)^k k^e ≤ n^e.

Hence 32^k times the group contribution is at most the full
sample size T=(8n³)^(6n). At a fixed positive k, at most 2k+1≤4^k
different h values contribute, so 8^k times the row sum is at
most T. A finite geometric sum proves four times the entire
expansion-failure count is at most T whenever Cr≤n.

From the earlier sample theorem, the satisfiable count is at most
T/2 for n≥7. Since T is positive, some outcome is therefore
unsatisfiable and has boundary expansion ratio 1/2 up to r.
Theorem expanding_unsat_linear_radius proves this for all
n≥7 and all r with Cr≤n, and does not sample an actual enormous
formula.

The deterministic expansion barrier then excludes all degree
caps satisfying 4(d+1)≤r. Taking r=floor(n/C) proves the uniform
linear family. The later theorem about the dense coefficient
vector uses an injection from all 2^D(n) Boolean masks into
the explicit monomial basis by padding with zero coordinates.

## Verification and scope

Run:

    lake env lean -DwarningAsError=true --run tests/BooleanPCLinearRadius.lean

The test checks 77 exact binomial counts and cross-multiplied
entropy inequalities, 101 factorial inequalities, 65 finite
geometric inequalities, 48 group bounds, and 286 explicit basis
lower bounds. The quantified theorem is instantiated at
n=4C·5 with all caps below 5 excluded, without enumerating the
sample space.

This completes a self-contained linear-degree lower bound in
the square-free Boolean quotient PC checker. The classical
size-degree tradeoff is a separate next mathematical objective;
see Impagliazzo, Pudlák and Sgall,
[Lower Bounds for the Polynomial Calculus and the Gröbner Basis Algorithm](https://eccc.weizmann.ac.il/report/1997/042/download/),
Section 5, for its proof in the ordinary PC framework. A transfer
or direct proof for our normalized representation is required
before claiming an exponential lower bound on its sparse
monomial proof size. P vs NP remains open.
