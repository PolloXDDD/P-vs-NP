# Exact dynamic degree-three threshold for opposing implication cycles

The previous rounds establish an exact capped polynomial-calculus
closure and an independently checked proof exporter. This round
identifies a **uniform lower bound within that proof format**,
not merely a failure of an experiment or of the earlier static
linearization.

## A general closed-space obstruction

[BooleanClosureBarrier.lean](PvsNP/BooleanClosureBarrier.lean) proves
a criterion for a fixed-degree row space. For each literal multiplier,
suppose every nonzero overflow row has a private coordinate: the
column has a one in that row and zero everywhere else. A coefficient
word whose overflow is zero must then assign zero to every such row.
If all individually non-overflowing products lie in the original
span, the whole span is a fixed point, even allowing arbitrary
linear combinations with cancellations. When the original inputs
are in this span and constant one is not, a numbered refutation
cannot exist at the cap.

## Application: simple binary-clause graphs

[BooleanClosureEdgeMasks.lean](PvsNP/BooleanClosureEdgeMasks.lean)
formalizes masks of finite index sets, their equality, cardinality,
union and cancellation of a shared external index.
[BooleanClosureEdgePolys.lean](PvsNP/BooleanClosureEdgePolys.lean)
proves the exact top coefficient for a binary clause and for its
product by another literal, covering every choice of literal signs.
Multiplication by a factor at one of the clause's own variable
positions has the same expression or zero modulo two.

[BooleanClosureDistinctEdges.lean](PvsNP/BooleanClosureDistinctEdges.lean)
defines a simple edge family: each clause is binary with distinct
in-range variable indices, and no unordered variable pair occurs
more than once. Each clause's quadratic monomial is unique. Its
coefficient is one, providing an independent coordinate, so
the initial span is independent and excludes constant one.

For a fixed variable multiplier, an edge not incident to that
variable produces a unique cubic overflow monomial: removing the
multiplier index recovers the original unordered pair. Distinct
edges thus cannot cancel these cubic terms with each other.
An incident edge has no cubic overflow and its product is either
the original row or zero. The private-overflow criterion applies.

The theorems `simple_edges_fixed`, `simple_edges_no_degree_two`
and `simple_edges_detect_false` hold for **every** simple edge
family, regardless of how many clauses are present or their signs.
This is an obstruction to the specific degree-two calculus, not
a lower bound for all algorithms deciding the CNF.

## A uniform UNSAT family with exact threshold three

[BooleanClosureChainBarrier.lean](PvsNP/BooleanClosureChainBarrier.lean)
formalizes two opposing implication cycles sharing only the center
variable. For k ≥ 2, each cycle has k internal vertices, so the CNF
has 2k+1 variables and 2k+2 clauses. The first cycle forces x₀ to imply
not-x₀, and the second forces not-x₀ to imply x₀. Lean proves these
formulas unsatisfiable, and proves that all unordered variable pairs
are distinct. The preceding theorem therefore rules out every
degree-two refutation.

[BooleanClosureWalk.lean](PvsNP/BooleanClosureWalk.lean) connects
every nonempty directed implication walk made of original input
clauses to the actual numbered degree-three checker. It proves the
input-prefix replay, preservation of references across the walk,
and the existence of an accepted proof for opposing walks.
This supplies an accepted degree-three proof for every k ≥ 2,
not merely for the tested finite cases.

Finally [BooleanClosureThreshold.lean](PvsNP/BooleanClosureThreshold.lean)
proves cap monotonicity, including the input-scope admission guard.
The result is the exact characterization

    (∃ ss, Calculus.verify (2*k+1) d (chain k) ss = true) ↔ 3 ≤ d

for every k ≥ 2. The same threshold holds for the automatic
detector. In particular, the dynamic algorithm cannot decide all
CNFs at degree two, and increasing to degree three solves this
specific family. The k=1 case has repeated unordered pairs, and is
outside the theorem.

## Reproduction and scope

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/BooleanClosureThreshold.lean

The tests exercise signed simple binary-edge families and implication
cycles of increasing size. The proof of the degree-two obstruction
is uniform and requires no enumeration of their assignments or
execution of the closure algorithm. The degree-three existence
proof is also uniform; explicit numbered certificates are
independently replayed on tested chain sizes.

Binary CNF satisfiability already has polynomial-time algorithms.
The lower bound therefore isolates a limitation of this algebraic
representation rather than a hardness boundary for arbitrary
computation. It proves neither P=NP nor P≠NP. General CNF degree
bounds, or a different way to bypass the worst-case exponential
basis at full degree, remain unresolved.

In the local regression, the degree-two fixed-point check and
degree-three proof replay passed for 5, 7, 9 and 17 variables.
The larger explicit degree-three proofs for 33, 129 and 257
variables have 131, 515 and 1027 instructions respectively.
Sixty additional signed simple-edge instances (all SAT in this
sample) retained the same degree-two span. A direct kernel
computation also checks the five-variable degree-two failure.
No asymptotic claim is inferred from these timings.
