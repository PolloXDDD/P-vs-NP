# Exact existential projection and an exponential representation obstruction

The local-to-global criterion in [LOCAL_TO_GLOBAL.md](LOCAL_TO_GLOBAL.md)
suggests eliminating internal variables while retaining the constraints
on shared variables. The following formal results identify a precise
obstruction to representing every projected relation as a small ordinary
CNF. They do **not** prove a runtime lower bound for SAT.

## 1. Exact variable elimination

[PvsNP/VariableElimination.lean](PvsNP/VariableElimination.lean)
implements the resolution step for existentially eliminating a variable
x. It partitions clauses into those containing only the positive sign,
only the negative sign, neither sign, or both signs. The last group is
tautological. The unaffected clauses are retained, and one resolvent
is emitted for every pair of opposite-sign affected clauses.

The theorem `eliminate_correct` proves an exact relation on assignments,
not merely equisatisfiability:

```lean
theorem eliminate_correct (x : Nat) (f : Formula) (a : Nat → Bool) :
    satisfies a (eliminate x f) ↔
      ∃ b, satisfies (override a x b) f
```

The result contains no occurrence of x, and every remaining literal
comes from an original clause. Its clause count is exactly

```text
unaffected clauses + positive-only clauses * negative-only clauses
```

before cleanup. The theorem `eliminateMany_correct` extends the
projection to any list of variables, including repeated indices.
It preserves the assignments of *all* variables outside that list.

## 2. A lower bound independent of the elimination algorithm

[PvsNP/ParityProjection.lean](PvsNP/ParityProjection.lean)
considers the even-parity relation of n+1 Boolean input variables.
A single bit flip changes parity. Therefore, if an ordinary CNF
represents even parity and one of its clauses is false on an odd
assignment, that clause must mention every input variable. Otherwise
flipping an omitted variable would leave the clause false on an even
assignment, contradicting exact representation.

Moreover, two different odd assignments cannot falsify the same
such clause: its literals determine the false value of every input
variable. There are exactly 2^n odd assignments (choose all n tail
bits, then the first bit is determined).

Lean proves `false_clause_mentions`, `false_clause_unique` and
constructs an injective list of distinct falsified clauses. The
result is:

```lean
theorem parity_clause_lower (n : Nat) (f : Formula)
    (rep : RepresentsEven (n+1) f) : 2^n ≤ f.length
```

This holds for any ordinary CNF with the exact relation, even with
duplicate clauses, and is not tied to any particular resolution
implementation.

## 3. Polynomial input, exponential projection

[PvsNP/ParityExtension.lean](PvsNP/ParityExtension.lean) constructs
an explicit extended CNF using a constant-false wire and an ordered
chain of XOR gates. The earlier verified gate encoding is reused.
The final parity output is constrained to false. With m input bits:

- the extended formula has exactly 4m+2 clauses, width at most three;
- every index is at most 2m;
- even its concrete unary-return bit encoding is bounded by the
  explicit quadratic expression
  `(4*m+4)*(3*(4*m+2))+(4*m+2)`;
- existentially quantifying the auxiliary wires gives precisely the
  even-parity relation (`extended_projects`).

The exact auxiliary list is the m+1 indices from m through 2m.
The theorem `projected_correct` connects their elimination directly
to the even-parity relation. Thus Lean proves:

```lean
theorem elimination_exponential (k : Nat) :
    (extended (k+1)).length=4*(k+1)+2 ∧
      2^k≤(projected (k+1)).length
```

The same exponential lower bound follows for **any other ordinary
CNF** exactly representing the projection (`projection_blowup`).
This rules out a general polynomial-size existential projection
into ordinary CNF over just the original variables. It does not
rule out compact projected representations in other formalisms.

## 4. Cleanup does not remove the obstruction

[PvsNP/EliminationCleanup.lean](PvsNP/EliminationCleanup.lean)
proves that removing tautological clauses, repeated literals and
repeated clauses preserves every assignment. Cleanup is performed
after each elimination step. The resulting formula remains an exact
projection (`cleanProjected_correct`) and satisfies
`cleanProjected_size`, the same exponential lower bound.

The executable sample counts are:

| Input bits | Extended clauses | Raw projected clauses | Cleaned clauses | Proved lower bound |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 6 | 1 | 1 |
| 2 | 10 | 34 | 2 | 2 |
| 3 | 14 | 161 | 4 | 4 |
| 4 | 18 | 702 | 8 | 8 |
| 5 | 22 | 2,935 | 16 | 16 |
| 6 | 26 | 12,008 | 32 | 32 |
| 7 | 30 | not run | 64 | 64 |
| 8 | 34 | not run | 128 | 128 |
| 9 | 38 | not run | 256 | 256 |
| 10 | 42 | not run | 512 | 512 |

The equality of cleaned counts and the lower bound in these tests
is an experimental observation, not a general equality theorem.

## Scope and next question

The original parity example itself is easy to evaluate. Therefore
the demonstrated exponential blowup concerns an explicit
representation and does not imply P != NP. It shows why a
local-to-global approach which compiles every separator relation
into ordinary CNF can fail even for small structured inputs.
A different representation (for example gates retaining shared
subcomputations) can avoid this specific parity blowup. The open
question is whether general SAT admits a uniform efficient
representation and composition method with exact semantics;
the present proofs do not establish such a method.

Reproduce:

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run tests/ProjectionGrowth.lean 10
```

The build completed 130 jobs and the axiom audit passed for 3,623
theorem declarations. P versus NP remains open.
