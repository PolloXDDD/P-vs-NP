# Complete resolution-trace simulation with conservative extensions

The previous round derived each local resolution inference
between independently named clause wires. This round combines
those derivations into a full, executable conversion of the
repository's numbered regular-resolution proof traces on
width-three original inputs. The extension is conservative,
and no wide derived clause is expanded into its original
monomial representation.

## Executable translation and correctness

[BooleanPCResolutionCompile](PvsNP/BooleanPCResolutionCompile.lean)
defines a state containing the ordered list of extension gates and
a list of visible named clause blocks. Initially every original
clause receives its own block using the earlier fresh allocation
procedure. At a numbered proof step, the compiler:

1. looks up the two earlier visible clause blocks and checks
   exactly the original regular pivot condition;
2. appends fresh unary falsity gates for the two signs of the
   pivot;
3. appends three independent clause circuits for the two
   stripped clauses and the resolvent;
4. appends only the resolvent block to the visible proof list.

The original clause list and all reference positions are
preserved. No success/failure decision requires a SAT call.
The theorem `compile_named_commutes` says that projecting
the compiler's resulting blocks back to clauses produces
exactly the original numbered proof run, including failure on
invalid references or pivot signs.

[BooleanPCResolutionCompileInvariant](PvsNP/BooleanPCResolutionCompileInvariant.lean)
verifies that every successful state is well-ordered at the
original input dimension, every visible clause is still bounded
by that dimension, every visible wire is in range, and every
block's defining equations occur among the actual ordered
extension equations. Old gates form a prefix of the final
declaration list. The added gate equations are thus genuine
conservative definitions, not arbitrary consequences or new
contradictory premises.

## A full degree-three derivation

The induction in
[BooleanPCResolutionCompileSim](PvsNP/BooleanPCResolutionCompileSim.lean)
uses the **fixed final ambient dimension** and the common list of
original clause-falsity polynomials plus all final gate
equations. At every prefix, every visible clause's named
falsity bit is derivable as zero:

- The original width-three clauses are handled by the previous
  admitted-clause wire theorem.
- At a regular resolution step, the two earlier zero equations,
  the actual literal-gate premises and all allocated clause
  circuits permit the earlier degree-three strip/concat
  resolution derivation.
- An empty clause has a separately derived true falsity bit,
  so its derived zero equation gives constant one.

The theorem `compile_named_refutation` establishes this for
every accepted numbered regular-resolution proof on bounded
width-three inputs. The compiler retains references to previous clauses instead
of unrolling the source DAG into a tree. No derived clause is
assumed as an input axiom. The auxiliary derivability induction
establishes existence; the explicit numbered proof-size bound
comes separately from the verified closure exporter, not from
counting the inductive Lean derivation tree.

The theorem `compile_named_export` in
[BooleanPCResolutionCompileSize](PvsNP/BooleanPCResolutionCompileSize.lean)
transfers the resulting degree-three extended refutation to
the original formula augmented by the actual truth-table CNF
gate constraints. The existing exact closure produces a
numbered polynomial-calculus certificate accepted by the
independent checker. This is a theorem of existence and
correctness of the exporter, not a claim about how fast it runs.

## Explicit resource accounting

Let F be the complete resolution row list, including original
and derived clauses. Count every literal occurrence, even
duplicates. Initial allocation uses

    originalClauseCount + 2*originalLiteralCount

gates. A valid resolution step producing a clause of length r
adds exactly

    5 + 4r

gates: two pivot gates, three chain-initialization constants,
and one literal gate and conjunction gate per occurrence in
the two stripped clauses and their concatenation.

Thus the complete compiled extension has at most

    G = 5*length(F) + 4*literalCount(F)

gates. The final ambient dimension m is at most start+G.
Unconstrained original coordinates may be bounded by the
original canonical input length if needed. The augmented CNF
has at most four clauses and twelve literal occurrences per
added gate. Its actual unary-return encoded length is at most

    (2m+4)*(literalCount(originalFormula)+12*G)
      + originalClauseCount + 4*G.

The theorem `compile_named_polynomial` gives a complete
accepted numbered polynomial-calculus refutation of that
conservative extension, with structural bounds

    B = (m+1)^3
    T = (B+1)*(B+3)
    numbered instructions <= T
    stored monomial occurrences <= B*T
    explicit row data bits <= ((m+1)*B+1)*T.

These are polynomial in the explicitly written source
resolution row size and original dimension. The theorem does
not claim that the raw clause lists grow only polynomially
with the number of numbered steps: concatenating clauses with
repeated literals can cause a much larger explicit row list.
A bound in the compressed instruction description alone
would need a separate normalization or compressed proof
transport.

This is a structural simulation from an **already available**
resolution refutation, not a polynomial-time SAT algorithm or
a proof that every unsatisfiable formula has a polynomial-size
resolution or extended polynomial-calculus proof. Nor does it
contradict the earlier lower bound for unextended polynomial
calculus: the translation introduces genuinely defined new
variables, and the lower bound excluded arbitrary unused
coordinates, not conservative definitions.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/BooleanPCResolutionCompile.lean
```

The regression instantiates the complete repeated-pivot
refutation theorem in Lean and checks compiler projections,
allocation sizes and gate models on the following traces:

| Original clauses | Numbered steps | New gates | Final dimension |
| ---: | ---: | ---: | ---: |
| 3 | 2 | 29 | 31 |
| 2 | 1 | 11 | 12 |
| 4 | 4 | 38 | 40 |
| 1 (empty clause) | 0 | 1 | 1 |

The tests also cover 75 one-step reference/pivot combinations
and actually export and check the small empty-clause extension
proof.
