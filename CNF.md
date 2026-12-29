# A concrete verifier for CNF satisfiability

[Lean definitions and proofs](PvsNP/CNF.lean) · [Machine model](PvsNP/Machine.lean) · [Packed certificates](PACKED.md)

This construction transfers ordinary Boolean CNF semantics to the actual finite transition-table model. It does not assume random access, a SAT oracle, or unit-cost arbitrary-precision arithmetic.

## Encoding

Variables are indexed from zero. Each literal (j, sign) is encoded as

```
1 sign 1^j 0 1^j 0
```

where `sign=1` is a positive literal and `sign=0` is a negative literal. The first unary sequence moves the certificate head to index j. The second unary sequence moves it back to the left blank marker. Each clause ends in a further 0, and a formula ends at the physical end of the input.

The certificate consists of the truth values of the variables, in index order. For example, the formula (x0 OR NOT x2) AND x1 is represented by

```
11 00   10 11 0 11 0   0   11 1 0 1 0   0
```

The spaces only show block boundaries. Assignment `[0,1,0]` satisfies this formula. Assignment `[0,0,1]` does not.

## Eleven-state transition table

The verifier has three boundary states (fresh clause, unsatisfied clause, satisfied clause), two sign-reading states, four forward-index states, and two return states. The work tape is unused. The input head advances on every nonhalting transition.

- A literal marker selects its sign-reading state.
- The unary forward path moves the certificate head one cell right per 1. On the terminating 0, the verifier checks the assignment bit and updates its clause-satisfied flag. A blank at that queried index rejects.
- The verifier moves one cell left and consumes the unary return path. Each 1 requires a nonblank certificate cell and moves left. Its terminating 0 must correspond to a blank, after which the head moves right to index zero.
- A clause terminator requires a true satisfaction flag and resets it. The end of input accepts only at a fresh clause boundary. An empty formula is true and an empty clause is false.

Thus each encoded input bit consumes one transition unless the machine rejects earlier. An additional transition handles physical EOF. Arbitrary input/assignment pairs terminate within |x|+1 transitions, independent of assignment length; the project's NP time bound is |x|+|w|+1.

## Exact semantic correspondence

The formalization contains:

- `scan_run` and `eval_scan`: the finite-table machine exactly implements the pure reference scan on every pair of bit strings, including malformed inputs, with the stated transition bound.
- `scan_literal`, `scan_clause`, `scan_formula`, and `eval_formula`: correctness for each encoded literal, clause, and formula, with explicit certificate-head movement.
- `clauseOK_spec`: acceptance of a clause requires all its variable indices to be present and either a prior true accumulator or at least one satisfied literal.
- `check_sound` and `check_complete`: acceptance gives an ordinary Boolean assignment satisfying the CNF, and every satisfiable CNF has an accepting certificate whose length equals the encoded formula length.
- `language_in_np`: the bit-language `LanguageOfCNF` belongs to NP in the original machine model.
- `language_iff_sat`: for every abstract CNF F, membership of its canonical bit encoding in `LanguageOfCNF` is equivalent to satisfiability over a total function Nat → Bool.

The final [parser and renumbering results](CNF_TRANSPORT.md) strengthen this correspondence: every accepted bit string is a canonical encoding of a satisfiable formula. In particular, malformed input cannot enter this NP language.

## Cost and limits

Let L be the number of literal occurrences, C the number of clauses, and S the sum of all zero-based variable indices across those occurrences. Lean proves the exact encoding length

```
N = 2*S + 4*L + C
```

and therefore a verification budget of N+1 table queries. If all indices are at most k, the proven upper bound is (2k+4)L+C+1 queries. This counts the unary return path, not just the logical literals. It is not an O(L) verifier for arbitrarily large binary variable names; in particular, this is not a proof of MUMUP.

For densely numbered variables, k<L, so the encoded length is at most polynomial in the occurrence count and clause count. A [formal renumbering](CNF_TRANSPORT.md) now removes dependence on the original variable magnitudes and proves a quadratic output-size bound. Compilation of this transformation from a standard binary input encoding to the exact machine model, with a transition-count bound, remains separate. A deterministic polynomial-time decider for this bit-language has not been constructed, and membership in NP does not settle P vs NP.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/CNF.lean
lake env lean -DwarningAsError=true Audit.lean
```

Seven executable tests include satisfying and falsifying assignments, a missing variable, a contradictory formula, the empty formula, an empty clause, and a malformed return path.
