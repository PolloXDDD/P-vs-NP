# Counting the cost of intermediate machines

[Finite tables](PvsNP/Simulation/Finite.lean) · [Streams and head positions](PvsNP/Simulation/Wide.lean) · [Adjacent pairs](PvsNP/Simulation/Pairs.lean) · [Alphabet reduction](PvsNP/Simulation/Alphabet.lean)

## From finite alphabets to the original binary work tape

`Simulation.Wide.realize` proves a uniform simulation. For each finite control and finite work alphabet there is one original machine and one positive integer k such that

```lean
∀ (x w : Bits) (fuel : Nat), t.eval x w (k*fuel) = m.eval x fuel
```

This equality includes exhaustion at zero or insufficient fuel. The simulator ignores the certificate. The integer k depends only on the fixed alphabet representation. There is no dependence on the input, answer, or budget.

The proof uses two streams meeting at the head. The right stream starts at the current cell. The left stream runs toward decreasing addresses. For the physical alphabet, `Wide.binary_run` identifies both streams with the actual integer-indexed tape at every head position, including positions below zero.

`Wide.halve_run` replaces a pair by two consecutive cells. A step reads both halves, writes the second, writes the first, then completes the motion to a block boundary. The left stream reverses the order inside each pair. A halt can be recognized during the second query. Four queries suffice per simulated query, including a move left across the origin.

Any listed alphabet can be embedded in iterated pairs. The blank maps to a block of blanks so that initialization costs nothing. The resulting factor of four per pairing level is deliberately loose. The proof chooses a finite listing and state indices by classical choice. It proves existence of a fixed table in the original model. It does not charge a whole arbitrary-length word operation as one physical transition.

This simulation supplies infrastructure for the [bounded computation compiler](COMPUTATION_SAT.md). The polynomial output-size theorem alone gives no bound on its running time.

## Parallel stacks on one tape

[Instructions and semantics](PvsNP/Simulation/Stacks.lean) · [Sweep invariant and cost](PvsNP/Simulation/Sweep.lean)

A program can inspect the input symbol and the tops of a fixed finite number of stacks. A simultaneous assignment to each stack clears it, copies another stack, pushes a symbol onto another stack, or drops its first cell. The source of each operation is the store before the update. A copy can consequently duplicate a long string.

At age a the tape has a marked region of a columns. Each marked column contains one symbol per stack. All deeper rows are blank by `Fits.update`. An unmarked cell is distinguishable from a marked column filled with blanks. This distinction matters when simulating tapes with blank cells in their interior.

The local update uses the previous, current and following rows. The previous row is cached. Each existing column takes three queries to look ahead, return and write. One final column is added and the machine rewinds. Including dispatch and the left boundary this gives 4a+4 queries. Summing from age zero gives 2n(n+1).

The result `Simulation.Stacks.Program.realize` includes the physical alphabet conversion. For a fixed program Lean produces an original machine and a positive constant k satisfying

```lean
∀ (x w : Bits) (n : Nat), t.eval x w (k*(n*(2*n+2))) = m.eval x n
```

The program and the entire set of stacks are fixed before choosing the input or the budget. No bound on a runtime value is used as a number of control states.
