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
