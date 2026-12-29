# Verified circuit-to-CNF transport

[Lean formalization](PvsNP/CircuitCNF.lean) · [Dense CNF transport](CNF_TRANSPORT.md) · [Concrete SAT verifier](CNF.md)

The previous investigation established a concrete SAT language and a finite refutation criterion. To connect that language to general NP computation, this step constructs and verifies the circuit-to-CNF part of a Cook–Levin-style pipeline. It uses the transport method studied in gln, but imports no gln code and assumes none of its claims.

## Circuit model

A circuit has n input wires followed by an ordered list of g gates. Gate k writes wire n+k. A gate is a constant, a unary Boolean truth table, or a binary Boolean truth table. Its input references must be strictly earlier than its output wire. Unary and binary tables can represent every Boolean operator of the given arity, including NOT, AND, OR and XOR.

Evaluation writes the gate value to one fresh wire, preserving previous entries. `WellFormed` states the ordering condition; the implementation itself is total even for arbitrary lists.

## CNF encoding

For each truth-table row with input values b,c and output value d, the binary-gate encoding emits

```
(input1 ≠ b) OR (input2 ≠ c) OR (output = d)
```

There are exactly four rows. For a unary gate there are two rows with two-literal clauses. A constant produces a unit clause. A final unit clause asks that the selected output be true.

The local theorem `gate_correct` proves equivalence between the clauses and correct gate evaluation even when the input indices coincide. The global results are:

- `run_before`: subsequent gate writes preserve all earlier inputs.
- `run_models`: every evaluation of a well-ordered circuit satisfies the generated gate constraints.
- `model_run`: every model of the constraints is a fixed point of sequential evaluation.
- `run_agree`: every evaluated wire depends only on the original input prefix, not on arbitrary initial values in future gate locations.
- `compile_correct`: the generated CNF is satisfiable if and only if there exists an assignment on which circuit evaluation outputs true.
- `compile_inputs`: if the selected output is an actual wire, the assignment can be chosen with every non-input wire initially false.

No Boolean function of unbounded arity is treated as a single gate.

## Size and executable verifier

Lean proves the generated formula has at most 4g+1 clauses, each of width at most three, and at most 12g+1 literal occurrences. These are actual list lengths. Composing with the previously verified dense renumbering and unary-return encoding yields at most

```
(2*(12*g+1)+4)*(12*g+1) + (4*g+1)
```

target bits, independently of variable-name magnitudes. This is `compiled_code_size`. The theorem `compile_to_verified_sat` proves membership in the concrete SAT language exactly when the original circuit has a satisfying input. The theorem `compile_to_machine` strengthens this to an equivalence with the actual eleven-state verifier accepting a certificate of length equal to the formula's literal count, in encoded input length plus one transition.

The source-level translation is executable; we have proved its output size and the target verification cost. The time needed to compile circuit input from a specified bit-level source representation in the original Turing machine model remains separate.

## Remaining obligation

This is not a proof of P = NP or P ≠ NP. It proves the reduction for ordered circuits, not yet a polynomial-size circuit construction for arbitrary bounded computations in the project's machine model. The next obligation is to encode a bounded execution, including tape symbols, head positions, state transitions, and acceptance. Each local transition must constrain real data rather than assume an abstract verifier oracle. A resource theorem must bound the number of gates or clauses polynomially in the original input, witness and time sizes.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/CircuitCNF.lean
lake env lean -DwarningAsError=true Audit.lean
```

Four executable checks evaluate a three-gate circuit and confirm its exact CNF size. The correctness theorems hold for arbitrary finite ordered circuit lists, not only these examples.
