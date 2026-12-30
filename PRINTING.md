# From word programs to transition counts

[Registers and costs](PvsNP/Printer/Code.lean) · [Control flow](PvsNP/Printer/Control.lean) · [Input and output](PvsNP/Printer/Compile.lean) · [Reduction theorem](REDUCTIONS.md)

## Machine interface

The source language has finite programs over bit-string registers. The initial value of register zero is the input. Other registers start empty. A program may clear a register, copy one, prepend a bit, remove a bit, or prepend the top bit of another register. Tests inspect the top bit or the blank at the end of a word. A loop tests whether a chosen register is nonempty.

`Runs c s t n` records a finite execution from s to t within n source steps. Each assignment and test costs one. This counts the final failed test even for a loop with no iterations. The inductive definition permits an increase in the upper bound. It provides no termination assumption for loops.

`Printable f` requires a single source program, an output register and a polynomial budget, with a proof for **every** input that the register holds f(x) at termination.

## Verified lowering

The largest register name in the program and the requested output register determine a fixed finite collection of stacks. Each assignment translates to one parallel stack update. A structural label type supplies exactly the control points for assignments, tests and back-edges. The proof `Runs.compile` is parametric in the continuation after the exit label. This lets the same induction handle sequencing and arbitrary finite loop iterations.

The loading phase begins with empty stacks. It pushes input bits in one pass. A preceding verified reversal restores the intended input order. Both phases, the end-of-input test, the final halt and the cost of copying entire registers on the physical tape are covered by the proof.

```lean
theorem Printable.polyMap {f : Bits → Bits} (h : Printable f) : PolyMap f
```

Together with `InP.preimage`, this turns a polynomial bound on source execution into a time bound in the original model for the composed decider.
