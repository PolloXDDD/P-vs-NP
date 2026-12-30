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

## Uniform word builders

[Word routines](PvsNP/Printer/Words.lean) · [Builders](PvsNP/Printer/Build.lean) · [Bounded iteration](PvsNP/Printer/Iteration.lean) · [Unary arithmetic](PvsNP/Printer/Arithmetic.lean) · [Tests](PvsNP/Printer/Tests.lean)

`Build Γ f` simultaneously bounds the length of the word and the work to construct it. A builder works with arbitrary scratch values and arbitrary locations of its inputs below the output register. It preserves every earlier register. This lets a nested program reuse the same temporary storage on every iteration. The program and polynomial are fixed independently of the data.

A transfer moves m bits in 3m+1 source steps. Two transfers through an empty temporary register prepend a string of length m in 6m+3 steps. A separate routine drops m positions in 3m+1 steps, even if the data ends earlier.

`Build.range` supports dependent indices i of type `Fin (n x)`. A single body must work on all valid pairs (x,i). Its context size stays the size of x. For a body with cost and length at most q, the countdown loop prepends n fragments in n·(7q+5)+1 source steps, after initializing the accumulator and counter. A prefix invariant proves that their final order agrees exactly with `List.finRange`.

Numbers use unary strings of true bits. The proof covers addition, truncated subtraction, minimum, multiplication, a fixed power, the original polynomial bounds, symbol tests and comparison. In particular `verifier_horizon` builds the unary word for p(|x|+b(|x|)) with polynomial cost.
