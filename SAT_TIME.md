# Printing the bounded computation formula

[Bounded computation semantics](COMPUTATION_SAT.md) · [Source programs](PRINTING.md) · [Physical simulation](SIMULATION.md) · [Reductions](REDUCTIONS.md)

## Two passes for the existing dense encoding

[Traversal formats](PvsNP/Printing/Format.lean) · [First occurrence lookup](PvsNP/Printing/Lookup.lean) · [Exact dense output](PvsNP/Printing/Dense.lean)

`Emits Γ F` requires a uniform polynomial-time traversal of the clauses and literals of F in their original order. It works for every local literal printer with a proved time bound, given a previously available dictionary. The context Γ specifies the input registers and input size. The original unary indices must themselves be constructible within polynomial cost.

The first pass prints a dictionary of all literal indices, in order and with repetitions. Each integer is a string of true bits followed by a false separator. The second pass looks up every original index to obtain its first position in that dictionary. This matches the existing use of `List.idxOf`, including the gaps caused by repeated names.

The lookup keeps a saved copy of the target field, including its separator, and consumes one bit of a working copy per true bit in the current dictionary field. At the separator, a shorter field leaves true, an equal field leaves false, and a longer field leaves a blank. The first equal field terminates the loop. With no match the count equals the number of fields. The source cost after loading the registers is at most 6D+1 for a D-bit dictionary.

For an arbitrary family already satisfying the traversal obligation, `Emits.dense_code` proves a polynomial register program for exactly `CNF.denseCode`. Both passes and all repeated lookups are included. This is distinct from bounding the final bit length. A separate traversal proof is needed for each formula constructor.

## Clause and row constructors

[Clauses and guards](PvsNP/Printing/Clauses.lean) · [Rows and tapes](PvsNP/Printing/Rows.lean) · [Slot updates](PvsNP/Printing/Slots.lean)

The traversal proof for one-hot constraints includes the diagonal tautologies and the original order of both indices. Repeated guard literals and both directions of every copy are retained. These details affect later dictionary positions.

The input procedure checks for a negative tape address before subtracting the window radius. The certificate constraints enumerate candidate lengths and the positions that must be blank. A snapshot traversal covers the state, all three heads, the three symbols at each work location and the result. When processing a transition it handles the written cell separately and copies the others. The same traversal proves the exact fixed initial snapshot.

## From one case to the entire trace

[Boundary tests](PvsNP/Printing/Motion.lean) · [Transition cases](PvsNP/Printing/Cases.lean) · [Trace](PvsNP/Printing/Trace.lean)

The window shift is a Boolean boundary test and a total candidate index. The candidate is used only in the valid branch. Out-of-window transitions print the forbidden guard. A halted configuration, a newly halting transition, and an ordinary step each use the corresponding original update rule.

The control states and the 27 triples of tape symbols are fixed finite lists for each verifier. Three nested variable ranges enumerate the head coordinates. Each case visits the required slots. An outer range prints the edges for all T steps. The T+1 rows, the exact initial snapshot and the accepting final literal complete the trace, including when T is zero.

## End-to-end result

[CookLevin.lean](PvsNP/CookLevin.lean) imports the traversal and the existing finite trial criterion. The main dependency chain is

| Theorem | Conclusion |
| --- | --- |
| `Printing.compile_cost` | All five concatenated blocks of `ComputeCNF.compile` satisfy the ordered traversal obligation. |
| `ComputeCNF.verifierCode_printable` | A fixed word program prints exactly `verifierCode m p b x` in polynomial time, for every x. Totality of m is unnecessary for printing. |
| `ComputeCNF.verifierCode_polytime` | The same function has a polynomial-time finite stack transducer. |
| `ComputeCNF.reduction` | With an actual verifier, the existing semantic correspondence gives a many-one reduction. |
| `ComputeCNF.lift_decider` | Any original polynomial-time decider for the target gives an original polynomial-time decider for the source. |
| `cook_levin` | The concrete language of the eleven-state verifier is NP-complete for these reductions. |

The reduction cost includes input loading, all loops, repeated first-occurrence searches, the virtual second phase and simulation on a single work tape. The proof gives existence of the required finite tables and polynomial majorants. Its bounds are intentionally conservative. It makes no measurement of the native running time of Lean, and it does not extract an optimized physical table.

## What this changes for separation

The finite trial for the fixed CNF verifier now works in both directions. In the project's definitions Lean proves

```lean
theorem p_eq_np_iff_cnf : PEqualsNP ↔ InP LanguageOfCNF
theorem separation_iff_cnf_trials : ¬ PEqualsNP ↔ ∀ r, ∃ t, CNFTrial r t
theorem equality_iff_empty_cnf_row : PEqualsNP ↔ ∃ r, ∀ t, ¬ CNFTrial r t
```

For one r and t the test is decidable. Its success means that each candidate decider at level r has a wrong answer or timeout on some input of length between r+1 and t. The offending input may differ from machine to machine. The implication from a successful trial at every level to separation was already proved in [CNFTrial.lean](PvsNP/CNFTrial.lean). The converse now follows from NP-completeness.

**P vs NP is open.** No proof here establishes a successful trial for every level or an empty row for one level. The finite-to-global argument adapted from [gln](GLN.md) operates with fixed control and budget. It supplies no license to exchange these last two quantifiers.
