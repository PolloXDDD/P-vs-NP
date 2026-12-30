# Printing the bounded computation formula

[Bounded computation semantics](COMPUTATION_SAT.md) · [Source programs](PRINTING.md) · [Physical simulation](SIMULATION.md) · [Reductions](REDUCTIONS.md)

## Two passes for the existing dense encoding

[Traversal formats](PvsNP/Printing/Format.lean) · [First occurrence lookup](PvsNP/Printing/Lookup.lean) · [Exact dense output](PvsNP/Printing/Dense.lean)

`Emits Γ F` requires a uniform polynomial-time traversal of the clauses and literals of F in their original order. It works for every local literal printer with a proved time bound, given a previously available dictionary. The context Γ specifies the input registers and input size. The original unary indices must themselves be constructible within polynomial cost.

The first pass prints a dictionary of all literal indices, in order and with repetitions. Each integer is a string of true bits followed by a false separator. The second pass looks up every original index to obtain its first position in that dictionary. This matches the existing use of `List.idxOf`, including the gaps caused by repeated names.

The lookup keeps a saved copy of the target field, including its separator, and consumes one bit of a working copy per true bit in the current dictionary field. At the separator, a shorter field leaves true, an equal field leaves false, and a longer field leaves a blank. The first equal field terminates the loop. With no match the count equals the number of fields. The source cost after loading the registers is at most 6D+1 for a D-bit dictionary.

For an arbitrary family already satisfying the traversal obligation, `Emits.dense_code` proves a polynomial register program for exactly `CNF.denseCode`. Both passes and all repeated lookups are included. This is distinct from bounding the final bit length. A separate traversal proof is needed for each formula constructor.
