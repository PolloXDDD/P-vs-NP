# What can be reused from gln

Static review of [constantterm/gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). We did not run Lean, Lake, or the comparator on that project.

## How to read the project

The [README](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/README.md) announces results on Langlands reciprocity for GLₙ over number fields, Ramanujan, Selberg, and other topics. “Grand unification of mathematics” does not specify a single formal statement. Evaluating a claim requires identifying the definitions and quantifiers involved.

[comparator.json](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/comparator.json) designates `Challenge` as the specification and [Results.All](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean) as the solution. It lists 3,858 names, 29 under `Results.`, and allows `propext`, `Quot.sound`, and `Classical.choice`. This configuration states what is intended to be checked. It does not by itself certify the result. Nor are occurrences of `sorry` in the specification sufficient to judge the solution modules.

## A concrete path through the proof

1. [Ramanujan](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L23632) quantifies over unitary cuspidal representations. It requires temperedness, a condition on the corresponding parameters, and norm one for elements of the Satake parameters.
2. [Results.ramanujan_selberg](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L127-L130) extracts that part of `models` for admissible local data. Could the condition be vacuous? [Results.words](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L111-L120) includes `LLC`, which [explicitly requires the existence of those data](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L8289). This observation covers only that antecedent.
3. [models](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/NumberFields/ReciprocityModels/Main.lean#L14) applies [glue](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/NumberFields/ReciprocityModels/Steps.lean#L43-L51). Its argument `g` supplying Ramanujan is `s_grand`.
4. [s_grand](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/NumberFields/ReciprocityModels/RamanujanGrandRiemann.lean#L25-L39) chooses an isomorphic field and corresponding representation. It transfers unitarity through `l.uni`, applies `H.consequences.ramanujan` in that model, and transfers back with `ramL`. For the norm it compares Satake parameters. Understanding the deeper content of that hypothesis requires following further dependencies. This path identifies transport of a property without certifying the entire chain.

## Scope for P vs NP

A mathematical correspondence can preserve a property without providing an efficient method to compute the corresponding objects. Even an identity between two sets of objects may change size measures when the encoding changes. For example, the integer 2^k needs k+1 binary digits and 2^k unary marks. A linear bound in the number of marks would be exponential in the number of binary digits.

The reusable lesson is to specify the relationship between models and prove separately what it preserves. Complexity concerns both the answer **and** time as a function of input length. None of the declarations examined supplies that comparison for P and NP. The encoding example also does not separate the classes.

## Reproducible inventory

[Full output](inventory.txt) · [Python script](tools/inventory.py)

On a clean tree at the indicated revision, the script counted 129,497 Lean files. From `Results.All` it reached 129,496 through local imports, excluding `Challenge`. It found 516 occurrences of the word `sorry` in the latter. In the reached modules, it found no exact occurrences of `sorry`, `admit`, `sorryAx`, `axiom`, `unsafe`, or `native_decide`. The 29 result names have apparent declarations on both sides. The three matches for the complexity terms searched are imports of `Mathlib.Computability.TuringMachine.Computable`.

To reproduce the analysis from this project's root, using a local copy of gln containing the commit, use a temporary directory. Extraction requires space for more than 1 GB of sources.

```sh
tree=$(mktemp -d)
git -C /path/to/gln archive 9924a353b78b2920c20fdf585ae0e302d6206451 | tar -x -C "$tree"
python3 tools/inventory.py "$tree" > result.txt
diff -u inventory.txt result.txt
```

The script recognizes conventional imports and searches text using regular expressions. It may count comments or miss unexpected syntax. It does not analyze macros, inspect external dependencies, compare elaborated types, or check transitive axiom dependencies. Absence of a word does not exclude equivalent ideas expressed under different names.

## From finite conditions to one machine

In [`exists_smul`, lines 55–67](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/IntegralRepresentations/InducedCharacter.lean#L55-L67), the goal is an element of a compact group simultaneously satisfying a condition for each element of a ring. `exists_coeff` packages finitely many conditions in polynomial coefficients. Compactness extracts a single element satisfying all conditions.

In [Compactness.lean](PvsNP/Compactness.lean), the candidate is a machine control. Each input requires the candidate to halt in time and give a correct answer. Bounding states gives finitely many controls, so the intersection step can be proved without topology. If each candidate fails, selecting a failed input for each produces a finite sample ruling them all out.

[FiniteControl.lean](PvsNP/FiniteControl.lean) proves coverage of the enumeration for the machine's actual alphabet. There are three symbols per tape and hence 27 possible readings per state. The machine can halt with one of two answers or choose a next state, a symbol to write, and three moves. For q states, the list length is

$$q(2+81q)^{27q}.$$

This includes the initial state. The argument needs only an exhaustive list, not that different tables recognize different languages.

With an index r bounding both the number of states and time by r(n+1)^r, [`separation_iff_obstructions`](PvsNP/Compactness.lean) characterizes separation. There must exist **one and the same language in NP** such that, for every r, some finite sample rules out every control at that level. The number of examples does not bound the individual lengths of inputs. The theorem itself does not provide such a language.

## Two ways to reverse the quantifiers

The project contains formal counterexamples to two shortcuts in the preceding argument.

1. **One machine per sample.** [`Prefix.interpolation`](PvsNP/Prefix.lean) stores the prefix already read in its state. Up to length N there are 2^(N+1) − 1 prefixes, with one additional reserved index. For any language, the machine decides its truncation in at most n+1 steps. Once the table is fixed, longer inputs are rejected. Thus no finite set of language values by itself certifies exclusion from P. The proof is existential and does not assume a method to compute tables for arbitrary languages.
2. **One language per resource level.** [`Diagonal.swapped_quantifiers`](PvsNP/Diagonal.lean) shows that for every r there exists a language in P, and therefore in NP, defeating every machine with at most r states and budget r(n+1)^r. This is compatible with P = NP.

For the second result, the word with r zeros, a one, and i zeros identifies machine i at level r. On that word the diagonal reverses the machine's acceptance within its budget. Every polynomial-time machine appears at some level with sufficient time, so [`Diagonal.outside_p`](PvsNP/Diagonal.lean) excludes P for the full diagonal. Truncating above the words at level r preserves the defeat of that level and recovers a language in P.

**The obstacle remains the NP membership of one language defeating all levels.** The exponent of the diagonal simulation varies with the input. Finiteness of each simulation does not provide a fixed-exponent verifier.

## Disregarding finite exceptions

In [`cusp_eq_of_satake_eventually_eq`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/Statements/AutomorphicForms/ModelComparison/StrongMultiplicityOne.lean#L15-L24), agreement outside a finite set of places yields a global conclusion for certain cuspidal forms. The analogy that can be proved for languages is weaker. If two languages agree except on a finite set of words, they have the same membership in P and NP. They may still be distinct languages.

The construction in [Splice.lean](PvsNP/Splice.lean) corrects the table up to length N. On longer inputs it returns to the beginning without touching the certificate and reproduces the original machine, with 2N+2 preparation steps. [Cofinite.lean](PvsNP/Cofinite.lean) proves that the time-bound degree and certificate-length bound are preserved.

Consequently, [`separation_iff_long_tests`](PvsNP/Obstructions.lean) permits requiring every input in each sample to exceed an arbitrarily chosen threshold. It also proves that any separator, if it exists, can be adjusted to an arbitrary finite table without losing separation. This explains why fixed-length experiments cannot identify a separator.

### Even long samples can give a false positive

[`reversed_long_tests`](PvsNP/BitLanguages.lean) allows fixing level r before choosing the language. It suffices to choose a language asking whether input bit i equals one, rejecting if the bit is absent. For a fixed machine and clock, two different positions cannot describe the same answer on all long words. With more positions than machines, one position must remain that no machine at level r decides on every long input. Nevertheless, a selector counting to i decides that language in n+1 steps.

The difference is whether i may grow with r. A single fixed i eventually has its own selector at some level.
