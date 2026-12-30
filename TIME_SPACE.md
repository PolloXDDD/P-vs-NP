# A time-space lower bound for canonical CNF

In the project's [deterministic machine](PvsNP/Machine.lean), let

* n be the length of a **well-formed binary word** encoding a formula
* q be the number of control states
* T be a bound on rejection time for unsatisfiable words of length n
* s be a bound on the diameter of the visited work cells on those words.

If the machine eventually accepts all satisfiable words of that same
length, then for every n ≥ 6,553,600,

    n² ≤ 256 T (floor(log₂ q) + 4s + 4) floor(log₂ n).

The threshold is explicit and sufficient. The yes side needs no
uniform time or space bound. Unspecified behavior on malformed inputs
is harmless. For fixed finite control this gives the following.

| Work space or time restriction | Necessary cost |
| --- | --- |
| Bounded work span | T = Ω(n² / log n) |
| Logarithmic work span | T = Ω(n² / log² n) |
| Linear time | s = Ω(n / log n) |

The precise statements are `PvsNP.TimeSpace.time_space`,
`canonical` and `hard_no` in [Lower.lean](PvsNP/TimeSpace/Lower.lean).
They apply directly to [the NP-complete language](SAT_TIME.md).
The model has a two-way sequential input, a blank second read-only
tape during deterministic evaluation and one two-way work tape.
The theorem does not assume either exponential time hypothesis.

## What has to cross the input

Consider words L(x) ++ G ++ R(y) with equal-length left blocks and
a common gap G of length g. On diagonal words the answer is false.
For distinct x and y the answer is true. Imagine following each
diagonal computation from the left. Record its state and nearby work
symbols on its first visit to the right block. Next record the first
return to the left block. Continue alternating. Moving through the
common gap costs at least g steps per recorded arrival.

[Space](PvsNP/TimeSpace/Space.lean) shows that every nonblank work
symbol lies in a window of radius s about the current head. This is
the only space property needed. It allows a moving window even when
the absolute work head travels far. Equal records imply identical
future answers on a fixed input with a shared input position. The
work tape can be translated and the certificate head is immaterial.

[Crossings](PvsNP/TimeSpace/Crossings.lean) and
[Replay](PvsNP/TimeSpace/Replay.lean) prove that equal transcripts
would let the crossed input follow the first computation on the left
and the second on the right. Each switch occurs at a known input
position. The two runs can arrive at different times. Their combined
budgets suffice to reject a crossed word, contradicting eventual
acceptance. This argument includes computations that never cross.

[Counting](PvsNP/TimeSpace/Counting.lean) bounds the number of
diagonals that can be rejected cheaply by

    (1 + q · 3^(2s+1))^floor(T/g).

One spare symbol represents the end of the record. If the family
has 2^b members, taking the elementary power-of-two bound gives

    b g ≤ T (floor(log₂ q) + 4s + 4).

## Packing the diagonal family into the exact word format

[Records](PvsNP/TimeSpace/Records.lean) reuses the tables from
[CNFBound](CNF_BOUND.md). Each of the 2^k keys has k payload bits,
so b = k · 2^k. Each half uses just **one clause per key**. The
low k variables choose an address. The next 2k variables name pairs
of a payload position and a bit. The left clause at the selected
address requests one of its recorded pairs. The right clause requests
a pair with its bit complemented. The shared middle clauses forbid
enabling two distinct pairs. [Selectors](PvsNP/TimeSpace/Selectors.lean)
proves satisfiability exactly when the tables differ.

[Sizes](PvsNP/TimeSpace/Sizes.lean) charges the actual unary returns
in the literal encoding. [Words](PvsNP/TimeSpace/Words.lean) uses
tautologies to pad the halves to length 16bk each. For every n above
the threshold it chooses k ≥ 10 such that

    64bk ≤ n < 64(k+1)² 2^(k+1).

The middle length g is n − 32bk. Since n ≤ 192bk and n ≤ 2g,
expanding n² as ng + 32bkn gives n² ≤ 256 bg floor(log₂ n).
This establishes the stated inequality without rounding away an
infinite set of lengths.

The [single-cut upper bound](CUT_CAPACITY.md) proves that the order
b = Θ(n/log n) is optimal for any such family in this language,
even allowing arbitrary distinguishing continuations.

## How many hard words?

[Many](PvsNP/TimeSpace/Many.lean) proves that the diagonal words
are all distinct. For each sufficiently large n the family is fixed
before choosing a machine or its budgets. A deficit of d bits between
b and the transcript capacity leaves at most a 2^(-d) fraction
rejectable within both budgets. In particular, below the displayed
tradeoff at least half of the family escapes the combined budgets.
This uses the uniform distribution on the constructed family only.

## Scope

These are lower bounds on deterministic decision in the specified
machine model, with explicit dependence on space. The right side
can already exceed the left for polynomial budgets. This leaves
P versus NP open.

```sh
lake build PvsNP.TimeSpace.Many
lake env lean -DwarningAsError=true Audit.lean
```

## A common witness before choosing a machine

One can reverse two more quantifiers at the cost of a factor of two
in the inequality. For each n ≥ 6,553,600 choose a single canonical
unsatisfiable formula F_n of length n. The same F_n works simultaneously
for every q-state control satisfying

    24,576 q floor(log₂ n)² ≤ n

and eventually for every fixed control. Require the control to accept
every satisfiable canonical word of length n at some time. On F_n,
**every** rejection within T steps and work diameter s obeys

    n² ≤ 512 T (floor(log₂ q) + 4s + 4) floor(log₂ n).

If the computation never rejects, the conditional statement about
rejecting runs is vacuous. For a decider all the runs in question
eventually halt with the required answer.

Here is the finite intersection step behind the result. Write
b = k 2^k, and consider all machines with at most 2^k / 128 states.
A violation needs 1 ≤ T < n² and 0 ≤ s < n².
[Population](PvsNP/TimeSpace/Population.lean) uses the exact count
q (2 + 81q)^(27q) of control tables to bound the entire population
of triples (machine, T, s) by 2^(b/4). For each triple, the strengthened
inequality leaves at least b/2 transcript bits missing. Consequently
at most a 2^(-b/2) fraction of the family can violate it for that
triple. The union occupies at most a 2^(-b/4) fraction. This proves
[common_family](PvsNP/TimeSpace/Simultaneous.lean), even counting
exceptions repeatedly.

The finite simultaneous conditions recall the
[compactness argument from gln](GLN.md#from-finite-conditions-to-one-machine).
Here the chosen object is a hard word and a quantitative union bound
shows nonemptiness. [Sequence](PvsNP/TimeSpace/Sequence.lean) takes
a classical choice at each length. The proof makes no efficiency
claim about generating the resulting sequence. It does not replace
the all-polynomial obstruction required by the fixed SAT criterion.

Check the concrete two-way crossing examples and the selector edge
cases with `lake env lean -DwarningAsError=true tests/TimeSpace.lean`.
