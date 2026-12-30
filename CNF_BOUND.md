# A time lower bound for the concrete SAT language

[Patterns](PvsNP/CNFBound/Patterns.lean) · [Tables](PvsNP/CNFBound/Family.lean) · [Padding](PvsNP/CNFBound/Padding.lean) · [Estimates](PvsNP/CNFBound/Growth.lean) · [Lower bound](PvsNP/CNFBound/Lower.lean)

The target is exactly the bit language in the [Cook–Levin theorem](PvsNP/CookLevin.lean). Every counterexample supplied below is the canonical encoding of an actual formula.

## Result

For every deterministic machine m there is a threshold N such that **for every n ≥ N** there is an n-bit canonical input on which m gives the wrong answer or fails to halt within

```
n + floor(n / (256 · floor(log₂ n)))
```

queries. See `CNFBound.every_large_length`. A stronger uniform statement, `uniform_length`, works at the same length for all machines with at most 2^k₀ states whenever k₀ ≥ 10 and n ≥ size(k₀)+104. The particular input may depend on the machine. In contrast, the existing [certificate verifier](CNF.md) uses at most n+1 steps for each proposed certificate.

**Scope.** This separates particular time budgets. The bound grows more slowly than 2n and permits a deterministic algorithm with a larger linear constant. It does not rule out P.

## A family of distinct continuation behaviors

Take every k-bit key once, in a fixed order. A table assigns a k-bit payload to each key. For every row print one clause that rules out exactly the concatenation of its key and payload on the first 2k variables. A query appends 2k unit clauses fixing these variables to a chosen word.

The resulting formula is satisfiable exactly when the queried word is absent from the table. If two tables differ, a row of the first that is missing in the second gives opposite answers to the same query. This gives 2^(k·2^k) distinguishable prefixes, each of the same length.

For a word of width j, the forbidden clause occupies j²+3j+1 bits and the unit-clause query occupies j²+4j bits. Thus the unpadded length is

```
size(k) = 2^k · (4k²+6k+1) + 4k²+8k.
```

The index cost is included. Replacing each payload by a single bit would lose a factor of k in the amount of information carried by each table.

## Finite observations

After t queries on a prefix of length t, the machine cannot have read the suffix. A remaining budget of r sees only a bounded window on the input and work tapes. The [observation lemma](PvsNP/Observations.lean) bounds the number of possible views by

```
2 + q · (2t+1) · 3^(4r+2)
```

for q control states. Equal views force equal answers to every common query of the given budget. Correctness across our family would therefore inject all the tables into these views.

For k ≥ 10, q ≤ 2^k and t ≤ (k·2^k)·16k this is impossible when r is the query length plus floor(k·2^k/16). Lean checks the inequalities with natural-number arithmetic. No real-valued asymptotic estimate enters the proof.

## Exact lengths and a finite trial

Tautologies on variable zero and variable one occupy 9 and 13 bits. Repeating them realizes every padding length from 104 onward. For a requested large n choose k with size(k)+104 ≤ n < size(k+1)+104. Printing a common harmless prefix fills the gap while preserving the answers. The estimates give n ≤ (k·2^k)·16k and k ≤ floor(log₂ n), which imply the displayed time bound.

At k=10 the unpadded length is 472544. The same counting proof gives `CNF.CNFTrial 1 472544` without enumerating the candidate machines. The clock at resource level one is n+1. Higher levels allow much more time, so the proof cannot be extrapolated to all resource levels.

## The exact first threshold

[Marks](PvsNP/FirstTrial/Marks.lean) · [Forced paths](PvsNP/FirstTrial/Paths.lean) · [Last queries](PvsNP/FirstTrial/Terminal.lean) · [Conflict](PvsNP/FirstTrial/Conflict.lean) · [Threshold](PvsNP/FirstTrial/Exact.lean)

The large counting horizon above is unnecessary at level one. A separate proof gives

```lean
theorem first_threshold (t : Nat) : CNFTrial 1 t ↔ 5 ≤ t
```

One fixed test set of ten words works for **all** one-state tables.

| Must accept | Must reject |
| --- | --- |
| `10000`, `11000` | `10`, `11`, `100`, `110`, `1000`, `1100`, `01`, `00100` |

The positive words encode a single literal of index zero. A nonempty accepted word must start with a literal and contain at least five bits. This also proves minimality, because the constant rejector satisfies all tests before length five. Level zero has no machines and its trial holds vacuously.

A correct table must read rightward on every step through each positive word's four-bit prefix. Otherwise it would fail to distinguish the negative prefix by its own halting deadline. As there is just one control state, the work symbol alone determines what happens at an end marker. The proof records the end symbols forced to reject, along with the work symbols on which reading a zero forces a right move.

`finite_check` exhausts only the possible writes and work moves relevant to these paths. There are nine possible edits at a given symbol. Lean evaluates the check with `decide +kernel`. The general path proof translates the finite disjunction into contradictory answers on the ten listed inputs. This includes the case where the fifth input symbol can trigger a halt before reading the blank.
