# Querying a leaf in a binary tree

This language yields a separation under a fixed time budget in [the project's model](PvsNP/Machine.lean). The proof allows deciders to move all heads in both directions and use unlimited work memory.

**[Lean-verified theorem](PvsNP/Tree/LowerBound.lean)**

- A 15-state verifier terminates in at most n+1 steps for every n-bit input and any certificate. The first n bits of the certificate suffice.
- For every deterministic decider without a certificate and every length threshold, there exists an input beyond that threshold on which the decider answers incorrectly or fails to halt within n+⌊n/128⌋ steps.

In particular, a gap proportional to n persists as n grows. Comparing these budgets depends on the alphabet, number of tapes, and definition of a transition. Both budgets are linear.

## Example

Each node has a left branch (0) and a right branch (1). Leaves carry a presence bit. The root has two leaves: the left one marked, the right one unmarked. Query the left leaf.

```text
000 101 010 | 001 100 010 | 110 | 0
 ↓0  yes ↑     ↓1  no  ↑     end   query
```

Spaces and bars are illustrative. The instruction 00b appends b to the path, 010 moves back one level, and 10b visits a leaf with value b. After 110 comes the query written in reverse order. The first certificate bit can freeze the route at the left leaf. During the final comparison, the stack must empty exactly when the input ends.

[`membership`](PvsNP/Tree/Encoding.lean) proves for every tree and path that an accepting certificate exists exactly when the path ends at a marked leaf. [The language definition](PvsNP/Tree/Verifier.lean) also assigns an answer to every string that does not arise from a tree.

## Obtaining the gap

The idea is to share prefixes of keys from the [dictionary](LOOKUP.md). A complete tree of depth k has M = 2^k leaves and 2^M ways to mark them. [The encoding](PvsNP/Tree/Family.lean) occupies t = 15M − 12 bits. The query occupies k+3 bits, and n = t+k+3.

[The locality proof](PvsNP/Observations.lean) assigns to each tree prefix a view determining future answers. If r steps remain and the machine has q states, there are at most 2 + q(2t+1)3^(4r+2) views. If two distinct trees yield the same view, some leaf distinguishes them and the decider fails on at least one.

Therefore, if q ≤ 2^k and the decider answers every input at that level correctly, we must have

$$2^k \le 2k + 8r + 10.$$

For k ≥ 12 and r = k+3+⌊n/128⌋, this inequality is impossible. [`hard_query`](PvsNP/Tree/LowerBound.lean) guarantees that the failure occurs on a well-formed input. For every fixed machine there are infinitely many qualifying levels.

The conclusion concerns the indicated budget. To rule out P, every polynomial budget would need to be excluded for a single language in NP.

## Checking the result with a decider without a certificate

**The tree language belongs to P.** [`lower_bound_inside_p`](PvsNP/Tree/Deterministic/Correct.lean) combines this conclusion and the lower bound in one statement. The result rules out this candidate as a separator of P and NP.

The [25-state decider](PvsNP/Tree/Deterministic/Machine.lean) operates on the same tapes as the verifier:

1. Search for the first delimiter in three-bit blocks. If no complete delimiter exists, reject.
2. Copy the query leftward into alternating work-tape cells. When the input is rewound, this permits comparison of the path from the root against the query in the correct order.
3. Descend and backtrack through the tree. Store in each intermediate cell one bit indicating whether the path matched up to that level. Retrieve that bit during backtracking. Accept when a marked leaf is found with exactly matching length and contents.

[`split_input` and `accept_iff_found`](PvsNP/Tree/Deterministic/Semantics.lean) and the case with no delimiter establish equivalence even on malformed strings. This avoids attributing a time bound for the entire language to an algorithm that works only on promised instances.

| Part | Proven cost |
| --- | --- |
| [Finding the delimiter](PvsNP/Tree/Deterministic/FirstPass.lean) after s blocks | 3s+3 |
| [Copying and rewinding](PvsNP/Tree/Deterministic/FirstPass.lean) with a query of length d | 2d+n+2 |
| [Second pass](PvsNP/Tree/Deterministic/Replay.lean) | at most 4s+2 |

When the delimiter exists, n = 3s+3+d. The sum is 10s+3d+10, at most ⌊10n/3⌋. [`time_bound`](PvsNP/Tree/Deterministic/Correct.lean) proves a global maximum of max(3, ⌊10n/3⌋) for any word. The definition of P allows the simpler bound 4(n+1).

## Where the counting method reaches its limit

[Barrier.lean](PvsNP/Barrier.lean) gives two checks independent of the tree.

1. With a t-bit prefix and r steps remaining, if 6r ≥ t the view bound is already at least 2^t. This follows from 2^6 ≤ 3^4. There are at most 2^t distinct binary prefixes. Thus if total time is at least 7n/6, the preceding coarse count cannot force a collision. The factor 7/6 is a sufficient condition for detecting the limitation, not a claimed optimum.
2. A two-state machine advances one cell every two steps and rejects upon reaching a blank. After t transitions its head is halfway through the prefix. If t ≤ 2r+1, the window contains the entire prefix. Even among actually reachable views, the map is injective although the language is empty.

Counting distinct views does not suffice to infer how much work a machine performs to decide a language. This limitation concerns the bound and view definition used here.
