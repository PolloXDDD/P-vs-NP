# Counting nonblank work cells on canonical CNF inputs

A single nonblank cell far from the head can make the
[occupied radius](CUMULATIVE.md) large. How many cells must hold
symbols **at the same time**? We can now bound this quantity at a
majority of distinct input boundaries, even when the machine erases
its work and moves across arbitrarily large regions.

## Linear-time consequence

Fix a deterministic decider with q states in the project's
[machine model](PvsNP/Machine.lean) and a positive integer C.
For all sufficiently large n, use one canonical unsatisfiable word
of length n, chosen before the decider and C. If the decider halts
on this word within Cn queries, then more than half of the g middle
input boundaries have an arrival with more than

    floor(n / (4096 C L (h+3)))

simultaneously nonblank work cells, where L = floor(log₂ n) and
h = floor(log₂(20480 C² L)) + 1. In particular there are more than
n/4 **distinct boundaries** with such an arrival. The arrivals need
not be consecutive or carry the same symbols. Both bit values count
as nonblank. An erased cell contributes zero.

[linear_busy](PvsNP/Sparse/Linear.lean) proves the formula with an
explicit sufficient threshold `start q C`. For fixed q and C this is
Ω(n / (log n log log n)) nonblank cells per indicated arrival.
Only the run on this word needs the linear time bound. The conditional
statement is compatible with larger polynomial time bounds.

## General tradeoff

Take the same [scale and eligibility conditions](TRIMMED.md).
Let V be the middle crossings of a rejection within t queries,
including both directions. At step i let rᵢ bound the occupied
radius and sᵢ bound the number of nonblank work cells. For any
nonnegative integer h define

    price(q,h,r,s) = floor(log₂ q) + 3 + h + (h+3)s + floor((2r+1)/2^h).

[trimmed_occupancy](PvsNP/Sparse/Lower.lean) permits a different hᵢ
at every step and any deletion of up to floor(n/4) events from V.
Writing d for half the payload, it gives

    n² ≤ 1024 L Σ_{i remaining} min(d, price(q,hᵢ,rᵢ,sᵢ)).

Without deletions, if s bounds occupancy throughout the run,
`peak_occupancy` gives n² ≤ 512 L |V| price(q,h,2t,s) for every h.

The spatial consequence `busy_majority` needs no proposed schedule.
If 1024 L |V| price(q,h,2t,s) < n², more than g/2 boundaries have
some crossing with strictly more than s nonblank cells. Since |V| ≤ t,
t may replace |V| in this sufficient condition. The sequence
`Sparse.sample` supports both this result and the [trimmed radius
bound](TRIMMED.md), as well as the original [peak bound](TIME_SPACE.md).

## Why the proof works

1. [Support](PvsNP/Sparse/Support.lean) scans offsets in the order
   0, −1, +1, −2, +2, and so on. A radius r covers the first 2r+1
   positions. All further positions are blank. `ink_exact` and
   `ink_gt` in [Lower](PvsNP/Sparse/Lower.lean) connect the count
   to lists of distinct physical cells in the actual live configuration.
2. [Gaps](PvsNP/Sparse/Gaps.lean) encodes a nonblank by a tag, its
   value, and the preceding blank run length u. The Rice code for u
   writes the quotient by 2^h in unary and the remainder in h bits.
   All quotients together cost at most floor((2r+1)/2^h) unary ones.
   One end bit suffices for trailing blanks, since the decoder knows
   the observation window. Extending that window adds no packet cost.
3. [Packet](PvsNP/Sparse/Packet.lean) includes the control state
   in floor(log₂ q)+1 bits and h in h+1 bits. It chooses a shortest
   candidate for each mark before concatenation. The resulting single
   scheme is uniquely decodable and costs no more than any proposed
   choice of h. No running time for the mathematical encoding is assumed.
4. [Spread](PvsNP/Trimmed/Spread.lean) applies the local crossing
   bound just to boundaries without a high-occupancy arrival. If
   at least half were of this kind, their total charge would reach
   dg/2, contradicting the strict inequality above. The proof can
   select this subset after the computation.
5. For t ≤ Cn the choice of h above controls the distance term by
   n/(4096 C L). The quota gives the same bound for the symbol term.
   The explicit threshold bounds the remaining state and header
   cost by the same amount. Three such terms leave strict slack in
   the condition for the spatial consequence.

The construction is existential. It proves neither a method for
selecting the words efficiently nor a separation of P and NP.

## Checking

```sh
lake build PvsNP.Sparse.Linear
lake env lean -DwarningAsError=true tests/Sparse.lean
lake env leanchecker --verbose PvsNP.Trimmed PvsNP.Sparse
```
