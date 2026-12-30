# Storage costs after removing expensive steps

**Status.** Paper proof extending [the cumulative bound](CUMULATIVE.md).
The new inequalities have not been checked in Lean.

A large total bill could in principle come from one very expensive
step. The crossing argument rules this out. We can discard the
most expensive quarter of an input length's worth of steps and
still recover half the original lower bound.

## Statement

For each sufficiently large length n, use the scale k and a word x
from [together](PvsNP/Cumulative/Lower.lean) as in the proof of
`select`. Keep the same machine eligibility, acceptance hypothesis,
rejection budget t and admissible radius schedule r as in that proof.
Write

    L = floor(log₂ n),    g = middle k n,    d = 2 margin k,
    A = floor(log₂ q) + 5,    wᵢ = A + 5 rᵢ    (1 ≤ i ≤ t).

For every subset E of the budget indices with |E| ≤ floor(n/4),

    n² ≤ 1024 L Σ_{i outside E} min(d, wᵢ).                 (1)

The choice of E may depend on the entire run and schedule. The
witness also retains the peak-space guarantee. This statement uses
the witness construction inside `select`. Its exported conclusion
alone does not guarantee this extra property for `Cumulative.word`,
which uses classical choice on the weaker specification.

## Proof

By [Scale.lo](PvsNP/TimeSpace/Words.lean), g ≥ n/2. As in
`typical_charge`, the square estimate and `margin_eq` give

    n² ≤ 512 L d g.

Suppose t < n². For each of the g middle boundaries p, let Iₚ
contain the indices of transitions crossing p in either direction.
These sets are disjoint by [unique_boundary](PvsNP/Cumulative/Charge.lean).
Halting queries and unused budget slots belong to none of them.

By [typical_long](PvsNP/Cumulative/Intersection.lean), each stream
has at least d bits. By `stream_step` and the packet estimate in
`total_charge`, each crossing contributes at most wᵢ bits, using
the configuration **after** the transition. Consequently

    Σ_{i in Iₚ} min(d, wᵢ) ≥ d.

Indeed, either one term reaches the cap or clipping changes nothing.
This clips the accounting only. The encoded packets stay intact.

At most |E| boundaries lose any crossing. Summing over the untouched
boundaries gives the sharper estimate

    Σ_{i outside E} min(d, wᵢ) ≥ d max(0, g − |E|).           (2)

This holds for arbitrary E in the short-budget case. For (1),
|E| ≤ n/4 ≤ g/2, so the sum is at least dg/2.

If t ≥ n², every capped term is at least one since d is positive.
At least t − floor(n/4) ≥ n²/2 terms remain and L ≥ 1. This proves
(1) without assuming a transcript bound for long budgets. As in
the original theorem, the time term counts the supplied budget.
Taking the first halting budget removes unused slots.

## How often must storage be large?

For any integer R ≥ 0, let H count indices with rᵢ > R. If
H ≤ floor(n/4), delete precisely those indices in (1). Then

    n² ≤ 1024 L (t − H) (A + 5R).

Thus whenever 1024 L t (A + 5R) < n², **more than n/4 indices**
must exceed R. Choose the minimum occupied radius at live times and
zero elsewhere to obtain a statement about actual storage. For a
fixed control and t ≤ Cn with fixed C ≥ 1, taking
R = floor(n / (10240 C L)) satisfies the strict inequality for
all sufficiently large n, since 1024 C L A < n/2 eventually.

The linear count has a limitation. In the abstract disjoint-set
argument, one crossing of weight d per boundary attains (2) with
equality when deletions target distinct crossings. Improving this
count needs additional information about runs. These estimates
remain compatible with polynomial time.

## Reproduction

Run `python3 checks/trimmed.py` from the repository root. The script
exhausts small disjoint crossing assignments, weights and deletions
for (2), including unused indices. It checks the combinatorial step
only. It does not simulate machines or verify the Lean dependencies.
