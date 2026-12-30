# Storage after removing expensive steps

The [cumulative bound](CUMULATIVE.md) still holds within a factor
of two after deleting the most expensive ⌊n/4⌋ steps. Lean proves a
stronger version that charges only actual crossings of the middle
region. Giving a halted machine more time adds no charge.

## Statement

For each n ≥ 6,553,600, choose one canonical unsatisfiable word x
of length n. Use the [time-space construction](TIME_SPACE.md) with
scale k, payload b = k 2^k and middle length g. Write

    L = floor(log₂ n),    d = b/2,    A = floor(log₂ q) + 5.

The same x works for every q-state machine with 24,576 q L² ≤ n
or `outset q ≤ n`, provided the machine eventually accepts every
satisfiable canonical word of length n. In particular this covers
every fixed decider at all sufficiently large lengths.

Suppose it rejects x within t queries. Let V be the set of steps
that cross any of the g middle input boundaries in either direction.
Number the steps from one. At each live time i, let rᵢ be any radius
containing all nonblank work symbols around the current work head
**after** step i. Set wᵢ = A + 5rᵢ.

For every subset E of V with |E| ≤ ⌊n/4⌋,

    n² ≤ 1024 L Σ_{i in V outside E} min(d, wᵢ).            (1)

[Sample.trimmed_radius](PvsNP/Trimmed/Deletion.lean) permits E to
depend on the entire run and schedule. `Sample.trimmed_budget` gives
the original statement over all t indices by inclusion. The witness
retains the peak-space guarantee. It can differ from `Cumulative.word`
since the new choice satisfies a stronger specification.

## Proof

1. [Unclocked](PvsNP/Trimmed/Unclocked.lean) chooses a common observation
   budget U for each machine on the finite diagonal family. Every
   member that ever rejects has rejected by U. Diverging members impose
   no condition. This is an existence argument with no computability
   claim. Keep the window radius 2U fixed. At any rejecting budget t,
   the list of marks agrees with that at U by `crossings_stable`.
   At each middle boundary, equal descriptions would allow replay on
   a satisfiable crossed word. Thus fewer than 2^d diagonal words can
   reject with a description shorter than d bits there.
2. [Family](PvsNP/Trimmed/Family.lean) counts exceptions for all
   eligible controls and boundaries. For a menu of h uniquely
   decodable packet schemes chosen before x, at most a fraction
   (h+1) / 2^(b/4) of the family is lost, including exceptions to
   the old peak-space bound. The radius result uses h = 1.
3. [Events](PvsNP/Trimmed/Events.lean) proves that at most one
   selected boundary is crossed at each step. Halts, unused budget
   slots, stationary steps and movements outside the selected
   boundaries contribute nothing. Each crossing contributes at most
   wᵢ bits by the [packet estimate](PvsNP/Cumulative/Packet.lean).
   Clipping a sum at d costs at most the sum of the clipped terms.
   This clips the accounting only. The encoded packets stay intact.
4. For **any** subset P of middle boundaries and their crossing
   indices V(P), `local_bound` gives a sum of at least d |P|. Each
   deleted event removes at most d, so `after_deletion` yields

       Σ_{i in V(P) outside E} min(d, wᵢ) ≥ d max(0, |P| − |E|).   (2)

   Here E is any subset of V(P). There is no upper limit on t.
   For the full middle, [Scale.bounds and Scale.square](PvsNP/TimeSpace/Words.lean)
   give g ≥ n/2 and n² ≤ 512 L d g. Deleting at most n/4 events
   leaves at least dg/2, proving (1).

## How often must storage be large?

For any integer R ≥ 0, let H count crossings in V with rᵢ > R.
If H ≤ ⌊n/4⌋, delete precisely those crossings in (1). Then

    n² ≤ 1024 L (|V| − H) (A + 5R).

Thus whenever 1024 L |V| (A + 5R) < n², **more than n/4 crossings**
must exceed R. This is `Sample.frequent_radius`. The condition also
suffices with t in place of |V|. Choose the minimum occupied radius
at live times to obtain a statement about actual storage. For
example, with fixed control and t ≤ Cn for fixed C ≥ 1, take
R = floor(n / (10240 C L)). The strict inequality holds eventually
since 1024 C L A < n/2 eventually.

One crossing of weight d per boundary realizes equality in (2)
in the abstract disjoint-set model. These bounds remain compatible
with polynomial time. P versus NP is open.

## Reproduction

```sh
lake build PvsNP.Trimmed.Deletion
lake env lean -DwarningAsError=true tests/Trimmed.lean
python3 checks/trimmed.py
```

The Lean tests cover reversals, stationary steps, halting and deletion.
The Python script independently exhausts small disjoint assignments,
weights and deletion masks for the combinatorial step in (2).
