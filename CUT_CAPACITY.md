# How much information can one cut separate?

The [time-space construction](TIME_SPACE.md) packs b bits into
canonical formulas of length n with b ≥ n/(192 ⌊log₂ n⌋). Could a
different family pack a linear number of independent bits at a
single cut and remove the logarithm from that argument?

**No, for the unary-return language in this project.** Write
L = ⌊log₂ n⌋. Two prefixes are distinguishable if appending the
same suffix to them gives opposite membership answers. Let there
be at least 2^b pairwise distinguishable prefixes, each of length
at most n. Then

    b L ≤ 512 n.

The upper bound permits arbitrary suffixes, including malformed
ones. Prefixes may have different lengths. The distinguishing
suffix can depend on the pair and has no length limit.

Conversely, at every n ≥ 6,553,600 there is a family of 2^b
prefixes at one common cut with

    n ≤ 192 b L.

Each pair can be distinguished by a suffix making **both** words
canonical and exactly n bits long. Thus the logarithm of the maximum
family size has order Θ(n/log n). The constants are sufficient bounds.

## Verified statements

[Sharp.lean](PvsNP/CutCapacity/Sharp.lean) contains the following
theorems in `PvsNP.CutCapacity`.

| Theorem | Scope |
| --- | --- |
| `upper` | Arbitrary distinguishable prefixes, arbitrary continuations |
| `fooling_limit` | Constant diagonal label and at least one opposite crossed label per pair |
| `lower` | The packed tables from the time-space proof, at a fixed scale |
| `sharp` | Both bounds, with canonical comparisons of total length n |

For the common-gap argument, absorb the gap into the right block.
If the label of the diagonal is fixed and either crossed orientation
changes it, one of the two right blocks distinguishes the pair of
left prefixes. This explains why a larger single-cut fooling family
cannot remove the logarithm. It does not upper-bound the running
time of any decider or limit a proof using other information about
the computation.

## Counting the possible right languages

The key fact is that literal order and multiplicity do not affect
the check of a clause. The signature can exploit this even when a
certificate is too short. In that case the presence of an inaccessible
index must still be preserved.

1. **One clause.** For k ≥ 1, group k consecutive variable indices
   into a [stripe](PvsNP/CutCapacity/Stripe.lean) of 2k possible signed
   literals. Record the presence of each sign independently. Use the
   [blank-run code](PvsNP/Sparse/Gaps.lean) with parameter j for stripe
   j, starting at zero. If I is the sum of literal indices, then
   stripe j ≥ 1 charges at most 4j bits per present sign beyond its
   end marker and quotient term. Each such occurrence has index at
   least jk. The quotient terms sum to at most 4k by a geometric
   series. Stripe zero has at most 2k present signs. A unary header
   specifies floor(I/k)+1 stripes. [Clause.lean](PvsNP/CutCapacity/Clause.lean)
   proves a self-delimiting length bound of 13k + 6 floor(I/k).
2. **All complete clauses.** A separate header per clause would
   be too expensive for many small clauses. Instead use one presence
   mask indexed by all bit strings of length at most 26k. Concatenate
   longer tokens. Each long token has length at most 12 floor(I/k)
   because the additive 13k costs less than half its length.
   [Formula.lean](PvsNP/CutCapacity/Formula.lean) proves that k times
   the signature length is at most k 2^(26k+1) plus six times the
   original formula length.
3. **Arbitrary cuts.** Every prefix admitting any accepting extension
   has a [decomposition](PvsNP/CutCapacity/Prefix.lean) into complete
   clauses, complete literals of an open clause, and a fragment of at
   most one literal. Its full index can be capped at n for the fragment.
   Store the sign, capped index and fragment length. All prefixes
   without an accepting extension share one empty description.
   [Residual.lean](PvsNP/CutCapacity/Residual.lean) proves that equal
   descriptions preserve the answer on every suffix using the
   original verifier, including its treatment of absent variables.
4. **Budget.** For L ≥ 32 take k = floor(L/32). Both the short-token
   mask and the remaining overhead fit separately in n/k bits.
   [Size.lean](PvsNP/CutCapacity/Size.lean) proves that k times the
   description length plus k is at most 8n. Since L ≤ 64k, counting
   binary strings gives the upper bound. For L < 32 the prefix itself
   suffices.
5. **Lower bound.** Choose the left blocks of the earlier
   [selector construction](PvsNP/TimeSpace/Words.lean). Appending
   the common middle and the matching right block makes the formula
   unsatisfiable. Any different left block makes it satisfiable.
   Use the exact padded lengths from `Scale.bounds`.

This is a cardinality proof. The choice of a decomposition on live
prefixes uses classical existence. There is no claim of efficient
signature construction, an efficient SAT algorithm, or a resolution
of P versus NP.

## Checking

```sh
lake build PvsNP.CutCapacity.Sharp
lake env lean -DwarningAsError=true tests/CutCapacity.lean
lake env leanchecker --verbose PvsNP.CutCapacity
```

[Several pieces and arbitrary contexts](CONTEXTS.md) extends the
upper bound to interleaved inputs and two-sided comparisons.
