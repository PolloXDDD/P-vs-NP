# A lower bound on accumulated work storage

The [peak-space tradeoff](TIME_SPACE.md) allows a charge based on
the largest span reached by the work head. We can go further and
charge only the symbols retained around the current head at each step.

Write x for the encoded formula and m for a machine with q states.
Let rᵢ be any radius such that, after i transitions and while the
machine is live, every nonblank work cell lies within rᵢ of its work
head. An erased tape allows rᵢ = 0 even if the head previously visited
many cells. A single distant symbol can force a large radius. This
measures the occupied radius, not the number of nonblank cells.

For every sufficiently large n there is a canonical unsatisfiable
word x of length n for which every qualifying rejection in t steps
obeys

    n² ≤ 512 floor(log₂ n) · ((floor(log₂ q) + 5)t + 5 sum_{i=1}^t rᵢ).

[The theorem](PvsNP/Cumulative/Lower.lean) chooses x before the
machine, t and the entire schedule of radii. The machine must
eventually accept every satisfiable canonical word at this length.
As in the peak-space theorem, the guarantee applies to all machines
with 24,576 q floor(log₂ n)² ≤ n, and eventually to every fixed
decider. The very same word satisfies the peak-space inequality.
The new sequence may differ from the earlier sequence.

## Proof

1. [Packet](PvsNP/Cumulative/Packet.lean) translates a work head to
   zero, removes blank exterior cells and chooses the smallest radius
   r retaining all the nonblank symbols. A unary radius header and a
   fixed-length index of the resulting mark take exactly
   floor(log₂ q) + 5r + 5 bits. The concatenation is uniquely
   decipherable. The large finite indexing lists serve the counting
   proof only.
2. [Boundary](PvsNP/Cumulative/Boundary.lean) records every crossing
   of a **single** input boundary, in either direction. At any chosen
   boundary of the common middle, two distinct diagonal words that
   the machine rejects within t steps have different encoded streams.
   This follows by replay on a satisfiable crossed word. Radius 2t
   suffices for the initial full windows by unit head motion.
3. [Intersection](PvsNP/Cumulative/Intersection.lean) uses the finite
   control count again. For fixed machine, time and boundary, fewer
   than 2^(b/2) words can have a stream shorter than b/2 bits, where
   b is the number of payload bits. The union over all relevant triples
   covers at most 2^(3b/4) words of the 2^b-word family.
4. [Charge](PvsNP/Cumulative/Charge.lean) proves that a single
   transition can cross at most one boundary. Thus the **sum** of
   stream lengths across the entire middle is bounded by the stated
   cumulative charge. On a word outside the exceptional set, this sum
   is at least g b / 2 for every rejection in fewer than n² steps,
   where g is the common middle length. Slower rejections already pay
   enough in the time term.
5. [Lower](PvsNP/Cumulative/Lower.lean) combines the exceptional sets
   for both tradeoffs. Their combined size is at most 2^(3b/4 + 1),
   still strictly less than 2^b. The proof uses the exact encoded
   length inequality n² ≤ 256 b g floor(log₂ n).

Run `lake build PvsNP.Cumulative.Lower` for this dependency chain.
The numerical bound is compatible with polynomial-time algorithms.
It assumes neither ETH nor SETH. P versus NP remains open.

[Storage after deleting expensive steps](TRIMMED.md) proves a capped
bound in Lean using only actual crossings. It also bounds how often
the occupied radius must be large.
