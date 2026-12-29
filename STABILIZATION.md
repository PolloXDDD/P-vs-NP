# Stabilization of finite trials

[Lean 4 formalization](PvsNP/Stabilization.lean) · [Previous criterion](FINITE_CRITERION.md)

## From the gln argument to the limit of finite trials

At [gln commit 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451), the proof of [InducedCharacter.exists_smul](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/IntegralRepresentations/InducedCharacter.lean#L55-L67) combines finitely many requirements in a polynomial and uses compactness to choose a single element satisfying them all. Fibers of locally constant functions are closed; this is essential to the argument, not an automatic assumption.

Here we need not introduce groups or rings: with a fixed state bound, the set of transition tables is already finite. We use this property to study the decidable matrix `Trial(s,p,b,r,t)` from the earlier criterion. We do not compile or import gln; the analogy is independently proved in the original model.

## Results

1. **Monotonicity in decider resources.** If a trial at level R is true, it is also true at every level r ≤ R with the same horizon t. A smaller level has fewer tables and less time and requires shorter counterexamples. The verifier is unchanged.
2. **Uniform halting horizon.** With s and p fixed, there exists H(s,p) such that every table with at most s states passing the halting tests on words of length ≤ H is globally total under clock p. Each non-total table has a finite counterexample; finiteness lets us take a common maximum. This result does not compute H from s,p.
3. **Eventual monotonicity in t.** Once max(r,t) ≥ H(s,p), a true trial remains true for every larger horizon, even if tables tested initially were not globally total. The same H works for every certificate-length bound b.
4. **Exact row classification.** `GlobalLevel(s,p,b,r)` means that there exists a globally total table of at most s states whose projected language refutes every decider at level r on a word longer than r. For each r, the corresponding row of the trial matrix stabilizes: there exists T such that, for every t ≥ T, `Trial` is true if and only if `GlobalLevel` is true.

Steps 2–4 distinguish two kinds of true trials: those passing a small window but eventually failing due to lack of global totality, and persistent ones corresponding to a genuinely total table. **A fixed level r does not separate the classes.**

## Two equivalent formulations of P vs NP

In the machine model of this repository, Lean verifies:

- `separation_iff_stable_trials`: P ≠ NP if and only if there are **fixed s,p,b** such that for every r there exists T(r) and all trials with t ≥ T(r) are true.
- `equality_iff_empty_tail`: P = NP if and only if for every s,p,b there exists R(s,p,b) such that **all** trials with r ≥ R are false, regardless of t.

This identifies a boundary between compatibility for a fixed verifier budget and the growth in decider resources. The outer quantifiers remain essential. The argument does not prove either the existence of a verifier budget separating every level or that every budget has an empty tail.

## Next mathematical obstacle

The horizon H exists by finiteness, but we do not have a uniform computable or polynomial bound. Nor do we know how to bound R as a function of verifier resources. Obtaining R for every budget would prove equality; showing that some budget has no R would prove separation. The next analysis must introduce a property with explicit mathematical force, rather than merely restating the quantifiers.

The [axiom audit](Audit.lean) checks all theorem declarations in the PvsNP namespace. At this revision the project builds and 821 theorem declarations are audited, with no dependencies beyond the three permitted standard axioms. This is not an audit of gln and does not resolve the open problem.
