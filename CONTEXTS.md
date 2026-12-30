# Distinguishing several pieces of a CNF input

A row is a list of at most m binary pieces of total length at most n.
A context inserts arbitrary strings before, between and after them.
Two rows are distinguishable if **the same** context makes one accepted
by the CNF verifier with some certificate and the other rejected with
every certificate. The context can depend on the pair. The inserted
bits do not count toward n.

For 1 ≤ m ≤ n, any family of at least 2^b pairwise distinguishable rows
satisfies

    b floor(log₂(4 + floor(n/m))) ≤ 65,536 n.

[Contexts.upper](PvsNP/Contexts/Capacity.lean) proves this without a
syntax promise. The pieces may have different lengths and end inside
literals. The [single-cut theorem](CUT_CAPACITY.md) permits one common
suffix. Here a comparison may also insert a prefix and many separate
interior strings.

For any positive constant information rate, the number of pieces
must grow at least linearly. More precisely, `rate_limit` gives
n < 2^(65,536 C + 1) m when b > 0 and n ≤ Cb. The bound concerns
the order of growth. The explicit constant is large.

## Why an internal piece needs its own proof

Starting in the middle of a literal can change the interpretation of
a bit. For example a leading zero makes a fresh input impossible to
accept. With a preceding one it can instead be a literal sign.
[Tests](tests/Contexts.lean) check such a context.

* [States](PvsNP/Contexts/States.lean) lists invariants for every
  reachable phase and certificate-head position. At a literal
  boundary the head is at zero. In addition to a fresh start, the
  clause may already be satisfied or still unsatisfied. For nonempty
  certificates, prepending one literal at index zero reproduces either
  status. We retain both signs and compare the scans for each fixed
  certificate.
* [Alignment](PvsNP/Contexts/Alignment.lean) handles the sign, index
  and return phases. A successful return requires one zero, an index
  followed by a return requires two, and the sign may use one more.
  Pieces ending too early are compared literally up to their end.
* [Code](PvsNP/Contexts/Code.lean) stores the three boundary descriptions
  at the start and after each of the first three zeros. Leading runs
  of ones and the presence or absence of each delimiter are recorded
  separately. Equal codes preserve membership in **every** two-sided
  context.
* [Pieces](PvsNP/Contexts/Pieces.lean) divides each piece into chunks
  of length at most B = floor(n/m). A continuation bit records where
  each piece ends. There are at most floor(n/B) + m chunks. Equal
  descriptions permit replacing the pieces one at a time. The
  [count](PvsNP/Contexts/Capacity.lean) follows from the bound on
  descriptions for chunks of length at most B.

The exact convention in `weave` is to insert a context string before
each piece, using an empty string when necessary, then append all
remaining context strings. The theorem also applies to a fooling
family where all diagonal pairs have one label and at least one
crossed orientation has the opposite label. It does not restrict
arbitrary computations or decide P versus NP.

```sh
lake build PvsNP.Contexts.Capacity
lake env lean -DwarningAsError=true tests/Contexts.lean
lake env leanchecker --verbose PvsNP.Contexts
```
