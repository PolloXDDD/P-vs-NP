# Fixed finite multitape and finite-alphabet machines

This development connects the original concrete model to a larger
machine class. The established complexity classes are unchanged.
It is a model-equivalence theorem, not a proof of P=NP or P≠NP.

## Machine definitions

The original `Machine` has one binary-plus-blank two-way work tape,
a binary read-only input and an independent binary read-only
certificate. Each transition-table query costs one unit, including
the halting query.

`MultiMachine r` permits any fixed finite number r of work tapes
(including zero). Its transition sees all current work symbols,
writes a separate symbol to each work tape, and moves each head
independently. `AlphabetMachine A r` additionally permits any fixed
finite work alphabet A with a specified blank. The `Listed A`
hypothesis supplies finiteness, not an input-dependent control or
alphabet. The input and certificate conventions remain binary and
read-only. All work tapes are initially blank.

`Machine.toMultiAt` embeds the original machine into every
positive fixed number of work tapes, synchronizing the extra
copies. Its run and evaluation are identical for *every*
certificate and fuel budget. The binary alphabet is also a
special case of `AlphabetMachine`.

## Simulating the work heads

Each two-way work head can be represented by its current symbol
in finite control and two stacks. One source transition becomes
one parallel stack update. Moving left pushes the written symbol
to the right stack and drops the left stack; moving right does
the opposite. All tape updates are based on the old store.

The theorems in `Simulation/MultiTape.lean` and
`Simulation/MultiTapeVerifier.lean` establish this representation
invariant for arbitrary configurations. It does not assume a
particular number of work tapes or any finite bound on the
contents of a tape.

For an arbitrary finite work alphabet, encode a symbol on a
fixed finite family of binary-plus-blank tracks. Every track of
a source work tape has the same head movement. The source blank
is encoded as all blank tracks, and the inverse decoder
reconstructs the symbol exactly. The code can use one marker per
listed symbol. `AlphabetTracks.program_run` certifies the track
representation for every configuration; `realize_with_codec`
works with any supplied finite inverse codec. Finiteness supplies
a codec in `AlphabetCodec.lean`.

## Two actual input heads, counted physical queries

The earlier stack simulator ignored the certificate. The new
`Simulation/ReadTwo` modules implement the two independent
read-only heads through the entire realization:

- `Wide`: a finite work alphabet and two actual input positions;
  the binary specialization forwards both read symbols and both
  head movements to the original machine.
- `Pairs`: one paired work cell is encoded by two physical work
  cells. Its four-query simulation moves the read-only heads only
  at the dispatch microstep.
- `Alphabet`: blank-preserving finite alphabet recoding and
  recursive pairing, with a constant determined solely by the
  fixed alphabet.
- `Stacks` and `Sweep`: dispatch the original transition, update
  the marked stack rows by a single-work-tape sweep, then rewind.
  The two read-only heads stay fixed throughout the sweep.

At age a the next simulated source step costs 4a+4 sweep queries.
A budget of n source queries therefore maps to n(2n+2) sweep
queries. The finite alphabet realization multiplies this by
a fixed positive integer k. In particular Lean proves:

```lean
∃ (t : Machine) (k : Nat), 0 < k ∧
  ∀ (x w : Bits) (n : Nat),
    t.eval x w (k*(n*(2*n+2))) = m.eval x w n
```

for every finite-work-alphabet source m, including all accepting,
rejecting, and exhausted-budget results. The simulator t and k
are fixed before choosing x, w or n. The proof of existence uses
a finite listing to number control states and symbols; it does
not claim a small or optimized resulting physical table.

## Complexity classes and Cook–Levin

For a source clock p.c*(n+1)^p.k, the physical clock is bounded by

    2*k*p.c*(p.c+1) * (n+1)^(2*p.k).

The theorem `simulation_bound` proves this arithmetic bound.
The totality assumption for verifiers ensures that increasing
the physical budget does not change the result. In particular
the same certificate length bound is retained, even on input-
certificate pairs with certificates longer than that bound.

- `multi_inP_iff` and `multi_inNP_iff`: arbitrary fixed finite
  numbers of binary work tapes.
- `fixed_multi_inP_iff` and `fixed_multi_inNP_iff`: any positive
  fixed number of binary work tapes already suffices for each class.
- `alphabet_inP_iff` and `alphabet_inNP_iff`: arbitrary fixed finite
  work alphabets and work tape counts.
- `multi_p_eq_np_iff` and `alphabet_p_eq_np_iff`: equality of the
  larger classes is equivalent to the original PEqualsNP.
- `alphabet_cook_levin`, `alphabet_p_eq_np_iff_cnf` and
  `alphabet_separation_iff_cnf_trials`: transfer the existing
  verified NP-completeness theorem and the exact finite trial
  criterion to this larger machine class.

These results refer to the specified two-read-only-head model,
not yet to every possible input-placement or encoding convention.
They preserve polynomial time, **not** a particular linear clock.
The separate `LinearClockSAT` proposition explicitly asks for
one fixed machine of arbitrary finite work tape count and finite
alphabet deciding the concrete binary CNF language at 2n+10
queries. Here n is the encoded input bit length.
`linear_clock_implies_p_eq_np` proves the implication from that
hypothesis; it does not establish the hypothesis.

## Regression

```sh
lake env lean -DwarningAsError=true --run tests/MultiTapeSimulation.lean
```

The executable suite exercises zero, one, two, three, eight,
sixteen, and thirty-two work tapes. It checks simultaneous
left/right/stay moves, writes at positive and negative coordinates,
returning to an earlier cell, independent certificate and input
heads, and accept/reject/timeout results. It also exercises a
four-symbol source with an explicit inverse binary-track codec
and both read-only heads through the paired-alphabet simulator.

The tests execute the stack and sweep layers and a paired-
alphabet layer, not the noncomputable finite-listing choice of
the final physical control table. The universal realization
theorems establish the last layer independently of the tests.
