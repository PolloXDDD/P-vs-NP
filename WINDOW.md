# Exact finite computation windows and local paths

[Lean formalization](PvsNP/Window.lean) · [Original machine model](PvsNP/Machine.lean) · [Circuit-to-CNF transport](CIRCUITS.md)

We now reduce an arbitrary bounded computation of the original three-tape machine to a sequence of finite configurations. This is the computation-side component required for a Cook–Levin-style reduction. It preserves the machine's actual transition table and counts halting queries exactly as before.

## Finite coordinates and tapes

For a natural radius B, a position is an element of Fin(2B+1), mapped to the signed coordinate i-B in the original tape. The window spans every integer in [-B,B]. The inverse map is proved exact on this interval. Head movements that leave the interval return an explicit boundary error; they never wrap or clamp.

The finite frame contains the original control state, three finite head coordinates, and a finite row of work symbols. Input and certificate are read-only finite rows obtained by restricting the original tapes. A finite frame update performs exactly the original work write and all three head movements. In particular, outside cells cannot affect a read within the window.

- `pos_coord`, `coord_pos`, `pos_inj`: exact integer-to-finite coordinate transport.
- `fits_advance`: one actual transition increases the required radius by at most one.
- `restrict_advance`: restricting a legal original update is the same as updating the restricted frame.
- `run_restrict`: if the starting radius plus the remaining fuel fits in the window, finite execution exactly reproduces the original execution.
- `eval_exact` and `radius_exact`: an initial execution with T steps needs only radius T, regardless of the lengths of the read-only tapes, and preserves acceptance, rejection, and timeout.

## Fixed-length padded tableaux

The status field is separate from the machine control state. An ordinary transition updates the frame; a halting query records its Boolean result. Subsequent padded rows copy the halted snapshot without additional simulated transitions. A boundary error is a separate outer option, not a rejection or an acceptance.

`iterate_exact` proves that the padded finite execution exists and its status equals the original machine's result. `trace_exact` then supplies a sequence of exactly T+1 snapshots, including the initial one and the final result.

The local predicate `Path` says that every adjacent pair of snapshots is related by the finite tick function. Lean proves `trace_iff_path`: a list is the deterministic trace exactly when its first row is the requested initial snapshot, its length is correct, and every local adjacency holds.

Most importantly, `accepts_iff_path` proves that the original machine accepts within T transition queries if and only if there exists a sequence of T+1 finite snapshots with the prescribed initial row, local adjacency constraints, and accepting final row. This is an exact computation-to-local-constraints theorem. It does not yet assert these constraints have been converted to Boolean clauses.

## Unknown certificates

The window never needs the suffix beyond T+1 tape symbols. `cut_take`, `eval_prefix`, and `cert_prefix` prove truncation invariance, not just an asymptotic estimate. The theorem `bounded_cert_iff` states that acceptance with a certificate of length at most b is equivalent to acceptance with one of length at most min(b,T+1), for a fixed transition horizon T.

This allows a later SAT construction to represent a finite prefix of unknown length, including the blank suffix, rather than enumerate every candidate certificate string. It does not choose a satisfying certificate in deterministic polynomial time.

## Next obligation

The snapshots have finitely many fields. A one-hot representation can use q state bits, three sets of 2T+1 head-position bits, three bits per work cell, and three status bits, plus the read-only input and certificate rows. Across all T+1 time rows this is a polynomial-size representation for fixed q. This counting observation motivates, but does not replace, the forthcoming formal clause construction.

The next step is to encode validity of these one-hot fields and to translate the local tick relation to CNF using guards over state, head positions, and the three currently read symbols. Unchanged cells need explicit frame constraints, and halted snapshots need copy constraints. The proof must show both soundness and completeness, and bound the number of clauses without enumerating all possible complete tapes. No conclusion about P vs NP follows from a finite trace alone.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/Window.lean
lake env lean -DwarningAsError=true Audit.lean
```

Five executable checks cover an actual left-moving source, an undersized window, a padded halted trace, and timeout. Only the original machine definitions and bundled Lean libraries are needed for this module.
