# The halting horizon contains a halting problem

[Formalization](PvsNP/HaltingBridge.lean) · [Uniform horizon](STABILIZATION.md)

Compactness of a finite family establishes the existence of a threshold H(s,p) distinguishing globally total tables from those failing some test. Can we extract a uniform algorithm for that threshold? The following construction identifies a concrete barrier **in the same Turing-machine model** used by this repository.

## Transporting an execution

Given a machine M with q states, construct G(M) with q+1 states. At each input bit, it:

- simulates one transition of M on two blank read-only tapes;
- exactly reproduces the write and movement of its work tape;
- deliberately enters the extra, nonhalting state if M halts;
- rejects if the input ends before M halts.

Input and certificate contents are irrelevant; only input length supplies fuel. The certificate tape is unused. The [simulation lemma](PvsNP/HaltingBridge.lean) relates every original configuration to a configuration of G(M), preserving the work tape and its head while mapping the control state.

Under a clock of |x|+|w|+1, G(M) returns false if the simulation has not halted in |x| steps and exhausts the clock otherwise. This equality is proved for every compatible configuration, any word, and any number of extra cycles.

## Verified consequences

| Theorem | Result |
|---|---|
| `total_iff_no_blank_halt` | G(M) is globally total with a linear clock if and only if M never halts on blank input. |
| `haltOn_iff_no_blank_halt` | G(M)'s finite halting tests up to length n pass exactly when M does not halt in its first n steps. |
| `horizon_bounds_blank_halting` | Any valid uniform H(s,linear) must bound the halting time of every M with fewer than s states. |
| `finite_blank_halting_cutoff` | Such a cutoff exists for each fixed s because the controls are finite. |
| `decideBlank_spec` | Any uniform function producing correct horizons would give an algorithm for deciding blank-input halting: simulate up to the computed horizon. |

The last declaration formalizes **transport with explicit state cost**. It does not assume that the horizon is computable or efficiently computable.

The result connects the effort to make compactness effective with the halting problem. To establish noncomputability of this function in Lean, we still need to formalize the undecidability of blank-input halting for this particular model (or transport an external theorem by establishing model equivalence). That issue must not be confused with P vs NP.

## Executable example

The three-state machine `waitsTwo` halts after exactly three transition-table queries. For G(waitsTwo), a two-bit input produces rejection, but three bits activate the trap and exhaust the clock. Three `#guard` tests verify these behaviors, including an additional-length certificate.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/HaltingBridge.lean
lake env lean -DwarningAsError=true Audit.lean
```

With Lean 4.34.1, all 37 project jobs build; 838 theorem declarations pass the axiom-dependency audit. We have not imported or compiled gln. The investigation establishes neither P = NP nor P ≠ NP.
