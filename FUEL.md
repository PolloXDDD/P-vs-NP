# Constructively total, certificate-clocked machines

[Lean formalization](PvsNP/Fuelled.lean) · [Halting horizon obstruction](HALTING.md) · [Finite trials](FINITE_CRITERION.md)

The preceding compactness result supplies a uniform halting horizon only existentially. The reduction in HaltingBridge shows that extracting a general such horizon would decide blank-input halting. Here we avoid that obstacle for a concrete family, by constructing a machine which is total **by design** rather than trying to certify arbitrary source tables on finite windows.

This follows the transport methodology identified in [gln](GLN.md): the correspondence between models must preserve the relevant operations, and we must prove the resource bound separately. The following construction is proved independently; gln is neither imported nor compiled.

## Exact machine construction

For any machine M, the wrapper `clocked M data` uses the same state set, alphabet, input head, and work tape. Its certificate head moves right after every nonhalting transition. If the certificate is exhausted, the wrapper rejects. Otherwise, it queries M's transition table using the current input and work symbols, and either returns M's halting answer or reproduces M's write and input/work head movements.

Two interpretations of the certificate are supported:

- **Fuel-only mode (`data=false`).** M sees a blank certificate; any bits on the actual certificate tape provide one unit of fuel apiece. The wrapper simulates arbitrary source input and work-head movement. The simulated certificate head may move arbitrarily because its tape is blank.
- **Fuel-and-data mode (`data=true`).** Each certificate bit is both data and one unit of fuel. Exact simulation of the original source requires that its certificate head moves right on every nonhalting step. Otherwise the wrapper implements the explicitly modified forward-moving source, not the original source.

In either mode, a word of length k supplies at most k source transitions, including a possible source halting query. If no answer has been obtained, an additional wrapper transition rejects. The wrapper therefore always halts within k+1 transitions, even on a nonterminating source and on certificates longer than the prescribed bound. Its total verification time is bounded by |x|+|w|+1, with no extra states.

The simulation theorems `blank_run` and `data_run` prove equality for arbitrary compatible configurations and arbitrarily many extra fuel cycles. They convert the source result `none` to `some false`, while preserving both actual source answers.

## Verified consequences

- `bounded_acceptance_in_np`: for arbitrary M and any fixed polynomial b, the language accepted by M on blank certificates within b(|x|) transitions belongs to NP. The certificate consists of fuel alone, and its contents are irrelevant. This does not require M to be globally total.
- `forward_language_in_np`: for any forward-certificate source M, acceptance on some certificate of polynomially bounded length w within |w| transitions defines a language in NP, regardless of behavior after the certificate ends.
- `clocked_total`: the wrapper is total with the same linear clock for every source table, in either mode. This requires no simulation-preservation hypothesis.
- `fuel_trials_iff_separator`: a new decidable finite test `FuelTrial` has a successful horizon at every decider resource level exactly when a single verifier in this family defines a language outside P.
- `separation_of_fuel_trials`: such a sequence of trials with fixed verifier-state and certificate bounds would separate P and NP.

## A finite matrix without the unknown halting horizon

Unlike `Trial` in the previous criterion, `FuelTrial` contains only the finite obstructions against candidate deciders. There is no `HaltOn` conjunct. The wrapper's proven time bound supplies global totality for free. In particular, `fuelTrial_up` proves monotonicity in horizon t **from the first successful trial**, not merely after some uncomputed H.

The source table may vary between finite trials. Compactness again yields one table serving arbitrarily high levels. However, the resulting machine is now a genuinely total verifier by construction.

This is a sufficient route to separation, not an unconditional solution. It remains necessary to exhibit one fixed verifier-state bound, one fixed polynomial certificate bound, and a successful trial for every decider level. The construction does not yet prove that arbitrary NP verifiers can be transported to this restricted family.

## Further work

The key next step is to determine how much generality can be restored without reintroducing an uncontrolled clock or permitting computational resources absent from the original model. For an unrestricted verifier, the certificate head may revisit earlier symbols. A faithful transformation must preserve those accesses while enforcing a polynomial running time; simply forcing that head right would be incorrect.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/Fuelled.lean
lake env lean -DwarningAsError=true Audit.lean
```

Five executable `#guard` checks include a partial source that loops forever on one input, its clocked rejection on that input, and acceptance or rejection depending on fuel availability. Lean 4.34.1 builds 38 jobs; the axiom audit passes for 865 theorem declarations, with only the permitted standard axioms.
