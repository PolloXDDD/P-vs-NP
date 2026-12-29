# A finite criterion for separation

[Statement and proof in Lean](PvsNP/FiniteCriterion.lean) · [Compactness for finite controls](PvsNP/Compactness.lean) · [Obstructions on long inputs](PvsNP/Obstructions.lean)

The theorem `Criterion.separation_iff_trials` establishes, for the model in this repository,

$$\mathsf{P}\ne\mathsf{NP}\quad\Longleftrightarrow\quad
\exists s,p,b\;\forall r\;\exists t\;\mathrm{Trial}(s,p,b,r,t).$$

The outer bounds are chosen once. The number s limits verifier states. The polynomial bounds p and b limit its running time and certificate length. By contrast, r grows without bound, and t may depend on r.

## What a finite trial means

For fixed values of these five parameters, `Trial` asks whether there is a verifier table with at most s states satisfying both conditions:

1. For every pair of words whose individual lengths are at most max(r,t,b(t)), the verifier halts in at most p(|x|+|w|) steps.
2. For each decider with at most r states, there is an input of length between r+1 and t on which the decider, with budget r(n+1)^r, exhausts its time or answers incorrectly. The required answer is whether there exists an accepted certificate w of length at most b(|x|).

[`Works.all_tested_halt`](PvsNP/FiniteCriterion.lean) ensures that all executions used to determine answers are covered by the halting condition. All inner quantifiers range over finite lists, and Lean verifies a `Decidable` instance for `Trial`. The size of these lists makes direct enumeration impractical even for modest bounds.

## Why both directions hold

**From separation to trials.** A separating language supplies a fixed table. If a decider were correct on all sufficiently long inputs, [the finite exceptions could be repaired](PvsNP/Splice.lean), yielding a polynomial-time decider. Each candidate at level r fails above r. Since the candidates are finite in number, it suffices to choose t at least as large as every selected example.

**From trials to separation.** The verifier table may change between levels. Because there are only finitely many possible tables, one works at arbitrarily high levels. For that table, every input-certificate pair is eventually covered by the halting condition. Every polynomial-time decider is covered by a sufficiently high level at which the table works. Hence the same verifier defines a language in NP outside P.

The second direction applies the idea of [passing from local conditions to a global statement](GLN.md#from-finite-conditions-to-one-machine) twice. The theorem does not supply outer bounds that work for every r. Nor does it allow replacing all levels by finitely many experiments.

## What changes if a bound is moved inside “for every r”

| Only resource allowed to vary | Verified result |
| --- | --- |
| Verifier states | [`variable_states`](PvsNP/Uniformity.lean) satisfies each level using a language in P that reads just one bit. The clock remains linear and maximum certificate length is zero. |
| Certificate length | [`variable_certificate`](PvsNP/Uniformity.lean) uses exactly the same one-state machine and linear clock. Varying a constant i that bounds certificate length suffices. All resulting languages belong to P. |
| Verification time | [`varying_time_iff`](PvsNP/VariableTime.lean) characterizes this version by a single machine that terminates on every pair of words and whose bounded-certificate projection lies outside P. Termination alone does not guarantee a common polynomial clock. |

In the second row, the reader accepts if it encounters a one before the certificate ends. Certificate contents are irrelevant. With maximum length i, the language asks whether there is a one among the first i input bits. Different values of i yield different answers even on arbitrarily long inputs. A fixed decider and clock can therefore represent only one of these behaviors on sufficiently long inputs. A sufficiently large family leaves some position uncovered. [The decider `checkFirst`](PvsNP/Uniformity.lean) resolves each fixed case by counting up to i in its control.

In the third row, the reverse direction uses the fact that every finite list of terminating executions has a maximum running time. This maximum acts as a constant clock **for that level**. Allowing it to depend on the level changes the statement. Retaining a shared polynomial bound is exactly what allows [`polynomial_clock`](PvsNP/VariableTime.lean) to apply.

These variants test the formulation. They do not prove either answer to the open problem.
