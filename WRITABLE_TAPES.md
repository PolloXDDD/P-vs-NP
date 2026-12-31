# Machines with initially populated writable tapes

The earlier [multitape equivalence](MULTITAPE.md) used actual read-only
input and certificate heads and blank work tapes. The new conventional
model places the binary words on two distinct designated **writable**
tapes at time zero, with arbitrary fixed finite tape count and work
alphabet. Its transitions have no additional access to either original
word. All heads start at position zero, and cells outside the words or
on other tapes contain the alphabet's designated blank.

## Charged initialization

[Preload](PvsNP/Simulation/ReadTwo/Preload.lean) scans one actual word of
length L to its right blank, moves back over the word while pushing
encoded symbols on selected stacks, then moves from the negative blank
back to position zero. It uses exactly 2L+2 abstract queries. The other
physical head and all unselected stacks are unchanged.

[WritableLoad](PvsNP/Simulation/WritableLoad.lean) composes two such
loaders, one for each distinct target tape. One more query transfers the
initial current symbols into the finite control and removes cell zero
from each right stack. Thereafter the existing verified alphabet-track
simulation applies. With source clock T and total input/certificate
length N, the abstract clock is exactly B = T+2N+5. The original binary
work-tape machine has a fixed constant k>0 and satisfies

    target.eval x w (k * B * (2*B+2)) = source.eval x w T.

This includes acceptance, rejection and exhausted clocks, empty words,
negative coordinates and any fixed finite work alphabet. No preloaded
stack is granted as a free input-dependent initial configuration.

Conversely, [WritableReverse](PvsNP/WritableReverse.lean) embeds the
original machine in three writable tapes. The first two are always
rewritten unchanged, and the third represents its work tape. Every
source query, including a halt, costs exactly one target query.

## Class equivalence

[WritableMachineClasses](PvsNP/WritableMachineClasses.lean) proves a
polynomial majorant for initialization and simulation. For a source bound
p(N)=c(N+1)^d, use q(N)=(c+7)(N+1)^max(1,d), which bounds B; the
original simulation is bounded by 2k(c+7)(c+8)(N+1)^(2 max(1,d)).

The key theorems are:

- `writable_inP_iff` and `writable_inNP_iff`: exact equality of the
  polynomial-time language classes; the verifier's certificate-length
  bound is unchanged and totality on every certificate is preserved.
- `writable_p_eq_np_iff`, `writable_p_eq_np_iff_cnf`,
  `writable_separation_iff_cnf_trials` and `writable_cook_levin`:
  transport of the existing formal P versus NP criteria and NP-completeness.
- `writable_linear_clock_implies_p_eq_np`: if there exists such a machine
  deciding the concrete encoded CNF language at the exact clock 2n+10,
  with n the binary input length, then P=NP.

The last theorem is conditional. Neither polynomial simulation nor
class equivalence proves an exact linear SAT clock. The model includes
at least two distinct writable tapes and a fixed alphabet; no claim
about exact clock invariance across machine conventions is made.

Regression: `lake env lean -DwarningAsError=true --run tests/WritableSimulation.lean`.
The suite exercises 2,592 loaded source/stack comparisons (2, 3, 4, 8,
16 and 32 tapes), 36 charged sweep comparisons, 324 reverse-embedding
comparisons, and an equal six-bit pair at 14 source queries plus 29
preload queries. The source rewrites the loaded words and visits the
negative blank; tested accept, reject and timeout results match.
