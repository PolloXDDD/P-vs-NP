# Binary dictionary queries

This test problem distinguishes the effect of a certificate from the effect of allowing more time in the project's three-tape model. It has an explicit ten-state verifier. For every string, including those outside the encoding format, we use the deterministic semantics of [`scan`](PvsNP/Lookup/Verifier.lean) with existential quantification over certificates.

## Encoding

Every record starts with `10` and each record bit b is written as `0b`. After the records, write `11` followed by the query in reverse order, without duplicating its bits. For example, for records `0` and `10` and query `10`, the input is

```text
10 00 | 10 01 00 | 11 01
```

Bars and spaces only indicate grouping. The certificate `01` selects the second record. The verifier pushes selected bits onto a stack and pops them in reverse order while reading the query. Acceptance requires that the stack and input end simultaneously.

- [`run_scan` and `eval_scan`](PvsNP/Lookup/Verifier.lean) relate machine execution and the parser for every input and certificate. An answer is obtained in at most n+1 table queries, independently of certificate length.
- [`scan_take` and `in_np`](PvsNP/Lookup/Verifier.lean) show that n certificate bits suffice and that the language belongs to NP in the defined model.
- [`membership`](PvsNP/Lookup/Dictionary.lean) proves that on every encoded input, acceptance corresponds to membership of the queried word in the record list. It includes repeated records, empty records, and the empty list.

This task permits investigation of a concrete time bound. A result about n+1 steps does not determine what happens for all polynomials.

## Lower bound for every transition table

[Lean result](PvsNP/Lookup/LowerBound.lean) · [Input family](PvsNP/Lookup/Family.lean) · [Locality](PvsNP/Locality.lean) · [Views](PvsNP/Observations.lean)

Let a deterministic machine have q states. For **each** k ≥ 10 satisfying 4q ≤ 2^k, there is a dictionary and query of total length

$$n=(2k+4)2^k+k+3$$

on which the machine without a certificate either answers incorrectly or fails to halt within

$$n+\lfloor 2^k/16\rfloor$$

transitions. With k = 10, this covers every decider of at most 256 states on some input of 24,589 bits with a budget of 24,653 steps. The input may depend on the decider. The verifier always answers in at most 24,590 steps, and acceptance of the language quantifies over certificates.

### Proof

1. For each k-bit key there is one record containing a presence bit and the key. The query is the word beginning with one followed by the key. The 2^(2^k) presence vectors generate dictionaries of equal length t = (2k+4)2^k, distinguishable by queries of k+3 bits.
2. The input head begins at position zero. In the first t transitions it can read only positions less than t. If r steps remain, at most a radius-r window around each head matters. The certificate tape stays blank. This allows moves in both directions and writes anywhere on the work tape.
3. A view includes a possible halting result or the state, input head position, and two windows. The absolute work-head position is eliminated by translation symmetry. There are at most 2 + q(2t+1)3^(4r+2) views. Two equal-length prefixes with the same view give the same answer for **every** common suffix with r steps remaining.
4. If all queries are answered correctly, the map from presence vectors to views must be injective. [`Covers.cost`](PvsNP/Lookup/LowerBound.lean) obtains 2^k ≤ q+2k+8r+9. Substituting r = k+3+⌊2^k/16⌋ contradicts this inequality under the stated hypotheses.

The construction adapts the step of [`SiegelPigeonhole.lean` in gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/MumfordTate/TateForms/Heights/AuxiliaryFunction/SiegelPigeonhole.lean#L10-L33) that assigns a bounded observation to each subset. Here the observations are discrete, and we prove that their equality preserves future answers. No number-theoretic result needs to be assumed.

**Scope.** [`no_constant_overhead`](PvsNP/Lookup/LowerBound.lean) rules out every budget n+c with constant c. The result depends on the model's alphabet and time unit. It does not rule out 2n or n² and is not a separation of P and NP.
