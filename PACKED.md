# Packed certificates: data and fuel without losing blank-tape semantics

[Lean formalization](PvsNP/Packed.lean) · [Previous clock construction](FUEL.md) · [Source methodology](GLN.md)

The earlier same-state wrapper used each available certificate bit as one clock tick. It rejected when the physical tape ran out, even if the source would accept after reading its first blank. That prevents faithful simulation of some forward-reading verifiers.

Here we construct a new machine using exactly three copies of the source state set. It retains the original alphabet, two read-only tapes, one work tape, and transition cost model. No unrestricted integer arithmetic or extra tape is assumed.

## Encoding

| Physical sequence | Meaning |
| --- | --- |
| `00` | source bit 0 |
| `01` | source bit 1 |
| `1` at the beginning of a pair | end of source data |
| any subsequent bit | one transition of blank-source fuel |

For example, source certificate `[1,0]` and three extra fuel bits are encoded as `01 00 1 000`. The data decoder returns `[1,0]`, and the word provides five source transitions. A final incomplete pair supplies neither data nor a source transition. Physical padding bits after the marker cannot corrupt the decoded data.

The three phases are:

1. **Ready:** read the first bit of the next pair, leaving the input and work heads stationary and preserving the current work symbol.
2. **Bit:** supply the second bit to the source transition table, preserving its write and the movements of the input and work heads.
3. **Blank:** supply a virtual blank to the source transition table on every remaining physical bit.

Each nonhalting wrapper transition moves its physical certificate head right. When the physical certificate is exhausted, the wrapper rejects. A source that moves its certificate head only right is simulated faithfully, including all subsequent blank reads. The wrapper is total even for a source whose certificate head is unrestricted, but in that case it is not generally a faithful simulation.

## Formal results

- `packed_eval`: on every physical word z, not just canonical encodings, the wrapper at budget |z|+1 returns the source's answer on `payload z` at budget `fuel z`, or false if the source exhausts its budget. This proves correctness for truncated words as well as valid words.
- `packed_total`: for **every** source table, the wrapper halts within |x|+|z|+1 transitions on every pair x,z. The sharper |z|+1 bound is proved in `packed_run_total`.
- `payload_pack`, `fuel_pack`, `length_pack`: encoding a word w with n padding bits produces exact original data, |w|+n source transitions and a physical length of 2|w|+1+n.
- `transport_accepts` and `extract_acceptance`: every bounded accepting forward-source execution can be reproduced, and every accepting arbitrary physical word yields an actual bounded accepting source execution. Both directions are proven in the original machine model.
- `transport_verifier`: globally sound, forward-certificate polynomial verifiers can be transported to a linear verification clock relative to the combined input and expanded certificate length.
- `packed_separator_iff`: for any fixed source and polynomial certificate bound, the finite obstruction test succeeds at all decider levels exactly when the packed verifier's language is outside P. Totality is supplied constructively and the finite test is monotone in its horizon.

## Polynomial accounting

For original certificate size bound b(n)=c_b(n+1)^k_b and original time bound p(n)=c_p(n+1)^k_p, the certificate is enlarged to at most

```
(2*c_b + 1 + c_p*(c_b+1)^k_p) * (n+1)^(k_b+(k_b+1)*k_p)
```

The inequality is established by `packedSize_le`. Every source acceptance using |w|≤b(|x|) and p(|x|+|w|) transitions is therefore reproducible by the wrapper with a polynomial-sized certificate and a linear clock in its actual input-plus-certificate size.

There is a significant soundness condition: **any** finite accepting source computation, regardless of certificate length, must imply membership of the target language. The project's general `Verifies` definition only restricts acceptance for certificates within its prescribed bound. Enlarging that bound without checking this hypothesis could accidentally add new language members. `GlobalSound` makes the stronger condition explicit; the theorem does not silently assume it.

## Scope and next steps

This is a cost-preserving transport of a broader, precisely specified subclass of verifiers. It is not a proof that every NP verifier has a forward certificate head, nor is it a polynomial-time deterministic SAT algorithm. The expanded certificate contains a clock, not a method for discovering a witness.

The remaining technical challenge is to preserve the original certificate-head accesses (including stays and backwards moves) without sacrificing totality or polynomial resources. An independent route is to specify a standard CNF verifier and prove its correspondence to this concrete machine model.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/Packed.lean
lake env lean -DwarningAsError=true Audit.lean
```

Seven executable checks illustrate acceptance after the blank marker, rejection when physical fuel is insufficient, and exact decoding and fuel accounting. No gln modules are imported or compiled.
