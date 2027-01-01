# Degree-three simulation of numbered resolution without expanded rows

The preceding compiler in [BOOLEAN_PC_RESOLUTION_COMPILE.md](BOOLEAN_PC_RESOLUTION_COMPILE.md)
allocates a new chain per explicitly written resolvent. Reusing a resolution
row can inflate multiplicities even when its literal set stays small.
This round removes that dependency from the **structural proof-size bound**.

## A proof of normalization, not an assumption

For Boolean quotient polynomials over F₂, write A(u,s)=u+us.
The following identities are implemented as actual additions and
multiplications by variables in the degree-three calculus.

- A named conjunction v=us absorbs its multiplier: from
  g=v+us, derive g+gs=A(v,s).
- An absorbed factor survives a further conjunction: for v=ut,
  g+A(u,s)t+gs=A(v,s).
- If E=Ev and E=Es, and t=vs, add
  A(E,s)+A(E,v)s+E(t+vs)=A(E,t).
- Mutual absorption E=EC and C=CE yields E+C=0.

Every multiplication stays within degree three. The local identities
are checked for all assignments, and the derivations are then composed
inductively. A separately defined literal wire can be substituted using
its derived linear equality. In particular, **clause_set_equal_transport**
proves equality for independently allocated clause-falsity circuits
whenever the clauses have identical literal membership. This covers
repetitions, reorderings, opposite signs, and empty clauses.

## Canonical rows and numbered input

For an original variable bound n, **canonicalClause** filters the
fixed list of the two signs of each of the n variables. Lean proves
literal membership preservation, idempotence, preservation of emptiness,
and both the 2n width bound and the original input-width bound.
Validity of regular resolution and the canonical result commute with
normalization (canonical_valid, canonical_resolve_commutes).
**canonical_run_exact** handles the same numbered steps, including
rejection of invalid references and invalid pivots.

In **compileNormalized**, each inference allocates the two pivot gates,
two stripped clause chains, the raw result chain, and a separately
named canonical result chain. Only the last chain is visible to later
instructions. With canonical parents:

- each stripped parent contains at most 2n literals;
- the raw temporary result contains at most 4n;
- the canonical result contains at most 2n.

The subsequent gate cost is at most 6+20n per instruction. The
initial gate count is at most (1+4n)|F|, where |F| counts
original clauses. **compile_normalized_gate_bound** proves

G ≤ (1+4n)|F|+(6+20n)S

for S numbered resolution instructions, regardless of the sizes of
the expanded raw resolution rows. **compile_normalized_valid** proves
fresh ordered gate definitions and correct recorded wire bounds.

## Full refutation and resource bounds

The original CNF remains an input premise. No normalized clause is
assumed as an extra premise: its reduced clause polynomial is equivalent
to the corresponding original input polynomial, and its gate chain
has a derived zero output. **compile_normalized_refutation** transports
each local resolution result to its canonical wire, and an empty
derived clause yields a contradiction. The definitions form a
conservative extension, so the augmented CNF preserves satisfiability.

**compile_normalized_export** obtains an actual accepted numbered
degree-three polynomial-calculus proof for this augmented CNF.
**normalized_encoded_simulation** takes N to be the length of the
existing unary-index CNF encoding and proves the final ambient bound

m ≤ N+(1+4N)N+(6+20N)S.

**normalized_proof_word_dimension** replaces S by the length of the
actual decoded unary-numbered proof word. Writing B=(m+1)³ and
T=(B+1)(B+3), the exported proof has at most T instructions,
BT stored monomial occurrences, and at most
((m+1)B+1)T bits in the explicit row encoding. The augmented CNF
itself satisfies (2m+4)(literalCount(F)+12G)+|F|+4G
as established by compiled_cnf_code_bound.

These are structural bounds for a **supplied resolution refutation**.
They do not guarantee that an arbitrary unsatisfiable formula has a
short resolution refutation. They do not prove a polynomial-time
SAT algorithm, a polynomial-time proof search procedure, or P vs NP.

## Verification

The new regression contains a kernel-checked equality of independently
allocated clauses with both polarities, repeated and reordered literals,
and a kernel-checked complete normalized resolution refutation with
repeated pivots. It checks 32 canonical wire models, 1,728 valid/invalid
one-step projections, 192 local gate bounds, and multi-step propagation.
The repeated-pivot compiler uses 29 gates and 31 total coordinates;
the empty-clause case also exports and checks a numbered proof.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/BooleanPCResolutionCanonical.lean
~~~
