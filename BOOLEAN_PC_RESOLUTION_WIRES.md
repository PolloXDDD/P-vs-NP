# Local resolution using defined clause-falsity wires

This round develops local resolution inside the conservative
gate-extension framework. It proves that a resolution inference
between independently named clause chains has a degree-three
polynomial-calculus derivation. It does not assume that
semantically equivalent circuits can be equated for free, and
does not yet convert an entire resolution DAG.

## Local regular resolution

For pivot x, let A and B be the falsity values of the stripped
positive and negative parent clauses. Their falsity values P,N
and the resolvent falsity R are

    P=(1+x)A,    N=xB,    R=AB.

[BooleanPCResolutionWires](PvsNP/BooleanPCResolutionWires.lean)
proves the actual local derivation from three gate equations and
previously derived P=0,N=0: add the two parent bit equations to
obtain (1+x)A=0 and xB=0, multiply by B and A respectively, add
to obtain AB=0, then use the resolvent equation. Every product
has degree at most three. The identities are verified in the
F2 square-free quotient, including possible wire aliases.

## Naming an arbitrary clause

[BooleanPCClauseWires](PvsNP/BooleanPCClauseWires.lean) builds a
fresh ordered circuit for an arbitrary list of literals: start
with a true accumulator, then introduce one literal-falsity gate
and one conjunction gate per occurrence. A clause of length k
uses exactly 1+2k gates, and its output is at start+2k. The
gate model and circuit evaluation theorems identify this output
exactly with the clause's falsity value. Empty clauses, repeated
literals, complementary literals, and arbitrary occurrence order
are supported.

The semantics of regular resolution are established for those
same list-based clauses, not only duplicate-free sets.

## Derivation-level transport

The semantic identity alone is insufficient to use two copies
of a clause value in a degree-capped proof.
[BooleanPCWireTransport](PvsNP/BooleanPCWireTransport.lean) proves
the necessary polynomial identities:

- equal literal gates give an actual linear wire-equality
  derivation;
- if u=v and s=t, then u'=us and v'=vt imply u'=v';
- if u=A v and s=t, then u'=us and v'=vt imply u'=A v'.

The last implication is obtained by adding four derived rows:

    (u'+us) + (u+Av)s + (v'+vt)A + (s+t)Av = u'+Av'.

The products are explicitly admissible at degree three. This
is not a new inference axiom.

[BooleanPCClauseTransport](PvsNP/BooleanPCClauseTransport.lean)
iterates these local derivations. Independent complete circuits
for the same clause give equal named outputs. A suffix evaluated
from a prefix accumulator gives the product of that prefix and
the independently initialized suffix output. The theorem
`concat_independent_product` in
[BooleanPCResolutionNamed](PvsNP/BooleanPCResolutionNamed.lean)
then proves the product relationship for an independently named
concatenated clause and both independently named parts.

## Stripping the pivot, including repeated occurrences

[BooleanPCStripLocal](PvsNP/BooleanPCStripLocal.lean) gives two
local steps. If the first occurrence of a distinguished factor
A is removed, deriving u=v before the step becomes u'=Av.
For a repeated occurrence, the existing relation u=Av remains
u'=Av after the full chain multiplies by A again. The latter
uses Boolean idempotence and an explicit degree-three
derivation, not a free cancellation.

[BooleanPCClauseStrip](PvsNP/BooleanPCClauseStrip.lean) inducts
over the list of literals, maintaining this relation with a
Boolean flag specifying whether a pivot occurrence has been
seen. Every non-pivot literal advances both chains, and every
pivot occurrence advances only the full chain. The regularity
condition excludes the opposite sign of that pivot in the same
parent. A named unary pivot factor is finally inlined into the
actual parent gate equation.

The theorem `resolve_named_clauses` now applies to the existing
numbered resolution checker's regular inference. Each parent,
each stripped parent, and the resolvent may have a different
independently allocated clause circuit. The exact strip and
concat relations are **derived** at degree three. Given the
parent zero-bit derivations, the resolvent zero bit follows at
the same cap. This proves a local simulation even for repeated
pivots and tautological resolvents. It does not assume the
derived equality has already been supplied as an axiom.

## Connecting original clauses and allocating the extension

[BooleanPCClausePack](PvsNP/BooleanPCClausePack.lean) allocates
all independent clause circuits in one fresh ordered extension.
For a list f, the total gate count is exactly
`f.length + 2*literalCount f`. Its ordered well-formedness,
output bounds, original clause order and gate equation subset
properties are verified.

[BooleanPCClauseInput](PvsNP/BooleanPCClauseInput.lean) proves
that an admitted width-three original input clause gives a
derived zero equation for its named wire. It introduces the
relation between each accumulator and the normalized product of
the processed literals via a degree-three calculation. Only
these bounded-width original clauses are expanded. The output
of an empty clause is independently derivable as true, so a
proof of its falsity bit being zero gives a contradiction.

These are the local components needed for a complete
simulation of ordinary resolution refutations over width-three
inputs, with fresh conservative gate extensions. A global
conversion still needs to allocate all necessary auxiliary
chains across the numbered proof, preserve proof references and
bound the total gate count in the original proof description.
We have not claimed that arbitrary resolution proofs, extended
polynomial-calculus refutations or SAT instances have polynomial
size or time.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run tests/BooleanPCResolutionWires.lean
```

The regression includes 56 clause wire evaluations, 392
concatenation evaluations, 56 regular pivot identities, and a
kernel-checked local derivation with independently allocated
chains and repeated pivots. The actual degree-three numbered
checker accepts an exported 82-instruction contradiction for
the local wire pattern with explicit contradictory output
assertions.
