# Boolean constraints for finite computation tableaux

[Clause primitives](PvsNP/Clauses.lean) · [Snapshot rows](PvsNP/RowCNF.lean) · [Read-only tapes and certificates](PvsNP/TapeCNF.lean) · [Finite execution windows](WINDOW.md)

We translate the finite domains of the bounded computation into genuine CNF variables and clauses. No transition oracle or unbounded-arity truth table is introduced.

## Reusable constraints

An exactly-one block for n Boolean variables consists of one positive clause containing all n choices and n² two-literal clauses, one for each ordered pair. A diagonal clause is tautological; an off-diagonal clause prohibits simultaneous selection. The construction works for n=0 as well: the positive clause is then empty so there is no selected value.

- `oneHot_correct`: the formula holds exactly when there is a selected finite index whose bit is true and every other bit false.
- `selected_unique`: the selected index is unique.
- `oneHot_clauses` and `oneHot_literals`: exact sizes n²+1 and n+2n².
- `forbid_correct`, `implies_correct`, `impliesAll_correct`: forbid a guard conjunction or conditionally require one or more output literals.
- `copy_correct`: conditional equality of two Boolean variables, in both directions.
- `guardFormula_correct`: a CNF conditioned on a guard is satisfied exactly when satisfaction of the guard implies satisfaction of the original CNF. This adds the guard length to each clause and preserves the clause count; both statements are proved.

These constructors directly produce lists of literals and clauses and their theorems use the original `Model` semantics.

## Snapshot representation

For q control states and W=2B+1 tape positions, a snapshot uses contiguous, disjoint blocks:

| Field | Boolean variables |
| --- | ---: |
| Control state | q |
| Input, certificate, and work head | 3W |
| Work tape symbols | 3W |
| Running / rejected / accepted status | 3 |
| Total | q+6W+3 |

Each 3-value symbol or status is represented by true selection of exactly one of three bits. The variable index map is proved injective and contained in its allocated interval. Time rows use consecutive intervals and cannot share a variable.

The executable constraint `rowFormula` has exact clause count q²+3W²+10W+14, and exact literal count q+2q²+6W²+24W+21. Lean proves both formulas, not just an asymptotic estimate.

`row_correct` proves that satisfying the row CNF is equivalent to encoding some real finite snapshot; `matches_unique` proves there is exactly one such represented snapshot. `encode_matches` and `table_matches` show that any prescribed sequence of finite snapshots can be represented by one common assignment to the disjoint time rows. The assignment witnesses use classical choice for semantic existence; the formula constructors are executable. Choice is not used as an algorithm to find a model.

## Read-only tapes and variable certificate lengths

Each read-only tape has W symbol blocks of three bits, all valid one-hot fields. This uses 3W variables and exactly 10W validity clauses. The input row may be fixed by one unit clause per cell.

The certificate is not an arbitrary three-valued tape. For a chosen length ell, every cell with signed position 0 ≤ i < ell must contain a bit, and every other cell must be blank. `lengthFormula` asserts this with one unit clause per cell. `exact_length_iff` proves that, for ell ≤ B+1, a well-shaped row is exactly the restriction of a genuine Boolean list of length ell.

For a bound cap, the `boundedLength` formula uses one-hot selection of one length in 0..cap, with each length shape guarded by its selection bit. Its length is exactly

```
(cap+1)^2 + 1 + (cap+1)*W
```

clauses. It does not enumerate the 2^cap possible assignments. `boundedLength_correct` proves equivalence to selecting a length and satisfying its shape, and `boundedLength_exists` reconstructs a genuine certificate of length at most cap from every satisfying assignment, provided cap≤B+1. This matches the preceding theorem that a horizon T needs no more than T+1 unknown certificate bits.

The `encodeTape` assignment witness represents any actual tape in its own interval and preserves all bits outside that interval. `table_prefix` likewise preserves the prefix reserved for input, certificate and length selection when assigning snapshot variables.

## Scope

The subsequent [transition and trace construction](TRANSITIONS.md) now completes the local tick-to-CNF step and gives exact polynomial bounds for a full trace with prescribed read-only tape assignments.

This establishes exact validity and representation of all tableau fields, plus tools for conditioned updates. It does not yet impose the machine's transition rule between time rows. The next step is to enumerate polynomially many combinations of state, head positions and currently read symbols, emit guarded instructions and copy all untouched cells. The full trace will then combine these transitions with the initial row and the final acceptance condition. A proof that arbitrary bounded computation has a polynomial-size CNF must count the resulting clauses, not merely the row variables.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/Clauses.lean
lake env lean -DwarningAsError=true PvsNP/RowCNF.lean
lake env lean -DwarningAsError=true PvsNP/TapeCNF.lean
lake env lean -DwarningAsError=true Audit.lean
```

Six executable checks confirm a concrete row's width, exact clause and literal counts, and work/status encoding. All proofs use bundled Lean libraries and the project's prior verified definitions.
