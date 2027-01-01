# Resolution width barriers and parity certificates

This round formalizes a classical local-to-global argument for Tseitin contradictions
against the project's **actual numbered resolution checker**, then implements an
alternative algebraic certificate checked directly against ordinary CNF clauses.
It is an obstruction to a restricted proof system and not a resolution of P vs NP.

## From local constraints to a global width obstruction

In `ResolutionWidth.lean`, a support is a list of local constraints that semantically
entails a clause. If two clauses are resolvable, the concatenation of their supports
entails the resolvent. Every offered support can be shrunk to a deletion-minimal
support; its minimality implies that it has no duplicate vertices. This is an
existence argument, not an efficient support-finding algorithm.

Suppose all original clauses have supports of size at most k, but the empty
clause has no such support. `run_middle` proves that every accepted numbered
refutation has a clause with a critical support S satisfying

    k < |S| ≤ 2k.

The proof follows the actual appended database, so it applies to shared DAG
proofs as well as tree-like proofs. If a variable can repair an exposed
vertex of a critical support while preserving the remaining equations, it
must occur in the clause. Otherwise a falsifying assignment for the clause
and all remaining equations can be repaired, contradicting entailment.
Distinct repair variables imply a lower bound on distinct variable width,
even when the raw resolution checker retains duplicate literals.

## Tseitin graphs and an explicit grid family

`ResolutionTseitin.lean` builds ordinary CNF from incident-edge parity equations.
Two different vertices are the endpoints of each independently indexed edge.
Flipping a crossing edge of S changes precisely the constraint of its endpoint
inside S. For a connected graph, recursion on proper vertex subsets proves that
every proper subset of parity equations is satisfiable, for **arbitrary** charges.
XORing all equations cancels each edge twice; an odd total charge is inconsistent.

For any accepted refutation and 1 ≤ k with 2k < |V|,
`graph_refutation_width` produces a derived clause whose distinct variable
width is at least the crossing-edge count of a critical S with k < |S| ≤ 2k.

`ResolutionGrid.lean` and `ResolutionGridBounds.lean` instantiate the theorem on
a square n by n grid, with one odd charge at vertex zero. The grid is connected;
its edge identifiers are unique, each vertex has degree at most four, each
initial clause has at most four literals, and there are at most 16n² clauses.
There are exactly 2n(n−1) edge variables. A balanced vertex set has at least
n/4 crossing edges: a mixed row or column yields one distinct crossing edge.
With k = floor(n²/3), every accepted ordinary resolution refutation for n ≥ 2
contains a clause of distinct variable width w satisfying n ≤ 4w.

In particular, `square_cap_failure` applies to the executable width-capped
checker from earlier rounds: for n > 4 cap and n ≥ 2 it rejects **every**
numbered proof, even though unrestricted resolution is complete. This is an
unbounded width requirement, **not** a lower bound on the number of resolution
steps, general proof size, or arbitrary SAT runtime. The independently
established size-width tradeoff is not formalized in this round.

The grid endpoint enumeration has an array-backed version `fastGraph`;
`fast_graph_exact` proves equality for all n with the original list-based graph.
`fast_claims_exact` similarly verifies the fast claim construction.

## An algebraic certificate that bypasses the width obstruction

`ResolutionParityCertificate.lean` defines another executable checker,
`ParityCert.verify m f rs`, for an arbitrary ordinary CNF f:

1. Each claim specifies a variable list and a Boolean right-hand side.
   Its effective scope is the canonical subset of indices below m.
2. The checker requires at most four variables in each effective scope.
   It enumerates the local violating assignments and requires every corresponding
   blocking clause to occur in f. Thus parity equations are justified by the
   input rather than assumed; there are at most 16 local clause membership
   checks per accepted scope.
3. The checker verifies an even number of occurrences of each variable in the
   selected equations and an odd XOR of their right-hand sides.
4. `ParityCert.sound` proves that acceptance implies UNSAT for **every** f,
   without restricting f to grid instances.

For every positive n, `square_verified` proves the checker accepts the grid
with exactly n² claims and at most 4n² stored variable-index slots.
Consequently this certificate family has polynomial representation size:
even writing each variable identifier in unary uses polynomially many bits.
The algebraic proof takes one XOR of the equations, without materializing any
large ordinary resolution clause. The current checker is an executable Lean
function with a finite local check bound; a new explicit transition-machine
cost proof and a general polynomial proof-finding algorithm are not supplied.
The overall project still does not establish P = NP, P ≠ NP or NP = coNP.

The argument is in the classical line of Tseitin width lower bounds and
Ben-Sasson and Wigderson, *Short Proofs Are Narrow—Resolution Made Simple*,
JACM 48(2), 2001 ([authors' technical report](https://eccc.weizmann.ac.il/report/1999/022/)).
The contribution here is the verified integration with this repository's
numbered proof format, concrete grid construction, and alternate checker,
not a claim that the classical width argument is new mathematics.

## Reproduce

    lake build
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run tests/ResolutionWidth.lean

The regression enumerates every vertex subset for grids of side 1, 2, and 3,
checks actual numbered refutations on sides 1 and 2, tests parity certificates
up to side 32, rejects altered certificates, and checks a non-grid unit conflict.
