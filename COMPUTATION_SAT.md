# Bounded machine computation to SAT: exact semantics and polynomial output size

[Executable compiler](PvsNP/ComputeCNF.lean) · [Polynomial majorants](PvsNP/PolyBounds.lean) · [Transition encoding](TRANSITIONS.md) · [Concrete SAT language](CNF_TRANSPORT.md)

This checkpoint integrates the representation and transition theorems into a single executable CNF compiler for the original machine model. It establishes the semantic correspondence and polynomial output-size parts of a Cook–Levin-style reduction. It does **not** resolve P vs NP.

## 1. The complete compiler

Given an arbitrary machine M, input x, certificate length bound b, and actual transition horizon T, use B=T and cap=min(b,T+1). The window theorem shows that truncating the certificate to cap cannot change acceptance.

Let W=2T+1. The generated CNF allocates the following disjoint blocks of variables:

1. The fixed input tape, starting at 0.
2. The unknown certificate tape, starting at 3W.
3. A one-hot certificate length selector for 0 through cap, starting at 6W.
4. The T+1 finite snapshot rows, starting at 6W+cap+1.

The formula is a conjunction of actual clauses for tape validity, fixing the input, enforcing a genuine certificate within the bound, valid snapshot rows, exact local transitions, the initial row, and the accepting final row.

No search over all possible certificate strings or complete tape contents is part of the compiler.

## 2. Exact bounded acceptance

The main theorem is, in the original definitions:

```lean
theorem compile_correct (m : Machine) (x : Bits) (b T : Nat) :
    Satisfiable (compile m x b T) ↔
      ∃ w : Bits, w.length ≤ b ∧ m.eval x w T = some true
```

Soundness extracts a genuine Boolean certificate from every satisfying assignment, decodes each finite row, and applies the exact trace theorem to show that the original machine accepts.

Completeness starts from an actually accepting computation, truncates the certificate if necessary, supplies its tape assignment, and extends this assignment to all valid time rows. The proof uses disjointness of variable blocks to preserve input, certificate and length selector values. The compiler is executable; semantic existence of a satisfying assignment is not confused with computing an accepting witness.

The correspondence also holds for T=0 or b=0. An exhausted step budget is not mistaken for acceptance.

## 3. Polynomial size

Write D=q+6W+3 for the row width and K=2+27qW³ for the number of local cases, where q is M's number of control states. The trace bounds are

```
Ctrace = (T+1)*(q²+3W²+10W+14) + T*K*2D + D+1
Ltrace = (T+1)*(q+2q²+6W²+24W+21) + T*10*K*2D + D+1
```

After including the input and certificate, Lean proves the complete formula has at most C clauses and L literal occurrences, with

```
C = 21W + (T+2)² + 1 + (T+2)W + Ctrace
L = 43W + (T+2) + 2(T+2)² + (T+2)(2W) + Ltrace
```

We used cap≤T+1, so these bounds do not depend on how large b is. They are polynomials in T for fixed M (indeed O(T^5) for T≥1). They count the complete CNF including all validity, guard, frame and certificate constraints.

The previously verified dense CNF encoding converts this formula to a bit string in our exact SAT language. Its bit length is at most

```
(2L+4)*L + C
```

and the concrete eleven-state verifier recognizes its satisfiability. The proof `code_correct` is the resulting end-to-end semantic correspondence; `code_size_bound` is the bit-length bound.

## 4. Every language in the project's NP

Given a verifier M with clock p and certificate bound b in the original `Verifies` definition, choose

```
T(x) = p(|x| + b(|x|)).
```

The theorem `uniform_acceptance` proves that this common horizon is exact for all allowed certificates. Completeness uses clock monotonicity; soundness uses the original verifier's totality so that accepting after its own prescribed clock cannot introduce a false positive.

`verifierCode_correct` then gives

```
LanguageOfCNF (verifierCode M p b x) ↔ L x.
```

The `PolyBounds` module proves closure of the original bounds c(n+1)^k under addition, multiplication and composition. It proves the explicit expression for the compiler's bit-size upper bound has a majorant of exactly that form. This establishes `verifierCode_size`: for some Bound d, the output length is at most d(|x|).

Finally `every_np_size_reduction` proves:

> For every language L in the project's NP, there is a specified executable map `verifierCode M p b` to the concrete SAT language that preserves membership for every input and has a polynomial output-length bound.

The existential witnesses are the original verifier and its bounds, not a postulated SAT solver.

## 5. What remains open

**Subsequent progress.** The [polynomial printer](SAT_TIME.md) and [composition theorem](REDUCTIONS.md) complete both time obligations for this exact map. The [Cook–Levin theorem](PvsNP/CookLevin.lean) proves NP-completeness in the project. The paragraphs below record the state at the original compiler checkpoint.

The source-to-target map is explicit and builds a polynomial number of local constraints. In a conventional implementation it is a polynomial-size tableau construction with straightforward polynomial-time list operations. The current formal theorem proves **semantic correctness and output size**, not a transition-count bound for a machine implementing the compiler on a binary input tape. That cost-preserving implementation theorem, and the closure of this exact machine model under the resulting reductions, remain to be formalized before claiming a fully internal Cook–Levin polynomial-time reduction theorem.

Even a completed Cook–Levin theorem would prove NP-completeness of SAT, not P=NP or P≠NP. The unresolved decision problem is to construct a deterministic polynomial-time SAT decider, or to prove our finite obstruction test succeeds at every resource level. The new compiler does not perform deterministic witness discovery.

The study of gln inspired the method of exact transports and finite constraints. The gln repository was not compiled or imported, and none of its mathematical claims are assumed in this proof.

## Verification

```sh
lake build
lake env lean -DwarningAsError=true PvsNP/ComputeCNF.lean
lake env lean -DwarningAsError=true PvsNP/PolyBounds.lean
lake env lean -DwarningAsError=true Audit.lean
```

Five executable end-to-end checks evaluate the generated CNF on assignments constructed from a known trace: accepting certificate, falsifying certificate, missing certificate, certificate bound violation, and zero time horizon. These are independent of the general soundness and completeness proofs.
