# A complete resolution certificate verifier with an actual machine clock

The previous [local-machine result](RESOLUTION_MACHINE.md) verified
one normalized resolution inference at polynomial transition cost.
This round completes the whole proof-checking relation, including
the real original CNF input word. All machine theorems refer to the
original deterministic finite-control machine with two read-only
binary heads and one binary-plus-blank work tape. The open problem
P versus NP is **not** resolved.

## 1. The explicit rectangular certificate

[ResolutionTraceLayout](PvsNP/ResolutionTraceLayout.lean) uses three
unary-delimited header fields q, m, d, indicating a padding bound,
the number of original clauses, and resolution steps. All dimensions
are read from the actual certificate word, with q at least the input
length and at least m+d. The payload contains:

- m*q literal slots of q+2 bits each. A slot has an active flag, a
  sign bit and q bits whose leading-one count gives the variable
  index. Inactive slots are skipped. Original order, duplicates
  and empty clauses are preserved.
- m+d normalized Boolean rows, each of 2(q+1) bits. Each variable
  index has a positive and a negative presence bit.
- d records of three q-bit fields containing the pivot and the
  two parent indices, interpreted by leading-one counts.

The checker validates all delimiters, dimensions and total word
length. It reconstructs the original formula code from the slots,
**compares it bit for bit to the actual input**, checks its first m
rows and then validates all d derived rows against earlier parents.
It rejects future references, wrong pivot signs and incorrect child
rows. Finally, some row must be empty.

[ResolutionTraceSemantics](PvsNP/ResolutionTraceSemantics.lean)
proves the equivalence of a static checked database and the complete
normalized sequential resolution run. Initial and derived checks
are proved against the actual row semantics. Therefore every
accepted pair of input and certificate words is an unsatisfiable
canonical CNF.

The rectangular representation is intentional: no input-dependent
clause size or mutable database is granted as a free machine cell.
The certificate is more verbose than the succinct numbered trace,
but its output size is polynomial relative to the original trace,
as proved below.

## 2. The entire validator runs at a polynomial transition clock

[ResolutionTraceBuild](PvsNP/ResolutionTraceBuild.lean) constructs
the whole checker from the proved finite-register word-program
combinators:

- actual unary field parsing and bounded slicing;
- reconstruction of literal and clause codes;
- bitwise equality of input and reconstructed formula;
- bounded per-variable, per-clause and per-step checks;
- the previously verified masked resolution operations;
- checking for an empty row.

All range bounds are obtained from real unary input fields or
computed by word-register arithmetic. The theorem `trace_builder`
is a Build/Flag proof for both arbitrary binary input words. The
checked program is compiled through the earlier charged two-input
loader, fixed state table and physical binary work-tape sweep.
Consequently `machine` proves the existence of one fixed original
machine and one fixed polynomial Bound that decide the entire
trace checker **on every pair of binary words**, successful or not.
This is a transition bound, not a named function disconnected from
machine execution.

The original-machine finite table is given by the verified compiler
existence theorem. The executable reference checker and certificate
generator are provided; the final table has not been extracted and
printed as a standalone runnable machine.

## 3. Completeness, and malformed words

[ResolutionTraceEncode](PvsNP/ResolutionTraceEncode.lean) constructs
literal slots, rows and proof records. Fixed block extraction,
payload lengths, original formula reconstruction, normalized DB
decoding and step decoding are all proved exact.
[ResolutionTraceComplete](PvsNP/ResolutionTraceComplete.lean)
chooses q as the maximum of the concrete input length, total row
count and largest proof field. Every valid numbered refutation is
converted to an accepted padded proof. The executable generator
`generateTrace` uses the earlier complete elimination generator,
and returns an accepted word exactly when the formula is UNSAT.
There is no general time or size bound on finding a refutation.

An NP verifier for the complement of SAT must also accept malformed
input words, because those words are outside LanguageOfCNF.
[ResolutionTraceMachine](PvsNP/ResolutionTraceMachine.lean) handles this
without a free syntax oracle. It first executes the previously
verified five-state linear syntax machine. A syntax rejection becomes
acceptance; on syntax success, the work tape is proved blank and
the input head is at the right blank. The combined machine rewinds
to zero and runs the actual trace verifier. The first computation
and rewind cost at most 2N+2 transitions for N input bits before
the second computation; certificate-head position is preserved.

The main theorem `machine_certificate_relation` is now

    exists m p, Total m p AND
      forall x, not LanguageOfCNF x <->
        exists w, m.eval x w (p.atSize (|x|+|w|)) = some true.

Here p is a polynomial transition clock for the **entire** actual
machine, including input syntax, certificate reading and proof
checking. All input and certificate words are covered.
The certificate quantifier is unrestricted in length; the theorem
does not assert membership in NP without the missing polynomial
certificate-length bound.

## 4. Precisely what is left open

[ResolutionTraceBounds](PvsNP/ResolutionTraceBounds.lean) proves that
conversion of a valid numbered resolution proof of unary length W,
and original CNF word length N, chooses q <= 2N+W. The padded word
has length at most

    traceCap(q) = 2q+3 + (q+2)q² + 2(q+1)q + 3q².

Thus a polynomial-sized numbered resolution proof would yield a
polynomial-sized certificate accepted by the full original machine.
The conditional theorem `complement_inNP_of_numbered_short` takes
a uniform polynomial length bound for numbered resolution proofs of
all unsatisfiable formulas and concludes membership of the concrete
SAT complement in NP. It does not assume that bound is true.
General resolution is known to have hard proof-size families; the
present project has not established an unrestricted short-proof
theorem or P=NP. Even a polynomial certificate-size theorem for
another proof system is not automatically a polynomial deterministic
proof search algorithm.

## Regression

Run `lake env lean -DwarningAsError=true --run tests/ResolutionTrace.lean`.

- 1,023 arbitrary binary inputs through length 9 and 3,069 actual
  combined-machine simulations, with a concrete probe machine in
  the rear phase, exercise the syntax/rewind/handoff semantics.
- 50 random bounded small formulas: 22 SAT, 28 UNSAT. The executable
  generator and complete checker agree with explicit truth-table
  answers. The 28 generated rectangular proofs contain 30,483 bits
  total and satisfy the proved polynomial conversion bound.
- Wide-conflict cases n=0,1,2,3,4 verify, with 12, 352, 2,134, 7,704,
  21,136 padded proof bits respectively.
- Changed initial or derived rows, future references, different
  input formulas, appended bits and truncated proof words reject.

The executable checker and the general machine-relation proofs
are separate validation layers. The probe tests do not claim to
execute the existentially compiled full final transition table.

The next research question is proof size, proof construction and
more general proof systems, rather than merely assigning an abstract
cost to a Lean predicate.
