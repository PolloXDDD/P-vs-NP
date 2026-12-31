# From resolution certificates to actual machine transitions

[The previous round](RESOLUTION_DAG.md) verified a complete resolution
proof checker and generator, but its polynomial charge counted
structural list operations, not transitions of the original machine.
This round closes two concrete machine-level subproblems and gives
the word-program infrastructure for the entire checker.

## Canonical input words

[CNFDecode](PvsNP/CNFDecode.lean) is a total executable parser for
the existing unary-return CNF code. A literal consists of a true
marker, its sign, a unary index terminated by false, and the
identical unary index again. A false marker at a clause boundary
terminates the clause. The parser checks both indices and rejects
missing delimiters and unfinished clauses.

Lean proves `decode_formulaCode`, `decode_sound`, `decode_iff`,
and `decode_none_iff`: successful parsing reconstructs exactly
the original bits, every canonical encoding parses, and failure
means no formula has that encoding. Empty formulas, empty clauses,
duplicate literals and duplicate clauses are permitted.

[CNFSyntaxMachine](PvsNP/CNFSyntaxMachine.lean) implements the syntax
test with **five finite control states** on the original input,
certificate and work tapes. It ignores the certificate. The forward
unary sequence writes markers on the work tape; the reverse sequence
erases them. The marker interval and exact head locations are proved
for every transition. For every input x and certificate w,

    machine.eval x w (|x|+1)
      = some ((decodeFormula x).isSome).

The halting query is counted, and invalid words may reject earlier.
Thus `canonical_inP` is a genuinely machine-level linear-time
decision theorem about canonical syntax, **not** SAT decision.

[ResolutionLanguage](PvsNP/ResolutionLanguage.lean) combines the
parser with the earlier proof checker and generator. A malformed
word is already outside the SAT language and accepts with an empty
complement certificate; a canonical word requires a checked UNSAT
certificate. For all binary input words, existence of an accepted
certificate and successful executable generation are each equivalent
to not LanguageOfCNF. This establishes no uniform polynomial
certificate-size bound.

## Two-word source programs and charged loops

[Printer/TwoCompile](PvsNP/Printer/TwoCompile.lean) extends the
existing fixed-register word program interpreter to two independently
loaded input words. Both are read by the charged scan/rewind
preloader, into registers zero and one. The finite dispatch table
simulates every proved Runs derivation, including branching, loops
and cost weakening; the output register's first bit is the answer.
For a source computation charged T operations and total binary
input length N, a fixed original machine has exact successful
simulation at budget

    k * B * (2*B+2), where B = T+2N+5.

Here k is independent of both inputs. The polynomial transport
theorem `polyTwo` accounts for initialization and sweep using
the actual original-machine transition model.

[Printer/Iterate](PvsNP/Printer/Iterate.lean) adds a **stateful**
bounded loop, not merely independent range printing. A fixed
body receives the previous word and a unary countdown index.
With source body cost p, k iterations cost at most k(p+3)+1.
The generic Build theorem uses a proved invariant and a bounded
state length. It allocates no input-dependent registers.

[Printer/WordAccess](PvsNP/Printer/WordAccess.lean) builds indexed
bit reads, bounded universal/existential checks, prefix extraction
and equality of entire binary words using the real source
instructions. `Flag.twoMachine` transports any such proved
two-input Boolean builder to a concrete original machine and
polynomial transition clock.

[Printer/UnaryRead](PvsNP/Printer/UnaryRead.lean) builds the count of
the initial true bits, tests the delimiter, and drops the consumed
prefix. Every bounded prefix is checked via positional bit tests;
no unary integer is treated as a free machine register. It proves
equivalence with the total unary reader used by the parser.

## Fixed-width resolution rows

[ResolutionMask](PvsNP/ResolutionMask.lean) represents each clause
as one positive and one negative presence bit per variable.
For a bounded formula, a numbered resolution step agrees exactly
with the original literal-list step after encoding, including
invalid references and pivots. This extends to the entire run and
empty-clause check. Every row has a fixed width, regardless of
repeated literals. The new proof-word verifier retains the prior
unary header field for compatibility but does not use the old raw
clause-width cap; it verifies the same numbered resolution proof,
without constructing inflated raw clauses. Its soundness,
completeness and complement-certificate relation are proved
separately.

[ResolutionMaskWord](PvsNP/ResolutionMaskWord.lean) flattens rows
to interleaved positive/negative bits. Every bit read at offset
2*(width*row+variable)+signOffset is proved equivalent to the
corresponding clause presence bit. FlatStep validates parent
indices, pivot and signs and builds the same resolvent via Boolean
OR and pivot stripping, with an explicit success/failure tag.

[ResolutionMaskBuild](PvsNP/ResolutionMaskBuild.lean) constructs
this flat step in the actual finite-register word language:
unary arithmetic computes offsets, positional reads retrieve
bits, and the verified bounded range prints exactly the two
resolvent bits per variable. The generic `checked_step_builder`
theorem supplies a real fixed program and polynomial source cost
in any context with proved bounded fields and database encoding.

## A complete actual-machine local inference checker

[ResolutionLocalMachine](PvsNP/ResolutionLocalMachine.lean)
defines a pair of explicit binary input words:

1. Five unary-delimited fields: width, row count, pivot,
   positive index, negative index.
2. The rectangular encoded database followed by a claimed
   resolvent row.

The program rejects malformed headers, wrong total lengths,
invalid indices/signs and incorrect claimed rows. It recomputes
the entire row, compares it bit by bit, and checks equality.
Lean proves `local_machine`: one fixed original machine decides
this total Boolean function at a proved polynomial transition
clock for **every** pair of words. The theorem
`local_transition_exact` identifies acceptance exactly with a
valid masked resolution step appending the claimed row, for a
rectangular database and matching row width.

The source program is obtained constructively through the Build
proofs; the final finite transition table is given by the verified
simulation existence theorem, not printed as a concrete table.
The complete multi-step certificate checker still needs an
end-to-end word-program construction, including reading the
original formula into rows, interpreting the certificate fields,
and iterating the checked step. We have a verified stateful loop
and actual local-machine checker, not yet the full checker.
The conditional theorem `complement_inNP_of_builder` identifies
what is needed: a builder for the whole verifier **and** a
uniform polynomial bound on certificate length. Neither is
established by the local theorem.

## Regression

`lake env lean -DwarningAsError=true --run tests/ResolutionMachine.lean`

- All 4,095 binary words through length 11: 160 canonical,
  3,935 malformed. The executable parser and five-state original
  machine agree, with empty and nonempty certificates.
- 200 random formulas: 79 SAT, 121 UNSAT. Complement generator,
  ordinary and masked certificates agree; 204 emitted local rows
  pass the executable local checker. Corrupted rows and malformed
  headers/lengths reject.
- Wide-conflict instances through 256 variables check without
  literal multiplicity growth; a 256-variable row is 512 bits
  when the explicit variable bound is 256.
- 16 two-input preloader/dispatch cases exercise the executable
  abstract stack program; the final original-machine simulation
  is proved generically.

P versus NP remains open. The actual transition theorem concerns
syntax and local proof verification; it does not bound proof length
or efficient proof search for arbitrary UNSAT instances.
