import PvsNP.BooleanCalculusCompose
import PvsNP.BooleanDegreeLimits

open PvsNP PvsNP.CNF BooleanPolynomial
open BooleanPolynomial.Calculus

def main : IO Unit := do
  for k in [1,2,3,4,8,16,32,64,128,256] do
    let n := 2*k+1
    let f := chain k
    let ss := chainProof k
    let start ← IO.monoMsNow
    unless verify n 3 f ss && ss.length==8*k+3 do
      throw (IO.userError s!"chain failed at {n} variables")
    let some rows := replay n 3 f ss [] | throw (IO.userError "replay")
    let maxTerms := rows.foldl (fun m p => max m p.length) 0
    IO.println s!"{n} variables, {f.length} clauses, {ss.length} lines; maximum {maxTerms} terms; {(← IO.monoMsNow)-start} ms"
  unless (Degree.generate 9 3 (chain 4)).isNone do throw (IO.userError "static comparison")
  IO.println "9 variables: original static degree-3 system has no refutation; dynamic degree-3 proof verified."
  unless !(verify 9 2 (chain 4) (chainProof 4)) do throw (IO.userError "degree guard")
  unless !(verify 9 3 (chain 4) [.add 0 0]) do throw (IO.userError "forward reference")
  unless !(verify 8 3 (chain 4) (chainProof 4)) do throw (IO.userError "bounds")
  unless !(verify 9 3 ((chain 4).drop 1) (chainProof 4)) do throw (IO.userError "missing clause")
  unless !(verify 9 3 (chain 4) [.input 0,.multiply 0 ⟨9,true⟩]) do throw (IO.userError "bad factor")
  unless verify 0 0 [[]] [.input 0] do throw (IO.userError "empty clause")
  unless !(verify 0 0 [] []) do throw (IO.userError "empty formula")
  IO.println "Rejected malformed references, degree overflow, invalid indices and missing inputs; empty-clause edge case passed."
