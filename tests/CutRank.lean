import PvsNP.CutRank.Components

/-! Regression checks for the structural lower bounds. -/
set_option autoImplicit false
open PvsNP PvsNP.CNF PvsNP.CutRank
open DecisionDiagram.Branching.CoverTable.Signed

def checkGrid (n : Nat) (f : Formula) : IO Unit := do
  let [g] := components f | throw (IO.userError "expected a single component")
  let order := scope g
  let boxes := (distinct g order).length
  let visits := nodes g order
  let k := (packed n).length
  unless k == (n/2)^2 && 2^k ≤ boxes && 2*boxes ≤ visits+1 do
    throw (IO.userError "grid lower bound failed")
  IO.println s!"side={n} clauses={f.length} matching={k} distinct={boxes} nodes={visits}"

def main : IO Unit := do
  for n in [2,3] do
    let f := grid n
    checkGrid n f
    checkGrid n f.reverse
    checkGrid n (f ++ f.take 1)
  -- Boundary cases for the signed recursion, before component extraction.
  unless nodes [] [] == 1 && (distinct [] []).length == 1 &&
      nodes [[]] [] == 1 && (distinct [[]] []).length == 0 do
    throw (IO.userError "empty clause or empty formula mismatch")
  for n in [0,1,2,3,4,5,8,16,30] do
    unless (packed n).length == (n/2)^2 do
      throw (IO.userError "tile count mismatch")
