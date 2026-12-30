import PvsNP.DominanceLower

open PvsNP.CNF
open DecisionDiagram DecisionDiagram.Branching CoverTable

def instances : List Formula :=
  [[],[[]],opposed,[[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩]],
    [[⟨0,false⟩,⟨0,true⟩]],[[⟨2,true⟩],[⟨2,false⟩]]]

def trial (f : Formula) (order : List Nat) : IO Unit := do
  let rows := compile f order
  let raw := rawFrontier f.length rows
  let maximal := maximalFrontier f.length rows
  let expected := (ParityProjection.words order.length).any (accepts f.length rows)
  unless solveMaximal f.length rows == expected do
    throw (IO.userError "dominance mismatch")
  unless raw.all (fun a => maximal.any (fun b => decide (Below a b))) do
    throw (IO.userError "missing dominating mask")
  unless maximal.all (fun a => raw.contains a) do
    throw (IO.userError "invented mask")
  IO.println s!"vars={order.length} clauses={f.length} raw={raw.length} distinct={raw.eraseDups.length} maximal={maximal.length} SAT={expected}"

def main : IO Unit := do
  for f in instances do trial f (canonicalOrder f)
  for n in [2,3] do
    trial (graphFormula (Grid.edges n)) (List.range (n*n))
  for n in [1,2,4,6,8,10] do
    let order := List.range n
    let f := pairFormula order
    trial f order
    unless (pairedFrontier order).length == 2^n do
      throw (IO.userError "unexpected paired frontier")
  -- Even malformed tables obey the exact truncated-zip semantics.
  for rows in [[([true],[]),([false,true],[true,true])],
      [([false],[true,false]),([true],[])]] do
    let expected := (ParityProjection.words rows.length).any (accepts 2 rows)
    unless solveMaximal 2 rows==expected do
      throw (IO.userError "malformed table mismatch")
