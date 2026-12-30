import PvsNP.CoverTransport

open PvsNP.CNF
open DecisionDiagram
open DecisionDiagram.Branching

def samples : List Formula :=
  [[],[[]],CoverTable.opposed,[[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩]],
    [[⟨0,false⟩,⟨0,true⟩]],[[⟨2,true⟩],[⟨2,false⟩]]]

def main : IO Unit := do
  for f in samples do
    let order := CoverTable.canonicalOrder f
    let prog := clauseProgram f order
    let code := CoverTable.canonicalCode f
    let rows := CoverTable.compile f order
    unless CoverTable.decode code==some (f.length,rows) do
      throw (IO.userError "transport mismatch")
    let ws := ParityProjection.words order.length
    let ok := ws.all fun w =>
      universal prog w==CoverTable.accepts f.length rows w &&
      universal prog w==eval (determinize prog true) w &&
      universal prog w== (!(existential (complement prog) w)) &&
      universal prog w==PvsNP.CNF.check w f
    unless ok do throw (IO.userError "universal mismatch")
    let accepted := (ws.filter (universal prog)).length
    IO.println s!"clauses={f.length} bits={order.length} code={code.length} assignments={ws.length} SAT-assignments={accepted}"
  for n in [2,3,4] do
    let order := List.range (n*n)
    let p := clauseProgram (graphFormula (Grid.edges n)) order
    let prefixes := ParityProjection.words (n*n/2)
    let masks := (prefixes.map fun w => mask (reachable p w)).eraseDups
    IO.println s!"grid={n} states={2*(Grid.edges n).length} cut={n*n/2} distinct-masks={masks.length} guaranteed={2^((n+7)/8)}"
