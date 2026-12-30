import PvsNP.SignedGroupBounds
import PvsNP.SignedComponents
import PvsNP.DominanceLower

open PvsNP.CNF
open DecisionDiagram DecisionDiagram.Branching CoverTable Signed

def stats (m : Nat) (rows : List Row) : Int × Nat × Nat := Id.run do
  let mut fs := gProject (gInitial rows)
  let mut peak := fs.length
  let mut s := shapeProject (shape (groupRows rows (fullDomains rows)))
  let mut types := s.length
  for _ in List.range m do
    fs := gProject (gAdvance fs)
    s := shapeProject (shapeStep s)
    peak := max peak fs.length
    types := max types s.length
  return (gLinear groupWeight fs,peak,types)

def projectedPeak (m : Nat) (rows : List Row) : Nat := Id.run do
  let mut s := initial rows
  let mut peak := s.2.2.length
  for _ in List.range m do
    s := progress s
    peak := max peak s.2.2.length
  return peak

def trial (f : Formula) : IO Unit := do
  let order := scope f
  let rows := compile f order
  let expected := modelCount f.length rows
  let (answer,peak,types) := stats f.length rows
  unless answer==expected && answer==groupCount f.length rows &&
    answer==groupedProjectedCount f.length rows &&
    answer==projectedCount f.length rows do
    throw (IO.userError "group quotient mismatch")
  IO.println s!"vars={order.length} clauses={f.length} #SAT={answer} projected={projectedPeak f.length rows} grouped={peak} max-types={types}"

def unitsThenOr (n : Nat) : Formula :=
  (List.range n).map (fun i => [⟨i,true⟩]) ++ [(List.range n).map (fun i => ⟨i,true⟩)]

def twoWideClauses (n : Nat) : Formula :=
  [(List.range n).map (fun i => ⟨i,true⟩),(List.range n).map (fun i => ⟨i,false⟩)]

def main : IO Unit := do
  for f in [[],[[]],opposed,[[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩]],
      [[⟨0,false⟩,⟨0,true⟩]],[[⟨2,true⟩],[⟨2,false⟩]]] do trial f
  for n in [2,3] do trial (graphFormula (Grid.edges n))
  for n in [4,8] do trial (unitsThenOr n)
  for n in [4,8] do trial (twoWideClauses n)
  for n in [1,4] do trial (pairFormula (List.range n))
  for n in [20] do
    let f := unitsThenOr n
    let (a,p,g) := stats f.length (compile f (List.range n))
    unless a==1 && p≤n+1 do throw (IO.userError "wide suffix group mismatch")
    IO.println s!"units-then-OR n={n}: #SAT={a} peak={p} max-types={g}"
  let f := twoWideClauses 200
  let (a,p,g) := stats f.length (compile f (List.range 200))
  unless a==(2:Int)^200-2 && p≤3 && g==1 do throw (IO.userError "wide clause group mismatch")
  IO.println s!"two wide clauses n=200: #SAT={a} peak={p} max-types={g}"
