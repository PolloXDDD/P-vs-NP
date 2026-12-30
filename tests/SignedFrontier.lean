import PvsNP.SignedProjectBounds
import PvsNP.SignedComponents
import PvsNP.DominanceLower

open PvsNP.CNF
open DecisionDiagram DecisionDiagram.Branching CoverTable Signed

def metrics (m : Nat) (rows : List Row) : Int × Nat × Nat := Id.run do
  let mut s := initial rows
  let mut peak := s.2.2.length
  let mut boundary := s.2.1.count true
  for _ in List.range m do
    s := progress s
    peak := max peak s.2.2.length
    boundary := max boundary (s.2.1.count true)
  return (linear domainWeight s.2.2,peak,boundary)

def fullPeak (m : Nat) (rs : List Row) : Nat := Id.run do
  let mut rows := rs
  let mut fs := [(fullDomains rs,1)]
  let mut peak := fs.length
  for _ in List.range m do
    fs := advance rows fs
    rows := rows.map cutRow
    peak := max peak fs.length
  return peak

def trial (f : Formula) : IO Unit := do
  let order := scope f
  let rows := compile f order
  let direct := modelCount f.length rows
  let (answer,peak,boundary) := metrics f.length rows
  unless answer==direct && answer==frontierCount f.length rows &&
    answer==projectedCount f.length rows && peak≤3^boundary do
    throw (IO.userError "frontier mismatch")
  IO.println s!"vars={order.length} clauses={f.length} #SAT={answer} full-peak={fullPeak f.length rows} projected-peak={peak} boundary={boundary}"

def path (n : Nat) : Formula :=
  (List.range n).map (fun i => [⟨i,true⟩,⟨i+1,true⟩])

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1)+fib n

def fibFast (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in List.range n do
    let c := a+b
    a := b
    b := c
  return a

def main : IO Unit := do
  for f in [[],[[]],opposed,[[⟨0,true⟩,⟨1,false⟩],[⟨1,true⟩]],
        [[⟨0,false⟩,⟨0,true⟩]],[[⟨2,true⟩],[⟨2,false⟩]]] do trial f
  for n in [2,3] do trial (graphFormula (Grid.edges n))
  for n in [4] do trial (path n)
  for n in [1,4] do trial (pairFormula (List.range n))
  for n in [4,12] do trial (List.replicate n [⟨0,true⟩])
  let big := path 100
  let rows := compile big (scope big)
  let (ans,peak,b) := metrics big.length rows
  unless ans==Int.ofNat (fibFast 103) && peak≤3 && b==1 do
    throw (IO.userError "path projection mismatch")
  IO.println s!"path 100 edges: #SAT={ans} peak={peak} boundary={b}"
  let g := graphFormula ((Grid.edges 4).mergeSort (fun a b => max a.1 a.2 ≤ max b.1 b.2))
  let (a,p,w) := metrics g.length (compile g (scope g))
  unless a==1234 && p≤3^w do throw (IO.userError "grid4 mismatch")
  IO.println s!"grid4: #SAT={a} peak={p} boundary={w}"
