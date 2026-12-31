import PvsNP.AffineCutRank

open PvsNP PvsNP.CNF
open Affine
open ParityProjection (words)
abbrev FS := Frontier.State

def randomSystem (seed n m : Nat) : System := Id.run do
  let mut state := seed
  let mut rs := []
  for _ in List.range m do
    let mut cs := []
    for _ in List.range n do
      state := (1664525*state+1013904223)%4294967296
      cs := ((state/65536)%2==1)::cs
    state := (1664525*state+1013904223)%4294967296
    rs := (cs,(state/65536)%2==1)::rs
  return rs

def randomForms (seed n m : Nat) : FormCNF :=
  (List.range m).map fun j =>
    (randomSystem (seed+7919*j) n (1+seed%3)).map fun r => (r,(j+seed)%2==1)

def mask (n : Nat) (i : Nat) : Bits := (List.range n).map (· == i)
def var (n i : Nat) (b : Bool) : FormLiteral := ((mask n i,false),b)

def stats (n : Nat) (rs : System) (f : FormCNF) : Nat × Int := Id.run do
  let mut st := Frontier.initial n rs
  let mut peak := st.length
  for c in f do
    st := Frontier.fusedStep n c st
    peak := max peak st.length
  return (peak,Frontier.scalar st)

def projectedStats (n : Nat) (rs : System) (f : FormCNF) (fused : Bool) : Nat × Int := Id.run do
  let is := expirationOrder n f
  let mut g := reorderForms n is f
  let mut width := n
  let mut st := Frontier.initial n (reorderSystem n is rs)
  let mut peak := st.length
  for _ in List.range (n+f.length) do
    if g.isEmpty then break
    if width>0 && Frontier.absentHead g then
      width := width-1
      st := if fused then Frontier.fusedProject width st else Frontier.project width st
      g := Frontier.stripHead g
    else
      st := if fused then Frontier.fusedStep width g.head! st else Frontier.step width g.head! st
      g := g.tail
    peak := max peak st.length
  unless g.isEmpty do panic! "insufficient contraction fuel"
  return (peak,Frontier.scalar st)

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def main : IO Unit := do
  let mut differences := 0
  let mut joins := 0
  for n in List.range 6 do
    let spaces := (List.range 30).filterMap (fun q => normalizeSpace n (randomSystem q n (q%7)))
    for s in spaces do
      for t in spaces do
        let sm := models n s
        let tm := models n t
        let sub := tm.all fun w => sm.contains w
        let par := s.basis.all fun r => (tm.all (rowTest r)) || (tm.all fun w => !rowTest r w)
        let d := difference n s t
        let j := join n s t
        if sub && s.key.free==t.key.free+1 then
          unless d.isSome do throw (IO.userError "codimension-one subtraction missing")
        if par && s.key.free==t.key.free && s.key != t.key then
          unless j.isSome do throw (IO.userError "parallel join missing")
        if let some u := d then
          differences := differences+1
          unless (models n u)==sm.filter (fun w => !tm.contains w) do throw (IO.userError "difference invalid")
        if let some p := j then
          joins := joins+1
          unless (models n p)==(words n).filter (fun w => sm.contains w || tm.contains w) &&
            !(sm.any fun w => tm.contains w) do throw (IO.userError "join invalid")
  say s!"Exhaustive small-word verification: {differences} successful subtractions, {joins} successful coset joins"
  let some s := normalizeSpace 3 [([true,true],false),([false,false,true],false)] | throw (IO.userError "bad first space")
  let some t := normalizeSpace 3 [([true,true],true),([false,false,true],true)] | throw (IO.userError "bad second space")
  let some j := join 3 s t | throw (IO.userError "join missing")
  unless j.key.free==2 && some j.key==canonical 3 [([true,true,true],false)] do
    throw (IO.userError "non-axis coset merge failed")
  let a := Frontier.compress 3 [(s,7),(t,7)]
  let b := Frontier.compress 3 [(j,7),(t,-7)]
  unless a.length==1 && a.head?.map (·.1.key)==some j.key && b.length==1 && b.head?.map (·.1.key)==some s.key do
    throw (IO.userError "signed coset reduction failed")
  say "Non-axis cosets merge into x XOR y XOR z = 0; opposite weights recover sibling"
  let mut satCases := 0
  let mut unsatCases := 0
  let mut improved := 0
  let mut equal := 0
  let mut worse := 0
  for seed in List.range 60 do
    let n := 1+seed%6
    let rs := randomSystem (seed+999) n (seed%4)
    let f := randomForms seed n (seed%9)
    let direct := (accepted n rs f).length
    if direct>0 then satCases := satCases+1 else unsatCases := unsatCases+1
    unless Frontier.fusedCount n rs f==direct && Frontier.fusedProjectedCount n rs f==direct &&
      fusedOrderedCount n rs f==direct && Frontier.rankCount n rs f==direct do throw (IO.userError "random count mismatch")
    let (old,oldCount) := projectedStats n rs f false
    let (new,newCount) := projectedStats n rs f true
    unless oldCount==direct && newCount==direct do throw (IO.userError "projected stats mismatch")
    if new<old then improved := improved+1 else if new>old then worse := worse+1 else equal := equal+1
  say s!"60 random affine-form CNFs: SAT={satCases}, UNSAT={unsatCases}, peak improved={improved}, equal={equal}, worse={worse}"
  for n in [16,32,64,128] do
    let f := (List.reverse (List.range n)).map fun i => [var n i true]
    let (peak,count) := stats n [] f
    unless peak==1 && count==1 do throw (IO.userError "unit fusion peak mismatch")
    let (peak2,count2) := stats n [] (f++[(List.range n).map fun i => var n i true])
    unless peak2==1 && count2==1 do throw (IO.userError "all-live prefix mismatch")
    say s!"reverse units n={n}: no projection, peak={peak}, all-live wide suffix peak={peak2}, count={count}"
  let n := 64
  let f := (List.range n).map fun i => [var n i true]
  let (peak,count) := stats n [] (f++[[var n 0 false]])
  unless peak==1 && count==0 do throw (IO.userError "inconsistent affine units mismatch")
  say s!"Contradictory units n={n}: peak={peak}, count={count}"
  for n in [24,100] do
    let f := (List.reverse (List.range (n-1))).map fun i => [var n i true,var n (i+1) true]
    let (old,a) := projectedStats n [] f false
    let (new,b) := projectedStats n [] f true
    unless a==b && fusedOrderedCount n [] f==b do throw (IO.userError "path mismatch")
    say s!"reverse path n={n}: old projected peak={old}, fused={new}, count={b}"
  for side in [3] do
    let n := side*side
    let edges := DecisionDiagram.Grid.edges side
    let f := edges.map fun e => [var n e.1 true,var n e.2 true]
    let (old,a) := projectedStats n [] f false
    let (new,b) := projectedStats n [] f true
    unless a==b do throw (IO.userError "grid mismatch")
    say s!"grid side={side}: old projected peak={old}, fused={new}, count={b}"
  let n := 16
  let row : Row := (mask n 0,false)
  let f := [List.replicate 100 ((row.1,false),true)]
  let initial := Frontier.initial n []
  let st := Frontier.rankStep n f.head! initial
  unless st.length==1 && Frontier.scalar st==2^(n-1) &&
    Frontier.rankCount n [] f==2^(n-1) do
    throw (IO.userError "rank-aware emission mismatch")
  say "100 redundant failure equations: rank increase one, exactly one complement space"
  let n := 24
  let f := (List.range n).map fun i => [var n i true]
  let tr := Frontier.signedTrace n f (Frontier.initial n [])
  unless tr.all (fun s => s.length≤1) && Frontier.scalar tr.getLast! == 1 do
    throw (IO.userError "signed-only unit sequence mismatch")
  say "24 independent affine units: signed-only fusion, no projection, peak one"
  let side := 4
  let n := side*side
  let f := (DecisionDiagram.Grid.edges side).map fun e => [var n e.1 true,var n e.2 true]
  let (peak,b) := projectedStats n [] f true
  unless b==1234 do throw (IO.userError "fused grid4 count mismatch")
  say s!"grid side=4: fused projected peak={peak}, count={b}"
  let n := 64
  let f : Formula := (List.range (n-1)).flatMap (fun i => parityCNF [i,i+1] false)++
    [[⟨0,true⟩,⟨2,false⟩,⟨3,true⟩],[⟨0,false⟩,⟨2,true⟩,⟨3,false⟩]]
  unless decideFused 3 f do throw (IO.userError "CNF integration mismatch")
  say "CNF integration passed"
