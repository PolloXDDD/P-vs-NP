import PvsNP.AffineEventDominance

open PvsNP PvsNP.CNF
open Affine
open ParityProjection (words)
open BooleanPolynomial (cubeCount)

abbrev FState := Frontier.State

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
    (randomSystem (seed+7919*j) n (1+seed%3)).map fun r => (r, (j+seed)%2==1)

def mask (n : Nat) (i : Nat) : Bits := (List.range n).map (· == i)
def var (n i : Nat) (b : Bool) : FormLiteral := ((mask n i,false),b)

def eventClause (rs : System) : List FormLiteral := rs.map fun r => ((r.1,false),!r.2)

def stats (n : Nat) (rs : System) (f : FormCNF) : Nat × Nat × Int := Id.run do
  let mut st := Frontier.initial n rs
  let mut peak := st.length
  let mut gaussian := 1
  for c in f do
    let b := falseRows c
    gaussian := gaussian + (st.filter fun t =>
      !(b.all (impliedRow t.1)) && !(b.any (refutedRow t.1))).length
    st := Frontier.step n c st
    peak := max peak st.length
  return (peak,gaussian,Frontier.scalar st)

def projectedStats (n : Nat) (rs : System) (f : FormCNF) : Nat × Nat × Nat × Int := Id.run do
  let is := expirationOrder n f
  let mut g := reorderForms n is f
  let mut width := n
  let mut st := Frontier.initial n (reorderSystem n is rs)
  let mut peak := st.length
  let mut projects := 0
  let mut gaussian := 1
  for _ in List.range (n+f.length) do
    if g.isEmpty then break
    if width>0 && Frontier.absentHead g then
      width := width-1
      gaussian := gaussian+st.length
      st := Frontier.project width st
      g := Frontier.stripHead g
      projects := projects+1
    else
      let c := g.head!
      let b := falseRows c
      gaussian := gaussian+(st.filter fun t => !(b.all (impliedRow t.1)) && !(b.any (refutedRow t.1))).length
      st := Frontier.step width c st
      g := g.tail
    peak := max peak st.length
  unless g.isEmpty do panic! "insufficient contraction fuel"
  return (peak,projects,gaussian,Frontier.scalar st)

def main : IO Unit := do
  for n in List.range 7 do
    let systems := (List.range 24).map fun seed => randomSystem seed n (seed%8)
    let entries := systems.map fun rs => (rs,canonical n rs,(words n).filter (systemTest rs))
    for (r,kr,mr) in entries do
      unless canonical n r.reverse==kr do throw (IO.userError "reverse key mismatch")
      if let r1::r2::_ := r then
        unless canonical n (addRow r1 r2::r)==kr do throw (IO.userError "redundant key mismatch")
      for (_,ks,ms) in entries do
        unless (kr==ks)==(mr==ms) do throw (IO.userError "canonical equivalence mismatch")
  IO.println "4032 exact comparisons: canonical keys iff identical model sets"
  let mut satCases := 0
  let mut unsatCases := 0
  for seed in List.range 60 do
    let n := 1+seed%7
    let rs := randomSystem (seed+999) n (seed%4)
    let f := randomForms seed n (seed%9)
    let direct := (accepted n rs f).length
    if direct>0 then satCases := satCases+1 else unsatCases := unsatCases+1
    unless Frontier.count n rs f==direct && Frontier.projectedCount n rs f==direct &&
      orderedCount n rs f==direct && dominatedCount n rs f==direct && countForms n rs f==direct do throw (IO.userError "random count mismatch")
    let (_,_,_,observed) := projectedStats n rs f
    unless observed==direct do throw (IO.userError "ordered schedule mismatch")
  IO.println s!"60 random affine-form CNFs: SAT={satCases}, UNSAT={unsatCases}, all counts agree"
  let n := 32
  let r : Row := (mask n 0,false)
  let s : Row := (mask n 1,false)
  let c := eventClause [r,s]
  let d := eventClause [addRow r s,s]
  let f := (List.range 100).map fun j => if j%2==0 then c else d
  let (peak,gauss,count) := stats n [] f
  unless peak==2 && gauss==101 && count==3*2^(n-2) do throw (IO.userError "equivalent event mismatch")
  let g := minimizeEvents n f
  unless g.length==1 && dominatedCount n [] f==count do throw (IO.userError "equivalent event dominance mismatch")
  let (_,passes,_) := stats n [] g
  IO.println s!"100 alternating row-equivalent events: peak={peak}, Gaussian calls={gauss}, minimized={g.length}, contraction passes={passes}, count={count}"
  let sub := (List.range 30).map fun i => eventClause [r,(mask n (i+1),false)]
  let all := sub++[eventClause [r]]
  let g := minimizeEvents n all
  unless g.length==1 && dominatedCount n [] all==2^(n-1) do throw (IO.userError "subspace dominance mismatch")
  IO.println s!"31 nested false-event spaces: retained={g.length}, exact count=2^{n-1}"
  let n := 100
  let c := (List.range n).map fun i => var n i true
  let f := List.replicate 100 c
  let (peak,gauss,count) := stats n [] f
  unless peak==2 && gauss==101 && count==2^n-1 do throw (IO.userError "wide duplicate mismatch")
  let g := minimizeEvents n f
  unless g.length==1 && dominatedCount n [] f==count do throw (IO.userError "duplicate minimization mismatch")
  IO.println s!"100 repeated wide clauses: n={n}, peak={peak}, Gaussian calls={gauss}, minimized={g.length}, count=2^{n}-1"
  for n in [4,6,8] do
    let f := (List.reverse (List.range n)).map fun i => [var n i true]
    let (peak,_,count) := stats n [] f
    let (pp,pc,_,answer) := projectedStats n [] f
    unless peak==2^n && count==1 && answer==1 && pp≤2 do throw (IO.userError "unit projection mismatch")
    IO.println s!"reverse units n={n}: ordinary peak={peak}, ordered projection peak={pp}, projected coordinates={pc}"
  for n in [32,64,128] do
    let f := (List.reverse (List.range n)).map fun i => [var n i true]
    let (pp,pc,g,answer) := projectedStats n [] f
    unless pp≤2 && answer==1 && orderedCount n [] f==1 do throw (IO.userError "large unit mismatch")
    IO.println s!"reverse units n={n}: ordered peak={pp}, projected={pc}, Gaussian passes={g}, count={answer}"
  let n := 100
  let f := (List.reverse (List.range (n-1))).map fun i => [var n i true,var n (i+1) true]
  let (pp,pc,g,answer) := projectedStats n [] f
  unless pp≤4 && answer==927372692193078999176 && orderedCount n [] f==answer do
    throw (IO.userError "path count mismatch")
  IO.println s!"reverse path n={n}: ordered peak={pp}, projected={pc}, Gaussian passes={g}, count={answer}"
  let n := 100
  let f : Formula := (List.range (n-1)).flatMap (fun i => parityCNF [i,i+1] false)++
    [[⟨0,true⟩,⟨2,false⟩,⟨3,true⟩],[⟨0,false⟩,⟨2,true⟩,⟨3,false⟩]]
  unless decideFrontier 3 f && decideDominated 3 f do throw (IO.userError "CNF integration mismatch")
  IO.println "CNF decision integration passed"
