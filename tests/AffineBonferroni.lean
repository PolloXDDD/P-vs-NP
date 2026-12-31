import PvsNP.AffineAdaptiveLevels
import PvsNP.AffineInferenceExample

open PvsNP PvsNP.CNF ParityProjection Affine
abbrev UProblem := Union.Problem

def mask (n i : Nat) : Bits := (List.range n).map (· == i)
def var (n i : Nat) (b : Bool) : FormLiteral := ((mask n i,false),b)
def xorVar (n i j : Nat) (b : Bool) : FormLiteral :=
  (((List.range n).map fun k => k==i || k==j,false),b)

def randomForms (seed n m : Nat) : FormCNF := Id.run do
  let mut state := seed
  let mut f := []
  for j in List.range m do
    let mut c := []
    for _ in List.range (1+(seed+j)%4) do
      let mut mask := []
      for _ in List.range n do
        state := (1664525*state+1013904223)%4294967296
        mask := ((state/65536)%2==1)::mask
      state := (1664525*state+1013904223)%4294967296
      c := ((mask,false),(state/65536)%2==1)::c
    f := c::f
  return f


def bitWord (n v : Nat) : Bits := (List.range n).map fun i => v.testBit i

def planeClause (n : Nat) (vs : List Nat) : List FormLiteral :=
  ((List.range (2^n)).filterMap fun k =>
    if k==0 then none else
    let cs := bitWord n k
    let b := dot cs (bitWord n vs.head!)
    if vs.all (fun v => dot cs (bitWord n v)==b) then some ((cs,false),!b)
    else none)

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush


def exactSat : FormCNF := ([[5,6,12,15],[1,4,8,13],[3,6,9,12],[2,3,8,9],[3,4,10,13],[0,4,8,12]] : List (List Nat)).map (planeClause 4)
def partialSat : FormCNF := ([[0,3,5,6],[3,7,11,15],[3,5,11,13],[4,5,14,15],[5,7,12,14],[2,3,14,15]] : List (List Nat)).map (planeClause 4)
def exactUnsat : FormCNF := ([[5,6,8,11],[0,5,9,12],[2,7,8,13],[9,10,13,14],[0,1,6,7],[6,7,12,13],[3,4,8,15],[0,1,14,15]] : List (List Nat)).map (planeClause 4)

def checkCase (name : String) (n : Nat) (f : FormCNF) (expected : Nat) (wantExact : Bool) : IO Unit := do
  let some p := Union.prepare n [] f | throw (IO.userError "unexpected propagation")
  let s := Union.tableSummary n 3 p.2
  let pos := Union.mass s.1.1
  let neg := Union.mass s.1.2
  let count := Union.fastHigherCount n 3 p
  let result := Union.fastHigherTest n 3 p
  let bound := 2^p.1.key.free
  let scan := Union.scanHigher n 3 p
  unless scan==some (3,Decidable.decide (expected>0)) do throw (IO.userError "unexpected adaptive level")
  unless !Union.overlapEarly n p && !Union.noTriples n p.2 do
    throw (IO.userError "case does not exercise higher order")
  unless s.2==wantExact && result==some (Decidable.decide (expected>0)) do throw (IO.userError "unexpected order-3 result")
  if wantExact then
    unless count==some expected do throw (IO.userError "exact order-3 count mismatch")
  else
    unless count.isNone do throw (IO.userError "partial count claimed exact")
  if expected>0 then
    let some a := Union.adaptiveWitness n 3 p | throw (IO.userError "missing adaptive witness")
    unless a.length==n && testForms f a do throw (IO.userError "bad higher witness")
  say s!"{name}: n={n}, events={p.2.length}, base={bound}, tree={Union.treeBound n p.2}, upper3={pos-neg}, exact={s.2}, count={count}, result={result}, scan={scan}, tableCost={Union.tableCost n 4 p.2}, witnessCost={Union.chargedCost n p.1.key.free (Union.higherCharged n 3 p)}"

def main : IO Unit := do
  let mut sat := 0
  let mut unsat := 0
  let mut tests := 0
  let mut witnesses := 0
  let mut truths := 0
  let mut exactCounts := 0
  let mut adaptiveChecks := 0
  for seed in List.range 100 do
    let n := 2+seed%5
    let f := randomForms (seed+119) n (1+seed%8)
    let rs : System := if seed%4==0 then [(mask n 0,seed%2==0)] else []
    let expected := ((words n).filter fun a => systemTest rs a && testForms f a).length
    unless Union.fastHigherDecision n 3 rs f==(expected>0) do
      throw (IO.userError "fast decision mismatch")
    if expected>0 then sat := sat+1 else unsat := unsat+1
    if let some p := Union.prepare n rs f then
      let mut first : Option (Nat × Bool) := none
      let cover := ((words n).filter (Union.hit p.2)).length
      for k in List.range (p.2.length+2) do
        let s := Union.tableSummary n k p.2
        let pos := Union.mass s.1.1
        let neg := Union.mass s.1.2
        let exactLevel := (words n).all fun a => Union.multiplicity p.2 a≤k
        unless s.2==exactLevel do throw (IO.userError "next level mismatch")
        if k%2==1 then
          unless neg+cover≤pos do throw (IO.userError "upper bound mismatch")
        else
          unless pos≤neg+cover do throw (IO.userError "lower bound mismatch")
        let r := Union.fastHigherTest n k p
        if let some b := r then
          unless b==(expected>0) do throw (IO.userError "certificate mismatch")
          truths := truths+1
          if k>0 && first.isNone then first := some (k,b)
        if exactLevel then
          unless Union.fastHigherCount n k p==some expected && r.isSome do
            throw (IO.userError "bounded maximum count mismatch")
          exactCounts := exactCounts+1
        if k>0 && (k%2==1 || exactLevel) && pos<2^p.1.key.free+neg then
          let some a := Union.fastHigherWitness n k p | throw (IO.userError "missing witness")
          unless a.length==n && testForms f a && systemTest rs a do
            throw (IO.userError "invalid witness")
          witnesses := witnesses+1
        unless Union.tableCost n (k+1) p.2+p.2.length≤Union.binomSum p.2.length (k+1) do
          throw (IO.userError "intersection budget mismatch")
        unless Union.scanHigher n k p==first do throw (IO.userError "adaptive scan mismatch")
        if let some (_,true) := first then
          let some a := Union.adaptiveWitness n k p | throw (IO.userError "missing adaptive witness")
          unless a.length==n && testForms f a && systemTest rs a do
            throw (IO.userError "invalid adaptive witness")
        adaptiveChecks := adaptiveChecks+1
        tests := tests+1
  say s!"random 100: SAT={sat}, UNSAT={unsat}, depth checks={tests}, classified={truths}, exactCounts={exactCounts}, valid witnesses={witnesses}, adaptive checks={adaptiveChecks}"
  checkCase "exact third-order SAT" 4 exactSat 3 true
  checkCase "partial third-order SAT" 4 partialSat 4 false
  checkCase "exact third-order UNSAT" 4 exactUnsat 0 true
  checkCase "wide exact third-order SAT" 64 exactSat (3*2^60) true
  checkCase "wide partial third-order SAT" 64 partialSat (4*2^60) false
  say "All hierarchical overlap tests passed."
